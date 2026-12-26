#!/usr/bin/env python3
"""
Mangi Shanti (`ms`) Reference Parity Compiler, Formal Verifier, MIR VM & Rattle Exporter.

Mirrors the full 7-crate Rust compiler architecture in `crates/ms-*` cleanly with zero external
dependencies so `.ms` programs can be parsed, type/linearity/capability-checked, statically
verified, executed on the capability-audited MIR VM, and exported to Rattle `.rt`/`.antt` on
any OS (including Windows hosts without Visual Studio C++ SDK `.lib` files).
"""

from __future__ import annotations

import dataclasses
import json
import math
import pathlib
import sys
import time
from typing import Dict, List, Optional, Set, Tuple, Any

# ---------------------------------------------------------------------------
# 1. Lexer & AST (mirrors ms-syntax)
# ---------------------------------------------------------------------------

KEYWORDS = {
    "fn", "pub", "record", "linear", "const", "let", "mut", "if", "else",
    "while", "return", "true", "false", "as", "requires", "ensures",
    "invariant", "decreases", "uses",
}

INT_BOUNDS = {
    "u8": (0, 255),
    "u16": (0, 65535),
    "u32": (0, 4294967295),
    "u64": (0, 18446744073709551615),
    "i64": (-(1 << 63), (1 << 63) - 1),
}

CAPS = {"stdin", "stdout", "clock", "audit"}


@dataclasses.dataclass(frozen=True)
class Span:
    line: int
    col: int


@dataclasses.dataclass
class Token:
    kind: str
    val: Any
    span: Span


class MsError(Exception):
    def __init__(self, stage: str, msg: str, span: Optional[Span] = None):
        loc = f"{span.line}:{span.col}" if span else "?:?"
        super().__init__(f"[{stage} {loc}] {msg}")
        self.stage = stage
        self.msg = msg
        self.span = span


def tokenize(src: str) -> List[Token]:
    tokens: List[Token] = []
    i, n = 0, len(src)
    line, col = 1, 1

    def adv(k: int = 1):
        nonlocal i, line, col
        for _ in range(k):
            if i < n:
                if src[i] == "\n":
                    line += 1
                    col = 1
                else:
                    col += 1
                i += 1

    while i < n:
        ch = src[i]
        if ch.isspace():
            adv()
            continue
        if src.startswith("//", i):
            while i < n and src[i] != "\n":
                adv()
            continue
        if src.startswith("/*", i):
            sp = Span(line, col)
            depth = 1
            adv(2)
            while i < n and depth > 0:
                if src.startswith("/*", i):
                    depth += 1
                    adv(2)
                elif src.startswith("*/", i):
                    depth -= 1
                    adv(2)
                else:
                    adv()
            if depth > 0:
                raise MsError("syntax", "unterminated block comment", sp)
            continue

        sp = Span(line, col)
        if ch == "@":
            adv()
            st = i
            while i < n and (src[i].isalnum() or src[i] == "_"):
                adv()
            attr = src[st:i]
            if attr not in {"total", "never_panics", "test"}:
                raise MsError("syntax", f"unknown attribute `@{attr}`", sp)
            tokens.append(Token(f"@{attr}", attr, sp))
            continue

        if ch == "b" and i + 1 < n and src[i + 1] in {"'", '"'}:
            adv()
            q = src[i]
            adv()
            if q == "'":
                if i < n and src[i] == "\\":
                    adv()
                    esc_map = {"n": 10, "r": 13, "t": 9, "0": 0, "\\": 92, "'": 39}
                    bv = esc_map.get(src[i], ord(src[i]))
                    adv()
                else:
                    bv = ord(src[i])
                    adv()
                if i >= n or src[i] != "'":
                    raise MsError("syntax", "expected closing `'` in byte literal", sp)
                adv()
                tokens.append(Token("INT", bv, sp))
            else:
                bs = bytearray()
                while i < n and src[i] != '"':
                    if src[i] == "\\":
                        adv()
                        if src[i] == "x" and i + 2 < n:
                            hx = src[i + 1 : i + 3]
                            bs.append(int(hx, 16))
                            adv(3)
                        else:
                            esc_map = {"n": 10, "r": 13, "t": 9, "0": 0, "\\": 92, '"': 34}
                            bs.append(esc_map.get(src[i], ord(src[i])))
                            adv()
                    else:
                        bs.extend(src[i].encode("utf-8"))
                        adv()
                if i >= n or src[i] != '"':
                    raise MsError("syntax", "unterminated byte string", sp)
                adv()
                tokens.append(Token("BYTES", bytes(bs), sp))
            continue

        if ch.isalpha() or ch == "_":
            st = i
            while i < n and (src[i].isalnum() or src[i] == "_"):
                adv()
            w = src[st:i]
            tokens.append(Token(w if w in KEYWORDS else "IDENT", w, sp))
            continue

        if ch.isdigit():
            st = i
            while i < n and (src[i].isalnum() or src[i] == "_"):
                adv()
            raw = src[st:i].replace("_", "")
            val = int(raw, 0)
            tokens.append(Token("INT", val, sp))
            continue

        matched = None
        for op in ("==>", "==", "!=", "<=", ">=", "<<", ">>", "&&", "||", "->", "..", "+=", "-="):
            if src.startswith(op, i):
                matched = op
                break
        if matched:
            adv(len(matched))
            tokens.append(Token(matched, matched, sp))
            continue

        if ch in "(){}[],:;.!+-*/%&|^<>=":
            adv()
            tokens.append(Token(ch, ch, sp))
            continue

        raise MsError("syntax", f"unexpected character `{ch}`", sp)

    tokens.append(Token("EOF", None, Span(line, col)))
    return tokens


class Parser:
    def __init__(self, tokens: List[Token]):
        self.toks = tokens
        self.pos = 0

    def peek(self, off: int = 0) -> Token:
        idx = min(self.pos + off, len(self.toks) - 1)
        return self.toks[idx]

    def bump(self) -> Token:
        t = self.peek()
        if self.pos + 1 < len(self.toks):
            self.pos += 1
        return t

    def expect(self, kind: str) -> Token:
        t = self.peek()
        if t.kind != kind:
            raise MsError("syntax", f"expected `{kind}`, got `{t.kind}`", t.span)
        return self.bump()

    def parse_program(self) -> Dict[str, Any]:
        consts, records, fns, tests = [], [], [], []
        while self.peek().kind != "EOF":
            attrs = set()
            while self.peek().kind in {"@total", "@never_panics", "@test"}:
                attrs.add(self.bump().kind)
            if "@test" in attrs:
                sp = self.peek().span
                if self.peek().kind == "fn":
                    self.bump()
                name = self.expect("IDENT").val
                if self.peek().kind == "(":
                    self.bump()
                    self.expect(")")
                body = self.parse_block()
                tests.append({"name": name, "body": body, "span": sp})
                continue
            if self.peek().kind == "const":
                consts.append(self.parse_const())
            elif self.peek().kind in {"linear", "record"}:
                records.append(self.parse_record())
            else:
                fns.append(self.parse_fn(attrs))
        return {"consts": consts, "records": records, "fns": fns, "tests": tests}

    def parse_const(self) -> Dict[str, Any]:
        sp = self.expect("const").span
        name = self.expect("IDENT").val
        self.expect(":")
        ty = self.parse_type()
        self.expect("=")
        val = self.parse_expr()
        self.expect(";")
        return {"name": name, "ty": ty, "value": val, "span": sp}

    def parse_record(self) -> Dict[str, Any]:
        sp = self.peek().span
        is_linear = False
        if self.peek().kind == "linear":
            self.bump()
            is_linear = True
        self.expect("record")
        name = self.expect("IDENT").val
        self.expect("{")
        fields, invs = [], []
        while self.peek().kind not in {"}", "EOF"}:
            if self.peek().kind == "invariant":
                self.bump()
                self.expect("{")
                invs.append(self.parse_expr())
                self.expect("}")
                if self.peek().kind in {",", ";"}:
                    self.bump()
            else:
                fn = self.expect("IDENT").val
                self.expect(":")
                ft = self.parse_type()
                if self.peek().kind == ",":
                    self.bump()
                fields.append((fn, ft))
        self.expect("}")
        return {"name": name, "is_linear": is_linear, "fields": fields, "invariants": invs, "span": sp}

    def parse_fn(self, attrs: Set[str]) -> Dict[str, Any]:
        is_pub = False
        if self.peek().kind == "pub":
            self.bump()
            is_pub = True
        sp = self.expect("fn").span
        name = self.expect("IDENT").val
        self.expect("(")
        params = []
        while self.peek().kind not in {")", "EOF"}:
            is_mut = False
            if self.peek().kind == "mut":
                self.bump()
                is_mut = True
            pn = self.expect("IDENT").val
            self.expect(":")
            pt = self.parse_type()
            params.append((pn, is_mut, pt))
            if self.peek().kind == ",":
                self.bump()
            else:
                break
        self.expect(")")
        ret_ty = "()"
        if self.peek().kind == "->":
            self.bump()
            ret_ty = self.parse_type()
        uses: Set[str] = set()
        if self.peek().kind == "uses":
            self.bump()
            self.expect("[")
            while self.peek().kind not in {"]", "EOF"}:
                c = self.expect("IDENT").val
                if c != "none":
                    if c not in CAPS:
                        raise MsError("type", f"unknown capability `{c}`", self.peek().span)
                    uses.add(c)
                if self.peek().kind == ",":
                    self.bump()
                else:
                    break
            self.expect("]")
        requires, ensures = [], []
        while self.peek().kind in {"requires", "ensures"}:
            k = self.bump().kind
            self.expect("{")
            e = self.parse_expr()
            self.expect("}")
            (requires if k == "requires" else ensures).append(e)
        body = self.parse_block()
        return {
            "name": name, "is_pub": is_pub,
            "is_total": "@total" in attrs, "never_panics": "@never_panics" in attrs,
            "params": params, "ret_ty": ret_ty, "uses": uses,
            "requires": requires, "ensures": ensures, "body": body, "span": sp,
        }

    def parse_type(self) -> Any:
        if self.peek().kind == "(":
            self.bump()
            self.expect(")")
            return "()"
        if self.peek().kind == "[":
            self.bump()
            el = self.parse_type()
            self.expect(";")
            cnt = self.expect("INT").val
            self.expect("]")
            return ("array", el, cnt)
        return self.expect("IDENT").val

    def parse_block(self) -> Dict[str, Any]:
        sp = self.expect("{").span
        stmts = []
        tail = None
        while self.peek().kind not in {"}", "EOF"}:
            k = self.peek().kind
            if k == "let":
                stmts.append(self.parse_let())
            elif k == "if":
                stmts.append(self.parse_if())
            elif k == "while":
                stmts.append(self.parse_while())
            elif k == "return":
                lsp = self.bump().span
                val = None if self.peek().kind == ";" else self.parse_expr()
                self.expect(";")
                stmts.append(("return", val, lsp))
            elif k == "IDENT" and self.peek().val == "assert" and self.peek(1).kind == "!":
                lsp = self.bump().span
                self.bump()
                self.expect("(")
                c = self.parse_expr()
                self.expect(")")
                self.expect(";")
                stmts.append(("assert", c, lsp))
            else:
                assign = self.try_assign()
                if assign is not None:
                    stmts.append(assign)
                    continue
                e = self.parse_expr()
                if self.peek().kind == ";":
                    self.bump()
                    stmts.append(("expr", e, e[1]))
                elif self.peek().kind == "}":
                    tail = e
                    break
                else:
                    raise MsError("syntax", f"expected `;` or `}}`, got `{self.peek().kind}`", self.peek().span)
        self.expect("}")
        return {"stmts": stmts, "tail": tail, "span": sp}

    def try_assign(self):
        saved = self.pos
        if self.peek().kind == "IDENT":
            sp = self.peek().span
            var = self.bump().val
            if self.peek().kind in {"=", "+=", "-="}:
                op = self.bump().kind
                val = self.parse_expr()
                self.expect(";")
                return ("assign", ("var", var), op, val, sp)
            if self.peek().kind == "." and self.peek(1).kind == "IDENT" and self.peek(2).kind in {"=", "+=", "-="}:
                self.bump()
                fld = self.bump().val
                op = self.bump().kind
                val = self.parse_expr()
                self.expect(";")
                return ("assign", ("field", var, fld), op, val, sp)
            if self.peek().kind == "[":
                self.bump()
                idx = self.parse_expr()
                if self.peek().kind == "]" and self.peek(1).kind in {"=", "+=", "-="}:
                    self.bump()
                    op = self.bump().kind
                    val = self.parse_expr()
                    self.expect(";")
                    return ("assign", ("index", var, idx), op, val, sp)
        self.pos = saved
        return None

    def parse_let(self):
        sp = self.expect("let").span
        if self.peek().kind == "IDENT" and self.peek(1).kind == "{":
            rec = self.bump().val
            self.expect("{")
            fields = []
            while self.peek().kind not in {"}", "EOF"}:
                fields.append(self.expect("IDENT").val)
                if self.peek().kind == ",":
                    self.bump()
                else:
                    break
            self.expect("}")
            self.expect("=")
            val = self.parse_expr()
            self.expect(";")
            return ("unpack", rec, fields, val, sp)
        is_mut = False
        if self.peek().kind == "mut":
            self.bump()
            is_mut = True
        name = self.expect("IDENT").val
        ty = None
        if self.peek().kind == ":":
            self.bump()
            ty = self.parse_type()
        self.expect("=")
        val = self.parse_expr()
        self.expect(";")
        return ("let", name, is_mut, ty, val, sp)

    def parse_if(self):
        sp = self.expect("if").span
        cond = self.parse_expr()
        tb = self.parse_block()
        eb = None
        if self.peek().kind == "else":
            self.bump()
            if self.peek().kind == "if":
                nested = self.parse_if()
                eb = {"stmts": [nested], "tail": None, "span": nested[-1]}
            else:
                eb = self.parse_block()
        return ("if", cond, tb, eb, sp)

    def parse_while(self):
        sp = self.expect("while").span
        cond = self.parse_expr()
        invs, dec = [], None
        while self.peek().kind in {"invariant", "decreases"}:
            k = self.bump().kind
            self.expect("{")
            e = self.parse_expr()
            self.expect("}")
            if k == "invariant":
                invs.append(e)
            else:
                dec = e
        body = self.parse_block()
        return ("while", cond, invs, dec, body, sp)

    def parse_expr(self):
        return self.parse_implies()

    def parse_implies(self):
        l = self.parse_or()
        if self.peek().kind == "==>":
            sp = self.bump().span
            r = self.parse_implies()
            return ("binop", sp, "==>", l, r)
        return l

    def parse_or(self):
        l = self.parse_and()
        while self.peek().kind == "||":
            sp = self.bump().span
            l = ("binop", sp, "||", l, self.parse_and())
        return l

    def parse_and(self):
        l = self.parse_cmp()
        while self.peek().kind == "&&":
            sp = self.bump().span
            l = ("binop", sp, "&&", l, self.parse_cmp())
        return l

    def parse_cmp(self):
        l = self.parse_bitor()
        while self.peek().kind in {"==", "!=", "<", "<=", ">", ">="}:
            t = self.bump()
            l = ("binop", t.span, t.kind, l, self.parse_bitor())
        return l

    def parse_bitor(self):
        l = self.parse_bitxor()
        while self.peek().kind == "|":
            sp = self.bump().span
            l = ("binop", sp, "|", l, self.parse_bitxor())
        return l

    def parse_bitxor(self):
        l = self.parse_bitand()
        while self.peek().kind == "^":
            sp = self.bump().span
            l = ("binop", sp, "^", l, self.parse_bitand())
        return l

    def parse_bitand(self):
        l = self.parse_shift()
        while self.peek().kind == "&":
            sp = self.bump().span
            l = ("binop", sp, "&", l, self.parse_shift())
        return l

    def parse_shift(self):
        l = self.parse_add()
        while self.peek().kind in {"<<", ">>"}:
            t = self.bump()
            l = ("binop", t.span, t.kind, l, self.parse_add())
        return l

    def parse_add(self):
        l = self.parse_mul()
        while self.peek().kind in {"+", "-"}:
            t = self.bump()
            l = ("binop", t.span, t.kind, l, self.parse_mul())
        return l

    def parse_mul(self):
        l = self.parse_cast()
        while self.peek().kind in {"*", "/", "%"}:
            t = self.bump()
            l = ("binop", t.span, t.kind, l, self.parse_cast())
        return l

    def parse_cast(self):
        e = self.parse_unary()
        while self.peek().kind == "as":
            sp = self.bump().span
            ty = self.parse_type()
            e = ("cast", sp, e, ty)
        return e

    def parse_unary(self):
        if self.peek().kind in {"!", "-", "&"}:
            t = self.bump()
            return ("unary", t.span, t.kind, self.parse_unary())
        return self.parse_postfix()

    def parse_postfix(self):
        e = self.parse_primary()
        while True:
            if self.peek().kind == "[":
                sp = self.bump().span
                idx = self.parse_expr()
                self.expect("]")
                e = ("index", sp, e, idx)
            elif self.peek().kind == ".":
                sp = self.bump().span
                fld = self.expect("IDENT").val
                if self.peek().kind == "(":
                    args = self.parse_args()
                    e = ("method", sp, e, fld, args)
                else:
                    e = ("field", sp, e, fld)
            else:
                break
        return e

    def parse_args(self):
        self.expect("(")
        args = []
        while self.peek().kind not in {")", "EOF"}:
            args.append(self.parse_expr())
            if self.peek().kind == ",":
                self.bump()
            else:
                break
        self.expect(")")
        return args

    def parse_primary(self):
        t = self.bump()
        sp = t.span
        if t.kind == "INT":
            return ("int", sp, t.val)
        if t.kind == "true":
            return ("bool", sp, True)
        if t.kind == "false":
            return ("bool", sp, False)
        if t.kind == "BYTES":
            return ("bytes", sp, t.val)
        if t.kind == "(":
            inner = self.parse_expr()
            self.expect(")")
            return inner
        if t.kind == "[":
            els = []
            if self.peek().kind != "]":
                first = self.parse_expr()
                if self.peek().kind == ";":
                    self.bump()
                    cnt = self.expect("INT").val
                    self.expect("]")
                    return ("array_rep", sp, first, cnt)
                els.append(first)
                while self.peek().kind == ",":
                    self.bump()
                    if self.peek().kind == "]":
                        break
                    els.append(self.parse_expr())
            self.expect("]")
            return ("array", sp, els)
        if t.kind == "IDENT":
            name = t.val
            if name == "old" and self.peek().kind == "(":
                self.bump()
                inner = self.parse_expr()
                self.expect(")")
                return ("old", sp, inner)
            if self.peek().kind == "(":
                return ("call", sp, name, self.parse_args())
            if self.peek().kind == "{" and name[:1].isupper() and self.peek(1).kind == "IDENT":
                self.bump()
                fs = []
                while self.peek().kind not in {"}", "EOF"}:
                    fn = self.expect("IDENT").val
                    self.expect(":")
                    fv = self.parse_expr()
                    fs.append((fn, fv))
                    if self.peek().kind == ",":
                        self.bump()
                    else:
                        break
                self.expect("}")
                return ("record_lit", sp, name, fs)
            return ("var", sp, name)
        raise MsError("syntax", f"unexpected token `{t.kind}` in expression", sp)


# ---------------------------------------------------------------------------
# 2. Type, Linear/Move & Capability Checker (mirrors ms-types)
# ---------------------------------------------------------------------------

BUILTIN_CAPS = {
    "buf_new": set(),
    "len": set(),
    "stdin_bytes": {"stdin"},
    "stdin_read_byte": {"stdin"},
    "stdout_write": {"stdout"},
    "stdout_write_byte": {"stdout"},
    "print_u64": {"stdout"},
    "clock_now": {"clock"},
    "audit_event": {"audit"},
}


def check_program(prog: Dict[str, Any]) -> None:
    rec_map = {r["name"]: r for r in prog["records"]}
    const_map = {c["name"]: c["ty"] for c in prog["consts"]}
    fn_map = {f["name"]: f for f in prog["fns"]}

    def is_copy(ty: Any) -> bool:
        if ty in {"()", "bool", "bytes"} or ty in INT_BOUNDS:
            return True
        if ty == "buf":
            return False
        if isinstance(ty, tuple) and ty[0] == "array":
            return is_copy(ty[1])
        if ty in rec_map:
            r = rec_map[ty]
            return (not r["is_linear"]) and all(is_copy(ft) for _, ft in r["fields"])
        return False

    def is_strictly_linear(ty: Any) -> bool:
        return isinstance(ty, str) and ty in rec_map and rec_map[ty]["is_linear"]

    def is_place_expr(e) -> bool:
        k = e[0]
        if k in {"var", "old"}:
            return True
        if k == "field":
            return is_place_expr(e[2])
        if k == "unary" and e[2] == "&":
            return is_place_expr(e[3])
        return False

    def check_expr(e, env, state, allowed_caps, ro: bool, ret_ty, allow_res: bool, in_loop: bool, expected: Any = None, in_spec: bool = False) -> Any:
        kind = e[0]
        sp = e[1]
        if kind == "int":
            if expected in INT_BOUNDS:
                lo, hi = INT_BOUNDS[expected]
                if not (lo <= e[2] <= hi):
                    raise MsError("type", f"integer literal `{e[2]}` out of range for `{expected}`", sp)
                return expected
            return "u64" if e[2] >= 0 else "i64"
        if kind == "bool":
            return "bool"
        if kind == "bytes":
            return "bytes"
        if kind == "array":
            els = e[2]
            if not els:
                return expected if (isinstance(expected, tuple) and expected[0] == "array" and expected[2] == 0) else ("array", "u8", 0)
            inner_exp = expected[1] if (isinstance(expected, tuple) and expected[0] == "array") else None
            t0 = check_expr(els[0], env, state, allowed_caps, ro, ret_ty, allow_res, in_loop, inner_exp, in_spec)
            for el in els[1:]:
                check_expr(el, env, state, allowed_caps, ro, ret_ty, allow_res, in_loop, t0, in_spec)
            return ("array", t0, len(els))
        if kind == "array_rep":
            inner_exp = expected[1] if (isinstance(expected, tuple) and expected[0] == "array") else None
            t0 = check_expr(e[2], env, state, allowed_caps, ro, ret_ty, allow_res, in_loop, inner_exp, in_spec)
            return ("array", t0, e[3])
        if kind == "var":
            nm = e[2]
            if nm == "result" and allow_res:
                return ret_ty
            if nm in const_map:
                return const_map[nm]
            if nm not in env:
                raise MsError("type", f"undefined identifier `{nm}`", sp)
            st = state[nm]
            if st != "owned":
                raise MsError("move", f"use of already moved or partially moved variable `{nm}`", sp)
            ty = env[nm][0]
            if not ro and not is_copy(ty):
                if in_loop:
                    raise MsError("move", f"cannot move non-Copy variable `{nm}` inside `while` loop", sp)
                state[nm] = "moved"
            return ty
        if kind == "old":
            return check_expr(e[2], env, state, allowed_caps, True, ret_ty, allow_res, in_loop, expected, True)
        if kind == "unary":
            op, inner = e[2], e[3]
            if op == "&":
                if inner[0] != "var":
                    raise MsError("type", "`&` borrow must target a variable", sp)
                vn = inner[2]
                if vn not in env:
                    raise MsError("type", f"undefined variable `{vn}`", sp)
                if state[vn] != "owned":
                    raise MsError("move", f"cannot borrow moved variable `{vn}`", sp)
                return "bytes"
            return check_expr(inner, env, state, allowed_caps, ro, ret_ty, allow_res, in_loop, expected, in_spec)
        if kind == "binop":
            _, _, op, l, r = e
            is_cmp = op in {"==", "!=", "<", "<=", ">", ">="}
            is_bool = op in {"&&", "||", "==>"}
            lhint = "bool" if is_bool else (None if is_cmp else expected)
            lt = check_expr(l, env, state, allowed_caps, ro, ret_ty, allow_res, in_loop, lhint, in_spec)
            rt = check_expr(r, env, state, allowed_caps, ro, ret_ty, allow_res, in_loop, lt, in_spec)
            if is_bool:
                if lt != "bool" or rt != "bool":
                    raise MsError("type", f"logical `{op}` requires `bool`, got `{lt}` and `{rt}`", sp)
                return "bool"
            if is_cmp:
                if lt != rt:
                    raise MsError("type", f"comparison requires matching types, got `{lt}` and `{rt}`", sp)
                return "bool"
            if lt not in INT_BOUNDS or lt != rt:
                raise MsError("type", f"arithmetic `{op}` requires matching integer types, got `{lt}` and `{rt}`", sp)
            return lt
        if kind == "cast":
            check_expr(e[2], env, state, allowed_caps, ro, ret_ty, allow_res, in_loop, None, in_spec)
            return e[3]
        if kind == "index":
            base_ro = in_spec or is_place_expr(e[2])
            bt = check_expr(e[2], env, state, allowed_caps, base_ro, ret_ty, allow_res, in_loop, None, in_spec)
            check_expr(e[3], env, state, allowed_caps, ro, ret_ty, allow_res, in_loop, "u64", in_spec)
            if bt in {"bytes", "buf"}:
                return "u8"
            if isinstance(bt, tuple) and bt[0] == "array":
                return bt[1]
            raise MsError("type", f"cannot index `{bt}`", sp)
        if kind == "field":
            base_place = is_place_expr(e[2])
            bt = check_expr(e[2], env, state, allowed_caps, in_spec or base_place, ret_ty, allow_res, in_loop, None, in_spec)
            if not in_spec and not base_place and is_strictly_linear(bt):
                raise MsError("move", f"linear temporary `{bt}` dropped by direct field access; bind and unpack it first", sp)
            if bt not in rec_map:
                raise MsError("type", f"field `{e[3]}` on non-record `{bt}`", sp)
            for fn, ft in rec_map[bt]["fields"]:
                if fn == e[3]:
                    return ft
            raise MsError("type", f"unknown field `{e[3]}` on `{bt}`", sp)
        if kind == "record_lit":
            rn, fs = e[2], e[3]
            if rn not in rec_map:
                raise MsError("type", f"unknown record `{rn}`", sp)
            fmap = dict(rec_map[rn]["fields"])
            for fn, fv in fs:
                check_expr(fv, env, state, allowed_caps, ro, ret_ty, allow_res, in_loop, fmap.get(fn), in_spec)
            return rn
        if kind == "call":
            callee, args = e[2], e[3]
            if callee == "len":
                arg_ro = in_spec or (bool(args) and is_place_expr(args[0]))
                for a in args:
                    check_expr(a, env, state, allowed_caps, arg_ro, ret_ty, allow_res, in_loop, None, in_spec)
                return "u64"
            if callee in BUILTIN_CAPS:
                for a in args:
                    check_expr(a, env, state, allowed_caps, ro, ret_ty, allow_res, in_loop, None, in_spec)
                missing = BUILTIN_CAPS[callee] - allowed_caps
                if not in_spec and missing:
                    raise MsError("capability", f"calling `{callee}` requires `{sorted(missing)}` not in caller `uses`", sp)
                return {"buf_new": "buf", "stdin_bytes": "buf", "stdin_read_byte": "i64", "clock_now": "u64"}.get(callee, "()")
            if callee not in fn_map:
                raise MsError("type", f"undefined function `{callee}`", sp)
            tf = fn_map[callee]
            for idx, a in enumerate(args):
                pt = tf["params"][idx][2] if idx < len(tf["params"]) else None
                check_expr(a, env, state, allowed_caps, ro, ret_ty, allow_res, in_loop, pt, in_spec)
            missing = tf["uses"] - allowed_caps
            if not in_spec and missing:
                raise MsError("capability", f"calling `{callee}` requires `{sorted(missing)}` not in caller `uses`", sp)
            return tf["ret_ty"]
        if kind == "method":
            recv, m, args = e[2], e[3], e[4]
            if m == "push":
                if recv[0] != "var" or recv[2] not in env:
                    raise MsError("type", "`.push()` requires mutable `buf` variable", sp)
                if not env[recv[2]][1]:
                    raise MsError("type", f"cannot mutate immutable `{recv[2]}`", sp)
                for a in args:
                    check_expr(a, env, state, allowed_caps, ro, ret_ty, allow_res, in_loop, "u8", in_spec)
                return "()"
            recv_ro = in_spec or is_place_expr(recv)
            rt = check_expr(recv, env, state, allowed_caps, recv_ro, ret_ty, allow_res, in_loop, None, in_spec)
            return "u64" if m == "len" else "bytes"
        return "()"

    def block_returns(blk) -> bool:
        for s in blk["stmts"]:
            if s[0] == "return":
                return True
            if s[0] == "if" and s[3] is not None and block_returns(s[2]) and block_returns(s[3]):
                return True
        return False

    def check_block(blk, env, state, allowed_caps, ret_ty, in_loop: bool):
        entry_keys = set(env.keys())
        for s in blk["stmts"]:
            sk = s[0]
            if sk == "let":
                _, nm, is_mut, ty, val, sp = s
                vt = check_expr(val, env, state, allowed_caps, False, ret_ty, False, in_loop, ty, False)
                if ty is not None and vt != ty:
                    raise MsError("type", f"let `{nm}` expected `{ty}`, got `{vt}`", sp)
                final_ty = ty if ty is not None else vt
                if nm in env and is_strictly_linear(env[nm][0]) and state[nm] == "owned":
                    raise MsError("move", f"shadowing unconsumed linear variable `{nm}`", sp)
                env[nm] = (final_ty, is_mut)
                state[nm] = "owned"
            elif sk == "unpack":
                _, rec, flds, val, sp = s
                vt = check_expr(val, env, state, allowed_caps, False, ret_ty, False, in_loop)
                if vt != rec:
                    raise MsError("type", f"unpack expected `{rec}`, got `{vt}`", sp)
                if rec not in rec_map:
                    raise MsError("type", f"unknown record `{rec}`", sp)
                fdict = dict(rec_map[rec]["fields"])
                for fnm in flds:
                    if fnm not in fdict:
                        raise MsError("type", f"record `{rec}` has no field `{fnm}`", sp)
                    env[fnm] = (fdict[fnm], False)
                    state[fnm] = "owned"
            elif sk == "assign":
                _, tgt, op, val, sp = s
                vn = tgt[1]
                if vn not in env:
                    raise MsError("type", f"undefined variable `{vn}`", sp)
                if not env[vn][1]:
                    raise MsError("type", f"cannot assign to immutable `{vn}`", sp)
                check_expr(val, env, state, allowed_caps, False, ret_ty, False, in_loop, env[vn][0] if tgt[0] == "var" else None, False)
                if tgt[0] == "var":
                    if is_strictly_linear(env[vn][0]) and state[vn] == "owned":
                        raise MsError("move", f"overwriting unconsumed linear `{vn}`", sp)
                    state[vn] = "owned"
            elif sk == "if":
                _, cond, tb, eb, sp = s
                check_expr(cond, env, state, allowed_caps, False, ret_ty, False, in_loop)
                pre_st = dict(state)
                check_block(tb, dict(env), state, allowed_caps, ret_ty, in_loop)
                t_st, t_ret = dict(state), block_returns(tb)
                state.clear()
                state.update(pre_st)
                e_ret = False
                if eb is not None:
                    check_block(eb, dict(env), state, allowed_caps, ret_ty, in_loop)
                    e_ret = block_returns(eb)
                e_st = dict(state)
                for k in list(pre_st.keys()):
                    ts, es = t_st.get(k, pre_st[k]), e_st.get(k, pre_st[k])
                    if t_ret and e_ret:
                        state[k] = "moved"
                    elif t_ret:
                        state[k] = es
                    elif e_ret:
                        state[k] = ts
                    elif ts == es:
                        state[k] = ts
                    else:
                        if is_strictly_linear(env[k][0]):
                            raise MsError("move", f"linear `{k}` moved on only one branch of `if`", sp)
                        state[k] = "partial"
            elif sk == "while":
                _, cond, invs, dec, body, sp = s
                check_expr(cond, env, state, allowed_caps, False, ret_ty, False, in_loop, "bool", False)
                for inv in invs:
                    check_expr(inv, env, state, allowed_caps, True, ret_ty, False, True, "bool", True)
                if dec is not None:
                    check_expr(dec, env, state, allowed_caps, True, ret_ty, False, True, None, True)
                check_block(body, dict(env), state, allowed_caps, ret_ty, True)
            elif sk == "return":
                _, val, sp = s
                if val is not None:
                    vt = check_expr(val, env, state, allowed_caps, False, ret_ty, False, in_loop, ret_ty, False)
                    if vt != ret_ty:
                        raise MsError("type", f"`return` expected `{ret_ty}`, got `{vt}`", sp)
                for k in env:
                    if is_strictly_linear(env[k][0]) and state[k] == "owned":
                        raise MsError("move", f"linear `{k}` unconsumed before `return`", sp)
            elif sk == "assert":
                check_expr(s[1], env, state, allowed_caps, True, ret_ty, False, in_loop, "bool", False)
            elif sk == "expr":
                check_expr(s[1], env, state, allowed_caps, False, ret_ty, False, in_loop, None, False)
        if blk["tail"] is not None:
            check_expr(blk["tail"], env, state, allowed_caps, False, ret_ty, False, in_loop, ret_ty, False)
        for k in list(env.keys()):
            if k not in entry_keys and is_strictly_linear(env[k][0]) and state.get(k) == "owned":
                raise MsError("move", f"linear `{k}` dropped unconsumed at scope end", blk["span"])

    for f in prog["fns"]:
        env = {pn: (pt, pm) for pn, pm, pt in f["params"]}
        st = {pn: "owned" for pn, _, _ in f["params"]}
        for req in f["requires"]:
            check_expr(req, env, st, f["uses"], True, f["ret_ty"], False, False, "bool", True)
        for ens in f["ensures"]:
            check_expr(ens, env, st, f["uses"], True, f["ret_ty"], True, False, "bool", True)
        check_block(f["body"], env, st, f["uses"], f["ret_ty"], False)
        for k, (ty, _) in env.items():
            if is_strictly_linear(ty) and st.get(k) == "owned":
                raise MsError("move", f"linear variable `{k}` dropped unconsumed in `{f['name']}`", f["span"])

    all_caps = set(CAPS)
    for t in prog["tests"]:
        env, st = {}, {}
        check_block(t["body"], env, st, all_caps, "()", False)


# ---------------------------------------------------------------------------
# 3. Path-Sensitive Interval + DBM + Affine Verifier (mirrors ms-prover)
# ---------------------------------------------------------------------------

class Interval:
    __slots__ = ("lo", "hi")

    def __init__(self, lo: int, hi: int):
        self.lo = lo
        self.hi = hi

    @staticmethod
    def for_ty(ty: Any) -> "Interval":
        if ty in INT_BOUNDS:
            lo, hi = INT_BOUNDS[ty]
            return Interval(lo, hi)
        if ty == "bool":
            return Interval(0, 1)
        return Interval(0, INT_BOUNDS["u64"][1])

    def fits_in(self, ty: Any) -> bool:
        if ty in INT_BOUNDS:
            lo, hi = INT_BOUNDS[ty]
            return self.lo >= lo and self.hi <= hi
        return True

    def intersect(self, other: "Interval") -> Optional["Interval"]:
        lo, hi = max(self.lo, other.lo), min(self.hi, other.hi)
        return Interval(lo, hi) if lo <= hi else None

    def join(self, other: "Interval") -> "Interval":
        return Interval(min(self.lo, other.lo), max(self.hi, other.hi))


class Affine:
    __slots__ = ("terms", "lo", "hi")

    def __init__(self, terms: Dict[str, int], lo: int, hi: int):
        self.terms = {k: v for k, v in terms.items() if v != 0}
        self.lo = lo
        self.hi = hi

    @staticmethod
    def const(lo: int, hi: Optional[int] = None) -> "Affine":
        return Affine({}, lo, lo if hi is None else hi)

    @staticmethod
    def var(name: str) -> "Affine":
        return Affine({name: 1}, 0, 0)

    def add(self, o: "Affine") -> "Affine":
        t = dict(self.terms)
        for k, v in o.terms.items():
            nv = t.get(k, 0) + v
            if nv == 0:
                t.pop(k, None)
            else:
                t[k] = nv
        return Affine(t, self.lo + o.lo, self.hi + o.hi)

    def scale(self, c: int) -> "Affine":
        if c == 0:
            return Affine({}, 0, 0)
        lo, hi = self.lo * c, self.hi * c
        if c < 0:
            lo, hi = hi, lo
        return Affine({k: v * c for k, v in self.terms.items()}, lo, hi)

    def sub(self, o: "Affine") -> "Affine":
        return self.add(o.scale(-1))


class AbsState:
    def __init__(self):
        self.iv: Dict[str, Interval] = {}
        self.diffs: Dict[Tuple[str, str], int] = {}
        self.types: Dict[str, Any] = {}
        self.sym: Dict[str, Affine] = {}
        self.lcs: List[Affine] = []

    def clone(self) -> "AbsState":
        s = AbsState()
        s.iv = {k: Interval(v.lo, v.hi) for k, v in self.iv.items()}
        s.diffs = dict(self.diffs)
        s.types = dict(self.types)
        s.sym = {k: Affine(dict(v.terms), v.lo, v.hi) for k, v in self.sym.items()}
        s.lcs = [Affine(dict(c.terms), c.lo, c.hi) for c in self.lcs]
        return s

    def set_iv(self, k: str, iv: Interval) -> bool:
        if k in self.iv:
            tight = self.iv[k].intersect(iv)
            if tight is None:
                return False
            self.iv[k] = tight
        else:
            self.iv[k] = iv
        return True

    def assign(self, k: str, form: Affine, iv: Interval) -> None:
        self.iv[k] = iv
        self.sym[k] = form
        for pair in [p for p in self.diffs if p[0] == k or p[1] == k]:
            del self.diffs[pair]

    def shift(self, k: str, d: int) -> None:
        if k in self.iv:
            c = self.iv[k]
            self.iv[k] = Interval(c.lo + d, c.hi + d)
        cur_sym = self.sym.get(k, Affine.var(k))
        self.sym[k] = cur_sym.add(Affine.const(d))
        for a, b in list(self.diffs.keys()):
            if a == k and b == k:
                continue
            if a == k:
                self.diffs[(a, b)] += d
            elif b == k:
                self.diffs[(a, b)] -= d

    def add_diff(self, a: str, b: str, c: int) -> bool:
        if a == b:
            return c >= 0
        if (a, b) in self.diffs and c >= self.diffs[(a, b)]:
            return True
        self.diffs[(a, b)] = c
        return self.closure()

    def closure(self) -> bool:
        nodes = sorted({x for pair in self.diffs for x in pair})
        for _ in range(3):
            changed = False
            for (a, b), c in list(self.diffs.items()):
                if b in self.iv:
                    hi = self.iv[b].hi + c
                    cur = self.iv.get(a, Interval(-(1 << 63), (1 << 64) - 1))
                    nxt = cur.intersect(Interval(cur.lo, hi))
                    if nxt is None:
                        return False
                    if (nxt.lo, nxt.hi) != (cur.lo, cur.hi):
                        self.iv[a] = nxt
                        changed = True
                if a in self.iv:
                    lo = self.iv[a].lo - c
                    cur = self.iv.get(b, Interval(-(1 << 63), (1 << 64) - 1))
                    nxt = cur.intersect(Interval(lo, cur.hi))
                    if nxt is None:
                        return False
                    if (nxt.lo, nxt.hi) != (cur.lo, cur.hi):
                        self.iv[b] = nxt
                        changed = True
            if len(nodes) <= 48:
                for k in nodes:
                    for i in nodes:
                        if (i, k) not in self.diffs:
                            continue
                        ik = self.diffs[(i, k)]
                        for j in nodes:
                            if (k, j) not in self.diffs:
                                continue
                            s = ik + self.diffs[(k, j)]
                            if i == j:
                                if s < 0:
                                    return False
                                continue
                            if (i, j) not in self.diffs or s < self.diffs[(i, j)]:
                                self.diffs[(i, j)] = s
                                changed = True
            if not changed:
                break
        return True

    def join(self, other: "AbsState") -> "AbsState":
        out = AbsState()
        for k, v in self.iv.items():
            if k in other.iv:
                out.iv[k] = v.join(other.iv[k])
        for p, c1 in self.diffs.items():
            if p in other.diffs:
                out.diffs[p] = max(c1, other.diffs[p])
        for k, s1 in self.sym.items():
            if k in other.sym and s1.terms == other.sym[k].terms:
                out.sym[k] = Affine(dict(s1.terms), min(s1.lo, other.sym[k].lo), max(s1.hi, other.sym[k].hi))
        for c1 in self.lcs:
            if any(c1.terms == c2.terms and c1.lo == c2.lo and c1.hi == c2.hi for c2 in other.lcs):
                out.lcs.append(Affine(dict(c1.terms), c1.lo, c1.hi))
        out.types = dict(self.types)
        return out


def as_key(e) -> Optional[str]:
    k = e[0]
    if k == "var":
        return e[2]
    if k == "old":
        ik = as_key(e[2])
        return f"old#{ik}" if ik else None
    if k == "field":
        bk = as_key(e[2])
        return f"{bk}.{e[3]}" if bk else None
    if k == "call" and e[2] == "len":
        ak = as_key(e[3][0])
        return f"len#{ak}" if ak else None
    if k == "method" and e[3] == "len":
        ak = as_key(e[2])
        return f"len#{ak}" if ak else None
    if k == "unary" and e[2] == "&":
        return as_key(e[3])
    if k == "cast":
        return as_key(e[2])
    return None


def as_linear(e, consts: Dict[str, int]) -> Optional[Tuple[Optional[str], int]]:
    k = e[0]
    if k == "int":
        return (None, e[2])
    if k == "var":
        if e[2] in consts:
            return (None, consts[e[2]])
        return (e[2], 0)
    if k == "binop" and e[2] in {"+", "-"}:
        ll = as_linear(e[3], consts)
        lr = as_linear(e[4], consts)
        if ll and lr:
            if e[2] == "+":
                if ll[0] is not None and lr[0] is None:
                    return (ll[0], ll[1] + lr[1])
                if lr[0] is not None and ll[0] is None:
                    return (lr[0], ll[1] + lr[1])
                if ll[0] is None and lr[0] is None:
                    return (None, ll[1] + lr[1])
            else:
                if lr[0] is None:
                    return (ll[0], ll[1] - lr[1])
    ak = as_key(e)
    return (ak, 0) if ak else None


def verify_program(prog: Dict[str, Any]) -> List[Tuple[str, str, str]]:
    consts: Dict[str, int] = {}
    recs = {r["name"]: r for r in prog["records"]}
    fns = {f["name"]: f for f in prog["fns"]}
    goals: List[Tuple[str, str, str]] = []

    def affine_ub(st: AbsState, f: Affine, depth: int = 2) -> Optional[int]:
        if not f.terms:
            return f.hi
        best: Optional[int] = None

        def consider(v: int):
            nonlocal best
            best = v if best is None else min(best, v)

        for lc in st.lcs:
            if lc.terms == f.terms:
                consider(f.hi - lc.lo)
            if depth > 0:
                for pivot_var, fc in f.terms.items():
                    if pivot_var in lc.terms and lc.terms[pivot_var] * fc > 0:
                        lcc = lc.terms[pivot_var]
                        g = math.gcd(abs(fc), abs(lcc))
                        sf_scale, slc_scale = abs(lcc) // g, abs(fc) // g
                        res = f.scale(sf_scale).sub(lc.scale(slc_scale))
                        if len(res.terms) <= len(f.terms) and res.terms != f.terms:
                            sub_ub = affine_ub(st, res, depth - 1)
                            if sub_ub is not None and sf_scale > 0:
                                consider(int(sub_ub // sf_scale))

        if len(f.terms) == 2:
            items = list(f.terms.items())
            (k1, c1), (k2, c2) = items
            if c1 == 1 and c2 == -1 and (k1, k2) in st.diffs:
                consider(f.hi + st.diffs[(k1, k2)])
            elif c1 == -1 and c2 == 1 and (k2, k1) in st.diffs:
                consider(f.hi + st.diffs[(k2, k1)])

        uh = f.hi
        uok = True
        for var, coeff in f.terms.items():
            if var not in st.iv:
                uok = False
                break
            iv = st.iv[var]
            uh += (iv.hi * coeff) if coeff >= 0 else (iv.lo * coeff)
        if uok:
            consider(uh)
        return best

    def eval_aff(st: AbsState, e) -> Affine:
        ak = as_key(e)
        if ak:
            if ak in consts:
                return Affine.const(consts[ak])
            return st.sym.get(ak, Affine.var(ak))
        k = e[0]
        if k == "int":
            return Affine.const(e[2])
        if k == "bool":
            return Affine.const(1 if e[2] else 0)
        if k == "cast":
            return eval_aff(st, e[2])
        if k == "binop":
            op, l, r = e[2], e[3], e[4]
            if op == "+":
                return eval_aff(st, l).add(eval_aff(st, r))
            if op == "-":
                return eval_aff(st, l).sub(eval_aff(st, r))
            if op == "*":
                liv, riv = eval_iv(st, l, consts), eval_iv(st, r, consts)
                if liv and liv.lo == liv.hi:
                    return eval_aff(st, r).scale(liv.lo)
                if riv and riv.lo == riv.hi:
                    return eval_aff(st, l).scale(riv.lo)
        iv = eval_iv(st, e, consts) or Interval(0, INT_BOUNDS["u64"][1])
        return Affine.const(iv.lo, iv.hi)

    def eval_iv(st: AbsState, e, cvals: Dict[str, int], cur_ty: Any = "u64") -> Optional[Interval]:
        ak = as_key(e)
        if ak:
            if ak in cvals:
                return Interval(cvals[ak], cvals[ak])
            if ak in st.iv:
                return st.iv[ak]
        k = e[0]
        if k == "int":
            return Interval(e[2], e[2])
        if k == "bool":
            return Interval(1 if e[2] else 0, 1 if e[2] else 0)
        if k == "bytes":
            return Interval(0, INT_BOUNDS["u64"][1])
        if k == "call" and e[2] == "len":
            arg = e[3][0]
            if arg[0] == "bytes":
                return Interval(len(arg[2]), len(arg[2]))
            if arg[0] == "array":
                return Interval(len(arg[2]), len(arg[2]))
            if arg[0] == "array_rep":
                return Interval(arg[3], arg[3])
            if arg[0] == "call" and arg[2] == "buf_new":
                return Interval(0, 0)
            ak2 = as_key(arg)
            if ak2 and f"len#{ak2}" in st.iv:
                return st.iv[f"len#{ak2}"]
            return Interval(0, INT_BOUNDS["u64"][1])
        if k == "method" and e[3] == "len":
            ak2 = as_key(e[2])
            if ak2 and f"len#{ak2}" in st.iv:
                return st.iv[f"len#{ak2}"]
            return Interval(0, INT_BOUNDS["u64"][1])
        if k == "cast":
            return eval_iv(st, e[2], cvals, e[3]) or Interval.for_ty(e[3])
        if k == "index":
            return Interval(0, 255)
        if k == "unary":
            if e[2] == "-":
                iv = eval_iv(st, e[3], cvals)
                return Interval(-iv.hi, -iv.lo) if iv else None
            if e[2] == "!":
                iv = eval_iv(st, e[3], cvals)
                return Interval(1 if iv.hi == 0 else 0, 1 if iv.lo == 0 else 0) if iv else Interval(0, 1)
            return Interval.for_ty(cur_ty)
        if k == "binop":
            _, sp, op, l, r = e
            liv, riv = eval_iv(st, l, cvals), eval_iv(st, r, cvals)
            if liv is None or riv is None:
                return None
            if op == "+":
                res = Interval(liv.lo + riv.lo, liv.hi + riv.hi)
                aff = eval_aff(st, l).add(eval_aff(st, r))
                ub = affine_ub(st, aff)
                if ub is not None:
                    res = res.intersect(Interval(res.lo, ub))
                return res
            if op == "-":
                res = Interval(liv.lo - riv.hi, liv.hi - riv.lo)
                kl, kr = as_linear(l, cvals), as_linear(r, cvals)
                if kl and kr and kl[0] and kr[0]:
                    delta = kl[1] - kr[1]
                    if (kl[0], kr[0]) in st.diffs:
                        res = res.intersect(Interval(res.lo, st.diffs[(kl[0], kr[0])] + delta)) if res else None
                    if res and (kr[0], kl[0]) in st.diffs:
                        res = res.intersect(Interval(-st.diffs[(kr[0], kl[0])] + delta, res.hi))
                if res:
                    aff = eval_aff(st, l).sub(eval_aff(st, r))
                    ub = affine_ub(st, aff)
                    if ub is not None:
                        res = res.intersect(Interval(res.lo, ub))
                    nub = affine_ub(st, aff.scale(-1))
                    if nub is not None and res:
                        res = res.intersect(Interval(-nub, res.hi))
                return res
            if op == "*":
                ps = [liv.lo * riv.lo, liv.lo * riv.hi, liv.hi * riv.lo, liv.hi * riv.hi]
                return Interval(min(ps), max(ps))
            if op == "/":
                if riv.lo <= 0 <= riv.hi:
                    return None
                qs = [int(a // b) for a in (liv.lo, liv.hi) for b in (riv.lo, riv.hi)]
                return Interval(min(qs), max(qs))
            if op == "%":
                if riv.lo <= 0 <= riv.hi:
                    return None
                if liv.lo >= 0 and riv.lo > 0:
                    return Interval(0, min(riv.hi - 1, liv.hi))
                am = max(abs(riv.lo), abs(riv.hi)) - 1
                return Interval(-am, am)
            if op == "&":
                if liv.lo >= 0 and riv.lo >= 0:
                    return Interval(0, min(liv.hi, riv.hi))
                return Interval.for_ty("i64")
            if op == "|":
                if liv.lo >= 0 and riv.lo >= 0:
                    top = 1
                    mx = max(liv.hi, riv.hi)
                    while top < mx and top < (1 << 63):
                        top = (top << 1) | 1
                    return Interval(min(max(liv.lo, riv.lo), top), top if mx > 0 else 0)
                return Interval.for_ty("i64")
            if op == "<<":
                if riv.lo < 0 or riv.hi >= 64 or liv.lo < 0:
                    return None
                return Interval(liv.lo << riv.lo, liv.hi << riv.hi)
            if op == ">>":
                if riv.lo < 0 or riv.hi >= 64 or liv.lo < 0:
                    return None
                return Interval(liv.lo >> riv.hi, liv.hi >> riv.lo)
            ct = refine(st, e, True) is not None
            cf = refine(st, e, False) is not None
            if ct and not cf:
                return Interval(1, 1)
            if cf and not ct:
                return Interval(0, 0)
            if ct and cf:
                return Interval(0, 1)
            return None
        return Interval.for_ty(cur_ty)

    def refine(st: AbsState, e, truth: bool) -> Optional[AbsState]:
        k = e[0]
        if k == "bool":
            return st.clone() if e[2] == truth else None
        if k == "unary" and e[2] == "!":
            return refine(st, e[3], not truth)
        if k in {"var", "field", "old"}:
            ak = as_key(e)
            if ak:
                nx = st.clone()
                iv = Interval(1, 1) if truth else Interval(0, 0)
                return nx if (nx.set_iv(ak, iv) and nx.closure()) else None
            return st.clone()
        if k == "binop":
            _, sp, op, l, r = e
            if op == "&&":
                if truth:
                    s1 = refine(st, l, True)
                    return refine(s1, r, True) if s1 else None
                f1, f2 = refine(st, l, False), refine(st, r, False)
                if f1 and f2:
                    return f1.join(f2)
                return f1 or f2
            if op == "||":
                if truth:
                    t1, t2 = refine(st, l, True), refine(st, r, True)
                    if t1 and t2:
                        return t1.join(t2)
                    return t1 or t2
                s1 = refine(st, l, False)
                return refine(s1, r, False) if s1 else None
            if op == "==>":
                return refine(st, ("binop", sp, "||", ("unary", sp, "!", l), r), truth)
            if op in {"<", "<=", ">", ">=", "==", "!="}:
                eff = op if truth else {"<": ">=", "<=": ">", ">": "<=", ">=": "<", "==": "!=", "!=": "=="}[op]
                return refine_cmp(st, eff, l, r)
        return st.clone()

    def refine_cmp(st: AbsState, op: str, l, r) -> Optional[AbsState]:
        nx = st.clone()
        liv, riv = eval_iv(nx, l, consts), eval_iv(nx, r, consts)
        if liv is None or riv is None:
            return None
        if op == "<" and liv.lo >= riv.hi:
            return None
        if op == "<=" and liv.lo > riv.hi:
            return None
        if op == ">" and liv.hi <= riv.lo:
            return None
        if op == ">=" and liv.hi < riv.lo:
            return None
        if op == "==" and liv.intersect(riv) is None:
            return None
        if op == "!=" and liv.lo == liv.hi == riv.lo == riv.hi:
            return None

        diff = eval_aff(nx, l).sub(eval_aff(nx, r))
        if op == "<=":
            ub_neg = affine_ub(nx, diff.scale(-1))
            if ub_neg is not None and ub_neg < 0:
                return None
            nx.lcs.append(diff)
        elif op == "<":
            ub_neg = affine_ub(nx, diff.scale(-1))
            if ub_neg is not None and ub_neg <= 0:
                return None
            nx.lcs.append(diff.add(Affine.const(1)))
        elif op == ">=":
            ub_d = affine_ub(nx, diff)
            if ub_d is not None and ub_d < 0:
                return None
            nx.lcs.append(diff.scale(-1))
        elif op == ">":
            ub_d = affine_ub(nx, diff)
            if ub_d is not None and ub_d <= 0:
                return None
            nx.lcs.append(diff.scale(-1).add(Affine.const(1)))
        elif op == "==":
            ub1, ub2 = affine_ub(nx, diff), affine_ub(nx, diff.scale(-1))
            if (ub1 is not None and ub1 < 0) or (ub2 is not None and ub2 < 0):
                return None
            nx.lcs.append(diff)
            nx.lcs.append(diff.scale(-1))
        elif op == "!=":
            ub1, ub2 = affine_ub(nx, diff), affine_ub(nx, diff.scale(-1))
            if ub1 == 0 and ub2 == 0:
                return None

        kl, kr = as_linear(l, consts), as_linear(r, consts)
        if kl and kl[0] and kl[1] == 0:
            a = kl[0]
            cur = nx.iv.get(a, liv)
            tight = None
            if op == "<":
                tight = Interval(cur.lo, min(cur.hi, riv.hi - 1))
            elif op == "<=":
                tight = Interval(cur.lo, min(cur.hi, riv.hi))
            elif op == ">":
                tight = Interval(max(cur.lo, riv.lo + 1), cur.hi)
            elif op == ">=":
                tight = Interval(max(cur.lo, riv.lo), cur.hi)
            elif op == "==":
                tight = cur.intersect(riv)
            elif op == "!=":
                tight = cur
            if tight is None or tight.lo > tight.hi or not nx.set_iv(a, tight):
                return None

        if kl and kr:
            (a, oa), (b, ob) = kl, kr
            if a and b:
                d = oa - ob
                if op == "<=" and not nx.add_diff(a, b, -d):
                    return None
                if op == "<" and not nx.add_diff(a, b, -d - 1):
                    return None
                if op == ">=" and not nx.add_diff(b, a, d):
                    return None
                if op == ">" and not nx.add_diff(b, a, d - 1):
                    return None
                if op == "==" and (not nx.add_diff(a, b, -d) or not nx.add_diff(b, a, d)):
                    return None
            elif a and not b:
                rhs = ob - oa
                cur = nx.iv.get(a, liv)
                bnds = {
                    "<": (cur.lo, min(cur.hi, rhs - 1)),
                    "<=": (cur.lo, min(cur.hi, rhs)),
                    ">": (max(cur.lo, rhs + 1), cur.hi),
                    ">=": (max(cur.lo, rhs), cur.hi),
                    "==": (rhs, rhs),
                    "!=": (rhs + 1, cur.hi) if cur.lo == rhs else ((cur.lo, rhs - 1) if cur.hi == rhs else (cur.lo, cur.hi)),
                }[op]
                if bnds[0] > bnds[1] or not nx.set_iv(a, Interval(*bnds)):
                    return None
                if not nx.closure():
                    return None
            elif b and not a:
                lhs = oa - ob
                cur = nx.iv.get(b, riv)
                bnds = {
                    "<": (max(cur.lo, lhs + 1), cur.hi),
                    "<=": (max(cur.lo, lhs), cur.hi),
                    ">": (cur.lo, min(cur.hi, lhs - 1)),
                    ">=": (cur.lo, min(cur.hi, lhs)),
                    "==": (lhs, lhs),
                    "!=": (lhs + 1, cur.hi) if cur.lo == lhs else ((cur.lo, lhs - 1) if cur.hi == lhs else (cur.lo, cur.hi)),
                }[op]
                if bnds[0] > bnds[1] or not nx.set_iv(b, Interval(*bnds)):
                    return None
                if not nx.closure():
                    return None
        return nx

    def prove(st: AbsState, e) -> bool:
        return refine(st, e, False) is None

    def rename_rec(e, prefix: str):
        k = e[0]
        if k == "var":
            return ("var", e[1], f"{prefix}.{e[2]}")
        if k == "unary":
            return ("unary", e[1], e[2], rename_rec(e[3], prefix))
        if k == "binop":
            return ("binop", e[1], e[2], rename_rec(e[3], prefix), rename_rec(e[4], prefix))
        if k == "cast":
            return ("cast", e[1], rename_rec(e[2], prefix), e[3])
        return e

    def subst_args(e, params, args):
        k = e[0]
        if k == "var":
            for (pn, _, _), av in zip(params, args):
                if pn == e[2]:
                    return av
            return e
        if k == "unary":
            return ("unary", e[1], e[2], subst_args(e[3], params, args))
        if k == "binop":
            return ("binop", e[1], e[2], subst_args(e[3], params, args), subst_args(e[4], params, args))
        if k == "field":
            return ("field", e[1], subst_args(e[2], params, args), e[3])
        if k == "cast":
            return ("cast", e[1], subst_args(e[2], params, args), e[3])
        if k == "call":
            return ("call", e[1], e[2], [subst_args(a, params, args) for a in e[3]])
        return e

    def collect_mutated(blk, out: Set[str]):
        for s in blk["stmts"]:
            if s[0] == "assign":
                out.add(s[1][1])
            elif s[0] == "expr" and s[1][0] == "method" and s[1][3] == "push" and s[1][2][0] == "var":
                out.add(s[1][2][2])
            elif s[0] == "if":
                collect_mutated(s[2], out)
                if s[3] is not None:
                    collect_mutated(s[3], out)
            elif s[0] == "while":
                collect_mutated(s[4], out)

    def havoc(st: AbsState, mutated: Set[str]) -> AbsState:
        out = AbsState()
        out.types = dict(st.types)

        def touches(key: str) -> bool:
            bv = key[4:] if key.startswith("len#") else key
            bv = bv.split(".")[0]
            return bv in mutated

        for k, v in st.iv.items():
            if touches(k):
                if k.startswith("len#"):
                    out.iv[k] = Interval(0, INT_BOUNDS["u64"][1])
                elif k in st.types:
                    out.iv[k] = Interval.for_ty(st.types[k])
            else:
                out.iv[k] = Interval(v.lo, v.hi)
        for (a, b), c in st.diffs.items():
            if not touches(a) and not touches(b):
                out.diffs[(a, b)] = c
        for k, fm in st.sym.items():
            if not touches(k) and not any(touches(t) for t in fm.terms):
                out.sym[k] = Affine(dict(fm.terms), fm.lo, fm.hi)
        for lc in st.lcs:
            if not any(touches(t) for t in lc.terms):
                out.lcs.append(Affine(dict(lc.terms), lc.lo, lc.hi))
        return out

    def infer_expr_ty(e, env_ty: Dict[str, Any]) -> Any:
        k = e[0]
        if k == "var":
            return env_ty.get(e[2], const_ty_of(e[2]))
        if k == "cast":
            return e[3]
        if k == "index":
            return "u8"
        if k == "binop":
            if e[2] in {"&&", "||", "==>", "==", "!=", "<", "<=", ">", ">="}:
                return "bool"
            return infer_expr_ty(e[3], env_ty)
        if k == "field":
            bt = infer_expr_ty(e[2], env_ty)
            if bt in recs:
                for fn, ft in recs[bt]["fields"]:
                    if fn == e[3]:
                        return ft
        if k == "call" and e[2] in fns:
            return fns[e[2]]["ret_ty"]
        return "u64"

    def const_ty_of(name: str):
        for c in prog["consts"]:
            if c["name"] == name:
                return c["ty"]
        return "u64"

    for c in prog["consts"]:
        iv = eval_iv(AbsState(), c["value"], consts)
        if iv and iv.lo == iv.hi:
            consts[c["name"]] = iv.lo

    for fn in prog["fns"]:
        fn_name = fn["name"]
        st = AbsState()
        for pn, _, pty in fn["params"]:
            st.types[pn] = pty
            if pty in INT_BOUNDS or pty == "bool":
                iv = Interval.for_ty(pty)
                st.iv[pn] = iv
                st.iv[f"old#{pn}"] = iv
                st.add_diff(pn, f"old#{pn}", 0)
                st.add_diff(f"old#{pn}", pn, 0)
            elif pty in {"bytes", "buf"}:
                st.iv[f"len#{pn}"] = Interval(0, INT_BOUNDS["u64"][1])
            elif isinstance(pty, tuple) and pty[0] == "array":
                st.iv[f"len#{pn}"] = Interval(pty[2], pty[2])
            elif pty in recs:
                for fld, fty in recs[pty]["fields"]:
                    if fty in INT_BOUNDS or fty == "bool":
                        iv = Interval.for_ty(fty)
                        st.iv[f"{pn}.{fld}"] = iv
                        st.types[f"{pn}.{fld}"] = fty
                        st.iv[f"old#{pn}.{fld}"] = iv
                        st.add_diff(f"{pn}.{fld}", f"old#{pn}.{fld}", 0)
                        st.add_diff(f"old#{pn}.{fld}", f"{pn}.{fld}", 0)
                for inv in recs[pty]["invariants"]:
                    nxt = refine(st, rename_rec(inv, pn), True)
                    if nxt:
                        st = nxt

        def goal(gname: str, ok: bool, detail: str, sp: Span):
            if not ok:
                raise MsError("proof", f"({fn_name}::{gname}) {detail}", sp)
            goals.append((fn_name, gname, detail))

        def verify_spec_expr(e, cur_st: AbsState, expected_ty=None):
            k, sp = e[0], e[1]
            if k == "unary":
                verify_spec_expr(e[3], cur_st, expected_ty)
                if e[2] == "-":
                    ty = expected_ty or infer_expr_ty(e[3], cur_st.types)
                    iv = eval_iv(cur_st, e, consts, ty)
                    ok = iv is not None and iv.fits_in(ty)
                    goal("arith_bounds", ok, f"- result `[{iv.lo}, {iv.hi}]` fits `{ty}`" if iv else f"- unbounded for `{ty}`", sp)
            elif k == "binop":
                op, l, r = e[2], e[3], e[4]
                verify_spec_expr(l, cur_st)
                if op in {"&&", "==>"}:
                    rst = refine(cur_st, l, True) or cur_st
                    verify_spec_expr(r, rst)
                elif op == "||":
                    rst = refine(cur_st, l, False) or cur_st
                    verify_spec_expr(r, rst)
                elif op in {"/", "%", "<<", ">>"}:
                    verify_spec_expr(r, cur_st)
                    lty = expected_ty or infer_expr_ty(l, cur_st.types)
                    if op in {"/", "%"}:
                        riv = eval_iv(cur_st, r, consts)
                        ok = riv is not None and (riv.lo > 0 or riv.hi < 0)
                        goal("nonzero_divisor", ok, f"divisor range `[{riv.lo if riv else '?'}, {riv.hi if riv else '?'}]` nonzero", sp)
                    if op in {"<<", ">>"}:
                        w = 8 if lty == "u8" else (16 if lty == "u16" else (32 if lty == "u32" else 64))
                        riv = eval_iv(cur_st, r, consts)
                        ok = riv is not None and riv.lo >= 0 and riv.hi < w
                        goal("shift_width", ok, f"shift within 0..{w}", sp)
                else:
                    verify_spec_expr(r, cur_st)
            elif k == "index":
                check_expr_proof(e, cur_st)
            elif k in {"cast", "field", "old"}:
                verify_spec_expr(e[2], cur_st)
            elif k == "call":
                for a in e[3]:
                    verify_spec_expr(a, cur_st)

        for req in fn["requires"]:
            verify_spec_expr(req, st)
            nxt = refine(st, req, True)
            if nxt is None:
                raise MsError("proof", f"({fn_name}) contradictory `requires`", req[1])
            st = nxt

        def check_expr_proof(e, cur_st: AbsState, expected_ty=None):
            k, sp = e[0], e[1]
            if k == "binop":
                op, l, r = e[2], e[3], e[4]
                if op in {"&&", "||", "==>", "<", "<=", ">", ">=", "==", "!="}:
                    sub_ty = None
                else:
                    sub_ty = expected_ty or infer_expr_ty(l, cur_st.types)
                check_expr_proof(l, cur_st, sub_ty)
                check_expr_proof(r, cur_st, sub_ty or infer_expr_ty(l, cur_st.types))
                lty = sub_ty or infer_expr_ty(l, cur_st.types)
                if op in {"+", "-", "*", "/", "%", "<<", ">>"}:
                    if op in {"/", "%"}:
                        riv = eval_iv(cur_st, r, consts)
                        ok = riv is not None and (riv.lo > 0 or riv.hi < 0)
                        goal("nonzero_divisor", ok, f"divisor range `[{riv.lo if riv else '?'}, {riv.hi if riv else '?'}]` nonzero", sp)
                    if op in {"<<", ">>"}:
                        w = 8 if lty == "u8" else (16 if lty == "u16" else (32 if lty == "u32" else 64))
                        riv = eval_iv(cur_st, r, consts)
                        ok = riv is not None and riv.lo >= 0 and riv.hi < w
                        goal("shift_width", ok, f"shift within 0..{w}", sp)
                    iv = eval_iv(cur_st, e, consts, lty)
                    ok = iv is not None and iv.fits_in(lty)
                    goal("arith_bounds", ok, f"{op} result `[{iv.lo}, {iv.hi}]` fits `{lty}`" if iv else f"{op} unbounded for `{lty}`", sp)
            elif k == "cast":
                check_expr_proof(e[2], cur_st)
                iv = eval_iv(cur_st, e[2], consts)
                ok = iv is not None and iv.fits_in(e[3])
                goal("cast_in_range", ok, f"cast `[{iv.lo}, {iv.hi}]` fits `{e[3]}`" if iv else "cast unbounded", sp)
            elif k == "index":
                check_expr_proof(e[2], cur_st)
                check_expr_proof(e[3], cur_st)
                bk = as_key(e[2])
                if bk:
                    ge0 = ("binop", sp, ">=", e[3], ("int", sp, 0))
                    ltl = ("binop", sp, "<", e[3], ("call", sp, "len", [e[2]]))
                    ok = prove(cur_st, ge0) and prove(cur_st, ltl)
                    goal("in_bounds", ok, f"index into `{bk}` proved < len({bk})", sp)
            elif k == "record_lit":
                rn, fs = e[2], e[3]
                tmp = cur_st.clone()
                for fnm, fv in fs:
                    check_expr_proof(fv, cur_st)
                    fiv = eval_iv(cur_st, fv, consts) or Interval.for_ty("u64")
                    ak = as_key(fv)
                    tmp.assign(f"__tmp.{fnm}", eval_aff(cur_st, fv), fiv)
                    if ak:
                        tmp.add_diff(f"__tmp.{fnm}", ak, 0)
                        tmp.add_diff(ak, f"__tmp.{fnm}", 0)
                for idx, inv in enumerate(recs[rn]["invariants"]):
                    ok = prove(tmp, rename_rec(inv, "__tmp"))
                    goal(f"record_{rn}_inv_{idx}", ok, f"{rn} invariant #{idx} holds at construction", sp)
            elif k == "call":
                for a in e[3]:
                    check_expr_proof(a, cur_st)
                cname = e[2]
                if cname in fns:
                    tf = fns[cname]
                    for idx, req in enumerate(tf["requires"]):
                        sub = subst_args(req, tf["params"], e[3])
                        ok = prove(cur_st, sub)
                        goal(f"call_{cname}_requires_{idx}", ok, f"precondition #{idx} holds for `{cname}`", sp)
                    if cname == fn_name and fn["is_total"]:
                        p0 = fn["params"][0][0]
                        a0 = e[3][0]
                        ok = prove(cur_st, ("binop", sp, "<", a0, ("var", sp, p0))) and prove(cur_st, ("binop", sp, ">=", a0, ("int", sp, 0)))
                        goal("total_recursion", ok, f"recursive `{cname}` decreases measure", sp)
            elif k in {"unary", "field", "method"}:
                if k == "method":
                    check_expr_proof(e[2], cur_st)
                    for a in e[4]:
                        check_expr_proof(a, cur_st)
                elif k == "unary":
                    check_expr_proof(e[3], cur_st, expected_ty)
                    if e[2] == "-":
                        lty = expected_ty or infer_expr_ty(e[3], cur_st.types)
                        iv = eval_iv(cur_st, e, consts, lty)
                        ok = iv is not None and iv.fits_in(lty)
                        goal("arith_bounds", ok, f"negation result `[{iv.lo}, {iv.hi}]` fits `{lty}`" if iv else f"negation unbounded for `{lty}`", sp)
                else:
                    check_expr_proof(e[2], cur_st)
            elif k in {"array"}:
                for el in e[2]:
                    check_expr_proof(el, cur_st)

        def bind_val(cur_st: AbsState, nm: str, ty: Any, val_e) -> None:
            cur_st.types[nm] = ty
            if ty in INT_BOUNDS or ty == "bool":
                is_fresh = nm not in cur_st.iv
                iv = eval_iv(cur_st, val_e, consts, ty) or Interval.for_ty(ty)
                sym = eval_aff(cur_st, val_e)
                if is_fresh and not sym.terms and sym.lo < sym.hi:
                    sym = Affine.var(nm)
                cur_st.assign(nm, sym, iv)
                ak = as_key(val_e)
                if ak:
                    cur_st.add_diff(nm, ak, 0)
                    cur_st.add_diff(ak, nm, 0)
            elif ty in {"bytes", "buf"} or (isinstance(ty, tuple) and ty[0] == "array"):
                liv = eval_iv(cur_st, ("call", val_e[1], "len", [val_e]), consts) or Interval(0, INT_BOUNDS["u64"][1])
                cur_st.assign(f"len#{nm}", Affine.const(liv.lo, liv.hi), liv)
                ak = as_key(val_e)
                if ak:
                    cur_st.add_diff(f"len#{nm}", f"len#{ak}", 0)
                    cur_st.add_diff(f"len#{ak}", f"len#{nm}", 0)
            elif ty in recs:
                if val_e[0] == "record_lit":
                    prev_st = cur_st.clone()
                    for fnm, fval in val_e[3]:
                        fiv = eval_iv(prev_st, fval, consts) or Interval.for_ty("u64")
                        cur_st.assign(f"{nm}.{fnm}", eval_aff(prev_st, fval), fiv)
                        fk = as_key(fval)
                        if fk:
                            cur_st.add_diff(f"{nm}.{fnm}", fk, 0)
                            cur_st.add_diff(fk, f"{nm}.{fnm}", 0)
                elif val_e[0] == "call" and val_e[2] in fns:
                    tf = fns[val_e[2]]
                    for fld, fty in recs[ty]["fields"]:
                        cur_st.types[f"{nm}.{fld}"] = fty
                        cur_st.iv[f"{nm}.{fld}"] = Interval.for_ty(fty)
                    for ens in tf["ensures"]:
                        sub = subst_args(ens, tf["params"], val_e[3])
                        renamed = rename_res_and_old(sub, nm, val_e[3])
                        nxt = refine(cur_st, renamed, True)
                        if nxt:
                            cur_st.iv = nxt.iv
                            cur_st.diffs = nxt.diffs
                            cur_st.lcs = nxt.lcs
                for inv in recs[ty]["invariants"]:
                    nxt = refine(cur_st, rename_rec(inv, nm), True)
                    if nxt:
                        cur_st.iv = nxt.iv
                        cur_st.diffs = nxt.diffs
                        cur_st.lcs = nxt.lcs

        def rename_res_and_old(e, res_name: str, args):
            k = e[0]
            if k == "var" and e[2] == "result":
                return ("var", e[1], res_name)
            if k == "old":
                return e[2]
            if k == "field":
                return ("field", e[1], rename_res_and_old(e[2], res_name, args), e[3])
            if k == "unary":
                return ("unary", e[1], e[2], rename_res_and_old(e[3], res_name, args))
            if k == "binop":
                return ("binop", e[1], e[2], rename_res_and_old(e[3], res_name, args), rename_res_and_old(e[4], res_name, args))
            if k == "call":
                return ("call", e[1], e[2], [rename_res_and_old(a, res_name, args) for a in e[3]])
            return e

        def verify_blk(blk, cur_st: AbsState) -> Tuple[AbsState, bool, Any]:
            for s in blk["stmts"]:
                sk = s[0]
                if sk == "let":
                    _, nm, _, ty, val, sp = s
                    lty = ty or infer_expr_ty(val, cur_st.types)
                    check_expr_proof(val, cur_st, lty)
                    bind_val(cur_st, nm, lty, val)
                elif sk == "unpack":
                    _, rec, flds, val, sp = s
                    check_expr_proof(val, cur_st, rec)
                    sk_key = as_key(val)
                    fdict = dict(recs[rec]["fields"])
                    for fnm in flds:
                        fty = fdict[fnm]
                        cur_st.types[fnm] = fty
                        if fty in INT_BOUNDS or fty == "bool":
                            if sk_key:
                                fkey = f"{sk_key}.{fnm}"
                                iv = cur_st.iv.get(fkey, Interval.for_ty(fty))
                                sym = cur_st.sym.get(fkey, Affine.var(fkey))
                                cur_st.assign(fnm, sym, iv)
                                cur_st.add_diff(fnm, fkey, 0)
                                cur_st.add_diff(fkey, fnm, 0)
                            else:
                                cur_st.assign(fnm, Affine.const(Interval.for_ty(fty).lo, Interval.for_ty(fty).hi), Interval.for_ty(fty))
                    for inv in recs[rec]["invariants"]:
                        nxt = refine(cur_st, inv, True)
                        if nxt:
                            cur_st = nxt
                elif sk == "assign":
                    _, tgt, op, val, sp = s
                    if tgt[0] == "var":
                        vn = tgt[1]
                        vty = cur_st.types.get(vn, "u64")
                        check_expr_proof(val, cur_st, vty)
                        if op == "=":
                            bind_val(cur_st, vn, vty, val)
                        else:
                            bop = "+" if op == "+=" else "-"
                            synth = ("binop", sp, bop, ("var", sp, vn), val)
                            check_expr_proof(synth, cur_st, vty)
                            riv = eval_iv(cur_st, val, consts, vty)
                            if riv and riv.lo == riv.hi:
                                cur_st.shift(vn, riv.lo if bop == "+" else -riv.lo)
                                cur_st.closure()
                            else:
                                niv = eval_iv(cur_st, synth, consts, vty) or Interval.for_ty(vty)
                                cur_st.assign(vn, eval_aff(cur_st, synth), niv)
                elif sk == "if":
                    _, cond, tb, eb, sp = s
                    check_expr_proof(cond, cur_st)
                    t_in, e_in = refine(cur_st, cond, True), refine(cur_st, cond, False)
                    t_out, t_ret = (verify_blk(tb, t_in)[:2]) if t_in else (None, True)
                    if e_in and eb is not None:
                        e_out, e_ret = verify_blk(eb, e_in)[:2]
                    elif e_in:
                        e_out, e_ret = e_in, False
                    else:
                        e_out, e_ret = None, True
                    if not t_ret and not e_ret and t_out and e_out:
                        cur_st = t_out.join(e_out)
                    elif not t_ret and t_out:
                        cur_st = t_out
                    elif not e_ret and e_out:
                        cur_st = e_out
                    else:
                        return cur_st, True, None
                elif sk == "while":
                    _, cond, invs, dec, body, sp = s
                    check_expr_proof(cond, cur_st)
                    if fn["is_total"] and dec is None:
                        goal("total_loop_decreases", False, "`@total` loop missing `decreases`", sp)
                    for idx, inv in enumerate(invs):
                        verify_spec_expr(inv, cur_st)
                        goal(f"loop_entry_{idx}", prove(cur_st, inv), f"loop invariant #{idx} holds on entry", inv[1])
                    if dec is not None:
                        div = eval_iv(cur_st, dec, consts)
                        goal("measure_nonneg_entry", div is not None and div.lo >= 0, "measure >= 0 on entry", dec[1])
                    mutated: Set[str] = set()
                    collect_mutated(body, mutated)
                    lh = havoc(cur_st, mutated)
                    for inv in invs:
                        lh = refine(lh, inv, True) or lh
                    b_in = refine(lh, cond, True)
                    if b_in is not None:
                        b_end, b_ret, _ = verify_blk(body, b_in.clone())
                        if not b_ret:
                            for idx, inv in enumerate(invs):
                                goal(f"loop_preserved_{idx}", prove(b_end, inv), f"loop invariant #{idx} preserved", inv[1])
                            if dec is not None:
                                m_before, m_after = eval_aff(b_in, dec), eval_aff(b_end, dec)
                                d_end = eval_iv(b_end, dec, consts)
                                ub_drop = affine_ub(b_end, m_after.sub(m_before))
                                ok = (d_end is not None and d_end.lo >= 0) and (ub_drop is not None and ub_drop < 0)
                                goal("loop_decreases", ok, "`decreases` measure strictly drops & stays >= 0", dec[1])
                    ex = havoc(cur_st, mutated)
                    for inv in invs:
                        ex = refine(ex, inv, True) or ex
                    cur_st = refine(ex, cond, False) or ex
                elif sk == "assert":
                    check_expr_proof(s[1], cur_st)
                    goal("assert", prove(cur_st, s[1]), "assertion statically verified", s[2])
                elif sk == "return":
                    if s[1] is not None:
                        check_expr_proof(s[1], cur_st, fn["ret_ty"])
                    check_ensures(cur_st, s[1], s[2])
                    return cur_st, True, None
                elif sk == "expr":
                    if s[1][0] == "method" and s[1][3] == "push" and s[1][2][0] == "var":
                        check_expr_proof(s[1][4][0], cur_st, "u8")
                        bv = s[1][2][2]
                        lk = f"len#{bv}"
                        cur = cur_st.iv.get(lk, Interval(0, INT_BOUNDS["u64"][1]))
                        goal("buf_push_bounds", cur.hi < INT_BOUNDS["u64"][1], f"{bv}.push len fits u64", s[2])
                        cur_st.shift(lk, 1)
                        cur_st.closure()
                    else:
                        check_expr_proof(s[1], cur_st)
            if blk["tail"] is not None:
                check_expr_proof(blk["tail"], cur_st, fn["ret_ty"])
                return cur_st, False, blk["tail"]
            return cur_st, False, None

        def check_ensures(cur_st: AbsState, rv, sp: Span):
            if not fn["ensures"]:
                return
            ps = cur_st.clone()
            if rv is not None:
                bind_val(ps, "result", fn["ret_ty"], rv)
            for idx, ens in enumerate(fn["ensures"]):
                verify_spec_expr(ens, ps)
                goal(f"ensures_{idx}", prove(ps, ens), f"postcondition #{idx} verified", sp)

        end_st, did_ret, tail_e = verify_blk(fn["body"], st)
        if not did_ret:
            check_ensures(end_st, tail_e, fn["span"])

    return goals


# ---------------------------------------------------------------------------
# 4. Deterministic Capability-Audited MIR VM (mirrors ms-vm)
# ---------------------------------------------------------------------------

def run_vm(
    prog: Dict[str, Any],
    fn_name: str,
    stdin_bytes: bytes = b"",
    args: Optional[List[Any]] = None,
) -> Tuple[Any, bytes, List[str], int]:
    recs = {r["name"]: r for r in prog["records"]}
    fns = {f["name"]: f for f in prog["fns"]}
    consts: Dict[str, Any] = {}
    stdout_buf = bytearray()
    audit_log: List[str] = []
    steps = 0
    s_pos = 0

    def eval_e(e, locals_d, old_d, caps):
        nonlocal steps, s_pos
        k, sp = e[0], e[1]
        if k in {"int", "bool", "bytes"}:
            return e[2]
        if k == "array":
            return [eval_e(x, locals_d, old_d, caps) for x in e[2]]
        if k == "array_rep":
            val = eval_e(e[2], locals_d, old_d, caps)
            return [val] * e[3]
        if k == "var":
            if e[2] in locals_d:
                return locals_d[e[2]]
            if e[2] in consts:
                return consts[e[2]]
            raise MsError("vm", f"missing local `{e[2]}`", sp)
        if k == "old":
            return eval_e(e[2], dict(old_d), old_d, caps)
        if k == "cast":
            v = eval_e(e[2], locals_d, old_d, caps)
            if e[3] in INT_BOUNDS:
                lo, hi = INT_BOUNDS[e[3]]
                if not (lo <= v <= hi):
                    raise MsError("vm", f"cast overflow {v} -> {e[3]}", sp)
            return v
        if k == "unary":
            op, inner = e[2], e[3]
            if op == "&":
                return eval_e(inner, locals_d, old_d, caps)
            v = eval_e(inner, locals_d, old_d, caps)
            if op == "-":
                neg = -v
                if not (INT_BOUNDS["i64"][0] <= neg <= INT_BOUNDS["i64"][1]):
                    raise MsError("vm", f"integer overflow negating {v}", sp)
                return neg
            return (not v) if op == "!" and isinstance(v, bool) else ~v
        if k == "binop":
            op, l, r = e[2], e[3], e[4]
            if op == "&&":
                return eval_e(l, locals_d, old_d, caps) and eval_e(r, locals_d, old_d, caps)
            if op == "||":
                return eval_e(l, locals_d, old_d, caps) or eval_e(r, locals_d, old_d, caps)
            if op == "==>":
                return (not eval_e(l, locals_d, old_d, caps)) or eval_e(r, locals_d, old_d, caps)
            lv = eval_e(l, locals_d, old_d, caps)
            rv = eval_e(r, locals_d, old_d, caps)
            return {
                "+": lambda a, b: a + b,
                "-": lambda a, b: a - b,
                "*": lambda a, b: a * b,
                "/": lambda a, b: a // b,
                "%": lambda a, b: a % b,
                "&": lambda a, b: a & b,
                "|": lambda a, b: a | b,
                "^": lambda a, b: a ^ b,
                "<<": lambda a, b: a << b,
                ">>": lambda a, b: a >> b,
                "==": lambda a, b: a == b,
                "!=": lambda a, b: a != b,
                "<": lambda a, b: a < b,
                "<=": lambda a, b: a <= b,
                ">": lambda a, b: a > b,
                ">=": lambda a, b: a >= b,
            }[op](lv, rv)
        if k == "index":
            bv = eval_e(e[2], locals_d, old_d, caps)
            iv = eval_e(e[3], locals_d, old_d, caps)
            if iv < 0 or iv >= len(bv):
                raise MsError("vm", f"index {iv} OOB (len={len(bv)})", sp)
            return bv[iv]
        if k == "field":
            return eval_e(e[2], locals_d, old_d, caps)[1][e[3]]
        if k == "record_lit":
            rn, fs = e[2], e[3]
            rec_d = {fn: eval_e(fv, locals_d, old_d, caps) for fn, fv in fs}
            for inv in recs[rn]["invariants"]:
                if not eval_e(inv, rec_d, {}, set()):
                    raise MsError("vm", f"record `{rn}` invariant failed", sp)
            return (rn, rec_d)
        if k == "method":
            rv = eval_e(e[2], locals_d, old_d, caps)
            return len(rv) if e[3] == "len" else rv
        if k == "call":
            c, args = e[2], [eval_e(a, locals_d, old_d, caps) for a in e[3]]
            if c == "len":
                return len(args[0])
            if c == "buf_new":
                return bytearray()
            if c == "stdin_bytes":
                if "stdin" not in caps:
                    raise MsError("vm", "capability `stdin` denied", sp)
                out = bytearray(stdin_bytes[s_pos:])
                s_pos = len(stdin_bytes)
                audit_log.append(f"[stdin] stdin_bytes: read {len(out)} bytes")
                return out
            if c == "stdout_write":
                if "stdout" not in caps:
                    raise MsError("vm", "capability `stdout` denied", sp)
                stdout_buf.extend(args[0])
                audit_log.append(f"[stdout] stdout_write: wrote {len(args[0])} bytes")
                return None
            if c == "stdout_write_byte":
                if "stdout" not in caps:
                    raise MsError("vm", "capability `stdout` denied", sp)
                stdout_buf.append(args[0])
                audit_log.append(f"[stdout] stdout_write_byte: {args[0]}")
                return None
            if c == "audit_event":
                if "audit" not in caps:
                    raise MsError("vm", "capability `audit` denied", sp)
                audit_log.append(f"[audit] tag={args[0]} val={args[1]}")
                return None
            if c not in fns:
                raise MsError("vm", f"unknown function `{c}`", sp)
            return call_fn(fns[c], args)
        return None

    def exec_blk(blk, locals_d, old_d, caps):
        nonlocal steps
        for s in blk["stmts"]:
            steps += 1
            if steps > 500_000:
                raise MsError("vm", "step limit exceeded", blk["span"])
            sk = s[0]
            if sk == "let":
                locals_d[s[1]] = eval_e(s[4], locals_d, old_d, caps)
            elif sk == "unpack":
                _, _, flds, val, _ = s
                _, rec_d = eval_e(val, locals_d, old_d, caps)
                for fnm in flds:
                    locals_d[fnm] = rec_d[fnm]
            elif sk == "assign":
                _, tgt, op, val, sp = s
                rv = eval_e(val, locals_d, old_d, caps)
                if tgt[0] == "var":
                    vn = tgt[1]
                    locals_d[vn] = rv if op == "=" else (locals_d[vn] + rv if op == "+=" else locals_d[vn] - rv)
            elif sk == "if":
                if eval_e(s[1], locals_d, old_d, caps):
                    ret, val = exec_blk(s[2], locals_d, old_d, caps)
                    if ret:
                        return True, val
                elif s[3] is not None:
                    ret, val = exec_blk(s[3], locals_d, old_d, caps)
                    if ret:
                        return True, val
            elif sk == "while":
                while eval_e(s[1], locals_d, old_d, caps):
                    steps += 1
                    ret, val = exec_blk(s[4], locals_d, old_d, caps)
                    if ret:
                        return True, val
            elif sk == "assert":
                if not eval_e(s[1], locals_d, old_d, caps):
                    raise MsError("vm", "assertion failed", s[2])
            elif sk == "return":
                return True, (eval_e(s[1], locals_d, old_d, caps) if s[1] is not None else None)
            elif sk == "expr":
                if s[1][0] == "method" and s[1][3] == "push":
                    locals_d[s[1][2][2]].append(eval_e(s[1][4][0], locals_d, old_d, caps))
                else:
                    eval_e(s[1], locals_d, old_d, caps)
        if blk["tail"] is not None:
            return False, eval_e(blk["tail"], locals_d, old_d, caps)
        return False, None

    def call_fn(f, args):
        l = {pn: av for (pn, _, _), av in zip(f["params"], args)}
        old = dict(l)
        for req in f["requires"]:
            if not eval_e(req, l, old, f["uses"]):
                raise MsError("vm", f"requires failed in `{f['name']}`", f["span"])
        _, res = exec_blk(f["body"], l, old, f["uses"])
        l["result"] = res
        for ens in f["ensures"]:
            if not eval_e(ens, l, old, f["uses"]):
                raise MsError("vm", f"ensures failed in `{f['name']}`", f["span"])
        return res

    for c in prog["consts"]:
        consts[c["name"]] = eval_e(c["value"], {}, {}, set())

    if fn_name.startswith("__test__"):
        tname = fn_name[len("__test__"):]
        t = next(x for x in prog["tests"] if x["name"] == tname)
        _, res = exec_blk(t["body"], {}, {}, set(CAPS))
        return res, bytes(stdout_buf), audit_log, steps

    if fn_name not in fns:
        raise MsError("vm", f"function `{fn_name}` not found")
    res = call_fn(fns[fn_name], args or [])
    return res, bytes(stdout_buf), audit_log, steps


# ---------------------------------------------------------------------------
# 5. Rattle / AnTT Emitter & CLI Entrypoint (check | prove | test | run | emit-rattle)
# ---------------------------------------------------------------------------

def _rt_ty(ty: Any) -> str:
    if isinstance(ty, tuple) and ty[0] == "array":
        return f"[{_rt_ty(ty[1])}; {ty[2]}]"
    return {"bytes": "&[u8]", "buf": "Vec<u8>"}.get(str(ty), str(ty))


def _rt_expr(e: Any, spec: bool = False) -> str:
    k = e[0]
    if k == "int":
        return str(e[2])
    if k == "bool":
        return "true" if e[2] else "false"
    if k == "bytes":
        esc = "".join(chr(b) if 32 <= b <= 126 and b not in (34, 92) else f"\\x{b:02x}" for b in e[2])
        return f'b"{esc}"'
    if k == "var":
        return e[2]
    if k == "old":
        return f"{_rt_expr(e[2], spec)}.old"
    if k == "unary":
        op, inner = e[2], _rt_expr(e[3], spec)
        return f"{inner}.as_slice()" if op == "&" else f"{op}({inner})"
    if k == "cast":
        return f"({_rt_expr(e[2], spec)} as {_rt_ty(e[3])})"
    if k == "index":
        return f"{_rt_expr(e[2], spec)}[{_rt_expr(e[3], spec)}]"
    if k == "field":
        return f"{_rt_expr(e[2], spec)}.{e[3]}"
    if k == "array":
        return "[" + ", ".join(_rt_expr(x, spec) for x in e[2]) + "]"
    if k == "array_rep":
        return f"[{_rt_expr(e[2], spec)}; {e[3]}]"
    if k == "record_lit":
        fs = ", ".join(f"{fn}: {_rt_expr(fv, spec)}" for fn, fv in e[3])
        return f"{e[2]} {{ {fs} }}"
    if k == "method":
        recv, m, args = _rt_expr(e[2], spec), e[3], ", ".join(_rt_expr(a, spec) for a in e[4])
        return f"{recv}.{m}({args})"
    if k == "call":
        c, args = e[2], e[3]
        if c == "buf_new":
            return "Vec::new()"
        if c == "len" and len(args) == 1:
            return f"length {_rt_expr(args[0], True)}.now" if spec else f"{_rt_expr(args[0])}.len() as u64"
        return f"{c}(" + ", ".join(_rt_expr(a, spec) for a in args) + ")"
    if k == "binop":
        op, l, r = e[2], _rt_expr(e[3], spec), _rt_expr(e[4], spec)
        if spec:
            op = {"==": "≡", "!=": "≢", "<=": "≤", ">=": "≥", "&&": "×", "||": "⊎", "==>": "→"}.get(op, op)
        return f"({l} {op} {r})"
    return "()"


def _rt_block(blk: Dict[str, Any], out: List[str], indent: int = 1) -> None:
    pad = "    " * indent
    for s in blk["stmts"]:
        sk = s[0]
        if sk == "let":
            _, nm, is_mut, ty, val, _ = s
            mk = "mut " if is_mut else ""
            ta = f": {_rt_ty(ty)}" if ty is not None else ""
            out.append(f"{pad}let {mk}{nm}{ta} = {_rt_expr(val)};")
        elif sk == "unpack":
            _, rec, flds, val, _ = s
            out.append(f"{pad}let {rec} {{ {', '.join(flds)} }} = {_rt_expr(val)};")
        elif sk == "assign":
            _, tgt, op, val, _ = s
            ts = tgt[1] if tgt[0] == "var" else (f"{tgt[1]}.{tgt[2]}" if tgt[0] == "field" else f"{tgt[1]}[{_rt_expr(tgt[2])}]")
            out.append(f"{pad}{ts} {op} {_rt_expr(val)};")
        elif sk == "if":
            out.append(f"{pad}if {_rt_expr(s[1])} {{")
            _rt_block(s[2], out, indent + 1)
            if s[3] is not None:
                out.append(f"{pad}}} else {{")
                _rt_block(s[3], out, indent + 1)
            out.append(f"{pad}}}")
        elif sk == "while":
            out.append(f"{pad}while {_rt_expr(s[1])} {{")
            _rt_block(s[4], out, indent + 1)
            out.append(f"{pad}}}")
        elif sk == "assert":
            out.append(f"{pad}assert!({_rt_expr(s[1])});")
        elif sk == "return":
            out.append(f"{pad}return {_rt_expr(s[1])};" if s[1] is not None else f"{pad}return;")
        elif sk == "expr":
            out.append(f"{pad}{_rt_expr(s[1])};")
    if blk["tail"] is not None:
        out.append(f"{pad}{_rt_expr(blk['tail'])}")


def _collect_loops(blk: Dict[str, Any], acc: List[Tuple[List[Any], Any]]) -> None:
    for s in blk["stmts"]:
        if s[0] == "while":
            acc.append((s[2], s[3]))
            _collect_loops(s[4], acc)
        elif s[0] == "if":
            _collect_loops(s[2], acc)
            if s[3] is not None:
                _collect_loops(s[3], acc)


def emit_rattle_files(prog: Dict[str, Any], crate_name: str, out_dir: pathlib.Path) -> int:
    has_main = any(f["name"] == "main" for f in prog["fns"])
    has_io = any("stdin" in f["uses"] or "stdout" in f["uses"] for f in prog["fns"])
    out_dir.mkdir(parents=True, exist_ok=True)
    (out_dir / "src").mkdir(exist_ok=True)
    (out_dir / "specs").mkdir(exist_ok=True)
    (out_dir / "proofs").mkdir(exist_ok=True)

    bzl = (
        f'# Auto-generated by Mangi Shanti (`ms emit-rattle`)\nload("@rattle//bazel:rules.bzl", "rattle_binary")\n\nrattle_binary(\n    name = "{crate_name}",\n    deps = ["@rattle//library/std"],\n)\n'
        if has_main
        else f'# Auto-generated by Mangi Shanti (`ms emit-rattle`)\nload("@rattle//bazel:rules.bzl", "rattle_library", "rattle_test")\n\nrattle_library(\n    name = "{crate_name}",\n    visibility = ["//visibility:public"],\n    deps = ["@rattle//library/std"],\n)\n\nrattle_test(\n    name = "{crate_name}_test",\n    size = "small",\n    crate = ":{crate_name}",\n)\n'
    )
    (out_dir / "BUILD.bazel").write_text(bzl, encoding="utf-8")

    rt_lines = [f"//! Generated by Mangi Shanti (`ms emit-rattle`) targeting Rattle/AnTT.", ""]
    if all(f["is_total"] for f in prog["fns"]) and not has_io:
        rt_lines.append("#![total]")
    elif all(f["never_panics"] for f in prog["fns"]):
        rt_lines.append("#![never_panics]")
    mod_name = f"ms_{crate_name}" if crate_name[:1].isdigit() else crate_name
    rt_lines.extend(['#![targets("x86_64-linux")]', "", f"ghost {{ use Rattle.{mod_name}.specs as specs }};", ""])
    for c in prog["consts"]:
        rt_lines.append(f"pub const {c['name']}: {_rt_ty(c['ty'])} = {_rt_expr(c['value'])};")
    if prog["consts"]:
        rt_lines.append("")
    for r in prog["records"]:
        rt_lines.append("// Linear resource exported from Mangi Shanti" if r["is_linear"] else "#[derive(Clone, Copy)]")
        rt_lines.append(f"pub struct {r['name']} {{")
        for fnm, fty in r["fields"]:
            rt_lines.append(f"    pub {fnm}: {_rt_ty(fty)},")
        for idx, inv in enumerate(r["invariants"]):
            rt_lines.append(f"    ghost inv_{idx}: {{ {_rt_expr(inv, True)} }},")
        rt_lines.extend(["}", ""])
    for f in prog["fns"]:
        if f["is_total"]:
            rt_lines.append("#[total]")
        if f["never_panics"]:
            rt_lines.append("#[never_panics]")
        vis = "pub " if f["is_pub"] else ""
        ps = ", ".join(f"{'mut ' if m else ''}{pn}: {_rt_ty(pt)}" for pn, m, pt in f["params"])
        ret = f" -> {_rt_ty(f['ret_ty'])}" if f["ret_ty"] != "()" else ""
        rt_lines.append(f"{vis}fn {f['name']}({ps}){ret}")
        for req in f["requires"]:
            rt_lines.append(f"    requires {{ {_rt_expr(req, True)} }}")
        for ens in f["ensures"]:
            rt_lines.append(f"    ensures {{ {_rt_expr(ens, True)} }}")
        if f["uses"]:
            rt_lines.append(f"    // Mangi Shanti capabilities: uses [{', '.join(sorted(f['uses']))}]")
        rt_lines.append("{")
        _rt_block(f["body"], rt_lines, 1)
        rt_lines.extend(["}", ""])
    for t in prog["tests"]:
        rt_lines.extend(["#[test]", f"fn {t['name']}()", "    panics_only_if { ⊤ }", "{"])
        _rt_block(t["body"], rt_lines, 1)
        rt_lines.extend(["}", ""])
    entry = "src/main.rt" if has_main else "src/lib.rt"
    (out_dir / entry).write_text("\n".join(rt_lines), encoding="utf-8")

    spec_lines = [f"-- Auto-generated AnTT specifications for `{crate_name}`.", "", "from Prim.Native.Nat use ℕ, ◌≤◌", "from std.Path use ◌≡◌"]
    for r in prog["records"]:
        if r["invariants"]:
            spec_lines.append(f"\n-- Record `{r['name']}` invariants:")
            for idx, inv in enumerate(r["invariants"]):
                spec_lines.append(f"--   inv_{idx}: {_rt_expr(inv, True)}")
    for f in prog["fns"]:
        if f["requires"] or f["ensures"]:
            spec_lines.append(f"\n-- Contract spec for `{f['name']}`:")
            for idx, req in enumerate(f["requires"]):
                spec_lines.append(f"--   requires_{idx}: {_rt_expr(req, True)}")
            for idx, ens in enumerate(f["ensures"]):
                spec_lines.append(f"--   ensures_{idx}: {_rt_expr(ens, True)}")
    (out_dir / "specs/Lib.antt").write_text("\n".join(spec_lines) + "\n", encoding="utf-8")

    inv_lines = [
        f"-- Auto-generated loop invariants and termination measures for `{crate_name}`.", "",
        "from RattleGenerated.Prelude use ThisTarget",
        "mod invariants {𝓁} ⦃this_target : ThisTarget⦄ where",
        "from Prim.Native.Nat use ℕ, ◌+◌, ◌-◌, ◌≤◌",
        "from std.Bool use ◌&&◌",
    ]
    for f in prog["fns"]:
        loops: List[Tuple[List[Any], Any]] = []
        _collect_loops(f["body"], loops)
        for lidx, (invs, dec) in enumerate(loops):
            inv_lines.append(f"\n-- `{f['name']}` loop #{lidx}")
            if dec is not None:
                inv_lines.append(f"-- measure: {_rt_expr(dec, True)}")
            for inv in invs:
                inv_lines.append(f"-- invariant: {_rt_expr(inv, True)}")
    (out_dir / "proofs/Invariants.antt").write_text("\n".join(inv_lines) + "\n", encoding="utf-8")

    (out_dir / "proofs/Lib.antt").write_text(
        "-- Auto-generated AnTT proof entry point.\n\nfrom RattleGenerated.Prelude use ThisTarget\nmod proofs {𝓁} ⦃this_target : ThisTarget⦄ where\npub from Rattle.core.specs.Lemmas.Auto use with_elements as default_tactic\n",
        encoding="utf-8",
    )
    return 5


def _c_san(raw: str) -> str:
    out = []
    for i, ch in enumerate(raw):
        if i == 0 and ch.isdigit():
            out.append("ms_")
        out.append(ch if (ch.isalnum() or ch == "_") else "_")
    return "".join(out) or "mangi_mod"


_C_SCALARS = {
    "()": "void", "u8": "uint8_t", "u16": "uint16_t", "u32": "uint32_t",
    "u64": "uint64_t", "i64": "int64_t", "bool": "bool",
}


def _c_ty(ty: Any) -> str:
    if isinstance(ty, tuple) and ty[0] == "array":
        return f"ms_arr_{_C_SCALARS.get(str(ty[1]), 'uint64_t')}_{ty[2]}_t"
    return {"bytes": "ms_bytes_t", "buf": "ms_buf_t"}.get(str(ty), _C_SCALARS.get(str(ty), str(ty)))


_C99_KW = {
    "auto", "break", "case", "char", "const", "continue", "default", "do", "double", "else",
    "enum", "extern", "float", "for", "goto", "if", "inline", "int", "long", "register",
    "restrict", "return", "short", "signed", "sizeof", "static", "struct", "switch", "typedef",
    "union", "unsigned", "void", "volatile", "while", "_Bool", "_Complex", "_Imaginary",
}


def _c_ident(name: str) -> str:
    return f"ms_kw_{name}" if name in _C99_KW else name


def _c_fn_name(name: str) -> str:
    return "ms_entry_main" if name == "main" else _c_ident(name)


_C_PRELUDE = """#ifndef MS_BUF_CAP
#define MS_BUF_CAP 65536u
#endif
typedef struct { const uint8_t* ptr; size_t len; } ms_bytes_t;
typedef struct { uint8_t data[MS_BUF_CAP]; size_t len; } ms_buf_t;
static inline ms_bytes_t ms_bytes_empty(void) { ms_bytes_t b; b.ptr = NULL; b.len = 0; return b; }
static inline ms_bytes_t ms_bytes_from_ptr(const uint8_t* p, size_t n) { ms_bytes_t b; b.ptr = p; b.len = n; return b; }
static inline ms_buf_t ms_buf_new(void) { ms_buf_t b; b.len = 0; return b; }
static inline void ms_buf_push(ms_buf_t* b, uint8_t v) { if (b->len >= MS_BUF_CAP) { abort(); } b->data[b->len++] = v; }
static inline ms_bytes_t ms_buf_as_bytes(const ms_buf_t* b) { ms_bytes_t r; r.ptr = b->data; r.len = b->len; return r; }
static inline ms_buf_t ms_stdin_bytes(void) { ms_buf_t b = ms_buf_new(); int ch; while (b.len < MS_BUF_CAP && (ch = getchar()) != EOF) { b.data[b.len++] = (uint8_t)ch; } return b; }
static inline void ms_stdout_write(ms_bytes_t b) { if (b.ptr && b.len > 0) { (void)fwrite(b.ptr, 1, b.len, stdout); } }
static inline void ms_stdout_write_byte(uint8_t b) { (void)putchar((int)b); }
static inline void ms_audit_event(uint64_t code, uint64_t val) { (void)code; (void)val; }
static inline uint64_t ms_clock_ms(void) { return 0; }
"""


def emit_c_files(prog: Dict[str, Any], mod_name: str, out_dir: pathlib.Path) -> int:
    out_dir.mkdir(parents=True, exist_ok=True)
    safe_mod = _c_san(mod_name)
    recs = {r["name"]: r for r in prog["records"]}
    fns = {f["name"]: f for f in prog["fns"]}

    arr_specs: Set[Tuple[str, int]] = set()
    def visit_ty_c(ty):
        if isinstance(ty, tuple) and ty[0] == "array":
            arr_specs.add((_C_SCALARS.get(str(ty[1]), "uint64_t"), int(ty[2])))
    def walk_blk_c(blk):
        for s in blk["stmts"]:
            if s[0] == "let" and s[3] is not None:
                visit_ty_c(s[3])
            elif s[0] == "if":
                walk_blk_c(s[2])
                if s[3] is not None:
                    walk_blk_c(s[3])
            elif s[0] == "while":
                walk_blk_c(s[4])
    for r in prog["records"]:
        for _, fty in r["fields"]:
            visit_ty_c(fty)
    for f in prog["fns"]:
        for _, _, pt in f["params"]:
            visit_ty_c(pt)
        visit_ty_c(f["ret_ty"])
        walk_blk_c(f["body"])
    for t in prog["tests"]:
        walk_blk_c(t["body"])

    def infer_c(e, env):
        k = e[0]
        if k == "var":
            return env.get(e[2], "u64")
        if k == "bool":
            return "bool"
        if k == "bytes" or (k == "unary" and e[2] == "&"):
            return "bytes"
        if k == "call":
            if e[2] == "buf_new":
                return "buf"
            if e[2] == "len":
                return "u64"
            if e[2] in fns:
                return fns[e[2]]["ret_ty"]
        if k == "record_lit":
            return e[2]
        if k == "array":
            return ("array", "u8", len(e[2]))
        if k == "array_rep":
            return ("array", "u8", int(e[3]))
        if k == "cast":
            return e[3]
        if k == "field":
            bt = infer_c(e[2], env)
            if bt in recs:
                for fnm, fty in recs[bt]["fields"]:
                    if fnm == e[3]:
                        return fty
        return "u64"

    def cex(e, env):
        k = e[0]
        if k == "int":
            return f"((int64_t)({e[2]}LL))" if e[2] < 0 else f"((uint64_t){e[2]}ULL)"
        if k == "bool":
            return "true" if e[2] else "false"
        if k == "bytes":
            bs = e[2]
            if not bs:
                return "ms_bytes_empty()"
            return "ms_bytes_from_ptr((const uint8_t[]){" + ", ".join(f"0x{b:02x}u" for b in bs) + f"}}, {len(bs)}u)"
        if k == "array":
            els = e[2]
            return f"(ms_arr_uint8_t_{len(els)}_t){{ .data = {{ " + ", ".join(f"(uint8_t)({cex(x, env)})" for x in els) + " } }"
        if k == "array_rep":
            v, cnt = cex(e[2], env), int(e[3])
            return f"(ms_arr_uint8_t_{cnt}_t){{ .data = {{ " + ", ".join([f"(uint8_t)({v})"] * cnt) + " } }"
        if k == "var":
            return _c_ident(e[2])
        if k == "old":
            return cex(e[2], env)
        if k == "unary":
            if e[2] == "&":
                bt = infer_c(e[3], env)
                inner_s = cex(e[3], env)
                if isinstance(bt, tuple) and bt[0] == "array":
                    return f"ms_bytes_from_ptr(({inner_s}).data, {bt[2]}u)"
                return f"ms_buf_as_bytes(&({inner_s}))"
            if e[2] == "!":
                return f"(!({cex(e[3], env)}))"
            return f"(-((int64_t)({cex(e[3], env)})))"
        if k == "cast":
            return f"(({_c_ty(e[3])})({cex(e[2], env)}))"
        if k == "index":
            bt = infer_c(e[2], env)
            b_s, i_s = cex(e[2], env), cex(e[3], env)
            return f"({b_s}).data[{i_s}]" if (bt == "buf" or (isinstance(bt, tuple) and bt[0] == "array")) else f"({b_s}).ptr[{i_s}]"
        if k == "field":
            return f"({cex(e[2], env)}).{_c_ident(e[3])}"
        if k == "record_lit":
            return f"({e[2]}){{ " + ", ".join(f".{_c_ident(fn)} = {cex(fv, env)}" for fn, fv in e[3]) + " }"
        if k == "method":
            recv, m, args = cex(e[2], env), e[3], e[4]
            if m == "push" and len(args) == 1:
                return f"ms_buf_push(&({recv}), (uint8_t)({cex(args[0], env)}))"
            if m == "len":
                return f"((uint64_t)({recv}).len)"
            return f"{m}({recv}" + ("".join(f", {cex(a, env)}" for a in args)) + ")"
        if k == "call":
            c, args = e[2], e[3]
            if c == "buf_new":
                return "ms_buf_new()"
            if c == "len" and len(args) == 1:
                at = infer_c(args[0], env)
                return f"((uint64_t){at[2]}ULL)" if (isinstance(at, tuple) and at[0] == "array") else f"((uint64_t)(({cex(args[0], env)})).len)"
            if c == "stdin_bytes":
                return "ms_stdin_bytes()"
            if c == "stdout_write" and len(args) == 1:
                return f"ms_stdout_write({cex(args[0], env)})"
            if c == "stdout_write_byte" and len(args) == 1:
                return f"ms_stdout_write_byte((uint8_t)({cex(args[0], env)}))"
            if c == "audit_event" and len(args) == 2:
                return f"ms_audit_event({cex(args[0], env)}, {cex(args[1], env)})"
            if c == "clock_ms":
                return "ms_clock_ms()"
            return f"{_c_fn_name(c)}(" + ", ".join(cex(a, env) for a in args) + ")"
        if k == "binop":
            op, l, r = e[2], cex(e[3], env), cex(e[4], env)
            if op == "==>":
                return f"(!({l}) || ({r}))"
            if op in {"==", "!=", "<", "<=", ">", ">="}:
                lt, rt = infer_c(e[3], env), infer_c(e[4], env)
                if lt == "i64" or rt == "i64":
                    return f"(((int64_t)({l})) {op} ((int64_t)({r})))"
                if lt == "bool" and rt == "bool":
                    return f"(({l}) {op} ({r}))"
                return f"(((uint64_t)({l})) {op} ((uint64_t)({r})))"
            if op in {"<<", ">>", "&", "|", "^"}:
                return f"(((uint64_t)({l})) {op} ((uint64_t)({r})))"
            return f"({l} {op} {r})"
        return "0"

    tmp_box = [0]
    def cblk(blk, out, indent, env, ret_val, test_mode=False):
        pad = "    " * indent
        for s in blk["stmts"]:
            sk = s[0]
            if sk == "let":
                _, nm, _, ty, val, _ = s
                inferred = ty if ty is not None else infer_c(val, env)
                cnm = _c_ident(nm)
                env[nm] = inferred
                out.append(f"{pad}{_c_ty(inferred)} {cnm} = {cex(val, env)};\n{pad}(void){cnm};")
            elif sk == "unpack":
                _, rec, flds, val, _ = s
                tmp_box[0] += 1
                tn = f"_ms_unpack_{tmp_box[0]}"
                out.append(f"{pad}{rec} {tn} = {cex(val, env)};")
                fmap = dict(recs[rec]["fields"])
                for fnm in flds:
                    ft = fmap.get(fnm, "u64")
                    cf = _c_ident(fnm)
                    env[fnm] = ft
                    out.append(f"{pad}{_c_ty(ft)} {cf} = {tn}.{cf};\n{pad}(void){cf};")
            elif sk == "assign":
                _, tgt, op, val, _ = s
                if tgt[0] == "var":
                    ts = _c_ident(tgt[1])
                elif tgt[0] == "field":
                    ts = f"{_c_ident(tgt[1])}.{_c_ident(tgt[2])}"
                else:
                    bt = env.get(tgt[1], "u64")
                    ts = f"{_c_ident(tgt[1])}.data[{cex(tgt[2], env)}]" if (bt == "buf" or (isinstance(bt, tuple) and bt[0] == "array")) else f"{_c_ident(tgt[1])}.ptr[{cex(tgt[2], env)}]"
                out.append(f"{pad}{ts} {op} {cex(val, env)};")
            elif sk == "if":
                out.append(f"{pad}if ({cex(s[1], env)}) {{")
                cblk(s[2], out, indent + 1, dict(env), False, test_mode)
                if s[3] is not None:
                    out.append(f"{pad}}} else {{")
                    cblk(s[3], out, indent + 1, dict(env), False, test_mode)
                out.append(f"{pad}}}")
            elif sk == "while":
                out.append(f"{pad}while ({cex(s[1], env)}) {{")
                cblk(s[4], out, indent + 1, dict(env), False, test_mode)
                out.append(f"{pad}}}")
            elif sk == "assert":
                if test_mode:
                    out.append(f"{pad}MS_CHECK({cex(s[1], env)});")
                else:
                    out.append(f"{pad}if (!({cex(s[1], env)})) {{ abort(); }}")
            elif sk == "return":
                out.append(f"{pad}return {cex(s[1], env)};" if s[1] is not None else f"{pad}return;")
            elif sk == "expr":
                out.append(f"{pad}{cex(s[1], env)};")
        if blk["tail"] is not None:
            out.append(f"{pad}return {cex(blk['tail'], env)};" if ret_val else f"{pad}{cex(blk['tail'], env)};")

    def sig(f):
        ps = ", ".join(f"{_c_ty(pt)} {_c_ident(pn)}" for pn, _, pt in f["params"]) or "void"
        return f"{_c_ty(f['ret_ty'])} {_c_fn_name(f['name'])}({ps})"

    guard = f"MS_GENERATED_{safe_mod.upper()}_H"
    hdr = [f"/* Auto-generated by Mangi Shanti (`ms emit-c`) - Verified Zero-Panic C99 */", f"#ifndef {guard}", f"#define {guard}", "", "#include <stdbool.h>", "#include <stddef.h>", "#include <stdint.h>", "#include <stdio.h>", "#include <stdlib.h>", "", _C_PRELUDE]
    for et, ln in sorted(arr_specs):
        hdr.append(f"typedef struct {{ {et} data[{ln}]; }} ms_arr_{et}_{ln}_t;")
    if arr_specs:
        hdr.append("")
    for r in prog["records"]:
        if r["is_linear"]:
            hdr.append("/* @linear resource conserved at compile time */")
        hdr.append("typedef struct {")
        for fnm, fty in r["fields"]:
            hdr.append(f"    {_c_ty(fty)} {_c_ident(fnm)};")
        hdr.append(f"}} {r['name']};\n")
    for f in prog["fns"]:
        hdr.append(f"{sig(f)};")
    hdr.extend(["", f"#endif /* {guard} */", ""])
    (out_dir / f"{safe_mod}.h").write_text("\n".join(hdr), encoding="utf-8")

    src = [f'#include "{safe_mod}.h"', ""]
    for c in prog["consts"]:
        src.append(f"static const {_c_ty(c['ty'])} {c['name']} = {cex(c['value'], {})};")
    if prog["consts"]:
        src.append("")
    const_env = {c["name"]: c["ty"] for c in prog["consts"]}
    for f in prog["fns"]:
        env = dict(const_env)
        for pn, _, pt in f["params"]:
            env[pn] = pt
        if f["is_total"]:
            src.append("/* @total */")
        if f["never_panics"]:
            src.append("/* @never_panics */")
        src.append(f"{sig(f)} {{")
        for pn, _, _ in f["params"]:
            src.append(f"    (void){_c_ident(pn)};")
        cblk(f["body"], src, 1, env, f["ret_ty"] != "()", False)
        src.extend(["}", ""])
    (out_dir / f"{safe_mod}.c").write_text("\n".join(src), encoding="utf-8")

    tc = [f'#include "{safe_mod}.h"', "#include <stdlib.h>", "", "#define MS_CHECK(cond) do { if (!(cond)) { \\", '    fprintf(stderr, "FAIL %s:%d: %s\\n", __FILE__, __LINE__, #cond); return 1; } } while (0)', ""]
    for t in prog["tests"]:
        tc.append(f"static int ms_test_{_c_san(t['name'])}(void) {{")
        cblk(t["body"], tc, 1, dict(const_env), False, True)
        tc.extend(["    return 0;", "}", ""])
    tc.append("int main(void) {")
    for t in prog["tests"]:
        tn = _c_san(t["name"])
        tc.append(f'    if (ms_test_{tn}() != 0) return 1;\n    printf("  [C99 PASS] @test {t["name"]}\\n");')
    tc.append(f'    printf("C99 VERIFIED: {len(prog["tests"])} test(s) passed ({safe_mod})\\n");\n    return 0;\n}}')
    (out_dir / f"{safe_mod}_test.c").write_text("\n".join(tc) + "\n", encoding="utf-8")

    mk = f"CC ?= cc\nCFLAGS ?= -std=c99 -O2 -Wall -Wextra -Werror\n\ntest:\n\t$(CC) $(CFLAGS) {safe_mod}.c {safe_mod}_test.c -o {safe_mod}_test\n\t./{safe_mod}_test\n"
    (out_dir / "Makefile").write_text(mk, encoding="utf-8")
    return 4


def emit_fuzz_files(prog: Dict[str, Any], mod_name: str, out_dir: pathlib.Path) -> Tuple[int, int]:
    """Emits libFuzzer + AFL++ + UBSan harness (`<mod>_fuzz.c`, `Makefile.fuzz`, `corpus/*.bin`)."""
    emit_c_files(prog, mod_name, out_dir)
    safe_mod = _c_san(mod_name)
    for drop_name in (f"{safe_mod}_test.c", "Makefile"):
        dp = out_dir / drop_name
        if dp.exists():
            dp.unlink()

    recs = {r["name"]: r for r in prog["records"]}
    fns = {f["name"]: f for f in prog["fns"]}

    def is_fuzzable_ty(ty: Any) -> bool:
        return ty in {"u8", "u16", "u32", "u64", "i64", "bool", "bytes"}

    def collect_conj(e, out):
        if e[0] == "binop" and e[2] == "&&":
            collect_conj(e[3], out)
            collect_conj(e[4], out)
        else:
            out.append(e)

    def extract_bounds(reqs, pname):
        lo, hi = 0, (1 << 127) - 1
        conj = []
        for r in reqs:
            collect_conj(r, conj)
        for c in conj:
            if c[0] != "binop":
                continue
            op, l, r = c[2], c[3], c[4]
            if l[0] == "var" and l[2] == pname and r[0] == "int":
                v = r[2]
                if op == ">=": lo = max(lo, v)
                elif op == ">": lo = max(lo, v + 1)
                elif op == "<=": hi = min(hi, v)
                elif op == "<": hi = min(hi, v - 1)
                elif op == "==": lo, hi = max(lo, v), min(hi, v)
            elif l[0] == "int" and r[0] == "var" and r[2] == pname:
                v = l[2]
                if op == "<=": lo = max(lo, v)
                elif op == "<": lo = max(lo, v + 1)
                elif op == ">=": hi = min(hi, v)
                elif op == ">": hi = min(hi, v - 1)
                elif op == "==": lo, hi = max(lo, v), min(hi, v)
        return lo, hi

    def extract_align(reqs, pname):
        conj = []
        for r in reqs:
            collect_conj(r, conj)
        for c in conj:
            if c[0] == "binop" and c[2] == "==" and c[4][0] == "int" and c[4][2] == 0:
                m = c[3]
                if m[0] == "binop" and m[2] == "%" and m[4][0] == "int" and 1 < m[4][2] <= 64:
                    lc = m[3]
                    if lc[0] == "call" and lc[2] == "len" and len(lc[3]) == 1 and lc[3][0][0] == "var" and lc[3][0][2] == pname:
                        return int(m[4][2])
        return 1

    def infer_fc(e, env):
        k = e[0]
        if k == "var": return env.get(e[2], "u64")
        if k == "bool": return "bool"
        if k == "bytes" or (k == "unary" and e[2] == "&"): return "bytes"
        if k == "call":
            if e[2] == "len": return "u64"
            if e[2] in fns: return fns[e[2]]["ret_ty"]
        if k == "cast": return e[3]
        return "u64"

    def fcex(e, env):
        k = e[0]
        if k == "int": return f"((int64_t)({e[2]}LL))" if e[2] < 0 else f"((uint64_t){e[2]}ULL)"
        if k == "bool": return "true" if e[2] else "false"
        if k == "var": return _c_ident(e[2])
        if k == "unary": return f"(!({fcex(e[3], env)}))" if e[2] == "!" else f"(-((int64_t)({fcex(e[3], env)})))"
        if k == "cast": return f"(({_c_ty(e[3])})({fcex(e[2], env)}))"
        if k == "field": return f"({fcex(e[2], env)}).{_c_ident(e[3])}"
        if k == "call" and e[2] == "len" and len(e[3]) == 1:
            return f"((uint64_t)(({fcex(e[3][0], env)})).len)"
        if k == "binop":
            op, l, r = e[2], fcex(e[3], env), fcex(e[4], env)
            if op == "==>": return f"(!({l}) || ({r}))"
            if op in {"==", "!=", "<", "<=", ">", ">="}:
                lt, rt = infer_fc(e[3], env), infer_fc(e[4], env)
                if lt == "i64" or rt == "i64": return f"(((int64_t)({l})) {op} ((int64_t)({r})))"
                if lt == "bool" and rt == "bool": return f"(({l}) {op} ({r}))"
                return f"(((uint64_t)({l})) {op} ((uint64_t)({r})))"
            if op in {"<<", ">>", "&", "|", "^"}: return f"(((uint64_t)({l})) {op} ((uint64_t)({r})))"
            return f"({l} {op} {r})"
        return "0"

    targets = [
        f for f in prog["fns"]
        if f["is_pub"] and f["name"] != "main" and not f["uses"] and f["params"] and all(is_fuzzable_ty(pt) for _, _, pt in f["params"])
    ]
    const_env = {c["name"]: c["ty"] for c in prog["consts"]}

    fl = [
        f'/* Auto-generated by Mangi Shanti (`ms emit-fuzz`) - libFuzzer + AFL++ + UBSan Harness */',
        f'#include "{safe_mod}.h"',
        '#include <stdint.h>',
        '#include <stdio.h>',
        '#include <stdlib.h>',
        '',
        'static inline uint64_t ms_fuzz_u64(const uint8_t **p, size_t *rem) {',
        '    uint64_t v = 0;',
        '    for (size_t i = 0; i < 8u && *rem > 0u; i++) {',
        '        v = (v << 8u) | (uint64_t)((*p)[0]);',
        '        (*p)++;',
        '        (*rem)--;',
        '    }',
        '    return v;',
        '}',
        '',
        'int LLVMFuzzerTestOneInput(const uint8_t *data, size_t size) {',
        '    if (!data && size > 0u) { return 0; }',
    ]
    for f in targets:
        fenv = dict(const_env)
        for pn, _, pt in f["params"]:
            fenv[pn] = pt
        fl.extend([f'    /* Target: `{f["name"]}` */', '    {', '        const uint8_t *cur = data;', '        size_t rem = size;'])
        args_c = []
        for pn, _, pt in f["params"]:
            cn = _c_ident(pn)
            args_c.append(cn)
            if pt == "bytes":
                al = extract_align(f["requires"], pn)
                fl.append(f'        size_t {cn}_n = rem > 256u ? 256u : rem;')
                if al > 1:
                    fl.append(f'        {cn}_n -= ({cn}_n % {al}u);')
                fl.append(f'        ms_bytes_t {cn} = ms_bytes_from_ptr((cur && {cn}_n > 0u) ? cur : (const uint8_t *)"", {cn}_n);')
                fl.append(f'        if (rem >= {cn}_n) {{ cur += {cn}_n; rem -= {cn}_n; }}')
            elif pt == "bool":
                fl.append(f'        bool {cn} = (ms_fuzz_u64(&cur, &rem) & 1u) != 0u;')
            elif pt == "i64":
                fl.append(f'        int64_t {cn} = (int64_t)ms_fuzz_u64(&cur, &rem);')
            else:
                lo, hi = extract_bounds(f["requires"], pn)
                cty = _c_ty(pt)
                fl.append(f'        uint64_t _raw_{cn} = ms_fuzz_u64(&cur, &rem);')
                if 0 <= lo <= hi < (1 << 127) - 1 and (hi - lo) < (1 << 64) - 1:
                    fl.append(f'        {cty} {cn} = ({cty})({lo}ULL + (_raw_{cn} % {(hi - lo) + 1}ULL));')
                else:
                    fl.append(f'        {cty} {cn} = ({cty})_raw_{cn};')
            fl.append(f'        (void){cn};')
        conds = [f'({fcex(req, fenv)})' for req in f["requires"]]
        call_s = f'(void){_c_fn_name(f["name"])}({", ".join(args_c)});'
        if conds:
            fl.append(f'        if ({" && ".join(conds)}) {{')
            fl.append(f'            {call_s}')
            fl.append('        }')
        else:
            fl.append(f'        {call_s}')
        fl.append('    }')
    fl.extend([
        '    return 0;',
        '}',
        '',
        '#ifdef MS_FUZZ_STANDALONE',
        'int main(int argc, char **argv) {',
        '    static const uint8_t edge_probe[] = { 0x00, 0x1b, 0x2f, 0x2e, 0x2e, 0x0d, 0x0a, 0x80, 0xff, 0xc0, 0xaf };',
        '    (void)LLVMFuzzerTestOneInput((const uint8_t *)"", 0u);',
        '    (void)LLVMFuzzerTestOneInput(edge_probe, sizeof(edge_probe));',
        '    for (int i = 1; i < argc; i++) {',
        '        FILE *fp = fopen(argv[i], "rb");',
        '        if (!fp) { continue; }',
        '        uint8_t buf[4096];',
        '        size_t n = fread(buf, 1u, sizeof(buf), fp);',
        '        fclose(fp);',
        '        (void)LLVMFuzzerTestOneInput(buf, n);',
        '    }',
        f'    printf("FUZZ SMOKE OK: {safe_mod} (%u target(s))\\n", {len(targets)}u);',
        '    return 0;',
        '}',
        '#endif',
        '',
    ])
    (out_dir / f"{safe_mod}_fuzz.c").write_text("\n".join(fl), encoding="utf-8")

    mk_f = (
        f"CC ?= cc\nCFLAGS ?= -std=c99 -O2 -Wall -Wextra -Werror\n\n"
        f"smoke:\n\t$(CC) $(CFLAGS) -fsanitize=undefined -DMS_FUZZ_STANDALONE {safe_mod}.c {safe_mod}_fuzz.c -o {safe_mod}_smoke\n\t./{safe_mod}_smoke corpus/*.bin\n\n"
        f"libfuzzer:\n\tclang -std=c99 -O1 -g -Wall -Wextra -Werror -fsanitize=fuzzer,address,undefined {safe_mod}.c {safe_mod}_fuzz.c -o {safe_mod}_libfuzzer\n\t./{safe_mod}_libfuzzer corpus -max_total_time=10\n\n"
        f"afl:\n\tafl-clang-fast -std=c99 -O2 -fsanitize=address,undefined -DMS_FUZZ_STANDALONE {safe_mod}.c {safe_mod}_fuzz.c -o {safe_mod}_afl\n\tafl-fuzz -i corpus -o findings -- ./{safe_mod}_afl @@\n"
    )
    (out_dir / "Makefile.fuzz").write_text(mk_f, encoding="utf-8")

    seeds: List[bytes] = [b"", b"\x00\x1b/..\r\n\x80\xff", b"\xff" * 32]
    def walk_seeds(e):
        if isinstance(e, tuple):
            if e[0] == "bytes" and e[2] and len(e[2]) <= 512 and e[2] not in seeds and len(seeds) < 16:
                seeds.append(e[2])
            for x in e:
                walk_seeds(x)
        elif isinstance(e, list):
            for x in e:
                walk_seeds(x)
        elif isinstance(e, dict):
            for v in e.values():
                walk_seeds(v)
    walk_seeds(prog["tests"])
    walk_seeds(prog["fns"])
    cdir = out_dir / "corpus"
    cdir.mkdir(parents=True, exist_ok=True)
    for idx, bs in enumerate(seeds):
        (cdir / f"seed_{idx:02d}.bin").write_bytes(bs)
    return 4, len(seeds)


def _smt_sort(ty: Any) -> Optional[str]:
    if ty in INT_BOUNDS:
        return "Int"
    if ty == "bool":
        return "Bool"
    return None


def _smt_expr(e: Any, declared: Set[str], env_map: Dict[str, str]) -> Optional[str]:
    k = e[0]
    if k == "int":
        v = e[2]
        return f"(- {-v})" if v < 0 else str(v)
    if k == "bool":
        return "true" if e[2] else "false"
    if k == "var":
        mapped = env_map.get(e[2], e[2])
        return mapped if mapped in declared else None
    if k == "old":
        inner = e[2]
        if inner[0] == "var":
            s = f"old_{inner[2]}"
            return s if s in declared else None
        if inner[0] == "field" and inner[2][0] == "var":
            s = f"old_{inner[2][2]}__{inner[3]}"
            return s if s in declared else None
        return None
    if k == "field":
        if e[2][0] == "var":
            base = env_map.get(e[2][2], e[2][2])
            s = f"{base}__{e[3]}"
            return s if s in declared else None
        if e[2][0] == "old" and e[2][2][0] == "var":
            s = f"old_{e[2][2][2]}__{e[3]}"
            return s if s in declared else None
        return None
    if k == "call" and e[2] == "len" and len(e[3]) == 1 and e[3][0][0] == "var":
        s = f"len_{e[3][0][2]}"
        return s if s in declared else None
    if k == "cast":
        return _smt_expr(e[2], declared, env_map)
    if k == "unary":
        inner = _smt_expr(e[3], declared, env_map)
        if inner is None:
            return None
        return f"(not {inner})" if e[2] == "!" else f"(- {inner})"
    if k == "binop":
        op, l, r = e[2], _smt_expr(e[3], declared, env_map), _smt_expr(e[4], declared, env_map)
        if l is None or r is None:
            return None
        if op == "!=":
            return f"(not (= {l} {r}))"
        m = {"+": "+", "-": "-", "*": "*", "/": "div", "%": "mod", "==": "=", "<": "<", "<=": "<=", ">": ">", ">=": ">=", "&&": "and", "||": "or", "==>": "=>"}.get(op)
        return f"({m} {l} {r})" if m else None
    return None


def emit_smt2(prog: Dict[str, Any], fpath: pathlib.Path, goals: List[Tuple[str, str, str]]) -> str:
    recs = {r["name"]: r for r in prog["records"]}
    lines = [
        "; Mangi Shanti (`ms prove --smt2`) SMT-LIB 2.6 Verification Conditions",
        f"; Source: {fpath}",
        "; Precondition queries expect `sat`; negated proof obligations expect `unsat`.",
        "(set-logic QF_NIA)",
        "",
    ]
    declared_consts: Set[str] = set()
    for c in prog["consts"]:
        s = _smt_sort(c["ty"])
        cv = _smt_expr(c["value"], declared_consts, {})
        if s and cv is not None:
            lines.append(f"(declare-const {c['name']} {s})")
            lines.append(f"(assert (= {c['name']} {cv}))")
            declared_consts.add(c["name"])

    def bind_ret(rv, fn_d, declared, env_map):
        bound = False
        if rv[0] == "record_lit":
            rname, fs = rv[2], rv[3]
            for fnm, fv in fs:
                vs = _smt_expr(fv, declared, env_map)
                rf = f"result__{fnm}"
                if vs is not None and rf in declared:
                    lines.append(f"  (assert (= {rf} {vs}))")
            if rname in recs:
                renv = dict(env_map)
                for fnm, _ in recs[rname]["fields"]:
                    renv[fnm] = f"result__{fnm}"
                for idx, inv in enumerate(recs[rname]["invariants"]):
                    is_smt = _smt_expr(inv, declared, renv)
                    if is_smt is not None:
                        lines.append(f"  ; Record `{rname}` invariant #{idx} proof obligation")
                        lines.append(f"  (push 1)\n  (assert (not {is_smt}))\n  (check-sat)\n  (pop 1)")
            bound = True
        else:
            vs = _smt_expr(rv, declared, env_map)
            if vs is not None and "result" in declared:
                lines.append(f"  (assert (= result {vs}))")
                bound = True
        if bound:
            for idx, ens in enumerate(fn_d["ensures"]):
                es = _smt_expr(ens, declared, env_map)
                if es is not None:
                    lines.append(f"  ; Postcondition `{fn_d['name']}`::ensures_{idx} (expect unsat)")
                    lines.append(f"  (push 1)\n  (assert (not {es}))\n  (check-sat)\n  (pop 1)")

    for f in prog["fns"]:
        lines.append(f"\n; === Function `{f['name']}` ===\n(push 1)")
        declared = set(declared_consts)
        env_map: Dict[str, str] = {}
        for pn, _, pt in f["params"]:
            s = _smt_sort(pt)
            if s:
                lines.append(f"  (declare-const {pn} {s})\n  (declare-const old_{pn} {s})\n  (assert (= old_{pn} {pn}))")
                if pt in INT_BOUNDS:
                    lo, hi = INT_BOUNDS[pt]
                    lines.append(f"  (assert (and (<= {lo} {pn}) (<= {pn} {hi})))")
                declared.update([pn, f"old_{pn}"])
            elif pt in {"bytes", "buf"} or (isinstance(pt, tuple) and pt[0] == "array"):
                lines.append(f"  (declare-const len_{pn} Int)\n  (assert (>= len_{pn} 0))")
                declared.add(f"len_{pn}")
            elif pt in recs:
                penv = {}
                for fnm, fty in recs[pt]["fields"]:
                    fs = _smt_sort(fty)
                    if fs:
                        pf, opf = f"{pn}__{fnm}", f"old_{pn}__{fnm}"
                        lines.append(f"  (declare-const {pf} {fs})\n  (declare-const {opf} {fs})\n  (assert (= {opf} {pf}))")
                        if fty in INT_BOUNDS:
                            lo, hi = INT_BOUNDS[fty]
                            lines.append(f"  (assert (and (<= {lo} {pf}) (<= {pf} {hi})))")
                        declared.update([pf, opf])
                        penv[fnm] = pf
                for inv in recs[pt]["invariants"]:
                    is_smt = _smt_expr(inv, declared, penv)
                    if is_smt is not None:
                        lines.append(f"  (assert {is_smt})")
        rs = _smt_sort(f["ret_ty"])
        if rs:
            lines.append(f"  (declare-const result {rs})")
            declared.add("result")
        elif f["ret_ty"] in recs:
            for fnm, fty in recs[f["ret_ty"]]["fields"]:
                fs = _smt_sort(fty)
                if fs:
                    lines.append(f"  (declare-const result__{fnm} {fs})")
                    declared.add(f"result__{fnm}")
        for req in f["requires"]:
            r_smt = _smt_expr(req, declared, env_map)
            if r_smt is not None:
                lines.append(f"  (assert {r_smt})")
        lines.append("  ; Precondition satisfiability (expect sat)\n  (check-sat)")

        ssa = 0
        for st in f["body"]["stmts"]:
            sk = st[0]
            if sk == "let":
                vs = _smt_expr(st[4], declared, env_map)
                if vs is None:
                    break
                ssa += 1
                sn = f"ssa_{st[1]}_{ssa}"
                bsort = "Bool" if (st[3] == "bool" or vs in {"true", "false"} or vs.startswith(("(=", "(<", "(>", "(not", "(and", "(or", "(=>"))) else "Int"
                lines.append(f"  (declare-const {sn} {bsort})\n  (assert (= {sn} {vs}))")
                declared.add(sn)
                env_map[st[1]] = sn
            elif sk == "unpack" and st[3][0] == "var" and st[1] in recs:
                fdict = dict(recs[st[1]]["fields"])
                for fnm in st[2]:
                    fs = _smt_sort(fdict.get(fnm))
                    sf = f"{st[3][2]}__{fnm}"
                    if fs and sf in declared:
                        ssa += 1
                        sn = f"ssa_{fnm}_{ssa}"
                        lines.append(f"  (declare-const {sn} {fs})\n  (assert (= {sn} {sf}))")
                        declared.add(sn)
                        env_map[fnm] = sn
            elif sk == "return" and st[1] is not None:
                bind_ret(st[1], f, declared, env_map)
                break
            elif sk in {"if", "while"}:
                break
        else:
            if f["body"]["tail"] is not None:
                bind_ret(f["body"]["tail"], f, declared, env_map)

        for fn_n, gn, det in goals:
            if fn_n == f["name"]:
                lines.append(f"  ; [ms-prover PASS] {gn} -> {det}")
        lines.append("(pop 1)")
    return "\n".join(lines) + "\n"


SARIF_RULES = [
    ("MS-SYNTAX", "SyntaxError", "Mangi Shanti lexical or parser error"),
    ("MS-TYPE", "TypeCheckError", "Static type system mismatch"),
    ("MS-CWE-125", "OutOfBoundsAccess", "CWE-125: Unproven slice or buffer bounds access"),
    ("MS-CWE-190", "IntegerOverflow", "CWE-190: Arithmetic overflow or narrowing conversion"),
    ("MS-CWE-191", "IntegerUnderflow", "CWE-191: Unsigned arithmetic underflow"),
    ("MS-CWE-284", "CapabilityViolation", "CWE-284: Undeclared capability or @total/@never_panics violation"),
    ("MS-CWE-369", "DivideByZero", "CWE-369: Unproven non-zero divisor or modulus"),
    ("MS-CWE-401", "LinearResourceError", "CWE-401/415: Linear value leak, use-after-move, or branch asymmetry"),
    ("MS-CWE-703", "ContractFailure", "CWE-703: Unproven precondition, postcondition, or invariant"),
    ("MS-CWE-758", "UnboundedShift", "CWE-758: Bit-shift count may exceed bit-width"),
    ("MS-CWE-835", "NonTermination", "CWE-835: Loop missing or non-decreasing termination measure"),
]


def classify_sarif_rule(stage: str, msg: str) -> str:
    if stage == "syntax":
        return "MS-SYNTAX"
    m = msg.lower()
    if "decreas" in m or "terminat" in m:
        return "MS-CWE-835"
    if stage == "capability" or "capabilit" in m or "not in caller" in m or "uses [" in m or "@total" in m or "@never_panics" in m:
        return "MS-CWE-284"
    if stage == "move" or "linear" in m or "not consumed" in m or "unconsumed" in m or "moved" in m:
        return "MS-CWE-401"
    if "negat" in m or "neg " in m:
        return "MS-CWE-190"
    if "underflow" in m or ("[-" in m and ("arith_bounds" in m or "- result" in m)):
        return "MS-CWE-191"
    if "in_bounds" in m or "index into" in m or "out of bounds" in m or "out-of-bounds" in m:
        return "MS-CWE-125"
    if "divisor" in m or "divide by zero" in m or "modulo by zero" in m:
        return "MS-CWE-369"
    if "shift" in m:
        return "MS-CWE-758"
    if "arith_bounds" in m or "cast" in m or "overflow" in m or "fits `" in m or "narrow" in m:
        return "MS-CWE-190"
    if stage == "proof":
        return "MS-CWE-703"
    return "MS-TYPE"


def build_sarif_payload(
    fpath: pathlib.Path,
    findings: List[Dict[str, Any]],
    summary: Optional[Dict[str, Any]] = None,
) -> Dict[str, Any]:
    uri = str(fpath).replace("\\", "/")
    if uri.startswith("./"):
        uri = uri[2:]
    invocation: Dict[str, Any] = {"executionSuccessful": len(findings) == 0}
    if summary is not None:
        invocation["properties"] = summary
    return {
        "$schema": "https://json.schemastore.org/sarif-2.1.0.json",
        "version": "2.1.0",
        "runs": [
            {
                "tool": {
                    "driver": {
                        "name": "Mangi Shanti (`ms`) Formal Verifier",
                        "semanticVersion": "0.1.0",
                        "informationUri": "https://github.com/raghavkhandal72-coder/mangi-shanti",
                        "rules": [
                            {
                                "id": rid,
                                "name": rname,
                                "shortDescription": {"text": desc},
                                "defaultConfiguration": {"level": "error"},
                            }
                            for rid, rname, desc in SARIF_RULES
                        ],
                    }
                },
                "results": [
                    {
                        "ruleId": f["ruleId"],
                        "level": "error",
                        "message": {"text": f["message"]},
                        "locations": [
                            {
                                "physicalLocation": {
                                    "artifactLocation": {"uri": uri},
                                    "region": {
                                        "startLine": max(1, int(f["line"])),
                                        "startColumn": max(1, int(f["col"])),
                                    },
                                }
                            }
                        ],
                    }
                    for f in findings
                ],
                "invocations": [invocation],
            }
        ],
    }


def run_bench_cli(files: List[str]) -> int:
    print("Mangi Shanti (`ms bench`) - Reference Verifier Timing")
    total_goals = 0
    total_parse_ms = 0.0
    total_check_ms = 0.0
    total_prove_ms = 0.0
    for raw in files:
        fpath = pathlib.Path(raw)
        src = fpath.read_text(encoding="utf-8")
        t0 = time.perf_counter()
        prog = Parser(tokenize(src)).parse_program()
        parse_ms = (time.perf_counter() - t0) * 1000.0
        t1 = time.perf_counter()
        check_program(prog)
        check_ms = (time.perf_counter() - t1) * 1000.0
        t2 = time.perf_counter()
        goals = verify_program(prog)
        prove_ms = (time.perf_counter() - t2) * 1000.0
        gcount = len(goals)
        total_goals += gcount
        total_parse_ms += parse_ms
        total_check_ms += check_ms
        total_prove_ms += prove_ms
        print(
            f"  [BENCH] {raw:<30} | goals={gcount:>3} | parse={parse_ms:>5.2f}ms | check={check_ms:>5.2f}ms | prove={prove_ms:>6.2f}ms | total={parse_ms + check_ms + prove_ms:>6.2f}ms"
        )
    grand = total_parse_ms + total_check_ms + total_prove_ms
    gps = (total_goals / (grand / 1000.0)) if grand > 0 else 0.0
    print(
        f"TOTAL: {len(files)} file(s), {total_goals} proof goals in {grand:.2f}ms "
        f"(parse={total_parse_ms:.2f}ms, check={total_check_ms:.2f}ms, prove={total_prove_ms:.2f}ms, {gps:.0f} goals/sec)"
    )
    return 0


def main(argv: List[str]) -> int:
    if len(argv) < 3:
        print("Usage: ms <check|prove|test|run|emit-rattle|emit-c|emit-fuzz|bench> <file.ms> [--json | --smt2 | --sarif] [--sarif-out PATH] [--stdin TEXT] [--out DIR] [--name CRATE]")
        return 2
    cmd = argv[1]
    if cmd == "bench":
        return run_bench_cli(argv[2:])
    fpath = pathlib.Path(argv[2])
    as_sarif = "--sarif" in argv
    sarif_out = pathlib.Path(argv[argv.index("--sarif-out") + 1]) if "--sarif-out" in argv and argv.index("--sarif-out") + 1 < len(argv) else None
    src = fpath.read_text(encoding="utf-8")
    try:
        prog = Parser(tokenize(src)).parse_program()
        check_program(prog)
        if cmd == "check":
            print(f"CHECK OK: {fpath} ({len(prog['records'])} records, {len(prog['fns'])} functions, {len(prog['tests'])} tests)")
            return 0
        goals = verify_program(prog)
        if cmd == "prove":
            sarif_summary = {
                "language": "Mangi Shanti (ms)",
                "targetBackend": "Rattle/AnTT (x86_64-linux)",
                "records": len(prog["records"]),
                "functions": len(prog["fns"]),
                "tests": len(prog["tests"]),
                "dischargedGoals": len(goals),
            }
            if sarif_out is not None:
                sarif_out.write_text(json.dumps(build_sarif_payload(fpath, [], sarif_summary), indent=2) + "\n", encoding="utf-8")
            if as_sarif:
                print(json.dumps(build_sarif_payload(fpath, [], sarif_summary), indent=2))
            elif "--smt2" in argv:
                print(emit_smt2(prog, fpath, goals), end="")
            elif "--json" in argv:
                payload = {
                    "file": str(fpath),
                    "language": "Mangi Shanti (ms)",
                    "target_backend": "Rattle/AnTT (x86_64-linux)",
                    "summary": {
                        "records": len(prog["records"]),
                        "functions": len(prog["fns"]),
                        "tests": len(prog["tests"]),
                        "total_goals": len(goals),
                        "discharged_goals": len(goals),
                        "status": "VERIFIED",
                    },
                    "functions": [
                        {
                            "name": f["name"],
                            "is_total": f["is_total"],
                            "never_panics": f["never_panics"],
                            "uses": sorted(f["uses"]),
                        }
                        for f in prog["fns"]
                    ],
                    "goals": [
                        {"fn": fn_n, "goal": gn, "detail": det, "status": "PASS"}
                        for fn_n, gn, det in goals
                    ],
                }
                print(json.dumps(payload, indent=2))
            else:
                print(f"PROOF CERTIFICATE OK: {fpath} ({len(goals)} goals statically discharged)")
                for fn_n, gn, det in goals:
                    print(f"  [PASS] {fn_n}::{gn} -> {det}")
            return 0
        if cmd == "test":
            print(f"Verified {len(goals)} static proof goals; running {len(prog['tests'])} @test(s)...")
            for t in prog["tests"]:
                _, _, _, steps = run_vm(prog, f"__test__{t['name']}")
                print(f"  [PASS] test `{t['name']}` ({steps} VM steps)")
            return 0
        if cmd == "run":
            stdin_b = b""
            if "--stdin" in argv:
                stdin_b = argv[argv.index("--stdin") + 1].encode("utf-8")
            rv, out_b, logs, steps = run_vm(prog, "main", stdin_b)
            print(f"RUN OK ({len(goals)} static goals, {steps} VM steps, return={rv})")
            if out_b:
                print(f"--- stdout ---\n{out_b.decode('utf-8', errors='replace')}")
            if logs:
                print(f"--- capability audit log ({len(logs)} events) ---")
                for lg in logs:
                    print(f"  {lg}")
            return 0
        if cmd == "emit-rattle":
            out_dir = pathlib.Path(argv[argv.index("--out") + 1]) if "--out" in argv else pathlib.Path("rattle_out")
            cname = argv[argv.index("--name") + 1] if "--name" in argv else fpath.stem
            cnt = emit_rattle_files(prog, cname, out_dir)
            print(f"EMIT-RATTLE OK: wrote {cnt} files to {out_dir}")
            return 0
        if cmd == "emit-c":
            out_dir = pathlib.Path(argv[argv.index("--out") + 1]) if "--out" in argv else pathlib.Path("c_out")
            mname = argv[argv.index("--name") + 1] if "--name" in argv else fpath.stem
            cnt = emit_c_files(prog, mname, out_dir)
            print(f"EMIT-C OK: wrote {cnt} C99 files to {out_dir}")
            return 0
        if cmd == "emit-fuzz":
            out_dir = pathlib.Path(argv[argv.index("--out") + 1]) if "--out" in argv else pathlib.Path("fuzz_out")
            mname = argv[argv.index("--name") + 1] if "--name" in argv else fpath.stem
            cnt, scnt = emit_fuzz_files(prog, mname, out_dir)
            print(f"EMIT-FUZZ OK: wrote {cnt} files + {scnt} corpus seeds to {out_dir}")
            return 0
    except MsError as err:
        if as_sarif or sarif_out is not None:
            finding = {
                "ruleId": classify_sarif_rule(err.stage, err.msg),
                "line": err.span.line if err.span else 1,
                "col": err.span.col if err.span else 1,
                "message": err.msg,
            }
            payload_text = json.dumps(build_sarif_payload(fpath, [finding]), indent=2)
            if sarif_out is not None:
                sarif_out.write_text(payload_text + "\n", encoding="utf-8")
            if as_sarif:
                print(payload_text)
            return 1
        print(str(err), file=sys.stderr)
        return 1
    return 2
    return 2


if __name__ == "__main__":
    raise SystemExit(main(sys.argv))
