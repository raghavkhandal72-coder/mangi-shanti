# Mangi Shanti (`ms`) — Language Design & Rattle Reverse-Engineering Specification

> **Workspace location:** `E:\mangi_shanti` (strictly on `E:\`)  
> **Toolchain:** Pure Rust (`rustc 1.99.1`, `cargo 1.99.1`), zero third-party crate dependencies (works completely offline on Windows and Linux).

---

## 1. Purpose & Design Philosophy

**Mangi Shanti (`ms`)** is a formally verified systems, security-parser, and invariant-safe business logic language derived from a full reverse-engineering of Anthropic's **Rattle (`E:\rattle\rattle`)** compiler architecture.

Mangi Shanti solves four production failure classes that dominate systems and infrastructure security (Chrome/Wuffs parsers, BoringSSL/Fiat-Crypto arithmetic, Cloud/Borg quota accounting, and AI Agent tool sandboxing):

1. **Zero Integer Overflow / Underflow / Div-by-Zero:** Every arithmetic operator (`+`, `-`, `*`, `/`, `%`, `as`) generates static proof obligations bounded by path-sensitive intervals and symbolic constraints.
2. **Zero Out-of-Bounds Array / Byte-Slice Indexing:** Indexing (`buf[i]`) is only accepted when the verifier statically proves `0 <= i && i < len(buf)`.
3. **Linear / Affine Ownership & Mutability Safety:** Non-`Copy` / linear values (e.g., capability handles, owned buffers, invoices) must be consumed cleanly without use-after-move or double-free.
4. **Compile-Time Capability & Side-Effect Confinement:** Every function declares its allowed capability effects (`uses [none]`, `uses [stdin, stdout]`, `uses [audit]`, etc.). Pure functions cannot invoke syscalls or mutate external state; callers can only exercise the subset of capabilities they declare.
5. **Inductive Loop Invariants, Termination & Function Contracts:** `requires`, `ensures`, `invariant`, and `decreases` clauses are verified statically via symbolic interval + linear arithmetic propagation, executed safely on a deterministic capability-audited MIR VM (`ms run`), tested via `@test` blocks (`ms test`), and transpiled directly to Rattle/AnTT (`ms emit-rattle`).

---

## 2. Reverse-Engineered Mapping from Rattle (`E:\rattle\rattle\compiler`)

| Stage in Rattle | Rattle Design Principle Observed | Realization in Mangi Shanti (`E:\mangi_shanti`) |
| :--- | :--- | :--- |
| `compiler/syntax` | Deterministic non-backtracking parser, perfect-hashed keyword table (`keyword.rt`), tracked source `Span`s, non-panicking AST | `crates/ms-syntax`: O(1) keyword table + lexer (`TokenKind`, `Span`) + Pratt & recursive-descent parser with clean structural spans & diagnostics |
| `compiler/types` & `typeck` | Flat per-item type descriptors, type invariants, strict signature checking | `crates/ms-types`: Static type checker supporting `u8`, `u16`, `u32`, `u64`, `i64`, `bool`, `bytes`/`[u8]`, `Vec<u8>`, `record` types with field `invariant`s, and capability sets |
| `compiler/elaborate`, `body`, `borrowck` | Structured MIR with explicit places, move flags, linear non-drop values, ownership/loan tracking (`specs/Moves.antt`) | `crates/ms-mir` + linear move checker: lowers checked AST into SSA/structured MIR (`Local`, `Stmt`, `Terminator`, `Place`) & statically rejects use-after-move / linear leak |
| `compiler/proving` (`statements`, `derivation`, `goals`, `prover`) | `total`/`partial` triples over `(allows, pre, run, post)`, `requires`/`ensures`, `loop-x-invariant` + `decreases` measure, path-sensitive facts, `omega`/`grind` arithmetic discharge | `crates/ms-prover`: Path-sensitive abstract domain (intervals + symbolic linear inequalities + branch condition refinement + loop invariant induction + `decreases` ranking check + call pre/post/capability verification) |
| `compiler/proving/goals/system_calls.rt` & `library/std/specs/System/Io.antt` | Per-call effect whitelist (`OnlyTransfers`, `no_effects`) & `IoLog` trace | Explicit `uses [...]` capability effect solver + VM runtime `SyscallAuditLog` |
| `compiler/interpreter` | Deterministic MIR interpreter (`program.run`) catching overflow/OOB/effects before native codegen | `crates/ms-vm`: Zero-panic MIR interpreter executing verified programs & `@test` assertions with step/call fuel and syscall audit |
| `rattle/*.rt` + `antt/*.antt` | Multi-crate `.rt` + `specs/*.antt` + `proofs/Invariants.antt` + `proofs/Lib.antt` + `BUILD.bazel` | `crates/ms-rattle`: Clean source-to-source transpiler emitting valid Rattle `.rt`, `.antt`, and Bazel files from `.ms` |

---

## 3. Concrete Language Grammar (`.ms`)

```text
program     := item*
item        := capability_decl? fn_decl | record_decl | test_decl
record_decl := "record" Ident "{" field_decl* invariant_clause* "}"
field_decl  := Ident ":" Type ","
invariant_clause := "invariant" "{" expr "}"
fn_decl     := ("@total" | "@never_panics")* "pub"? "fn" Ident "(" params? ")" ("->" Type)?
               uses_clause? clause* block
uses_clause := "uses" "[" ident_list? "]"
clause      := ("requires" | "ensures") "{" expr "}"
test_decl   := "@test" Ident block
block       := "{" stmt* tail_expr? "}"
stmt        := "let" "mut"? Ident (":" Type)? "=" expr ";"
             | Ident ("[" expr "]")? "=" expr ";"
             | "if" expr block ("else" (block | if_stmt))?
             | "while" expr invariant_clause* decreases_clause? block
             | "return" expr? ";"
             | expr ";"
decreases_clause := "decreases" "{" expr "}"
```

### Supported Types
- Scalar unsigned/signed: `u8`, `u16`, `u32`, `u64`, `i64`, `bool`
- Linear/slice collections: `bytes` (borrowed read-only `&[u8]`), `buf` (owned mutable growable byte buffer, affine/linear unless cloned), `[T; N]` fixed-size array
- User `record` types (optionally `linear record Name` requiring explicit consumption/move, plus `invariant { ... }` verified at every construction and mutation!)
- Tuple/Result-free clarity: explicit multi-field returns via `record` or scalar primitives + `i64` status / boolean contracts

### Special Specification Expressions Inside Clauses
- `result` inside `ensures` (refers to function return value)
- `old(x)` inside `ensures` (refers to parameter's entry value, e.g. `old(tokens)` or `len(old(b))`)
- `len(x)` on `bytes` / `buf` / `[T; N]`
- `forall(i, lo, hi, cond)` or `sum_mod` / symbolic bounds in invariants

---

## 4. Static Verifier Architecture (`crates/ms-prover`)

Instead of relying on an un-installed external binary, `ms-prover` runs a sound, fast **3-layer verification engine** right inside `ms`:

1. **Layer 1 — Linear & Move Safety Analyzer:**
   - Tracks `Owned | Moved | LinearUnconsumed` per variable at every statement and control-flow join.
   - Rejects reading a moved `buf`/`linear record` and rejects dropping an unconsumed `linear record` at scope exit or before overwrite.
2. **Layer 2 — Capability & Effect Soundness Checker:**
   - Default capability set is `uses []` (pure / `no_effects`).
   - Built-in effects: `stdin`, `stdout`, `clock`, `audit`.
   - Every function call `g(...)` inside `f(...)` requires `g.uses ⊆ f.uses`.
   - `@never_panics` forbids any unproved division/bounds/overflow goal.
   - `@total` requires `decreases { metric }` on every `while` loop (and recursive calls strictly decreasing nonnegative integer measure).
3. **Layer 3 — Path-Sensitive Interval & Relational Constraint Solver (`omega`-style):**
   - Abstract state maps every scalar/length variable `v` to `[min, max]` bounds AND tracks relational differences `a - b <= c` (Difference-Bound / Octagon-lite propagation + linear equalities/substitutions!).
   - Branch conditions (`if a < b`, `if x <= 120 && x >= 10`, `while i < n`) split and tighten both true/false path states.
   - **Inductive Loop Verification:**
     1. *Entry:* Before loop entry, prove every `invariant { I }`.
     2. *Condition & Bounds:* Assume `I && cond`; prove loop body executes with zero overflow/OOB, preserves `I`, and strictly decreases `decreases` (`new_m < old_m && old_m >= 0` -> actually `new_m < old_m` and `new_m >= 0`).
     3. *Exit:* After loop, assume `I && !cond` to verify subsequent statements and `ensures`.
   - **Proof Certificate Output:** Every checked function records concrete named goals (`overflow_add`, `in_bounds`, `requires_callee`, `loop_invariant_entry`, `loop_invariant_preserved`, `decreases_measure`, `ensures_post`, `record_invariant`, `capability_subset`) with PASS/FAIL + counterexample witness!

---

## 5. Google-Grade Showcase Suite (`E:\mangi_shanti\examples\`)

1. **`01_varint_wire.ms`** — Chrome / Protobuf / Wuffs style **Zero-CVE LEB128 Varint & Tagged Frame Parser** (`@total`, `@never_panics`, `uses []`): parses untrusted wire byte slices with proven bounds, capped continuation shifts (`u64` never overflows), and round-trip frame validation.
2. **`02_integrity_crypto.ms`** — BoringSSL / Fiat-Crypto style **Verified Adler-32 & Modulo Checksum Engine** (`@total`, `@never_panics`, `uses []`): computes RFC 1950 Adler-32 (`MOD = 65521`) and GS1 Mod-10 check digits with proven modulo invariants (`s1 < 65521`, `s2 < 65521`) and zero arithmetic overflow.
3. **`03_agent_sandbox.ms`** — DeepMind / Antigravity / gVisor style **Capability-Sandboxed Agent Stream Filter** (`@never_panics`, `uses [stdin, stdout]`): strips control characters and caps output bytes while proving pure sanitizer helpers have `uses []` and total I/O only uses `stdin`/`stdout`.
4. **`04_cloud_quota.ms`** — Cloud / Borg SRE style **Invariant-Proven Token Bucket & Ledger** (`@total`, `@never_panics`, `uses [audit]`): models rate-limiter refills & deductions preserving `0 <= tokens && tokens <= capacity` and strict ledger balance conservation (`linear record`).
5. **`05_aidc_tspl.ms`** — Maxima Engineering AIDC shipping-label coordinate validator & GS1 EAN-13 verifier, showing local industrial protocol safety alongside cloud/security infra.
