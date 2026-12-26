use crate::c_emit::{build_fn_env, c_fn_name, c_ident, c_ty, emit_c99_bundle, emit_c_expr, sanitize_ident};
use ms_syntax::ast::*;
use ms_types::{CheckedFn, CheckedProgram, Ty};
use std::collections::{BTreeMap, HashMap};

#[derive(Clone, Debug)]
pub struct FuzzBundle {
    pub mod_name: String,
    pub text_files: BTreeMap<String, String>,
    pub bin_files: BTreeMap<String, Vec<u8>>,
}

fn is_fuzzable_ty(ty: &Ty) -> bool {
    matches!(
        ty,
        Ty::U8 | Ty::U16 | Ty::U32 | Ty::U64 | Ty::I64 | Ty::Bool | Ty::Bytes
    )
}

fn collect_conjuncts<'a>(e: &'a Expr, out: &mut Vec<&'a Expr>) {
    if let ExprKind::Binary {
        op: BinOp::And,
        left,
        right,
    } = &e.kind
    {
        collect_conjuncts(left, out);
        collect_conjuncts(right, out);
    } else {
        out.push(e);
    }
}

fn extract_scalar_bounds(requires: &[Expr], pname: &str) -> (i128, i128) {
    let mut lo: i128 = 0;
    let mut hi: i128 = i128::MAX;
    let mut conjuncts = Vec::new();
    for r in requires {
        collect_conjuncts(r, &mut conjuncts);
    }
    for c in conjuncts {
        if let ExprKind::Binary { op, left, right } = &c.kind {
            if let (ExprKind::Ident(id), ExprKind::Int(v)) = (&left.kind, &right.kind) {
                if id == pname {
                    match op {
                        BinOp::Ge => lo = lo.max(*v),
                        BinOp::Gt => lo = lo.max(v.saturating_add(1)),
                        BinOp::Le => hi = hi.min(*v),
                        BinOp::Lt => hi = hi.min(v.saturating_sub(1)),
                        BinOp::Eq => {
                            lo = lo.max(*v);
                            hi = hi.min(*v);
                        }
                        _ => {}
                    }
                }
            } else if let (ExprKind::Int(v), ExprKind::Ident(id)) = (&left.kind, &right.kind) {
                if id == pname {
                    match op {
                        BinOp::Le => lo = lo.max(*v),
                        BinOp::Lt => lo = lo.max(v.saturating_add(1)),
                        BinOp::Ge => hi = hi.min(*v),
                        BinOp::Gt => hi = hi.min(v.saturating_sub(1)),
                        BinOp::Eq => {
                            lo = lo.max(*v);
                            hi = hi.min(*v);
                        }
                        _ => {}
                    }
                }
            }
        }
    }
    (lo, hi)
}

fn extract_bytes_alignment(requires: &[Expr], pname: &str) -> u64 {
    let mut conjuncts = Vec::new();
    for r in requires {
        collect_conjuncts(r, &mut conjuncts);
    }
    for c in conjuncts {
        if let ExprKind::Binary {
            op: BinOp::Eq,
            left,
            right,
        } = &c.kind
        {
            if let ExprKind::Int(0) = &right.kind {
                if let ExprKind::Binary {
                    op: BinOp::Rem,
                    left: m_l,
                    right: m_r,
                } = &left.kind
                {
                    if let (
                        ExprKind::Call { callee, args },
                        ExprKind::Int(mod_v),
                    ) = (&m_l.kind, &m_r.kind)
                    {
                        if callee == "len"
                            && args.len() == 1
                            && *mod_v > 1
                            && *mod_v <= 64
                        {
                            if let ExprKind::Ident(id) = &args[0].kind {
                                if id == pname {
                                    return *mod_v as u64;
                                }
                            }
                        }
                    }
                }
            }
        }
    }
    1
}

fn collect_byte_seeds_expr(e: &Expr, out: &mut Vec<Vec<u8>>) {
    match &e.kind {
        ExprKind::ByteStr(bs) if !bs.is_empty() && bs.len() <= 512 => {
            if !out.contains(bs) && out.len() < 16 {
                out.push(bs.clone());
            }
        }
        ExprKind::Unary { expr: inner, .. }
        | ExprKind::Cast { expr: inner, .. }
        | ExprKind::Borrow { expr: inner }
        | ExprKind::Field { base: inner, .. }
        | ExprKind::Old(inner) => collect_byte_seeds_expr(inner, out),
        ExprKind::Binary { left, right, .. } | ExprKind::Index { base: left, index: right } => {
            collect_byte_seeds_expr(left, out);
            collect_byte_seeds_expr(right, out);
        }
        ExprKind::Call { args, .. } | ExprKind::ArrayLit(args) => {
            for a in args {
                collect_byte_seeds_expr(a, out);
            }
        }
        ExprKind::MethodCall { receiver, args, .. } => {
            collect_byte_seeds_expr(receiver, out);
            for a in args {
                collect_byte_seeds_expr(a, out);
            }
        }
        ExprKind::RecordLit { fields, .. } => {
            for (_, v) in fields {
                collect_byte_seeds_expr(v, out);
            }
        }
        ExprKind::ArrayRepeat { val, .. } => collect_byte_seeds_expr(val, out),
        _ => {}
    }
}

fn collect_byte_seeds_blk(blk: &Block, out: &mut Vec<Vec<u8>>) {
    for s in &blk.stmts {
        match s {
            Stmt::Let { value, .. } | Stmt::Unpack { value, .. } | Stmt::Assign { value, .. } => {
                collect_byte_seeds_expr(value, out);
            }
            Stmt::If {
                cond,
                then_blk,
                else_blk,
                ..
            } => {
                collect_byte_seeds_expr(cond, out);
                collect_byte_seeds_blk(then_blk, out);
                if let Some(eb) = else_blk {
                    collect_byte_seeds_blk(eb, out);
                }
            }
            Stmt::While { cond, body, .. } => {
                collect_byte_seeds_expr(cond, out);
                collect_byte_seeds_blk(body, out);
            }
            Stmt::Return { value: Some(v), .. } => collect_byte_seeds_expr(v, out),
            Stmt::Assert { cond, .. } | Stmt::Expr { expr: cond, .. } => {
                collect_byte_seeds_expr(cond, out);
            }
            Stmt::Return { value: None, .. } => {}
        }
    }
    if let Some(tail) = &blk.tail {
        collect_byte_seeds_expr(tail, out);
    }
}

fn emit_fuzz_target_call(f: &CheckedFn, prog: &CheckedProgram, out: &mut String) {
    let env: HashMap<String, Ty> = build_fn_env(f, prog);
    out.push_str(&format!("    /* Target: `{}` */\n    {{\n", f.name));
    out.push_str("        const uint8_t *cur = data;\n");
    out.push_str("        size_t rem = size;\n");

    let mut arg_names = Vec::new();
    for p in &f.params {
        let cname = c_ident(&p.name);
        arg_names.push(cname.clone());
        match &p.ty {
            Ty::Bytes => {
                let align = extract_bytes_alignment(&f.requires, &p.name);
                out.push_str(&format!(
                    "        size_t {cname}_n = rem > 256u ? 256u : rem;\n"
                ));
                if align > 1 {
                    out.push_str(&format!(
                        "        {cname}_n -= ({cname}_n % {align}u);\n"
                    ));
                }
                out.push_str(&format!(
                    "        ms_bytes_t {cname} = ms_bytes_from_ptr((cur && {cname}_n > 0u) ? cur : (const uint8_t *)\"\", {cname}_n);\n"
                ));
                out.push_str(&format!(
                    "        if (rem >= {cname}_n) {{ cur += {cname}_n; rem -= {cname}_n; }}\n"
                ));
            }
            Ty::Bool => {
                out.push_str(&format!(
                    "        bool {cname} = (ms_fuzz_u64(&cur, &rem) & 1u) != 0u;\n"
                ));
            }
            Ty::I64 => {
                out.push_str(&format!(
                    "        int64_t {cname} = (int64_t)ms_fuzz_u64(&cur, &rem);\n"
                ));
            }
            ty if ty.is_int() => {
                let (lo, hi) = extract_scalar_bounds(&f.requires, &p.name);
                let cty = c_ty(ty);
                let raw_name = format!("_raw_{cname}");
                out.push_str(&format!(
                    "        uint64_t {raw_name} = ms_fuzz_u64(&cur, &rem);\n"
                ));
                if lo >= 0 && hi < i128::MAX && hi >= lo && (hi - lo) < u64::MAX as i128 {
                    let span = (hi - lo) + 1;
                    out.push_str(&format!(
                        "        {cty} {cname} = ({cty})({lo}ULL + ({raw_name} % {span}ULL));\n"
                    ));
                } else {
                    out.push_str(&format!("        {cty} {cname} = ({cty}){raw_name};\n"));
                }
            }
            _ => {}
        }
        out.push_str(&format!("        (void){cname};\n"));
    }

    let conds: Vec<String> = f
        .requires
        .iter()
        .map(|r| format!("({})", emit_c_expr(r, &env, prog)))
        .collect();
    if conds.is_empty() {
        out.push_str(&format!(
            "        (void){}({});\n",
            c_fn_name(&f.name),
            arg_names.join(", ")
        ));
    } else {
        out.push_str(&format!("        if ({}) {{\n", conds.join(" && ")));
        out.push_str(&format!(
            "            (void){}({});\n",
            c_fn_name(&f.name),
            arg_names.join(", ")
        ));
        out.push_str("        }\n");
    }
    out.push_str("    }\n");
}

/// Generates a libFuzzer + AFL++ + ASan/UBSan harness bundle (`<mod>_fuzz.c`, `Makefile.fuzz`, `corpus/`).
pub fn emit_fuzz_bundle(prog: &CheckedProgram, mod_name: &str) -> FuzzBundle {
    let safe_mod = sanitize_ident(mod_name);
    let c_bundle = emit_c99_bundle(prog, &safe_mod);

    let mut text_files = BTreeMap::new();
    for name in [format!("{safe_mod}.h"), format!("{safe_mod}.c")] {
        if let Some(content) = c_bundle.files.get(&name) {
            text_files.insert(name, content.clone());
        }
    }

    let fuzz_targets: Vec<&CheckedFn> = prog
        .fns
        .iter()
        .filter(|f| {
            f.is_pub
                && f.name != "main"
                && f.uses.is_empty()
                && !f.params.is_empty()
                && f.params.iter().all(|p| is_fuzzable_ty(&p.ty))
        })
        .collect();

    let mut fuzz_c = String::new();
    fuzz_c.push_str(&format!(
        "/* Auto-generated by Mangi Shanti (`ms emit-fuzz`) — libFuzzer + AFL++ + UBSan Harness */\n#include \"{safe_mod}.h\"\n#include <stdint.h>\n#include <stdio.h>\n#include <stdlib.h>\n\n"
    ));
    fuzz_c.push_str(
        "static inline uint64_t ms_fuzz_u64(const uint8_t **p, size_t *rem) {\n    uint64_t v = 0;\n    size_t i = 0;\n    for (i = 0; i < 8u && *rem > 0u; i++) {\n        v = (v << 8u) | (uint64_t)((*p)[0]);\n        (*p)++;\n        (*rem)--;\n    }\n    return v;\n}\n\n",
    );
    fuzz_c.push_str("int LLVMFuzzerTestOneInput(const uint8_t *data, size_t size) {\n");
    fuzz_c.push_str("    if (!data && size > 0u) { return 0; }\n");
    for f in &fuzz_targets {
        emit_fuzz_target_call(f, prog, &mut fuzz_c);
    }
    fuzz_c.push_str("    return 0;\n}\n\n");
    fuzz_c.push_str("#ifdef MS_FUZZ_STANDALONE\n");
    fuzz_c.push_str("int main(int argc, char **argv) {\n");
    fuzz_c.push_str("    static const uint8_t edge_probe[] = { 0x00, 0x1b, 0x2f, 0x2e, 0x2e, 0x0d, 0x0a, 0x80, 0xff, 0xc0, 0xaf };\n");
    fuzz_c.push_str("    (void)LLVMFuzzerTestOneInput((const uint8_t *)\"\", 0u);\n");
    fuzz_c.push_str("    (void)LLVMFuzzerTestOneInput(edge_probe, sizeof(edge_probe));\n");
    fuzz_c.push_str("    for (int i = 1; i < argc; i++) {\n");
    fuzz_c.push_str("        FILE *fp = fopen(argv[i], \"rb\");\n");
    fuzz_c.push_str("        if (!fp) { continue; }\n");
    fuzz_c.push_str("        uint8_t buf[4096];\n");
    fuzz_c.push_str("        size_t n = fread(buf, 1u, sizeof(buf), fp);\n");
    fuzz_c.push_str("        fclose(fp);\n");
    fuzz_c.push_str("        (void)LLVMFuzzerTestOneInput(buf, n);\n");
    fuzz_c.push_str("    }\n");
    fuzz_c.push_str(&format!(
        "    printf(\"FUZZ SMOKE OK: {safe_mod} (%u target(s))\\n\", {}u);\n",
        fuzz_targets.len()
    ));
    fuzz_c.push_str("    return 0;\n}\n#endif\n");

    let makefile = format!(
        "CC ?= cc\nCFLAGS ?= -std=c99 -O2 -Wall -Wextra -Werror\n\nsmoke:\n\t$(CC) $(CFLAGS) -fsanitize=undefined -DMS_FUZZ_STANDALONE {safe_mod}.c {safe_mod}_fuzz.c -o {safe_mod}_smoke\n\t./{safe_mod}_smoke corpus/*.bin\n\nlibfuzzer:\n\tclang -std=c99 -O1 -g -Wall -Wextra -Werror -fsanitize=fuzzer,address,undefined {safe_mod}.c {safe_mod}_fuzz.c -o {safe_mod}_libfuzzer\n\t./{safe_mod}_libfuzzer corpus -max_total_time=10\n\nafl:\n\tafl-clang-fast -std=c99 -O2 -fsanitize=address,undefined -DMS_FUZZ_STANDALONE {safe_mod}.c {safe_mod}_fuzz.c -o {safe_mod}_afl\n\tafl-fuzz -i corpus -o findings -- ./{safe_mod}_afl @@\n"
    );

    text_files.insert(format!("{safe_mod}_fuzz.c"), fuzz_c);
    text_files.insert("Makefile.fuzz".into(), makefile);

    let mut seeds: Vec<Vec<u8>> = vec![
        Vec::new(),
        vec![0x00, 0x1b, 0x2f, 0x2e, 0x2e, 0x0d, 0x0a, 0x80, 0xff],
        vec![0xff; 32],
    ];
    for t in &prog.tests {
        collect_byte_seeds_blk(&t.body, &mut seeds);
    }
    for f in &prog.fns {
        collect_byte_seeds_blk(&f.body, &mut seeds);
    }
    let mut bin_files = BTreeMap::new();
    for (idx, seed) in seeds.into_iter().enumerate() {
        bin_files.insert(format!("corpus/seed_{idx:02}.bin"), seed);
    }

    FuzzBundle {
        mod_name: safe_mod,
        text_files,
        bin_files,
    }
}
