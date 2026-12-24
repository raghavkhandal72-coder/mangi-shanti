use ms_mir::lower_program;
use ms_prover::{verify_program, ProofReport};
use ms_rattle::{emit_rattle_crate, write_bundle_to_dir};
use ms_syntax::ast::{BinOp, Block, Expr, ExprKind, Stmt, UnOp};
use ms_syntax::parse_program;
use ms_types::{check_program, CheckedFn, CheckedProgram, Ty};
use ms_vm::{run_all_tests, run_function, VmConfig};
use std::collections::HashMap;
use std::env;
use std::fs;
use std::path::PathBuf;
use std::process;

fn escape_json(s: &str) -> String {
    let mut out = String::with_capacity(s.len());
    for ch in s.chars() {
        match ch {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            c => out.push(c),
        }
    }
    out
}

fn print_usage() {
    eprintln!("Mangi Shanti (`ms`) Compiler & Formal Verifier CLI");
    eprintln!("Usage:");
    eprintln!("  ms check <file.ms>");
    eprintln!("  ms prove <file.ms> [--json | --smt2]");
    eprintln!("  ms test <file.ms>");
    eprintln!("  ms run <file.ms> [--stdin <text>]");
    eprintln!("  ms emit-rattle <file.ms> --out <dir> [--name <crate>]");
}

fn main() {
    let args: Vec<String> = env::args().collect();
    if args.len() < 3 {
        print_usage();
        process::exit(2);
    }
    let cmd = args[1].as_str();
    let file_path = PathBuf::from(&args[2]);
    let src = match fs::read_to_string(&file_path) {
        Ok(s) => s,
        Err(e) => {
            eprintln!("error reading `{}`: {e}", file_path.display());
            process::exit(1);
        }
    };

    let ast = match parse_program(&src) {
        Ok(p) => p,
        Err(es) => {
            for e in es {
                eprintln!("[syntax {}:{}:{}] {}", file_path.display(), e.span.line, e.span.col, e.message);
            }
            process::exit(1);
        }
    };

    let checked = match check_program(&ast) {
        Ok(c) => c,
        Err(es) => {
            for e in es {
                eprintln!("[type/move/cap {}:{}:{}] {}", file_path.display(), e.span.line, e.span.col, e.message);
            }
            process::exit(1);
        }
    };

    if cmd == "check" {
        println!(
            "CHECK OK: {} ({} records, {} functions, {} tests)",
            file_path.display(),
            checked.records.len(),
            checked.fns.len(),
            checked.tests.len()
        );
        return;
    }

    let mir = lower_program(&checked);
    let report = match verify_program(&mir) {
        Ok(r) => r,
        Err(es) => {
            for e in es {
                eprintln!(
                    "[proof-fail {}:{}:{}] ({}::{}) {}",
                    file_path.display(),
                    e.span.line,
                    e.span.col,
                    e.fn_name,
                    e.goal_name,
                    e.message
                );
            }
            process::exit(1);
        }
    };

    match cmd {
        "prove" => {
            let as_json = args.iter().any(|a| a == "--json");
            let as_smt2 = args.iter().any(|a| a == "--smt2");
            if as_smt2 {
                print!("{}", emit_smt2_program(&checked, &report, &file_path.display().to_string()));
            } else if as_json {
                println!("{{");
                println!("  \"file\": \"{}\",", escape_json(&file_path.display().to_string()));
                println!("  \"language\": \"Mangi Shanti (ms)\",");
                println!("  \"target_backend\": \"Rattle/AnTT (x86_64-linux)\",");
                println!("  \"summary\": {{");
                println!("    \"records\": {},", checked.records.len());
                println!("    \"functions\": {},", checked.fns.len());
                println!("    \"tests\": {},", checked.tests.len());
                println!("    \"total_goals\": {},", report.goals.len());
                println!("    \"discharged_goals\": {},", report.passed_count());
                println!("    \"status\": \"VERIFIED\"");
                println!("  }},");
                println!("  \"functions\": [");
                for (fi, f) in checked.fns.iter().enumerate() {
                    let comma = if fi + 1 < checked.fns.len() { "," } else { "" };
                    let caps: Vec<String> = f.uses.iter().map(|c| format!("\"{}\"", c.as_str())).collect();
                    println!(
                        "    {{\"name\": \"{}\", \"is_total\": {}, \"never_panics\": {}, \"uses\": [{}]}}{comma}",
                        escape_json(&f.name),
                        f.is_total,
                        f.never_panics,
                        caps.join(", ")
                    );
                }
                println!("  ],");
                println!("  \"goals\": [");
                for (gi, g) in report.goals.iter().enumerate() {
                    let comma = if gi + 1 < report.goals.len() { "," } else { "" };
                    println!(
                        "    {{\"fn\": \"{}\", \"goal\": \"{}\", \"detail\": \"{}\", \"status\": \"PASS\"}}{comma}",
                        escape_json(&g.fn_name),
                        escape_json(&g.goal_name),
                        escape_json(&g.detail)
                    );
                }
                println!("  ]");
                println!("}}");
            } else {
                println!("PROOF CERTIFICATE OK: {} ({} goals discharged)", file_path.display(), report.passed_count());
                for g in &report.goals {
                    println!("  [PASS] {}::{} -> {}", g.fn_name, g.goal_name, g.detail);
                }
            }
        }
        "test" => {
            println!("Verified {} proof goals statically; executing {} @test suites...", report.passed_count(), mir.tests.len());
            let mut failed = 0usize;
            for (name, res) in run_all_tests(&mir) {
                match res {
                    Ok(out) => println!("  [PASS] test `{name}` ({} VM steps)", out.steps_executed),
                    Err(f) => {
                        failed += 1;
                        eprintln!("  [FAIL] test `{name}` at {}:{}: {}", f.span.line, f.span.col, f.message);
                    }
                }
            }
            if failed > 0 {
                process::exit(1);
            }
        }
        "run" => {
            let mut stdin_bytes = Vec::new();
            let mut i = 3;
            while i < args.len() {
                if args[i] == "--stdin" && i + 1 < args.len() {
                    stdin_bytes = args[i + 1].as_bytes().to_vec();
                    i += 2;
                } else {
                    i += 1;
                }
            }
            let cfg = VmConfig {
                stdin: stdin_bytes,
                ..VmConfig::default()
            };
            match run_function(&mir, "main", Vec::new(), cfg) {
                Ok(out) => {
                    println!(
                        "RUN OK (verified {} goals statically, {} VM steps, return={}):",
                        report.passed_count(),
                        out.steps_executed,
                        out.return_value.display_compact()
                    );
                    if !out.stdout.is_empty() {
                        println!("--- stdout ---\n{}", String::from_utf8_lossy(&out.stdout));
                    }
                    if !out.audit_log.is_empty() {
                        println!("--- capability audit log ({} events) ---", out.audit_log.len());
                        for e in &out.audit_log {
                            println!("  [{}] {}: {}", e.cap.as_str(), e.op, e.detail);
                        }
                    }
                }
                Err(f) => {
                    eprintln!("[vm-fault {}:{}] {}", f.span.line, f.span.col, f.message);
                    process::exit(1);
                }
            }
        }
        "emit-rattle" => {
            let mut out_dir = PathBuf::from("rattle_out");
            let mut crate_name = file_path
                .file_stem()
                .and_then(|s| s.to_str())
                .unwrap_or("mangi_crate")
                .to_string();
            let mut i = 3;
            while i < args.len() {
                if args[i] == "--out" && i + 1 < args.len() {
                    out_dir = PathBuf::from(&args[i + 1]);
                    i += 2;
                } else if args[i] == "--name" && i + 1 < args.len() {
                    crate_name = args[i + 1].clone();
                    i += 2;
                } else {
                    i += 1;
                }
            }
            let bundle = emit_rattle_crate(&checked, &crate_name);
            if let Err(e) = write_bundle_to_dir(&bundle, &out_dir) {
                eprintln!("failed writing Rattle bundle: {e}");
                process::exit(1);
            }
            println!(
                "EMIT-RATTLE OK: wrote {} files to {} (crate `{}`)",
                bundle.files.len(),
                out_dir.display(),
                bundle.crate_name
            );
        }
        _ => {
            print_usage();
            process::exit(2);
        }
    }
}

fn smt_sort(ty: &Ty) -> Option<&'static str> {
    if ty.is_int() {
        Some("Int")
    } else if *ty == Ty::Bool {
        Some("Bool")
    } else {
        None
    }
}

fn push_bound_asserts(out: &mut String, sym: &str, ty: &Ty) {
    if let Some((lo, hi)) = ty.int_bounds() {
        out.push_str(&format!("  (assert (and (<= {lo} {sym}) (<= {sym} {hi})))\n"));
    }
}

fn smt_expr(
    e: &Expr,
    declared: &std::collections::HashSet<String>,
    env_map: &HashMap<String, String>,
) -> Option<String> {
    match &e.kind {
        ExprKind::Int(v) => Some(if *v < 0 { format!("(- {})", -v) } else { v.to_string() }),
        ExprKind::Bool(b) => Some(if *b { "true" } else { "false" }.to_string()),
        ExprKind::Ident(name) => {
            let mapped = env_map.get(name).unwrap_or(name);
            if declared.contains(mapped) {
                Some(mapped.clone())
            } else {
                None
            }
        }
        ExprKind::Old(inner) => match &inner.kind {
            ExprKind::Ident(p) => {
                let s = format!("old_{p}");
                if declared.contains(&s) { Some(s) } else { None }
            }
            ExprKind::Field { base, field } => {
                if let ExprKind::Ident(p) = &base.kind {
                    let s = format!("old_{p}__{field}");
                    if declared.contains(&s) { Some(s) } else { None }
                } else {
                    None
                }
            }
            _ => None,
        },
        ExprKind::Field { base, field } => {
            if let ExprKind::Ident(p) = &base.kind {
                let mapped_base = env_map.get(p).unwrap_or(p);
                let s = format!("{mapped_base}__{field}");
                if declared.contains(&s) { Some(s) } else { None }
            } else if let ExprKind::Old(inner) = &base.kind {
                if let ExprKind::Ident(p) = &inner.kind {
                    let s = format!("old_{p}__{field}");
                    if declared.contains(&s) { Some(s) } else { None }
                } else {
                    None
                }
            } else {
                None
            }
        }
        ExprKind::Call { callee, args } if callee == "len" && args.len() == 1 => {
            if let ExprKind::Ident(p) = &args[0].kind {
                let s = format!("len_{p}");
                if declared.contains(&s) { Some(s) } else { None }
            } else {
                None
            }
        }
        ExprKind::Cast { expr, .. } => smt_expr(expr, declared, env_map),
        ExprKind::Unary { op, expr } => {
            let inner = smt_expr(expr, declared, env_map)?;
            match op {
                UnOp::Not => Some(format!("(not {inner})")),
                UnOp::Neg => Some(format!("(- {inner})")),
            }
        }
        ExprKind::Binary { op, left, right } => {
            let l = smt_expr(left, declared, env_map)?;
            let r = smt_expr(right, declared, env_map)?;
            let sop = match op {
                BinOp::Add => "+",
                BinOp::Sub => "-",
                BinOp::Mul => "*",
                BinOp::Div => "div",
                BinOp::Rem => "mod",
                BinOp::Eq => "=",
                BinOp::Lt => "<",
                BinOp::Le => "<=",
                BinOp::Gt => ">",
                BinOp::Ge => ">=",
                BinOp::And => "and",
                BinOp::Or => "or",
                BinOp::Implies => "=>",
                BinOp::Ne => return Some(format!("(not (= {l} {r}))")),
                BinOp::BitAnd | BinOp::BitOr | BinOp::BitXor | BinOp::Shl | BinOp::Shr => return None,
            };
            Some(format!("({sop} {l} {r})"))
        }
        _ => None,
    }
}

fn is_bool_expr(e: &Expr) -> bool {
    match &e.kind {
        ExprKind::Bool(_) => true,
        ExprKind::Unary { op: UnOp::Not, .. } => true,
        ExprKind::Binary { op, .. } => matches!(
            op,
            BinOp::Eq | BinOp::Ne | BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge
                | BinOp::And | BinOp::Or | BinOp::Implies
        ),
        _ => false,
    }
}

fn emit_straight_line_vcs(
    out: &mut String,
    blk: &Block,
    f: &CheckedFn,
    prog: &CheckedProgram,
    declared: &mut std::collections::HashSet<String>,
    env_map: &mut HashMap<String, String>,
    ssa_idx: &mut usize,
) -> Option<String> {
    for stmt in &blk.stmts {
        match stmt {
            Stmt::Let { name, ty, value, .. } => {
                let val_smt = smt_expr(value, declared, env_map)?;
                *ssa_idx += 1;
                let ssa = format!("ssa_{}_{}", name, *ssa_idx);
                let sort = if ty.as_ref().is_some_and(|t| matches!(t, ms_syntax::ast::TypeExpr::Bool)) || is_bool_expr(value) {
                    "Bool"
                } else {
                    "Int"
                };
                out.push_str(&format!("  (declare-const {ssa} {sort})\n"));
                out.push_str(&format!("  (assert (= {ssa} {val_smt}))\n"));
                declared.insert(ssa.clone());
                env_map.insert(name.clone(), ssa);
            }
            Stmt::Unpack { record, fields, value, .. } => {
                if let ExprKind::Ident(src) = &value.kind {
                    if let Some(rec) = prog.records.get(record) {
                        for fld in fields {
                            if let Some((_, fty)) = rec.fields.iter().find(|(n, _)| n == fld) {
                                if let Some(sort) = smt_sort(fty) {
                                    *ssa_idx += 1;
                                    let ssa = format!("ssa_{}_{}", fld, *ssa_idx);
                                    let src_f = format!("{src}__{fld}");
                                    if declared.contains(&src_f) {
                                        out.push_str(&format!("  (declare-const {ssa} {sort})\n"));
                                        out.push_str(&format!("  (assert (= {ssa} {src_f}))\n"));
                                        declared.insert(ssa.clone());
                                        env_map.insert(fld.clone(), ssa);
                                    }
                                }
                            }
                        }
                    }
                }
            }
            Stmt::Return { value: Some(val), .. } => {
                return bind_return_and_check(out, val, f, prog, declared, env_map);
            }
            Stmt::If { .. } | Stmt::While { .. } => return None,
            _ => {}
        }
    }
    if let Some(tail) = &blk.tail {
        bind_return_and_check(out, tail, f, prog, declared, env_map)
    } else {
        None
    }
}

fn bind_return_and_check(
    out: &mut String,
    val: &Expr,
    f: &CheckedFn,
    prog: &CheckedProgram,
    declared: &mut std::collections::HashSet<String>,
    env_map: &HashMap<String, String>,
) -> Option<String> {
    if let ExprKind::RecordLit { name, fields } = &val.kind {
        for (fnm, fval) in fields {
            if let Some(vs) = smt_expr(fval, declared, env_map) {
                let rf = format!("result__{fnm}");
                if declared.contains(&rf) {
                    out.push_str(&format!("  (assert (= {rf} {vs}))\n"));
                }
            }
        }
        if let Some(rec) = prog.records.get(name) {
            let mut rec_env = env_map.clone();
            for (fnm, _) in &rec.fields {
                rec_env.insert(fnm.clone(), format!("result__{fnm}"));
            }
            for (idx, inv) in rec.invariants.iter().enumerate() {
                if let Some(is) = smt_expr(inv, declared, &rec_env) {
                    out.push_str(&format!("  ; Record `{name}` invariant #{idx} proof obligation\n"));
                    out.push_str(&format!("  (push 1)\n  (assert (not {is}))\n  (check-sat)\n  (pop 1)\n"));
                }
            }
        }
    } else if let Some(vs) = smt_expr(val, declared, env_map) {
        if declared.contains("result") {
            out.push_str(&format!("  (assert (= result {vs}))\n"));
        }
    }
    for (idx, ens) in f.ensures.iter().enumerate() {
        if let Some(es) = smt_expr(ens, declared, env_map) {
            out.push_str(&format!("  ; Postcondition `{}`::ensures_{idx} (expect unsat)\n", f.name));
            out.push_str(&format!("  (push 1)\n  (assert (not {es}))\n  (check-sat)\n  (pop 1)\n"));
        }
    }
    Some("checked".to_string())
}

fn emit_smt2_program(prog: &CheckedProgram, report: &ProofReport, file_label: &str) -> String {
    let mut out = String::new();
    out.push_str("; Mangi Shanti (`ms prove --smt2`) SMT-LIB 2.6 Verification Conditions\n");
    out.push_str(&format!("; Source: {file_label}\n"));
    out.push_str("; Precondition queries expect `sat`; negated proof obligations expect `unsat`.\n");
    out.push_str("(set-logic QF_NIA)\n\n");

    for c in &prog.consts {
        if let Some(sort) = smt_sort(&c.ty) {
            let empty = std::collections::HashSet::new();
            let empty_map = HashMap::new();
            if let Some(cv) = smt_expr(&c.value, &empty, &empty_map) {
                out.push_str(&format!("(declare-const {} {sort})\n(assert (= {} {cv}))\n", c.name, c.name));
            }
        }
    }

    for f in &prog.fns {
        out.push_str(&format!("\n; === Function `{}` ===\n(push 1)\n", f.name));
        let mut declared = std::collections::HashSet::new();
        let mut env_map = HashMap::new();
        for c in &prog.consts {
            declared.insert(c.name.clone());
        }
        for p in &f.params {
            if let Some(sort) = smt_sort(&p.ty) {
                out.push_str(&format!("  (declare-const {} {sort})\n", p.name));
                out.push_str(&format!("  (declare-const old_{} {sort})\n", p.name));
                out.push_str(&format!("  (assert (= old_{} {}))\n", p.name, p.name));
                push_bound_asserts(&mut out, &p.name, &p.ty);
                declared.insert(p.name.clone());
                declared.insert(format!("old_{}", p.name));
            } else if matches!(p.ty, Ty::Bytes | Ty::Buf | Ty::Array { .. }) {
                let lp = format!("len_{}", p.name);
                out.push_str(&format!("  (declare-const {lp} Int)\n  (assert (>= {lp} 0))\n"));
                declared.insert(lp);
            } else if let Ty::Record(rn) = &p.ty {
                if let Some(rec) = prog.records.get(rn) {
                    let mut penv = HashMap::new();
                    for (fnm, fty) in &rec.fields {
                        if let Some(sort) = smt_sort(fty) {
                            let pf = format!("{}__{fnm}", p.name);
                            let opf = format!("old_{}__{fnm}", p.name);
                            out.push_str(&format!("  (declare-const {pf} {sort})\n  (declare-const {opf} {sort})\n  (assert (= {opf} {pf}))\n"));
                            push_bound_asserts(&mut out, &pf, fty);
                            declared.insert(pf.clone());
                            declared.insert(opf);
                            penv.insert(fnm.clone(), pf);
                        }
                    }
                    for inv in &rec.invariants {
                        if let Some(is) = smt_expr(inv, &declared, &penv) {
                            out.push_str(&format!("  (assert {is})\n"));
                        }
                    }
                }
            }
        }
        if let Some(sort) = smt_sort(&f.ret_ty) {
            out.push_str(&format!("  (declare-const result {sort})\n"));
            declared.insert("result".into());
        } else if let Ty::Record(rn) = &f.ret_ty {
            if let Some(rec) = prog.records.get(rn) {
                for (fnm, fty) in &rec.fields {
                    if let Some(sort) = smt_sort(fty) {
                        let rf = format!("result__{fnm}");
                        out.push_str(&format!("  (declare-const {rf} {sort})\n"));
                        declared.insert(rf);
                    }
                }
            }
        }

        for req in &f.requires {
            if let Some(rs) = smt_expr(req, &declared, &env_map) {
                out.push_str(&format!("  (assert {rs})\n"));
            }
        }
        out.push_str("  ; Precondition satisfiability (expect sat)\n  (check-sat)\n");

        let mut ssa_idx = 0usize;
        let _ = emit_straight_line_vcs(&mut out, &f.body, f, prog, &mut declared, &mut env_map, &mut ssa_idx);
        for g in report.goals.iter().filter(|g| g.fn_name == f.name) {
            out.push_str(&format!("  ; [ms-prover PASS] {} -> {}\n", g.goal_name, g.detail));
        }
        out.push_str("(pop 1)\n");
    }
    out
}
