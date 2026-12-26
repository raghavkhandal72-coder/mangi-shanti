use crate::domain::{AbstractState, AffineForm, Interval};
use crate::solver::{
    affine_ub, as_key, eval_affine, eval_interval, prove_bool, refine_cond, width_of,
};
use ms_mir::{MirBlock, MirExpr, MirExprKind, MirFn, MirProgram, MirRecord, MirStmt};
use ms_syntax::ast::{AssignOp, BinOp};
use ms_syntax::token::Span;
use ms_types::Ty;
use std::collections::{BTreeSet, HashMap};

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct GoalOutcome {
    pub fn_name: String,
    pub goal_name: String,
    pub passed: bool,
    pub detail: String,
    pub span: Span,
}

#[derive(Clone, Debug)]
pub struct ProofReport {
    pub goals: Vec<GoalOutcome>,
}

impl ProofReport {
    pub fn passed_count(&self) -> usize {
        self.goals.iter().filter(|g| g.passed).count()
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ProofError {
    pub fn_name: String,
    pub goal_name: String,
    pub message: String,
    pub span: Span,
}

pub fn verify_program(prog: &MirProgram) -> Result<ProofReport, Vec<ProofError>> {
    let mut const_vals = HashMap::new();
    let empty_state = AbstractState::new();
    for c in &prog.consts {
        if let Some(iv) = eval_interval(&empty_state, &c.value, &const_vals) {
            if iv.lo == iv.hi {
                const_vals.insert(c.name.clone(), iv.lo);
            }
        }
    }

    let mut report = ProofReport { goals: Vec::new() };
    let mut errors = Vec::new();

    for f in &prog.fns {
        let mut verifier = FnVerifier {
            prog,
            current_fn: f,
            const_vals: &const_vals,
            goals: &mut report.goals,
            errors: &mut errors,
        };
        verifier.verify();
    }

    if errors.is_empty() {
        Ok(report)
    } else {
        Err(errors)
    }
}

struct FnVerifier<'a> {
    prog: &'a MirProgram,
    current_fn: &'a MirFn,
    const_vals: &'a HashMap<String, i128>,
    goals: &'a mut Vec<GoalOutcome>,
    errors: &'a mut Vec<ProofError>,
}

impl<'a> FnVerifier<'a> {
    fn record_goal(&mut self, goal_name: &str, ok: bool, detail: String, span: Span) {
        self.goals.push(GoalOutcome {
            fn_name: self.current_fn.name.clone(),
            goal_name: goal_name.to_string(),
            passed: ok,
            detail: detail.clone(),
            span,
        });
        if !ok {
            self.errors.push(ProofError {
                fn_name: self.current_fn.name.clone(),
                goal_name: goal_name.to_string(),
                message: detail,
                span,
            });
        }
    }

    fn verify(&mut self) {
        let mut state = AbstractState::new();
        for (pname, _, pty) in &self.current_fn.params {
            self.init_var(&mut state, pname, pty);
            // Establish `old#p` shadow equals initial `p`
            if pty.is_int() || *pty == Ty::Bool {
                let iv = Interval::for_ty(pty);
                state.intervals.insert(format!("old#{pname}"), iv);
                let _ = state.add_diff(pname, &format!("old#{pname}"), 0);
                let _ = state.add_diff(&format!("old#{pname}"), pname, 0);
            } else if matches!(pty, Ty::Bytes | Ty::Buf | Ty::Array { .. }) {
                let len_iv = state
                    .get_interval(&format!("len#{pname}"))
                    .unwrap_or(Interval { lo: 0, hi: u64::MAX as i128 });
                state.intervals.insert(format!("len#old#{pname}"), len_iv);
                let _ = state.add_diff(&format!("len#{pname}"), &format!("len#old#{pname}"), 0);
                let _ = state.add_diff(&format!("len#old#{pname}"), &format!("len#{pname}"), 0);
            } else if let Ty::Record(rname) = pty {
                if let Some(rec) = self.prog.records.get(rname) {
                    for (fnm, fty) in &rec.fields {
                        if fty.is_int() || *fty == Ty::Bool {
                            let iv = Interval::for_ty(fty);
                            state.intervals.insert(format!("old#{pname}.{fnm}"), iv);
                            let _ = state.add_diff(&format!("{pname}.{fnm}"), &format!("old#{pname}.{fnm}"), 0);
                            let _ = state.add_diff(&format!("old#{pname}.{fnm}"), &format!("{pname}.{fnm}"), 0);
                        }
                    }
                    // Parameter records start valid: assume record invariants
                    for inv in &rec.invariants {
                        let renamed = rename_record_fields(inv, pname);
                        if let Some(next) = refine_cond(&state, &renamed, true, self.const_vals) {
                            state = next;
                        }
                    }
                }
            }
        }

        // Verify safety of `requires` clauses (div/mod/shift/index/unary-neg) before assuming
        for req in &self.current_fn.requires {
            self.verify_spec_expr(req, &state);
            if let Some(next) = refine_cond(&state, req, true, self.const_vals) {
                state = next;
            } else {
                self.record_goal(
                    "requires_satisfiable",
                    false,
                    "contradictory `requires` clauses".into(),
                    req.span,
                );
                return;
            }
        }

        let (end_state, returns_already, tail_val) = self.verify_block(&self.current_fn.body, state);
        if !returns_already {
            self.check_return_ensures(&end_state, tail_val.as_ref(), self.current_fn.body.span);
        }
    }

    fn init_var(&self, state: &mut AbstractState, name: &str, ty: &Ty) {
        state.var_types.insert(name.to_string(), ty.clone());
        match ty {
            Ty::U8 | Ty::U16 | Ty::U32 | Ty::U64 | Ty::I64 | Ty::Bool => {
                state.intervals.insert(name.to_string(), Interval::for_ty(ty));
            }
            Ty::Bytes | Ty::Buf => {
                state
                    .intervals
                    .insert(format!("len#{name}"), Interval { lo: 0, hi: u64::MAX as i128 });
            }
            Ty::Array { len, .. } => {
                state
                    .intervals
                    .insert(format!("len#{name}"), Interval::exact(*len as i128));
            }
            Ty::Record(rname) => {
                if let Some(rec) = self.prog.records.get(rname) {
                    for (fnm, fty) in &rec.fields {
                        if fty.is_int() || *fty == Ty::Bool {
                            state
                                .intervals
                                .insert(format!("{name}.{fnm}"), Interval::for_ty(fty));
                        }
                    }
                }
            }
            Ty::Unit => {}
        }
    }

    fn verify_block(
        &mut self,
        blk: &MirBlock,
        mut state: AbstractState,
    ) -> (AbstractState, bool, Option<MirExpr>) {
        for stmt in &blk.stmts {
            let returned = self.verify_stmt(stmt, &mut state);
            if returned {
                return (state, true, None);
            }
        }
        if let Some(tail) = &blk.tail {
            self.verify_expr(tail, &state);
            (state, false, Some((**tail).clone()))
        } else {
            (state, false, None)
        }
    }

    fn verify_stmt(&mut self, stmt: &MirStmt, state: &mut AbstractState) -> bool {
        match stmt {
            MirStmt::Let { name, ty, value, .. } => {
                self.verify_expr(value, state);
                self.bind_value(state, name, ty, value);
                false
            }
            MirStmt::Unpack { record, fields, value, .. } => {
                self.verify_expr(value, state);
                let src_key = as_key(value);
                for (fnm, fty) in fields {
                    state.var_types.insert(fnm.clone(), fty.clone());
                    if fty.is_int() || *fty == Ty::Bool {
                        if let Some(sk) = &src_key {
                            let fkey = format!("{sk}.{fnm}");
                            let iv = state.get_interval(&fkey).unwrap_or_else(|| Interval::for_ty(fty));
                            let sym = state.get_sym(&fkey);
                            state.assign_sym(fnm, sym, iv);
                            let _ = state.add_diff(fnm, &fkey, 0);
                            let _ = state.add_diff(&fkey, fnm, 0);
                        } else {
                            state.assign_var(fnm, Interval::for_ty(fty));
                        }
                    }
                }
                if let Some(rec) = self.prog.records.get(record).cloned() {
                    for inv in &rec.invariants {
                        if let Some(next) = refine_cond(state, inv, true, self.const_vals) {
                            *state = next;
                        }
                    }
                }
                false
            }
            MirStmt::Assign { name, op, value, span } => {
                self.verify_expr(value, state);
                let ty = state.var_types.get(name).cloned().unwrap_or(value.ty.clone());
                match op {
                    AssignOp::Set => {
                        self.bind_value(state, name, &ty, value);
                    }
                    AssignOp::AddSet | AssignOp::SubSet => {
                        let bin_op = if *op == AssignOp::AddSet { BinOp::Add } else { BinOp::Sub };
                        let synth = MirExpr {
                            kind: MirExprKind::Binary {
                                op: bin_op,
                                left: Box::new(MirExpr {
                                    kind: MirExprKind::Var(name.clone()),
                                    ty: ty.clone(),
                                    span: *span,
                                }),
                                right: Box::new(value.clone()),
                            },
                            ty: ty.clone(),
                            span: *span,
                        };
                        self.check_binary_overflow(bin_op, &synth, state);
                        let new_sym = eval_affine(state, &synth, self.const_vals);
                        if let Some(rhs_iv) = eval_interval(state, value, self.const_vals) {
                            if rhs_iv.lo == rhs_iv.hi {
                                let delta = if *op == AssignOp::AddSet { rhs_iv.lo } else { -rhs_iv.lo };
                                state.shift_var(name, delta);
                                let _ = state.propagate_closure();
                                return false;
                            }
                        }
                        let new_iv = eval_interval(state, &synth, self.const_vals).unwrap_or(Interval::for_ty(&ty));
                        state.assign_sym(name, new_sym, new_iv);
                    }
                }
                false
            }
            MirStmt::AssignField { var, field, op, value, span } => {
                self.verify_expr(value, state);
                let field_key = format!("{var}.{field}");
                let fty = value.ty.clone();
                match op {
                    AssignOp::Set => {
                        let iv = eval_interval(state, value, self.const_vals).unwrap_or(Interval::for_ty(&fty));
                        state.assign_var(&field_key, iv);
                    }
                    AssignOp::AddSet | AssignOp::SubSet => {
                        let bin_op = if *op == AssignOp::AddSet { BinOp::Add } else { BinOp::Sub };
                        let synth = MirExpr {
                            kind: MirExprKind::Binary {
                                op: bin_op,
                                left: Box::new(MirExpr {
                                    kind: MirExprKind::Var(field_key.clone()),
                                    ty: fty.clone(),
                                    span: *span,
                                }),
                                right: Box::new(value.clone()),
                            },
                            ty: fty.clone(),
                            span: *span,
                        };
                        self.check_binary_overflow(bin_op, &synth, state);
                        let iv = eval_interval(state, &synth, self.const_vals).unwrap_or(Interval::for_ty(&fty));
                        state.assign_var(&field_key, iv);
                    }
                }
                // Check record invariants after field mutation!
                if let Some(Ty::Record(rname)) = state.var_types.get(var).cloned() {
                    if let Some(rec) = self.prog.records.get(&rname).cloned() {
                        self.check_record_invariants_on_var(var, &rec, state, *span);
                    }
                }
                false
            }
            MirStmt::AssignIndex { var, index, value, span, .. } => {
                self.verify_expr(index, state);
                self.verify_expr(value, state);
                self.check_index_bounds(var, index, state, *span);
                false
            }
            MirStmt::PushByte { buf_var, byte, span } => {
                self.verify_expr(byte, state);
                let len_key = format!("len#{buf_var}");
                let cur = state
                    .get_interval(&len_key)
                    .unwrap_or(Interval { lo: 0, hi: u64::MAX as i128 });
                let ok = cur.hi < u64::MAX as i128;
                self.record_goal(
                    "buf_push_len_bounds",
                    ok,
                    if ok {
                        format!("`{buf_var}.push` length fits `u64` ({} <= u64::MAX - 1)", cur.hi)
                    } else {
                        format!("`{buf_var}.push` length may overflow `u64`")
                    },
                    *span,
                );
                state.shift_var(&len_key, 1);
                let _ = state.propagate_closure();
                false
            }
            MirStmt::If { cond, then_blk, else_blk, .. } => {
                self.verify_expr(cond, state);
                let then_in = refine_cond(state, cond, true, self.const_vals);
                let else_in = refine_cond(state, cond, false, self.const_vals);

                let (t_out, t_ret) = match then_in {
                    Some(ts) => {
                        let (s, r, _) = self.verify_block(then_blk, ts);
                        (Some(s), r)
                    }
                    None => (None, true),
                };

                let (e_out, e_ret) = match (else_in, else_blk) {
                    (Some(es), Some(eb)) => {
                        let (s, r, _) = self.verify_block(eb, es);
                        (Some(s), r)
                    }
                    (Some(es), None) => (Some(es), false),
                    (None, _) => (None, true),
                };

                match (t_out, t_ret, e_out, e_ret) {
                    (Some(ts), false, Some(es), false) => {
                        *state = ts.join(&es);
                        false
                    }
                    (Some(ts), false, _, true) => {
                        *state = ts;
                        false
                    }
                    (_, true, Some(es), false) => {
                        *state = es;
                        false
                    }
                    _ => true,
                }
            }
            MirStmt::While { cond, invariants, decreases, body, span } => {
                self.verify_expr(cond, state);

                // 1. Check @total measure requirement
                if self.current_fn.is_total && decreases.is_none() {
                    self.record_goal(
                        "total_loop_decreases",
                        false,
                        "`@total` function requires a `decreases { ... }` measure on `while` loop".into(),
                        *span,
                    );
                }

                // 2. Entry invariant check
                for (idx, inv) in invariants.iter().enumerate() {
                    self.verify_spec_expr(inv, state);
                    let ok = prove_bool(state, inv, self.const_vals);
                    self.record_goal(
                        &format!("loop_invariant_entry_{idx}"),
                        ok,
                        if ok {
                            "loop invariant established on entry".into()
                        } else {
                            format!("failed to establish loop invariant #{idx} before loop entry")
                        },
                        inv.span,
                    );
                }

                if let Some(dec) = decreases {
                    let iv = eval_interval(state, dec, self.const_vals);
                    let ok = iv.is_some_and(|i| i.lo >= 0);
                    self.record_goal(
                        "loop_measure_nonneg_entry",
                        ok,
                        if ok {
                            "loop `decreases` measure is nonnegative on entry".into()
                        } else {
                            "loop `decreases` measure may be negative on entry".into()
                        },
                        dec.span,
                    );
                }

                // 3. Collect variables mutated inside the loop
                let mut mutated = BTreeSet::new();
                collect_mutated(body, &mut mutated);

                // 4. Construct inductive loop-head state (havoc mutated locals, keep immutable & invariants)
                let mut loop_head = havoc_state(state, &mutated);
                for inv in invariants {
                    if let Some(refined) = refine_cond(&loop_head, inv, true, self.const_vals) {
                        loop_head = refined;
                    }
                }
                let Some(body_state) = refine_cond(&loop_head, cond, true, self.const_vals) else {
                    // Loop never enters if invariant & cond contradict; post-state still assumes inv & !cond
                    *state = refine_cond(&loop_head, cond, false, self.const_vals).unwrap_or(loop_head);
                    return false;
                };

                // Record old measure snapshot if present
                let dec_entry_iv = decreases
                    .as_ref()
                    .and_then(|d| eval_interval(&body_state, d, self.const_vals));

                let (body_end, body_returned, _) = self.verify_block(body, body_state.clone());

                if !body_returned {
                    // 5. Prove invariants preserved at loop backedge
                    for (idx, inv) in invariants.iter().enumerate() {
                        let ok = prove_bool(&body_end, inv, self.const_vals);
                        self.record_goal(
                            &format!("loop_invariant_preserved_{idx}"),
                            ok,
                            if ok {
                                "loop invariant preserved across iteration".into()
                            } else {
                                format!("loop invariant #{idx} may not be preserved at end of iteration")
                            },
                            inv.span,
                        );
                    }

                    // 6. Prove termination measure strictly decreases (`new_hi < old_lo` OR structural delta < 0!)
                    if let Some(dec) = decreases {
                        let decreased = self.check_measure_decreases(
                            &body_state,
                            &body_end,
                            dec,
                            dec_entry_iv,
                            &mutated,
                        );
                        self.record_goal(
                            "loop_decreases",
                            decreased,
                            if decreased {
                                "loop `decreases` measure strictly shrinks and stays >= 0".into()
                            } else {
                                "could not prove `decreases` measure strictly shrinks (`>= 0`)".into()
                            },
                            dec.span,
                        );
                    }
                }

                // 7. Post-loop state: havoc mutated vars, assume all invariants AND !cond
                let mut exit_state = havoc_state(state, &mutated);
                for inv in invariants {
                    if let Some(refined) = refine_cond(&exit_state, inv, true, self.const_vals) {
                        exit_state = refined;
                    }
                }
                if let Some(after) = refine_cond(&exit_state, cond, false, self.const_vals) {
                    exit_state = after;
                }
                *state = exit_state;
                false
            }
            MirStmt::Assert { cond, span } => {
                self.verify_expr(cond, state);
                let ok = prove_bool(state, cond, self.const_vals);
                self.record_goal(
                    "assert",
                    ok,
                    if ok {
                        "assertion statically proved".into()
                    } else {
                        "assertion could not be proved statically".into()
                    },
                    *span,
                );
                false
            }
            MirStmt::Return { value, span } => {
                if let Some(v) = value {
                    self.verify_expr(v, state);
                }
                self.check_return_ensures(state, value.as_ref(), *span);
                true
            }
            MirStmt::Expr { expr, .. } => {
                self.verify_expr(expr, state);
                false
            }
        }
    }

    fn bind_value(&mut self, state: &mut AbstractState, name: &str, ty: &Ty, value: &MirExpr) {
        state.var_types.insert(name.to_string(), ty.clone());
        match ty {
            Ty::U8 | Ty::U16 | Ty::U32 | Ty::U64 | Ty::I64 | Ty::Bool => {
                let is_fresh = !state.intervals.contains_key(name);
                let iv = eval_interval(state, value, self.const_vals)
                    .unwrap_or_else(|| Interval::for_ty(ty));
                let mut sym = eval_affine(state, value, self.const_vals);
                if is_fresh && sym.terms.is_empty() && sym.slack.lo < sym.slack.hi {
                    sym = AffineForm::var(name);
                }
                state.assign_sym(name, sym, iv);
                if let Some(src_key) = as_key(value) {
                    let _ = state.add_diff(name, &src_key, 0);
                    let _ = state.add_diff(&src_key, name, 0);
                }
            }
            Ty::Bytes | Ty::Buf | Ty::Array { .. } => {
                let len_key = format!("len#{name}");
                let len_iv = match &value.kind {
                    MirExprKind::Call { callee, .. } if callee == "buf_new" => Interval::exact(0),
                    MirExprKind::ByteStr(bs) => Interval::exact(bs.len() as i128),
                    MirExprKind::ArrayLit(els) => Interval::exact(els.len() as i128),
                    MirExprKind::ArrayRepeat(_, cnt) => Interval::exact(*cnt as i128),
                    MirExprKind::Borrow(src) => state
                        .get_interval(&format!("len#{src}"))
                        .unwrap_or(Interval { lo: 0, hi: u64::MAX as i128 }),
                    MirExprKind::Var(src) => state
                        .get_interval(&format!("len#{src}"))
                        .unwrap_or(Interval { lo: 0, hi: u64::MAX as i128 }),
                    MirExprKind::AsBytes(inner) => as_key(inner)
                        .and_then(|k| state.get_interval(&format!("len#{k}")))
                        .unwrap_or(Interval { lo: 0, hi: u64::MAX as i128 }),
                    _ => Interval { lo: 0, hi: u64::MAX as i128 },
                };
                state.assign_var(&len_key, len_iv);
                if let Some(src_key) = as_key(value) {
                    let src_len = format!("len#{src_key}");
                    let _ = state.add_diff(&len_key, &src_len, 0);
                    let _ = state.add_diff(&src_len, &len_key, 0);
                }
            }
            Ty::Record(rname) => {
                if let Some(rec) = self.prog.records.get(rname).cloned() {
                    let prev_state = state.clone();
                    if let MirExprKind::RecordLit { fields, .. } = &value.kind {
                        for (fnm, fval) in fields {
                            let fiv = eval_interval(&prev_state, fval, self.const_vals)
                                .unwrap_or_else(|| Interval::for_ty(&fval.ty));
                            let fsym = eval_affine(&prev_state, fval, self.const_vals);
                            state.assign_sym(&format!("{name}.{fnm}"), fsym, fiv);
                            if let Some(fk) = as_key(fval) {
                                let _ = state.add_diff(&format!("{name}.{fnm}"), &fk, 0);
                                let _ = state.add_diff(&fk, &format!("{name}.{fnm}"), 0);
                            }
                        }
                    } else if let MirExprKind::Call { callee, args } = &value.kind {
                        for (fnm, fty) in &rec.fields {
                            state.assign_var(&format!("{name}.{fnm}"), Interval::for_ty(fty));
                        }
                        if let Some(target_fn) = self.prog.find_fn(callee) {
                            for ens in &target_fn.ensures {
                                let sub = subst_params(ens, &target_fn.params, args);
                                let renamed = instantiate_result_and_old(&sub, name);
                                if let Some(next) = refine_cond(state, &renamed, true, self.const_vals) {
                                    *state = next;
                                }
                            }
                        }
                    } else if let Some(src) = as_key(value) {
                        for (fnm, fty) in &rec.fields {
                            let src_key = format!("{src}.{fnm}");
                            let src_iv = prev_state
                                .get_interval(&src_key)
                                .unwrap_or_else(|| Interval::for_ty(fty));
                            let src_sym = prev_state.get_sym(&src_key);
                            state.assign_sym(&format!("{name}.{fnm}"), src_sym, src_iv);
                            let _ = state.add_diff(&format!("{name}.{fnm}"), &src_key, 0);
                            let _ = state.add_diff(&src_key, &format!("{name}.{fnm}"), 0);
                        }
                    }
                    for inv in &rec.invariants {
                        let renamed = rename_record_fields(inv, name);
                        if let Some(next) = refine_cond(state, &renamed, true, self.const_vals) {
                            *state = next;
                        }
                    }
                }
            }
            Ty::Unit => {}
        }
    }

    fn verify_spec_expr(&mut self, expr: &MirExpr, state: &AbstractState) {
        match &expr.kind {
            MirExprKind::Unary { op, expr: inner } => {
                self.verify_spec_expr(inner, state);
                if *op == ms_syntax::ast::UnOp::Neg {
                    let iv = eval_interval(state, expr, self.const_vals);
                    let ok = iv.is_some_and(|i| i.fits_in(&expr.ty));
                    let detail = match iv {
                        Some(i) if ok => format!("Neg range `[{}, {}]` fits `{:?}`", i.lo, i.hi, expr.ty),
                        Some(i) => format!("Neg result `[{}, {}]` may overflow `{:?}`", i.lo, i.hi, expr.ty),
                        None => format!("Neg result could not be bounded inside `{:?}`", expr.ty),
                    };
                    self.record_goal("arith_bounds", ok, detail, expr.span);
                }
            }
            MirExprKind::Binary { op, left, right } => {
                self.verify_spec_expr(left, state);
                match op {
                    BinOp::And | BinOp::Implies => {
                        let rhs_state = refine_cond(state, left, true, self.const_vals)
                            .unwrap_or_else(|| state.clone());
                        self.verify_spec_expr(right, &rhs_state);
                    }
                    BinOp::Or => {
                        let rhs_state = refine_cond(state, left, false, self.const_vals)
                            .unwrap_or_else(|| state.clone());
                        self.verify_spec_expr(right, &rhs_state);
                    }
                    BinOp::Div | BinOp::Rem | BinOp::Shl | BinOp::Shr => {
                        self.verify_spec_expr(right, state);
                        self.check_binary_overflow(*op, expr, state);
                    }
                    _ => {
                        self.verify_spec_expr(right, state);
                    }
                }
            }
            MirExprKind::Index { .. } => self.verify_expr(expr, state),
            MirExprKind::Cast { expr: inner, .. }
            | MirExprKind::Field { base: inner, .. }
            | MirExprKind::Len(inner)
            | MirExprKind::AsBytes(inner)
            | MirExprKind::Old(inner) => self.verify_spec_expr(inner, state),
            MirExprKind::Call { args, .. } => {
                for a in args {
                    self.verify_spec_expr(a, state);
                }
            }
            _ => {}
        }
    }

    fn verify_expr(&mut self, expr: &MirExpr, state: &AbstractState) {
        match &expr.kind {
            MirExprKind::Unary { op, expr: inner } => {
                self.verify_expr(inner, state);
                if *op == ms_syntax::ast::UnOp::Neg {
                    let iv = eval_interval(state, expr, self.const_vals);
                    let ok = iv.is_some_and(|i| i.fits_in(&expr.ty));
                    let detail = match iv {
                        Some(i) if ok => format!("Neg range `[{}, {}]` fits `{:?}`", i.lo, i.hi, expr.ty),
                        Some(i) => format!("Neg result `[{}, {}]` may overflow `{:?}`", i.lo, i.hi, expr.ty),
                        None => format!("Neg result could not be bounded inside `{:?}`", expr.ty),
                    };
                    self.record_goal("arith_bounds", ok, detail, expr.span);
                }
            }
            MirExprKind::Binary { op, left, right } => {
                self.verify_expr(left, state);
                self.verify_expr(right, state);
                if matches!(
                    op,
                    BinOp::Add | BinOp::Sub | BinOp::Mul | BinOp::Div | BinOp::Rem | BinOp::Shl | BinOp::Shr
                ) {
                    self.check_binary_overflow(*op, expr, state);
                }
            }
            MirExprKind::Cast { expr: inner, ty } => {
                self.verify_expr(inner, state);
                if let Some(iv) = eval_interval(state, inner, self.const_vals) {
                    let ok = iv.fits_in(ty);
                    self.record_goal(
                        "cast_in_range",
                        ok,
                        if ok {
                            format!("cast `[{}, {}]` fits in `{ty:?}`", iv.lo, iv.hi)
                        } else {
                            format!("cast range `[{}, {}]` may exceed `{ty:?}` bounds", iv.lo, iv.hi)
                        },
                        expr.span,
                    );
                }
            }
            MirExprKind::Index { base, index } => {
                self.verify_expr(base, state);
                self.verify_expr(index, state);
                if let Some(bkey) = as_key(base) {
                    self.check_index_bounds(&bkey, index, state, expr.span);
                } else {
                    let len_iv = match &base.kind {
                        MirExprKind::ByteStr(bs) => Some(Interval::exact(bs.len() as i128)),
                        MirExprKind::ArrayLit(els) => Some(Interval::exact(els.len() as i128)),
                        MirExprKind::ArrayRepeat(_, cnt) => Some(Interval::exact(*cnt as i128)),
                        _ => None,
                    };
                    let idx_iv = eval_interval(state, index, self.const_vals);
                    let ok = match (len_iv, idx_iv) {
                        (Some(l), Some(i)) => i.lo >= 0 && i.hi < l.lo,
                        _ => false,
                    };
                    self.record_goal(
                        "in_bounds",
                        ok,
                        if ok {
                            "slice index statically within literal bounds".into()
                        } else {
                            "could not prove slice index in bounds".into()
                        },
                        expr.span,
                    );
                }
            }
            MirExprKind::Field { base, .. } | MirExprKind::Len(base) | MirExprKind::AsBytes(base) => {
                self.verify_expr(base, state);
            }
            MirExprKind::ArrayLit(els) => {
                for el in els {
                    self.verify_expr(el, state);
                }
            }
            MirExprKind::ArrayRepeat(v, _) => self.verify_expr(v, state),
            MirExprKind::RecordLit { name, fields } => {
                for (_, v) in fields {
                    self.verify_expr(v, state);
                }
                if let Some(rec) = self.prog.records.get(name).cloned() {
                    self.check_record_invariants_on_lit(&rec, fields, state, expr.span);
                }
            }
            MirExprKind::Call { callee, args } => {
                for a in args {
                    self.verify_expr(a, state);
                }
                if let Some(target_fn) = self.prog.find_fn(callee) {
                    // Check `callee` preconditions with argument substitution
                    for (idx, req) in target_fn.requires.iter().enumerate() {
                        let sub = subst_params(req, &target_fn.params, args);
                        let ok = prove_bool(state, &sub, self.const_vals);
                        self.record_goal(
                            &format!("call_{callee}_requires_{idx}"),
                            ok,
                            if ok {
                                format!("precondition #{idx} holds for `{callee}(...)`")
                            } else {
                                format!("failed to prove precondition #{idx} calling `{callee}`")
                            },
                            expr.span,
                        );
                    }
                    // Self-recursion termination check under `@total`
                    if *callee == self.current_fn.name && self.current_fn.is_total {
                        let rec_ok = args.first().zip(self.current_fn.params.first()).is_some_and(|(a, (p, _, _))| {
                            let lt = MirExpr {
                                kind: MirExprKind::Binary {
                                    op: BinOp::Lt,
                                    left: Box::new(a.clone()),
                                    right: Box::new(MirExpr {
                                        kind: MirExprKind::Var(p.clone()),
                                        ty: a.ty.clone(),
                                        span: expr.span,
                                    }),
                                },
                                ty: Ty::Bool,
                                span: expr.span,
                            };
                            let nonneg = MirExpr {
                                kind: MirExprKind::Binary {
                                    op: BinOp::Ge,
                                    left: Box::new(a.clone()),
                                    right: Box::new(MirExpr {
                                        kind: MirExprKind::Int(0),
                                        ty: a.ty.clone(),
                                        span: expr.span,
                                    }),
                                },
                                ty: Ty::Bool,
                                span: expr.span,
                            };
                            prove_bool(state, &lt, self.const_vals) && prove_bool(state, &nonneg, self.const_vals)
                        });
                        self.record_goal(
                            "total_recursion_decreases",
                            rec_ok,
                            if rec_ok {
                                format!("recursive call `{callee}` strictly decreases first parameter")
                            } else {
                                format!("could not prove recursive call `{callee}` decreases under `@total`")
                            },
                            expr.span,
                        );
                    }
                }
            }
            _ => {}
        }
    }

    fn check_binary_overflow(&mut self, op: BinOp, expr: &MirExpr, state: &AbstractState) {
        let MirExprKind::Binary { left, right, .. } = &expr.kind else {
            return;
        };
        if matches!(op, BinOp::Div | BinOp::Rem) {
            if let Some(riv) = eval_interval(state, right, self.const_vals) {
                let nz = riv.lo > 0 || riv.hi < 0;
                self.record_goal(
                    "nonzero_divisor",
                    nz,
                    if nz {
                        format!("divisor `[{}, {}]` cannot be 0", riv.lo, riv.hi)
                    } else {
                        format!("divisor range `[{}, {}]` may be 0", riv.lo, riv.hi)
                    },
                    expr.span,
                );
                if !nz {
                    return;
                }
            }
        }
        if matches!(op, BinOp::Shl | BinOp::Shr) {
            let w = width_of(&expr.ty) as i128;
            if let Some(riv) = eval_interval(state, right, self.const_vals) {
                let ok = riv.lo >= 0 && riv.hi < w;
                self.record_goal(
                    "shift_in_width",
                    ok,
                    if ok {
                        format!("shift `[{}, {}]` < {w}", riv.lo, riv.hi)
                    } else {
                        format!("shift `[{}, {}]` out of bit width 0..{w}", riv.lo, riv.hi)
                    },
                    expr.span,
                );
                if !ok {
                    return;
                }
            }
        }
        let iv = eval_interval(state, expr, self.const_vals);
        let ok = iv.is_some_and(|i| i.fits_in(&expr.ty));
        let detail = match iv {
            Some(i) if ok => format!("{op:?} range `[{}, {}]` fits `{:?}`", i.lo, i.hi, expr.ty),
            Some(i) => format!("{op:?} result `[{}, {}]` may overflow `{:?}`", i.lo, i.hi, expr.ty),
            None => format!("{op:?} result could not be bounded inside `{:?}`", expr.ty),
        };
        let _ = (left, right);
        self.record_goal("arith_bounds", ok, detail, expr.span);
    }

    fn check_index_bounds(
        &mut self,
        base_key: &str,
        index: &MirExpr,
        state: &AbstractState,
        span: Span,
    ) {
        let len_expr = MirExpr {
            kind: MirExprKind::Len(Box::new(MirExpr {
                kind: MirExprKind::Var(base_key.to_string()),
                ty: Ty::Bytes,
                span,
            })),
            ty: Ty::U64,
            span,
        };
        let ge_zero = MirExpr {
            kind: MirExprKind::Binary {
                op: BinOp::Ge,
                left: Box::new(index.clone()),
                right: Box::new(MirExpr {
                    kind: MirExprKind::Int(0),
                    ty: index.ty.clone(),
                    span,
                }),
            },
            ty: Ty::Bool,
            span,
        };
        let lt_len = MirExpr {
            kind: MirExprKind::Binary {
                op: BinOp::Lt,
                left: Box::new(index.clone()),
                right: Box::new(len_expr),
            },
            ty: Ty::Bool,
            span,
        };
        let ok = prove_bool(state, &ge_zero, self.const_vals) && prove_bool(state, &lt_len, self.const_vals);
        self.record_goal(
            "in_bounds",
            ok,
            if ok {
                format!("index into `{base_key}` statically proved < len({base_key})")
            } else {
                format!("failed to prove index into `{base_key}` is within bounds [0, len({base_key}))")
            },
            span,
        );
    }

    fn check_record_invariants_on_lit(
        &mut self,
        rec: &MirRecord,
        fields: &[(String, MirExpr)],
        state: &AbstractState,
        span: Span,
    ) {
        let mut temp_state = state.clone();
        for (fnm, fexpr) in fields {
            let fiv = eval_interval(state, fexpr, self.const_vals).unwrap_or(Interval::for_ty(&fexpr.ty));
            let fsym = eval_affine(state, fexpr, self.const_vals);
            temp_state.assign_sym(&format!("__tmp_rec.{fnm}"), fsym, fiv);
            if let Some(k) = as_key(fexpr) {
                let _ = temp_state.add_diff(&format!("__tmp_rec.{fnm}"), &k, 0);
                let _ = temp_state.add_diff(&k, &format!("__tmp_rec.{fnm}"), 0);
            }
        }
        for (idx, inv) in rec.invariants.iter().enumerate() {
            let renamed = rename_record_fields(inv, "__tmp_rec");
            let ok = prove_bool(&temp_state, &renamed, self.const_vals);
            self.record_goal(
                &format!("record_{}_invariant_{idx}", rec.name),
                ok,
                if ok {
                    format!("record `{}` invariant #{idx} holds at construction", rec.name)
                } else {
                    format!("record `{}` construction violates invariant #{idx}", rec.name)
                },
                span,
            );
        }
    }

    fn check_record_invariants_on_var(
        &mut self,
        var: &str,
        rec: &MirRecord,
        state: &AbstractState,
        span: Span,
    ) {
        for (idx, inv) in rec.invariants.iter().enumerate() {
            let renamed = rename_record_fields(inv, var);
            let ok = prove_bool(state, &renamed, self.const_vals);
            self.record_goal(
                &format!("record_{}_update_invariant_{idx}", rec.name),
                ok,
                if ok {
                    format!("record `{}` field update preserves invariant #{idx}", rec.name)
                } else {
                    format!("record `{}` field update violates invariant #{idx}", rec.name)
                },
                span,
            );
        }
    }

    fn check_measure_decreases(
        &self,
        entry_state: &AbstractState,
        end_state: &AbstractState,
        dec: &MirExpr,
        entry_iv: Option<Interval>,
        _mutated: &BTreeSet<String>,
    ) -> bool {
        let Some(end_iv) = eval_interval(end_state, dec, self.const_vals) else {
            return false;
        };
        if end_iv.lo < 0 {
            return false;
        }
        // Check symbolic affine difference `end_dec - entry_dec < 0`!
        let m_before = eval_affine(entry_state, dec, self.const_vals);
        let m_after = eval_affine(end_state, dec, self.const_vals);
        if let Some(diff) = m_after.sub(&m_before) {
            if affine_ub(end_state, &diff).is_some_and(|u| u < 0) {
                return true;
            }
        }
        if let Some(eiv) = entry_iv {
            if end_iv.hi < eiv.lo {
                return true;
            }
        }
        false
    }

    fn check_return_ensures(
        &mut self,
        state: &AbstractState,
        ret_val: Option<&MirExpr>,
        span: Span,
    ) {
        if self.current_fn.ensures.is_empty() {
            return;
        }
        let mut post_state = state.clone();
        if let Some(rv) = ret_val {
            let ret_ty = self.current_fn.ret_ty.clone();
            self.bind_value(&mut post_state, "result", &ret_ty, rv);
        }
        for (idx, ens) in self.current_fn.ensures.iter().enumerate() {
            self.verify_spec_expr(ens, &post_state);
            let ok = prove_bool(&post_state, ens, self.const_vals);
            self.record_goal(
                &format!("ensures_{idx}"),
                ok,
                if ok {
                    format!("postcondition #{idx} verified")
                } else {
                    format!("failed to prove postcondition #{idx}")
                },
                ens.span.join(span),
            );
        }
    }
}

// placeholder macro removed

fn havoc_state(base: &AbstractState, mutated: &BTreeSet<String>) -> AbstractState {
    let mut out = AbstractState::new();
    out.var_types = base.var_types.clone();
    let touches_mutated = |k: &str| {
        let bv = k.strip_prefix("len#").unwrap_or(k).split('.').next().unwrap_or("");
        mutated.contains(bv)
    };
    for (k, &iv) in &base.intervals {
        if touches_mutated(k) {
            if k.starts_with("len#") {
                out.intervals
                    .insert(k.clone(), Interval { lo: 0, hi: u64::MAX as i128 });
            } else if let Some(ty) = base.var_types.get(k) {
                out.intervals.insert(k.clone(), Interval::for_ty(ty));
            }
        } else {
            out.intervals.insert(k.clone(), iv);
        }
    }
    for ((a, b), &c) in &base.diffs {
        if !touches_mutated(a) && !touches_mutated(b) {
            out.diffs.insert((a.clone(), b.clone()), c);
        }
    }
    for (k, form) in &base.sym {
        if !touches_mutated(k) && !form.terms.keys().any(|t| touches_mutated(t)) {
            out.sym.insert(k.clone(), form.clone());
        }
    }
    for lc in &base.linear_constraints {
        if !lc.upper_form.terms.keys().any(|t| touches_mutated(t)) {
            out.linear_constraints.push(lc.clone());
        }
    }
    out
}

fn collect_mutated(blk: &MirBlock, out: &mut BTreeSet<String>) {
    for stmt in &blk.stmts {
        match stmt {
            MirStmt::Assign { name, .. }
            | MirStmt::AssignField { var: name, .. }
            | MirStmt::AssignIndex { var: name, .. }
            | MirStmt::PushByte { buf_var: name, .. } => {
                out.insert(name.clone());
            }
            MirStmt::If { then_blk, else_blk, .. } => {
                collect_mutated(then_blk, out);
                if let Some(eb) = else_blk {
                    collect_mutated(eb, out);
                }
            }
            MirStmt::While { body, .. } => collect_mutated(body, out),
            _ => {}
        }
    }
}

fn rename_record_fields(expr: &MirExpr, prefix: &str) -> MirExpr {
    let kind = match &expr.kind {
        MirExprKind::Var(name) => MirExprKind::Var(format!("{prefix}.{name}")),
        MirExprKind::Unary { op, expr: inner } => MirExprKind::Unary {
            op: *op,
            expr: Box::new(rename_record_fields(inner, prefix)),
        },
        MirExprKind::Binary { op, left, right } => MirExprKind::Binary {
            op: *op,
            left: Box::new(rename_record_fields(left, prefix)),
            right: Box::new(rename_record_fields(right, prefix)),
        },
        MirExprKind::Cast { expr: inner, ty } => MirExprKind::Cast {
            expr: Box::new(rename_record_fields(inner, prefix)),
            ty: ty.clone(),
        },
        other => other.clone(),
    };
    MirExpr {
        kind,
        ty: expr.ty.clone(),
        span: expr.span,
    }
}

fn subst_params(expr: &MirExpr, params: &[(String, bool, Ty)], args: &[MirExpr]) -> MirExpr {
    let kind = match &expr.kind {
        MirExprKind::Var(name) => {
            if let Some(idx) = params.iter().position(|(p, _, _)| p == name) {
                if let Some(arg) = args.get(idx) {
                    return arg.clone();
                }
            }
            MirExprKind::Var(name.clone())
        }
        MirExprKind::Unary { op, expr: inner } => MirExprKind::Unary {
            op: *op,
            expr: Box::new(subst_params(inner, params, args)),
        },
        MirExprKind::Binary { op, left, right } => MirExprKind::Binary {
            op: *op,
            left: Box::new(subst_params(left, params, args)),
            right: Box::new(subst_params(right, params, args)),
        },
        MirExprKind::Len(inner) => MirExprKind::Len(Box::new(subst_params(inner, params, args))),
        MirExprKind::Field { base, field } => MirExprKind::Field {
            base: Box::new(subst_params(base, params, args)),
            field: field.clone(),
        },
        MirExprKind::Cast { expr: inner, ty } => MirExprKind::Cast {
            expr: Box::new(subst_params(inner, params, args)),
            ty: ty.clone(),
        },
        other => other.clone(),
    };
    MirExpr {
        kind,
        ty: expr.ty.clone(),
        span: expr.span,
    }
}

fn instantiate_result_and_old(expr: &MirExpr, res_name: &str) -> MirExpr {
    let kind = match &expr.kind {
        MirExprKind::ResultVar => MirExprKind::Var(res_name.to_string()),
        MirExprKind::Old(inner) => return (**inner).clone(),
        MirExprKind::Unary { op, expr: inner } => MirExprKind::Unary {
            op: *op,
            expr: Box::new(instantiate_result_and_old(inner, res_name)),
        },
        MirExprKind::Binary { op, left, right } => MirExprKind::Binary {
            op: *op,
            left: Box::new(instantiate_result_and_old(left, res_name)),
            right: Box::new(instantiate_result_and_old(right, res_name)),
        },
        MirExprKind::Len(inner) => {
            MirExprKind::Len(Box::new(instantiate_result_and_old(inner, res_name)))
        }
        MirExprKind::Field { base, field } => MirExprKind::Field {
            base: Box::new(instantiate_result_and_old(base, res_name)),
            field: field.clone(),
        },
        MirExprKind::Cast { expr: inner, ty } => MirExprKind::Cast {
            expr: Box::new(instantiate_result_and_old(inner, res_name)),
            ty: ty.clone(),
        },
        other => other.clone(),
    };
    MirExpr {
        kind,
        ty: expr.ty.clone(),
        span: expr.span,
    }
}
