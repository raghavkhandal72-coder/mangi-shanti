use crate::ir::*;
use ms_syntax::ast::*;
use ms_types::{CheckedProgram, Ty};
use std::collections::HashMap;

pub fn lower_program(prog: &CheckedProgram) -> MirProgram {
    let mut consts_ty = HashMap::new();
    for c in &prog.consts {
        consts_ty.insert(c.name.clone(), c.ty.clone());
    }
    let mut fn_sigs = HashMap::new();
    for f in &prog.fns {
        fn_sigs.insert(
            f.name.clone(),
            (
                f.params.iter().map(|p| p.ty.clone()).collect::<Vec<_>>(),
                f.ret_ty.clone(),
            ),
        );
    }
    // Built-in return types
    fn_sigs.insert("buf_new".into(), (vec![], Ty::Buf));
    fn_sigs.insert("stdin_bytes".into(), (vec![], Ty::Buf));
    fn_sigs.insert("stdin_read_byte".into(), (vec![], Ty::I64));
    fn_sigs.insert("stdout_write".into(), (vec![Ty::Bytes], Ty::Unit));
    fn_sigs.insert("stdout_write_byte".into(), (vec![Ty::U8], Ty::Unit));
    fn_sigs.insert("print_u64".into(), (vec![Ty::U64], Ty::Unit));
    fn_sigs.insert("clock_now".into(), (vec![], Ty::U64));
    fn_sigs.insert("audit_event".into(), (vec![Ty::U64, Ty::U64], Ty::Unit));

    let lowerer = Lowerer {
        records: &prog.records,
        consts: &consts_ty,
        fn_sigs: &fn_sigs,
    };

    let consts = prog
        .consts
        .iter()
        .map(|c| {
            let env = HashMap::new();
            MirConst {
                name: c.name.clone(),
                ty: c.ty.clone(),
                value: lowerer.lower_expr(&c.value, Some(&c.ty), &env, None),
                span: c.span,
            }
        })
        .collect();

    let mut records = HashMap::new();
    for (name, rec) in &prog.records {
        let mut r_env = HashMap::new();
        for (fname, fty) in &rec.fields {
            r_env.insert(fname.clone(), fty.clone());
        }
        let invs = rec
            .invariants
            .iter()
            .map(|e| lowerer.lower_expr(e, Some(&Ty::Bool), &r_env, None))
            .collect();
        records.insert(
            name.clone(),
            MirRecord {
                name: rec.name.clone(),
                is_linear: rec.is_linear,
                fields: rec.fields.clone(),
                invariants: invs,
                span: rec.span,
            },
        );
    }

    let fns = prog
        .fns
        .iter()
        .map(|f| {
            let mut env = HashMap::new();
            for p in &f.params {
                env.insert(p.name.clone(), p.ty.clone());
            }
            let reqs = f
                .requires
                .iter()
                .map(|r| lowerer.lower_expr(r, Some(&Ty::Bool), &env, Some(&f.ret_ty)))
                .collect();
            let enss = f
                .ensures
                .iter()
                .map(|e| lowerer.lower_expr(e, Some(&Ty::Bool), &env, Some(&f.ret_ty)))
                .collect();
            let body = lowerer.lower_block(&f.body, Some(&f.ret_ty), &mut env, Some(&f.ret_ty));
            MirFn {
                name: f.name.clone(),
                is_pub: f.is_pub,
                is_total: f.is_total,
                never_panics: f.never_panics,
                params: f
                    .params
                    .iter()
                    .map(|p| (p.name.clone(), p.is_mut, p.ty.clone()))
                    .collect(),
                ret_ty: f.ret_ty.clone(),
                uses: f.uses.clone(),
                requires: reqs,
                ensures: enss,
                body,
                span: f.span,
            }
        })
        .collect();

    let tests = prog
        .tests
        .iter()
        .map(|t| {
            let mut env = HashMap::new();
            MirTest {
                name: t.name.clone(),
                body: lowerer.lower_block(&t.body, Some(&Ty::Unit), &mut env, None),
                span: t.span,
            }
        })
        .collect();

    MirProgram {
        consts,
        records,
        record_order: prog.record_order.clone(),
        fns,
        tests,
    }
}

struct Lowerer<'a> {
    records: &'a HashMap<String, ms_types::CheckedRecord>,
    consts: &'a HashMap<String, Ty>,
    fn_sigs: &'a HashMap<String, (Vec<Ty>, Ty)>,
}

impl<'a> Lowerer<'a> {
    fn lower_block(
        &self,
        blk: &Block,
        expected: Option<&Ty>,
        env: &mut HashMap<String, Ty>,
        ret_ty: Option<&Ty>,
    ) -> MirBlock {
        let mut stmts = Vec::new();
        for s in &blk.stmts {
            stmts.push(self.lower_stmt(s, env, ret_ty));
        }
        let tail = blk
            .tail
            .as_ref()
            .map(|t| Box::new(self.lower_expr(t, expected, env, ret_ty)));
        MirBlock {
            stmts,
            tail,
            span: blk.span,
        }
    }

    fn lower_stmt(&self, stmt: &Stmt, env: &mut HashMap<String, Ty>, ret_ty: Option<&Ty>) -> MirStmt {
        match stmt {
            Stmt::Let { name, is_mut, ty, value, span } => {
                let hinted = ty.as_ref().and_then(|t| Ty::from_ast(t, self.records, *span).ok());
                let val = self.lower_expr(value, hinted.as_ref(), env, ret_ty);
                let final_ty = hinted.unwrap_or_else(|| val.ty.clone());
                env.insert(name.clone(), final_ty.clone());
                MirStmt::Let {
                    name: name.clone(),
                    is_mut: *is_mut,
                    ty: final_ty,
                    value: val,
                    span: *span,
                }
            }
            Stmt::Unpack { record, fields, value, span } => {
                let val = self.lower_expr(value, Some(&Ty::Record(record.clone())), env, ret_ty);
                let rec = self.records.get(record);
                let typed_fields: Vec<(String, Ty)> = fields
                    .iter()
                    .map(|fnm| {
                        let fty = rec
                            .and_then(|r| r.fields.iter().find(|(n, _)| n == fnm).map(|(_, t)| t.clone()))
                            .unwrap_or(Ty::U64);
                        env.insert(fnm.clone(), fty.clone());
                        (fnm.clone(), fty)
                    })
                    .collect();
                MirStmt::Unpack {
                    record: record.clone(),
                    fields: typed_fields,
                    value: val,
                    span: *span,
                }
            }
            Stmt::Assign { target, op, value, span } => match target {
                AssignTarget::Var(name) => {
                    let hint = env.get(name);
                    MirStmt::Assign {
                        name: name.clone(),
                        op: *op,
                        value: self.lower_expr(value, hint, env, ret_ty),
                        span: *span,
                    }
                }
                AssignTarget::Field(var, field) => {
                    let hint = env.get(var).and_then(|t| match t {
                        Ty::Record(r) => self.records.get(r).and_then(|rec| {
                            rec.fields.iter().find(|(n, _)| n == field).map(|(_, ft)| ft.clone())
                        }),
                        _ => None,
                    });
                    MirStmt::AssignField {
                        var: var.clone(),
                        field: field.clone(),
                        op: *op,
                        value: self.lower_expr(value, hint.as_ref(), env, ret_ty),
                        span: *span,
                    }
                }
                AssignTarget::Index(var, idx) => {
                    let hint = env.get(var).and_then(|t| match t {
                        Ty::Buf => Some(Ty::U8),
                        Ty::Array { elem, .. } => Some((**elem).clone()),
                        _ => None,
                    });
                    MirStmt::AssignIndex {
                        var: var.clone(),
                        index: self.lower_expr(idx, Some(&Ty::U64), env, ret_ty),
                        op: *op,
                        value: self.lower_expr(value, hint.as_ref(), env, ret_ty),
                        span: *span,
                    }
                }
            },
            Stmt::If { cond, then_blk, else_blk, span } => {
                let c = self.lower_expr(cond, Some(&Ty::Bool), env, ret_ty);
                let mut t_env = env.clone();
                let tb = self.lower_block(then_blk, None, &mut t_env, ret_ty);
                let eb = else_blk.as_ref().map(|b| {
                    let mut e_env = env.clone();
                    self.lower_block(b, None, &mut e_env, ret_ty)
                });
                MirStmt::If {
                    cond: c,
                    then_blk: tb,
                    else_blk: eb,
                    span: *span,
                }
            }
            Stmt::While { cond, invariants, decreases, body, span } => {
                let c = self.lower_expr(cond, Some(&Ty::Bool), env, ret_ty);
                let invs = invariants
                    .iter()
                    .map(|i| self.lower_expr(i, Some(&Ty::Bool), env, ret_ty))
                    .collect();
                let dec = decreases
                    .as_ref()
                    .map(|d| self.lower_expr(d, Some(&Ty::U64), env, ret_ty));
                let mut b_env = env.clone();
                let mb = self.lower_block(body, None, &mut b_env, ret_ty);
                MirStmt::While {
                    cond: c,
                    invariants: invs,
                    decreases: dec,
                    body: mb,
                    span: *span,
                }
            }
            Stmt::Assert { cond, span } => MirStmt::Assert {
                cond: self.lower_expr(cond, Some(&Ty::Bool), env, ret_ty),
                span: *span,
            },
            Stmt::Return { value, span } => MirStmt::Return {
                value: value
                    .as_ref()
                    .map(|v| self.lower_expr(v, ret_ty, env, ret_ty)),
                span: *span,
            },
            Stmt::Expr { expr, span } => {
                if let ExprKind::MethodCall { receiver, method, args } = &expr.kind {
                    if method == "push" {
                        if let ExprKind::Ident(buf_var) = &receiver.kind {
                            if let Some(arg) = args.first() {
                                return MirStmt::PushByte {
                                    buf_var: buf_var.clone(),
                                    byte: self.lower_expr(arg, Some(&Ty::U8), env, ret_ty),
                                    span: *span,
                                };
                            }
                        }
                    }
                }
                MirStmt::Expr {
                    expr: self.lower_expr(expr, None, env, ret_ty),
                    span: *span,
                }
            }
        }
    }

    fn lower_expr(
        &self,
        expr: &Expr,
        expected: Option<&Ty>,
        env: &HashMap<String, Ty>,
        ret_ty: Option<&Ty>,
    ) -> MirExpr {
        let span = expr.span;
        match &expr.kind {
            ExprKind::Int(v) => {
                let ty = match expected {
                    Some(t) if t.is_int() => t.clone(),
                    _ if *v >= 0 && *v <= u64::MAX as i128 => Ty::U64,
                    _ => Ty::I64,
                };
                MirExpr { kind: MirExprKind::Int(*v), ty, span }
            }
            ExprKind::Bool(b) => MirExpr { kind: MirExprKind::Bool(*b), ty: Ty::Bool, span },
            ExprKind::ByteStr(bs) => MirExpr { kind: MirExprKind::ByteStr(bs.clone()), ty: Ty::Bytes, span },
            ExprKind::ArrayLit(els) => {
                let inner_hint = match expected {
                    Some(Ty::Array { elem, .. }) => Some(elem.as_ref()),
                    _ => None,
                };
                let lowered: Vec<MirExpr> = els
                    .iter()
                    .map(|e| self.lower_expr(e, inner_hint, env, ret_ty))
                    .collect();
                let elem_ty = lowered.first().map(|e| e.ty.clone()).unwrap_or(Ty::U8);
                let len = lowered.len();
                MirExpr {
                    kind: MirExprKind::ArrayLit(lowered),
                    ty: Ty::Array { elem: Box::new(elem_ty), len },
                    span,
                }
            }
            ExprKind::ArrayRepeat { val, count } => {
                let inner_hint = match expected {
                    Some(Ty::Array { elem, .. }) => Some(elem.as_ref()),
                    _ => None,
                };
                let v = self.lower_expr(val, inner_hint, env, ret_ty);
                let et = v.ty.clone();
                MirExpr {
                    kind: MirExprKind::ArrayRepeat(Box::new(v), *count),
                    ty: Ty::Array { elem: Box::new(et), len: *count },
                    span,
                }
            }
            ExprKind::Ident(name) => {
                if name == "result" {
                    if let Some(rt) = ret_ty {
                        return MirExpr { kind: MirExprKind::ResultVar, ty: rt.clone(), span };
                    }
                }
                let ty = env
                    .get(name)
                    .or_else(|| self.consts.get(name))
                    .cloned()
                    .unwrap_or(Ty::U64);
                MirExpr { kind: MirExprKind::Var(name.clone()), ty, span }
            }
            ExprKind::Old(inner) => {
                let li = self.lower_expr(inner, expected, env, ret_ty);
                let ty = li.ty.clone();
                MirExpr { kind: MirExprKind::Old(Box::new(li)), ty, span }
            }
            ExprKind::Borrow { expr: inner } => {
                if let ExprKind::Ident(name) = &inner.kind {
                    MirExpr { kind: MirExprKind::Borrow(name.clone()), ty: Ty::Bytes, span }
                } else {
                    let li = self.lower_expr(inner, None, env, ret_ty);
                    MirExpr { kind: MirExprKind::AsBytes(Box::new(li)), ty: Ty::Bytes, span }
                }
            }
            ExprKind::Unary { op, expr: inner } => {
                let li = self.lower_expr(inner, expected, env, ret_ty);
                let ty = li.ty.clone();
                MirExpr { kind: MirExprKind::Unary { op: *op, expr: Box::new(li) }, ty, span }
            }
            ExprKind::Binary { op, left, right } => {
                let is_cmp = matches!(op, BinOp::Eq | BinOp::Ne | BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge);
                let is_bool = matches!(op, BinOp::And | BinOp::Or | BinOp::Implies);
                let l_hint = if is_bool {
                    Some(&Ty::Bool)
                } else if !is_cmp {
                    expected
                } else {
                    None
                };
                let ll = self.lower_expr(left, l_hint, env, ret_ty);
                let lr = self.lower_expr(right, Some(&ll.ty), env, ret_ty);
                let ty = if is_cmp || is_bool { Ty::Bool } else { ll.ty.clone() };
                MirExpr { kind: MirExprKind::Binary { op: *op, left: Box::new(ll), right: Box::new(lr) }, ty, span }
            }
            ExprKind::Cast { expr: inner, ty } => {
                let target = Ty::from_ast(ty, self.records, span).unwrap_or(Ty::U64);
                let li = self.lower_expr(inner, None, env, ret_ty);
                MirExpr { kind: MirExprKind::Cast { expr: Box::new(li), ty: target.clone() }, ty: target, span }
            }
            ExprKind::Index { base, index } => {
                let lb = self.lower_expr(base, None, env, ret_ty);
                let li = self.lower_expr(index, Some(&Ty::U64), env, ret_ty);
                let et = match &lb.ty {
                    Ty::Bytes | Ty::Buf => Ty::U8,
                    Ty::Array { elem, .. } => (**elem).clone(),
                    _ => Ty::U8,
                };
                MirExpr { kind: MirExprKind::Index { base: Box::new(lb), index: Box::new(li) }, ty: et, span }
            }
            ExprKind::Field { base, field } => {
                let lb = self.lower_expr(base, None, env, ret_ty);
                let ft = if let Ty::Record(rname) = &lb.ty {
                    self.records
                        .get(rname)
                        .and_then(|r| r.fields.iter().find(|(n, _)| n == field).map(|(_, t)| t.clone()))
                        .unwrap_or(Ty::U64)
                } else {
                    Ty::U64
                };
                MirExpr { kind: MirExprKind::Field { base: Box::new(lb), field: field.clone() }, ty: ft, span }
            }
            ExprKind::RecordLit { name, fields } => {
                let rec = self.records.get(name);
                let lf = fields
                    .iter()
                    .map(|(fnm, fval)| {
                        let fhint = rec.and_then(|r| r.fields.iter().find(|(n, _)| n == fnm).map(|(_, t)| t));
                        (fnm.clone(), self.lower_expr(fval, fhint, env, ret_ty))
                    })
                    .collect();
                MirExpr { kind: MirExprKind::RecordLit { name: name.clone(), fields: lf }, ty: Ty::Record(name.clone()), span }
            }
            ExprKind::Call { callee, args } => {
                if callee == "len" && args.len() == 1 {
                    let la = self.lower_expr(&args[0], None, env, ret_ty);
                    return MirExpr { kind: MirExprKind::Len(Box::new(la)), ty: Ty::U64, span };
                }
                let sig = self.fn_sigs.get(callee);
                let la = args
                    .iter()
                    .enumerate()
                    .map(|(idx, a)| {
                        let phint = sig.and_then(|(ps, _)| ps.get(idx));
                        self.lower_expr(a, phint, env, ret_ty)
                    })
                    .collect();
                let rty = sig.map(|(_, r)| r.clone()).unwrap_or(Ty::Unit);
                MirExpr { kind: MirExprKind::Call { callee: callee.clone(), args: la }, ty: rty, span }
            }
            ExprKind::MethodCall { receiver, method, args } => match method.as_str() {
                "len" => {
                    let lr = self.lower_expr(receiver, None, env, ret_ty);
                    MirExpr { kind: MirExprKind::Len(Box::new(lr)), ty: Ty::U64, span }
                }
                "as_bytes" => {
                    let lr = self.lower_expr(receiver, None, env, ret_ty);
                    MirExpr { kind: MirExprKind::AsBytes(Box::new(lr)), ty: Ty::Bytes, span }
                }
                _ => {
                    let lr = self.lower_expr(receiver, None, env, ret_ty);
                    let _ = args;
                    MirExpr { kind: MirExprKind::AsBytes(Box::new(lr)), ty: Ty::Unit, span }
                }
            },
        }
    }
}
