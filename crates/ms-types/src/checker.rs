use crate::types::*;
use ms_syntax::ast::*;
use ms_syntax::token::Span;
use std::collections::{BTreeSet, HashMap};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum MoveState {
    Owned,
    Moved,
    PartialMoved,
}

#[derive(Clone, Debug)]
struct VarInfo {
    ty: Ty,
    is_mut: bool,
    state: MoveState,
    in_outer_scope_of_loop: bool,
}

#[derive(Clone)]
struct FnSig {
    params: Vec<Ty>,
    ret_ty: Ty,
    uses: BTreeSet<Capability>,
}

pub fn check_program(program: &Program) -> Result<CheckedProgram, Vec<TypeError>> {
    let mut errors = Vec::new();
    let mut records = HashMap::new();
    let mut record_order = Vec::new();

    // 1. Register record skeletons
    for item in &program.items {
        if let Item::Record(rec) = item {
            if records.contains_key(&rec.name) {
                errors.push(TypeError {
                    message: format!("duplicate record `{}`", rec.name),
                    span: rec.span,
                });
                continue;
            }
            records.insert(
                rec.name.clone(),
                CheckedRecord {
                    name: rec.name.clone(),
                    is_linear: rec.is_linear,
                    fields: Vec::new(),
                    invariants: rec.invariants.clone(),
                    span: rec.span,
                },
            );
            record_order.push(rec.name.clone());
        }
    }

    // 2. Resolve record field types
    for item in &program.items {
        if let Item::Record(rec) = item {
            let mut fields = Vec::new();
            let mut seen = BTreeSet::new();
            for f in &rec.fields {
                if !seen.insert(f.name.clone()) {
                    errors.push(TypeError {
                        message: format!("duplicate field `{}` in record `{}`", f.name, rec.name),
                        span: f.span,
                    });
                    continue;
                }
                match Ty::from_ast(&f.ty, &records, f.span) {
                    Ok(ty) => fields.push((f.name.clone(), ty)),
                    Err(e) => errors.push(e),
                }
            }
            if let Some(entry) = records.get_mut(&rec.name) {
                entry.fields = fields;
            }
        }
    }

    // Validate record invariant expressions under record fields
    let mut const_env: HashMap<String, Ty> = HashMap::new();
    let mut consts = Vec::new();
    for item in &program.items {
        if let Item::Const(c) = item {
            match Ty::from_ast(&c.ty, &records, c.span) {
                Ok(ty) => {
                    if !ty.is_int() && ty != Ty::Bool {
                        errors.push(TypeError {
                            message: format!("constant `{}` must have scalar integer or bool type", c.name),
                            span: c.span,
                        });
                    }
                    const_env.insert(c.name.clone(), ty.clone());
                    consts.push(CheckedConst {
                        name: c.name.clone(),
                        ty,
                        value: c.value.clone(),
                        span: c.span,
                    });
                }
                Err(e) => errors.push(e),
            }
        }
    }

    // 3. Collect function signatures (including built-ins)
    let mut sigs = builtin_sigs();
    let mut fns = Vec::new();
    let mut tests = Vec::new();

    for item in &program.items {
        if let Item::Fn(f) = item {
            if sigs.contains_key(&f.name) {
                errors.push(TypeError {
                    message: format!("duplicate or reserved function name `{}`", f.name),
                    span: f.span,
                });
                continue;
            }
            let mut params = Vec::new();
            let mut p_tys = Vec::new();
            for p in &f.params {
                match Ty::from_ast(&p.ty, &records, p.span) {
                    Ok(ty) => {
                        p_tys.push(ty.clone());
                        params.push(CheckedParam {
                            name: p.name.clone(),
                            is_mut: p.is_mut,
                            ty,
                            span: p.span,
                        });
                    }
                    Err(e) => errors.push(e),
                }
            }
            let ret_ty = match Ty::from_ast(&f.ret_ty, &records, f.span) {
                Ok(t) => t,
                Err(e) => {
                    errors.push(e);
                    Ty::Unit
                }
            };
            let mut uses = BTreeSet::new();
            for cap_name in &f.uses {
                match Capability::parse(cap_name, f.span) {
                    Ok(c) => {
                        uses.insert(c);
                    }
                    Err(e) => errors.push(e),
                }
            }
            sigs.insert(
                f.name.clone(),
                FnSig {
                    params: p_tys,
                    ret_ty: ret_ty.clone(),
                    uses: uses.clone(),
                },
            );
            fns.push(CheckedFn {
                name: f.name.clone(),
                is_pub: f.is_pub,
                is_total: f.is_total,
                never_panics: f.never_panics,
                params,
                ret_ty,
                uses,
                requires: f.requires.clone(),
                ensures: f.ensures.clone(),
                body: f.body.clone(),
                span: f.span,
            });
        } else if let Item::Test(t) = item {
            tests.push(CheckedTest {
                name: t.name.clone(),
                body: t.body.clone(),
                span: t.span,
            });
        }
    }

    // Check const expressions
    for c in &consts {
        let mut ctx = CheckerCtx::new(&records, &sigs, &const_env, BTreeSet::new(), Ty::Unit, false);
        if let Ok(vt) = ctx.check_expr(&c.value, Some(&c.ty), true) {
            if vt != c.ty {
                errors.push(TypeError {
                    message: format!("constant `{}` initializer type mismatch: expected `{:?}`, got `{:?}`", c.name, c.ty, vt),
                    span: c.value.span,
                });
            }
        }
        errors.extend(ctx.errors);
    }

    // Check record invariants
    for rec in records.values() {
        let mut ctx = CheckerCtx::new(&records, &sigs, &const_env, BTreeSet::new(), Ty::Bool, true);
        for (fname, fty) in &rec.fields {
            ctx.env.insert(
                fname.clone(),
                VarInfo {
                    ty: fty.clone(),
                    is_mut: false,
                    state: MoveState::Owned,
                    in_outer_scope_of_loop: false,
                },
            );
        }
        for inv in &rec.invariants {
            if let Ok(t) = ctx.check_expr(inv, Some(&Ty::Bool), true) {
                if t != Ty::Bool {
                    errors.push(TypeError {
                        message: format!("record `{}` invariant must be `bool`, got `{:?}`", rec.name, t),
                        span: inv.span,
                    });
                }
            }
        }
        errors.extend(ctx.errors);
    }

    // 4. Check every function body, contracts, ownership & capabilities
    for f in &fns {
        let mut ctx = CheckerCtx::new(
            &records,
            &sigs,
            &const_env,
            f.uses.clone(),
            f.ret_ty.clone(),
            false,
        );
        for p in &f.params {
            ctx.env.insert(
                p.name.clone(),
                VarInfo {
                    ty: p.ty.clone(),
                    is_mut: p.is_mut,
                    state: MoveState::Owned,
                    in_outer_scope_of_loop: false,
                },
            );
        }

        // Contracts
        ctx.in_spec = true;
        for req in &f.requires {
            if let Ok(t) = ctx.check_expr(req, Some(&Ty::Bool), true) {
                if t != Ty::Bool {
                    ctx.errors.push(TypeError {
                        message: format!("`requires` clause must be `bool`, got `{t:?}`"),
                        span: req.span,
                    });
                }
            }
        }
        ctx.allow_result = true;
        for ens in &f.ensures {
            if let Ok(t) = ctx.check_expr(ens, Some(&Ty::Bool), true) {
                if t != Ty::Bool {
                    ctx.errors.push(TypeError {
                        message: format!("`ensures` clause must be `bool`, got `{t:?}`"),
                        span: ens.span,
                    });
                }
            }
        }
        ctx.allow_result = false;
        ctx.in_spec = false;

        // Body
        let body_ty = ctx.check_block(&f.body, Some(&f.ret_ty));
        if let Ok(bt) = body_ty {
            if bt != f.ret_ty && !ctx.always_returns(&f.body) {
                ctx.errors.push(TypeError {
                    message: format!(
                        "function `{}` return type mismatch: expected `{:?}`, got `{:?}`",
                        f.name, f.ret_ty, bt
                    ),
                    span: f.body.span,
                });
            }
        }
        ctx.check_unconsumed_linear(f.span);
        errors.extend(ctx.errors);
    }

    // 5. Check every `@test` block (allows all capabilities in tests)
    for t in &tests {
        let all_caps: BTreeSet<Capability> = [
            Capability::Stdin,
            Capability::Stdout,
            Capability::Clock,
            Capability::Audit,
        ]
        .into_iter()
        .collect();
        let mut ctx = CheckerCtx::new(&records, &sigs, &const_env, all_caps, Ty::Unit, false);
        let _ = ctx.check_block(&t.body, Some(&Ty::Unit));
        ctx.check_unconsumed_linear(t.span);
        errors.extend(ctx.errors);
    }

    if errors.is_empty() {
        Ok(CheckedProgram {
            consts,
            records,
            record_order,
            fns,
            tests,
        })
    } else {
        Err(errors)
    }
}

fn builtin_sigs() -> HashMap<String, FnSig> {
    let mut m = HashMap::new();
    let cap = |c: Capability| -> BTreeSet<Capability> { [c].into_iter().collect() };
    let empty = BTreeSet::new();

    m.insert("buf_new".into(), FnSig { params: vec![], ret_ty: Ty::Buf, uses: empty.clone() });
    m.insert("stdin_bytes".into(), FnSig { params: vec![], ret_ty: Ty::Buf, uses: cap(Capability::Stdin) });
    m.insert("stdin_read_byte".into(), FnSig { params: vec![], ret_ty: Ty::I64, uses: cap(Capability::Stdin) });
    m.insert("stdout_write".into(), FnSig { params: vec![Ty::Bytes], ret_ty: Ty::Unit, uses: cap(Capability::Stdout) });
    m.insert("stdout_write_byte".into(), FnSig { params: vec![Ty::U8], ret_ty: Ty::Unit, uses: cap(Capability::Stdout) });
    m.insert("print_u64".into(), FnSig { params: vec![Ty::U64], ret_ty: Ty::Unit, uses: cap(Capability::Stdout) });
    m.insert("clock_now".into(), FnSig { params: vec![], ret_ty: Ty::U64, uses: cap(Capability::Clock) });
    m.insert("audit_event".into(), FnSig { params: vec![Ty::U64, Ty::U64], ret_ty: Ty::Unit, uses: cap(Capability::Audit) });
    m
}

struct CheckerCtx<'a> {
    records: &'a HashMap<String, CheckedRecord>,
    sigs: &'a HashMap<String, FnSig>,
    consts: &'a HashMap<String, Ty>,
    allowed_caps: BTreeSet<Capability>,
    ret_ty: Ty,
    in_spec: bool,
    allow_result: bool,
    env: HashMap<String, VarInfo>,
    errors: Vec<TypeError>,
}

impl<'a> CheckerCtx<'a> {
    fn new(
        records: &'a HashMap<String, CheckedRecord>,
        sigs: &'a HashMap<String, FnSig>,
        consts: &'a HashMap<String, Ty>,
        allowed_caps: BTreeSet<Capability>,
        ret_ty: Ty,
        in_spec: bool,
    ) -> Self {
        Self {
            records,
            sigs,
            consts,
            allowed_caps,
            ret_ty,
            in_spec,
            allow_result: false,
            env: HashMap::new(),
            errors: Vec::new(),
        }
    }

    fn always_returns(&self, blk: &Block) -> bool {
        blk.stmts.iter().any(|s| match s {
            Stmt::Return { .. } => true,
            Stmt::If { then_blk, else_blk: Some(eb), .. } => {
                self.always_returns(then_blk) && self.always_returns(eb)
            }
            _ => false,
        })
    }

    fn check_unconsumed_linear(&mut self, span: Span) {
        for (name, info) in &self.env {
            if info.ty.is_strictly_linear(self.records) && info.state == MoveState::Owned {
                self.errors.push(TypeError {
                    message: format!("linear variable `{name}` of type `{:?}` was not consumed before scope exit", info.ty),
                    span,
                });
            }
        }
    }

    fn is_place_expr(expr: &Expr) -> bool {
        match &expr.kind {
            ExprKind::Ident(_) | ExprKind::Old(_) => true,
            ExprKind::Field { base, .. } | ExprKind::Borrow { expr: base } => Self::is_place_expr(base),
            _ => false,
        }
    }

    fn check_block(&mut self, blk: &Block, expected_tail: Option<&Ty>) -> Result<Ty, ()> {
        let saved_keys: BTreeSet<String> = self.env.keys().cloned().collect();
        for stmt in &blk.stmts {
            self.check_stmt(stmt);
        }
        let res = if let Some(tail) = &blk.tail {
            self.check_expr(tail, expected_tail, false)
        } else {
            Ok(Ty::Unit)
        };
        // Any block-local strictly linear variables must be consumed
        let local_names: Vec<String> = self
            .env
            .keys()
            .filter(|k| !saved_keys.contains(*k))
            .cloned()
            .collect();
        for name in local_names {
            if let Some(info) = self.env.remove(&name) {
                if info.ty.is_strictly_linear(self.records) && info.state == MoveState::Owned {
                    self.errors.push(TypeError {
                        message: format!("linear local `{name}` was not consumed before end of block"),
                        span: blk.span,
                    });
                }
            }
        }
        res
    }

    fn check_stmt(&mut self, stmt: &Stmt) {
        match stmt {
            Stmt::Let { name, is_mut, ty, value, span } => {
                let expected = ty
                    .as_ref()
                    .and_then(|t| match Ty::from_ast(t, self.records, *span) {
                        Ok(ok) => Some(ok),
                        Err(e) => {
                            self.errors.push(e);
                            None
                        }
                    });
                if let Ok(vt) = self.check_expr(value, expected.as_ref(), false) {
                    if let Some(exp) = expected {
                        if vt != exp {
                            self.errors.push(TypeError {
                                message: format!("let `{name}` expected `{exp:?}`, got `{vt:?}`"),
                                span: value.span,
                            });
                        }
                    }
                    if let Some(prev) = self.env.get(name) {
                        if prev.ty.is_strictly_linear(self.records) && prev.state == MoveState::Owned {
                            self.errors.push(TypeError {
                                message: format!("shadowing linear variable `{name}` drops it unconsumed"),
                                span: *span,
                            });
                        }
                    }
                    self.env.insert(
                        name.clone(),
                        VarInfo {
                            ty: vt,
                            is_mut: *is_mut,
                            state: MoveState::Owned,
                            in_outer_scope_of_loop: false,
                        },
                    );
                }
            }
            Stmt::Unpack { record, fields, value, span } => {
                if let Ok(vt) = self.check_expr(value, Some(&Ty::Record(record.clone())), false) {
                    if vt != Ty::Record(record.clone()) {
                        self.errors.push(TypeError {
                            message: format!("unpack expected record `{record}`, got `{vt:?}`"),
                            span: *span,
                        });
                    }
                }
                if let Some(rec) = self.records.get(record) {
                    for fnm in fields {
                        if let Some((_, fty)) = rec.fields.iter().find(|(n, _)| n == fnm) {
                            self.env.insert(
                                fnm.clone(),
                                VarInfo {
                                    ty: fty.clone(),
                                    is_mut: false,
                                    state: MoveState::Owned,
                                    in_outer_scope_of_loop: false,
                                },
                            );
                        } else {
                            self.errors.push(TypeError {
                                message: format!("record `{record}` has no field `{fnm}`"),
                                span: *span,
                            });
                        }
                    }
                } else {
                    self.errors.push(TypeError {
                        message: format!("unknown record `{record}` in destructuring"),
                        span: *span,
                    });
                }
            }
            Stmt::Assign { target, op, value, span } => match target {
                AssignTarget::Var(name) => {
                    let Some(info) = self.env.get(name).cloned() else {
                        self.errors.push(TypeError {
                            message: format!("undefined variable `{name}`"),
                            span: *span,
                        });
                        return;
                    };
                    if !info.is_mut {
                        self.errors.push(TypeError {
                            message: format!("cannot assign to immutable variable `{name}`"),
                            span: *span,
                        });
                    }
                    if *op != AssignOp::Set && !info.ty.is_int() {
                        self.errors.push(TypeError {
                            message: format!("compound assignment requires integer variable, got `{:?}`", info.ty),
                            span: *span,
                        });
                    }
                    if let Ok(vt) = self.check_expr(value, Some(&info.ty), false) {
                        if vt != info.ty {
                            self.errors.push(TypeError {
                                message: format!("assignment to `{name}` expected `{:?}`, got `{vt:?}`", info.ty),
                                span: value.span,
                            });
                        }
                    }
                    if info.ty.is_strictly_linear(self.records) && info.state == MoveState::Owned {
                        self.errors.push(TypeError {
                            message: format!("overwriting unconsumed linear variable `{name}`"),
                            span: *span,
                        });
                    }
                    if let Some(slot) = self.env.get_mut(name) {
                        slot.state = MoveState::Owned;
                    }
                }
                AssignTarget::Field(var, field) => {
                    let Some(info) = self.env.get(var).cloned() else {
                        self.errors.push(TypeError {
                            message: format!("undefined variable `{var}`"),
                            span: *span,
                        });
                        return;
                    };
                    if !info.is_mut {
                        self.errors.push(TypeError {
                            message: format!("cannot mutate field on immutable variable `{var}`"),
                            span: *span,
                        });
                    }
                    if info.state != MoveState::Owned {
                        self.errors.push(TypeError {
                            message: format!("use of moved variable `{var}`"),
                            span: *span,
                        });
                    }
                    if let Ty::Record(rname) = &info.ty {
                        if let Some(fty) = self.records.get(rname).and_then(|r| {
                            r.fields.iter().find(|(n, _)| n == field).map(|(_, t)| t.clone())
                        }) {
                            if let Ok(vt) = self.check_expr(value, Some(&fty), false) {
                                if vt != fty {
                                    self.errors.push(TypeError {
                                        message: format!("field `{var}.{field}` expected `{fty:?}`, got `{vt:?}`"),
                                        span: value.span,
                                    });
                                }
                            }
                        } else {
                            self.errors.push(TypeError {
                                message: format!("no field `{field}` on record `{rname}`"),
                                span: *span,
                            });
                        }
                    } else {
                        self.errors.push(TypeError {
                            message: format!("field assignment requires record type, got `{:?}`", info.ty),
                            span: *span,
                        });
                    }
                }
                AssignTarget::Index(var, idx_expr) => {
                    let Some(info) = self.env.get(var).cloned() else {
                        self.errors.push(TypeError {
                            message: format!("undefined variable `{var}`"),
                            span: *span,
                        });
                        return;
                    };
                    if !info.is_mut {
                        self.errors.push(TypeError {
                            message: format!("cannot index-assign to immutable `{var}`"),
                            span: *span,
                        });
                    }
                    if info.state != MoveState::Owned {
                        self.errors.push(TypeError {
                            message: format!("use of moved variable `{var}`"),
                            span: *span,
                        });
                    }
                    if let Ok(it) = self.check_expr(idx_expr, Some(&Ty::U64), false) {
                        if !it.is_int() {
                            self.errors.push(TypeError {
                                message: format!("index must be integer, got `{it:?}`"),
                                span: idx_expr.span,
                            });
                        }
                    }
                    let elem_ty = match &info.ty {
                        Ty::Buf => Some(Ty::U8),
                        Ty::Array { elem, .. } => Some((**elem).clone()),
                        _ => {
                            self.errors.push(TypeError {
                                message: format!("type `{:?}` is not index-assignable", info.ty),
                                span: *span,
                            });
                            None
                        }
                    };
                    if let Some(et) = elem_ty {
                        if let Ok(vt) = self.check_expr(value, Some(&et), false) {
                            if vt != et {
                                self.errors.push(TypeError {
                                    message: format!("index assignment expected `{et:?}`, got `{vt:?}`"),
                                    span: value.span,
                                });
                            }
                        }
                    }
                }
            },
            Stmt::If { cond, then_blk, else_blk, .. } => {
                if let Ok(ct) = self.check_expr(cond, Some(&Ty::Bool), false) {
                    if ct != Ty::Bool {
                        self.errors.push(TypeError {
                            message: format!("`if` condition must be `bool`, got `{ct:?}`"),
                            span: cond.span,
                        });
                    }
                }
                let pre_env = self.env.clone();
                let _ = self.check_block(then_blk, None);
                let then_env = self.env.clone();
                let then_ret = self.always_returns(then_blk);

                self.env = pre_env.clone();
                let else_ret = if let Some(eb) = else_blk {
                    let _ = self.check_block(eb, None);
                    self.always_returns(eb)
                } else {
                    false
                };
                let else_env = self.env.clone();

                // Merge branch move states
                let mut merged = pre_env;
                for (name, slot) in &mut merged {
                    let t_state = then_env.get(name).map(|v| v.state).unwrap_or(slot.state);
                    let e_state = else_env.get(name).map(|v| v.state).unwrap_or(slot.state);
                    slot.state = match (then_ret, else_ret) {
                        (true, true) => MoveState::Moved,
                        (true, false) => e_state,
                        (false, true) => t_state,
                        (false, false) => {
                            if t_state == e_state {
                                t_state
                            } else {
                                if slot.ty.is_strictly_linear(self.records) {
                                    self.errors.push(TypeError {
                                        message: format!(
                                            "linear variable `{name}` consumed on one branch of `if` but not the other"
                                        ),
                                        span: stmt.span(),
                                    });
                                }
                                MoveState::PartialMoved
                            }
                        }
                    };
                }
                self.env = merged;
            }
            Stmt::While { cond, invariants, decreases, body, span } => {
                if let Ok(ct) = self.check_expr(cond, Some(&Ty::Bool), false) {
                    if ct != Ty::Bool {
                        self.errors.push(TypeError {
                            message: format!("`while` condition must be `bool`, got `{ct:?}`"),
                            span: cond.span,
                        });
                    }
                }
                self.in_spec = true;
                for inv in invariants {
                    if let Ok(t) = self.check_expr(inv, Some(&Ty::Bool), true) {
                        if t != Ty::Bool {
                            self.errors.push(TypeError {
                                message: format!("loop `invariant` must be `bool`, got `{t:?}`"),
                                span: inv.span,
                            });
                        }
                    }
                }
                if let Some(dec) = decreases {
                    if let Ok(t) = self.check_expr(dec, Some(&Ty::U64), true) {
                        if !t.is_int() {
                            self.errors.push(TypeError {
                                message: format!("`decreases` measure must be integer, got `{t:?}`"),
                                span: dec.span,
                            });
                        }
                    }
                }
                self.in_spec = false;

                // Mark outer non-Copy locals as non-movable across loop iterations
                let prev_flags: Vec<(String, bool)> = self
                    .env
                    .iter()
                    .map(|(k, v)| (k.clone(), v.in_outer_scope_of_loop))
                    .collect();
                for v in self.env.values_mut() {
                    v.in_outer_scope_of_loop = true;
                }
                let _ = self.check_block(body, None);
                for (k, was) in prev_flags {
                    if let Some(slot) = self.env.get_mut(&k) {
                        slot.in_outer_scope_of_loop = was;
                    }
                }
                let _ = span;
            }
            Stmt::Return { value, span } => {
                let exp = self.ret_ty.clone();
                if let Some(val) = value {
                    if let Ok(vt) = self.check_expr(val, Some(&exp), false) {
                        if vt != exp {
                            self.errors.push(TypeError {
                                message: format!("`return` expected `{exp:?}`, got `{vt:?}`"),
                                span: val.span,
                            });
                        }
                    }
                } else if exp != Ty::Unit {
                    self.errors.push(TypeError {
                        message: format!("expected return value of type `{exp:?}`"),
                        span: *span,
                    });
                }
                self.check_unconsumed_linear(*span);
            }
            Stmt::Assert { cond, .. } => {
                if let Ok(ct) = self.check_expr(cond, Some(&Ty::Bool), false) {
                    if ct != Ty::Bool {
                        self.errors.push(TypeError {
                            message: format!("`assert!` requires `bool`, got `{ct:?}`"),
                            span: cond.span,
                        });
                    }
                }
            }
            Stmt::Expr { expr, .. } => {
                let _ = self.check_expr(expr, None, false);
            }
        }
    }

    fn check_expr(&mut self, expr: &Expr, expected: Option<&Ty>, read_only: bool) -> Result<Ty, ()> {
        let ro = read_only || self.in_spec;
        match &expr.kind {
            ExprKind::Int(v) => {
                if let Some(exp) = expected {
                    if exp.is_int() {
                        if let Some((lo, hi)) = exp.int_bounds() {
                            if *v < lo || *v > hi {
                                self.errors.push(TypeError {
                                    message: format!("integer literal `{v}` out of range for `{exp:?}`"),
                                    span: expr.span,
                                });
                            }
                        }
                        return Ok(exp.clone());
                    }
                }
                if *v >= 0 && *v <= u64::MAX as i128 {
                    Ok(Ty::U64)
                } else if *v >= i64::MIN as i128 && *v <= i64::MAX as i128 {
                    Ok(Ty::I64)
                } else {
                    self.errors.push(TypeError {
                        message: format!("integer literal `{v}` does not fit 64-bit integer"),
                        span: expr.span,
                    });
                    Err(())
                }
            }
            ExprKind::Bool(_) => Ok(Ty::Bool),
            ExprKind::ByteStr(_) => Ok(Ty::Bytes),
            ExprKind::ArrayLit(elems) => {
                if elems.is_empty() {
                    if let Some(Ty::Array { elem, len: 0 }) = expected {
                        return Ok(Ty::Array { elem: elem.clone(), len: 0 });
                    }
                    return Ok(Ty::Array { elem: Box::new(Ty::U8), len: 0 });
                }
                let inner_exp = match expected {
                    Some(Ty::Array { elem, .. }) => Some(elem.as_ref()),
                    _ => None,
                };
                let first_ty = self.check_expr(&elems[0], inner_exp, ro)?;
                for el in &elems[1..] {
                    let t = self.check_expr(el, Some(&first_ty), ro)?;
                    if t != first_ty {
                        self.errors.push(TypeError {
                            message: format!("array elements must share type `{first_ty:?}`, found `{t:?}`"),
                            span: el.span,
                        });
                    }
                }
                Ok(Ty::Array { elem: Box::new(first_ty), len: elems.len() })
            }
            ExprKind::ArrayRepeat { val, count } => {
                let inner_exp = match expected {
                    Some(Ty::Array { elem, .. }) => Some(elem.as_ref()),
                    _ => None,
                };
                let et = self.check_expr(val, inner_exp, ro)?;
                Ok(Ty::Array { elem: Box::new(et), len: *count })
            }
            ExprKind::Ident(name) => {
                if name == "result" && self.allow_result {
                    return Ok(self.ret_ty.clone());
                }
                if let Some(cty) = self.consts.get(name) {
                    return Ok(cty.clone());
                }
                let Some(info) = self.env.get(name).cloned() else {
                    self.errors.push(TypeError {
                        message: format!("undefined identifier `{name}`"),
                        span: expr.span,
                    });
                    return Err(());
                };
                if info.state != MoveState::Owned {
                    let detail = if info.state == MoveState::PartialMoved {
                        "partially moved across branch"
                    } else {
                        "already moved"
                    };
                    self.errors.push(TypeError {
                        message: format!("use of {detail} variable `{name}`"),
                        span: expr.span,
                    });
                    return Ok(info.ty);
                }
                if !ro && !info.ty.is_copy(self.records) {
                    if info.in_outer_scope_of_loop {
                        self.errors.push(TypeError {
                            message: format!("cannot move non-Copy variable `{name}` inside a `while` loop"),
                            span: expr.span,
                        });
                    } else if let Some(slot) = self.env.get_mut(name) {
                        slot.state = MoveState::Moved;
                    }
                }
                Ok(info.ty)
            }
            ExprKind::Borrow { expr: inner } => {
                if let ExprKind::Ident(name) = &inner.kind {
                    let Some(info) = self.env.get(name).cloned() else {
                        self.errors.push(TypeError {
                            message: format!("undefined variable `{name}`"),
                            span: inner.span,
                        });
                        return Err(());
                    };
                    if info.state != MoveState::Owned {
                        self.errors.push(TypeError {
                            message: format!("cannot borrow moved variable `{name}`"),
                            span: expr.span,
                        });
                    }
                    match info.ty {
                        Ty::Buf | Ty::Bytes => Ok(Ty::Bytes),
                        Ty::Array { elem, .. } if *elem == Ty::U8 => Ok(Ty::Bytes),
                        other => {
                            self.errors.push(TypeError {
                                message: format!("`&` borrow produces `bytes`, unsupported for `{other:?}`"),
                                span: expr.span,
                            });
                            Err(())
                        }
                    }
                } else {
                    self.errors.push(TypeError {
                        message: "`&` borrow must refer to a variable".into(),
                        span: expr.span,
                    });
                    Err(())
                }
            }
            ExprKind::Old(inner) => {
                if !self.in_spec {
                    self.errors.push(TypeError {
                        message: "`old(...)` is only allowed inside `ensures`".into(),
                        span: expr.span,
                    });
                }
                self.check_expr(inner, expected, true)
            }
            ExprKind::Unary { op, expr: inner } => {
                let it = self.check_expr(inner, expected, ro)?;
                match op {
                    UnOp::Not => {
                        if it != Ty::Bool && !it.is_int() {
                            self.errors.push(TypeError {
                                message: format!("`!` requires `bool` or integer, got `{it:?}`"),
                                span: expr.span,
                            });
                        }
                        Ok(it)
                    }
                    UnOp::Neg => {
                        if it != Ty::I64 {
                            self.errors.push(TypeError {
                                message: format!("unary `-` requires signed `i64`, got `{it:?}`"),
                                span: expr.span,
                            });
                        }
                        Ok(it)
                    }
                }
            }
            ExprKind::Binary { op, left, right } => {
                let is_cmp = matches!(op, BinOp::Eq | BinOp::Ne | BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge);
                let is_bool_op = matches!(op, BinOp::And | BinOp::Or | BinOp::Implies);
                let lhs_hint = if is_bool_op {
                    Some(&Ty::Bool)
                } else if !is_cmp {
                    expected
                } else {
                    None
                };
                let lt = self.check_expr(left, lhs_hint, ro)?;
                let rt = self.check_expr(right, Some(&lt), ro)?;
                if is_bool_op {
                    if lt != Ty::Bool || rt != Ty::Bool {
                        self.errors.push(TypeError {
                            message: format!("logical operator `{op:?}` requires `bool`, got `{lt:?}` and `{rt:?}`"),
                            span: expr.span,
                        });
                    }
                    Ok(Ty::Bool)
                } else if is_cmp {
                    if lt != rt {
                        self.errors.push(TypeError {
                            message: format!("comparison requires matching types, got `{lt:?}` and `{rt:?}`"),
                            span: expr.span,
                        });
                    }
                    Ok(Ty::Bool)
                } else {
                    if !lt.is_int() || lt != rt {
                        self.errors.push(TypeError {
                            message: format!("arithmetic `{op:?}` requires matching integer types, got `{lt:?}` and `{rt:?}`"),
                            span: expr.span,
                        });
                    }
                    Ok(lt)
                }
            }
            ExprKind::Cast { expr: inner, ty } => {
                let target = Ty::from_ast(ty, self.records, expr.span).map_err(|e| {
                    self.errors.push(e);
                })?;
                let src = self.check_expr(inner, None, ro)?;
                if !(src.is_int() && target.is_int()) {
                    self.errors.push(TypeError {
                        message: format!("cast requires integer types, got `{src:?} as {target:?}`"),
                        span: expr.span,
                    });
                }
                Ok(target)
            }
            ExprKind::Index { base, index } => {
                let base_ro = self.in_spec || Self::is_place_expr(base);
                let bt = self.check_expr(base, None, base_ro)?;
                let it = self.check_expr(index, Some(&Ty::U64), ro)?;
                if !it.is_int() {
                    self.errors.push(TypeError {
                        message: format!("index must be integer, got `{it:?}`"),
                        span: index.span,
                    });
                }
                match bt {
                    Ty::Bytes | Ty::Buf => Ok(Ty::U8),
                    Ty::Array { elem, .. } => Ok(*elem),
                    other => {
                        self.errors.push(TypeError {
                            message: format!("cannot index into `{other:?}`"),
                            span: expr.span,
                        });
                        Err(())
                    }
                }
            }
            ExprKind::Field { base, field } => {
                let base_is_place = Self::is_place_expr(base);
                let bt = self.check_expr(base, None, self.in_spec || base_is_place)?;
                if !self.in_spec && !base_is_place && bt.is_strictly_linear(self.records) {
                    self.errors.push(TypeError {
                        message: format!("linear temporary `{bt:?}` dropped by direct field access; bind and unpack it first"),
                        span: expr.span,
                    });
                }
                if let Ty::Record(rname) = bt {
                    if let Some((_, fty)) = self
                        .records
                        .get(&rname)
                        .and_then(|r| r.fields.iter().find(|(n, _)| n == field))
                    {
                        Ok(fty.clone())
                    } else {
                        self.errors.push(TypeError {
                            message: format!("record `{rname}` has no field `{field}`"),
                            span: expr.span,
                        });
                        Err(())
                    }
                } else {
                    self.errors.push(TypeError {
                        message: format!("field `{field}` access on non-record `{bt:?}`"),
                        span: expr.span,
                    });
                    Err(())
                }
            }
            ExprKind::RecordLit { name, fields } => {
                let Some(rec) = self.records.get(name) else {
                    self.errors.push(TypeError {
                        message: format!("unknown record `{name}`"),
                        span: expr.span,
                    });
                    return Err(());
                };
                if fields.len() != rec.fields.len() {
                    self.errors.push(TypeError {
                        message: format!("record `{name}` expects {} fields, got {}", rec.fields.len(), fields.len()),
                        span: expr.span,
                    });
                }
                let expected_map: HashMap<&str, &Ty> = rec.fields.iter().map(|(n, t)| (n.as_str(), t)).collect();
                for (fname, fval) in fields {
                    if let Some(fty) = expected_map.get(fname.as_str()) {
                        if let Ok(vt) = self.check_expr(fval, Some(fty), ro) {
                            if &vt != *fty {
                                self.errors.push(TypeError {
                                    message: format!("record field `{name}.{fname}` expected `{fty:?}`, got `{vt:?}`"),
                                    span: fval.span,
                                });
                            }
                        }
                    } else {
                        self.errors.push(TypeError {
                            message: format!("unknown field `{fname}` in `{name}`"),
                            span: fval.span,
                        });
                    }
                }
                Ok(Ty::Record(name.clone()))
            }
            ExprKind::Call { callee, args } => {
                if callee == "len" {
                    if args.len() != 1 {
                        self.errors.push(TypeError {
                            message: "`len` expects 1 argument".into(),
                            span: expr.span,
                        });
                        return Ok(Ty::U64);
                    }
                    let arg_ro = self.in_spec || Self::is_place_expr(&args[0]);
                    let at = self.check_expr(&args[0], None, arg_ro)?;
                    if !matches!(at, Ty::Bytes | Ty::Buf | Ty::Array { .. }) {
                        self.errors.push(TypeError {
                            message: format!("`len` expects `bytes`, `buf`, or array, got `{at:?}`"),
                            span: args[0].span,
                        });
                    }
                    return Ok(Ty::U64);
                }
                let Some(sig) = self.sigs.get(callee).cloned() else {
                    self.errors.push(TypeError {
                        message: format!("undefined function `{callee}`"),
                        span: expr.span,
                    });
                    return Err(());
                };
                if !self.in_spec {
                    let missing: Vec<&str> = sig
                        .uses
                        .difference(&self.allowed_caps)
                        .map(|c| c.as_str())
                        .collect();
                    if !missing.is_empty() {
                        self.errors.push(TypeError {
                            message: format!(
                                "capability violation calling `{callee}`: requires `[{}]` not in caller `uses`",
                                missing.join(", ")
                            ),
                            span: expr.span,
                        });
                    }
                }
                if args.len() != sig.params.len() {
                    self.errors.push(TypeError {
                        message: format!("`{callee}` expects {} arguments, got {}", sig.params.len(), args.len()),
                        span: expr.span,
                    });
                    return Ok(sig.ret_ty);
                }
                for (arg, param_ty) in args.iter().zip(sig.params.iter()) {
                    if let Ok(at) = self.check_expr(arg, Some(param_ty), ro) {
                        if &at != param_ty {
                            self.errors.push(TypeError {
                                message: format!("argument to `{callee}` expected `{param_ty:?}`, got `{at:?}`"),
                                span: arg.span,
                            });
                        }
                    }
                }
                Ok(sig.ret_ty)
            }
            ExprKind::MethodCall { receiver, method, args } => {
                // `buf.push(byte)`, `x.len()`, `buf.as_bytes()`, `rec.consume_method(...)`?
                match method.as_str() {
                    "len" => {
                        if !args.is_empty() {
                            self.errors.push(TypeError {
                                message: "`.len()` takes no arguments".into(),
                                span: expr.span,
                            });
                        }
                        let recv_ro = self.in_spec || Self::is_place_expr(receiver);
                        let rt = self.check_expr(receiver, None, recv_ro)?;
                        if !matches!(rt, Ty::Bytes | Ty::Buf | Ty::Array { .. }) {
                            self.errors.push(TypeError {
                                message: format!("`.len()` not supported on `{rt:?}`"),
                                span: receiver.span,
                            });
                        }
                        Ok(Ty::U64)
                    }
                    "as_bytes" => {
                        if !args.is_empty() {
                            self.errors.push(TypeError {
                                message: "`.as_bytes()` takes no arguments".into(),
                                span: expr.span,
                            });
                        }
                        let recv_ro = self.in_spec || Self::is_place_expr(receiver);
                        let rt = self.check_expr(receiver, None, recv_ro)?;
                        match rt {
                            Ty::Buf | Ty::Bytes => Ok(Ty::Bytes),
                            Ty::Array { elem, .. } if *elem == Ty::U8 => Ok(Ty::Bytes),
                            _ => {
                                self.errors.push(TypeError {
                                    message: format!("`.as_bytes()` unsupported on `{rt:?}`"),
                                    span: receiver.span,
                                });
                                Err(())
                            }
                        }
                    }
                    "push" => {
                        if self.in_spec {
                            self.errors.push(TypeError {
                                message: "`.push()` cannot be called inside spec clauses".into(),
                                span: expr.span,
                            });
                        }
                        if let ExprKind::Ident(var) = &receiver.kind {
                            let Some(info) = self.env.get(var).cloned() else {
                                self.errors.push(TypeError {
                                    message: format!("undefined buffer `{var}`"),
                                    span: receiver.span,
                                });
                                return Err(());
                            };
                            if info.ty != Ty::Buf {
                                self.errors.push(TypeError {
                                    message: format!("`.push()` requires `buf`, got `{:?}`", info.ty),
                                    span: receiver.span,
                                });
                            }
                            if !info.is_mut {
                                self.errors.push(TypeError {
                                    message: format!("cannot `.push()` to immutable buffer `{var}`"),
                                    span: expr.span,
                                });
                            }
                            if info.state != MoveState::Owned {
                                self.errors.push(TypeError {
                                    message: format!("use of moved buffer `{var}`"),
                                    span: expr.span,
                                });
                            }
                        } else {
                            self.errors.push(TypeError {
                                message: "`.push()` receiver must be a mutable `buf` variable".into(),
                                span: receiver.span,
                            });
                        }
                        if args.len() != 1 {
                            self.errors.push(TypeError {
                                message: "`.push()` expects 1 `u8` argument".into(),
                                span: expr.span,
                            });
                        } else if let Ok(at) = self.check_expr(&args[0], Some(&Ty::U8), ro) {
                            if at != Ty::U8 {
                                self.errors.push(TypeError {
                                    message: format!("`.push()` expects `u8`, got `{at:?}`"),
                                    span: args[0].span,
                                });
                            }
                        }
                        Ok(Ty::Unit)
                    }
                    _ => {
                        self.errors.push(TypeError {
                            message: format!("unknown method `.{method}()`"),
                            span: expr.span,
                        });
                        Err(())
                    }
                }
            }
        }
    }
}
