use crate::domain::{AbstractState, AffineForm, Interval, LinearConstraint};
use ms_mir::{MirExpr, MirExprKind};
use ms_syntax::ast::{BinOp, UnOp};
use ms_types::Ty;
use std::collections::HashMap;

#[derive(Clone, Debug)]
pub struct LinearTerm {
    pub var: Option<String>,
    pub offset: i128,
}

pub fn as_key(expr: &MirExpr) -> Option<String> {
    match &expr.kind {
        MirExprKind::Var(n) => Some(n.clone()),
        MirExprKind::ResultVar => Some("result".into()),
        MirExprKind::Old(inner) => as_key(inner).map(|k| format!("old#{k}")),
        MirExprKind::Field { base, field } => as_key(base).map(|b| format!("{b}.{field}")),
        MirExprKind::Len(inner) => as_key(inner).map(|k| format!("len#{k}")),
        MirExprKind::Borrow(n) => Some(n.clone()),
        MirExprKind::AsBytes(inner) => as_key(inner),
        MirExprKind::Cast { expr: inner, .. } => as_key(inner),
        _ => None,
    }
}

pub fn as_linear(expr: &MirExpr, const_vals: &HashMap<String, i128>) -> Option<LinearTerm> {
    match &expr.kind {
        MirExprKind::Int(v) => Some(LinearTerm { var: None, offset: *v }),
        MirExprKind::Var(name) => {
            if let Some(&cv) = const_vals.get(name) {
                return Some(LinearTerm { var: None, offset: cv });
            }
            Some(LinearTerm { var: Some(name.clone()), offset: 0 })
        }
        MirExprKind::Binary { op, left, right } => {
            let ll = as_linear(left, const_vals)?;
            let lr = as_linear(right, const_vals)?;
            match op {
                BinOp::Add => match (ll.var, lr.var) {
                    (Some(v), None) | (None, Some(v)) => Some(LinearTerm {
                        var: Some(v),
                        offset: ll.offset.checked_add(lr.offset)?,
                    }),
                    (None, None) => Some(LinearTerm {
                        var: None,
                        offset: ll.offset.checked_add(lr.offset)?,
                    }),
                    _ => None,
                },
                BinOp::Sub => match (ll.var, lr.var) {
                    (Some(v), None) => Some(LinearTerm {
                        var: Some(v),
                        offset: ll.offset.checked_sub(lr.offset)?,
                    }),
                    (None, None) => Some(LinearTerm {
                        var: None,
                        offset: ll.offset.checked_sub(lr.offset)?,
                    }),
                    _ => None,
                },
                _ => None,
            }
        }
        _ => as_key(expr).map(|k| LinearTerm { var: Some(k), offset: 0 }),
    }
}

/// Evaluates an expression as a symbolic affine form in terms of current `state.sym`.
pub fn eval_affine(
    state: &AbstractState,
    expr: &MirExpr,
    const_vals: &HashMap<String, i128>,
) -> AffineForm {
    if let Some(k) = as_key(expr) {
        if let Some(&cv) = const_vals.get(&k) {
            return AffineForm::constant(Interval::exact(cv));
        }
        return state.get_sym(&k);
    }
    match &expr.kind {
        MirExprKind::Int(v) => AffineForm::constant(Interval::exact(*v)),
        MirExprKind::Bool(b) => AffineForm::constant(Interval::exact(if *b { 1 } else { 0 })),
        MirExprKind::Cast { expr: inner, .. } => eval_affine(state, inner, const_vals),
        MirExprKind::Binary { op, left, right } => match op {
            BinOp::Add => {
                let la = eval_affine(state, left, const_vals);
                let ra = eval_affine(state, right, const_vals);
                la.add(&ra).unwrap_or_else(|| {
                    AffineForm::constant(
                        eval_interval(state, expr, const_vals).unwrap_or(Interval::for_ty(&expr.ty)),
                    )
                })
            }
            BinOp::Sub => {
                let la = eval_affine(state, left, const_vals);
                let ra = eval_affine(state, right, const_vals);
                la.sub(&ra).unwrap_or_else(|| {
                    AffineForm::constant(
                        eval_interval(state, expr, const_vals).unwrap_or(Interval::for_ty(&expr.ty)),
                    )
                })
            }
            BinOp::Mul => {
                let liv = eval_interval(state, left, const_vals);
                let riv = eval_interval(state, right, const_vals);
                if let Some(l) = liv.filter(|i| i.lo == i.hi) {
                    if let Some(scaled) = eval_affine(state, right, const_vals).scale(l.lo) {
                        return scaled;
                    }
                }
                if let Some(r) = riv.filter(|i| i.lo == i.hi) {
                    if let Some(scaled) = eval_affine(state, left, const_vals).scale(r.lo) {
                        return scaled;
                    }
                }
                AffineForm::constant(
                    eval_interval(state, expr, const_vals).unwrap_or(Interval::for_ty(&expr.ty)),
                )
            }
            _ => AffineForm::constant(
                eval_interval(state, expr, const_vals).unwrap_or(Interval::for_ty(&expr.ty)),
            ),
        },
        _ => AffineForm::constant(
            eval_interval(state, expr, const_vals).unwrap_or(Interval::for_ty(&expr.ty)),
        ),
    }
}

/// Checks if a symbolic affine form `form <= 0` can be proved using `state.linear_constraints`
/// plus variable bounds.
pub fn affine_ub(state: &AbstractState, form: &AffineForm) -> Option<i128> {
    affine_ub_depth(state, form, 2)
}

fn affine_ub_depth(state: &AbstractState, form: &AffineForm, depth: u8) -> Option<i128> {
    if form.terms.is_empty() {
        return Some(form.slack.hi);
    }
    let mut best: Option<i128> = None;
    let mut consider = |v: i128| {
        best = Some(match best {
            Some(cur) => cur.min(v),
            None => v,
        });
    };

    // 1. Direct match or multi-variable pivot elimination against `linear_constraints`
    for lc in &state.linear_constraints {
        if lc.upper_form.terms == form.terms {
            if let Some(ub) = form.slack.hi.checked_sub(lc.upper_form.slack.lo) {
                consider(ub);
            }
        }
        if depth > 0 {
            for (pivot_var, &f_coeff) in &form.terms {
                if let Some(&lc_coeff) = lc.upper_form.terms.get(pivot_var) {
                    if (f_coeff > 0 && lc_coeff > 0) || (f_coeff < 0 && lc_coeff < 0) {
                        let g = gcd(f_coeff.abs(), lc_coeff.abs());
                        let scale_f = lc_coeff.abs() / g;
                        let scale_lc = f_coeff.abs() / g;
                        if let (Some(sf), Some(slc)) = (form.scale(scale_f), lc.upper_form.scale(scale_lc)) {
                            if let Some(res) = sf.sub(&slc) {
                                if res.terms.len() <= form.terms.len() && res.terms != form.terms {
                                    if let Some(sub_ub) = affine_ub_depth(state, &res, depth - 1) {
                                        if scale_f > 0 {
                                            consider(sub_ub / scale_f);
                                        }
                                    }
                                }
                            }
                        }
                    }
                }
            }
        }
    }
    // 2. Two-variable DBM check (`1*a - 1*b <= c`)
    if form.terms.len() == 2 {
        let items: Vec<(&String, &i128)> = form.terms.iter().collect();
        if *items[0].1 == 1 && *items[1].1 == -1 {
            if let Some(c) = state.diff_ub(items[0].0, items[1].0) {
                if let Some(ub) = form.slack.hi.checked_add(c) {
                    consider(ub);
                }
            }
        } else if *items[0].1 == -1 && *items[1].1 == 1 {
            if let Some(c) = state.diff_ub(items[1].0, items[0].0) {
                if let Some(ub) = form.slack.hi.checked_add(c) {
                    consider(ub);
                }
            }
        }
    }
    // 3. Unary interval plug-in
    let mut sum_hi = form.slack.hi;
    let mut unary_ok = true;
    for (var, &coeff) in &form.terms {
        if let Some(iv) = state.get_interval(var) {
            if let Some(prod) = iv.mul(Interval::exact(coeff)) {
                if let Some(nh) = sum_hi.checked_add(prod.hi) {
                    sum_hi = nh;
                    continue;
                }
            }
        }
        unary_ok = false;
        break;
    }
    if unary_ok {
        consider(sum_hi);
    }
    best
}

fn gcd(mut a: i128, mut b: i128) -> i128 {
    while b != 0 {
        let t = a % b;
        a = b;
        b = t;
    }
    a.max(1)
}

pub fn eval_interval(
    state: &AbstractState,
    expr: &MirExpr,
    const_vals: &HashMap<String, i128>,
) -> Option<Interval> {
    if let Some(k) = as_key(expr) {
        if let Some(cv) = const_vals.get(&k) {
            return Some(Interval::exact(*cv));
        }
        if let Some(iv) = state.get_interval(&k) {
            return Some(iv);
        }
    }
    match &expr.kind {
        MirExprKind::Int(v) => Some(Interval::exact(*v)),
        MirExprKind::Bool(b) => Some(Interval::exact(if *b { 1 } else { 0 })),
        MirExprKind::ByteStr(_) => Some(Interval::for_ty(&Ty::Bytes)),
        MirExprKind::Var(n) => const_vals
            .get(n)
            .copied()
            .map(Interval::exact)
            .or_else(|| state.get_interval(n))
            .or_else(|| Some(Interval::for_ty(&expr.ty))),
        MirExprKind::Len(inner) => {
            if let Some(k) = as_key(inner) {
                if let Some(iv) = state.get_interval(&format!("len#{k}")) {
                    return Some(iv);
                }
            }
            match &inner.kind {
                MirExprKind::ByteStr(bs) => Some(Interval::exact(bs.len() as i128)),
                MirExprKind::ArrayLit(els) => Some(Interval::exact(els.len() as i128)),
                MirExprKind::ArrayRepeat(_, cnt) => Some(Interval::exact(*cnt as i128)),
                MirExprKind::Call { callee, .. } if callee == "buf_new" => Some(Interval::exact(0)),
                _ => match &inner.ty {
                    Ty::Array { len, .. } => Some(Interval::exact(*len as i128)),
                    _ => Interval::new(0, u64::MAX as i128),
                },
            }
        }
        MirExprKind::Cast { expr: inner, ty } => {
            eval_interval(state, inner, const_vals).or_else(|| Some(Interval::for_ty(ty)))
        }
        MirExprKind::Unary { op, expr: inner } => {
            let iv = eval_interval(state, inner, const_vals)?;
            match op {
                UnOp::Neg => Interval::new(-iv.hi, -iv.lo),
                UnOp::Not => {
                    if expr.ty == Ty::Bool {
                        Some(Interval {
                            lo: if iv.hi == 0 { 1 } else { 0 },
                            hi: if iv.lo == 0 { 1 } else { 0 },
                        })
                    } else {
                        Some(Interval::for_ty(&expr.ty))
                    }
                }
            }
        }
        MirExprKind::Binary { op, left, right } => {
            let l = eval_interval(state, left, const_vals)?;
            let r = eval_interval(state, right, const_vals)?;
            match op {
                BinOp::Add => {
                    let mut iv = l.add(r)?;
                    if let Some(sum_aff) = eval_affine(state, left, const_vals).add(&eval_affine(state, right, const_vals)) {
                        if let Some(ub) = affine_ub(state, &sum_aff) {
                            iv = iv.intersect(Interval { lo: iv.lo, hi: ub })?;
                        }
                        if let Some(neg_aff) = sum_aff.scale(-1) {
                            if let Some(neg_ub) = affine_ub(state, &neg_aff) {
                                iv = iv.intersect(Interval { lo: -neg_ub, hi: iv.hi })?;
                            }
                        }
                    }
                    Some(iv)
                }
                BinOp::Sub => {
                    let mut iv = l.sub(r)?;
                    if let (Some(kl), Some(kr)) = (as_linear(left, const_vals), as_linear(right, const_vals)) {
                        if let (Some(va), Some(vb)) = (kl.var, kr.var) {
                            let delta = kl.offset.saturating_sub(kr.offset);
                            if let Some(ab_ub) = state.diff_ub(&va, &vb) {
                                iv = iv.intersect(Interval { lo: iv.lo, hi: ab_ub.saturating_add(delta) })?;
                            }
                            if let Some(ba_ub) = state.diff_ub(&vb, &va) {
                                iv = iv.intersect(Interval { lo: (-ba_ub).saturating_add(delta), hi: iv.hi })?;
                            }
                        }
                    }
                    // Also refine using affine form cancellation!
                    if let Some(diff_aff) = eval_affine(state, left, const_vals).sub(&eval_affine(state, right, const_vals)) {
                        if let Some(ub) = affine_ub(state, &diff_aff) {
                            iv = iv.intersect(Interval { lo: iv.lo, hi: ub })?;
                        }
                        if let Some(neg_aff) = diff_aff.scale(-1) {
                            if let Some(neg_ub) = affine_ub(state, &neg_aff) {
                                iv = iv.intersect(Interval { lo: -neg_ub, hi: iv.hi })?;
                            }
                        }
                    }
                    Some(iv)
                }
                BinOp::Mul => l.mul(r),
                BinOp::Div => l.div(r),
                BinOp::Rem => l.rem(r),
                BinOp::BitAnd => Some(l.bit_and(r)),
                BinOp::BitOr => Some(l.bit_or(r)),
                BinOp::BitXor => Some(Interval::for_ty(&expr.ty)),
                BinOp::Shl => l.shl(r, width_of(&expr.ty)),
                BinOp::Shr => l.shr(r, width_of(&expr.ty)),
                BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge | BinOp::Eq | BinOp::Ne
                | BinOp::And | BinOp::Or | BinOp::Implies => {
                    let cond_expr = MirExpr {
                        kind: MirExprKind::Binary {
                            op: *op,
                            left: left.clone(),
                            right: right.clone(),
                        },
                        ty: Ty::Bool,
                        span: expr.span,
                    };
                    let can_t = refine_cond(state, &cond_expr, true, const_vals).is_some();
                    let can_f = refine_cond(state, &cond_expr, false, const_vals).is_some();
                    match (can_t, can_f) {
                        (true, false) => Some(Interval::exact(1)),
                        (false, true) => Some(Interval::exact(0)),
                        (true, true) => Interval::new(0, 1),
                        (false, false) => None,
                    }
                }
            }
        }
        _ => Some(Interval::for_ty(&expr.ty)),
    }
}

pub fn width_of(ty: &Ty) -> u32 {
    match ty {
        Ty::U8 => 8,
        Ty::U16 => 16,
        Ty::U32 => 32,
        Ty::U64 | Ty::I64 => 64,
        _ => 64,
    }
}

pub fn prove_bool(
    state: &AbstractState,
    expr: &MirExpr,
    const_vals: &HashMap<String, i128>,
) -> bool {
    refine_cond(state, expr, false, const_vals).is_none()
}

pub fn refine_cond(
    state: &AbstractState,
    expr: &MirExpr,
    truth: bool,
    const_vals: &HashMap<String, i128>,
) -> Option<AbstractState> {
    match &expr.kind {
        MirExprKind::Bool(b) => {
            if *b == truth {
                Some(state.clone())
            } else {
                None
            }
        }
        MirExprKind::Unary { op: UnOp::Not, expr: inner } => {
            refine_cond(state, inner, !truth, const_vals)
        }
        MirExprKind::Binary { op: BinOp::And, left, right } => {
            if truth {
                let s1 = refine_cond(state, left, true, const_vals)?;
                refine_cond(&s1, right, true, const_vals)
            } else {
                let f1 = refine_cond(state, left, false, const_vals);
                let f2 = refine_cond(state, right, false, const_vals);
                match (f1, f2) {
                    (Some(a), Some(b)) => Some(a.join(&b)),
                    (Some(a), None) | (None, Some(a)) => Some(a),
                    (None, None) => None,
                }
            }
        }
        MirExprKind::Binary { op: BinOp::Or, left, right } => {
            if truth {
                let t1 = refine_cond(state, left, true, const_vals);
                let t2 = refine_cond(state, right, true, const_vals);
                match (t1, t2) {
                    (Some(a), Some(b)) => Some(a.join(&b)),
                    (Some(a), None) | (None, Some(a)) => Some(a),
                    (None, None) => None,
                }
            } else {
                let s1 = refine_cond(state, left, false, const_vals)?;
                refine_cond(&s1, right, false, const_vals)
            }
        }
        MirExprKind::Binary { op: BinOp::Implies, left, right } => {
            let not_a = MirExpr {
                kind: MirExprKind::Unary {
                    op: UnOp::Not,
                    expr: left.clone(),
                },
                ty: Ty::Bool,
                span: expr.span,
            };
            let equiv = MirExpr {
                kind: MirExprKind::Binary {
                    op: BinOp::Or,
                    left: Box::new(not_a),
                    right: right.clone(),
                },
                ty: Ty::Bool,
                span: expr.span,
            };
            refine_cond(state, &equiv, truth, const_vals)
        }
        MirExprKind::Binary { op, left, right }
            if matches!(op, BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge | BinOp::Eq | BinOp::Ne) =>
        {
            let eff_op = if truth {
                *op
            } else {
                match op {
                    BinOp::Lt => BinOp::Ge,
                    BinOp::Le => BinOp::Gt,
                    BinOp::Gt => BinOp::Le,
                    BinOp::Ge => BinOp::Lt,
                    BinOp::Eq => BinOp::Ne,
                    BinOp::Ne => BinOp::Eq,
                    other => *other,
                }
            };
            refine_cmp(state, eff_op, left, right, const_vals)
        }
        MirExprKind::Var(_) | MirExprKind::Field { .. } | MirExprKind::Old(_) => {
            if let Some(k) = as_key(expr) {
                let mut next = state.clone();
                let iv = if truth { Interval::exact(1) } else { Interval::exact(0) };
                if next.set_var_interval(k, iv) && next.propagate_closure() {
                    Some(next)
                } else {
                    None
                }
            } else {
                Some(state.clone())
            }
        }
        _ => Some(state.clone()),
    }
}

fn refine_cmp(
    state: &AbstractState,
    op: BinOp,
    left: &MirExpr,
    right: &MirExpr,
    const_vals: &HashMap<String, i128>,
) -> Option<AbstractState> {
    let mut next = state.clone();
    let liv = eval_interval(&next, left, const_vals)?;
    let riv = eval_interval(&next, right, const_vals)?;

    match op {
        BinOp::Lt if liv.lo >= riv.hi => return None,
        BinOp::Le if liv.lo > riv.hi => return None,
        BinOp::Gt if liv.hi <= riv.lo => return None,
        BinOp::Ge if liv.hi < riv.lo => return None,
        BinOp::Eq if liv.intersect(riv).is_none() => return None,
        BinOp::Ne if liv.lo == liv.hi && riv.lo == riv.hi && liv.lo == riv.lo => return None,
        _ => {}
    }

    // Check affine inequality contradictions + record affine constraint
    let la = eval_affine(&next, left, const_vals);
    let ra = eval_affine(&next, right, const_vals);
    if let Some(diff) = la.sub(&ra) {
        // Test whether `op` already contradicts `affine_ub`
        match op {
            BinOp::Le => {
                // Asking `diff <= 0`; check if `-diff <= -1` already holds (contradiction!)
                if let Some(neg) = diff.scale(-1) {
                    if affine_ub(&next, &neg).is_some_and(|u| u < 0) {
                        return None;
                    }
                }
                next.linear_constraints.push(LinearConstraint { upper_form: diff });
            }
            BinOp::Lt => {
                // Asking `diff + 1 <= 0`
                let tight = diff.add(&AffineForm::constant(Interval::exact(1)))?;
                if let Some(neg) = diff.scale(-1) {
                    if affine_ub(&next, &neg).is_some_and(|u| u <= 0) {
                        return None;
                    }
                }
                next.linear_constraints.push(LinearConstraint { upper_form: tight });
            }
            BinOp::Ge => {
                let neg = diff.scale(-1)?;
                if affine_ub(&next, &diff).is_some_and(|u| u < 0) {
                    return None;
                }
                next.linear_constraints.push(LinearConstraint { upper_form: neg });
            }
            BinOp::Gt => {
                let tight = diff.scale(-1)?.add(&AffineForm::constant(Interval::exact(1)))?;
                if affine_ub(&next, &diff).is_some_and(|u| u <= 0) {
                    return None;
                }
                next.linear_constraints.push(LinearConstraint { upper_form: tight });
            }
            BinOp::Eq => {
                let neg = diff.scale(-1)?;
                if affine_ub(&next, &diff).is_some_and(|u| u < 0)
                    || affine_ub(&next, &neg).is_some_and(|u| u < 0)
                {
                    return None;
                }
                next.linear_constraints.push(LinearConstraint { upper_form: diff });
                next.linear_constraints.push(LinearConstraint { upper_form: neg });
            }
            BinOp::Ne => {
                if let (Some(u1), Some(u2)) = (
                    affine_ub(&next, &diff),
                    diff.scale(-1).and_then(|n| affine_ub(&next, &n)),
                ) {
                    if u1 == 0 && u2 == 0 {
                        return None;
                    }
                }
            }
            _ => {}
        }
    }

    // Also narrow LHS / RHS unary intervals directly using rival bounds (works even for non-linear RHS like `i * 255`!)
    if let Some(kl) = as_linear(left, const_vals) {
        if let (Some(a), 0) = (kl.var, kl.offset) {
            let cur = next.get_interval(&a).unwrap_or(liv);
            let tight = match op {
                BinOp::Lt => Interval::new(cur.lo, cur.hi.min(riv.hi.saturating_sub(1))),
                BinOp::Le => Interval::new(cur.lo, cur.hi.min(riv.hi)),
                BinOp::Gt => Interval::new(cur.lo.max(riv.lo.saturating_add(1)), cur.hi),
                BinOp::Ge => Interval::new(cur.lo.max(riv.lo), cur.hi),
                BinOp::Eq => cur.intersect(riv),
                BinOp::Ne if riv.lo == riv.hi && cur.lo == riv.lo && cur.hi == riv.lo => None,
                _ => Some(cur),
            }?;
            if !next.set_var_interval(a, tight) {
                return None;
            }
        }
    }

    // Exact DBM difference refinement
    if let (Some(kl), Some(kr)) = (as_linear(left, const_vals), as_linear(right, const_vals)) {
        match (kl.var, kr.var) {
            (Some(a), Some(b)) => {
                let d = kl.offset.checked_sub(kr.offset)?;
                match op {
                    BinOp::Le => {
                        if !next.add_diff(&a, &b, -d) {
                            return None;
                        }
                    }
                    BinOp::Lt => {
                        if !next.add_diff(&a, &b, -d - 1) {
                            return None;
                        }
                    }
                    BinOp::Ge => {
                        if !next.add_diff(&b, &a, d) {
                            return None;
                        }
                    }
                    BinOp::Gt => {
                        if !next.add_diff(&b, &a, d - 1) {
                            return None;
                        }
                    }
                    BinOp::Eq => {
                        if !next.add_diff(&a, &b, -d) || !next.add_diff(&b, &a, d) {
                            return None;
                        }
                    }
                    BinOp::Ne => {
                        if a == b && d == 0 {
                            return None;
                        }
                        if let (Some(ab), Some(ba)) = (next.diff_ub(&a, &b), next.diff_ub(&b, &a)) {
                            if ab == -d && ba == d {
                                return None;
                            }
                        }
                    }
                    _ => {}
                }
            }
            (Some(a), None) => {
                let rhs = kr.offset - kl.offset;
                let cur = next.get_interval(&a).unwrap_or(liv);
                let bound = match op {
                    BinOp::Lt => Interval::new(cur.lo, cur.hi.min(rhs - 1)),
                    BinOp::Le => Interval::new(cur.lo, cur.hi.min(rhs)),
                    BinOp::Gt => Interval::new(cur.lo.max(rhs + 1), cur.hi),
                    BinOp::Ge => Interval::new(cur.lo.max(rhs), cur.hi),
                    BinOp::Eq => Interval::new(rhs, rhs),
                    BinOp::Ne => {
                        if cur.lo == rhs && cur.hi == rhs {
                            None
                        } else if cur.lo == rhs {
                            Interval::new(rhs + 1, cur.hi)
                        } else if cur.hi == rhs {
                            Interval::new(cur.lo, rhs - 1)
                        } else {
                            Some(cur)
                        }
                    }
                    _ => Some(cur),
                }?;
                if !next.set_var_interval(a, bound) {
                    return None;
                }
                if !next.propagate_closure() {
                    return None;
                }
            }
            (None, Some(b)) => {
                let lhs = kl.offset - kr.offset;
                let cur = next.get_interval(&b).unwrap_or(riv);
                let bound = match op {
                    BinOp::Lt => Interval::new(cur.lo.max(lhs + 1), cur.hi),
                    BinOp::Le => Interval::new(cur.lo.max(lhs), cur.hi),
                    BinOp::Gt => Interval::new(cur.lo, cur.hi.min(lhs - 1)),
                    BinOp::Ge => Interval::new(cur.lo, cur.hi.min(lhs)),
                    BinOp::Eq => Interval::new(lhs, lhs),
                    BinOp::Ne => {
                        if cur.lo == lhs && cur.hi == lhs {
                            None
                        } else if cur.lo == lhs {
                            Interval::new(lhs + 1, cur.hi)
                        } else if cur.hi == lhs {
                            Interval::new(cur.lo, lhs - 1)
                        } else {
                            Some(cur)
                        }
                    }
                    _ => Some(cur),
                }?;
                if !next.set_var_interval(b, bound) {
                    return None;
                }
                if !next.propagate_closure() {
                    return None;
                }
            }
            (None, None) => {
                let holds = match op {
                    BinOp::Lt => kl.offset < kr.offset,
                    BinOp::Le => kl.offset <= kr.offset,
                    BinOp::Gt => kl.offset > kr.offset,
                    BinOp::Ge => kl.offset >= kr.offset,
                    BinOp::Eq => kl.offset == kr.offset,
                    BinOp::Ne => kl.offset != kr.offset,
                    _ => true,
                };
                if !holds {
                    return None;
                }
            }
        }
    }

    Some(next)
}
