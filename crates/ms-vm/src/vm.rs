use ms_mir::{MirBlock, MirExpr, MirExprKind, MirFn, MirProgram, MirStmt};
use ms_syntax::ast::{AssignOp, BinOp, UnOp};
use ms_syntax::token::Span;
use ms_types::{Capability, Ty};
use std::collections::{BTreeMap, BTreeSet, HashMap};

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum VmValue {
    Unit,
    Int(i128, Ty),
    Bool(bool),
    Bytes(Vec<u8>),
    Array(Vec<VmValue>),
    Record(String, BTreeMap<String, VmValue>),
}

impl VmValue {
    pub fn display_compact(&self) -> String {
        match self {
            VmValue::Unit => "()".into(),
            VmValue::Int(v, _) => v.to_string(),
            VmValue::Bool(b) => b.to_string(),
            VmValue::Bytes(bs) => format!("bytes({:?})", String::from_utf8_lossy(bs)),
            VmValue::Array(els) => format!("[len={}]", els.len()),
            VmValue::Record(nm, fs) => {
                let fields: Vec<String> = fs
                    .iter()
                    .map(|(k, v)| format!("{k}: {}", v.display_compact()))
                    .collect();
                format!("{nm} {{ {} }}", fields.join(", "))
            }
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SyscallAuditEntry {
    pub cap: Capability,
    pub op: String,
    pub detail: String,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct VmFault {
    pub message: String,
    pub span: Span,
}

#[derive(Clone, Debug)]
pub struct VmConfig {
    pub stdin: Vec<u8>,
    pub clock_start: u64,
    pub max_steps: usize,
}

impl Default for VmConfig {
    fn default() -> Self {
        Self {
            stdin: Vec::new(),
            clock_start: 1_000,
            max_steps: 500_000,
        }
    }
}

#[derive(Clone, Debug)]
pub struct RunOutcome {
    pub return_value: VmValue,
    pub stdout: Vec<u8>,
    pub audit_log: Vec<SyscallAuditEntry>,
    pub steps_executed: usize,
}

pub fn run_function(
    prog: &MirProgram,
    fn_name: &str,
    args: Vec<VmValue>,
    cfg: VmConfig,
) -> Result<RunOutcome, VmFault> {
    let f = prog.find_fn(fn_name).ok_or_else(|| VmFault {
        message: format!("function `{fn_name}` not found"),
        span: Span::dummy(),
    })?;
    let mut rt = VmRuntime::new(prog, cfg);
    let val = rt.exec_fn(f, args)?;
    Ok(RunOutcome {
        return_value: val,
        stdout: rt.stdout,
        audit_log: rt.audit_log,
        steps_executed: rt.steps,
    })
}

pub fn run_all_tests(prog: &MirProgram) -> Vec<(String, Result<RunOutcome, VmFault>)> {
    let all_caps: BTreeSet<Capability> = [
        Capability::Stdin,
        Capability::Stdout,
        Capability::Clock,
        Capability::Audit,
    ]
    .into_iter()
    .collect();

    prog.tests
        .iter()
        .map(|t| {
            let mut rt = VmRuntime::new(prog, VmConfig::default());
            let mut locals = HashMap::new();
            let old_locals = HashMap::new();
            let res = match rt.exec_block(&t.body, &mut locals, &old_locals, &all_caps) {
                Ok((_, v)) => Ok(RunOutcome {
                    return_value: v.unwrap_or(VmValue::Unit),
                    stdout: rt.stdout,
                    audit_log: rt.audit_log,
                    steps_executed: rt.steps,
                }),
                Err(e) => Err(e),
            };
            (t.name.clone(), res)
        })
        .collect()
}

struct VmRuntime<'a> {
    prog: &'a MirProgram,
    consts: HashMap<String, VmValue>,
    stdin: Vec<u8>,
    stdin_pos: usize,
    stdout: Vec<u8>,
    audit_log: Vec<SyscallAuditEntry>,
    clock: u64,
    steps: usize,
    max_steps: usize,
}

impl<'a> VmRuntime<'a> {
    fn new(prog: &'a MirProgram, cfg: VmConfig) -> Self {
        let mut rt = Self {
            prog,
            consts: HashMap::new(),
            stdin: cfg.stdin,
            stdin_pos: 0,
            stdout: Vec::new(),
            audit_log: Vec::new(),
            clock: cfg.clock_start,
            steps: 0,
            max_steps: cfg.max_steps,
        };
        let empty = HashMap::new();
        let none_caps = BTreeSet::new();
        for c in &prog.consts {
            if let Ok(v) = rt.eval_expr(&c.value, &mut HashMap::new(), &empty, &none_caps) {
                rt.consts.insert(c.name.clone(), v);
            }
        }
        rt
    }

    fn tick(&mut self, span: Span) -> Result<(), VmFault> {
        self.steps += 1;
        if self.steps > self.max_steps {
            Err(VmFault {
                message: "VM step budget exceeded (possible non-terminating loop)".into(),
                span,
            })
        } else {
            Ok(())
        }
    }

    fn exec_fn(&mut self, f: &MirFn, args: Vec<VmValue>) -> Result<VmValue, VmFault> {
        let mut locals = HashMap::new();
        let mut old_locals = HashMap::new();
        for ((pname, _, _), val) in f.params.iter().zip(args) {
            locals.insert(pname.clone(), val.clone());
            old_locals.insert(pname.clone(), val);
        }
        for (idx, req) in f.requires.iter().enumerate() {
            let ok = self.eval_bool(req, &mut locals, &old_locals, &f.uses)?;
            if !ok {
                return Err(VmFault {
                    message: format!("runtime precondition #{idx} violated calling `{}`", f.name),
                    span: req.span,
                });
            }
        }
        let (_, ret) = self.exec_block(&f.body, &mut locals, &old_locals, &f.uses)?;
        let res = ret.unwrap_or(VmValue::Unit);
        locals.insert("result".into(), res.clone());
        for (idx, ens) in f.ensures.iter().enumerate() {
            let ok = self.eval_bool(ens, &mut locals, &old_locals, &f.uses)?;
            if !ok {
                return Err(VmFault {
                    message: format!("runtime postcondition #{idx} violated returning from `{}`", f.name),
                    span: ens.span,
                });
            }
        }
        Ok(res)
    }

    fn exec_block(
        &mut self,
        blk: &MirBlock,
        locals: &mut HashMap<String, VmValue>,
        old_locals: &HashMap<String, VmValue>,
        caps: &BTreeSet<Capability>,
    ) -> Result<(bool, Option<VmValue>), VmFault> {
        for stmt in &blk.stmts {
            if let Some(rv) = self.exec_stmt(stmt, locals, old_locals, caps)? {
                return Ok((true, Some(rv)));
            }
        }
        if let Some(tail) = &blk.tail {
            let v = self.eval_expr(tail, locals, old_locals, caps)?;
            Ok((false, Some(v)))
        } else {
            Ok((false, None))
        }
    }

    fn exec_stmt(
        &mut self,
        stmt: &MirStmt,
        locals: &mut HashMap<String, VmValue>,
        old_locals: &HashMap<String, VmValue>,
        caps: &BTreeSet<Capability>,
    ) -> Result<Option<VmValue>, VmFault> {
        self.tick(stmt_span(stmt))?;
        match stmt {
            MirStmt::Let { name, value, .. } => {
                let v = self.eval_expr(value, locals, old_locals, caps)?;
                locals.insert(name.clone(), v);
                Ok(None)
            }
            MirStmt::Unpack { fields, value, span, .. } => {
                let v = self.eval_expr(value, locals, old_locals, caps)?;
                match v {
                    VmValue::Record(_, map) => {
                        for (fnm, _) in fields {
                            let fv = map.get(fnm).cloned().ok_or_else(|| VmFault {
                                message: format!("missing field `{fnm}` in unpack"),
                                span: *span,
                            })?;
                            locals.insert(fnm.clone(), fv);
                        }
                    }
                    _ => {
                        return Err(VmFault {
                            message: "cannot unpack non-record".into(),
                            span: *span,
                        })
                    }
                }
                Ok(None)
            }
            MirStmt::Assign { name, op, value, span } => {
                let rhs = self.eval_expr(value, locals, old_locals, caps)?;
                let cur = locals.get(name).cloned().ok_or_else(|| VmFault {
                    message: format!("missing local `{name}`"),
                    span: *span,
                })?;
                let next = apply_assign_op(cur, *op, rhs, *span)?;
                locals.insert(name.clone(), next);
                Ok(None)
            }
            MirStmt::AssignField { var, field, op, value, span } => {
                let rhs = self.eval_expr(value, locals, old_locals, caps)?;
                let mut rec = locals.get(var).cloned().ok_or_else(|| VmFault {
                    message: format!("missing record `{var}`"),
                    span: *span,
                })?;
                let rname_check = match &mut rec {
                    VmValue::Record(rname, map) => {
                        let cur = map.get(field).cloned().ok_or_else(|| VmFault {
                            message: format!("missing field `{field}`"),
                            span: *span,
                        })?;
                        let next = apply_assign_op(cur, *op, rhs, *span)?;
                        map.insert(field.clone(), next);
                        (rname.clone(), map.clone())
                    }
                    _ => {
                        return Err(VmFault {
                            message: "field update on non-record".into(),
                            span: *span,
                        })
                    }
                };
                self.check_record_invs(&rname_check.0, &rname_check.1, *span)?;
                locals.insert(var.clone(), rec);
                Ok(None)
            }
            MirStmt::AssignIndex { var, index, op, value, span } => {
                let idx_v = self.eval_int(index, locals, old_locals, caps)?;
                let rhs = self.eval_expr(value, locals, old_locals, caps)?;
                let cur_obj = locals.get(var).cloned().ok_or_else(|| VmFault {
                    message: format!("missing slice `{var}`"),
                    span: *span,
                })?;
                match cur_obj {
                    VmValue::Bytes(mut bs) => {
                        if idx_v < 0 || idx_v as usize >= bs.len() {
                            return Err(VmFault {
                                message: format!("index `{idx_v}` out of bounds (len={})", bs.len()),
                                span: *span,
                            });
                        }
                        let cur = VmValue::Int(bs[idx_v as usize] as i128, Ty::U8);
                        if let VmValue::Int(nv, _) = apply_assign_op(cur, *op, rhs, *span)? {
                            bs[idx_v as usize] = nv as u8;
                        }
                        locals.insert(var.clone(), VmValue::Bytes(bs));
                    }
                    VmValue::Array(mut arr) => {
                        if idx_v < 0 || idx_v as usize >= arr.len() {
                            return Err(VmFault {
                                message: format!("array index `{idx_v}` out of bounds (len={})", arr.len()),
                                span: *span,
                            });
                        }
                        let cur = arr[idx_v as usize].clone();
                        arr[idx_v as usize] = apply_assign_op(cur, *op, rhs, *span)?;
                        locals.insert(var.clone(), VmValue::Array(arr));
                    }
                    _ => {
                        return Err(VmFault {
                            message: "index assignment on non-buffer".into(),
                            span: *span,
                        })
                    }
                }
                Ok(None)
            }
            MirStmt::PushByte { buf_var, byte, span } => {
                let b = self.eval_int(byte, locals, old_locals, caps)?;
                let mut bs = match locals.get(buf_var) {
                    Some(VmValue::Bytes(v)) => v.clone(),
                    _ => {
                        return Err(VmFault {
                            message: format!("`{buf_var}` is not a buffer"),
                            span: *span,
                        })
                    }
                };
                bs.push(b as u8);
                locals.insert(buf_var.clone(), VmValue::Bytes(bs));
                Ok(None)
            }
            MirStmt::If { cond, then_blk, else_blk, .. } => {
                if self.eval_bool(cond, locals, old_locals, caps)? {
                    let (ret, rv) = self.exec_block(then_blk, locals, old_locals, caps)?;
                    if ret {
                        return Ok(rv.or(Some(VmValue::Unit)));
                    }
                } else if let Some(eb) = else_blk {
                    let (ret, rv) = self.exec_block(eb, locals, old_locals, caps)?;
                    if ret {
                        return Ok(rv.or(Some(VmValue::Unit)));
                    }
                }
                Ok(None)
            }
            MirStmt::While { cond, invariants, body, span, .. } => {
                while self.eval_bool(cond, locals, old_locals, caps)? {
                    self.tick(*span)?;
                    for inv in invariants {
                        if !self.eval_bool(inv, locals, old_locals, caps)? {
                            return Err(VmFault {
                                message: "loop invariant violated at runtime".into(),
                                span: inv.span,
                            });
                        }
                    }
                    let (ret, rv) = self.exec_block(body, locals, old_locals, caps)?;
                    if ret {
                        return Ok(rv.or(Some(VmValue::Unit)));
                    }
                }
                Ok(None)
            }
            MirStmt::Assert { cond, span } => {
                if !self.eval_bool(cond, locals, old_locals, caps)? {
                    return Err(VmFault {
                        message: "assertion failed".into(),
                        span: *span,
                    });
                }
                Ok(None)
            }
            MirStmt::Return { value, .. } => {
                let v = match value {
                    Some(e) => self.eval_expr(e, locals, old_locals, caps)?,
                    None => VmValue::Unit,
                };
                Ok(Some(v))
            }
            MirStmt::Expr { expr, .. } => {
                let _ = self.eval_expr(expr, locals, old_locals, caps)?;
                Ok(None)
            }
        }
    }

    fn eval_bool(
        &mut self,
        expr: &MirExpr,
        locals: &mut HashMap<String, VmValue>,
        old_locals: &HashMap<String, VmValue>,
        caps: &BTreeSet<Capability>,
    ) -> Result<bool, VmFault> {
        match self.eval_expr(expr, locals, old_locals, caps)? {
            VmValue::Bool(b) => Ok(b),
            _ => Err(VmFault {
                message: "expected bool value".into(),
                span: expr.span,
            }),
        }
    }

    fn eval_int(
        &mut self,
        expr: &MirExpr,
        locals: &mut HashMap<String, VmValue>,
        old_locals: &HashMap<String, VmValue>,
        caps: &BTreeSet<Capability>,
    ) -> Result<i128, VmFault> {
        match self.eval_expr(expr, locals, old_locals, caps)? {
            VmValue::Int(v, _) => Ok(v),
            _ => Err(VmFault {
                message: "expected integer value".into(),
                span: expr.span,
            }),
        }
    }

    fn eval_expr(
        &mut self,
        expr: &MirExpr,
        locals: &mut HashMap<String, VmValue>,
        old_locals: &HashMap<String, VmValue>,
        caps: &BTreeSet<Capability>,
    ) -> Result<VmValue, VmFault> {
        let span = expr.span;
        match &expr.kind {
            MirExprKind::Int(v) => Ok(VmValue::Int(*v, expr.ty.clone())),
            MirExprKind::Bool(b) => Ok(VmValue::Bool(*b)),
            MirExprKind::ByteStr(bs) => Ok(VmValue::Bytes(bs.clone())),
            MirExprKind::ArrayLit(els) => {
                let mut out = Vec::with_capacity(els.len());
                for e in els {
                    out.push(self.eval_expr(e, locals, old_locals, caps)?);
                }
                Ok(VmValue::Array(out))
            }
            MirExprKind::ArrayRepeat(v, count) => {
                let val = self.eval_expr(v, locals, old_locals, caps)?;
                Ok(VmValue::Array(vec![val; *count]))
            }
            MirExprKind::Var(n) | MirExprKind::Borrow(n) => locals
                .get(n)
                .or_else(|| self.consts.get(n))
                .cloned()
                .ok_or_else(|| VmFault {
                    message: format!("undefined runtime local `{n}`"),
                    span,
                }),
            MirExprKind::ResultVar => locals.get("result").cloned().ok_or_else(|| VmFault {
                message: "`result` unavailable here".into(),
                span,
            }),
            MirExprKind::Old(inner) => {
                let mut saved = old_locals.clone();
                self.eval_expr(inner, &mut saved, old_locals, caps)
            }
            MirExprKind::AsBytes(inner) => self.eval_expr(inner, locals, old_locals, caps),
            MirExprKind::Len(inner) => {
                let v = self.eval_expr(inner, locals, old_locals, caps)?;
                let len = match v {
                    VmValue::Bytes(bs) => bs.len() as i128,
                    VmValue::Array(arr) => arr.len() as i128,
                    _ => {
                        return Err(VmFault {
                            message: "`len` on unsupported value".into(),
                            span,
                        })
                    }
                };
                Ok(VmValue::Int(len, Ty::U64))
            }
            MirExprKind::Index { base, index } => {
                let bv = self.eval_expr(base, locals, old_locals, caps)?;
                let idx = self.eval_int(index, locals, old_locals, caps)?;
                match bv {
                    VmValue::Bytes(bs) => {
                        if idx < 0 || idx as usize >= bs.len() {
                            return Err(VmFault {
                                message: format!("index `{idx}` out of bounds (len={})", bs.len()),
                                span,
                            });
                        }
                        Ok(VmValue::Int(bs[idx as usize] as i128, Ty::U8))
                    }
                    VmValue::Array(arr) => {
                        if idx < 0 || idx as usize >= arr.len() {
                            return Err(VmFault {
                                message: format!("array index `{idx}` out of bounds (len={})", arr.len()),
                                span,
                            });
                        }
                        Ok(arr[idx as usize].clone())
                    }
                    _ => Err(VmFault {
                        message: "indexing non-sequence".into(),
                        span,
                    }),
                }
            }
            MirExprKind::Field { base, field } => {
                let bv = self.eval_expr(base, locals, old_locals, caps)?;
                match bv {
                    VmValue::Record(_, map) => map.get(field).cloned().ok_or_else(|| VmFault {
                        message: format!("missing field `{field}`"),
                        span,
                    }),
                    _ => Err(VmFault {
                        message: "field access on non-record".into(),
                        span,
                    }),
                }
            }
            MirExprKind::RecordLit { name, fields } => {
                let mut map = BTreeMap::new();
                for (fnm, fexpr) in fields {
                    let fv = self.eval_expr(fexpr, locals, old_locals, caps)?;
                    map.insert(fnm.clone(), fv);
                }
                self.check_record_invs(name, &map, span)?;
                Ok(VmValue::Record(name.clone(), map))
            }
            MirExprKind::Cast { expr: inner, ty } => {
                let v = self.eval_int(inner, locals, old_locals, caps)?;
                if let Some((lo, hi)) = ty.int_bounds() {
                    if v < lo || v > hi {
                        return Err(VmFault {
                            message: format!("cast overflow: {v} does not fit `{ty:?}`"),
                            span,
                        });
                    }
                }
                Ok(VmValue::Int(v, ty.clone()))
            }
            MirExprKind::Unary { op, expr: inner } => {
                let iv = self.eval_expr(inner, locals, old_locals, caps)?;
                match (op, iv) {
                    (UnOp::Not, VmValue::Bool(b)) => Ok(VmValue::Bool(!b)),
                    (UnOp::Not, VmValue::Int(v, t)) => Ok(VmValue::Int(!v, t)),
                    (UnOp::Neg, VmValue::Int(v, t)) => {
                        let neg = v.checked_neg().ok_or_else(|| VmFault {
                            message: format!("integer overflow negating `{v}`"),
                            span,
                        })?;
                        if let Some((lo, hi)) = t.int_bounds() {
                            if neg < lo || neg > hi {
                                return Err(VmFault {
                                    message: format!("integer overflow: -{v} outside `{t:?}`"),
                                    span,
                                });
                            }
                        }
                        Ok(VmValue::Int(neg, t))
                    }
                    _ => Err(VmFault {
                        message: "type mismatch in unary op".into(),
                        span,
                    }),
                }
            }
            MirExprKind::Binary { op, left, right } => {
                if *op == BinOp::And {
                    let l = self.eval_bool(left, locals, old_locals, caps)?;
                    if !l {
                        return Ok(VmValue::Bool(false));
                    }
                    let r = self.eval_bool(right, locals, old_locals, caps)?;
                    return Ok(VmValue::Bool(r));
                }
                if *op == BinOp::Or {
                    let l = self.eval_bool(left, locals, old_locals, caps)?;
                    if l {
                        return Ok(VmValue::Bool(true));
                    }
                    let r = self.eval_bool(right, locals, old_locals, caps)?;
                    return Ok(VmValue::Bool(r));
                }
                if *op == BinOp::Implies {
                    let l = self.eval_bool(left, locals, old_locals, caps)?;
                    if !l {
                        return Ok(VmValue::Bool(true));
                    }
                    let r = self.eval_bool(right, locals, old_locals, caps)?;
                    return Ok(VmValue::Bool(r));
                }
                let lv = self.eval_expr(left, locals, old_locals, caps)?;
                let rv = self.eval_expr(right, locals, old_locals, caps)?;
                eval_binop(*op, lv, rv, &expr.ty, span)
            }
            MirExprKind::Call { callee, args } => {
                let mut arg_vals = Vec::with_capacity(args.len());
                for a in args {
                    arg_vals.push(self.eval_expr(a, locals, old_locals, caps)?);
                }
                self.exec_call(callee, arg_vals, caps, span)
            }
        }
    }

    fn check_record_invs(
        &mut self,
        rec_name: &str,
        fields: &BTreeMap<String, VmValue>,
        span: Span,
    ) -> Result<(), VmFault> {
        let Some(rec) = self.prog.records.get(rec_name).cloned() else {
            return Ok(());
        };
        let mut rec_locals: HashMap<String, VmValue> = fields
            .iter()
            .map(|(k, v)| (k.clone(), v.clone()))
            .collect();
        let empty = HashMap::new();
        let no_caps = BTreeSet::new();
        for inv in &rec.invariants {
            if !self.eval_bool(inv, &mut rec_locals, &empty, &no_caps)? {
                return Err(VmFault {
                    message: format!("record `{rec_name}` invariant violated at runtime"),
                    span,
                });
            }
        }
        Ok(())
    }

    fn exec_call(
        &mut self,
        callee: &str,
        args: Vec<VmValue>,
        caller_caps: &BTreeSet<Capability>,
        span: Span,
    ) -> Result<VmValue, VmFault> {
        match callee {
            "buf_new" => Ok(VmValue::Bytes(Vec::new())),
            "stdin_bytes" => {
                self.require_cap(caller_caps, Capability::Stdin, "stdin_bytes", span)?;
                let remaining = self.stdin[self.stdin_pos..].to_vec();
                self.stdin_pos = self.stdin.len();
                self.audit_log.push(SyscallAuditEntry {
                    cap: Capability::Stdin,
                    op: "stdin_bytes".into(),
                    detail: format!("read {} bytes", remaining.len()),
                });
                Ok(VmValue::Bytes(remaining))
            }
            "stdin_read_byte" => {
                self.require_cap(caller_caps, Capability::Stdin, "stdin_read_byte", span)?;
                let b = if self.stdin_pos < self.stdin.len() {
                    let v = self.stdin[self.stdin_pos] as i128;
                    self.stdin_pos += 1;
                    v
                } else {
                    -1
                };
                self.audit_log.push(SyscallAuditEntry {
                    cap: Capability::Stdin,
                    op: "stdin_read_byte".into(),
                    detail: format!("byte={b}"),
                });
                Ok(VmValue::Int(b, Ty::I64))
            }
            "stdout_write" => {
                self.require_cap(caller_caps, Capability::Stdout, "stdout_write", span)?;
                if let Some(VmValue::Bytes(bs)) = args.first() {
                    self.stdout.extend_from_slice(bs);
                    self.audit_log.push(SyscallAuditEntry {
                        cap: Capability::Stdout,
                        op: "stdout_write".into(),
                        detail: format!("wrote {} bytes", bs.len()),
                    });
                }
                Ok(VmValue::Unit)
            }
            "stdout_write_byte" => {
                self.require_cap(caller_caps, Capability::Stdout, "stdout_write_byte", span)?;
                if let Some(VmValue::Int(b, _)) = args.first() {
                    self.stdout.push(*b as u8);
                    self.audit_log.push(SyscallAuditEntry {
                        cap: Capability::Stdout,
                        op: "stdout_write_byte".into(),
                        detail: format!("byte={b}"),
                    });
                }
                Ok(VmValue::Unit)
            }
            "print_u64" => {
                self.require_cap(caller_caps, Capability::Stdout, "print_u64", span)?;
                if let Some(VmValue::Int(v, _)) = args.first() {
                    let s = format!("{v}\n");
                    self.stdout.extend_from_slice(s.as_bytes());
                    self.audit_log.push(SyscallAuditEntry {
                        cap: Capability::Stdout,
                        op: "print_u64".into(),
                        detail: format!("val={v}"),
                    });
                }
                Ok(VmValue::Unit)
            }
            "clock_now" => {
                self.require_cap(caller_caps, Capability::Clock, "clock_now", span)?;
                self.clock += 1;
                self.audit_log.push(SyscallAuditEntry {
                    cap: Capability::Clock,
                    op: "clock_now".into(),
                    detail: format!("t={}", self.clock),
                });
                Ok(VmValue::Int(self.clock as i128, Ty::U64))
            }
            "audit_event" => {
                self.require_cap(caller_caps, Capability::Audit, "audit_event", span)?;
                if let (Some(VmValue::Int(tag, _)), Some(VmValue::Int(val, _))) =
                    (args.first(), args.get(1))
                {
                    self.audit_log.push(SyscallAuditEntry {
                        cap: Capability::Audit,
                        op: "audit_event".into(),
                        detail: format!("tag={tag}, val={val}"),
                    });
                }
                Ok(VmValue::Unit)
            }
            other => {
                let target = self.prog.find_fn(other).ok_or_else(|| VmFault {
                    message: format!("unknown call `{other}`"),
                    span,
                })?;
                if !target.uses.is_subset(caller_caps) {
                    return Err(VmFault {
                        message: format!("runtime capability denied calling `{other}`"),
                        span,
                    });
                }
                self.exec_fn(target, args)
            }
        }
    }

    fn require_cap(
        &self,
        caps: &BTreeSet<Capability>,
        needed: Capability,
        op: &str,
        span: Span,
    ) -> Result<(), VmFault> {
        if caps.contains(&needed) {
            Ok(())
        } else {
            Err(VmFault {
                message: format!("capability `{}` required for `{op}`", needed.as_str()),
                span,
            })
        }
    }
}

fn eval_binop(op: BinOp, lv: VmValue, rv: VmValue, ty: &Ty, span: Span) -> Result<VmValue, VmFault> {
    match (lv, rv) {
        (VmValue::Int(a, ta), VmValue::Int(b, _)) => {
            match op {
                BinOp::Eq => Ok(VmValue::Bool(a == b)),
                BinOp::Ne => Ok(VmValue::Bool(a != b)),
                BinOp::Lt => Ok(VmValue::Bool(a < b)),
                BinOp::Le => Ok(VmValue::Bool(a <= b)),
                BinOp::Gt => Ok(VmValue::Bool(a > b)),
                BinOp::Ge => Ok(VmValue::Bool(a >= b)),
                _ => {
                    let res = match op {
                        BinOp::Add => a.checked_add(b),
                        BinOp::Sub => a.checked_sub(b),
                        BinOp::Mul => a.checked_mul(b),
                        BinOp::Div => {
                            if b == 0 {
                                None
                            } else {
                                a.checked_div(b)
                            }
                        }
                        BinOp::Rem => {
                            if b == 0 {
                                None
                            } else {
                                a.checked_rem(b)
                            }
                        }
                        BinOp::BitAnd => Some(a & b),
                        BinOp::BitOr => Some(a | b),
                        BinOp::BitXor => Some(a ^ b),
                        BinOp::Shl => {
                            if !(0..64).contains(&b) {
                                None
                            } else {
                                a.checked_shl(b as u32)
                            }
                        }
                        BinOp::Shr => {
                            if !(0..64).contains(&b) {
                                None
                            } else {
                                a.checked_shr(b as u32)
                            }
                        }
                        _ => None,
                    }
                    .ok_or_else(|| VmFault {
                        message: format!("integer arithmetic fault `{op:?}` ({a}, {b})"),
                        span,
                    })?;
                    let res_ty = if ty.is_int() { ty.clone() } else { ta };
                    if let Some((lo, hi)) = res_ty.int_bounds() {
                        if res < lo || res > hi {
                            return Err(VmFault {
                                message: format!("integer overflow: {res} outside `{res_ty:?}`"),
                                span,
                            });
                        }
                    }
                    Ok(VmValue::Int(res, res_ty))
                }
            }
        }
        (VmValue::Bool(a), VmValue::Bool(b)) => match op {
            BinOp::Eq => Ok(VmValue::Bool(a == b)),
            BinOp::Ne => Ok(VmValue::Bool(a != b)),
            _ => Err(VmFault {
                message: "invalid bool comparison".into(),
                span,
            }),
        },
        (VmValue::Bytes(a), VmValue::Bytes(b)) => match op {
            BinOp::Eq => Ok(VmValue::Bool(a == b)),
            BinOp::Ne => Ok(VmValue::Bool(a != b)),
            _ => Err(VmFault {
                message: "invalid bytes comparison".into(),
                span,
            }),
        },
        _ => Err(VmFault {
            message: "type mismatch in binary expression".into(),
            span,
        }),
    }
}

fn apply_assign_op(cur: VmValue, op: AssignOp, rhs: VmValue, span: Span) -> Result<VmValue, VmFault> {
    match op {
        AssignOp::Set => Ok(rhs),
        AssignOp::AddSet => {
            let ty = match &cur {
                VmValue::Int(_, t) => t.clone(),
                _ => Ty::U64,
            };
            eval_binop(BinOp::Add, cur, rhs, &ty, span)
        }
        AssignOp::SubSet => {
            let ty = match &cur {
                VmValue::Int(_, t) => t.clone(),
                _ => Ty::U64,
            };
            eval_binop(BinOp::Sub, cur, rhs, &ty, span)
        }
    }
}

fn stmt_span(s: &MirStmt) -> Span {
    match s {
        MirStmt::Let { span, .. }
        | MirStmt::Unpack { span, .. }
        | MirStmt::Assign { span, .. }
        | MirStmt::AssignField { span, .. }
        | MirStmt::AssignIndex { span, .. }
        | MirStmt::PushByte { span, .. }
        | MirStmt::If { span, .. }
        | MirStmt::While { span, .. }
        | MirStmt::Assert { span, .. }
        | MirStmt::Return { span, .. }
        | MirStmt::Expr { span, .. } => *span,
    }
}
