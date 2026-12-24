use ms_syntax::ast::{AssignOp, BinOp, UnOp};
use ms_syntax::token::Span;
use ms_types::{Capability, CheckedProgram, Ty};
use std::collections::{BTreeSet, HashMap};

#[derive(Clone, Debug)]
pub struct MirExpr {
    pub kind: MirExprKind,
    pub ty: Ty,
    pub span: Span,
}

#[derive(Clone, Debug)]
pub enum MirExprKind {
    Int(i128),
    Bool(bool),
    ByteStr(Vec<u8>),
    ArrayLit(Vec<MirExpr>),
    ArrayRepeat(Box<MirExpr>, usize),
    Var(String),
    ResultVar,
    Old(Box<MirExpr>),
    Borrow(String),
    Unary { op: UnOp, expr: Box<MirExpr> },
    Binary { op: BinOp, left: Box<MirExpr>, right: Box<MirExpr> },
    Cast { expr: Box<MirExpr>, ty: Ty },
    Index { base: Box<MirExpr>, index: Box<MirExpr> },
    Field { base: Box<MirExpr>, field: String },
    Len(Box<MirExpr>),
    Call { callee: String, args: Vec<MirExpr> },
    AsBytes(Box<MirExpr>),
    RecordLit { name: String, fields: Vec<(String, MirExpr)> },
}

#[derive(Clone, Debug)]
pub enum MirStmt {
    Let { name: String, is_mut: bool, ty: Ty, value: MirExpr, span: Span },
    Unpack { record: String, fields: Vec<(String, Ty)>, value: MirExpr, span: Span },
    Assign { name: String, op: AssignOp, value: MirExpr, span: Span },
    AssignField { var: String, field: String, op: AssignOp, value: MirExpr, span: Span },
    AssignIndex { var: String, index: MirExpr, op: AssignOp, value: MirExpr, span: Span },
    PushByte { buf_var: String, byte: MirExpr, span: Span },
    If { cond: MirExpr, then_blk: MirBlock, else_blk: Option<MirBlock>, span: Span },
    While {
        cond: MirExpr,
        invariants: Vec<MirExpr>,
        decreases: Option<MirExpr>,
        body: MirBlock,
        span: Span,
    },
    Assert { cond: MirExpr, span: Span },
    Return { value: Option<MirExpr>, span: Span },
    Expr { expr: MirExpr, span: Span },
}

#[derive(Clone, Debug)]
pub struct MirBlock {
    pub stmts: Vec<MirStmt>,
    pub tail: Option<Box<MirExpr>>,
    pub span: Span,
}

#[derive(Clone, Debug)]
pub struct MirConst {
    pub name: String,
    pub ty: Ty,
    pub value: MirExpr,
    pub span: Span,
}

#[derive(Clone, Debug)]
pub struct MirRecord {
    pub name: String,
    pub is_linear: bool,
    pub fields: Vec<(String, Ty)>,
    pub invariants: Vec<MirExpr>,
    pub span: Span,
}

#[derive(Clone, Debug)]
pub struct MirFn {
    pub name: String,
    pub is_pub: bool,
    pub is_total: bool,
    pub never_panics: bool,
    pub params: Vec<(String, bool, Ty)>,
    pub ret_ty: Ty,
    pub uses: BTreeSet<Capability>,
    pub requires: Vec<MirExpr>,
    pub ensures: Vec<MirExpr>,
    pub body: MirBlock,
    pub span: Span,
}

#[derive(Clone, Debug)]
pub struct MirTest {
    pub name: String,
    pub body: MirBlock,
    pub span: Span,
}

#[derive(Clone, Debug)]
pub struct MirProgram {
    pub consts: Vec<MirConst>,
    pub records: HashMap<String, MirRecord>,
    pub record_order: Vec<String>,
    pub fns: Vec<MirFn>,
    pub tests: Vec<MirTest>,
}

impl MirProgram {
    pub fn find_fn(&self, name: &str) -> Option<&MirFn> {
        self.fns.iter().find(|f| f.name == name)
    }

    pub fn from_checked(checked: &CheckedProgram) -> Self {
        crate::lower::lower_program(checked)
    }
}
