use ms_syntax::ast::{Expr, TypeExpr};
use ms_syntax::token::Span;
use std::collections::{BTreeSet, HashMap};

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Ty {
    Unit,
    U8,
    U16,
    U32,
    U64,
    I64,
    Bool,
    Bytes,
    Buf,
    Array { elem: Box<Ty>, len: usize },
    Record(String),
}

impl Ty {
    pub fn from_ast(t: &TypeExpr, records: &HashMap<String, CheckedRecord>, span: Span) -> Result<Self, TypeError> {
        match t {
            TypeExpr::Unit => Ok(Ty::Unit),
            TypeExpr::U8 => Ok(Ty::U8),
            TypeExpr::U16 => Ok(Ty::U16),
            TypeExpr::U32 => Ok(Ty::U32),
            TypeExpr::U64 => Ok(Ty::U64),
            TypeExpr::I64 => Ok(Ty::I64),
            TypeExpr::Bool => Ok(Ty::Bool),
            TypeExpr::Bytes => Ok(Ty::Bytes),
            TypeExpr::Buf => Ok(Ty::Buf),
            TypeExpr::Array { elem, len } => Ok(Ty::Array {
                elem: Box::new(Self::from_ast(elem, records, span)?),
                len: *len,
            }),
            TypeExpr::Named(name) => {
                if records.contains_key(name) {
                    Ok(Ty::Record(name.clone()))
                } else {
                    Err(TypeError {
                        message: format!("unknown type `{name}`"),
                        span,
                    })
                }
            }
        }
    }

    pub fn is_int(&self) -> bool {
        matches!(self, Ty::U8 | Ty::U16 | Ty::U32 | Ty::U64 | Ty::I64)
    }

    pub fn int_bounds(&self) -> Option<(i128, i128)> {
        match self {
            Ty::U8 => Some((0, u8::MAX as i128)),
            Ty::U16 => Some((0, u16::MAX as i128)),
            Ty::U32 => Some((0, u32::MAX as i128)),
            Ty::U64 => Some((0, u64::MAX as i128)),
            Ty::I64 => Some((i64::MIN as i128, i64::MAX as i128)),
            _ => None,
        }
    }

    pub fn is_copy(&self, records: &HashMap<String, CheckedRecord>) -> bool {
        match self {
            Ty::Unit | Ty::U8 | Ty::U16 | Ty::U32 | Ty::U64 | Ty::I64 | Ty::Bool | Ty::Bytes => true,
            Ty::Buf => false,
            Ty::Array { elem, .. } => elem.is_copy(records),
            Ty::Record(name) => records
                .get(name)
                .map(|r| !r.is_linear && r.fields.iter().all(|(_, fty)| fty.is_copy(records)))
                .unwrap_or(false),
        }
    }

    pub fn is_strictly_linear(&self, records: &HashMap<String, CheckedRecord>) -> bool {
        match self {
            Ty::Record(name) => records.get(name).is_some_and(|r| r.is_linear),
            _ => false,
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Capability {
    Stdin,
    Stdout,
    Clock,
    Audit,
}

impl Capability {
    pub fn parse(name: &str, span: Span) -> Result<Self, TypeError> {
        match name {
            "stdin" => Ok(Capability::Stdin),
            "stdout" => Ok(Capability::Stdout),
            "clock" => Ok(Capability::Clock),
            "audit" => Ok(Capability::Audit),
            _ => Err(TypeError {
                message: format!("unknown capability `{name}` (expected `stdin`, `stdout`, `clock`, or `audit`)"),
                span,
            }),
        }
    }

    pub fn as_str(&self) -> &'static str {
        match self {
            Capability::Stdin => "stdin",
            Capability::Stdout => "stdout",
            Capability::Clock => "clock",
            Capability::Audit => "audit",
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TypeError {
    pub message: String,
    pub span: Span,
}

#[derive(Clone, Debug)]
pub struct CheckedConst {
    pub name: String,
    pub ty: Ty,
    pub value: Expr,
    pub span: Span,
}

#[derive(Clone, Debug)]
pub struct CheckedRecord {
    pub name: String,
    pub is_linear: bool,
    pub fields: Vec<(String, Ty)>,
    pub invariants: Vec<Expr>,
    pub span: Span,
}

#[derive(Clone, Debug)]
pub struct CheckedParam {
    pub name: String,
    pub is_mut: bool,
    pub ty: Ty,
    pub span: Span,
}

#[derive(Clone, Debug)]
pub struct CheckedFn {
    pub name: String,
    pub is_pub: bool,
    pub is_total: bool,
    pub never_panics: bool,
    pub params: Vec<CheckedParam>,
    pub ret_ty: Ty,
    pub uses: BTreeSet<Capability>,
    pub requires: Vec<Expr>,
    pub ensures: Vec<Expr>,
    pub body: ms_syntax::ast::Block,
    pub span: Span,
}

#[derive(Clone, Debug)]
pub struct CheckedTest {
    pub name: String,
    pub body: ms_syntax::ast::Block,
    pub span: Span,
}

#[derive(Clone, Debug)]
pub struct CheckedProgram {
    pub consts: Vec<CheckedConst>,
    pub records: HashMap<String, CheckedRecord>,
    pub record_order: Vec<String>,
    pub fns: Vec<CheckedFn>,
    pub tests: Vec<CheckedTest>,
}
