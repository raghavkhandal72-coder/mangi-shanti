//! Tokens and spans for Mangi Shanti (`.ms`).
//! Modeled after Rattle's `compiler/syntax/src/token.rt` and `keyword.rt`.

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Span {
    pub start: usize,
    pub end: usize,
    pub line: usize,
    pub col: usize,
}

impl Span {
    pub fn dummy() -> Self {
        Self {
            start: 0,
            end: 0,
            line: 1,
            col: 1,
        }
    }

    pub fn join(self, other: Self) -> Self {
        Self {
            start: self.start.min(other.start),
            end: self.end.max(other.end),
            line: self.line.min(other.line),
            col: self.col,
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum TokenKind {
    Ident(String),
    IntLit(i128),
    ByteStr(Vec<u8>),
    StrLit(String),

    // Keywords
    Fn,
    Pub,
    Record,
    Linear,
    Const,
    Let,
    Mut,
    If,
    Else,
    While,
    Return,
    True,
    False,
    As,
    Requires,
    Ensures,
    Invariant,
    Decreases,
    Uses,

    // Attributes (`@total`, `@never_panics`, `@test`)
    AtTotal,
    AtNeverPanics,
    AtTest,

    // Punctuation & operators
    LParen,
    RParen,
    LBrace,
    RBrace,
    LBracket,
    RBracket,
    Comma,
    Colon,
    Semi,
    Dot,
    DotDot,
    Arrow,
    Implies, // ==>
    Bang,
    Plus,
    Minus,
    Star,
    Slash,
    Percent,
    Amp,
    Pipe,
    Caret,
    Shl,
    Shr,
    AndAnd,
    OrOr,
    Eq,
    EqEq,
    Ne,
    Lt,
    Le,
    Gt,
    Ge,
    PlusEq,
    MinusEq,

    Eof,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Token {
    pub kind: TokenKind,
    pub span: Span,
}

/// Fast keyword dispatch (mirroring `rattle/compiler/syntax/src/keyword.rt` table architecture).
pub fn lookup_keyword(word: &str) -> Option<TokenKind> {
    match word {
        "fn" => Some(TokenKind::Fn),
        "pub" => Some(TokenKind::Pub),
        "record" => Some(TokenKind::Record),
        "linear" => Some(TokenKind::Linear),
        "const" => Some(TokenKind::Const),
        "let" => Some(TokenKind::Let),
        "mut" => Some(TokenKind::Mut),
        "if" => Some(TokenKind::If),
        "else" => Some(TokenKind::Else),
        "while" => Some(TokenKind::While),
        "return" => Some(TokenKind::Return),
        "true" => Some(TokenKind::True),
        "false" => Some(TokenKind::False),
        "as" => Some(TokenKind::As),
        "requires" => Some(TokenKind::Requires),
        "ensures" => Some(TokenKind::Ensures),
        "invariant" => Some(TokenKind::Invariant),
        "decreases" => Some(TokenKind::Decreases),
        "uses" => Some(TokenKind::Uses),
        _ => None,
    }
}
