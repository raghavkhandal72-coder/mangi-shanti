use crate::ast::*;
use crate::token::{Span, Token, TokenKind};

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ParseError {
    pub message: String,
    pub span: Span,
}

pub struct Parser {
    tokens: Vec<Token>,
    pos: usize,
}

impl Parser {
    pub fn new(tokens: Vec<Token>) -> Self {
        Self { tokens, pos: 0 }
    }

    fn peek(&self) -> &Token {
        &self.tokens[self.pos.min(self.tokens.len() - 1)]
    }

    fn peek_kind(&self) -> &TokenKind {
        &self.peek().kind
    }

    fn peek_next_kind(&self) -> &TokenKind {
        let idx = (self.pos + 1).min(self.tokens.len() - 1);
        &self.tokens[idx].kind
    }

    fn bump(&mut self) -> Token {
        let tok = self.peek().clone();
        if self.pos + 1 < self.tokens.len() {
            self.pos += 1;
        }
        tok
    }

    fn expect(&mut self, expected: TokenKind, label: &str) -> Result<Token, ParseError> {
        if self.peek_kind() == &expected {
            Ok(self.bump())
        } else {
            Err(ParseError {
                message: format!("expected {label}, found `{:?}`", self.peek_kind()),
                span: self.peek().span,
            })
        }
    }

    fn expect_ident(&mut self, label: &str) -> Result<(String, Span), ParseError> {
        match self.peek_kind().clone() {
            TokenKind::Ident(s) => {
                let sp = self.bump().span;
                Ok((s, sp))
            }
            other => Err(ParseError {
                message: format!("expected identifier for {label}, found `{other:?}`"),
                span: self.peek().span,
            }),
        }
    }

    pub fn parse_program(&mut self) -> Result<Program, Vec<ParseError>> {
        let mut items = Vec::new();
        let mut errors = Vec::new();
        while !matches!(self.peek_kind(), TokenKind::Eof) {
            match self.parse_item() {
                Ok(item) => items.push(item),
                Err(e) => {
                    errors.push(e);
                    // Error recovery: advance to next plausible top-level boundary
                    while !matches!(
                        self.peek_kind(),
                        TokenKind::Eof
                            | TokenKind::Fn
                            | TokenKind::Pub
                            | TokenKind::Record
                            | TokenKind::Linear
                            | TokenKind::Const
                            | TokenKind::AtTotal
                            | TokenKind::AtNeverPanics
                            | TokenKind::AtTest
                    ) {
                        self.bump();
                    }
                }
            }
        }
        if errors.is_empty() {
            Ok(Program { items })
        } else {
            Err(errors)
        }
    }

    fn parse_item(&mut self) -> Result<Item, ParseError> {
        let mut is_total = false;
        let mut never_panics = false;
        let mut is_test = false;

        loop {
            match self.peek_kind() {
                TokenKind::AtTotal => {
                    is_total = true;
                    self.bump();
                }
                TokenKind::AtNeverPanics => {
                    never_panics = true;
                    self.bump();
                }
                TokenKind::AtTest => {
                    is_test = true;
                    self.bump();
                }
                _ => break,
            }
        }

        if is_test {
            let start = self.peek().span;
            if matches!(self.peek_kind(), TokenKind::Fn) {
                self.bump();
            }
            let (name, _) = self.expect_ident("test name")?;
            if matches!(self.peek_kind(), TokenKind::LParen) {
                self.bump();
                self.expect(TokenKind::RParen, "`)`")?;
            }
            let body = self.parse_block()?;
            let end = body.span;
            return Ok(Item::Test(TestDef {
                name,
                body,
                span: start.join(end),
            }));
        }

        if matches!(self.peek_kind(), TokenKind::Const) {
            return Ok(Item::Const(self.parse_const()?));
        }

        if matches!(self.peek_kind(), TokenKind::Linear | TokenKind::Record) {
            return Ok(Item::Record(self.parse_record()?));
        }

        let is_pub = if matches!(self.peek_kind(), TokenKind::Pub) {
            self.bump();
            true
        } else {
            false
        };

        Ok(Item::Fn(self.parse_fn(is_pub, is_total, never_panics)?))
    }

    fn parse_const(&mut self) -> Result<ConstDef, ParseError> {
        let start = self.expect(TokenKind::Const, "`const`")?.span;
        let (name, _) = self.expect_ident("constant name")?;
        self.expect(TokenKind::Colon, "`:`")?;
        let ty = self.parse_type()?;
        self.expect(TokenKind::Eq, "`=`")?;
        let value = self.parse_expr()?;
        let end = self.expect(TokenKind::Semi, "`;`")?.span;
        Ok(ConstDef {
            name,
            ty,
            value,
            span: start.join(end),
        })
    }

    fn parse_record(&mut self) -> Result<RecordDef, ParseError> {
        let start = self.peek().span;
        let is_linear = if matches!(self.peek_kind(), TokenKind::Linear) {
            self.bump();
            true
        } else {
            false
        };
        self.expect(TokenKind::Record, "`record`")?;
        let (name, _) = self.expect_ident("record name")?;
        self.expect(TokenKind::LBrace, "`{`")?;
        let mut fields = Vec::new();
        let mut invariants = Vec::new();

        while !matches!(self.peek_kind(), TokenKind::RBrace | TokenKind::Eof) {
            if matches!(self.peek_kind(), TokenKind::Invariant) {
                self.bump();
                self.expect(TokenKind::LBrace, "`{`")?;
                invariants.push(self.parse_expr()?);
                self.expect(TokenKind::RBrace, "`}`")?;
                if matches!(self.peek_kind(), TokenKind::Comma | TokenKind::Semi) {
                    self.bump();
                }
            } else {
                let (fname, fspan) = self.expect_ident("field name")?;
                self.expect(TokenKind::Colon, "`:`")?;
                let fty = self.parse_type()?;
                if matches!(self.peek_kind(), TokenKind::Comma) {
                    self.bump();
                }
                fields.push(FieldDef {
                    name: fname,
                    ty: fty,
                    span: fspan,
                });
            }
        }
        let end = self.expect(TokenKind::RBrace, "`}`")?.span;
        Ok(RecordDef {
            name,
            is_linear,
            fields,
            invariants,
            span: start.join(end),
        })
    }

    fn parse_fn(
        &mut self,
        is_pub: bool,
        is_total: bool,
        never_panics: bool,
    ) -> Result<FnDef, ParseError> {
        let start = self.expect(TokenKind::Fn, "`fn`")?.span;
        let (name, _) = self.expect_ident("function name")?;
        self.expect(TokenKind::LParen, "`(`")?;
        let mut params = Vec::new();
        while !matches!(self.peek_kind(), TokenKind::RParen | TokenKind::Eof) {
            let pstart = self.peek().span;
            let is_mut = if matches!(self.peek_kind(), TokenKind::Mut) {
                self.bump();
                true
            } else {
                false
            };
            let (pname, _) = self.expect_ident("parameter name")?;
            self.expect(TokenKind::Colon, "`:`")?;
            let pty = self.parse_type()?;
            params.push(Param {
                name: pname,
                is_mut,
                ty: pty,
                span: pstart.join(self.peek().span),
            });
            if matches!(self.peek_kind(), TokenKind::Comma) {
                self.bump();
            } else {
                break;
            }
        }
        self.expect(TokenKind::RParen, "`)`")?;

        let ret_ty = if matches!(self.peek_kind(), TokenKind::Arrow) {
            self.bump();
            self.parse_type()?
        } else {
            TypeExpr::Unit
        };

        let mut uses = Vec::new();
        if matches!(self.peek_kind(), TokenKind::Uses) {
            self.bump();
            self.expect(TokenKind::LBracket, "`[`")?;
            while !matches!(self.peek_kind(), TokenKind::RBracket | TokenKind::Eof) {
                let (cap, _) = self.expect_ident("capability name")?;
                if cap != "none" {
                    uses.push(cap);
                }
                if matches!(self.peek_kind(), TokenKind::Comma) {
                    self.bump();
                } else {
                    break;
                }
            }
            self.expect(TokenKind::RBracket, "`]`")?;
        }

        let mut requires = Vec::new();
        let mut ensures = Vec::new();
        loop {
            match self.peek_kind() {
                TokenKind::Requires => {
                    self.bump();
                    self.expect(TokenKind::LBrace, "`{`")?;
                    requires.push(self.parse_expr()?);
                    self.expect(TokenKind::RBrace, "`}`")?;
                }
                TokenKind::Ensures => {
                    self.bump();
                    self.expect(TokenKind::LBrace, "`{`")?;
                    ensures.push(self.parse_expr()?);
                    self.expect(TokenKind::RBrace, "`}`")?;
                }
                _ => break,
            }
        }

        let body = self.parse_block()?;
        let end = body.span;
        Ok(FnDef {
            name,
            is_pub,
            is_total,
            never_panics,
            params,
            ret_ty,
            uses,
            requires,
            ensures,
            body,
            span: start.join(end),
        })
    }

    fn parse_type(&mut self) -> Result<TypeExpr, ParseError> {
        if matches!(self.peek_kind(), TokenKind::LParen) {
            self.bump();
            self.expect(TokenKind::RParen, "`)`")?;
            return Ok(TypeExpr::Unit);
        }
        if matches!(self.peek_kind(), TokenKind::LBracket) {
            self.bump();
            let elem = Box::new(self.parse_type()?);
            self.expect(TokenKind::Semi, "`;`")?;
            let len = match self.bump().kind {
                TokenKind::IntLit(n) if n >= 0 => n as usize,
                other => {
                    return Err(ParseError {
                        message: format!("expected nonnegative array size, found `{other:?}`"),
                        span: self.peek().span,
                    })
                }
            };
            self.expect(TokenKind::RBracket, "`]`")?;
            return Ok(TypeExpr::Array { elem, len });
        }
        let (name, _) = self.expect_ident("type name")?;
        Ok(match name.as_str() {
            "u8" => TypeExpr::U8,
            "u16" => TypeExpr::U16,
            "u32" => TypeExpr::U32,
            "u64" => TypeExpr::U64,
            "i64" => TypeExpr::I64,
            "bool" => TypeExpr::Bool,
            "bytes" => TypeExpr::Bytes,
            "buf" => TypeExpr::Buf,
            _ => TypeExpr::Named(name),
        })
    }

    fn parse_block(&mut self) -> Result<Block, ParseError> {
        let start = self.expect(TokenKind::LBrace, "`{`")?.span;
        let mut stmts = Vec::new();
        let mut tail = None;

        while !matches!(self.peek_kind(), TokenKind::RBrace | TokenKind::Eof) {
            match self.peek_kind() {
                TokenKind::Let => stmts.push(self.parse_let()?),
                TokenKind::If => {
                    let s = self.parse_if()?;
                    stmts.push(s);
                }
                TokenKind::While => stmts.push(self.parse_while()?),
                TokenKind::Return => stmts.push(self.parse_return()?),
                TokenKind::Ident(name)
                    if name == "assert"
                        && matches!(self.peek_next_kind(), TokenKind::Bang) =>
                {
                    let sp = self.bump().span;
                    self.bump(); // `!`
                    self.expect(TokenKind::LParen, "`(`")?;
                    let cond = self.parse_expr()?;
                    let end = self.expect(TokenKind::RParen, "`)`")?.span;
                    self.expect(TokenKind::Semi, "`;`")?;
                    stmts.push(Stmt::Assert {
                        cond,
                        span: sp.join(end),
                    });
                }
                _ => {
                    if let Some(assign) = self.try_parse_assign()? {
                        stmts.push(assign);
                        continue;
                    }
                    let expr = self.parse_expr()?;
                    if matches!(self.peek_kind(), TokenKind::Semi) {
                        let end = self.bump().span;
                        let sp = expr.span.join(end);
                        stmts.push(Stmt::Expr { expr, span: sp });
                    } else if matches!(self.peek_kind(), TokenKind::RBrace) {
                        tail = Some(Box::new(expr));
                        break;
                    } else {
                        return Err(ParseError {
                            message: format!("expected `;` or `}}`, found `{:?}`", self.peek_kind()),
                            span: self.peek().span,
                        });
                    }
                }
            }
        }

        let end = self.expect(TokenKind::RBrace, "`}`")?.span;
        Ok(Block {
            stmts,
            tail,
            span: start.join(end),
        })
    }

    fn try_parse_assign(&mut self) -> Result<Option<Stmt>, ParseError> {
        let saved = self.pos;
        if let TokenKind::Ident(name) = self.peek_kind().clone() {
            let start = self.bump().span;
            // `x = ...`, `x += ...`, `x -= ...`
            if let Some(op) = self.match_assign_op() {
                let value = self.parse_expr()?;
                let end = self.expect(TokenKind::Semi, "`;`")?.span;
                return Ok(Some(Stmt::Assign {
                    target: AssignTarget::Var(name),
                    op,
                    value,
                    span: start.join(end),
                }));
            }
            // `x.field = ...`
            if matches!(self.peek_kind(), TokenKind::Dot) {
                self.bump();
                if let TokenKind::Ident(field) = self.peek_kind().clone() {
                    self.bump();
                    if let Some(op) = self.match_assign_op() {
                        let value = self.parse_expr()?;
                        let end = self.expect(TokenKind::Semi, "`;`")?.span;
                        return Ok(Some(Stmt::Assign {
                            target: AssignTarget::Field(name, field),
                            op,
                            value,
                            span: start.join(end),
                        }));
                    }
                }
            }
            // `x[idx] = ...`
            self.pos = saved + 1;
            if matches!(self.peek_kind(), TokenKind::LBracket) {
                self.bump();
                let idx = self.parse_expr()?;
                if matches!(self.peek_kind(), TokenKind::RBracket) {
                    self.bump();
                    if let Some(op) = self.match_assign_op() {
                        let value = self.parse_expr()?;
                        let end = self.expect(TokenKind::Semi, "`;`")?.span;
                        return Ok(Some(Stmt::Assign {
                            target: AssignTarget::Index(name, idx),
                            op,
                            value,
                            span: start.join(end),
                        }));
                    }
                }
            }
        }
        self.pos = saved;
        Ok(None)
    }

    fn match_assign_op(&mut self) -> Option<AssignOp> {
        match self.peek_kind() {
            TokenKind::Eq => {
                self.bump();
                Some(AssignOp::Set)
            }
            TokenKind::PlusEq => {
                self.bump();
                Some(AssignOp::AddSet)
            }
            TokenKind::MinusEq => {
                self.bump();
                Some(AssignOp::SubSet)
            }
            _ => None,
        }
    }

    fn parse_let(&mut self) -> Result<Stmt, ParseError> {
        let start = self.expect(TokenKind::Let, "`let`")?.span;
        if matches!(self.peek_kind(), TokenKind::Ident(_))
            && matches!(self.peek_next_kind(), TokenKind::LBrace)
        {
            let (record, _) = self.expect_ident("record name")?;
            self.expect(TokenKind::LBrace, "`{`")?;
            let mut fields = Vec::new();
            while !matches!(self.peek_kind(), TokenKind::RBrace | TokenKind::Eof) {
                let (fnm, _) = self.expect_ident("field name")?;
                fields.push(fnm);
                if matches!(self.peek_kind(), TokenKind::Comma) {
                    self.bump();
                } else {
                    break;
                }
            }
            self.expect(TokenKind::RBrace, "`}`")?;
            self.expect(TokenKind::Eq, "`=`")?;
            let value = self.parse_expr()?;
            let end = self.expect(TokenKind::Semi, "`;`")?.span;
            return Ok(Stmt::Unpack {
                record,
                fields,
                value,
                span: start.join(end),
            });
        }
        let is_mut = if matches!(self.peek_kind(), TokenKind::Mut) {
            self.bump();
            true
        } else {
            false
        };
        let (name, _) = self.expect_ident("variable name")?;
        let ty = if matches!(self.peek_kind(), TokenKind::Colon) {
            self.bump();
            Some(self.parse_type()?)
        } else {
            None
        };
        self.expect(TokenKind::Eq, "`=`")?;
        let value = self.parse_expr()?;
        let end = self.expect(TokenKind::Semi, "`;`")?.span;
        Ok(Stmt::Let {
            name,
            is_mut,
            ty,
            value,
            span: start.join(end),
        })
    }

    fn parse_if(&mut self) -> Result<Stmt, ParseError> {
        let start = self.expect(TokenKind::If, "`if`")?.span;
        let cond = self.parse_expr()?;
        let then_blk = self.parse_block()?;
        let mut end = then_blk.span;
        let else_blk = if matches!(self.peek_kind(), TokenKind::Else) {
            self.bump();
            if matches!(self.peek_kind(), TokenKind::If) {
                let nested = self.parse_if()?;
                end = nested.span();
                Some(Block {
                    stmts: vec![nested],
                    tail: None,
                    span: end,
                })
            } else {
                let blk = self.parse_block()?;
                end = blk.span;
                Some(blk)
            }
        } else {
            None
        };
        Ok(Stmt::If {
            cond,
            then_blk,
            else_blk,
            span: start.join(end),
        })
    }

    fn parse_while(&mut self) -> Result<Stmt, ParseError> {
        let start = self.expect(TokenKind::While, "`while`")?.span;
        let cond = self.parse_expr()?;
        let mut invariants = Vec::new();
        let mut decreases = None;
        loop {
            match self.peek_kind() {
                TokenKind::Invariant => {
                    self.bump();
                    self.expect(TokenKind::LBrace, "`{`")?;
                    invariants.push(self.parse_expr()?);
                    self.expect(TokenKind::RBrace, "`}`")?;
                }
                TokenKind::Decreases => {
                    self.bump();
                    self.expect(TokenKind::LBrace, "`{`")?;
                    decreases = Some(self.parse_expr()?);
                    self.expect(TokenKind::RBrace, "`}`")?;
                }
                _ => break,
            }
        }
        let body = self.parse_block()?;
        let end = body.span;
        Ok(Stmt::While {
            cond,
            invariants,
            decreases,
            body,
            span: start.join(end),
        })
    }

    fn parse_return(&mut self) -> Result<Stmt, ParseError> {
        let start = self.expect(TokenKind::Return, "`return`")?.span;
        let value = if matches!(self.peek_kind(), TokenKind::Semi) {
            None
        } else {
            Some(self.parse_expr()?)
        };
        let end = self.expect(TokenKind::Semi, "`;`")?.span;
        Ok(Stmt::Return {
            value,
            span: start.join(end),
        })
    }

    pub fn parse_expr(&mut self) -> Result<Expr, ParseError> {
        self.parse_implies()
    }

    fn parse_implies(&mut self) -> Result<Expr, ParseError> {
        let left = self.parse_or()?;
        if matches!(self.peek_kind(), TokenKind::Implies) {
            self.bump();
            let right = self.parse_implies()?;
            let span = left.span.join(right.span);
            Ok(Expr {
                kind: ExprKind::Binary {
                    op: BinOp::Implies,
                    left: Box::new(left),
                    right: Box::new(right),
                },
                span,
            })
        } else {
            Ok(left)
        }
    }

    fn parse_or(&mut self) -> Result<Expr, ParseError> {
        let mut left = self.parse_and()?;
        while matches!(self.peek_kind(), TokenKind::OrOr) {
            self.bump();
            let right = self.parse_and()?;
            let span = left.span.join(right.span);
            left = Expr {
                kind: ExprKind::Binary {
                    op: BinOp::Or,
                    left: Box::new(left),
                    right: Box::new(right),
                },
                span,
            };
        }
        Ok(left)
    }

    fn parse_and(&mut self) -> Result<Expr, ParseError> {
        let mut left = self.parse_cmp()?;
        while matches!(self.peek_kind(), TokenKind::AndAnd) {
            self.bump();
            let right = self.parse_cmp()?;
            let span = left.span.join(right.span);
            left = Expr {
                kind: ExprKind::Binary {
                    op: BinOp::And,
                    left: Box::new(left),
                    right: Box::new(right),
                },
                span,
            };
        }
        Ok(left)
    }

    fn parse_cmp(&mut self) -> Result<Expr, ParseError> {
        let mut left = self.parse_bitor()?;
        loop {
            let op = match self.peek_kind() {
                TokenKind::EqEq => BinOp::Eq,
                TokenKind::Ne => BinOp::Ne,
                TokenKind::Lt => BinOp::Lt,
                TokenKind::Le => BinOp::Le,
                TokenKind::Gt => BinOp::Gt,
                TokenKind::Ge => BinOp::Ge,
                _ => break,
            };
            self.bump();
            let right = self.parse_bitor()?;
            let span = left.span.join(right.span);
            left = Expr {
                kind: ExprKind::Binary {
                    op,
                    left: Box::new(left),
                    right: Box::new(right),
                },
                span,
            };
        }
        Ok(left)
    }

    fn parse_bitor(&mut self) -> Result<Expr, ParseError> {
        let mut left = self.parse_bitxor()?;
        while matches!(self.peek_kind(), TokenKind::Pipe) {
            self.bump();
            let right = self.parse_bitxor()?;
            let span = left.span.join(right.span);
            left = Expr {
                kind: ExprKind::Binary {
                    op: BinOp::BitOr,
                    left: Box::new(left),
                    right: Box::new(right),
                },
                span,
            };
        }
        Ok(left)
    }

    fn parse_bitxor(&mut self) -> Result<Expr, ParseError> {
        let mut left = self.parse_bitand()?;
        while matches!(self.peek_kind(), TokenKind::Caret) {
            self.bump();
            let right = self.parse_bitand()?;
            let span = left.span.join(right.span);
            left = Expr {
                kind: ExprKind::Binary {
                    op: BinOp::BitXor,
                    left: Box::new(left),
                    right: Box::new(right),
                },
                span,
            };
        }
        Ok(left)
    }

    fn parse_bitand(&mut self) -> Result<Expr, ParseError> {
        let mut left = self.parse_shift()?;
        while matches!(self.peek_kind(), TokenKind::Amp) {
            self.bump();
            let right = self.parse_shift()?;
            let span = left.span.join(right.span);
            left = Expr {
                kind: ExprKind::Binary {
                    op: BinOp::BitAnd,
                    left: Box::new(left),
                    right: Box::new(right),
                },
                span,
            };
        }
        Ok(left)
    }

    fn parse_shift(&mut self) -> Result<Expr, ParseError> {
        let mut left = self.parse_add()?;
        loop {
            let op = match self.peek_kind() {
                TokenKind::Shl => BinOp::Shl,
                TokenKind::Shr => BinOp::Shr,
                _ => break,
            };
            self.bump();
            let right = self.parse_add()?;
            let span = left.span.join(right.span);
            left = Expr {
                kind: ExprKind::Binary {
                    op,
                    left: Box::new(left),
                    right: Box::new(right),
                },
                span,
            };
        }
        Ok(left)
    }

    fn parse_add(&mut self) -> Result<Expr, ParseError> {
        let mut left = self.parse_mul()?;
        loop {
            let op = match self.peek_kind() {
                TokenKind::Plus => BinOp::Add,
                TokenKind::Minus => BinOp::Sub,
                _ => break,
            };
            self.bump();
            let right = self.parse_mul()?;
            let span = left.span.join(right.span);
            left = Expr {
                kind: ExprKind::Binary {
                    op,
                    left: Box::new(left),
                    right: Box::new(right),
                },
                span,
            };
        }
        Ok(left)
    }

    fn parse_mul(&mut self) -> Result<Expr, ParseError> {
        let mut left = self.parse_cast()?;
        loop {
            let op = match self.peek_kind() {
                TokenKind::Star => BinOp::Mul,
                TokenKind::Slash => BinOp::Div,
                TokenKind::Percent => BinOp::Rem,
                _ => break,
            };
            self.bump();
            let right = self.parse_cast()?;
            let span = left.span.join(right.span);
            left = Expr {
                kind: ExprKind::Binary {
                    op,
                    left: Box::new(left),
                    right: Box::new(right),
                },
                span,
            };
        }
        Ok(left)
    }

    fn parse_cast(&mut self) -> Result<Expr, ParseError> {
        let mut expr = self.parse_unary()?;
        while matches!(self.peek_kind(), TokenKind::As) {
            self.bump();
            let ty = self.parse_type()?;
            let sp = expr.span.join(self.peek().span);
            expr = Expr {
                kind: ExprKind::Cast {
                    expr: Box::new(expr),
                    ty,
                },
                span: sp,
            };
        }
        Ok(expr)
    }

    fn parse_unary(&mut self) -> Result<Expr, ParseError> {
        match self.peek_kind() {
            TokenKind::Bang => {
                let start = self.bump().span;
                let expr = self.parse_unary()?;
                let sp = start.join(expr.span);
                Ok(Expr {
                    kind: ExprKind::Unary {
                        op: UnOp::Not,
                        expr: Box::new(expr),
                    },
                    span: sp,
                })
            }
            TokenKind::Minus => {
                let start = self.bump().span;
                let expr = self.parse_unary()?;
                let sp = start.join(expr.span);
                Ok(Expr {
                    kind: ExprKind::Unary {
                        op: UnOp::Neg,
                        expr: Box::new(expr),
                    },
                    span: sp,
                })
            }
            TokenKind::Amp => {
                let start = self.bump().span;
                let expr = self.parse_unary()?;
                let sp = start.join(expr.span);
                Ok(Expr {
                    kind: ExprKind::Borrow {
                        expr: Box::new(expr),
                    },
                    span: sp,
                })
            }
            _ => self.parse_postfix(),
        }
    }

    fn parse_postfix(&mut self) -> Result<Expr, ParseError> {
        let mut expr = self.parse_primary()?;
        loop {
            match self.peek_kind() {
                TokenKind::LBracket => {
                    self.bump();
                    let index = self.parse_expr()?;
                    let end = self.expect(TokenKind::RBracket, "`]`")?.span;
                    let span = expr.span.join(end);
                    expr = Expr {
                        kind: ExprKind::Index {
                            base: Box::new(expr),
                            index: Box::new(index),
                        },
                        span,
                    };
                }
                TokenKind::Dot => {
                    self.bump();
                    let (field, fspan) = self.expect_ident("field or method name")?;
                    if matches!(self.peek_kind(), TokenKind::LParen) {
                        let (args, rspan) = self.parse_arg_list()?;
                        let span = expr.span.join(rspan);
                        expr = Expr {
                            kind: ExprKind::MethodCall {
                                receiver: Box::new(expr),
                                method: field,
                                args,
                            },
                            span,
                        };
                    } else {
                        let span = expr.span.join(fspan);
                        expr = Expr {
                            kind: ExprKind::Field {
                                base: Box::new(expr),
                                field,
                            },
                            span,
                        };
                    }
                }
                _ => break,
            }
        }
        Ok(expr)
    }

    fn parse_arg_list(&mut self) -> Result<(Vec<Expr>, Span), ParseError> {
        self.expect(TokenKind::LParen, "`(`")?;
        let mut args = Vec::new();
        while !matches!(self.peek_kind(), TokenKind::RParen | TokenKind::Eof) {
            args.push(self.parse_expr()?);
            if matches!(self.peek_kind(), TokenKind::Comma) {
                self.bump();
            } else {
                break;
            }
        }
        let end = self.expect(TokenKind::RParen, "`)`")?.span;
        Ok((args, end))
    }

    fn parse_primary(&mut self) -> Result<Expr, ParseError> {
        let tok = self.bump();
        let span = tok.span;
        match tok.kind {
            TokenKind::IntLit(v) => Ok(Expr {
                kind: ExprKind::Int(v),
                span,
            }),
            TokenKind::True => Ok(Expr {
                kind: ExprKind::Bool(true),
                span,
            }),
            TokenKind::False => Ok(Expr {
                kind: ExprKind::Bool(false),
                span,
            }),
            TokenKind::ByteStr(bytes) => Ok(Expr {
                kind: ExprKind::ByteStr(bytes),
                span,
            }),
            TokenKind::LParen => {
                let inner = self.parse_expr()?;
                self.expect(TokenKind::RParen, "`)`")?;
                Ok(inner)
            }
            TokenKind::LBracket => {
                let mut elems = Vec::new();
                if !matches!(self.peek_kind(), TokenKind::RBracket) {
                    let first = self.parse_expr()?;
                    if matches!(self.peek_kind(), TokenKind::Semi) {
                        self.bump();
                        let count = match self.bump().kind {
                            TokenKind::IntLit(n) if n >= 0 => n as usize,
                            other => {
                                return Err(ParseError {
                                    message: format!("expected array repeat count, found `{other:?}`"),
                                    span,
                                })
                            }
                        };
                        let end = self.expect(TokenKind::RBracket, "`]`")?.span;
                        return Ok(Expr {
                            kind: ExprKind::ArrayRepeat {
                                val: Box::new(first),
                                count,
                            },
                            span: span.join(end),
                        });
                    }
                    elems.push(first);
                    while matches!(self.peek_kind(), TokenKind::Comma) {
                        self.bump();
                        if matches!(self.peek_kind(), TokenKind::RBracket) {
                            break;
                        }
                        elems.push(self.parse_expr()?);
                    }
                }
                let end = self.expect(TokenKind::RBracket, "`]`")?.span;
                Ok(Expr {
                    kind: ExprKind::ArrayLit(elems),
                    span: span.join(end),
                })
            }
            TokenKind::Ident(name) => {
                if name == "old" && matches!(self.peek_kind(), TokenKind::LParen) {
                    self.bump();
                    let inner = self.parse_expr()?;
                    let end = self.expect(TokenKind::RParen, "`)`")?.span;
                    return Ok(Expr {
                        kind: ExprKind::Old(Box::new(inner)),
                        span: span.join(end),
                    });
                }
                if matches!(self.peek_kind(), TokenKind::LParen) {
                    let (args, end) = self.parse_arg_list()?;
                    return Ok(Expr {
                        kind: ExprKind::Call { callee: name, args },
                        span: span.join(end),
                    });
                }
                // Record literal `RecordName { field: expr, ... }` — only when `{ ident : ... }`
                if matches!(self.peek_kind(), TokenKind::LBrace)
                    && matches!(self.peek_next_kind(), TokenKind::Ident(_))
                    && name.chars().next().is_some_and(|c| c.is_ascii_uppercase())
                {
                    self.bump();
                    let mut fields = Vec::new();
                    while !matches!(self.peek_kind(), TokenKind::RBrace | TokenKind::Eof) {
                        let (fname, _) = self.expect_ident("record field")?;
                        self.expect(TokenKind::Colon, "`:`")?;
                        let fval = self.parse_expr()?;
                        fields.push((fname, fval));
                        if matches!(self.peek_kind(), TokenKind::Comma) {
                            self.bump();
                        } else {
                            break;
                        }
                    }
                    let end = self.expect(TokenKind::RBrace, "`}`")?.span;
                    return Ok(Expr {
                        kind: ExprKind::RecordLit { name, fields },
                        span: span.join(end),
                    });
                }
                Ok(Expr {
                    kind: ExprKind::Ident(name),
                    span,
                })
            }
            other => Err(ParseError {
                message: format!("unexpected token `{other:?}` in expression"),
                span,
            }),
        }
    }
}

impl Stmt {
    pub fn span(&self) -> Span {
        match self {
            Stmt::Let { span, .. }
            | Stmt::Unpack { span, .. }
            | Stmt::Assign { span, .. }
            | Stmt::If { span, .. }
            | Stmt::While { span, .. }
            | Stmt::Return { span, .. }
            | Stmt::Assert { span, .. }
            | Stmt::Expr { span, .. } => *span,
        }
    }
}
