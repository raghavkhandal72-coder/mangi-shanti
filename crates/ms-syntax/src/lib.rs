pub mod ast;
pub mod lexer;
pub mod parser;
pub mod token;

use ast::Program;
use lexer::{tokenize, LexError};
use parser::{ParseError, Parser};
use token::Span;

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SyntaxError {
    pub message: String,
    pub span: Span,
}

impl From<LexError> for SyntaxError {
    fn from(e: LexError) -> Self {
        Self {
            message: e.message,
            span: e.span,
        }
    }
}

impl From<ParseError> for SyntaxError {
    fn from(e: ParseError) -> Self {
        Self {
            message: e.message,
            span: e.span,
        }
    }
}

pub fn parse_program(src: &str) -> Result<Program, Vec<SyntaxError>> {
    let tokens = tokenize(src).map_err(|es| es.into_iter().map(Into::into).collect::<Vec<_>>())?;
    let mut parser = Parser::new(tokens);
    parser
        .parse_program()
        .map_err(|es| es.into_iter().map(Into::into).collect::<Vec<_>>())
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ast::{Item, Stmt};

    #[test]
    fn parses_verified_function_record_and_test() {
        let src = r#"
            linear record TokenBucket {
                tokens: u64,
                cap: u64,
                invariant { cap >= 1 && tokens <= cap }
            }

            @total
            @never_panics
            pub fn take_one(b: TokenBucket) -> TokenBucket
                uses [audit]
                requires { b.tokens >= 1 }
                ensures { result.tokens == old(b).tokens - 1 }
            {
                let mut i: u64 = 0;
                while i < 1
                    invariant { i <= 1 }
                    decreases { 1 - i }
                {
                    i += 1;
                }
                TokenBucket { tokens: b.tokens - 1, cap: b.cap }
            }

            @test bucket_ok {
                assert!(1 + 1 == 2);
            }
        "#;
        let prog = parse_program(src).expect("should parse");
        assert_eq!(prog.items.len(), 3);
        match &prog.items[0] {
            Item::Record(r) => {
                assert!(r.is_linear);
                assert_eq!(r.fields.len(), 2);
                assert_eq!(r.invariants.len(), 1);
            }
            _ => panic!("expected record"),
        }
        match &prog.items[1] {
            Item::Fn(f) => {
                assert!(f.is_total);
                assert!(f.never_panics);
                assert_eq!(f.uses, vec!["audit"]);
                assert_eq!(f.requires.len(), 1);
                assert_eq!(f.ensures.len(), 1);
                assert!(matches!(f.body.stmts[1], Stmt::While { .. }));
            }
            _ => panic!("expected fn"),
        }
    }

    #[test]
    fn reports_unterminated_comment_and_bad_syntax_spans() {
        let bad = "/* unclosed";
        let errs = parse_program(bad).unwrap_err();
        assert_eq!(errs[0].span.line, 1);

        let bad_fn = "fn foo(x: ) {}";
        let errs = parse_program(bad_fn).unwrap_err();
        assert!(!errs.is_empty());
    }
}
