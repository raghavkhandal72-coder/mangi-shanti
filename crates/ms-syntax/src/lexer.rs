use crate::token::{lookup_keyword, Span, Token, TokenKind};

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LexError {
    pub message: String,
    pub span: Span,
}

pub fn tokenize(src: &str) -> Result<Vec<Token>, Vec<LexError>> {
    let bytes = src.as_bytes();
    let mut tokens = Vec::new();
    let mut errors = Vec::new();
    let mut i = 0usize;
    let mut line = 1usize;
    let mut col = 1usize;

    let advance = |idx: &mut usize, ln: &mut usize, cl: &mut usize| {
        if *idx < bytes.len() {
            if bytes[*idx] == b'\n' {
                *ln += 1;
                *cl = 1;
            } else {
                *cl += 1;
            }
            *idx += 1;
        }
    };

    while i < bytes.len() {
        let b = bytes[i];

        // Whitespace
        if b.is_ascii_whitespace() {
            advance(&mut i, &mut line, &mut col);
            continue;
        }

        // Line comments `//`
        if b == b'/' && i + 1 < bytes.len() && bytes[i + 1] == b'/' {
            while i < bytes.len() && bytes[i] != b'\n' {
                advance(&mut i, &mut line, &mut col);
            }
            continue;
        }

        // Block comments `/* ... */` (nested)
        if b == b'/' && i + 1 < bytes.len() && bytes[i + 1] == b'*' {
            let start_span = Span { start: i, end: i + 2, line, col };
            let mut depth = 1usize;
            advance(&mut i, &mut line, &mut col);
            advance(&mut i, &mut line, &mut col);
            while i < bytes.len() && depth > 0 {
                if bytes[i] == b'/' && i + 1 < bytes.len() && bytes[i + 1] == b'*' {
                    depth += 1;
                    advance(&mut i, &mut line, &mut col);
                    advance(&mut i, &mut line, &mut col);
                } else if bytes[i] == b'*' && i + 1 < bytes.len() && bytes[i + 1] == b'/' {
                    depth -= 1;
                    advance(&mut i, &mut line, &mut col);
                    advance(&mut i, &mut line, &mut col);
                } else {
                    advance(&mut i, &mut line, &mut col);
                }
            }
            if depth > 0 {
                errors.push(LexError {
                    message: "unterminated block comment".into(),
                    span: start_span,
                });
            }
            continue;
        }

        let start = i;
        let start_line = line;
        let start_col = col;

        // Attributes `@total`, `@never_panics`, `@test`
        if b == b'@' {
            advance(&mut i, &mut line, &mut col);
            let name_start = i;
            while i < bytes.len() && (bytes[i].is_ascii_alphanumeric() || bytes[i] == b'_') {
                advance(&mut i, &mut line, &mut col);
            }
            let attr = &src[name_start..i];
            let span = Span { start, end: i, line: start_line, col: start_col };
            match attr {
                "total" => tokens.push(Token { kind: TokenKind::AtTotal, span }),
                "never_panics" => tokens.push(Token { kind: TokenKind::AtNeverPanics, span }),
                "test" => tokens.push(Token { kind: TokenKind::AtTest, span }),
                _ => errors.push(LexError {
                    message: format!("unknown attribute `@{attr}`"),
                    span,
                }),
            }
            continue;
        }

        // Byte literal `b'x'` or byte-string `b"..."`
        if b == b'b' && i + 1 < bytes.len() && (bytes[i + 1] == b'\'' || bytes[i + 1] == b'"') {
            advance(&mut i, &mut line, &mut col);
            let quote = bytes[i];
            advance(&mut i, &mut line, &mut col);
            if quote == b'\'' {
                let byte_val = if i < bytes.len() && bytes[i] == b'\\' {
                    advance(&mut i, &mut line, &mut col);
                    if i >= bytes.len() {
                        errors.push(LexError {
                            message: "unterminated byte literal".into(),
                            span: Span { start, end: i, line: start_line, col: start_col },
                        });
                        continue;
                    }
                    decode_byte_escape(bytes, &mut i, &mut line, &mut col, b'\'')
                } else if i < bytes.len() {
                    let ch = bytes[i];
                    advance(&mut i, &mut line, &mut col);
                    ch
                } else {
                    0
                };
                if i < bytes.len() && bytes[i] == b'\'' {
                    advance(&mut i, &mut line, &mut col);
                    tokens.push(Token {
                        kind: TokenKind::IntLit(byte_val as i128),
                        span: Span { start, end: i, line: start_line, col: start_col },
                    });
                } else {
                    errors.push(LexError {
                        message: "expected closing `'` in byte literal".into(),
                        span: Span { start, end: i, line: start_line, col: start_col },
                    });
                }
            } else {
                let mut data = Vec::new();
                while i < bytes.len() && bytes[i] != b'"' {
                    if bytes[i] == b'\\' {
                        advance(&mut i, &mut line, &mut col);
                        if i < bytes.len() {
                            data.push(decode_byte_escape(bytes, &mut i, &mut line, &mut col, b'"'));
                        }
                    } else {
                        data.push(bytes[i]);
                        advance(&mut i, &mut line, &mut col);
                    }
                }
                if i < bytes.len() && bytes[i] == b'"' {
                    advance(&mut i, &mut line, &mut col);
                    tokens.push(Token {
                        kind: TokenKind::ByteStr(data),
                        span: Span { start, end: i, line: start_line, col: start_col },
                    });
                } else {
                    errors.push(LexError {
                        message: "unterminated byte string".into(),
                        span: Span { start, end: i, line: start_line, col: start_col },
                    });
                }
            }
            continue;
        }

        // String literal `"..."`
        if b == b'"' {
            advance(&mut i, &mut line, &mut col);
            let mut out = String::new();
            while i < bytes.len() && bytes[i] != b'"' {
                if bytes[i] == b'\\' {
                    advance(&mut i, &mut line, &mut col);
                    if i < bytes.len() {
                        let ch = match bytes[i] {
                            b'n' => '\n',
                            b'r' => '\r',
                            b't' => '\t',
                            b'\\' => '\\',
                            b'"' => '"',
                            other => other as char,
                        };
                        out.push(ch);
                        advance(&mut i, &mut line, &mut col);
                    }
                } else {
                    let ch = src[i..].chars().next().unwrap();
                    out.push(ch);
                    for _ in 0..ch.len_utf8() {
                        advance(&mut i, &mut line, &mut col);
                    }
                }
            }
            if i < bytes.len() && bytes[i] == b'"' {
                advance(&mut i, &mut line, &mut col);
                tokens.push(Token {
                    kind: TokenKind::StrLit(out),
                    span: Span { start, end: i, line: start_line, col: start_col },
                });
            } else {
                errors.push(LexError {
                    message: "unterminated string literal".into(),
                    span: Span { start, end: i, line: start_line, col: start_col },
                });
            }
            continue;
        }

        // Identifiers / keywords
        if b.is_ascii_alphabetic() || b == b'_' {
            while i < bytes.len() && (bytes[i].is_ascii_alphanumeric() || bytes[i] == b'_') {
                advance(&mut i, &mut line, &mut col);
            }
            let word = &src[start..i];
            let kind = lookup_keyword(word).unwrap_or_else(|| TokenKind::Ident(word.to_string()));
            tokens.push(Token {
                kind,
                span: Span { start, end: i, line: start_line, col: start_col },
            });
            continue;
        }

        // Numbers (decimal, hex `0x`, binary `0b`)
        if b.is_ascii_digit() {
            while i < bytes.len() && (bytes[i].is_ascii_alphanumeric() || bytes[i] == b'_') {
                advance(&mut i, &mut line, &mut col);
            }
            let raw = src[start..i].replace('_', "");
            let parsed = if let Some(hex) = raw.strip_prefix("0x").or_else(|| raw.strip_prefix("0X")) {
                i128::from_str_radix(hex, 16)
            } else if let Some(bin) = raw.strip_prefix("0b").or_else(|| raw.strip_prefix("0B")) {
                i128::from_str_radix(bin, 2)
            } else {
                raw.parse::<i128>()
            };
            let span = Span { start, end: i, line: start_line, col: start_col };
            match parsed {
                Ok(v) => tokens.push(Token { kind: TokenKind::IntLit(v), span }),
                Err(_) => errors.push(LexError {
                    message: format!("invalid integer literal `{}`", &src[start..i]),
                    span,
                }),
            }
            continue;
        }

        // Multi-char operators
        let rest = &src[i..];
        let multi: Option<(&str, TokenKind)> = if rest.starts_with("==>") {
            Some(("==>", TokenKind::Implies))
        } else if rest.starts_with("==") {
            Some(("==", TokenKind::EqEq))
        } else if rest.starts_with("!=") {
            Some(("!=", TokenKind::Ne))
        } else if rest.starts_with("<=") {
            Some(("<=", TokenKind::Le))
        } else if rest.starts_with(">=") {
            Some((">=", TokenKind::Ge))
        } else if rest.starts_with("<<") {
            Some(("<<", TokenKind::Shl))
        } else if rest.starts_with(">>") {
            Some((">>", TokenKind::Shr))
        } else if rest.starts_with("&&") {
            Some(("&&", TokenKind::AndAnd))
        } else if rest.starts_with("||") {
            Some(("||", TokenKind::OrOr))
        } else if rest.starts_with("->") {
            Some(("->", TokenKind::Arrow))
        } else if rest.starts_with("..") {
            Some(("..", TokenKind::DotDot))
        } else if rest.starts_with("+=") {
            Some(("+=", TokenKind::PlusEq))
        } else if rest.starts_with("-=") {
            Some(("-=", TokenKind::MinusEq))
        } else {
            None
        };

        if let Some((pat, kind)) = multi {
            for _ in 0..pat.len() {
                advance(&mut i, &mut line, &mut col);
            }
            tokens.push(Token {
                kind,
                span: Span { start, end: i, line: start_line, col: start_col },
            });
            continue;
        }

        // Single-char punctuation
        let single = match b {
            b'(' => Some(TokenKind::LParen),
            b')' => Some(TokenKind::RParen),
            b'{' => Some(TokenKind::LBrace),
            b'}' => Some(TokenKind::RBrace),
            b'[' => Some(TokenKind::LBracket),
            b']' => Some(TokenKind::RBracket),
            b',' => Some(TokenKind::Comma),
            b':' => Some(TokenKind::Colon),
            b';' => Some(TokenKind::Semi),
            b'.' => Some(TokenKind::Dot),
            b'!' => Some(TokenKind::Bang),
            b'+' => Some(TokenKind::Plus),
            b'-' => Some(TokenKind::Minus),
            b'*' => Some(TokenKind::Star),
            b'/' => Some(TokenKind::Slash),
            b'%' => Some(TokenKind::Percent),
            b'&' => Some(TokenKind::Amp),
            b'|' => Some(TokenKind::Pipe),
            b'^' => Some(TokenKind::Caret),
            b'<' => Some(TokenKind::Lt),
            b'>' => Some(TokenKind::Gt),
            b'=' => Some(TokenKind::Eq),
            _ => None,
        };
        advance(&mut i, &mut line, &mut col);
        let span = Span { start, end: i, line: start_line, col: start_col };
        if let Some(kind) = single {
            tokens.push(Token { kind, span });
        } else {
            errors.push(LexError {
                message: format!("unexpected byte `{}`", b as char),
                span,
            });
        }
    }

    tokens.push(Token {
        kind: TokenKind::Eof,
        span: Span { start: i, end: i, line, col },
    });

    if errors.is_empty() {
        Ok(tokens)
    } else {
        Err(errors)
    }
}

fn adv_byte(bytes: &[u8], idx: &mut usize, line: &mut usize, col: &mut usize) {
    if *idx < bytes.len() {
        if bytes[*idx] == b'\n' {
            *line += 1;
            *col = 1;
        } else {
            *col += 1;
        }
        *idx += 1;
    }
}

fn decode_byte_escape(
    bytes: &[u8],
    idx: &mut usize,
    line: &mut usize,
    col: &mut usize,
    _quote: u8,
) -> u8 {
    let ch = bytes[*idx];
    if ch == b'x' && *idx + 2 < bytes.len() {
        let h1 = bytes[*idx + 1] as char;
        let h2 = bytes[*idx + 2] as char;
        if let (Some(d1), Some(d2)) = (h1.to_digit(16), h2.to_digit(16)) {
            adv_byte(bytes, idx, line, col);
            adv_byte(bytes, idx, line, col);
            adv_byte(bytes, idx, line, col);
            return ((d1 << 4) | d2) as u8;
        }
    }
    let out = match ch {
        b'n' => b'\n',
        b'r' => b'\r',
        b't' => b'\t',
        b'0' => 0,
        b'\\' => b'\\',
        b'\'' => b'\'',
        b'"' => b'"',
        other => other,
    };
    adv_byte(bytes, idx, line, col);
    out
}
