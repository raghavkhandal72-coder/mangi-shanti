pub mod checker;
pub mod types;

pub use checker::check_program;
pub use types::*;

#[cfg(test)]
mod tests {
    use super::*;
    use ms_syntax::parse_program;

    #[test]
    fn rejects_use_after_move_and_branch_partial_move() {
        let bad_move = r#"
            linear record Token { val: u64, invariant { val >= 0 } }
            fn drop_tok(t: Token) {}
            fn bad() {
                let t = Token { val: 1 };
                drop_tok(t);
                drop_tok(t);
            }
        "#;
        let prog = parse_program(bad_move).unwrap();
        let errs = check_program(&prog).unwrap_err();
        assert!(errs.iter().any(|e| e.message.contains("already moved")));

        let bad_branch = r#"
            linear record Token { val: u64, invariant { val >= 0 } }
            fn drop_tok(t: Token) {}
            fn bad(flag: bool) {
                let t = Token { val: 1 };
                if flag {
                    drop_tok(t);
                }
            }
        "#;
        let prog2 = parse_program(bad_branch).unwrap();
        let errs2 = check_program(&prog2).unwrap_err();
        assert!(errs2
            .iter()
            .any(|e| e.message.contains("consumed on one branch") || e.message.contains("not consumed")));
    }

    #[test]
    fn rejects_unconsumed_linear_resource_and_capability_escalation() {
        let bad_leak = r#"
            linear record Invoice { amount: u64, invariant { amount > 0 } }
            fn bad() {
                let inv = Invoice { amount: 10 };
            }
        "#;
        let errs = check_program(&parse_program(bad_leak).unwrap()).unwrap_err();
        assert!(errs.iter().any(|e| e.message.contains("not consumed")));

        let bad_cap = r#"
            fn noisy() uses [stdout] {
                stdout_write_byte(65);
            }
            fn pure_fn() uses [] {
                noisy();
            }
        "#;
        let errs2 = check_program(&parse_program(bad_cap).unwrap()).unwrap_err();
        assert!(errs2.iter().any(|e| e.message.contains("capability violation")));
    }

    #[test]
    fn accepts_valid_linear_and_capability_program() {
        let src = r#"
            linear record CapToken { id: u64, invariant { id >= 1 } }
            fn audit_and_close(t: CapToken) uses [audit] {
                let CapToken { id } = t;
                audit_event(1, id);
            }
            fn main() uses [audit] {
                let t = CapToken { id: 7 };
                audit_and_close(t);
            }
        "#;
        let prog = parse_program(src).unwrap();
        check_program(&prog).expect("valid program should pass type & move check");
    }
}
