pub mod ir;
pub mod lower;

pub use ir::*;
pub use lower::lower_program;

#[cfg(test)]
mod tests {
    use super::*;
    use ms_syntax::parse_program;
    use ms_types::check_program;

    #[test]
    fn lowers_loops_slices_and_method_push_to_mir() {
        let src = r#"
            @total
            fn collect_zeros(n: u64) -> buf
                requires { n <= 16 }
                ensures { len(result) == n }
            {
                let mut out: buf = buf_new();
                let mut i: u64 = 0;
                while i < n
                    invariant { i <= n && len(out) == i }
                    decreases { n - i }
                {
                    out.push(0);
                    i += 1;
                }
                out
            }
        "#;
        let prog = parse_program(src).unwrap();
        let checked = check_program(&prog).unwrap();
        let mir = lower_program(&checked);
        let f = mir.find_fn("collect_zeros").unwrap();
        assert!(f.is_total);
        assert!(matches!(f.body.stmts[2], MirStmt::While { .. }));
    }
}
