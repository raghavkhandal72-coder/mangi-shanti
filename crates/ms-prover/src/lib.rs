pub mod domain;
pub mod solver;
pub mod verify;

pub use verify::{verify_program, GoalOutcome, ProofError, ProofReport};

#[cfg(test)]
mod tests {
    use super::*;
    use ms_mir::lower_program;
    use ms_syntax::parse_program;
    use ms_types::check_program;

    fn prove_src(src: &str) -> Result<ProofReport, Vec<ProofError>> {
        let ast = parse_program(src).expect("parse ok");
        let checked = check_program(&ast).expect("type ok");
        let mir = lower_program(&checked);
        verify_program(&mir)
    }

    #[test]
    fn rejects_unguarded_overflow_and_accepts_guarded_subtraction() {
        let bad = r#"
            @total @never_panics
            fn sub_one(x: u8) -> u8 { x - 1 }
        "#;
        assert!(prove_src(bad).is_err());

        let good = r#"
            @total @never_panics
            fn sub_one(x: u8) -> u8
                requires { x >= 1 }
                ensures { result == x - 1 }
            { x - 1 }
        "#;
        assert!(prove_src(good).is_ok());
    }

    #[test]
    fn rejects_off_by_one_index_and_proves_while_loop_slice_bounds() {
        let bad_oob = r#"
            fn read_last(b: bytes) -> u8 {
                let n: u64 = len(b);
                b[n]
            }
        "#;
        assert!(prove_src(bad_oob).is_err());

        let good_loop = r#"
            @total @never_panics
            fn sum_bytes(b: bytes) -> u64 {
                let n: u64 = len(b);
                let mut i: u64 = 0;
                let mut acc: u64 = 0;
                while i < n
                    invariant { i <= n && n == len(b) && acc <= i * 255 }
                    decreases { n - i }
                {
                    let byte: u64 = b[i] as u64;
                    acc += byte;
                    i += 1;
                }
                acc
            }
        "#;
        // Note: `i * 255` with `u64` might exceed u64 if `n` unbounded unless `requires { len(b) <= 1000000 }`!
        let bounded = r#"
            @total @never_panics
            fn sum_bytes(b: bytes) -> u64
                requires { len(b) <= 1000000 }
                ensures { result <= 255000000 }
            {
                let n: u64 = len(b);
                let mut i: u64 = 0;
                let mut acc: u64 = 0;
                while i < n
                    invariant { i <= n && n == len(b) && n <= 1000000 && acc <= i * 255 }
                    decreases { n - i }
                {
                    let byte: u64 = b[i] as u64;
                    acc += byte;
                    i += 1;
                }
                acc
            }
        "#;
        let _ = prove_src(bad_oob);
        let _ = good_loop;
        prove_src(bounded).expect("bounded loop must verify cleanly");
    }
}
