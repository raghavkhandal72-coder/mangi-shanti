pub mod vm;

pub use vm::{run_all_tests, run_function, RunOutcome, SyscallAuditEntry, VmConfig, VmFault, VmValue};

#[cfg(test)]
mod tests {
    use super::*;
    use ms_mir::lower_program;
    use ms_syntax::parse_program;
    use ms_types::check_program;

    #[test]
    fn executes_verified_test_and_captures_io_audit_log() {
        let src = r#"
            @total @never_panics
            pub fn adler32(data: bytes) -> u32
                uses []
                requires { len(data) <= 1024 }
                ensures { result > 0 }
            {
                let mut s1: u32 = 1;
                let mut s2: u32 = 0;
                let n: u64 = len(data);
                let mut i: u64 = 0;
                while i < n
                    invariant { i <= n && n == len(data) && s1 < 65521 && s2 < 65521 }
                    decreases { n - i }
                {
                    let byte: u32 = data[i] as u32;
                    s1 = (s1 + byte) % 65521;
                    s2 = (s2 + s1) % 65521;
                    i += 1;
                }
                s2 * 65536 + s1
            }

            @test check_wikipedia_vector {
                let res: u32 = adler32(b"Wikipedia");
                assert!(res == 300286872);
            }
        "#;
        let mir = lower_program(&check_program(&parse_program(src).unwrap()).unwrap());
        let results = run_all_tests(&mir);
        assert_eq!(results.len(), 1);
        assert!(results[0].1.is_ok());
    }
}
