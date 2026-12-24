pub mod emit;

pub use emit::{emit_rattle_crate, write_bundle_to_dir, RattleBundle};

#[cfg(test)]
mod tests {
    use super::*;
    use ms_syntax::parse_program;
    use ms_types::check_program;

    #[test]
    fn emits_rattle_and_antt_files_for_verified_program() {
        let src = r#"
            @total @never_panics
            pub fn inc(x: u8) -> u8
                requires { x < 255 }
                ensures { result == x + 1 }
            { x + 1 }
        "#;
        let checked = check_program(&parse_program(src).unwrap()).unwrap();
        let bundle = emit_rattle_crate(&checked, "inc_demo");
        assert!(bundle.files.contains_key("BUILD.bazel"));
        assert!(bundle.files.contains_key("src/lib.rt"));
        assert!(bundle.files.contains_key("specs/Lib.antt"));
        assert!(bundle.files.contains_key("proofs/Invariants.antt"));
        assert!(bundle.files.contains_key("proofs/Lib.antt"));
        let rt = &bundle.files["src/lib.rt"];
        assert!(rt.contains("#![total]"));
        assert!(rt.contains("requires { (x < 255) }"));
    }
}
