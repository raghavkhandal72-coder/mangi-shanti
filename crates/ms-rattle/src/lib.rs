pub mod c_emit;
pub mod emit;
pub mod fuzz_emit;

pub use c_emit::{emit_c99_bundle, CBundle};
pub use emit::{emit_rattle_crate, write_bundle_to_dir, RattleBundle};
pub use fuzz_emit::{emit_fuzz_bundle, FuzzBundle};

use std::collections::BTreeMap;
use std::fs;
use std::path::Path;

pub fn write_files_map(files: &BTreeMap<String, String>, out_dir: &Path) -> std::io::Result<()> {
    for (rel, content) in files {
        let full = out_dir.join(rel);
        if let Some(parent) = full.parent() {
            fs::create_dir_all(parent)?;
        }
        fs::write(full, content)?;
    }
    Ok(())
}

pub fn write_c_bundle_to_dir(bundle: &CBundle, out_dir: &Path) -> std::io::Result<()> {
    write_files_map(&bundle.files, out_dir)
}

pub fn write_fuzz_bundle_to_dir(bundle: &FuzzBundle, out_dir: &Path) -> std::io::Result<()> {
    write_files_map(&bundle.text_files, out_dir)?;
    for (rel, bytes) in &bundle.bin_files {
        let full = out_dir.join(rel);
        if let Some(parent) = full.parent() {
            fs::create_dir_all(parent)?;
        }
        fs::write(full, bytes)?;
    }
    Ok(())
}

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

    #[test]
    fn emits_c99_bundle_for_verified_program() {
        let src = r#"
            @total @never_panics
            pub fn inc(x: u8) -> u8
                requires { x < 255 }
                ensures { result == x + 1 }
            { x + 1 }
            @test check_inc {
                assert!(inc(41) == 42);
            }
        "#;
        let checked = check_program(&parse_program(src).unwrap()).unwrap();
        let c_bundle = emit_c99_bundle(&checked, "inc_demo");
        assert!(c_bundle.files.contains_key("inc_demo.h"));
        assert!(c_bundle.files.contains_key("inc_demo.c"));
        assert!(c_bundle.files.contains_key("inc_demo_test.c"));
        assert!(c_bundle.files.contains_key("Makefile"));
        assert!(c_bundle.files["inc_demo.c"].contains("uint8_t inc(uint8_t x)"));
        assert!(c_bundle.files["inc_demo_test.c"].contains("MS_CHECK"));

        let kw_src = r#"
            @total @never_panics
            pub fn f(short: u64) -> u64 { short + 1 }
        "#;
        let kw_bundle = emit_c99_bundle(&check_program(&parse_program(kw_src).unwrap()).unwrap(), "kw_mod");
        assert!(kw_bundle.files["kw_mod.c"].contains("ms_kw_short"));

        let fuzz_bundle = emit_fuzz_bundle(&checked, "inc_demo");
        assert!(fuzz_bundle.text_files.contains_key("inc_demo_fuzz.c"));
        assert!(fuzz_bundle.text_files.contains_key("Makefile.fuzz"));
        assert!(fuzz_bundle.bin_files.contains_key("corpus/seed_00.bin"));
        assert!(fuzz_bundle.text_files["inc_demo_fuzz.c"].contains("LLVMFuzzerTestOneInput"));
    }
}
