use ms_mir::lower_program;
use ms_prover::verify_program;
use ms_rattle::emit_rattle_crate;
use ms_syntax::parse_program;
use ms_types::check_program;
use ms_vm::{run_all_tests, run_function, VmConfig};
use std::path::Path;

fn run_example(rel: &str) {
    let path = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../..")
        .join(rel);
    let src = std::fs::read_to_string(&path).expect("read example");
    let ast = parse_program(&src).expect("parse example");
    let checked = check_program(&ast).expect("type & linearity check");
    let mir = lower_program(&checked);
    let report = verify_program(&mir).expect("formal static verification");
    assert!(report.passed_count() > 0, "expected discharged goals in {rel}");
    for (tname, res) in run_all_tests(&mir) {
        assert!(res.is_ok(), "test `{tname}` in {rel} failed: {:?}", res.err());
    }
    let crate_name = Path::new(rel)
        .file_stem()
        .and_then(|s| s.to_str())
        .unwrap();
    let bundle = emit_rattle_crate(&checked, crate_name);
    assert!(bundle.files.contains_key("BUILD.bazel"));
}

#[test]
fn verifies_and_runs_all_flagship_examples() {
    for rel in [
        "examples/01_varint_wire.ms",
        "examples/02_integrity_crypto.ms",
        "examples/03_agent_sandbox.ms",
        "examples/04_cloud_quota.ms",
        "examples/05_aidc_tspl.ms",
        "examples/06_quic_wire.ms",
        "examples/07_mcp_policy_guard.ms",
        "examples/08_asn1_der.ms",
        "examples/09_http2_hpack.ms",
        "examples/10_utf8_dfa.ms",
        "examples/11_merkle_audit.ms",
        "examples/12_elf_phdr_bounds.ms",
        "examples/13_slice_frame_copy.ms",
        "examples/14_lora_dataset_guard.ms",
        "examples/15_gmail_mime_header.ms",
        "examples/16_maps_geo_bounds.ms",
        "examples/17_agent_killswitch_gate.ms",
        "examples/18_oauth_jwt_guard.ms",
        "examples/19_ssrf_url_guard.ms",
    ] {
        run_example(rel);
    }
}

#[test]
fn rejects_unsafe_cve_bug_classes_statically() {
    let cases = [
        ("underflow", "pub fn bad(a: u64, b: u64) -> u64 uses [] { a - b }"),
        ("oob_read", "pub fn bad(s: bytes) -> u8 uses [] requires { len(s) >= 4 } { s[4] }"),
        ("bad_shift", "pub fn bad(x: u64, s: u64) -> u64 uses [] requires { s <= 64 } { x << s }"),
        ("div_by_zero", "pub fn bad(a: u64, d: u64) -> u64 uses [] { a / d }"),
        ("spec_div_by_zero", "pub fn bad(d: u64) -> u64 uses [] requires { 1 / d == 1 } { 1 }"),
        ("mul_overflow", "pub fn bad(a: u64, b: u64) -> u64 uses [] { a * b }"),
        ("neg_min_overflow", "@never_panics pub fn bad(x: i64) -> i64 uses [] { -x }"),
        ("missing_decreases", "@total pub fn bad(n: u64) -> u64 uses [] { let mut i: u64 = n; while i > 0 invariant { true } { i -= 1; } i }"),
        ("linear_leak", "linear record T { v: u64, invariant { v <= 5 } } pub fn bad() -> u64 uses [] { let t = T { v: 1 }; 0 }"),
        ("nested_double_move", "linear record T { v: u64, invariant { v <= 5 } } record P { a: u64, invariant { a <= 5 } } pub fn mk(t: T) -> P uses [] { let T { v } = t; P { a: v } } pub fn bad() -> u64 uses [] { let t = T { v: 1 }; let x: u64 = mk(t).a; let y: u64 = mk(t).a; x + y }"),
        ("branch_mismatch", "linear record T { v: u64, invariant { v <= 5 } } pub fn drop_t(t: T) -> u64 uses [] { let T { v } = t; v } pub fn bad(f: bool) -> u64 uses [] { let t = T { v: 1 }; if f { return drop_t(t); } 0 }"),
        ("cap_smuggle", "pub fn bad() -> u64 uses [] { audit_event(1, 2); 0 }"),
        ("nested_cap_smuggle", "pub fn bad() -> u64 uses [] { len(stdin_bytes()) }"),
        ("bogus_invariant", "@total pub fn bad(n: u64) -> u64 uses [] requires { n <= 100 } { let mut i: u64 = 0; while i < n invariant { i <= 3 } decreases { n - i } { i += 1; } i }"),
    ];
    for (name, src) in cases {
        let ast = parse_program(src).expect("valid syntax for negative case");
        let res = check_program(&ast).and_then(|c| {
            let mir = lower_program(&c);
            verify_program(&mir).map_err(|_| Vec::new())
        });
        assert!(res.is_err(), "negative security test `{name}` must fail statically");
    }
}

#[test]
fn runs_sandbox_main_with_capability_audited_stdin_stdout() {
    let path = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../examples/03_agent_sandbox.ms");
    let src = std::fs::read_to_string(path).unwrap();
    let mir = lower_program(&check_program(&parse_program(&src).unwrap()).unwrap());
    let out = run_function(
        &mir,
        "main",
        vec![],
        VmConfig {
            stdin: b"Hello\x1b[31m World\n".to_vec(),
            ..VmConfig::default()
        },
    )
    .expect("sandbox main should execute cleanly");
    assert_eq!(out.stdout, b"Hello[31m World\n");
    assert_eq!(out.audit_log.len(), 2);
}

#[test]
fn cli_emits_sarif_v21_and_runs_bench() {
    use std::process::Command;

    let exe = env!("CARGO_BIN_EXE_ms-cli");
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");

    let clean = Command::new(exe)
        .args(["prove", "examples/13_slice_frame_copy.ms", "--sarif"])
        .current_dir(&root)
        .output()
        .expect("run ms-cli prove --sarif");
    assert!(clean.status.success(), "clean --sarif failed: {}", String::from_utf8_lossy(&clean.stderr));
    let clean_out = String::from_utf8_lossy(&clean.stdout);
    assert!(clean_out.contains("\"version\": \"2.1.0\""));
    assert!(clean_out.contains("\"executionSuccessful\": true"));

    let bad_path = std::env::temp_dir().join("ms_e2e_sarif_bad.ms");
    std::fs::write(&bad_path, "pub fn bad(a: u64, b: u64) -> u64 uses [] { a - b }\n").unwrap();
    let bad = Command::new(exe)
        .args(["prove", bad_path.to_str().unwrap(), "--sarif"])
        .current_dir(&root)
        .output()
        .expect("run ms-cli prove bad --sarif");
    let _ = std::fs::remove_file(&bad_path);
    assert!(!bad.status.success(), "unsafe program must fail with non-zero exit");
    let bad_out = String::from_utf8_lossy(&bad.stdout);
    assert!(bad_out.contains("\"ruleId\": \"MS-CWE-191\""), "unexpected SARIF: {bad_out}");
    assert!(bad_out.contains("\"executionSuccessful\": false"));

    let bench = Command::new(exe)
        .args(["bench", "examples/04_cloud_quota.ms", "examples/13_slice_frame_copy.ms"])
        .current_dir(&root)
        .output()
        .expect("run ms-cli bench");
    assert!(bench.status.success());
    let bench_out = String::from_utf8_lossy(&bench.stdout);
    assert!(bench_out.contains("TOTAL: 2 file(s)"), "unexpected bench: {bench_out}");

    let c_out = std::env::temp_dir().join(format!("ms_e2e_c99_{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&c_out);
    let emitc = Command::new(exe)
        .args(["emit-c", "examples/16_maps_geo_bounds.ms", "--out", c_out.to_str().unwrap(), "--name", "maps_geo"])
        .current_dir(&root)
        .output()
        .expect("run ms-cli emit-c");
    assert!(emitc.status.success(), "emit-c failed: {}", String::from_utf8_lossy(&emitc.stderr));
    assert!(c_out.join("maps_geo.h").exists());
    assert!(c_out.join("maps_geo.c").exists());
    assert!(c_out.join("maps_geo_test.c").exists());
    assert!(c_out.join("Makefile").exists());
    let _ = std::fs::remove_dir_all(&c_out);

    let fuzz_out = std::env::temp_dir().join(format!("ms_e2e_fuzz_{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&fuzz_out);
    let emitfuzz = Command::new(exe)
        .args(["emit-fuzz", "examples/19_ssrf_url_guard.ms", "--out", fuzz_out.to_str().unwrap(), "--name", "ssrf_guard"])
        .current_dir(&root)
        .output()
        .expect("run ms-cli emit-fuzz");
    assert!(emitfuzz.status.success(), "emit-fuzz failed: {}", String::from_utf8_lossy(&emitfuzz.stderr));
    assert!(fuzz_out.join("ssrf_guard_fuzz.c").exists());
    assert!(fuzz_out.join("Makefile.fuzz").exists());
    assert!(fuzz_out.join("corpus/seed_00.bin").exists());
    let _ = std::fs::remove_dir_all(&fuzz_out);
}
