#!/usr/bin/env python3
"""
Mangi Shanti (`ms`) — Google Security, Infrastructure & AI Safety Reproducibility Benchmark.

Runs end-to-end verification across:
  1. All 19 flagship `.ms` modules (static check, proof discharge, JSON attestation, SMT-LIB2 VCs, `@test`, Rattle/AnTT, C99 & Fuzz harness export)
  2. Capability-audited sandbox execution (`03_agent_sandbox.ms`)
  3. 14 negative CVE / soundness rejection checks verifying Mangi Shanti statically blocks each bug class
  4. SARIF 2.1.0 security telemetry validation across clean flagships & all 14 blocked CVEs
  5. Adversarial Fuzz & Boundary Suite (~1,400+ deterministic malformed/edge vectors executed inside MIR VM) + stage timing
"""

from __future__ import annotations

import json
import pathlib
import random
import subprocess
import sys
import tempfile
import time

ROOT = pathlib.Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "bin"))
import ms as ms_mod  # noqa: E402

MS_PY = ROOT / "bin" / "ms.py"

FLAGSHIPS = [
    ("01_varint_wire.ms", "Chrome / Protobuf LEB128 Varint & Frame Parser"),
    ("02_integrity_crypto.ms", "BoringSSL / Fiat-Crypto RFC 1950 Adler-32 & Mod-10"),
    ("03_agent_sandbox.ms", "DeepMind / gVisor Capability-Sandboxed Agent Filter"),
    ("04_cloud_quota.ms", "GCP / Borg Linear Cloud Quota Conservation Ledger"),
    ("05_aidc_tspl.ms", "Maxima AIDC GS1 EAN-13 & Thermal Label Geometry"),
    ("06_quic_wire.ms", "Chrome / GFE RFC 9000 QUIC Variable-Length Integer"),
    ("07_mcp_policy_guard.ms", "DeepMind / Antigravity MCP Path-Traversal & Lease Guard"),
    ("08_asn1_der.ms", "BoringSSL X.509 Canonical ASN.1 DER Tag & Length Parser"),
    ("09_http2_hpack.ms", "Chrome / Envoy RFC 7541 HTTP/2 HPACK Prefix Integer"),
    ("10_utf8_dfa.ms", "Chrome / V8 RFC 3629 Strict UTF-8 Byte-Stream Validator"),
    ("11_merkle_audit.ms", "Google CT / Trillian RFC 6962 Merkle Audit Verifier"),
    ("12_elf_phdr_bounds.ms", "Android / gVisor ELF64 PT_LOAD Sandbox Loader Guard"),
    ("13_slice_frame_copy.ms", "Envoy / Chrome WebSocket Bounded Frame Slicer & XOR Unmasker"),
    ("14_lora_dataset_guard.ms", "Jugnu / LLM Dataset Sanitizer & Linear Batch Quota Guard"),
    ("15_gmail_mime_header.ms", "Gmail / Workspace RFC 5322 Header CRLF & Base64url Guard"),
    ("16_maps_geo_bounds.ms", "Google Maps / S2 Micro-Degree Geo-Fence & Slippy Tile Guard"),
    ("17_agent_killswitch_gate.ms", "MeitY / AI Governance Proactive Kill-Switch & Human Approval Gate"),
    ("18_oauth_jwt_guard.ms", "Google OAuth / Entra ID Open-Redirect & JWT alg=none Guard"),
    ("19_ssrf_url_guard.ms", "GCP / Azure Metadata IMDS SSRF & Strict IPv4 Guard"),
]

EXPECTED_SARIF_RULES = {
    "integer_underflow_cve": "MS-CWE-191",
    "integer_mul_overflow_cve": "MS-CWE-190",
    "unary_neg_i64_min_overflow": "MS-CWE-190",
    "oob_slice_read_cve": "MS-CWE-125",
    "div_by_zero_trap": "MS-CWE-369",
    "unsafe_spec_div_by_zero": "MS-CWE-369",
    "shift_overflow_ub": "MS-CWE-758",
    "infinite_loop_dos": "MS-CWE-835",
    "linear_handle_leak": "MS-CWE-401",
    "branch_move_asymmetry": "MS-CWE-401",
    "nested_linear_double_move": "MS-CWE-401",
    "capability_escalation": "MS-CWE-284",
    "nested_cap_smuggling": "MS-CWE-284",
    "false_balance_conservation": "MS-CWE-703",
}

NEGATIVE_CVES = {
    "integer_underflow_cve": (
        "CWE-191 Integer Underflow",
        """pub fn unguarded_sub(pkt_len: u64, hdr_len: u64) -> u64 uses [] { pkt_len - hdr_len }\n""",
    ),
    "integer_mul_overflow_cve": (
        "CWE-190 Segment Multiplication Overflow",
        """pub fn phdr_wrap(phnum: u64, entsz: u64) -> u64 uses [] { phnum * entsz }\n""",
    ),
    "unary_neg_i64_min_overflow": (
        "CWE-190 Unary i64::MIN Negation Overflow",
        """@never_panics\npub fn bad_neg(x: i64) -> i64 uses [] { -x }\n""",
    ),
    "oob_slice_read_cve": (
        "CWE-125 Out-of-Bounds Read",
        """pub fn bad_read(buf: bytes) -> u8 uses [] requires { len(buf) >= 4 } { buf[4] }\n""",
    ),
    "div_by_zero_trap": (
        "CWE-369 Divide / Modulo by Zero",
        """pub fn bad_mod(off: u64, align: u64) -> u64 uses [] { off % align }\n""",
    ),
    "unsafe_spec_div_by_zero": (
        "CWE-369 Unsafe Spec Div-by-Zero",
        """pub fn bad_spec(d: u64) -> u64 uses [] requires { 1 / d == 1 } { 1 }\n""",
    ),
    "shift_overflow_ub": (
        "CWE-758 Unbounded Bit-Shift",
        """pub fn bad_shift(x: u64, s: u64) -> u64 uses [] requires { s <= 64 } { x << s }\n""",
    ),
    "infinite_loop_dos": (
        "CWE-835 Non-Terminating Loop",
        """@total\npub fn spin(n: u64) -> u64 uses [] {\n    let mut k: u64 = n;\n    while k > 0 invariant { true } { k -= 1; }\n    k\n}\n""",
    ),
    "linear_handle_leak": (
        "CWE-401 Linear Resource Leak",
        """linear record Lease { n: u64, invariant { n <= 10 } }\npub fn leak() -> u64 uses [] {\n    let l = Lease { n: 1 };\n    0\n}\n""",
    ),
    "branch_move_asymmetry": (
        "CWE-415 Asymmetric Move Across Branch",
        """linear record Lease { n: u64, invariant { n <= 10 } }\npub fn drop_lease(l: Lease) -> u64 uses [] { let Lease { n } = l; n }\npub fn branch_bug(flag: bool) -> u64 uses [] {\n    let l = Lease { n: 2 };\n    if flag { return drop_lease(l); }\n    1\n}\n""",
    ),
    "nested_linear_double_move": (
        "CWE-415 Nested Sub-Expr Double Move",
        """linear record Lease { n: u64, invariant { n <= 10 } }\nrecord Pair { a: u64, invariant { a <= 10 } }\npub fn to_pair(l: Lease) -> Pair uses [] { let Lease { n } = l; Pair { a: n } }\npub fn dup_call() -> u64 uses [] {\n    let l = Lease { n: 3 };\n    let x: u64 = to_pair(l).a;\n    let y: u64 = to_pair(l).a;\n    x + y\n}\n""",
    ),
    "capability_escalation": (
        "CWE-284 Side-Effect / Capability Smuggling",
        """pub fn sneaky() -> u64 uses [] {\n    audit_event(1, 99);\n    0\n}\n""",
    ),
    "nested_cap_smuggling": (
        "CWE-284 Nested Capability Smuggling",
        """pub fn sneaky_len() -> u64 uses [] {\n    len(stdin_bytes())\n}\n""",
    ),
    "false_balance_conservation": (
        "Broken Financial / Quota Loop Invariant",
        """@total\npub fn bogus(limit: u64) -> u64 uses [] requires { limit <= 100 } {\n    let mut i: u64 = 0;\n    while i < limit invariant { i <= 3 } decreases { limit - i } {\n        i += 1;\n    }\n    i\n}\n""",
    ),
}


def run_ms(*args: str) -> subprocess.CompletedProcess[str]:
    return subprocess.run(
        [sys.executable, str(MS_PY), *args],
        cwd=str(ROOT),
        text=True,
        capture_output=True,
    )


def check_balanced_smt2(smt_text: str) -> int:
    assert "(set-logic QF_NIA)" in smt_text, "Missing (set-logic QF_NIA)"
    depth = 0
    for line in smt_text.splitlines():
        code = line.split(";", 1)[0]
        for ch in code:
            if ch == "(":
                depth += 1
            elif ch == ")":
                depth -= 1
                assert depth >= 0, f"Unmatched `)` in SMT-LIB2: {line}"
    assert depth == 0, f"Unclosed `(` depth={depth} in SMT-LIB2"
    return smt_text.count("(check-sat)")


def parse_and_verify(fname: str) -> dict:
    src = (ROOT / "examples" / fname).read_text(encoding="utf-8")
    prog = ms_mod.Parser(ms_mod.tokenize(src)).parse_program()
    ms_mod.check_program(prog)
    ms_mod.verify_program(prog)
    return prog


def run_adversarial_vm_suite() -> int:
    cases = 0
    rng = random.Random(20261224)

    p_varint = parse_and_verify("01_varint_wire.ms")
    for b in range(256):
        res, _, _, _ = ms_mod.run_vm(p_varint, "decode_varint", args=[bytes([b]), 0])
        assert res[1]["next_pos"] <= 1
        cases += 1
    for _ in range(80):
        buf = bytes(rng.randrange(256) for _ in range(rng.randint(0, 14)))
        res, _, _, _ = ms_mod.run_vm(p_varint, "decode_varint", args=[buf, 0])
        assert res[1]["next_pos"] <= 10
        cases += 1

    p_quic = parse_and_verify("06_quic_wire.ms")
    for lead in (0x00, 0x3F, 0x40, 0x7F, 0x80, 0xBF, 0xC0, 0xFF):
        for tail_len in range(0, 9):
            buf = bytes([lead]) + bytes(rng.randrange(256) for _ in range(tail_len))
            res, _, _, _ = ms_mod.run_vm(p_quic, "decode_quic_varint", args=[buf, 0])
            assert res[1]["bytes_read"] <= 8 and res[1]["value"] <= 4611686018427387903
            cases += 1

    p_der = parse_and_verify("08_asn1_der.ms")
    for low in range(128):
        res, _, _, _ = ms_mod.run_vm(p_der, "parse_der_tlv", args=[bytes([0x02, 0x81, low]) + b"\x00" * 130, 0])
        assert not res[1]["ok"], f"Non-canonical 0x81 {low:#x} accepted!"
        cases += 1
    for _ in range(80):
        buf = bytes(rng.randrange(256) for _ in range(rng.randint(0, 32)))
        res, _, _, _ = ms_mod.run_vm(p_der, "parse_der_tlv", args=[buf, 0])
        if res[1]["ok"]:
            assert res[1]["total_len"] <= len(buf)
        cases += 1

    p_hpack = parse_and_verify("09_http2_hpack.ms")
    for bits in range(1, 9):
        bomb = bytes([(1 << bits) - 1]) + b"\xff" * 16
        res, _, _, _ = ms_mod.run_vm(p_hpack, "decode_hpack_int", args=[bomb, 0, bits])
        assert not res[1]["ok"]
        cases += 1
    for _ in range(60):
        buf = bytes(rng.randrange(256) for _ in range(rng.randint(0, 12)))
        res, _, _, _ = ms_mod.run_vm(p_hpack, "decode_hpack_int", args=[buf, 0, rng.randint(1, 8)])
        assert res[1]["value"] <= 268435710
        cases += 1

    p_mcp = parse_and_verify("07_mcp_policy_guard.ms")
    bad_paths = [
        b"", b"/", b"\\", b".", b"..", b"../x", b"a/../b", b"a/./b", b"a//b", b"a/",
        b"C:foo", b"foo\x00bar", b"foo\x1b[31m", b"foo\x7fbar", b"a\\b",
    ]
    for bp in bad_paths:
        ok, _, _, _ = ms_mod.run_vm(p_mcp, "validate_agent_relpath", args=[bp])
        assert not ok, f"Unsafe path wrongly accepted: {bp!r}"
        cases += 1

    p_utf8 = parse_and_verify("10_utf8_dfa.ms")
    bad_utf8 = [
        b"\x80", b"\xc0\xaf", b"\xc1\xbf", b"\xe0\x80\x80", b"\xe0\x9f\xbf",
        b"\xed\xa0\x80", b"\xed\xbf\xbf", b"\xf0\x80\x80\x80", b"\xf4\x90\x80\x80",
        b"\xf5\x80\x80\x80", b"\xe2\x82", b"\xf0\x9f\x9a",
    ]
    for u in bad_utf8:
        ok, _, _, _ = ms_mod.run_vm(p_utf8, "utf8_valid", args=[u])
        assert not ok, f"Invalid UTF-8 accepted: {u!r}"
        cases += 1
    for _ in range(120):
        buf = bytes(rng.randrange(256) for _ in range(rng.randint(0, 20)))
        ok, _, _, _ = ms_mod.run_vm(p_utf8, "utf8_valid", args=[buf])
        try:
            buf.decode("utf-8")
            py_ok = True
        except UnicodeDecodeError:
            py_ok = False
        assert ok == py_ok, f"UTF-8 differential mismatch on {buf!r}: ms={ok}, py={py_ok}"
        cases += 1

    p_merkle = parse_and_verify("11_merkle_audit.ms")
    for ts in (0, 1, 5, 64):
        for leaf in (0, 1, 63, 64):
            res, _, _, _ = ms_mod.run_vm(p_merkle, "eval_ct_inclusion_proof", args=[99, leaf, ts, b"\x00" * 16])
            if ts == 0 or leaf >= ts:
                assert not res[1]["ok"]
            cases += 1

    p_elf = parse_and_verify("12_elf_phdr_bounds.ms")
    for align in (0, 3, 5, 4096):
        for off in (0, 4096, 1 << 30):
            res, _, _, _ = ms_mod.run_vm(p_elf, "validate_pt_load", args=[off, 4096, 512, 1024, align, 65536])
            if align != 4096 or off > 65536 - 512:
                assert not res[1]["ok"]
            cases += 1
    for _ in range(160):
        off = rng.randint(0, 70000)
        vaddr = rng.choice([4096, 8192, (1 << 47) - 16])
        fsz = rng.randint(0, 4096)
        msz = rng.randint(0, 4096)
        align = rng.choice([0, 3, 4096])
        res, _, _, _ = ms_mod.run_vm(p_elf, "validate_pt_load", args=[off, vaddr, fsz, msz, align, 65536])
        cases += 1

    p_frame = parse_and_verify("13_slice_frame_copy.ms")
    for claimed in (0, 5, 64, 65535):
        hdr = bytes([claimed >> 8, claimed & 0xFF])
        for tail in (b"", b"ABC", b"PAYLOAD_EXACT_OK"):
            wire = hdr + tail
            span_res, _, _, _ = ms_mod.run_vm(p_frame, "validate_frame_span", args=[wire, 0, 1024])
            buf_res, _, _, _ = ms_mod.run_vm(p_frame, "extract_framed_payload", args=[wire, 0, 1024])
            if claimed > len(tail) or claimed > 1024:
                assert not span_res[1]["ok"] and len(buf_res) == 0
            else:
                assert span_res[1]["ok"] and len(buf_res) == claimed
            cases += 1
    for _ in range(96):
        msg = bytes(rng.randrange(256) for _ in range(rng.randint(0, 24)))
        key = [rng.randrange(256) for _ in range(4)]
        masked, _, _, _ = ms_mod.run_vm(p_frame, "xor_mask_frame", args=[msg, key])
        unmasked, _, _, _ = ms_mod.run_vm(p_frame, "xor_mask_frame", args=[masked, key])
        assert bytes(unmasked) == msg
        cases += 1

    p_guard = parse_and_verify("14_lora_dataset_guard.ms")
    for raw in [b"", b"short", b"- bullet", b"# h1", b"* star", b"`code", b"clean\x00nul", b"bad\x1b[31mmsg!!"]:
        ok, _, _, _ = ms_mod.run_vm(p_guard, "is_valid_training_sample", args=[raw])
        assert not ok, f"Unsafe sample accepted: {raw!r}"
        cases += 1
    for _ in range(60):
        txt = bytes(rng.choice(list(range(32, 127)) + [0, 27, 9]) for _ in range(rng.randint(12, 80)))
        san, _, _, _ = ms_mod.run_vm(p_guard, "sanitize_training_line", args=[txt, 40])
        assert len(san) <= 40 and all((32 <= b <= 126) or b in (9, 10) for b in san)
        cases += 1

    p_gmail = parse_and_verify("15_gmail_mime_header.ms")
    for hdr in [b"", b"Subj: a\r\nBcc: x", b"X: ok\nY: bad", b"Z: \x00nul", b"A" * 999]:
        ok, _, _, _ = ms_mod.run_vm(p_gmail, "header_value_is_clean", args=[hdr])
        assert not ok, f"Unsafe MIME header accepted: {hdr!r}"
        cases += 1
    for _ in range(40):
        enc_len = rng.choice([0, 4, 8, 12, 100, 1024, 1048576])
        ceil_v, _, _, _ = ms_mod.run_vm(p_gmail, "b64url_decoded_ceiling", args=[enc_len])
        assert ceil_v == (enc_len * 3) // 4
        cases += 1

    p_maps = parse_and_verify("16_maps_geo_bounds.ms")
    for zoom in range(0, 23):
        dim, _, _, _ = ms_mod.run_vm(p_maps, "slippy_tile_grid_dim", args=[zoom])
        assert dim == (1 << zoom)
        cases += 1
    for _ in range(40):
        lat1, lat2 = rng.randint(0, 180000000), rng.randint(0, 180000000)
        lon1, lon2 = rng.randint(0, 360000000), rng.randint(0, 360000000)
        d, _, _, _ = ms_mod.run_vm(p_maps, "l1_geo_manhattan", args=[lat1, lon1, lat2, lon2])
        assert d == abs(lat1 - lat2) + abs(lon1 - lon2)
        cases += 1

    p_ks = parse_and_verify("17_agent_killswitch_gate.ms")
    for cap in (1, 5, 25):
        l0, _, _, _ = ms_mod.run_vm(p_ks, "open_killswitch", args=[cap])
        l_h, _, _, _ = ms_mod.run_vm(p_ks, "trigger_emergency_halt", args=[l0, 999])
        tok, _, _, _ = ms_mod.run_vm(p_ks, "issue_human_approval", args=[42, 10])
        l_blk, _, _, _ = ms_mod.run_vm(p_ks, "authorize_external_op", args=[l_h, tok, 1])
        assert l_blk[1]["halted"] and l_blk[1]["approved_ops"] == 0 and l_blk[1]["blocked_ops"] == 1
        cases += 1

    p_oauth = parse_and_verify("18_oauth_jwt_guard.ms")
    bad_redirs = [b"", b"//evil.com", b"/\\evil.com", b"/@evil", b"/a/../b", b"/x\r\ny", b"http://evil.com"]
    for br in bad_redirs:
        ok, _, _, _ = ms_mod.run_vm(p_oauth, "is_safe_oauth_rel_redirect", args=[br])
        assert not ok, f"Unsafe OAuth redirect accepted: {br!r}"
        cases += 1
    for _ in range(40):
        raw_j = bytes(rng.randrange(256) for _ in range(rng.randint(0, 64)))
        jres, _, _, _ = ms_mod.run_vm(p_oauth, "parse_strict_jwt_structure", args=[raw_j])
        if jres[1]["ok"]:
            assert jres[1]["sig_len"] >= 16 and raw_j.count(b".") == 2
        cases += 1

    p_ssrf = parse_and_verify("19_ssrf_url_guard.ms")
    blocked_ips = [b"169.254.169.254", b"127.0.0.1", b"0177.0.0.1", b"10.1.2.3", b"172.16.0.1", b"192.168.0.1", b"0.0.0.0", b"224.0.0.1"]
    for bip in blocked_ips:
        ok, _, _, _ = ms_mod.run_vm(p_ssrf, "is_safe_egress_ipv4", args=[bip])
        assert not ok, f"SSRF IP wrongly allowed: {bip!r}"
        cases += 1
    for _ in range(40):
        rand_ip = f"{rng.randint(0, 300)}.{rng.randint(0, 300)}.{rng.randint(0, 255)}.{rng.randint(0, 255)}".encode("ascii")
        _ = ms_mod.run_vm(p_ssrf, "is_safe_egress_ipv4", args=[rand_ip[:15]])
        cases += 1

    return cases


def main() -> int:
    print("========================================================================")
    print(" Mangi Shanti (`ms`) -> Rattle/AnTT | Google Security & Infra Scorecard")
    print("========================================================================")

    t_start = time.perf_counter()
    total_goals = 0
    total_tests = 0
    total_steps = 0
    total_smt_checks = 0
    cve_sarif_hits = 0

    with tempfile.TemporaryDirectory() as tmp:
        tmp_path = pathlib.Path(tmp)

        print(f"\n[1/5] Verifying {len(FLAGSHIPS)} Flagships (Prove + JSON + SARIF + SMT-LIB2 + VM Test + Rattle Export)")
        for fname, title in FLAGSHIPS:
            ex = ROOT / "examples" / fname
            rel = f"examples/{fname}"

            pj = run_ms("prove", rel, "--json")
            assert pj.returncode == 0, f"prove --json failed on {fname}: {pj.stderr}"
            cert = json.loads(pj.stdout)
            goals = cert["summary"]["discharged_goals"]
            total_goals += goals

            sf = run_ms("prove", rel, "--sarif")
            assert sf.returncode == 0, f"prove --sarif failed on {fname}: {sf.stderr}"
            sarif_doc = json.loads(sf.stdout)
            assert sarif_doc["version"] == "2.1.0"
            assert sarif_doc["runs"][0]["results"] == []
            assert sarif_doc["runs"][0]["invocations"][0]["executionSuccessful"] is True

            ps = run_ms("prove", rel, "--smt2")
            assert ps.returncode == 0, f"prove --smt2 failed on {fname}: {ps.stderr}"
            total_smt_checks += check_balanced_smt2(ps.stdout)

            tr = run_ms("test", rel)
            assert tr.returncode == 0, f"test failed on {fname}: {tr.stderr}"
            steps_this = 0
            tests_this = cert["summary"]["tests"]
            for line in tr.stdout.splitlines():
                if "VM steps)" in line:
                    n = int(line.split("(")[1].split()[0])
                    steps_this += n
            total_tests += tests_this
            total_steps += steps_this

            rattle_dir = tmp_path / ex.stem
            er = run_ms("emit-rattle", rel, "--out", str(rattle_dir), "--name", ex.stem)
            assert er.returncode == 0, f"emit-rattle failed on {fname}: {er.stderr}"
            assert (rattle_dir / "BUILD.bazel").exists()
            assert (rattle_dir / "specs" / "Lib.antt").exists()
            assert (rattle_dir / "proofs" / "Invariants.antt").exists()

            c_dir = tmp_path / f"{ex.stem}_c"
            safe_c = ("ms_" + ex.stem) if ex.stem[0].isdigit() else ex.stem
            ec = run_ms("emit-c", rel, "--out", str(c_dir), "--name", ex.stem)
            assert ec.returncode == 0, f"emit-c failed on {fname}: {ec.stderr}"
            assert (c_dir / f"{safe_c}.h").exists()
            assert (c_dir / f"{safe_c}.c").exists()
            assert (c_dir / f"{safe_c}_test.c").exists()
            assert (c_dir / "Makefile").exists()

            fuzz_dir = tmp_path / f"{ex.stem}_fuzz"
            ef = run_ms("emit-fuzz", rel, "--out", str(fuzz_dir), "--name", ex.stem)
            assert ef.returncode == 0, f"emit-fuzz failed on {fname}: {ef.stderr}"
            assert (fuzz_dir / f"{safe_c}_fuzz.c").exists()
            assert (fuzz_dir / "Makefile.fuzz").exists()
            assert (fuzz_dir / "corpus" / "seed_00.bin").exists()

            print(
                f"  [VERIFIED] {fname:<28} | goals={goals:>2} | tests={tests_this} ({steps_this:>4} VM steps) | {title}"
            )

        print("\n[2/5] Capability-Audited Sandboxed Execution (`03_agent_sandbox.ms`)")
        sr = run_ms("run", "examples/03_agent_sandbox.ms", "--stdin", "Agent\x1b[31mOK\n")
        assert sr.returncode == 0 and "Agent[31mOK" in sr.stdout
        for line in sr.stdout.splitlines():
            print(f"  {line}")

        print(f"\n[3/5] Negative CVE & Soundness Gate + [4/5] SARIF 2.1.0 CWE Classification ({len(NEGATIVE_CVES)} CVEs)")
        for name, (cwe, src) in NEGATIVE_CVES.items():
            p = tmp_path / f"{name}.ms"
            p.write_text(src, encoding="utf-8")
            res = run_ms("prove", str(p))
            combined = f"{res.stdout}\n{res.stderr}".strip()
            assert res.returncode != 0, f"Negative CVE test unexpectedly passed: {name}"
            assert "[parse" not in combined and "[syntax" not in combined, (
                f"Unexpected syntax error in negative test {name}: {combined}"
            )
            diag = combined.splitlines()[0]

            sres = run_ms("prove", str(p), "--sarif")
            assert sres.returncode == 1, f"Expected exit 1 on SARIF CVE {name}"
            sdoc = json.loads(sres.stdout)
            assert sdoc["version"] == "2.1.0"
            assert sdoc["runs"][0]["invocations"][0]["executionSuccessful"] is False
            got_rule = sdoc["runs"][0]["results"][0]["ruleId"]
            assert got_rule == EXPECTED_SARIF_RULES[name], (
                f"SARIF mismatch for {name}: got {got_rule}, expected {EXPECTED_SARIF_RULES[name]}"
            )
            cve_sarif_hits += 1
            print(f"  [BLOCKED] {cwe:<40} | {got_rule:<10} -> {diag}")

        print("\n[5/5] Adversarial Edge-Case & Differential Property Suite (MIR VM) + Profiler")
        adv_cases = run_adversarial_vm_suite()
        bench = run_ms("bench", *[f"examples/{f}" for f, _ in FLAGSHIPS])
        assert bench.returncode == 0, bench.stderr
        bench_total = [ln for ln in bench.stdout.splitlines() if ln.startswith("TOTAL:")][0]
        print(f"  [PASS] {adv_cases} adversarial/differential vectors clean (0 VM faults, UTF-8/DER/HPACK/MCP/ELF/Frame parity)")
        print(f"  [BENCH] {bench_total}")

    elapsed = time.perf_counter() - t_start
    print("\n------------------------------------------------------------------------")
    print(
        f" SUMMARY ({elapsed:.2f}s): {len(FLAGSHIPS)}/{len(FLAGSHIPS)} flagships verified ({total_goals} proof goals, "
        f"{total_smt_checks} SMT2 check-sat VCs, {total_tests} @tests, {total_steps} VM steps) | "
        f"{len(NEGATIVE_CVES)}/{len(NEGATIVE_CVES)} CVEs blocked ({cve_sarif_hits}/{len(NEGATIVE_CVES)} SARIF CWEs) | {adv_cases} fuzz vectors clean"
    )
    print("------------------------------------------------------------------------")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
