# Mangi Shanti (`ms`) — Google Security, Infrastructure & AI Safety Technical Showcase

**Repository:** `https://github.com/raghavkhandal72-coder/mangi-shanti` (`E:\mangi_shanti`)  
**Origin:** Engineered by reverse-engineering Anthropic's **Rattle (`E:\rattle\rattle\compiler`)** pipeline and AnTT specification architecture into a standalone formally verified systems & policy language backed by a zero-dependency 7-crate Rust compiler toolchain, SARIF 2.1.0 diagnostics, an SMT-LIB 2.6 VC exporter, and a deterministic Windows/cross-platform execution runner.  
**Threat Model & Comparison:** See [`docs/threat_model.md`](threat_model.md) for Trusted Computing Base (TCB), soundness boundaries, and side-by-side comparison vs Google **Wuffs**, **Rust + Kani**, and **Anthropic Rattle/AnTT**.

---

## 1. Why This Matters for Google Engineering

Modern Google infrastructure (Chrome/Wuffs, V8, Envoy/HTTP-2, QUIC/GFE, BoringSSL/PKI, Certificate Transparency/Trillian, Android/gVisor, GCP/Borg, DeepMind/Antigravity agent sandboxes) spends massive engineering effort chasing five structural bug classes with runtime sanitizers and fuzzers:

1. **Untrusted Wire, UTF-8 & PKI Parser Memory/Shift/Canonical Bugs** (`CWE-125`, `CWE-191`, overlong DER, overlong/surrogate UTF-8)
2. **Binary Loader & Index Wrap / Div-by-Zero Traps** (`CWE-190` multiplication wrap, `CWE-369` zero alignment `%`)
3. **Algorithmic-DoS Continuation Bombs & Non-Terminating Loops** (`CWE-835`, HPACK integer bombs)
4. **Leaked Capability Tokens / Double-Spent Quotas on Error Branches** (`CWE-401`, `CWE-415`)
5. **Side-Effect & Tool-Call Escalation Inside AI Agent Code** (`CWE-284`, traversal `..`, control-byte smuggling)

**Mangi Shanti (`ms`)** eliminates these at **compile/proof time** via path-sensitive Interval + Difference-Bound Matrix (DBM) + Affine Conservation proofs, linear move tracking across control-flow merges, explicit `uses [...]` capability confinement, `@total` termination ranking measures (`decreases`), SARIF 2.1.0 CWE diagnostics (`--sarif`), SMT-LIB 2.6 (`--smt2`) external solver VC emission, zero-dependency verified **C99 emission (`emit-c`)**, **libFuzzer/AFL++ harness generation (`emit-fuzz`)**, and an export bridge targeting **Rattle `.rt` / AnTT `.antt` / Bazel** (`emit-rattle`).

---

## 2. Reproducible Benchmark Results (`google_showcase.bat`)

Run everything cleanly in one command:
```powershell
E:\mangi_shanti\google_showcase.bat
```

### Verified Flagship Matrix (19/19 Verified · 607 Static Proof Goals · 95 SMT2 VCs · 20 `@test`s · 6,292 VM Steps)

| Module | Google Target Domain | Static Proof Goals | `@test` Execution | Proven Properties |
| :--- | :--- | :---: | :---: | :--- |
| [`examples/01_varint_wire.ms`](../examples/01_varint_wire.ms) | Chrome / Protobuf LEB128 Varint & Frame Parser | 14 | 2/2 (91 VM steps) | `uses []`, `@total`, `shift <= 56`, 9-byte cap, slice bounds & frame underflow safety |
| [`examples/02_integrity_crypto.ms`](../examples/02_integrity_crypto.ms) | BoringSSL / Fiat-Crypto Adler-32 & GS1 Mod-10 | 35 | 1/1 (137 VM steps) | RFC 1950 `s1 < 65521 && s2 < 65521`, overflow-free `s2 * 65536 + s1 <= 4293984240` |
| [`examples/03_agent_sandbox.ms`](../examples/03_agent_sandbox.ms) | DeepMind / gVisor Agent Output Sanitizer | 10 | 1/1 (80 VM steps) | Pure `uses []` sanitizer strips ESC (`\x1b`) / control bytes inside `uses [stdin, stdout]` boundary |
| [`examples/04_cloud_quota.ms`](../examples/04_cloud_quota.ms) | GCP / Borg Linear Quota Ledger | 11 | 1/1 (13 VM steps) | `linear record QuotaLedger` enforces `balance + spent == cap` and zero dropped/double-spent handles |
| [`examples/05_aidc_tspl.ms`](../examples/05_aidc_tspl.ms) | Maxima AIDC EAN-13 & Thermal Label Geometry | 19 | 1/1 (281 VM steps) | 95-module physical print-head bounds inside `100mm x 150mm` 203-DPI media + EAN-13 verification |
| [`examples/06_quic_wire.ms`](../examples/06_quic_wire.ms) | Chrome / GFE RFC 9000 QUIC Variable-Length Integer | 79 | 1/1 (80 VM steps) | 1/2/4/8-byte QUIC varint decoding with Appendix A.1 vectors (`0x25`, `0x7bbd`, `0x9d7f3e7d`, `0xc2197c5eff14e88c`), shift & 62-bit upper bound `<= 4611686018427387903` |
| [`examples/07_mcp_policy_guard.ms`](../examples/07_mcp_policy_guard.ms) | DeepMind / Antigravity MCP Path & Lease Firewall | 21 | 1/1 (1162 VM steps) | `validate_agent_relpath` rejects `..`, leading `/`, `\`, `:`, NUL/control bytes; `linear record ToolLease` enforces `remaining + used == max_calls` + `[audit]` log |
| [`examples/08_asn1_der.ms`](../examples/08_asn1_der.ms) | BoringSSL X.509 Canonical ASN.1 DER Tag & Length Parser | 81 | 1/1 (76 VM steps) | Rejects non-canonical overlong DER lengths (`0x81 0x7f`, `0x82 0x00 ...`), BER indefinite `0x80`, and truncation; proves `total_len == header_bytes + value_len <= len(der)` |
| [`examples/09_http2_hpack.ms`](../examples/09_http2_hpack.ms) | Chrome / Envoy RFC 7541 HPACK Prefix Integer | 30 | 1/1 (127 VM steps) | Official Appendix C.1 vectors (`10`, `1337`, `42`), shift safety (`m <= 21`), and strict termination blocking HPACK integer-continuation DoS bombs |
| [`examples/10_utf8_dfa.ms`](../examples/10_utf8_dfa.ms) | Chrome / V8 RFC 3629 UTF-8 Validator | 24 | 1/1 (182 VM steps) | Strictly blocks overlong UTF-8 (`C0`/`E0 80..`/`F0 80..`), UTF-16 surrogates (`ED A0..`), `> U+10FFFF`, and truncated sequences |
| [`examples/11_merkle_audit.ms`](../examples/11_merkle_audit.ms) | Google CT / Trillian RFC 6962 Merkle Audit Verifier | 66 | 1/1 (101 VM steps) | Bounded 30-level CT inclusion proof verification (`pos == used * 8 <= len(proof_bytes)`), zero shift/OOB faults, root digest folding |
| [`examples/12_elf_phdr_bounds.ms`](../examples/12_elf_phdr_bounds.ms) | Android / gVisor ELF64 `PT_LOAD` Sandbox Loader Guard | 27 | 1/1 (37 VM steps) | Statically blocks 64-bit `filesz > memsz`, `phoff + phnum * 56` wrap, `p_align == 0` div-by-zero, and kernel-space VA wrap |
| [`examples/13_slice_frame_copy.ms`](../examples/13_slice_frame_copy.ms) | Envoy / Chrome WebSocket Bounded Frame Slicer & XOR Unmasker | 52 | 1/1 (127 VM steps) | Eliminates Heartbleed-style over-reads (`offset + 2 + payload_len <= len(wire)`) and proves `mask_key[i % 4]` bounds with zero panics |
| [`examples/14_lora_dataset_guard.ms`](../examples/14_lora_dataset_guard.ms) | Jugnu / LLM Dataset Sanitizer & Linear Batch Quota Guard | 27 | 1/1 (351 VM steps) | Enforces `accepted + rejected == processed <= max_total`, strips ANSI/NUL control bytes, and filters markdown noise stubs (`14,369` SFT + `114` DPO samples validated) |
| [`examples/15_gmail_mime_header.ms`](../examples/15_gmail_mime_header.ms) | Gmail / Workspace RFC 5322 Header CRLF & Base64url Guard | 31 | 1/1 (309 VM steps) | Blocks `\r`/`\n`/NUL header injection (`CWE-93/113`), enforces 998-byte RFC 5322 line cap, proves Base64url ceiling & linear budget |
| [`examples/16_maps_geo_bounds.ms`](../examples/16_maps_geo_bounds.ms) | Google Maps / S2 Micro-Degree Geo-Fence & Slippy Tile Guard | 15 | 1/1 (13 VM steps) | Proves `zoom <= 22` bit-shift safety (`1 << zoom <= 4194304`), overflow-free fixed-point micro-degree L1 distance & containment |
| [`examples/17_agent_killswitch_gate.ms`](../examples/17_agent_killswitch_gate.ms) | MeitY / AI Governance Proactive Kill-Switch & Human Approval Gate | 16 | 1/1 (38 VM steps) | Proves linear `HumanApprovalToken` consumption and zero external actions once `halted == true` (`KillSwitchLatch` + `[audit]`) |
| [`examples/18_oauth_jwt_guard.ms`](../examples/18_oauth_jwt_guard.ms) | Google OAuth / Entra ID Open-Redirect & JWT `alg=none` Guard | 24 | 1/1 (1728 VM steps) | Blocks `//`, `/\`, `@`, CRLF, and `..` redirects (`CWE-601`), and proves 3-part Base64url JWT signature length (`>= 16`, `CWE-347`) |
| [`examples/19_ssrf_url_guard.ms`](../examples/19_ssrf_url_guard.ms) | GCP / Azure Metadata IMDS SSRF & Strict IPv4 Guard | 25 | 1/1 (1359 VM steps) | Blocks `169.254.169.254`, `127/8`, RFC-1918, `0/8`, CGNAT, multicast, and leading-zero octal `0177.0.0.1` bypasses (`CWE-918`) |

---

## 3. Static Rejection of 14 Classic CWE Checks (SARIF 2.1.0) + 1,401 Adversarial/Differential VM Vectors

Verified automatically inside `google_showcase.bat` (all 14 unsafe counterparts exit `rc=1` prior to execution and emit machine-readable **SARIF 2.1.0** `MS-CWE-*` findings):

| CWE / Bug Class | SARIF Rule | Exact Static Compiler / Prover Diagnostic |
| :--- | :---: | :--- |
| `CWE-191` Integer Underflow (`pkt_len - hdr_len`) | `MS-CWE-191` | `[proof 1:75] (unguarded_sub::arith_bounds) - result [-18446744073709551615, 18446744073709551615] fits u64` |
| `CWE-190` Segment Multiplication Overflow (`phnum * entsz`) | `MS-CWE-190` | `[proof 1:65] (phdr_wrap::arith_bounds) * result [0, 340282366920938463426481119284349108225] fits u64` |
| `CWE-190` Unary `i64::MIN` Negation Overflow (`-x`) | `MS-CWE-190` | `[proof 2:41] (bad_neg::arith_bounds) negation result [-9223372036854775807, 9223372036854775808] fits i64` |
| `CWE-125` Out-of-Bounds Read (`buf[4]` when `len >= 4`) | `MS-CWE-125` | `[proof 1:75] (bad_read::in_bounds) index into buf proved < len(buf)` |
| `CWE-369` Divide / Modulo by Zero (`off % align`) | `MS-CWE-369` | `[proof 1:59] (bad_mod::nonzero_divisor) divisor range [0, 18446744073709551615] nonzero` |
| `CWE-369` Unsafe Spec Div-by-Zero (`requires { 1 / d == 1 }`) | `MS-CWE-369` | `[proof 1:53] (bad_spec::nonzero_divisor) divisor range [0, 18446744073709551615] nonzero` |
| `CWE-758` Unbounded Bit-Shift (`x << s` with `s <= 64`) | `MS-CWE-758` | `[proof 1:74] (bad_shift::shift_width) shift within 0..64` |
| `CWE-835` Non-Terminating `@total` Loop | `MS-CWE-835` | `[proof 4:5] (spin::total_loop_decreases) @total loop missing decreases` |
| `CWE-401` Linear Resource Leak (`Lease` dropped unconsumed) | `MS-CWE-401` | `[move 2:30] linear l dropped unconsumed at scope end` |
| `CWE-415` Asymmetric Move Across `if/else` Branch | `MS-CWE-401` | `[move 3:46] linear l dropped unconsumed at scope end` |
| `CWE-415` Nested Sub-Expression Double Move (`to_pair(l).a` x2) | `MS-CWE-401` | `[move 7:26] use of already moved or partially moved variable l` |
| `CWE-284` Side-Effect / Capability Smuggling (`uses []` calling `audit_event`) | `MS-CWE-284` | `[capability 2:5] calling audit_event requires ['audit'] not in caller uses` |
| `CWE-284` Nested Capability Smuggling (`len(stdin_bytes())`) | `MS-CWE-284` | `[capability 2:9] calling stdin_bytes requires ['stdin'] not in caller uses` |
| Broken Quota / Loop Conservation Invariant | `MS-CWE-703` | `[proof 4:35] (bogus::loop_preserved_0) loop invariant #0 preserved` |

Additionally, `[5/5]` in `google_showcase.bat` executes **1,401 deterministic boundary, fuzz, and differential vectors** across all parsers (including differential oracle testing of `utf8_valid` against Python stdlib UTF-8 decoding, Heartbleed/WebSocket roundtrips, Gmail CRLF rejection, Maps shift bounds, Kill-Switch halts, OAuth/JWT checks, SSRF IMDS/octal blocking, and dataset byte sanitization) with **0 VM faults**, alongside stage-by-stage verification timing (`ms bench`), **C99 emission (`emit-c`)**, and **libFuzzer/AFL++ harness emission (`emit-fuzz`)** across all 19 modules.

---

## 4. Machine-Readable Proof Attestation, SARIF 2.1.0, SMT-LIB 2.6 & Rattle Export

### CI / SLSA JSON Proof Certificates & GitHub Code Scanning SARIF 2.1.0
```powershell
E:\mangi_shanti\ms.bat prove examples\06_quic_wire.ms --json
E:\mangi_shanti\ms.bat prove examples\13_slice_frame_copy.ms --sarif
E:\mangi_shanti\ms.bat bench examples\01_varint_wire.ms examples\13_slice_frame_copy.ms
```

### Independent SMT-LIB 2.6 Verification Conditions (`QF_NIA`)
```powershell
E:\mangi_shanti\ms.bat prove examples\04_cloud_quota.ms --smt2
```
Emits standard `(set-logic QF_NIA)` preconditions and negated postcondition/record-invariant `(check-sat)` obligations (95 total `check-sat` queries across the suite; Z3 cross-checked in CI across `04`, `05`, `07`, `13`, `14`, `15`, `16`, `17`, `18`, and `19`).

### Zero-Dependency Native C99 (`emit-c`) & libFuzzer/AFL++ (`emit-fuzz`) Backends
```powershell
E:\mangi_shanti\ms.bat emit-c examples\16_maps_geo_bounds.ms --out build_c\maps --name maps_geo
E:\mangi_shanti\ms.bat emit-fuzz examples\19_ssrf_url_guard.ms --out build_fuzz\ssrf --name ssrf_guard
```
Generates `<mod>.h`, `<mod>.c`, `<mod>_test.c`, `Makefile`, plus fuzz harness `<mod>_fuzz.c` (`LLVMFuzzerTestOneInput` + `MS_FUZZ_STANDALONE` + `Makefile.fuzz` + binary `corpus/*.bin` seeds); Linux CI compiles and executes all **19 flagship C99 tests + 19 fuzz smoke tests** natively via `gcc -std=c99 -O2 -Wall -Wextra -Werror -fsanitize=undefined`.

### Rattle / AnTT Bazel Export
```powershell
E:\mangi_shanti\ms.bat emit-rattle examples\08_asn1_der.ms --out build_rattle\der --name asn1_der
```
Generates `BUILD.bazel` (`rattle_library` / `rattle_binary` + `rattle_test`), `src/lib.rt` (or `src/main.rt`), `specs/Lib.antt`, `proofs/Invariants.antt`, and `proofs/Lib.antt`.

---

## 5. Toolchain Verification & Linux CI Notes

- **Rust Workspace (`crates/ms-syntax`, `ms-types`, `ms-mir`, `ms-prover`, `ms-vm`, `ms-rattle`, `ms-cli`):** Zero external Cargo dependencies (`std`-only). `cargo check --workspace --all-targets` and strict `cargo clippy --workspace --all-targets -- -D warnings` pass with zero warnings (`rc=0`).
- **Native Test Linking Note on This Windows Host:** `cargo test --workspace` compiles Rust targets down to `rust-lld`, which currently lacks Windows SDK import libraries (`kernel32.lib`, `ntdll.lib`, `userenv.lib`, `ws2_32.lib`, `dbghelp.lib`) in `C:/Users/dell/AppData/Local/cargo-xwin/xwin/...` (and no WSL distribution is installed on this host). On Linux, macOS, or Windows with MSVC/Windows SDK `.lib` files installed — automated in [`.github/workflows/ci.yml`](../.github/workflows/ci.yml) and [`scripts/verify_rattle_linux.sh`](../scripts/verify_rattle_linux.sh) — `cargo test --workspace` links and runs [`crates/ms-cli/tests/e2e.rs`](../crates/ms-cli/tests/e2e.rs) across all 19 flagships, 14 negative CWE gates, SARIF 2.1.0, `emit-c`, `emit-fuzz`, and `ms bench`, while CI compiles & runs all 19 C99 + fuzz smoke binaries with `gcc -fsanitize=undefined`, runs `z3` across 10 `--smt2` modules, and runs `google_benchmark.py`.
- **Full Feature-Parity Runner (`bin/ms.py` / `ms.bat`):** Executes the complete parser, linear/capability checker, Interval+DBM+Affine prover, VM, JSON attestation, SMT-LIB 2.6 VC emitter, differential/adversarial fuzz harness, and Rattle exporter natively on Windows today.
