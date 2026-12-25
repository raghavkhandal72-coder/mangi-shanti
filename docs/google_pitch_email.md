# Outreach Email Draft for Google Engineering Teams

**Suggested Subject:** Formally Verified Systems & AI-Sandbox Language (`Mangi Shanti`) Derived from Anthropic's Rattle — Zero-CVE QUIC/DER/HPACK/UTF-8/Merkle/ELF Guards

---

Hello [Name / Team — e.g. Chrome Security / BoringSSL / Compilers / DeepMind Safety Team],

I am sharing an open-source systems & formal verification project (`https://github.com/raghavkhandal72-coder/mangi-shanti`) built by reverse-engineering Anthropic's `rattle` (`syntax`, `types`, `borrowck`, `mir`, `proving`, `antt`, and `interpreter`) into a standalone, zero-dependency 7-crate Rust compiler and static verifier called **Mangi Shanti (`ms`)**.

Instead of relying solely on runtime panics or post-hoc fuzzing, `ms` statically discharges arithmetic bounds, bit-shift widths, slice bounds, linear resource conservation, `@total` termination ranking measures (`decreases`), and explicit `uses [...]` capability confinement — while also exporting **SARIF 2.1.0 (`--sarif`)** CWE diagnostics for CI Code Scanning, **SMT-LIB 2.6 (`--smt2`)** verification conditions for independent Z3 cross-checking, **JSON CI attestations (`--json`)**, stage latency telemetry (`bench`), **zero-dependency C99 machine code (`emit-c`)**, and **Rattle `.rt` / AnTT `.antt` Bazel targets (`emit-rattle`)**.

### Reproducibly Verified Benchmark Matrix

With a single command (`google_showcase.bat` / `scripts/verify_rattle_linux.sh` / GitHub Actions CI), the repository verifies **16 domain kernels (540 static proof goals, 77 SMT-LIB2 `check-sat` VCs, 17 `@test` suites across 3,167 deterministic VM steps)**, blocks **10/10 classic CWE failure patterns statically with exact SARIF `MS-CWE-*` classification**, compiles & runs all **16 emitted C99 test binaries under GCC `-Wall -Wextra -Werror -fsanitize=undefined`**, and passes **1,303 adversarial & differential property-test vectors** with zero VM faults:

- **Chrome / Envoy / Network Wire Safety:** RFC 9000 QUIC varint (`06_quic_wire.ms`, 79 proof goals), Envoy/WebSocket zero-overread frame slicer & `i % 4` XOR unmasker (`13_slice_frame_copy.ms`, 52 proof goals), RFC 7541 HTTP/2 HPACK integer-bomb blocker (`09_http2_hpack.ms`, 30 proof goals), LEB128 Protobuf varint (`01_varint_wire.ms`), and strict RFC 3629 UTF-8 validator rejecting overlong/surrogate encodings (`10_utf8_dfa.ms`, 24 goals + stdlib differential testing).
- **PKI / Certificate Transparency / Container Loaders:** Canonical X.509 ASN.1 DER tag & length parser blocking `0x81 0x7f` / `0x82 0x00` / indefinite `0x80` smuggling (`08_asn1_der.ms`, 81 goals), RFC 6962 Certificate Transparency Merkle audit proof verifier (`11_merkle_audit.ms`, 65 goals), ELF64 `PT_LOAD` segment loader guard blocking 64-bit wraps & div-by-zero alignment (`12_elf_phdr_bounds.ms`, 27 goals), and RFC 1950 Adler-32 (`02_integrity_crypto.ms`, 35 goals).
- **DeepMind / Workspace / Maps / GCP Agent Safety & Verified AI Data:** Capability-confined AI agent output sanitizer (`03_agent_sandbox.ms`), MCP path-traversal & `linear record ToolLease` firewall (`07_mcp_policy_guard.ms`, 21 goals), Gmail RFC 5322 CRLF-injection & Base64url guard (`15_gmail_mime_header.ms`, 30 goals), Google Maps micro-degree geo-fence & `zoom <= 22` slippy tile guard (`16_maps_geo_bounds.ms`, 15 goals), LLM/LoRA dataset sanitizer & `linear record BatchQuota` conservation guard (`14_lora_dataset_guard.ms`, 27 goals), `linear record QuotaLedger` balance conservation (`04_cloud_quota.ms`, 11 goals), and thermal print-head bounds (`05_aidc_tspl.ms`, 19 goals).

### Static Bug Rejection, TCB & Toolchain Discipline
- **10/10 CWE Patterns Blocked Statically (+ SARIF 2.1.0):** `CWE-191` Underflow (`MS-CWE-191`), `CWE-190` Multiplication Wrap (`MS-CWE-190`), `CWE-125` OOB Read (`MS-CWE-125`), `CWE-369` Div/Mod-by-Zero (`MS-CWE-369`), `CWE-758` Bad Shift (`MS-CWE-758`), `CWE-835` Missing `@total` `decreases` (`MS-CWE-835`), `CWE-401`/`415` Linear Leak & Branch Move Asymmetry (`MS-CWE-401`), `CWE-284` Side-Effect Smuggling (`MS-CWE-284`), and broken loop conservation invariants (`MS-CWE-703`).
- **Honest Scope & TCB (`docs/threat_model.md`):** Zero third-party Cargo dependencies; `cargo clippy --workspace --all-targets -- -D warnings` passes with zero warnings; GitHub Actions (`.github/workflows/ci.yml`) runs native `cargo test --workspace`, GCC C99 UBSan execution across all 16 modules, SARIF 2.1.0 generation, Z3 cross-checks across 7 straight-line `--smt2` modules, `ms-cli bench`, and `python3 bin/google_benchmark.py`.

### Quick Evaluation Commands
```bash
git clone https://github.com/raghavkhandal72-coder/mangi-shanti.git
cd mangi-shanti
cargo check --workspace --all-targets
cargo clippy --workspace --all-targets -- -D warnings
cargo test --workspace
python3 bin/google_benchmark.py
```

Detailed benchmarks and architectural tradeoffs against Google Wuffs, Rust+Kani, and Rattle/AnTT are in `docs/google_showcase.md` and `docs/threat_model.md`. I would welcome architectural feedback or an engineering conversation with your teams.

Best regards,  
Raghav Khandal  
Maxima Engineering Corporation
