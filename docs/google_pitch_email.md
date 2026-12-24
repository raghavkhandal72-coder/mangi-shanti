# Outreach Email Draft for Google Engineering Teams

**Suggested Subject:** Formally Verified Systems & AI-Sandbox Language (`Mangi Shanti`) Derived from Anthropic's Rattle — Zero-CVE QUIC/DER/HPACK Parsers, Linear Quotas & MCP Guards

---

Hello [Name / Team — e.g. Chrome Security / BoringSSL / Compilers / DeepMind Safety Team],

I am sharing a systems & verification project (`<GitHub Repo URL>`) built from reverse-engineering the compiler and verification architecture of Anthropic's `rattle` (`syntax`, `types`, `borrowck`, `mir`, `proving`, `antt`, and `interpreter`) into a standalone, zero-dependency 7-crate Rust compiler and formal verifier called **Mangi Shanti (`ms`)**.

Instead of relying solely on runtime panics or post-hoc fuzzing, `ms` statically discharges arithmetic bounds, bit-shift widths, slice bounds, linear resource conservation, `@total` termination ranking measures (`decreases`), and explicit `uses [...]` capability confinement — while also exporting **SMT-LIB 2.6 (`--smt2`)** verification conditions for independent Z3 cross-checking, **JSON CI attestations (`--json`)**, and **Rattle `.rt` / AnTT `.antt` Bazel targets (`emit-rattle`)**.

### What Is Reproducibly Verified Right Now

With a single command (`google_showcase.bat` / `scripts/verify_rattle_linux.sh` / CI), the repository verifies **9 domain kernels (300 static proof goals, 33 SMT-LIB2 `check-sat` VCs, 10 `@test` suites across 2,047 deterministic VM steps)**, blocks **8/8 CWE failure patterns statically**, and passes **699 adversarial/malformed byte inputs** with zero VM faults:

1. **RFC 9000 QUIC Variable-Length Integer (`06_quic_wire.ms`):** 79 static proof goals covering 1/2/4/8-byte prefix decoding (`0x25`, `0x7bbd`, `0x9d7f3e7d`, `0xc2197c5eff14e88c`), bit-shift bounds (`<< 8`..`<< 56`), slice bounds, truncation handling, and the 62-bit RFC bound (`<= 4611686018427387903`).
2. **X.509 Canonical ASN.1 DER Tag & Length Parser (`08_asn1_der.ms`):** 81 static proof goals rejecting overlong non-canonical DER lengths (`0x81 0x7f`, `0x82 0x00 ...`), BER indefinite length `0x80`, and truncated headers while proving `total_len == header_bytes + value_len <= len(der)`.
3. **RFC 7541 HTTP/2 HPACK Prefix Integer Decoder (`09_http2_hpack.ms`):** 30 static proof goals verifying Appendix C.1 vectors (`10`, `1337`, `42`) with guaranteed loop termination blocking continuation integer-DoS bombs.
4. **AI Agent MCP Path-Traversal & Linear Capability Firewall (`07_mcp_policy_guard.ms`):** 21 proof goals pairing a pure (`uses []`, `@total`) relative-path validator (rejecting `..`, leading `/` or `\`, `:`, and control/NUL bytes) with `linear record ToolLease` (`remaining + used == max_calls`).
5. **LEB128 Protobuf Varint (`01_varint_wire.ms`), RFC 1950 Adler-32 (`02_integrity_crypto.ms`), Capability-Sandboxed Filter (`03_agent_sandbox.ms`), Linear Cloud Quota Ledger (`04_cloud_quota.ms`), & Thermal Barcode Bounds (`05_aidc_tspl.ms`).**

### Static Bug-Rejection & External Solver Evidence
- **8/8 CWE Patterns Blocked Statically:** `CWE-191` Underflow (`arith_bounds`), `CWE-125` OOB Read (`in_bounds`), `CWE-758` Bad Shift (`shift_width`), `CWE-835` Missing `@total` `decreases`, `CWE-401` Linear Leak, `CWE-415` Branch Move Asymmetry, `CWE-284` Side-Effect Smuggling (`uses []` -> `audit_event`), and broken quota loop invariants.
- **Toolchain & CI Discipline:** Zero external Cargo dependencies; `cargo clippy --workspace --all-targets -- -D warnings` passes cleanly; GitHub Actions (`.github/workflows/ci.yml`) runs native Rust tests, Z3 SMT-LIB2 checks, and the full Python benchmark suite on Ubuntu Linux.

### Quick Evaluation Commands
```bash
cargo check --workspace --all-targets
cargo clippy --workspace --all-targets -- -D warnings
cargo test --workspace                 # on Linux/macOS/MSVC
python3 bin/google_benchmark.py        # 9 flagships + 8 CVEs + 699 adversarial VM cases
```

Architecture details and honest scope notes (e.g., where the fast Interval+DBM+Affine verifier complements Rattle/AnTT's full proof backend) are documented in `docs/google_showcase.md`. I would welcome architectural feedback or an engineering conversation with your teams.

Best regards,  
Raghav Khandal  
Maxima Engineering Corporation
