# Mangi Shanti (`ms`) — Formally Verified Systems & Security Language

[![Mangi Shanti CI](https://github.com/raghavkhandal72-coder/mangi-shanti/actions/workflows/ci.yml/badge.svg)](https://github.com/raghavkhandal72-coder/mangi-shanti/actions/workflows/ci.yml)

**Location:** `E:\mangi_shanti`  
**Origin:** Built by full compiler reverse-engineering of Anthropic's Rattle (`E:\rattle\rattle\compiler`), combining Rattle's linear ownership, capability effect confinement, loop invariants, and termination measures into a standalone language with a 7-crate Rust toolchain and a live Windows/cross-platform execution runner.

## Architecture

| Component | Path | Mirrors in Rattle | Purpose |
| :--- | :--- | :--- | :--- |
| Lexer & Parser | [`crates/ms-syntax`](crates/ms-syntax/src/lib.rs) | `compiler/syntax` | Deterministic lexer & parser for `.ms` records, contracts, capabilities, loops, `@test` |
| Type, Move & Capability Checker | [`crates/ms-types`](crates/ms-types/src/lib.rs) | `compiler/types`, `typeck`, `borrowck` | Type check + linear resource & move check across branches + `uses [...]` capability subset check |
| Structured MIR | [`crates/ms-mir`](crates/ms-mir/src/lib.rs) | `compiler/body`, `elaborate`, `lower`, `mir` | Structured typed MIR with explicit loop invariants, measures, and `old(...)` bindings |
| Static Verifier | [`crates/ms-prover`](crates/ms-prover/src/lib.rs) | `compiler/proving` | Path-sensitive Interval + Difference-Bound Matrix (DBM) + Affine Conservation Solver |
| MIR VM | [`crates/ms-vm`](crates/ms-vm/src/lib.rs) | `compiler/interpreter` | Deterministic, capability-audited zero-panic interpreter & `@test` runner |
| Rattle Exporter | [`crates/ms-rattle`](crates/ms-rattle/src/lib.rs) | `rattle` + `antt` + C99 + Fuzz | Transpiles verified `.ms` crates to `BUILD.bazel`, `.rt`, AnTT `.antt` stubs, zero-dependency C99 (`emit-c`), and libFuzzer/AFL++ harnesses (`emit-fuzz`) |
| Compiler CLI | [`crates/ms-cli`](crates/ms-cli/src/main.rs) + [`bin/ms.py`](bin/ms.py) | `compiler/driver` | `check`, `prove` (`--json` / `--smt2` / `--sarif`), `test`, `run`, `emit-rattle`, `emit-c`, `emit-fuzz`, `bench` |

## Flagship Verified Programs (`examples/`)

1. [**`examples/01_varint_wire.ms`**](examples/01_varint_wire.ms) — *Chrome / Protobuf / Wuffs Zero-CVE Parser*: Bounded LEB128 varint decoder (`shift <= 56`, 9-byte cap) & slice-bounds payload frame guard.
2. [**`examples/02_integrity_crypto.ms`**](examples/02_integrity_crypto.ms) — *BoringSSL / Fiat-Crypto Integrity Math*: RFC 1950 Adler-32 (`s1 < 65521`, `s2 < 65521`) & GS1 Mod-10 digest proved overflow-free.
3. [**`examples/03_agent_sandbox.ms`**](examples/03_agent_sandbox.ms) — *DeepMind / gVisor Capability-Sandboxed Agent Filter*: `uses []` ASCII sanitizer isolated inside `uses [stdin, stdout]` boundary.
4. [**`examples/04_cloud_quota.ms`**](examples/04_cloud_quota.ms) — *Google Cloud / Borg Linear Balance Conservation Ledger*: `linear record QuotaLedger` enforcing `balance + spent == cap` and zero leaks/double-spends.
5. [**`examples/05_aidc_tspl.ms`**](examples/05_aidc_tspl.ms) — *Maxima Engineering AIDC Kernel*: Verified GS1 EAN-13 parser + physical 95-module thermal barcode fit bounds inside `100 mm x 150 mm` 203-DPI labels.
6. [**`examples/06_quic_wire.ms`**](examples/06_quic_wire.ms) — *Chrome / GFE RFC 9000 QUIC Variable-Length Integer*: Verified 1/2/4/8-byte QUIC varint decoding with Appendix A.1 vectors, truncation guards, and 62-bit upper bound (`<= 4611686018427387903`).
7. [**`examples/07_mcp_policy_guard.ms`**](examples/07_mcp_policy_guard.ms) — *DeepMind / Antigravity MCP Policy & Lease Firewall*: Pure (`uses []`) relative-path traversal blocker paired with `linear record ToolLease` enforcing `remaining + used == max_calls`.
8. [**`examples/08_asn1_der.ms`**](examples/08_asn1_der.ms) — *BoringSSL X.509 Canonical ASN.1 DER Parser*: Rejects overlong DER lengths (`0x81 0x7f`, `0x82 0x00 ...`), BER indefinite `0x80`, and truncation; proves `total_len == header_bytes + value_len <= len(der)`.
9. [**`examples/09_http2_hpack.ms`**](examples/09_http2_hpack.ms) — *Chrome / Envoy RFC 7541 HPACK Prefix Integer*: Verified Appendix C.1 vectors (`10`, `1337`, `42`) with guaranteed termination capping continuation integer-DoS bombs.
10. [**`examples/10_utf8_dfa.ms`**](examples/10_utf8_dfa.ms) — *Chrome / V8 RFC 3629 Strict UTF-8 Validator*: Statically bounded `1..=4` byte progress blocking overlong encodings, UTF-16 surrogates (`U+D800..U+DFFF`), and truncated sequences.
11. [**`examples/11_merkle_audit.ms`**](examples/11_merkle_audit.ms) — *Google CT / Trillian RFC 6962 Merkle Audit Verifier*: Bounded 30-level CT inclusion proof index & 64-bit hash folding (`pos == used * 8 <= len(proof_bytes)`).
12. [**`examples/12_elf_phdr_bounds.ms`**](examples/12_elf_phdr_bounds.ms) — *Android / gVisor ELF64 `PT_LOAD` Sandbox Loader Guard*: Statically blocks 64-bit segment wrap, `filesz > memsz`, div-by-zero `p_align == 0`, and kernel-space VA wrap.
13. [**`examples/13_slice_frame_copy.ms`**](examples/13_slice_frame_copy.ms) — *Envoy / Chrome WebSocket Bounded Frame Slicer & XOR Unmasker*: Proves zero Heartbleed-style over-read (`offset + 2 + payload_len <= len(wire)`) and RFC 6455 `mask_key[i % 4]` bounds (`52` proof goals).
14. [**`examples/14_lora_dataset_guard.ms`**](examples/14_lora_dataset_guard.ms) — *Jugnu / AI Training Data Sanitizer & Linear Quota*: Proves `linear record BatchQuota` conservation (`accepted + rejected == processed <= max_total`), strips ANSI/NUL poison, and caps training sample lengths (`27` proof goals).
15. [**`examples/15_gmail_mime_header.ms`**](examples/15_gmail_mime_header.ms) — *Gmail / Workspace RFC 5322 Header CRLF & Base64url Guard*: Statically blocks `\r`/`\n`/NUL header injection, caps headers at 998 octets, and proves Base64url decoded ceiling (`31` proof goals).
16. [**`examples/16_maps_geo_bounds.ms`**](examples/16_maps_geo_bounds.ms) — *Google Maps / S2 Micro-Degree Geo-Fence & Slippy Tile Guard*: Proves overflow-free fixed-point coordinates, `zoom <= 22` bit-shift safety (`1 << zoom <= 4194304`), and geo bounding-box containment (`15` proof goals).
17. [**`examples/17_agent_killswitch_gate.ms`**](examples/17_agent_killswitch_gate.ms) — *MeitY / AI Governance Proactive Kill-Switch & Human Approval Gate*: Enforces linear `HumanApprovalToken` consumption and `KillSwitchLatch` zero-side-effect guarantee on `halted` (`16` proof goals).
18. [**`examples/18_oauth_jwt_guard.ms`**](examples/18_oauth_jwt_guard.ms) — *Google OAuth / Entra ID Open-Redirect & JWT `alg=none` Guard*: Blocks `//`, `/\`, `@`, CRLF, and `..` redirects (`CWE-601`), and enforces strict 3-segment Base64url JWT signatures (`sig_len >= 16`, `CWE-347`) (`24` proof goals).
19. [**`examples/19_ssrf_url_guard.ms`**](examples/19_ssrf_url_guard.ms) — *GCP / Azure Metadata IMDS SSRF & Strict IPv4 Guard*: Rejects leading-zero octal bypasses (`0177.0.0.1`), `169.254.169.254`, `127/8`, RFC-1918, `0/8`, CGNAT, and multicast (`CWE-918`) (`25` proof goals).

## Google Security & Infra Showcase Docs

- Technical Showcase Dossier: [**`docs/google_showcase.md`**](docs/google_showcase.md)
- Threat Model, TCB & Wuffs/Kani/Rattle Comparison: [**`docs/threat_model.md`**](docs/threat_model.md)
- Ready-to-Send Google Outreach Draft: [**`docs/google_pitch_email.md`**](docs/google_pitch_email.md)
- Linux / WSL2 / CI Runners: [**`.github/workflows/ci.yml`**](.github/workflows/ci.yml), [**`scripts/verify_rattle_linux.sh`**](scripts/verify_rattle_linux.sh)

## Running Right Now

### One-Command Google Benchmark, SARIF, C99, Fuzz & CVE Gate (19 Flagships + 14 CVEs + 1,401 Fuzz/Diff Cases)

```powershell
E:\mangi_shanti\google_showcase.bat
```

### Live Execution on Windows & Kali Linux (`python` / `ms.bat` / `afl-clang-fast`)

```powershell
E:\mangi_shanti\ms.bat prove examples\06_quic_wire.ms --json
E:\mangi_shanti\ms.bat prove examples\13_slice_frame_copy.ms --sarif
E:\mangi_shanti\ms.bat prove examples\04_cloud_quota.ms --smt2
E:\mangi_shanti\ms.bat emit-c examples\16_maps_geo_bounds.ms --out build_c\maps --name maps_geo
E:\mangi_shanti\ms.bat emit-fuzz examples\19_ssrf_url_guard.ms --out build_fuzz\ssrf --name ssrf_guard
E:\mangi_shanti\ms.bat bench examples\*.ms
E:\mangi_shanti\ms.bat test examples\08_asn1_der.ms
E:\mangi_shanti\ms.bat test examples\18_oauth_jwt_guard.ms
E:\mangi_shanti\ms.bat run examples\03_agent_sandbox.ms --stdin "Agent\x1b[31mOK\n"
E:\mangi_shanti\ms.bat emit-rattle examples\08_asn1_der.ms --out build_rattle\der --name asn1_der
```

### Rust Toolchain Verification

```powershell
cargo check --workspace --all-targets
cargo clippy --workspace --all-targets -- -D warnings
# On Linux, macOS, or Windows with MSVC / Windows SDK `.lib` installed:
cargo test --workspace
```

## VS Code

[Install the VS Code extension](editors/vscode/README.md) for syntax highlighting,
symbol completion and proof diagnostics on unsaved buffers.
