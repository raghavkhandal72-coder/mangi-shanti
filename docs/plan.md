# Mangi Shanti (`ms`) Compiler Implementation Plan

> **For agentic workers:** Implement natively step-by-step using strict TDD (`cargo test` after each task) strictly inside `E:\mangi_shanti`.

**Goal:** Build a complete, working, zero-dependency Rust compiler toolchain (`ms`) for the **Mangi Shanti** verified programming language modeled after Anthropic's Rattle compiler, including lexer/parser, type & linear move checker, capability effect solver, path-sensitive interval/relational prover, MIR VM test runner, Rattle `.rt`/`.antt` transpiler, and 5 verified showcase `.ms` programs.

**Architecture:** Clean single-workspace Cargo setup (`E:\mangi_shanti\Cargo.toml`) split into focused crates: `ms-syntax` -> `ms-types` -> `ms-mir` -> `ms-prover` -> `ms-vm` -> `ms-rattle` -> `ms-cli` (`ms` binary). Every layer mirrors the corresponding stage in `E:\rattle\rattle\compiler` and compiles/runs locally on Windows with `rustc 1.99.1` / `cargo 1.99.1`.

**Tech Stack:** Rust 2021 edition, `cargo`, `rustc` (`std` only, zero external crates for instant offline builds).

**Spec:** [design.md](file:///E:/mangi_shanti/docs/design.md)

## Global Constraints

- Write ALL project files strictly inside `E:\mangi_shanti` (NEVER inside `C:\`).
- Use `std` only in `Cargo.toml` (`dependencies` across workspace crates only, zero crates.io network dependencies).
- Run `cargo test` via `run_workflow` with `Cwd: "E:\\mangi_shanti"` after every task.
- Reject unproved arithmetic overflow, out-of-bounds indexing, use-after-move, capability escalation, or broken invariants statically in `ms-prover` before `ms run` executes.
- Maintain exact diagnostic spans (`line:col`) on parse, type, move, capability, and proof errors.

## Review Focus

1. **Shift & arithmetic boundary bugs (`0 - 1`, `u8::MAX + 1`, `1 << 64`):** `ms-prover` must evaluate wrapping vs mathematical intervals for `u8`/`u16`/`u32`/`u64`/`i64` and reject possible underflow/overflow unless guard conditions (`if a > 0`, `while i < n`) narrow the interval.
2. **Off-by-one slice indexing (`buf[len]` vs `buf[i]` inside `while i < len`):** `ms-prover` relational difference constraints (`i - len <= -1`) must allow `buf[i]` inside `i < len(buf)` and reject `buf[i + 1]` or `buf[i]` after the loop exits (`i >= len`).
3. **False loop-invariant passes where loop exit violates `ensures`:** `ms-prover` must check BOTH base-case entry AND inductive step (`I && cond => body keeps I`), then project ONLY `I && !cond` after the loop (dropping transient branch assumptions).
4. **Use-after-move or leaked `linear record` across conditional branches:** If one `if` arm moves a `linear` or `buf` variable and the other doesn't, joining arms must detect partial move / mismatch and refuse subsequent reads or double-moves.
5. **Capability smuggling through helper calls or non-total recursion:** A pure function (`uses []`) calling a function with `uses [stdout]` must fail capability verification, and a `@total` function calling itself without strictly smaller measure or running a `while` loop without `decreases` must fail termination verification.

---

### Task 1: Workspace Scaffold & `ms-syntax` (Lexer + AST + Parser)

**Files:**
- Create: `E:\mangi_shanti\Cargo.toml`
- Create: `E:\mangi_shanti\crates\ms-syntax\Cargo.toml`
- Create: `E:\mangi_shanti\crates\ms-syntax\src\token.rs`
- Create: `E:\mangi_shanti\crates\ms-syntax\src\lexer.rs`
- Create: `E:\mangi_shanti\crates\ms-syntax\src\ast.rs`
- Create: `E:\mangi_shanti\crates\ms-syntax\src\parser.rs`
- Create: `E:\mangi_shanti\crates\ms-syntax\src\lib.rs`

**Produces:** `Token`, `TokenKind`, `Span`, `Program`, `Item`, `RecordDef`, `FnDef`, `TestDef`, `Stmt`, `Expr`, `TypeExpr`, `Capability`, `parse_program(&str) -> Result<Program, Vec<SyntaxError>>`.

- [ ] Write failing unit tests in `crates/ms-syntax/src/lib.rs` testing keyword recognition, `record` with `invariant`, `fn` with `@total`/`uses [...]`/`requires`/`ensures`, `while` with `invariant`/`decreases`, indexing, and malformed-token error spans.
- [ ] Implement fast keyword lookup, UTF-8 span lexer (`lexer.rs`), full AST nodes (`ast.rs`), and Pratt/recursive-descent parser (`parser.rs`).
- [ ] Run `cargo test -p ms-syntax` -> PASS.

---

### Task 2: `ms-types` (Type Resolution, Linear/Move & Borrow-Lite Checker, Capability Lattice)

**Files:**
- Create: `E:\mangi_shanti\crates\ms-types\Cargo.toml`
- Create: `E:\mangi_shanti\crates\ms-types\src\types.rs`
- Create: `E:\mangi_shanti\crates\ms-types\src\checker.rs`
- Create: `E:\mangi_shanti\crates\ms-types\src\lib.rs`

**Consumes:** `ms_syntax::ast::*`.  
**Produces:** `CheckedProgram`, `Ty`, `MoveState`, `CapabilitySet`, `check_program(&Program) -> Result<CheckedProgram, Vec<TypeError>>`.

- [ ] Write failing tests covering: (a) type mismatch errors, (b) `buf`/`linear record` use-after-move across straight-line & `if/else` branch merge, (c) leaked `linear record` on return/scope exit, (d) `uses []` caller invoking `uses [stdout]` callee (`CapabilityViolation`), (e) valid `old(...)`, `len(...)`, `result` in contracts.
- [ ] Implement type table, linear/affine move analyzer across branch joins, and capability subset validation.
- [ ] Run `cargo test -p ms-types` -> PASS.

---

### Task 3: `ms-mir` (Structured MIR Lowering)

**Files:**
- Create: `E:\mangi_shanti\crates\ms-mir\Cargo.toml`
- Create: `E:\mangi_shanti\crates\ms-mir\src\ir.rs`
- Create: `E:\mangi_shanti\crates\ms-mir\src\lower.rs`
- Create: `E:\mangi_shanti\crates\ms-mir\src\lib.rs`

**Consumes:** `ms_types::CheckedProgram`.  
**Produces:** `MirProgram`, `MirFunction`, `BasicStmt`, `Place`, `Rvalue`, `BinOp`, `UnOp`, `lower_program(&CheckedProgram) -> MirProgram`.

- [ ] Write failing tests checking MIR lowering of locals, assignments, index projections, loops (`While { cond, invariants, decreases, body }`), calls, and contract predicates.
- [ ] Implement deterministic AST-to-structured-MIR lowering preserving source spans and type bounds.
- [ ] Run `cargo test -p ms-mir` -> PASS.

---

### Task 4: `ms-prover` (Path-Sensitive Interval + Relational Constraint & Contract Prover)

**Files:**
- Create: `E:\mangi_shanti\crates\ms-prover\Cargo.toml`
- Create: `E:\mangi_shanti\crates\ms-prover\src\domain.rs`
- Create: `E:\mangi_shanti\crates\ms-prover\src\solver.rs`
- Create: `E:\mangi_shanti\crates\ms-prover\src\verify.rs`
- Create: `E:\mangi_shanti\crates\ms-prover\src\lib.rs`

**Consumes:** `ms_mir::MirProgram`.  
**Produces:** `ProofReport`, `GoalOutcome`, `verify_program(&MirProgram) -> Result<ProofReport, Vec<ProofError>>`.

- [ ] Write failing tests covering all 5 Review Focus edge cases: (a) arithmetic overflow/underflow rejected without guard & accepted with `if`/`requires` guard, (b) `buf[len]` rejected & `buf[i]` accepted inside `while i < len(buf)` then rejected after loop, (c) bogus loop invariant fails induction, valid invariant proves postcondition, (d) missing/non-decreasing `decreases` rejected under `@total`, (e) `record` invariant checked on creation and field update, (f) callee `requires` + `ensures` instantiation with `old(...)` & `result`.
- [ ] Implement `Interval` + relational difference bounds (`var - var <= c` & `var + c <= var`) abstract domain (`domain.rs`), expression/condition refiner (`solver.rs`), and function/loop/contract verifier emitting detailed `ProofReport` (`verify.rs`).
- [ ] Run `cargo test -p ms-prover` -> PASS.

---

### Task 5: `ms-vm` (Zero-Panic Deterministic MIR Interpreter & Test Harness)

**Files:**
- Create: `E:\mangi_shanti\crates\ms-vm\Cargo.toml`
- Create: `E:\mangi_shanti\crates\ms-vm\src\vm.rs`
- Create: `E:\mangi_shanti\crates\ms-vm\src\lib.rs`

**Consumes:** `ms_mir::MirProgram`.  
**Produces:** `VmValue`, `SyscallAuditEntry`, `RunOutcome`, `run_function`, `run_all_tests`.

- [ ] Write failing tests executing `main` and `@test` blocks with `bytes`/`buf`/`record`, checking runtime overflow/OOB trap safety, capability enforcement (`IoCapViolation`), and captured `stdout` / `audit` logs.
- [ ] Implement deterministic stack/heap-safe VM with exact checked arithmetic, slice/vec operations, syscall hooks (`read_stdin`, `write_stdout`, `emit_audit`), and `ExecutionTrace`.
- [ ] Run `cargo test -p ms-vm` -> PASS.

---

### Task 6: `ms-rattle` (Rattle `.rt` + AnTT `specs/` / `proofs/` + `BUILD.bazel` Exporter)

**Files:**
- Create: `E:\mangi_shanti\crates\ms-rattle\Cargo.toml`
- Create: `E:\mangi_shanti\crates\ms-rattle\src\emit.rs`
- Create: `E:\mangi_shanti\crates\ms-rattle\src\lib.rs`

**Consumes:** `ms_types::CheckedProgram`, `ms_prover::ProofReport`.  
**Produces:** `RattleBundle`, `emit_rattle_crate(&CheckedProgram, &str) -> RattleBundle`, `write_bundle_to_dir`.

- [ ] Write failing tests checking generated `BUILD.bazel`, `src/lib.rt` (or `src/main.rt`), `specs/Lib.antt`, `proofs/Invariants.antt`, and `proofs/Lib.antt` structure, `#![total]` / `#![never_panics]` attributes, and `requires`/`ensures` AnTT formatting.
- [ ] Implement Rattle/AnTT transpiler emitter mapping `.ms` types, invariants, contracts, and functions to authentic Rattle crate layout.
- [ ] Run `cargo test -p ms-rattle` -> PASS.

---

### Task 7: `ms-cli` (`ms` Binary), 5 Google-Grade Examples, README & End-to-End Integration Tests

**Files:**
- Create: `E:\mangi_shanti\crates\ms-cli\Cargo.toml`
- Create: `E:\mangi_shanti\crates\ms-cli\src\main.rs`
- Create: `E:\mangi_shanti\crates\ms-cli\tests\e2e.rs`
- Create: `E:\mangi_shanti\examples\01_varint_wire.ms`
- Create: `E:\mangi_shanti\examples\02_integrity_crypto.ms`
- Create: `E:\mangi_shanti\examples\03_agent_sandbox.ms`
- Create: `E:\mangi_shanti\examples\04_cloud_quota.ms`
- Create: `E:\mangi_shanti\examples\05_aidc_tspl.ms`
- Create: `E:\mangi_shanti\README.md`

**Produces:** Working `ms.exe` supporting `check`, `prove`, `run`, `test`, `emit-rattle`; passing `cargo test --workspace`; clean verified execution of all 5 `.ms` examples and Rattle export smoke test.

- [ ] Write end-to-end integration tests running `check`, `prove`, `test`, `run`, and `emit-rattle` on all 5 examples plus negative tests verifying invalid programs are rejected with crisp diagnostics.
- [ ] Implement `ms-cli`, all 5 Google-grade `.ms` examples, and `E:\mangi_shanti\README.md`.
- [ ] Run `cargo test --workspace` and invoke `cargo run -p ms-cli -- ...` across all 5 examples -> all PASS.
