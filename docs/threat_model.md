# Mangi Shanti (`ms`) — Threat Model, Trusted Computing Base (TCB) & Engineering Tradeoffs

This document gives reviewers an explicit, non-hyped engineering view of what **Mangi Shanti** statically proves, what sits inside its Trusted Computing Base, how its abstract domain behaves, and how it compares to **Google Wuffs**, **Rust + Kani**, and **Anthropic Rattle / AnTT**.

---

## 1. Threat Model & Proven Bug Classes

Mangi Shanti targets **untrusted-input parsing**, **resource/quota conservation**, and **capability-confined AI agent tool boundaries** under the following guarantees:

| Security Property | Mechanism | Enforcement Stage |
| :--- | :--- | :--- |
| Integer overflow / underflow / narrowing cast wrap | Exact interval & symbolic affine range checks (`+`, `-`, `*`, `as`) | Static prover (`ms-prover`) |
| Division / modulo by zero & out-of-width bit shifts | Nonzero divisor `[lo > 0 \|\| hi < 0]` & shift width `0..width` | Static prover (`ms-prover`) |
| Out-of-bounds byte-slice & array indexing | Path-sensitive DBM (`idx - len <= -1`) & affine cancellation | Static prover (`ms-prover`) |
| Infinite loop / algorithmic complexity DoS | `@total` requires `decreases { m }` strictly `<` & `>= 0` | Static prover (`ms-prover`) |
| Leaked capability / billing handles & double-spends | `linear record` must be unpacked/returned cleanly across all `if/else` paths | Static move checker (`ms-types`) |
| Side-effect / syscall smuggling | `uses [...]` lattice requires `callee.uses ⊆ caller.uses` | Static cap checker (`ms-types`) + VM runtime check (`ms-vm`) |

---

## 2. Trusted Computing Base (TCB) & Scope Boundaries

### Inside the TCB
1. `ms-syntax` parser & `ms-types` type/linear/capability checker.
2. `ms-mir` AST-to-MIR lowering.
3. `ms-prover` abstract transfer functions (Interval + Floyd-Warshall DBM + Affine pivot elimination) and `ms-vm` runtime interpreter (for VM execution).
4. Optional external verification paths:
   - **External SMT Solver (`--smt2`):** Users can cross-check straight-line `QF_NIA` preconditions, record invariants, SSA bindings, and postconditions independently using **Z3** without trusting `ms-prover`.
   - **Rattle / AnTT Target (`emit-rattle`):** Emits `.rt` / `.antt` / `BUILD.bazel` artifacts targeting Rattle's proof-checked x86-64 pipeline (`E:\rattle`), though end-to-end Rattle compilation itself requires x86-64 Linux Bazel bootstrap.

### Explicit Non-Goals / Known Soundness Boundaries
- **Non-linear polynomial arithmetic inside arbitrary invariants:** Products of two symbolic variables inside general invariants fall back to interval bounds rather than Gröbner-basis reasoning (and the prover rejects any unproved goal instead of guessing true).
- **Concurrency & shared mutable aliasing:** Mangi Shanti intentionally omits multi-threaded shared-memory data races by restricting mutation to owned local state / `mut` parameters and tracking explicit linear handoffs.
- **No external crates:** Zero third-party Cargo dependencies keep supply-chain risk minimal (`Cargo.lock` covers workspace crates only).

---

## 3. Comparison With Existing Verified Systems Toolchains

| Dimension | Google **Wuffs** | **Rust + Kani / Prusti** | Anthropic **Rattle / AnTT** | **Mangi Shanti (`ms`)** |
| :--- | :--- | :--- | :--- | :--- |
| Primary Focus | Zero-CVE C/C++ codecs & image parsers | General Rust CBMC/Viper verification | Full-stack proof-carrying x86-64 ELF | Linear ownership + capabilities + instant bounds/termination + Rattle export |
| Proof Engine | Fast interval / bounds flow | Bounded model checking / SMT | Dependent cubical type theory (AnTT) | Interval + DBM + Affine solver + SMT-LIB 2.6 (`--smt2`) |
| Termination (`@total`) | Bounded loops / recursion bans | Optional termination flags | First-class (`#[total]`, measures) | First-class (`@total` + `decreases` check) |
| Linear non-`Drop` types | Manual cleanup | Affine (`Drop` default) | Linear by default (`#[must_use]`+) | Explicit `linear record` across branches |
| Effect / Syscall Confinement | Hermetic C subsets | Unsafe / crate audit | `always io` (`OnlyTransfers`) | Static `uses [...]` lattice + audited VM |
| Setup / Build Footprint | Custom compiler | LLVM + CBMC / JVM | Multi-hour Bazel + Lean/AnTT | Single `std`-only Rust workspace + Python CLI |
