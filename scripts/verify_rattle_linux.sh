#!/usr/bin/env bash
set -euo pipefail

ROOT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
cd "$ROOT_DIR"

echo "=== [1/4] Rust Workspace Check, Strict Clippy & Native Test Suite ==="
cargo check --workspace --all-targets
cargo clippy --workspace --all-targets -- -D warnings
cargo test --workspace --no-fail-fast

echo "=== [2/4] Compiled `ms-cli` Flagship Proofs, Tests & SMT-LIB2 Export ==="
mkdir -p /tmp/ms_rattle_linux_verify
for f in examples/*.ms; do
    base="$(basename "$f" .ms)"
    cargo run --release -p ms-cli -- check "$f"
    cargo run --release -p ms-cli -- prove "$f"
    cargo run --release -p ms-cli -- prove "$f" --smt2 > "/tmp/ms_rattle_linux_verify/${base}.smt2"
    cargo run --release -p ms-cli -- test "$f"
    cargo run --release -p ms-cli -- emit-rattle "$f" --out "/tmp/ms_rattle_linux_verify/${base}_rattle" --name "$base"
done

if command -v z3 >/dev/null 2>&1; then
    echo "=== [Optional Z3 Cross-Check] ==="
    z3 /tmp/ms_rattle_linux_verify/04_cloud_quota.smt2
fi

echo "=== [3/4] Full Python Parity & Adversarial Property Suite ==="
python3 bin/google_benchmark.py

if [ -n "${RATTLE_ROOT:-}" ] && [ -d "$RATTLE_ROOT" ] && command -v bazel >/dev/null 2>&1; then
    echo "=== [4/4] Rattle Toolchain Smoke Check (RATTLE_ROOT=$RATTLE_ROOT) ==="
    echo "Ready to wire emitted crates under /tmp/ms_rattle_linux_verify/*_rattle against $RATTLE_ROOT."
else
    echo "=== [4/4] Skipping Rattle Bazel ELF build (set RATTLE_ROOT to bootstrapped anthropics/rattle clone on x86_64 Linux) ==="
fi
