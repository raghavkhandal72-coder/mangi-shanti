#!/usr/bin/env bash
set -euo pipefail

ROOT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
cd "$ROOT_DIR"

echo "=== [1/4] Rust Workspace Check, Strict Clippy & Native Test Suite ==="
cargo check --workspace --all-targets
cargo clippy --workspace --all-targets -- -D warnings
cargo test --workspace --no-fail-fast

echo "=== [2/4] Compiled `ms-cli` Flagship Proofs, SARIF, Bench, Tests & SMT-LIB2 Export ==="
mkdir -p /tmp/ms_rattle_linux_verify
cargo build --release -p ms-cli
MS_BIN="./target/release/ms-cli"
for f in examples/*.ms; do
    base="$(basename "$f" .ms)"
    "$MS_BIN" check "$f"
    "$MS_BIN" prove "$f" --sarif-out "/tmp/ms_rattle_linux_verify/${base}.sarif.json"
    "$MS_BIN" prove "$f" --smt2 > "/tmp/ms_rattle_linux_verify/${base}.smt2"
    "$MS_BIN" test "$f"
    "$MS_BIN" emit-rattle "$f" --out "/tmp/ms_rattle_linux_verify/${base}_rattle" --name "$base"
    "$MS_BIN" emit-c "$f" --out "/tmp/ms_rattle_linux_verify/${base}_c" --name "$base"
    "$MS_BIN" emit-fuzz "$f" --out "/tmp/ms_rattle_linux_verify/${base}_fuzz" --name "$base"
    if command -v gcc >/dev/null 2>&1; then
        safe="ms_${base}"
        gcc -std=c99 -O2 -Wall -Wextra -Werror -fsanitize=undefined "/tmp/ms_rattle_linux_verify/${base}_c/${safe}.c" "/tmp/ms_rattle_linux_verify/${base}_c/${safe}_test.c" -o "/tmp/ms_rattle_linux_verify/${base}_c/${safe}_test"
        "/tmp/ms_rattle_linux_verify/${base}_c/${safe}_test"
        gcc -std=c99 -O2 -Wall -Wextra -Werror -fsanitize=undefined -DMS_FUZZ_STANDALONE "/tmp/ms_rattle_linux_verify/${base}_fuzz/${safe}.c" "/tmp/ms_rattle_linux_verify/${base}_fuzz/${safe}_fuzz.c" -o "/tmp/ms_rattle_linux_verify/${base}_fuzz/${safe}_smoke"
        "/tmp/ms_rattle_linux_verify/${base}_fuzz/${safe}_smoke" "/tmp/ms_rattle_linux_verify/${base}_fuzz/corpus"/*.bin
    fi
done
"$MS_BIN" bench examples/*.ms

if command -v z3 >/dev/null 2>&1; then
    echo "=== [Optional Z3 Cross-Check across straight-line modules] ==="
    for b in 04_cloud_quota 05_aidc_tspl 07_mcp_policy_guard 13_slice_frame_copy 14_lora_dataset_guard 15_gmail_mime_header 16_maps_geo_bounds 17_agent_killswitch_gate 18_oauth_jwt_guard 19_ssrf_url_guard; do
        echo "--- z3 ${b}.smt2 ---"
        z3 "/tmp/ms_rattle_linux_verify/${b}.smt2"
    done
fi

echo "=== [3/4] Full Python Parity & Adversarial Property Suite ==="
python3 bin/google_benchmark.py

if [ -n "${RATTLE_ROOT:-}" ] && [ -d "$RATTLE_ROOT" ] && command -v bazel >/dev/null 2>&1; then
    echo "=== [4/4] Rattle Toolchain Smoke Check (RATTLE_ROOT=$RATTLE_ROOT) ==="
    echo "Ready to wire emitted crates under /tmp/ms_rattle_linux_verify/*_rattle against $RATTLE_ROOT."
else
    echo "=== [4/4] Skipping Rattle Bazel ELF build (set RATTLE_ROOT to bootstrapped anthropics/rattle clone on x86_64 Linux) ==="
fi
