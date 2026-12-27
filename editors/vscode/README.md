# Mangi Shanti for VS Code

Open a trusted folder containing .ms files. The extension colors syntax and
completes language keywords and local function, record and constant names.
It invokes the Rust compiler directly, with no language server or network service.

1. Build the compiler from the repository root with `cargo build -p ms-cli --release`.
2. Install the VSIX with **Extensions → Install from VSIX…** or open
   `editors/vscode` in VS Code and launch the Extension Development Host with F5.
3. In user settings set `mangiShanti.compiler` to the absolute path of
   `target/release/ms-cli` (Windows uses ms-cli.exe), or put it on PATH.
4. Open `examples/04_cloud_quota.ms`. Edit a contract and check Problems.
   **Mangi Shanti: Verify Current File** runs immediately.

Live checks run after a 500 ms pause. Disable `mangiShanti.live` for manual
checks only. The extension writes a private temporary copy, runs
`ms-cli prove <copy> --sarif` with a 15 second deadline and removes it after
the check. It never runs the source program. Workspace trust is required.

For development, run `cargo build -p ms-cli` from the repo root and then
`npm test` here. Package with `npx @vscode/vsce package --no-dependencies`.
