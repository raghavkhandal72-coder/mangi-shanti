const {execFile} = require('node:child_process');
const fs = require('node:fs/promises');
const os = require('node:os');
const path = require('node:path');

// ms-cli returns a nonzero status with valid SARIF for failed proofs.
function parseReport(stdout) {
  const run = JSON.parse(stdout).runs[0];
  if (!Array.isArray(run.results)) throw new Error('Missing SARIF results');
  return run.results.map(item => {
    const region = item.locations?.[0]?.physicalLocation?.region;
    return {
      line: Math.max(0, (region?.startLine || 1) - 1),
      column: Math.max(0, (region?.startColumn || 1) - 1),
      code: item.ruleId,
      message: item.message.text
    };
  });
}

async function verify(binary, text, signal) {
  const dir = await fs.mkdtemp(path.join(os.tmpdir(), 'ms-verify-'));
  try {
    const file = path.join(dir, 'buffer.ms');
    await fs.writeFile(file, text, {mode: 0o600});
    return await new Promise((resolve, reject) => {
      execFile(binary, ['prove', file, '--sarif'],
        {cwd: dir, signal, timeout: 15000, maxBuffer: 4 * 1024 * 1024, windowsHide: true},
        (err, stdout) => {
          try {
            const results = parseReport(stdout);
            if (err && !results.length) throw err;
            resolve(results);
          } catch {
            reject(new Error(err?.code === 'ENOENT'
              ? 'Set mangiShanti.compiler to the absolute path of ms-cli.'
              : 'Verification failed. Check the compiler version and 15 s timeout.'));
          }
        });
    });
  } finally {
    await fs.rm(dir, {recursive: true, force: true});
  }
}
module.exports = {verify, parseReport};
