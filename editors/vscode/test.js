const {test} = require('node:test');
const assert = require('node:assert/strict');
const path = require('node:path');
const {readFile} = require('node:fs/promises');
const {verify, parseReport} = require('./verify');
const binary = process.env.MS_CLI || path.resolve(__dirname, '../../target/debug/ms-cli' + (process.platform === 'win32' ? '.exe' : ''));
test('syntax errors use zero-based positions', async () => {
  const [error] = await verify(binary, '\nfn bad( {');
  assert.equal(error.code, 'MS-SYNTAX');
  assert.equal(error.line, 1);
  assert.equal(error.column, 8);
});
test('verified program clears diagnostics', async () => {
  const text = await readFile(path.join(__dirname, '../../examples/04_cloud_quota.ms'), 'utf8');
  assert.deepEqual(await verify(binary, text), []);
});
test('invalid output and missing compiler do not pass', async () => {
  assert.throws(() => parseReport('{}'));
  await assert.rejects(verify('missing-ms-cli-binary', ''), /mangiShanti.compiler/);
});
