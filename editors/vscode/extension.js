const vscode = require('vscode');
const {verify} = require('./verify');
const language = 'mangi-shanti';
const words = 'fn pub record linear const let mut if else while return true false as requires ensures invariant decreases uses result old u64 bytes bool buf'.split(' ');

exports.activate = function(context) {
  const diagnostics = vscode.languages.createDiagnosticCollection(language);
  const jobs = new Map();
  const config = doc => vscode.workspace.getConfiguration('mangiShanti', doc.uri);

  function cancel(doc) {
    const job = jobs.get(doc);
    if (job) {
      clearTimeout(job.timer);
      job.controller.abort();
      jobs.delete(doc);
    }
    diagnostics.delete(doc.uri);
  }

  function schedule(doc, manual = false) {
    cancel(doc);
    if (doc.languageId !== language || !vscode.workspace.isTrusted ||
        (!manual && !config(doc).get('live'))) return;
    const job = {controller: new AbortController()};
    jobs.set(doc, job);
    job.timer = setTimeout(async () => {
      try {
        const items = await verify(config(doc).get('compiler'), doc.getText(), job.controller.signal);
        if (jobs.get(doc) !== job) return;
        diagnostics.set(doc.uri, items.map(item => {
          const pos = doc.validatePosition(new vscode.Position(item.line, item.column));
          const range = doc.getWordRangeAtPosition(pos) ||
            doc.validateRange(new vscode.Range(pos, pos.translate(0, 1)));
          const d = new vscode.Diagnostic(range, item.message, vscode.DiagnosticSeverity.Error);
          d.code = item.code;
          d.source = 'ms-cli';
          return d;
        }));
        if (manual) vscode.window.setStatusBarMessage('Mangi Shanti · ' +
          (items.length ? items.length + ' diagnostics' : 'Verified'), 4000);
      } catch (err) {
        if (jobs.get(doc) === job) diagnostics.set(doc.uri, [
          new vscode.Diagnostic(new vscode.Range(0,0,0,1), err.message, vscode.DiagnosticSeverity.Warning)
        ]);
      } finally {
        if (jobs.get(doc) === job) jobs.delete(doc);
      }
    }, manual ? 0 : 500);
  }
  const refresh = () => vscode.workspace.textDocuments.forEach(doc => schedule(doc));
  context.subscriptions.push(diagnostics,
    vscode.commands.registerCommand('mangiShanti.verify', () => {
      const doc = vscode.window.activeTextEditor?.document;
      if (doc) schedule(doc, true);
    }),
    vscode.languages.registerCompletionItemProvider(language, {
      provideCompletionItems(doc) {
        const symbols = Array.from(doc.getText().matchAll(/\b(?:fn|record|const)\s+(\w+)/g), m => m[1]);
        return [...new Set([...words, ...symbols])].map(name => new vscode.CompletionItem(name,
          words.includes(name) ? vscode.CompletionItemKind.Keyword : vscode.CompletionItemKind.Reference));
      }
    }),
    vscode.workspace.onDidOpenTextDocument(doc => schedule(doc)),
    vscode.workspace.onDidChangeTextDocument(e => schedule(e.document)),
    vscode.workspace.onDidCloseTextDocument(cancel),
    vscode.workspace.onDidChangeConfiguration(e => {
      if (e.affectsConfiguration('mangiShanti')) refresh();
    }),
    {dispose() { for (const doc of jobs.keys()) cancel(doc); }}
  );
  refresh();
};
