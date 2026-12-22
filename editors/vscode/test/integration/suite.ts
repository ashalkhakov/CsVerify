// In VS Code: saving a file verifies its project, and the verifier's errors are diagnostics at the code, from its
// start to its end; fixed, they go.

import * as assert from 'assert';
import * as path from 'path';
import * as vscode from 'vscode';
import type { Api } from '../../src/extension';

async function write(file: vscode.Uri, text: string): Promise<void> {
    const doc = await vscode.workspace.openTextDocument(file);
    const editor = await vscode.window.showTextDocument(doc);
    await editor.edit(e => e.replace(new vscode.Range(0, 0, doc.lineCount, 0), text));
    assert.ok(await doc.save(), `${file.fsPath} not saved`);
}

/** Saves the file, and waits for its project to be verified (the extension's delay, then the run). */
async function save(api: Api, file: vscode.Uri, text: string): Promise<vscode.Diagnostic[]> {
    await write(file, text);
    await new Promise(r => setTimeout(r, 1000));
    await api.idle();
    return vscode.languages.getDiagnostics(file).filter(d => d.source === 'csverify');
}

export async function run(): Promise<void> {
    const extension = vscode.extensions.getExtension<Api>('ashalkhakov.csverify');
    assert.ok(extension, 'the extension is not installed');
    const api = await extension.activate();
    const root = vscode.workspace.workspaceFolders![0].uri;
    const calls = vscode.Uri.joinPath(root, 'App', 'Calls.cs');
    const project = vscode.Uri.joinPath(root, 'App', 'App.csproj');
    assert.equal(api.projectOf(calls.fsPath), project.fsPath);

    // (a call on two lines, whose precondition fails, and an index that may be out of range)
    let found = await save(api, calls, `using CsVerify;
namespace App;
public static class Calls
{
    static int Half(int n) { Spec.Requires(n > 0); return n / 2; }
    public static int Use(int m)
    {
        return Half(
            m);
    }
    public static int First(int[] a) => a[0];
}
`);
    const byCode = (code: string) => found.find(d => d.code === code);
    const call = byCode('CSV1001');
    assert.ok(call, `no CSV1001 in ${JSON.stringify(found.map(d => [d.code, d.message]))}; the build's output:\n${api.output()}`);
    assert.equal(call.severity, vscode.DiagnosticSeverity.Error);
    assert.deepEqual([call.range.start.line, call.range.start.character, call.range.end.line, call.range.end.character], [7, 15, 8, 14]);
    assert.match(call.message, /^'Half\( m\)' might throw/);
    const index = byCode('CSV1003');
    assert.ok(index);
    assert.deepEqual([index.range.start.line, index.range.start.character, index.range.end.line, index.range.end.character], [10, 40, 10, 44]);
    // (the project's own: on its file)
    const whole = vscode.languages.getDiagnostics(project).filter(d => d.source === 'csverify');
    assert.deepEqual(whole.map(d => d.code), ['CSV1000']);

    // fixed: they go, the project's too
    found = await save(api, calls, `using CsVerify;
namespace App;
public static class Calls
{
    static int Half(int n) { Spec.Requires(n > 0); return n / 2; }
    public static int Use(int m)
    {
        Spec.Requires(m > 0);
        return Half(m);
    }
    public static int First(int[] a) { Spec.Requires(a.Length > 0); return a[0]; }
}
`);
    assert.deepEqual(found.map(d => d.code), []);
    assert.deepEqual(vscode.languages.getDiagnostics(project).filter(d => d.source === 'csverify').map(d => d.code), []);

    // a project that doesn't use CsVerify: nothing reported, and the build's own errors aren't the extension's
    const rows = vscode.Uri.joinPath(root, 'Plain', 'Rows.cs');
    found = await save(api, rows, 'public static class Rows { public static int First(int[] a) => a[0]; }\n');
    assert.deepEqual(found, []);
    console.log(`csverify integration: OK (${path.basename(root.fsPath)})`);
}
