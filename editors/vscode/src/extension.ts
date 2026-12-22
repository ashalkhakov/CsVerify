// CsVerify in VS Code: a project is verified when one of its files is saved (or on the command), by its own build
// with CsVerifyEnabled=true, and the verifier's diagnostics are VS Code's, at the code they are about.

import * as path from 'path';
import * as vscode from 'vscode';
import { inWorkspace, projectOf, startBuild, usesCsVerify, Run } from './build';
import { parseBuildOutput, Finding } from './output';

/** What the tests ask of the extension. */
export interface Api {
    verify(project: string): Promise<void>;
    /** Resolves when no project is being verified or waiting to be. */
    idle(): Promise<void>;
    projectOf(file: string): string | undefined;
    /** The builds' output so far, as the output channel has it. */
    output(): string;
}

/** A project's verification: the run going on, one asked for after it, and the files its diagnostics are on. */
interface ProjectState {
    run?: Run;
    again: boolean;
    timer?: NodeJS.Timeout;
    files: Set<string>;
    /** Resolved when the project is idle. */
    waiters: (() => void)[];
}

export function activate(context: vscode.ExtensionContext): Api {
    const diagnostics = vscode.languages.createDiagnosticCollection('csverify');
    const output = vscode.window.createOutputChannel('CsVerify');
    const status = vscode.window.createStatusBarItem(vscode.StatusBarAlignment.Left, 0);
    status.name = 'CsVerify';
    status.command = 'csverify.showOutput';
    context.subscriptions.push(diagnostics, output, status);

    const projects = new Map<string, ProjectState>();
    let log = '';
    const config = () => vscode.workspace.getConfiguration('csverify');
    const stateOf = (project: string) => {
        let s = projects.get(project);
        if (!s) {
            s = { again: false, files: new Set(), waiters: [] };
            projects.set(project, s);
        }
        return s;
    };
    const busy = () => [...projects.values()].some(s => s.run || s.timer);

    const show = (icon: string, text: string, tooltip: string) => {
        status.text = `$(${icon}) ${text}`;
        status.tooltip = tooltip;
        status.show();
    };

    const rootOf = (file: string) => vscode.workspace.getWorkspaceFolder(vscode.Uri.file(file))?.uri.fsPath;
    const findProject = (file: string) => projectOf(file, rootOf(file));

    /** The diagnostics of a run of the project: in place of its last run's. */
    const publish = (project: string, state: ProjectState, findings: Finding[]) => {
        const dir = path.dirname(project);
        const folders = (vscode.workspace.workspaceFolders ?? []).map(f => f.uri.fsPath);
        const byFile = new Map<string, vscode.Diagnostic[]>();
        for (const f of findings) {
            const file = f.file ? inWorkspace(path.resolve(dir, f.file), folders) : project;
            const range = f.range
                ? new vscode.Range(f.range.startLine - 1, f.range.startColumn - 1, f.range.endLine - 1, Math.max(f.range.endColumn - 1, 0))
                : new vscode.Range(0, 0, 0, 0);
            const d = new vscode.Diagnostic(range, f.message,
                f.severity === 'error' ? vscode.DiagnosticSeverity.Error : vscode.DiagnosticSeverity.Warning);
            d.source = 'csverify';
            d.code = f.code;
            const list = byFile.get(file) ?? [];
            list.push(d);
            byFile.set(file, list);
        }
        for (const file of state.files) {
            if (!byFile.has(file)) {
                diagnostics.delete(vscode.Uri.file(file));
            }
        }
        for (const [file, list] of byFile) {
            diagnostics.set(vscode.Uri.file(file), list);
        }
        state.files = new Set(byFile.keys());
    };

    const verify = async (project: string): Promise<void> => {
        const state = stateOf(project);
        if (state.timer) {
            clearTimeout(state.timer);
            state.timer = undefined;
        }
        // (a run going on verifies what was there when it began: the project is verified again when it ends. Not
        // stopped: a build stopped halfway may leave the verifier's cache half written)
        if (state.run) {
            state.again = true;
            return new Promise(resolve => state.waiters.push(resolve));
        }
        const name = path.basename(project, '.csproj');
        const extra = config().get<string[]>('buildArguments', []);
        const dotnet = config().get<string>('dotnetPath', 'dotnet') || 'dotnet';
        show('sync~spin', `CsVerify: ${name}`, `Verifying ${project}`);
        output.appendLine(`> ${dotnet} build ${project} -p:CsVerifyEnabled=true ${extra.join(' ')}`.trimEnd());
        const run = startBuild(dotnet, project, extra, text => { output.append(text); log += text; });
        state.run = run;
        const { output: text, code } = await run.done;
        state.run = undefined;
        if (code !== null) {
            const { findings, summaries } = parseBuildOutput(text);
            const errors = findings.filter(f => f.severity === 'error').length;
            if (summaries.length > 0 || findings.length > 0) {
                publish(project, state, findings);
                const summary = summaries.join('; ');
                show(errors > 0 ? 'error' : 'pass', `CsVerify: ${name}${errors > 0 ? ` ${errors} error(s)` : ''}`,
                    summary !== '' ? `${name}: ${summary}` : `${name} is not verified`);
            } else if (code !== 0) {
                // (the build failed before the verifier: the compiler's errors, which the C# extension shows)
                show('warning', `CsVerify: ${name} doesn't build`, `${name} doesn't build, so it isn't verified: see the output`);
            } else if (usesCsVerify(project)) {
                // (verified before, and nothing it depends on changed since: what it reported then stands)
                show('pass', `CsVerify: ${name}`, `${name}: up to date`);
            } else {
                show('circle-slash', `CsVerify: ${name}`, `${name} doesn't use CsVerify: reference the CsVerify package to verify it`);
            }
            output.appendLine(`(exit code ${code})`);
        }
        if (state.again) {
            state.again = false;
            await verify(project);
        }
        // (when no other run is to follow)
        if (!state.run && !state.timer) {
            state.waiters.splice(0).forEach(w => w());
        }
    };

    /** Verify the project soon: saving several files at once verifies it once. */
    const schedule = (project: string) => {
        const state = stateOf(project);
        if (state.timer) {
            clearTimeout(state.timer);
        }
        state.timer = setTimeout(() => {
            state.timer = undefined;
            void verify(project);
        }, config().get<number>('delay', 500));
    };

    context.subscriptions.push(
        vscode.workspace.onDidSaveTextDocument(doc => {
            if (!config().get<boolean>('verifyOnSave', true) || doc.uri.scheme !== 'file' || !doc.fileName.toLowerCase().endsWith('.cs')) {
                return;
            }
            const project = findProject(doc.fileName);
            if (project) {
                schedule(project);
            }
        }),
        vscode.commands.registerCommand('csverify.verifyProject', async (uri?: vscode.Uri) => {
            const file = uri?.fsPath ?? vscode.window.activeTextEditor?.document.fileName;
            let project = file?.toLowerCase().endsWith('.csproj') ? file : file ? findProject(file) : undefined;
            if (!project) {
                const all = await vscode.workspace.findFiles('**/*.csproj', '**/{bin,obj,node_modules}/**');
                const pick = await vscode.window.showQuickPick(all.map(u => u.fsPath).sort(), { placeHolder: 'The project to verify' });
                project = pick;
            }
            if (project) {
                await verify(project);
            }
        }),
        vscode.commands.registerCommand('csverify.clear', () => {
            diagnostics.clear();
            projects.forEach(s => s.files.clear());
            status.hide();
        }),
        vscode.commands.registerCommand('csverify.showOutput', () => output.show(true)),
        { dispose: () => projects.forEach(s => { s.run?.stop(); if (s.timer) { clearTimeout(s.timer); } }) },
    );

    return {
        verify,
        projectOf: findProject,
        output: () => log,
        idle: () => busy()
            ? new Promise(resolve => {
                const wait = () => busy() ? setTimeout(wait, 100) : resolve();
                wait();
            })
            : Promise.resolve(),
    };
}

export function deactivate(): void {
    // (the subscriptions stop what runs)
}
