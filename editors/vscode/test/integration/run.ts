// Runs the integration tests in VS Code (downloaded by @vscode/test-electron), on a project of their own that uses
// this repository's build of the verifier and its targets (build src/CsVerify.Verifier and src/CsVerify.Spec first,
// in the configuration CSVERIFY_CONFIGURATION names, Release by default), as the repository's build tests do.

import * as fs from 'fs';
import * as os from 'os';
import * as path from 'path';
import { runTests } from '@vscode/test-electron';

async function main(): Promise<void> {
    const extension = path.resolve(__dirname, '../../..');
    const repo = path.resolve(extension, '../..');
    const configuration = process.env.CSVERIFY_CONFIGURATION ?? 'Release';
    const targets = path.join(repo, 'src/CsVerify.Verifier/bin', configuration, 'net10.0/build/CsVerify.Verifier.targets');
    const spec = path.join(repo, 'src/CsVerify.Spec/bin', configuration, 'net10.0/CsVerify.Spec.dll');
    for (const file of [targets, spec]) {
        if (!fs.existsSync(file)) {
            throw new Error(`${file} isn't built: dotnet build src/CsVerify.Verifier src/CsVerify.Spec -c ${configuration}`);
        }
    }
    const workspace = fs.mkdtempSync(path.join(os.tmpdir(), 'csverify-vscode-'));
    try {
        // (nothing of a folder above)
        fs.writeFileSync(path.join(workspace, 'Directory.Build.props'), '<Project />');
        fs.writeFileSync(path.join(workspace, 'Directory.Build.targets'), '<Project />');
        fs.mkdirSync(path.join(workspace, 'App'));
        fs.writeFileSync(path.join(workspace, 'App', 'App.csproj'),
            '<Project Sdk="Microsoft.NET.Sdk"><PropertyGroup><TargetFramework>net10.0</TargetFramework><Nullable>enable</Nullable></PropertyGroup>' +
            `<ItemGroup><Reference Include="${spec}" /></ItemGroup><Import Project="${targets}" /></Project>`);
        fs.writeFileSync(path.join(workspace, 'App', 'Calls.cs'), 'namespace App;\npublic static class Calls\n{\n}\n');
        fs.mkdirSync(path.join(workspace, 'Plain'));
        fs.writeFileSync(path.join(workspace, 'Plain', 'Plain.csproj'),
            '<Project Sdk="Microsoft.NET.Sdk"><PropertyGroup><TargetFramework>net10.0</TargetFramework></PropertyGroup></Project>');
        fs.writeFileSync(path.join(workspace, 'Plain', 'Rows.cs'), 'public static class Rows { public static int First(int[] a) => a[0]; }\n');
        await runTests({
            version: process.env.CSVERIFY_VSCODE_VERSION ?? 'stable',
            // (or a VS Code already installed: CSVERIFY_VSCODE_PATH, its Code executable)
            vscodeExecutablePath: process.env.CSVERIFY_VSCODE_PATH || undefined,
            extensionDevelopmentPath: extension,
            extensionTestsPath: path.join(__dirname, 'suite.js'),
            // (no other extension: the C# extension's diagnostics aren't the test's)
            launchArgs: [workspace, '--disable-extensions', '--disable-workspace-trust', '--skip-welcome', '--skip-release-notes'],
        });
    } finally {
        fs.rmSync(workspace, { recursive: true, force: true });
    }
}

main().catch(e => {
    console.error(e);
    process.exit(1);
});
