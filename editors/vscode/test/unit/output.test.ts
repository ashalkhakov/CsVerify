import * as assert from 'node:assert/strict';
import * as fs from 'node:fs';
import * as os from 'node:os';
import * as path from 'node:path';
import { test } from 'node:test';
import { buildArguments, inWorkspace, projectOf, usesCsVerify } from '../../src/build';
import { parseBuildOutput } from '../../src/output';

// (as dotnet build -v:m prints a failed run of CsVerify 0.5.41, the errors repeated at the end)
const failed = `  Determining projects to restore...
  App -> /src/App/bin/Debug/net10.0/App.dll
/src/App/Calls.cs(8,16,9,15): error CSV1001: 'Half( m)' might throw: its precondition (precondition 'n > 0' of 'Half') might not hold (boogie) [/src/App/App.csproj]
/src/App/Calls.cs(11,41,11,45): error CSV1003: index in 'a[0]' might be out of range (boogie) [/src/App/App.csproj]
/src/App/Calls.cs(3,5,3,9): warning CSV1900: property 'Current' of Enumerator is not modeled; its value is unknown [/src/App/App.csproj]
/src/App/Calls.cs(2,1): warning CSV0001: a linear value not consumed [/src/App/App.csproj]
/src/App/Calls.cs(1,1): error CS0103: The name 'x' does not exist in the current context [/src/App/App.csproj]
  csverify: 1 of 3 methods verified, 2/4 obligations proved
/src/App/App.csproj : error CSV1000: App is not verified: the verifier's other errors say where in the code
/src/App/Calls.cs(8,16,9,15): error CSV1001: 'Half( m)' might throw: its precondition (precondition 'n > 0' of 'Half') might not hold (boogie) [/src/App/App.csproj]
`;

test('the verifier\'s diagnostics, with their ranges, once each', () => {
    const { findings, summaries } = parseBuildOutput(failed);
    assert.deepEqual(summaries, ['1 of 3 methods verified, 2/4 obligations proved']);
    assert.deepEqual(findings.map(f => f.code), ['CSV1001', 'CSV1003', 'CSV1900', 'CSV1000']);
    assert.deepEqual(findings[0], {
        file: '/src/App/Calls.cs',
        range: { startLine: 8, startColumn: 16, endLine: 9, endColumn: 15 },
        severity: 'error',
        code: 'CSV1001',
        message: "'Half( m)' might throw: its precondition (precondition 'n > 0' of 'Half') might not hold (boogie)",
    });
    // (a message's own brackets stay; the project's go)
    assert.equal(findings[1].message, "index in 'a[0]' might be out of range (boogie)");
    assert.equal(findings[2].severity, 'warning');
    // (the project's: about its file, at no place in it)
    assert.deepEqual(findings[3], {
        file: '/src/App/App.csproj', range: undefined, severity: 'error', code: 'CSV1000',
        message: "App is not verified: the verifier's other errors say where in the code",
    });
});

test('Windows paths, node prefixes, a start only, an older tool\'s line', () => {
    const { findings } = parseBuildOutput(
        '3>C:\\work\\café\\App\\U.cs(5,34,6,6): error CSV1001: x [C:\\work\\café\\App\\App.csproj]\r\n' +
        'C:\\w\\U.cs(7,2): error CSV1003: y\r\n');
    assert.equal(findings[0].file, 'C:\\work\\café\\App\\U.cs');
    assert.deepEqual(findings[0].range, { startLine: 5, startColumn: 34, endLine: 6, endColumn: 6 });
    assert.deepEqual(findings[1].range, { startLine: 7, startColumn: 2, endLine: 7, endColumn: 2 });
    assert.equal(findings[1].message, 'y');
});

test('a build that verified nothing, or found nothing', () => {
    assert.deepEqual(parseBuildOutput('  App -> /src/App/bin/App.dll\n  csverify: 3 of 3 methods verified, 4/4 obligations proved\n'),
        { findings: [], summaries: ['3 of 3 methods verified, 4/4 obligations proved'] });
    assert.deepEqual(parseBuildOutput('  csverify: verifying App\n'), { findings: [], summaries: [] });
});

test('a file\'s project: the nearest, within the workspace', () => {
    const root = fs.mkdtempSync(path.join(os.tmpdir(), 'csverify-'));
    try {
        fs.mkdirSync(path.join(root, 'App', 'Orders', 'obj', 'Debug', 'net10.0'), { recursive: true });
        fs.writeFileSync(path.join(root, 'App', 'App.csproj'), '<Project />');
        fs.writeFileSync(path.join(root, 'App', 'Orders', 'Orders.csproj'), '<Project />');
        assert.equal(projectOf(path.join(root, 'App', 'Orders', 'Lines.cs')), path.join(root, 'App', 'Orders', 'Orders.csproj'));
        assert.equal(projectOf(path.join(root, 'App', 'Calls.cs')), path.join(root, 'App', 'App.csproj'));
        assert.equal(projectOf(path.join(root, 'Loose.cs'), root), undefined);
        assert.equal(usesCsVerify(path.join(root, 'App', 'Orders', 'Orders.csproj')), false);
        fs.writeFileSync(path.join(root, 'App', 'Orders', 'obj', 'Debug', 'net10.0', 'csverify.inputs'), '');
        assert.equal(usesCsVerify(path.join(root, 'App', 'Orders', 'Orders.csproj')), true);
    } finally {
        fs.rmSync(root, { recursive: true, force: true });
    }
});

test('the build is the project\'s, with the verifier on and its extra arguments last', () => {
    const args = buildArguments('/src/App/App.csproj', ['-c', 'Release']);
    assert.deepEqual(args.slice(0, 3), ['build', '/src/App/App.csproj', '-p:CsVerifyEnabled=true']);
    assert.deepEqual(args.slice(-2), ['-c', 'Release']);
});

test('a reported file, spelled as the workspace folder is: its 8.3 names, its case', () => {
    // (a pretend disk: the folder was opened by its short name, the build printed the long one; with the system's own
    // separators, as VS Code and MSBuild give them)
    const native = path.normalize;
    const longOf = (p: string) => p.replace('RUNNER~1', 'runneradmin').replace(native('/temp/'), native('/Temp/'));
    const folder = native('/Users/RUNNER~1/AppData/Local/temp/ws');
    const root = native('/Users/runneradmin/AppData/Local/Temp/ws');
    assert.equal(inWorkspace(path.join(root, 'App', 'Calls.cs'), [folder], longOf), path.join(folder, 'App', 'Calls.cs'));
    // (outside the folders: its real path; a folder whose name only starts the same is outside)
    assert.equal(inWorkspace(native('/Users/RUNNER~1/elsewhere/A.cs'), [folder], longOf), native('/Users/runneradmin/elsewhere/A.cs'));
    assert.equal(inWorkspace(path.join(root + '2', 'A.cs'), [folder], longOf), path.join(root + '2', 'A.cs'));
    // (the folder itself)
    assert.equal(inWorkspace(root, [folder], longOf), folder);
});
