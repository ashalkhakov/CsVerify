import * as assert from 'node:assert/strict';
import * as fs from 'node:fs';
import * as os from 'node:os';
import * as path from 'node:path';
import { test } from 'node:test';
import { buildArguments, inWorkspace, projectOf, usesCsVerify } from '../../src/build';
import { parseBuildOutput, Range } from '../../src/output';

// (the cases the Visual Studio extension's reader is tested on too)
interface Case {
    name: string;
    output: string[];
    findings: { file: string; range: Range | null; severity: string; code: string; message: string }[];
    summaries: string[];
}
const cases: Case[] = JSON.parse(fs.readFileSync(path.resolve(__dirname, '../../../../testdata/build-output.json'), 'utf8'));

for (const c of cases) {
    for (const end of ['\n', '\r\n']) {
        test(`build output: ${c.name}${end === '\n' ? '' : ' (CRLF)'}`, () => {
            const { findings, summaries } = parseBuildOutput(c.output.join(end));
            assert.deepEqual(findings, c.findings.map(f => ({ ...f, range: f.range ?? undefined })));
            assert.deepEqual(summaries, c.summaries);
        });
    }
}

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
