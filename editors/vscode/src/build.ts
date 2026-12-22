// A project's build with the verifier (CsVerifyEnabled=true), as a process that can be stopped, and the project a
// source file belongs to. No VS Code here either.

import { spawn, spawnSync, ChildProcess } from 'child_process';
import * as fs from 'fs';
import * as path from 'path';

/** The nearest .csproj in the file's folder or a folder above it (within the root, if given); the first by name. */
export function projectOf(file: string, root?: string): string | undefined {
    let dir = path.dirname(path.resolve(file));
    const top = root ? path.resolve(root) : undefined;
    for (;;) {
        let names: string[] = [];
        try {
            names = fs.readdirSync(dir).filter(n => n.toLowerCase().endsWith('.csproj')).sort();
        } catch {
            // (a folder that can't be read: go on up)
        }
        if (names.length > 0) {
            return path.join(dir, names[0]);
        }
        const up = path.dirname(dir);
        if (up === dir || (top !== undefined && dir === top)) {
            return undefined;
        }
        dir = up;
    }
}

/** A path as it is on disk: long names for Windows' 8.3 ones, each name's own case; as given if it can't be read. */
function realPath(file: string): string {
    try {
        return fs.realpathSync.native(file);
    } catch {
        return file;
    }
}

/**
 * The path VS Code knows a file the build reported by: under the workspace folder that has it, spelled as the folder
 * is (VS Code keeps a folder as it was opened, C:\Users\RUNNER~1\... say, where MSBuild prints the long names, or
 * another case). A diagnostic on another spelling of the path would be on another document. Outside the folders,
 * the file's real path.
 */
export function inWorkspace(file: string, folders: readonly string[], real: (p: string) => string = realPath): string {
    const actual = real(file);
    const insensitive = process.platform === 'win32' || process.platform === 'darwin';
    const same = (a: string, b: string) => insensitive ? a.toLowerCase() === b.toLowerCase() : a === b;
    for (const folder of folders) {
        const root = real(folder);
        if (same(actual, root)) {
            return folder;
        }
        const prefix = root.endsWith(path.sep) ? root : root + path.sep;
        if (actual.length > prefix.length && same(actual.slice(0, prefix.length), prefix)) {
            return path.join(folder, actual.slice(prefix.length));
        }
    }
    return actual;
}

/** The arguments of the build: the project's own targets verify it, with its options, its tool and its cache. */
export function buildArguments(project: string, extra: readonly string[]): string[] {
    return [
        'build', project, '-p:CsVerifyEnabled=true',
        // (no terminal logger, whose output isn't lines; no node left running when it's done; the errors once)
        '-tl:off', '-nologo', '-v:m', '-clp:NoSummary', '-nodeReuse:false',
        ...extra,
    ];
}

/**
 * Whether the project's build reached the verifier's targets: they write csverify.inputs in obj/ (under its
 * configuration and framework) when the project is to be verified, so a project without the CsVerify package has none.
 */
export function usesCsVerify(project: string): boolean {
    const obj = path.join(path.dirname(project), 'obj');
    const find = (dir: string, depth: number): boolean => {
        let entries: fs.Dirent[];
        try {
            entries = fs.readdirSync(dir, { withFileTypes: true });
        } catch {
            return false;
        }
        return entries.some(e => e.isFile() && e.name === 'csverify.inputs') ||
            (depth > 0 && entries.some(e => e.isDirectory() && find(path.join(dir, e.name), depth - 1)));
    };
    return find(obj, 3);
}

export interface Run {
    /** The output (stdout and stderr, as they came) and the exit code; null if it was stopped. */
    done: Promise<{ output: string; code: number | null }>;
    stop(): void;
}

export function startBuild(dotnet: string, project: string, extra: readonly string[], onOutput?: (text: string) => void): Run {
    const child: ChildProcess = spawn(dotnet, buildArguments(project, extra), {
        cwd: path.dirname(project),
        // (its own process group, to stop MSBuild's processes with it)
        detached: process.platform !== 'win32',
        windowsHide: true,
    });
    let output = '';
    let stopped = false;
    const take = (chunk: Buffer) => {
        const text = chunk.toString('utf8');
        output += text;
        onOutput?.(text);
    };
    child.stdout?.on('data', take);
    child.stderr?.on('data', take);
    const done = new Promise<{ output: string; code: number | null }>(resolve => {
        child.on('error', e => {
            output += `\n${e.message}\n`;
            resolve({ output, code: stopped ? null : -1 });
        });
        child.on('close', code => resolve({ output, code: stopped ? null : code }));
    });
    return {
        done,
        stop() {
            if (stopped || child.pid === undefined || child.exitCode !== null) {
                return;
            }
            stopped = true;
            try {
                if (process.platform === 'win32') {
                    spawnSync('taskkill', ['/pid', String(child.pid), '/T', '/F'], { windowsHide: true });
                } else {
                    process.kill(-child.pid, 'SIGTERM');
                }
            } catch {
                // (it ended meanwhile)
            }
        },
    };
}
