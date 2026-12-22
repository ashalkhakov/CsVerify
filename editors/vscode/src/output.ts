// What a build with CsVerifyEnabled=true prints, read: the verifier's diagnostics, in MSBuild's canonical format
// (file(line,col,endLine,endCol): error CSVnnnn: message [project]), and its summary lines. No VS Code here, so that
// the unit tests run under plain Node.

export interface Range {
    /** 1-based, as MSBuild prints them; the end column is the one after the last character. */
    startLine: number;
    startColumn: number;
    endLine: number;
    endColumn: number;
}

export interface Finding {
    /** The file as printed: absolute in a build; undefined for one about no file. */
    file?: string;
    /** Undefined for one about a whole file (a project's CSV1000). */
    range?: Range;
    severity: 'error' | 'warning';
    code: string;
    message: string;
}

export interface BuildOutput {
    findings: Finding[];
    /** The verifier's summaries, "4 of 5 methods verified, ...": one a run (none where the build didn't verify). */
    summaries: string[];
}

// (MSBuild's console logger prefixes a node's number, "3>", with several nodes; and suffixes the project, " [x.csproj]")
const diagnostic =
    /^\s*(?:\d+>)?(.*?)(?:\((\d+)(?:,(\d+)(?:,(\d+),(\d+))?)?\))?\s*:\s+(error|warning)\s+(CSV\d+)\s*:\s*(.*?)(?:\s+\[[^\[\]]+\.[a-z]+proj\])?\s*$/i;
const summary = /^\s*(?:\d+>)?\s*csverify: (\d+ of \d+ methods verified.*|\d+ compilation error.*)$/;

/**
 * Whether a diagnostic is the verifier's: its proofs (CSV1001 and on), the project's CSV1000, erasure's CSV2xxx. The
 * analyzers' (CSV0001 to CSV0999) are the compiler's, which the C# extension shows as you type.
 */
export function isVerifiers(code: string): boolean {
    return Number(code.slice(3)) >= 1000;
}

export function parseBuildOutput(text: string): BuildOutput {
    const findings: Finding[] = [];
    const summaries: string[] = [];
    // (the console logger repeats the errors and warnings at the end; and a project of several target frameworks
    // reports each once a framework)
    const seen = new Set<string>();
    for (const line of text.split(/\r?\n/)) {
        const s = summary.exec(line);
        if (s) {
            summaries.push(s[1]);
            continue;
        }
        const d = diagnostic.exec(line);
        if (!d || !isVerifiers(d[7])) {
            continue;
        }
        const key = `${d[1]}|${d[2]},${d[3]},${d[4]},${d[5]}|${d[7]}|${d[8]}`;
        if (seen.has(key)) {
            continue;
        }
        seen.add(key);
        const file = d[1].trim();
        let range: Range | undefined;
        if (d[2] !== undefined) {
            const line = Number(d[2]);
            const column = d[3] !== undefined ? Number(d[3]) : 1;
            range = d[4] !== undefined
                ? { startLine: line, startColumn: column, endLine: Number(d[4]), endColumn: Number(d[5]) }
                : { startLine: line, startColumn: column, endLine: line, endColumn: column };
        }
        findings.push({
            file: file === '' ? undefined : file,
            range,
            severity: d[6].toLowerCase() as 'error' | 'warning',
            code: d[7],
            message: d[8],
        });
    }
    return { findings, summaries };
}
