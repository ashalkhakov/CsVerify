# VS Code

The CsVerify extension (`editors/vscode`) verifies a project when you save one of its C# files, and shows what the
verifier can't prove at the code: in the editor, underlined from where the code starts to where it ends, and in
**Problems**.

```
Calls.cs  8:16  'Half( m)' might throw: its precondition (precondition 'n > 0' of 'Half') might not hold  csverify(CSV1001)
App.csproj      App is not verified: the verifier's other errors say where in the code      csverify(CSV1000)
```

## Install

You need what a build with the verifier needs: the `CsVerify` package in the project, the `dotnet-csverify` tool,
and Z3 ([Using it in your project](../README.md#using-it-in-your-project)). Then install **CsVerify** from the
Extensions view, published as `ashalkhakov.csverify`:

```sh
code --install-extension ashalkhakov.csverify
```

Each [release](https://github.com/ashalkhakov/CsVerify/releases) also has its `.vsix`, of the same version as the
packages (**Extensions: Install from VSIX...**, or `code --install-extension csverify-<version>.vsix`).

It sits beside the C# extension, which shows the compiler's errors and the CsVerify analyzers' (CSV0001 to CSV0032)
as you type.

## What it does

Saving a `.cs` file verifies the project it belongs to (the nearest `.csproj` above it) by the project's own build:

```sh
dotnet build <project> -p:CsVerifyEnabled=true
```

So it verifies what the build verifies, as CI does: with the project's `CsVerifyArgs`, the tool its manifest
names, and its cache in `obj/`, so that a save proves again only the methods that changed and what calls them. A
build that is up to date doesn't run the verifier ([MSBuild](running.md#errors-in-the-build)), and what it reported
last stands.

The verifier's diagnostics (CSV1000 and on) replace the project's last ones. A save while a project is being verified
verifies it again when that run ends; saving several files at once verifies once. A project that doesn't build isn't
verified, and the status bar says so (the C# extension shows why); nor is one without the `CsVerify` package.

The status bar shows the project last verified and how it went; click it for the output of the builds.

| command | |
|---|---|
| **CsVerify: Verify Project** | verify the current file's project (or one you pick); also on a `.cs` or `.csproj` file in the Explorer |
| **CsVerify: Clear Diagnostics** | clear what the extension reported |
| **CsVerify: Show Output** | the builds' output |

| setting | default | |
|---|---|---|
| `csverify.verifyOnSave` | `true` | verify a project when one of its files is saved |
| `csverify.delay` | `500` | milliseconds after a save before verifying |
| `csverify.dotnetPath` | `dotnet` | the `dotnet` command |
| `csverify.buildArguments` | `[]` | more build arguments, e.g. `["-p:CsVerifyArgs=--checks null"]` or `["-c", "Release"]` |

## Without the extension

A build task with the `$msCompile` problem matcher shows the same errors, after you run the task
(**Tasks: Run Build Task**). In `.vscode/tasks.json`:

```json
{
  "version": "2.0.0",
  "tasks": [
    {
      "label": "verify",
      "type": "process",
      "command": "dotnet",
      "args": ["build", "-p:CsVerifyEnabled=true", "-tl:off"],
      "problemMatcher": "$msCompile",
      "group": "build"
    }
  ]
}
```

## Building it

```sh
cd editors/vscode
npm ci
npm run compile
npm run test:unit
npm run test:integration   # in VS Code, on a project of its own: build src/CsVerify.Verifier and src/CsVerify.Spec -c Release first
npm run package            # csverify-<version>.vsix
```

**Run Extension** isn't set up; to try a build, install the `.vsix`, or start VS Code with
`code --extensionDevelopmentPath=editors/vscode <a folder>`.
