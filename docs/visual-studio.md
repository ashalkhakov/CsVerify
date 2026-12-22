# Visual Studio

Without an extension, Visual Studio shows the CsVerify analyzers' diagnostics (CSV0001 to CSV0032) as you type, from
the `CsVerify` package, and the verifier's errors in the **Error List** after a build with `CsVerifyEnabled=true`
([Without the extension](#without-the-extension)). The CsVerify extension (`editors/visualstudio`) does for Visual Studio
what the [VS Code one](vscode.md) does: it verifies a project when you save one of its C# files, and shows what the
verifier can't prove at the code, underlined in the editor and in the Error List.

```
CSV1001  'Half( m)' might throw: its precondition (precondition 'n > 0' of 'Half') might not hold   Calls.cs    8
CSV1000  App is not verified: the verifier's other errors say where in the code                     App.csproj  1
```

## Install

It is for Visual Studio 2022 17.14 and later, and Visual Studio 2026. You need what a build with the verifier needs: the
`CsVerify` package in the project, the `dotnet-csverify` tool, and Z3
([Using it in your project](../README.md#using-it-in-your-project)).

Visual Studio 2022 can't build a project that targets .NET 10 (`NETSDK1209` in the Error List); Visual Studio 2026 can. The
extension verifies such a project in either, since it builds with the `dotnet` command.

In Visual Studio, find **CsVerify** in **Extensions > Manage Extensions**; it is on the
[Visual Studio Marketplace](https://marketplace.visualstudio.com/items?itemName=ashalkhakov.CsVerifyVisualStudio) from the
first release after 0.5.42. Or download `CsVerify.VisualStudio-<version>.vsix` from a
[release](https://github.com/ashalkhakov/CsVerify/releases), of the same version as the packages, and open it. To remove
it, use **Extensions > Manage Extensions** too.

## What it does

Saving a `.cs` file verifies the project it belongs to (the nearest `.csproj` above it) by the project's own build, as the
VS Code extension does:

```sh
dotnet build <project> -p:CsVerifyEnabled=true
```

So it verifies what the build verifies, as CI does: with the project's `CsVerifyArgs`, the tool its manifest names, and
its cache in `obj/`, so that a save proves again only the methods that changed and what calls them.

The verifier's diagnostics (CSV1000 and on) replace the project's last ones; the analyzers' and the compiler's are left to
Visual Studio. One build runs at a time: a save meanwhile verifies again when it ends, and saving several files at once
verifies once. The builds' output, and how each went, is in the **CsVerify** pane of the **Output** window.

It builds with `dotnet build`'s configuration, Debug unless the project says otherwise, not the one selected in the
toolbar: for another, set `-c Release` in **Build arguments**.

| command | |
|---|---|
| **Verify Project with CsVerify** | verify the selected project, or the current file's; also on a project in Solution Explorer |
| **Verify Solution with CsVerify** | verify every project of the solution that uses CsVerify; also on the solution in Solution Explorer |
| **Clear CsVerify Diagnostics** | clear what the extension reported |

They are in the **Extensions > CsVerify** menu. A command says so when a project doesn't build, so isn't verified, or has
no `CsVerify` package.

| setting (**Tools > Options**, CsVerify) | default | |
|---|---|---|
| **Verify on save** | on | verify a project when one of its files is saved |
| **Delay after a save (ms)** | 500 | milliseconds after a save before verifying |
| **dotnet command** | `dotnet` | the `dotnet` command |
| **Build arguments** | | more build arguments, e.g. `-c Release` or `"-p:CsVerifyArgs=--checks null"` |

## Without the extension

Set `CsVerifyEnabled` in the project, or in its `Directory.Build.props`, and each build in Visual Studio verifies it and
lists the verifier's errors in the Error List ([Errors in the build](running.md#errors-in-the-build)); double-click one to
go to the code. For a build that doesn't wait for the proofs, tie it to a configuration:

```xml
<PropertyGroup Condition="'$(Configuration)' == 'Release'">
  <CsVerifyEnabled>true</CsVerifyEnabled>
</PropertyGroup>
```

With both the property and the extension, an error is listed twice after a build: once by the build, once by the extension.

## Building it

On Windows, with the .NET SDK (Visual Studio isn't needed to build it, only to run it):

```sh
dotnet build editors/visualstudio/Extension -c Release      # bin/Release/CsVerify.VisualStudio.vsix
dotnet test editors/visualstudio/Tests                      # what doesn't need Visual Studio, on any system
dotnet build src/CsVerify.Verifier -c Release               # for the integration test, with src/CsVerify.Spec:
dotnet build src/CsVerify.Spec -c Release
dotnet run --project editors/visualstudio/Integration       # in the latest Visual Studio installed, or the one in the folder given
```

The integration test starts Visual Studio with settings and extensions of its own (`/RootSuffix CsVerifyTest`), apart from
yours.

It is a [VisualStudio.Extensibility](https://learn.microsoft.com/visualstudio/extensibility/visualstudio.extensibility/)
extension, which runs in a process of its own beside Visual Studio. It reads the build's output, as the VS Code extension
does; `editors/testdata/build-output.json` has the cases both readers are tested on.
