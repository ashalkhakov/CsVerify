# CsVerify for Visual Studio

[CsVerify](https://github.com/ashalkhakov/CsVerify) verifies C# written with its specifications (`Spec.Requires`,
`Spec.Ensures`, invariants, lemmas) with the Z3 solver. This extension verifies a project when you save one of its
files, and shows what the verifier can't prove, with why: underlined in the editor, and in the Error List.

![A call underlined in the editor](editor.png)

![The verifier's errors in the Error List](error-list.png)

**Extensions > CsVerify** has commands to verify the project or the solution, and to clear what was reported.

It is for Visual Studio 2022 (17.14 and later) and Visual Studio 2026. It runs the project's build with the verifier on
(`dotnet build -p:CsVerifyEnabled=true`), so the project needs the `CsVerify` package and the `dotnet-csverify` tool, and
Z3 on the path. See
[CsVerify in Visual Studio](https://github.com/ashalkhakov/CsVerify/blob/master/docs/visual-studio.md).
