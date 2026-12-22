# CsVerify for VS Code

[CsVerify](https://github.com/ashalkhakov/CsVerify) verifies C# written with its specifications (`Spec.Requires`,
`Spec.Ensures`, invariants, lemmas) with the Z3 solver. This extension verifies a project when you save one of its
files, and underlines what the verifier can't prove, with why.

It runs the project's build with the verifier on (`dotnet build -p:CsVerifyEnabled=true`), so the project needs the
`CsVerify` package and the `dotnet-csverify` tool, and Z3 on the path. See
[CsVerify in VS Code](https://github.com/ashalkhakov/CsVerify/blob/master/docs/vscode.md).
