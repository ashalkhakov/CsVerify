# Building from source

You need the .NET 10 SDK, and Z3 on `PATH`.

```sh
dotnet build                 # everything
dotnet test                  # the tests (they need Z3)
dotnet run --project src/CsVerify.Verifier -- -v samples/Good
bash samples/e2e.sh          # the packages end to end: verify, erase and test with Tarp a copy of samples/Shop
bash corpus/report.sh        # the library report on the corpus: what real code's failures come from, ranked
bash bench/linters.sh        # the linter benchmark: which bugs CsVerify, C# linters and InferSharp each report
```

`dotnet pack src/CsVerify.Spec` and `dotnet pack src/CsVerify.Verifier` make the two packages. CI and releases are
in [CI](ci.md#building-and-releasing-csverify).

## What is where

```
src/CsVerify.Spec        Spec, Ghost<T>, attributes, Ptr<T>/PointsTo<T>/Mem, Sealed<T>, the BCL's contracts (Bcl/),
                         EF Core's model (Ef/)                                 (net10.0, package "CsVerify")
src/CsVerify.Analyzers   LinearityAnalyzer, GhostAnalyzer, PurityAnalyzer, DisposalAnalyzer, TaintAnalyzer
                                                                               (netstandard2.0)
src/CsVerify.Verifier    the verifier: contracts, CFG to Boogie (Boogie/), static checks, erasure, MSBuild targets
                         (net10.0, tool "dotnet-csverify")
tests/CsVerify.Tests     xUnit: analyzer rules, erasure, verifier proved/refuted per feature, samples
tests/CsVerify.EfTests   EF Core's model checked against EF on SQLite and SQL Server
tests/CsVerify.CoyoteTests  the concurrent samples' checked builds under Coyote's scheduler
samples                  programs that verify, and programs with planted bugs (samples.md)
editors                  the VS Code and Visual Studio extensions
docs                     the documentation
lemon/CsLemon            cslemon: Lemon ported to C# and verified
lemon/CsLemon.Runtime    the verified LR interpreter and validators, the run time of its C# parsers
lemon/tests              differential tests against C Lemon and its parsers, grammars
corpus                   C code ported without specifications (jsmn, picohttpparser): what the library report measures
bench/Linters            the linter benchmark: bugs linters look for, direct, hidden and harmless (README.md)
```
