![CsVerify](https://raw.githubusercontent.com/ashalkhakov/CsVerify/master/docs/logo.png)

# CsVerify

CsVerify helps you prove that C# code does what it should, for every input and not only the ones you test: no index out
of range, no null dereference, no silent overflow, no broken contract. You say what a method needs and promises in
ordinary C# calls, and whatever can't be proved is an error at that line.

```csharp
using CsVerify;

public static class Ranges
{
    public static int Middle(int low, int high)
    {
        Spec.Requires(0 <= low && low <= high);          // what callers must ensure
        Spec.Ensures<int>(m => low <= m && m <= high);   // what they get back
        return (low + high) / 2;
    }
}
```

```
Middle.cs(9,17): error CSV1010: arithmetic 'low + high' might overflow Int32 (boogie)
```

`Middle(1_500_000_000, 2_000_000_000)` returns -397483648. Tests with small numbers pass, and the .NET SDK's
analyzers, all turned on, don't mention it. With `low + (high - low) / 2`, both the arithmetic and the promise are
proved, for every `low` and `high` the method accepts.

A normal build compiles the `Spec` calls away, so they cost nothing at run time.

## Getting started

You need the .NET 10 SDK and the [Z3](https://github.com/Z3Prover/z3) solver on your `PATH`:

- Windows: `winget install Microsoft.Z3`
- macOS: `brew install z3`
- Debian, Ubuntu: `sudo apt-get install z3`

In an empty folder named `demo`, make a project, then add the `CsVerify` package (the `Spec` library and its
analyzers) and the verifier, a .NET tool:

```sh
dotnet new console
dotnet add package CsVerify
dotnet new tool-manifest
dotnet tool install dotnet-csverify
```

Save the example above as `Middle.cs`, and verify the project:

```sh
dotnet csverify demo.csproj
```

```
csverify: verifying demo
/w/demo/Middle.cs(9,17): error CSV1010: arithmetic 'low + high' might overflow Int32 (boogie)
csverify: 1 of 2 methods verified, 3/4 obligations proved
```

(The other method is the code in `Program.cs`.) Change the last line to `return low + (high - low) / 2;` and run it again:

```
csverify: verifying demo
csverify: 2 of 2 methods verified, 5/5 obligations proved
```

To verify as part of the build, so that a failed proof fails it:

```sh
dotnet build -p:CsVerifyEnabled=true
```

Put `<CsVerifyEnabled>true</CsVerifyEnabled>` in the project file to do so on every build.
[Running the verifier](https://github.com/ashalkhakov/CsVerify/blob/master/docs/running.md) has the options and every
error code.

## Editors and CI

- **Visual Studio** 2022 (17.14 or later) and 2026: install
  [CsVerify](https://marketplace.visualstudio.com/items?itemName=ashalkhakov.CsVerifyVisualStudio)
  ([guide](https://github.com/ashalkhakov/CsVerify/blob/master/docs/visual-studio.md)).
- **VS Code**: install [CsVerify](https://marketplace.visualstudio.com/items?itemName=ashalkhakov.csverify)
  ([guide](https://github.com/ashalkhakov/CsVerify/blob/master/docs/vscode.md)).
- **CI**: install Z3, then run `dotnet tool restore` and `dotnet build -p:CsVerifyEnabled=true`. There are complete
  [GitHub Actions and Azure DevOps examples](https://github.com/ashalkhakov/CsVerify/blob/master/docs/ci.md).

Both extensions verify a project when you save one of its files, and underline what isn't proved. They use the
package, the tool and Z3 installed above.

## What it checks

**Without any specifications**, in the code you already have: array and string indexes, null dereferences (`!`
included), division by zero, integer overflow, disposables that are never disposed, fields used outside the lock that
guards them elsewhere, and misuse of the collections and
[Entity Framework Core](https://github.com/ashalkhakov/CsVerify/blob/master/docs/entity-framework.md).

**With specifications**, what your code is meant to do: preconditions, postconditions, loop and object invariants,
termination, [locks and deadlocks](https://github.com/ashalkhakov/CsVerify/blob/master/docs/semantics.md#async-and-concurrency),
and [secrets that must not reach a log](https://github.com/ashalkhakov/CsVerify/blob/master/docs/taint.md).

It complements linters rather than replacing them. In
[our benchmark](https://github.com/ashalkhakov/CsVerify/blob/master/bench/Linters/README.md) of 40 small bugs, CsVerify
reports 34, and five linters, the compiler and InferSharp together report 21. Six of theirs it misses: code that runs
fine but isn't what was meant, such as `d == double.NaN`.

## What it asks of you

Each method is verified on its own, and knows of the methods it calls only what their contracts say. A loop needs an
invariant: what is true each time round.

```csharp
public static int IndexOf(int[] a, int key)
{
    Spec.Ensures<int>(r => -1 <= r && r < a.Length);
    Spec.Ensures<int>(r => r < 0 || a[r] == key);
    Spec.Ensures<int>(r => r >= 0 || Spec.Forall(0, a.Length, i => a[i] != key));

    for (int i = 0; i < a.Length; i++)
    {
        Spec.Invariant(0 <= i && i <= a.Length);
        Spec.Invariant(Spec.Forall(0, i, j => a[j] != key));   // not found so far
        if (a[i] == key) return i;
    }
    return -1;
}
```

This verifies. Without the second invariant, the code is still right but the last postcondition is an error: the
verifier can't tell that -1 means "not there". Expect to write such facts, and more of them as the promises get
stronger. [Writing specifications](https://github.com/ashalkhakov/CsVerify/blob/master/docs/specifications.md) has the
rest.

For **code that already exists**, start with one kind of check. The projects don't need the `CsVerify` package for
this, only the tool:

```sh
dotnet csverify --checks null MySolution.slnx
```

The other kinds are assumed until you turn them on
([check profiles](https://github.com/ashalkhakov/CsVerify/blob/master/docs/running.md#check-profiles)).

## Limits, and what you trust

- **"Verified" depends on the verifier being right.** CsVerify translates C# to
  [Boogie](https://github.com/boogie-org/boogie), which proves it with Z3. The translation is tested, not proved.
  False proofs have been found and fixed (for example
  [#160](https://github.com/ashalkhakov/CsVerify/issues/160) and
  [#163](https://github.com/ashalkhakov/CsVerify/issues/163)), and there may be more. Keep your tests.
- **It proves what you wrote**, not what you meant. A wrong or missing postcondition is not an error.
- **Contracts of libraries are trusted**, those for .NET's included. The summary line counts the ones a proof used.
- **Exceptions you throw are allowed.** A method that throws doesn't have to keep its postconditions. Only a guard at
  the start of a method, such as `ArgumentException.ThrowIfNullOrEmpty(name)`, is held against its callers: a call with
  a bad argument is an error, with no specification written.
- **Not all of C# is supported.** A method that uses something it can't model is reported as not verified, never as
  proved. Some true facts also need a hint, or can't be proved in time.

[Limitations](https://github.com/ashalkhakov/CsVerify/blob/master/docs/limitations.md) has the full list, and
[Soundness](https://github.com/ashalkhakov/CsVerify/blob/master/docs/soundness.md) says exactly what is claimed and on
what assumptions.

## Documentation

Using it:

- [Writing specifications](https://github.com/ashalkhakov/CsVerify/blob/master/docs/specifications.md)
- [Running the verifier](https://github.com/ashalkhakov/CsVerify/blob/master/docs/running.md): options, MSBuild, error codes
- [Data types and objects](https://github.com/ashalkhakov/CsVerify/blob/master/docs/objects.md): invariants, ownership, what a method may change
- [Integers, exceptions, async, floating point and null](https://github.com/ashalkhakov/CsVerify/blob/master/docs/semantics.md)
- [Library contracts](https://github.com/ashalkhakov/CsVerify/blob/master/docs/library-contracts.md): for libraries you use, and shipping your own library's
- [Entity Framework Core](https://github.com/ashalkhakov/CsVerify/blob/master/docs/entity-framework.md)
- [Secrets and logs](https://github.com/ashalkhakov/CsVerify/blob/master/docs/taint.md)
- [Proof erasure](https://github.com/ashalkhakov/CsVerify/blob/master/docs/erasure.md): builds with every proof removed, or with the specifications checked at run time

Examples:

- [Samples](https://github.com/ashalkhakov/CsVerify/blob/master/docs/samples.md): programs that verify, and programs with a planted bug in each method
- [CsLemon](https://github.com/ashalkhakov/CsVerify/blob/master/lemon/README.md): SQLite's parser generator ported to C# and verified, which found an out-of-bounds write in the C original

How it works:

- [How it works](https://github.com/ashalkhakov/CsVerify/blob/master/docs/how-it-works.md) and [the Boogie translation](https://github.com/ashalkhakov/CsVerify/blob/master/docs/boogie.md)
- [Testing the verifier](https://github.com/ashalkhakov/CsVerify/blob/master/docs/testing.md): what looks for false proofs, and what isn't looked at
- [CsVerify and Coyote](https://github.com/ashalkhakov/CsVerify/blob/master/docs/coyote.md): the concurrent samples run under a systematic scheduler
- [Building from source](https://github.com/ashalkhakov/CsVerify/blob/master/docs/building.md)

## Background

CsVerify brings the ideas of Hongwei Xi's [ATS](https://www.cs.bu.edu/~hwxi/atslangweb/) (Applied Type System) to plain
C#: types refined by values, proofs written as code and erased before it runs, and linear *views* that say which memory
a method may use. [Writing specifications](https://github.com/ashalkhakov/CsVerify/blob/master/docs/specifications.md)
maps each to C#. Its sibling [Tarp](https://github.com/ashalkhakov/Tarp) measures what your tests exercise (MC/DC
coverage), on the same sources.

## Licence

[MIT](https://github.com/ashalkhakov/CsVerify/blob/master/LICENSE).
