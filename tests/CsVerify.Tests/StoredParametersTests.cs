using System.Linq;
using Xunit;

namespace CsVerify.Tests
{
    /// <summary>The objects a Select makes with a constructor that only stores its parameters: each member is its argument.</summary>
    public class StoredParametersTests
    {
        private static readonly System.Lazy<CsVerify.Verifier.VerificationResult> Run = new(() => Harness.Verify(@"#nullable enable
using System;
using System.Collections.Generic;
using System.Linq;
using CsVerify;
public sealed class Week { public long Id { get; private set; } public int Start { get; private set; } public Week(long id, int start) { Id = id; Start = start; } }
public sealed class Two { public int A { get; } public int B { get; } public string? C { get; } public Two(int a, int b) { A = b; B = a; } }
public sealed class Named { public string Name { get; } public Named(string name) { Name = name; } }
public sealed record NamedRow(string Name);
public sealed class Pos { public int N { get; } public Pos(int n) { Spec.Requires(n > 0); N = n; } }
public sealed class Inv { public int N { get; } public Inv(int n) { N = n; } [Invariant] private bool Ok() => N > 0; }
public static class P
{
    public static void Kept(IReadOnlyList<int> xs) { var made = xs.Select(x => new Week(default, x)).ToList(); if (made.Count > 0) { Spec.Assert(made[0].Id == 0 && made[0].Start == xs[0]); } }
    public static void Swapped(IReadOnlyList<int> xs) { var made = xs.Select(x => new Two(x, 7)).ToList(); if (made.Count > 0) { Spec.Assert(made[0].A == 7 && made[0].B == xs[0] && made[0].C == null); } }
    public static void ByName(IReadOnlyList<int> xs) { var made = xs.Select(x => new Two(b: x, a: 7)).ToList(); if (made.Count > 0) { Spec.Assert(made[0].B == 7); } }
    public static void Different(IReadOnlyList<int> xs) { var made = xs.Select(x => new Week(1, x)).ToList(); if (made.Count > 1) { Spec.Assert(made[0] != made[1]); } }
    public static void BadKept(IReadOnlyList<int> xs) { var made = xs.Select(x => new Week(x, x)).ToList(); if (made.Count > 0) { Spec.Assert(made[0].Id == 0); } }
    public static void BadSwapped(IReadOnlyList<int> xs) { var made = xs.Select(x => new Two(x, 7)).ToList(); if (made.Count > 0) { Spec.Assert(made[0].A == xs[0]); } }
    public static void BadNull(IReadOnlyList<int> xs) { var made = xs.Select(x => new Named(null!)).ToList(); if (made.Count > 0) { Spec.Assert(false); } }
    public static void BadNullRow(IReadOnlyList<int> xs) { var made = xs.Select(x => new NamedRow(null!)).ToList(); if (made.Count > 0) { Spec.Assert(false); } }
    public static void BadPre(IReadOnlyList<int> xs) { var made = xs.Select(x => new Pos(x)).ToList(); if (made.Count > 0) { Spec.Assert(made[0].N > 0); } }
    public static void BadInv(IReadOnlyList<int> xs) { var made = xs.Select(x => new Inv(x)).ToList(); if (made.Count > 0) { Spec.Assert(made[0].N > 0); } }
    public static void BadThrow(IReadOnlyList<int> xs) { var made = xs.Select(x => new Week(1, 10 / x)).ToList(); }
}
"));

        [Theory]
        [InlineData("P.Kept")]
        [InlineData("P.Swapped")]
        [InlineData("P.ByName")]
        [InlineData("P.Different")]
        public void AMember_IsItsArgument(string method) => Assert.True(Run.Value.Errors(method).Length == 0, Run.Value.Explain(method));

        [Theory]
        [InlineData("P.BadKept", "CSV1004")]
        [InlineData("P.BadSwapped", "CSV1004")]
        [InlineData("P.BadPre", "CSV1004")]
        [InlineData("P.BadInv", "CSV1004")]
        [InlineData("P.BadNull", "CSV1004")]
        [InlineData("P.BadNullRow", "CSV1004")]
        public void NothingElse_IsKnown(string method, string id) => Assert.Contains(id, Run.Value.Errors(method));

        /// <summary>What the constructor asks for is still checked: an argument that isn't null, a precondition, a division.</summary>
        [Theory]
        [InlineData("BadNull", "CSV1014")]
        [InlineData("BadNullRow", "CSV1014")]
        [InlineData("BadPre", "CSV1001")]
        [InlineData("BadThrow", "CSV1009")]
        public void ItsArguments_AreChecked(string method, string id) =>
            Assert.Contains(Run.Value.Methods.Where(m => m.Name.StartsWith("P." + method + ".")).SelectMany(m => m.Diagnostics), d => d.Id == id);
    }
}
