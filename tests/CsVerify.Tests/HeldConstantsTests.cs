using Xunit;

namespace CsVerify.Tests
{
    /// <summary>A static read-only list of constants, which nothing can change, holds those constants wherever it is read.</summary>
    public class HeldConstantsTests
    {
        private const string Common = @"#nullable enable
using System.Collections.Generic; using System.Linq;
public enum S { A, B, C, D }
public static class States
{
    public static readonly IReadOnlyList<S> Early = new[] { S.A, S.B };
    public static IReadOnlyCollection<S> Late { get; } = [S.C, S.D];
    public static readonly IReadOnlyList<S> Set;
    public static readonly S[] Open = new[] { S.A, S.B };
    static States() { Set = new[] { S.A }; }
}
public sealed class P
{
    public S State { get; private set; }
    public int One() { Spec.Ensures<int>(r => r != 1 || State == S.A || State == S.B); return States.Early.Contains(State) ? 1 : 0; }
    public int Not() { Spec.Ensures<int>(r => r != 1 || (State != S.A && State != S.B)); return States.Early.Contains(State) ? 0 : 1; }
    public int Late() { Spec.Ensures<int>(r => (r == 1) == (State == S.C || State == S.D)); return States.Late.Contains(State) ? 1 : 0; }
    public int Any() { Spec.Ensures<int>(r => (r == 1) == (State == S.A || State == S.B)); return States.Early.Any(s => s == State) ? 1 : 0; }
    public int BadOne() { Spec.Ensures<int>(r => r != 1 || State == S.A); return States.Early.Contains(State) ? 1 : 0; }
    public int BadSet() { Spec.Ensures<int>(r => r != 1 || State == S.A); return States.Set.Contains(State) ? 1 : 0; }
    public int BadOpen() { Spec.Ensures<int>(r => r != 1 || State == S.A || State == S.B); return States.Open.Contains(State) ? 1 : 0; }
    public static void BadFalse(S[] o) { Spec.Requires(o.Length > 0); Spec.Modifies(ObjSet.Of(o)); var n = States.Early.Count; o[0] = S.C; var m = States.Early.Count; Spec.Assert(false); }
";

        private static readonly System.Lazy<CsVerify.Verifier.VerificationResult> Run = new(() => Harness.Verify(Common + "}"));

        // (the array is reached by a cast, so the program may change it)
        private static readonly System.Lazy<CsVerify.Verifier.VerificationResult> CastBack = new(() => Harness.Verify(Common + @"
    public static void Change(object o) { if (o is S[] { Length: > 0 } a) a[0] = S.D; }
}"));

        // (an array of an enum is one of its integers, too)
        private static readonly System.Lazy<CsVerify.Verifier.VerificationResult> CastToIntegers = new(() => Harness.Verify(Common + @"
    public static void Change(object o) { if (o is int[] { Length: > 0 } a) a[0] = 3; }
}"));

        [Theory]
        [InlineData("P.One")]
        [InlineData("P.Not")]
        [InlineData("P.Late")]
        [InlineData("P.Any")]
        public void ItsElements_AreKnown(string method)
        {
            Assert.True(Run.Value.Errors(method).Length == 0, Run.Value.Explain(method));
        }

        [Theory]
        [InlineData("P.BadOne", "CSV1002")]
        [InlineData("P.BadSet", "CSV1002")]
        [InlineData("P.BadOpen", "CSV1002")]
        [InlineData("P.BadFalse", "CSV1004")]
        public void WhatTheyAreNot_AndOneSetElsewhere_AreReported(string method, string id)
        {
            Assert.Equal(new[] { id }, Run.Value.Errors(method));
        }

        [Fact]
        public void OneTheProgramMayChange_IsNotKnown()
        {
            Assert.Equal(new[] { "CSV1002" }, CastBack.Value.Errors("P.One"));
            Assert.Equal(new[] { "CSV1002" }, CastToIntegers.Value.Errors("P.One"));
        }
    }
}
