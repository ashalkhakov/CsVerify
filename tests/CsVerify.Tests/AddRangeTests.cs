using Xunit;

namespace CsVerify.Tests
{
    /// <summary>What List.AddRange adds: the elements of an array, a List or a list interface, as they were, after the list's own.</summary>
    public class AddRangeTests
    {
        private static readonly System.Lazy<CsVerify.Verifier.VerificationResult> Run = new(() => Harness.Verify(@"#nullable enable
using System.Collections.Generic; using System.Linq;
public abstract record E; public sealed record E1(int N) : E; public sealed record E2 : E;
public static class P
{
    public static List<int> OfArray(int[] a) { Spec.Requires(a.Length == 2); Spec.Ensures<List<int>>(r => r.Count == 3 && r[0] == 7 && r[1] == a[0] && r[2] == a[1]); var l = new List<int> { 7 }; l.AddRange(a); return l; }
    public static void OfInterface(IReadOnlyList<E> a) { Spec.Requires(a.Count == 1 && a[0] is E1); var l = new List<E>(); l.AddRange(a); Spec.Assert(l.Count == 1 && l[0] is E1); }
    public static void OfEach(IReadOnlyList<E> a) { Spec.Requires(Spec.Forall(0, a.Count, i => a[i] is not E2)); var l = new List<E>(); l.AddRange(a); l.Add(new E1(1)); Spec.Assert(Spec.Forall(0, l.Count, i => l[i] is not E2)); }
    public static void Itself(List<int> l) { Spec.Requires(l.Count == 2); Spec.Modifies(ObjSet.Of(l)); var a = l[0]; var b = l[1]; l.AddRange(l); Spec.Assert(l.Count == 4 && l[2] == a && l[3] == b); }
    public static void Twice(List<string> a) { var l = new List<string>(); l.AddRange(a); l.AddRange(a); Spec.Assert(l.Count == 2 * a.Count); }

    public static void BadCount(List<int> a) { var l = new List<int>(); l.AddRange(a); Spec.Assert(l.Count > 0); }
    public static void BadItem(IReadOnlyList<E> a) { Spec.Requires(a.Count == 1); var l = new List<E>(); l.AddRange(a); Spec.Assert(l[0] is E1); }
    public static void BadItself(List<int> l) { Spec.Requires(l.Count == 2); Spec.Modifies(ObjSet.Of(l)); l.AddRange(l); Spec.Assert(l.Count == 2); }
    public static void BadQuery(int[] a) { Spec.Requires(a.Length == 1); var l = new List<int>(); l.AddRange(a.Where(x => x > 0)); Spec.Assert(l.Count == 1); }
    public static void BadStack() { var s = new Stack<int>(); s.Push(1); s.Push(2); IReadOnlyCollection<int> c = s; var l = new List<int>(); l.AddRange(c); Spec.Assert(l[0] == 1); }
    public static void BadFalse(IReadOnlyList<int> a, List<int> l) { Spec.Modifies(ObjSet.Of(l)); l.AddRange(a); l.AddRange(l); var n = l.Count; Spec.Assert(false); }
}
"));

        [Theory]
        [InlineData("P.OfArray")]
        [InlineData("P.OfInterface")]
        [InlineData("P.OfEach")]
        [InlineData("P.Itself")]
        [InlineData("P.Twice")]
        public void WhatItAdds_IsKnown(string method)
        {
            Assert.True(Run.Value.Errors(method).Length == 0, Run.Value.Explain(method));
        }

        [Theory]
        [InlineData("P.BadCount")]
        [InlineData("P.BadItem")]
        [InlineData("P.BadItself")]
        [InlineData("P.BadQuery")]
        [InlineData("P.BadStack")]
        [InlineData("P.BadFalse")]
        public void WhatItDoesNot_IsReported(string method)
        {
            Assert.Equal(new[] { "CSV1004" }, Run.Value.Errors(method));
        }
    }
}
