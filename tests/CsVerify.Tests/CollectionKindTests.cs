using Xunit;

namespace CsVerify.Tests
{
    /// <summary>What a collection is behind an interface: a list or a queue is read in its items' order; a stack or a set has its count alone.</summary>
    public class CollectionKindTests
    {
        private static readonly System.Lazy<CsVerify.Verifier.VerificationResult> Run = new(() => Harness.Verify(@"#nullable enable
using System.Collections.Generic; using System.Linq;
public static class P
{
    public static void GoodList() { var s = new List<int> { 5, 6 }; IReadOnlyCollection<int> c = s; var l = c.ToList(); Spec.Assert(l.Count == 2 && l[0] == 5 && l[1] == 6); }
    public static void GoodListAdd() { var s = new List<int>(); ICollection<int> c = s; c.Add(1); Spec.Assert(s.Count == 1 && s[0] == 1); }
    public static void GoodQueue() { var s = new Queue<int>(); s.Enqueue(5); s.Enqueue(6); IReadOnlyCollection<int> c = s; var l = c.ToList(); Spec.Assert(l[0] == 5 && l[1] == 6); }
    public static void GoodStackCount() { var s = new Stack<int>(); s.Push(1); s.Push(2); IReadOnlyCollection<int> c = s; Spec.Assert(c.Count == 2); }
    public static void GoodSetCount() { var s = new HashSet<int>(); s.Add(1); IReadOnlyCollection<int> c = s; Spec.Assert(c.Count == 1); }
    public static void GoodUnchanged(HashSet<int> s) { IReadOnlyCollection<int> c = s; var a = c.ToList(); var b = c.ToList(); Spec.Assert(a.Count == b.Count); }
    public static void GoodGiven(List<int> s) { Spec.Requires(s.Count == 1); IReadOnlyCollection<int> c = s; var l = c.ToList(); Spec.Assert(l[0] == s[0]); }

    public static void BadStack() { var s = new Stack<int>(); s.Push(1); s.Push(2); IReadOnlyCollection<int> c = s; var l = c.ToList(); Spec.Assert(l[0] == 1); }
    public static void BadStackSequence() { var s = new Stack<int>(); s.Push(1); s.Push(2); IEnumerable<int> c = s; var l = c.ToList(); Spec.Assert(l[0] == 1); }
    public static void BadStackGiven(Stack<int> s) { Spec.Requires(s.Count == 2 && s.Peek() == 7); IReadOnlyCollection<int> c = s; var l = c.ToList(); Spec.Assert(l[1] == 7); }
    public static void BadSetAdd() { var s = new HashSet<int>(); s.Add(1); ICollection<int> c = s; c.Add(1); Spec.Assert(s.Count == 2); }
    public static void BadSetRemove() { var s = new HashSet<int>(); s.Add(1); ICollection<int> c = s; c.Remove(1); Spec.Assert(s.Contains(1)); }
    public static void BadSetClear() { var s = new HashSet<int>(); s.Add(1); ICollection<int> c = s; c.Clear(); Spec.Assert(s.Contains(1)); }
    public static void BadSetSame() { var s = new HashSet<int>(); s.Add(1); IReadOnlyCollection<int> c = s; var a = c.ToList(); s.Remove(1); s.Add(2); var b = c.ToList(); Spec.Assert(a[0] == b[0]); }
    static IReadOnlyCollection<int> Reversed() { var s = new Stack<int>(); s.Push(1); s.Push(2); return s; }
    public static void BadReturned() { var l = Reversed().ToList(); if (l.Count == 2) Spec.Assert(l[0] == 1); }
    public static void BadFalse() { var s = new HashSet<int>(); s.Add(1); ICollection<int> c = s; c.Add(2); var l = c.ToList(); Spec.Assert(false); }
}
"));

        [Theory]
        [InlineData("P.GoodList")]
        [InlineData("P.GoodListAdd")]
        [InlineData("P.GoodQueue")]
        [InlineData("P.GoodStackCount")]
        [InlineData("P.GoodSetCount")]
        [InlineData("P.GoodUnchanged")]
        [InlineData("P.GoodGiven")]
        public void WhatIsSo_Verifies(string method)
        {
            Assert.True(Run.Value.Errors(method).Length == 0, Run.Value.Explain(method));
        }

        [Theory]
        [InlineData("P.BadStack")]
        [InlineData("P.BadStackSequence")]
        [InlineData("P.BadStackGiven")]
        [InlineData("P.BadSetAdd")]
        [InlineData("P.BadSetRemove")]
        [InlineData("P.BadSetClear")]
        [InlineData("P.BadSetSame")]
        [InlineData("P.BadReturned")]
        [InlineData("P.BadFalse")]
        public void WhatIsNot_IsReported(string method)
        {
            Assert.Contains("CSV1004", Run.Value.Errors(method));
        }
    }
}
