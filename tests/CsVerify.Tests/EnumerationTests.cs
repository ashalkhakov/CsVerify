using System.Linq;
using Xunit;

namespace CsVerify.Tests
{
    /// <summary>
    /// A collection changed while it is enumerated: the next MoveNext throws InvalidOperationException, and that is
    /// reported. Changing another collection, or changing this one and leaving at once, is fine; so is removing from a
    /// Dictionary (allowed since .NET Core 3.0).
    /// </summary>
    public class EnumerationTests
    {
        [Fact]
        public void ASequenceThatWrites_IsEnumeratedWhereItIsMade()
        {
            // (a method reads a sequence it is handed as a value: enumerating it writes nothing. So a query whose lambda
            // writes, an iterator that writes and an object whose enumerator writes are enumerated where they are
            // made, where the write is seen; handed on, each is CSV1037)
            var r = Harness.Verify(@"using System.Collections; using System.Collections.Generic; using System.Linq;
public sealed class Loud : IEnumerable<int>
{
    public static int Heard;
    public IEnumerator<int> GetEnumerator() { Heard = 1; yield return 1; }
    IEnumerator IEnumerable.GetEnumerator() => GetEnumerator();
}
public sealed class Tally
{
    public int Seen { get; private set; }
    private readonly List<int> kept = new();
    public int Counted(IEnumerable<int> xs) { Spec.Ensures<int>(r => Seen == Spec.Old(Seen)); return xs.Count(); }
    public int Local() { IEnumerable<int> q = new[] { 1, 2 }.Select(x => { Seen = x; return x; }); return Counted(q); }
    public int Argument(List<int> xs) { return Counted(xs.Where(x => { Seen = x; return true; })); }
    public int Iterated() { var q = Walk(); return Counted(q); }
    public IEnumerable<int> Returned(List<int> xs) { return xs.Select(x => { Seen = x; return x; }); }
    public IEnumerable<int> Unknown(List<int> xs, Func<int, bool> keep) { return xs.Where(keep); }
    public int Converted(Loud l) { return Counted(l); }
    public int Captured(List<int> xs) { bool any = false; return Counted(xs.Where(x => { any = true; return any; })); }
    public IEnumerable<int> Walk() { Seen = 1; yield return 1; Seen = 2; yield return 2; }
    public int Read(List<int> xs) { Spec.Ensures<int>(r => Seen == Spec.Old(Seen)); return xs.Where(x => { Seen = x; return true; }).Count(); }
    public int Viewed(List<int> xs) { Spec.Ensures<int>(r => Seen == Spec.Old(Seen)); var q = xs.Where(x => { Seen = x; return true; }); return q.Count(); }
    public int Looped() { Spec.Ensures<int>(r => Seen == Spec.Old(Seen)); int n = 0; foreach (var x in Walk()) { if (n < 9) { n++; } } return n; }
    public void Added(List<int> xs) { kept.AddRange(xs.Where(x => { Seen = x; return true; })); }
    public string Joined(List<int> xs) { return string.Join("","", xs.Select(x => { Seen = x; return x; })); }
    public int Direct() { return Walk().Count(); }
    public IEnumerable<int> Quiet(List<int> xs) { return xs.Where(x => x > Seen).Select(x => x > 0 ? x : 0); }
    public IEnumerable<int> Said(List<int> xs, Func<int, bool> keep) { Spec.Requires(Spec.ChangesNothing(keep)); return xs.Where(keep); }
    public IEnumerable<int> Reading() { yield return Seen; }
}");
            foreach (var handedOn in new[] { "Tally.Local", "Argument", "Iterated", "Returned", "Unknown", "Converted", "Captured" })
            {
                Assert.Contains("CSV1037", r.Errors(handedOn));
            }
            // (enumerated where it is made: not reported, and the write is seen, or the method isn't verified)
            foreach (var here in new[] { "Tally.Read", "Viewed", "Looped", "Added", "Joined", "Direct", "Quiet", "Said", "Reading" })
            {
                Assert.DoesNotContain("CSV1037", r.Errors(here));
            }
            foreach (var seen in new[] { "Tally.Read", "Viewed", "Looped" })
            {
                Assert.Equal(new[] { "CSV1002" }, r.Errors(seen));
            }
            Assert.Empty(r.Errors("Counted"));
        }

        [Fact]
        public void ReadingASequenceHandedOn_ChangesNothing()
        {
            // (that enumerating it writes nothing is proved where it is handed on: so a constructor that reads one may
            // run in a static initializer. What a sequence made here writes counts as this code's)
            const string types = @"using System.Collections.Generic; using System.Linq;
public sealed class Step { public Step(int at) { At = at; } public int At { get; private set; } }
public sealed record Plan { public Plan(IEnumerable<Step> steps) { Steps = steps.OrderBy(m => m.At).ToList(); } public static readonly Plan None = new(Array.Empty<Step>()); public IReadOnlyList<Step> Steps { get; } }
public static class Count
{
    public static int N;
    public static int Of(IEnumerable<int> xs) { return xs.Count(); }
    public static int Reads(int[] xs) { Spec.Ensures(N == Spec.Old(N)); return Of(xs); }
    public static IEnumerable<int> Walk() { N = 1; yield return 1; }
    public static int Walks() { return Walk().Count(); }
    public static int Lambda(int[] xs) { var q = xs.Where(x => { N = x; return true; }); return q.Count(); }
    public static int AfterWalk() { Spec.Ensures(N == Spec.Old(N)); return Walks(); }
    public static int AfterLambda(int[] xs) { Spec.Ensures(N == Spec.Old(N)); return Lambda(xs); }
}";
            var r = Harness.Verify(types);
            Assert.DoesNotContain(r.Methods, m => m.Name.StartsWith("Plan") && m.Diagnostics.Any(d => d.IsError));
            Assert.Empty(r.Errors("Count.Reads"));
            Assert.Equal(new[] { "CSV1002" }, r.Errors("AfterWalk"));
            Assert.Equal(new[] { "CSV1002" }, r.Errors("AfterLambda"));
            // (an enumerator of the program's that writes: any sequence may be one)
            r = Harness.Verify(types + @"
public sealed class Bag : IEnumerable<int> { public IEnumerator<int> GetEnumerator() { Count.N++; yield return 1; } System.Collections.IEnumerator System.Collections.IEnumerable.GetEnumerator() => GetEnumerator(); }
public static class Holder { private static readonly int First = Count.Of(new Bag()); }");
            Assert.Contains(r.Methods, m => m.Name.Contains("Holder") && m.Diagnostics.Any(d => d.Id == "CSV1040"));
        }

        [Fact]
        public void ASequenceThatReadsARecordsProperties_IsHandedOn()
        {
            // (the accessors of a record's positional properties are the compiler's: they read a field, or set it)
            var r = Harness.Verify(@"using System.Collections.Generic; using System.Linq;
public sealed record Paid(int Day, int Pence);
public record Entry(int Day) { public int Seen { get; set; } }
public record struct Mark(int Day);
public static class Months
{
    public static int Sum(IEnumerable<int> xs) { return xs.Count(); }
    public static int Values(List<Paid> xs, int day) => Sum(xs.Where(x => x.Day == day).Select(x => x.Pence));
    public static int Objects(List<Entry> xs) => Sum(xs.Select(x => x.Day));
    public static int Writes(List<Entry> xs) => Sum(xs.Select(x => { x.Seen = 1; return x.Day; }));
    public static int Sets(Mark[] xs) => Sum(Enumerable.Range(0, xs.Length).Select(i => { xs[i].Day = 1; return i; }));
}");
            Assert.DoesNotContain("CSV1037", r.Errors("Months.Values"));
            Assert.DoesNotContain("CSV1037", r.Errors("Months.Objects"));
            Assert.Contains("CSV1037", r.Errors("Months.Writes"));
            Assert.NotEmpty(r.Errors("Months.Sets"));
        }

        [Fact]
        public void ChangingACollectionInItsForeach_IsReported()
        {
            var r = Harness.Verify(@"
using System.Collections.Generic;
public static class P
{
    public static void Grow(List<int> l) { foreach (var x in l) { if (x > 0) l.Add(x); } }
    public static void Clear(List<int> l) { foreach (var x in l) { l.Clear(); } }
    public static void DictAdd(Dictionary<int, int> d) { foreach (var kv in d) { d[kv.Key + 1] = 0; } }
    public static void SetAdd(HashSet<int> s) { foreach (var x in s) { s.Add(x + 1); } }
    public static void StackPush(Stack<int> s) { foreach (var x in s) { s.Push(x); } }
    public static void Explicit(List<int> l) { var e = l.GetEnumerator(); while (e.MoveNext()) { l.Add(1); } }
}", overflow: false);
            foreach (var m in new[] { "Grow", "Clear", "DictAdd", "SetAdd", "StackPush", "Explicit" }) Assert.Equal(new[] { "CSV1001" }, r.Errors("P." + m));
        }

        [Fact]
        public void KeysAndValues_AreViewsOfTheirDictionary()
        {
            var r = Harness.Verify(@"
using System.Collections.Generic;
public static class P
{
    // a new key, or Clear: the view's next MoveNext throws
    public static void KeysAdd(Dictionary<int, int> d) { foreach (var k in d.Keys) { d[k + 1000] = 0; } }
    public static void ValuesClear(Dictionary<int, int> d) { foreach (var v in d.Values) { if (v < 0) d.Clear(); } }
    // a key's value overwritten (the version stays), or a key removed (allowed since .NET Core 3.0): fine
    public static void KeysAssign(Dictionary<string, int> d) { foreach (var k in d.Keys) { d[k] = 0; } }
    public static void PairsAssign(Dictionary<int, int> d) { foreach (var kv in d) { d[kv.Key] = 1; } }
    public static void KeysRemove(Dictionary<int, int> d) { foreach (var k in d.Keys) { d.Remove(k); } }
    // a foreach's pair is one the dictionary has; a view's Count is the dictionary's
    public static int Pair(Dictionary<int, int> d) { foreach (var kv in d) { Spec.Assert(d.ContainsKey(kv.Key) && d[kv.Key] == kv.Value); return kv.Value; } return 0; }
    public static int Count(Dictionary<int, int> d) { Spec.Ensures<int>(r => r == d.Count); return d.Keys.Count; }
}", overflow: false);
            Assert.Equal(new[] { "CSV1001" }, r.Errors("P.KeysAdd"));
            Assert.Equal(new[] { "CSV1001" }, r.Errors("P.ValuesClear"));
            foreach (var m in new[] { "KeysAssign", "PairsAssign", "KeysRemove", "Pair", "Count" }) Assert.Empty(r.Errors("P." + m));
        }

        [Fact]
        public void WhatDoesNotThrow_IsNotReported()
        {
            var r = Harness.Verify(@"
using System.Collections.Generic;
public static class P
{
    public static void Other(List<int> l, List<int> m) { Spec.Requires(l != m); foreach (var x in l) { m.Add(x); } }
    public static void Break(List<int> l) { foreach (var x in l) { if (x > 0) { l.Add(x); break; } } }
    public static int Read(List<int> l) { int s = 0; foreach (var x in l) s = x; return s; }
    public static void DictRemove(Dictionary<int, int> d) { foreach (var kv in d) { if (kv.Value < 0) d.Remove(kv.Key); } }
    // (m may be l: it may change the list being enumerated)
    public static void MaybeSame(List<int> l, List<int> m) { foreach (var x in l) { m.Add(x); } }
}", overflow: false);
            foreach (var m in new[] { "Other", "Break", "Read", "DictRemove" }) Assert.Empty(r.Errors("P." + m));
            Assert.Equal(new[] { "CSV1001" }, r.Errors("P.MaybeSame"));
        }

        // (through an enumerator, Spec.Index counts the elements gone through; an unchanged collection gives its Count)
        [Fact]
        public void ThroughAnEnumerator_TheIndexCounts()
        {
            var r = Harness.Verify(@"
using System.Collections.Generic;
public static class P
{
    public static int Count(Dictionary<int, int> d) { Spec.Requires(d != null); Spec.Ensures((int r) => r == d.Count); int n = 0; foreach (var kv in d) { Spec.Invariant(n == Spec.Index(kv)); n = n + 1; } return n; }
    public static int Members(HashSet<int> s) { Spec.Requires(s != null); Spec.Ensures((int r) => r == s.Count); int n = 0; foreach (var x in s) { Spec.Invariant(n == Spec.Index(x)); n = n + 1; } return n; }
    public static int Off(Dictionary<int, int> d) { Spec.Requires(d != null); Spec.Ensures((int r) => r == d.Count + 1); int n = 0; foreach (var kv in d) { Spec.Invariant(n == Spec.Index(kv)); n = n + 1; } return n; }
    // (a Remove goes on while it's enumerated: then fewer than the Count it began with may be given)
    public static int Removes(Dictionary<int, int> d) { Spec.Requires(d != null); Spec.Modifies(ObjSet.Of(d)); Spec.Ensures((int r) => r == Spec.Old(d.Count));
        int n = 0; foreach (var kv in d) { Spec.Invariant(n == Spec.Index(kv)); d.Remove(kv.Key); n = n + 1; } return n; }
}");
            Assert.Empty(r.Errors("P.Count"));
            Assert.Empty(r.Errors("P.Members"));
            Assert.Equal(new[] { "CSV1002" }, r.Errors("P.Off"));
            Assert.Equal(new[] { "CSV1002" }, r.Errors("P.Removes"));
        }

        // (an iterator's body runs lazily: at its start and after each yield return, its caller's code may have changed
        // anything; a foreach over what it gives may run that body at each MoveNext)
        [Fact]
        public void Iterators_AndForeachOverAnyEnumerable()
        {
            var r = Harness.Verify(@"
using System.Collections.Generic;
public sealed class Box { public int V; public Box() { } }
public static class P
{
    public static IEnumerable<int> Range(int n) { Spec.Requires(n >= 0); for (int i = 0; i < n; i++) yield return i; }
    public static IEnumerable<int> Div(int n, int d) { yield return n / d; }
    public static IEnumerable<int> Stale(Box b) { Spec.Requires(b != null && b.V == 1); yield return 0; Spec.Assert(b.V == 1); }
    public static int Use() { int s = 0; foreach (var x in Range(3)) { s = x; } return s; }
    public static int Count(IEnumerable<int> xs) { Spec.Requires(xs != null); int n = 0; foreach (var x in xs) { Spec.Invariant(n == Spec.Index(x) && n < 1000); if (n == 999) break; n = n + 1; } return n; }
    public static void Keeps(Box b) { Spec.Requires(b != null); b.V = 1; foreach (var x in Range(2)) { } Spec.Assert(b.V == 1); }
}", overflow: false);
            foreach (var m in new[] { "Range", "Use", "Count" }) Assert.Empty(r.Errors("P." + m));
            Assert.Equal(new[] { "CSV1009" }, r.Errors("P.Div"));
            Assert.Equal(new[] { "CSV1004" }, r.Errors("P.Stale"));
            Assert.Equal(new[] { "CSV1004" }, r.Errors("P.Keeps"));
        }

        /// <summary>A sequence that writes, kept as an element of a collection: enumerated later, by whoever reads the element.</summary>
        [Theory]
        [InlineData("var l = new List<IEnumerable<int>>(); l.Add(xs.Select(x => Bump(r, x)));", "l[0]", true)]
        [InlineData("var l = new List<IEnumerable<int>> { xs.Select(x => Bump(r, x)) };", "l[0]", true)]
        [InlineData("var l = new Queue<IEnumerable<int>>(); l.Enqueue(xs.Select(x => Bump(r, x)));", "l.Dequeue()", true)]
        [InlineData("var l = new Dictionary<int, IEnumerable<int>>(); l.TryAdd(1, xs.Select(x => Bump(r, x)));", "l[1]", true)]
        [InlineData("var l = Enumerable.Repeat(xs.Select(x => Bump(r, x)), 1).ToList();", "l[0]", true)]
        [InlineData("var l = new List<IEnumerable<int>>(); l.Add(xs.Select(x => x));", "l[0]", false)]
        [InlineData("var l = new List<int>(); l.AddRange(xs.Select(x => Bump(r, x)));", "l", false)]
        public void AWritingSequence_KeptAsAnElement_IsReported(string make, string read, bool reported)
        {
            var result = Harness.Verify(@"using System.Collections.Generic; using System.Linq; using CsVerify;
public sealed class Box { public int Seen { get; set; } }
public static class P
{
    static int Bump(Box r, int x) { r.Seen = x; return x; }
    static int Count(Box r, IEnumerable<int> xs) { Spec.Ensures<int>(_ => r.Seen == Spec.Old(r.Seen)); return xs.ToList().Count; }
    public static void Go(Box r, List<int> xs) { " + make + @" int was = r.Seen; Count(r, " + read + @"); Spec.Assert(r.Seen == was); }
}");
            Assert.Equal(reported, result.Diagnostics.Any(d => d.Id == "CSV1037"));
        }
    }
}
