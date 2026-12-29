using System.Linq;
using Xunit;

namespace CsVerify.Tests
{
    /// <summary>
    /// Lists through their interfaces (IReadOnlyList, IList, IReadOnlyCollection, ICollection): a List's facts cross the
    /// conversion, an array is its cells, and anything else is stable only as long as nothing changes. Sets and
    /// dictionaries through theirs (IReadOnlySet, ISet, IReadOnlyDictionary): their queries are functions of the state.
    /// And the Dictionary extras (TryAdd, the capacity constructor, Remove with the value out).
    /// </summary>
    public class InterfaceTests
    {
        private const string Common = @"
#nullable enable
using System.Collections.Generic;
public static class Q
{
    public static int First(IReadOnlyList<int> xs) { Spec.Requires(xs.Count > 0); return xs[0]; }
}
";

        [Fact]
        public void ListsAndArrays_KeepTheirFacts_ThroughTheInterfaces()
        {
            var r = Harness.Verify(Common + @"
public static class P
{
    public static int List() { var l = new List<int>(); l.Add(4); return Q.First(l); }
    public static int Array() { var a = new int[] { 1, 2 }; return Q.First(a); }
    public static int Kept(List<int> l) { Spec.Requires(l.Count == 1 && l[0] == 7); Spec.Ensures<int>(r => r == 7); IReadOnlyList<int> xs = l; return xs[0]; }
    public static int Stable(IReadOnlyList<int> xs) { Spec.Requires(xs.Count > 0); var a = xs[0]; Spec.Assert(a == xs[0]); return a; }
    public static int Mutable(IList<int> xs) { Spec.Requires(xs.Count > 1); return xs[1]; }
    public static int Empty() { var l = new List<int>(); return Q.First(l); }
    public static int Unchecked(IReadOnlyList<int> xs) => xs[0];
}");
            Assert.Empty(r.Errors("Q.First"));
            foreach (var m in new[] { "List", "Array", "Kept", "Stable", "Mutable" }) Assert.Empty(r.Errors("P." + m));
            Assert.Equal(new[] { "CSV1001" }, r.Errors("P.Empty"));
            Assert.Equal(new[] { "CSV1003" }, r.Errors("P.Unchecked"));
        }

        [Fact]
        public void AChangeOfTheList_IsSeenThroughTheInterface()
        {
            var r = Harness.Verify(Common + @"
public static class P
{
    // xs may be l: after l.Clear(), xs.Count is not what it was
    public static int Aliased(List<int> l, IReadOnlyList<int> xs) { Spec.Requires(xs.Count > 0); Spec.Modifies(ObjSet.Of(l)); l.Clear(); return xs[0]; }
}");
            Assert.Equal(new[] { "CSV1003" }, r.Errors("P.Aliased"));
        }

        [Fact]
        public void ALibraryCollectionsChange_IsSeenThroughTheInterface()
        {
            // (a collection of the library's that has no model, Collection<T>: what an interface reads of it is a value
            // of the state, and a method of the library's that is handed it may change it, here or in a method called;
            // a getter doesn't)
            var r = Harness.Verify(@"using System.Collections.Generic;
using System.Collections.ObjectModel;
public static class P
{
    public static void Changed(Collection<int> xs, IReadOnlyList<int> ys) { var n = ys.Count; xs.Add(1); Spec.Assert(ys.Count == n); }
    public static void Touch(Collection<int> xs) { xs.Add(1); }
    public static void ChangedInACall(Collection<int> xs, IReadOnlyList<int> ys) { var n = ys.Count; Touch(xs); Spec.Assert(ys.Count == n); }
    public static void Read(Collection<int> xs, IReadOnlyList<int> ys) { var n = ys.Count; var m = xs.Count; Spec.Assert(ys.Count == n); }
    public static void ANewGuidIn(Collection<Guid> xs, IReadOnlyList<Guid> ys) { var g = Guid.NewGuid(); xs.Add(g); Spec.Assert(ys.Count == 0 || ys[0] != g); }
}");
            Assert.Equal(new[] { "CSV1004" }, r.Errors("Changed"));
            Assert.Equal(new[] { "CSV1004" }, r.Errors("ChangedInACall"));
            Assert.Equal(new[] { "CSV1004" }, r.Errors("ANewGuidIn"));
            Assert.Empty(r.Errors("Read"));
        }

        [Fact]
        public void TheProgramsOwnLists_AreUnknownAtEachRead()
        {
            var r = Harness.Verify(Common + @"
public sealed class Mine : IReadOnlyList<int>
{
    public int Count => 1;
    public int this[int i] => i;
    public IEnumerator<int> GetEnumerator() { yield break; }
    System.Collections.IEnumerator System.Collections.IEnumerable.GetEnumerator() => GetEnumerator();
}
public static class P
{
    public static int Twice(IReadOnlyList<int> xs) { Spec.Requires(xs.Count > 0); var a = xs[0]; Spec.Assert(a == xs[0]); return a; }
}");
            Assert.Contains("CSV1003", r.Errors("Q.First"));
            Assert.Contains("CSV1004", r.Errors("P.Twice"));
        }

        [Fact]
        public void SearchesWritesAndForeach_ThroughTheInterfaces()
        {
            var r = Harness.Verify(Common + @"
public static class P
{
    public static bool Has(IList<int> l) { Spec.Requires(l.Count == 2 && l[0] == 3 && l[1] == 4); Spec.Ensures<bool>(r => r); return l.Contains(4); }
    public static int Index(IList<string> l) { Spec.Requires(l.Count == 2 && l[0] == ""a"" && l[1] == ""b""); Spec.Ensures<int>(r => r == 1); return l.IndexOf(""b""); }
    public static void Add(List<int> list) { Spec.Requires(list.Count == 0); Spec.Modifies(ObjSet.Of(list)); IList<int> l = list; l.Add(5); Spec.Assert(list.Count == 1 && list[0] == 5); }
    public static void Set(int[] a) { Spec.Requires(a.Length == 2); IList<int> l = a; l[1] = 9; Spec.Assert(a[1] == 9); }
    public static void SetList(List<int> list) { Spec.Requires(list.Count == 2); Spec.Modifies(ObjSet.Of(list)); IList<int> l = list; l[0] = 7; Spec.Assert(list[0] == 7 && list.Count == 2); }
    public static void Removed(List<int> list)
    {
        Spec.Requires(list.Count == 2 && list[0] == 1 && list[1] == 2);
        Spec.Modifies(ObjSet.Of(list));
        ICollection<int> c = list;
        var ok = c.Remove(1);
        Spec.Assert(ok && list.Count == 1 && list[0] == 2);
    }
    // an array is fixed-size: Add throws, so nothing after it runs
    public static void ArrayAdd(int[] a) { IList<int> l = a; l.Add(1); Spec.Assert(false); }
    public static int Each(IReadOnlyList<int> xs) { int s = 0; foreach (var x in xs) { Spec.Assert(x == xs[Spec.Index(x)]); s = x; } return s; }
    public static int Count(IList<int> xs) { Spec.Ensures<int>(r => r == xs.Count); int n = 0; foreach (var x in xs) { Spec.Invariant(n == Spec.Index(x)); n = n + 1; } return n; }
    // false claims: il may be a; c may be any collection
    public static void Alias(int[] a, IList<int> il) { Spec.Requires(a.Length > 0 && a[0] == 1 && il.Count > 0); il[0] = 5; Spec.Assert(a[0] == 1); }
    public static void Anything(ICollection<int> c) { Spec.Requires(c.Count == 0); c.Add(1); Spec.Assert(c.Count == 1); }
}", overflow: false);
            foreach (var m in new[] { "Has", "Index", "Add", "Set", "SetList", "Removed", "ArrayAdd", "Each", "Count" }) Assert.Empty(r.Errors("P." + m));
            Assert.Equal(new[] { "CSV1004" }, r.Errors("P.Alias"));
            Assert.Equal(new[] { "CSV1004" }, r.Errors("P.Anything"));
        }

        [Fact]
        public void DictionaryExtras()
        {
            var r = Harness.Verify(@"
using System.Collections.Generic;
public static class P
{
    public static int Add() { var d = new Dictionary<string, int>(4); var a = d.TryAdd(""a"", 1); var b = d.TryAdd(""a"", 2); Spec.Assert(a && !b && d.Count == 1); return d[""a""]; }
    public static int First() { Spec.Ensures<int>(r => r == 1); var d = new Dictionary<string, int>(); d.TryAdd(""a"", 1); d.TryAdd(""a"", 2); return d[""a""]; }
    public static int Out() { var d = new Dictionary<int, int>(); d[3] = 9; var ok = d.Remove(3, out var v); Spec.Assert(ok && v == 9 && d.Count == 0); return v; }
}");
            Assert.True(r.Success, string.Join("\n", r.Diagnostics));
        }

        [Fact]
        public void ExplicitImplementations_KeepTheInterfacesContract()
        {
            var r = Harness.Verify(@"
public interface ICounter { int Next(); }
[ContractClassFor(typeof(ICounter))]
internal abstract class CounterContract : ICounter { public int Next() { Spec.Ensures<int>(r => r > 0); return default; } }
public class One : ICounter { int ICounter.Next() { return 1; } }
public class Zero : ICounter { int ICounter.Next() { return 0; } }
public static class P { public static int Ask(ICounter c) { Spec.Ensures<int>(r => r > 0); return c.Next(); } }");
            Assert.Empty(r.Errors("One.ICounter.Next"));
            Assert.Equal(new[] { "CSV1002" }, r.Errors("Zero.ICounter.Next"));
            Assert.Empty(r.Errors("P.Ask"));
        }

        [Fact]
        public void GenericInterfaces_AndSelfConstrainedTypeParameters()
        {
            var r = Harness.Verify(@"
using System.Threading.Tasks;
public interface IKey<T> where T : IKey<T> { int K(); }
[ContractClassFor(typeof(IKey<>))]
internal abstract class KeyContract<T> : IKey<T> where T : IKey<T> { public int K() { Spec.Ensures<int>(r => r > 0); return default; } }
public sealed class Kk : IKey<Kk> { public Kk() { } public int K() => 1; }
public sealed class Kz : IKey<Kz> { public Kz() { } public int K() => 0; }
public static class G
{
    public static int Gen<T>(T x) where T : IKey<T> { Spec.Requires(x != null); Spec.Ensures<int>(r => r > 0); return x.K(); }
    public static int GenBad<T>(T x) where T : IKey<T> { Spec.Requires(x != null); Spec.Ensures<int>(r => r > 1); return x.K(); }
    public static int Use() { Spec.Ensures<int>(r => r > 0); return Gen(new Kk()); }
    public static async Task Both(Task a, Task b) { Spec.Requires(a != null && b != null); await Task.WhenAll(a, b); }
}");
            foreach (var good in new[] { "Kk.K", "G.Gen", "G.Use", "G.Both" })
                Assert.True(r[good].Verified, good + ": " + string.Join("; ", r[good].Diagnostics.Select(d => d.Message)));
            Assert.Equal(new[] { "CSV1002" }, r.Errors("Kz.K"));
            Assert.Equal(new[] { "CSV1002" }, r.Errors("G.GenBad"));
        }

        [Fact]
        public void OtherMembersAndForeach_ThroughTheInterfaces()
        {
            var r = Harness.Verify(Common + @"
public static class P
{
    public static bool Has(ICollection<int> l) { Spec.Requires(l != null); return l.Contains(3); }
    public static int Last(IList<int> l) { Spec.Requires(l != null); int s = 0; foreach (var x in l) { s = x; } return s; }
    public static void Guess(IList<int> l) { Spec.Requires(l != null); foreach (var x in l) { Spec.Assert(x == 5); } }
}");
            Assert.Empty(r.Errors("P.Has"));
            Assert.Empty(r.Errors("P.Last"));
            Assert.Equal(new[] { "CSV1004" }, r.Errors("P.Guess"));
        }

        [Fact]
        public void SetsAndDictionaries_AreRead_ThroughTheirInterfaces()
        {
            // (a query of IReadOnlySet, ISet or IReadOnlyDictionary is a function of the state: it changes nothing, and
            // asked again in the same state it answers the same)
            var r = Harness.Verify(Common + @"
public sealed class Ledger
{
    private readonly List<string> lines = new();
    public IReadOnlySet<int> Done { get; private set; } = new HashSet<int>();
    public IReadOnlyDictionary<int, string> Names { get; private set; } = new Dictionary<int, string>();
    public void Mark(int id, string line)
    {
        Spec.Ensures(lines.Count >= Spec.Old(lines.Count));
        if (Done.Contains(id)) { return; }
        Done = new HashSet<int>(Done) { id };
        lines.Add(line);
    }
    public bool Twice(int id) { Spec.Ensures<bool>(r => r); return Done.Contains(id) == Done.Contains(id); }
    public bool Covers(int[] xs) { Spec.Ensures(lines.Count == Spec.Old(lines.Count)); Spec.Ensures<bool>(r => r); return Done.IsSupersetOf(xs) == Done.IsSupersetOf(xs); }
    public string? NameOf(int id) { Spec.Ensures(lines.Count == Spec.Old(lines.Count)); return Names.TryGetValue(id, out var v) ? v : null; }
    public string Named(int id) { Spec.Requires(Names.ContainsKey(id)); Spec.Ensures(lines.Count == Spec.Old(lines.Count)); return Names[id]; }
    public string Unnamed(int id) => Names[id];
    public int HowMany() { Spec.Ensures<int>(r => r >= 0 && r == Names.Count); return Names.Count; }
    public void Kept(int id) { Spec.Ensures(Done.Contains(id) == Spec.Old(Done.Contains(id))); var x = Done.Contains(0); }
    public void Replaced(int id) { Spec.Ensures(Done.Contains(id)); Done = new HashSet<int> { id }; }
    public void Guessed(int id) { Spec.Ensures(Done.Contains(id)); }
    // (what a copy of a set behind an interface holds isn't said: the comparer of what is behind it is unknown)
    public void Copied(int id, int other) { Spec.Requires(Done.Contains(other)); Spec.Ensures(Done.Contains(other)); Done = new HashSet<int>(Done) { id }; }
}
// (a set of known class behind a getter: the HashSet's own facts, kept across writes to other objects)
public sealed class Shelf
{
    private readonly HashSet<int> own = new();
    private int writes;
    public IReadOnlySet<int> View => own;
    public void Put(int k) { Spec.Ensures(View.Contains(k)); own.Add(k); }
    public void Counted(int k) { Spec.Requires(own.Contains(k)); writes = 1; var has = View.Contains(k); Spec.Assert(has); }
    public void Copy(int k) { Spec.Requires(own.Contains(k)); var c = new HashSet<int>(own) { 0 }; Spec.Assert(c.Contains(k)); }
}
public static class W
{
    public static bool Writable(ISet<int> s, int[] xs) { Spec.Ensures<bool>(r => r); return s.Overlaps(xs) == s.Overlaps(xs); }
    public static bool Needs(IReadOnlySet<int> s, int k) { Spec.Requires(s.Contains(k)); Spec.Ensures<bool>(r => r); return s.Contains(k); }
    public static void Meets(IReadOnlySet<int> s) { if (s.Contains(2)) { Needs(s, 2); } }
    public static void Misses(IReadOnlySet<int> s) { Needs(s, 2); }
}");
            foreach (var good in new[] { "Ledger.Mark", "Ledger.Twice", "Ledger.Covers", "Ledger.NameOf", "Ledger.Named", "Ledger.HowMany", "Ledger.Kept", "Ledger.Replaced", "W.Writable", "W.Needs", "W.Meets", "Shelf.Put", "Shelf.Counted", "Shelf.Copy" })
                Assert.True(r[good].Verified, good + ": " + string.Join("; ", r[good].Diagnostics.Select(d => d.Message)));
            Assert.Equal(new[] { "CSV1001" }, r.Errors("Ledger.Unnamed"));
            Assert.Equal(new[] { "CSV1002" }, r.Errors("Ledger.Guessed"));
            Assert.Equal(new[] { "CSV1002" }, r.Errors("Ledger.Copied"));
            Assert.Equal(new[] { "CSV1001" }, r.Errors("W.Misses"));
            Assert.Contains("System.Collections.Generic.IReadOnlySet<T>.Contains(T)", r.Assumptions);
        }

        [Fact]
        public void AModeledCollectionBehindTheInterface_AnswersAsItself()
        {
            var r = Harness.Verify(Common + @"
public static class B
{
    public static void Set() { var h = new HashSet<int> { 1 }; IReadOnlySet<int> s = h; Spec.Assert(s.Contains(1) && !s.Contains(5) && s.Count == 1); h.Add(5); Spec.Assert(s.Contains(5)); }
    public static void Stale() { var h = new HashSet<int> { 1 }; IReadOnlySet<int> s = h; var a = s.Contains(5); h.Add(5); Spec.Assert(a == s.Contains(5)); }
    public static void Names() { var h = new HashSet<string> { ""a"" }; IReadOnlySet<string> s = h; Spec.Assert(s.Contains(""a"") && !s.Contains(""b"")); }
    public static void Map() { var d = new Dictionary<int, string> { [1] = ""a"" }; IReadOnlyDictionary<int, string> r = d; Spec.Assert(r.ContainsKey(1) && !r.ContainsKey(2) && r.Count == 1); }
    public static void MapValue() { var d = new Dictionary<int, int> { [1] = 7 }; IReadOnlyDictionary<int, int> r = d; Spec.Assert(r[1] == 7); }
    public static void MapLookup() { var d = new Dictionary<int, int> { [1] = 7 }; IReadOnlyDictionary<int, int> r = d; var has = r.TryGetValue(1, out var v); Spec.Assert(has && v == 7); }
}");
            foreach (var good in new[] { "B.Set", "B.Names", "B.Map", "B.MapValue", "B.MapLookup" })
                Assert.True(r[good].Verified, good + ": " + string.Join("; ", r[good].Diagnostics.Select(d => d.Message)));
            Assert.Equal(new[] { "CSV1004" }, r.Errors("B.Stale"));
        }

        [Fact]
        public void AStateChange_ForgetsWhatAnInterfaceAnswered()
        {
            // (what is behind the interface is unknown, so what it answers is of the whole state: kept where nothing is
            // written (a loop that only reads, a query in a LINQ lambda), unknown again after any write or call that writes)
            var r = Harness.Verify(@"using System.Linq;
" + Common + @"
public sealed class Holder { private readonly HashSet<int> own = new(); public IReadOnlySet<int> View => own; public void Put(int n) { own.Add(n); } }
public sealed class F
{
    private int k;
    public static void ThroughAHolder(Holder x) { var a = x.View.Contains(3); x.Put(3); Spec.Assert(a == x.View.Contains(3)); }
    public static void AnotherSetChanges(IReadOnlySet<int> s, ISet<int> m) { var a = s.Contains(3); m.Add(3); Spec.Assert(a == s.Contains(3)); }
    public void AFieldWrite(IReadOnlySet<int> s) { var a = s.Contains(1); k = 1; Spec.Assert(a == s.Contains(1)); }
    public static void ALoopThatReads(IReadOnlySet<int> s, int[] xs)
    {
        var a = s.Contains(3);
        int n = 0;
        for (int i = 0; i < xs.Length; i++) { Spec.Invariant(0 <= i && i <= xs.Length && 0 <= n && n <= i); if (s.Contains(xs[i])) { n++; } }
        Spec.Assert(a == s.Contains(3));
    }
    public static void ALoopThatWrites(IReadOnlySet<int> s, int[] xs)
    {
        var a = s.Contains(3);
        for (int i = 0; i < xs.Length; i++) { Spec.Invariant(0 <= i && i <= xs.Length); xs[i] = 0; }
        Spec.Assert(a == s.Contains(3));
    }
    public static int HowMany(IReadOnlySet<int> s, int[] xs) { Spec.Ensures<int>(r => r >= 0); return xs.Count(x => s.Contains(x)); }
    public static bool All(IReadOnlySet<int> s, int[] xs) { Spec.Ensures<bool>(r => r == Spec.Forall(0, xs.Length, i => s.Contains(xs[i]))); return xs.All(x => s.Contains(x)); }
    // (a lemma's call runs nothing: the state after it is the state before it, as Dafny's lemma leaves the heap)
    public static void AcrossALemma(IReadOnlySet<int> s, int i) { Spec.Requires(0 <= i && i <= 1000); var a = s.Contains(1); Arith.MulMonotone(i, i, 1000, 1000); Spec.Assert(a == s.Contains(1)); }
}");
            foreach (var good in new[] { "F.ALoopThatReads", "F.HowMany", "F.All", "F.AcrossALemma" })
                Assert.True(r[good].Verified, good + ": " + string.Join("; ", r[good].Diagnostics.Select(d => d.Message)));
            foreach (var bad in new[] { "F.ThroughAHolder", "F.AnotherSetChanges", "F.AFieldWrite", "F.ALoopThatWrites" })
                Assert.Equal(new[] { "CSV1004" }, r.Errors(bad));
        }

        [Fact]
        public void PureMembers_ThatReadThroughAnInterface_AreFunctionsOfTheState()
        {
            // (Dafny's function that reads the heap takes the heap: one that reads through an interface takes the state,
            // every map of it, and its body is its definition, of every state)
            var r = Harness.Verify(Common + @"
public sealed class Shelf
{
    public IReadOnlySet<int> Seen { get; }
    public IReadOnlyList<int> Rows { get; }
    public IReadOnlyDictionary<string, int> Prices { get; }
    public int Limit;
    public Shelf(IReadOnlySet<int> seen, IReadOnlyList<int> rows, IReadOnlyDictionary<string, int> prices) { Seen = seen; Rows = rows; Prices = prices; }

    [Pure] public bool Has(int x) => Seen.Contains(x);
    [Pure] public bool HasBoth(int x, int y) => Has(x) && Has(y);
    [Pure] public bool Full => Rows.Count >= Limit;
    [Pure] public int First() { Spec.Requires(Rows.Count > 0); return Rows[0]; }
    [Pure] public bool Priced(string k) { Spec.Ensures<bool>(r => r == Prices.ContainsKey(k)); return Prices.ContainsKey(k); }
    [Pure] public static bool Any(IReadOnlySet<int> s, int x) => s.Contains(x);

    public void Unfolds(int x, int y) { if (Seen.Contains(x) && Seen.Contains(y)) { Spec.Assert(HasBoth(x, y)); } }
    public void Folds(int x) { if (Has(x)) { Spec.Assert(Seen.Contains(x)); } }
    public bool ByContract(int x) { Spec.Ensures<bool>(r => r == Has(x)); return Seen.Contains(x); }
    public void Needs(int x) { Spec.Requires(Has(x)); Spec.Assert(Any(Seen, x)); }
    public void CallsNeeds(int x) { if (Seen.Contains(x)) { Needs(x); } }
    public void FullByCount() { Spec.Requires(Rows.Count >= Limit); Spec.Assert(Full); }
    public int FirstRow() { Spec.Requires(Rows.Count > 0); Spec.Ensures<int>(r => r == First()); return Rows[0]; }
    public void PricedBy(string k) { Spec.Requires(Prices.ContainsKey(k)); Spec.Assert(Priced(k)); }
    public void Twice(int x) { var a = Has(x); var b = Has(x); Spec.Assert(a == b); }
    public void AcrossALemma(int x, int i) { Spec.Requires(0 <= i && i <= 1000); var a = Has(x); Arith.MulMonotone(i, i, 1000, 1000); Spec.Assert(a == Has(x)); }
    public void InALoop(int n) { Spec.Requires(Has(1)); for (int i = 0; i < n; i++) { Spec.Invariant(Has(1)); } Spec.Assert(Seen.Contains(1)); }

    // (of the state: unknown again after a write, and of another object)
    public void AfterAWrite(int x) { var a = Has(x); Limit = 3; Spec.Assert(a == Has(x)); }
    public void NotKnown(int x) { Spec.Assert(Has(x)); }
    public void FirstUnchecked() { var f = First(); }
    public void Other(int x, Shelf o) { Spec.Requires(Has(x)); Spec.Assert(o.Has(x)); }
    public void ALoopThatWrites(int n) { Spec.Requires(Has(1)); for (int i = 0; i < n; i++) { Limit = i; } Spec.Assert(Has(1)); }
}");
            foreach (var good in new[] { "Shelf.Has", "Shelf.HasBoth", "Shelf.First", "Shelf.Priced", "Shelf.Any", "Shelf.Unfolds", "Shelf.Folds", "Shelf.ByContract", "Shelf.Needs", "Shelf.CallsNeeds",
                                         "Shelf.FullByCount", "Shelf.FirstRow", "Shelf.PricedBy", "Shelf.Twice", "Shelf.AcrossALemma", "Shelf.InALoop" })
                Assert.True(r[good].Verified, good + ": " + string.Join("; ", r[good].Diagnostics.Select(d => d.Message)));
            foreach (var bad in new[] { "Shelf.AfterAWrite", "Shelf.NotKnown", "Shelf.Other", "Shelf.ALoopThatWrites" })
                Assert.Equal(new[] { "CSV1004" }, r.Errors(bad));
            Assert.Equal(new[] { "CSV1001" }, r.Errors("Shelf.FirstUnchecked"));
        }

        [Fact]
        public void AMemberTakenAsAFunctionForItsBody_MayReadThroughAnInterface()
        {
            // (an expression function, with no [Pure]: of the state as one marked [Pure] is, where its expression reads
            // through an interface)
            var r = Harness.Verify(Common + @"
public class Rack
{
    public IReadOnlyList<int> Rows { get; }
    public IReadOnlySet<int> Seen { get; }
    public Rack(IReadOnlyList<int> rows, IReadOnlySet<int> seen) { Rows = rows; Seen = seen; }
    public bool HasRows => Rows.Count > 0;
    public int Size => Rows.Count;
    public bool Has(int x) => Seen.Contains(x);
    public bool HasFirst => HasRows && Has(Rows[0]);
    public static bool NonEmpty(IReadOnlyList<int> xs) => xs.Count > 0;

    public int First() { Spec.Requires(HasRows); return Rows[0]; }
    public void Uses(int x) { Spec.Requires(Has(x)); Spec.Assert(Seen.Contains(x)); }
    public void InCode() { if (HasRows) { var f = First(); } }
    public void Unfolds() { Spec.Requires(HasFirst); Spec.Assert(Seen.Contains(Rows[0])); }
    public void OfAnArgument() { Spec.Requires(NonEmpty(Rows)); var f = Rows[0]; }
    public void Kept() { var a = HasRows; Spec.Assert(a == HasRows); Spec.Assert(Size >= 0); }

    public void AfterAWrite(List<int> other) { var a = Size; other.Add(1); Spec.Assert(a == Size); }
    public void NotKnown() { Spec.Assert(HasRows); }
    public void Unchecked() { var f = First(); }
}
public class Crate<T>
{
    public IReadOnlyList<T> Items { get; }
    public Crate(IReadOnlyList<T> items) { Items = items; }
    public bool Empty => Items.Count == 0;
    public T Head() { Spec.Requires(!Empty); return Items[0]; }
    public void Use() { if (!Empty) { var h = Head(); } }
}");
            foreach (var good in new[] { "Rack.First", "Rack.Uses", "Rack.InCode", "Rack.Unfolds", "Rack.OfAnArgument", "Rack.Kept", "Crate.Head", "Crate.Use" })
                Assert.True(r[good].Verified, good + ": " + string.Join("; ", r[good].Diagnostics.Select(d => d.Message)));
            foreach (var bad in new[] { "Rack.AfterAWrite", "Rack.NotKnown" })
                Assert.Equal(new[] { "CSV1004" }, r.Errors(bad));
            Assert.Equal(new[] { "CSV1001" }, r.Errors("Rack.Unchecked"));
        }

        [Fact]
        public void AVirtualPureMember_IsOneFunctionOfTheState_WhateverItsOverridesRead()
        {
            // (a member an override may answer takes the state, as an override that reads through an interface does: the
            // dispatch axiom equates functions of the same maps. Called through its object in code, its value is the
            // function's, as a call of Dafny's function is; base.M() is the base's body, and no function of this object)
            var r = Harness.Verify(Common + @"
public abstract class Rule
{
    [Pure] public abstract bool Allows(int x);
}
public sealed class Positive : Rule
{
    [Pure] public override bool Allows(int x) => x > 0;
}
public sealed class Listed : Rule
{
    private readonly HashSet<int> own = new HashSet<int>();
    public IReadOnlySet<int> Seen { get; }
    public Listed(IReadOnlySet<int> seen) { Seen = seen; }
    [Pure] public override bool Allows(int x) => Seen.Contains(x);
    public void Put(int x) { own.Add(x); }
}
public class Basis
{
    [Pure] public virtual int Weight() { Spec.Ensures<int>(r => r >= 0); return 0; }
    public void Same() { var a = Weight(); Spec.Assert(a == Weight()); }
    public void AnOverrideMayAnswer() { var a = Weight(); Spec.Assert(a == 0); }
}
public class Raised : Basis
{
    [Pure] public override int Weight() { Spec.Ensures<int>(r => r >= 0); return 1; }
    public void ThroughBase() { var b = base.Weight(); Spec.Assert(b == Weight()); }
    public void ThroughBaseByContract() { var b = base.Weight(); Spec.Assert(b >= 0); }
}
public static class Use
{
    [Pure] public static bool Both(Rule a, Rule b, int x) => a.Allows(x) && b.Allows(x);
    public static void Direct(Positive e) { Spec.Assert(e.Allows(4)); }
    // (a value converted to a base type is still an instance of the type it had: of a sealed class, exactly of it)
    public static void Converted(Positive e) { Rule r = e; Spec.Assert(r.Allows(4)); Spec.Assert(!r.Allows(0)); }
    public static void ConvertedListed(Listed l, int x) { Rule r = l; if (l.Seen.Contains(x)) { Spec.Assert(r.Allows(x)); } }
    public static void NotSealed(Raised d) { Basis b = d; Spec.Assert(b.Weight() == 1); }
    public static void Required(Rule a, Rule b, int x) { Spec.Requires(a.Allows(x) && b.Allows(x)); Spec.Assert(Both(a, b, x)); }
    public static void Tested(Rule a, Rule b, int x) { if (a.Allows(x) && b.Allows(x)) { Spec.Assert(Both(a, b, x)); } }
    public static void Kept(Rule a, int x) { var v = a.Allows(x); Spec.Assert(v == a.Allows(x)); }
    public static void Unknown(Rule a, int x) { Spec.Assert(a.Allows(x)); }
    public static void AfterAWrite(Rule a, Listed l, int x) { var v = a.Allows(x); l.Put(x); Spec.Assert(v == a.Allows(x)); }
}");
            foreach (var good in new[] { "Positive.Allows", "Listed.Allows", "Basis.Same", "Raised.ThroughBaseByContract", "Use.Both", "Use.Direct", "Use.Converted", "Use.ConvertedListed", "Use.Required", "Use.Tested", "Use.Kept" })
                Assert.True(r[good].Verified, good + ": " + string.Join("; ", r[good].Diagnostics.Select(d => d.Message)));
            foreach (var bad in new[] { "Basis.AnOverrideMayAnswer", "Raised.ThroughBase", "Use.NotSealed", "Use.Unknown", "Use.AfterAWrite" })
                Assert.Equal(new[] { "CSV1004" }, r.Errors(bad));
        }

        [Fact]
        public void AFunctionsValue_HasItsType_InASpecification()
        {
            // (Dafny's consequence axiom: a function's value has its type. Here, not null where its type says so, where
            // the function is defined; not of a constructor's own object before its fields are set)
            var r = Harness.Verify(Common + @"
public sealed class Tray
{
    private readonly HashSet<int> own = new HashSet<int>();
    private string label;
    public IReadOnlySet<int> View => own;
    [Pure] public string Label => label;
    [Pure] public static string LabelOf(Tray t) => t.label;
    public Tray() { label = ""a""; }
    public void ByGetter(int k) { Spec.Requires(View.Contains(k)); }
    public void Named() { Spec.Assert(Label != null); Spec.Assert(LabelOf(this) != null); }
    public static void Each(Tray[] ts) { Spec.Requires(Spec.Forall(0, ts.Length, i => ts[i] != null)); Spec.Assert(Spec.Forall(0, ts.Length, i => ts[i].Label != null)); }
    public static void OfNull(Tray? t) { Spec.Assert(t == null || t.Label != null); }
}
public sealed class Early
{
    private string label;
    [Pure] public string Label => label;
    public Early() { Spec.Assert(Label != null); label = ""a""; }
}
public sealed class EarlyOf
{
    private string label;
    [Pure] public static string LabelOf(EarlyOf t) => t.label;
    public EarlyOf() { Spec.Assert(LabelOf(this) != null); label = ""a""; }
}");
            foreach (var good in new[] { "Tray.ByGetter", "Tray.Named", "Tray.Each", "Tray.OfNull" })
                Assert.True(r[good].Verified, good + ": " + string.Join("; ", r[good].Diagnostics.Select(d => d.Message)));
            // (nor is the function one of it, yet: CSV1012)
            foreach (var bad in new[] { "Early..ctor", "EarlyOf..ctor" })
                Assert.Equal(new[] { "CSV1004", "CSV1012" }, r.Errors(bad));
        }

        /// <summary>A contract written as the member's expression is one, as in a block.</summary>
        [Fact]
        public void AContractOfOneClause_MayBeTheMembersExpression()
        {
            var r = Harness.Verify(@"using System; using CsVerify;
public interface IStore { void Put(int[] a, int i); }
[ContractClassFor(typeof(IStore))]
internal abstract class StoreContract : IStore { public void Put(int[] a, int i) => Spec.Requires(a != null && 0 <= i && i < a.Length); }
public sealed class Store : IStore { public void Put(int[] a, int i) { var x = a[i]; } }
public static class T
{
    static void Good(IStore s) { Spec.Requires(s != null); s.Put(new int[2], 1); }
    static void Bad(IStore s) { Spec.Requires(s != null); s.Put(new int[2], 5); }
    static void Ensures(int x) => Spec.Ensures(x > 0);
}");
            Assert.Empty(r.Errors("Store.Put"));
            Assert.Empty(r.Errors("T.Good"));
            Assert.Contains("CSV1001", r.Errors("T.Bad"));
            Assert.Contains("CSV1002", r.Errors("T.Ensures"));
        }
    }
}
