using System.Linq;
using CsVerify.Verifier;
using Xunit;

namespace CsVerify.Tests
{
    /// <summary>
    /// A generic class that reads and writes a collection of its type parameter (a List&lt;T&gt;, a T[], a collection's
    /// interface): verified once, of boxes. The collection may be one the code that knows T holds too, so the
    /// collections of the kinds the class is given have one storage for both (Dafny's, where every collection has it).
    /// </summary>
    public class GenericCollectionsTests
    {
        private const string Usings = "using System; using System.Collections.Generic; using System.Linq; using CsVerify;\n";

        private const string Bag = @"public sealed class Bag<T>
{
    public readonly List<T> Items = new();
    public Bag() { Spec.Ensures(Items.Count == 0); }
    public void Add(T x)
    {
        Spec.Modifies(ObjSet.Of(Items));
        Spec.Ensures(Items.Count == Spec.Old(Items.Count) + 1);
        Spec.Ensures(Ghost.Of(Items[Items.Count - 1]) == Ghost.Of(x));
        Spec.Ensures(Spec.Forall(0, Spec.Old(Items.Count), i => Ghost.Of(Items[i]) == Spec.Old(Ghost.Of(Items[i]))));
        Items.Add(x);
    }
    public T Last()
    {
        Spec.Requires(Items.Count > 0);
        Spec.Modifies(ObjSet.Empty);
        Spec.Ensures<T>(r => Ghost.Of(r) == Ghost.Of(Items[Items.Count - 1]));
        return Items[Items.Count - 1];
    }
    public int Visits() { int n = 0; foreach (var x in Items) { if (n < 1000) { n++; } } return n; }
}
";

        [Fact]
        public void AGenericClasssList_IsTheListTheCodeThatKnowsItsTypeHolds()
        {
            var r = Harness.Verify(Usings + Bag + @"public static class Use
{
    public static int Two()
    {
        var b = new Bag<int>();
        b.Add(3);
        b.Add(4);
        Spec.Assert(b.Items.Count == 2 && b.Items[0] == 3 && b.Items[1] == 4);
        return b.Last();
    }
    // (the class's list, written by the code that knows its type: the class reads what was written)
    public static void Written()
    {
        var b = new Bag<int>();
        b.Add(3);
        b.Items[0] = 9;
        var x = b.Last();
        Spec.Assert(x == 9);
    }
    public static void WrittenWrong()
    {
        var b = new Bag<int>();
        b.Add(3);
        b.Items[0] = 9;
        var x = b.Last();
        Spec.Assert(x == 3);
    }
    public static void Strings(List<string> names)
    {
        Spec.Requires(names.Count > 0);
        var b = new Bag<string>();
        b.Add(names[0]);
        var last = b.Last();
        Spec.Assert(last == names[0]);
    }
    // (what is read of a list of ints is an int, whoever wrote it)
    public static long Within(Bag<int> b)
    {
        Spec.Requires(b.Items.Count > 0);
        var x = b.Items[0];
        Spec.Assert(int.MinValue <= x && x <= int.MaxValue);
        return (long)x + 1;
    }
    // (LINQ over the class's list, read by its definitions as any list's is)
    public static int Positive(Bag<int> b) => b.Items.Count(x => x > 0);
}");
            foreach (var m in new[] { "Bag.Add", "Bag.Last", "Bag.Visits", "Use.Two", "Use.Written", "Use.Strings", "Use.Within", "Use.Positive" })
            {
                Assert.True(r.Errors(m).Length == 0, r.Explain(m));
            }
            Assert.Equal(new[] { "CSV1004" }, r.Errors("Use.WrittenWrong"));
        }

        [Fact]
        public void AGenericClasssArray_IsTheArrayItWasGiven()
        {
            var r = Harness.Verify(Usings + @"public sealed class Slots<T>
{
    private readonly T[] cells;
    private int n;
    public Slots(T[] cells) { Spec.Ensures(this.cells == cells && n == 0); this.cells = cells; }
    public Slots(int size) { Spec.Requires(0 <= size && size < 1000); Spec.Ensures(cells.Length == size && n == 0); cells = new T[size]; }
    public void Push(T x)
    {
        Spec.Requires(0 <= n && n < cells.Length);
        Spec.Modifies(ObjSet.Of(this).Union(ObjSet.Of(cells)));
        Spec.Ensures(n == Spec.Old(n) + 1 && Ghost.Of(cells[Spec.Old(n)]) == Ghost.Of(x));
        Spec.Ensures(Spec.Forall(0, cells.Length, i => i == Spec.Old(n) || Ghost.Of(cells[i]) == Spec.Old(Ghost.Of(cells[i]))));
        cells[n] = x;
        n++;
    }
    public T Top()
    {
        Spec.Requires(0 < n && n <= cells.Length);
        Spec.Modifies(ObjSet.Empty);
        Spec.Ensures<T>(r => Ghost.Of(r) == Ghost.Of(cells[n - 1]));
        return cells[n - 1];
    }
}
public static class Use
{
    public static void Given()
    {
        var a = new int[4];
        var s = new Slots<int>(a);
        s.Push(5);
        // (the array the class was given is the one here)
        Spec.Assert(a[0] == 5 && a[1] == 0);
        a[0] = 6;
        var top = s.Top();
        Spec.Assert(top == 6);
    }
    public static void GivenWrong()
    {
        var a = new int[4];
        var s = new Slots<int>(a);
        s.Push(5);
        a[0] = 6;
        var top = s.Top();
        Spec.Assert(top == 5);
    }
    public static string Made()
    {
        var s = new Slots<string>(2);
        s.Push(""a"");
        return s.Top();
    }
}");
            foreach (var m in new[] { "Slots.Push", "Slots.Top", "Use.Given", "Use.Made" })
            {
                Assert.True(r.Errors(m).Length == 0, r.Explain(m));
            }
            Assert.Equal(new[] { "CSV1004" }, r.Errors("Use.GivenWrong"));
        }

        [Fact]
        public void CollectionsOfTwoKinds_AreTwoObjects()
        {
            // (ints and strings are both given to the class, so both kinds' collections are in the one storage: an
            // array of ints is still no list of strings, and a write of one leaves the other)
            var r = Harness.Verify(Usings + Bag + @"public static class Use
{
    public static void Apart(int[] counts, List<string> names, string[] labels)
    {
        Spec.Requires(counts.Length > 0 && names.Count > 0 && labels.Length > 0);
        var name = names[0];
        var label = labels[0];
        counts[0] = 7;
        Spec.Assert(names[0] == name && labels[0] == label);
        names[0] = ""x"";
        Spec.Assert(counts[0] == 7 && labels[0] == label);
    }
    public static void Same(int[] a, int[] b)
    {
        Spec.Requires(a.Length > 0 && b.Length > 0);
        var was = b[0];
        a[0] = 7;
        Spec.Assert(b[0] == was);
    }
    public static int Both()
    {
        var ints = new Bag<int>();
        var strings = new Bag<string>();
        ints.Add(1);
        strings.Add(""s"");
        Spec.Assert(ints.Items.Count == 1 && ints.Items[0] == 1);
        return strings.Items[0].Length;
    }
}");
            foreach (var m in new[] { "Use.Apart", "Use.Both" })
            {
                Assert.True(r.Errors(m).Length == 0, r.Explain(m));
            }
            Assert.Equal(new[] { "CSV1004" }, r.Errors("Use.Same"));
        }

        private static string Boogie(string source)
        {
            var file = System.IO.Path.Combine(System.IO.Path.GetTempPath(), "csverify-shared-" + System.Guid.NewGuid().ToString("N") + ".bpl");
            try
            {
                var r = Engine.VerifySources(new[] { ("Test.cs", Harness.Usings + source) }, new VerifierOptions { BoogieOut = file });
                Assert.True(r.CompilationErrors.Count == 0, string.Join("\n", r.CompilationErrors));
                Assert.True(r.Methods.All(m => m.Verified), string.Join(", ", r.Methods.Where(m => !m.Verified).Select(m => m.Name)));
                return System.IO.File.ReadAllText(file);
            }
            finally
            {
                System.IO.File.Delete(file);
            }
        }

        [Fact]
        public void OnlyKindsWhoseElementsGenericTypesRead_AreKeptAsBoxes()
        {
            const string use = @"public static class Use
{
    public static int First(List<int> xs) { Spec.Requires(xs.Count > 0); return xs[0]; }
    public static string Name(List<string> xs) { Spec.Requires(xs.Count > 0); return xs[0]; }
}";
            // (a type that only carries the collection: assigned, returned, compared, its length asked, given to its
            // own constructor. No element is read as a box, so the lists of ints are lists of ints, as without it)
            var carried = Boogie(Usings + @"public sealed class Carrier<T>
{
    public IReadOnlyList<T> Rows { get; }
    public Carrier(IReadOnlyList<T> rows) { Rows = rows; }
    public static Carrier<T> Of(IReadOnlyList<T> rows) => rows.Count == 0 ? new Carrier<T>(rows) : new Carrier<T>(rows) { };
    public bool Has(IReadOnlyList<T> rows) => Rows == rows;
    public int Size() => Rows.Count;
}
public static class Makes { public static Carrier<int> Ints(List<int> xs) => Carrier<int>.Of(xs); }
" + use);
            Assert.Contains("$F.$M.Items.Int32", carried);
            Assert.DoesNotContain("$unrow.Int32(", carried);
            Assert.DoesNotContain("$unbox.Int32($F.$M.Items.Box", carried);
            // (one that reads an element: the kind it is given, ints, is kept as boxes; strings, which it isn't given, are not)
            var read = Boogie(Usings + @"public sealed class Reader<T>
{
    public IReadOnlyList<T> Rows { get; }
    public Reader(IReadOnlyList<T> rows) { Rows = rows; }
    public T First() { Spec.Requires(Rows.Count > 0); return Rows[0]; }
}
public static class Makes { public static Reader<int> Ints(List<int> xs) => new Reader<int>(xs); }
" + use);
            Assert.Contains("$unrow.Int32($F.$M.Items.Box", read);
            Assert.DoesNotContain("$F.$M.Items.Int32", read);
            Assert.Contains("$F.$M.Items.Ref", read);
        }

        [Fact]
        public void AGenericClass_ReadsACollectionBehindAnInterface_AndHandsItToGenericMethods()
        {
            var r = Harness.Verify(Usings + @"public static class G
{
    public static T Head<T>(IReadOnlyList<T> xs) { Spec.Requires(xs.Count > 0); Spec.Ensures<T>(r => Ghost.Of(r) == Ghost.Of(xs[0])); return xs[0]; }
}
public sealed class Page<T>
{
    public IReadOnlyList<T> Rows { get; }
    public Page(IReadOnlyList<T> rows) { Spec.Ensures(Rows == rows); Rows = rows; }
    public T First() { Spec.Requires(Rows.Count > 0); Spec.Ensures<T>(r => Ghost.Of(r) == Ghost.Of(Rows[0])); return Rows[0]; }
    public T FirstByMethod() { Spec.Requires(Rows.Count > 0); Spec.Ensures<T>(r => Ghost.Of(r) == Ghost.Of(Rows[0])); return G.Head(Rows); }
    public int Size() { Spec.Ensures<int>(n => n == Rows.Count); return Rows.Count; }
}
public static class Use
{
    public static void OfAList(List<int> xs)
    {
        Spec.Requires(xs.Count == 2 && xs[0] == 3);
        var p = new Page<int>(xs);
        var n = p.Size();
        Spec.Assert(n == 2);
        var a = p.First();
        var b = p.FirstByMethod();
        Spec.Assert(a == 3 && b == 3);
        // (the page's rows are the list: it reads what the list holds now)
        xs[0] = 4;
        var c = p.First();
        Spec.Assert(c == 4);
    }
    public static void OfAnArray(string[] xs)
    {
        Spec.Requires(xs.Length == 1 && xs[0] != null);
        var p = new Page<string>(xs);
        var a = p.First();
        Spec.Assert(a == xs[0]);
    }
    public static void Wrong(List<int> xs)
    {
        Spec.Requires(xs.Count == 2 && xs[0] == 3);
        var p = new Page<int>(xs);
        xs[0] = 4;
        var c = p.First();
        Spec.Assert(c == 3);
    }
}");
            foreach (var m in new[] { "G.Head", "Page..ctor", "Page.First", "Page.FirstByMethod", "Page.Size", "Use.OfAList", "Use.OfAnArray" })
            {
                Assert.True(r.Errors(m).Length == 0, r.Explain(m));
            }
            Assert.Equal(new[] { "CSV1004" }, r.Errors("Use.Wrong"));
        }

        [Fact]
        public void AGenericClasssSet_IsTheSetTheCodeThatKnowsItsTypeHolds()
        {
            var r = Harness.Verify(Usings + @"using CsVerify.Bcl;
public sealed class Point { public int X; }
public sealed class Name
{
    public readonly string Text;
    public Name(string text) { Text = text; }
    public override bool Equals(object? o) => o is Name n && n.Text == Text;
    public override int GetHashCode() => 0;
}
public sealed class Seen<T>
{
    public readonly HashSet<T> Set = new();
    public Seen() { Spec.Ensures(Set.Count == 0 && Set.Members() == Map.Const<T, bool>(false)); }
    public bool Mark(T x)
    {
        Spec.Modifies(ObjSet.Of(Set));
        Spec.Ensures<bool>(r => r == !Spec.Old(Set.Contains(x)));
        Spec.Ensures(Set.Members() == Spec.Old(Set.Members()).Update(x, Ghost.Of(true)));
        Spec.Ensures(Set.Count == Spec.Old(Set.Count) + (Spec.Old(Set.Contains(x)) ? 0 : 1));
        return Set.Add(x);
    }
    public bool Has(T x)
    {
        Spec.Modifies(ObjSet.Empty);
        Spec.Ensures<bool>(r => r == Set.Contains(x));
        return Set.Contains(x);
    }
    public void Forget(T x)
    {
        Spec.Modifies(ObjSet.Of(Set));
        Spec.Ensures(!Set.Contains(x));
        Set.Remove(x);
    }
    public int Visits() { int n = 0; foreach (var x in Set) { if (n < 1000) { n++; } } return n; }
}
public static class Use
{
    public static void Ints()
    {
        var s = new Seen<int>();
        var first = s.Mark(3);
        Spec.Assert(first && s.Set.Contains(3) && !s.Set.Contains(4));
        // (the class's set, written by the code that knows its type: the class reads what was written)
        s.Set.Add(5);
        var has = s.Has(5);
        Spec.Assert(has && s.Set.Count == 2);
        s.Forget(3);
        Spec.Assert(!s.Set.Contains(3));
    }
    public static void IntsWrong()
    {
        var s = new Seen<int>();
        s.Mark(3);
        Spec.Assert(s.Set.Contains(4));
    }
    // (objects compared by reference: two of them are two members)
    public static void Objects(Point p, Point q)
    {
        Spec.Requires(p != q);
        var s = new Seen<Point>();
        s.Mark(p);
        Spec.Assert(s.Set.Contains(p) && !s.Set.Contains(q));
    }
    public static void Strings()
    {
        var s = new Seen<string>();
        s.Mark(""a"");
        Spec.Assert(s.Set.Contains(""a""));
    }
    // (a class with its own Equals: which of its objects are one member isn't known)
    public static void OwnEquals(Name n)
    {
        var s = new Seen<Name>();
        s.Mark(n);
        Spec.Assert(s.Set.Contains(n));
    }
    public static void OwnEqualsWrong(Name n, Name m)
    {
        Spec.Requires(n != m);
        var s = new Seen<Name>();
        s.Mark(n);
        Spec.Assert(!s.Set.Contains(m));
    }
    // (sets of two kinds are two objects)
    public static void TwoKinds()
    {
        var a = new Seen<int>();
        var b = new Seen<string>();
        a.Mark(1);
        b.Mark(""x"");
        Spec.Assert(a.Set.Contains(1) && !a.Set.Contains(2) && b.Set.Contains(""x""));
    }
    // (the code that knows the type reads a set of a kind kept as boxes as it reads any)
    public static void Typed(HashSet<int> set)
    {
        Spec.Requires(set.Contains(3));
        var positive = set.Where(x => x > 0).ToList();
        Spec.Assert(Spec.Forall(0, positive.Count, i => positive[i] > 0));
        Spec.Assert(set.Members()[3].Value);
    }
}");
            foreach (var m in new[] { "Seen..ctor", "Seen.Mark", "Seen.Has", "Seen.Forget", "Seen.Visits", "Use.Ints", "Use.Objects", "Use.Strings", "Use.OwnEquals", "Use.TwoKinds", "Use.Typed" })
            {
                Assert.True(r.Errors(m).Length == 0, r.Explain(m));
            }
            Assert.Equal(new[] { "CSV1004" }, r.Errors("Use.IntsWrong"));
            Assert.Equal(new[] { "CSV1004" }, r.Errors("Use.OwnEqualsWrong"));
        }

        [Fact]
        public void AGenericClasssDictionary_HasKeysAndValuesOfItsTypeParameters()
        {
            var r = Harness.Verify(Usings + @"using CsVerify.Bcl;
public sealed class Point { public int X; }
public sealed class Cache<K, V> where K : notnull
{
    public readonly Dictionary<K, V> Entries = new();
    public Cache() { Spec.Ensures(Entries.Count == 0); }
    public void Put(K k, V v)
    {
        Spec.Modifies(ObjSet.Of(Entries));
        Spec.Ensures(Entries.ContainsKey(k) && Ghost.Of(Entries[k]) == Ghost.Of(v));
        Spec.Ensures(Entries.Domain() == Spec.Old(Entries.Domain()).Update(k, Ghost.Of(true)));
        Entries[k] = v;
    }
    public V Get(K k)
    {
        Spec.Requires(Entries.ContainsKey(k));
        Spec.Modifies(ObjSet.Empty);
        Spec.Ensures<V>(r => Ghost.Of(r) == Ghost.Of(Entries[k]));
        return Entries[k];
    }
    public bool Find(K k, out V found)
    {
        Spec.Modifies(ObjSet.Empty);
        Spec.Ensures<bool>(r => r == Entries.ContainsKey(k));
        return Entries.TryGetValue(k, out found!);
    }
    public bool Drop(K k)
    {
        Spec.Modifies(ObjSet.Of(Entries));
        Spec.Ensures(!Entries.ContainsKey(k));
        return Entries.Remove(k);
    }
    public int Visits()
    {
        int n = 0;
        foreach (var pair in Entries) { if (n < 1000) { n++; } }
        foreach (var key in Entries.Keys) { if (n < 1000) { n++; } }
        return n;
    }
}
// (a dictionary of one type the class knows and one it doesn't)
public sealed class Index<T>
{
    public readonly Dictionary<string, T> ByName = new();
    public readonly Dictionary<T, int> Rank = new();
    public Index() { Spec.Ensures(ByName.Count == 0 && Rank.Count == 0 && Rank.Domain() == Map.Const<T, bool>(false)); }
    public void Name(string name, T x)
    {
        Spec.Modifies(ObjSet.Of(ByName));
        Spec.Ensures(ByName.ContainsKey(name) && Ghost.Of(ByName[name]) == Ghost.Of(x));
        ByName[name] = x;
    }
    public void SetRank(T x, int rank)
    {
        Spec.Modifies(ObjSet.Of(Rank));
        Spec.Ensures(Rank.ContainsKey(x) && Rank[x] == rank);
        Spec.Ensures(Rank.Domain() == Spec.Old(Rank.Domain()).Update(x, Ghost.Of(true)));
        Rank[x] = rank;
    }
}
public static class Use
{
    public static void Strings()
    {
        var c = new Cache<string, int>();
        c.Put(""a"", 1);
        Spec.Assert(c.Entries[""a""] == 1);
        // (the class's dictionary, written by the code that knows its types)
        c.Entries[""b""] = 2;
        var b = c.Get(""b"");
        Spec.Assert(b == 2);
        var found = c.Find(""b"", out var value);
        Spec.Assert(found);
        c.Drop(""a"");
        Spec.Assert(!c.Entries.ContainsKey(""a""));
    }
    public static void StringsWrong()
    {
        var c = new Cache<string, int>();
        c.Put(""a"", 1);
        Spec.Assert(c.Entries[""a""] == 2);
    }
    public static void Mixed(Point p, Point q)
    {
        Spec.Requires(p != q);
        var ix = new Index<Point>();
        ix.Name(""a"", p);
        Spec.Assert(ix.ByName[""a""] == p);
        ix.SetRank(p, 1);
        Spec.Assert(ix.Rank[p] == 1 && !ix.Rank.ContainsKey(q));
    }
    public static void MixedWrong(Point p, Point q)
    {
        var ix = new Index<Point>();
        ix.SetRank(p, 1);
        Spec.Assert(ix.Rank.ContainsKey(q));
    }
    public static long Ints()
    {
        var ix = new Index<long>();
        ix.Name(""a"", 4L);
        ix.SetRank(4L, 9);
        Spec.Assert(ix.ByName[""a""] == 4L && ix.Rank[4L] == 9);
        return ix.ByName[""a""];
    }
}");
            foreach (var m in new[] { "Cache..ctor", "Cache.Put", "Cache.Get", "Cache.Find", "Cache.Drop", "Cache.Visits", "Index..ctor", "Index.Name", "Index.SetRank", "Use.Strings", "Use.Mixed", "Use.Ints" })
            {
                Assert.True(r.Errors(m).Length == 0, r.Explain(m));
            }
            Assert.Equal(new[] { "CSV1004" }, r.Errors("Use.StringsWrong"));
            Assert.Equal(new[] { "CSV1004" }, r.Errors("Use.MixedWrong"));
        }

        [Fact]
        public void AGenericClasssStackAndQueue_AreTheOnesTheCodeThatKnowsItsTypeHolds()
        {
            var r = Harness.Verify(Usings + @"public sealed class Undo<T>
{
    public readonly Stack<T> Done = new();
    public readonly Queue<T> Next = new();
    public Undo() { Spec.Ensures(Done.Count == 0 && Next.Count == 0); }
    public void Do(T x)
    {
        Spec.Modifies(ObjSet.Of(Done));
        Spec.Ensures(Done.Count == Spec.Old(Done.Count) + 1 && Ghost.Of(Done.Peek()) == Ghost.Of(x));
        Done.Push(x);
    }
    public T Back()
    {
        Spec.Requires(Done.Count > 0);
        Spec.Modifies(ObjSet.Of(Done));
        Spec.Ensures(Done.Count == Spec.Old(Done.Count) - 1);
        Spec.Ensures<T>(r => Ghost.Of(r) == Spec.Old(Ghost.Of(Done.Peek())));
        return Done.Pop();
    }
    public void Later(T x)
    {
        Spec.Modifies(ObjSet.Of(Next));
        Spec.Ensures(Next.Count == Spec.Old(Next.Count) + 1);
        Next.Enqueue(x);
    }
    public T First()
    {
        Spec.Requires(Next.Count > 0);
        Spec.Modifies(ObjSet.Of(Next));
        Spec.Ensures<T>(r => Ghost.Of(r) == Spec.Old(Ghost.Of(Next.Peek())));
        return Next.Dequeue();
    }
}
public static class Use
{
    public static void Ints()
    {
        var u = new Undo<int>();
        u.Do(1);
        u.Do(2);
        Spec.Assert(u.Done.Peek() == 2);
        // (the class's stack, pushed by the code that knows its type)
        u.Done.Push(7);
        var x = u.Back();
        Spec.Assert(x == 7);
        u.Next.Enqueue(4);
        var first = u.First();
        Spec.Assert(first == 4);
    }
    public static void IntsWrong()
    {
        var u = new Undo<int>();
        u.Do(1);
        var x = u.Back();
        Spec.Assert(x == 2);
    }
}");
            foreach (var m in new[] { "Undo..ctor", "Undo.Do", "Undo.Back", "Undo.Later", "Undo.First", "Use.Ints" })
            {
                Assert.True(r.Errors(m).Length == 0, r.Explain(m));
            }
            Assert.Equal(new[] { "CSV1004" }, r.Errors("Use.IntsWrong"));
        }

        [Fact]
        public void AGenericMethod_ReadsTheSetTheDictionaryAndTheStackItIsGiven()
        {
            var r = Harness.Verify(Usings + @"using CsVerify.Bcl;
public static class G
{
    public static bool AddTo<T>(HashSet<T> set, T x)
    {
        Spec.Modifies(ObjSet.Of(set));
        Spec.Ensures(set.Members() == Spec.Old(set.Members()).Update(x, Ghost.Of(true)));
        return set.Add(x);
    }
    public static V Look<K, V>(Dictionary<K, V> d, K k) where K : notnull
    {
        Spec.Requires(d.ContainsKey(k));
        Spec.Modifies(ObjSet.Empty);
        Spec.Ensures<V>(r => Ghost.Of(r) == Ghost.Of(d[k]));
        return d[k];
    }
    public static T Top<T>(Stack<T> s)
    {
        Spec.Requires(s.Count > 0);
        Spec.Modifies(ObjSet.Empty);
        Spec.Ensures<T>(r => Ghost.Of(r) == Ghost.Of(s.Peek()));
        return s.Peek();
    }
}
public static class Use
{
    public static void All()
    {
        var set = new HashSet<int>();
        set.Add(1);
        G.AddTo(set, 2);
        Spec.Assert(set.Contains(1) && set.Contains(2) && !set.Contains(3));
        var d = new Dictionary<string, long>();
        d[""k""] = 7L;
        var v = G.Look(d, ""k"");
        Spec.Assert(v == 7L);
        var stack = new Stack<bool>();
        stack.Push(true);
        var top = G.Top(stack);
        Spec.Assert(top);
    }
    public static void Wrong()
    {
        var set = new HashSet<int>();
        G.AddTo(set, 2);
        Spec.Assert(set.Contains(3));
    }
}");
            foreach (var m in new[] { "G.AddTo", "G.Look", "G.Top", "Use.All" })
            {
                Assert.True(r.Errors(m).Length == 0, r.Explain(m));
            }
            Assert.Equal(new[] { "CSV1004" }, r.Errors("Use.Wrong"));
        }

        [Fact]
        public void AClassConstraint_SaysNothingOfNull()
        {
            // (C# infers M? for m once it is compared with null, and warns of the constraint: generic code takes nothing from it)
            var r = Harness.Verify(@"#nullable enable
using System.Collections.Generic;
public class M { public int Id; }
public static class T
{
    public static int Len<X>(X x) where X : class { return 1; }
    public static X Same<X>(X x) where X : class { return x; }
    public static int Compared(M m) { Spec.Requires(m != null && m.Id != 0); return Len(m); }
    public static M Returned(M m) { Spec.Requires(m != null && m.Id != 0); return Same(m); }
    public static int NullGiven(M? m) { return Len(m); }
    public static M MaybeNull(M? m) { return Same(m); }
    public static M SaidNot(M? m) { return Same<M>(m!); }
    public static int Used<X>(X x) where X : class { return x.GetHashCode(); }
    public static int Element<X>(List<X> xs) where X : class { Spec.Requires(xs.Count > 0); return xs[0].GetHashCode(); }
}");
            foreach (var ok in new[] { "T.Len", "T.Same", "T.Compared", "T.Returned", "T.NullGiven" })
            {
                Assert.True(r.Errors(ok).Length == 0, r.Explain(ok));
            }
            Assert.Equal(new[] { "CSV1014" }, r.Errors("T.MaybeNull"));
            Assert.Equal(new[] { "CSV1014" }, r.Errors("T.SaidNot"));
            Assert.Equal(new[] { "CSV1013" }, r.Errors("T.Used"));
            Assert.Equal(new[] { "CSV1013" }, r.Errors("T.Element"));
        }
    }
}
