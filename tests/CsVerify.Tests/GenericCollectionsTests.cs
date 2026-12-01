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
        Spec.Requires(xs.Length == 1);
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
    }
}
