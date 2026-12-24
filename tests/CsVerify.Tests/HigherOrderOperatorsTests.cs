using System.Linq;
using CsVerify.Verifier;
using Xunit;

namespace CsVerify.Tests
{
    /// <summary>
    /// A higher-order method of the program's with a contract over its delegate (Spec.Pre, Spec.Post, Spec.Reads,
    /// Spec.ChangesNothing: Dafny's f.requires, f.ensures, f.reads), its body a loop: verified against the contract, and
    /// called by it. And what makes that go through: a loop keeps what it doesn't write.
    /// </summary>
    public class HigherOrderOperatorsTests
    {
        private const string Usings = "using System; using System.Collections.Generic; using CsVerify;\n";

        [Fact]
        public void AMap_WithAContractOverItsDelegate_IsVerified_AndCalledByIt()
        {
            var r = Harness.Verify(Usings + @"public sealed class Row { public int D { get; set; } }
public static class Mine
{
    // (Dafny's Map, with a loop: what f accepts of each element is required, what it gives of each is promised)
    public static List<int> Map(List<Row> xs, Func<Row, int> f)
    {
        Spec.Requires(Spec.ChangesNothing(f));
        Spec.Requires(Spec.Reads(f, x => ObjSet.Of(x)));
        Spec.Requires(Spec.Forall(0, xs.Count, i => xs[i] != null && Spec.Pre(f, xs[i])));
        Spec.Ensures<List<int>>(r => r.Count == xs.Count && Spec.Forall(0, xs.Count, i => Spec.Post(f, xs[i], r[i])));
        var ys = new List<int>();
        for (int i = 0; i < xs.Count; i++)
        {
            Spec.Invariant(0 <= i && i <= xs.Count && ys.Count == i);
            Spec.Invariant(Spec.Forall(0, i, j => Spec.Post(f, xs[j], ys[j])));
            ys.Add(f(xs[i]));
        }
        return ys;
    }
    public static List<int> Each(List<int> xs, Func<int, int> f)
    {
        Spec.Requires(Spec.ChangesNothing(f));
        Spec.Requires(Spec.Forall(0, xs.Count, i => Spec.Pre(f, xs[i])));
        var ys = new List<int>();
        foreach (var x in xs)
        {
            ys.Add(f(x));
        }
        return ys;
    }
    public static int[] OfArray(int[] xs, Func<int, int> f)
    {
        Spec.Requires(Spec.ChangesNothing(f));
        Spec.Requires(Spec.Forall(0, xs.Length, i => Spec.Pre(f, xs[i])));
        Spec.Ensures<int[]>(r => r.Length == xs.Length && Spec.Forall(0, xs.Length, i => Spec.Post(f, xs[i], r[i])));
        var ys = new int[xs.Length];
        for (int i = 0; i < xs.Length; i++)
        {
            Spec.Invariant(0 <= i && i <= xs.Length);
            Spec.Invariant(Spec.Forall(0, i, j => Spec.Post(f, xs[j], ys[j])));
            ys[i] = f(xs[i]);
        }
        return ys;
    }
}
public static class Use
{
    public static List<int> Stated(List<Row> rows)
    {
        Spec.Requires(Spec.Forall(0, rows.Count, i => rows[i] != null && rows[i].D > 0));
        return Mine.Map(rows, r => { Spec.Reads(ObjSet.Of(r)); Spec.Requires(r.D > 0); return 10 / r.D; });
    }
    public static List<int> NotKnown(List<Row> rows) => Mine.Map(rows, r => { Spec.Reads(ObjSet.Of(r)); Spec.Requires(r.D > 0); return 10 / r.D; });
    public static int[] Ints(int[] xs)
    {
        Spec.Requires(Spec.Forall(0, xs.Length, i => xs[i] > 0));
        return Mine.OfArray(xs, x => { Spec.Requires(x > 0); return 10 / x; });
    }
    public static int[] IntsNotKnown(int[] xs) => Mine.OfArray(xs, x => { Spec.Requires(x > 0); return 10 / x; });
}");
            foreach (var m in new[] { "Mine.Map", "Mine.Each", "Mine.OfArray", "Use.Stated", "Use.Ints" })
            {
                Assert.True(r.Errors(m).Length == 0, r.Explain(m));
            }
            // (what the lambda accepts isn't known of the elements: the method's precondition, at the call)
            Assert.Equal(new[] { "CSV1001" }, r.Errors("Use.NotKnown"));
            Assert.Equal(new[] { "CSV1001" }, r.Errors("Use.IntsNotKnown"));
        }

        [Fact]
        public void ALoop_KeepsWhatItDoesNotWrite_AndNothingElse()
        {
            var r = Harness.Verify(Usings + @"public sealed class Cell { public int V; }
public static class L
{
    // a loop keeps what it doesn't write
    public static void Other(List<int> xs, List<int> ys)
    {
        Spec.Requires(xs != ys && xs.Count == 1 && xs[0] == 5);
        for (int i = 0; i < 3; i++) { Spec.Invariant(0 <= i); ys.Add(1); }
        Spec.Assert(xs.Count == 1 && xs[0] == 5);
    }
    // ... and not what it may write
    public static void Same(List<int> xs, List<int> ys)
    {
        Spec.Requires(xs.Count == 1 && xs[0] == 5);
        for (int i = 0; i < 3; i++) { Spec.Invariant(0 <= i); ys.Add(1); }
        Spec.Assert(xs.Count == 1);
    }
    public static void Field(Cell c, Cell d)
    {
        Spec.Requires(c != d && c.V == 5);
        for (int i = 0; i < 3; i++) { Spec.Invariant(0 <= i); d.V = i; }
        Spec.Assert(c.V == 5);
    }
    public static void FieldSame(Cell c, Cell d)
    {
        Spec.Requires(c.V == 5);
        for (int i = 0; i < 3; i++) { Spec.Invariant(0 <= i); d.V = i; }
        Spec.Assert(c.V == 5);
    }
    public static void Changing(Cell[] cs, Cell c)
    {
        Spec.Requires(c.V == 5 && cs.Length == 3 && Spec.Forall(0, 3, i => cs[i] != null));
        for (int i = 0; i < 3; i++) { Spec.Invariant(0 <= i); cs[i].V = 1; }
        Spec.Assert(c.V == 5);
    }
    public static void Pure(int[] a, Action g)
    {
        Spec.Requires(a.Length == 1 && a[0] == 5 && Spec.Total(g) && Spec.ChangesNothing(g));
        for (int i = 0; i < 3; i++) { Spec.Invariant(0 <= i); g(); }
        Spec.Assert(a[0] == 5);
    }
    public static void Impure(int[] a, Action g)
    {
        Spec.Requires(a.Length == 1 && a[0] == 5 && Spec.Total(g));
        for (int i = 0; i < 3; i++) { Spec.Invariant(0 <= i); g(); }
        Spec.Assert(a[0] == 5);
    }
    public static void Framed(Cell c, Cell d, Action g)
    {
        Spec.Requires(c != d && c.V == 5 && Spec.Total(g) && Spec.Changes(g, ObjSet.Of(d)));
        for (int i = 0; i < 3; i++) { Spec.Invariant(0 <= i); g(); }
        Spec.Assert(c.V == 5);
    }
    public static void FramedSame(Cell c, Cell d, Action g)
    {
        Spec.Requires(c.V == 5 && Spec.Total(g) && Spec.Changes(g, ObjSet.Of(d)));
        for (int i = 0; i < 3; i++) { Spec.Invariant(0 <= i); g(); }
        Spec.Assert(c.V == 5);
    }
    public static void Touch(Cell x) { Spec.Requires(x != null); Spec.Modifies(ObjSet.Of(x)); x.V = 0; }
    public static void Called(Cell c, Cell d)
    {
        Spec.Requires(c != d && c.V == 5);
        for (int i = 0; i < 3; i++) { Spec.Invariant(0 <= i); Touch(d); }
        Spec.Assert(c.V == 5);
    }
    public static void CalledSame(Cell c, Cell d)
    {
        Spec.Requires(c.V == 5 && d != null);
        for (int i = 0; i < 3; i++) { Spec.Invariant(0 <= i); Touch(d); }
        Spec.Assert(c.V == 5);
    }
}
");
            // (another list, another object, a delegate that changes nothing or something else, a callee's frame)
            foreach (var m in new[] { "L.Other", "L.Field", "L.Pure", "L.Framed", "L.Called" })
            {
                Assert.True(r.Errors(m).Length == 0, r.Explain(m));
            }
            // (what it may write: the same list or object, any object of an array's, whatever a delegate may change)
            foreach (var m in new[] { "L.Same", "L.FieldSame", "L.Changing", "L.Impure", "L.FramedSame", "L.CalledSame" })
            {
                Assert.True(r.Errors(m).SequenceEqual(new[] { "CSV1004" }), r.Explain(m));
            }
        }

        [Fact]
        public void AGenericHigherOrderMethod_IsVerifiedOnce_AndCalledWithEachType()
        {
            // (a Func<T, R> is every instantiation's delegate seen through the type parameters: what it accepts and gives
            // are its own, of the values unboxed)
            var r = Harness.Verify(Usings + @"public sealed class Row { public int D { get; set; } }
public static class G
{
    // generic higher-order methods with contracts over their delegates, verified once for every T and R
    public static R Apply<T, R>(Func<T, R> f, T x)
    {
        Spec.Requires(Spec.Pre(f, x));
        Spec.Ensures<R>(r => Spec.Post(f, x, r));
        return f(x);
    }
    public static T Twice<T>(Func<T, T> f, T x)
    {
        Spec.Requires(Spec.Total(f));
        return f(f(x));
    }
    public static R Then<A, B, R>(Func<A, B> f, Func<B, R> g, A x)
    {
        Spec.Requires(Spec.Pre(f, x) && Spec.Total(g));
        return g(f(x));
    }
    public static R ViaApply<T, R>(Func<T, R> f, T x)
    {
        Spec.Requires(Spec.Pre(f, x));
        return Apply(f, x);
    }
}
public static class Use
{
    public static int Ints(int x)
    {
        Spec.Requires(x > 0);
        Spec.Ensures<int>(r => r == 10 / x);
        return G.Apply(v => { Spec.Requires(v > 0); return 10 / v; }, x);
    }
    public static int IntsBad(int x) => G.Apply(v => { Spec.Requires(v > 0); return 10 / v; }, x);
    public static int Value() { var y = G.Apply(v => v + 1, 4); Spec.Assert(y == 5); return y; }
    public static int Objects(Row row)
    {
        Spec.Requires(row != null);
        return G.Apply(r => r == null ? 0 : 1, row);
    }
    public static int TwiceOk(int x) { Spec.Requires(0 <= x && x < 100); return G.Twice(v => v < 1000 ? v + 1 : v, x); }
    public static int TwiceBad(int x) => G.Twice(v => { Spec.Requires(v > 0); return v; }, x);
    public static int Through(int x) { Spec.Requires(x > 0); return G.ViaApply(v => { Spec.Requires(v > 0); return 10 / v; }, x); }
}
");
            foreach (var m in new[] { "G.Apply", "G.Twice", "G.Then", "G.ViaApply", "Use.Ints", "Use.Value", "Use.Objects", "Use.TwiceOk", "Use.Through" })
            {
                Assert.True(r.Errors(m).Length == 0, r.Explain(m));
            }
            Assert.Equal(new[] { "CSV1001" }, r.Errors("Use.IntsBad"));
            Assert.Equal(new[] { "CSV1001" }, r.Errors("Use.TwiceBad"));
        }

        [Fact]
        public void AGenericMap_OverAList_IsVerifiedOnce_AndGivesItsCallersTheValues()
        {
            // (generic code reads a List<T>'s items as boxes; a caller that knows the type hands its view over, and takes
            // the result's back)
            var r = Harness.Verify(Usings + @"public sealed class Row { public int D { get; set; } }
public static class G
{
    public static int Size<T>(List<T> xs) => xs.Count;
    // (Dafny's Map, generic: verified once, for every T and R)
    public static List<R> Map<T, R>(List<T> xs, Func<T, R> f)
    {
        Spec.Requires(Spec.ChangesNothing(f));
        Spec.Requires(Spec.Forall(0, xs.Count, i => Spec.Pre(f, xs[i])));
        Spec.Modifies(ObjSet.Empty);
        Spec.Ensures<List<R>>(r => r.Count == xs.Count && Spec.Forall(0, xs.Count, i => Spec.Post(f, xs[i], r[i])));
        var ys = new List<R>();
        for (int i = 0; i < xs.Count; i++)
        {
            Spec.Invariant(0 <= i && i <= xs.Count && ys.Count == i);
            Spec.Invariant(Spec.Forall(0, i, j => Spec.Post(f, xs[j], ys[j])));
            ys.Add(f(xs[i]));
        }
        return ys;
    }
}
public static class Use
{
    public static List<int> Ints(List<int> xs)
    {
        Spec.Requires(Spec.Forall(0, xs.Count, i => xs[i] > 0));
        var r = G.Map(xs, x => { Spec.Requires(x > 0); return 10 / x; });
        Spec.Assert(r.Count == xs.Count);
        return r;
    }
    public static List<int> NotKnown(List<int> xs) => G.Map(xs, x => { Spec.Requires(x > 0); return 10 / x; });
    public static void Values(List<int> xs)
    {
        Spec.Requires(xs.Count == 2 && xs[0] == 3 && xs[1] == 7);
        var r = G.Map(xs, x => x < 100 ? x + 1 : 0);
        Spec.Assert(r.Count == 2 && r[0] == 4 && r[1] == 8);
        // (its own list is as it was: the method's frame is empty)
        Spec.Assert(xs[0] == 3 && xs.Count == 2);
    }
    public static void Wrong(List<int> xs)
    {
        Spec.Requires(xs.Count == 2 && xs[0] == 3 && xs[1] == 7);
        var r = G.Map(xs, x => x < 100 ? x + 1 : 0);
        Spec.Assert(r[0] == 5);
    }
    public static int Objects(List<Row> rows) { Spec.Requires(rows.Count == 3); return G.Map(rows, r => r == null ? 0 : 1).Count; }
}");
            foreach (var m in new[] { "G.Size", "G.Map", "Use.Ints", "Use.Values", "Use.Objects" })
            {
                Assert.True(r.Errors(m).Length == 0, r.Explain(m));
            }
            Assert.Equal(new[] { "CSV1001" }, r.Errors("Use.NotKnown"));
            Assert.Equal(new[] { "CSV1004" }, r.Errors("Use.Wrong"));
        }

        [Fact]
        public void ObjectsMadeForAListOrAnArray_AreNotKnownToBeAnything()
        {
            // (what an allocated object's rows hold is allocated: said of allocated objects only. A list or an array of
            // objects made after it must not make a claim of every element provable)
            var r = Harness.Verify(Usings + @"using System.Linq;
public sealed class Cell { public int V; }
public static class F
{
    public static void Made(List<int> xs) { var cs = xs.Select(x => new Cell()).ToList(); Spec.Assert(Spec.Forall(0, cs.Count, i => cs[i] != null && cs[i].V == 7)); }
    public static void MadeArray(int n) { Spec.Requires(0 <= n && n < 10); var cs = new Cell[n]; for (int i = 0; i < n; i++) { Spec.Invariant(0 <= i && i <= n); cs[i] = new Cell(); } Spec.Assert(Spec.Forall(0, n, i => cs[i] != null && cs[i].V == 7)); }
    public static void MadeList(int n) { Spec.Requires(0 <= n && n < 10); var cs = new List<Cell>(); for (int i = 0; i < n; i++) { Spec.Invariant(0 <= i && i <= n && cs.Count == i); cs.Add(new Cell()); } Spec.Assert(Spec.Forall(0, cs.Count, i => cs[i] != null && cs[i].V == 7)); }
}");
            foreach (var m in new[] { "F.Made", "F.MadeArray", "F.MadeList" })
            {
                Assert.Contains("CSV1004", r.Errors(m));
            }
        }

        [Fact]
        public void GenericCode_ReadsArraysAndInterfacesOfItsTypeParameter()
        {
            // (an array's cells and a collection behind an interface, of a method's type parameter, are read as boxes,
            // the view a caller that knows the type hands over at the call and takes back)
            var r = Harness.Verify(Usings + @"public static class G
{
    public static T HeadA<T>(T[] xs) { Spec.Requires(xs.Length > 0); return xs[0]; }
    public static R[] MapA<T, R>(T[] xs, Func<T, R> f) where T : notnull
    {
        Spec.Requires(Spec.Forall(0, xs.Length, i => xs[i] != null));
        Spec.Requires(Spec.ChangesNothing(f));
        Spec.Requires(Spec.Forall(0, xs.Length, i => Spec.Pre(f, xs[i])));
        Spec.Ensures<R[]>(r => r.Length == xs.Length);
        var ys = new R[xs.Length];
        for (int i = 0; i < xs.Length; i++)
        {
            Spec.Invariant(0 <= i && i <= xs.Length);
            ys[i] = f(xs[i]);
        }
        return ys;
    }
    public static List<R> MapR<T, R>(IReadOnlyList<T> xs, Func<T, R> f)
    {
        Spec.Requires(Spec.ChangesNothing(f) && Spec.Total(f));
        var ys = new List<R>();
        foreach (var x in xs) { ys.Add(f(x)); }
        return ys;
    }
    public static int SizeE<T>(IEnumerable<T> xs) { int n = 0; foreach (var x in xs) { if (n < 1000) { n++; } } return n; }
    public static R ApplyHead<T, R>(IReadOnlyList<T> xs, Func<T, R> f)
    {
        Spec.Requires(Spec.ChangesNothing(f) && xs.Count > 0 && Spec.Pre(f, xs[0]));
        Spec.Modifies(ObjSet.Empty);
        Spec.Ensures<R>(r => Spec.Post(f, xs[0], r));
        return f(xs[0]);
    }
    public static void SetHead<T>(IList<T> xs, T v) { Spec.Requires(xs.Count > 0); xs[0] = v; }
    // (a collection inside another value is handed over by no call: no signature has one)
    public static int Nested<T>((T[] a, int n) p) => p.n;
    public static int Deep<T>(T[][] xss) => xss.Length;
}
public static class Use
{
    public static int[] Ints(int[] xs)
    {
        Spec.Requires(Spec.Forall(0, xs.Length, i => xs[i] > 0));
        var r = G.MapA(xs, x => { Spec.Requires(x > 0); return 10 / x; });
        Spec.Assert(r.Length == xs.Length);
        return r;
    }
    public static int[] IntsNotKnown(int[] xs) => G.MapA(xs, x => { Spec.Requires(x > 0); return 10 / x; });
    public static int First(int[] xs) { Spec.Requires(xs.Length == 2 && xs[0] == 9); return G.HeadA(xs); }
    public static List<int> FromList(List<int> xs) => G.MapR(xs, x => x < 100 ? x + 1 : 0);
    public static List<int> FromArray(int[] xs) => G.MapR(xs, x => x < 100 ? x + 1 : 0);
    public static List<int> FromInterface(IReadOnlyList<int> xs) => G.MapR(xs, x => x < 100 ? x + 1 : 0);
    public static int Size(IEnumerable<string> xs) => G.SizeE(xs);
    // (the generic code's view of a list follows what the caller does to it between calls)
    public static void Follows(List<int> xs)
    {
        Spec.Requires(xs.Count == 1 && xs[0] == 3);
        var a = G.ApplyHead(xs, x => x < 100 ? x + 1 : 0);
        Spec.Assert(a == 4);
        xs[0] = 7;
        var b = G.ApplyHead(xs, x => x < 100 ? x + 1 : 0);
        Spec.Assert(b == 8);
    }
    public static void FollowsArray(int[] xs)
    {
        Spec.Requires(xs.Length == 1 && xs[0] == 3);
        var a = G.ApplyHead(xs, x => x < 100 ? x + 1 : 0);
        xs[0] = 7;
        var b = G.ApplyHead(xs, x => x < 100 ? x + 1 : 0);
        Spec.Assert(a == 4 && b == 8);
    }
    public static void Stale(List<int> xs)
    {
        Spec.Requires(xs.Count == 1 && xs[0] == 3);
        var a = G.ApplyHead(xs, x => x < 100 ? x + 1 : 0);
        xs[0] = 7;
        var b = G.ApplyHead(xs, x => x < 100 ? x + 1 : 0);
        Spec.Assert(b == 4);
    }
    // (and the caller's view follows what generic code did: what it wrote isn't as it was)
    public static void Written(List<int> xs)
    {
        Spec.Requires(xs.Count == 1 && xs[0] == 3);
        G.SetHead(xs, 9);
        Spec.Assert(xs.Count == 0 || xs[0] == 3);
    }
}");
            foreach (var m in new[] { "G.HeadA", "G.MapA", "G.MapR", "G.SizeE", "G.ApplyHead", "G.SetHead", "Use.Ints", "Use.First", "Use.FromList", "Use.FromArray",
                                      "Use.FromInterface", "Use.Size", "Use.Follows", "Use.FollowsArray" })
            {
                Assert.True(r.Errors(m).Length == 0, r.Explain(m));
            }
            Assert.Equal(new[] { "CSV1001" }, r.Errors("Use.IntsNotKnown"));
            Assert.Equal(new[] { "CSV1004" }, r.Errors("Use.Stale"));
            Assert.Contains("CSV1004", r.Errors("Use.Written"));
            Assert.Equal(new[] { "CSV1902" }, r.Errors("G.Nested"));
            Assert.Equal(new[] { "CSV1902" }, r.Errors("G.Deep"));
        }

        [Fact]
        public void AGenericClasssProperty_IsReadAsItsTypeWhereTheTypeIsKnown()
        {
            // (a class's field of its type parameter holds a box; a computed property of that type, read where the
            // type argument is known, is the value in the box, as a method's result is)
            var r = Harness.Verify(Usings + @"public sealed class Cell<T>
{
    private T v;
    public Cell(T x) { v = x; }
    public T Get() { Spec.Ensures<T>(r => Spec.Equal(Ghost.Of(r), Ghost.Of(v))); return v; }
    public void Set(T x) { v = x; }
    public T Value => v;
}
public static class G
{
    public static int Direct(Cell<int> c) => c.Value;
    public static bool Flag(Cell<bool> c) => c.Value;
    public static void Known(Cell<int> c)
    {
        Spec.Requires(c.Value == 7);
        var x = c.Get();
        Spec.Assert(x == 7);
    }
    public static void Wrong(Cell<int> c)
    {
        Spec.Requires(c.Value == 7);
        var x = c.Get();
        Spec.Assert(x == 8);
    }
}");
            foreach (var m in new[] { "G.Direct", "G.Flag", "G.Known" })
            {
                Assert.True(r.Errors(m).Length == 0, r.Explain(m));
            }
            Assert.Equal(new[] { "CSV1004" }, r.Errors("G.Wrong"));
        }
    }
}
