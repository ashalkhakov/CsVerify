using System.Linq;
using CsVerify.Verifier;
using Xunit;
using static CsVerify.Tests.Harness;

namespace CsVerify.Tests
{
    /// <summary>Decimals, floats, structs and tuples as type arguments: of the program's generic code, and of a library's by its stubs.</summary>
    public class BoxedValueTests
    {
        private const string Library = @"
namespace Lib
{
    using System.Collections.Generic;
    public sealed class Box<T> { public Box(T value) { Value = value; } public T Value { get; private set; } public void Put(T value) { Value = value; } }
    public sealed class Log<T> { private readonly List<T> _all = new(); public void Add(T value) { _all.Add(value); } public int Count => _all.Count; public T Last() => _all[^1]; }
    public struct Point { public Point(int x) { X = x; } public int X { get; set; } public int Y { get; set; } }
    public static class Util
    {
        public static T Same<T>(T value) => value;
        public static bool IsInt<T>() => typeof(T) == typeof(int);
        public static bool Alike<T>(T a, T b) => EqualityComparer<T>.Default.Equals(a, b);
    }
}";

        private const string Stubs = @"
public static class Models
{
    [Model] public static T Held<T>(this Lib.Box<T> box) => throw null!;
    [Model] public static Seq<T> All<T>(this Lib.Log<T> log) => throw null!;
    [Model] public static int Size<T>(this Lib.Log<T> log) => throw null!;
    [Model] public static int Xs(this Lib.Point p) => throw null!;
    [Model] public static int Ys(this Lib.Point p) => throw null!;
}
[ContractsFor(typeof(Lib.Box<>))]
public static class BoxContracts<T>
{
    public static Lib.Box<T> @new(T value) { Spec.Ensures<Lib.Box<T>>(r => Ghost.Of(r.Held()) == Ghost.Of(value)); throw null!; }
    [Pure] public static T get_Value(Lib.Box<T> @this) { Spec.Ensures<T>(r => Ghost.Of(r) == Ghost.Of(@this.Held())); throw null!; }
    public static void Put(Lib.Box<T> @this, T value) { Spec.Modifies(ObjSet.Of(@this)); Spec.Ensures(Ghost.Of(@this.Held()) == Ghost.Of(value)); throw null!; }
}
[ContractsFor(typeof(Lib.Log<>))]
public static class LogContracts<T>
{
    public static Lib.Log<T> @new() { Spec.Ensures<Lib.Log<T>>(r => r.Size() == 0); throw null!; }
    [Pure] public static int get_Count(Lib.Log<T> @this) { Spec.Ensures<int>(r => r == @this.Size()); throw null!; }
    public static void Add(Lib.Log<T> @this, T value)
    {
        Spec.Modifies(ObjSet.Of(@this));
        Spec.Ensures(@this.Size() == Spec.Old(@this.Size()) + 1);
        Spec.Ensures(@this.All() == Spec.Old(@this.All()).Update(Spec.Old(@this.Size()), Ghost.Of(value)));
        throw null!;
    }
    public static T Last(Lib.Log<T> @this)
    {
        Spec.Requires(@this.Size() > 0);
        Spec.Ensures<T>(r => Ghost.Of(r) == @this.All()[@this.Size() - 1]);
        throw null!;
    }
}
[ContractsFor(typeof(Lib.Point))]
public static class PointContracts
{
    public static Lib.Point @new(int x) { Spec.Ensures<Lib.Point>(r => r.Xs() == x); throw null!; }
    [Pure] public static int get_X(Lib.Point @this) { Spec.Ensures<int>(r => r == @this.Xs()); throw null!; }
    [Pure] public static int get_Y(Lib.Point @this) { Spec.Ensures<int>(r => r == @this.Ys()); throw null!; }
    public static void set_X(ref Lib.Point @this, int value) { Spec.Ensures(@this.Xs() == value && @this.Ys() == Spec.Old(@this.Ys())); throw null!; }
    public static void set_Y(ref Lib.Point @this, int value) { Spec.Ensures(@this.Ys() == value && @this.Xs() == Spec.Old(@this.Xs())); throw null!; }
}
[ContractsFor(typeof(Lib.Util))]
public static class UtilContracts
{
    [Pure] public static T Same<T>(T value) { Spec.Ensures<T>(r => Ghost.Of(r) == Ghost.Of(value)); throw null!; }
    [Pure] public static bool IsInt<T>() => throw null!;
    public static bool Alike<T>(T a, T b) => throw null!;
}
";

        private const string Own = @"
public sealed class Cell<T>
{
    public T Value;
    public Cell(T value) { Spec.Ensures(Ghost.Of(Value) == Ghost.Of(value)); Value = value; }
    public void Put(T value) { Spec.Modifies(ObjSet.Of(this)); Spec.Ensures(Ghost.Of(Value) == Ghost.Of(value)); Value = value; }
}
public struct Pair { public int A; public decimal B; public Pair(int a, decimal b) { Spec.Ensures(A == a && B == b); A = a; B = b; } }
public sealed class Item { public int N; }
public struct Holds { public Item I; public Holds(Item i) { Spec.Ensures(I == i); I = i; } }
public static class G
{
    public static T Id<T>(T value) { Spec.Ensures<T>(r => Ghost.Of(r) == Ghost.Of(value)); return value; }
    [Pure] public static bool Eq<T>(T a, T b) where T : IEquatable<T> => a.Equals(b);
    [Pure] public static bool IsNull<T>(T a) => a == null;
}
";

        private static VerificationResult Check(string source) => VerifyWithLibrary(Library, Usings + Stubs + Own + source);

        private static void Expect(VerificationResult r, string[] good, string[] wrong)
        {
            var bad = good.Where(g => !r[g].Verified).Concat(wrong.Where(w => !r.Errors(w).SequenceEqual(new[] { "CSV1004" })));
            Assert.True(!bad.Any(), string.Join("\n", bad.Select(b => b + ": " + r.Explain(b))));
        }

        [Fact]
        public void Decimals()
        {
            var r = Check(@"
public static class C
{
    static void Library() { var b = new Lib.Box<decimal>(1.5m); Spec.Assert(b.Value == 1.5m); b.Put(2m); Spec.Assert(b.Value == 2m); }
    static void LibraryWrong() { var b = new Lib.Box<decimal>(1.5m); Spec.Assert(b.Value == 1m); }
    static void LibraryFalse(Lib.Box<decimal> b) { var v = b.Value; b.Put(v); Spec.Assert(false); }
    static void Program() { var c = new Cell<decimal>(1.5m); Spec.Assert(c.Value == 1.5m); c.Put(3m); Spec.Assert(c.Value == 3m); }
    static void ProgramWrong(Cell<decimal> c) { c.Put(3m); Spec.Assert(c.Value == 4m); }
    static void Method(decimal d) { var e = G.Id(d); Spec.Assert(e == d); }
    static void MethodFalse(decimal d) { var e = G.Id(d); Spec.Assert(false); }
    static void Equal() { Spec.Assert(G.Eq(1.0m, 1.00m) && !G.Eq(1m, 2m)); }
    static void NotNull(decimal d) { Spec.Assert(!G.IsNull(d)); }
    static void NotNullWrong(decimal d) { Spec.Assert(G.IsNull(d)); }
}");
            Expect(r, new[] { "C.Library", "C.Program", "C.Method", "C.Equal", "C.NotNull" },
                new[] { "C.LibraryWrong", "C.LibraryFalse", "C.ProgramWrong", "C.MethodFalse", "C.NotNullWrong" });
        }

        [Fact]
        public void Floats()
        {
            var r = Check(@"
public static class C
{
    static void Library() { var b = new Lib.Box<double>(1.5); Spec.Assert(b.Value == 1.5); b.Put(2); Spec.Assert(b.Value == 2); }
    static void LibraryWrong() { var b = new Lib.Box<double>(1.5); Spec.Assert(b.Value == 1); }
    static void LibraryFalse(Lib.Box<double> b) { var v = b.Value; b.Put(v); Spec.Assert(false); }
    static void Single(float f) { Spec.Requires(f == 1f); var c = new Cell<float>(f); Spec.Assert(c.Value == 1f); }
    static void SingleFalse(float f) { var c = new Cell<float>(f); Spec.Assert(false); }
    // (NaN: == is false of it, Equals isn't)
    static void Nan() { var c = new Cell<double>(double.NaN); Spec.Assert(c.Value != c.Value); }
    static void NanWrong() { var c = new Cell<double>(double.NaN); Spec.Assert(c.Value == c.Value); }
    static void NanFalse() { var c = new Cell<double>(double.NaN); var v = c.Value; Spec.Assert(false); }
    static void NanEquals() { Spec.Assert(G.Eq(double.NaN, double.NaN)); }
    static void NanEqualsFalse() { var e = G.Eq(double.NaN, double.NaN); Spec.Assert(false); }
    // (0.0 and -0.0: equal, and not the same)
    static void Zeros(double z) { Spec.Requires(z == 0); Spec.Assert(G.Eq(z, 0.0)); }
    static void ZerosFalse() { var e = G.Eq(-0.0, 0.0); Spec.Assert(false); }
    static void ZerosWrong() { Spec.Assert(!G.Eq(-0.0, 0.0)); }
    static void Inverses(double z) { Spec.Requires(z == 0); var c = new Cell<double>(z); Spec.Assert(1 / c.Value > 0); }
    static void EqualsWrong(double x, double y) { Spec.Assert(G.Eq(x, y)); }
    static void Unequal() { Spec.Assert(!G.Eq(1.0, 2.0)); }
    static void NotNull(double d) { Spec.Assert(!G.IsNull(d)); }
    static void NotNullWrong(double d) { Spec.Assert(G.IsNull(d)); }
}");
            Expect(r, new[] { "C.Library", "C.Single", "C.Nan", "C.NanEquals", "C.Zeros", "C.Unequal", "C.NotNull" },
                new[] { "C.LibraryWrong", "C.LibraryFalse", "C.SingleFalse", "C.NanWrong", "C.NanFalse", "C.NanEqualsFalse", "C.ZerosFalse", "C.ZerosWrong", "C.Inverses", "C.EqualsWrong", "C.NotNullWrong" });
        }

        /// <summary>An array of floats that a generic class keeps, and that the code that knows T writes: one array.</summary>
        [Fact]
        public void FloatArraysShared()
        {
            var r = Check(@"
public sealed class Bag<T>
{
    public readonly T[] Items;
    public Bag(T[] items) { Spec.Ensures(Items == items); Items = items; }
    public T First() { Spec.Requires(Items.Length > 0); Spec.Ensures<T>(r => Ghost.Of(r) == Ghost.Of(Items[0])); return Items[0]; }
}
public static class C
{
    static T Head<T>(T[] xs) { Spec.Requires(xs.Length > 0); Spec.Ensures<T>(r => Ghost.Of(r) == Ghost.Of(xs[0])); return xs[0]; }
    static void Written(double[] xs) { Spec.Requires(xs.Length > 0); var b = new Bag<double>(xs); xs[0] = 1; var f = b.First(); Spec.Assert(f == 1); }
    static void Stale(double[] xs) { Spec.Requires(xs.Length > 0 && xs[0] == 2); var b = new Bag<double>(xs); xs[0] = 1; var f = b.First(); Spec.Assert(f == 2); }
    static void HeadOf(double[] xs) { Spec.Requires(xs.Length > 0 && xs[0] == 2); var h = Head(xs); Spec.Assert(h == 2); }
    static void HeadWrong(double[] xs) { Spec.Requires(xs.Length > 0 && xs[0] == 2); var h = Head(xs); Spec.Assert(h == 3); }
    static void HeadFalse(double[] xs) { Spec.Requires(xs.Length > 0); var h = Head(xs); Spec.Assert(false); }
}");
            Expect(r, new[] { "C.Written", "C.HeadOf" }, new[] { "C.Stale", "C.HeadWrong", "C.HeadFalse" });
        }

        [Fact]
        public void Structs()
        {
            var r = Check(@"
public static class Ear { public static int Heard; }
public struct Loud : IEquatable<Loud>
{
    public int N;
    public bool Equals(Loud o) { Ear.Heard++; return true; }
}
public static class C
{
    static void Library() { var b = new Lib.Box<Pair>(new Pair(1, 2m)); Spec.Assert(b.Value.A == 1 && b.Value.B == 2m); }
    static void LibraryWrong() { var b = new Lib.Box<Pair>(new Pair(1, 2m)); Spec.Assert(b.Value.A == 2); }
    static void LibraryFalse(Lib.Box<Pair> b) { var v = b.Value; b.Put(v); Spec.Assert(false); }
    // (a copy: writing what it gave changes nothing there)
    static void Copied(Lib.Box<Pair> b) { Spec.Requires(b.Value.A == 1); var v = b.Value; v.A = 5; Spec.Assert(b.Value.A == 1 && v.A == 5); }
    static void InRange(Lib.Box<Pair> b) { var v = b.Value; Spec.Assert(v.A <= int.MaxValue); }
    static void Program(Pair p) { var c = new Cell<Pair>(p); Spec.Assert(c.Value.A == p.A); p.A = 3; c.Put(p); Spec.Assert(c.Value.A == 3); }
    static void ProgramFalse(Pair p) { var c = new Cell<Pair>(p); c.Put(p); var i = new Item(); Spec.Assert(false); }
    // (one that holds an object made here, and an object made after it)
    static void Holding()
    {
        var i = new Item { N = 1 }; var c = new Cell<Holds>(new Holds(i)); var j = new Item { N = 2 };
        Spec.Assert(c.Value.I == i && c.Value.I != j && c.Value.I.N == 1);
    }
    static void HoldingFalse() { var i = new Item(); var c = new Cell<Holds>(new Holds(i)); var j = new Item(); c.Put(new Holds(j)); var b = new Lib.Box<Holds>(new Holds(j)); var k = new Item(); Spec.Assert(false); }
    static void NullWrong(Pair p) { Spec.Assert(G.IsNull(p)); }
    static void DefaultWrong() { Spec.Assert(G.IsNull(default(Pair))); }
    // (a library's struct)
    static void Points() { var b = new Lib.Box<Lib.Point>(new Lib.Point(4)); Spec.Assert(b.Value.X == 4); }
    static void PointsWrong(Lib.Box<Lib.Point> b) { b.Put(new Lib.Point(4)); Spec.Assert(b.Value.X == 5); }
    static void PointsFalse(Lib.Box<Lib.Point> b) { b.Put(new Lib.Point(4)); var v = b.Value; Spec.Assert(false); }
    static void PointDefault() { Spec.Assert(!G.IsNull(default(Lib.Point))); }
    static void PointDefaultWrong() { Spec.Assert(G.IsNull(default(Lib.Point))); }
    static void Tuples() { var c = new Cell<(int, string)>((1, ""a"")); Spec.Assert(c.Value.Item1 == 1); }
    static void TuplesWrong() { var c = new Cell<(int, string)>((1, ""a"")); Spec.Assert(c.Value.Item1 == 2); }
    // (its Equals runs the program's code: what that writes isn't as it was)
    static void Runs(Loud a) { Spec.Requires(Ear.Heard == 0); var s = Lib.Util.Alike(a, a); Spec.Assert(Ear.Heard == 0); }
    static void RunsNot(Pair a) { Spec.Requires(Ear.Heard == 0); var s = Lib.Util.Alike(a, a); Spec.Assert(Ear.Heard == 0); }
}");
            Expect(r, new[] { "C.Library", "C.Copied", "C.InRange", "C.Program", "C.Holding", "C.Points", "C.PointDefault", "C.Tuples", "C.RunsNot" },
                new[] { "C.LibraryWrong", "C.LibraryFalse", "C.ProgramFalse", "C.HoldingFalse", "C.NullWrong", "C.DefaultWrong", "C.PointsWrong", "C.PointsFalse", "C.PointDefaultWrong", "C.TuplesWrong" });
            Assert.False(r["C.Runs"].Verified);
        }

        /// <summary>A [Pure] generic function of a type parameter's type: one unknown value in the code, and not said to its callers.</summary>
        [Fact]
        public void OpenTypeArguments()
        {
            var r = Check(@"
public static class C
{
    static void Same<T>() { var a = Lib.Util.IsInt<T>(); var b = Lib.Util.IsInt<T>(); Spec.Assert(a == b && a == Lib.Util.IsInt<T>()); }
    static void Two<T, U>() { Spec.Assert(Lib.Util.IsInt<T>() == Lib.Util.IsInt<U>()); }
    static void Closed<T>() { Spec.Assert(Lib.Util.IsInt<T>() == Lib.Util.IsInt<int>()); }
    static void Of<T>() { Spec.Assert(Lib.Util.IsInt<T>() == Lib.Util.IsInt<T[]>()); }
    static void Value<T>(T t) { var s = Lib.Util.Same(t); Spec.Assert(Ghost.Of(s) == Ghost.Of(t)); }
    static void ValueFalse<T>(T t) { var s = Lib.Util.Same(t); Spec.Assert(false); }
    // (to its callers: two instantiations' would be one)
    static bool Tells<T>() { Spec.Ensures<bool>(r => r == Lib.Util.IsInt<T>()); return Lib.Util.IsInt<T>(); }
    [Pure] static bool Is<T>() => Lib.Util.IsInt<T>();
    static void Conflated() { var a = Tells<int>(); var b = Tells<string>(); Spec.Assert(a == b); }
    static void ConflatedPure() { Spec.Assert(Is<int>() == Is<string>()); }
    static bool Made<T>() { var a = Lib.Util.IsInt<T>(); return a; }
    [Pure] static bool Named<T>() => typeof(T) == typeof(int);
    [Pure] static bool IsAn<T>(T x) => x is int;
    [Pure] static bool Lists<T>(object x) => x is System.Collections.Generic.List<T>;
    static void ConflatedIs() { Spec.Assert(IsAn(1) == IsAn(1L)); }
    static void ConflatedList(object o) { Spec.Assert(Lists<int>(o) == Lists<string>(o)); }
    [Pure] static bool Is1<T>(T x) => Lib.Util.IsInt<T>();
    [Pure] static bool Is2<T>(T x) => Is1(x);
    [Pure, Trusted] static bool Told<T>() => throw null!;
    [Pure] static int Zero<T>() => 0;
    static void ConflatedNamed() { Spec.Assert(Named<int>() == Named<string>()); }
    static void ConflatedBox() { Spec.Assert(Is1(1) == Is1(1L)); }
    static void ConflatedCall() { Spec.Assert(Is2(1) == Is2(1L)); }
    static void ConflatedTrusted() { Spec.Assert(Told<int>() == Told<string>()); }
    static void NotAsked() { Spec.Assert(Zero<int>() == Zero<string>()); }
    static Func<bool> Late<T>() => () => Lib.Util.IsInt<T>();
    static void ConflatedLate() { var a = Late<int>(); var b = Late<string>(); var x = a(); var y = b(); Spec.Assert(x == y); }
}");
            Expect(r, new[] { "C.Same", "C.Value", "C.Made", "C.NotAsked" }, new[] { "C.Two", "C.Closed", "C.Of", "C.ValueFalse" });
            foreach (var not in new[] { "C.Tells", "C.Is", "C.Conflated", "C.ConflatedPure", "C.ConflatedNamed", "C.ConflatedIs", "C.ConflatedList", "C.ConflatedBox", "C.ConflatedCall", "C.ConflatedTrusted", "C.ConflatedLate" })
                Assert.False(r[not].Verified, not);
        }

        /// <summary>A model that is a Seq of the type parameter's values.</summary>
        [Fact]
        public void Sequences()
        {
            var r = Check(@"
public static class C
{
    static void Ints() { var l = new Lib.Log<int>(); l.Add(3); l.Add(4); Spec.Assert(l.Count == 2 && l.All()[0] == Ghost.Of(3) && l.All()[1] == Ghost.Of(4)); var x = l.Last(); Spec.Assert(x == 4); }
    static void IntsWrong() { var l = new Lib.Log<int>(); l.Add(3); l.Add(4); Spec.Assert(l.All()[0] == Ghost.Of(4)); }
    static void IntsFalse() { var l = new Lib.Log<int>(); l.Add(3); var x = l.Last(); Spec.Assert(false); }
    static void Strings() { var l = new Lib.Log<string>(); l.Add(""a""); var x = l.Last(); Spec.Assert(x == ""a""); }
    static void Doubles() { var l = new Lib.Log<double>(); l.Add(1.5); var x = l.Last(); Spec.Assert(x == 1.5); }
    static void Decimals() { var l = new Lib.Log<decimal>(); l.Add(1.5m); var x = l.Last(); Spec.Assert(x == 1.5m); }
    static void Pairs() { var l = new Lib.Log<Pair>(); l.Add(new Pair(1, 2m)); var x = l.Last(); Spec.Assert(x.A == 1); }
    static void PairsWrong() { var l = new Lib.Log<Pair>(); l.Add(new Pair(1, 2m)); var x = l.Last(); Spec.Assert(x.A == 2); }
    static void Open<T>(T t) { var l = new Lib.Log<T>(); l.Add(t); Spec.Assert(l.All()[0] == Ghost.Of(t)); }
    static void OpenFalse<T>(T t) { var l = new Lib.Log<T>(); l.Add(t); var x = l.Last(); Spec.Assert(false); }
    static void Whole(Lib.Log<int> l, Lib.Log<int> m) { Spec.Requires(l != m); l.Add(1); Spec.Assert(m.All() == m.All()); }
    static void Others(Lib.Log<int> l, Lib.Log<int> m) { Spec.Requires(l != m && m.All()[0] == Ghost.Of(7)); l.Add(1); Spec.Assert(m.All()[0] == Ghost.Of(7)); }
    static void OthersWrong(Lib.Log<int> l, Lib.Log<int> m) { Spec.Requires(m.Count == 0 && m.All()[0] == Ghost.Of(7)); l.Add(1); Spec.Assert(m.All()[0] == Ghost.Of(7)); }
}");
            Expect(r, new[] { "C.Ints", "C.Strings", "C.Doubles", "C.Decimals", "C.Pairs", "C.Open", "C.Whole", "C.Others" },
                new[] { "C.IntsWrong", "C.IntsFalse", "C.PairsWrong", "C.OpenFalse", "C.OthersWrong" });
        }

        /// <summary>new Point(1) { X = 3 }: the constructor, then each setter, on the value being made.</summary>
        [Fact]
        public void ObjectInitializers()
        {
            var r = Check(@"
public static class C
{
    static void Set() { var p = new Lib.Point(1) { X = 3, Y = 4 }; Spec.Assert(p.X == 3 && p.Y == 4); }
    static void Kept() { var p = new Lib.Point(1) { Y = 4 }; Spec.Assert(p.X == 1); }
    static void Stale() { var p = new Lib.Point(1) { X = 3 }; Spec.Assert(p.X == 1); }
    static void False() { var p = new Lib.Point(1) { X = 3 }; Spec.Assert(false); }
    static void Default() { var p = new Lib.Point { X = 3 }; Spec.Assert(p.X == 3); }
    static void DefaultUntouched() { var p = new Lib.Point { X = 3 }; Spec.Assert(default(Lib.Point).X == 3); }
    static int Given() { var b = new Lib.Box<Lib.Point>(new Lib.Point(1) { X = 5 }); Spec.Ensures<int>(r => r == 5); return b.Value.X; }
}");
            Expect(r, new[] { "C.Set", "C.Kept", "C.Default" }, new[] { "C.Stale", "C.False", "C.DefaultUntouched" });
        }
    }
}
