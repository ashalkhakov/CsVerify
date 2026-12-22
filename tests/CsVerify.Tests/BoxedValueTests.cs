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
    public struct Vec { public double Dx; public int N; public string Name; public readonly decimal D; public Vec(int n) { Dx = 0; N = n; Name = null; D = 0; } public int Twice => N * 2; }
    public struct Tagged<T> { public T Tag; public int N; }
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
[ContractsFor(typeof(Lib.Vec))]
public static class VecContracts
{
    public static Lib.Vec @new(int n) { Spec.Ensures<Lib.Vec>(r => r.N == n && r.Dx == 0); throw null!; }
    [Pure] public static int get_Twice(Lib.Vec @this) { Spec.Ensures<int>(r => r == @this.N * 2); throw null!; }
}
[ContractsFor(typeof(Lib.Tagged<>))]
public static class TaggedContracts<T> { }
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

        private static VerificationResult Check(string source) => VerifyWithLibrary(Library, "using System.Collections.Generic; using System.Linq;\n" + Usings + Stubs + Own + source);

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

        /// <summary>A library struct's public fields: read and written with no stub of their own, a function of its value.</summary>
        [Fact]
        public void LibraryStructFields()
        {
            var r = Check(@"
public static class C
{
    static void Made() { var v = new Lib.Vec(4); Spec.Assert(v.N == 4); }
    static void MadeWrong() { var v = new Lib.Vec(4); Spec.Assert(v.N == 5); }
    static void Set(Lib.Vec v) { v.N = 7; v.Dx = 1.5; Spec.Assert(v.N == 7 && v.Dx == 1.5); }
    static void SetFalse(Lib.Vec v) { v.N = 7; v.Dx = 1.5; v.Name = ""a""; Spec.Assert(false); }
    static void Others(Lib.Vec v) { Spec.Requires(v.N == 3); v.Dx = 2; Spec.Assert(v.N == 3); }
    static void Stale(Lib.Vec v) { Spec.Requires(v.N == 3); v.N = 4; Spec.Assert(v.N == 3); }
    static void Added(Lib.Vec v) { Spec.Requires(v.N == 3); v.N += 2; v.N++; Spec.Assert(v.N == 6); }
    static void Copy(Lib.Vec v) { Spec.Requires(v.N == 3); var w = v; w.N = 9; Spec.Assert(v.N == 3 && w.N == 9); }
    static void Range(Lib.Vec v) { Spec.Assert(v.N <= int.MaxValue && v.D <= decimal.MaxValue); }
    static void Overflows(Lib.Vec v) { v.N = v.N + 1; }
    static void Member(Lib.Vec v) { Spec.Requires(v.N < 100 && v.N > 0); v.N = 5; var t = v.Twice; Spec.Assert(t == 10); }
    static void MemberStale(Lib.Vec v) { Spec.Requires(v.N == 1); var t = v.Twice; v.N = 5; var u = v.Twice; Spec.Assert(t == u); }
    static void Captured(Lib.Vec v) { Spec.Requires(v.N == 3); Action a = () => v.N = 4; a(); Spec.Assert(v.N == 3); }
    static void InArray(Lib.Vec[] vs) { Spec.Requires(vs.Length > 1 && vs[1].N == 2); vs[0].N = 7; Spec.Assert(vs[0].N == 7 && vs[1].N == 2); }
    static void InArrayStale(Lib.Vec[] vs) { Spec.Requires(vs.Length > 1 && vs[0].N == 2); vs[0].N = 7; Spec.Assert(vs[0].N == 2); }
    static int Null(Lib.Vec v) { return v.Name.Length; }
    static void Generic(Lib.Tagged<string> t) { Spec.Requires(t.N == 1); t.Tag = ""b""; Spec.Assert(t.Tag == ""b"" && t.N == 1); }
    static void GenericInt(Lib.Tagged<int> t) { t.Tag = 3; Spec.Assert(t.Tag == 3); }
    static void GenericWrong(Lib.Tagged<int> t) { t.Tag = 3; Spec.Assert(t.Tag == 4); }
    static void Initialized() { var v = new Lib.Vec(1) { N = 3, Dx = 2 }; Spec.Assert(v.N == 3 && v.Dx == 2); }
    static void InitializedStale() { var v = new Lib.Vec(1) { N = 3 }; Spec.Assert(v.N == 1); }
    static void SameFields(Lib.Vec v, Lib.Vec w) { Spec.Requires(v.N == w.N); Spec.Assert(v.Dx == w.Dx); }
}");
            Expect(r, new[] { "C.Made", "C.Set", "C.Others", "C.Added", "C.Copy", "C.Range", "C.Member", "C.InArray", "C.Generic", "C.GenericInt", "C.Initialized" },
                new[] { "C.MadeWrong", "C.SetFalse", "C.Stale", "C.MemberStale", "C.InArrayStale", "C.GenericWrong", "C.InitializedStale", "C.SameFields" });
            foreach (var not in new[] { "C.Captured", "C.Overflows", "C.Null" })
                Assert.False(r[not].Verified, not);
        }

        /// <summary>Arrays and lists of what has no map of its own cells: one storage, each its own collection; made with its type's default.</summary>
        [Fact]
        public void Collections()
        {
            var r = Check(@"
public static class C
{
    static void Two(decimal[] a, decimal[] b) { Spec.Requires(a.Length > 0 && b.Length > 0); a[0] = 1m; b[0] = 2m; Spec.Assert(a[0] == 1m); }
    static void Apart(decimal[] a, decimal[] b) { Spec.Requires(a != b && a.Length > 0 && b.Length > 0); a[0] = 1m; b[0] = 2m; Spec.Assert(a[0] == 1m); }
    static void Kinds(decimal[] a, DateTime[] b, int[] c) { Spec.Requires(a.Length > 0 && b.Length > 0 && c.Length > 0); a[0] = 1m; b[0] = default; c[0] = 4; Spec.Assert(a[0] == 1m); }
    static void Defaults() { var d = new decimal[2]; var t = new DateTime[2]; var g = new Guid[2]; var p = new (int, string)[2]; var f = new double[2];
        Spec.Assert(d[1] == 0m && t[1] == default(DateTime) && g[1] == Guid.Empty && p[1].Item1 == 0 && f[1] == 0); }
    static void DefaultsWrong() { var p = new (int, string)[2]; Spec.Assert(p[1].Item1 == 1); }
    static void DefaultsFalse() { var d = new decimal[2]; var t = new DateTime[2]; var g = new Guid[2]; var p = new (int, string)[2]; var o = new DateTimeOffset[2]; var n = new double?[2]; Spec.Assert(false); }
    static void NoneOf(int[] a) { Spec.Requires(a.Length == 0); var x = a.Select(k => new { K = k }).FirstOrDefault(); var y = a.Select(k => (k, k)).FirstOrDefault(); Spec.Assert(x == null && y.Item1 == 0); }
    static void NoneOfWrong(int[] a) { Spec.Requires(a.Length == 0); var x = a.Select(k => new { K = k }).FirstOrDefault(); Spec.Assert(x != null); }
    static void Nothing() { var n = new double?[2]; Spec.Assert(n[1] == null); }
    static void InRange(decimal[] a, List<decimal> l, IReadOnlyList<decimal> i) { Spec.Requires(a.Length > 0 && l.Count > 0 && i.Count > 0); Spec.Assert(a[0] <= decimal.MaxValue && l[0] <= decimal.MaxValue); }
    static void Each(decimal[] a) { Spec.Requires(Spec.Forall(0, a.Length, k => a[k] > 0m)); foreach (var x in a) { Spec.Assert(x > 0m); } }
    static void EachWrong(List<double> a) { foreach (var x in a) { Spec.Assert(x > 0); } }
    static void Entries(Dictionary<string, decimal> d) { d[""a""] = 1.5m; Spec.Assert(d[""a""] == 1.5m); }
    static void Pairs() { var l = new List<KeyValuePair<int, string>>(); l.Add(new KeyValuePair<int, string>(1, ""a"")); Spec.Assert(l[0].Key == 1); }
    static void New(Guid[] gs) { Spec.Requires(gs.Length > 0); var g = Guid.NewGuid(); Spec.Assert(gs[0] != g); }
    static void NewIn(Guid[] gs) { Spec.Requires(gs.Length > 0); var g = Guid.NewGuid(); gs[0] = g; Spec.Assert(gs[0] != g); }
    static void Called(List<Func<int, int>> fs) { Spec.Requires(fs.Count > 0); var y = fs[0](1); Spec.Assert(y == 1); }
    static void Annotated() { var a = new List<string>(); var b = new List<string?>(); b.Add(null); Spec.Assert(b[0] == null && a.Count == 0); }
    static void AnnotatedFalse() { var a = new List<string>(); a.Add(""x""); var b = new List<string?>(); b.Add(null); var x = a[0]; var y = b[0]; Spec.Assert(false); }
    static void Nested() { var c = new Cell<Cell<int>>(new Cell<int>(3)); Spec.Assert(c.Value.Value == 3); }
    static void NestedWrong() { var c = new Cell<Cell<int>>(new Cell<int>(3)); Spec.Assert(c.Value.Value == 4); }
    static void NestedArrays(Cell<decimal[]> c) { Spec.Requires(c.Value != null && c.Value.Length > 0); c.Value[0] = 2m; Spec.Assert(c.Value[0] == 2m); }
}");
            Expect(r, new[] { "C.Apart", "C.Kinds", "C.Defaults", "C.NoneOf", "C.Nothing", "C.InRange", "C.Each", "C.Entries", "C.Pairs", "C.New", "C.Annotated", "C.Nested", "C.NestedArrays" },
                new[] { "C.Two", "C.DefaultsWrong", "C.NoneOfWrong", "C.DefaultsFalse", "C.EachWrong", "C.NewIn", "C.AnnotatedFalse", "C.NestedWrong" });
            Assert.False(r["C.Called"].Verified);
        }

        /// <summary>What is equal: a double? by its value's ==, and nothing said where the kernel's values aren't what Equals compares.</summary>
        [Fact]
        public void Equality()
        {
            var r = Check(@"
public interface IThing { }
public class Plain { }
public sealed class Named : IThing { public int N; public override bool Equals(object? o) => o is Named; public override int GetHashCode() => 0; }
public static class C
{
    static void Lifted(double? a, double? b) { Spec.Requires(a != null && a.Value == 1.5 && b == 1.5); Spec.Assert(a == b); }
    static void LiftedNan() { double? a = double.NaN; Spec.Assert(a != a); }
    static void LiftedNanWrong() { double? a = double.NaN; Spec.Assert(a == a); }
    static void LiftedZeros() { double? a = 0.0; double? b = -0.0; Spec.Assert(a == b); }
    static void LiftedZerosWrong() { double? a = 0.0; double? b = -0.0; Spec.Assert(a != b); }
    static void LiftedNull(double? a) { Spec.Requires(a == null); Spec.Assert(!(a < 1.0) && !(a >= 1.0) && a != 1.0); }
    static void LiftedLess(double? a) { Spec.Requires(a < 1.0); Spec.Assert(a != null && a.Value < 1.0); }
    static void LiftedFalse(double? a, double? b) { Spec.Requires(a == b && a < 2.0); Spec.Assert(false); }
    static void Instants(DateTimeOffset a, DateTimeOffset b) { Spec.Requires(Ghost.Of(a) != Ghost.Of(b)); Spec.Assert(!G.Eq(a, b)); }
    static void InstantsSame(DateTimeOffset a, DateTimeOffset b) { Spec.Requires(G.Eq(a, b)); Spec.Assert(Ghost.Of(a) == Ghost.Of(b)); }
    static void Holds(double x) { Spec.Requires(double.IsNaN(x)); var l = new List<double>(); l.Add(x); var h = l.Contains(double.NaN); Spec.Assert(!h); }
    static void HoldsZero() { var l = new List<double>(); l.Add(0.0); var h = l.Contains(-0.0); Spec.Assert(!h); }
    static void HoldsTuple(string a, string b) { Spec.Requires(a == b); var l = new List<(int, string)>(); l.Add((1, a)); var h = l.Contains((1, b)); Spec.Assert(!h); }
    static void HoldsDecimal() { var l = new List<decimal>(); l.Add(1.0m); var h = l.Contains(1.00m); Spec.Assert(h); }
    static void HoldsDecimalWrong() { var l = new List<decimal>(); l.Add(1.0m); var h = l.Contains(1.00m); Spec.Assert(!h); }
    static void HoldsUri(Uri a, Uri b) { Spec.Requires(!object.ReferenceEquals(a, b)); var l = new List<Uri>(); l.Add(a); var h = l.Contains(b); Spec.Assert(!h); }
    static void HoldsThing() { var a = new Named(); var b = new Named(); var l = new List<IThing>(); l.Add(a); var h = l.Contains(b); Spec.Assert(!h); }
    static void InterfaceUri(IList<Uri> l, Uri b) { Spec.Requires(l.Count == 1 && !object.ReferenceEquals(l[0], b)); var h = l.Contains(b); Spec.Assert(!h); }
    static void InterfaceThing(IList<IThing> l, IThing b) { Spec.Requires(l.Count == 1 && !object.ReferenceEquals(l[0], b)); var h = l.Contains(b); Spec.Assert(!h); }
    static void HoldsSame() { var a = new Named(); var l = new List<IThing>(); l.Add(a); var h = l.Contains(a); Spec.Assert(h); }
    static void HoldsPlain(Plain a, Plain b) { Spec.Requires(a != b); var l = new List<Plain>(); l.Add(a); var h = l.Contains(b); Spec.Assert(!h); }
    static void SetThing() { var a = new Named(); var b = new Named(); var l = new HashSet<IThing>(); l.Add(a); var h = l.Contains(b); Spec.Assert(!h); }
    static void SetObject() { var a = new Named(); var b = new Named(); var l = new HashSet<object>(); l.Add(a); var h = l.Contains(b); Spec.Assert(!h); }
    static void HoldsObject() { var a = new Named(); var b = new Named(); var l = new List<object>(); l.Add(a); var h = l.Contains(b); Spec.Assert(!h); }
    static void DistinctThings() { var a = new Named(); var b = new Named(); var l = new IThing[] { a, b }; var h = l.Distinct().Count(); Spec.Assert(h == 2); }
    static void KeyThing() { var a = new Named(); var b = new Named(); var d = new Dictionary<IThing, int>(); d[a] = 1; d[b] = 2; Spec.Assert(d[a] == 1); }
    static void TupleNullable((int, string)? a, (int, string)? b) { Spec.Requires(a != null && b != null); var e = Lib.Util.Alike(a, b); Spec.Assert(!e); }
}");
            Expect(r, new[] { "C.Lifted", "C.LiftedNan", "C.LiftedZeros", "C.LiftedNull", "C.LiftedLess", "C.HoldsDecimal", "C.HoldsSame", "C.HoldsPlain" },
                new[] { "C.LiftedNanWrong", "C.LiftedZerosWrong", "C.LiftedFalse", "C.Instants", "C.InstantsSame", "C.HoldsDecimalWrong" });
            Assert.Equal("", string.Join(", ", new[] { "C.Holds", "C.HoldsZero", "C.HoldsTuple", "C.HoldsUri", "C.HoldsThing", "C.InterfaceUri", "C.InterfaceThing", "C.TupleNullable", "C.SetThing", "C.SetObject", "C.HoldsObject", "C.DistinctThings", "C.KeyThing" }.Where(n => r[n].Verified)));
        }

        /// <summary>Keys of any type, compared as the type's Equals does, by its structure: here and in generic code alike.</summary>
        [Fact]
        public void Keys()
        {
            var r = Check(@"
public struct Own { public int A; public override bool Equals(object? o) => true; public override int GetHashCode() => 0; }
public struct Raw { public double D; public int N; }
public readonly record struct Name(string First, int N);
public sealed record Rec2(string S, int N);
public static class G2
{
    public static void Put<K>(Dictionary<K, int> d, K k) where K : notnull { Spec.Requires(k != null); d[k] = 7; }
    public static void Join<K>(HashSet<K> s, K k) { s.Add(k); }
}
public static class C
{
    static void Tuple() { var d = new Dictionary<(string, int), int>(); d[(""a"", 1)] = 1; d[(""b"", 1)] = 2; var v = d[(""a"", 1)]; Spec.Assert(v == 1); }
    static void TupleSame(string a, string b) { Spec.Requires(a == b); var d = new Dictionary<(string, int), int>(); d[(a, 1)] = 1; d[(b, 1)] = 2; var v = d[(a, 1)]; Spec.Assert(v == 2); }
    static void TupleSameWrong(string a, string b) { Spec.Requires(a == b); var d = new Dictionary<(string, int), int>(); d[(a, 1)] = 1; d[(b, 1)] = 2; var v = d[(a, 1)]; Spec.Assert(v == 1); }
    static void TupleFalse(string a) { var d = new Dictionary<(string, int), int>(); d[(a, 1)] = 1; var s = new HashSet<(double, int)>(); s.Add((0.0, 1)); s.Add((-0.0, 1)); Spec.Assert(false); }
    static void Struct() { var d = new Dictionary<Name, int>(); d[new Name(""a"", 1)] = 1; d[new Name(""b"", 1)] = 2; var v = d[new Name(""a"", 1)]; Spec.Assert(v == 1); }
    static void StructWrong(string a, string b) { Spec.Requires(a == b); var d = new Dictionary<Name, int>(); d[new Name(a, 1)] = 1; d[new Name(b, 1)] = 2; var v = d[new Name(a, 1)]; Spec.Assert(v == 1); }
    static void Pairs() { var s = new HashSet<(int, int)>(); s.Add((1, 2)); var h = s.Contains((2, 1)); Spec.Assert(!h); }
    static void Floats() { var s = new HashSet<double>(); s.Add(0.0); var h = s.Contains(-0.0); Spec.Assert(h); }
    static void FloatsWrong() { var s = new HashSet<double>(); s.Add(0.0); var h = s.Contains(-0.0); Spec.Assert(!h); }
    static void Nan() { var s = new HashSet<double>(); s.Add(double.NaN); var h = s.Contains(double.NaN); Spec.Assert(h); }
    static void FloatsApart() { var s = new HashSet<double>(); s.Add(1.0); var h = s.Contains(2.0); Spec.Assert(!h); }
    static void Nullables() { var s = new HashSet<int?>(); s.Add(1); s.Add(null); var h = s.Contains(2); var n = s.Contains(null); Spec.Assert(!h && n); }
    static void NullablesWrong(int? x) { var s = new HashSet<int?>(); s.Add(1); var h = s.Contains(x); Spec.Assert(!h); }
    static void SomeKey(int? x, string? s) { Spec.Requires(x != null && s != null); var d = new Dictionary<int?, int>(); d[x] = 1; var e = new Dictionary<string, int>(); e[s] = 1; }
    static void NullKey(int? x) { var d = new Dictionary<int?, int>(); d[x] = 1; }
    static void Instants(DateTimeOffset a, DateTimeOffset b) { Spec.Requires(Ghost.Of(a) != Ghost.Of(b)); var s = new HashSet<DateTimeOffset>(); s.Add(a); var h = s.Contains(b); Spec.Assert(!h); }
    static void InstantsHeld(DateTimeOffset a) { var s = new HashSet<DateTimeOffset>(); s.Add(a); var h = s.Contains(a); Spec.Assert(h); }
    static void Owns(Own a, Own b) { Spec.Requires(a.A != b.A); var s = new HashSet<Own>(); s.Add(a); var h = s.Contains(b); Spec.Assert(!h); }
    static void OwnsList(Own a, Own b) { Spec.Requires(a.A != b.A); var s = new List<Own>(); s.Add(a); var h = s.Contains(b); Spec.Assert(!h); }
    static void OwnsPaired(Own a, Own b) { Spec.Requires(a.A != b.A); var s = new HashSet<(Own, int)>(); s.Add((a, 1)); var h = s.Contains((b, 1)); Spec.Assert(!h); }
    static void OwnsBeside(Own a, Own b) { Spec.Requires(a.A == 1 && b.A == 2); var t = new HashSet<Id1>(); t.Add(new Id1(1)); t.Add(new Id1(2)); var s = new HashSet<Own>(); s.Add(a); var h = s.Contains(b); Spec.Assert(!h); }
    static void Raws(Raw a, Raw b) { Spec.Requires(a.N == b.N && a.D == b.D); var s = new HashSet<Raw>(); s.Add(a); var h = s.Contains(b); Spec.Assert(h); }
    static void Records(string a, string b) { Spec.Requires(a == b); var s = new HashSet<Rec2>(); s.Add(new Rec2(a, 1)); var h = s.Contains(new Rec2(b, 1)); Spec.Assert(!h); }
    static void RecordsList(string a, string b) { Spec.Requires(a == b); var s = new List<Rec2>(); s.Add(new Rec2(a, 1)); var h = s.Contains(new Rec2(b, 1)); Spec.Assert(!h); }
    static void Generic() { var d = new Dictionary<(string, int), int>(); G2.Put(d, (""a"", 1)); var h = d.ContainsKey((""a"", 1)); Spec.Assert(!h); }
    static void GenericSet() { var s = new HashSet<(string, int)>(); G2.Join(s, (""a"", 1)); var h = s.Contains((""a"", 1)); Spec.Assert(!h); }
    static void GenericFloat() { var s = new HashSet<double>(); G2.Join(s, 0.0); var h = s.Contains(-0.0); Spec.Assert(!h); }
    static void DistinctDecimals() { var a = new decimal[] { 1m, 2m }; var n = a.Distinct().Count(); Spec.Assert(n == 2); }
    static void DistinctTuples(string x, string y) { Spec.Requires(x == y); var a = new (string, int)[] { (x, 1), (y, 1) }; var n = a.Distinct().Count(); Spec.Assert(n == 2); }
    static void DistinctOwn(Own a, Own b) { Spec.Requires(a.A != b.A); var c = new Own[] { a, b }; var n = c.Distinct().Count(); Spec.Assert(n == 2); }
}
public readonly record struct Id1(int N);");
            Expect(r, new[] { "C.Tuple", "C.TupleSame", "C.Struct", "C.Pairs", "C.Floats", "C.Nan", "C.FloatsApart", "C.Nullables", "C.InstantsHeld", "C.DistinctDecimals", "C.SomeKey" },
                new[] { "C.TupleSameWrong", "C.TupleFalse", "C.StructWrong", "C.FloatsWrong", "C.NullablesWrong", "C.Instants" });
            Assert.Equal("", string.Join(", ", new[] { "C.NullKey", "C.Owns", "C.OwnsList", "C.OwnsPaired", "C.OwnsBeside", "C.Raws", "C.Records", "C.RecordsList", "C.Generic", "C.GenericSet", "C.GenericFloat", "C.DistinctTuples", "C.DistinctOwn" }.Where(n => r[n].Verified)));
        }

        /// <summary>Delegates, tasks, spans, rectangular arrays and casts of any type.</summary>
        [Fact]
        public void Places()
        {
            var r = Check(@"
public sealed record Rec2(string S, int N);
public static class C
{
    static void Func(decimal x) { Func<decimal, DateTime, decimal> f = (a, t) => a; var y = f(x, default); Spec.Assert(y == x); }
    static void FuncWrong(decimal x) { Func<decimal, decimal> f = a => a; var y = f(x); Spec.Assert(y == x + 1m); }
    static void FuncRange(Func<int, decimal> f) { Spec.Requires(Spec.Total(f)); var y = f(1); Spec.Assert(y <= decimal.MaxValue); }
    static decimal Twice(Func<decimal, decimal> f, decimal x) { Spec.Requires(Spec.Total(f)); return f(f(x)); }
    static async System.Threading.Tasks.Task Tasks(System.Threading.Tasks.Task<decimal> t) { var x = await t; Spec.Assert(x <= decimal.MaxValue); }
    static async System.Threading.Tasks.Task TasksWrong(System.Threading.Tasks.Task<decimal> t) { var x = await t; Spec.Assert(x > 0m); }
    static void Spans(decimal[] a) { Spec.Requires(a.Length == 3); Span<decimal> s = a; s[1] = 2m; Spec.Assert(a[1] == 2m && s.Length == 3); }
    static void SpansStale(decimal[] a) { Spec.Requires(a.Length == 3 && a[1] == 1m); Span<decimal> s = a; s[1] = 2m; Spec.Assert(a[1] == 1m); }
    static void Rect() { var a = new decimal[2, 2]; a[0, 1] = 3m; Spec.Assert(a[0, 1] == 3m && a[1, 0] == 0m); }
    static void RectNull() { var a = new string[2, 2]; Spec.Assert(a[1, 1] == null); }
    static void RectStale() { var a = new (int, string)[2, 2]; a[0, 1] = (3, ""a""); Spec.Assert(a[0, 1].Item1 == 0); }
    static void Cast(decimal x) { object o = x; var y = (decimal)o; Spec.Assert(y == x); }
    static void CastNullable() { object? o = null; var y = (decimal?)o; Spec.Assert(y == null); }
    static void CastList(List<int> x) { object o = x; var y = (List<int>)o; Spec.Assert(x == y); }
    static void CastRecord(Rec2 x) { object o = x; var y = (Rec2)o; Spec.Assert(y.N == x.N); }
    static void CastRecordFalse(Rec2 x) { object o = x; var y = (Rec2)o; Spec.Assert(false); }
    static void NullRecord() { Rec2? x = null; object? o = x; Spec.Assert(o != null); }
    static void CastString(string x) { object o = x; var y = (string)o; Spec.Assert(y == x); }
    static void Tested(object o) { if (o is DateTime t) { Spec.Assert(o != null); } }
    static void TestedFalse(object o) { if (o is DateTime t) { Spec.Assert(false); } }
    static void NoneOf() { var a = new int[0]; var b = a.Select(x => 1.5).ToArray(); Spec.Assert(b.Length == 0); }
}");
            Expect(r, new[] { "C.Func", "C.FuncRange", "C.Twice", "C.Tasks", "C.Spans", "C.Rect", "C.RectNull", "C.Cast", "C.CastNullable", "C.CastList", "C.CastRecord", "C.CastString", "C.Tested", "C.NoneOf" },
                new[] { "C.FuncWrong", "C.TasksWrong", "C.SpansStale", "C.RectStale", "C.CastRecordFalse", "C.NullRecord", "C.TestedFalse" });
        }

        /// <summary>Values of equal parts are equal, wherever they are held; and a count by a library's test is of the elements.</summary>
        [Fact]
        public void PartByPart()
        {
            var r = Check(@"
public readonly record struct Key(Guid Value);
public readonly record struct Outer(Key K, int N);
public sealed record Seat(Key Id, (int, int) At);
public static class C
{
    static bool Nullable(Key? a, Key? b) { Spec.Requires(a != null && b != null && a.Value.Value == b.Value.Value); Spec.Ensures<bool>(r => r); return a == b; }
    static bool Nested(Outer a, Outer b) { Spec.Requires(a.K.Value == b.K.Value && a.N == b.N); Spec.Ensures<bool>(r => r); return a == b; }
    static bool NestedWrong(Outer a, Outer b) { Spec.Requires(a.K.Value == b.K.Value); Spec.Ensures<bool>(r => r); return a == b; }
    static bool Record(Seat a, Seat b) { Spec.Ensures<bool>(r => r == (a.Id == b.Id && a.At.Item1 == b.At.Item1 && a.At.Item2 == b.At.Item2)); return a == b; }
    static bool RecordWrong(Seat a, Seat b) { Spec.Ensures<bool>(r => r == (a.Id == b.Id)); return a == b; }
    static bool Listed(List<Key> a, Key b) { Spec.Requires(a.Count == 1 && a[0].Value == b.Value); Spec.Ensures<bool>(r => r); return a.Contains(b); }
    static bool ListedWrong(List<Key> a, Key b) { Spec.Requires(a.Count == 1); Spec.Ensures<bool>(r => r); return a.Contains(b); }
    static int Days(List<DateTime> ts, DateOnly d) { Spec.Ensures<int>(r => 0 <= r && r <= ts.Count); return ts.Count(t => DateOnly.FromDateTime(t) == d); }
    static int Numbers(List<int> ts, DateOnly d) { Spec.Ensures<int>(r => 0 <= r && r <= ts.Count); return ts.Count(t => DateOnly.FromDayNumber(t) == d); }
    static int NumbersWrong(List<int> ts, DateOnly d) { Spec.Ensures<int>(r => r == ts.Count); return ts.Count(t => DateOnly.FromDayNumber(t) == d); }
}");
            Expect(r, new[] { "C.Nullable", "C.Nested", "C.Record", "C.Listed", "C.Days", "C.Numbers" }, new string[0]);
            Assert.Equal("", string.Join(", ", new[] { "C.NestedWrong", "C.RecordWrong", "C.ListedWrong", "C.NumbersWrong" }.Where(n => r[n].Verified)));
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
