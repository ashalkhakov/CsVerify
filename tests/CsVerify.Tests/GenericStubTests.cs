using System.Linq;
using CsVerify.Verifier;
using Xunit;
using static CsVerify.Tests.Harness;

namespace CsVerify.Tests
{
    /// <summary>[ContractsFor] stubs of a library's generic classes, generic methods and structs (its DLL; the contracts in the sources that use it).</summary>
    public class GenericStubTests
    {
        private const string Library = @"
namespace Lib
{
    using System;
    public sealed class Box<T>
    {
        public Box(T value) { Value = value; }
        public T Value { get; private set; }
        public int Writes { get; set; }
        public void Put(T value) { Value = value; Writes++; }
        public T Swap(T value) { var old = Value; Value = value; return old; }
        public bool Try(out T value) { value = Value; return true; }
        public void CopyTo(Box<T> other) { other.Value = Value; }
        public void Reset() { Value = default!; }
        public static Box<T> Of(T value) => new Box<T>(value);
        public static bool Plain() => typeof(T) == typeof(int);
    }
    public sealed class Cache<K, V> where K : notnull
    {
        public void Set(K key, V value) { }
        public V Get(K key) => throw new Exception();
        public bool Has(K key) => false;
    }
    public struct Point
    {
        public Point(int x, int y) { X = x; Y = y; Raw = 0; }
        public int X { get; set; }
        public int Y { get; private set; }
        public int Raw;
        public void Move(int dx) { X += dx; }
        public void Shake() { X++; }
        public int Next() => ++X;
        public int Peek => ++X;
        public readonly int Sum() => X + Y;
        public readonly Point Flipped() => new Point(Y, X);
        public readonly void Print() { }
        public void Careless(int dx) { X += dx; }
        public static Point Origin() => default;
        public static bool operator ==(Point a, Point b) => a.X == b.X;
        public static bool operator !=(Point a, Point b) => a.X != b.X;
        public override bool Equals(object? o) => false;
        public override int GetHashCode() => 0;
    }
    public struct Slot<T> { public Slot(T value) { Value = value; } public T Value { get; private set; } public void Put(T value) { Value = value; } }
    public sealed class Tray { public int N; }
    public readonly struct View { private readonly Tray _t; public View(Tray t) { _t = t; } public int Seen => _t.N; public void Bump() { _t.N++; } }
    public struct Bare { public int N { get; set; } }
    public static class Util
    {
        public static T NotNull<T>(T value) => value == null ? throw new ArgumentNullException() : value;
        public static void Exchange<T>(ref T a, ref T b) { var t = a; a = b; b = t; }
        public static T Pick<T>(bool first, T a, T b) => first ? a : b;
        public static T Same<T>(T value) => value;
        public static bool IsInt<T>() => typeof(T) == typeof(int);
        public static void Load<T>(Box<T> box, T value) { box.Put(value); }
        public static int First<T>(T[] xs) => 0;
        public static int FirstInt(int[] xs) => 0;
        public static void Run<T>(T value) { value!.Equals(value); }
    }
}";

        private const string Stubs = @"
[ContractsFor(typeof(Lib.Box<>))]
public static class BoxContracts<T>
{
    public static Lib.Box<T> @new(T value) { Spec.Ensures<Lib.Box<T>>(r => Ghost.Of(r.Held()) == Ghost.Of(value) && r.Count() == 0); throw null!; }
    [Pure] public static T get_Value(Lib.Box<T> @this) { Spec.Ensures<T>(r => Ghost.Of(r) == Ghost.Of(@this.Held())); throw null!; }
    [Pure] public static int get_Writes(Lib.Box<T> @this) { Spec.Ensures<int>(r => r == @this.Count()); throw null!; }
    public static void set_Writes(Lib.Box<T> @this, int value)
    {
        Spec.Requires(value >= 0);
        Spec.Modifies(ObjSet.Of(@this));
        Spec.Ensures(@this.Count() == value && Ghost.Of(@this.Held()) == Ghost.Of(Spec.Old(@this.Held())));
        throw null!;
    }
    public static void Put(Lib.Box<T> @this, T value)
    {
        Spec.Modifies(ObjSet.Of(@this));
        Spec.Ensures(Ghost.Of(@this.Held()) == Ghost.Of(value) && @this.Count() == Spec.Old(@this.Count()) + 1);
        throw null!;
    }
    public static T Swap(Lib.Box<T> @this, T value)
    {
        Spec.Modifies(ObjSet.Of(@this));
        Spec.Ensures<T>(r => Ghost.Of(r) == Ghost.Of(Spec.Old(@this.Held())) && Ghost.Of(@this.Held()) == Ghost.Of(value));
        throw null!;
    }
    public static bool Try(Lib.Box<T> @this, out T value) { value = default!; Spec.Ensures(Ghost.Of(value) == Ghost.Of(@this.Held())); throw null!; }
    public static void CopyTo(Lib.Box<T> @this, Lib.Box<T> other)
    {
        Spec.Requires(@this != other);
        Spec.Modifies(ObjSet.Of(other));
        Spec.Ensures(Ghost.Of(other.Held()) == Ghost.Of(@this.Held()));
        throw null!;
    }
    public static Lib.Box<T> Of(T value) { Spec.Ensures<Lib.Box<T>>(r => Ghost.Of(r.Held()) == Ghost.Of(value) && Spec.Fresh(ObjSet.Of(r))); throw null!; }
    [Pure] public static bool Plain() => throw null!;
}
public static class BoxModels
{
    [Model] public static T Held<T>(this Lib.Box<T> box) => throw null!;
    [Model] public static int Count<T>(this Lib.Box<T> box) => throw null!;
}
public static class CacheModels
{
    [Model] public static bool Knows<K, V>(this Lib.Cache<K, V> c, K key) where K : notnull => throw null!;
    [Model] public static V At<K, V>(this Lib.Cache<K, V> c, K key) where K : notnull => throw null!;
}
[ContractsFor(typeof(Lib.Cache<,>))]
public static class CacheContracts<K, V> where K : notnull
{
    [Pure] public static bool Has(Lib.Cache<K, V> @this, K key) { Spec.Ensures<bool>(r => r == @this.Knows(key)); throw null!; }
    public static V Get(Lib.Cache<K, V> @this, K key) { Spec.Requires(@this.Has(key)); Spec.Ensures<V>(r => Ghost.Of(r) == Ghost.Of(@this.At(key))); throw null!; }
    public static void Set(Lib.Cache<K, V> @this, K key, V value)
    {
        Spec.Modifies(ObjSet.Of(@this));
        Spec.Ensures(@this.Knows(key) && Ghost.Of(@this.At(key)) == Ghost.Of(value));
        throw null!;
    }
}
public static class PointModels
{
    [Model] public static int Xs(this Lib.Point p) => throw null!;
    [Model] public static int Ys(this Lib.Point p) => throw null!;
    [Model] public static T In<T>(this Lib.Slot<T> s) => throw null!;
}
[ContractsFor(typeof(Lib.Point))]
public static class PointContracts
{
    public static Lib.Point @new(int x, int y) { Spec.Requires(x >= 0); Spec.Ensures<Lib.Point>(r => r.Xs() == x && r.Ys() == y); throw null!; }
    [Pure] public static int get_X(Lib.Point @this) { Spec.Ensures<int>(r => r == @this.Xs()); throw null!; }
    [Pure] public static int get_Y(Lib.Point @this) { Spec.Ensures<int>(r => r == @this.Ys()); throw null!; }
    public static void set_X(ref Lib.Point @this, int value) { Spec.Requires(value >= 0); Spec.Ensures(@this.Xs() == value && @this.Ys() == Spec.Old(@this.Ys())); throw null!; }
    public static void Move(ref Lib.Point @this, int dx) { Spec.Requires(dx >= 0); Spec.Ensures(@this.Xs() == Spec.Old(@this.Xs()) + dx && @this.Ys() == Spec.Old(@this.Ys())); throw null!; }
    public static int Next(ref Lib.Point @this) { Spec.Ensures(Spec.Result<int>() == @this.Xs() && @this.Xs() == Spec.Old(@this.Xs()) + 1); throw null!; }
    public static int Sum(Lib.Point @this) { Spec.Ensures<int>(r => r == @this.Xs() + @this.Ys()); throw null!; }
    public static Lib.Point Flipped(Lib.Point @this) { Spec.Ensures<Lib.Point>(r => r.Xs() == @this.Ys() && r.Ys() == @this.Xs()); throw null!; }
    public static void Careless(Lib.Point @this, int dx) { Spec.Ensures(@this.Xs() >= 0); throw null!; }
}
[ContractsFor(typeof(Lib.Slot<>))]
public static class SlotContracts<T>
{
    public static Lib.Slot<T> @new(T value) { Spec.Ensures<Lib.Slot<T>>(r => Ghost.Of(r.In()) == Ghost.Of(value)); throw null!; }
    [Pure] public static T get_Value(Lib.Slot<T> @this) { Spec.Ensures<T>(r => Ghost.Of(r) == Ghost.Of(@this.In())); throw null!; }
    public static void Put(ref Lib.Slot<T> @this, T value) { Spec.Ensures(Ghost.Of(@this.In()) == Ghost.Of(value)); throw null!; }
}
[ContractsFor(typeof(Lib.View))]
public static class ViewContracts { [Pure] public static int get_Seen(Lib.View @this) => throw null!; }
[ContractsFor(typeof(Lib.Util))]
public static class UtilContracts
{
    public static T NotNull<T>(T value) { Spec.Requires(value != null); Spec.Ensures<T>(r => Ghost.Of(r) == Ghost.Of(value)); throw null!; }
    public static void Exchange<T>(ref T a, ref T b) { Spec.Ensures(Ghost.Of(a) == Ghost.Of(Spec.Old(b)) && Ghost.Of(b) == Ghost.Of(Spec.Old(a))); throw null!; }
    public static T Pick<T>(bool first, T a, T b) { Spec.Ensures<T>(r => (!first || Ghost.Of(r) == Ghost.Of(a)) && (first || Ghost.Of(r) == Ghost.Of(b))); throw null!; }
    [Pure] public static T Same<T>(T value) { Spec.Ensures<T>(r => Ghost.Of(r) == Ghost.Of(value)); throw null!; }
    [Pure] public static bool IsInt<T>() => throw null!;
    public static void Load<T>(Lib.Box<T> box, T value) { Spec.Modifies(ObjSet.Of(box)); Spec.Ensures(Ghost.Of(box.Held()) == Ghost.Of(value)); throw null!; }
    public static int FirstInt(int[] xs) { Spec.Requires(xs.Length > 0); Spec.Modifies(ObjSet.Empty); Spec.Ensures<int>(r => 0 <= r && r < xs.Length); throw null!; }
    public static int First<T>(T[] xs) { Spec.Requires(xs.Length > 0); Spec.Modifies(ObjSet.Empty); Spec.Ensures<int>(r => 0 <= r && r < xs.Length); throw null!; }
}
";

        private static VerificationResult VerifyGeneric(string source) => Harness.VerifyWithLibrary(Library, Usings + Stubs + source);

        private static void Expect(VerificationResult r, string[] good, string[] wrong, string[] broken)
        {
            var bad = good.Where(g => !r[g].Verified)
                .Concat(wrong.Where(w => !r.Errors(w).SequenceEqual(new[] { "CSV1004" })))
                .Concat(broken.Where(b => !r.Errors(b).SequenceEqual(new[] { "CSV1001" })));
            Assert.True(!bad.Any(), string.Join("\n", bad.Select(r.Explain)));
        }

        [Fact]
        public void GenericClasses()
        {
            var r = VerifyGeneric(@"
public sealed class Item { public int N; }
public static class C
{
    static void Made() { var b = new Lib.Box<int>(5); Spec.Assert(b.Value == 5 && b.Writes == 0); }
    static void MadeOfStrings(string s) { var b = new Lib.Box<string>(s); Spec.Assert(b.Value == s); }
    static void MadeOfBools() { var b = new Lib.Box<bool>(true); Spec.Assert(b.Value); }
    static void MadeOfObjects(Item i) { Spec.Requires(i.N == 3); var b = new Lib.Box<Item>(i); Spec.Assert(b.Value == i && b.Value.N == 3); }
    static void MadeWrong() { var b = new Lib.Box<int>(5); Spec.Assert(b.Value == 6); }
    static void MadeFalse() { var b = new Lib.Box<int>(5); var c = new Lib.Box<string>(""""); Spec.Assert(false); }
    static void Puts(Lib.Box<int> b) { Spec.Requires(b.Writes == 1); Spec.Modifies(ObjSet.Of(b)); Spec.Ensures(b.Value == 7 && b.Writes == 2); b.Put(7); }
    static void PutsFalse(Lib.Box<int> b) { b.Put(7); Spec.Assert(false); }
    static void PutsWrong(Lib.Box<int> b) { Spec.Requires(b.Value == 1); b.Put(7); Spec.Assert(b.Value == 1); }
    static void Other(Lib.Box<int> b, Lib.Box<int> c, Item i, int[] a) { Spec.Requires(b != c && c.Value == 1 && i.N == 4 && a.Length > 0 && a[0] == 2); b.Put(7); Spec.Assert(c.Value == 1 && i.N == 4 && a[0] == 2); }
    static void MaySame(Lib.Box<int> b, Lib.Box<int> c) { Spec.Requires(c.Value == 1); b.Put(7); Spec.Assert(c.Value == 1); }
    static void Swaps(Lib.Box<int> b) { Spec.Requires(b.Value == 1); var old = b.Swap(2); Spec.Assert(old == 1 && b.Value == 2); }
    static void Tries(Lib.Box<int> b) { Spec.Requires(b.Value == 4); b.Try(out var x); Spec.Assert(x == 4); }
    static void TriesWrong(Lib.Box<int> b) { Spec.Requires(b.Value == 4); b.Try(out var x); Spec.Assert(x == 5); }
    static void Sets(Lib.Box<string> b) { Spec.Requires(b.Value == ""a""); b.Writes = 3; Spec.Assert(b.Writes == 3 && b.Value == ""a""); }
    static void SetsBroken(Lib.Box<string> b) { b.Writes = -1; }
    static void Copies(Lib.Box<long> b, Lib.Box<long> c) { Spec.Requires(b != c && b.Value == 9); b.CopyTo(c); Spec.Assert(c.Value == 9 && b.Value == 9); }
    static void CopiesBroken(Lib.Box<long> b) { b.CopyTo(b); }
    static void Static() { var b = Lib.Box<int>.Of(3); Spec.Assert(b.Value == 3); }
    static void Unstubbed(Lib.Box<int> b) { Spec.Requires(b.Value == 1); b.Reset(); Spec.Assert(b.Value == 1); }
    static void Null(Lib.Box<int>? b) { b.Put(1); }
    static void OutsideFrame(Lib.Box<int> b, Lib.Box<int> c) { Spec.Modifies(ObjSet.Of(c)); b.Put(1); }
    // (seen by the callers of what calls it, and by a loop)
    static void Broadly(Lib.Box<int> b) { b.Put(1); }
    static void Calls(Lib.Box<int> b) { Spec.Requires(b.Value == 7); Broadly(b); Spec.Assert(b.Value == 7); }
    static void Framed(Lib.Box<int> b, Lib.Box<int> c) { Spec.Requires(b != c && c.Value == 7 && b.Writes == 1); Puts(b); Spec.Assert(c.Value == 7 && b.Value == 7); }
    static void Loop(Lib.Box<int> b, int n)
    {
        Spec.Requires(n >= 0 && b.Writes == 0); Spec.Modifies(ObjSet.Of(b)); Spec.Ensures(b.Writes == n);
        for (int k = 0; k < n; k++) { Spec.Invariant(0 <= k && k <= n && b.Writes == k); b.Put(k); }
    }
    // (through the program's own generic code, whose T is a box)
    static void Fill<T>(Lib.Box<T> b, T v) { Spec.Modifies(ObjSet.Of(b)); Spec.Ensures(Ghost.Of(b.Value) == Ghost.Of(v)); b.Put(v); }
    static void Filled(Lib.Box<int> b) { Fill(b, 3); Spec.Assert(b.Value == 3); }
    static void FilledWrong(Lib.Box<int> b) { Spec.Requires(b.Value == 1); Fill(b, 3); Spec.Assert(b.Value == 1); }
    static void FilledFalse(Lib.Box<int> b) { Fill(b, 3); Spec.Assert(false); }
    static T Unbox<T>(Lib.Box<T> b) { Spec.Ensures<T>(r => Ghost.Of(r) == Ghost.Of(b.Value)); return b.Value; }
    static void Unboxed(Lib.Box<string> b) { Spec.Requires(b.Value == ""a""); Spec.Assert(b.Value == ""a""); var s = Unbox(b); Spec.Assert(s == ""a""); }
    // (keys and values of type parameters)
    static void Cached(Lib.Cache<string, int> c) { c.Set(""a"", 3); var x = c.Get(""a""); Spec.Assert(x == 3); }
    static void CachedBroken(Lib.Cache<string, int> c) { c.Get(""b""); }
    static void CachedOther(Lib.Cache<int, int> c) { c.Set(1, 3); c.Get(2); }
    static void CachedInts(Lib.Cache<int, Item> c, Item i) { Spec.Requires(c.Has(1)); c.Get(1); c.Set(2, i); Spec.Assert(c.Has(2)); var j = c.Get(2); Spec.Assert(i == j); }
}");
            Expect(r,
                new[] { "C.Made", "C.MadeOfStrings", "C.MadeOfBools", "C.MadeOfObjects", "C.Puts", "C.Other", "C.Swaps", "C.Tries", "C.Sets", "C.Copies", "C.Static", "C.Broadly", "C.Framed", "C.Loop",
                        "C.Fill", "C.Filled", "C.Unbox", "C.Unboxed", "C.Cached", "C.CachedInts" },
                new[] { "C.MadeWrong", "C.MadeFalse", "C.PutsFalse", "C.PutsWrong", "C.MaySame", "C.TriesWrong", "C.Unstubbed", "C.Calls", "C.FilledWrong", "C.FilledFalse" },
                new[] { "C.SetsBroken", "C.CopiesBroken", "C.CachedBroken", "C.CachedOther" });
            Assert.Equal(new[] { "CSV1013" }, r.Errors("C.Null"));
            Assert.Equal(new[] { "CSV1017" }, r.Errors("C.OutsideFrame"));
            Assert.Contains("Lib.Box<T>.Put(T)", r.Assumptions);
        }

        [Fact]
        public void GenericMethods()
        {
            var r = VerifyGeneric(@"
public sealed class Item { public int N; }
public sealed class Loud { public static int Heard; public override bool Equals(object? o) { Heard++; return true; } public override int GetHashCode() => 0; }
public static class C
{
    static string Guards(string? s) { Spec.Requires(s != null); return Lib.Util.NotNull(s); }
    static void GuardsBroken(string? s) { Lib.Util.NotNull(s); }
    static void GuardsInt() { var x = Lib.Util.NotNull(5); Spec.Assert(x == 5); }
    static void Exchanged(int a, int b) { var (x, y) = (a, b); Lib.Util.Exchange(ref x, ref y); Spec.Assert(x == b && y == a); }
    static void Picks(Item i, Item j) { var x = Lib.Util.Pick(true, i, j); Spec.Assert(x == i); }
    static void PicksWrong(Item i, Item j) { var x = Lib.Util.Pick(false, i, j); Spec.Assert(x == i); }
    static void PicksFalse() { var x = Lib.Util.Pick(true, 1, 2); var y = Lib.Util.Pick(true, ""a"", ""b""); Spec.Assert(false); }
    // (a [Pure] one: a function, of its type arguments too)
    static void Pure() { Spec.Assert(Lib.Util.Same(4) == 4 && Lib.Util.IsInt<int>() == Lib.Util.IsInt<int>()); }
    static void PureOther() { Spec.Assert(Lib.Util.IsInt<int>() == Lib.Util.IsInt<string>()); }
    static void PureOfClass() { Spec.Assert(Lib.Box<int>.Plain() == Lib.Box<int>.Plain()); }
    static void PureOfOtherClass() { Spec.Assert(Lib.Box<int>.Plain() == Lib.Box<string>.Plain()); }
    static bool Asks<T>() => Lib.Util.IsInt<T>();
    static void AsksBoth() { Spec.Assert(Asks<int>() == Asks<string>()); }
    // (what it is handed)
    static void Loads(Lib.Box<int> b, Lib.Box<int> c, Item i) { Spec.Requires(b != c && c.Value == 1 && i.N == 2); Lib.Util.Load(b, 5); Spec.Assert(b.Value == 5 && c.Value == 1 && i.N == 2); }
    static void LoadsWrong(Lib.Box<int> b) { Spec.Requires(b.Value == 1); Lib.Util.Load(b, 5); Spec.Assert(b.Value == 1); }
    static int Element(int[] xs) { Spec.Requires(xs.Length == 2 && xs[1] == 6); var k = Lib.Util.First(xs); Spec.Assert(xs[1] == 6); return xs[k]; }
    static int ElementInt(int[] xs) { Spec.Requires(xs.Length == 2 && xs[1] == 6); var k = Lib.Util.FirstInt(xs); Spec.Assert(xs[1] == 6); return xs[k]; }
    static void ElementBroken(int[] xs) { Lib.Util.First(xs); }
    static T Mine<T>(bool b, T x, T y) { Spec.Ensures<T>(r => !b || Ghost.Of(r) == Ghost.Of(x)); return Lib.Util.Pick(b, x, y); }
    static void Mines() { var x = Mine(true, 1, 2); Spec.Assert(x == 1); }
    // (one that may run the program's code)
    static void Quiet() { var h = Loud.Heard; Lib.Util.Pick(true, 1, 2); Spec.Assert(h == Loud.Heard); }
    static void Hears(Loud a, Loud b) { var h = Loud.Heard; Lib.Util.Pick(true, a, b); Spec.Assert(h == Loud.Heard); }
}");
            Expect(r,
                new[] { "C.Guards", "C.GuardsInt", "C.Picks", "C.Pure", "C.PureOfClass", "C.Loads", "C.Element", "C.ElementInt", "C.Mine", "C.Mines" },
                new[] { "C.PicksWrong", "C.PicksFalse", "C.PureOther", "C.PureOfOtherClass", "C.LoadsWrong", "C.Hears" },
                new[] { "C.GuardsBroken", "C.ElementBroken" });
            // (what a parameter by ref is given back isn't taken from a stub, generic or not)
            Assert.Contains(r["C.Exchanged"].Diagnostics, d => d.Id == "CSV1902");
            Assert.True(r["C.Asks"].Verified, r.Explain("C.Asks"));
            Assert.False(r["C.AsksBoth"].Verified);
        }

        [Fact]
        public void Structs()
        {
            var r = VerifyGeneric(@"
public sealed class Holder { public Lib.Point P; public readonly Lib.Point Fixed; public int N; public Holder(Lib.Point p) { P = p; Fixed = p; } }
public struct Own { public int N; public void Up() { N++; } }
public struct Wrap { public Lib.Point P; public int N; }
public static class C
{
    static void Made() { var p = new Lib.Point(1, 2); Spec.Assert(p.X == 1 && p.Y == 2); }
    static void MadeBroken() { var p = new Lib.Point(-1, 2); }
    static void MadeFalse() { var p = new Lib.Point(1, 2); var q = new Lib.Point(1, 3); Spec.Assert(false); }
    static void Moves(Lib.Point p) { Spec.Requires(p.X == 1 && p.Y == 5); p.Move(2); Spec.Assert(p.X == 3 && p.Y == 5); }
    static void MovesWrong(Lib.Point p) { Spec.Requires(p.X == 1); p.Move(2); Spec.Assert(p.X == 1); }
    static void MovesFalse(Lib.Point p) { p.Move(2); p.Move(3); Spec.Assert(false); }
    static void MovesBroken(Lib.Point p) { p.Move(-2); }
    // (a copy is a value of its own)
    static void Copy(Lib.Point p) { Spec.Requires(p.X == 1); var q = p; q.Move(2); Spec.Assert(p.X == 1 && q.X == 3); }
    static void Sets(Lib.Point p) { Spec.Requires(p.Y == 5); p.X = 4; Spec.Assert(p.X == 4 && p.Y == 5); }
    static void SetsBroken(Lib.Point p) { p.X = -4; }
    static void Nexts(Lib.Point p) { Spec.Requires(p.X == 1); var n = p.Next(); Spec.Assert(n == 2 && p.X == 2); }
    static void Reads(Lib.Point p) { Spec.Requires(p.X == 1 && p.Y == 2); var s = p.Sum(); var f = p.Flipped(); Spec.Assert(s == 3 && f.X == 2 && p.X == 1); }
    // (what is said of a value stands, whatever is called)
    static void Stands(Lib.Point p, Lib.Box<int> b) { Spec.Requires(p.X == 1); b.Put(3); b.Reset(); Spec.Assert(p.X == 1); }
    static Lib.Point Gives(int x) { Spec.Requires(x >= 0); Spec.Ensures<Lib.Point>(r => r.X == x + 1); var p = new Lib.Point(x, 0); p.Move(1); return p; }
    static void Given() { var p = Gives(3); Spec.Assert(p.X == 4); }
    static void ByRef(ref Lib.Point p) { Spec.Ensures(p.X == Spec.Old(p.X) + 1); p.Move(1); }
    static void ByRefs() { var p = new Lib.Point(1, 1); ByRef(ref p); Spec.Assert(p.X == 2); }
    static void Loop(int n)
    {
        Spec.Requires(n >= 0); var p = new Lib.Point(0, 7);
        for (int k = 0; k < n; k++) { Spec.Invariant(0 <= k && k <= n && p.X == k && p.Y == 7); p.Move(1); }
        Spec.Assert(p.X == n && p.Y == 7);
    }
    static void LoopWrong(int n) { var p = new Lib.Point(0, 7); for (int k = 0; k < n; k++) { p.Move(1); } Spec.Assert(p.X == 0); }
    // (in a field, and in the program's own struct)
    static void Field(Holder h) { Spec.Requires(h.P.X == 1 && h.N == 3); h.P.Move(2); Spec.Assert(h.P.X == 3 && h.N == 3); }
    static void FieldWrong(Holder h) { Spec.Requires(h.P.X == 1); h.P.Move(2); Spec.Assert(h.P.X == 1); }
    // (C# calls it on a copy of a readonly field)
    static void ReadOnly(Holder h) { Spec.Requires(h.Fixed.X == 1); h.Fixed.Move(2); Spec.Assert(h.Fixed.X == 1); }
    static void ReadOnlyWrong(Holder h) { Spec.Requires(h.Fixed.X == 1); h.Fixed.Move(2); Spec.Assert(h.Fixed.X == 3); }
    static void In(in Lib.Point p) { Spec.Requires(p.X == 1); p.Move(2); Spec.Assert(p.X == 1); }
    static void Inside(Wrap w) { Spec.Requires(w.P.X == 1 && w.N == 3); w.P.Move(2); Spec.Assert(w.P.X == 3 && w.N == 3); }
    static void Captured(Lib.Point p) { Spec.Requires(p.X == 1); Action a = () => p.Move(1); a(); Spec.Assert(p.X == 1); }
    static void CapturedSet(Lib.Point p) { Spec.Requires(p.X == 1); Action a = () => p.X = 2; a(); Spec.Assert(p.X == 1); }
    static void CapturedLocal() { var p = new Lib.Point(1, 1); Action a = () => p.Move(1); a(); Spec.Assert(p.X == 1); }
    static void CapturedLocalFunction() { var p = new Lib.Point(1, 1); void A() { p.Move(1); } A(); Spec.Assert(p.X == 1); }
    static void CapturedOwn(Own p) { Spec.Requires(p.N == 1); Action a = () => p.Up(); a(); Spec.Assert(p.N == 1); }
    static void CapturedOwnField() { var p = new Own(); Action a = () => p.N = 2; a(); Spec.Assert(p.N == 0); }
    static void CapturedPair() { var x = 1; var y = 1; Action a = () => (x, y) = (2, 3); a(); Spec.Assert(x == 1); }
    static void CapturedRead(Lib.Point p) { Spec.Requires(p.X == 1); Func<int> f = () => p.X; p.Move(1); Spec.Assert(f() == 1); }
    // (what isn't said is not known, or not verified)
    static void Late(Lib.Point p) { Spec.Requires(p.X == 1); p.X = 2; var q = p; p.Move(1); Spec.Assert(q.X == 2 && p.X == 3); }
    static void Unknown() { var p = Lib.Point.Origin(); Spec.Assert(p.X == 0); }
    static void Shakes(Lib.Point p) { Spec.Requires(p.X == 1); p.Shake(); Spec.Assert(p.X == 1); }
    static void Peeks(Lib.Point p) { Spec.Requires(p.X == 1); var n = p.Peek; Spec.Assert(p.X == 1); }
    static void Careless(Lib.Point p) { Spec.Requires(p.X == 1); p.Careless(3); Spec.Assert(p.X == 1); }
    static void Raws(Lib.Point p) { p.Raw = 3; Spec.Assert(p.Raw == 3); }
    static void RawsKept(Lib.Point p) { var q = p; p.Raw = 3; Spec.Assert(Ghost.Of(p) == Ghost.Of(q)); }
    static void Compared(Lib.Point p, Lib.Point q) { if (p == q) { Spec.Assert(p.X == q.X); } }
    static void Same(Lib.Point p) { p.Print(); var q = new Lib.Point(1, 2); var o = new Lib.Point(1, 2); Spec.Assert(Ghost.Of(q) != Ghost.Of(o)); }
    static void Boxes(Lib.Point p) { object a = p; object b = p; Spec.Assert(a == b); }
    static void Bares(Lib.Bare b) { b.N = 3; Spec.Assert(b.N == 3); }
    // (generic ones)
    static void Slots() { var s = new Lib.Slot<int>(4); Spec.Assert(s.Value == 4); var t = s; s.Put(5); Spec.Assert(s.Value == 5 && t.Value == 4); }
    static void SlotsWrong(Lib.Slot<string> s) { Spec.Requires(s.Value == ""a""); s.Put(""b""); Spec.Assert(s.Value == ""a""); }
    // (a value that holds an object: what a [Pure] member gives is of the state too)
    static void Sees(Lib.View v) { Spec.Assert(v.Seen == v.Seen); }
    static void SeesChange(Lib.View v) { var n = v.Seen; v.Bump(); Spec.Assert(n == v.Seen); }
    static void SeesShared(Lib.View v, Lib.View w) { var n = v.Seen; w.Bump(); Spec.Assert(n == v.Seen); }
}");
            Expect(r,
                new[] { "C.Made", "C.Moves", "C.Copy", "C.Sets", "C.Nexts", "C.Reads", "C.Stands", "C.Gives", "C.Given", "C.ByRef", "C.ByRefs", "C.Loop", "C.Field", "C.ReadOnly", "C.In", "C.Inside", "C.Slots", "C.Sees", "C.Late", "C.Raws" },
                new[] { "C.MadeFalse", "C.MovesWrong", "C.MovesFalse", "C.LoopWrong", "C.FieldWrong", "C.ReadOnlyWrong", "C.Unknown", "C.Same", "C.SlotsWrong", "C.SeesChange", "C.SeesShared" },
                new[] { "C.MadeBroken", "C.MovesBroken", "C.SetsBroken" });
            foreach (var not in new[] { "C.Captured", "C.CapturedSet", "C.CapturedLocal", "C.CapturedLocalFunction", "C.CapturedOwn", "C.CapturedOwnField", "C.CapturedPair", "C.CapturedRead", "C.Shakes", "C.Peeks", "C.Careless", "C.RawsKept", "C.Compared", "C.Boxes", "C.Bares" })
                Assert.False(r[not].Verified, not);
        }

        /// <summary>A type argument string? may be null where string may not: what one's calls give says nothing false of the other's.</summary>
        [Fact]
        public void NullableTypeArguments()
        {
            var r = VerifyGeneric(@"
public static class C
{
    static void MayBeNull() { var b = new Lib.Box<string?>(null); var v = b.Value; Spec.Assert(v == null); }
    static void MayBeNullFalse() { var b = new Lib.Box<string?>(null); var v = b.Value; Spec.Assert(false); }
    static void BothFalse() { var b = new Lib.Box<string?>(null); var c = new Lib.Box<string>(""a""); var v = b.Value; var w = c.Value; Spec.Assert(false); }
    static void PickFalse() { var v = Lib.Util.Pick<string?>(true, null, ""a""); Spec.Assert(false); }
    static void PickNull() { var v = Lib.Util.Pick<string?>(true, null, ""a""); Spec.Assert(v == null); }
    static void Unknown(Lib.Box<string?> b) { var v = b.Value; Spec.Assert(v != null); }
    static void Forced() { var b = new Lib.Box<string>(null!); var v = b.Value; Spec.Assert(false); }
    static void ForcedPut(Lib.Box<string> b) { b.Put(null!); var v = b.Value; Spec.Assert(false); }
    static void ForcedPick() { var v = Lib.Util.Pick<string>(true, null!, ""a""); Spec.Assert(false); }
    static void ForcedSame() { var v = Lib.Util.Same<string>(null!); Spec.Assert(false); }
    static void ForcedMaybe(string? s) { var v = Lib.Util.Pick<string>(true, s!, ""a""); }
    static void OwnFalse<T>(Lib.Box<T> b, T t) { b.Put(t); var v = b.Value; Spec.Assert(false); }
    static void OwnNull<T>(Lib.Box<T> b) { var v = b.Value; Spec.Assert(v != null); }
}");
            Expect(r, new[] { "C.MayBeNull", "C.PickNull" },
                new[] { "C.MayBeNullFalse", "C.BothFalse", "C.PickFalse", "C.Unknown", "C.OwnFalse", "C.OwnNull" }, new string[0]);
            foreach (var not in new[] { "C.Forced", "C.ForcedPut", "C.ForcedPick", "C.ForcedSame", "C.ForcedMaybe" })
                Assert.Contains("CSV1014", r.Errors(not));
        }

        /// <summary>A stub the verifier can't read (its contract calls what is no specification): its callers aren't verified, others are.</summary>
        [Fact]
        public void UnreadableStubs()
        {
            const string library = @"
namespace Lib
{
    public sealed class Odd<T> { public void Put(T value) { } public void Fine() { } }
    public struct Dot { public int X; public void Go() { X++; } public void Fine() { X++; } }
    public static class Odds { public static void Do<T>(T value) { } }
}";
            var r = Harness.VerifyWithLibrary(library, Usings + @"
[ContractsFor(typeof(Lib.Odd<>))]
public static class OddContracts<T>
{
    public static void Put(Lib.Odd<T> @this, T value) { Spec.Ensures(System.Environment.TickCount > 0); throw null!; }
    public static void Fine(Lib.Odd<T> @this) => throw null!;
}
[ContractsFor(typeof(Lib.Dot))]
public static class DotContracts
{
    public static void Go(ref Lib.Dot @this) { Spec.Ensures(System.Environment.TickCount > 0); throw null!; }
    public static void Fine(ref Lib.Dot @this) => throw null!;
}
[ContractsFor(typeof(Lib.Odds))]
public static class OddsContracts { public static void Do<T>(T value) { Spec.Ensures(System.Environment.TickCount > 0); throw null!; } }
public static class C
{
    static void Put(Lib.Odd<int> o) { o.Put(1); }
    static void Go(Lib.Dot d) { d.Go(); }
    static void Do() { Lib.Odds.Do(1); }
    static void Fine(Lib.Odd<int> o, Lib.Dot d) { o.Fine(); d.Fine(); }
    static void FineFalse(Lib.Odd<int> o, Lib.Dot d) { o.Fine(); d.Fine(); Spec.Assert(false); }
}");
            foreach (var not in new[] { "C.Put", "C.Go", "C.Do" })
                Assert.False(r[not].Verified, not);
            Expect(r, new[] { "C.Fine" }, new[] { "C.FineFalse" }, new string[0]);
        }

        /// <summary>The examples of docs/library-contracts.md.</summary>
        [Fact]
        public void Documented()
        {
            const string library = @"
public sealed class Box<T> { public void Put(T value) { } }
public struct Point { public int X { get; private set; } public void Move(int dx) { X += dx; } }";
            var r = Harness.VerifyWithLibrary(library, Usings + @"
public static class BoxModels { [Model] public static T Content<T>(this Box<T> box) => throw null!; }
[ContractsFor(typeof(Box<>))]
public static class BoxContracts<T>
{
    public static void Put(Box<T> @this, T value)
    {
        Spec.Modifies(ObjSet.Of(@this));
        Spec.Ensures(Ghost.Of(@this.Content()) == Ghost.Of(value));
        throw null!;
    }
}
[ContractsFor(typeof(Point))]
public static class PointContracts
{
    [Model] public static int Across(this Point p) => throw null!;
    [Pure]
    public static int get_X(Point @this) { Spec.Ensures<int>(r => r == @this.Across()); throw null!; }
    public static void Move(ref Point @this, int dx)
    {
        Spec.Ensures(@this.Across() == Spec.Old(@this.Across()) + dx);
        throw null!;
    }
}
public static class C
{
    public static void Use(Point p)
    {
        Spec.Requires(p.X == 1);
        var q = p;
        q.Move(2);
        Spec.Assert(q.X == 3 && p.X == 1);
    }
    public static void Puts(Box<int> b) { b.Put(3); Spec.Assert(b.Content() == 3); }
}");
            Expect(r, new[] { "C.Use", "C.Puts" }, new string[0], new string[0]);
        }
    }
}
