using System.Collections.Generic;
using System.Linq;
using CsVerify.Verifier;
using Xunit;
using static CsVerify.Tests.Harness;

namespace CsVerify.Tests
{
    /// <summary>Any type as a type argument: each kind of type, in each place generic code takes one. No list of the types that may be.</summary>
    public class AnyTypeArgumentTests
    {
        private const string Library = @"
namespace Lib
{
    public sealed class Box<T> { public Box(T value) { Value = value; } public T Value { get; private set; } public void Put(T value) { Value = value; } }
    public struct Point { public int X; public int Y; public Point(int x) { X = x; Y = 0; } }
    public static class Util { public static T Pick<T>(bool b, T x, T y) => b ? x : y; public static T Head<T>(T[] xs) => xs[0]; }
}";

        private const string Program = @"
public static class Models
{
    [Model] public static T Held<T>(this Lib.Box<T> box) => throw null!;
    [Model] public static int Xs(this Lib.Point p) => throw null!;
}
[ContractsFor(typeof(Lib.Box<>))]
public static class BoxContracts<T>
{
    public static Lib.Box<T> @new(T value) { Spec.Ensures<Lib.Box<T>>(r => Ghost.Of(r.Held()) == Ghost.Of(value)); throw null!; }
    [Pure] public static T get_Value(Lib.Box<T> @this) { Spec.Ensures<T>(r => Ghost.Of(r) == Ghost.Of(@this.Held())); throw null!; }
    public static void Put(Lib.Box<T> @this, T value) { Spec.Modifies(ObjSet.Of(@this)); Spec.Ensures(Ghost.Of(@this.Held()) == Ghost.Of(value)); throw null!; }
}
[ContractsFor(typeof(Lib.Point))]
public static class PointContracts { public static Lib.Point @new(int x) { Spec.Ensures<Lib.Point>(r => r.Xs() == x); throw null!; } }
[ContractsFor(typeof(Lib.Util))]
public static class UtilContracts
{
    public static T Pick<T>(bool b, T x, T y) { Spec.Ensures<T>(r => Ghost.Of(r) == (b ? Ghost.Of(x) : Ghost.Of(y))); throw null!; }
    public static T Head<T>(T[] xs) { Spec.Requires(xs.Length > 0); Spec.Ensures<T>(r => Ghost.Of(r) == Ghost.Of(xs[0])); throw null!; }
}
public sealed class Cell<T>
{
    public T Value;
    public Cell(T value) { Spec.Ensures(Ghost.Of(Value) == Ghost.Of(value)); Value = value; }
}
public sealed class Bag<T>
{
    public readonly T[] Items;
    public Bag(T[] items) { Spec.Ensures(Items == items); Items = items; }
    public T First() { Spec.Requires(Items.Length > 0); Spec.Ensures<T>(r => Ghost.Of(r) == Ghost.Of(Items[0])); return Items[0]; }
}
public enum Hue { Red, Green }
public sealed class Item { public int N; }
public interface IThing { }
public sealed record Rec(int A, string B);
public struct Pair { public int A; public decimal B; }
public record struct Id(int N);
public static class G
{
    public static T Same<T>(T value) { Spec.Ensures<T>(r => Ghost.Of(r) == Ghost.Of(value)); return value; }
    public static T Head<T>(T[] xs) { Spec.Requires(xs.Length > 0); Spec.Ensures<T>(r => Ghost.Of(r) == Ghost.Of(xs[0])); return xs[0]; }
    public static T HeadOf<T>(List<T> xs) { Spec.Requires(xs.Count > 0); Spec.Ensures<T>(r => Ghost.Of(r) == Ghost.Of(xs[0])); return xs[0]; }
    public static T HeadIn<T>(IReadOnlyList<T> xs) { Spec.Requires(xs.Count > 0); Spec.Ensures<T>(r => Ghost.Of(r) == Ghost.Of(xs[0])); return xs[0]; }
    public static void Fill<T>(T[] xs, T v) { Spec.Requires(xs.Length > 0); Spec.Modifies(ObjSet.Of(xs)); Spec.Ensures(Ghost.Of(xs[0]) == Ghost.Of(v)); xs[0] = v; }
}
";

        private static readonly string[] Types =
        {
            "int", "byte", "ulong", "char", "bool", "Hue", "decimal", "double", "float", "DateTime", "TimeSpan", "DateOnly", "DateTimeOffset", "Guid",
            "string", "object", "Item", "IThing", "Rec", "Pair", "Id", "Lib.Point", "(int, string)", "Lib.Box<int>", "Cell<int>", "KeyValuePair<int, string>",
            "int?", "bool?", "Hue?", "decimal?", "double?", "DateTime?", "Guid?", "Pair?", "Id?", "Lib.Point?", "(int, string)?", "string?", "Item?",
            "int[]", "decimal[]", "List<int>", "List<decimal>", "Dictionary<string, int>", "HashSet<int>", "IReadOnlyList<int>", "IEnumerable<string>", "Func<int, int>", "Action", "Exception", "Uri",
        };

        /// <summary>Each place: what is true of a value that passes through it, and (with false for the claim) isn't.</summary>
        private static readonly (string Name, string Parameters, string Body, string Claim)[] Places =
        {
            ("Array", "X[] xs, X x", "Spec.Requires(xs.Length > 1); xs[0] = x;", "Ghost.Of(xs[0]) == Ghost.Of(x)"),
            ("List", "X x", "var l = new List<X>(); l.Add(x);", "Ghost.Of(l[0]) == Ghost.Of(x)"),
            ("OwnClass", "X x", "var c = new Cell<X>(x);", "Ghost.Of(c.Value) == Ghost.Of(x)"),
            ("OwnMethod", "X x", "var y = G.Same(x);", "Ghost.Of(y) == Ghost.Of(x)"),
            ("LibraryClass", "X x, X z", "var c = new Lib.Box<X>(z); c.Put(x);", "Ghost.Of(c.Value) == Ghost.Of(x)"),
            ("LibraryMethod", "X x, X z", "var y = Lib.Util.Pick(true, x, z);", "Ghost.Of(y) == Ghost.Of(x)"),
            ("ArrayTaken", "X[] xs", "Spec.Requires(xs.Length > 0); var y = G.Head(xs);", "Ghost.Of(y) == Ghost.Of(xs[0])"),
            ("ArrayWritten", "X[] xs, X x", "Spec.Requires(xs.Length > 0); G.Fill(xs, x);", "Ghost.Of(xs[0]) == Ghost.Of(x)"),
            ("LibraryArray", "X[] xs", "Spec.Requires(xs.Length > 0); var y = Lib.Util.Head(xs);", "Ghost.Of(y) == Ghost.Of(xs[0])"),
            ("ListTaken", "List<X> xs", "Spec.Requires(xs.Count > 0); var y = G.HeadOf(xs);", "Ghost.Of(y) == Ghost.Of(xs[0])"),
            ("InterfaceTaken", "IReadOnlyList<X> xs", "Spec.Requires(xs.Count > 0); var y = G.HeadIn(xs);", "Ghost.Of(y) == Ghost.Of(xs[0])"),
            ("ArrayKept", "X[] xs, X x", "Spec.Requires(xs.Length > 0); var b = new Bag<X>(xs); xs[0] = x; var y = b.First();", "Ghost.Of(y) == Ghost.Of(x)"),
        };

        /// <summary>With arrays of each type in the program, and without: what a collection is stored as depends on it.</summary>
        [Theory]
        [InlineData(true)]
        [InlineData(false)]
        public void EveryTypeEverywhere(bool arrays)
        {
            var types = Types.Where(x => arrays || !x.EndsWith("[]")).ToArray();
            var places = Places.Where(x => arrays || !x.Name.Contains("Array")).ToArray();
            var text = new System.Text.StringBuilder("using System.Collections.Generic;\n" + Usings + Program);
            for (int t = 0; t < types.Length; t++)
            {
                text.Append($"public static class T{t}\n{{\n");
                foreach (var (name, parameters, body, claim) in places)
                {
                    string Of(string s) => System.Text.RegularExpressions.Regex.Replace(s, @"\bX\b", types[t].Replace("$", "$$"));
                    text.Append($"    static void {name}({Of(parameters)}) {{ {Of(body)} Spec.Assert({claim}); }}\n");
                    text.Append($"    static void {name}False({Of(parameters)}) {{ {Of(body)} Spec.Assert(false); }}\n");
                }
                text.Append("}\n");
            }
            var r = VerifyWithLibrary(Library, text.ToString());
            var bad = new List<string>();
            for (int t = 0; t < types.Length; t++)
            {
                foreach (var (name, _, _, _) in places)
                {
                    // (a library may call a delegate it is given: one that may write, or that isn't said to take anything, isn't given it)
                    if (name is "LibraryClass" or "LibraryMethod" && types[t] is "Func<int, int>" or "Action")
                    {
                        if (r[$"T{t}.{name}"].Verified || r[$"T{t}.{name}False"].Verified)
                        {
                            bad.Add($"{types[t]} | {name} | given to a library");
                        }
                        continue;
                    }
                    if (!r[$"T{t}.{name}"].Verified)
                    {
                        bad.Add($"{types[t]} | {name} | {r.Explain($"T{t}.{name}").Replace("\n", " ")}");
                    }
                    if (r[$"T{t}.{name}"].Verified && !r.Errors($"T{t}.{name}False").SequenceEqual(new[] { "CSV1004" }))
                    {
                        bad.Add($"{types[t]} | {name}False | verified={r[$"T{t}.{name}False"].Verified} {r.Explain($"T{t}.{name}False").Replace("\n", " ")}");
                    }
                }
            }
            Assert.True(bad.Count == 0, bad.Count + " of " + types.Length * places.Length + "\n" + string.Join("\n", bad));
        }

        private const string Shared = @"
public enum Hue { Red, Green } public sealed class Item { public int N; } public interface IThing { } public sealed record Rec(int X, string S);
public struct Pair { public int A; public string B; } public readonly record struct Id(int V); public struct Plain { public double D; }
public sealed class Cell<T> { public T Value; public Cell(T v) { Value = v; } }
public sealed record Gr<T>(T V);
public readonly record struct Gs<T>(T V);
";

        /// <summary>Every kind of type (at @T), in each place of the language that holds, passes or compares a value.</summary>
        private static readonly (string Name, string Code)[] Uses =
        {
            ("Field", @"static void @N(Holder@I h, @T x) { h.F = x; var y = h.F; Spec.Assert(Ghost.Of(y) == Ghost.Of(x)); }"),
            ("Prop", @"static void @N(Holder@I h, @T x) { h.P = x; var y = h.P; Spec.Assert(Ghost.Of(y) == Ghost.Of(x)); }"),
            ("Static", @"static @T s@I_ = default!; static void @N(@T x) { s@I_ = x; var y = s@I_; Spec.Assert(Ghost.Of(y) == Ghost.Of(x)); }"),
            ("TaskOf", @"static async Task<@T> @N_(@T x) { Spec.Ensures<@T>(r => Ghost.Of(r) == Ghost.Of(x)); await Task.Yield(); return x; } static async Task @N(@T x) { var y = await @N_(x); Spec.Assert(Ghost.Of(y) == Ghost.Of(x)); }"),
            ("TaskTaken", @"static async Task @N(Task<@T> k) { var y = await k; Spec.Assert(Ghost.Of(y) == Ghost.Of(y)); }"),
            ("Delegate", @"static void @N(@T x) { Func<@T, @T> f = a => a; var y = f(x); Spec.Assert(Ghost.Of(y) == Ghost.Of(x)); }"),
            ("DelegateTaken", @"static void @N(Func<@T, @T> f, @T x) { Spec.Requires(Spec.Total(f)); var y = f(x); Spec.Assert(Ghost.Of(y) == Ghost.Of(y)); }"),
            ("Captured", @"static void @N(@T x, @T z) { var v = z; Action a = () => v = x; a(); v = x; Spec.Assert(Ghost.Of(v) == Ghost.Of(x)); }"),
            ("LocalFn", @"static void @N(@T x) { @T L(@T a) { Spec.Ensures<@T>(r => Ghost.Of(r) == Ghost.Of(a)); return a; } var y = L(x); Spec.Assert(Ghost.Of(y) == Ghost.Of(x)); }"),
            ("RefOut", @"static void @N_(@T x, out @T o, ref @T r) { o = x; Spec.Ensures(Ghost.Of(o) == Ghost.Of(x) && Ghost.Of(r) == Ghost.Of(x)); r = x; } static void @N(@T x, @T z) { @N_(x, out var o, ref z); Spec.Assert(Ghost.Of(o) == Ghost.Of(x) && Ghost.Of(z) == Ghost.Of(x)); }"),
            ("Tuple", @"static void @N(@T x) { var p = (1, x); var (a, y) = p; Spec.Assert(Ghost.Of(y) == Ghost.Of(x) && a == 1); }"),
            ("Record", @"static void @N(@T x) { var p = new Gr<@T>(x); var y = p.V; Spec.Assert(Ghost.Of(y) == Ghost.Of(x)); }"),
            ("RecordWith", @"static void @N(Gr<@T> p, @T x) { var q = p with { V = x }; var y = q.V; Spec.Assert(Ghost.Of(y) == Ghost.Of(x)); }"),
            ("RecStruct", @"static void @N(@T x) { var p = new Gs<@T>(x); var y = p.V; Spec.Assert(Ghost.Of(y) == Ghost.Of(x)); }"),
            ("Queue", @"static void @N(@T x) { var q = new Queue<@T>(); q.Enqueue(x); var y = q.Dequeue(); Spec.Assert(Ghost.Of(y) == Ghost.Of(x)); }"),
            ("Stack", @"static void @N(@T x) { var q = new Stack<@T>(); q.Push(x); var y = q.Pop(); Spec.Assert(Ghost.Of(y) == Ghost.Of(x)); }"),
            ("DictValue", @"static void @N(@T x) { var q = new Dictionary<int, @T>(); q[1] = x; var y = q[1]; Spec.Assert(Ghost.Of(y) == Ghost.Of(x)); }"),
            ("DictKey", @"static void @N(@T x) { Spec.Requires(Ghost.Of(x) != Ghost.Of(default(@T)!) || @K); var q = new Dictionary<@T, int>(); q[x] = 5; var y = q[x]; Spec.Assert(y == 5); }"),
            ("Set", @"static void @N(@T x) { var q = new HashSet<@T>(); q.Add(x); var y = q.Contains(x); Spec.Assert(y); }"),
            ("ListContains", @"static void @N(@T x) { var q = new List<@T>(); q.Add(x); var y = q.Contains(x); Spec.Assert(y); }"),
            ("LinqToList", @"static void @N(@T[] a) { Spec.Requires(a.Length == 2); var q = a.Where(e => true).ToList(); Spec.Assert(q.Count == 2); var y = q[1]; Spec.Assert(Ghost.Of(y) == Ghost.Of(a[1])); }"),
            ("LinqSelect", @"static void @N(int[] a, @T x) { Spec.Requires(a.Length == 2); var q = a.Select(e => x).ToArray(); var y = q[1]; Spec.Assert(Ghost.Of(y) == Ghost.Of(x)); }"),
            ("LinqFirstOrDefault", @"static void @N(@T[] a) { Spec.Requires(a.Length == 2); var y = a.FirstOrDefault(); Spec.Assert(Ghost.Of(y) == Ghost.Of(a[0])); }"),
            ("LinqDistinct", @"static void @N(@T[] a) { Spec.Requires(a.Length == 2); var y = a.Distinct().Count(); Spec.Assert(y <= 2); }"),
            ("LinqGroupBy", @"static void @N(@T[] a) { Spec.Requires(a.Length == 2); var y = a.GroupBy(e => e).Count(); Spec.Assert(y <= 2); }"),
            ("Span", @"static void @N(@T[] a, @T x) { Spec.Requires(a.Length == 2); Span<@T> q = a; q[1] = x; var y = q[1]; Spec.Assert(Ghost.Of(y) == Ghost.Of(x)); }"),
            ("MultiArray", @"static void @N(@T[,] a, @T x) { Spec.Requires(a.GetLength(0) == 2 && a.GetLength(1) == 2); a[1, 1] = x; var y = a[1, 1]; Spec.Assert(Ghost.Of(y) == Ghost.Of(x)); }"),
            ("Boxed", @"static void @N(@T x) { object? o = x; var y = (@T)o!; Spec.Assert(Ghost.Of(y) == Ghost.Of(x)); }"),
            ("Ternary", @"static void @N(bool b, @T x, @T z) { var y = b ? x : z; Spec.Assert(!b || Ghost.Of(y) == Ghost.Of(x)); }"),
            ("Foreach", @"static void @N(List<@T> a) { foreach (var y in a) { Spec.Assert(Ghost.Of(y) == Ghost.Of(a[Spec.Index(y)])); } }"),
            ("ForeachArray", @"static void @N(@T[] a) { foreach (var y in a) { Spec.Assert(Ghost.Of(y) == Ghost.Of(a[Spec.Index(y)])); } }"),
            ("CollExpr", @"static void @N(@T x) { @T[] a = [x, x]; List<@T> l = [x]; var y = a[1]; var z = l[0]; Spec.Assert(Ghost.Of(y) == Ghost.Of(x) && Ghost.Of(z) == Ghost.Of(x)); }"),
            ("ArrayInit", @"static void @N(@T x) { var a = new @T[] { x, x }; var y = a[1]; Spec.Assert(Ghost.Of(y) == Ghost.Of(x)); }"),
            ("Params", @"static int @N_(params @T[] a) { Spec.Ensures<int>(r => r == a.Length); return a.Length; } static void @N(@T x) { var y = @N_(x, x); Spec.Assert(y == 2); }"),
            ("Pure", @"[Pure] static @T @N_(@T x) => x; static void @N(@T x) { Spec.Assert(Ghost.Of(@N_(x)) == Ghost.Of(x)); }"),
            ("Lock", @"static void @N(object o, Holder@I h, @T x) { @T y; lock (o) { y = x; } Spec.Assert(Ghost.Of(y) == Ghost.Of(x)); }"),
            ("ParamAssign", @"static void @N(@T x, @T z) { z = x; Spec.Assert(Ghost.Of(z) == Ghost.Of(x)); }"),
            ("Loop", @"static void @N(@T x, @T z) { var y = x; for (int i = 0; i < 3; i++) { Spec.Invariant(Ghost.Of(y) == Ghost.Of(x)); y = x; } Spec.Assert(Ghost.Of(y) == Ghost.Of(x)); }"),
        };

        private static readonly string[] UsedTypes =
        {
            "int", "byte", "char", "bool", "Hue", "decimal", "double", "DateTime", "TimeSpan",
            "DateOnly", "DateTimeOffset", "Guid", "string", "object", "Item", "IThing", "Rec", "Pair",
            "Id", "Plain", "(int, string)", "Cell<int>", "KeyValuePair<int, string>", "int?", "decimal?", "double?", "DateTime?",
            "Id?", "Pair?", "(int, string)?", "string?", "Item?", "int[]", "decimal[]", "List<int>", "List<decimal>",
            "Dictionary<string, int>", "IReadOnlyList<int>", "Func<int, int>", "Exception", "Uri",
        };

        [Theory]
        [InlineData(0)]
        [InlineData(1)]
        [InlineData(2)]
        public void EveryTypeInEveryUse(int third)
        {
            var types = UsedTypes.Where((_, k) => k % 3 == third).ToArray();
            var program = new System.Text.StringBuilder("using System; using System.Collections.Generic; using System.Linq; using System.Threading.Tasks; using CsVerify;\n" + Shared);
            // (new (string, int)[2] has null strings, which its type says it hasn't: LINQ's operators take none)
            bool Holds(string type, string use) => !(use == "MultiArray" && type.EndsWith("]")) && !(type == "(int, string)" && use is "LinqToList" or "LinqGroupBy");
            for (int t = 0; t < types.Length; t++)
            {
                bool nullable = types[t] is "string" or "object" or "Item" or "IThing" or "Rec" or "Uri" or "Exception" || types[t].EndsWith("?") || types[t].EndsWith("]") || types[t].EndsWith(">") && !types[t].StartsWith("KeyValue");
                program.Append($"public sealed class Holder{t} {{ public {types[t]} F = default!; public {types[t]} P {{ get; set; }} = default!; }}\npublic static class T{t} {{\n");
                foreach (var (name, code) in Uses.Where(u => Holds(types[t], u.Name)))
                {
                    string Of(string n) => code.Replace("@N", n).Replace("@T", types[t]).Replace("@I", t.ToString()).Replace("@K", nullable ? "false" : "true");
                    program.Append(Of(name)).Append('\n');
                    // (its twin asserts false where it asserts what holds: nothing assumed on the way is contradictory)
                    var twin = Of(name + "False").Replace($"s{t}_", $"s{t}F");
                    var at = twin.LastIndexOf("Spec.Assert(");
                    program.Append(twin.Substring(0, at) + "Spec.Assert(false && " + twin.Substring(at + "Spec.Assert(".Length)).Append('\n');
                }
                program.Append("}\n");
            }
            var r = Verify(program.ToString());
            var bad = new List<string>();
            for (int t = 0; t < types.Length; t++)
            {
                foreach (var (name, _) in Uses.Where(u => Holds(types[t], u.Name)))
                {
                    if (!r[$"T{t}.{name}"].Verified)
                    {
                        bad.Add($"{types[t]} | {name} | {r.Explain($"T{t}.{name}").Replace("\n", " ")}");
                    }
                    if (r[$"T{t}.{name}False"].Verified)
                    {
                        bad.Add($"{types[t]} | {name} | false verified");
                    }
                }
            }
            Assert.True(bad.Count == 0, string.Join("\n", bad));
        }
    }
}
