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
    }
}
