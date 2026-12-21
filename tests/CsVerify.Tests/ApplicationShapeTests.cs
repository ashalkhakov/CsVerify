using System.Linq;
using Xunit;

namespace CsVerify.Tests
{
    /// <summary>Shapes real applications and libraries use (#145, #154, #155, #158, #161): each verifies, and what is false of it isn't proved.</summary>
    public class ApplicationShapeTests
    {
        private const string Using = "using System.Collections.Generic; using System.Linq; using System.Threading.Tasks;\n#nullable enable\n";

        // (Harness puts its usings first)
        private static Verifier.VerificationResult Verify(string source) => Harness.Verify(Using + source, overflow: false);

        [Fact]
        public void ARecordOthersMayDeriveFrom_IsAnObject()
        {
            var r = Verify(@"
public record ErrorList(IEnumerable<string> Messages, string? Id = null);
public record Pt(int X, int Y);
public sealed record P3(int X, int Y, int Z) : Pt(X, Y);
public static class P
{
    public static string? Id(ErrorList e) => e.Id;
    public static int Get(Pt p) { if (p == null) return 0; return p.X; }
    public static void Made() { var p = new Pt(1, 2); Spec.Assert(p.X == 1 && p.Y == 2); }
    public static void False1() { var p = new Pt(1, 2); Spec.Assert(p.X == 2); }
    public static void False2() { var p = new Pt(1, 2); Spec.Assert(p.X == 0); }
    public static void False3() { var p = new P3(1, 2, 3); Spec.Assert(p.X == 0); }
    public static void Equal(Pt a, Pt b) { if (a == b) return; Spec.Assert(false); }
}");
            foreach (var m in new[] { "P.Id", "P.Get", "P.Made" })
                Assert.Empty(r.Errors(m));
            foreach (var m in new[] { "P.False1", "P.False2", "P.False3" })
                Assert.Equal(new[] { "CSV1004" }, r.Errors(m));
            Assert.Equal(new[] { "CSV1004" }, r.Errors("P.Equal"));
        }

        /// <summary>#161: a derived record's base has the values the record hands its constructor.</summary>
        [Fact]
        public void ADerivedRecord_HasItsBasesValues()
        {
            var r = Verify(@"
public record Point(int X, int Y);
public record Mid(int X, string N) : Point(X, 7);
public sealed record Leaf(int X, int Y, int Z) : Point(X, Y);
public sealed record Low(int A, string N, int Q) : Mid(A, N);
public sealed record Sum(int A, int B) : Point(A, B - B);
public static class P
{
    public static void Base() { var a = new Leaf(1, 2, 3); Spec.Assert(a.X == 1 && a.Y == 2 && a.Z == 3); }
    public static void Deep() { var a = new Low(1, ""n"", 3); Spec.Assert(a.X == 1 && a.Y == 7 && a.N == ""n""); }
    public static void False_() { var a = new Leaf(1, 2, 3); Spec.Assert(a.X == 2); }
    public static void Unread() { var a = new Sum(1, 2); Spec.Assert(a.X == 1); Spec.Assert(a.Y == 0); }
}");
            Assert.Empty(r.Errors("P.Base"));
            Assert.Empty(r.Errors("P.Deep"));
            Assert.Equal(new[] { "CSV1004" }, r.Errors("P.False_"));
            Assert.Equal(new[] { "CSV1004" }, r.Errors("P.Unread"));
        }

        /// <summary>#161: == of records others derive from: by the run-time type and the fields, those known here.</summary>
        [Fact]
        public void EqualityOfARecordOthersDeriveFrom()
        {
            var r = Verify(@"
public record Point(int X, int Y);
public sealed record Leaf(int X, int Y, int Z) : Point(X, Y);
public record Own(int X) { public virtual bool Equals(Own? o) => true; public override int GetHashCode() => 0; }
public static class P
{
    public static void Same() { var a = new Point(1, 2); var b = new Point(1, 2); Spec.Assert(a == b); }
    public static void Leaves() { var a = new Leaf(1, 2, 3); var b = new Leaf(1, 2, 3); var c = new Leaf(1, 2, 4); Spec.Assert(a == b); Spec.Assert(a != c); }
    public static void Kinds() { Point a = new Leaf(1, 2, 3); var b = new Point(1, 2); Spec.Assert(a != b); }
    public static void Implied(Point a, Point b) { if (a == b) { Spec.Assert(a.X == b.X && a.Y == b.Y); } }
    public static void Null(Point a, Point? b) { if (a == b) { Spec.Assert(b != null); } }
    public static void Self(Point a) { var b = a; Spec.Assert(a == b); }
    public static void FalseFields(Point a, Point b) { Spec.Requires(a.X == b.X && a.Y == b.Y); Spec.Assert(a == b); }
    public static void FalseReference() { var a = new Point(1, 2); var b = new Point(1, 2); Spec.Assert(a != b); }
    public static void OwnEquals(Own a, Own b) { if (a == b) { Spec.Assert(a.X == b.X); } }
}");
            foreach (var m in new[] { "P.Same", "P.Leaves", "P.Kinds", "P.Implied", "P.Null", "P.Self" })
                Assert.Empty(r.Errors(m));
            // (two whose known fields are equal may be of derived records that differ; two made alike are equal)
            foreach (var m in new[] { "P.FalseFields", "P.FalseReference" })
                Assert.Equal(new[] { "CSV1004" }, r.Errors(m));
            Assert.NotEmpty(r.Errors("P.OwnEquals"));
        }

        /// <summary>#145: Max and Min of dates and times, theirs in order.</summary>
        [Fact]
        public void MaxAndMin_OfDates()
        {
            var r = Verify(@"
public sealed class Row { public System.DateTime At { get; set; } public System.DateTime? Used { get; set; } }
public static class P
{
    public static void Last(List<Row> rows) { Spec.Requires(rows.Count > 0); var m = rows.Max(r => r.At); Spec.Assert(rows[0].At <= m); }
    public static void First(List<Row> rows) { Spec.Requires(rows.Count > 0); var m = rows.Min(r => r.At); Spec.Assert(m <= rows[0].At); }
    public static void Used(List<Row> rows) { var used = rows.Where(r => r.Used != null).ToList(); if (used.Count == 0) return; var m = used.Max(r => r.Used!.Value); Spec.Assert(used[0].Used!.Value <= m); }
    public static System.DateTime Empty(List<Row> rows) => rows.Max(r => r.At);
    public static void Null(List<Row> rows) { Spec.Requires(rows.Count > 0); var m = rows.Max(r => r.Used!.Value); }
    public static void False_(List<Row> rows) { Spec.Requires(rows.Count > 0); var m = rows.Max(r => r.At); Spec.Assert(rows[0].At == m); }
}");
            foreach (var m in new[] { "P.Last", "P.First", "P.Used" })
                Assert.Empty(r.Errors(m));
            Assert.Equal(new[] { "CSV1001" }, r.Errors("P.Empty"));
            Assert.Contains(r.Diagnostics, d => d.Id == "CSV1013" && d.Message.Contains("r.Used!.Value"));
            Assert.Equal(new[] { "CSV1004" }, r.Errors("P.False_"));
        }

        [Fact]
        public void CollectionExpressions()
        {
            var r = Verify(@"
public static class P
{
    public static string[] Empty() => [];
    public static IEnumerable<string> One(string s) => [s];
    public static IEnumerable<string> Or(IEnumerable<string>? e) => e ?? [];
    public static void Array() { int[] a = [3, 4]; Spec.Assert(a.Length == 2 && a[1] == 4); }
    public static void List() { List<int> a = [3, 4]; Spec.Assert(a.Count == 2 && a[1] == 4); }
    public static void Spread(int[] b) { int[] a = [..b, 4]; Spec.Assert(a.Length >= 1); }
    public static void FalseArray() { int[] a = [3, 4]; Spec.Assert(a[0] == 4); }
    public static void FalseList() { List<int> a = [3, 4]; Spec.Assert(a.Count == 3); }
    public static void FalseSpread(int[] b) { int[] a = [..b, 4]; Spec.Assert(a.Length == 1); }
    public static void FalseCell(int[] b) { int[] a = [..b, 4]; Spec.Assert(a[0] == 0); }
    public static int[] NullSpread(int[]? b) => [..b];
}
public class Holder { public Holder() { } public IEnumerable<string> Errors { get; protected set; } = []; }");
            foreach (var m in new[] { "P.Empty", "P.One", "P.Or", "P.Array", "P.List", "P.Spread", "Holder..ctor" })
                Assert.Empty(r.Errors(m));
            foreach (var m in new[] { "P.FalseArray", "P.FalseList", "P.FalseSpread", "P.FalseCell" })
                Assert.Equal(new[] { "CSV1004" }, r.Errors(m));
            Assert.Equal(new[] { "CSV1013" }, r.Errors("P.NullSpread"));
        }

        [Fact]
        public void TypeParameters_DefaultBoxedAndNew()
        {
            var r = Verify(@"
public class Box<T>(T? value) { public T? Value { get; } = value; public static Box<T> Empty() => new(default); public object? Get() => Value; }
public class A { public int S; }
public static class P
{
    public static T? D<T>() => default;
    public static T? N<T>() where T : class => default;
    public static T Make<T>() where T : class, new() => new T();
    public static T Any<T>() where T : new() => new T();
    public static void Use<T>(T t) where T : class, IDisposable { if (t != null) t.Dispose(); }
    public static int Unmodeled<T>(T t) where T : struct => 1;
    public static void False1() { int x = D<int>(); Spec.Assert(x == 1); }
    public static void False2<T>(A a) where T : class, new() { a.S = 1; var t = new T(); Spec.Assert(a.S == 1); }
    public static void False3<T>() where T : class, new() { var t = new T(); var u = new T(); Spec.Assert(t == u); }
    public static void False4(A a) { a.S = 1; var t = Make<A>(); Spec.Assert(a.S == 1); }
}");
            foreach (var m in new[] { "Box.Empty", "Box.Get", "P.D", "P.N", "P.Make", "P.Any", "P.Use" })
                Assert.Empty(r.Errors(m));
            foreach (var m in new[] { "P.False1", "P.False2", "P.False3", "P.False4" })
                Assert.Equal(new[] { "CSV1004" }, r.Errors(m));
            Assert.Contains("its type parameter T constrained to struct", r["P.Unmodeled"].Diagnostics.Single().Message);
        }

        [Fact]
        public void ConversionsTheProgramDeclares_AreCalls()
        {
            var r = Verify(@"
public class Meters
{
    public int V;
    public static implicit operator Meters(int v) => new Meters { V = v };
    public static implicit operator int(Meters m) => m.V;
    public static explicit operator string(Meters m) { Spec.Requires(m.V > 0); return ""x""; }
}
public class Cell { public int[] A = new int[2]; public static implicit operator int(Cell c) { Spec.Requires(c.A.Length > 0); c.A[0] = 9; return 1; } }
public static class P
{
    public static void Ok() { Meters m = new Meters { V = 5 }; int i = m; Spec.Assert(i == 5); }
    public static void False1() { Meters m = new Meters { V = 5 }; int i = m; Spec.Assert(i == 6); }
    public static void False2() { Meters m = 7; Spec.Assert(m.V == 8); }
    public static string Pre() { Meters m = new Meters { V = 0 }; return (string)m; }
    static int Use(Cell c) { Spec.Requires(c.A.Length > 0); return c; }
    public static void False3(Cell c) { Spec.Requires(c.A.Length > 0); c.A[0] = 1; int k = Use(c); Spec.Assert(c.A[0] == 1); }
}");
            Assert.Empty(r.Errors("P.Ok"));
            foreach (var m in new[] { "P.False1", "P.False2", "P.False3" })
                Assert.Equal(new[] { "CSV1004" }, r.Errors(m));
            Assert.Equal(new[] { "CSV1001" }, r.Errors("P.Pre"));
        }

        [Fact]
        public void AnAwaitedParameter_IsAsItsTypeSays()
        {
            var r = Verify(@"
public class A { public int S; }
public static class P
{
    public static async Task<int> F(Task<A> t) { var a = await t; return a.S; }
    public static async Task<int> G(Task<A?> t) { var a = await t; return a.S; }
}");
            Assert.Empty(r.Errors("P.F"));
            Assert.Equal(new[] { "CSV1013" }, r.Errors("P.G"));
        }

        [Fact]
        public void InterfacesDelegatesAndCollections_OfLibraryTypes()
        {
            var r = Verify(@"
public interface IOutbox<TId, TEvent> { TId Last(); void Owe(TId id, IReadOnlyList<TEvent> events); }
public sealed class Store(IOutbox<Guid, string> owed) { public void Stage(Guid id, IReadOnlyList<string> events) => owed.Owe(id, events); }
public class Pair<T> { public T V; public Pair(T v) { V = v; } }
public enum State { Open, Closed }
public class Provider : IServiceProvider { public object? GetService(Type t) => null; }
public class Mark : IFormattable { public string ToString(string? f, IFormatProvider? p) => """"; }
public static class P
{
    public static List<State?> Chased() => new List<State?> { State.Open };
    public static IReadOnlyDictionary<long, decimal> None() => new Dictionary<long, decimal>();
    public static DateTimeOffset At(DateTime utc) => new DateTimeOffset(utc, TimeSpan.Zero);
    public static IReadOnlyList<State> Parse(IReadOnlyList<string> names) => names.Select(Enum.Parse<State>).ToList();
    public static bool Any(IList<IFormattable> xs) => xs.Any(f => f is Mark m);
    public static async Task<int> Run(Func<IServiceProvider, IReadOnlyList<int>, Task<int>> f, Action<Exception>? g = null)
    {
        Spec.Requires(Spec.Total(f));
        return await f(new Provider(), new List<int> { 1 });
    }
    public static void Id(Guid a, Guid b) { var p = new Pair<Guid>(b); p.V = a; Spec.Assert(p.V == a); }
    public static void FalseId(Guid a, Guid b) { var p = new Pair<Guid>(b); p.V = a; Spec.Assert(p.V == b); }
    public static void FalseNull() { var l = new List<int?> { 3, null }; Spec.Assert(l[1] != null); }
    public static void FalseField() { var a = BitConverter.IsLittleEndian; Spec.Assert(a); }
}");
            foreach (var m in new[] { "Store.Stage", "P.Chased", "P.None", "P.At", "P.Parse", "P.Any", "P.Run", "P.Id" })
                Assert.Empty(r.Errors(m));
            foreach (var m in new[] { "P.FalseId", "P.FalseNull", "P.FalseField" })
                Assert.Equal(new[] { "CSV1004" }, r.Errors(m));
        }

        [Fact]
        public void TopLevelStatements_AreVerified()
        {
            var r = Harness.Verify(@"
int[] a = { 1, 2, 3 };
Console.WriteLine(a[2]);
if (args.Length > 0) Console.WriteLine(args[0]);
if (args.Length > 1) Console.WriteLine(a[args.Length]);
if (args.Length == 1) Half(3);
Spec.Assert(a[0] == 2);
static int Half(int x) { Spec.Requires(x % 2 == 0); return x / 2; }
public class C { public static int Bad(int[] a) => a[0]; }");
            Assert.Equal(new[] { "CSV1001", "CSV1003", "CSV1004" }, r.Errors("Program.Main").Distinct().OrderBy(x => x));
            Assert.NotEmpty(r.Errors("C.Bad"));
        }

        [Fact]
        public void AGuardClause_IsAPrecondition_WhereTheProgramsStubSaysSo()
        {
            var r = Harness.Verify(@"
#nullable enable
[ContractsFor(typeof(ArgumentException))]
public static class Guards
{
    public static void ThrowIfNullOrEmpty(string? argument, string? paramName)
    {
        Spec.Requires(argument != null && argument.Length > 0);
        Spec.Ensures(argument != null && argument.Length > 0);
        throw null!;
    }
}
public static class P
{
    public static int Bad(string? v) { ArgumentException.ThrowIfNullOrEmpty(v); return v.Length; }
    public static char Good(string? v) { Spec.Requires(v != null && v.Length > 0); ArgumentException.ThrowIfNullOrEmpty(v); return v[0]; }
}");
            Assert.Equal(new[] { "CSV1001" }, r.Errors("P.Bad"));
            Assert.Empty(r.Errors("P.Good"));
        }
    }
}
