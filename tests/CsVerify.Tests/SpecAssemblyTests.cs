using System;
using System.IO;
using System.Linq;
using CsVerify.Analyzers;
using CsVerify.Verifier;
using Microsoft.CodeAnalysis;
using Microsoft.CodeAnalysis.CSharp;
using Xunit;

namespace CsVerify.Tests
{
    /// <summary>
    /// Spec assemblies (csverify spec): a library's public contracts, written as stubs from its sources, are what a
    /// program that references its assembly and the spec assembly is verified with.
    /// </summary>
    public class SpecAssemblyTests
    {
        /// <summary>A library built, its spec assembly written, and a program that references both verified.</summary>
        internal static (SpecAssemblyResult spec, VerificationResult program) Use(string library, string program, NullableContextOptions nullable = NullableContextOptions.Enable)
        {
            var name = "Lib" + Guid.NewGuid().ToString("N");
            var dir = Path.Combine(Path.GetTempPath(), "CsVerifySpec" + name);
            Directory.CreateDirectory(dir);
            try
            {
                var csverify = typeof(CsVerify.Spec).Assembly.Location;
                var dll = Path.Combine(dir, name + ".dll");
                var emitted = CSharpCompilation.Create(name, new[] { CSharpSyntaxTree.ParseText(library) }, Engine.FrameworkReferences().Append(MetadataReference.CreateFromFile(csverify)),
                    new CSharpCompilationOptions(OutputKind.DynamicallyLinkedLibrary, nullableContextOptions: nullable)).Emit(dll);
                Assert.True(emitted.Success, string.Join("\n", emitted.Diagnostics));
                var path = Path.Combine(dir, name + ".Spec.dll");
                var spec = Engine.WriteSpecAssembly(new[] { ("Library.cs", library) }, new VerifierOptions { AssemblyName = name, Nullable = nullable }, dll, csverify, path);
                Assert.True(spec.Errors.Count == 0, string.Join("\n", spec.Errors));
                if (program == null)
                {
                    return (spec, null);
                }
                var options = new VerifierOptions();
                options.References.Add(dll);
                options.References.Add(path);
                var result = Engine.VerifySources(new[] { ("Test.cs", "using System;\nusing System.Collections.Generic;\nusing CsVerify;\nusing CsVerify.Bcl;\n" + program) }, options);
                Assert.True(result.CompilationErrors.Count == 0, string.Join("\n", result.CompilationErrors) + "\n" + spec.Source);
                return (spec, result);
            }
            finally { try { Directory.Delete(dir, true); } catch (IOException) { } catch (UnauthorizedAccessException) { } }
        }

        private static void Check((SpecAssemblyResult spec, VerificationResult program) r, params (string method, string errors)[] expected)
        {
            var wrong = expected.Where(x => string.Join(",", r.program.Errors(x.method).Distinct()) != x.errors).Select(x => x.method + ": " + r.program.Explain(x.method)).ToList();
            Assert.True(wrong.Count == 0, string.Join("\n", wrong) + "\n" + r.spec.Source + "\n" + string.Join("\n", r.spec.LeftOut));
        }

        /// <summary>A frame by type (ObjSet.Any) goes with the library; one of a type its users can't name isn't taken for none.</summary>
        [Fact]
        public void AFrameOfAType_IsInTheSpecAssembly()
        {
            var r = Use(@"using System.Collections.Generic;
using CsVerify;
namespace Acme
{
    public class Order { public int Total { get; set; } }
    public sealed class Client { public int Orders { get; set; } public Order? Last { get; set; } }
    internal sealed class Hidden : Order { }
    public static class Desk
    {
        private static readonly List<Hidden> all = new();
        public static void Settle(Client c) { Spec.Modifies(ObjSet.Any<Order>()); if (c.Last != null) c.Last.Total = 0; }
        public static void Count() { Spec.Modifies(ObjSet.Any<Hidden>()); foreach (var h in all) h.Total = 1; }
    }
}", @"
public static class P
{
    public static void ClientKept(Acme.Client c) { Spec.Requires(c.Orders == 3); Acme.Desk.Settle(c); Spec.Assert(c.Orders == 3); }
    public static void OrderForgotten(Acme.Client c, Acme.Order o) { Spec.Requires(o.Total == 3); Acme.Desk.Settle(c); Spec.Assert(o.Total == 3); }
    public static void Within(Acme.Client c) { Spec.Modifies(ObjSet.Any<Acme.Order>()); Acme.Desk.Settle(c); }
    public static void NotWithin(Acme.Client c) { Spec.Modifies(ObjSet.Of(c)); Acme.Desk.Settle(c); }
    public static void HiddenNotWithin(Acme.Client c) { Spec.Modifies(ObjSet.Of(c)); Acme.Desk.Count(); }
}");
            Check(r, ("P.ClientKept", ""), ("P.OrderForgotten", "CSV1004"), ("P.Within", ""), ("P.NotWithin", "CSV1017"), ("P.HiddenNotWithin", "CSV1017"));
        }

        [Fact]
        public void Guards_AreInTheSpecAssembly()
        {
            var r = Use(@"using System;
using CsVerify;
namespace Acme
{
    public static class Guarded
    {
        internal static void Check(string? s, int least) { ArgumentNullException.ThrowIfNull(s); if (s.Length < least) throw new ArgumentException(""s""); }
        public static void Named(string? s) { ArgumentException.ThrowIfNullOrWhiteSpace(s); }
        public static void Few(int n) { if (n is < 0 or > 9) throw new ArgumentOutOfRangeException(nameof(n)); ArgumentOutOfRangeException.ThrowIfEqual(n, 5); }
        public static void Long(string? s) { Check(s, 2); }
        public static int Asks(string? s, int n) { Spec.Requires(n > 0); _ = s ?? throw new ArgumentNullException(nameof(s)); return n; }
    }
    public class Made { public Made(string? s) { ArgumentNullException.ThrowIfNull(s); } }
    public class Prime(string? s) { private readonly string _s = s ?? throw new ArgumentNullException(nameof(s)); }
}", @"
public static class P
{
    public static void Good() { Acme.Guarded.Named(""a""); Acme.Guarded.Few(9); Acme.Guarded.Long(""ab""); Acme.Guarded.Asks("""", 1); new Acme.Made(""a""); new Acme.Prime(""a""); }
    public static void Named() { Acme.Guarded.Named("" ""); }
    public static void Few1() { Acme.Guarded.Few(10); }
    public static void Few2() { Acme.Guarded.Few(5); }
    public static void Long1() { Acme.Guarded.Long(""a""); }
    public static void Long2() { Acme.Guarded.Long(null); }
    public static void Asks1() { Acme.Guarded.Asks(null, 1); }
    public static void Asks2() { Acme.Guarded.Asks("""", 0); }
    public static void Made1() { new Acme.Made(null); }
    public static void Prime1() { new Acme.Prime(null); }
    public static void Caught() { try { Acme.Guarded.Named("" ""); } catch (ArgumentException) { } }
}");
            Check(r, ("P.Good", ""), ("P.Named", "CSV1001"), ("Few1", "CSV1001"), ("Few2", "CSV1001"), ("Long1", "CSV1001"), ("Long2", "CSV1001"), ("Asks1", "CSV1001"), ("Asks2", "CSV1001"),
                ("Made1", "CSV1001"), ("Prime1", "CSV1001"), ("P.Caught", ""));
            Assert.Contains("ThrowIfNullOrWhiteSpace", r.spec.Source);
        }

        [Fact]
        public void StaticMethods_AreCalledByTheirContracts()
        {
            var r = Use(@"using CsVerify;
namespace Acme
{
    public static class Ranges
    {
        private const int Most = 1000;
        public const int Least = -5;
        public enum Side { Low, High }
        // (a constant is its value, a function that isn't public its definition)
        private static bool Within(int x, int low, int high) => low <= x && x <= high;
        [Pure] public static bool Valid(int low, int high) => low <= high && high <= Most;
        public static int Clamp(int value, int low, int high)
        {
            Spec.Requires(Valid(low, high) && low >= Least);
            Spec.Ensures<int>(r => Within(r, low, high));
            return value < low ? low : value > high ? high : value;
        }
        public static int Pick(int low, int high, Side side)
        {
            Spec.Ensures<int>(r => side == Side.Low ? r == low : r == high);
            return side == Side.Low ? low : high;
        }
        public static int NoContract(int x) => x;
        internal static int Hidden(int x) { Spec.Requires(x > 0); return x; }
        public static bool TryHalf(int x, out int half) { half = 0; Spec.Ensures(!Spec.Result<bool>() || half * 2 == x); half = x / 2; return half * 2 == x; }
        public static int Fill(int[] a, int v)
        {
            Spec.Modifies(ObjSet.Of(a));
            Spec.Ensures<int>(r => Spec.Forall(0, a.Length, i => a[i] == v));
            for (int i = 0; i < a.Length; i++) { Spec.Invariant(0 <= i && i <= a.Length && Spec.Forall(0, i, j => a[j] == v)); a[i] = v; }
            return a.Length;
        }
    }
}", @"using Acme;
public static class C
{
    public static int Volume(int v) { Spec.Ensures<int>(r => 0 <= r && r <= 100); return Ranges.Clamp(v, 0, 100); }
    public static int BelowHundred(int v) { Spec.Ensures<int>(r => r < 100); return Ranges.Clamp(v, 0, 100); }
    public static int Swapped(int v) => Ranges.Clamp(v, 100, 0);
    public static int TooHigh(int v) => Ranges.Clamp(v, 0, 1001);
    public static int TooLow(int v) => Ranges.Clamp(v, -6, 0);
    public static int Given(int v, int a, int b) { Spec.Requires(Ranges.Valid(a, b) && a >= 0); return Ranges.Clamp(v, a, b); }
    public static void Picks() { Spec.Assert(Ranges.Pick(3, 4, Ranges.Side.High) == 4); }
    public static void PicksWrong() { var p = Ranges.Pick(3, 4, Ranges.Side.High); Spec.Assert(p == 3); }
    public static void PicksRight() { var p = Ranges.Pick(3, 4, Ranges.Side.High); Spec.Assert(p == 4); }
    public static void Half(int x) { if (Ranges.TryHalf(x, out var h)) Spec.Assert(h * 2 == x); }
    public static void HalfWrong(int x) { Ranges.TryHalf(x, out var h); Spec.Assert(h * 2 == x); }
    public static void Fills(int[] a, int[] b) { Spec.Requires(a != b && a.Length > 1 && b.Length > 0 && b[0] == 9); Ranges.Fill(a, 3); Spec.Assert(a[1] == 3 && b[0] == 9); }
    public static void FillsWrong(int[] a) { Spec.Requires(a.Length > 1 && a[1] == 9); Ranges.Fill(a, 3); Spec.Assert(a[1] == 9); }
    public static void NotFalse(int v) { Ranges.Clamp(v, 0, 1); Ranges.Pick(1, 2, Ranges.Side.Low); Spec.Assert(false); }
}");
            Check(r, ("Volume", ""), ("BelowHundred", "CSV1002"), ("Swapped", "CSV1001"), ("TooHigh", "CSV1001"), ("TooLow", "CSV1001"), ("Given", ""), ("PicksWrong", "CSV1004"),
                ("PicksRight", ""), ("Half", ""), ("HalfWrong", "CSV1004"), ("Fills", ""), ("FillsWrong", "CSV1004"), ("NotFalse", "CSV1004"));
            Assert.Empty(r.spec.LeftOut);
            Assert.DoesNotContain("Hidden(", r.spec.Source);
            // (no contract, and a header: what it writes)
            Assert.Single(r.spec.Source.Split('\n'), l => l.Contains("NoContract"));
            Assert.Contains("Acme.Ranges.Clamp(int, int, int)", r.program.Assumptions);
        }

        [Fact]
        public void ObjectsWithState_AreFollowed()
        {
            var r = Use(@"using System.Collections.Generic;
using CsVerify;
namespace Acme
{
    public class Counter
    {
        private int _steps;
        public int Value { get; private set; }
        public int Step { get; set; }
        public int Steps => _steps;
        public bool Fresh => _steps == 0;
        public int Double() => Value;
        public Counter(int start) { Spec.Requires(start >= 0); Spec.Ensures(Value == start && _steps == 0 && Step == 1); Value = start; Step = 1; }
        public void Add(int n)
        {
            Spec.Requires(n >= 0 && n < 1000 && Value < 1000 && _steps < 1000);
            Spec.Modifies(ObjSet.Of(this));
            Spec.Ensures(Value == Spec.Old(Value) + n && _steps == Spec.Old(_steps) + 1 && this.Step == Spec.Old(Step));
            Value += n; _steps++;
        }
        // (it says what is so after; what it changes, its header does)
        public void Clear() { Spec.Ensures(Value == 0); Value = 0; }
        public void Bump() { Value = 77; }
    }
    public class Log
    {
        private readonly List<int> _items = new List<int>();
        [Pure] public int Count => _items.Count;
        public void Add(int x)
        {
            Spec.Modifies(ObjSet.Of(this).Add(_items));
            Spec.Ensures(_items.Count == Spec.Old(_items.Count) + 1);
            _items.Add(x);
        }
    }
}", @"using Acme;
public static class C
{
    static void Made() { var c = new Counter(3); Spec.Assert(c.Value == 3 && c.Steps == 0 && c.Fresh); c.Add(2); Spec.Assert(c.Value == 5 && c.Steps == 1 && !c.Fresh); }
    static void MadeWrong() { var c = new Counter(3); c.Add(2); Spec.Assert(c.Value == 3); }
    static void Negative() { new Counter(-1); }
    static void AddsNegative(Counter c) { Spec.Requires(c.Value == 0 && c.Steps == 0); c.Add(-1); }
    static void Other(Counter c, Counter d) { Spec.Requires(c != d && c.Value == 1 && c.Steps == 1 && d.Value == 7); c.Add(1); Spec.Assert(d.Value == 7); }
    static void MaySame(Counter c, Counter d) { Spec.Requires(c.Value == 1 && c.Steps == 1 && d.Value == 1); c.Add(1); Spec.Assert(d.Value == 1); }
    static void Sets(Counter c) { Spec.Requires(c.Value == 1); c.Step = 4; Spec.Assert(c.Step == 4); }
    static void Unframed(Counter c) { Spec.Requires(c.Value == 1); c.Bump(); Spec.Assert(c.Value == 1); }
    static void Cleared(Counter c) { Spec.Requires(c.Value == 1); c.Clear(); Spec.Assert(c.Value == 1); }
    static void NotFalse(Counter c) { Spec.Requires(c.Value == 1 && c.Steps == 1); c.Add(1); c.Step = 3; var n = new Counter(1); Spec.Assert(false); }
    static void Framed(Counter c) { Spec.Requires(c.Value == 1 && c.Steps == 1); Spec.Modifies(ObjSet.Of(c)); c.Add(1); }
    static void OutsideFrame(Counter c, Counter d) { Spec.Requires(c.Value == 1 && c.Steps == 1); Spec.Modifies(ObjSet.Of(d)); c.Add(1); }
    static void Logs(Log l) { Spec.Requires(l.Count == 4); l.Add(9); Spec.Assert(l.Count == 5); }
    static void LogsWrong(Log l) { Spec.Requires(l.Count == 4); l.Add(9); Spec.Assert(l.Count == 4); }
}");
            Check(r, ("C.Made", ""), ("C.MadeWrong", "CSV1004"), ("C.Negative", "CSV1001"), ("C.AddsNegative", "CSV1001"), ("C.Other", ""), ("C.MaySame", "CSV1004"), ("C.Sets", ""),
                ("C.Unframed", "CSV1004"), ("C.Cleared", "CSV1004"), ("C.NotFalse", "CSV1004"), ("C.Framed", ""), ("C.OutsideFrame", "CSV1017"), ("C.Logs", ""), ("C.LogsWrong", "CSV1004"));
            Assert.Empty(r.spec.LeftOut);
        }

        [Fact]
        public void WhatAMemberMayChangeUnseen_IsNotSaid()
        {
            // (Registry.Reset() has no contract and is handed nothing: its header says what it changes. Of static state,
            // and of a function of an array's elements, nothing is said)
            var r = Use(@"using CsVerify;
namespace Acme
{
    public sealed class Cell { public int Value { get; internal set; } public int Other { get; internal set; } }
    public static class Registry
    {
        private static int s_count;
        private static readonly Cell s_cell = new Cell();
        public static Cell Shared => s_cell;
        public static int Count => s_count;
        [Pure] public static int Twice(int x) { Spec.Ensures<int>(r => r >= s_count || r <= s_count); return x; }
        public static void Reset() { s_cell.Value++; s_count++; }
        [Pure] public static int First(int[] a) { Spec.Requires(a.Length > 0); return a[0]; }
        [Pure] public static int Of(Cell c) => c.Other;
    }
}", @"using Acme;
public static class C
{
    static void Shared(Cell c) { Spec.Requires(c.Value == 1); Registry.Reset(); Spec.Assert(c.Value == 1); }
    static void Counts() { var n = Registry.Count; Registry.Reset(); var m = Registry.Count; Spec.Assert(n == m); }
    static void Element(int[] a) { Spec.Requires(a.Length > 0); var x = Registry.First(a); a[0] = x > 0 ? 0 : 1; var y = Registry.First(a); Spec.Assert(x == y); }
}");
            foreach (var m in new[] { "C.Shared", "C.Counts", "C.Element" })
                Assert.True(r.program.Errors(m).Length > 0, m + " is proved\n" + r.spec.Source);
            Assert.DoesNotContain(r.spec.Source.Split('\n'), l => l.Contains("get_Count") && !l.StartsWith("[assembly:"));
        }

        [Fact]
        public void AMemberChangesWhatItsLibrarySays()
        {
            // (a setter one property; a member without a contract the fields its code writes, whoever's they are; one that
            // runs code it is handed, anything, and the rest of the library's contracts stay)
            var r = Use(@"using System;
using CsVerify;
namespace Acme
{
    public sealed class Person { public string Name { get; set; } = """"; public int Age { get; set; } public void Birthday() { Age++; } }
    public sealed class Tally
    {
        private int _n;
        [Pure] public int Count => _n;
        public void Add() { Spec.Requires(_n < 100); Spec.Modifies(ObjSet.Of(this)); Spec.Ensures(_n == Spec.Old(_n) + 1); _n++; }
    }
    public static class Util { public static void Twice(Action a) { a(); a(); } public static int None(int x) { return x; } public static void Close(IDisposable d) { d.Dispose(); } }
}", @"using Acme;
public static class C
{
    static void Made() { var p = new Person { Name = ""a"", Age = 3 }; Spec.Assert(p.Name == ""a"" && p.Age == 3); }
    static void Set(Person p) { Spec.Requires(p.Name == ""a""); p.Age = 4; Spec.Assert(p.Name == ""a"" && p.Age == 4); }
    static void Uncontracted(Person p) { Spec.Requires(p.Name == ""a"" && p.Age == 1); p.Birthday(); Spec.Assert(p.Name == ""a""); }
    static void UncontractedWrong(Person p) { Spec.Requires(p.Name == ""a"" && p.Age == 1); p.Birthday(); Spec.Assert(p.Age == 1); }
    static void Other(Person p, Person q) { Spec.Requires(p.Age == 1); q.Age = 2; Spec.Assert(p.Age == 1); }
    static void Counted(Tally t) { Spec.Requires(t.Count < 50); var a = t.Count; t.Add(); var b = t.Count; Spec.Assert(b == a + 1); }
    static void CountedKept(Tally t, Person p) { var a = t.Count; p.Age = 2; Util.None(3); var b = t.Count; Spec.Assert(a == b); }
    static void Ran(Tally t, Action f) { Spec.Requires(Spec.Total(f)); var a = t.Count; Util.Twice(f); var b = t.Count; Spec.Assert(a == b); }
    static void Closed(Tally t, IDisposable d) { var a = t.Count; Util.Close(d); var b = t.Count; Spec.Assert(a == b); }
}");
            Check(r, ("C.Made", ""), ("C.Set", ""), ("C.Uncontracted", ""), ("C.UncontractedWrong", "CSV1004"), ("C.Other", "CSV1004"), ("C.Counted", ""), ("C.CountedKept", ""), ("C.Ran", "CSV1004"), ("C.Closed", "CSV1004"));
            Assert.Empty(r.spec.LeftOut);
        }

        [Fact]
        public void ARecordsConstructor_SetsItsProperties()
        {
            var r = Use(@"using CsVerify;
namespace Acme
{
    public sealed record Money(int Amount, string Currency);
    public record Open(int Amount);
    public sealed record Span(int Low, int High) { [Invariant] [Pure] private bool Ordered() => Low <= High; public int Width => High - Low; }
    public static class Ranges { public static int Of(Span r) { Spec.Ensures<int>(x => x == r.Low && x <= r.High); return r.Low; } }
}", @"using Acme;
public static class C
{
    static void Made() { var m = new Money(5, ""EUR""); Spec.Assert(m.Amount == 5 && m.Currency == ""EUR""); }
    static void MadeWrong() { var m = new Money(5, ""EUR""); Spec.Assert(m.Amount == 6); }
    static void MadeOpen() { var m = new Open(5); Spec.Assert(m.Amount == 5); }
    static void Kept(Money m, int[] a) { Spec.Requires(m.Amount == 5 && a.Length > 0); a[0] = 1; Spec.Assert(m.Amount == 5); }
    static void Ordered() { var r = new Span(1, 2); var x = Ranges.Of(r); Spec.Assert(x == 1); }
    static void NotOrdered() { var r = new Span(2, 1); }
    static void Known(Span r) { var a = r.Low; var b = r.High; Spec.Assert(a <= b); }
}");
            Check(r, ("C.Made", ""), ("C.MadeWrong", "CSV1004"), ("C.MadeOpen", ""), ("C.Kept", ""), ("C.Ordered", ""), ("C.NotOrdered", "CSV1001"), ("C.Known", ""));
        }

        [Fact]
        public void AnImplementation_IsHeldToTheFrameItsLibraryAssumes()
        {
            var r = Use(@"using CsVerify;
namespace Acme
{
    public interface ISource { int Next(); int Size { get; set; } }
    public interface IGiven<T> { T Next(); void Put(T x); }
    public abstract class Template { protected abstract void Hook(); public void Run() { Spec.Modifies(ObjSet.Empty); Spec.Ensures(true); Hook(); } }
}", @"using Acme;
public sealed class Good : ISource { public int N; public int Next() { return N; } public int Size { get { return N; } set { N = value; } } }
public sealed class Bad : ISource { public int N; public int Next() { N = 1; return N; } public int Size { get { N = 1; return N; } set { N = value; } } }
public sealed class GoodOf : IGiven<int> { public int N; public int Next() { return N; } public void Put(int x) { } }
public sealed class BadOf : IGiven<int> { public int N; public int Next() { return N; } public void Put(int x) { N = x; } }
public static class C
{
    static void Kept(ISource s, Good g) { Spec.Requires(g.N == 1); s.Next(); Spec.Assert(g.N == 1); }
}");
            Check(r, ("Good.Next", ""), ("Bad.Next", "CSV1017"), ("Good.set_Size", ""), ("Bad.get_Size", "CSV1017"), ("GoodOf.Next", ""), ("GoodOf.Put", ""), ("BadOf.Put", "CSV1017"), ("C.Kept", ""));
        }

        [Fact]
        public void AGenericInterfacesContract_IsInherited_AtItsTypeArguments()
        {
            var r = Use(@"using CsVerify;
namespace Acme
{
    public interface IConv<T> { int To(T t); T Same(T t); [Pure] int Size { get; } void Put(T t, int n); }
    [ContractClassFor(typeof(IConv<>))]
    internal abstract class ConvContract<T> : IConv<T>
    {
        public int To(T t) { Spec.Ensures<int>(r => r >= 0); return 0; }
        public T Same(T t) { Spec.Ensures<T>(r => Ghost.Of(r) == Ghost.Of(t)); return t; }
        [Pure] public int Size { get { Spec.Ensures<int>(r => r >= 0); return 0; } }
        public void Put(T t, int n) { Spec.Requires(n > 0); Spec.Modifies(ObjSet.Of(this)); }
    }
    public interface IKeyed<K> where K : class { K Key(K k); }
    [ContractClassFor(typeof(IKeyed<>))]
    internal abstract class KeyedContract<K> : IKeyed<K> where K : class { public K Key(K k) { Spec.Ensures<K>(r => r == k); return k; } }
}", @"
using Acme;
public sealed class Good : IConv<int> { private int _n; public int To(int t) => 1; public int Same(int t) => t; [Pure] public int Size => 3; public void Put(int t, int n) { _n = 10 / n; } }
public sealed class Bad : IConv<int> { public static int N; public int To(int t) => -1; public int Same(int t) { return t / 2; } [Pure] public int Size => -3; public void Put(int t, int n) { Spec.Requires(n > 1); } }
public sealed class Texts : IConv<string> { public int To(string t) => t.Length; public string Same(string t) => t; [Pure] public int Size => 0; public void Put(string t, int n) { } }
public sealed class BadTexts : IConv<string> { public int To(string t) => t.Length - 1; public string Same(string t) => ""x""; [Pure] public int Size => 0; public void Put(string t, int n) { } }
public sealed class Any<T> : IConv<T> { public int To(T t) => 0; public T Same(T t) => t; [Pure] public int Size => 0; public void Put(T t, int n) { } }
public sealed class BadAny<T> : IConv<T> { public T Other; public BadAny(T o) { Other = o; } public int To(T t) => 0; public T Same(T t) { return Other; } [Pure] public int Size => 0; public void Put(T t, int n) { } }
public sealed class Obj { }
public sealed class KO : IKeyed<Obj> { public Obj Key(Obj k) => k; }
public sealed class BadKO : IKeyed<Obj> { public Obj Key(Obj k) { return new Obj(); } }
public sealed class KS : IKeyed<string> { public string Key(string k) => k; }
public static class P
{
    public static void Use(IConv<int> c) { var n = c.To(3); Spec.Assert(n >= 0); var s = c.Same(5); Spec.Assert(s == 5); }
    public static void Wrong(IConv<int> c) { var n = c.To(3); Spec.Assert(n > 0); }
    public static void Class(Good g) { var n = g.To(3); Spec.Assert(n >= 0); }
}");
            Check(r, ("Good.To", ""), ("Good.Same", ""), ("Good.get_Size", ""), ("Good.Put", ""), ("Bad.To", "CSV1002"), ("Bad.Same", "CSV1002"), ("Bad.get_Size", "CSV1002"), ("Bad.Put", "CSV1018"),
                ("Texts.To", ""), ("Texts.Same", ""), ("Texts.Put", ""), ("BadTexts.To", "CSV1002"), ("BadTexts.Same", "CSV1002"), ("Any.To", ""), ("Any.Same", ""), ("BadAny.Same", "CSV1002"),
                ("KO.Key", ""), ("BadKO.Key", "CSV1002"), ("KS.Key", ""),
                ("P.Use", ""), ("P.Wrong", "CSV1004"), ("P.Class", ""));
        }

        [Fact]
        public void AClassOfALibrarys_IsDerivedFrom()
        {
            var r = Use(@"using CsVerify;
namespace Acme
{
    public abstract class Abs
    {
        private int _calls;
        public int Calls => _calls;
        public abstract int Get(int i);
        public abstract int Least { get; }
        public virtual int Twice(int i) { Spec.Requires(0 <= i && i < 1000); Spec.Ensures<int>(r => r >= i); return i * 2; }
        public int Both(int i) { Spec.Requires(i > 0); Spec.Modifies(ObjSet.Of(this)); Spec.Ensures<int>(r => r > 0); Spec.Ensures(Calls == 1); _calls = 1; return Get(i); }
        public virtual void Note() { }
    }
    [ContractClassFor(typeof(Abs))]
    internal abstract class AbsContract : Abs
    {
        public override int Get(int i) { Spec.Requires(i > 0); Spec.Ensures<int>(r => r > 0); return 1; }
        [Pure] public override int Least { get { Spec.Ensures<int>(r => r >= 0); return 0; } }
    }
    public abstract class Of<T> { public abstract T Next(T t); public abstract int Count(T t); }
    [ContractClassFor(typeof(Of<>))]
    internal abstract class OfContract<U> : Of<U>
    {
        public override U Next(U u) { Spec.Ensures<U>(r => Ghost.Of(r) == Ghost.Of(u)); return u; }
        public override int Count(U u) { Spec.Ensures<int>(r => r > 0); return 1; }
    }
    public class Plain { public Plain(int n) { Spec.Requires(n > 0); } public Plain() { } public virtual int V() { Spec.Ensures<int>(r => r >= 0); return 0; } }
}", @"
using Acme;
public sealed class Good : Abs { public int N; public override int Get(int i) { Spec.Assert(i > 0); return 3; } [Pure] public override int Least => 0; public override int Twice(int i) => i; }
public sealed class Bad : Abs { public int N; public override int Get(int i) => 0; [Pure] public override int Least => -1; public override int Twice(int i) => i - 1; public override void Note() { N = 1; } }
public sealed class More : Abs { public override int Get(int i) { Spec.Requires(i > 1); return i; } [Pure] public override int Least => 0; }
public sealed class Ints : Of<int> { public override int Next(int t) => t; public override int Count(int t) => 1; }
public sealed class BadInts : Of<int> { public override int Next(int t) { return t / 2; } public override int Count(int t) => 0; }
public class P1 : Plain { public override int V() => 1; }
public class P2 : Plain { public P2() : base(0) { } public override int V() => -1; }
public class P3 : P1 { public override int V() => -1; }
public static class P
{
    public static void Use(Abs a) { var n = a.Get(3); Spec.Assert(n > 0); }
    public static void Wrong(Abs a) { a.Get(0); }
    public static void Mine() { var g = new Good(); var n = g.Get(2); Spec.Assert(n > 0); var m = g.Both(1); Spec.Assert(m > 0 && g.Calls == 1); }
    public static void MineWrong() { var g = new Good(); g.Both(0); }
    public static void Kept(Abs a, Good g) { Spec.Requires(g.N == 1); a.Note(); Spec.Assert(g.N == 1); }
}");
            Check(r, ("Good.Get", ""), ("Good.get_Least", ""), ("Good.Twice", ""), ("Bad.Get", "CSV1002"), ("Bad.get_Least", "CSV1002"), ("Bad.Twice", "CSV1002"), ("Bad.Note", "CSV1017"), ("More.Get", "CSV1018"),
                ("Ints.Next", ""), ("Ints.Count", ""), ("BadInts.Next", "CSV1002"), ("BadInts.Count", "CSV1002"), ("P1.V", ""), ("P2.V", "CSV1002"), ("P3.V", "CSV1002"), ("P2..ctor", "CSV1001"),
                ("P.Use", ""), ("P.Wrong", "CSV1001"), ("P.Mine", ""), ("P.MineWrong", "CSV1001"), ("P.Kept", ""));
        }

        [Fact]
        public void ALibrarysBaseConstructor_MayRunAnOverride()
        {
            var r = Use(@"using System.Collections.Generic;
using CsVerify;
namespace Acme
{
    public class Calls { public Calls() { Hook(); } public virtual void Hook() { Spec.Modifies(ObjSet.Of(this)); } }
    public class Quiet { protected int _q; public int Open; public Quiet() { _q = 1; } public virtual int V() => 0; }
    public class Asks { public Asks(int n) { Spec.Requires(n > 0); } public Asks(int[] a) { a[0] = 1; } public virtual int V() => 0; }
    public class Guards { public Guards(string? s) { System.ArgumentNullException.ThrowIfNull(s); } }
}", @"
using Acme;
public class C1 : Calls { public int N = 1; public override void Hook() { Spec.Modifies(ObjSet.Of(this)); N = 5; } }
public class C2 : Calls { public int N; public C2() { Spec.Ensures(N == 0); } public override void Hook() { Spec.Modifies(ObjSet.Of(this)); N = 5; } }
public class Mid : Calls { public int N = 1; public Mid() { Spec.Ensures(N == 1); } }
public class Counts : Calls { public static int Made; public override void Hook() { Spec.Modifies(ObjSet.Of(this)); Made = 5; } }
public class Counts2 : Calls { public int K; public Counts2() { K = 1; } public override void Hook() { Spec.Modifies(ObjSet.Of(this)); Counts.Made = 5; } }
public class Low : Mid { public override void Hook() { Spec.Modifies(ObjSet.Of(this)); N = 5; } }
public class Low2 : Mid2 { public override void Hook() { Spec.Modifies(ObjSet.Of(this)); N = 5; } }
public class Mid2 : Calls { public int N = 1; }
public class Q1 : Quiet { public int N = 1; public override int V() => N; }
public class Q2 : Quiet { public int N; public Q2() { Spec.Ensures(N == 2); N = 2; } }
public class Q3 : Quiet { public int N = 3; public Q3(int n) { Spec.Ensures(N == 3); } }
public class Q4 : Quiet { public void Set() { _q = 4; } public int Read() { Open = 3; return Open; } }
public class Q5(int n) : Quiet { public int N = n; }
public class A1 : Asks { public A1() : base(0) { } }
public class A2 : Asks { public A2(int[] a) : base(a) { Spec.Requires(a.Length > 0 && a[0] == 7); Spec.Ensures(a[0] == 7); } }
public class A3() : Asks(0);
public class G1(string s) : Guards(s);
public class G2(string? s) : Guards(s);

public static class P
{
    public static void One() { var c = new C1(); Spec.Assert(c.N == 1); }
    public static void Two() { var c = new C2(); Spec.Assert(c.N == 0); }
    public static void Lower() { var c = new Low2(); Spec.Assert(c.N == 1); }
    static void Makes() { new Counts(); }
    static void Makes2() { new Counts2(); }
    public static void Helped() { Counts.Made = 0; Makes(); Spec.Assert(Counts.Made == 0); }
    public static void Helped2() { Counts.Made = 0; Makes2(); Spec.Assert(Counts.Made == 0); }
    public static void Elsewhere(C1 other) { other.N = 3; var c = new C1(); Spec.Assert(other.N == 3); }
    public static void Quiet1() { var q = new Q1(); Spec.Assert(q.N == 1); }
    public static void Quiet2() { var q = new Q2(); Spec.Assert(q.N == 2); }
    public static void Made(int[] a) { Spec.Requires(a.Length > 0 && a[0] == 7); new Asks(a); Spec.Assert(a[0] == 7); }
}");
            Check(r, ("C2..ctor", "CSV1002"), ("P.One", "CSV1004"), ("Mid..ctor", "CSV1002"), ("P.Lower", "CSV1004"), ("P.Elsewhere", "CSV1004"), ("P.Helped", "CSV1004"), ("P.Helped2", "CSV1004"), ("Q1.V", ""), ("Q2..ctor", ""), ("Q3..ctor", ""), ("A1..ctor", "CSV1001"), ("A2..ctor", "CSV1002"), ("A3..ctor", "CSV1001"),
                ("G1..ctor", ""), ("G2..ctor", ""), ("P.Quiet1", ""), ("P.Quiet2", ""), ("P.Made", "CSV1004"));
        }

        [Fact]
        public void AFunctionsValue_IsOfTheStateItReads()
        {
            // (each of these has a function whose value a call changes, seen by its stub's frame or not seen at all)
            var r = Use(@"using System.Collections.Generic;
using CsVerify;
namespace Acme
{
    internal sealed class Part { public int N; }
    public class Shape { [Pure] public virtual int Area() { Spec.Ensures<int>(r => r >= 0); return 0; } }
    public class Square : Shape
    {
        private readonly Part _part = new Part();
        public void Grow(int by) { Spec.Requires(by >= 0); Spec.Modifies(ObjSet.Of(this).Add(_part)); _part.N = by; }
        [Pure] public override int Area() { return _part.N < 0 ? 0 : _part.N; }
    }
    public class Tall { private int _h; public void Set(int h) { Spec.Requires(h >= 0); Spec.Modifies(ObjSet.Of(this)); _h = h; } [Pure] public virtual int Height() { return _h; } }
    public class Node { public int N { get; private set; } private Node? _peer; public void Touch() { if (_peer != null) _peer.N = 5; } }
    public class Log { private readonly List<int> _items = new List<int>(); [Pure] public int Count => _items.Count; public static readonly Log Main = new Log(); internal void Put() { _items.Add(1); } }
    public class Cells { private readonly int[] _c = new int[4]; public int[] All => _c; [Pure] public int First() => _c[0]; [Pure] public int Size() => _c.Length; }
    public static class Logs
    {
        public static void Put() { Log.Main.Put(); }
        [Pure] public static int CountOf(List<int> l) => l.Count;
        [Pure] public static bool Same(object? a, object? b) => a == b;
        public static int Local(int x) { var l = new List<int>(); l.Add(x); return l.Count; }
    }
}", @"using Acme;
public static class C
{
    static void Grown(Square s) { var a = s.Area(); s.Grow(3); var b = s.Area(); Spec.Assert(a == b); }
    static void Taller(Tall s) { var a = s.Height(); s.Set(3); var b = s.Height(); Spec.Assert(a == b); }
    static void Peer(Node a, Node b) { Spec.Requires(b.N == 1); a.Touch(); Spec.Assert(b.N == 1); }
    static void Put(Log l) { var a = l.Count; Logs.Put(); var b = l.Count; Spec.Assert(a == b); }
    static void CountOf(List<int> l) { var a = Logs.CountOf(l); l.Add(1); var b = Logs.CountOf(l); Spec.Assert(a == b); }
    static void NotFalse(List<int> l) { var a = Logs.CountOf(l); l.Add(1); var b = Logs.CountOf(l); Spec.Assert(false); }
    static void Cell(Cells s, int[] a) { Spec.Requires(a.Length == 4); var x = s.First(); a[0] = x == 1 ? 2 : 1; var y = s.First(); Spec.Assert(x == y); }
    static void Size(Cells s, int[] a) { Spec.Requires(a.Length == 4); var x = s.Size(); a[0] = 1; var y = s.Size(); Spec.Assert(x == y); }
    static void Same(object a) { Spec.Assert(Logs.Same(a, a)); }
}");
            foreach (var m in new[] { "C.Grown", "C.Taller", "C.Peer", "C.Put", "C.CountOf", "C.NotFalse", "C.Cell" })
                Assert.True(r.program.Errors(m).Length > 0, m + " is proved\n" + r.spec.Source);
            Check(r, ("C.Same", ""), ("C.Size", ""));
        }

        [Fact]
        public void AChangeTheCallDoesNotShow_IsNotDenied()
        {
            // (one class for each way a member without a contract changes an object its call doesn't show)
            var r = Use(@"using System;
using CsVerify;
namespace Acme
{
    public sealed class A { public int V { get; internal set; } public static readonly A One = new A(); }
    public sealed class B { public int V { get; internal set; } public static readonly B One = new B(); }
    public sealed class D { public int V { get; internal set; } public static readonly D One = new D(); }
    public sealed class E { public int V { get; internal set; } public static readonly E One = new E(); }
    public sealed class F { public int V { get; internal set; } public static readonly F One = new F(); }
    public sealed class G { public int V { get; internal set; } public void Raise() { V++; } }
    public sealed class Box<T> where T : notnull { private T _v; public Box(T v) { _v = v; } public T Value => _v; public void Put(T v) { _v = v; } }
    public sealed class Loud { public Loud() { E.One.V++; } }
    public static class Ops
    {
        public static void Any<T>(T x) { A.One.V++; }
        public static void Obj(object x) { B.One.V++; }
        public static void Null(D? d) { D.One.V++; }
        public static int Next { get { F.One.V++; return F.One.V; } }
        public static void Up(G g) { g.Raise(); }
    }
}", @"using Acme;
public static class C
{
    static void Generic(A a) { Spec.Requires(a.V == 1); Ops.Any(5); Spec.Assert(a.V == 1); }
    static void AsObject(B b) { Spec.Requires(b.V == 1); Ops.Obj(""x""); Spec.Assert(b.V == 1); }
    static void Null(D d) { Spec.Requires(d.V == 1); Ops.Null(null); Spec.Assert(d.V == 1); }
    static void Made(E e) { Spec.Requires(e.V == 1); var l = new Loud(); Spec.Assert(e.V == 1); }
    static void Read(F f) { Spec.Requires(f.V == 1); var n = Ops.Next; Spec.Assert(f.V == 1); }
    static void Raised(G g, G h) { Spec.Requires(g.V == 1); h.Raise(); Spec.Assert(g.V == 1); }
    static void Upped(G g, G h) { Spec.Requires(g.V == 1); Ops.Up(h); Spec.Assert(g.V == 1); }
    static void Put(Box<string> b) { var x = b.Value; b.Put(""y""); var y = b.Value; Spec.Assert(x == y); }
    static void Kept(G g) { Spec.Requires(g.V == 1); var n = Math.Max(1, 2); Spec.Assert(g.V == 1); }
}");
            foreach (var m in new[] { "C.Generic", "C.AsObject", "C.Null", "C.Made", "C.Read", "C.Raised", "C.Upped", "C.Put" })
                Assert.True(r.program.Errors(m).Length > 0, m + " is proved\n" + r.spec.Source);
            Check(r, ("C.Kept", ""));
        }

        [Fact]
        public void ADroppedFunctionCall_IsCheckedOfWhatItRequires()
        {
            var r = Harness.Verify(@"[ContractsFor(typeof(Version))] public static class V { [Pure] public static string ToString(Version @this, int fieldCount) { Spec.Requires(fieldCount >= 1); throw null!; } }
class C { void Good(Version v) { v.ToString(2); } void Bad(Version v) { v.ToString(0); } }");
            Assert.True(r.Errors("C.Good").Length == 0, r.Explain("C.Good"));
            Assert.Equal(new[] { "CSV1001" }, r.Errors("C.Bad"));
        }

        [Fact]
        public void InterfacesAndOverrides_GiveTheirContracts()
        {
            var r = Use(@"using CsVerify;
namespace Acme
{
    public interface IStore { int Take(int amount); int Left { get; } }
    [ContractClassFor(typeof(IStore))]
    internal abstract class StoreContract : IStore
    {
        public int Take(int wanted) { Spec.Requires(wanted > 0); Spec.Ensures<int>(r => 0 <= r && r <= wanted); return 0; }
        [Pure] public int Left { get { Spec.Ensures<int>(r => r >= 0); return 0; } }
    }
    public sealed class Endless : IStore
    {
        public int Take(int amount) => amount;
        public int Left => 1;
    }
    public abstract class Shape { [Pure] public virtual int Area() { Spec.Ensures<int>(r => r >= 0); return 0; } }
}", @"using Acme;
public sealed class Mine : IStore { public int Take(int amount) { Spec.Assert(amount > 0); return amount; } public int Left => 0; }
public sealed class Greedy : IStore { public int Take(int amount) => 1000; public int Left => 0; }
public static class C
{
    static void Takes(IStore s) { var n = s.Take(3); Spec.Assert(0 <= n && n <= 3); }
    static void TakesNone(IStore s) { s.Take(0); }
    static void OfAClass(Endless s) { var n = s.Take(3); Spec.Assert(n <= 3); }
    static void OfAClassNone(Endless s) { s.Take(0); }
    static void Area(Shape s) { Spec.Assert(s.Area() >= 0); }
    static void AreaWrong(Shape s) { Spec.Assert(s.Area() > 0); }
}");
            Check(r, ("C.Takes", ""), ("C.TakesNone", "CSV1001"), ("C.OfAClass", ""), ("C.OfAClassNone", "CSV1001"), ("C.Area", ""), ("C.AreaWrong", "CSV1004"),
                ("Mine.Take", ""), ("Greedy.Take", "CSV1002"));
        }

        [Fact]
        public void Generics_NullsFloatsAndAsync()
        {
            var r = Use(@"using System.Threading.Tasks;
using CsVerify;
namespace Acme
{
    public sealed class Box<T> where T : notnull
    {
        private T _value;
        public Box(T value) { Spec.Ensures(Has); _value = value; Has = true; }
        public T Value => _value;
        public bool Has { get; }
        public void Put(T value) { Spec.Modifies(ObjSet.Of(this)); _value = value; }
    }
    public sealed class Reading { public double Celsius { get; set; } public string? Note { get; set; } public string Name { get; set; } = """"; }
    public static class Names
    {
        public static string Pick(string? given, string other) { Spec.Ensures<string>(r => given == null || r == given); return given ?? other; }
        public static T Same<T>(T x) { Spec.Ensures<bool>(r => true); return x; }
        public static async Task<int> Later(int x) { Spec.Requires(x > 0); Spec.Ensures<int>(r => r == x); await Task.Yield(); return x; }
        public static void Check(int x) { Spec.EnsuresOnThrow<System.ArgumentException>(x < 0); Spec.Ensures(x >= 0); if (x < 0) throw new System.ArgumentException(); }
    }
}".Replace("Spec.Ensures<bool>(r => true); return x;", "Spec.Requires(true); return x;"), @"using Acme;
using System.Threading.Tasks;
public static class C
{
    static void SameValue(Box<string> b) { var x = b.Value; Spec.Assert(x == b.Value); }
    static void NaN(Reading r) { r.Celsius = double.NaN; Spec.Assert(false); }
    static void Read(Reading r) { r.Note = null; Spec.Assert(r.Note == null); }
    static int MayBeNull(Reading r) => r.Note.Length;
    static int NotNull(Reading r) => r.Name.Length;
    static void Picks(string s) { var p = Names.Pick(s, ""b""); Spec.Assert(p == s); }
    static int PicksLength(string? s) => Names.Pick(s, ""b"").Length;
    static async Task<int> Awaits() { Spec.Ensures<int>(r => r == 3); return await Names.Later(3); }
    static async Task<int> AwaitsNone() => await Names.Later(0);
    static void Checks(int x) { Names.Check(x); Spec.Assert(x >= 0); }
}");
            Check(r, ("C.SameValue", ""), ("C.NaN", "CSV1004"), ("C.Read", ""), ("C.MayBeNull", "CSV1013"), ("C.NotNull", ""), ("C.Picks", ""), ("C.PicksLength", ""),
                ("C.Awaits", ""), ("C.AwaitsNone", "CSV1001"), ("C.Checks", ""));
            Assert.Empty(r.spec.LeftOut);
        }

        [Fact]
        public void GenericClassesAndMethods_AreFollowed()
        {
            var r = Use(@"using System.Collections.Generic;
using CsVerify;
namespace Acme
{
    public sealed class Slot<T>
    {
        private T _value;
        private int _puts;
        private readonly List<T> _all = new List<T>();
        public int Limit { get; set; }
        public Slot(T value) { Spec.Ensures(Ghost.Of(_value) == Ghost.Of(value) && _puts == 0); _value = value; }
        [Pure] public T Get() => _value;
        public int Puts => _puts;
        public int All => _all.Count;
        public void Put(T value)
        {
            Spec.Requires(_puts < 1000);
            Spec.Modifies(ObjSet.Of(this));
            Spec.Ensures(Ghost.Of(_value) == Ghost.Of(value) && _puts == Spec.Old(_puts) + 1 && Limit == Spec.Old(Limit));
            _value = value; _puts++;
        }
        public void Reset() { _puts = 0; }
    }
    public sealed class Pair<K, V> { public K Key { get; } public V Value { get; } public Pair(K k, V v) { Spec.Ensures(Ghost.Of(Key) == Ghost.Of(k) && Ghost.Of(Value) == Ghost.Of(v)); Key = k; Value = v; } }
    public class Animal { public int Legs; }
    public static class Util
    {
        public static T Same<T>(T x) { Spec.Ensures<T>(r => Ghost.Of(r) == Ghost.Of(x)); return x; }
        public static T Pick<T>(bool first, T a, T b) where T : class { Spec.Ensures<T>(r => first ? r == a : r == b); return first ? a : b; }
        [Pure] public static bool Is<T>() => typeof(T) == typeof(int);
        [Pure] public static int Two<T>(T x) => 2;
        [Pure] public static bool Whole<T>(T x) => x is int;
        public static void Move<T>(Slot<T> from, Slot<T> to)
        {
            Spec.Requires(to.Puts < 1000 && from != to);
            Spec.Modifies(ObjSet.Of(to));
            Spec.Ensures(Ghost.Of(to.Get()) == Ghost.Of(from.Get()));
            to.Put(from.Get());
        }
        public static int Count<T>(T[] a) { Spec.Ensures<int>(r => r == a.Length); return a.Length; }
        private static Loose<int> s_last = new Loose<int>();
        public static void Keep(Loose<int> s) { s_last = s; }
        public static void Hidden() { s_last.N = 0; }
    }
    public sealed class Loose<T> { public int N { get; internal set; } public T? Of { get; set; } }
}", @"using Acme;
public static class C
{
    static void Puts(Slot<string> s) { Spec.Requires(s.Puts == 0); s.Put(""a""); s.Put(""b""); Spec.Assert(s.Get() == ""b"" && s.Puts == 2); }
    static void PutsWrong(Slot<string> s) { Spec.Requires(s.Puts == 0); s.Put(""a""); s.Put(""b""); Spec.Assert(s.Get() == ""a""); }
    static void PutsFalse(Slot<string> s) { Spec.Requires(s.Puts == 0); s.Put(""a""); Spec.Assert(false); }
    static void Numbers() { var s = new Slot<decimal>(1m); s.Put(2m); Spec.Assert(s.Get() == 2m && s.Puts == 1); }
    static void Tuples() { var s = new Slot<(int, string)>((1, ""a"")); var g = s.Get(); Spec.Assert(g.Item1 == 1); }
    static void NumbersWrong() { var s = new Slot<decimal>(1m); s.Put(2m); Spec.Assert(s.Get() == 1m); }
    static void TooMany(Slot<int> s) { s.Put(1); }
    static void Other(Slot<int> a, Slot<int> b) { Spec.Requires(a != b && a.Puts == 0 && b.Get() == 5); a.Put(1); Spec.Assert(b.Get() == 5); }
    static void OtherWrong(Slot<int> a, Slot<int> b) { Spec.Requires(a.Puts == 0 && b.Get() == 5); a.Put(1); Spec.Assert(b.Get() == 5); }
    static void Limits(Slot<int> a) { a.Limit = 3; Spec.Assert(a.Limit == 3); }
    static void LimitsWrong(Slot<int> a) { Spec.Requires(a.Limit == 1); a.Limit = 3; Spec.Assert(a.Limit == 1); }
    static void AfterReset(Slot<int> a) { Spec.Requires(a.Puts == 7); a.Reset(); Spec.Assert(a.Puts == 7); }
    static void AfterHidden(Loose<int> a) { Spec.Requires(a.N == 7); Util.Keep(a); Util.Hidden(); Spec.Assert(a.N == 7); }
    static void AllAfter(Slot<int> a) { Spec.Requires(a.All == 0 && a.Puts == 0); a.Put(1); Spec.Assert(a.All == 0); }
    static void Pairs() { var p = new Pair<int, string>(1, ""x""); Spec.Assert(p.Key == 1 && p.Value == ""x""); }
    static void PairsWrong() { var p = new Pair<int, string>(1, ""x""); Spec.Assert(p.Key == 2); }
    static void Sames() { var x = Util.Same(3); var y = Util.Same(""s""); Spec.Assert(x == 3 && y == ""s""); }
    static void SamesWrong() { var x = Util.Same(3.5m); Spec.Assert(x == 3m); }
    static void Picks(Animal a, Animal b) { var x = Util.Pick(true, a, b); Spec.Assert(x == a); }
    static void PicksWrong(Animal a, Animal b) { var x = Util.Pick(true, a, b); Spec.Assert(x == b); }
    static void Asks() { var a = Util.Is<int>(); var b = Util.Is<string>(); Spec.Assert(a == b); }
    static void Wholes() { var a = Util.Whole(1); var b = Util.Whole(""a""); Spec.Assert(a == b); }
    static void Moves(Slot<int> a, Slot<int> b) { Spec.Requires(a != b && b.Puts == 0 && a.Get() == 4); Util.Move(a, b); Spec.Assert(b.Get() == 4 && a.Get() == 4); }
    static void MovesWrong(Slot<int> a, Slot<int> b) { Spec.Requires(a != b && b.Puts == 0 && b.Get() == 4); Util.Move(a, b); Spec.Assert(b.Get() == 4); }
    static void Counts(decimal[] a) { var n = Util.Count(a); Spec.Assert(n == a.Length); }
    static void Within<U>(Slot<U> s, U u) { Spec.Requires(s.Puts == 0); s.Put(u); Spec.Assert(s.Puts == 1 && Ghost.Of(s.Get()) == Ghost.Of(u)); }
}");
            Check(r, ("C.Puts", ""), ("C.PutsWrong", "CSV1004"), ("C.PutsFalse", "CSV1004"), ("C.Numbers", ""), ("C.Tuples", ""), ("C.NumbersWrong", "CSV1004"), ("C.TooMany", "CSV1001"),
                ("C.Other", ""), ("C.OtherWrong", "CSV1004"), ("C.Limits", ""), ("C.LimitsWrong", "CSV1004"), ("C.AfterReset", "CSV1004"), ("C.AfterHidden", "CSV1004"), ("C.AllAfter", "CSV1004"),
                ("C.Pairs", ""), ("C.PairsWrong", "CSV1004"), ("C.Sames", ""), ("C.SamesWrong", "CSV1004"), ("C.Picks", ""), ("C.PicksWrong", "CSV1004"), ("C.Asks", "CSV1004"), ("C.Wholes", "CSV1004"),
                ("C.Moves", ""), ("C.MovesWrong", "CSV1004"), ("C.Counts", ""), ("C.Within", ""));
        }

        [Fact]
        public void Structs_AreValues()
        {
            var r = Use(@"using CsVerify;
namespace Acme
{
    public struct Point
    {
        private int _x;
        public int Y;
        public int Tag { get; set; }
        public Point(int x, int y) { Spec.Ensures(_x == x && Y == y && Tag == 0); _x = x; Y = y; Tag = 0; }
        public readonly int X => _x;
        [Pure] public int Sum() { Spec.Requires(_x < 1000 && _x > -1000 && Y < 1000 && Y > -1000); return _x + Y; }
        public void Move(int dx)
        {
            Spec.Requires(dx >= 0 && dx < 1000 && _x < 1000);
            Spec.Ensures(_x == Spec.Old(_x) + dx && Y == Spec.Old(Y));
            _x += dx;
        }
        public int Look() { Spec.Ensures(Spec.Result<int>() == _x); return _x; }
        public void Break() { _x = 9; }
        public readonly int Twice() { Spec.Requires(_x == 1); Spec.Ensures(Spec.Result<int>() == 2); return 2; }
    }
    public readonly record struct Id(int Value, string Name);
    [System.Runtime.InteropServices.StructLayout(System.Runtime.InteropServices.LayoutKind.Explicit)]
    public struct Both { [System.Runtime.InteropServices.FieldOffset(0)] private int _a; [System.Runtime.InteropServices.FieldOffset(0)] public int B; [field: System.Runtime.InteropServices.FieldOffset(0)] public int A { get; set; } }
    public struct Holder<T> { private T _held; public Holder(T t) { Spec.Ensures(Ghost.Of(_held) == Ghost.Of(t)); _held = t; } public readonly T Held => _held; public void Set(T t) { Spec.Ensures(Ghost.Of(_held) == Ghost.Of(t)); _held = t; } }
    public sealed class Owner { public Point At { get; set; } public void Go() { Spec.Modifies(ObjSet.Of(this)); Spec.Ensures(At.X == 5); At = new Point(5, 5); } }
    public static class Points { public static Point Make(int x) { Spec.Ensures<Point>(r => r.X == x); return new Point(x, 0); } }
}", @"using Acme;
public static class C
{
    static void Moves(Point p) { Spec.Requires(p.X == 1 && p.Y == 2); var q = p; q.Move(3); Spec.Assert(q.X == 4 && p.X == 1 && q.Y == 2); }
    static void MovesWrong(Point p) { Spec.Requires(p.X == 1); var q = p; q.Move(3); Spec.Assert(q.X == 1); }
    static void MovesFalse(Point p) { Spec.Requires(p.X == 1); p.Move(3); Spec.Assert(false); }
    static void MovesTag(Point p) { Spec.Requires(p.X == 1 && p.Tag == 7); p.Move(3); Spec.Assert(p.Tag == 7); }
    static void MovesFar(Point p) { p.Move(3); }
    static void Made() { var p = new Point(1, 2); Spec.Assert(p.X == 1 && p.Y == 2 && p.Tag == 0); }
    static void MadeWrong() { var p = new Point(1, 2); Spec.Assert(p.X == 2); }
    static void Tags(Point p) { Spec.Requires(p.X == 1 && p.Y == 2); p.Tag = 5; Spec.Assert(p.Tag == 5 && p.X == 1 && p.Y == 2); }
    static void TagsWrong(Point p) { Spec.Requires(p.Tag == 1); p.Tag = 5; Spec.Assert(p.Tag == 1); }
    static void Looks(Point p) { Spec.Requires(p.X == 1); var n = p.Look(); Spec.Assert(n == 1 && p.X == 1); }
    static void Breaks(Point p) { Spec.Requires(p.X == 1); p.Break(); Spec.Assert(p.X == 1); }
    static void Twices(Point p) { Spec.Requires(p.X == 1); Spec.Assert(p.Twice() == 2 || true); var t = p.Twice(); Spec.Assert(t == 2 && p.X == 1); }
    static void TwicesNot(Point p) { p.Twice(); }
    static void Sums() { var p = new Point(1, 2); Spec.Assert(p.Sum() == 3); }
    static void Overlap(Both b) { Spec.Requires(b.B == 1); b.A = 2; Spec.Assert(b.B == 1); }
    static void Ids() { var i = new Id(3, ""a""); Spec.Assert(i.Value == 3 && i.Name == ""a""); }
    static void IdsWrong() { var i = new Id(3, ""a""); Spec.Assert(i.Value == 4); }
    static void Holds() { var h = new Holder<string>(""a""); var g = h; h.Set(""b""); Spec.Assert(h.Held == ""b"" && g.Held == ""a""); }
    static void HoldsWrong() { var h = new Holder<int>(1); h.Set(2); Spec.Assert(h.Held == 1); }
    static void Goes(Owner o) { o.Go(); Spec.Assert(o.At.X == 5); }
    static void GoesWrong(Owner o) { Spec.Requires(o.At.X == 1); o.Go(); Spec.Assert(o.At.X == 1); }
    static void Factory() { var p = Points.Make(4); Spec.Assert(p.X == 4); }
    static void InList(System.Collections.Generic.List<Point> l) { Spec.Requires(l.Count == 1 && l[0].X == 1); var p = l[0]; p.Move(1); Spec.Assert(p.X == 2 && l[0].X == 1); }
}");
            Check(r, ("C.Moves", ""), ("C.MovesWrong", "CSV1004"), ("C.MovesFalse", "CSV1004"), ("C.MovesTag", "CSV1004"), ("C.MovesFar", "CSV1001"), ("C.Made", ""), ("C.MadeWrong", "CSV1004"),
                ("C.Tags", ""), ("C.TagsWrong", "CSV1004"), ("C.Looks", ""), ("C.Breaks", "CSV1902"), ("C.TwicesNot", "CSV1001"), ("C.Sums", ""), ("C.Overlap", "CSV1004"), ("C.Ids", ""), ("C.IdsWrong", "CSV1004"),
                ("C.Holds", ""), ("C.HoldsWrong", "CSV1004"), ("C.Goes", ""), ("C.GoesWrong", "CSV1004"), ("C.Factory", ""), ("C.InList", ""));
            Assert.Empty(r.spec.LeftOut);
        }

        [Fact]
        public void AContractThatCannotBeSaid_IsLeftOut_AndSaidToBe()
        {
            var r = Use(@"using CsVerify;
namespace Acme
{
    public struct Point { public int X; public int GetX() { Spec.Ensures(Spec.Result<int>() == X); return X; } }
    public static class M
    {
        private static int s_limit;
        [Pure] private static int Sum(int n) { Spec.Requires(n >= 0); Spec.Decreases(n); return n == 0 ? 0 : 1 + Sum(n - 1); }
        [Pure] public static int Count(int n) { Spec.Requires(n >= 0); Spec.Ensures<int>(r => r >= 0); Spec.Decreases(n); return n == 0 ? 0 : 1 + Count(n - 1); }
        [Pure, Opaque] public static int Secret(int n) => n * 7;
        public static int Limited(int x) { Spec.Requires(x < s_limit); return x; }
        public static int Partly(int x) { Spec.Requires(x >= 0); Spec.Ensures<int>(r => r == Sum(x)); Spec.Ensures<int>(r => r >= 0); return Sum(x); }
        public static void ByRef(ref int x) { Spec.Ensures(x == 0); x = 0; }
    }
}", @"using Acme;
public static class C
{
    static void Partly(int x) { Spec.Requires(x >= 0); var y = M.Partly(x); Spec.Assert(y >= 0); }
    static void PartlyBroken() { M.Partly(-1); }
    static void Counted() { Spec.Assert(M.Count(3) >= 0 && M.Count(3) == M.Count(3)); }
    static void Secret() { Spec.Assert(M.Secret(1) == 7); }
}");
            Check(r, ("C.Partly", ""), ("C.PartlyBroken", "CSV1001"), ("C.Counted", ""), ("C.Secret", "CSV1004"));
            Assert.Equal(new[] { "Limited", "Sum", "ByRef" }.OrderBy(x => x), new[] { "Limited", "Sum", "ByRef" }.Where(n => r.spec.LeftOut.Any(d => d.Message.Contains(n))).OrderBy(x => x));
            Assert.Equal(3, r.spec.LeftOut.Count);
            Assert.DoesNotContain("* 7", r.spec.Source);
            // (named only where the spec assembly says why a call of it is refused)
            Assert.DoesNotContain("s_limit", string.Join("\n", r.spec.Source.Split('\n').Where(l => !l.StartsWith("[assembly:"))));
        }

        [Fact]
        public void TheProgramsOwnStub_WinsOverTheLibrarys()
        {
            var r = Use(@"using CsVerify;
namespace Acme { public static class Guard { public static void Positive(int x) { Spec.Ensures(x > 0); if (x <= 0) throw new System.ArgumentException(); } } }", @"
[ContractsFor(typeof(Acme.Guard))]
public static class Guards { public static void Positive(int x) { Spec.Requires(x > 0); throw null!; } }
public static class C { static void Zero() { Acme.Guard.Positive(0); } }");
            Check(r, ("C.Zero", "CSV1001"));
        }

        [Fact]
        public void Analyzers_SeeASpecAssemblysFunctions()
        {
            // (from its metadata, as the IDE's compilation has it: a [Pure] stub makes the library's member one)
            var stubs = CSharpCompilation.Create("Acme.Spec", new[] { CSharpSyntaxTree.ParseText(@"[assembly: CsVerify.SpecAssembly(""Acme"")]
[CsVerify.ContractsFor(typeof(System.Version))] public static class VersionContracts { [CsVerify.Pure] public static int get_Major(System.Version @this) => throw null!; }") },
                Harness.References(), new CSharpCompilationOptions(OutputKind.DynamicallyLinkedLibrary));
            using var image = new MemoryStream();
            Assert.True(stubs.Emit(image).Success);
            var program = Harness.Compile("class C { }").AddReferences(MetadataReference.CreateFromImage(image.ToArray()));
            var major = program.GetTypeByMetadataName("System.Version").GetMembers("get_Major").OfType<IMethodSymbol>().Single();
            Assert.True(ContractStubs.For(program).IsPureMember(major));
            Assert.False(ContractStubs.For(Harness.Compile("class C { }")).IsPureMember(major));
        }
    }
}
