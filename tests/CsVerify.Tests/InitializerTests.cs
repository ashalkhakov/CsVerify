using System.Linq;
using Xunit;

namespace CsVerify.Tests
{
    /// <summary>
    /// What a class's initializers do, wherever they run: in a constructor written, one nobody wrote (static or not), a
    /// primary one. Each is checked as code is (#160); and what a call is given is, though the call uses none of it (#153).
    /// </summary>
    public class InitializerTests
    {
        [Fact]
        public void InitializersNobodyWroteAConstructorFor_AreChecked()
        {
            var r = Harness.Verify(@"
public static class Settings
{
    private static int Div(int a, int b) { Spec.Requires(b != 0); return a / b; }
    public static readonly int Ratio = Div(1, 0);
}
public class Options { public int First = (new int[0])[0]; }
public class Primary(int d) { public int Q { get; } = 10 / d; }
public class Below(int d) : Primary(d / (d - d)) { }
public class Reader(string s, int[] a) : System.IO.StringReader(s + a[0]) { }
public class Text(string s) : System.IO.StringReader(s) { }
public struct Table { public static int Last = (new int[2])[2]; }
public class Branches { public static int[] A = { 1 }; public int V = A.Length > 0 ? A[0] : A[3]; }
public class Written { public int First = (new int[1])[1]; public Written() { } }
public class Fine { public static readonly int[] T = { 1, 2, 3 }; public static int Third = T[2]; public int N = 10 / 2; }", overflow: false);
            Assert.Equal(new[] { "CSV1001" }, r.Errors("Settings..cctor"));
            Assert.Equal(new[] { "CSV1003" }, r.Errors("Options..ctor"));
            Assert.Equal(new[] { "CSV1009" }, r.Errors("Primary..ctor"));
            Assert.Contains("CSV1009", r.Errors("Below..ctor"));
            // (a library's base: what it is given is checked, what it does isn't the program's)
            Assert.Contains("CSV1003", r.Errors("Reader..ctor"));
            Assert.Empty(r.Errors("Text..ctor"));
            Assert.Equal(new[] { "CSV1003" }, r.Errors("Table..cctor"));
            Assert.Contains("CSV1003", r.Errors("Branches..ctor"));
            Assert.Equal(new[] { "CSV1003" }, r.Errors("Written..ctor"));
            Assert.Empty(r.Errors("Fine..cctor"));
        }

        [Fact]
        public void AStaticReadonlyArray_HasItsInitializersLength()
        {
            var r = Harness.Verify(@"
public static class P
{
    private static readonly int[] T = { 1, 2, 3 };
    private static readonly int[] U = Make();
    private static int[] Make() => new int[3];
    public static int Third() => T[2];
    public static int Fourth() => T[3];
    public static int Unknown() => U[2];
}");
            Assert.Empty(r.Errors("Third"));
            Assert.Equal(new[] { "CSV1003" }, r.Errors("Fourth"));
            Assert.Equal(new[] { "CSV1003" }, r.Errors("Unknown"));
        }

        [Fact]
        public void AnInitializerThatMakesItsOwnClass_Ends()
        {
            var r = Harness.Verify(@"
public class Node { public Node Next = new Node(); }
public class A { public B Other = new B(); }
public class B { public A Other = new A(); }
public static class P { public static void F() { var n = new Node(); Spec.Assert(n.Next == null); } }");
            Assert.Equal(new[] { "CSV1004" }, r.Errors("P.F"));
        }

        [Fact]
        public void WhatACallIsGiven_IsChecked_ThoughNothingUsesIt()
        {
            var r = Harness.Verify(@"
public class E : Exception { public E(string m) : base(m) { } }
public class F : Exception { public F(int[] a) : base(""at "" + a[7]) { } }
public static class P
{
    public static void Line(int[] a) { Console.WriteLine(a[5]); }
    public static void Hole(int[] a) { Console.WriteLine($""{a[5]}""); }
    public static void Format(int d) { Console.WriteLine(""{0} {1}"", 1, 10 / d); }
    
#nullable enable
    public static void Null(string? s) { Console.WriteLine(s.Length); }
#nullable disable
    public static void Discard(int[] a) { _ = a[5]; }
    public static void Thrown(int[] a) { throw new E(""x"" + a[5]); }
    public static void Guard(int[] a) { ArgumentOutOfRangeException.ThrowIfNegative(a[5]); }
    public static void Fine(int[] a) { Spec.Requires(a != null && a.Length > 5); Console.WriteLine(a[5]); _ = a[0]; }
}", overflow: false);
            foreach (var m in new[] { "P.Line", "P.Hole", "P.Discard", "P.Thrown", "P.Guard" })
                Assert.Contains("CSV1003", r.Errors(m));
            Assert.Contains("CSV1003", r.Errors("F..ctor"));
            Assert.Contains("CSV1009", r.Errors("P.Format"));
            Assert.Contains("CSV1013", r.Errors("P.Null"));
            Assert.Empty(r.Errors("P.Fine"));
        }

        [Fact]
        public void ALocksInvariant_IsProvedOnceTheConstructorHasRun()
        {
            var r = Harness.Verify(@"
public class Late
{
    private readonly object _gate = new object();
    [GuardedBy(nameof(_gate))] private int _n = 0;
    [LockInvariant(nameof(_gate)), Pure] private bool Valid() => _n == 1;
    public Late() { _n = 1; }
}
public class Never
{
    private readonly object _gate = new object();
    [GuardedBy(nameof(_gate))] private int _n = 2;
    [LockInvariant(nameof(_gate)), Pure] private bool Valid() => _n == 1;
}");
            Assert.Empty(r.Errors("Late..ctor"));
            Assert.Equal(new[] { "CSV1024" }, r.Errors("Never..ctor"));
        }

        [Fact]
        public void WhatALibraryConstructorRuns_IsJudgedByWhatItIsGiven()
        {
            // (a set made of another in a static initializer: it runs no code of the program's; of elements whose Equals changes something, it does)
            var r = Harness.Verify(@"using System.Collections.Generic;
public enum K { A, B, C }
public static class Quiet
{
    public static readonly IReadOnlySet<K> One = new HashSet<K> { K.A, K.B };
    public static readonly HashSet<K> All = new HashSet<K>(One) { K.C };
}
public static class Log { public static int N; }
public sealed class Loud { public override bool Equals(object o) { Log.N = 1; return true; } public override int GetHashCode() => 1; }
public static class Runs
{
    public static readonly HashSet<Loud> Some = new HashSet<Loud>(new Loud[] { new Loud(), new Loud() });
}");
            Assert.DoesNotContain(r.Methods, m => m.Name.Contains("Quiet") && m.Diagnostics.Any(d => d.IsError));
            Assert.Contains(r.Methods, m => m.Name.Contains("Runs") && m.Diagnostics.Any(d => d.Id == "CSV1040"));
        }

        [Fact]
        public void APartialClass_IsInitializedOnce()
        {
            // (its declarations are several, its static constructor and its implicit one each one procedure)
            var r = Harness.Verify(@"
public sealed record Price(int Pence) { [Pure, Invariant] private bool Positive() => Pence > 0; public static Price Of(int p) { Spec.Requires(p > 0); return new Price(p); } }
public sealed partial class Shop { public static readonly Price Least = Price.Of(100); }
public sealed partial class Shop { public static readonly int[] Sizes = new[] { 1, 2 }; }
public sealed partial class Shop { private readonly Price _own = Price.Of(5); }
public sealed partial class Broken { public static readonly Price Least = Price.Of(0); }
public sealed partial class Broken { public static readonly int Other = 3; }");
            foreach (var m in new[] { "Shop..cctor", "Shop..ctor" })
            {
                Assert.True(r.Errors(m).Length == 0, r.Explain(m));
                Assert.Single(r.Methods, x => x.Name == m);
            }
            Assert.Equal(new[] { "CSV1001" }, r.Errors("Broken..cctor"));
        }
    }
}
