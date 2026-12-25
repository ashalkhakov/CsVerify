using System.Linq;
using Xunit;

namespace CsVerify.Tests
{
    /// <summary>
    /// A generic method of an interface, or a virtual one: a call is checked and known by its contract, and each
    /// implementation is held to it, whatever it calls its type parameter. And Max and Min of nullable values.
    /// </summary>
    public class GenericVirtualTests
    {
        private static readonly System.Lazy<CsVerify.Verifier.VerificationResult> Run = new(() => Harness.Verify(@"#nullable enable
using System;
using System.Collections.Generic;
using System.Linq;
using System.Threading.Tasks;
using CsVerify;
public interface IPicker { T Pick<T>(T a, T b, bool first); int Count<T>(List<T> xs); T? None<T>(T x) where T : class; }
[ContractClassFor(typeof(IPicker))]
internal abstract class PickerContract : IPicker
{
    public T Pick<T>(T a, T b, bool first) { Spec.Ensures<T>(r => !first || Equals(r, a)); return a; }
    public int Count<T>(List<T> xs) { Spec.Requires(xs != null); Spec.Requires(xs.Count > 0); Spec.Ensures<int>(r => r == xs.Count); return 0; }
    public T? None<T>(T x) where T : class { Spec.Ensures<T?>(r => r == x || r == null); return null; }
}
public sealed class Good : IPicker
{
    public U Pick<U>(U a, U b, bool first) => first ? a : b;
    public int Count<U>(List<U> xs) => xs.Count;
    public U? None<U>(U x) where U : class => x;
}
public sealed class Bad : IPicker
{
    public U Pick<U>(U a, U b, bool first) => b;
    public int Count<U>(List<U> xs) => xs.Count - 1;
    public U? None<U>(U x) where U : class => throw new InvalidOperationException();
}
public static class Uses
{
    public static int A(IPicker p) { var r = p.Pick(1, 2, true); Spec.Assert(r == 1); return r; }
    public static int B(IPicker p) { var r = p.Pick(1, 2, false); Spec.Assert(r == 1); return r; }
    public static int C(IPicker p, List<string> xs) { Spec.Requires(xs.Count > 0); var n = p.Count(xs); Spec.Assert(n == xs.Count); return n; }
    public static int D(IPicker p, List<string> xs) => p.Count(xs);
    public static string? G(IPicker p) { var r = p.None(""a""); Spec.Assert(r != null); return r; }
}
public class Animal { public virtual T Echo<T>(T x) { Spec.Ensures<T>(r => Equals(r, x)); return x; } }
public class Parrot : Animal { public override T Echo<T>(T x) => x; }
public class Mute : Animal { public override T Echo<T>(T x) => default!; }
public static class Zoo { public static int H(Animal a) { var r = a.Echo(3); Spec.Assert(r == 3); return r; } public static int I(Animal a) { var r = a.Echo(3); Spec.Assert(r == 4); return r; } }

public sealed record Done(string Name);
public interface IRunner { Task<T> Plain<T>(T x); T Sync<T>(T x); T Run<T>(Func<T> f); Task<T> RunLater<T>(Func<Task<T>> f); }
public sealed class NullRunner : IRunner
{
    public Task<T> Plain<T>(T x) => Task.FromResult<T>(default!);
    public T Sync<T>(T x) => default!;
    public T Run<T>(Func<T> f) => default!;
    public async Task<T> RunLater<T>(Func<Task<T>> f) { await Task.Yield(); return default!; }
}
public sealed class Calls : IRunner
{
    public Task<T> Plain<T>(T x) => Task.FromResult(x);
    public T Sync<T>(T x) => x;
    public T Run<T>(Func<T> f) => f();
    public async Task<T> RunLater<T>(Func<Task<T>> f) => await f();
}
public static class Runs
{
    public static async Task<int> A(IRunner r) { var d = await r.Plain(new Done(""a"")); return d.Name.Length; }
    public static int B(IRunner r) { var d = r.Sync(new Done(""a"")); return d.Name.Length; }
    public static int D(IRunner r) { var d = r.Run(() => new Done(""a"")); return d.Name.Length; }
    public static async Task<int> E(IRunner r) { var d = await r.RunLater(async () => { await Task.Yield(); return new Done(""a""); }); return d.Name.Length; }
    public static async Task<int> F(NullRunner r) { var d = await r.RunLater(async () => { await Task.Yield(); return new Done(""a""); }); return d.Name.Length; }
    public static int G(IRunner r) { int n = 1; r.Run(() => { n = 2; return 0; }); Spec.Assert(n == 1); return n; }
}

public static class M
{
    public static int? A(int[] xs) { Spec.Requires(xs.Length > 0); var m = xs.Max(x => (int?)x); Spec.Assert(m != null && m.Value >= xs[0]); return m; }
    public static int? B(int[] xs) { Spec.Requires(xs.Length == 0); var m = xs.Max(x => (int?)x); Spec.Assert(m == null); return m; }
    public static int? C(int?[] xs) { Spec.Requires(xs.Length == 2 && xs[0] == null && xs[1] == 3); var m = xs.Max(); Spec.Assert(m == 3); return m; }
    public static DateTime? D(DateTime?[] xs) { Spec.Requires(xs.Length == 1); var m = xs.Min(); Spec.Assert(m == xs[0]); return m; }
    public static int? BadA(int[] xs) { var m = xs.Max(x => (int?)x); Spec.Assert(m != null); return m; }
    public static int? BadB(int?[] xs) { Spec.Requires(xs.Length > 0); var m = xs.Max(); Spec.Assert(m != null); return m; }
    public static int? BadC(int?[] xs) { Spec.Requires(xs.Length == 1); var m = xs.Max(); Spec.Assert(m == null); return m; }
    public static int? BadD(int?[] xs) { Spec.Requires(xs.Length == 2 && xs[0] == 1 && xs[1] == 3); var m = xs.Min(); Spec.Assert(m == 3); return m; }
    public static int BadE(int?[] xs) { Spec.Requires(xs.Length == 2 && xs[0] == 1 && xs[1] == null); xs.Max(); Spec.Assert(false); return 0; }
}
"));

        [Theory]
        [InlineData("Good.Pick")]
        [InlineData("Good.Count")]
        [InlineData("Good.None")]
        [InlineData("Uses.A")]
        [InlineData("Uses.C")]
        [InlineData("Parrot.Echo")]
        [InlineData("Zoo.H")]
        [InlineData("NullRunner.Plain")]
        [InlineData("Calls.Sync")]
        [InlineData("M.A")]
        [InlineData("M.B")]
        [InlineData("M.C")]
        [InlineData("M.D")]
        public void WhatTheContractSays_IsProved(string method)
        {
            Assert.True(Run.Value.Errors(method).Length == 0, Run.Value.Explain(method));
        }

        [Theory]
        [InlineData("Bad.Pick", "CSV1002")]
        [InlineData("Bad.Count", "CSV1002")]
        [InlineData("Uses.B", "CSV1004")]
        [InlineData("Uses.D", "CSV1001")]
        [InlineData("Uses.G", "CSV1004")]
        [InlineData("Mute.Echo", "CSV1002")]
        [InlineData("Zoo.I", "CSV1004")]
        [InlineData("Runs.A", "CSV1013")]
        [InlineData("Runs.B", "CSV1013")]
        [InlineData("Runs.D", "CSV1013")]
        [InlineData("Runs.E", "CSV1013")]
        [InlineData("Runs.F", "CSV1013")]
        [InlineData("Runs.G", "CSV1004")]
        [InlineData("M.BadA", "CSV1004")]
        [InlineData("M.BadB", "CSV1004")]
        [InlineData("M.BadC", "CSV1004")]
        [InlineData("M.BadD", "CSV1004")]
        [InlineData("M.BadE", "CSV1004")]
        public void WhatItDoesNotSay_IsReported(string method, string id)
        {
            Assert.Equal(new[] { id }, Run.Value.Errors(method).Distinct());
        }
    }
}
