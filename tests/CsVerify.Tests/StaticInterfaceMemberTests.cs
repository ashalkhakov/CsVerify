using System.Linq;
using CsVerify.Verifier;
using Xunit;

namespace CsVerify.Tests
{
    /// <summary>
    /// Interfaces with static abstract members: a class that implements one is verified as it is without it, its static
    /// methods by their own contracts; a use of the member through a type parameter, which may run any implementation,
    /// leaves the method that has it not verified (CSV1902), and is never taken for a known one.
    /// </summary>
    public class StaticInterfaceMemberTests
    {
        private const string Results = @"
#nullable enable
public interface IFactory<TSelf> where TSelf : IFactory<TSelf> { static abstract TSelf Error(string m); }
public class Result<T> : IFactory<Result<T>>
{
    public int Status; public string? Message; public T? Value;
    public Result() { }
    public static Result<T> Success(T value) { Spec.Ensures<Result<T>>(r => r != null && r.Status == 0); return new Result<T> { Value = value }; }
    public static Result<T> Error(string m) { Spec.Ensures<Result<T>>(r => r != null && r.Status == 1 && r.Message == m); return new Result<T> { Status = 1, Message = m }; }
    public static Result<T> Wrong(string m) { Spec.Ensures<Result<T>>(r => r.Status == 2); return new Result<T> { Status = 1, Message = m }; }
    [Pure] public bool IsOk() { Spec.Ensures<bool>(r => r == (Status == 0)); return Status == 0; }
    public bool IsWrong() { Spec.Ensures<bool>(r => r == (Status == 1)); return Status == 0; }
}
public class Result : Result<Result>, IFactory<Result>
{
    public Result() { }
    public new static Result Error(string m) { Spec.Ensures<Result>(r => r != null && r.Status == 3); return new Result { Status = 3, Message = m }; }
}
";

        private static void Verified(VerificationResult r, params string[] methods)
        {
            foreach (var m in methods)
            {
                Assert.True(r[m].Verified, r.Explain(m));
            }
        }

        private static void Refused(VerificationResult r, string method, string why)
        {
            Assert.Equal(new[] { "CSV1902" }, r.Errors(method));
            Assert.Contains(r[method].Diagnostics, d => d.Id == "CSV1902" && d.Message.Contains(why));
        }

        [Fact]
        public void AClassThatImplementsOne_IsVerified_ByItsOwnContracts()
        {
            var r = Harness.Verify(Results + @"
public static class P
{
    public static void OfT() { var x = Result<int>.Error(""a""); Spec.Assert(x.Status == 1); Spec.Assert(!x.IsOk()); }
    public static void OfDerived() { var x = Result.Error(""a""); Spec.Assert(x.Status == 3); }
    public static void Mixed() { var x = Result.Error(""a""); Spec.Assert(x.Status == 1); }
    public static void Guessed() { var x = Result<int>.Error(""a""); Spec.Assert(x.Status == 0); }
    public static int Read(Result<int> x) { Spec.Requires(x != null); Spec.Ensures<int>(s => s == x.Status); return x.Status; }
}");
            Verified(r, "Result.Success", "Result.IsOk", "P.OfT", "P.OfDerived", "P.Read");
            Assert.Equal(2, r.Methods.Count(m => m.Name == "Result.Error" && m.Verified));
            Assert.Equal(new[] { "CSV1002" }, r.Errors("Result.Wrong"));
            Assert.Equal(new[] { "CSV1002" }, r.Errors("Result.IsWrong"));
            Assert.Equal(new[] { "CSV1004" }, r.Errors("P.Mixed"));
            Assert.Equal(new[] { "CSV1004" }, r.Errors("P.Guessed"));
        }

        [Fact]
        public void AUseThroughATypeParameter_IsRefused_WhateverItsForm()
        {
            var r = Harness.Verify(@"
#nullable enable
public interface INum<T> where T : INum<T>
{
    static abstract T Make(int n);
    static abstract int Zero();
    static abstract int Size { get; set; }
    static abstract T operator +(T a, T b);
    static abstract T operator -(T a);
    static abstract T operator ++(T a);
    static abstract implicit operator int(T a);
    int Get();
}
public sealed class N : INum<N>
{
    public int V;
    public N() { }
    public static N Make(int n) { Spec.Ensures<N>(r => r != null && r.V == n); return new N { V = n }; }
    public static int Zero() => 0;
    public static int Size { get; set; }
    public static N operator +(N a, N b) { Spec.Requires(a != null && b != null); Spec.Ensures<N>(r => r != null); return new N { V = 1 }; }
    public static N operator -(N a) => a;
    public static N operator ++(N a) => a;
    public static implicit operator int(N a) => 0;
    public int Get() => 1;
}
public static class G
{
    public static T Call<T>() where T : INum<T> => T.Make(1);
    public static int Reads<T>() where T : INum<T> { return T.Size; }
    public static void Writes<T>() where T : INum<T> { T.Size = 1; }
    public static T Adds<T>(T a) where T : INum<T> { return a + a; }
    public static T AddsTo<T>(T a) where T : INum<T> { a += a; return a; }
    public static T Negates<T>(T a) where T : INum<T> { return -a; }
    public static T Bumps<T>(T a) where T : INum<T> { a++; return a; }
    public static int Converts<T>(T a) where T : INum<T> { int i = a; return i; }
    public static Func<int> Group<T>() where T : INum<T> { return T.Zero; }
    public static Func<int> Lambda<T>() where T : INum<T> { return () => T.Zero(); }
    public static bool Named<T>() where T : INum<T> { Spec.Ensures<bool>(r => r); var s = nameof(T.Make); return true; }
    public static int Instance<T>(T a) where T : INum<T> { Spec.Requires(a != null); return a.Get(); }
    public static void Known() { var n = N.Make(4); Spec.Assert(n.V == 4); }
}");
            foreach (var m in new[] { "Call", "Reads", "Writes", "Adds", "AddsTo", "Negates", "Bumps", "Converts", "Group", "Lambda" })
            {
                Refused(r, "G." + m, "a static interface member, through a type parameter");
            }
            Verified(r, "G.Named", "G.Instance", "G.Known", "N.Make");
        }

        [Fact]
        public void ACallerOfARefusedMethod_KnowsNothingOfWhichImplementationRan()
        {
            var r = Harness.Verify(@"
#nullable enable
public interface IStep<T> where T : IStep<T> { static abstract void Go(); [Pure] static abstract int Size(); }
public sealed class A : IStep<A> { public A() { } public static int Count; public static void Go() { Spec.Modifies(ObjSet.Empty); Count = 1; } [Pure] public static int Size() => 1; }
public sealed class B : IStep<B> { public B() { } public static void Go() { } [Pure] public static int Size() => 2; }
public static class G
{
    public static void Run<T>() where T : IStep<T> { T.Go(); }
    public static void Through<T>() where T : IStep<T> { Run<T>(); }
    [Pure] public static int SizeOf<T>() where T : IStep<T> => T.Size();
    [Pure] public static int Twice<T>() where T : IStep<T> => SizeOf<T>() + 1;
    public static void Kept() { A.Count = 0; Run<A>(); Spec.Assert(A.Count == 0); }
    public static void KeptThrough() { A.Count = 0; Through<A>(); Spec.Assert(A.Count == 0); }
    public static void Same() { Spec.Assert(SizeOf<A>() == SizeOf<B>()); }
    public static void SameTwice() { var a = Twice<A>(); var b = Twice<B>(); Spec.Assert(a == b); }
    public static int InAContract<T>(int n) where T : IStep<T> { Spec.Requires(n > T.Size()); return n; }
    public static void CallsIt() { var n = InAContract<B>(0); }
}");
            Refused(r, "G.Run", "IStep.Go, a static interface member");
            Refused(r, "G.SizeOf", "IStep.Size, a static interface member");
            Refused(r, "G.InAContract", "IStep.Size, a static interface member");
            foreach (var m in new[] { "Kept", "KeptThrough", "Same", "SameTwice", "Twice", "CallsIt" })
            {
                Assert.False(r["G." + m].Verified, m);
            }
        }

        [Fact]
        public void AStaticMembersContract_IsNotReliedOn_AndItsImplementationsSaySo()
        {
            var r = Harness.Verify(@"
#nullable enable
public interface IMake<T> where T : IMake<T> { static abstract int Make(int n); static abstract int Plain(int n); int Get(); }
[ContractClassFor(typeof(IMake<>))]
internal abstract class MakeContract<T> : IMake<T> where T : IMake<T>
{
    public static int Make(int n) { Spec.Requires(n > 0); Spec.Ensures<int>(r => r > 0); return default; }
    public static int Plain(int n) { return default; }
    public int Get() { Spec.Ensures<int>(r => r > 0); return default; }
}
public sealed class M : IMake<M>
{
    public M() { }
    public static int Make(int n) { return -1; }
    public static int Plain(int n) { Spec.Ensures<int>(r => r == n); return n; }
    public int Get() => 1;
}
public sealed class Bad : IMake<Bad>
{
    public Bad() { }
    static int IMake<Bad>.Make(int n) { return -1; }
    static int IMake<Bad>.Plain(int n) { Spec.Ensures<int>(r => r == n); return n + 0; }
    public int Get() => 0;
}
public static class G
{
    public static int Use<T>() where T : IMake<T> { Spec.Ensures<int>(r => r > 0); return T.Make(1); }
    public static void OfM() { var n = M.Make(1); Spec.Assert(n > 0); }
}");
            Refused(r, "M.Make", "it implements IMake.Make, a static interface member with a contract");
            Refused(r, "G.Use", "through a type parameter");
            Assert.Equal(new[] { "CSV1004" }, r.Errors("G.OfM"));
            Verified(r, "M.Plain", "M.Get");
            // (an instance member's contract is kept to as before, CSV1002)
            Assert.Equal(new[] { "CSV1002" }, r.Errors("Bad.Get"));
            Assert.Contains(r.Diagnostics, d => d.Id == "CSV1902" && d.Message.Contains("Bad.") && d.Message.Contains("IMake.Make"));
            Assert.True(r.Methods.Single(m => m.Name.StartsWith("Bad.") && m.Name.EndsWith("Plain")).Verified);
        }

        [Fact]
        public void AnInitializerThatUsesOne_IsRefused()
        {
            var r = Harness.Verify(@"
#nullable enable
public interface IMake<T> where T : IMake<T> { static abstract T Make(); }
public sealed class Box<T> where T : IMake<T> { public T Held = T.Make(); }
public sealed class Primary<T>(int n) where T : IMake<T> { public T Held = T.Make(); public int N = n; }
");
            Refused(r, "Box..ctor", "through a type parameter");
            Refused(r, "Primary..ctor", "through a type parameter");
        }

        [Fact]
        public void ALibraryInterfacesStaticMember_IsRefusedToo()
        {
            var r = Harness.VerifyWithLibrary("namespace Lib { public interface IStep { static abstract void Go(); } }", @"
#nullable enable
public sealed class A : Lib.IStep { public A() { } public static int Count; public static void Go() { Count = 1; } public int One() { Spec.Ensures<int>(r => r == 1); return 1; } }
public static class G
{
    public static void Run<T>() where T : Lib.IStep { T.Go(); }
    public static void Kept() { A.Count = 0; Run<A>(); Spec.Assert(A.Count == 0); }
}");
            Refused(r, "G.Run", "IStep.Go, a static interface member");
            Assert.False(r["G.Kept"].Verified);
            Verified(r, "A.One", "A.Go");
        }
    }
}
