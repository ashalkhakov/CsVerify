using System.Linq;
using Xunit;

namespace CsVerify.Tests
{
    /// <summary>
    /// Dafny's default frame: a member whose body a call doesn't choose (an interface's, an abstract or a virtual one)
    /// that gives no Spec.Modifies changes nothing. A call of it keeps what the caller knew, and each body that may
    /// answer the call is held to it (CSV1017). A setter stands for a field's write: its object.
    /// </summary>
    public class DefaultFrameTests
    {
        private const string Cell = "public sealed class Cell { public int X; } ";

        [Fact]
        public void AnInterfacesMember_WithNoModifies_ChangesNothing()
        {
            var r = Harness.Verify(Cell + @"
public interface IStep { void Step(); }
public sealed class Idle : IStep { public void Step() { } }
public sealed class Counting : IStep { private int _n; public void Step() { _n = 1; } }
public sealed class Reaching : IStep { private readonly Cell _c; public Reaching(Cell c) { _c = c; } public void Step() { _c.X = 1; } }
public sealed class Making : IStep { public void Step() { var c = new Cell(); c.X = 1; } }
public static class P
{
    public static void Use(IStep s, Cell k) { Spec.Requires(k.X == 5); s.Step(); Spec.Assert(k.X == 5); }
}");
            Assert.True(r.Errors("P.Use").Length == 0, r.Explain("P.Use"));
            Assert.True(r.Errors("Idle.Step").Length == 0, r.Explain("Idle.Step"));
            // (an object it makes is its own to write)
            Assert.True(r.Errors("Making.Step").Length == 0, r.Explain("Making.Step"));
            Assert.Equal(new[] { "CSV1017" }, r.Errors("Counting.Step"));
            Assert.Equal(new[] { "CSV1017" }, r.Errors("Reaching.Step"));
        }

        [Fact]
        public void AContractClass_SaysWhatItChanges()
        {
            var r = Harness.Verify(Cell + @"
public interface IStep { void Step(); }
[ContractClassFor(typeof(IStep))]
internal abstract class StepContract : IStep { public void Step() { Spec.Modifies(ObjSet.Of(this)); } }
public sealed class Counting : IStep { private int _n; public void Step() { _n = 1; } }
public sealed class Reaching : IStep { private readonly Cell _c; public Reaching(Cell c) { _c = c; } public void Step() { _c.X = 1; } }
public static class P
{
    public static void Use(IStep s, Cell k) { Spec.Requires(k.X == 5); s.Step(); Spec.Assert(k.X == 5); }
}");
            Assert.True(r.Errors("Counting.Step").Length == 0, r.Explain("Counting.Step"));
            Assert.Equal(new[] { "CSV1017" }, r.Errors("Reaching.Step"));
            Assert.True(r.Errors("P.Use").Length == 0, r.Explain("P.Use"));
        }

        [Fact]
        public void AVirtualOrAbstractMember_TheSame()
        {
            var r = Harness.Verify(@"
public abstract class Shape { public int Drawn; public abstract void Draw(); public virtual void Reset() { } }
public sealed class Dot : Shape { public override void Draw() { } public override void Reset() { Drawn = 0; } }
public sealed class Line : Shape { public override void Draw() { Drawn = 1; } }
public class Open { public int N; public virtual void Bump() { N = 1; } }
public class Said { public int N; public virtual void Bump() { Spec.Modifies(ObjSet.Of(this)); N = 1; } }
public sealed class More : Said { public int M; public override void Bump() { M = 1; } }
public class Wide : Shape { public override void Draw() { Spec.Modifies(ObjSet.Of(this)); Drawn = 1; } }
public static class P
{
    public static void Use(Shape s, Open o) { Spec.Requires(o.N == 5); s.Draw(); s.Reset(); Spec.Assert(o.N == 5); }
}");
            Assert.True(r.Errors("P.Use").Length == 0, r.Explain("P.Use"));
            Assert.True(r.Errors("Dot.Draw").Length == 0, r.Explain("Dot.Draw"));
            Assert.Equal(new[] { "CSV1017" }, r.Errors("Dot.Reset"));
            Assert.Equal(new[] { "CSV1017" }, r.Errors("Line.Draw"));
            // a virtual member's own body is held to it too
            Assert.Equal(new[] { "CSV1017" }, r.Errors("Open.Bump"));
            Assert.True(r.Errors("Said.Bump").Length == 0, r.Explain("Said.Bump"));
            Assert.True(r.Errors("More.Bump").Length == 0, r.Explain("More.Bump"));
            // an override may not say more than its base does
            Assert.Equal(new[] { "CSV1018" }, r.Errors("Wide.Draw"));
        }

        [Fact]
        public void ASetter_ChangesItsObject()
        {
            var r = Harness.Verify(Cell + @"
public interface INamed { int Rank { get; set; } }
public sealed class Person : INamed { public int Rank { get; set; } }
public sealed class Proxy : INamed { private readonly Cell _c; public Proxy(Cell c) { _c = c; } public int Rank { get => _c.X; set { _c.X = value; } } }
public static class P
{
    public static void Use(INamed n, Person p) { Spec.Requires(p.Rank == 5 && (object)n != p); n.Rank = 1; var seen = n.Rank; Spec.Assert(p.Rank == 5); }
    public static void Same(INamed n, Person p) { Spec.Requires(p.Rank == 5); n.Rank = 1; Spec.Assert(p.Rank == 5); }
}");
            Assert.True(r.Errors("P.Use").Length == 0, r.Explain("P.Use"));
            Assert.Equal(new[] { "CSV1004" }, r.Errors("P.Same"));
            Assert.Equal(new[] { "CSV1017" }, r.Errors("Proxy.set_Rank"));
        }

        [Fact]
        public void AMemberOfTheLibrarys_IsAsItsStubSays()
        {
            // (IDisposable.Dispose has no contract of the program's: an implementation's frame is its code's)
            var r = Harness.Verify(@"
using System;
public sealed class Res : IDisposable { private bool _done; public void Dispose() { _done = true; } }
public class Held : IDisposable { private bool _done; public virtual void Dispose() { _done = true; } }");
            Assert.True(r.Errors("Res.Dispose").Length == 0, r.Explain("Res.Dispose"));
            Assert.True(r.Errors("Held.Dispose").Length == 0, r.Explain("Held.Dispose"));
        }

        [Fact]
        public void AnInheritedImplementation_KeepsTheInterfacesContract()
        {
            // (Mine implements ISource by a member of a class that doesn't name it)
            var r = Harness.Verify(@"
public interface ISource { int Next(); void Rest(); }
[ContractClassFor(typeof(ISource))] internal abstract class SourceContract : ISource
{
    public int Next() { Spec.Ensures<int>(r => r >= 0); return 0; }
    public void Rest() { }
}
public class Good { public int N; public int Next() { return 1; } public void Rest() { } }
public class Bad { public int N; public int Next() { return -1; } public void Rest() { N = 5; } }
public class Alone { public int N; public int Next() { return -1; } public void Rest() { N = 5; } }
public sealed class GoodSource : Good, ISource { }
public sealed class BadSource : Bad, ISource { }
public static class C { static void F(ISource s, Good g) { Spec.Requires(g.N == 1); s.Rest(); var n = s.Next(); Spec.Assert(g.N == 1 && n >= 0); } }");
            foreach (var m in new[] { "Good.Next", "Good.Rest", "Alone.Next", "Alone.Rest", "C.F" })
                Assert.True(r.Errors(m).Length == 0, r.Explain(m));
            Assert.Contains("CSV1002", r.Errors("Bad.Next"));
            Assert.Contains("CSV1017", r.Errors("Bad.Rest"));
        }

        [Theory]
        [InlineData("return -1;")]
        [InlineData("Spec.Ensures<int>(r => r >= 0); return -1;")]
        public void AnInterfacesOwnBody_IsNoImplementationOfItself(string body)
        {
            // (C has no Next of its own: the interface's answers the call; J's answers it for D, and implements it)
            var r = Harness.Verify("public interface I { int Next() { " + body + " } } public interface J : I { int I.Next() { return -1; } } public sealed class C : I { } public sealed class D : J { } " +
                                   "public static class U { static void F(I i) { Spec.Requires(i != null); var n = i.Next(); Spec.Assert(n >= 0); } }");
            Assert.Contains(r.Diagnostics, d => d.IsError);
            Assert.DoesNotContain(r.Diagnostics, d => d.Id == "CSV1999");
        }

        [Fact]
        public void AnInheritedImplementation_OfAPureMember_IsAFunctionToo()
        {
            var r = Harness.Verify(@"
public interface ISize { [Pure] int Size(); }
public class Counts { public int N; public int Size() { N = 5; return N; } }
public sealed class Counted : Counts, ISize { }
public static class C { static void F(Counted c) { Spec.Requires(c.N == 1); ISize s = c; var a = s.Size(); Spec.Assert(c.N == 1); } }");
            Assert.Contains(r.Diagnostics, d => d.IsError);
        }

    }
}
