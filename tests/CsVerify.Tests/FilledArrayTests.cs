using Xunit;

namespace CsVerify.Tests
{
    /// <summary>
    /// An array whose elements' type isn't nullable may hold nulls (new T[n]); one a method returns holds none where
    /// each of its returns proves so, which its callers then know.
    /// </summary>
    public class FilledArrayTests
    {
        private static readonly System.Lazy<CsVerify.Verifier.VerificationResult> Run = new(() => Harness.Verify(@"#nullable enable
using System.Collections.Generic; using System.Linq;
public abstract record Ev; public sealed record E1(int N) : Ev; public sealed record E2(string S) : Ev;
public sealed class Decided { public static Decided Accept(params Ev[] events) { return new Decided(); } }
public sealed class Actor
{
    private bool _on;
    private Ev[] Wrapped(Ev first) => _on ? new[] { first, new E1(2) } : new[] { first };
    private Ev[] Holes(int n) { Spec.Requires(n >= 0); return new Ev[n]; }
    private Ev[] Half(Ev e, bool b) { if (b) return new Ev[] { e }; return new Ev[3]; }
    private IReadOnlyList<Ev> Listed(int[] xs) => xs.Select(x => (Ev)new E1(x)).ToList();
    public Decided Good(Ev e) => Decided.Accept(Wrapped(e));
    public Decided Joined(Ev e, int[] xs) => Decided.Accept(new Ev[] { e }.Concat(Listed(xs)).ToArray());
    public Decided BadHoles() => Decided.Accept(Holes(2));
    public Decided BadHalf(Ev e, bool b) => Decided.Accept(Half(e, b));
    public Decided BadNull() => Decided.Accept(new Ev[] { null! }.Concat(new Ev[] { new E1(1) }).ToArray());
    public Decided BadLater(Ev e) { var a = Wrapped(e); if (a.Length > 0) a[0] = null!; return Decided.Accept(a); }
    public Decided BadConcat(Ev e) => Decided.Accept(new Ev[] { e }.Concat(Holes(1)).ToArray());
}
"));

        [Theory]
        [InlineData("Actor.Good")]
        [InlineData("Actor.Joined")]
        public void AnArrayReturned_HoldsWhatEachReturnProves(string method)
        {
            Assert.True(Run.Value.Errors(method).Length == 0, Run.Value.Explain(method));
        }

        [Theory]
        [InlineData("Actor.BadHoles")]
        [InlineData("Actor.BadHalf")]
        [InlineData("Actor.BadNull")]
        [InlineData("Actor.BadLater")]
        [InlineData("Actor.BadConcat")]
        public void OneThatMayHoldNull_IsReported(string method)
        {
            Assert.Equal(new[] { "CSV1014" }, Run.Value.Errors(method));
        }
    }
}
