using System.Linq;
using Xunit;

namespace CsVerify.Tests
{
    /// <summary>
    /// A field that is not nullable, set to null while its object is being made (= null!): an error only where the object
    /// is handed over, or the constructor returns, with the field still null, as one not set yet is.
    /// </summary>
    public class ConstructorNullTests
    {
        private static readonly System.Lazy<CsVerify.Verifier.VerificationResult> Run = new(() => Harness.Verify(@"#nullable enable
public sealed class Note
{
    public Note(string text) { Text = text; }
    public string Text { get; private set; } = null!;
}
public sealed class Later
{
    public Later(string[] xs)
    {
        Spec.Requires(Spec.Forall(0, xs.Length, i => xs[i] != null) && xs.Length > 0);
        Text = null!;
        Text = xs[0];
        for (int i = 0; i < xs.Length; i++) { Text = xs[i]; }
    }
    public string Text { get; private set; }
}
public sealed class Throws
{
    public Throws(string? text) { Text = text!; if (text == null) { throw new System.ArgumentNullException(nameof(text)); } }
    public string Text { get; }
}
public sealed class Unset
{
    private Unset() { }
    public string Text { get; private set; } = null!;
}
public sealed class Arrow
{
    private Arrow() => Text = null!;
    public string Text { get; private set; }
}
public sealed class Branches
{
    public Branches(bool b) { if (b) { return; } Text = ""x""; }
    public string Text { get; private set; } = null!;
}
public sealed class Cleared
{
    public Cleared(string text) { Text = text; Text = null!; }
    public string Text { get; private set; }
}
public sealed class ReadFirst
{
    public ReadFirst(string text) { N = Text.Length; Text = text; }
    public string Text { get; private set; } = null!;
    public int N;
}
public sealed class Leaks
{
    public Leaks(string text) { N = Len(this); Text = text; }
    public static int Len(Leaks l) => l.Text.Length;
    public string Text { get; private set; } = null!;
    public int N;
}
public sealed class ClearedOnceHanded
{
    public ClearedOnceHanded(string text) { Text = text; Len(this); Text = null!; Text = text; }
    public static int Len(ClearedOnceHanded l) => l.Text.Length;
    public string Text { get; private set; } = null!;
}
public sealed class Sum { public Sum(int n) { N = n; } public int N { get; } public Sum Plus(Sum o) => new Sum(o.N); }
public sealed class Totals
{
    public Totals(Sum[] xs)
    {
        Spec.Requires(Spec.Forall(0, xs.Length, i => xs[i] != null));
        Total = new Sum(0);
        foreach (var x in xs) { Total = Total.Plus(x); }
    }
    public Sum Total { get; private set; }
}
public sealed class ClearedInALoop
{
    public ClearedInALoop(int n) { Text = ""a""; for (int i = 0; i < n; i++) { Text = null!; } }
    public string Text { get; private set; }
}
public sealed class SetOnlyInALoop
{
    public SetOnlyInALoop(int n) { Text = null!; for (int i = 0; i < n; i++) { Text = ""a""; } }
    public string Text { get; private set; }
}
public class Root { public string Name = """"; }
public sealed class Derived : Root { public Derived() { Name = null!; } }
public sealed class Needed
{
    public Needed() { Text = null!; }
    public required string Text { get; set; }
}"));

        [Theory]
        [InlineData("Note..ctor")]
        [InlineData("Later..ctor")]
        [InlineData("Throws..ctor")]
        [InlineData("Totals..ctor")]
        public void SetBeforeItReturns_IsProved(string method)
        {
            Assert.True(Run.Value.Errors(method).Length == 0, Run.Value.Explain(method));
        }

        [Theory]
        [InlineData("Unset..ctor", "CSV1014")]
        [InlineData("Arrow..ctor", "CSV1014")]
        [InlineData("Branches..ctor", "CSV1014")]
        [InlineData("Cleared..ctor", "CSV1014")]
        [InlineData("ReadFirst..ctor", "CSV1013")]
        [InlineData("Leaks..ctor", "CSV1015")]
        [InlineData("ClearedOnceHanded..ctor", "CSV1014")]
        [InlineData("Derived..ctor", "CSV1014")]
        [InlineData("Needed..ctor", "CSV1014")]
        [InlineData("ClearedInALoop..ctor", "CSV1014")]
        [InlineData("SetOnlyInALoop..ctor", "CSV1014")]
        public void StillNullWhereItIsSeen_IsReported(string method, string id)
        {
            Assert.Contains(id, Run.Value.Errors(method));
        }
    }
}
