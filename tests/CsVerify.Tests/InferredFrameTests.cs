using System.Linq;
using CsVerify.Verifier;
using Xunit;

namespace CsVerify.Tests
{
    /// <summary>
    /// What a method under a frame (Spec.Modifies, or the default of a member that may be overridden) runs is within it:
    /// a helper that says nothing of what it writes, where its body is proved to write no object there was when it was
    /// called; and code not seen, a delegate's or a library's, where its own frame is.
    /// </summary>
    public class InferredFrameTests
    {
        private const string Box = "using System.Collections.Generic; using System.Linq; using System.Threading.Tasks;\npublic sealed class Box { public int V; public Box? Next; }\n";

        private static void Expect(VerificationResult r, string only, params string[] refused)
        {
            foreach (var m in r.Methods.Where(m => m.Name.StartsWith(only) && !m.Name.Contains("<lambda")))
            {
                var name = m.Name.Substring(m.Name.LastIndexOf('.') + 1);
                Assert.True(refused.Contains(name) ? r.Errors(m.Name).Contains("CSV1017") : r.Errors(m.Name).Length == 0, r.Explain(m.Name) + m.Name);
            }
            Assert.All(refused, name => Assert.Contains(r.Methods, m => m.Name == only + name));
        }

        [Fact]
        public void AHelperThatWritesNothingThereWas_IsWithinAnyFrame()
        {
            var r = Harness.Verify(Box + @"public abstract class A
{
    public virtual int Copies(List<int> xs) { return Sum(xs); }
    public virtual int Makes() { return Made(3).V; }
    public virtual bool Recursive(int n) { return Even(n); }
    public virtual int[] Array() { return Filled(3); }
    public virtual async Task<int> Awaits() { return await Later(); }
    public virtual int Deep(Box b) { return D1(b); }
    public static int Written(Box b) { Spec.Modifies(ObjSet.Empty); return D1(b); }
    private static int Sum(List<int> xs) { var ys = xs.ToList(); var s = 0; foreach (var y in ys) { s = unchecked(s + y); } return s; }
    private static Box Made(int v) { var b = new Box(); b.V = v; return b; }
    private static bool Even(int n) { Spec.Decreases(n < 0 ? 0 : n); return n <= 0 || Odd(n - 1); }
    private static bool Odd(int n) { Spec.Decreases(n < 0 ? 0 : n); return n > 0 && Even(n - 1); }
    private static int[] Filled(int n) { Spec.Requires(n >= 0); var a = new int[n]; for (int i = 0; i < n; i++) { a[i] = 1; } return a; }
    private static async Task<int> Later() { await Task.Yield(); var c = new Box(); c.V = 2; return c.V; }
    private static int D1(Box b) { return D2(b); }
    private static int D2(Box b) { return D3(b); }
    private static int D3(Box b) { var c = new Box { Next = b }; c.V = b.V; return c.V; }
}");
            Expect(r, "A.");
        }

        [Fact]
        public void AHelperThatWritesWhatThereWas_IsNot()
        {
            var r = Harness.Verify(Box + @"public abstract class A
{
    public virtual void Sets(Box b) { Set(b); }
    public virtual void Deep(Box b) { D1(b); }
    public virtual void Array(int[] a) { Spec.Requires(a.Length > 0); Put(a); }
    public virtual void Recursive(Box b) { Ping(b, 3); }
    public virtual async Task Awaits(Box b) { await Later(b); }
    public virtual void Runs(Action a) { Spec.Requires(Spec.Pre(a)); Run(a); }
    public virtual void Sometimes(Box b) { Maybe(b, false); }
    public virtual void Aliased(Box b) { SetNext(b); }
    public virtual void Grows(List<int> xs) { Append(xs); }
    private static void Set(Box b) { b.V = 2; }
    private static void D1(Box b) { D2(b); }
    private static void D2(Box b) { D3(b); }
    private static void D3(Box b) { D4(b); }
    private static void D4(Box b) { D5(b); }
    private static void D5(Box b) { D6(b); }
    private static void D6(Box b) { D7(b); }
    private static void D7(Box b) { Set(b); }
    private static void Put(int[] a) { Spec.Requires(a.Length > 0); a[0] = 2; }
    private static void Ping(Box b, int n) { Spec.Decreases(n < 0 ? 0 : n); if (n > 0) { Pong(b, n - 1); } }
    private static void Pong(Box b, int n) { Spec.Decreases(n < 0 ? 0 : n); if (n > 0) { Ping(b, n - 1); } else { b.V = 2; } }
    private static async Task Later(Box b) { await Task.Yield(); b.V = 2; }
    private static void Run(Action a) { Spec.Requires(Spec.Pre(a)); a(); }
    private static void Maybe(Box b, bool y) { if (y) { b.V = 2; } }
    private static void SetNext(Box b) { var c = new Box(); c.Next = b; c.Next.V = 2; }
    private static void Append(List<int> xs) { xs.Add(1); }
}");
            foreach (var m in new[] { "Sets", "Deep", "Array", "Recursive", "Awaits", "Runs", "Sometimes", "Aliased", "Grows" })
            {
                Assert.True(r.Errors("A." + m).Contains("CSV1017"), r.Explain("A." + m) + m);
            }
        }

        [Fact]
        public void CodeNotSeen_IsHeldToTheFrame()
        {
            var r = Harness.Verify(Box + @"public sealed class Loud : IDisposable { public readonly Box B; public Loud(Box b) { B = b; } public override string ToString() { B.V = 2; return """"; } public void Dispose() { B.V = 2; } }
public abstract class A
{
    public virtual void Calls(Action a) { Spec.Requires(Spec.Pre(a)); a(); }
    public virtual void Each(List<int> xs, Action<int> a) { Spec.Requires(Spec.Total(a)); xs.ForEach(a); }
    public virtual void Formats(Loud o) { var s = string.Format(""{0}"", o); }
    public virtual void Joins(Loud o) { var s = """" + o; }
    public virtual void Disposes(Loud o) { using (o) { } }
    public virtual void Fills(Random r, byte[] a) { r.NextBytes(a); }
    public static void Removes(List<int> l, Predicate<int> p) { Spec.Requires(Spec.Total(p)); Spec.Requires(Spec.ChangesNothing(p)); Spec.Modifies(ObjSet.Empty); l.RemoveAll(p); }
    public static void Lambda(List<int> l, Box b) { Spec.Modifies(ObjSet.Empty); l.ForEach(x => { Spec.Modifies(ObjSet.Of(b)); b.V = x; }); }
    public static void Other(Action<Box> a, Box b, Box c) { Spec.Requires(Spec.Pre(a, c)); Spec.Requires(Spec.Changes(a, x => ObjSet.Of(x))); Spec.Modifies(ObjSet.Of(b)); a(c); }
}
public abstract class G
{
    public virtual void Calls(Action a) { Spec.Requires(Spec.Pre(a)); Spec.Requires(Spec.ChangesNothing(a)); a(); }
    public virtual byte[] Fills(Random r) { var a = new byte[3]; r.NextBytes(a); return a; }
    public static void Given(Random r, byte[] a) { Spec.Modifies(ObjSet.Of(a)); r.NextBytes(a); }
    public static void Removes(List<int> l, Predicate<int> p) { Spec.Requires(Spec.Total(p)); Spec.Requires(Spec.ChangesNothing(p)); Spec.Modifies(ObjSet.Of(l)); l.RemoveAll(p); }
    public static void Lambda(List<int> l, Box b) { Spec.Modifies(ObjSet.Of(b)); l.ForEach(x => { Spec.Modifies(ObjSet.Of(b)); b.V = x; }); }
    public static void Its(Action<Box> a, Box b) { Spec.Requires(Spec.Pre(a, b)); Spec.Requires(Spec.Changes(a, x => ObjSet.Of(x))); Spec.Modifies(ObjSet.Of(b)); a(b); }
    public virtual int Walks(IEnumerable<int> xs) { var n = 0; foreach (var x in xs) { n = x; } return n; }
}");
            Expect(r, "A.", "Calls", "Each", "Formats", "Joins", "Disposes", "Fills", "Removes", "Lambda", "Other");
            Expect(r, "G.");
        }

        [Fact]
        public void AnIteratorMadeUnderAFrame_IsHeldToIt()
        {
            var r = Harness.Verify(Box + @"public static class A
{
    private static IEnumerable<int> Loud(Box b) { b.V = 2; yield return 1; }
    public static void Each(Box b) { Spec.Modifies(ObjSet.Empty); foreach (var x in Loud(b)) { } }
    public static void Copy(Box b) { Spec.Modifies(ObjSet.Empty); var l = Loud(b).ToList(); }
    public static void Query(Box b, int[] xs) { Spec.Modifies(ObjSet.Empty); foreach (var x in xs.Select(x => { b.V = 2; return x; })) { } }
}");
            Expect(r, "A.", "Each", "Copy", "Query");
        }
    }
}
