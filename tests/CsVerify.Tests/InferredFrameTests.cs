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

        // (a new object is none of those there on entry, after a loop that awaits too)
        [Fact]
        public void AnObjectMadeAfterALoopThatAwaits_IsNew()
        {
            var r = Harness.Verify(@"
using System.Collections.Generic;
using System.Linq;
using System.Threading.Tasks;
public sealed class Row { public int A { get; set; } }
public interface ICards { Task<int> HeldAsync(int id); }
public sealed class Adder
{
    private readonly ICards cards;
    public Adder(ICards cards) { this.cards = cards; }
    public async Task AddAsync(int[] ids)
    {
        Spec.Modifies(ObjSet.Empty);
        foreach (var a in ids) { await cards.HeldAsync(a); }
        foreach (var b in ids) { var n = await cards.HeldAsync(b); var row = new Row { A = n }; }
    }
}");
            Assert.DoesNotContain("CSV1017", r.Errors("AddAsync"));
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

        [Fact]
        public void ADelegatesFrame_IsItsCodes()
        {
            var r = Harness.Verify(Box + @"public sealed record Row(int N, Box? Of);
public abstract class G
{
    public virtual List<Row> Makes(List<int> xs) { return xs.Select(x => new Row(x, null)).ToList(); }
    public virtual void Each(List<int> xs) { xs.ForEach(x => { var b = new Box(); b.V = x; }); }
    public virtual void Group(List<int> xs) { xs.ForEach(New); }
    public virtual void Local(List<int> xs) { void F(int x) { var b = new Box(); b.V = x; } xs.ForEach(F); }
    public virtual void Helper(List<int> xs) { Inner(xs); }
    private static void Inner(List<int> xs) { xs.ForEach(x => New(x)); }
    private static void New(int x) { var b = new Box(); b.V = x; }
}
public abstract class A
{
    public virtual void Each(List<int> xs, Box b) { xs.ForEach(x => { b.V = x; }); }
    public virtual void Stores(List<int> xs, Box b) { xs.ForEach(x => { var c = new Box(); b.Next = c; }); }
    public virtual void Local(List<int> xs, Box b) { void F(int x) { b.V = x; } xs.ForEach(F); }
    public virtual void Helper(List<int> xs, Box b) { Inner(xs, b); }
    public virtual void Shared(Box b, List<Box> bs) { bs.ForEach(Put); }
    private static void Inner(List<int> xs, Box b) { xs.ForEach(x => Set(b, x)); }
    private static void Set(Box b, int x) { b.V = x; }
    private static void Put(Box b) { b.V = 2; }
}
public static class T { public static void False(A a, List<int> xs, Box b) { b.V = 1; a.Each(xs, b); Spec.Assert(b.V == 1); } }");
            Expect(r, "G.");
            foreach (var m in new[] { "Each", "Stores", "Local", "Helper", "Shared" })
            {
                Assert.True(r.Errors("A." + m).Contains("CSV1017"), r.Explain("A." + m) + m);
            }
        }

        /// <summary>What a params array lists is what a library's member is handed: strings and numbers run nothing.</summary>
        [Fact]
        public void AParamsArray_IsJudgedByWhatItLists()
        {
            var r = Harness.Verify(Box + @"public sealed class Loud { public readonly Box B; public Loud(Box b) { B = b; } public override string ToString() { B.V = 2; return """"; } }
public abstract class A
{
    public virtual void Good(string s, int n, DayOfWeek d) { Console.WriteLine(""{0} {1} {2} {3}"", s, n, d, s); }
    public virtual void Bad(string s, Loud l) { Console.WriteLine(""{0} {1} {2} {3}"", s, s, s, l); }
}");
            Expect(r, "A.", "Bad");
        }

        /// <summary>A fact is its method's: another of the same name, in another class or an overload, proves none of it.</summary>
        [Fact]
        public void AFact_IsOneMethods()
        {
            var r = Harness.Verify(Box + @"public abstract class A
{
    public virtual void Good(int n) { Do(n); }
    public virtual void Bad(Box b) { Do(b); }
    public virtual void Local(int n) { void F(int x) { var b = new Box(); b.V = x; } F(n); }
    public virtual void LocalBad(Box b) { void F(int x) { b.V = x; } F(1); }
    private static void Do(int n) { var b = new Box(); b.V = n; }
    private static void Do(Box b) { b.V = 1; }
}
public abstract class B { public virtual void Good(Box b) { Do(b); } private static void Do(Box b) { var c = new Box(); c.V = b.V; } }");
            foreach (var m in new[] { "A.Good", "A.Local", "B.Good" })
            {
                Assert.True(r.Errors(m).Length == 0, r.Explain(m) + m);
            }
            Assert.Equal(new[] { "CSV1017" }, r.Errors("A.Bad"));
            Assert.Equal(new[] { "CSV1017" }, r.Errors("A.LocalBad"));
        }
    }
}
