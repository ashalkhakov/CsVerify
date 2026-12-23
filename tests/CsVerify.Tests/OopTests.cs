using System.Linq;
using CsVerify.Verifier;
using Xunit;

namespace CsVerify.Tests
{
    /// <summary>Object-oriented code: contracts of abstract members, behavioural subtyping, dynamic types, properties.</summary>
    public class OopTests
    {
        private const string Shapes = @"
public abstract class Shape { [Pure] public abstract long Area(); }
[ContractClassFor(typeof(Shape))]
internal abstract class ShapeContract : Shape { public override long Area() { Spec.Ensures((long r) => r >= 0); return 0; } }
public sealed class Square : Shape
{
    public readonly int Side;
    [Invariant, Pure] public bool Valid() => Side >= 0;
    public Square(int side) { Spec.Requires(side >= 0); Spec.Ensures(Side == side); Side = side; }
    [Pure] public override long Area() => (long)Side * Side;
}
public sealed class Circle : Shape { public readonly int R; [Pure] public override long Area() => R < 0 ? 0 : (long)R * R; }
";

        private static string[] Errors(string method, string body) =>
            Harness.Verify(Shapes + "public static class C { " + body + " }").Errors(method);

        [Fact]
        public void AbstractMembers_TakeTheirContractClass()
        {
            Assert.Empty(Errors("M", "static long M(Shape s) { Spec.Ensures((long r) => r >= 0); return s.Area(); }"));
            Assert.Equal(new[] { "CSV1002" }, Errors("M", "static long M(Shape s) { Spec.Ensures((long r) => r > 0); return s.Area(); }"));
        }

        [Fact]
        public void FinalOverrides_DefineTheQuery_ForTheirInstances()
        {
            Assert.Empty(Errors("M", "static void M() { Shape s = new Square(3); Spec.Assert(s.Area() == 9); }"));
            Assert.Empty(Errors("M", "static void M(Shape s) { if (s is Square q && q.Side == 2) Spec.Assert(s.Area() == 4); }"));
        }

        [Fact]
        public void DynamicTypes_AreDisjointAndExact()
        {
            Assert.Empty(Errors("M", "static void M(Shape s) { if (s is Square) Spec.Assert(!(s is Circle)); }"));
            Assert.Empty(Errors("M", "static void M() { Shape s = new Square(1); Spec.Assert(s is Square && s as Circle == null); }"));
            Assert.Equal(new[] { "CSV1004" }, Errors("M", "static void M(Shape s) { Spec.Assert(s is Square); }"));
        }

        [Fact]
        public void AReference_IsAnInstanceOfItsStaticType()
        {
            // (Dafny's $Is of every variable, field, element and result: its class is known without a test, so an
            // object of a sealed class is none of an interface it doesn't implement)
            var r = Harness.Verify(@"
public sealed class Cell { public int X; }
public class Open { public int Y; }
public sealed class Other { public int Z; }
public interface IStep { void Step(); }
[ContractClassFor(typeof(IStep))] internal abstract class StepContract : IStep { public void Step() { Spec.Modifies(ObjSet.Of(this)); } }
public sealed class Counting : IStep { public int N; public void Step() { N = 1; } }
public sealed class Holder
{
    public Cell? C; public IStep? S;
    public Cell? Get() { return C; }
}
public static class P
{
    public static void Sealed(IStep s, Cell k) { Spec.Requires(k.X == 5); s.Step(); Spec.Assert(k.X == 5); }
    public static void NotSealed(IStep s, Open k) { Spec.Requires(k.Y == 5); s.Step(); Spec.Assert(k.Y == 5); }
    public static void Implements(IStep s, Counting k) { Spec.Requires(k.N == 5); s.Step(); Spec.Assert(k.N == 5); }
    public static void Fields(Holder h) { Spec.Requires(h.C != null && h.S != null && h.C.X == 5); var c = h.C; h.S.Step(); Spec.Assert(c.X == 5); }
    public static void Results(Holder h, IStep s) { var c = h.Get(); if (c == null) return; int x = c.X; s.Step(); Spec.Assert(c.X == x); }
    public static void Elements(IStep[] a, Cell k) { Spec.Requires(a.Length > 0 && a[0] != null && k.X == 5); a[0].Step(); Spec.Assert(k.X == 5); }
    public static void ElementsOfIt(IStep[] a, Counting k) { Spec.Requires(a.Length > 0 && a[0] != null && k.N == 5); a[0].Step(); Spec.Assert(k.N == 5); }
    public static void Unrelated(Cell a, Other b) { Spec.Assert((object)a != b); }
    public static void InALoop(IStep s, Cell k, int n)
    {
        Spec.Requires(k.X == 5);
        for (int i = 0; i < n; i++) { Spec.Invariant(k.X == 5); s.Step(); }
    }
    public static void NotVacuous(IStep s, Cell k) { Spec.Assert(false); }
    // (a local that isn't nullable is not null where a loop forgets it, and of its class too)
    public static Open Last(Open first, Open[] more)
    {
        Spec.Requires(Spec.Forall(0, more.Length, i => more[i] != null));
        Open last = first;
        for (int i = 0; i < more.Length; i++) { last.Y = i; last = more[i]; }
        last.Y = 0;
        return last;
    }
}");
            foreach (var good in new[] { "P.Sealed", "P.Fields", "P.Results", "P.Elements", "P.Unrelated", "P.InALoop", "P.Last", "Counting.Step", "Holder.Get" })
            {
                Assert.True(r.Errors(good).Length == 0, r.Explain(good));
            }
            // (an open class may have a subclass that implements the interface, and one that implements it may be the object)
            foreach (var bug in new[] { "P.NotSealed", "P.Implements", "P.ElementsOfIt", "P.NotVacuous" })
            {
                Assert.Equal(new[] { "CSV1004" }, r.Errors(bug));
            }
        }

        [Fact]
        public void TheTypeTable_GrowsWithDerivations_NotWithPairs()
        {
            // (a type that doesn't derive from another says nothing of it: one axiom a type says which named types are below it)
            var text = Boogie(Animals + @"public static class T
{
    public static int Both(IPet p, Stone s, Dog d) { return 0; }
}");
            Assert.DoesNotContain("axiom !sub(", text);
            Assert.Contains("sub(t, T#IPet) && $tnamed(t) ==> t == T#IPet", text);
        }

        [Fact]
        public void Overrides_HonourTheBaseContract()
        {
            const string bad = @"
public abstract class A { public abstract int F(int x); }
[ContractClassFor(typeof(A))]
internal abstract class AC : A { public override int F(int x) { Spec.Requires(x >= 0); Spec.Ensures((int r) => r >= x); return 0; } }
public sealed class Weaker : A { public override int F(int x) { Spec.Requires(x >= -1); return x < 0 ? 0 : x; } }
public sealed class Stronger : A { public override int F(int x) { Spec.Requires(x >= 5); return x; } }
public sealed class Wrong : A { public override int F(int x) => 0; }";
            var r = Harness.Verify(bad);
            Assert.Empty(r.Errors("Weaker.F"));
            Assert.Equal(new[] { "CSV1018" }, r.Errors("Stronger.F"));
            Assert.Equal(new[] { "CSV1002" }, r.Errors("Wrong.F"));
        }

        [Fact]
        public void ConstructorChaining_IsACheckedCall()
        {
            const string chain = @"
public class Base { public readonly int X; public Base(int x) { Spec.Requires(x > 0); Spec.Ensures(X == x); X = x; } }
public sealed class Derived : Base { public readonly int Y; public Derived(int x, int y) : base(x) { Spec.Requires(x > 0); Spec.Ensures(X == x && Y == y); Y = y; } }
public sealed class Bad : Base { public Bad() : base(0) { } }
public static class C { static void M() { var d = new Derived(2, 3); Spec.Assert(d.X == 2 && d.Y == 3); } }";
            var r = Harness.Verify(chain);
            Assert.Empty(r.Errors("Derived..ctor"));
            Assert.Empty(r.Errors("M"));
            Assert.Equal(new[] { "CSV1001" }, r.Errors("Bad..ctor"));
        }

        [Fact]
        public void Properties_WithCode_AreMethods()
        {
            const string props = @"
public sealed class Box
{
    private int _w;
    [Pure] public int Width { get => _w; set { Spec.Requires(value >= 0); Spec.Ensures(_w == value); _w = value; } }
    [Pure] public int Twice => checked(2 * _w);
}
public static class C {
    static void M(Box b) { b.Width = 3; Spec.Assert(b.Width == 3); }
    static void Bad(Box b) { b.Width = -1; } }";
            var r = Harness.Verify(props);
            Assert.Empty(r.Errors("M"));
            Assert.Equal(new[] { "CSV1001" }, r.Errors("Bad"));
            Assert.Equal(new[] { "CSV1010" }, r.Errors("get_Twice")); // a [Pure] getter may not throw
        }

        [Fact]
        public void ImmutableClasses_KeepTheirInvariants() =>
            Assert.Empty(Errors("M", "static void M(Square s) { Spec.Assert(s.Side >= 0); }"));

        /// <summary>
        /// An immutable object's invariant is proved where the object has been built: by its constructor where one is
        /// written; at the creation, of a constructor nobody wrote; and once an initializer (an object's, or a with's)
        /// has set its init-only members, a required one too.
        /// </summary>
        [Fact]
        public void AnImmutableObjectsInvariant_IsProvedWhereTheObjectIsBuilt()
        {
            var r = Harness.Verify(@"
public sealed class Unwritten
{
    private readonly int x = -1;
    [Invariant] [Pure] private bool Positive() => x > 0;
    public int X => x;
    public static void Made() { var a = new Unwritten(); Spec.Assert(a.X > 0); }
}
public sealed class Dial
{
    public Dial() { X = 1; Y = 2; }
    public int X { get; init; }
    public int Y { get; init; }
    [Invariant] [Pure] private bool Ordered() => 0 < X && X < Y;
    public int Gap() { Spec.Ensures<int>(r => r > 0); return Y - X; }
    public static int Plain() { var d = new Dial(); return d.Gap(); }
    public static int Both() { var d = new Dial { X = 5, Y = 9 }; return d.Gap(); }
    public static int Broken() { var d = new Dial { X = 5 }; return d.Gap(); }
    public static int Passed() => Of(new Dial { Y = 0 });
    private static int Of(Dial d) => d.Gap();
}
public sealed class Asked
{
    public required int X { get; init; }
    [Invariant] [Pure] private bool Positive() => X > 0;
    public static void Good() { var b = new Asked { X = 1 }; Spec.Assert(b.X > 0); }
    public static void Bad() { var b = new Asked { X = -1 }; }
}
public sealed class AskedWritten
{
    public AskedWritten() { }
    public required int X { get; init; }
    [Invariant] [Pure] private bool Positive() => X > 0;
    public static void Good() { var b = new AskedWritten { X = 1 }; Spec.Assert(b.X > 0); }
    public static void Bad() { var b = new AskedWritten { X = -1 }; }
}
public sealed record Knob
{
    public Knob(int x) { Spec.Requires(x > 0); X = x; }
    public int X { get; init; }
    [Invariant] [Pure] private bool Positive() => X > 0;
    public void Use() { Spec.Assert(X > 0); }
    public static void Copied(Knob k) { var d = k with { }; d.Use(); }
    public static void Set(Knob k) { var d = k with { X = 3 }; d.Use(); }
    public static void Unset(Knob k) { var d = k with { X = -1 }; d.Use(); }
}
public sealed record Plate
{
    private Plate(string value) { Spec.Requires(value.Length == 7); Value = value; }
    public string Value { get; }
    [Invariant] [Pure] private bool Seven() => Value.Length == 7;
    public static Plate Of(string s) { Spec.Requires(s.Length == 7); return new Plate(s); }
    public void Use() { Spec.Assert(Value.Length == 7); }
}");
            // (a record that is no data type, each field of it readonly, is an immutable class: its invariant is used)
            Assert.DoesNotContain(r.Diagnostics, d => d.Id == "CSV1900" && d.Message.Contains("is not used"));
            foreach (var good in new[] { "Dial..ctor", "Dial.Gap", "Dial.Plain", "Dial.Both", "Asked.Good", "AskedWritten..ctor", "AskedWritten.Good", "Knob..ctor", "Knob.Use", "Knob.Copied", "Knob.Set",
                                         "Plate..ctor", "Plate.Of", "Plate.Use" })
                Assert.True(r[good].Verified, good + ": " + string.Join("; ", r[good].Diagnostics.Select(d => d.Message)));
            foreach (var bad in new[] { "Unwritten.Made", "Dial.Broken", "Dial.Passed", "Asked.Bad", "AskedWritten.Bad", "Knob.Unset" })
                Assert.Equal(new[] { "CSV1015" }, r.Errors(bad));
        }

        /// <summary>An immutable class whose base's fields change is not immutable: its invariant isn't assumed in the program's code.</summary>
        [Fact]
        public void AClassOverAMutableBase_IsNotImmutable()
        {
            var r = Harness.Verify(@"
public class Counter { public int N; }
public sealed class Capped : Counter
{
    public readonly int Cap;
    public Capped(int cap) { Cap = cap; }
    [Invariant] [Pure] private bool Under() => N <= Cap;
    public void Use() { Spec.Assert(N <= Cap); }
}");
            Assert.DoesNotContain(r.Diagnostics, d => d.Id == "CSV1900" && d.Message.Contains("is not used"));
            Assert.Equal(new[] { "CSV1004" }, r.Errors("Capped.Use"));
        }

        /// <summary>
        /// A mutable class's invariant is the contract of trusted code about it: assumed of what a [Trusted] method
        /// gives, proved of what it is given (CSV1015); the program's own code assumes nothing, and says Valid() where
        /// it needs it.
        /// </summary>
        [Fact]
        public void AMutableClassesInvariant_IsWhatTrustedCodeIsHeldTo()
        {
            var r = Harness.Verify(@"
public sealed class Ticket
{
    public string? Holder { get; private set; }
    public int Seat { get; private set; }

    [Invariant, Pure] public bool Valid() => (Holder == null) == (Seat == 0);

    public void Free() { Spec.Requires(Valid()); Spec.Ensures(Valid()); Holder = null; Seat = 0; }
    public void Tear() { Seat = 5; Holder = null; }
    [Trusted] public void Print() { }
}

[Trusted]
public sealed class Booth
{
    private int _saved;
    public Booth() { }
    public Ticket Load(int id) => throw new NotImplementedException();
    public Ticket? Find(int id) => throw new NotImplementedException();
    public bool TryLoad(int id, out Ticket t) => throw new NotImplementedException();
    public void Save(Ticket t) { _saved++; }
}

public static class Use
{
    public static void LoadAndSave(Booth b, int id) { var t = b.Load(id); t.Free(); b.Save(t); }
    public static void OfANewOne(int id) { var b = new Booth(); var t = b.Load(id); t.Free(); b.Save(t); }
    public static void Maybe(Booth b, int id) { var t = b.Find(id); if (t != null) { t.Free(); b.Save(t); } }
    public static void Out(Booth b, int id) { if (b.TryLoad(id, out var t)) t.Free(); }
    public static void Printed(Booth b, int id) { var t = b.Load(id); t.Print(); }

    public static void Broken(Booth b, int id) { var t = b.Load(id); t.Tear(); b.Save(t); }
    public static void PrintedTorn(Booth b, int id) { var t = b.Load(id); t.Tear(); t.Print(); }
    public static void NotAssumed(Ticket t) { t.Free(); }
    public static void Passed(Booth b, Ticket t) { b.Save(t); }
}");
            Assert.DoesNotContain(r.Diagnostics, d => d.Id == "CSV1900" && d.Message.Contains("is not used"));
            foreach (var good in new[] { "Ticket.Free", "Ticket.Tear", "LoadAndSave", "OfANewOne", "Maybe", "Out", "Printed" })
                Assert.Empty(r.Errors(good));
            foreach (var bad in new[] { "Broken", "PrintedTorn", "Passed" })
                Assert.Equal(new[] { "CSV1015" }, r.Errors(bad));
            Assert.Equal(new[] { "CSV1001" }, r.Errors("NotAssumed"));
        }

        /// <summary>#149: an [Invariant] that is no [Pure] method isn't used (a warning says so); the class is verified without it.</summary>
        [Fact]
        public void AMutableClassWithAnInvariant_IsVerifiedWithoutIt()
        {
            var r = Harness.Verify(@"
public sealed class Hall
{
    public int Seats { get; private set; }
    public int Sold { get; private set; }

    [Invariant] private bool Ok() => 0 <= Sold && Sold <= Seats;

    public Hall(int seats) { Spec.Requires(seats >= 0); Spec.Ensures(Ok() && Sold == 0 && Seats == seats); Seats = seats; }

    public bool Sell()
    {
        Spec.Requires(Ok());
        Spec.Ensures<bool>(r => Ok() && Seats == Spec.Old(Seats) && r == (Spec.Old(Sold) < Seats) && Sold == Spec.Old(Sold) + (r ? 1 : 0));
        if (Sold >= Seats) { return false; }
        Sold++;
        return true;
    }

    // (the predicate, stated: Dafny's Valid())
    public int Left() { Spec.Requires(Ok()); Spec.Ensures<int>(r => r == Seats - Sold && r >= 0); return Seats - Sold; }
    // (not assumed)
    public int LeftOfAny() => Seats - Sold;
    // (nor proved)
    public void Oversell() { Spec.Requires(Seats < 1000); Sold = Seats + 1; }
}
public static class Use
{
    public static int Two(int seats)
    {
        Spec.Requires(seats >= 2);
        Spec.Ensures<int>(r => r == seats - 2);
        var h = new Hall(seats);
        h.Sell();
        h.Sell();
        return h.Left();
    }
}");
            Assert.Contains(r.Diagnostics, d => d.Id == "CSV1900" && d.Message.Contains("'Ok' is not used: an invariant is a [Pure] bool method"));
            Assert.DoesNotContain(r.Diagnostics, d => d.Id == "CSV1902");
            foreach (var m in new[] { "Hall..ctor", "Sell", "Left", "Oversell", "Two" })
            {
                Assert.Empty(r.Errors(m));
            }
            Assert.Equal(new[] { "CSV1010" }, r.Errors("LeftOfAny"));
        }

        [Fact]
        public void AConstructorMayLetThisEscape()
        {
            var r = Harness.Verify(@"
public class Item
{
    public int V;
    public Item(Item[] a) { Spec.Requires(a != null && a.Length > 0); Spec.Ensures(V == 4 && a[0] == this); a[0] = this; V = 4; }
}
public static class U
{
    public static void Make() { var a = new Item[1]; var i = new Item(a); Spec.Assert(i.V == 4 && a[0] == i); }
    public static void MakeBad() { var a = new Item[1]; var i = new Item(a); Spec.Assert(i.V == 5); }
}");
            Assert.Empty(r.Errors("Item..ctor"));
            Assert.Empty(r.Errors("U.Make"));
            Assert.Equal(new[] { "CSV1004" }, r.Errors("U.MakeBad"));
        }

        [Fact]
        public void ATargetTypedConditional_AndAnAssignedParameterALambdaReads()
        {
            var r = Harness.Verify(@"
public abstract class Sh { public abstract int A(); }
public sealed class S1 : Sh { public S1() { } public override int A() => 1; }
public sealed class S2 : Sh { public S2() { } public override int A() => 2; }
public static class U
{
    public static Sh Pick(bool c) { Spec.Ensures((Sh r) => r != null); Sh s = c ? new S1() : new S2(); return s; }
    public static int Cap(int x) { Spec.Requires(x == 1); Spec.Ensures((int r) => r == 2); x = x + 1; System.Func<int> f = () => x; return x; }
    public static int CapWrong(int x) { Spec.Requires(x == 1); Spec.Ensures((int r) => r == 1); x = x + 1; System.Func<int> f = () => x; return x; }
}");
            Assert.Empty(r.Errors("U.Pick"));
            Assert.Empty(r.Errors("U.Cap"));
            Assert.Equal(new[] { "CSV1002" }, r.Errors("U.CapWrong"));
        }

        // (a parameter a lambda or local function writes: forgotten after each call that may run it, as a local is)
        [Fact]
        public void AParameterALambdaWrites_IsForgottenAfterItRuns()
        {
            var r = Harness.Verify(@"
public static class U
{
    public static int Before(int x) { Spec.Requires(x == 1); System.Action a = () => { x = 5; }; Spec.Assert(x == 1); return x; }
    public static int After(int x) { Spec.Requires(x == 1); System.Action a = () => { x = 5; }; a(); Spec.Assert(x == 1); return x; }
    public static int Local(int x) { Spec.Requires(x == 1); void Set() { x = 7; } Set(); Spec.Assert(x == 1); return x; }
}");
            Assert.Empty(r.Errors("U.Before"));
            Assert.Equal(new[] { "CSV1004" }, r.Errors("U.After"));
            Assert.Equal(new[] { "CSV1004" }, r.Errors("U.Local"));
        }

        // (-x in a postcondition's lambda reads x: its callers still assume the postcondition)
        [Fact]
        public void ANegationInAPostcondition_IsNoWrite()
        {
            var r = Harness.Verify(@"
public static class U
{
    public static int Abs(int x) { Spec.Requires(x > int.MinValue); Spec.Ensures<int>(r => r >= 0 && (r == x || r == -x)); return x < 0 ? -x : x; }
    public static int Use(int y) { Spec.Ensures<int>(r => r >= 0); return y == int.MinValue ? 0 : Abs(y); }
}");
            Assert.Empty(r.Errors("U.Use"));
        }

        // (a lambda's postcondition of a captured variable it writes: its value at the lambda's return)
        [Fact]
        public void ALambdasPostcondition_OfAVariableItWrites()
        {
            var r = Harness.Verify(@"
public static class U
{
    public static int Inc() { int k = 0; System.Action a = () => { Spec.Ensures(k == Spec.Old(k) + 1); k = k + 1; }; return k; }
    public static int IncBad() { int k = 0; System.Action a = () => { Spec.Ensures(k == Spec.Old(k) + 2); k = k + 1; }; return k; }
}", overflow: false);
            Assert.True(r.Methods.Where(m => m.Name.StartsWith("U.Inc.")).All(m => m.Verified));
            Assert.Contains(r.Methods, m => m.Name.StartsWith("U.IncBad.") && m.Diagnostics.Any(d => d.Id == "CSV1002"));
        }

        // (#83: a class's primary constructor parameters, as its members and lambdas read them: what the constructor was
        // given; one assigned after construction isn't translated, saying so)
        [Fact]
        public void PrimaryConstructorParameters_AreWhatTheConstructorWasGiven()
        {
            var r = Harness.Verify(@"
public sealed class Pair(int[] a, string name)
{
    public int Len() { Spec.Ensures(Spec.Result<int>() == a.Length); return a.Length; }
    public int NameLen() => name.Length;
    public System.Func<int> Later() => () => a.Length;
    public static int Use() { var p = new Pair(new int[3], ""ab""); var n = p.Len(); Spec.Assert(n == 3); return n; }
    public static int Wrong() { var p = new Pair(new int[3], ""ab""); var n = p.Len(); Spec.Assert(n == 4); return n; }
    public static int Null() { var p = new Pair(null!, ""ab""); return p.Len(); }
}
public sealed class Counter(int x)
{
    public int Get() => x;
    public void Set(int y) { x = y; }
}");
            foreach (var ok in new[] { "Pair.Len", "Pair.NameLen", "Pair.Later", "Pair.Use" })
            {
                Assert.True(r.Errors(ok).Length == 0, r.Explain(ok));
            }
            Assert.Equal(new[] { "CSV1004" }, r.Errors("Pair.Wrong"));
            Assert.NotEmpty(r.Errors("Pair.Null"));
            Assert.Contains(r.Methods.Single(m => m.Name == "Counter.Set").Diagnostics, d => d.Message.Contains("assigned after construction"));
        }
        /// <summary>The Boogie program of sources that all verify.</summary>
        private static string Boogie(string source)
        {
            var file = System.IO.Path.Combine(System.IO.Path.GetTempPath(), "csverify-oop-" + System.Guid.NewGuid().ToString("N") + ".bpl");
            try
            {
                var r = Engine.VerifySources(new[] { ("Test.cs", Harness.Usings + source) }, new VerifierOptions { BoogieOut = file });
                Assert.True(r.CompilationErrors.Count == 0, string.Join("\n", r.CompilationErrors));
                Assert.True(r.Methods.All(m => m.Verified), string.Join(", ", r.Methods.Where(m => !m.Verified).Select(m => m.Name)));
                return System.IO.File.ReadAllText(file);
            }
            finally
            {
                System.IO.File.Delete(file);
            }
        }

        private const string Animals = @"
public class Animal { }
public class Mammal : Animal { }
public class Dog : Mammal { }
public class Cat : Mammal { }
public class Bird : Animal { }
public class Robin : Bird { }
public class Stone { }
public interface IPet { }
";

        [Fact]
        public void ATreeOfClasses_KeepsUnrelatedOnesApart_AndWhatIsBelowAClassBelowItsBases()
        {
            var r = Harness.Verify(Animals + @"public static class T
{
    // (below a class: below every class that one derives from)
    public static void Up(IPet p) { if (p is Dog) Spec.Assert(p is Mammal && p is Animal); }
    // (unrelated classes, at any depth: siblings, cousins, an aunt, and one of another tree)
    public static void Apart(IPet p) { if (p is Dog) Spec.Assert(!(p is Cat) && !(p is Robin) && !(p is Bird) && !(p is Stone)); }
    // (an object made is of its class exactly)
    public static void Exact() { Animal a = new Mammal(); Spec.Assert(a is Mammal && !(a is Dog) && !(a is Bird) && !(a is IPet)); }
    // (a class that isn't sealed may have a subclass that implements the interface)
    public static void WrongPet(Animal a) { if (a is Dog) Spec.Assert(!(a is IPet)); }
    // (an instance of a base needn't be one of a class derived from it, nor is it none of them)
    public static void WrongDown(Animal a) { if (a is Mammal) Spec.Assert(a is Dog); }
    public static void WrongNone(Animal a) { Spec.Assert(!(a is Robin)); }
}");
            foreach (var m in new[] { "T.Up", "T.Apart", "T.Exact" })
            {
                Assert.True(r.Errors(m).Length == 0, r.Explain(m));
            }
            foreach (var m in new[] { "T.WrongPet", "T.WrongDown", "T.WrongNone" })
            {
                Assert.Equal(new[] { "CSV1004" }, r.Errors(m));
            }
        }

        [Fact]
        public void TheTypesNamed_InstantiateNoAxiomInThrees()
        {
            // (how the named types derive is said of each pair; an axiom with two sub(..) terms for its trigger, as
            // transitivity's, or as one for each pair of unrelated classes, would then match every three of them)
            var text = Boogie(Animals + @"public static class T
{
    public static void Apart(IPet p) { if (p is Dog) Spec.Assert(p is Mammal && p is Animal && !(p is Cat) && !(p is Stone)); }
}");
            Assert.Contains("sub(t, T#Dog) ==> sub(t, T#Animal)", text);
            Assert.Contains("$under(T#Mammal, t) == T#Dog", text);
            Assert.DoesNotMatch(@"\{ sub\([^}]*\), sub\(", text);
        }

        [Fact]
        public void AnInheritedInvariant_IsProvedOfADerivedObject()
        {
            const string types = @"
public class B { public int X { get; init; } = 1; [Invariant, Pure] protected bool V() => X > 0; }
public sealed class D : B { public int Y; public D(int x) { Spec.Requires(x > 0); X = x; Y = 1; } }
public sealed class E : B { }
public class P(int x) { public int X { get; } = x; [Invariant, Pure] protected bool V() => X > 0; }
";
            string[] Errors(string body) => Harness.Verify(types + "public static class C { " + body + " }").Errors("M");
            Assert.Empty(Errors("static B M() => new D(3);"));
            Assert.Empty(Errors("static B M() => new E { X = 2 };"));
            Assert.Empty(Errors("static void M(D d) { Spec.Requires(d != null); Spec.Assert(d.X > 0); }"));
            Assert.Equal(new[] { "CSV1015" }, Errors("static B M() => new E { X = -1 };"));
            // (a primary constructor promises it of what it is given, so asks it)
            Assert.Contains("CSV1015", Harness.Verify(types).Errors("P..ctor"));
        }

        [Fact]
        public void AFunction_IsOfItsParametersValues()
        {
            const string types = @"
public sealed record R(int X) { [Invariant, Pure] private bool V() => X > 0; }
public sealed record W(R P);
public sealed class H { public R Z { get; } = new R(1); }
";
            string[] Errors(string body) => Harness.Verify(types + "public static class C { [Pure] static int Q(R r) { Spec.Requires(r != null); Spec.Ensures<int>(v => v > 0); return r.X; } [Pure] static int Id(int x) => x; " + body + " }").Errors("M");
            // (what code made, or was given, is one: its invariant was proved where it was built)
            Assert.Empty(Errors("static void M(R q, W w, H h) { Spec.Requires(q != null && w != null && w.P != null && h != null); Spec.Assert(Q(q) > 0); Spec.Assert(Q(w.P) > 0); Spec.Assert(h.Z == null || Q(h.Z) > 0); }"));
            Assert.Empty(Errors("static void M(R[] a) { Spec.Requires(a != null); Spec.Requires(Spec.Forall(0, a.Length, i => a[i] != null)); Spec.Assert(Spec.Forall(0, a.Length, i => Q(a[i]) > 0)); }"));
            Assert.Empty(Errors("static void M() { Spec.Assert(Q(new R(1)) == 1); var z = new R(4); Spec.Assert(Q(z) == 4); }"));
            Assert.Empty(Errors("static void M(int n) { Spec.Requires(n < int.MaxValue); Spec.Assert(Id(n + 1) == n + 1); }"));
            // (what a specification makes needn't be)
            Assert.Equal(new[] { "CSV1004" }, Errors("static void M(int x) { Spec.Assert(x <= 0 || Q(new R(x)) > 0); Spec.Assert(x > 0); }"));
            Assert.Equal(new[] { "CSV1004" }, Errors("static void M(int n) { Spec.Assert(Id(n + 1) == n + 1); }"));
        }
    }
}
