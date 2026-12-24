using System.Linq;
using Xunit;

namespace CsVerify.Tests
{
    /// <summary>
    /// Objects whose members other objects answer: recursion through overrides, visitors with no annotations but their
    /// contracts, what a call that changes nothing keeps, and enumerators disposed of before their end.
    /// </summary>
    public class HigherOrderObjectsTests
    {
        private static void Expect(CsVerify.Verifier.VerificationResult r, params (string method, string error)[] failing)
        {
            foreach (var (method, error) in failing)
            {
                Assert.True(r.Errors(method).Contains(error), $"{method}: expected {error}, got {string.Join(", ", r.Errors(method))}\n{r.Explain(method)}");
            }
            foreach (var m in r.Methods.Where(m => !failing.Any(f => (" " + m.Name).Contains(f.method))))
            {
                Assert.True(m.Verified, m.Name + "\n" + r.Explain(m.Name));
            }
        }

        /// <summary>
        /// A [Pure] member is a function, and an override's body defines it: one that leads back to itself through the
        /// base member needs a measure. Without one it is the object, above what the readonly fields of an immutable one hold.
        /// </summary>
        [Fact]
        public void RecursionThroughAnOverride_NeedsAMeasure()
        {
            Expect(Harness.Verify(@"public abstract class Node { [Pure] public abstract bool Odd(); }
public sealed class Leaf : Node { [Pure] public override bool Odd() => true; }
public sealed class Mut : Node { public Node? L; [Pure] public override bool Odd() => L == null ? false : !L.Odd(); }     
public sealed class Im : Node { public readonly Node L; public Im(Node l) { Spec.Ensures(L == l); L = l; } [Pure] public override bool Odd() => !L.Odd(); }
public sealed class Prop : Node { public Node L { get; } public Prop(Node l) { L = l; } [Pure] public override bool Odd() => !L.Odd(); }
public sealed class Prim(Node l) : Node { public readonly Node L = l; [Pure] public override bool Odd() => !L.Odd(); }
public sealed class Ini : Node { public required Node L { get; init; } [Pure] public override bool Odd() => !L.Odd(); }
public sealed class Two : Node { public readonly Node L; public Two(Node l) { L = l; } [Pure] public override bool Odd() { var a = L; return !a.Odd(); } }
public sealed class Same : Node { public readonly Node L; public Same(Node l) { L = l; } [Pure] public override bool Odd() => !this.Odd(); }
public sealed class Holder { public Node? N; }
public sealed class Leak : Node { public readonly Node L; public Leak(Holder h) { h.N = this; L = new Im(h.N); } [Pure] public override bool Odd() => !L.Odd(); }
public sealed class Self : Node { public readonly Node L; public Self() { L = this; } [Pure] public override bool Odd() => !L.Odd(); }
public sealed class Self2 : Node { public readonly Node? L; public Self2() { L = this; } [Pure] public override bool Odd() => L == null || !L.Odd(); }
public sealed class Back : Node { public readonly Node? L; public Back() { var h = new Holder(); h.N = this; L = h.N; } [Pure] public override bool Odd() => L == null || !L.Odd(); }
public sealed class Made : Node { public readonly Node? L; public Made() { L = Make(); } private Node? Make() { return this; } [Pure] public override bool Odd() => L == null || !L.Odd(); }
public abstract class LeakyBase : Node { protected LeakyBase(Holder h) { h.N = this; } }
public sealed class Derived : LeakyBase { public readonly Node L; public Derived(Holder h) : base(h) { L = h.N ?? new Leaf(); } [Pure] public override bool Odd() => !L.Odd(); }
public sealed class IniLeak : Node { public Node? L { get; init; } public IniLeak(Holder h) { h.N = this; } [Pure] public override bool Odd() => L == null || !L.Odd(); }
public interface IShape { [Pure] int Count(); }
[ContractClassFor(typeof(IShape))] internal abstract class IShapeC : IShape { [Pure] public int Count() { Spec.Ensures<int>(r => r == 5); return 0; } }
public sealed class MShape : IShape { public IShape? S; [Pure] public int Count() { return S == null ? 5 : S.Count(); } }
public sealed class IShapeOk : IShape { public readonly IShape? S; public IShapeOk(IShape? s) { S = s; } [Pure] public int Count() { return S == null ? 5 : S.Count(); } }
public sealed class Lst { public readonly Lst? Next; public Lst(Lst? n) { Next = n; } [Pure] public bool Even() => Next == null || !Next.Even(); }
public class BaseV { [Pure] public virtual int V() => 1; }
public class DerV : BaseV { [Pure] public override int V() => base.V() + 1; }
public static class F {
  static void Bad2() { var m = new Mut(); m.L = m; int one = 1; Spec.Assert(m.Odd() == !m.L.Odd()); Spec.Assert(one == 2); }
  static void BadV() { var d = new DerV(); int v = d.V(); int one = 1; Spec.Assert(one == 2); }
  static void BadIm() { var m = new Im(new Leaf()); int one = 1; Spec.Assert(m.Odd() == !m.L.Odd()); Spec.Assert(one == 2); }
  static void OkIm() { var m = new Im(new Leaf()); Spec.Assert(m.Odd() == !m.L.Odd()); }
}"),
                ("Mut.Odd", "CSV1011"), ("Same.Odd", "CSV1011"), ("MShape.Count", "CSV1011"), ("DerV.V", "CSV1011"),
                ("Leak..ctor", "CSV1015"), ("Self..ctor", "CSV1015"), ("Self2..ctor", "CSV1015"), ("Back..ctor", "CSV1015"), ("Made..ctor", "CSV1015"), ("LeakyBase..ctor", "CSV1015"), ("IniLeak..ctor", "CSV1015"),
                ("F.BadV", "CSV1004"), ("F.BadIm", "CSV1004"));
        }

        /// <summary>Through a base class's fields, a generic class's, a property's getter, an indexer; and ordinary code, asked for none.</summary>
        [Fact]
        public void TheDefaultMeasure_IsOfWhateverReadonlyFieldsHold()
        {
            Expect(Harness.Verify(@"public abstract class Node { [Pure] public abstract bool Odd(); }
public abstract class Binary : Node { public readonly Node L, R; protected Binary(Node l, Node r) { L = l; R = r; } }
public sealed class And : Binary { public And(Node l, Node r) : base(l, r) { } [Pure] public override bool Odd() => L.Odd() && R.Odd(); }
public sealed class Tree<T> { public readonly Tree<T>? L; public readonly T V; public Tree(Tree<T>? l, T v) { L = l; V = v; } [Pure] public int Even() => L == null ? 1 : L.Even() > 0 ? 0 : 1; }
public abstract class Shape { public abstract int Size(); }
public sealed class Wrap : Shape { public Shape? In; public override int Size() => In == null ? 1 : In.Size() > 3 ? 1 : 2; }     // ordinary code: no measure asked for
public sealed class Nil : Shape { public override int Size() => 1; }
public abstract class P { [Pure] public abstract int X { get; } }
public sealed class PM : P { public P? In; [Pure] public override int X => In == null ? 0 : In.X > 0 ? 0 : 1; }
public sealed class PI : P { public readonly P? In; public PI(P? i) { In = i; } [Pure] public override int X => In == null ? 0 : In.X > 0 ? 0 : 1; }
public sealed class Idx { public Idx? N; [Pure] public bool this[int i] => N != null && !N[i]; }"),
                ("PM.get_X", "CSV1011"), ("Idx.get_Item", "CSV1011"));
        }

        /// <summary>A library interface's [Pure] member that the program implements: the same.</summary>
        [Fact]
        public void RecursionThroughALibrarysMember_NeedsAMeasure()
        {
            var (_, r) = SpecAssemblyTests.Use(@"using CsVerify;
public interface INode { [Pure] bool Odd(); }", @"public sealed class Mut : INode { public INode? L; [Pure] public bool Odd() => L == null ? false : !L.Odd(); }
public sealed class Im : INode { public readonly INode L; public Im(INode l) { L = l; } [Pure] public bool Odd() => !L.Odd(); }");
            Expect(r, ("Mut.Odd", "CSV1011"));
        }

        /// <summary>The visitor pattern as it is written, its meaning a [Pure] abstract member: no member is added for the proof.</summary>
        [Fact]
        public void AVisitor_IsProvedByWhatItsMembersPromise()
        {
            Expect(Harness.Verify(@"public interface IVisitor { Expr VisitNum(Num n); Expr VisitAdd(Add a); }
[ContractClassFor(typeof(IVisitor))] internal abstract class IVisitorC : IVisitor {
  public Expr VisitNum(Num n) { Spec.Ensures<Expr>(r => r.Value() == n.Value()); return n; }
  public Expr VisitAdd(Add a) { Spec.Ensures<Expr>(r => r.Value() == a.Value()); return a; } }
public abstract class Expr { [Pure] public abstract int Value(); public abstract Expr Accept(IVisitor v); }
[ContractClassFor(typeof(Expr))] internal abstract class ExprC : Expr { public override Expr Accept(IVisitor v) { Spec.Ensures<Expr>(r => r.Value() == Value()); return this; } }
public sealed class Num : Expr { public readonly int V; public Num(int v) { Spec.Ensures(V == v); V = v; } [Pure] public override int Value() => V; public override Expr Accept(IVisitor v) { return v.VisitNum(this); } }
public sealed class Add : Expr { public readonly Expr L, R; public Add(Expr l, Expr r) { Spec.Ensures(L == l && R == r); L = l; R = r; } [Pure] public override int Value() => unchecked(L.Value() + R.Value()); public override Expr Accept(IVisitor v) { return v.VisitAdd(this); } }
public sealed class Simplify : IVisitor { public Expr VisitNum(Num n) { return n; }
  public Expr VisitAdd(Add a) { var l = a.L.Accept(this); var r = a.R.Accept(this); if (l is Num z && z.V == 0) return r; return new Add(l, r); } }
public sealed class BadSimplify : IVisitor { public Expr VisitNum(Num n) { return n; }
  public Expr VisitAdd(Add a) { var l = a.L.Accept(this); var r = a.R.Accept(this); if (l is Num z && z.V == 1) return r; return new Add(l, r); } }
public static class Use {
  public static void Go() { Expr e = new Add(new Num(1), new Num(2)); var r = e.Accept(new Simplify()); Spec.Assert(r.Value() == 3); }
  public static void Wrong() { Expr e = new Add(new Num(1), new Num(2)); var r = e.Accept(new Simplify()); Spec.Assert(r.Value() == 4); } }"),
                ("BadSimplify.VisitAdd", "CSV1002"), ("Use.Wrong", "CSV1004"));
        }

        /// <summary>A function's value is kept by a call that changes nothing there was, by a constructor and by an allocation; by no other write.</summary>
        [Fact]
        public void AFunctionsValue_IsKeptWhereNothingThereChanges()
        {
            Expect(Harness.Verify(@"using System.Collections.Generic;
public abstract class Q { [Pure] public abstract int Val(); }
public sealed class QM : Q { public int N; [Pure] public override int Val() => N; }
public sealed class Init { public int A = 3; public List<int> B = new(); }
public static class St { public static int S; }
public sealed class QS : Q { [Pure] public override int Val() => St.S; }
public interface IOp { void Go(Q q); void All(Q q); int[] Mk(); }
[ContractClassFor(typeof(IOp))] internal abstract class IOpC : IOp { public void Go(Q q) { } public void All(Q q) { Spec.Modifies(ObjSet.Of(q)); } public int[] Mk() { return null!; } }
public static class KT {
  static void OkGo(IOp o, Q q) { int a = q.Val(); o.Go(q); Spec.Assert(q.Val() == a); }
  static void BadAll(IOp o, Q q) { int a = q.Val(); o.All(q); Spec.Assert(q.Val() == a); }
  static void OkNew(Q q) { int a = q.Val(); var n = new QM(); n.N = 3; var c = new Cl(q); Spec.Assert(c.Q == q); }
  static void OkCtor(Q q) { int a = q.Val(); var c = new Cl(q); Spec.Assert(q.Val() == a); }
  static void BadWrite(QM m, Q q) { Spec.Modifies(ObjSet.Of(m)); int a = q.Val(); m.N = 5; Spec.Assert(q.Val() == a); }
  static void OkAlloc(Q q) { int a = q.Val(); var n = new QM(); Spec.Assert(q.Val() == a); n.N = 3; }
  static void OkAlloc2(Q q) { int a = q.Val(); var n = new Init(); Spec.Assert(q.Val() == a); }
  static void BadOwn(Q q) { var n = new QM(); int a = n.Val(); n.N = 3; int b = n.Val(); Spec.Assert(a == b); }
  static void BadOwn2() { var n = new QM(); int a = n.Val(); SetN(n); var c = new Cl(n); Spec.Assert(n.Val() == a); }
  static void SetN(QM n) { Spec.Modifies(ObjSet.Of(n)); n.N = 4; }
  static void OkOwn2() { var n = new QM(); n.N = 6; var c = new Cl(n); Spec.Assert(n.Val() == 6); }
  static void BadFalse2(Q q) { int a = q.Val(); for (int i = 0; i < 3; i++) { Spec.Invariant(q.Val() == a); var c = new Cl(new QM()); int b = c.Q.Val(); } Spec.Assert(a == a + 1); }
  static void SetS() { St.S = 7; }
  static void BadStatic(QS q) { St.S = 1; int a = q.Val(); SetS(); Spec.Assert(q.Val() == a); }
  static void OkLoop(IOp o, Q q) { int a = q.Val(); for (int i = 0; i < 3; i++) { Spec.Invariant(q.Val() == a); o.Go(q); } Spec.Assert(q.Val() == a); }
  static void BadFalse(IOp o, Q q) { int a = q.Val(); o.Go(q); var c = new Cl(q); o.Mk(); Spec.Assert(a == a + 1); }
}
public sealed class Cl { public readonly Q Q; public Cl(Q q) { Spec.Ensures(Q == q); Q = q; } }"),
                ("KT.BadAll", "CSV1004"), ("KT.BadWrite", "CSV1004"), ("KT.BadOwn", "CSV1004"), ("KT.BadOwn2", "CSV1004"), ("KT.BadFalse", "CSV1004"),
                ("KT.BadStatic", "CSV1004"));
        }

        /// <summary>
        /// Every way out of a foreach disposes of the enumerator, which runs an iterator's finally blocks; and so an
        /// iterator may end at any of its yields, its finally blocks run and nothing after them.
        /// </summary>
        [Fact]
        public void AnEnumeratorLeftEarly_RunsItsFinallyBlocks()
        {
            var r = Harness.Verify(@"using System.Collections.Generic;
public class Cell { public int V; }
public static class FP {
  static IEnumerable<int> Fin(Cell c) { try { yield return 1; yield return 2; } finally { c.V = 9; } }
  public static int BadRet(Cell c) { Spec.Ensures(c.V == 1); foreach (var x in Fin(c)) { c.V = 1; return x; } c.V = 1; return 0; }
  public static void BadBreak(Cell c) { foreach (var x in Fin(c)) { c.V = 1; break; } Spec.Assert(c.V == 1); }
  static IEnumerable<int> BadEarly() { int i = 0; try { yield return 1; i = 1; } finally { int r = 10 / i; } }
  static IEnumerable<int> OkEarly() { int i = 1; try { yield return 1; i = 2; } finally { int r = 10 / i; } }
  static IEnumerable<int> OkNested(int[] xs) { int i = 1; try { foreach (var x in xs) { Spec.Invariant(i == 1 || i == 3); try { yield return x; } finally { i = 3; } } } finally { Spec.Assert(i == 1 || i == 3); } }
  static IEnumerable<int> BadNested(int[] xs) { int i = 1; try { foreach (var x in xs) { Spec.Invariant(i == 1 || i == 3); try { yield return x; } finally { i = 3; } } } finally { Spec.Assert(i == 1); } }
  public static int OkLocal(IEnumerable<int> xs) { Spec.Ensures<int>(r => r >= 0); foreach (var x in xs) { if (x > 0) return x; } return 0; }
  public static int OkCatch(IEnumerable<int> xs) { Spec.Ensures<int>(r => r >= 0); int n = 0; try { foreach (var x in xs) { Spec.Invariant(n >= 0); if (n < 100) n++; if (x == 3) throw new InvalidOperationException(); } } catch (InvalidOperationException) { return n; } return n; }
  public static int OkNestedLoops(IEnumerable<int> xs, IEnumerable<int> ys) { Spec.Ensures<int>(r => r >= 0); foreach (var x in xs) { foreach (var y in ys) { if (y == x && x > 0) return y; if (y < 0) break; } if (x < 0) continue; } return 0; }
  public static int OkDone(IEnumerable<int> xs) { Spec.Ensures<int>(r => r >= 0); int n = 0; foreach (var x in xs) { Spec.Invariant(n >= 0); if (x > n) n = x; } return n; }
  public static void OkHeapAfter(IEnumerable<int> xs, Cell c) { Spec.Modifies(ObjSet.Of(c)); foreach (var x in xs) { if (x == 1) break; } c.V = 4; Spec.Assert(c.V == 4); }
  static IEnumerable<int> OkUnfinished() { int k = 0; try { k = 1; yield return 1; k = 2; yield return 2; k = 3; } finally { Spec.Assert(k >= 1 && k <= 3); } }
  static IEnumerable<int> BadUnfinished() { int k = 0; try { k = 1; yield return 1; k = 2; yield return 2; k = 3; } finally { Spec.Assert(k == 3); } }
  static IEnumerable<int> OkOver(IEnumerable<int> xs) { int k = 0; foreach (var x in xs) { Spec.Invariant(k >= 0); k = 1; yield return x; } Spec.Assert(k >= 0); }
}");
            Expect(r, ("FP.BadRet", "CSV1002"), ("FP.BadBreak", "CSV1004"), ("FP.BadEarly", "CSV1009"), ("FP.BadNested", "CSV1004"), ("FP.BadUnfinished", "CSV1004"));
        }

        /// <summary>The same through a query: one that writes as it is enumerated runs between the rounds, and where the loop is left.</summary>
        [Fact]
        public void AQueryThatWrites_RunsBetweenTheRoundsOfItsLoop()
        {
            var r = Harness.Verify(@"using System.Collections.Generic; using System.Linq;
public class Cell { public int V; }
public static class LL {
  static IEnumerable<int> Fin(Cell c) { try { yield return 1; yield return 2; } finally { c.V = 9; } }
  public static int BadWhere(Cell c) { Spec.Ensures(c.V == 1); foreach (var x in Fin(c).Where(x => x > 0)) { c.V = 1; return x; } c.V = 1; return 0; }
  public static int BadSelect(Cell c) { Spec.Ensures(c.V == 1); foreach (var x in Fin(c).Select(x => x)) { c.V = 1; return x; } c.V = 1; return 0; }
  public static int BadFirst(Cell c) { Spec.Ensures(c.V == 1); c.V = 1; return Fin(c).FirstOrDefault(); }
  public static int BadGoto(Cell c) { Spec.Ensures(c.V == 1); foreach (var x in Fin(c)) { foreach (var y in Fin(c)) { c.V = 1; goto end; } } c.V = 1; end: return 0; }
  public static void BadThrow(Cell c) { Spec.EnsuresOnThrow<InvalidOperationException>(c.V == 1); foreach (var x in Fin(c)) { c.V = 1; throw new InvalidOperationException(); } }
  public static void BadUsing(Cell c) { foreach (var x in In(c)) { c.V = 1; break; } Spec.Assert(c.V == 1); }
  static IEnumerable<int> In(Cell c) { foreach (var x in Fin(c)) { yield return x; } }
  static IEnumerable<int> Mid(Cell c) { yield return 1; c.V = 5; yield return 2; c.V = 6; }
  public static void BadBetween(Cell c) { c.V = 1; foreach (var x in Mid(c).Where(x => x > 0)) { Spec.Invariant(c.V == 1); c.V = 1; } Spec.Assert(c.V == 1); }
  public static void BadLambda(Cell c, int[] xs) { c.V = 1; foreach (var x in xs.Where(x => { c.V = x; return x > 0; })) { Spec.Invariant(c.V == 1); c.V = 1; } Spec.Assert(c.V == 1); }
  static IEnumerable<int> Quiet(int[] xs) { foreach (var x in xs) { yield return x; } }
  public static void OkQuiet(int[] xs) { int n = 0; foreach (var x in Quiet(xs).Where(x => x > 0)) { Spec.Invariant(n >= 0); n = 1; } Spec.Assert(n >= 0); }
  public static int OkArray(int[] xs) { Spec.Ensures<int>(r => r >= 0); foreach (var x in xs.Where(x => x > 0)) { return x; } return 0; }
}");
            foreach (var bad in new[] { "BadWhere", "BadSelect", "BadFirst", "BadGoto", "BadThrow", "BadUsing", "BadBetween", "BadLambda" })
            {
                Assert.NotEmpty(r.Errors("LL." + bad));
            }
            foreach (var ok in new[] { "LL.OkQuiet", "LL.OkArray", "LL.Quiet", "LL.In" })
            {
                Assert.True(r.Errors(ok).Length == 0, r.Explain(ok));
            }
        }

        /// <summary>unchecked in a [Pure] member's definition, and in a specification, wraps around as it does in code.</summary>
        [Fact]
        public void UncheckedArithmetic_WrapsInADefinition()
        {
            Expect(Harness.Verify(@"public static class Un {
  [Pure] static int Inc(int x) => x > 0 ? unchecked(x + 1) : 0;
  [Pure] static int Top(int x) => unchecked(x + 1);
  [Pure] static int Neg(int x) => unchecked(-x);
  [Pure] static int Blk(int x) { unchecked { return x * 2; } }
  [Pure] static int Mix(int x) => unchecked((x + 1) * 2 - checked(1 + 1));
  static int BadB() { Spec.Ensures<int>(r => r == 5); return Inc(int.MaxValue); }
  static int OkB() { Spec.Ensures<int>(r => r == int.MinValue); return Inc(int.MaxValue); }
  static int OkT() { Spec.Ensures<int>(r => r == int.MinValue); return Top(int.MaxValue); }
  static int OkN() { Spec.Ensures<int>(r => r == int.MinValue); return Neg(int.MinValue); }
  static int OkBlk() { Spec.Ensures<int>(r => r == -2); return Blk(int.MaxValue); }
  static int OkM() { Spec.Ensures<int>(r => r == -2); return Mix(int.MaxValue); }
  static int OkS(int x) { Spec.Ensures<int>(r => r == unchecked(x + 1)); return unchecked(x + 1); }
}"), ("Un.BadB", "CSV1002"));
        }

        /// <summary>A definition in a spec assembly keeps the context it was written in.</summary>
        [Fact]
        public void UncheckedArithmetic_WrapsInASpecAssemblysDefinition()
        {
            var (_, r) = SpecAssemblyTests.Use(@"using CsVerify;
public static class Lib {
  [Pure] public static int Next(int x) => unchecked(x + 1);
  [Pure] public static int Twice(int x) { unchecked { return x * 2; } }
}", @"public static class Use {
  public static void Ok() { Spec.Assert(Lib.Next(int.MaxValue) == int.MinValue); Spec.Assert(Lib.Twice(int.MaxValue) == -2); }
  public static void Bad() { int one = 1; Spec.Assert(Lib.Next(int.MaxValue) > 0); Spec.Assert(one == 2); }
}");
            Expect(r, ("Use.Bad", "CSV1004"));
        }

        /// <summary>
        /// == of delegates compares what they call, and the compiler may keep the delegate of a static method or of a
        /// lambda: two aren't known to differ, as delegates or as objects.
        /// </summary>
        [Fact]
        public void TwoDelegates_AreNotKnownToDiffer()
        {
            Expect(Harness.Verify(@"using System;
public static class D
{
    static void M() { }
    static Action Made() => () => { };
    static bool Same<T>(T a, T b) where T : class { Spec.Ensures<bool>(r => r == (a == b)); return a == b; }
    static void BadGroups() { Action a = M; Action b = M; Spec.Assert(a != b); }
    static void BadCode() { Action a = M; Action b = M; var e = a == b; Spec.Assert(!e); }
    static void BadEqual() { Action a = M; Action b = Made(); Spec.Assert(a == b); }
    static void BadObjects() { Action a = M; Action b = M; object x = a, y = b; Spec.Assert(x != y); }
    static void BadGeneric() { Action a = M; Action b = M; var e = Same(a, b); Spec.Assert(!e); }
    static void Itself() { Action a = M; var b = a; Spec.Assert(a == b && a != null); object x = a, y = b; Spec.Assert(x == y); }
    static void Null(Action? a) { Action b = M; var e = a == b; if (e) { Spec.Assert(a != null); } }
    static void Each() { Func<int, int> f = x => x / 2; Func<int, int> g = x => 7; var r = f(4) + g(4); Spec.Assert(r == 9); }
}"), ("D.BadGroups", "CSV1004"), ("D.BadCode", "CSV1004"), ("D.BadEqual", "CSV1004"), ("D.BadObjects", "CSV1004"), ("D.BadGeneric", "CSV1004"));
        }

        /// <summary>
        /// A T : class takes a string or a record, handed over as an object that holds it (its == is of references, not
        /// contents), an exception and a delegate.
        /// </summary>
        [Fact]
        public void AParameterOfReferences_TakesStringsRecordsExceptionsAndDelegates()
        {
            Expect(Harness.Verify(@"using System;
public sealed record R(int A);
public static class G
{
    public static T NotNull<T>(T? o) where T : class { ArgumentNullException.ThrowIfNull(o); return o; }
    public static T Same<T>(T o) where T : class { Spec.Ensures<T>(r => r == o); return o; }
    public static bool Eq<T>(T a, T b) where T : class { Spec.Ensures<bool>(r => r == (a == b)); return a == b; }
    public static T? None<T>(T a) where T : class => null;
    public static int Text(string s) => NotNull<string>(s).Length;
    public static void TextKept(string s) { var t = Same(s); Spec.Assert(t == s); }
    public static int Record(R s) { var t = Same(s); Spec.Assert(t == s && t.A == s.A); return NotNull(s).A; }
    public static void Function(Action a) { NotNull(a); }
    public static int Called(Func<int, int> f) { Func<int, int> g = x => x / 2; var r = Same(g)(4); Spec.Assert(r == 2); return r; }
    public static void Thrown(ArgumentException e) { var x = Same(e); Spec.Assert(x == e); NotNull(e); }
    public static void Tested(string? s) { if (s != null) NotNull(s); }
    public static void Apart(string a, string b) { Spec.Requires(a != b); var e = Eq(a, b); Spec.Assert(!e); }
    public static void BadNull(string? s) { NotNull(s); }
    public static void BadText(string s) { var t = Same(s); Spec.Assert(t == ""x""); }
    public static void BadSame(string a, string b) { Spec.Requires(a == b); var e = Eq(a, b); Spec.Assert(e); }
    public static void BadOther(string a, string b) { Spec.Requires(a == b); var e = Eq(a, b); Spec.Assert(!e); }
    public static void BadRecords(R a, R b) { Spec.Requires(a == b); var e = Eq(a, b); Spec.Assert(e); }
    public static void BadNone(string a) { var t = None(a); Spec.Assert(t != null); }
}"), ("G.BadNull", "CSV1001"), ("G.BadText", "CSV1004"), ("G.BadSame", "CSV1004"), ("G.BadOther", "CSV1004"), ("G.BadRecords", "CSV1004"), ("G.BadNone", "CSV1004"));
        }

        /// <summary>A library's guard writes no array: allowed where the frame is a caller's to rely on (an override, Spec.Modifies).</summary>
        [Fact]
        public void AStringGuard_IsWithinAnyFrame()
        {
            Expect(Harness.Verify(@"using System; using System.IO;
public interface I { void M(string key); }
public class C : I { public void M(string key) { ArgumentException.ThrowIfNullOrEmpty(key); } }
public class V { public virtual void M(string s) { ArgumentException.ThrowIfNullOrWhiteSpace(s); } }
public class W : V { public override void M(string s) { ArgumentException.ThrowIfNullOrEmpty(s); } }
public static class P
{
    public static void Ok(string s, int[] a) { Spec.Modifies(ObjSet.Empty); Spec.Requires(a.Length > 0 && a[0] == 1); ArgumentException.ThrowIfNullOrEmpty(s); Spec.Assert(a[0] == 1); }
    public static int BadRead(Stream s, byte[] b) { Spec.Modifies(ObjSet.Empty); return s.Read(b, 0, 0); }
    public static void BadReverse(int[] a) { Spec.Modifies(ObjSet.Empty); Array.Reverse(a); }
}"), ("P.BadRead", "CSV1017"), ("P.BadReverse", "CSV1017"));
        }
    }
}
