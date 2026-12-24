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
public abstract class P { [Pure] public abstract int Val(); }
public sealed class PS : P { [Pure] public override int Val() => St.S; }
public sealed class Op : IOp { public void Go(Q q) { St.S = 9; } public void All(Q q) { Spec.Modifies(ObjSet.Of(q)); } public int[] Mk() { return new int[1]; } }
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
  static void BadStatic(PS q) { St.S = 1; int a = q.Val(); SetS(); Spec.Assert(q.Val() == a); }
  static void BadStaticGo(IOp o, P p, Q q) { int a = p.Val(); o.Go(q); Spec.Assert(p.Val() == a); }
  static void BadStaticLoop(IOp o, P p, Q q) { int a = p.Val(); for (int i = 0; i < 3; i++) { Spec.Invariant(p.Val() == a); o.Go(q); } }
  static void OkStatic(P p, Q q) { int a = p.Val(); var c = new Cl(q); Spec.Assert(p.Val() == a); }
  static void OkLoop(IOp o, Q q) { int a = q.Val(); for (int i = 0; i < 3; i++) { Spec.Invariant(q.Val() == a); o.Go(q); } Spec.Assert(q.Val() == a); }
  static void BadFalse(IOp o, Q q) { int a = q.Val(); o.Go(q); var c = new Cl(q); o.Mk(); Spec.Assert(a == a + 1); }
}
public sealed class Cl { public readonly Q Q; public Cl(Q q) { Spec.Ensures(Q == q); Q = q; } }"),
                ("KT.BadAll", "CSV1004"), ("KT.BadWrite", "CSV1004"), ("KT.BadOwn", "CSV1004"), ("KT.BadOwn2", "CSV1004"), ("KT.BadFalse", "CSV1004"),
                ("KT.BadStatic", "CSV1004"), ("KT.BadStaticGo", "CSV1004"), ("KT.BadStaticLoop", "CSV1006"));
        }

        /// <summary>
        /// The object a loop's variable holds is one there is, at the loop's head too: so its value is kept by what
        /// changes nothing there was. One made after is none of those, and a write there still counts.
        /// </summary>
        [Fact]
        public void AnObjectALoopAssigns_IsOneThereIs()
        {
            Expect(Harness.Verify(@"public abstract class Q { [Pure] public abstract int Val(); public abstract Q Next(); }
[ContractClassFor(typeof(Q))] internal abstract class QC : Q { public override Q Next() { Spec.Ensures<Q>(r => r.Val() == Val()); return this; } }
public sealed class QM : Q { public int N; [Pure] public override int Val() => N; public override Q Next() => this; }
public static class LV {
  static Q OkFor(Q q, int n) { Spec.Ensures<Q>(r => r.Val() == q.Val()); var x = q; for (int i = 0; i < n; i++) { Spec.Invariant(x.Val() == q.Val()); x = x.Next(); } return x; }
  static void OkNew(Q q, int n) { Q x = q; for (int i = 0; i < n; i++) { Spec.Invariant(i >= 0); var m = new QM(); Spec.Assert(m != x); x = x.Next(); } }
  static void BadNew(int n) { Q x = new QM(); for (int i = 0; i < n; i++) { Spec.Invariant(i >= 0); var m = new QM(); Spec.Assert(m == x); x = m; } }
  static void BadWrite(QM m, int n) { Spec.Modifies(ObjSet.Of(m)); Q x = m; for (int i = 0; i < n; i++) { Spec.Invariant(i >= 0); int a = x.Val(); m.N = i; Spec.Assert(x.Val() == a); x = x.Next(); } }
  static void BadFalse(Q q, int n) { Q? x = null; for (int i = 0; i < n; i++) { Spec.Invariant(i >= 0); x = i == 3 ? null : new QM(); } Spec.Assert(n < 0); }
}"), ("LV.BadNew", "CSV1004"), ("LV.BadWrite", "CSV1004"), ("LV.BadFalse", "CSV1004"));
        }

        /// <summary>A constructor keeps the values of what was there only where it writes none of it: itself, by its base or by an initializer.</summary>
        [Fact]
        public void AConstructorThatWritesAnotherObject_KeepsNoValue()
        {
            Expect(Harness.Verify(@"public abstract class Q { [Pure] public abstract int Val(); }
public sealed class QM : Q { public int N; [Pure] public override int Val() => N; }
public class Sets { public Sets(QM m) { m.N = 7; } }
public sealed class Derived : Sets { public Derived(QM m) : base(m) { } }
public sealed class Init { public static readonly QM S = new(); public int X = Set(); static int Set() { S.N = 9; return 1; } }
public sealed class Quiet { public readonly QM M; public Quiet(QM m) { M = m; } }
public static class K {
  static void BadSets(QM q) { Q p = q; int v = p.Val(); var z = new Sets(q); Spec.Assert(p.Val() == v); }
  static void BadBase(QM q) { Q p = q; int v = p.Val(); var z = new Derived(q); Spec.Assert(p.Val() == v); }
  static void BadInitializer() { Q p = Init.S; int v = p.Val(); var z = new Init(); Spec.Assert(p.Val() == v); }
  static void OkQuiet(QM q) { Q p = q; int v = p.Val(); var z = new Quiet(q); Spec.Assert(p.Val() == v); }
}"), ("K.BadSets", "CSV1004"), ("K.BadBase", "CSV1004"), ("K.BadInitializer", "CSV1004"));
        }

        /// <summary>
        /// A static field is in no object, so no frame is of it: a call that may run anything, a constructor and an
        /// initializer may write one, and a value read of it, however far, is kept only where the field is as it was.
        /// </summary>
        [Fact]
        public void AValueReadOfAStaticField_IsKeptOnlyWhereItIs()
        {
            var r = Harness.Verify(@"public abstract class Q { [Pure] public abstract int Val(); }
public static class G { public static int N; public static int P { get; set; } public static int[] A = new int[1]; public static QM M = new(); [ThreadStatic] public static int T; }
public sealed class QM : Q { public int N; [Pure] public override int Val() => N; }
public sealed class QArr : Q { [Pure] public override int Val() => G.A.Length > 0 ? G.A[0] : 0; }
public sealed class QVia : Q { [Pure] public override int Val() => G.M.N; }
public sealed class QT : Q { [Pure] public override int Val() => Helper(); [Pure] static int Helper() => G.T; }
public sealed class QIn : Q { public readonly Q In; public QIn(Q q) { Spec.Ensures(In == q); In = q; } [Pure] public override int Val() => In.Val(); }
public sealed class QP : Q { [Pure] public override int Val() => G.P; }
public interface IDef { [Pure] int Val(); } public sealed class QDef : IDef { [Pure] public int Val() => G.N; }
public interface IAct { void Go(); }
public sealed class A2 : IAct { public void Go() { G.P = 3; } }
public sealed class A3 : IAct { public void Go() { G.A = new[] { 4 }; } }
public sealed class A4 : IAct { public void Go() { var m = new QM(); m.N = 9; G.M = m; } }
public sealed class A5 : IAct { public void Go() { G.T = 3; } }
public sealed class A6 : IAct { public void Go() { G.N = 3; } }
public class Base { public Base() { Init(); } public virtual void Init() { } } public sealed class Der : Base { public override void Init() { G.N = 5; } }
public sealed class SetsN { public SetsN() { G.N = 5; } } public sealed class SetsI { public int X = Ini(); static int Ini() { G.N = 6; return 1; } }
public class Bx { public Bx(IAct a) { a.Go(); } }
public static class K {
  static void Bad3() { Q q = new QArr(); int v = q.Val(); IAct a = new A3(); a.Go(); Spec.Assert(q.Val() == v); }
  static void Bad4() { Q q = new QVia(); int v = q.Val(); IAct a = new A4(); a.Go(); Spec.Assert(q.Val() == v); }
  static void Bad5() { Q q = new QT(); int v = q.Val(); IAct a = new A5(); a.Go(); Spec.Assert(q.Val() == v); }
  static void Bad6() { Q q = new QIn(new QP()); int v = q.Val(); IAct a = new A2(); a.Go(); Spec.Assert(q.Val() == v); }
  static void Bad7() { IDef q = new QDef(); int v = q.Val(); G.N = 77; Spec.Assert(q.Val() == v); }
  static void Bad8() { IDef q = new QDef(); int v = q.Val(); Base b = new Der(); Spec.Assert(q.Val() == v); }
  static void Bad9() { IDef q = new QDef(); int v = q.Val(); var b = new SetsN(); Spec.Assert(q.Val() == v); }
  static void Bad10() { IDef q = new QDef(); int v = q.Val(); var b = new SetsI(); Spec.Assert(q.Val() == v); }
  static void Bad11(IDef q) { int v = q.Val(); var b = new Bx(new A6()); Spec.Assert(q.Val() == v); }
  static void Bad12() { IDef q = new QDef(); int v = q.Val(); for (int i = 0; i < 2; i++) { IAct a = new A6(); a.Go(); } Spec.Assert(q.Val() == v); }
  static void Bad13() { Q q = new QVia(); int v = q.Val(); G.M.N = v == 0 ? 1 : 0; var z = new QM(); Spec.Assert(q.Val() == v); }
  static void Bad14(IAct a) { IDef q = new QDef(); G.N = 1; a.Go(); Spec.Assert(q.Val() == 1); }
  static void Bad15(IAct a, IDef q, Q p) { int v = q.Val(), w = p.Val(); a.Go(); a.Go(); Spec.Assert(false); }
  static void OkNew(IDef q, Q p) { int v = q.Val(), w = p.Val(); var m = new QM(); Spec.Assert(q.Val() == v && p.Val() == w); }
}");
            Expect(r, ("K.Bad3", "CSV1004"), ("K.Bad4", "CSV1004"), ("K.Bad5", "CSV1004"), ("K.Bad6", "CSV1004"), ("K.Bad7", "CSV1004"), ("K.Bad8", "CSV1004"), ("K.Bad9", "CSV1004"), ("K.Bad10", "CSV1004"), ("K.Bad11", "CSV1004"), ("K.Bad12", "CSV1004"), ("K.Bad13", "CSV1004"), ("K.Bad14", "CSV1004"), ("K.Bad15", "CSV1004"));
        }

        /// <summary>What a query reads by its contract alone, or by what the contract calls, counts too: an override outside the program answers it.</summary>
        [Fact]
        public void AValueWhoseContractReadsAStaticField_IsKeptOnlyWhereItIs()
        {
            Expect(Harness.Verify(@"public static class G { public static int N; public static int P { get; set; } public static readonly int Fixed = 2; [Pure] public static bool IsN(int r) => r == N; }
public abstract class Q { [Pure] public abstract int Val(); }
[ContractClassFor(typeof(Q))] internal abstract class QC : Q { public override int Val() { Spec.Ensures<int>(r => r == G.N); return 0; } }
public abstract class R { [Pure] public abstract int Val(); }
[ContractClassFor(typeof(R))] internal abstract class RC : R { public override int Val() { Spec.Ensures<int>(r => G.IsN(r)); return 0; } }
public abstract class S { [Pure] public abstract int Val(); }
[ContractClassFor(typeof(S))] internal abstract class SC : S { public override int Val() { Spec.Ensures<int>(r => r == G.P); return 0; } }
public abstract class U { [Pure] public abstract int Val(); }
[ContractClassFor(typeof(U))] internal abstract class UC : U { public override int Val() { Spec.Ensures<int>(r => r >= G.Fixed); return 9; } }
public interface IAct { void Go(); }
public sealed class Node { public int X; }
public static class K {
  static void BadField(IAct a, Q q) { int v = q.Val(); a.Go(); Spec.Assert(q.Val() == v); }
  static void BadCalled(IAct a, R q) { int v = q.Val(); a.Go(); Spec.Assert(q.Val() == v); }
  static void BadProperty(IAct a, S q) { int v = q.Val(); a.Go(); Spec.Assert(q.Val() == v); }
  static void OkNew(U u, Q q) { int v = u.Val(), w = q.Val(); var n = new Node(); Spec.Assert(u.Val() == v && q.Val() == w); }
}"), ("K.BadField", "CSV1004"), ("K.BadCalled", "CSV1004"), ("K.BadProperty", "CSV1004"));
        }

        private const string Stream = @"[ContractsFor(typeof(System.IO.MemoryStream))] internal static class StreamC { [Pure] public static long get_Position(System.IO.MemoryStream @this) { Spec.Ensures<long>(r => r >= 0); return 0; } }
";

        /// <summary>
        /// No frame is of what a library keeps in its objects: a call that may change nothing of the program's may still
        /// write to a stream or a collection without a model. A value that may be read of one isn't kept; any other is.
        /// </summary>
        [Fact]
        public void AValueReadOfALibrarysObject_IsKeptByNoCall()
        {
            Expect(Harness.Verify("using System.IO; using System.Collections.Generic; using System.Collections.ObjectModel;\n" + Stream + @"public abstract class Q { [Pure] public abstract int Val(); }
public sealed class QN : Q { public readonly int N; public QN(int n) { Spec.Ensures(N == n); N = n; } [Pure] public override int Val() => N; }
public abstract class W { [Pure] public abstract int Len(); }
public sealed class WS : W { public readonly MemoryStream S; public WS(MemoryStream s) { Spec.Ensures(S == s); S = s; } [Pure] public override int Len() => S.Position > 0 ? 1 : 0; }
public abstract class C { [Pure] public abstract int Cnt(); }
public sealed class CL : C { public readonly IReadOnlyList<int> L; public CL(IReadOnlyList<int> l) { Spec.Ensures(L == l); L = l; } [Pure] public override int Cnt() => L.Count; }
public interface IAct { void Go(Q q); }
public sealed class Log : IAct { readonly MemoryStream _s; readonly Collection<int> _c; public Log(MemoryStream s, Collection<int> c) { _s = s; _c = c; } public void Go(Q q) { _s.WriteByte(1); _c.Add(2); } }
public static class H {
  static void OkVal(IAct a, Q q) { int v = q.Val(); a.Go(q); Spec.Assert(q.Val() == v); }
  static void OkLoop(IAct a, Q q) { int v = q.Val(); for (int i = 0; i < 3; i++) { Spec.Invariant(q.Val() == v); a.Go(q); } Spec.Assert(q.Val() == v); }
  static void OkNew(W w, C c) { int v = w.Len(), n = c.Cnt(); var q = new QN(4); Spec.Assert(w.Len() == v && c.Cnt() == n); }
  static void BadStream(IAct a, W w) { int v = w.Len(); a.Go(new QN(1)); Spec.Assert(w.Len() == v); }
  static void BadCount(IAct a, C c) { int v = c.Cnt(); a.Go(new QN(1)); Spec.Assert(c.Cnt() == v); }
  static void BadMade() { var s = new Collection<int>(); C c = new CL(s); IAct a = new Log(new MemoryStream(), s); int v = c.Cnt(); a.Go(new QN(1)); Spec.Assert(c.Cnt() == v); }
  static void OkAdds(Collection<int> s) { Spec.Modifies(ObjSet.Empty); s.Add(1); }
  static void BadFrame(Collection<int> s) { C c = new CL(s); int v = c.Cnt(); OkAdds(s); Spec.Assert(c.Cnt() == v); }
  static void BadInLoop(Collection<int> s) { Spec.Modifies(ObjSet.Empty); C c = new CL(s); int v = c.Cnt(); for (int i = 0; i < 3; i++) { Spec.Invariant(i >= 0); s.Add(1); } Spec.Assert(c.Cnt() == v); }
}"), ("H.BadStream", "CSV1004"), ("H.BadCount", "CSV1004"), ("H.BadMade", "CSV1004"), ("H.BadFrame", "CSV1004"), ("H.BadInLoop", "CSV1004"));
        }

        /// <summary>Across a package: a library that keeps a value through a call is held to that by every implementation of it.</summary>
        [Fact]
        public void AValueALibraryKeeps_IsReadOfNoOtherLibrarysObject()
        {
            const string library = @"using CsVerify;
public interface IVal { [Pure] int Val(); }
public interface IAct { void Go(); }
public static class Lib { public static int Twice(IVal q, IAct a) { Spec.Ensures<int>(r => r == 0); int v = q.Val(); a.Go(); return unchecked(q.Val() - v); } }";
            var (spec, r) = SpecAssemblyTests.Use(library, Stream + @"
public sealed class Own : IVal { public readonly int N; public Own(int n) { N = n; } [Pure] public int Val() => N; }
public sealed class Nested : IVal { public readonly IVal In; public Nested(IVal v) { In = v; } [Pure] public int Val() { Spec.Decreases(this); return 3; } }
public static class G { public static int N; public static readonly int Fixed = 3; }
public sealed class OfStatic : IVal { [Pure] public int Val() => G.N; }
public sealed class OfConstant : IVal { [Pure] public int Val() => G.Fixed; }
public sealed class OfStream : IVal { public readonly System.IO.MemoryStream S; public OfStream(System.IO.MemoryStream s) { S = s; } [Pure] public int Val() => S.Position > 0 ? 1 : 0; }");
            Assert.Contains("ReadsOnlyOwnState = true", spec.Source);
            var errors = r.AnalyzerErrors.Where(e => e.Id == "CSV1018").Select(e => e.Message).ToList();
            Assert.Contains(errors, e => e.StartsWith("OfStream "));
            Assert.Contains(errors, e => e.StartsWith("OfStatic "));
            Assert.DoesNotContain(errors, e => e.StartsWith("Own ") || e.StartsWith("Nested ") || e.StartsWith("OfConstant "));
            // (a library whose own implementation reads a static field: it keeps no value through a call that may run anything)
            var (own, _) = SpecAssemblyTests.Use(library.Replace("public interface IAct", "public static class S { public static int N; } public sealed class V : IVal { [Pure] public int Val() => S.N; }\npublic interface IAct")
                .Replace("Spec.Ensures<int>(r => r == 0); ", ""), "public static class Q { }");
            Assert.DoesNotContain("ReadsOnlyOwnState = true", own.Source);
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
