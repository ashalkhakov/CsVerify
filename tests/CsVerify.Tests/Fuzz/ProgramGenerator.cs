using System;
using System.Collections.Generic;
using System.Linq;
using System.Text;

namespace CsVerify.Tests.Fuzz
{
    /// <summary>
    /// Random methods for testing the verifier itself, after "Testing Dafny" (Irfan et al., ISSTA 2022). Each method
    /// is rendered three ways: with its specifications (Spec.Requires, Spec.Ensures, Spec.Assert) for the verifier,
    /// with them as run-time checks, and with every assertion slot and candidate postcondition recorded (the probe).
    ///
    /// Methods take (int a, int b, int[] xs, Cell c, Cell? d, string t) and return an int; d may be null, c itself, or another
    /// cell. Their preconditions either pin every input to a constant (the verifier is then all but exact, so true
    /// assertions verify, which is what makes the test bite) or bound them. Bodies have:
    /// <list type="bullet">
    /// <item>integers: arithmetic (multiplication by constants), Math, conditionals, array reads and writes, LINQ;</item>
    /// <item>objects: field reads and writes through c, d (aliased or not, null or not) and new cells;</item>
    /// <item>floats: doubles from the integers, rounding, NaN, Sqrt, and casts back to int (which must fit);</item>
    /// <item>exceptions: throw, try/catch of the program's Escape, checked arithmetic caught as OverflowException;</item>
    /// <item>data records: Pt(X, Y), its fields and its value equality;</item>
    /// <item>bits: bitwise operators and shifts;</item>
    /// <item>strings: an input, literals, concatenation, Substring, characters, library methods, foreach;</item>
    /// <item>ifs, for loops over xs, and assertions.</item>
    /// </list>
    /// </summary>
    public sealed class ProgramGenerator
    {
        private readonly Random _r;
        private Pools _p = new Pools();
        private int _fresh;
        private int _depth;
        private bool _inLoop;
        private int _slots;
        private bool _spec; // (in a specification: no LINQ, which is not [Pure])
        private bool _pinned; // (the method's inputs are constants)
        private int _tries;   // (try blocks in this method)
        private bool _inPost; // (in a postcondition: Spec.Old may be read)
        private bool _async;  // (the method is async)
        // (one method in so many is async: CSVERIFY_FUZZ_ASYNC sets it, for a soak of await)
        private static readonly int AsyncOneIn = int.TryParse(System.Environment.GetEnvironmentVariable("CSVERIFY_FUZZ_ASYNC"), out var n) && n > 0 ? n : 6;
        private int _index;   // (its number: it may call the methods before it)
        private HashSet<string> _callees = new HashSet<string>();
        private readonly HashSet<int> _asyncMethods = new HashSet<int>();
        // (each method's precondition's shape: a call is made only where the caller's precondition implies the callee's)
        private readonly Dictionary<int, (bool pinned, int bound, int minLength)> _shapes = new Dictionary<int, (bool, int, int)>();
        private int _bound, _minLength; // (this method's: for pinned ones, the largest value and the array's length)
        private HashSet<int> _staticSlots = new HashSet<int>();

        /// <summary>The most statements a body has (a soak can ask for bigger programs).</summary>
        public int Size = 4;

        public ProgramGenerator(int seed) { _r = new Random(seed); }

        public enum Mode { Verify, Run, Probe }

        /// <summary>
        /// What both the verified and the running program declare: the types, and a library of helpers with real
        /// contracts for the methods to call (frames, array permissions, an owned class with an invariant, a [Pure]
        /// function). The helpers are verified too, in every batch.
        /// </summary>
        public const string Prelude = @"
public sealed class Cell { public int V; }
public sealed record Pt(int X, int Y);

// a closed hierarchy of data records: an algebraic data type
public abstract record Shape
{
    private Shape() { }
    public sealed record Dot(int X) : Shape;
    public sealed record Seg(int Lo, int Hi) : Shape;
    public sealed record Pair(Shape L, Shape R) : Shape;
}

// a record with an invariant: proved where one is made, known wherever one is read
public sealed record Range(int Lo, int Hi)
{
    [Invariant, Pure] public bool Valid() => Lo <= Hi;
}

// an immutable class with an invariant: proved where each is made, assumed wherever its fields are read
public sealed class Frac
{
    public readonly int N, D;

    [Invariant, Pure] public bool Valid() => D > 0;

    public Frac(int n, int d)
    {
        Spec.Requires(d > 0);
        Spec.Ensures(N == n && D == d);
        N = n;
        D = d;
    }
}

// single fields of an owned object, lent apart: a call that gets one changes only it
[Owned]
public sealed class Particle { public int Pos; public int Speed; }

public static class FP
{
    public static void Move(Particle p, int by)
    {
        Spec.Requires(Spec.Acc(p, nameof(Particle.Pos)) && -1000 <= by && by <= 1000 && -1000000 <= p.Pos && p.Pos <= 1000000);
        Spec.Ensures(Spec.Acc(p, nameof(Particle.Pos)) && p.Pos == Spec.Old(p.Pos) + by);
        p.Pos += by;
    }

    public static void Accelerate(Particle p)
    {
        Spec.Requires(Spec.Acc(p, nameof(Particle.Speed)) && p.Speed < 1000);
        Spec.Ensures(Spec.Acc(p, nameof(Particle.Speed)) && p.Speed == Spec.Old(p.Speed) + 1);
        p.Speed++;
    }
}

// a recursive predicate: a list segment's nodes' permissions (ATS's slseg_v)
[Owned]
public sealed class LNode
{
    public int Val;
    public LNode? Next;

    public LNode(int val, LNode? next)
    {
        Spec.Ensures(Val == val && Next == next);
        Val = val;
        Next = next;
    }
}

public static class LS
{
    [Predicate]
    public static bool Seg(LNode? from, LNode? to, int n) =>
        n == 0 ? from == to : n > 0 && from != null && Spec.Acc(from) && Seg(from.Next, to, n - 1);

    public static LNode Cons(int val, LNode? list, int n)
    {
        Spec.Requires(n >= 0 && n < 1000 && Seg(list, null, n));
        Spec.Ensures((LNode r) => Seg(r, null, n + 1));
        var node = Own.New(new LNode(val, list), out var view);
        Own.ToAcc(view);
        Spec.Fold(Seg(node, null, n + 1));
        return node;
    }
}

// async: a contract of what the task gives, and an await, after which what the method does not hold is forgotten
public static class AH
{
    public static async System.Threading.Tasks.Task<int> TwiceAsync(int x)
    {
        Spec.Requires(0 <= x && x <= 1000);
        Spec.Ensures((int r) => r == 2 * x);
        await System.Threading.Tasks.Task.Yield();
        return 2 * x;
    }
}

// properties with code, and a constructor with a contract
public sealed class Meter
{
    public int Base { get; private set; }

    public Meter(int b)
    {
        Spec.Requires(0 <= b && b <= 1000);
        Spec.Ensures(Base == b);
        Base = b;
    }

    public int Doubled
    {
        get
        {
            Spec.Requires(0 <= Base && Base <= 1000);
            Spec.Ensures((int r) => r == 2 * Base);
            return 2 * Base;
        }
    }

    public int Level
    {
        get { Spec.Ensures((int r) => r == Base); return Base; }
        set { Spec.Requires(0 <= value && value <= 1000); Spec.Ensures(Base == value); Base = value; }
    }
}

// a static field: a field of one statics object
public static class Totals { public static int Total; }

// a deeper hierarchy: each override checked against the contract it inherits
public class Base3
{
    public virtual int F(int k)
    {
        Spec.Requires(0 <= k && k <= 100);
        Spec.Ensures((int r) => k < r && r <= k + 5);
        return k + 1;
    }
}

public class Mid : Base3
{
    public override int F(int k) => k + 2;
}

public sealed class Leaf : Mid
{
    public override int F(int k) => k + 3;
}

// an abstract class: its contract in a contract class, an override checked against it
public abstract class Tool
{
    public abstract int Use(int k);
}

[ContractClassFor(typeof(Tool))]
internal abstract class ToolContract : Tool
{
    public override int Use(int k)
    {
        Spec.Requires(0 <= k && k <= 100);
        Spec.Ensures((int r) => k <= r && r <= k + 5);
        return 0;
    }
}

public sealed class Hammer : Tool
{
    public override int Use(int k) => k + 1;
}

// a generic data type: one for every element type
public abstract record Opt<T>
{
    private Opt() { }
    public sealed record Some(T V) : Opt<T>;
    public sealed record None() : Opt<T>;
}

// a linear package: a view and its object, kept together, with an invariant tying them
[Linear]
public readonly record struct Wallet(Own<Account> View, Account Obj)
{
    [Invariant, GhostFunction] public bool Valid() => View.Obj.Value == Obj;
}

public static class Misc
{
    // a struct member, or any variable, by reference
    public static void Inc(ref int x)
    {
        Spec.Requires(x < 1000000);
        Spec.Ensures(x == Spec.Old(x) + 1);
        x++;
    }

    [GhostFunction] public static int Sq(int n) => n * n;
}

// a mutable struct: a value, copied by assignment
public struct Pos { public int X; public int Y; }

public static class Sh
{
    [Pure] public static int Kind(Shape s) => s switch { Shape.Dot => 0, Shape.Seg => 1, Shape.Pair => 2 };
}
public sealed class Escape : Exception { }

public static class H
{
    // changes only x, by k
    public static void Bump(Cell x, int k)
    {
        Spec.Requires(-1000 <= k && k <= 1000 && -100000 <= x.V && x.V <= 100000);
        Spec.Modifies(ObjSet.Of(x));
        Spec.Ensures(x.V == Spec.Old(x.V) + k);
        x.V = x.V + k;
    }

    // changes only x, saying nothing of how
    public static void Scramble(Cell x)
    {
        Spec.Modifies(ObjSet.Of(x));
        x.V = 7;
    }

    // writes only a[i]: the permission to that cell
    public static void SetCell(int[] a, int i, int v)
    {
        Spec.Requires(0 <= i && i < a.Length && Spec.Acc(a, i, i + 1));
        Spec.Ensures(Spec.Acc(a, i, i + 1) && a[i] == v);
        a[i] = v;
    }

    [Pure]
    public static int Twice(int x)
    {
        Spec.Requires(-100000 <= x && x <= 100000);
        return 2 * x;
    }
}

// owned (ATS style): written only through its view, never overdrawn
[Owned]
public sealed class Account
{
    public int Balance;

    [Invariant, Pure] public bool Valid() => Balance >= 0;

    public Account(int initial)
    {
        Spec.Requires(0 <= initial && initial <= 100000);
        Spec.Ensures(Balance == initial);
        Balance = initial;
    }

    public void Deposit(int amount)
    {
        Spec.Requires(0 <= amount && amount <= 1000 && Balance <= 100000);
        Spec.Ensures(Balance == Spec.Old(Balance) + amount);
        Balance = Balance + amount;
    }

    public void Withdraw(int amount)
    {
        Spec.Requires(0 <= amount && amount <= Balance);
        Spec.Ensures(Balance == Spec.Old(Balance) - amount);
        Balance = Balance - amount;
    }

    // two views in hand: two different accounts
    public static void Transfer(Account from, ref Own<Account> fromView, Account to, ref Own<Account> toView, int amount)
    {
        Spec.Requires(fromView.Obj.Value == from && toView.Obj.Value == to);
        Spec.Requires(0 <= amount && amount <= from.Balance && to.Balance <= 100000 && amount <= 1000);
        Spec.Ensures(from.Balance == Spec.Old(from.Balance) - amount && to.Balance == Spec.Old(to.Balance) + amount);
        from.Withdraw(amount);
        to.Deposit(amount);
    }
}

// an ownership tree: a box owns the box inside it, and its invariant reads that one, one level down
[Owned]
public sealed class Box
{
    public int Val;
    [Owns] public Box? Inner;

    [Invariant, Pure] public bool Valid() => Val >= 0 && (Inner == null || Inner.Val <= Val);

    public Box(int v)
    {
        Spec.Requires(0 <= v && v <= 100000);
        Spec.Ensures(Val == v && Inner == null);
        Val = v;
    }
}

// a node a predicate holds the permission to
[Owned]
public sealed class Node
{
    public int Val;

    public Node(int v)
    {
        Spec.Ensures(Val == v);
        Val = v;
    }
}

public static class Preds
{
    // two nodes' permissions, and their order: folded, nobody writes them
    [Predicate]
    public static bool Ordered(Node a, Node b) => Spec.Acc(a) && Spec.Acc(b) && a.Val <= b.Val;

    // a reader with a share: the invariant holds, and nobody writes the account meanwhile
    public static int Peek(in Shared<Account> s, Account a)
    {
        Spec.Requires(s.Obj.Value == a);
        Spec.Ensures((int r) => r == a.Balance && r >= 0);
        return a.Balance;
    }
}

// recursion and induction: Tri unfolds one level per use; the lemma, erased from the program, gives all of it
public static class L
{
    [Pure]
    public static int Tri(int n)
    {
        Spec.Requires(0 <= n && n <= 1000);
        Spec.Ensures((int r) => 0 <= r && r <= 1000 * n);
        Spec.Decreases(n);
        return n == 0 ? 0 : n + Tri(n - 1);
    }

    // monotone, by induction on the gap
    [Lemma, Conditional(Spec.Symbol)]
    public static void TriMono(int m, int n)
    {
        Spec.Requires(0 <= m && m <= n && n <= 1000);
        Spec.Ensures(Tri(m) <= Tri(n));
        Spec.Decreases(n - m);
        if (m < n) TriMono(m, n - 1);
    }

    [Lemma, Conditional(Spec.Symbol)]
    public static void TriFormula(int n)
    {
        Spec.Requires(0 <= n && n <= 1000);
        Spec.Ensures(2 * Tri(n) == n * (n + 1));
        Spec.Decreases(n);
        // (n (n + 1) = n (n - 1) + 2 n: the step's product, stated)
        if (n > 0) { TriFormula(n - 1); Arith.MulDistributes(n, n - 1, 2); }
    }
}

// virtual calls: the base's contract, which the override inherits and is checked against; a [Pure] virtual query
public class Counter
{
    public virtual int Next(int k)
    {
        Spec.Requires(0 <= k && k <= 1000);
        Spec.Ensures((int r) => k < r && r <= 2 * k + 1);
        return k + 1;
    }

    [Pure] public virtual int Weight() => 1;
}

public sealed class Doubler : Counter
{
    public override int Next(int k) => 2 * k + 1;

    [Pure] public override int Weight() => 2;
}

// an interface, its contract in a contract class, and two implementations checked against it
public interface IGauge
{
    int Read(int k);
    [Pure] int Scale();
}

[ContractClassFor(typeof(IGauge))]
internal abstract class IGaugeContract : IGauge
{
    public int Read(int k)
    {
        Spec.Requires(0 <= k && k <= 1000);
        Spec.Ensures((int r) => k <= r && r <= k + 10);
        return 0;
    }

    public int Scale()
    {
        Spec.Ensures((int r) => 1 <= r && r <= 3);
        return 0;
    }
}

public sealed class Exact : IGauge
{
    public int Read(int k) => k;
    [Pure] public int Scale() => 1;
}

public sealed class Plus : IGauge
{
    public int Read(int k) => k + 10;
    [Pure] public int Scale() => 3;
}

// dynamic frames (Dafny's Valid()/Repr): two cells of its own; a change to one Duo leaves every other object
public sealed class Duo
{
    public Cell? A, B;
    public Ghost<ObjSet> Repr;

    [GhostFunction] public bool Valid()
    {
        Spec.Reads(Repr.Value.Add(this));
        return Repr.Value.Contains(this) && A != null && B != null && A != B && Repr.Value.Contains(A) && Repr.Value.Contains(B);
    }

    public Duo()
    {
        Spec.Ensures(Valid() && A!.V == 0 && B!.V == 0 && Spec.Fresh(Repr.Value));
        A = new Cell();
        B = new Cell();
        Repr = Ghost.Of(ObjSet.Of(this).Add(A).Add(B));
    }

    public void IncA()
    {
        Spec.Requires(Valid() && A!.V < 1000);
        Spec.Modifies(Repr.Value);
        Spec.Ensures(Valid() && Repr.Value == Spec.Old(Repr.Value) && A!.V == Spec.Old(A!.V) + 1 && B!.V == Spec.Old(B!.V));
        A!.V++;
    }

    public void Swap()
    {
        Spec.Requires(Valid());
        Spec.Modifies(Repr.Value);
        Spec.Ensures(Valid() && Repr.Value == Spec.Old(Repr.Value) && A == Spec.Old(B) && B == Spec.Old(A));
        var t = A; A = B; B = t;
    }
}
";

        /// <summary>An input: d is null (DMode 0), c itself (1), or a cell of its own (2).</summary>
        public sealed class Input
        {
            public int A, B, CV, DMode, DV;
            public int[] Xs;
            public string T = "";
            public object[] Arguments() => new object[] { A, B, Xs.ToArray(), CV, DMode, DV, T };
            public override string ToString() =>
                $"a = {A}, b = {B}, xs = [{string.Join(", ", Xs)}], c.V = {CV}, d = {(DMode == 0 ? "null" : DMode == 1 ? "c" : $"a cell with V = {DV}")}, t = \"{T}\"";
        }

        /// <summary>
        /// One method: its precondition, body (assertion slots numbered), result and candidate postconditions, and
        /// inputs: those the probe runs on, and fresh ones to check a verified method on.
        /// </summary>
        public sealed class Method
        {
            public string Name;
            public bool Pinned;
            public bool Async;                                // (an async method: awaits, and its contract is of what its task gives)
            public HashSet<string> Callees = new HashSet<string>(); // (the generated methods it calls: it is verified only if they are)
            internal string Pre, Result;
            internal List<Stmt> Body;
            public List<string> Posts = new List<string>();
            public List<string> ThrowPosts = new List<string>(); // (candidate EnsuresOnThrow<Escape> conditions)
            public int Slots;
            public HashSet<int> StaticSlots = new HashSet<int>(); // (ghost assertions true by construction: their negation may be planted)
            public List<Input> Inputs = new List<Input>();
            public List<Input> Fresh = new List<Input>();

            /// <summary>
            /// The method as the verifier sees it (Mode.Verify), with checks (Mode.Run), or recording every slot and
            /// candidate postcondition (Mode.Probe): with the slots in keep (and planted), and the postcondition post.
            /// Run and probe renderings add an entry, name + "_", that makes the cells from integers.
            /// </summary>
            public string Render(Mode mode, string name, ISet<int> keep = null, int planted = -1, int post = -1, int throwPost = -1)
            {
                var sb = new StringBuilder();
                if (mode != Mode.Verify)
                {
                    // (the entry makes the cells, and checks or records what holds when the method leaves by Escape)
                    sb.AppendLine($"    public static int {name}_(int a, int b, int[] xs, int cv, int dmode, int dv, string t)");
                    sb.AppendLine("    {");
                    sb.AppendLine("        var c = new Cell { V = cv };");
                    sb.AppendLine("        var d = dmode == 0 ? null : dmode == 1 ? c : new Cell { V = dv };");
                    sb.AppendLine($"        try {{ return {name}(a, b, xs, c, d, t){(Async ? ".GetAwaiter().GetResult()" : "")}; }}");
                    sb.AppendLine("        catch (Escape)");
                    sb.AppendLine("        {");
                    if (mode == Mode.Probe)
                        for (int k = 0; k < ThrowPosts.Count; k++) sb.AppendLine($"            Probe.ThrowPost({k}, () => {ThrowPosts[k]});");
                    else if (throwPost >= 0) sb.AppendLine($"            if (!({ThrowPosts[throwPost]})) throw new Failed(\"EnsuresOnThrow\");");
                    sb.AppendLine("            throw;");
                    sb.AppendLine("        }");
                    sb.AppendLine("    }");
                }
                sb.AppendLine($"    public static {(Async ? "async System.Threading.Tasks.Task<int>" : "int")} {name}(int a, int b, int[] xs, Cell c, Cell{(mode == Mode.Verify ? "?" : "")} d, string t)");
                sb.AppendLine("    {");
                if (mode == Mode.Verify)
                {
                    sb.AppendLine($"        Spec.Requires({Pre});");
                    if (post >= 0) sb.AppendLine($"        Spec.Ensures<int>(r => {Old(Posts[post], mode)});");
                    if (throwPost >= 0) sb.AppendLine($"        Spec.EnsuresOnThrow<Escape>({ThrowPosts[throwPost]});");
                }
                // (an input the precondition does not admit is skipped; but in a call from another method, that its
                // precondition fails is what the caller's verification said could not happen)
                else sb.AppendLine($"        if (!({Pre.Replace("Spec.Forall", "RT.Forall")})) throw RT.Depth == 0 ? new Skip() : new Failed(\"a callee's precondition\");");
                bool Kept(int id) => mode == Mode.Probe || keep != null && keep.Contains(id) || id == planted;
                // (Spec.Old: in the program that runs, the values the method began with)
                if (mode != Mode.Verify) sb.AppendLine("        int __oc = c.V; int __ox = xs.Length > 0 ? xs[0] : 0;");
                foreach (var st in Body) Emit(sb, st, 2, mode, Kept, planted, name);
                if (mode == Mode.Verify) sb.AppendLine($"        return {Result};");
                else
                {
                    sb.AppendLine($"        int r = {Result};");
                    if (mode == Mode.Run && post >= 0) sb.AppendLine($"        if (!({Old(Posts[post], mode)})) throw new Failed(\"the postcondition\");");
                    if (mode == Mode.Probe)
                        for (int k = 0; k < Posts.Count; k++) sb.AppendLine($"        Probe.Post({k}, () => {Old(Posts[k], mode)});");
                    sb.AppendLine("        return r;");
                }
                sb.AppendLine("    }");
                return sb.ToString();
            }
        }

        /// <summary>A postcondition's Spec.Old: the old values themselves, where the program runs.</summary>
        private static string Old(string post, Mode mode) => mode == Mode.Verify
            ? post.Replace("⟪oc⟫", "Spec.Old(c.V)").Replace("⟪ox⟫", "Spec.Old(xs.Length > 0 ? xs[0] : 0)")
            : post.Replace("⟪oc⟫", "__oc").Replace("⟪ox⟫", "__ox");

        /// <summary>The variables in scope, by type.</summary>
        private sealed class Pools
        {
            public List<string> Ints = new List<string>(), Doubles = new List<string>(), Cells = new List<string>(), Pts = new List<string>();
            public List<string> Accounts = new List<string>(); // (owned: account oK, its view wK)
            public List<(string share, string account)> Shares = new List<(string, string)>();
            public List<string> Boxes = new List<string>();    // (boxes bK readable; those in Held have their view uK in hand)
            public List<string> Held = new List<string>();
            public List<string> Nodes = new List<string>();    // (nodes qK whose permission is in hand, or folded)
            public List<(string, string)> Folded = new List<(string, string)>();
            public List<string> Counters = new List<string>(); // (a Counter or a Doubler)
            public List<string> Gauges = new List<string>();   // (an Exact or a Plus, as an IGauge)
            public List<string> Duos = new List<string>();     // (dynamic frames)
            public List<string> Mems = new List<string>();     // (Mem cells: pointer ptrK, view mK)
            public List<string> Lists = new List<string>(), Maps = new List<string>(), Sets = new List<string>(), Stacks = new List<string>();
            public List<string> Strings = new List<string>(), Nullables = new List<string>();
            public List<string> Shapes = new List<string>(), Ranges = new List<string>(), Positions = new List<string>();
            public List<string> Grids = new List<string>(); // (int[2, 3])
            public List<string> Fracs = new List<string>();
            public List<string> Particles = new List<string>(), MemArrays = new List<string>(), Segs = new List<string>(), Builders = new List<string>();
            public List<string> Meters = new List<string>(), Queues = new List<string>(), Opts = new List<string>(), Floats = new List<string>();
            public Pools Copy() => new Pools
            {
                Ints = Ints.ToList(), Doubles = Doubles.ToList(), Cells = Cells.ToList(), Pts = Pts.ToList(), Accounts = Accounts.ToList(),
                Shares = Shares.ToList(), Boxes = Boxes.ToList(), Held = Held.ToList(), Nodes = Nodes.ToList(), Folded = Folded.ToList(),
                Counters = Counters.ToList(), Gauges = Gauges.ToList(), Duos = Duos.ToList(), Mems = Mems.ToList(),
                Lists = Lists.ToList(), Maps = Maps.ToList(), Sets = Sets.ToList(), Stacks = Stacks.ToList(), Strings = Strings.ToList(), Nullables = Nullables.ToList(),
                Shapes = Shapes.ToList(), Ranges = Ranges.ToList(), Positions = Positions.ToList(), Grids = Grids.ToList(), Fracs = Fracs.ToList(),
                Particles = Particles.ToList(), MemArrays = MemArrays.ToList(), Segs = Segs.ToList(), Builders = Builders.ToList(),
                Meters = Meters.ToList(), Queues = Queues.ToList(), Opts = Opts.ToList(), Floats = Floats.ToList(),
            };
            public IEnumerable<string> Writable => Nodes.Where(n => !Folded.Any(f => f.Item1 == n || f.Item2 == n));
        }

        public Method Next(string name)
        {
            _fresh = 0;
            _slots = 0;
            _tries = 0;
            _staticSlots = new HashSet<int>();
            var m = new Method { Name = name };
            m.Pinned = _pinned = _r.Next(3) > 0;
            m.Async = _async = _r.Next(AsyncOneIn) == 0;
            _index = int.Parse(name.Substring(1));
            _callees = m.Callees;
            if (m.Pinned)
            {
                var input = new Input { A = Small(), B = Small(), Xs = Enumerable.Range(0, _r.Next(5)).Select(_ => Small()).ToArray(), CV = Small(), DMode = _r.Next(3), DV = Small() };
                string dPre = input.DMode == 0 ? "d == null" : input.DMode == 1 ? "d == c" : $"d != null && d != c && d.V == {input.DV}";
                m.Pre = $"a == {input.A} && b == {input.B} && xs.Length == {input.Xs.Length}" + string.Concat(input.Xs.Select((x, i) => $" && xs[{i}] == {x}")) +
                        $" && c.V == {input.CV} && {dPre}";
                input.T = Text();
                m.Pre += $" && t == \"{input.T}\"";
                _bound = new[] { input.A, input.B, input.CV, input.DV }.Concat(input.Xs).Select(Math.Abs).Max();
                _minLength = input.Xs.Length;
                m.Inputs.Add(input);
            }
            else
            {
                int bound = new[] { 10, 100, 1000 }[_r.Next(3)];
                m.Pre = $"-{bound} <= a && a <= {bound} && -{bound} <= b && b <= {bound} && Spec.Forall(0, xs.Length, i => -{bound} <= xs[i] && xs[i] <= {bound})" +
                        $" && -{bound} <= c.V && c.V <= {bound} && (d == null || -{bound} <= d.V && d.V <= {bound})";
                int minLength = _r.Next(2) == 0 ? _r.Next(1, 3) : 0;
                if (minLength > 0) m.Pre += $" && xs.Length >= {minLength}";
                _bound = bound;
                _minLength = minLength;
                int Any() => _r.Next(-bound, bound + 1);
                int Extreme() => _r.Next(2) == 0 ? bound : -bound;
                // (the extremes too: where overflow and off-by-one live)
                Input Make(Func<int> v) => new Input { A = v(), B = v(), Xs = Enumerable.Range(0, _r.Next(minLength, 6)).Select(_ => v()).ToArray(), CV = v(), DMode = _r.Next(3), DV = v() };
                Input WithText(Input input) { input.T = Text(); return input; }
                for (int k = 0; k < 30; k++) m.Inputs.Add(WithText(Make(k % 5 == 0 ? (Func<int>)Extreme : Any)));
                for (int k = 0; k < 60; k++) m.Fresh.Add(WithText(Make(k % 5 == 0 ? (Func<int>)Extreme : Any)));
            }
            _p = new Pools();
            _p.Ints.Add("a");
            _p.Ints.Add("b");
            _p.Cells.Add("c");
            _p.Strings.Add("t");
            // (a call first, sometimes: before the body changes what the callee's precondition is about)
            var first = _index > 0 && _r.Next(3) == 0 ? CallStatement() : null;
            m.Body = Block(_r.Next(1, 1 + Size));
            if (first != null) m.Body.Insert(0, first);
            m.Result = Int(2);
            // (a postcondition is stated before the body's locals)
            _p = new Pools();
            _p.Ints.Add("a");
            _p.Ints.Add("b");
            _p.Cells.Add("c");
            _p.Strings.Add("t");
            _inPost = true;
            for (int k = 0; k < 4; k++) m.Posts.Add(Spec(() => Bool(2, "r")));
            _inPost = false;
            for (int k = 0; k < 2; k++) m.ThrowPosts.Add(Spec(() => Bool(1, null)));
            m.Slots = _slots;
            m.StaticSlots = _staticSlots;
            if (m.Async) _asyncMethods.Add(_index);
            _shapes[_index] = (m.Pinned, _bound, _minLength);
            return m;
        }

        private string Spec(Func<string> make)
        {
            _spec = true;
            try { return make(); }
            finally { _spec = false; }
        }

        /// <summary>A string input: short, over few characters, so that they repeat and match.</summary>
        private string Text() => new[] { "", "a", "b", "ab", "ba", "aa", "abc", "aba", "hello", "a0" }[_r.Next(10)];

        private int Small() => _r.Next(10) < 8 ? _r.Next(-5, 10) : _r.Next(-100, 100);

        private T Pick<T>(List<T> list) => list[_r.Next(list.Count)];

        // ------------------------------------------------------------------ statements

        internal abstract class Stmt { }
        internal sealed class Line : Stmt { public string Text; }                       // a simple statement
        internal sealed class If : Stmt { public string Cond; public List<Stmt> Then, Else; }
        internal sealed class For : Stmt { public string Var; public List<Stmt> Body; public List<Assert> Invariants = new List<Assert>(); public int Measure = -1; }
        internal sealed class Foreach : Stmt { public string Var, Over, Type = "var"; public List<Stmt> Body; }
        internal sealed class Try : Stmt { public List<Stmt> Body, Handler; public string Catches; public bool Rethrow; }
        internal sealed class Assert : Stmt { public string Cond; public int Id; }
        /// <summary>Ghost code and an assertion about it, true by construction (its negation is what may be planted).</summary>
        internal sealed class GhostCheck : Stmt { public string Template, True, False; public int Id; }

        private readonly Stack<Pools> _scopes = new Stack<Pools>();
        private static readonly int[] Simple = Enumerable.Range(0, 9).Concat(Enumerable.Range(13, 31)).Concat(new[] { 37, 37, 42, 21, 21 }).ToArray();

        private List<Stmt> Block(int n)
        {
            var saved = _p.Copy();
            _scopes.Push(saved);
            var list = new List<Stmt>();
            for (int k = 0; k < n; k++) list.Add(Statement());
            // (what the block made is given back at its end, shares before views: each is linear, and must not be lost)
            foreach (var (sh, acct) in _p.Shares.Except(saved.Shares)) list.Add(new Line { Text = $"Own.Unshare(ref w{acct.Substring(1)}, {sh});" });
            foreach (var o in _p.Accounts.Except(saved.Accounts)) list.Add(new Line { Text = $"Own.Drop(w{o.Substring(1)});" });
            foreach (var b in _p.Held.Except(saved.Held).Where(b => !saved.Boxes.Contains(b))) list.Add(new Line { Text = $"Own.Drop(u{b.Substring(1)});" });
            foreach (var m in _p.Mems.Except(saved.Mems)) list.Add(new Line { Text = $"Mem.Free(m{m}, ptr{m});" });
            foreach (var pt in _p.Particles.Except(saved.Particles)) list.Add(new Line { Text = $"Own.Drop(zp{pt.Substring(2)});" });
            foreach (var ma in _p.MemArrays.Except(saved.MemArrays)) list.Add(new Line { Text = $"Mem.FreeArray(gc{ma}, av{ma}, ap{ma});" });
            _scopes.Pop();
            _p = saved; // (a block's declarations end with it)
            return list;
        }

        private Stmt Statement()
        {
            _depth++;
            try
            {
                // (simple statements 0..8 and 13..43; compound ones 9..12 only near the top)
                int pick = _depth <= 1 && _r.Next(5) == 0 ? 9 + _r.Next(4) : Simple[_r.Next(Simple.Length)];
                if (pick <= 2 && _r.Next(2) == 0) pick = 13 + _r.Next(31); // (calls, objects, collections more often)
                if (pick == 13 && _p.Accounts.Count == 1 && _r.Next(2) == 0) pick = 14;
                switch (pick)
                {
                    case 0:
                    {
                        var v = "v" + _fresh++;
                        var s = new Line { Text = $"int {v} = {Int(2)};" };
                        _p.Ints.Add(v);
                        return s;
                    }
                    case 1:
                    {
                        var targets = _p.Ints.Where(l => l.StartsWith("v")).ToList();
                        if (targets.Count == 0) goto case 0;
                        return new Line { Text = $"{Pick(targets)} = {Int(2)};" };
                    }
                    case 2: return new Line { Text = $"if (xs.Length > 0) xs[{Index()}] = {Int(1)};" };
                    case 3: return new Assert { Cond = Spec(() => Bool(2, null)), Id = _slots++ };
                    case 4:
                    {
                        // a field write: through c, a new cell, or d (guarded, mostly)
                        switch (_r.Next(4))
                        {
                            case 0: return new Line { Text = $"if (d != null) d.V = {Int(1)};" };
                            case 1 when _r.Next(3) == 0: return new Line { Text = $"d!.V = {Int(1)};" };
                            default: return new Line { Text = $"{Pick(_p.Cells)}.V = {Int(1)};" };
                        }
                    }
                    case 5:
                    {
                        if (_r.Next(2) == 0)
                        {
                            var n = "n" + _fresh++;
                            var s = new Line { Text = $"var {n} = new Cell {{ V = {Int(1)} }};" };
                            _p.Cells.Add(n);
                            return s;
                        }
                        var p = "p" + _fresh++;
                        var t = new Line { Text = $"var {p} = new Pt({Int(1)}, {Int(1)});" };
                        _p.Pts.Add(p);
                        return t;
                    }
                    case 6:
                    {
                        var f = "f" + _fresh++;
                        var s = new Line { Text = $"double {f} = {Double(2)};" };
                        _p.Doubles.Add(f);
                        return s;
                    }
                    case 7: return new Line { Text = $"if ({Bool(1, null)}) throw new Escape();" };
                    case 8:
                    {
                        // checked arithmetic, caught: the handler sets the target otherwise
                        var targets = _p.Ints.Where(l => l.StartsWith("v")).ToList();
                        if (targets.Count == 0) goto case 0;
                        var v = Pick(targets);
                        return new Try
                        {
                            Body = new List<Stmt> { new Line { Text = $"{v} = checked({Int(2)} + {Int(1)});" } },
                            Catches = "OverflowException",
                            Handler = new List<Stmt> { new Line { Text = $"{v} = {Small()};" } },
                        };
                    }
                    case 13:
                    {
                        // an owned account and its view (made with a balance that may break its precondition)
                        // (often two, so that a transfer has both ends; and then often one at once)
                        var text = new StringBuilder();
                        var made = new List<string>();
                        for (int k = _r.Next(2); k < 2; k++)
                        {
                            var o = "o" + _fresh++;
                            text.Append($"var {o} = Own.New(new Account({(_r.Next(4) == 0 ? Int(1) : $"Math.Abs({Int(1)}) % 100")}), out var w{o.Substring(1)}); ");
                            _p.Accounts.Add(o);
                            made.Add(o);
                        }
                        if (made.Count == 2 && _r.Next(2) == 0)
                        {
                            var amount = _r.Next(3) == 0 ? Int(1) : $"Math.Abs({Int(1)}) % 50";
                            var (f, t) = _r.Next(2) == 0 ? (made[0], made[1]) : (made[1], made[0]);
                            text.Append($"if ({amount} <= {f}.Balance && {t}.Balance <= 1000) Account.Transfer({f}, ref w{f.Substring(1)}, {t}, ref w{t.Substring(1)}, {amount});");
                        }
                        return new Line { Text = text.ToString().TrimEnd() };
                    }
                    case 14:
                    {
                        if (_p.Accounts.Count == 0) goto case 13;
                        var o = Pick(_p.Accounts);
                        var amount = _r.Next(3) == 0 ? Int(1) : $"Math.Abs({Int(1)}) % 50";
                        switch (_r.Next(4))
                        {
                            case 0: return new Line { Text = $"{o}.Deposit({amount});" };
                            case 1: return new Line { Text = $"if ({amount} <= {o}.Balance) {o}.Withdraw({amount});" };
                            case var _ when _p.Accounts.Count > 1 && _r.Next(2) == 0:
                            {
                                var t = Pick(_p.Accounts.Where(x => x != o).ToList());
                                return new Line { Text = $"if ({amount} <= {o}.Balance && {t}.Balance <= 1000) Account.Transfer({o}, ref w{o.Substring(1)}, {t}, ref w{t.Substring(1)}, {amount});" };
                            }
                            default: return new Line { Text = $"{o}.Withdraw({amount});" }; // (may overdraw: then it must not verify)
                        }
                    }
                    case 15:
                    {
                        // calls to the helpers: what they may change, and what they may not
                        switch (_r.Next(9))
                        {
                            case 0: return new Line { Text = $"L.TriFormula(Math.Abs({Int(1)}) % 30);" }; // (a lemma: a proof, erased)
                            case 2:
                            {
                                // an interface call: the contract class's contract, whichever class it is
                                var g = "g" + _fresh++;
                                var v = "v" + _fresh++;
                                var make = _r.Next(3) == 0 ? "new Plus()" : $"({Bool(1, null)} ? new Exact() : new Plus())";
                                var use = _r.Next(2) == 0 ? $"{g}.Read(Math.Abs({Int(1)}) % 100)" : $"{g}.Scale()";
                                _p.Gauges.Add(g);
                                _p.Ints.Add(v);
                                return new Line { Text = $"IGauge {g} = {make}; int {v} = {use};" };
                            }
                            case 3:
                            {
                                // a framed object: its methods change only its representation
                                var e = "e" + _fresh++;
                                var text = $"var {e} = new Duo();";
                                for (int k = _r.Next(3); k > 0; k--) text += _r.Next(2) == 0 ? $" {e}.IncA();" : $" {e}.Swap();";
                                _p.Duos.Add(e);
                                return new Line { Text = text };
                            }
                            case 4:
                            {
                                // a Mem cell and its view: written and read, freed at the block's end
                                var m = _fresh++.ToString();
                                var v = "v" + _fresh++;
                                var text = $"var ptr{m} = Mem.Alloc({Int(1)}, out PointsTo<int> m{m});";
                                if (_r.Next(2) == 0) text += $" Mem.Write(ref m{m}, ptr{m}, {Int(1)});";
                                text += $" int {v} = Mem.Read(in m{m}, ptr{m});";
                                _p.Mems.Add(m);
                                _p.Ints.Add(v);
                                return new Line { Text = text };
                            }
                            case 1:
                            {
                                // a counter of either class: a call through the base type
                                var k = "k" + _fresh++;
                                var make = _r.Next(3) == 0 ? "new Doubler()" : $"({Bool(1, null)} ? new Counter() : new Doubler())";
                                // (and a call at once, through the base type: Next, or the query Weight)
                                var v = "v" + _fresh++;
                                var use = _r.Next(2) == 0 ? $"{k}.Next(Math.Abs({Int(1)}) % 100)" : $"{k}.Weight()";
                                _p.Counters.Add(k);
                                _p.Ints.Add(v);
                                return new Line { Text = $"Counter {k} = {make}; int {v} = {use};" };
                            }
                        }
                        var cell = _r.Next(3) == 0 ? "d" : Pick(_p.Cells);
                        var call = new[]
                        {
                            $"H.Bump({cell}, {Int(1)});",
                            $"H.Bump({cell}, Math.Abs({Int(1)}) % 100);",
                            $"H.Scramble({cell});",
                            $"if (xs.Length > 0) H.SetCell(xs, {Index()}, {Int(1)});",
                        }[_r.Next(4)];
                        return new Line { Text = cell == "d" && !call.StartsWith("if") ? $"if (d != null) {call}" : call };
                    }
                    case 19: case 20: return CollectionStatement();
                    case 21: return StringStatement();
                    case 22: return NullableStatement();
                    case 23: return DataStatement();
                    case 24: return StructStatement();
                    case 25: return RefStatement();
                    case 26: return SpanStatement();
                    case 27: return GridStatement();
                    case 28: return GotoStatement();
                    case 29: case 30: return FunctionStatement();
                    case 31: return _r.Next(2) == 0 ? GhostStatement() : GhostStatement2();
                    case 33: return ParticleStatement();
                    case 34: return MemArrayStatement();
                    case 35: return SegStatement();
                    case 36: return LibraryStatement();
                    case 37: return CallStatement();
                    case 38: return AwaitStatement();
                    case 39: return LoopStatement();
                    case 40: return ObjectStatement();
                    case 41: return ValueStatement();
                    case 42: return MiscStatement();
                    case 43: return MoreLibraryStatement();
                    case 32:
                    {
                        var fr = "fr" + _fresh++;
                        var dn = _r.Next(4) == 0 ? Int(1) : $"Math.Abs({Int(0)}) % 9 + 1"; // (d > 0, mostly: else it must not verify)
                        var text = $"var {fr} = new Frac({Int(1)}, {dn});";
                        _p.Fracs.Add(fr);
                        return new Line { Text = text };
                    }
                    case 16: return BoxStatement();
                    case 17: return NodeStatement();
                    case 18:
                    {
                        // a read share of an account: while it is out, the view cannot write (or be lent)
                        var free = _p.Accounts.Where(o => !_p.Shares.Any(x => x.account == o)).ToList();
                        if (free.Count == 0) goto case 13;
                        var o = Pick(free);
                        var sh = "s" + _fresh++;
                        _p.Shares.Add((sh, o));
                        return new Line { Text = $"Own.Share(ref w{o.Substring(1)}, out var {sh});" };
                    }
                    case 9:
                    case 10: return new If { Cond = Bool(2, null), Then = Block(_r.Next(1, 3)), Else = _r.Next(2) == 0 ? Block(_r.Next(1, 3)) : null };
                    case 11:
                    {
                        // (one try per method, of one statement: in a try every call may throw, so each doubles the
                        // paths, and two tries multiply them; the verifier explores paths one by one)
                        if (_tries++ > 0) goto case 9;
                        switch (_r.Next(4))
                        {
                            case 0: return new Try { Body = Block(1), Catches = null, Handler = Block(1) }; // (finally)
                            case 1: return new Try { Body = Block(1), Catches = $"Escape) when ({Bool(0, null)}", Handler = Block(1) }; // (a filter)
                            case 2: return new Try { Body = Block(1), Catches = "Escape", Handler = Block(1), Rethrow = true };
                            default: return new Try { Body = Block(1), Catches = "Escape", Handler = Block(1) };
                        }
                    }
                    default:
                    {
                        if (_inLoop) goto case 3;
                        if (_r.Next(3) == 0)
                        {
                            // a foreach over the array or a list (one whose body changes the list must be reported: .NET throws)
                            var el = "el" + _fresh++;
                            var over = _p.Lists.Count > 0 && _r.Next(2) == 0 ? Pick(_p.Lists) : "xs";
                            _p.Ints.Add(el);
                            _inLoop = true;
                            var fbody = Block(_r.Next(1, 3));
                            _inLoop = false;
                            _p.Ints.Remove(el);
                            return new Foreach { Var = el, Over = over, Body = fbody };
                        }
                        var i = "i" + _fresh++;
                        _p.Ints.Add(i);
                        // invariants, as slots: what held at every head is kept, one that failed may be planted
                        var invariants = new List<Assert>();
                        for (int k = _r.Next(3); k > 0; k--)
                            invariants.Add(new Assert { Id = _slots++, Cond = Spec(() => k == 1 && _r.Next(2) == 0 ? $"0 <= {i} && {i} <= xs.Length" : Bool(1, null)) });
                        _inLoop = true;
                        var body = Block(_r.Next(1, 3));
                        _inLoop = false;
                        _p.Ints.Remove(i);
                        // (sometimes a termination measure: one that decreases, or planted, one that does not)
                        int measure = -1;
                        if (_r.Next(3) == 0) { measure = _slots++; _staticSlots.Add(measure); }
                        return new For { Var = i, Body = body, Invariants = invariants, Measure = measure };
                    }
                }
            }
            finally { _depth--; }
        }

        /// <summary>The BCL's collections, under CsVerify's contracts: List, Dictionary, HashSet, Stack.</summary>
        private Stmt CollectionStatement()
        {
            string Key() => _r.Next(2) == 0 ? Small().ToString() : $"({Int(1)})";
            switch (_r.Next(8))
            {
                case 0:
                {
                    var l = "lst" + _fresh++;
                    var text = $"var {l} = new List<int>();";
                    for (int k = _r.Next(3); k > 0; k--) text += $" {l}.Add({Int(1)});";
                    _p.Lists.Add(l);
                    return new Line { Text = text };
                }
                case 1 when _p.Lists.Count > 0:
                {
                    var l = Pick(_p.Lists);
                    switch (_r.Next(5))
                    {
                        case 0: return new Line { Text = $"{l}.Add({Int(1)});" };
                        case 1: return new Line { Text = $"if ({l}.Count > 0) {l}.RemoveAt({l}.Count - 1);" };
                        case 2: return new Line { Text = $"if ({l}.Count > 1) {l}[1] = {Int(1)};" };
                        case 3: return new Line { Text = $"{l}.Remove({Int(1)});" };
                        default: return new Line { Text = $"{l}.RemoveAt(0);" }; // (may be empty: then it must not verify)
                    }
                }
                case 2:
                {
                    var m = "map" + _fresh++;
                    var text = $"var {m} = new Dictionary<int, int>(); {m}[{Key()}] = {Int(1)};";
                    _p.Maps.Add(m);
                    return new Line { Text = text };
                }
                case 3 when _p.Maps.Count > 0:
                {
                    var m = Pick(_p.Maps);
                    var targets = _p.Ints.Where(x => x.StartsWith("v")).ToList();
                    switch (_r.Next(5))
                    {
                        case 0: return new Line { Text = $"{m}[{Key()}] = {Int(1)};" };
                        case 1: return new Line { Text = $"{m}.Remove({Key()});" };
                        case 2: return new Line { Text = $"{m}.TryAdd({Key()}, {Int(1)});" };
                        case 3 when targets.Count > 0: return new Line { Text = $"if ({m}.TryGetValue({Key()}, out var t{_fresh++})) {Pick(targets)} = t{_fresh - 1};" };
                        default: return new Line { Text = $"{m}.Add({Key()}, {Int(1)});" }; // (may be there: then it must not verify)
                    }
                }
                case 4:
                {
                    var h = "set" + _fresh++;
                    var text = $"var {h} = new HashSet<int>(); {h}.Add({Int(1)});";
                    _p.Sets.Add(h);
                    return new Line { Text = text };
                }
                case 5 when _p.Sets.Count > 0:
                {
                    var h = Pick(_p.Sets);
                    return new Line { Text = _r.Next(2) == 0 ? $"{h}.Add({Int(1)});" : $"{h}.Remove({Int(1)});" };
                }
                case 6:
                {
                    var k = "stk" + _fresh++;
                    var text = $"var {k} = new Stack<int>(); {k}.Push({Int(1)});";
                    _p.Stacks.Add(k);
                    return new Line { Text = text };
                }
                default:
                {
                    if (_p.Stacks.Count == 0) goto case 6;
                    var k = Pick(_p.Stacks);
                    return new Line { Text = _r.Next(3) == 0 ? $"{k}.Pop();" : _r.Next(2) == 0 ? $"if ({k}.Count > 0) {k}.Pop();" : $"{k}.Push({Int(1)});" };
                }
            }
        }

        /// <summary>Strings: values, compared by contents; their lengths; concatenation and interpolation.</summary>
        private Stmt StringStatement()
        {
            switch (_r.Next(6))
            {
                case 0 when !_inLoop:
                {
                    // a foreach over its characters, as numbers
                    var el = "el" + _fresh++;
                    var over = Pick(_p.Strings);
                    _p.Ints.Add(el);
                    _inLoop = true;
                    var body = Block(_r.Next(1, 3));
                    _inLoop = false;
                    _p.Ints.Remove(el);
                    return new Foreach { Var = el, Over = over, Type = "int", Body = body };
                }
                case 1 when !_inLoop:
                {
                    // a foreach counting a character, with what it knows of the count
                    var n = "n" + _fresh++;
                    var ch = "ch" + _fresh++;
                    var line = new Line { Text = $"int {n} = 0; foreach (char {ch} in {Pick(_p.Strings)}) {{ Spec.Invariant(0 <= {n} && {n} <= Spec.Index({ch})); if ({ch} == {Letter()}) {n}++; }}" };
                    _p.Ints.Add(n);
                    return line;
                }
                case 2: return StringFact();
                default:
                {
                    var str = "str" + _fresh++;
                    var value = Str(2);
                    _p.Strings.Add(str);
                    return new Line { Text = $"var {str} = {value};" };
                }
            }
        }

        private string Letter() => new[] { "'a'", "'b'", "'l'", "'0'" }[_r.Next(4)];

        /// <summary>A law of strings, true of any: its negation is what may be planted.</summary>
        private Stmt StringFact()
        {
            var id = _slots++;
            _staticSlots.Add(id);
            string x = Pick(_p.Strings), y = Pick(_p.Strings), cut = "cut" + _fresh++;
            int k = _r.Next(0, 4);
            var fact = new[]
            {
                $"{x}.Substring(0, {cut}) + {x}.Substring({cut}) == {x}",
                $"{x}.Substring({cut}).Length == {x}.Length - {cut}",
                $"({x} + {y}) + {x} == {x} + ({y} + {x})",
                $"({x} + {y}).Length == {x}.Length + {y}.Length",
                $"{x} + \"\" == {x}",
                $"{cut} == {x}.Length || ({x} + {y})[{cut}] == {x}[{cut}]",
                $"{x}.IndexOf('a') < 0 || {x}[{x}.IndexOf('a')] == 'a'",
                $"{x}.Contains('b') == ({x}.IndexOf('b') >= 0)",
                $"{x}.StartsWith('a') == ({x}.Length > 0 && {x}[0] == 'a')",
                $"{x}.StartsWith(\"ab\", StringComparison.Ordinal) == ({x}.Length >= 2 && {x}[0] == 'a' && {x}[1] == 'b')",
                $"(\"ab\" + {x})[1] == 'b'",
            }[_r.Next(11)];
            return new GhostCheck
            {
                Id = id,
                Template = $"{{ int {cut} = Math.Min({k}, {x}.Length); ⟨A⟩ }}",
                True = fact,
                False = $"!({fact})",
            };
        }

        private string Str(int depth)
        {
            if (depth <= 0 || _r.Next(3) == 0)
                return _p.Strings.Count > 0 && _r.Next(2) == 0 ? Pick(_p.Strings) : new[] { "\"\"", "\"a\"", "\"hello\"", "\"ab\"" }[_r.Next(4)];
            int d = depth - 1;
            switch (_r.Next(5))
            {
                case 0: return $"({Str(d)} + {Str(d)})";
                case 1: return $"$\"n{{{Int(0)}}}\"";
                case 2: { var from = Pick(_p.Strings); return $"{from}.Substring(Math.Min({_r.Next(0, 4)}, {from}.Length))"; }
                case 3: { var from = Pick(_p.Strings); return $"{from}.Substring(0, Math.Min({_r.Next(0, 4)}, {from}.Length))"; }
                default: return $"({Bool(0, null)} ? {Str(d)} : {Str(d)})";
            }
        }

        /// <summary>Data records: a closed hierarchy built and taken apart, and a record with an invariant.</summary>
        private Stmt DataStatement()
        {
            if (_r.Next(3) == 0)
            {
                var rg = "rg" + _fresh++;
                var lo = Int(1);
                var hi = _r.Next(3) == 0 ? Int(1) : $"{lo} + Math.Abs({Int(0)}) % 10"; // (lo <= hi, mostly: else it must not verify)
                _p.Ranges.Add(rg);
                return new Line { Text = $"var {rg} = new Range({lo}, {hi});" };
            }
            var sh = "sh" + _fresh++;
            var value = ShapeExpr(2);
            _p.Shapes.Add(sh);
            return new Line { Text = $"Shape {sh} = {value};" };
        }

        private string ShapeExpr(int depth)
        {
            if (depth <= 0 || _r.Next(3) == 0)
            {
                if (_p.Shapes.Count > 0 && _r.Next(2) == 0) return Pick(_p.Shapes);
                return _r.Next(2) == 0 ? $"new Shape.Dot({Int(1)})" : $"new Shape.Seg({Int(1)}, {Int(1)})";
            }
            return _r.Next(3) == 0 ? $"({Bool(0, null)} ? {ShapeExpr(depth - 1)} : {ShapeExpr(depth - 1)})" : $"new Shape.Pair({ShapeExpr(depth - 1)}, {ShapeExpr(depth - 1)})";
        }

        /// <summary>A mutable struct: made, a member written, copied (a copy keeps what it had).</summary>
        private Stmt StructStatement()
        {
            if (_p.Positions.Count == 0 || _r.Next(3) == 0)
            {
                var ps = "ps" + _fresh++;
                var text = _p.Positions.Count > 0 && _r.Next(2) == 0 ? $"var {ps} = {Pick(_p.Positions)};" : $"var {ps} = new Pos {{ X = {Int(1)}, Y = {Int(1)} }};";
                _p.Positions.Add(ps);
                return new Line { Text = text };
            }
            return new Line { Text = $"{Pick(_p.Positions)}.{(_r.Next(2) == 0 ? "X" : "Y")} = {Int(1)};" };
        }

        /// <summary>A ref local: to an array cell (fixed when bound) or to a local; written through.</summary>
        private Stmt RefStatement()
        {
            var r = "ref" + _fresh++;
            var targets = _p.Ints.Where(x => x.StartsWith("v")).ToList();
            if (targets.Count > 0 && _r.Next(2) == 0)
                return new Line { Text = $"{{ ref int {r} = ref {Pick(targets)}; {r} = {Int(1)}; }}" };
            return new Line { Text = $"if (xs.Length > 0) {{ ref int {r} = ref xs[{Index()}]; {r} = {r} + {Int(0)} % 10; }}" };
        }

        /// <summary>while, do and switch statements (one line each: a counter and a target).</summary>
        private Stmt LoopStatement()
        {
            var n = _fresh++;
            var t = _p.Ints.Where(x => x.StartsWith("v")).DefaultIfEmpty("c.V").First();
            var bound = $"Math.Abs({Int(0)}) % 4";
            switch (_r.Next(3))
            {
                case 0: return new Line { Text = $"{{ int w{n} = 0; while (w{n} < {bound}) {{ {t} = Math.Max({t}, w{n}); w{n}++; }} }}" };
                case 1: return new Line { Text = $"{{ int w{n} = 0; do {{ {t} = Math.Min({t}, w{n}); w{n}++; }} while (w{n} < {bound}); }}" };
                default: return new Line { Text = $"switch ({Int(1)}) {{ case 0: {t} = {Int(0)}; break; case 1: case 2: {t} = {Int(0)}; break; default: {t} = {Small()}; break; }}" };
            }
        }

        /// <summary>Properties with code, a constructor with a contract, a static field, an abstract class's override.</summary>
        private Stmt ObjectStatement()
        {
            var n = _fresh++;
            switch (_r.Next(4))
            {
                case 0:
                {
                    var mt = "mt" + n;
                    var text = $"var {mt} = new Meter({(_r.Next(4) == 0 ? Int(1) : $"Math.Abs({Int(1)}) % 1000")});"; // (before it is in scope)
                    _p.Meters.Add(mt);
                    return new Line { Text = text };
                }
                case 1 when _p.Meters.Count > 0:
                    return new Line { Text = $"{Pick(_p.Meters)}.Level = {(_r.Next(4) == 0 ? Int(1) : $"Math.Abs({Int(1)}) % 1000")};" };
                case 2: return new Line { Text = $"Totals.Total = {Int(1)};" };
                default:
                {
                    var v = "v" + _fresh++;
                    var arg = _r.Next(4) == 0 ? Int(1) : $"Math.Abs({Int(1)}) % 100"; // (before it is in scope)
                    _p.Ints.Add(v);
                    return new Line { Text = $"Tool tl{n} = new Hammer(); int {v} = tl{n}.Use({arg});" };
                }
            }
        }

        /// <summary>float, a Queue, a MemoryStream, a generic data type.</summary>
        private Stmt ValueStatement()
        {
            var n = _fresh++;
            switch (_r.Next(4))
            {
                case 0:
                {
                    var fl = "fl" + n;
                    var value = $"(float){Double(1)}";
                    _p.Floats.Add(fl);
                    return new Line { Text = $"float {fl} = {value};" };
                }
                case 1:
                {
                    var q = "que" + n;
                    var text = $"var {q} = new Queue<int>(); {q}.Enqueue({Int(1)}); if ({q}.Count > 1) {q}.Dequeue();";
                    _p.Queues.Add(q);
                    return new Line { Text = text };
                }
                case 2:
                {
                    var t = _p.Ints.Where(x => x.StartsWith("v")).DefaultIfEmpty("c.V").First();
                    return new Line { Text = $"using (var st{n} = new System.IO.MemoryStream()) {{ st{n}.WriteByte((byte)(Math.Abs({Int(0)}) % 256)); {t} = st{n}.Length > 0 ? 1 : 0; }}" };
                }
                default:
                {
                    var o = "op" + n;
                    var value = $"({Bool(0, null)} ? new Opt<int>.Some({Int(1)}) : new Opt<int>.None())";
                    _p.Opts.Add(o);
                    return new Line { Text = $"Opt<int> {o} = {value};" };
                }
            }
        }

        /// <summary>A TextWriter, BinaryPrimitives, decimal (unknown values: never where they could throw), a deeper hierarchy.</summary>
        private Stmt MoreLibraryStatement()
        {
            var n = _fresh++;
            var v = "v" + _fresh++;
            string text;
            switch (_r.Next(4))
            {
                case 0:
                    return new Line { Text = $"using (var tw{n} = new System.IO.StringWriter()) {{ tw{n}.Write({Int(1)}); tw{n}.Write(\"x\"); }}" };
                case 1:
                {
                    // (four bytes, mostly: two must not verify)
                    var size = _r.Next(4) == 0 ? 2 : 4;
                    text = $"var buf{n} = new byte[{size}]; buf{n}[0] = (byte)(Math.Abs({Int(0)}) % 256); int {v} = System.Buffers.Binary.BinaryPrimitives.ReadInt32LittleEndian(buf{n});";
                    break;
                }
                case 2:
                    text = $"decimal dm{n} = {Small()}m + {Small()}; int {v} = dm{n} > 1m ? 1 : 0;";
                    break;
                default:
                {
                    var make = _r.Next(3) == 0 ? "new Leaf()" : $"({Bool(1, null)} ? new Mid() : new Leaf())";
                    var arg = _r.Next(4) == 0 ? Int(1) : $"Math.Abs({Int(1)}) % 100";
                    text = $"Base3 bh{n} = {make}; int {v} = bh{n}.F({arg});";
                    break;
                }
            }
            _p.Ints.Add(v);
            return new Line { Text = text };
        }

        /// <summary>A lambda that writes a local, a struct member by ref, a linear package, a ghost function.</summary>
        private Stmt MiscStatement()
        {
            var n = _fresh++;
            var targets = _p.Ints.Where(x => x.StartsWith("v")).ToList();
            switch (_r.Next(5))
            {
                case 0 when targets.Count > 0:
                {
                    // (after any call the local it writes is unknown)
                    var t = Pick(targets);
                    return new Line { Text = $"Action ac{n} = () => {{ {t} = Math.Max({t}, 3); }}; ac{n}();" };
                }
                case 1 when _p.Positions.Count > 0:
                    return new Line { Text = $"if ({Pick(_p.Positions)}.X < 1000) Misc.Inc(ref {Pick(_p.Positions)}.X);" };
                case 2:
                case 4:
                    return new Line { Text = $"var ow{n} = Own.New(new Account(5), out var wv{n}); var pk{n} = new Wallet(wv{n}, ow{n}); var (pw{n}, po{n}) = pk{n}; po{n}.Deposit(1); Own.Drop(pw{n});" };
                default:
                {
                    var id = _slots++;
                    _staticSlots.Add(id);
                    int k = _r.Next(-9, 10);
                    return new GhostCheck { Id = id, Template = "⟨A⟩", True = $"Misc.Sq({k}) == {k * k}", False = $"Misc.Sq({k}) == {k * k + 1}" };
                }
            }
        }

        /// <summary>An owned particle whose fields are lent apart: a call that gets one changes only it.</summary>
        private Stmt ParticleStatement()
        {
            if (_p.Particles.Count == 0 || _r.Next(3) == 0)
            {
                var pt = "pt" + _fresh++;
                _p.Particles.Add(pt);
                return new Line { Text = $"var {pt} = Own.New(new Particle(), out var zp{pt.Substring(2)});" };
            }
            var p = Pick(_p.Particles);
            var by = _r.Next(4) == 0 ? Int(1) : $"Math.Abs({Int(1)}) % 100"; // (in range, mostly: else it must not verify)
            return new Line { Text = _r.Next(2) == 0 ? $"FP.Move({p}, {by});" : $"FP.Accelerate({p});" };
        }

        /// <summary>ATS's arrays of memory: a view of three cells, read and written, split and joined, a cell taken out.</summary>
        private Stmt MemArrayStatement()
        {
            if (_p.MemArrays.Count == 0 || _r.Next(3) == 0)
            {
                var n = (_fresh++).ToString();
                var text = $"var ap{n} = Mem.AllocArray(3, {Int(1)}, out ArrayView<int> av{n}, out FreeGc<int> gc{n});";
                _p.MemArrays.Add(n);
                return new Line { Text = text };
            }
            var m = Pick(_p.MemArrays);
            var i = _r.Next(4) == 0 ? Int(0) : $"Math.Abs({Int(0)}) % 3"; // (in range, mostly)
            var k = _fresh++;
            var targets = _p.Ints.Where(x => x.StartsWith("v")).ToList();
            switch (_r.Next(4))
            {
                case 0: return new Line { Text = $"Mem.Set(ref av{m}, ap{m}, {i}, {Int(1)});" };
                case 1 when targets.Count > 0: return new Line { Text = $"{Pick(targets)} = Mem.Get(in av{m}, ap{m}, {i});" };
                case 2: return new Line { Text = $"Mem.Split(av{m}, Ghost.Of(1), out var l{k}, out var r{k}); Mem.Set(ref r{k}, ap{m}.Offset(1), 0, {Int(1)}); Mem.Join(l{k}, r{k}, out av{m});" };
                default: return new Line { Text = $"Mem.TakeOut(av{m}, Ghost.Of(1), out var cl{k}, out var hl{k}); Mem.Write(ref cl{k}, ap{m}.Offset(1), {Int(1)}); Mem.PutBack(cl{k}, hl{k}, out av{m});" };
            }
        }

        /// <summary>A recursive predicate: a list built by Cons, each node's permission folded into the segment.</summary>
        private Stmt SegStatement()
        {
            var n = _fresh++;
            var text = $"Spec.Fold(LS.Seg(null, null, 0)); var ls{n} = LS.Cons({Int(1)}, null, 0); var lt{n} = LS.Cons({Int(1)}, ls{n}, 1);";
            if (_r.Next(2) == 0) text += $" Spec.Unfold(LS.Seg(lt{n}, null, 2));";
            _p.Segs.Add($"lt{n}");
            return new Line { Text = text };
        }

        /// <summary>The library under its contracts: a StringBuilder; a writer disposed by using, or leaked (an error).</summary>
        private Stmt LibraryStatement()
        {
            var n = _fresh++;
            switch (_r.Next(3))
            {
                case 0:
                    _p.Builders.Add($"sb{n}");
                    return new Line { Text = $"var sb{n} = new System.Text.StringBuilder(); sb{n}.Append({Int(1)}); sb{n}.Append(\"x\");" };
                case 1:
                    return new Line { Text = $"using (var ms{n} = new System.IO.MemoryStream()) {{ using (var sw{n} = new System.IO.StreamWriter(ms{n})) {{ sw{n}.Write({Int(1)}); }} }}" };
                default:
                    return new Line { Text = $"var sw{n} = new System.IO.StreamWriter(new System.IO.MemoryStream()); sw{n}.Write({Int(1)});" }; // (never disposed: must not verify)
            }
        }

        /// <summary>A call to a method generated before this one (its true variant): modular, by its contract.</summary>
        private Stmt CallStatement()
        {
            // (a callee whose precondition this one's implies, as far as the inputs go: ranged, as wide, no longer an array)
            var sync = Enumerable.Range(0, _index).Where(j => !_asyncMethods.Contains(j) && !_shapes[j].pinned &&
                                                             _shapes[j].bound >= _bound && _shapes[j].minLength <= _minLength).ToList();
            if (sync.Count == 0 || _callees.Count > 0) return StringStatement();
            var j = sync[_r.Next(sync.Count)];
            var v = "v" + _fresh++;
            _callees.Add($"M{j}");
            _p.Ints.Add(v);
            return new Line { Text = $"int {v} = ⟪call:{j}⟫(a, b, xs, c, d, t);" };
        }

        /// <summary>In an async method, an await of a call with a contract.</summary>
        private Stmt AwaitStatement()
        {
            if (!_async) return NullableStatement();
            var v = "v" + _fresh++;
            var arg = _r.Next(4) == 0 ? Int(1) : $"Math.Abs({Int(1)}) % 1000"; // (before it is in scope)
            _p.Ints.Add(v);
            if (_r.Next(2) == 0)
            {
                // a new object across the await: kept if nothing hands it out (later statements may, or may not)
                var n = "n" + _fresh++;
                var w = "v" + _fresh++;
                _p.Ints.Remove(v); // (the cell comes before it)
                var text = $"var {n} = new Cell {{ V = {Int(1)} }}; int {v} = await AH.TwiceAsync({arg}); int {w} = {n}.V;";
                _p.Ints.Add(v);
                _p.Cells.Add(n);
                _p.Ints.Add(w);
                return new Line { Text = text };
            }
            return new Line { Text = $"int {v} = await AH.TwiceAsync({arg});" };
        }

        /// <summary>More ghost state: a map read after an update, and a lemma by induction called for what it proves.</summary>
        private Stmt GhostStatement2()
        {
            var n = _fresh++;
            var id = _slots++;
            _staticSlots.Add(id);
            if (_r.Next(2) == 0)
            {
                int k = _r.Next(-5, 9), v = _r.Next(-9, 10);
                return new GhostCheck
                {
                    Id = id,
                    Template = $"{{ var mp{n} = Ghost.Of(Map.Const<int, int>(0).Update({k}, Ghost.Of({v}))); ⟨A⟩ }}",
                    True = $"mp{n}.Value[{k}].Value == {v} && mp{n}.Value[{k + 1}].Value == 0",
                    False = $"mp{n}.Value[{k}].Value == {v + 1}",
                };
            }
            int lo = _r.Next(0, 10), hi = lo + _r.Next(1, 10);
            return new GhostCheck
            {
                Id = id,
                Template = $"L.TriMono({lo}, {hi}); ⟨A⟩",
                True = $"L.Tri({lo}) <= L.Tri({hi})",
                False = $"L.Tri({lo}) > L.Tri({hi})",
            };
        }

        /// <summary>Ghost state: a multiset kept by a swap, a sequence read after an update (true by construction).</summary>
        private Stmt GhostStatement()
        {
            var n = _fresh++;
            var id = _slots++;
            _staticSlots.Add(id);
            if (_r.Next(2) == 0)
                return new GhostCheck
                {
                    Id = id,
                    Template = $"if (xs.Length >= 2) {{ var ms{n} = Ghost.Of(Spec.Multiset(xs, xs.Length)); int t{n} = xs[0]; xs[0] = xs[1]; xs[1] = t{n}; ⟨A⟩ }}",
                    True = $"Spec.Multiset(xs, xs.Length) == ms{n}.Value",
                    False = $"Spec.Multiset(xs, xs.Length) != ms{n}.Value",
                };
            int k = _r.Next(1, 4), v = _r.Next(-5, 9), w = v + _r.Next(1, 5);
            return new GhostCheck
            {
                Id = id,
                Template = $"{{ var sq{n} = Ghost.Of(Seq.Const({w}).Update({k}, Ghost.Of({v}))); ⟨A⟩ }}",
                True = $"sq{n}.Value[{k}].Value == {v} && sq{n}.Value[0].Value == {w}",
                False = $"sq{n}.Value[{k}].Value == {w}",
            };
        }

        /// <summary>A span of the array: written through (the array sees it), sliced, filled; its range checked.</summary>
        private Stmt SpanStatement()
        {
            // (in a block of its own: a span cannot be captured, and the probe's checks are lambdas)
            var sp = "sp" + _fresh++;
            var start = _r.Next(4) == 0 ? Int(0) : "1";
            var text = $"if (xs.Length >= 2) {{ var {sp} = xs.AsSpan({start}, xs.Length - 1);";
            switch (_r.Next(3))
            {
                case 0: text += $" if ({sp}.Length > 0) {sp}[0] = {Int(1)};"; break;
                case 1: text += $" {sp}.Slice(1).Fill({Int(1)});"; break;
                default: text += $" {sp}[{sp}.Length - 1] = {sp}.Length;"; break;
            }
            return new Line { Text = text + " }" };
        }

        /// <summary>A rectangular array: its cells by both indices (each checked against its dimension).</summary>
        private Stmt GridStatement()
        {
            if (_p.Grids.Count == 0 || _r.Next(3) == 0)
            {
                var g = "gr" + _fresh++;
                var text = $"var {g} = new int[2, 3]; {g}[1, 2] = {Int(1)};";
                _p.Grids.Add(g);
                return new Line { Text = text };
            }
            var gr = Pick(_p.Grids);
            return new Line { Text = _r.Next(4) == 0 ? $"{gr}[{Int(0)}, 0] = {Int(1)};" : $"{gr}[Math.Abs({Int(0)}) % 2, Math.Abs({Int(0)}) % 3] = {Int(1)};" };
        }

        /// <summary>A loop made of a label and a goto back to it (cut at the head, like a while).</summary>
        private Stmt GotoStatement()
        {
            var n = _fresh++;
            var target = _p.Ints.Where(x => x.StartsWith("v")).Select(x => x).DefaultIfEmpty("c.V").First();
            var bound = $"Math.Abs({Int(0)}) % 4";
            return new Line { Text = $"{{ int gt{n} = 0; again{n}: if (gt{n} < {bound}) {{ {target} = Math.Max({target}, gt{n}); gt{n}++; goto again{n}; }} }}" };
        }

        /// <summary>A local function with a contract of its own, or a lambda: each verified as a unit of its own.</summary>
        private Stmt FunctionStatement()
        {
            var n = _fresh++;
            var v = "v" + _fresh++;
            string text;
            if (_r.Next(2) == 0)
            {
                // (called within its precondition, mostly: else it must not verify)
                var arg = _r.Next(3) == 0 ? Int(1) : $"Math.Abs({Int(1)}) % 100";
                text = $"int lf{n}(int x) {{ Spec.Requires(0 <= x && x <= 100); Spec.Ensures((int r) => x <= r && r <= x + 2); return x + Math.Abs(x % 3); }} int {v} = lf{n}({arg});";
            }
            else
                text = $"Func<int, int> fn{n} = x => x / 2 + 1; int {v} = fn{n}({Int(1)});";
            _p.Ints.Add(v);
            return new Line { Text = text };
        }

        /// <summary>Nullable values (int?): with a value or none; unwrapped, lifted, coalesced.</summary>
        private Stmt NullableStatement()
        {
            var n = "nul" + _fresh++;
            var value = $"({Bool(1, null)} ? {Int(1)} : null)";
            _p.Nullables.Add(n);
            return new Line { Text = $"int? {n} = {value};" };
        }

        /// <summary>An ownership tree: make a box, write one in hand, give one made here into another, take one out.</summary>
        private Stmt BoxStatement()
        {
            var here = _p.Held.Except(_scopes.Peek().Held).ToList(); // (views made in this block: given only here)
            switch (_r.Next(5))
            {
                case 1 when _p.Held.Count > 0:
                    return new Line { Text = $"{Pick(_p.Held)}.Val = {(_r.Next(3) == 0 ? Int(1) : $"Math.Abs({Int(1)}) % 100")};" };
                case 2 when here.Count > 0 && _p.Held.Count > 1:
                {
                    var child = Pick(here);
                    var parent = Pick(_p.Held.Where(b => b != child).ToList());
                    _p.Held.Remove(child);
                    return new Line { Text = $"Own.Give(ref {parent}.Inner, {child}, u{child.Substring(1)});" };
                }
                case 3 when _p.Held.Count > 0:
                {
                    var parent = Pick(_p.Held);
                    var b = "b" + _fresh++;
                    _p.Boxes.Add(b);
                    _p.Held.Add(b);
                    return new Line { Text = $"var {b} = Own.Take(ref {parent}.Inner, out var u{b.Substring(1)});" };
                }
                default:
                {
                    string NewBox(out string b)
                    {
                        b = "b" + _fresh++;
                        var v = _r.Next(4) == 0 ? Int(1) : $"Math.Abs({Int(1)}) % 100"; // (before it is in scope)
                        _p.Boxes.Add(b);
                        _p.Held.Add(b);
                        return $"var {b} = Own.New(new Box({v}), out var u{b.Substring(1)});";
                    }
                    var text = NewBox(out var outer);
                    if (_r.Next(2) == 0)
                    {
                        // (often a tree at once: a second box given into the first, and perhaps taken out again)
                        text += " " + NewBox(out var inner) + $" Own.Give(ref {outer}.Inner, {inner}, u{inner.Substring(1)});";
                        _p.Held.Remove(inner);
                        if (_r.Next(2) == 0)
                        {
                            var t = "b" + _fresh++;
                            _p.Boxes.Add(t);
                            _p.Held.Add(t);
                            text += $" var {t} = Own.Take(ref {outer}.Inner, out var u{t.Substring(1)});";
                        }
                    }
                    return new Line { Text = text };
                }
            }
        }

        /// <summary>A predicate: nodes whose permissions are in hand, folded into Ordered and unfolded, or written.</summary>
        private Stmt NodeStatement()
        {
            var writable = _p.Writable.ToList();
            switch (_r.Next(5))
            {
                case 1 when writable.Count > 0:
                    return new Line { Text = $"{Pick(writable)}.Val = {Int(1)};" };
                case 2 when writable.Count > 0:
                {
                    // (two of them, or one twice: a footprint cannot be held twice)
                    var a = Pick(writable);
                    var b = _r.Next(6) == 0 ? a : Pick(writable);
                    _p.Folded.Add((a, b));
                    return new Line { Text = $"Spec.Fold(Preds.Ordered({a}, {b}));" };
                }
                case 3 when _p.Folded.Count > 0:
                {
                    var f = Pick(_p.Folded);
                    _p.Folded.Remove(f);
                    return new Line { Text = $"Spec.Unfold(Preds.Ordered({f.Item1}, {f.Item2}));" };
                }
                default:
                {
                    string NewNode(out string q)
                    {
                        q = "q" + _fresh++;
                        var v = Int(1); // (before it is in scope)
                        _p.Nodes.Add(q);
                        return $"var {q} = Own.New(new Node({v}), out var z{q.Substring(1)}); Own.ToAcc(z{q.Substring(1)});";
                    }
                    var text = NewNode(out var a);
                    if (_r.Next(2) == 0)
                    {
                        // (often a fold at once, of two nodes, and perhaps the unfold)
                        text += " " + NewNode(out var b) + $" Spec.Fold(Preds.Ordered({a}, {b}));";
                        if (_r.Next(2) == 0) text += $" Spec.Unfold(Preds.Ordered({a}, {b}));";
                        else _p.Folded.Add((a, b));
                    }
                    return new Line { Text = text };
                }
            }
        }

        // ------------------------------------------------------------------ expressions

        /// <summary>An index: often guarded into range, sometimes not (the verifier must then reject it).</summary>
        private string Index()
        {
            var e = Int(1);
            return _r.Next(4) == 0 ? e : $"xs.Length == 0 ? 0 : (({e}) % xs.Length + xs.Length) % xs.Length";
        }

        private string Int(int depth, string extra = null)
        {
            if (depth > 0 && _r.Next(16) == 0) return BitwiseInt(depth - 1, extra);
            if (depth <= 0 || _r.Next(4) == 0)
            {
                switch (_r.Next(extra != null ? 6 : 5))
                {
                    case 0: return Small().ToString();
                    case 1: return "xs.Length";
                    case 2: return _r.Next(2) == 0 ? $"{Pick(_p.Cells)}.V" : "(d == null ? 0 : d.V)";
                    case 3 when _p.Pts.Count > 0: return $"{Pick(_p.Pts)}.{(_r.Next(2) == 0 ? "X" : "Y")}";
                    case 4 when _p.Accounts.Count > 0:
                    {
                        var o = Pick(_p.Accounts);
                        var sh = _p.Shares.Where(x => x.account == o).Select(x => x.share).FirstOrDefault();
                        return sh != null && !_spec && _r.Next(2) == 0 ? $"Preds.Peek({sh}, {o})" : $"{o}.Balance";
                    }
                    case 4 when _p.Boxes.Count > 0:
                    {
                        var b = Pick(_p.Boxes);
                        return _r.Next(2) == 0 ? $"{b}.Val" : $"({b}.Inner == null ? 0 : {b}.Inner.Val)";
                    }
                    case 4 when _p.Nodes.Count > 0: return $"{Pick(_p.Nodes)}.Val";
                    case 4 when _p.Gauges.Count > 0: return $"{Pick(_p.Gauges)}.Scale()";
                    case 4 when _inPost && _r.Next(2) == 0: return _r.Next(2) == 0 ? "⟪oc⟫" : "⟪ox⟫";
                    case 4 when _p.Particles.Count > 0: return $"{Pick(_p.Particles)}.{(_r.Next(2) == 0 ? "Pos" : "Speed")}";
                    case 4 when !_spec && _p.Meters.Count > 0: return $"{Pick(_p.Meters)}.{(_r.Next(2) == 0 ? "Doubled" : "Level")}";
                    case 4 when !_spec && _p.Queues.Count > 0: { var q = Pick(_p.Queues); return _r.Next(2) == 0 ? $"{q}.Count" : $"({q}.Count > 0 ? {q}.Peek() : 0)"; }
                    case 4 when _p.Opts.Count > 0: { var o = Pick(_p.Opts); return $"({o} is Opt<int>.Some ? ((Opt<int>.Some){o}).V : 0)"; }
                    case 4 when _p.Floats.Count > 0: { var fl = Pick(_p.Floats); return $"({fl} > 0f ? 1 : 0)"; }
                    case 4 when _r.Next(8) == 0: return "Totals.Total";
                    case 4 when !_spec && _p.Builders.Count > 0: return $"{Pick(_p.Builders)}.Length";
                    case 4 when _p.Segs.Count > 0: return $"{Pick(_p.Segs)}.Val";
                    case 4 when _p.Fracs.Count > 0:
                    {
                        // (D > 0 by the invariant: N / D needs no guard)
                        var fr = Pick(_p.Fracs);
                        return new[] { $"{fr}.D", $"({fr}.N / {fr}.D)", $"{fr}.N" }[_r.Next(3)];
                    }
                    case 4 when !_spec && _p.Strings.Count > 0 && _r.Next(2) == 0:
                    {
                        var st = Pick(_p.Strings);
                        return new[]
                        {
                            $"{st}.IndexOf('a')", $"({st}.StartsWith(\"a\") ? 1 : 0)", $"({st}.Contains(\"l\") ? 1 : 0)", $"{st}.Trim().Length",
                            $"{st}.LastIndexOf({Letter()})", $"{st}.Substring(Math.Min(1, {st}.Length)).Length", $"{st}.ToUpperInvariant().Length", $"{st}.Substring(1).Length", // (the last may throw: then it must not verify)
                        }[_r.Next(8)];
                    }
                    // (every method has a string, so a share of this case: what follows it gets its turn)
                    case 4 when _r.Next(4) == 0:
                    {
                        var st = Pick(_p.Strings);
                        int at = _r.Next(0, 4);
                        return _r.Next(2) == 0 ? $"{st}.Length" : $"({st}.Length > {at} ? (int){st}[{at}] : 0)";
                    }
                    case 4 when _p.Shapes.Count > 0:
                    {
                        var sh = Pick(_p.Shapes);
                        var n = _fresh++;
                        switch (_r.Next(5))
                        {
                            case 0: return $"Sh.Kind({sh})";
                            // (is without a variable, then a cast: a pattern's variable is in scope in the whole statement, and
                            // an expression may be used twice in one, a transfer's amount in its guard and its call)
                            case 1: return $"({sh} is Shape.Dot ? ((Shape.Dot){sh}).X : 0)";
                            case 2: return $"({sh} switch {{ Shape.Dot q{n} => q{n}.X, Shape.Seg q{n} => q{n}.Lo, _ => -1 }})";
                            case 3 when !_spec: return $"((Shape.Seg){sh}).Hi"; // (a downcast: assumed; if it fails it throws)
                            default: return $"({sh} is Shape.Pair {{ L: Shape.Dot }} ? ((Shape.Dot)((Shape.Pair){sh}).L).X : 0)";
                        }
                    }
                    case 4 when _p.Ranges.Count > 0:
                    {
                        var rg = Pick(_p.Ranges);
                        return _r.Next(2) == 0 ? $"({rg}.Hi - {rg}.Lo)" : $"{rg}.Lo";
                    }
                    case 4 when _p.Positions.Count > 0: return $"{Pick(_p.Positions)}.{(_r.Next(2) == 0 ? "X" : "Y")}";
                    case 4 when _p.Grids.Count > 0:
                    {
                        var g = Pick(_p.Grids);
                        return new[] { $"{g}[1, 2]", $"{g}[0, 1]", $"{g}.GetLength(1)", $"{g}.Length" }[_r.Next(4)];
                    }
                    case 4 when _p.Nullables.Count > 0:
                    {
                        var n = Pick(_p.Nullables);
                        switch (_r.Next(4))
                        {
                            case 0: return $"({n} ?? {Small()})";
                            case 1: return $"({n}.HasValue ? {n}.Value : 0)";
                            case 2: return $"(({n} + 1) ?? 0)";
                            default: return $"{n}.Value"; // (may have none: then it must not verify)
                        }
                    }
                    case 4 when !_spec && _p.Lists.Count > 0:
                    {
                        var l = Pick(_p.Lists);
                        return new[] { $"{l}.Count", $"({l}.Count > 0 ? {l}[{l}.Count - 1] : 0)", $"({l}.Contains({Small()}) ? 1 : 0)", $"{l}[0]" }[_r.Next(4)];
                    }
                    case 4 when !_spec && _p.Maps.Count > 0:
                    {
                        var m = Pick(_p.Maps);
                        var k = Small();
                        return new[] { $"{m}.Count", $"({m}.ContainsKey({k}) ? {m}[{k}] : 0)", $"{m}[{k}]" }[_r.Next(3)];
                    }
                    case 4 when !_spec && _p.Sets.Count > 0:
                    {
                        var h = Pick(_p.Sets);
                        return _r.Next(2) == 0 ? $"{h}.Count" : $"({h}.Contains({Small()}) ? 1 : 0)";
                    }
                    case 4 when !_spec && _p.Stacks.Count > 0:
                    {
                        var k = Pick(_p.Stacks);
                        return _r.Next(2) == 0 ? $"{k}.Count" : $"({k}.Count > 0 ? {k}.Peek() : 0)";
                    }
                    case 4 when _p.Duos.Count > 0: return $"{Pick(_p.Duos)}.{(_r.Next(2) == 0 ? "A" : "B")}!.V";
                    case 5: return extra;
                    default: return Pick(_p.Ints);
                }
            }
            int d = depth - 1;
            // (LINQ one time in eight: each call is a definition the verifier runs, so it is the costly part)
            int kind = _spec || _r.Next(8) > 0 ? _r.Next(11) : 11 + _r.Next(4);
            switch (kind)
            {
                case 0: case 1: return $"({Int(d, extra)} + {Int(d, extra)})";
                case 2: return _r.Next(5) == 0 ? $"unchecked({Int(d, extra)} - {Int(d, extra)} * {_r.Next(2, 9)})" : $"({Int(d, extra)} - {Int(d, extra)})"; // (unchecked wraps, exactly)
                case 3: return $"({_r.Next(-4, 5)} * {Int(d, extra)})"; // (by a constant: nonlinear arithmetic the solver cannot decide)
                case 4: return $"({Int(d, extra)} / {Divisor(d, extra)})";
                case 5: return $"({Int(d, extra)} % {Divisor(d, extra)})";
                case 6: return $"Math.{(_r.Next(2) == 0 ? "Min" : "Max")}({Int(d, extra)}, {Int(d, extra)})";
                case 7:
                    switch (_r.Next(5))
                    {
                        case 0: return $"H.Twice({Int(d, extra)})";
                        case 1: return $"L.Tri(Math.Abs({Int(d, extra)}) % 30)";
                        case 2 when _p.Counters.Count > 0:
                            return _spec || _r.Next(2) == 0 ? $"{Pick(_p.Counters)}.Weight()" : $"{Pick(_p.Counters)}.Next(Math.Abs({Int(d, extra)}) % 100)";
                        default: return $"Math.Abs({Int(d, extra)})";
                    }
                case 8: return $"({Bool(d, extra)} ? {Int(d, extra)} : {Int(d, extra)})";
                case 9:
                {
                    // an element (inside a loop, often the loop's own)
                    var loopVar = _p.Ints.LastOrDefault(l => l.StartsWith("i"));
                    if (loopVar != null && _r.Next(2) == 0) return $"xs[{loopVar}]";
                    return $"(xs.Length == 0 ? 0 : xs[{Index()}])";
                }
                case 10:
                {
                    // a double back to an int: guarded into range, or not (then it must fit)
                    var f = Double(d);
                    return _r.Next(3) == 0 ? $"(int){Paren(f)}" : $"({f} >= -1000.0 && {f} <= 1000.0 ? (int){Paren(f)} : 0)";
                }
                case 11: return $"xs.Count(x => {Lambda()})";
                case 12: return $"xs.Where(x => {Lambda()}).Count()";
                case 13: return _r.Next(2) == 0 ? "xs.Sum()" : $"xs.Select(x => {LambdaInt()}).Sum()";
                default: return _r.Next(2) == 0 ? $"(xs.Length == 0 ? 0 : xs.{(_r.Next(2) == 0 ? "Max" : "Min")}())" : $"xs.Select(x => {LambdaInt()}).FirstOrDefault()";
            }
        }

        /// <summary>
        /// A bitwise operator or a shift. Mostly brought back into a small range: their results are often huge, and then
        /// a later + really does overflow, so that the method can't verify and tests nothing.
        /// </summary>
        private string BitwiseInt(int depth, string extra)
        {
            string x = Int(depth, extra), e;
            switch (_r.Next(6))
            {
                case 0: return $"({x} & {new[] { 1, 3, 15, 63, 255, 0xF0, 0xC0 }[_r.Next(7)]})";
                case 1: e = $"({x} | {new[] { 1, 3, 0x80, 0xC0, -1 }[_r.Next(5)]})"; break;
                case 2: e = $"({x} ^ {(_r.Next(2) == 0 ? _r.Next(1, 256).ToString() : Int(depth, extra))})"; break;
                case 3: e = $"({x} {new[] { "<<", ">>", ">>>" }[_r.Next(3)]} {(_r.Next(4) == 0 ? _r.Next(0, 40) : _r.Next(0, 9))})"; break;
                case 4: e = $"(~{x})"; break;
                default: e = $"({x} {new[] { "&", "|", "^" }[_r.Next(3)]} {Int(depth, extra)})"; break;
            }
            return _r.Next(4) == 0 ? e : $"({e} & 1023)";
        }

        private static string Paren(string e) => e.StartsWith("(") && e.EndsWith(")") ? e : $"({e})";

        private string Double(int depth)
        {
            if (depth <= 0 || _r.Next(3) == 0)
            {
                switch (_r.Next(4))
                {
                    case 0 when _p.Doubles.Count > 0: return Pick(_p.Doubles);
                    case 1:
                    {
                        // (through a - a, exactly zero, so that C# does not fold it: (int)1e300 would not compile)
                        var lit = new[] { "0.5", "0.1", "-0.0", "1e300", "3.0", "double.NaN", "double.PositiveInfinity" }[_r.Next(7)];
                        return lit == "-0.0" ? "(-(double)(a - a))" : $"((double)(a - a) + {lit})";
                    }
                    // (an integer as a double: with symbolic inputs that is costly for the solver, so only pinned)
                    default: return _pinned ? $"(double){Int(0)}" : $"((double)(a - a) + {new[] { "2.0", "-1.5", "1e10" }[_r.Next(3)]})";
                }
            }
            int d = depth - 1;
            switch (_r.Next(7))
            {
                case 0: return $"({Double(d)} + {Double(d)})";
                case 1: return $"({Double(d)} - {Double(d)})";
                case 2: return $"({Double(d)} * {Double(d)})";
                case 3: return $"({Double(d)} / {Double(d)})";
                case 4: return $"Math.Sqrt({Double(d)})";
                case 5: return $"Math.{(_r.Next(2) == 0 ? "Min" : "Max")}({Double(d)}, {Double(d)})";
                default: return $"Math.{new[] { "Abs", "Floor", "Ceiling" }[_r.Next(3)]}({Double(d)})";
            }
        }

        // a divisor: often one that cannot be zero
        private string Divisor(int depth, string extra)
        {
            if (_r.Next(3) > 0)
                return _r.Next(2) == 0 ? (_r.Next(1, 7) * (_r.Next(2) == 0 ? 1 : -1)).ToString() : $"(Math.Abs({Int(depth, extra)}) % 5 + 1)";
            // any: a constant zero would not compile, so a constant is made to depend on a
            var e = Int(depth, extra);
            return e.Any(char.IsLetter) ? e : $"(a - a + {e})";
        }

        private string Lambda() => $"x {Cmp()} {Small()}";
        // (a lambda is verified on its own, for any x: so nothing that can overflow)
        private string LambdaInt() => new[] { "x", $"x % {_r.Next(1, 5)}", $"x / {_r.Next(1, 5)}", $"Math.Max(x, {Small()})", $"Math.Min(x, {Small()})", $"(x > {Small()} ? 1 : 0)" }[_r.Next(6)];

        private string Cmp() => new[] { "<", "<=", ">", ">=", "==", "!=" }[_r.Next(6)];

        private string Bool(int depth, string extra)
        {
            if (depth <= 0 || _r.Next(3) == 0)
            {
                // (patterns: on the array, a list pattern; on an int?, a relational one)
                if (_r.Next(10) == 0) return $"xs is [>= {Small()}, ..]";
                if (_p.Nullables.Count > 0 && _r.Next(8) == 0) return $"{Pick(_p.Nullables)} is > {Small()}";
                return $"{Int(1, extra)} {Cmp()} {Int(1, extra)}";
            }
            int d = depth - 1;
            switch (_r.Next(_spec ? 6 : 7))
            {
                case 0: return $"({Bool(d, extra)} && {Bool(d, extra)})";
                case 1: return $"({Bool(d, extra)} || {Bool(d, extra)})";
                case 2: return $"!({Bool(d, extra)})";
                case 3: return _r.Next(2) == 0 ? $"double.IsNaN({Double(d)})" : $"{Double(d)} {Cmp()} {Double(d)}";
                case 4:
                {
                    // aliasing, and records' value equality
                    if (_p.Pts.Count > 0 && _r.Next(2) == 0) return $"{Pick(_p.Pts)} {(_r.Next(2) == 0 ? "==" : "!=")} {Pick(_p.Pts)}";
                    return $"{Pick(_p.Cells)} {(_r.Next(2) == 0 ? "==" : "!=")} {(_r.Next(2) == 0 ? "d" : Pick(_p.Cells))}";
                }
                case 6 when _p.Nullables.Count > 0 && _r.Next(3) == 0: return $"{Pick(_p.Nullables)} is > {Small()}"; // (a relational pattern on int?)
                case 6 when _r.Next(4) == 0: return $"xs is [>= {Small()}, ..]"; // (a list pattern)
                case 6 when _p.Shapes.Count > 1 && _r.Next(2) == 0:
                    return _r.Next(2) == 0 ? $"{Pick(_p.Shapes)} == {Pick(_p.Shapes)}" : $"{Pick(_p.Shapes)} is Shape.Seg";
                case 6 when _r.Next(4) == 0:
                {
                    string x = Pick(_p.Strings), y = Pick(_p.Strings), l = Letter();
                    return new[]
                    {
                        $"{x}.StartsWith({l})", $"{x}.EndsWith({l})", $"{x}.Contains({l})", $"{x}.IndexOf({l}) >= 0",
                        $"{x}.StartsWith(\"ab\", StringComparison.Ordinal)", $"{x} == \"ab\"", $"{x} + {y} == \"aba\"", $"{x} + {y} == {y} + {x}",
                    }[_r.Next(8)];
                }
                case 6 when _p.Strings.Count > 1 && _r.Next(4) == 0:
                    return _r.Next(2) == 0 ? $"{Pick(_p.Strings)} {(_r.Next(2) == 0 ? "==" : "!=")} {Pick(_p.Strings)}" : $"string.IsNullOrEmpty({Pick(_p.Strings)})";
                case 6: return $"xs.Any(x => {Lambda()})";
                default: return $"{Int(d, extra)} {Cmp()} {Int(d, extra)}";
            }
        }

        // ------------------------------------------------------------------ rendering

        /// <summary>A call to another generated method: its true variant (verified, run), or its probe, run quietly.</summary>
        private static string Calls(string text, Mode mode) =>
            System.Text.RegularExpressions.Regex.Replace(text, @"⟪call:(\d+)⟫\(a, b, xs, c, d, t\)", m => mode == Mode.Probe
                ? $"RT.Call(() => M{m.Groups[1].Value}(a, b, xs, c, d, t))"
                : mode == Mode.Run ? $"RT.Call(() => M{m.Groups[1].Value}T(a, b, xs, c, d, t))" : $"M{m.Groups[1].Value}T(a, b, xs, c, d, t)");

        private static void Emit(StringBuilder sb, Stmt s, int indent, Mode mode, Func<int, bool> kept, int planted = -1, string name = null)
        {
            var pad = new string(' ', 4 * indent);
            void Body(List<Stmt> list)
            {
                sb.AppendLine($"{pad}{{");
                foreach (var t in list) Emit(sb, t, indent + 1, mode, kept, planted, name);
                sb.AppendLine($"{pad}}}");
            }
            switch (s)
            {
                case Line l: sb.AppendLine(pad + Calls(l.Text, mode)); break;
                case GhostCheck g:
                {
                    // (verified: the assertion, or planted, its negation; run: the ghost code alone (erased); probed: reached?)
                    var a = mode == Mode.Verify ? (kept(g.Id) ? $"Spec.Assert({(g.Id == planted ? g.False : g.True)});" : "")
                          : mode == Mode.Probe ? $"Probe.Hit({g.Id}, () => true);" : "";
                    sb.AppendLine(pad + g.Template.Replace("⟨A⟩", a));
                    break;
                }
                case Assert a:
                    if (!kept(a.Id)) break;
                    sb.AppendLine(mode == Mode.Verify ? $"{pad}Spec.Assert({a.Cond});"
                                : mode == Mode.Run ? $"{pad}if (!({a.Cond})) throw new Failed(\"assertion {a.Id}\");"
                                : $"{pad}Probe.Hit({a.Id}, () => {a.Cond});");
                    break;
                case If i:
                    sb.AppendLine($"{pad}if ({i.Cond})");
                    Body(i.Then);
                    if (i.Else != null)
                    {
                        sb.AppendLine($"{pad}else");
                        Body(i.Else);
                    }
                    break;
                case For f:
                {
                    var invariants = f.Invariants.Where(a => kept(a.Id)).ToList();
                    if (mode == Mode.Verify)
                    {
                        sb.AppendLine($"{pad}for (int {f.Var} = 0; {f.Var} < xs.Length; {f.Var}++)");
                        sb.AppendLine($"{pad}{{");
                        foreach (var a in invariants) sb.AppendLine($"{pad}    Spec.Invariant({a.Cond});");
                        if (f.Measure >= 0 && kept(f.Measure)) sb.AppendLine($"{pad}    Spec.Decreases({(f.Measure == planted ? f.Var : $"xs.Length - {f.Var}")});");
                        foreach (var t in f.Body) Emit(sb, t, indent + 1, mode, kept, planted, name);
                        sb.AppendLine($"{pad}}}");
                        break;
                    }
                    // (to run: the loop as a while, its invariants checked at every head, the last, on leaving, too)
                    sb.AppendLine($"{pad}{{");
                    sb.AppendLine($"{pad}    int {f.Var} = 0;");
                    sb.AppendLine($"{pad}    while (true)");
                    sb.AppendLine($"{pad}    {{");
                    foreach (var a in invariants)
                        sb.AppendLine(mode == Mode.Run ? $"{pad}        if (!({a.Cond})) throw new Failed(\"invariant {a.Id}\");" : $"{pad}        Probe.Hit({a.Id}, () => {a.Cond});");
                    sb.AppendLine($"{pad}        if (!({f.Var} < xs.Length)) break;");
                    foreach (var t in f.Body) Emit(sb, t, indent + 2, mode, kept, planted, name);
                    // (the measure is about the back edge: a loop that never gets there has no wrong measure)
                    if (f.Measure >= 0 && mode == Mode.Probe) sb.AppendLine($"{pad}        Probe.Hit({f.Measure}, () => true);");
                    sb.AppendLine($"{pad}        {f.Var}++;");
                    sb.AppendLine($"{pad}    }}");
                    sb.AppendLine($"{pad}}}");
                    break;
                }
                case Foreach fe:
                    sb.AppendLine($"{pad}foreach ({fe.Type} {fe.Var} in {fe.Over})");
                    Body(fe.Body);
                    break;
                case Try t:
                    sb.AppendLine($"{pad}try");
                    Body(t.Body);
                    sb.AppendLine(t.Catches == null ? $"{pad}finally" : $"{pad}catch ({t.Catches})");
                    if (!t.Rethrow) Body(t.Handler);
                    else
                    {
                        sb.AppendLine($"{pad}{{");
                        foreach (var h in t.Handler) Emit(sb, h, indent + 1, mode, kept, planted, name);
                        sb.AppendLine($"{pad}    throw;");
                        sb.AppendLine($"{pad}}}");
                    }
                    break;
            }
        }
    }
}
