using System.Runtime.CompilerServices;
using System.Collections.Generic;
using System.Globalization;
using System.Linq;
using System.Numerics;
using Microsoft.CodeAnalysis;

namespace CsVerify.Verifier.Boogie
{
    // The passes from Roslyn to Boogie, each from one level's trees to the next's (docs/boogie.md):
    //   level 0    Roslyn's operations and control-flow graph
    //   Lowering:  level 0 -> level 1, the kernel ("idealized C#", this file): blocks of kernel statements, C#'s meaning
    //              kept in typed nodes (KArith, KConv, KElem, KLen, KFnCall), checks not yet made
    //   Checks:    level 1 -> level 2 (Math.cs): each of those nodes made mathematics, and the asserts (and assumes) it
    //              needs, in evaluation order; well-definedness, postconditions at returns, invariants and measures,
    //              termination, non-null arguments
    //   Heap:      level 2 -> level 3 (the same types): stores and allocations made map updates; what each procedure modifies
    //   Printer:   level 3 -> Boogie text, and which line is which check

    /// <summary>How integer arithmetic is meant where it is.</summary>
    internal enum KMode
    {
        /// <summary>C#'s default context: overflow is an obligation.</summary>
        Default,
        /// <summary>checked: overflow throws, which ends the path.</summary>
        Checked,
        /// <summary>unchecked: wraps around.</summary>
        Unchecked,
        /// <summary>specifications and ghost code: mathematics.</summary>
        Math,
    }

    // ------------------------------------------------------------------ expressions

    internal abstract partial class KExpr { }

    /// <summary>A literal, as Boogie writes it ("5", "(-3)", "true", "null").</summary>
    internal sealed class KLit : KExpr
    {
        public string Text;

        /// <summary>Of an integer literal: its value.</summary>
        public BigInteger? Number;

        /// <summary>A number the program writes (a C# constant): Dafny's Lit, which the printer marks it with ($lit).</summary>
        public bool Written;
        public KLit(string text)
        {
            Text = text;
        }

        /// <summary>An integer literal.</summary>
        public static KLit Of(BigInteger n, bool written = false) =>
            new KLit(n < 0 ? $"({n.ToString(CultureInfo.InvariantCulture)})" : n.ToString(CultureInfo.InvariantCulture)) { Number = n, Written = written };

        public static KLit True => new KLit("true");
        public static KLit False => new KLit("false");
        public static KLit Null => new KLit("null");
        public static KLit Zero => Of(0);
        public static KLit One => Of(1);
        public static KLit MinusOne => Of(-1);

        /// <summary>The empty set of objects.</summary>
        public static KLit NoObjects => new KLit(MLit.NoObjectsText);
    }

    /// <summary>A variable: a parameter, a local, a quantifier's variable, "result".</summary>
    internal sealed class KVar : KExpr
    {
        public string Name;
        /// <summary>An atom: a fresh variable of the lowering's, which a binder closes over (Nameless.Close); none leaves the lowering.</summary>
        public bool Atom;
        public KVar(string name)
        {
            Name = name;
        }
    }

    /// <summary>
    /// An operation of Boogie's (or the prelude's): a binary or unary operator ("+", "&&", "!", "==>"...), "ite", "div"
    /// and "rem" (C#'s), "len", "old", "wrap" (an expression, the low end and the size), "sel" (a map, a reference, an
    /// index).
    /// </summary>
    internal sealed class KOp : KExpr
    {
        public string Op;
        public KExpr[] Args;
        public KOp(string op, params KExpr[] args)
        {
            Op = op;
            Args = args;
        }

        /// <summary>A map read: map[at] (map[at][at2], with two).</summary>
        public static KOp Sel(string map, params KExpr[] at) => new KOp("sel", at.Prepend(new KVar(map)).ToArray());

        /// <summary>A map with one entry changed: map[at := value].</summary>
        public static KOp Store(string map, KExpr at, KExpr value) => new KOp("store", new KVar(map), at, value);

        public static KOp Eq(KExpr a, KExpr b) => new KOp("==", a, b);
        public static KOp Ne(KExpr a, KExpr b) => new KOp("!=", a, b);
        public static KOp Not(KExpr a) => new KOp("!", a);
        public static KOp AndAlso(KExpr a, KExpr b) => new KOp("&&", a, b);
        public static KOp OrElse(KExpr a, KExpr b) => new KOp("||", a, b);
        public static KOp Lt(KExpr a, KExpr b) => new KOp("<", a, b);
        public static KOp Le(KExpr a, KExpr b) => new KOp("<=", a, b);
        public static KOp Gt(KExpr a, KExpr b) => new KOp(">", a, b);
        public static KOp Ge(KExpr a, KExpr b) => new KOp(">=", a, b);
        public static KOp Plus(KExpr a, KExpr b) => new KOp("+", a, b);
        public static KOp Minus(KExpr a, KExpr b) => new KOp("-", a, b);
        public static KOp Implies(KExpr a, KExpr b) => new KOp("==>", a, b);
        public static KOp Ite(KExpr c, KExpr then, KExpr otherwise) => new KOp("ite", c, then, otherwise);

        /// <summary>A read of a map given as an expression: map[at] (map[at][at2], with two).</summary>
        public static KOp Sel(KExpr map, params KExpr[] at) => new KOp("sel", at.Prepend(map).ToArray());

        /// <summary>A map given as an expression, with one entry changed: map[at := value].</summary>
        public static KOp Store(KExpr map, KExpr at, KExpr value) => new KOp("store", map, at, value);

        public static KOp Times(KExpr a, KExpr b) => new KOp("*", a, b);
        public static KOp Length(KExpr a) => new KOp("len", a);
        public static KOp Old(KExpr a) => new KOp("old", a);

        /// <summary>A map as Boogie's lambda: (lambda var: type :: body), closed over var.</summary>
        public static KMapLambda MapLambda(string var, string type, KExpr body) => KMapLambda.Of(var, type, body);

        /// <summary>The conjunction of these, left to right; true, of none.</summary>
        public static KExpr AndAll(IEnumerable<KExpr> xs)
        {
            KExpr all = null;
            foreach (var x in xs)
            {
                all = all == null ? x : AndAlso(all, x);
            }
            return all ?? KLit.True;
        }

        public static KExpr AndAll(params KExpr[] xs) => AndAll((IEnumerable<KExpr>)xs);

        /// <summary>The disjunction of these, left to right; false, of none.</summary>
        public static KExpr OrAny(IEnumerable<KExpr> xs)
        {
            KExpr any = null;
            foreach (var x in xs)
            {
                any = any == null ? x : OrElse(any, x);
            }
            return any ?? KLit.False;
        }

        /// <summary>The sum of these (at least one), left to right.</summary>
        public static KExpr Sum(IEnumerable<KExpr> xs)
        {
            KExpr sum = null;
            foreach (var x in xs)
            {
                sum = sum == null ? x : Plus(sum, x);
            }
            return sum;
        }

        /// <summary>The product of these (at least one), left to right.</summary>
        public static KExpr Product(IEnumerable<KExpr> xs)
        {
            KExpr product = null;
            foreach (var x in xs)
            {
                product = product == null ? x : Times(product, x);
            }
            return product;
        }

        public static KOp IsNull(KExpr a) => new KOp("==", a, KLit.Null);
        public static KOp NotNull(KExpr a) => new KOp("!=", a, KLit.Null);
    }

    /// <summary>
    /// forall or exists over a variable of its own (an int, unless said): range ==> body, or range && body. Locally
    /// nameless: the variable is index 0 in its parts (KBound); a name is the printer's.
    /// </summary>
    internal sealed class KQuant : KExpr
    {
        public bool Forall;
        /// <summary>Its variable's Boogie type (int, unless said).</summary>
        public string Type;
        public KExpr Range, Body;
        /// <summary>Its triggers, each one on its own (null: the solver's choice).</summary>
        public KExpr[] Trigger;
        /// <summary>
        /// One quantifier block with the universal quantifier that is its body (forall x, y :: ...): of both
        /// variables at once, the triggers the inner one's. It has no range and no triggers of its own.
        /// </summary>
        public bool Block;
        /// <summary>Its weight for the solver, which adds to the cost of each instance (0: the solver's own).</summary>
        public int Weight;

        /// <summary>A quantifier of these parts, each already of its variable as index 0.</summary>
        public KQuant(bool forall, string type, KExpr range, KExpr body, KExpr[] trigger = null)
        {
            Forall = forall;
            Type = type;
            Range = range;
            Body = body;
            Trigger = trigger;
        }

        /// <summary>A quantifier of these parts, each of a variable of this name: closed over it.</summary>
        public static KQuant Over(bool forall, string var, string type, KExpr range, KExpr body, KExpr[] trigger = null) =>
            new KQuant(forall, type, range == null ? null : Nameless.CloseName(range, var), Nameless.CloseName(body, var), trigger?.Select(t => Nameless.CloseName(t, var)).ToArray());

        /// <summary>forall var: int, (range ==>) body.</summary>
        public static KQuant ForAll(string var, KExpr body, KExpr range = null) => ForAll(var, "int", body, range);

        /// <summary>forall var: type, (range ==>) body.</summary>
        public static KQuant ForAll(string var, string type, KExpr body, KExpr range = null) => Quant(true, var, type, body, range);

        /// <summary>exists var: int, (range &&) body.</summary>
        public static KQuant Exists(string var, KExpr body, KExpr range = null) => Exists(var, "int", body, range);

        /// <summary>exists var: type, (range &&) body.</summary>
        public static KQuant Exists(string var, string type, KExpr body, KExpr range = null) => Quant(false, var, type, body, range);

        private static KQuant Quant(bool forall, string var, string type, KExpr body, KExpr range) => Over(forall, var, type, range, body);

        /// <summary>Of the same kind and type as this, of these parts (each already of the variable as index 0).</summary>
        public KQuant WithParts(KExpr range, KExpr body, KExpr[] trigger = null) => new KQuant(Forall, Type, range, body, trigger) { Block = Block, Weight = Weight };

        /// <summary>forall var: type and the variables of this universal quantifier, in one block (Block).</summary>
        public static KQuant BlockWith(string var, string type, KQuant inner) => new KQuant(true, type, null, Nameless.CloseName(inner, var)) { Block = true };

        /// <summary>Its parts of its variable as this name (opened at it): range (or null), body, triggers (or null).</summary>
        public (KExpr range, KExpr body, KExpr[] trigger) OpenedAt(string var)
        {
            var at = new KExpr[] { new KVar(var) };
            var range = Range == null ? null : Nameless.Open(Range, at);
            var body = Nameless.Open(Body, at);
            var trigger = Trigger?.Select(t => Nameless.Open(t, at)).ToArray();
            return (range, body, trigger);
        }
    }

    /// <summary>
    /// A function's value: the function, its layer (null: the caller's), the field maps it reads, its arguments (the
    /// receiver first, for an instance one); the element maps are the printer's.
    /// </summary>
    internal sealed class KFnApp : KExpr
    {
        public IMethodSymbol Callee;
        public string Function;
        public string Layer;
        public List<string> Fields = new List<string>();
        public KExpr[] Args;
        /// <summary>A function over a predicate: the snapshot of the instance its value is of (in place of the memory).</summary>
        public KExpr Snap;
        /// <summary>Of its arguments alone (a library stub's): no layer, no memory.</summary>
        public bool Plain;
        /// <summary>Of a snapshot of the memory (a call frame's, s<i>n</i>): its maps' names, so prefixed (null: the memory now).</summary>
        public string MapsAt;

        /// <summary>The same application at these arguments and snapshot.</summary>
        public KFnApp WithArgs(KExpr[] args, KExpr snap) => new KFnApp
        {
            Callee = Callee,
            Function = Function,
            Layer = Layer,
            Fields = Fields,
            Args = args,
            Snap = snap,
            Plain = Plain,
            MapsAt = MapsAt,
        };

        /// <summary>A level 2 application in the kernel, at these arguments and snapshot.</summary>
        public static KFnApp Of(MFnApp f, KExpr[] args, KExpr snap) => new KFnApp
        {
            Callee = f.Callee,
            Function = f.Function,
            Layer = f.Layer,
            Fields = f.Fields,
            Args = args,
            Snap = snap,
            Plain = f.Plain,
            MapsAt = f.MapsAt,
        };
    }

    // (C#'s meaning, until Checks)

    /// <summary>+ - * / % of C# integers, in a mode.</summary>
    internal sealed class KArith : KExpr
    {
        public string Op;
        public KExpr Left, Right;
        public ITypeSymbol Type;
        public KMode Mode;
        public SyntaxNode At;
        /// <summary>Where an OverflowException it throws (checked, or MinValue / -1) goes, where exceptions are seen.</summary>
        public string ThrowsTo;
    }

    /// <summary>An explicit conversion between integer types.</summary>
    internal sealed class KConv : KExpr
    {
        public KExpr Value;
        public ITypeSymbol From, To;
        public KMode Mode;
        public SyntaxNode At;
        /// <summary>Checked, and it doesn't fit: where the OverflowException goes (as KArith's).</summary>
        public string ThrowsTo;
    }

    /// <summary>
    /// A collection read through its interface (IList, IReadOnlyList, ICollection, IReadOnlyCollection): its Count, or
    /// its element at Index. An array's, a modeled collection's, or else a value of the state (Fresh: unknown at each read).
    /// </summary>
    internal sealed class KIfc : KExpr
    {
        public bool Item;
        public KExpr Of, Index;
        public ITypeSymbol Element;
        public bool Fresh;
        public SyntaxNode At, OfAt;
    }

    /// <summary>let Var = Value in Body: a local of a [Pure] body of statements (Checks substitutes it).</summary>
    internal sealed class KLet : KExpr
    {
        /// <summary>Its value, and its body of the variable as index 0 (KBound).</summary>
        public readonly KExpr Value, Body;

        public KLet(KExpr value, KExpr body)
        {
            Value = value;
            Body = body;
        }

        /// <summary>let var := value in body, closed over var.</summary>
        public static KLet Of(string var, KExpr value, KExpr body) => new KLet(value, Nameless.CloseName(body, var));

        /// <summary>Its body of its variable as this name (opened at it).</summary>
        public KExpr BodyAt(string var) => Nameless.Open(Body, new KExpr[] { new KVar(var) });
    }

    /// <summary>A map as Boogie's lambda, over one variable of its type: index 0 in its body (KBound).</summary>
    internal sealed class KMapLambda : KExpr
    {
        public readonly string Type;
        public readonly KExpr Body;

        public KMapLambda(string type, KExpr body)
        {
            Type = type;
            Body = body;
        }

        /// <summary>(lambda var: type :: body), closed over var.</summary>
        public static KMapLambda Of(string var, string type, KExpr body) => new KMapLambda(type, Nameless.CloseName(body, var));

        public KMapLambda WithBody(KExpr body) => new KMapLambda(Type, body);

        /// <summary>Its body of its variable as this name (opened at it).</summary>
        public KExpr BodyAt(string var) => Nameless.Open(Body, new KExpr[] { new KVar(var) });
    }

    /// <summary>Spec.Multiset(a, n): the multiset of an integer array's a[0..n), unfolded one element where it's used (and whole where n is a literal).</summary>
    internal sealed class KMultiset : KExpr
    {
        public KExpr Array, Count;
        public ITypeSymbol ArrayType;
        public SyntaxNode At;
    }

    /// <summary>An array's element (a read): checked for null and bounds in code, well-defined if so in a specification.</summary>
    internal sealed class KElem : KExpr
    {
        /// <summary>A string's character (s[i]), not an array's element.</summary>
        public bool String;
        /// <summary>A collection's element in a specification: of this model (Items, Entries), where the index is below Size or in this Domain.</summary>
        public string Model, Domain;
        /// <summary>Of a model's read: the type of what the collection holds there (its element's, a dictionary's value's).</summary>
        public ITypeSymbol ItemType;
        public KExpr Array, Index;
        public ITypeSymbol ArrayType;
        public bool InSpec;
        /// <summary>A rectangular array's cell ($cell of its indices): each index checked against its dimension already, not against the length.</summary>
        public bool Unchecked;
        /// <summary>A span's cell: of its base, which a span within bounds has (no null check).</summary>
        public bool NoNull;
        /// <summary>In code that may run alongside other code (true, or while its tasks run): under cell permissions, its cell must be held to read (CSV1016).</summary>
        public KExpr Alongside;
        public SyntaxNode At, ArrayAt;
    }

    /// <summary>An array's length (or a string's, where String says so).</summary>
    internal sealed class KLen : KExpr
    {
        public bool String;
        public KExpr Array;
        public bool InSpec;
        public SyntaxNode At, ArrayAt;
    }

    /// <summary>A function's call in a specification: well-defined where its receiver isn't null and its precondition holds at the arguments.</summary>
    internal sealed class KFnCall : KExpr
    {
        public IMethodSymbol Callee;
        /// <summary>An instance one's receiver (null for a static one).</summary>
        public KExpr Receiver;
        public bool ReceiverIsThis;
        public KExpr[] Args;
        public SyntaxNode At, ReceiverAt;
        /// <summary>A [Pure] library member with a stub contract (a string's): a function its contract says all of, in code too.</summary>
        public bool Stub;
        /// <summary>The type arguments of a generic one without a receiver (KernelTypes.TypeTags), which it is a function of too.</summary>
        public KExpr[] TypeTags = new KExpr[0];
    }

    /// <summary>A field's value: of an object (checked not null, unless it is this), or a static field's (of the one object, null).</summary>
    internal sealed class KField : KExpr
    {
        public ISymbol Field;
        /// <summary>The object; null for a static field.</summary>
        public KExpr Instance;
        public bool OnThis;
        /// <summary>Of an object known not null where it's read (a property pattern's, after its null test): not checked.</summary>
        public bool NoNull;
        public SyntaxNode At, InstanceAt;
    }

    /// <summary>Spec.Acc(Obj): (write) permission to an [Owned] object. A fact where permissions are given or got; else "in hand".</summary>
    internal sealed class KAcc : KExpr
    {
        public KExpr Obj;
        public ITypeSymbol Type;
        public SyntaxNode At;
    }

    /// <summary>Spec.Acc(Arr, Lo, Hi) (Spec.Acc(Arr): all its cells), or Spec.AccRead, a share to read: permission to the cells a[Lo..Hi).</summary>
    internal sealed class KCells : KExpr
    {
        public KExpr Arr, Lo, Hi;
        public bool Read;
        public SyntaxNode At;
    }

    /// <summary>Spec.Acc(Obj, nameof(C.F)): permission to one field of an [Owned] object (Viper's acc(o.f)).</summary>
    internal sealed class KFieldAcc : KExpr
    {
        public KExpr Obj;
        public ISymbol Field;
        public ITypeSymbol Type;
        public SyntaxNode At;
    }

    /// <summary>An instance of a [Predicate]: P(Args), its permissions folded into it.</summary>
    internal sealed class KInst : KExpr
    {
        public IMethodSymbol Pred;
        public KExpr[] Args;
        public SyntaxNode At;
    }

    // ------------------------------------------------------------------ statements

    /// <summary>Spec.Fold(Inst) or Spec.Unfold(Inst).</summary>
    internal sealed class KFold : KStmt
    {
        public KInst Inst;
        public bool Unfold;
        public SyntaxNode At, InstAt;
    }

    /// <summary>After Checks: around a call that exchanges permissions, the caller keeps what it still holds (the program says which maps).</summary>
    internal sealed class KCallFrame : KStmt
    {
        public int Id;
        public bool After;
        public KExpr Receiver;
        public IMethodSymbol Callee;
        public List<string> Maps = new List<string>();
        /// <summary>A call that takes cells: those it was given (and the instances, whose folded cells go with them); it changes no others.</summary>
        public bool Cells;
        public List<(KExpr guard, KExpr atom)> Given = new List<(KExpr, KExpr)>();
        public List<string> ElementMaps = new List<string>();
        /// <summary>Each [Owned] map's field id (its single-field permission's).</summary>
        public Dictionary<string, int> FieldIds = new Dictionary<string, int>();
        public bool Fields;
        /// <summary>The globals the callee's postconditions read as they were (old): snapshotted before the call.</summary>
        public HashSet<string> OldGlobals = new HashSet<string>();
    }

    /// <summary>throw Value: not null (CSV1013, but in a proof); where exceptions are seen, it is the exception (ex$).</summary>
    internal sealed class KThrow : KStmt
    {
        public KExpr Value;
        public bool Seen;
        public SyntaxNode At;
    }

    /// <summary>new E(...) of an exception type: a new exception of exactly that type (dtype).</summary>
    internal sealed class KNewExc : KStmt
    {
        public string Var;
        public ITypeSymbol Type;
    }

    /// <summary>Leaving the method by an exception (ex$): its own EnsuresOnThrow clauses for the exception's type hold (CSV1002).</summary>
    internal sealed class KThrowExit : KStmt { }

    /// <summary>
    /// After Checks: the way a call (Call), or checked arithmetic (Overflow, out of range), throws instead: ex$ the
    /// exception, to the handlers at Target. The printer splits the block there.
    /// </summary>
    internal sealed class KFork : KStmt
    {
        public KCall Call;
        public KExpr Overflow;
        public string Target;
        /// <summary>The exception it throws, where it isn't a call's (null: any).</summary>
        public string Exception = "T#System.OverflowException";
    }

    internal abstract class KStmt { }

    internal sealed class KAssign : KStmt
    {
        public string Var;
        public KExpr Value;
        /// <summary>A local of non-nullable type: where its write is checked not null (CSV1014), and its name.</summary>
        public SyntaxNode NotNullAt;
        public string NotNullName;

        public static KAssign Of(string var, KExpr value, SyntaxNode notNullAt = null, string notNullName = null) => new KAssign
        {
            Var = var,
            Value = value,
            NotNullAt = notNullAt,
            NotNullName = notNullName,
        };
    }

    /// <summary>A write of a field (checked, until Checks; a map's, after Heap).</summary>
    internal sealed class KFieldStore : KStmt
    {
        public ISymbol Field;
        public KExpr Instance, Value;
        public bool OnThis;
        public SyntaxNode At, InstanceAt;
        /// <summary>
        /// A constructor nobody wrote sets a member of the object it builds: no write of the program's, so nothing is
        /// checked of it (an initializer's null is the static checks', where the class is), and no other object changes.
        /// </summary>
        public bool Initial;
    }

    /// <summary>Own.New(obj, out View) (Kind "new": the view of a new object) or Own.Drop(Obj) (Kind "drop").</summary>
    internal sealed class KOwn : KStmt
    {
        public string Kind;
        public KExpr Obj;
        public string View;
        public ITypeSymbol Type;
        public SyntaxNode At;
        /// <summary>Own.New of an object not made there: reported already (CSV1016), its invariant not proved again.</summary>
        public bool Unchecked;
        /// <summary>Own.Take and Own.Give: the [Owns] field, the object given and its view, as written.</summary>
        public ISymbol Field;
        public KExpr Value, ViewValue;
        public SyntaxNode SlotAt, ValueAt, ViewAt;
        /// <summary>A view packed: the package's type.</summary>
        public ITypeSymbol Into;
    }

    /// <summary>The tree roots change: Take's split (what was below the taken object is in its tree or the container's), Give's join.</summary>
    internal sealed class KRoots : KStmt
    {
        public bool Join;
        public KExpr Container, Child;
        public List<string> Siblings = new List<string>();
    }

    /// <summary>new C(args): an object allocated into Var, its fields their defaults, then its constructor (null: an implicit one).</summary>
    internal sealed class KNewObj : KStmt
    {
        public string Var;
        public ITypeSymbol Type;
        public IMethodSymbol Ctor;
        public KExpr[] Args;
        public SyntaxNode[] ArgsAt;
        public SyntaxNode At;
        public Check Check;
        /// <summary>Of a constructor nobody wrote: the members what follows sets (the rest of those with a value are unknown). Its invariant is assumed there (KConstructed).</summary>
        public HashSet<ISymbol> Given;
        /// <summary>An initializer follows, which sets members of it: its invariant is proved once that has run (KConstructed), and not assumed here.</summary>
        public bool Initialized;
        /// <summary>Where an exception its constructor throws goes, where exceptions are seen (as KCall's).</summary>
        public string ThrowsTo;
        /// <summary>The code expects what the constructor's guards throw (as KCall's).</summary>
        public bool Unguarded;
        /// <summary>Where the call is a guard of this method's own (as KCall's).</summary>
        public KExpr Passes;
    }

    /// <summary>
    /// An object is built: its class's invariant holds from here. Proved, where what built it proves it nowhere else: a
    /// constructor nobody wrote, and an initializer (an object's, or a with's), which sets members after the constructor.
    /// A with's copy that sets none has what its original has.
    /// </summary>
    internal sealed class KConstructed : KStmt
    {
        public string Var;
        public ITypeSymbol Type;
        public bool Prove;
        public SyntaxNode At;
    }

    /// <summary>A view's cells come into hand (Grant), or go (they're another's now, or freed).</summary>
    internal sealed class KMemCells : KStmt
    {
        public List<KCells> Cells;
        public bool Grant;

        public static KMemCells Of(List<KCells> cells, bool grant) => new KMemCells
        {
            Cells = cells,
            Grant = grant,
        };
    }

    /// <summary>
    /// The arrays a library call may read or write (Checks, which knows whether the method holds cell permissions): without
    /// them, where it may write, every element map unknown (Fresh, a map each); with them, all the cells of each array
    /// it's handed held (to write, wholly; to read, some), and those it may write unknown (Rows, a row each), where it's
    /// handed nothing else (Plain).
    /// </summary>
    internal sealed class KLibraryArrays : KStmt
    {
        public List<(KExpr array, string map, string row)> Arrays = new List<(KExpr, string, string)>();
        public List<(string map, string fresh)> Fresh = new List<(string, string)>();
        public bool Write, Plain;
        /// <summary>It's handed a span, or is a span's: whose cells they are isn't known.</summary>
        public bool Spans;
        public SyntaxNode At;

        public void AddArray((KExpr array, string map, string row) array) => Arrays.Add(array);

        public void AddFresh((string map, string fresh) fresh) => Fresh.Add(fresh);
    }

    /// <summary>Map[Ref] := Value, Value a specification (a new array's row, a new list's Items or Size: LINQ's copies).</summary>
    internal sealed class KRow : KStmt
    {
        public string Map;
        public KExpr Ref, Value;
        /// <summary>Where the program writes the row (checked against Spec.Modifies, CSV1017); null for the kernel's own.</summary>
        public SyntaxNode At;

        public static KRow Of(string map, KExpr @ref, KExpr value, SyntaxNode at = null) => new KRow
        {
            Map = map,
            Ref = @ref,
            Value = value,
            At = at,
        };
    }

    /// <summary>Memory cells [Lo, Hi) of Map's row at null set to Value (AllocArray's fill).</summary>
    internal sealed class KFill : KStmt
    {
        public string Map;
        public KExpr Lo, Hi, Value;
    }

    /// <summary>A write of an array's element (checked for null and bounds, until Checks; a map's, after).</summary>
    internal sealed class KStore : KStmt
    {
        /// <summary>A memory cell (the row at null), written through a view: no array to check.</summary>
        public bool Memory;
        public KExpr Array, Index, Value;
        public ITypeSymbol ArrayType;
        public SyntaxNode At, ArrayAt;
        /// <summary>A rectangular array's cell: each index checked against its dimension already, not against the length.</summary>
        public bool Unchecked;
        /// <summary>A member of the struct in a cell is written: that member's value is checked not to hold null, not the whole struct's.</summary>
        public bool Member;
        /// <summary>A span's cell: of its base, which a span within bounds has (no null check).</summary>
        public bool NoNull;
        /// <summary>After Checks: checked.</summary>
        public bool Checked;
    }

    /// <summary>new T[n] (with an initializer's elements): into Var.</summary>
    internal sealed class KNew : KStmt
    {
        public string Var;
        public ITypeSymbol ArrayType;
        public KExpr Size;
        public KExpr[] Elements;
        /// <summary>Every cell, as a map from its index (a query's copy, ToArray's); null: the initializer's, the rest the default.</summary>
        public KExpr Cells;

        public static KNew Of(string var, ITypeSymbol arrayType, KExpr size, KExpr[] elements = null, KExpr cells = null) => new KNew
        {
            Var = var,
            ArrayType = arrayType,
            Size = size,
            Elements = elements,
            Cells = cells,
        };
    }

    /// <summary>
    /// A new collection made with what it holds (a query's copy, ToList's or ToHashSet's): an object not allocated
    /// before, each of its models' rows a specification.
    /// </summary>
    internal sealed class KNewCollection : KStmt
    {
        public string Var;
        public (string map, KExpr value)[] Rows;
        /// <summary>A collection of the program's, not a captured variable's cell.</summary>
        public bool Collection => Rows.Length > 0;

        public static KNewCollection Of(string var, params (string map, KExpr value)[] rows) => new KNewCollection
        {
            Var = var,
            Rows = rows,
        };
    }

    internal sealed class KCall : KStmt
    {
        public IMethodSymbol Callee;
        /// <summary>The variables its ref and out arguments are (by parameter ordinal): they get what it gives back.</summary>
        public List<(int param, string var)> RefOuts = new List<(int, string)>();
        /// <summary>An instance method's receiver (null for a static one).</summary>
        public KExpr Receiver;
        public bool ReceiverIsThis;
        public SyntaxNode ReceiverAt;
        public KExpr[] Args;
        /// <summary>The variable its result goes to; null for none.</summary>
        public string Result;
        /// <summary>A struct's method that writes this: the variable the receiver's new value goes to.</summary>
        public string ThisOut;
        public SyntaxNode At;
        /// <summary>Where each argument is (for a non-null one's check).</summary>
        public SyntaxNode[] ArgsAt;
        /// <summary>
        /// A query applies a lambda to what its source gives: a parameter the lambda gives no type has the type C#
        /// inferred of the source's elements, which asks nothing of them, so it takes what it is given, null or not,
        /// and the lambda's body is checked with that.
        /// </summary>
        public bool Applies;
        public Check Check;
        /// <summary>Where an exception it throws goes, where exceptions are seen (a try's handlers, or the method's exit).</summary>
        public string ThrowsTo;
        /// <summary>The code around it expects what the callee's guards throw: the call needn't show what they check.</summary>
        public bool Unguarded;
        /// <summary>Where the call is a guard of this method's own: what holds of its arguments unless it throws, which is its callers' to show. Else null.</summary>
        public KExpr Passes;
        /// <summary>
        /// A call that runs alongside (a task's, a thread's): 1, its start, where its preconditions are checked and the
        /// permissions they ask for given; 2, its join (of <see cref="Started"/>), where it returns what its postconditions give.
        /// </summary>
        public int Phase;
        public KCall Started;

        /// <summary>The join (the second phase) of a started call: where its result and its ref and out arguments come back.</summary>
        public static KCall JoinOf(KCall started) => new KCall
        {
            Callee = started.Callee,
            Started = started,
            Result = started.Result,
            At = started.At,
            ArgsAt = started.ArgsAt,
            RefOuts = started.RefOuts,
            Phase = 2,
        };
    }

    /// <summary>A call of a delegate (a Func or an Action): checked not null, and that it accepts the arguments.</summary>
    internal sealed class KInvoke : KStmt
    {
        public string Result;
        public KExpr Delegate;
        public KExpr[] Args;
        /// <summary>Its signature, as Boogie's types ("int.int"): which $pre, $post and $call.</summary>
        public string Key;
        /// <summary>Of a library's delegate type, which is only made of a lambda that needs nothing: it accepts any arguments.</summary>
        public bool AcceptsAny;
        public SyntaxNode At, DelegateAt;
    }

    /// <summary>
    /// A lambda made a delegate: a reference, and what it accepts ($pre: its Spec.Requires, or anything) and gives
    /// ($post: its postconditions and an expression's value), for every argument; whether it changes nothing.
    /// </summary>
    internal sealed class KLambda : KStmt
    {
        public string Var, Key;
        /// <summary>The lambda, or the method a method group names: whose inferred frame is the delegate's.</summary>
        public IMethodSymbol Code;
        public SyntaxNode At;
        public List<(string name, string type)> Params = new List<(string, string)>();
        public string ResultType;
        /// <summary>Its precondition (of the parameters q$x); null: it accepts anything.</summary>
        public KExpr Pre;
        /// <summary>What it gives (of the parameters, and "result").</summary>
        public List<KExpr> Posts = new List<KExpr>();
        public bool NoChange;
        /// <summary>The same in every state ($steady): its $pre and $post are those in every state.</summary>
        public bool Steady;
        /// <summary>One that reads state (its own Spec.Reads): its precondition in the state it's made in, and what it reads there.</summary>
        public KExpr PreS, Reads;
        /// <summary>A lambda of Spec.Reads that changes nothing: its postconditions, of the state it's made in (and of any that agrees with it on its frame).</summary>
        public List<KExpr> PostsS = new List<KExpr>();
        /// <summary>What it may change, for its arguments (its own Spec.Modifies).</summary>
        public KExpr Changes;
        /// <summary>A method group's parameters, as its contract names them, to the bound variables.</summary>
        public Dictionary<string, KExpr> Rename = new Dictionary<string, KExpr>();

        public void AddParam((string name, string type) param) => Params.Add(param);

        public void AddPost(KExpr post) => Posts.Add(post);

        public void AddPostS(KExpr postS) => PostsS.Add(postS);
    }

    /// <summary>A check Lowering decides on: a specification (mathematics, its own well-definedness not checked), reported as given.</summary>
    /// <summary>
    /// A callee's inferred fact, assumed where it's called: it stands only while the fact's candidates (the KChecks of
    /// its key) hold in the callee; where one doesn't, this is left out and its procedure verified again.
    /// </summary>
    internal sealed class KFactUse : KStmt
    {
        public KExpr Cond;
        public Fact Key;
        public SyntaxNode At;
    }

    /// <summary>
    /// An inferred fact of a method's results, which the method proves and its callers assume: whose it is (by the
    /// method's documentation id, the same in every project that sees it) and which of its facts.
    /// </summary>
    internal sealed class Fact : System.IEquatable<Fact>
    {
        public readonly string Owner, Name;

        public Fact(IMethodSymbol method, string name)
        {
            Owner = NameOf(method);
            Name = name;
        }

        /// <summary>(Its type and parameters too: methods of one name prove facts of their own. A lambda or a local function: where it is.)</summary>
        private static string NameOf(IMethodSymbol method)
        {
            var m = method.OriginalDefinition;
            return m.MethodKind is MethodKind.AnonymousFunction or MethodKind.LocalFunction && m.DeclaringSyntaxReferences.FirstOrDefault() is { } at
                ? $"{at.SyntaxTree.FilePath}:{at.Span.Start}" : m.GetDocumentationCommentId() ?? m.ToDisplayString();
        }

        /// <summary>Is it one this method would prove?</summary>
        public bool Of(IMethodSymbol method) => Owner == NameOf(method);

        public bool Equals(Fact other) => other != null && Owner == other.Owner && Name == other.Name;

        public override bool Equals(object other) => Equals(other as Fact);

        public override int GetHashCode() => unchecked(System.StringComparer.Ordinal.GetHashCode(Owner) * 31 + System.StringComparer.Ordinal.GetHashCode(Name));

        /// <summary>That the method writes no object there was when it was called.</summary>
        public static Fact Frame(IMethodSymbol method) => new Fact(method, "frame");

        public bool IsFrame => Name == "frame";

        public override string ToString() => Owner + "#" + Name;
    }

    internal sealed class KCheck : KStmt
    {
        public KExpr Cond;
        public string Id, Message;
        public SyntaxNode At;
        /// <summary>Not assumed after it: a report, not a fact.</summary>
        public bool NotAssumedAfter;
        /// <summary>Of an inferred fact (Id Checks.Candidate) other procedures use (KFactUse): which.</summary>
        public Fact Key;
        /// <summary>It holds unless this callee may read or write this map, or write it (decided once the program is): what is in it is lent to the callee by reference.</summary>
        public (IMethodSymbol callee, string map, bool writes)? UnlessTouches;

        public static KCheck Of(KExpr cond, string id, SyntaxNode at, string message, bool notAssumedAfter = false) => new KCheck
        {
            Cond = cond,
            Id = id,
            At = at,
            Message = message,
            NotAssumedAfter = notAssumedAfter,
        };
    }

    /// <summary>A value, and each of its parts, must be within its type's range: ghost code's, mathematical, where something is to hold a value of the type (a box).</summary>
    internal sealed class KInRange : KStmt
    {
        public KExpr Value;
        public ITypeSymbol Type;
        public SyntaxNode At;
    }

    /// <summary>
    /// this, handed over in its constructor (an argument, a receiver, a value stored): it must be built already, and is
    /// an object like any other from here on (Checks.Built).
    /// </summary>
    internal sealed class KBuilt : KStmt
    {
        public ITypeSymbol Type;
        public SyntaxNode At;
    }

    /// <summary>A call of code whose contract isn't known (IDisposable.Dispose, as using calls it): it may change anything.</summary>
    internal sealed class KHavocAll : KStmt
    {
        public SyntaxNode At;
        /// <summary>The code is this delegate's, of this signature, called with anything: it changes what is in its frame; null: code not known.</summary>
        public KExpr Delegate;
        public string Key;
        /// <summary>With a delegate: an object the call itself writes too (the list RemoveAll is of).</summary>
        public KExpr Also;
        /// <summary>The code is a sequence's, enumerated: one handed on writes nothing then (CSV1037), and one made here is held to our frame where it is made.</summary>
        public bool Enumerates;
        /// <summary>The program's fields and arrays only: not the collections' models (code an Equals runs, not the collection's).</summary>
        public bool ProgramState;
        /// <summary>The code that runs is this method's caller, which may be a constructor still making its object.</summary>
        public bool Callers;
    }

    /// <summary>Around a call of an async method or of code that isn't known: the objects of these (confined) locals, which no code can reach, are as they were.</summary>
    internal sealed class KKeep : KStmt
    {
        public int Id;
        public bool After;
        public List<string> Keep = new List<string>();
    }

    /// <summary>At a loop's head: every atomic field went by steps from where it was on entry (each change of it is one).</summary>
    internal sealed class KAtomicSteps : KStmt
    {
        /// <summary>The loop head whose entry took a snapshot of these maps (as{Head}map, as{Head}$Alloc), the steps since then; -1: since the method's entry.</summary>
        public int Head = -1;
        public List<string> Maps = new List<string>();
    }

    /// <summary>
    /// A path of its own: what follows, up to its end, runs on a branch that ends there. What a comprehension's
    /// lambdas must show is shown on one, of an arbitrary element (Lowering.Queries); nothing it does is kept.
    /// </summary>
    internal sealed class KSide : KStmt
    {
        public bool End;
    }

    /// <summary>
    /// What a foreach reads as it goes is read between this and its end (a query, where the loop starts): what its body
    /// must leave as it is, for that to be what is read later too (QueryLoops). No statement of its own.
    /// </summary>
    internal sealed class KLoopReads : KStmt
    {
        public int Head;
        public bool End;
    }

    /// <summary>An await: other code may run, changing anything but the objects of these (confined) locals.</summary>
    internal sealed class KAwait : KStmt
    {
        public List<string> Keep = new List<string>();
        /// <summary>Only where this holds (a task it started still running); null: always.</summary>
        public KExpr When;
        /// <summary>The method holds permissions (cells, views): what they cover is kept too.</summary>
        public bool Cells, Perm;

        public void AddKeep(string keep) => Keep.Add(keep);
    }

    /// <summary>A data value's field: checked not null in code, well-defined if so in a specification.</summary>
    internal sealed class KDataField : KExpr
    {
        public string Function;
        public KExpr Value;
        public SyntaxNode At, ValueAt;
        /// <summary>A struct's field: the value is never null.</summary>
        public bool Struct;
    }

    /// <summary>A cast to a data type: checked (an InvalidCastException in code, ill-defined in a specification).</summary>
    internal sealed class KCast : KExpr
    {
        public KExpr Value, Test;
        public SyntaxNode At;
        /// <summary>A throw expression's (its test false): where a function's body reaches it is outside the function's domain.</summary>
        public bool Domain;
    }

    internal sealed class KAssert : KStmt
    {
        public KExpr Cond;
        public Check Check;
        /// <summary>Holds unless this callee may write arrays (decided when the program is: what it calls is known then).</summary>
        public IMethodSymbol UnlessWritesArrays;
        /// <summary>What the callee must write for it to stand: "arrays" (the default), "fields" (fields but no arrays), "any".</summary>
        public string UnlessKind;
        /// <summary>Not assumed after it ({:subsumption 0}).</summary>
        public bool NotAssumedAfter;
    }

    internal sealed class KAssume : KStmt
    {
        public KExpr Cond;
        /// <summary>True in every state (what a field's type says of its value): not put under a guard or a quantifier.</summary>
        public bool Always;

        public Why Why;

        public static KAssume Of(KExpr cond, Why why, bool always = false, [CallerFilePath] string file = null, [CallerLineNumber] int line = 0)
        {
            AssumedAt.Note(file, line);
            return new KAssume
            {
                Cond = cond,
                Why = why,
                Always = always,
            };
        }
    }

    /// <summary>An expression evaluated though nothing uses its value: what its evaluation may throw is still checked.</summary>
    internal sealed class KEval : KStmt
    {
        public KExpr Value;
    }

    /// <summary>An immutable object of a class with invariants, where a condition holds: its invariants hold (Checks' ObjectInvariant).</summary>
    internal sealed class KAssumeInvariant : KStmt
    {
        public KExpr Obj, When;
        public ITypeSymbol Type;

        public static KAssumeInvariant Of(KExpr obj, KExpr when, ITypeSymbol type) => new KAssumeInvariant
        {
            Obj = obj,
            When = when,
            Type = type,
        };
    }

    internal sealed class KHavoc : KStmt
    {
        public string Var;

        public static KHavoc Of(string var) => new KHavoc { Var = var };
    }

    /// <summary>Spec.Assert or Spec.Assume, until Checks: well-defined, then asserted (or assumed).</summary>
    internal sealed class KSpecStmt : KStmt
    {
        public KExpr Spec;
        public bool Assume;
        /// <summary>A fact assumed as it is (what a library member gives, as mathematics): no well-definedness of its own.</summary>
        public bool Free;
        public SyntaxNode At, ArgumentAt;

        public static KSpecStmt Assumed(KExpr spec, SyntaxNode at, SyntaxNode argumentAt = null) => new KSpecStmt
        {
            Spec = spec,
            At = at,
            ArgumentAt = argumentAt,
            Assume = true,
        };

        public static KSpecStmt AssumedFree(KExpr spec, SyntaxNode at, SyntaxNode argumentAt = null, [CallerFilePath] string file = null, [CallerLineNumber] int line = 0)
        {
            AssumedAt.Note(file, line);
            return new KSpecStmt
            {
                Spec = spec,
                At = at,
                ArgumentAt = argumentAt,
                Assume = true,
                Free = true,
            };
        }
    }

    /// <summary>After Heap: map[Ref] := Value, or map[Ref][Index] := Value.</summary>
    internal sealed class KMapUpdate : KStmt
    {
        public string Map;
        public KExpr Ref, Index, Value;
    }

    // ------------------------------------------------------------------ blocks and procedures

    internal abstract class KJump { }

    /// <summary>To one of these blocks (a choice, where there are several).</summary>
    internal sealed class KGoto : KJump
    {
        public List<string> Targets;
        public KGoto(params string[] targets)
        {
            Targets = targets.ToList();
        }
    }

    /// <summary>A return, from here (where its postconditions are reported).</summary>
    internal sealed class KReturn : KJump
    {
        public SyntaxNode At;

        public static KReturn Of(SyntaxNode at) => new KReturn { At = at };
    }

    /// <summary>The path ends (a throw, or what can't be reached).</summary>
    internal sealed class KStop : KJump { }

    internal sealed class KBlock
    {
        public string Label;
        /// <summary>The control-flow graph's block it is (or a branch of): which jumps are back edges.</summary>
        public int Ordinal;
        public List<KStmt> Stmts = new List<KStmt>();
        public KJump Jump;

        public void AddStmt(KStmt stmt) => Stmts.Add(stmt);

        public void InsertStmt(int index, KStmt stmt) => Stmts.Insert(index, stmt);

        /// <summary>The label the control-flow graph's block of this ordinal begins at.</summary>
        public static string Start(int ordinal) => "b" + ordinal;

        /// <summary>Is it where its graph's block begins: not a branch of it, nor a block made within it?</summary>
        public bool Starts => Label == Start(Ordinal);

        public static KBlock Of(string label, int ordinal, KJump jump = null) => new KBlock
        {
            Label = label,
            Ordinal = ordinal,
            Jump = jump,
        };
    }

    internal sealed class KLocal
    {
        public string Name;
        public ITypeSymbol Type;
        /// <summary>A Boogie type of its own (a snapshot of a map), in place of Type's.</summary>
        public string Raw;
        /// <summary>A map's index types, where it is declared by them (Raw is [Indices]value).</summary>
        public string[] Indices;
        /// <summary>The program's variable it is (a local; a parameter the body assigns or captures); null: one the translation made.</summary>
        public ISymbol Symbol;
        /// <summary>
        /// Of a set of objects ([Ref]bool; or one of each context, [Ref][Ref]bool): the predicates one of which holds
        /// of each member (functions of a Ref), the set's where clause, which a loop's havoc of it keeps; null, or
        /// none yet: no clause (a set nothing is put in is no loop's to havoc). Read where the program is printed.
        /// </summary>
        public List<string> Among;

        public static KLocal Of(string name, string raw, ITypeSymbol type = null) => new KLocal
        {
            Name = name,
            Raw = raw,
            Type = type,
        };
    }

    /// <summary>
    /// After Heap, at a loop head: the arrays the loop doesn't write (through a variable it doesn't change) are as
    /// they were when it was entered; the program says which maps (none where the loop calls what writes arrays).
    /// </summary>
    internal sealed class KLoopFrame : KStmt
    {
        public int Head;
        public List<KExpr> Writers = new List<KExpr>();
        public HashSet<IMethodSymbol> Callees = new HashSet<IMethodSymbol>(SymbolEqualityComparer.Default);
        public List<string> Maps = new List<string>();
    }

    /// <summary>On the way into a loop: the maps its frame keeps, as they are now.</summary>
    internal sealed class KSnapshot : KStmt
    {
        public KLoopFrame Frame;
    }

    /// <summary>
    /// At a loop head: the objects of confined locals the loop doesn't reassign (nobody else can reach them) are as they
    /// were on its entry, but for what the loop writes through those locals.
    /// </summary>
    internal sealed class KConfinedFrame : KStmt
    {
        public int Head;
        /// <summary>Each local (its Boogie name), with the maps the loop writes through it (AnyModel for any of a collection's models).</summary>
        public Dictionary<string, HashSet<string>> Locals = new Dictionary<string, HashSet<string>>();
    }

    /// <summary>On the way into a loop: every state map, as it is now (for its KConfinedFrame).</summary>
    internal sealed class KConfinedSnapshot : KStmt
    {
        public int Head;
    }

    internal sealed class KSpec
    {
        public KExpr Expr;
        public SyntaxNode At;
        /// <summary>Of a precondition that a guard of the method's is (Guard): the guard, as a caller's error names it.</summary>
        public string Guard;

        /// <summary>A precondition, as a caller's error names it.</summary>
        public string Precondition(string of) => Guard ?? $"precondition '{At}' of {of}";

        public static KSpec Of(KExpr expr, SyntaxNode at) => new KSpec
        {
            Expr = expr,
            At = at,
        };
    }

    /// <summary>
    /// One method at level 1, as Lowering makes it; Checks makes level 2's of it (MProcedure, Math.cs), which keeps this
    /// one for what doesn't change: what method it is, how it is encoded, its effects and what it names. The fields are
    /// grouped by what they are, each group saying who sets it.
    /// </summary>
    internal sealed class KProcedure
    {
        public KProcedure Clone() => (KProcedure)MemberwiseClone();

        // ---- what method it is: set by Lowering's constructor

        public IMethodSymbol Method;
        public Contract Contract;
        public MethodResult Result;
        public string Name;
        public List<IParameterSymbol> Params;
        /// <summary>Ghost code ([GhostFunction], a lemma): its arithmetic is mathematics.</summary>
        public bool Ghost;
        /// <summary>An instance method or constructor: its receiver is the parameter this.</summary>
        public bool HasThis;
        public bool IsCtor;
        /// <summary>A constructor that hands this over (KBuilt): Checks.BuiltFlag says whether it has, at each point.</summary>
        public bool ThisEscapes;
        /// <summary>
        /// A constructor whose object nobody else can reach until it hands this over: a class derived from object, a
        /// constructor that chains to no other and makes no lambda, local function or delegate of a method of its own
        /// (which could keep this). Until then, no code it calls changes any of the object's fields.
        /// </summary>
        public bool OwnTillHanded;
        /// <summary>A list's constructor, from its stub: a procedure that returns the new list.</summary>
        public bool ListCtor;
        /// <summary>A struct's constructor: it gives the value it makes (this, a value it writes, its default to begin with).</summary>
        public bool StructThis;
        /// <summary>A struct's method that writes this: this by reference, in as this$in, out as this (as a ref parameter).</summary>
        public bool StructRefThis;
        /// <summary>A method of an [Owned] class that isn't [Pure] (or its constructor): it holds this object's view.</summary>
        public bool ThisIsView;
        /// <summary>A [Predicate]: its body (FunctionBody, its arithmetic as code's) is checked self-framing, once.</summary>
        public bool IsPredicate;
        /// <summary>An abstract member: a procedure with no body, which calls go to.</summary>
        public bool Abstract;
        /// <summary>A method whose body doesn't translate: its contract alone, for its callers (it may write what the effects analysis says).</summary>
        public bool Opaque;
        /// <summary>A twin's (BoogieTranslator): its preconditions free (a join's call, checked at its start).</summary>
        public bool FreeRequires;

        // ---- how it is encoded: UsesPerm and MemViews by Lowering.Modes before lowering; the rest by Checks.DecideCellModes

        /// <summary>It holds, gives or checks views: its permissions (perm, object to whether its view is in hand) are kept.</summary>
        public bool UsesPerm;
        /// <summary>It holds memory views (ATS's): cells in hand as views say (array mode).</summary>
        public bool MemViews;
        /// <summary>It keeps cell permissions (cells, cowner): it exchanges some, or names them.</summary>
        public bool UsesCells;
        /// <summary>Its contract names cells: it holds none but those it is given (else every cell, but those it gives away).</summary>
        public bool ArrayMode;
        /// <summary>It keeps single-field permissions (fperm, fowner): the program uses some.</summary>
        public bool UsesFields;

        // ---- its contract, as kernel expressions: by Lowering (Checks makes level 2's of them)

        public List<KSpec> Requires = new List<KSpec>(), Ensures = new List<KSpec>();
        /// <summary>
        /// Its data parameters (and this) are valid values of their types: what its body assumes at entry, and so, of a
        /// function, a part of where its axioms hold (Checks.Domain).
        /// </summary>
        public List<KExpr> ValidParameters = new List<KExpr>();
        /// <summary>Spec.Decreases of the method: its parameters' measure.</summary>
        public List<KExpr> Decreases;
        /// <summary>Spec.EnsuresOnThrow&lt;E&gt;(Cond): what holds where it leaves by throwing an E.</summary>
        public List<(ITypeSymbol type, KExpr cond, SyntaxNode at)> ThrowEnsures = new List<(ITypeSymbol, KExpr, SyntaxNode)>();
        /// <summary>Its Spec.Modifies: the objects (an ObjSet, a [Ref]bool) whose fields and cells it may write, as of entry.</summary>
        public KExpr Frame;
        /// <summary>A function's Spec.Reads: the objects whose fields and cells its value depends on (a frame axiom says so).</summary>
        public KExpr ReadsFrame;
        /// <summary>A [Pure] or [GhostFunction] method of one expression: a function too, of this body.</summary>
        public KExpr FunctionBody;
        /// <summary>
        /// A function whose body may throw: defined where it doesn't (its domain, "$domain" of its body). A specification
        /// that reads it must be there (CSV1012); its procedure, where it returns, was.
        /// </summary>
        public bool Partial;
        /// <summary>An override that states its own precondition: it, and each base's, which must imply it (CSV1018).</summary>
        public List<KExpr> OwnRequires = new List<KExpr>();
        public List<(IMethodSymbol method, List<KExpr> requires)> BaseRequires = new List<(IMethodSymbol, List<KExpr>)>();
        /// <summary>
        /// Its frame is the default of a member that gives no Spec.Modifies (Contract.Default), its own or an inherited
        /// one: of its objects' fields, cells and models. What an operation of EF's writes isn't in it
        /// (Lowering.WrittenByEf): none is held to a frame, so a member that may run one (any body not seen) may have
        /// changed any context's.
        /// </summary>
        public bool FrameIsDefault;
        /// <summary>It gives no frame and has no default: that it writes no object there was when it was called is proved of its body, if it holds (Fact.Frame).</summary>
        public bool InfersFrame;
        /// <summary>
        /// The generated columns an entity's invariant reads: the field, and of the object o$, that its value isn't
        /// set yet. EF gives one a value only then: set, it is as it was at every object outside the frame.
        /// </summary>
        public List<(string field, KExpr unset)> GeneratedColumns = new List<(string, KExpr)>();
        /// <summary>A base's Spec.Modifies, which its own must lie within (CSV1018).</summary>
        public List<(IMethodSymbol method, KExpr frame)> BaseFrames = new List<(IMethodSymbol, KExpr)>();
        /// <summary>The roots of the trees it borrows through Spec.Modifies(Own.Tree(x)), over its parameters as on entry.</summary>
        public readonly List<KExpr> LentRoots = new List<KExpr>();
        /// <summary>A query of an [Owned] class without Spec.Reads: it reads only its object's tree (CSV1017).</summary>
        public bool TreeReads;
        /// <summary>The parameters the body assigns (by value): each a local of the body, its value at entry the parameter's.</summary>
        public Dictionary<string, string> AssignedParams = new Dictionary<string, string>();

        // ---- its body: by Lowering (its locals, Checks and Heap add to: the Boogie procedure's)

        public List<KBlock> Blocks = new List<KBlock>();
        public List<KLocal> Locals = new List<KLocal>();
        /// <summary>A lambda's or a local function's: the variables it captures, each some value of its type at entry.</summary>
        public readonly List<(string input, ITypeSymbol type, bool notNull)> Captured = new List<(string, ITypeSymbol, bool)>();
        /// <summary>A generic method's whose contract names every object of a type parameter (ObjSet.Any&lt;T&gt;): which type it is, an input each (Lowering.TypeInputs).</summary>
        public readonly List<ITypeParameterSymbol> TypeInputs = new List<ITypeParameterSymbol>();
        /// <summary>Their symbols, in the same order (a call of a local function passes their values).</summary>
        public readonly List<ISymbol> CapturedSymbols = new List<ISymbol>();
        /// <summary>The shared variables it names (Closures), each with the variable that holds its cell: gone after Closures.Run.</summary>
        public readonly Dictionary<string, (ISymbol variable, string cell)> Cells = new Dictionary<string, (ISymbol, string)>();
        /// <summary>The confined locals (their Boogie names): only ever objects the method made, never handed on.</summary>
        public List<string> Confined = new List<string>();
        /// <summary>Those of them that are a foreach's own copy of what it goes through: written by nothing.</summary>
        public List<string> LoopCopies = new List<string>();
        /// <summary>Each loop head's invariants and measure (by the head's ordinal).</summary>
        public Dictionary<int, List<KSpec>> Invariants = new Dictionary<int, List<KSpec>>();
        /// <summary>A loop without invariants: facts it may keep at its head (the ones that hold on entry and at every back edge).</summary>
        public Dictionary<int, List<KSpec>> Candidates = new Dictionary<int, List<KSpec>>();
        public Dictionary<int, List<KSpec>> Measures = new Dictionary<int, List<KSpec>>();
        /// <summary>Each loop head's natural loop: the blocks (by ordinal) on a way from the head back to it.</summary>
        public Dictionary<int, HashSet<int>> LoopBodies = new Dictionary<int, HashSet<int>>();
        /// <summary>Each loop head's statement (where a loop that exchanges permissions reports).</summary>
        public Dictionary<int, SyntaxNode> LoopSyntax = new Dictionary<int, SyntaxNode>();

        // ---- its effects: by Lowering (Calls), and Heap (Modifies, AnyWrites); BoogieTranslator closes them over calls

        public HashSet<IMethodSymbol> Calls = new HashSet<IMethodSymbol>(SymbolEqualityComparer.Default);
        /// <summary>After Heap: the collections' members it calls only on collections it made (Heap.MadeHere): what they write, no caller had.</summary>
        public HashSet<IMethodSymbol> CallsOnItsOwn = new HashSet<IMethodSymbol>(SymbolEqualityComparer.Default);
        /// <summary>It calls code whose contract isn't known ($havoc).</summary>
        public bool HavocsAll;
        /// <summary>It calls a delegate, which may change anything.</summary>
        public bool CallsDelegates;
        /// <summary>It awaits ($await).</summary>
        public bool Awaits;
        /// <summary>The name of the await of its own (BoogieTranslator: of the maps it can tell apart).</summary>
        public string AwaitSuffix = "";
        /// <summary>It reads a collection through an interface: values of the state ($st), declared then.</summary>
        public bool UsesState;
        /// <summary>After Heap: the globals it writes (what it calls is the program's to add).</summary>
        public HashSet<string> Modifies = new HashSet<string>();
        /// <summary>
        /// Of those, the ones it may write at an object allocated before it was called: not only this one's fields in
        /// a constructor, nor a new object's (a field the rest is framed: unchanged at every object allocated before).
        /// </summary>
        public HashSet<string> AnyWrites = new HashSet<string>();

        // ---- what it names, which the printer declares: by Lowering

        /// <summary>The fields it reads or writes (their maps are declared).</summary>
        public HashSet<ISymbol> Fields = new HashSet<ISymbol>(SymbolEqualityComparer.Default);
        /// <summary>The data types it names (their definitions): each case's constructor, fields and tag.</summary>
        public HashSet<INamedTypeSymbol> DataTypes = new HashSet<INamedTypeSymbol>(SymbolEqualityComparer.Default);
        /// <summary>The data types with invariants whose values it takes to be valid.</summary>
        public HashSet<INamedTypeSymbol> Valid = new HashSet<INamedTypeSymbol>(SymbolEqualityComparer.Default);
        /// <summary>The exception types it names (catches, throws, clauses): the program declares them, and how they derive.</summary>
        public HashSet<ITypeSymbol> ExceptionTypes = new HashSet<ITypeSymbol>(SymbolEqualityComparer.Default);
        /// <summary>The classes and interfaces whose dynamic types it tests or makes (KernelTypes.IsModeledClass).</summary>
        public HashSet<ITypeSymbol> ClassTypes = new HashSet<ITypeSymbol>(SymbolEqualityComparer.Default);
        /// <summary>The library's members it calls (list members, by their stub contracts).</summary>
        public HashSet<IMethodSymbol> LibCalls = new HashSet<IMethodSymbol>(KernelTypes.ByProcedure);
        /// <summary>The collections' models it names.</summary>
        public Dictionary<string, KernelTypes.HeapMap> Models = new Dictionary<string, KernelTypes.HeapMap>();
        /// <summary>The kinds of the dictionaries' pairs it reads (key kind, value kind).</summary>
        public HashSet<(string key, string value)> Pairs = new HashSet<(string, string)>();
        /// <summary>The predicates it names.</summary>
        public HashSet<IMethodSymbol> Preds = new HashSet<IMethodSymbol>(SymbolEqualityComparer.Default);
        /// <summary>The library stubs it uses (functions of the program's).</summary>
        public HashSet<IMethodSymbol> Stubs = new HashSet<IMethodSymbol>(SymbolEqualityComparer.Default);
        /// <summary>The signatures of the delegates it makes, calls or speaks of ($pre, $post, $call of each).</summary>
        public HashSet<string> DelegateKeys = new HashSet<string>();
        /// <summary>Uninterpreted functions it names: their declarations.</summary>
        public HashSet<string> Functions = new HashSet<string>();
        /// <summary>The prelude's functions those declarations apply (the printer declares them).</summary>
        public HashSet<string> Applied = new HashSet<string>();
        /// <summary>The primary constructor parameters it reads (each a function of this), or, a primary constructor, sets.</summary>
        public HashSet<IParameterSymbol> PrimaryParameters = new HashSet<IParameterSymbol>(SymbolEqualityComparer.Default);

        // ---- for reporting: by Lowering (warnings, causes)

        /// <summary>The translation's warnings (CSV1900, not errors): reported if Boogie verifies the method.</summary>
        public List<VerificationDiagnostic> Warnings = new List<VerificationDiagnostic>();
        /// <summary>For the library report: each variable's causes (Lowering.Causes), and the variables its values were made from.</summary>
        public readonly Dictionary<string, HashSet<string>> Causes = new Dictionary<string, HashSet<string>>();
        public readonly Dictionary<string, HashSet<string>> Deps = new Dictionary<string, HashSet<string>>();

        public bool AddAnyWrite(string anyWrite) => AnyWrites.Add(anyWrite);

        public void AddBaseFrame((IMethodSymbol method, KExpr frame) baseFrame) => BaseFrames.Add(baseFrame);

        public void AddBaseRequire((IMethodSymbol method, List<KExpr> requires) baseRequire) => BaseRequires.Add(baseRequire);

        public void AddBlock(KBlock block) => Blocks.Add(block);

        public bool AddCall(IMethodSymbol call) => Calls.Add(call);

        /// <summary>
        /// The lambdas a LINQ member's definition applies here, each checked where the comprehension binds its element
        /// (its procedure called there, on an arbitrary one); and those applied somewhere without that, which are
        /// verified on their own, for every argument, as any lambda is.
        /// </summary>
        public HashSet<IMethodSymbol> AppliedLambdas = new HashSet<IMethodSymbol>(SymbolEqualityComparer.Default);
        public HashSet<IMethodSymbol> UncheckedLambdas = new HashSet<IMethodSymbol>(SymbolEqualityComparer.Default);

        public void AddCaptured((string input, ITypeSymbol type, bool notNull) captured) => Captured.Add(captured);

        public void AddCapturedSymbol(ISymbol capturedSymbol) => CapturedSymbols.Add(capturedSymbol);

        public bool AddClassType(ITypeSymbol classType) => ClassTypes.Add(classType);

        public bool AddDataType(INamedTypeSymbol dataType) => DataTypes.Add(dataType);

        public bool AddDelegateKey(string delegateKey) => DelegateKeys.Add(delegateKey);

        public void AddEnsures(KSpec ensures) => Ensures.Add(ensures);

        /// <summary>The graph's block that begins at this label, a jump's target (its ordinal); none where a branch of one does.</summary>
        public int? BlockAt(string label) => Blocks.FirstOrDefault(b => b.Label == label) is { Starts: true } b ? b.Ordinal : (int?)null;

        public bool AddExceptionType(ITypeSymbol exceptionType) => ExceptionTypes.Add(exceptionType);

        public bool AddField(ISymbol field) => Fields.Add(field);

        /// <summary>A declaration of the program's, and the prelude's functions it applies.</summary>
        public bool AddFunction(string function, params string[] applies)
        {
            Applied.UnionWith(applies);
            return Functions.Add(function);
        }

        public void AddLentRoot(KExpr lentRoot) => LentRoots.Add(lentRoot);

        public bool AddLibCall(IMethodSymbol libCall) => LibCalls.Add(libCall);

        public void AddLocal(KLocal local) => Locals.Add(local);

        public bool AddModifies(string modifies) => Modifies.Add(modifies);

        public bool AddPair((string key, string value) pair) => Pairs.Add(pair);

        public bool AddPred(IMethodSymbol pred) => Preds.Add(pred);

        public void AddRequires(KSpec requires) => Requires.Add(requires);

        public bool AddStub(IMethodSymbol stub) => Stubs.Add(stub);

        public void AddThrowEnsure((ITypeSymbol type, KExpr cond, SyntaxNode at) throwEnsure) => ThrowEnsures.Add(throwEnsure);

        public bool AddValid(INamedTypeSymbol valid) => Valid.Add(valid);

        public void AddWarning(VerificationDiagnostic warning) => Warnings.Add(warning);
    }
}
