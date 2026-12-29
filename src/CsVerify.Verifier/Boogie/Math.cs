using System.Runtime.CompilerServices;
using System.Collections.Generic;
using System.Globalization;
using System.Linq;
using System.Numerics;
using Microsoft.CodeAnalysis;

namespace CsVerify.Verifier.Boogie
{
    // Level 2: what Checks makes of the kernel (level 1, Kernel.cs). Expressions are mathematics (MLit, MVar, MOp,
    // MQuant, MFnApp; permission atoms over them inside Checks); statements are assignments, asserts and assumes,
    // calls and the state's changes, each obligation made. Heap rewrites the stores and allocations into map updates
    // and adds the loop frames (level 3, the same types); the printer reads level 3.

    /// <summary>
    /// One method at level 2 (and 3): what Checks makes of its contract and body. What method it is, how it is encoded,
    /// its effects and what it names are its kernel procedure's (<see cref="Source"/>).
    /// </summary>
    internal sealed class MProcedure
    {
        public KProcedure Source;
        public List<MSpec> Requires = new List<MSpec>(), Ensures = new List<MSpec>();
        /// <summary>A function's: its arguments of its parameters' types (Checks.Domain). Outside it its axioms say nothing.</summary>
        public List<MExpr> Domain = new List<MExpr>();
        public MExpr Frame, ReadsFrame, InferredReads, FunctionBody;
        /// <summary>The asserts at entry (the preconditions well-defined).</summary>
        public List<MStmt> Entry = new List<MStmt>();
        public List<MBlock> Blocks = new List<MBlock>();
        public int Obligations;

        public void ClearEntry() => Entry.Clear();
    }

    // ------------------------------------------------------------------ expressions

    internal abstract partial class MExpr { }

    /// <summary>A literal, as Boogie writes it ("5", "(-3)", "true", "null").</summary>
    internal sealed class MLit : MExpr
    {
        public string Text;

        /// <summary>Of an integer literal: its value.</summary>
        public BigInteger? Number;

        /// <summary>A number the program writes (KLit.Written).</summary>
        public bool Written;
        public MLit(string text)
        {
            Text = text;
        }

        /// <summary>An integer literal.</summary>
        public static MLit Of(BigInteger n) =>
            new MLit(n < 0 ? $"({n.ToString(CultureInfo.InvariantCulture)})" : n.ToString(CultureInfo.InvariantCulture)) { Number = n };

        public static MLit True => new MLit("true");
        public static MLit False => new MLit("false");
        public static MLit Null => new MLit("null");
        public static MLit Zero => Of(0);
        public static MLit One => Of(1);
        public static MLit MinusOne => Of(-1);

        /// <summary>The empty set of objects.</summary>
        public const string NoObjectsText = "(lambda r$: Ref :: false)";
        public static MLit NoObjects => new MLit(NoObjectsText);
        public bool IsNoObjects => Text == NoObjectsText;

        /// <summary>A whole permission to a cell (Spec.Acc's, a write's).</summary>
        public static MLit FullPermission => new MLit("1.0");

        /// <summary>No permission to a cell; a read needs more.</summary>
        public static MLit NoPermission => new MLit("0.0");
    }

    /// <summary>A variable: a parameter, a local, a quantifier's variable, "result".</summary>
    internal sealed class MVar : MExpr
    {
        public string Name;
        public MVar(string name)
        {
            Name = name;
        }
    }

    /// <summary>
    /// An operation of Boogie's (or the prelude's): a binary or unary operator ("+", "&&", "!", "==>"...), "ite", "div"
    /// and "rem" (C#'s), "len", "old", "wrap" (an expression, the low end and the size), "sel" (a map, a reference, an
    /// index).
    /// </summary>
    internal sealed class MOp : MExpr
    {
        public string Op;
        public MExpr[] Args;
        public MOp(string op, params MExpr[] args)
        {
            Op = op;
            Args = args;
        }

        /// <summary>A map read: map[at] (map[at][at2], with two).</summary>
        public static MOp Sel(string map, params MExpr[] at) => new MOp("sel", at.Prepend(new MVar(map)).ToArray());

        /// <summary>A map with one entry changed: map[at := value].</summary>
        public static MOp Store(string map, MExpr at, MExpr value) => new MOp("store", new MVar(map), at, value);

        public static MOp Eq(MExpr a, MExpr b) => new MOp("==", a, b);
        public static MOp Ne(MExpr a, MExpr b) => new MOp("!=", a, b);
        public static MOp Not(MExpr a) => new MOp("!", a);
        public static MOp AndAlso(MExpr a, MExpr b) => new MOp("&&", a, b);
        public static MOp OrElse(MExpr a, MExpr b) => new MOp("||", a, b);
        public static MOp Lt(MExpr a, MExpr b) => new MOp("<", a, b);
        public static MOp Le(MExpr a, MExpr b) => new MOp("<=", a, b);
        public static MOp Gt(MExpr a, MExpr b) => new MOp(">", a, b);
        public static MOp Ge(MExpr a, MExpr b) => new MOp(">=", a, b);
        public static MOp Plus(MExpr a, MExpr b) => new MOp("+", a, b);
        public static MOp Minus(MExpr a, MExpr b) => new MOp("-", a, b);
        public static MOp Implies(MExpr a, MExpr b) => new MOp("==>", a, b);
        public static MOp Ite(MExpr c, MExpr then, MExpr otherwise) => new MOp("ite", c, then, otherwise);

        /// <summary>A read of a map given as an expression: map[at] (map[at][at2], with two).</summary>
        public static MOp Sel(MExpr map, params MExpr[] at) => new MOp("sel", at.Prepend(map).ToArray());

        /// <summary>A map given as an expression, with one entry changed: map[at := value].</summary>
        public static MOp Store(MExpr map, MExpr at, MExpr value) => new MOp("store", map, at, value);

        public static MOp Times(MExpr a, MExpr b) => new MOp("*", a, b);
        public static MOp Length(MExpr a) => new MOp("len", a);
        public static MOp Old(MExpr a) => new MOp("old", a);

        /// <summary>A map as Boogie's lambda: (lambda var: type :: body), closed over var.</summary>
        public static MMapLambda MapLambda(string var, string type, MExpr body) => MMapLambda.Of(var, type, body);

        /// <summary>The conjunction of these, left to right; true, of none.</summary>
        public static MExpr AndAll(IEnumerable<MExpr> xs)
        {
            MExpr all = null;
            foreach (var x in xs)
            {
                all = all == null ? x : AndAlso(all, x);
            }
            return all ?? MLit.True;
        }

        /// <summary>The disjunction of these, left to right; false, of none.</summary>
        public static MExpr OrAny(IEnumerable<MExpr> xs)
        {
            MExpr any = null;
            foreach (var x in xs)
            {
                any = any == null ? x : OrElse(any, x);
            }
            return any ?? MLit.False;
        }

        public static MOp IsNull(MExpr a) => new MOp("==", a, MLit.Null);
        public static MOp NotNull(MExpr a) => new MOp("!=", a, MLit.Null);
    }

    /// <summary>forall or exists over an int variable: range ==> body, or range && body.</summary>
    internal sealed class MQuant : MExpr
    {
        public bool Forall;
        /// <summary>Its variable's Boogie type (int, unless said); the variable itself is index 0 in its parts (MBound).</summary>
        public string Type;
        public MExpr Range, Body;
        /// <summary>Its triggers, each one on its own (null: the solver's choice).</summary>
        public MExpr[] Trigger;
        /// <summary>One quantifier block with the universal quantifier that is its body (KQuant.Block).</summary>
        public bool Block;
        /// <summary>Its weight for the solver (KQuant.Weight).</summary>
        public int Weight;

        /// <summary>A quantifier of these parts, each already of its variable as index 0.</summary>
        public MQuant(bool forall, string type, MExpr range, MExpr body, MExpr[] trigger = null)
        {
            Forall = forall;
            Type = type;
            Range = range;
            Body = body;
            Trigger = trigger;
        }

        /// <summary>A quantifier's parts as they are of its variable's name: closed over it, the name an index.</summary>
        private static MExpr Close(MExpr part, string var) => part?.CloseOver(var);

        /// <summary>forall var: int, (range ==>) body.</summary>
        public static MQuant ForAll(string var, MExpr body, MExpr range = null) => ForAll(var, "int", body, range);

        /// <summary>forall var: type, (range ==>) body.</summary>
        public static MQuant ForAll(string var, string type, MExpr body, MExpr range = null) => Quant(true, var, type, body, range);

        /// <summary>exists var: int, (range &&) body.</summary>
        public static MQuant Exists(string var, MExpr body, MExpr range = null) => Exists(var, "int", body, range);

        /// <summary>exists var: type, (range &&) body.</summary>
        public static MQuant Exists(string var, string type, MExpr body, MExpr range = null) => Quant(false, var, type, body, range);

        private static MQuant Quant(bool forall, string var, string type, MExpr body, MExpr range) => new MQuant(forall, type, Close(range, var), Close(body, var));

        /// <summary>Of the same kind and type as this, of these parts (each already of the variable as index 0).</summary>
        public MQuant WithParts(MExpr range, MExpr body, MExpr[] trigger = null) => new MQuant(Forall, Type, range, body, trigger) { Block = Block, Weight = Weight };

        /// <summary>A kernel quantifier at level 2, of these parts (each already of its variable as index 0).</summary>
        public static MQuant Of(KQuant binder, MExpr range, MExpr body, MExpr[] trigger = null) => new MQuant(binder.Forall, binder.Type, range, body, trigger) { Block = binder.Block, Weight = binder.Weight };

        /// <summary>A kernel quantifier at level 2, of these parts of its variable as this name (it opened at it): closed over it.</summary>
        public static MQuant Of(KQuant binder, string var, MExpr range, MExpr body, MExpr[] trigger = null) =>
            Of(binder, Close(range, var), Close(body, var), trigger?.Select(t => Close(t, var)).ToArray());
    }

    /// <summary>A map as Boogie's lambda, over one variable of its type: index 0 in its body (MBound).</summary>
    internal sealed class MMapLambda : MExpr
    {
        public readonly string Type;
        public readonly MExpr Body;

        public MMapLambda(string type, MExpr body)
        {
            Type = type;
            Body = body;
        }

        /// <summary>(lambda var: type :: body), closed over var.</summary>
        public static MMapLambda Of(string var, string type, MExpr body) => new MMapLambda(type, body.CloseOver(var));

        public MMapLambda WithBody(MExpr body) => new MMapLambda(Type, body);
    }

    /// <summary>A bound variable: of the index-th binder (quantifier or lambda) out from here (0, the nearest).</summary>
    internal sealed class MBound : MExpr
    {
        public readonly int Index;

        public MBound(int index)
        {
            Index = index;
        }
    }

    /// <summary>
    /// A function's value: the function, its layer (null: the caller's), the field maps it reads, its arguments (the
    /// receiver first, for an instance one); the element maps are the printer's.
    /// </summary>
    internal sealed class MFnApp : MExpr
    {
        public IMethodSymbol Callee;
        public string Function;
        public string Layer;
        public List<string> Fields = new List<string>();
        public MExpr[] Args;
        /// <summary>A function over a predicate: the snapshot of the instance its value is of (in place of the memory).</summary>
        public MExpr Snap;

        /// <summary>The same application at these arguments and snapshot.</summary>
        public MFnApp WithArgs(MExpr[] args, MExpr snap) => new MFnApp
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

        /// <summary>Of the snapshot as it was: at no layer, and of no maps.</summary>
        public MFnApp AtSnapshot(MExpr[] args, MExpr snap) => new MFnApp
        {
            Callee = Callee,
            Function = Function,
            Args = args,
            Snap = snap,
            Plain = Plain,
            MapsAt = MapsAt,
        };

        /// <summary>Of the maps a call frame kept (their names prefixed by mapsAt), at these arguments.</summary>
        public MFnApp ReadingMapsAt(string mapsAt, MExpr[] args) => new MFnApp
        {
            Callee = Callee,
            Function = Function,
            Layer = Layer,
            Fields = Fields,
            Args = args,
            Plain = Plain,
            MapsAt = mapsAt,
        };

        /// <summary>The same function, of its arguments alone.</summary>
        public MFnApp AsPlain(MExpr[] args) => new MFnApp
        {
            Callee = Callee,
            Function = Function,
            Args = args,
            Plain = true,
        };

        /// <summary>A kernel application at level 2, at these arguments and snapshot.</summary>
        public static MFnApp Of(KFnApp f, MExpr[] args, MExpr snap) => new MFnApp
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
        /// <summary>Of its arguments alone (a library stub's): no layer, no memory.</summary>
        public bool Plain;
        /// <summary>Of a snapshot of the memory (a call frame's, s<i>n</i>): its maps' names, so prefixed (null: the memory now).</summary>
        public string MapsAt;
    }

    /// <summary>Spec.Acc(Obj): (write) permission to an [Owned] object. A fact where permissions are given or got; else "in hand".</summary>
    internal sealed class MAcc : MExpr
    {
        public MExpr Obj;
        public ITypeSymbol Type;
        public SyntaxNode At;
    }

    /// <summary>Spec.Acc(Arr, Lo, Hi) (Spec.Acc(Arr): all its cells), or Spec.AccRead, a share to read: permission to the cells a[Lo..Hi).</summary>
    internal sealed class MCells : MExpr
    {
        public MExpr Arr, Lo, Hi;
        public bool Read;
        public SyntaxNode At;
    }

    /// <summary>Spec.Acc(Obj, nameof(C.F)): permission to one field of an [Owned] object (Viper's acc(o.f)).</summary>
    internal sealed class MFieldAcc : MExpr
    {
        public MExpr Obj;
        public ISymbol Field;
        public ITypeSymbol Type;
        public SyntaxNode At;

        /// <summary>A kernel field permission at level 2, of this object.</summary>
        public static MFieldAcc Of(KFieldAcc fa, MExpr obj) => new MFieldAcc
        {
            Obj = obj,
            Field = fa.Field,
            Type = fa.Type,
            At = fa.At,
        };
    }

    /// <summary>An instance of a [Predicate]: P(Args), its permissions folded into it.</summary>
    internal sealed class MInst : MExpr
    {
        public IMethodSymbol Pred;
        public MExpr[] Args;
        public SyntaxNode At;
    }

    /// <summary>Around a call that exchanges permissions, the caller keeps what it still holds (the program says which maps).</summary>
    internal sealed class MCallFrame : MStmt, IHeapStmt
    {
        public int Id;
        public bool After;
        public MExpr Receiver;
        public IMethodSymbol Callee;
        public List<string> Maps = new List<string>();
        /// <summary>A call that takes cells: those it was given (and the instances, whose folded cells go with them); it changes no others.</summary>
        public bool Cells;
        public List<(MExpr guard, MExpr atom)> Given = new List<(MExpr, MExpr)>();
        public List<string> ElementMaps = new List<string>();
        /// <summary>Each [Owned] map's field id (its single-field permission's).</summary>
        public Dictionary<string, int> FieldIds = new Dictionary<string, int>();
        public bool Fields;
        /// <summary>The globals the callee's postconditions read as they were (old): snapshotted before the call.</summary>
        public HashSet<string> OldGlobals = new HashSet<string>();
        /// <summary>They read a function of the state as it was: every map of the state is one of those.</summary>
        public bool OldState;

        /// <summary>This frame after its call returns (of callee, the method that ran): what it kept, given back.</summary>
        public MCallFrame AfterCall(IMethodSymbol callee) => new MCallFrame
        {
            Id = Id,
            After = true,
            Receiver = Receiver,
            Callee = callee,
            Maps = Maps,
            Cells = Cells,
            Given = Given,
            ElementMaps = ElementMaps,
            Fields = Fields,
            FieldIds = FieldIds,
        };

        public void AddElementMaps(IEnumerable<string> collection) => ElementMaps.AddRange(collection);

        public void AddMaps(IEnumerable<string> collection) => Maps.AddRange(collection);

        public bool AddOldGlobal(string oldGlobal) => OldGlobals.Add(oldGlobal);
    }

    /// <summary>new E(...) of an exception type: a new exception of exactly that type (dtype).</summary>
    internal sealed class MNewExc : MStmt, IHeapStmt
    {
        public string Var;
        public ITypeSymbol Type;
    }

    /// <summary>
    /// The way a call (Call), or checked arithmetic (Overflow, out of range), throws instead: ex$ the
    /// exception, to the handlers at Target. The printer splits the block there.
    /// </summary>
    internal sealed class MFork : MStmt, IHeapStmt
    {
        public MCall Call;
        public MExpr Overflow;
        public string Target;
        /// <summary>The exception it throws, where it isn't a call's (null: any).</summary>
        public string Exception = "T#System.OverflowException";
    }

    /// <summary>A statement of level 2 (Checks'): those Heap rewrites (stores, allocations) are level 2's alone.</summary>
    internal abstract partial class MStmt { }

    /// <summary>
    /// A statement of level 3 (Heap's, what the printer reads): level 2's but the stores and allocations, and the loop
    /// frames Heap adds (HLoopFrame, HSnapshot, HConfinedFrame, HConfinedSnapshot), level 3's alone.
    /// </summary>
    internal interface IHeapStmt { }

    internal sealed class MAssign : MStmt, IHeapStmt
    {
        public string Var;
        public MExpr Value;

        public static MAssign Of(string var, MExpr value) => new MAssign
        {
            Var = var,
            Value = value,
        };
    }

    /// <summary>A write of a field, checked (a map's update, after Heap).</summary>
    internal sealed class MFieldStore : MStmt
    {
        public ISymbol Field;
        public MExpr Instance, Value;
        public bool OnThis, Initial;
        public SyntaxNode At, InstanceAt;

        /// <summary>A store in a container's own field (the ownership tree's: taking a child out, giving one in), at this syntax.</summary>
        public static MFieldStore InContainer(ISymbol field, MExpr container, MExpr value, SyntaxNode at) => new MFieldStore
        {
            Field = field,
            Instance = container,
            OnThis = true,
            Value = value,
            At = at,
            InstanceAt = at,
        };

        /// <summary>A kernel field store at level 2: of this object, this value.</summary>
        public static MFieldStore Of(KFieldStore fs, MExpr instance, MExpr value) => new MFieldStore
        {
            Field = fs.Field,
            Instance = instance,
            Value = value,
            OnThis = fs.OnThis,
            Initial = fs.Initial,
            At = fs.At,
            InstanceAt = fs.InstanceAt,
        };
    }

    /// <summary>The tree roots change: Take's split (what was below the taken object is in its tree or the container's), Give's join.</summary>
    internal sealed class MRoots : MStmt, IHeapStmt
    {
        public bool Join;
        public MExpr Container, Child;
        public List<string> Siblings = new List<string>();
    }

    /// <summary>new C(args): an object allocated into Var, its fields their defaults, then its constructor (null: an implicit one).</summary>
    internal sealed class MNewObj : MStmt
    {
        public string Var;
        public ITypeSymbol Type;
        public IMethodSymbol Ctor;
        public MExpr[] Args;
        public SyntaxNode[] ArgsAt;
        public SyntaxNode At;
        public Check Check;
        public HashSet<ISymbol> Given;
        public string ThrowsTo;
        public bool Unguarded;

        /// <summary>A kernel allocation at level 2: its constructor's arguments these, its precondition's check this.</summary>
        public static MNewObj Of(KNewObj n, MExpr[] args, Check check) => new MNewObj
        {
            Given = n.Given,
            Var = n.Var,
            Type = n.Type,
            Ctor = n.Ctor,
            Args = args,
            ArgsAt = n.ArgsAt,
            At = n.At,
            Check = check,
            ThrowsTo = n.ThrowsTo,
            Unguarded = n.Unguarded,
        };
    }

    /// <summary>Map[Ref] := Value, Value a specification (a new array's row, a new list's Items or Size: LINQ's copies).</summary>
    internal sealed class MRow : MStmt
    {
        public string Map;
        public MExpr Ref, Value;
        /// <summary>Where the program writes the row (checked against Spec.Modifies, CSV1017); null for the kernel's own.</summary>
        public SyntaxNode At;

        public static MRow Of(string map, MExpr @ref, MExpr value, SyntaxNode at = null) => new MRow
        {
            Map = map,
            Ref = @ref,
            Value = value,
            At = at,
        };
    }

    /// <summary>Memory cells [Lo, Hi) of Map's row at null set to Value (AllocArray's fill).</summary>
    internal sealed class MFill : MStmt
    {
        public string Map;
        public MExpr Lo, Hi, Value;
    }

    /// <summary>A write of an array's element, checked (a map's update, after Heap).</summary>
    internal sealed class MStore : MStmt
    {
        public MExpr Array, Index, Value;
        public ITypeSymbol ArrayType;
        public SyntaxNode At, ArrayAt;
        /// <summary>A memory cell (KStore.Memory): of its element type's own map, which no collection's storage is.</summary>
        public bool Memory;

        /// <summary>The map the cell is in: an array's storage, or memory's.</summary>
        public string Map => Memory ? KernelTypes.ElementMap(KernelTypes.Sp(((IArrayTypeSymbol)ArrayType).ElementType)) : KernelTypes.Elements(ArrayType);

        /// <summary>A kernel store at level 2: of this cell, this value.</summary>
        public static MStore Of(KStore st, MExpr array, MExpr index, MExpr value) => new MStore
        {
            Memory = st.Memory,
            Array = array,
            Index = index,
            Value = value,
            ArrayType = st.ArrayType,
            At = st.At,
            ArrayAt = st.ArrayAt,
        };
    }

    /// <summary>new T[n] (with an initializer's elements): into Var.</summary>
    internal sealed class MNew : MStmt
    {
        public string Var;
        public ITypeSymbol ArrayType;
        public MExpr Size;
        public MExpr[] Elements;
        public MExpr Cells;
    }

    internal sealed class MNewCollection : MStmt
    {
        public string Var;
        public (string map, MExpr value)[] Rows;
    }

    internal sealed class MCall : MStmt, IHeapStmt
    {
        public IMethodSymbol Callee;
        /// <summary>The variables its ref and out arguments are (by parameter ordinal): they get what it gives back.</summary>
        public List<(int param, string var)> RefOuts = new List<(int, string)>();
        /// <summary>An instance method's receiver (null for a static one).</summary>
        public MExpr Receiver;
        public bool ReceiverIsThis;
        public SyntaxNode ReceiverAt;
        public MExpr[] Args;
        /// <summary>The variable its result goes to; null for none.</summary>
        public string Result;
        /// <summary>A struct's method that writes this: the variable the receiver's new value goes to.</summary>
        public string ThisOut;
        public SyntaxNode At;
        /// <summary>Where each argument is (for a non-null one's check).</summary>
        public SyntaxNode[] ArgsAt;
        public Check Check;
        /// <summary>Where an exception it throws goes, where exceptions are seen (a try's handlers, or the method's exit).</summary>
        public string ThrowsTo;
        /// <summary>A call of the procedure's twin without its guards' preconditions (KCall.Unguarded).</summary>
        public bool Unguarded;
        /// <summary>2: a task's or thread's join, of the procedure's twin whose preconditions its start checked.</summary>
        public int Phase;

        /// <summary>A kernel call at level 2: of this method, receiver and arguments, its precondition's check this.</summary>
        public static MCall Of(KCall c, IMethodSymbol callee, MExpr receiver, MExpr[] args, Check check) => new MCall
        {
            Callee = callee,
            Receiver = receiver,
            ReceiverIsThis = c.ReceiverIsThis,
            ReceiverAt = c.ReceiverAt,
            Args = args,
            Result = c.Result,
            ThisOut = c.ThisOut,
            At = c.At,
            ArgsAt = c.ArgsAt,
            RefOuts = c.RefOuts,
            Check = check,
            Unguarded = c.Unguarded,
        };

        /// <summary>
        /// A started call's join (c, its second phase; started, its first) at level 2: of this method, receiver and
        /// arguments, as the start had them.
        /// </summary>
        public static MCall Joined(KCall c, KCall started, IMethodSymbol callee, MExpr receiver, MExpr[] args, Check check) => new MCall
        {
            Callee = callee,
            Receiver = receiver,
            ReceiverIsThis = started.ReceiverIsThis,
            ReceiverAt = started.ReceiverAt,
            Args = args,
            Result = c.Result,
            At = c.At,
            ArgsAt = started.ArgsAt,
            RefOuts = c.RefOuts,
            Check = check,
            Phase = 2,
        };

        /// <summary>A call as an exception sees it: of this method, receiver and arguments, its ref and out arguments those.</summary>
        public static MCall Thrown(IMethodSymbol callee, MExpr receiver, MExpr[] args, List<(int param, string var)> refOuts, string thisOut = null) => new MCall
        {
            Callee = callee,
            Receiver = receiver,
            Args = args,
            RefOuts = refOuts,
            ThisOut = thisOut,
        };

        /// <summary>A new object's constructor, called on it (t, the object).</summary>
        public static MCall OfConstructor(MNewObj n, MExpr t) => new MCall
        {
            Callee = n.Ctor,
            Receiver = t,
            ReceiverIsThis = false,
            Args = n.Args,
            At = n.At,
            Check = n.Check,
            Unguarded = n.Unguarded,
        };
    }

    /// <summary>A call of a delegate (a Func or an Action): checked not null, and that it accepts the arguments.</summary>
    internal sealed class MInvoke : MStmt, IHeapStmt
    {
        public string Result;
        public MExpr Delegate;
        public MExpr[] Args;
        /// <summary>Its signature, as Boogie's types ("int.int"): which $pre, $post and $call.</summary>
        public string Key;
        public SyntaxNode At, DelegateAt;

        /// <summary>A kernel invocation at level 2: of this delegate, at these arguments.</summary>
        public static MInvoke Of(KInvoke iv, MExpr @delegate, MExpr[] args) => new MInvoke
        {
            Result = iv.Result,
            Delegate = @delegate,
            Args = args,
            Key = iv.Key,
            At = iv.At,
            DelegateAt = iv.DelegateAt,
        };
    }

    /// <summary>
    /// A lambda made a delegate: a reference, and what it accepts ($pre: its Spec.Requires, or anything) and gives
    /// ($post: its postconditions and an expression's value), for every argument; whether it changes nothing.
    /// </summary>
    internal sealed class MLambda : MStmt, IHeapStmt
    {
        public string Var, Key;
        public List<(string name, string type)> Params = new List<(string, string)>();
        public string ResultType;
        /// <summary>Its precondition (of the parameters q$x); null: it accepts anything.</summary>
        public MExpr Pre;
        /// <summary>What it gives (of the parameters, and "result").</summary>
        public List<MExpr> Posts = new List<MExpr>();
        public bool NoChange;
        /// <summary>The same in every state ($steady): its $pre and $post are those in every state.</summary>
        public bool Steady;
        /// <summary>One that reads state (its own Spec.Reads): its precondition in the state it's made in, and what it reads there.</summary>
        public MExpr PreS, Reads;
        /// <summary>A lambda of Spec.Reads that changes nothing: its postconditions, of the state it's made in (and of any that agrees with it on its frame).</summary>
        public List<MExpr> PostsS = new List<MExpr>();
        /// <summary>What it may change, for its arguments (its own Spec.Modifies).</summary>
        public MExpr Changes;

        /// <summary>A kernel lambda at level 2, its contract's parts these.</summary>
        public static MLambda Of(KLambda lam, MExpr pre, List<MExpr> posts, MExpr preS, MExpr reads, MExpr changes, List<MExpr> postsS) => new MLambda
        {
            Var = lam.Var,
            Key = lam.Key,
            Params = lam.Params,
            ResultType = lam.ResultType,
            NoChange = lam.NoChange,
            Steady = lam.Steady,
            Pre = pre,
            Posts = posts,
            PreS = preS,
            Reads = reads,
            Changes = changes,
            PostsS = postsS,
        };
    }

    /// <summary>A call of code whose contract isn't known (IDisposable.Dispose, as using calls it): it may change anything.</summary>
    internal sealed class MHavocAll : MStmt, IHeapStmt
    {
        /// <summary>Unless this holds (a delegate's $nochange): then nothing changes.</summary>
        public MExpr Unless;
        /// <summary>The program's fields and arrays only: not the collections' models (code an Equals runs, not the collection's).</summary>
        public bool ProgramState;
        /// <summary>The code that runs is this method's caller, which may be a constructor still making its object.</summary>
        public bool Callers;
        /// <summary>The code is a sequence's, enumerated (KHavocAll.Enumerates).</summary>
        public bool Enumerates;
    }

    /// <summary>Around a call of an async method or of code that isn't known: the objects of these (confined) locals, which no code can reach, are as they were.</summary>
    internal sealed class MKeep : MStmt, IHeapStmt
    {
        public int Id;
        public bool After;
        public List<string> Keep = new List<string>();

        public static MKeep Of(KKeep k) => new MKeep
        {
            Id = k.Id,
            After = k.After,
            Keep = k.Keep,
        };
    }

    /// <summary>At a loop's head: every atomic field went by steps from where it was on entry (each change of it is one).</summary>
    internal sealed class MAtomicSteps : MStmt, IHeapStmt
    {
        /// <summary>The loop head whose entry took a snapshot of these maps (as{Head}map, as{Head}$Alloc), the steps since then; -1: since the method's entry.</summary>
        public int Head = -1;
        public List<string> Maps = new List<string>();

        public void AddMap(string map) => Maps.Add(map);
    }

    /// <summary>A path of its own (KSide): what follows up to its end runs on a branch that ends there.</summary>
    internal sealed class MSide : MStmt, IHeapStmt
    {
        public bool End;
    }

    /// <summary>What a foreach reads as it goes is read between this and its end (KLoopReads).</summary>
    internal sealed class MLoopReads : MStmt, IHeapStmt
    {
        public int Head;
        public bool End;
    }

    /// <summary>An await: other code may run, changing anything but the objects of these (confined) locals.</summary>
    internal sealed class MAwait : MStmt, IHeapStmt
    {
        public List<string> Keep = new List<string>();
        /// <summary>Only where this holds (a task it started still running); null: always.</summary>
        public MExpr When;
        /// <summary>The method holds permissions (cells, views): what they cover is kept too.</summary>
        public bool Cells, Perm;
    }

    internal sealed class MAssert : MStmt, IHeapStmt
    {
        public MExpr Cond;
        public Check Check;
        /// <summary>Holds unless this callee may write arrays (decided when the program is: what it calls is known then).</summary>
        public IMethodSymbol UnlessWritesArrays;
        /// <summary>What the callee must write for it to stand: "arrays" (the default), "fields" (fields but no arrays), "any".</summary>
        public string UnlessKind;
        /// <summary>Holds unless that callee may read or write this map (what is in it is lent to it by reference), or, UnlessWrites, may write it.</summary>
        public string UnlessMap;
        public bool UnlessWrites;
        /// <summary>Not assumed after it ({:subsumption 0}).</summary>
        public bool NotAssumedAfter;

        public static MAssert Of(MExpr cond, Check check, bool notAssumedAfter = false, IMethodSymbol unlessWritesArrays = null, string unlessKind = null) => new MAssert
        {
            Cond = cond,
            Check = check,
            NotAssumedAfter = notAssumedAfter,
            UnlessWritesArrays = unlessWritesArrays,
            UnlessKind = unlessKind,
        };
    }

    internal sealed class MAssume : MStmt, IHeapStmt
    {
        public MExpr Cond;
        /// <summary>True in every state (what a field's type says of its value): not put under a guard or a quantifier.</summary>
        public bool Always;
        /// <summary>Of a callee's inferred fact (Checks.FactUse): left out where the fact doesn't hold.</summary>
        public Check Check;

        public Why Why;

        public static MAssume Of(MExpr cond, Why why, bool always = false, [CallerFilePath] string file = null, [CallerLineNumber] int line = 0)
        {
            AssumedAt.Note(file, line);
            return new MAssume
            {
                Cond = cond,
                Why = why,
                Always = always,
            };
        }
    }

    internal sealed class MHavoc : MStmt, IHeapStmt
    {
        public string Var;

        public static MHavoc Of(string var) => new MHavoc { Var = var };
    }

    /// <summary>Level 3 (Heap's): map[Ref] := Value, or map[Ref][Index] := Value.</summary>
    internal sealed class MMapUpdate : MStmt, IHeapStmt
    {
        public string Map;
        public MExpr Ref, Index, Value;

        public static MMapUpdate Of(string map, MExpr @ref, MExpr value, MExpr index = null) => new MMapUpdate
        {
            Map = map,
            Ref = @ref,
            Value = value,
            Index = index,
        };
    }

    /// <summary>
    /// Around an object's allocation and its fields' defaults: the state before it, taken; then every object that was
    /// there as it was (BoogiePrinter's $kept), since only the new one changes.
    /// </summary>
    internal sealed class HAllocation : MStmt, IHeapStmt
    {
        public readonly bool Done;
        /// <summary>Of a field an initializer sets after: the new object, which nothing refers to yet.</summary>
        public readonly MExpr Of;

        public HAllocation(bool done, MExpr of = null)
        {
            Done = done;
            Of = of;
        }
    }

    internal sealed class MBlock
    {
        public string Label;
        /// <summary>The control-flow graph's block it is (or a branch of): which jumps are back edges.</summary>
        public int Ordinal;
        public List<MStmt> Stmts = new List<MStmt>();
        public KJump Jump;

        public void AddStmt(MStmt stmt) => Stmts.Add(stmt);

        /// <summary>Is it where its graph's block begins: not a branch of it, nor a block made within it?</summary>
        public bool Starts => Label == KBlock.Start(Ordinal);

        public static MBlock Of(string label, int ordinal, KJump jump = null) => new MBlock
        {
            Label = label,
            Ordinal = ordinal,
            Jump = jump,
        };
    }

    // ------------------------------------------------------------------ level 3 (Heap's): what the printer reads

    /// <summary>
    /// One method at level 3: its level 2's (MProcedure) with its blocks and entry Heap's, the stores and allocations
    /// made map updates, the loop frames added.
    /// </summary>
    internal sealed class HProcedure
    {
        public KProcedure Source;
        public List<MSpec> Requires, Ensures;
        public List<MExpr> Domain;
        public MExpr Frame, ReadsFrame, InferredReads, FunctionBody;
        public List<IHeapStmt> Entry = new List<IHeapStmt>();
        public List<HBlock> Blocks = new List<HBlock>();
        /// <summary>What each loop writes, by its head.</summary>
        public Dictionary<int, HLoopFrame> LoopFrames = new Dictionary<int, HLoopFrame>();
        public int Obligations;

        /// <summary>A level 2 procedure at level 3: its entry's statements and its blocks these.</summary>
        public static HProcedure Of(MProcedure p, List<IHeapStmt> entry, List<HBlock> blocks) => new HProcedure
        {
            Source = p.Source,
            Requires = p.Requires,
            Domain = p.Domain,
            Ensures = p.Ensures,
            Frame = p.Frame,
            ReadsFrame = p.ReadsFrame,
            InferredReads = p.InferredReads,
            FunctionBody = p.FunctionBody,
            Obligations = p.Obligations,
            Entry = entry,
            Blocks = blocks,
        };
        /// <summary>A copy (a twin's), of a copy of its kernel procedure.</summary>
        public HProcedure Clone()
        {
            var c = (HProcedure)MemberwiseClone();
            c.Source = Source.Clone();
            return c;
        }
    }

    internal sealed class HBlock
    {
        public string Label;
        /// <summary>The control-flow graph's block it is (or a branch of): which jumps are back edges.</summary>
        public int Ordinal;
        public List<IHeapStmt> Stmts = new List<IHeapStmt>();
        public KJump Jump;

        /// <summary>Is it where its graph's block begins: not a branch of it, nor a block made within it?</summary>
        public bool Starts => Label == KBlock.Start(Ordinal);

        /// <summary>A level 2 block at level 3: its statements these.</summary>
        public static HBlock Of(MBlock b, List<IHeapStmt> stmts) => new HBlock
        {
            Label = b.Label,
            Ordinal = b.Ordinal,
            Jump = b.Jump,
            Stmts = stmts,
        };

        public void AddStmt(IHeapStmt stmt) => Stmts.Add(stmt);

        public void InsertStmt(int index, IHeapStmt stmt) => Stmts.Insert(index, stmt);
    }

    /// <summary>
    /// At a loop head: a loop keeps what it doesn't write. Of each map of the state, the objects allocated when the
    /// loop was entered that none of its statements may write are as they were then. What a statement may write is its
    /// own frame: a store's object, a callee's (its Spec.Modifies, or what its header says it keeps), a delegate's
    /// ($frame). Heap reads the loop's statements; the program, which knows the callees, says what is kept.
    /// </summary>
    internal sealed class HLoopFrame : IHeapStmt
    {
        public int Head;
        /// <summary>A map written at an object (null: at any).</summary>
        public List<(string map, MExpr at)> Stores = new List<(string, MExpr)>();
        /// <summary>The calls in it; one of a constructor on the object it makes has no receiver here.</summary>
        public List<(IMethodSymbol callee, MExpr receiver, MExpr[] args, bool known)> Calls = new List<(IMethodSymbol, MExpr, MExpr[], bool)>();
        /// <summary>The delegates it calls, by signature.</summary>
        public List<(MExpr called, string key)> Invokes = new List<(MExpr, string)>();
        /// <summary>It runs code that may write anything (an await, a call of unknown code).</summary>
        public bool Anything;
        /// <summary>That code is other than a sequence's, enumerated (which writes nothing that was there, CSV1037).</summary>
        public bool RunsOthers;
        /// <summary>It may make objects: by its own statements, or by what it calls (the program says).</summary>
        public bool Allocates;
        /// <summary>The variables it assigns: a frame over one of them isn't the same at every iteration.</summary>
        public HashSet<string> Assigned = new HashSet<string>();
        /// <summary>What is kept: of a map, every object but these, these sets' and what these delegates' frames hold.</summary>
        public List<Kept> Keeps = new List<Kept>();

        internal sealed class Kept
        {
            public string Map;
            public List<MExpr> Objects = new List<MExpr>(), Sets = new List<MExpr>();
            public List<(MExpr called, string key)> Delegates = new List<(MExpr, string)>();
            /// <summary>
            /// The loop writes the map only at Objects, each said of variables it doesn't assign: by stores, and by calls
            /// of what makes no object and writes only its frame's. No delegate may write it, and no object made in the
            /// loop has it written. Then the map at the head is the entry's with those rows as they are now, at every
            /// object, said without a quantifier.
            /// </summary>
            public bool Exact = true;
        }
    }

    /// <summary>On the way into a loop: the maps its frame keeps, as they are now.</summary>
    internal sealed class HSnapshot : IHeapStmt
    {
        public HLoopFrame Frame;
    }

    /// <summary>
    /// At a loop head: the objects of confined locals the loop doesn't reassign (nobody else can reach them) are as they
    /// were on its entry, but for what the loop writes through those locals.
    /// </summary>
    internal sealed class HConfinedFrame : IHeapStmt
    {
        public int Head;
        /// <summary>Each local (its Boogie name), with the maps the loop writes through it (AnyModel for any of a collection's models).</summary>
        public Dictionary<string, HashSet<string>> Locals = new Dictionary<string, HashSet<string>>();

        public bool RemoveLocal(string key) => Locals.Remove(key);
    }

    /// <summary>
    /// At a loop head: a field only its object's construction writes is as it was when the loop was entered, for the
    /// objects there then (the loop writes none of these fields itself, and its caller doesn't run within it).
    /// </summary>
    internal sealed class HFixedFrame : IHeapStmt
    {
        public int Head;
        public List<string> Maps = new List<string>();
    }

    /// <summary>
    /// At a loop head in a constructor whose object nobody else can reach till it is handed over (OwnTillHanded): while
    /// it hasn't been, its fields the loop doesn't store are as they were when the loop was entered.
    /// </summary>
    internal sealed class HOwnFrame : IHeapStmt
    {
        public int Head;
        /// <summary>The constructor hands this over somewhere (its flag says whether it has yet).</summary>
        public bool Escapes;
        public List<string> Maps = new List<string>();
    }

    /// <summary>On the way into such a loop: its object's fields, as they are now.</summary>
    internal sealed class HOwnSnapshot : IHeapStmt
    {
        public HOwnFrame Frame;
    }

    /// <summary>On the way into a loop: the maps its HFixedFrame keeps, as they are now.</summary>
    internal sealed class HFixedSnapshot : IHeapStmt
    {
        public HFixedFrame Frame;
    }

    /// <summary>On the way into a loop: every state map, as it is now (for its HConfinedFrame).</summary>
    internal sealed class HConfinedSnapshot : IHeapStmt
    {
        public int Head;
    }

    internal sealed class MSpec
    {
        public MExpr Expr;
        public SyntaxNode At;
        /// <summary>For a requires: that it is a guard's (KSpec.Guard).</summary>
        public bool Guard;
        /// <summary>For a requires: what a failure of it at a call is about.</summary>
        public Check Check;
        /// <summary>
        /// A function's domain (where its body doesn't throw), promised where its procedure returns: no fact of the
        /// function's value at every input, but what its other postconditions hold within.
        /// </summary>
        public bool Domain;
    }
}
