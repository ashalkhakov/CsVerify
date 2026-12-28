using System.Collections.Generic;
using System.Linq;
using CsVerify.Analyzers;
using Microsoft.CodeAnalysis;
using static CsVerify.Verifier.Boogie.KernelTypes;
using static CsVerify.Verifier.Boogie.MOp;

namespace CsVerify.Verifier.Boogie
{
    /// <summary>Statements: each kernel statement's obligations; a return's postconditions.</summary>
    internal sealed partial class Checks
    {
        /// <summary>
        /// A return: the invariants of what it gives back holding; what may not be null not null; the permissions its
        /// postconditions give back in hand; the postconditions well-defined and holding, here.
        /// </summary>
        private void Return(KReturn ret, List<Clause> ensures)
        {
            InvariantsAtReturn(ret);
            NotNullAtReturn(ret);
            // the permissions the postconditions give back are in hand
            if (_p.UsesPerm)
            {
                _oldAtEntry = true;
                try
                {
                    foreach (var e in _rawEnsures)
                    {
                        Exhale(e, null, ret.At, null);
                    }
                }
                finally
                {
                    _oldAtEntry = false;
                }
            }
            var before = new List<MExpr>();
            foreach (var e in ensures)
            {
                foreach (var f in e.Facts)
                {
                    Assume(AtReturn(f), Why.Stored);
                }
                WellDefined(e.Wf.Select(AtReturn).Select(OfItself).ToList(), e.Source.At, before);
                Assert(OfItself(AtReturn(e.Math)), At("CSV1002", ret.At, $"postcondition '{e.Source.At}' might not hold on this return path"));
                before.Add(OfItself(AtReturn(e.Math)));
            }
        }

        /// <summary>The views given back hold their invariants again; a constructor's object, its (an immutable object's: established by it).</summary>
        private void InvariantsAtReturn(KReturn ret)
        {
            var m = _p.Method;
            foreach (var param in m.Parameters.Where(x => IsView(x.Type) && x.RefKind is RefKind.Ref or RefKind.Out))
            {
                ProveInvariant(ViewOf(param.Type), new MVar(Local(param)), ret.At, $"when the view '{param.Name}' is given back");
            }
            if (_p.ThisIsView && !_p.IsCtor)
            {
                ProveInvariant(m.ContainingType, new MVar("this"), ret.At, $"when '{m.Name}' returns");
            }
            // (a class with a required member is built once its initializer has set it: proved there)
            // (of one nobody wrote, whoever makes the object proves it, once its initializer has run)
            if (_p.IsCtor && !m.IsImplicitlyDeclared && HasObjectInvariant(m.ContainingType) && !BuiltByInitializer(m))
            {
                ProveObjectInvariant(m.ContainingType, new MVar("this"), ret.At, $"when the constructor of {m.ContainingType.Name} returns");
            }
        }

        /// <summary>
        /// What its types say may not be null, not null at a return: a ref or out parameter; a constructor's fields (but
        /// the required ones, which its callers set); the result.
        /// </summary>
        private void NotNullAtReturn(KReturn ret)
        {
            var m = _p.Method;
            foreach (var param in m.Parameters.Where(x => x.RefKind is RefKind.Ref or RefKind.Out && MathTypes.SaysNotNull(x.Type)))
            {
                Assert(MathTypes.NoNulls(new MVar(Local(param)), param.Type), At("CSV1014", ret.At, $"'{param.Name}' might be null on return, but its type '{param.Type}' is not nullable"));
            }
            // (of a constructor with no body, StaticChecks.ImplicitConstructorNulls says it, of the declarations)
            foreach (var field in InstanceFields(m.ContainingType).Where(f => NonNullField(f) && ProvedAtReturn(f)))
            {
                AssumeBuilt(field);
                Assert(MathTypes.NoNulls(Sel(FieldMap(field), new MVar("this")), FieldType(field)),
                    At("CSV1014", ret.At, FieldType(field).IsValueType
                        ? $"field '{field.Name}' might still be its default when the constructor of {m.ContainingType.Name} returns, which holds null where '{FieldType(field).Name}' says there is none"
                        : $"field '{field.Name}' is not nullable, but might be null when the constructor of {m.ContainingType.Name} returns"));
            }
            // (a struct's constructor, or a method that writes this: the struct it leaves)
            if (StructBuilt(_p))
            {
                Assert(MathTypes.NoNulls(new MVar("this"), m.ContainingType), At("CSV1014", ret.At, $"a field of {m.ContainingType.Name} that is not nullable might be null when '{(_p.IsCtor ? "the constructor" : m.Name)}' returns"));
            }
            if (m.MethodKind == MethodKind.AnonymousFunction && !MathTypes.SaysNotNull(Returns(m)) && MathTypes.SaysHeld(Returns(m)))
            {
                Assert(MathTypes.Held(new MVar("result"), Returns(m)), At("CSV1014", ret.At, $"'the lambda' might return null, where its type argument may say it doesn't: its return type is {Returns(m)}"));
            }
            if (MathTypes.SaysNotNull(Returns(m)))
            {
                Assert(MathTypes.NoNulls(new MVar("result"), Returns(m)), At("CSV1014", ret.At, $"'{(m.MethodKind == MethodKind.AnonymousFunction ? "the lambda" : m.Name)}' might return null, but its return type '{(m.MethodKind == MethodKind.AnonymousFunction ? Returns(m) : m.ReturnType)}' is not nullable" +
                    NullReasons(ret.At is Microsoft.CodeAnalysis.CSharp.Syntax.ReturnStatementSyntax rs ? rs.Expression : ret.At is Microsoft.CodeAnalysis.CSharp.Syntax.ArrowExpressionClauseSyntax ar ? ar.Expression : ret.At)));
            }
        }

        /// <summary>
        /// Is a field of this proved to hold what its type says when this procedure returns? A constructor's own object's,
        /// where the constructor is written (else StaticChecks.ImplicitConstructorNulls), but a required one, which its callers set.
        /// </summary>
        private bool ProvedAtReturn(ISymbol field) =>
            _p.IsCtor && WrittenConstructor(_p.Method) && InstanceFields(_p.Method.ContainingType).Contains(field.OriginalDefinition, SymbolEqualityComparer.Default) &&
            (!IsRequired(field) || _p.Method.GetAttributes().Any(a => a.AttributeClass?.Name == "SetsRequiredMembersAttribute"));

        private static bool WrittenConstructor(IMethodSymbol m) =>
            m.DeclaringSyntaxReferences.Any(r => r.GetSyntax() is Microsoft.CodeAnalysis.CSharp.Syntax.ConstructorDeclarationSyntax);

        /// <summary>
        /// Does a procedure leave a struct in this, with every field that isn't nullable set? A constructor does (but of a
        /// struct with required members, which its caller sets), and a method that writes this.
        /// </summary>
        internal static bool StructBuilt(KProcedure p) =>
            p.StructThis && MathTypes.SaysNotNull(p.Method.ContainingType) &&
            (p.StructRefThis || !p.Method.ContainingType.GetMembers().Any(IsRequired) || p.Method.GetAttributes().Any(a => a.AttributeClass?.Name == "SetsRequiredMembersAttribute"));

        // ------------------------------------------------------------------ statements

        private void Statement(KStmt s, List<MExpr> decreases)
        {
            // (in its constructor, an object nobody was handed is nobody else's: no code called changes any of it. One
            // that is given this, a receiver or an argument, was handed it just before, Built. Its fields are after
            // the statement what they were in the heap before it: one frame of that heap, whatever their number)
            if (!_keepingOwn && s is KCall or KInvoke or KHavocAll or KNewObj { Ctor: not null } && OwnFields() is { Count: > 0 } mine)
            {
                var was = "own$" + _own++;
                _p.AddLocal(KLocal.Of(was, HeapType));
                Emit(MAssign.Of(was, new MVar(HeapVar)));
                _keepingOwn = true;
                try
                {
                    Statement(s, decreases);
                }
                finally
                {
                    _keepingOwn = false;
                }
                var same = new MOp(ObjectKept, new MExpr[] { new MVar(was), new MVar("this") }
                    .Concat(mine.Select(FieldMap).OrderBy(x => x, System.StringComparer.Ordinal).Select(x => (MExpr)new MLit(x))).ToArray());
                Emit(MAssume.Of(_p.ThisEscapes ? Implies(Not(new MVar(BuiltFlag)), same) : same, Why.Stored));
                return;
            }
            switch (s)
            {
                case KAssign a:
                {
                    var value = Code(a.Value);
                    if (a.NotNullAt != null)
                    {
                        Assert(NotNull(value), At("CSV1014", a.NotNullAt, $"'{a.NotNullAt}' might store null, but '{a.NotNullName}' is not nullable"));
                    }
                    Emit(MAssign.Of(a.Var, value));
                    return;
                }
                case KBuilt b:
                {
                    Built(b);
                    return;
                }
                case KFieldStore fs:
                {
                    FieldStore(fs);
                    return;
                }
                case KOwn { Kind: "new" } own:
                {
                    ViewOfNew(own);
                    return;
                }
                case KOwn { Kind: "take" } take:
                {
                    Take(take);
                    return;
                }
                case KOwn { Kind: "give" } give:
                {
                    Give(give);
                    return;
                }
                case KOwn { Kind: "fromacc" } from:
                {
                    var o = Code(from.Obj);
                    Assert(Held(o), At("CSV1016", from.At, $"'{from.At}' has no permission in hand to make a view of"));
                    Emit(MAssign.Of(from.View, o));
                    return;
                }
                case KFold fold:
                    Fold(fold);
                    return;
                case KThrow th:
                {
                    // (throwing null throws a NullReferenceException instead: checked, but in a proof)
                    var v = Code(th.Value);
                    if (!(_p.Ghost || _p.Contract.IsPure || _p.Contract.IsLemma))
                    {
                        Assert(NotNull(v), At("CSV1013", th.At, $"'{th.At}' might be null: throwing it would throw a NullReferenceException"));
                    }
                    if (th.Seen)
                    {
                        Emit(MAssign.Of("ex$", v));
                    }
                    return;
                }
                case KInvoke iv:
                {
                    Invoke(iv);
                    return;
                }
                case KInRange r:
                {
                    foreach (var within in MathTypes.InTypesRange(Spec(r.Value, out _), r.Type))
                    {
                        Assert(within, At("CSV1010", r.At, $"'{r.At}' might be out of the range of its type, {r.Type.ToDisplayString()}"));
                    }
                    return;
                }
                case KCheck ck:
                {
                    var cond = Spec(ck.Cond, out _);
                    // (what its reads give, free: a field not nullable isn't null)
                    Facts();
                    var check = At(ck.Id, ck.At, ck.Message);
                    check.Key = ck.Key;
                    if (ck.UnlessTouches is var (callee, map, writes))
                    {
                        Emit(new MAssert { Cond = cond, Check = check, UnlessWritesArrays = callee, UnlessMap = map, UnlessWrites = writes, NotAssumedAfter = ck.NotAssumedAfter });
                        return;
                    }
                    Assert(cond, check, ck.NotAssumedAfter);
                    return;
                }
                case KFactUse use:
                {
                    var check = At(FactUse, use.At, "a callee's inferred fact");
                    check.Key = use.Key;
                    Emit(new MAssume { Cond = Code(use.Cond), Check = check, Why = Why.Proved });
                    return;
                }
                case KLambda lam:
                {
                    Lambda(lam);
                    return;
                }
                case KLoopReads reads:
                    Emit(new MLoopReads { Head = reads.Head, End = reads.End });
                    return;
                case KSide side:
                    Emit(new MSide { End = side.End });
                    return;
                case KAwait aw:
                    Emit(new MAwait
                    {
                        Keep = aw.Keep,
                        When = aw.When == null ? null : Code(aw.When),
                        Cells = _p.UsesCells,
                        Perm = _p.UsesPerm,
                    });
                    return;
                case KThrowExit _:
                    // leaving by an exception: its own clauses for the exception's type hold
                    foreach (var (type, cond, at) in _p.ThrowEnsures)
                    {
                        var holds = OldAtEntry(Spec(cond, out _));
                        _facts.Clear();
                        Assert(Implies(Is(new MVar("ex$"), type), holds), At("CSV1002", at, $"postcondition on throw '{at}' might not hold when '{_p.Method.Name}' throws"));
                    }
                    return;
                case KOwn { Kind: "pack" } pack:
                {
                    // a view packed: its invariant holds, and it is the package's now (not in hand to write with)
                    var x = Code(pack.Obj);
                    ProveInvariant(pack.Type, x, pack.At, $"when it is packed into {pack.Into.Name}");
                    Emit(MMapUpdate.Of("perm", x, MLit.False));
                    Emit(MMapUpdate.Of("pkg", x, MLit.True));
                    return;
                }
                case KOwn { Kind: "unpack" } unpack:
                {
                    Unpack(unpack);
                    return;
                }
                case KOwn { Kind: "share" } share:
                    // Own.Share(ref v, out s): s is a share of v's object; v keeps the rest, so in sum nothing changes here
                    Emit(MAssign.Of(share.View, Code(share.Obj)));
                    return;
                case KOwn { Kind: "unshare" } unshare:
                {
                    var v = Code(unshare.Obj);
                    Assert(Eq(Code(unshare.Value), v), At("CSV1016", unshare.At, $"'{unshare.ValueAt}' might not be a share of '{unshare.SlotAt}'"));
                    return;
                }
                case KOwn { Kind: "dropshare" } dropShare:
                    Shares(Code(dropShare.Obj), -1);
                    return;
                case KOwn { Kind: "drop" } drop:
                    Emit(MMapUpdate.Of("perm", Code(drop.Obj), MLit.False));
                    return;
                case KConstructed made:
                    if (made.Prove)
                    {
                        ProveObjectInvariant(made.Type, new MVar(made.Var), made.At, $"of the object '{made.At}' builds");
                    }
                    ObjectInvariant(new MVar(made.Var), made.Type);
                    break;
                case KNewObj n:
                {
                    NewObject(n);
                    return;
                }
                case KStore { Memory: true } ms:
                {
                    var index = Code(ms.Index);
                    var value = Code(ms.Value);
                    Emit(MStore.Of(ms, MLit.Null, index, value));
                    return;
                }
                case KRow row when row.Ref == null:
                    Emit(new MRow
                    {
                        Map = row.Map,
                        Value = MathTerms.Math(row.Value),
                        At = row.At,
                    });
                    return;
                case KRow row:
                {
                    RowWritten(row);
                    return;
                }
                case KFill fill:
                    Emit(new MFill
                    {
                        Map = fill.Map,
                        Lo = Code(fill.Lo),
                        Hi = Code(fill.Hi),
                        Value = Code(fill.Value),
                    });
                    return;
                case KMemCells mc:
                    if (!_p.UsesCells)
                    {
                        return;
                    }
                    foreach (var c in mc.Cells)
                    {
                        var cells = new MCells
                        {
                            Arr = MLit.Null,
                            Lo = Code(c.Lo),
                            Hi = Code(c.Hi),
                            At = c.At,
                        };
                        if (mc.Grant)
                        {
                            InhaleCells(MLit.True, cells);
                        }
                        else
                        {
                            ChangeCells(MLit.True, cells, "-");
                        }
                    }
                    return;
                case KStore st:
                {
                    ElementStore(st);
                    return;
                }
                // (a library call's arrays: without cell permissions, where it may write, any; with them, those it's handed,
                // all of whose cells it may read or write, so all must be held, and only those change)
                case KLibraryArrays la:
                {
                    LibraryArrays(la);
                    return;
                }
                case KNew n:
                    Emit(new MNew
                    {
                        Var = n.Var,
                        ArrayType = n.ArrayType,
                        Size = Code(n.Size),
                        Elements = n.Elements?.Select(Code).ToArray(),
                        Cells = n.Cells == null ? null : Spec(n.Cells, out _),
                    });
                    // (a new array's cells are all in hand)
                    if (_p.UsesCells)
                    {
                        Emit(MAssign.Of("cells", Store("cells", new MVar(n.Var), new MLit("(lambda i$: int :: 1.0)"))));
                    }
                    return;
                case KNewCollection n:
                    Emit(new MNewCollection
                    {
                        Var = n.Var,
                        Rows = n.Rows.Select(r => (r.map, Spec(r.value, out _))).ToArray(),
                    });
                    // (so it is none of the objects whose class no collection is of)
                    if (n.Collection)
                    {
                        Assume(Code(new KOp("$coll", new KVar(n.Var))), Why.Typed);
                    }
                    return;
                case KCall c:
                    Call(c, decreases);
                    return;
                case KAssumeInvariant ai:
                {
                    var o = Code(ai.Obj);
                    if (Invariants(ObjectInvariants(ai.Type), o) is MExpr inv)
                    {
                        Assume(Implies(Code(ai.When), OrElse(IsNull(o), inv)), Why.Invariant);
                    }
                    return;
                }
                case KEval ev:
                    Code(ev.Value);
                    return;
                case KAssume a:
                    Emit(MAssume.Of(Code(a.Cond), a.Why));
                    return;
                case KSpecStmt ss:
                {
                    SpecStatement(ss);
                    return;
                }
                // (what has no obligation of its own: the same at level 2)
                case KHavoc h:
                    Emit(MHavoc.Of(h.Var));
                    return;
                case KHavocAll ha:
                {
                    var d = ha.Delegate == null ? null : Code(ha.Delegate);
                    // (what this method's caller does is no write of it)
                    if (!ha.Callers && !ha.Enumerates)
                    {
                        UnknownWithinFrame(d, ha.Key, null, ha.At);
                        if (ha.Also != null)
                        {
                            WithinFrame(Code(ha.Also), ha.At);
                        }
                    }
                    Emit(new MHavocAll
                    {
                        Unless = d == null || ha.Also != null ? null : new MOp("$nochange", d),
                        ProgramState = ha.ProgramState,
                        Callers = ha.Callers,
                        Enumerates = ha.Enumerates,
                    });
                    return;
                }
                case KKeep k:
                    Emit(MKeep.Of(k));
                    return;
                case KAtomicSteps st:
                    Emit(new MAtomicSteps
                    {
                        Head = st.Head,
                        Maps = st.Maps,
                    });
                    return;
                case KNewExc ne:
                    Emit(new MNewExc
                    {
                        Var = ne.Var,
                        Type = ne.Type,
                    });
                    return;
                // (a way out that throws, where its condition, mathematics, fails)
                case KFork f when f.Call == null:
                    Emit(new MFork
                    {
                        Overflow = MathTerms.Math(f.Overflow),
                        Target = f.Target,
                        Exception = f.Exception,
                    });
                    return;
                default: throw new NotTranslated("a kernel statement Checks doesn't know: " + s.GetType().Name);
            }
        }

        private void FieldStore(KFieldStore fs)
        {
            var value = Code(fs.Value);
            var o = fs.Instance == null ? MLit.Null : Code(fs.Instance);
            if (fs.Initial)
            {
                Emit(MFieldStore.Of(fs, o, value));
                return;
            }
            if (fs.Instance != null && !fs.OnThis)
            {
                Assert(NotNull(o), NullAt(fs.At, fs.InstanceAt, $"'{fs.InstanceAt}' might be null in '{fs.At}'"));
            }
            if (fs.Instance != null && !IsOwnedField(fs.Field))
            {
                WithinFrame(o, fs.At);
            }
            if (IsOwnedField(fs.Field))
            {
                Assert(OrElse(_p.UsesFields ? OrElse(Whole(o), FieldHeld(o, fs.Field)) : Whole(o), Lent(o)), At("CSV1016", fs.At, $"'{fs.At}' changes an [Owned] {fs.Field.ContainingType.Name} without holding its view (Own<{fs.Field.ContainingType.Name}>, with no read shares out) or a frame lent to it"));
            }
            // (of the object a constructor is making, not handed over yet: what its fields hold is proved when it is, Built,
            // and when the constructor returns, NotNullAtReturn; a null until then, = null!, is as a field not set yet)
            bool making = fs.OnThis && ProvedAtReturn(fs.Field);
            if (NonNullField(fs.Field) && (!making || _p.ThisEscapes))
            {
                var held = MathTypes.NoNulls(value, FieldType(fs.Field));
                Assert(making ? OrElse(Not(new MVar(BuiltFlag)), held) : held, At("CSV1014", fs.At, $"'{fs.At}' might store null, but field '{fs.Field.Name}' is not nullable"));
            }
            // (an immutable object's invariant is relied on once it is handed over: its fields are as they were then)
            if (_p.ThisEscapes && fs.OnThis && ReliedOnOnceBuilt(_p.Method.ContainingType))
            {
                Assert(Not(new MVar(BuiltFlag)), At("CSV1015", fs.At, $"'{fs.At}' changes a {_p.Method.ContainingType.Name} that has escaped its constructor, where {(HasObjectInvariant(_p.Method.ContainingType) ? "its invariant is relied on already" : "what its fields hold is taken to be built before it")}"));
            }
            Emit(MFieldStore.Of(fs, o, value));
            return;
        }

        /// <summary>In a constructor that hands this over: has it yet? (A built object's non-nullable fields are set, as any object's.)</summary>
        internal const string BuiltFlag = "built$";

        private int _own;
        private bool _keepingOwn;

        /// <summary>The fields of the object a constructor is making, where nobody else can reach it till it is handed over.</summary>
        private List<ISymbol> OwnFields() =>
            _p.OwnTillHanded && _inBody ? InstanceFields(_p.Method.ContainingType).Where(IsField).ToList() : new List<ISymbol>();

        /// <summary>Within the body's statements (not the contract's clauses, which no local is in scope of).</summary>
        private bool _inBody;

        /// <summary>What a built object's non-nullable field holds, where this constructor's object is one already.</summary>
        private void AssumeBuilt(ISymbol field)
        {
            if (_p.ThisEscapes)
            {
                Emit(MAssume.Of(Implies(new MVar(BuiltFlag), MathTypes.NoNulls(Sel(FieldMap(field), new MVar("this")), FieldType(field))), Why.Proved));
            }
        }

        /// <summary>
        /// this is handed over in its constructor: whoever gets it takes it for an object of its class, which it must
        /// be already (each non-nullable field set, its invariant holding). It is one from here on.
        /// </summary>
        private void Built(KBuilt b)
        {
            foreach (var field in InstanceFields(b.Type).Where(ReadNonNull))
            {
                AssumeBuilt(field);
                Assert(MathTypes.NoNulls(Sel(FieldMap(field), new MVar("this")), FieldType(field)),
                    At("CSV1015", b.At, $"'this' escapes the constructor of {b.Type.Name} before its field '{field.Name}', which is not nullable, is set"));
            }
            ProveObjectInvariant(b.Type, new MVar("this"), b.At, $"when 'this' escapes the constructor of {b.Type.Name}");
            Emit(MAssign.Of(BuiltFlag, MLit.True));
        }

        private void ViewOfNew(KOwn own)
        {
            // a view is made of a new object: its invariant holds, and nobody else has its view
            var o = Code(own.Obj);
            if (!own.Unchecked)
            {
                ProveInvariant(own.Type, o, own.At, "when its view is made");
            }
            Emit(MAssign.Of(own.View, o));
            // (a new tree of its own)
            if (KernelTypes.Trees)
            {
                _p.AddModifies("$root");
                _p.AddAnyWrite("$root");
                Emit(MMapUpdate.Of("$root", o, o));
            }
            Receive(o);
            return;
        }

        private void Take(KOwn take)
        {
            // Own.Take(ref c.F, out v): the object c.F owns comes out with its view, its invariant held at rest; c.F is null;
            // c's tree splits: what was below the object is now in its own tree, or still in c's
            var c = Code(take.Obj);
            Assert(Whole(c), At("CSV1016", take.At, $"'{take.SlotAt}' changes an [Owned] {take.Field.ContainingType.Name} without holding its view"));
            var x = Sel(FieldMap(take.Field), c);
            Assert(NotNull(x), At("CSV1016", take.At, $"'{take.SlotAt}' might be null: there is nothing to take"));
            Emit(MAssign.Of(take.View, x));
            var child = new MVar(take.View);
            // (what an [Owns] field holds is in its container's tree, and isn't its root)
            var root = new MVar("$root");
            Assume(AndAlso(Eq(Sel(root, child), Sel(root, c)), Ne(Sel(root, child), child)), Why.Linear);
            var siblings = InstanceFields(take.Field.ContainingType).Where(g => SpecSymbols.IsOwnsField(g) && !SymbolEqualityComparer.Default.Equals(g, take.Field.OriginalDefinition)).Select(FieldMap).ToList();
            // (and so is what the container's other [Owns] fields hold, each a different object: they stay in its tree)
            foreach (var g in siblings)
            {
                var held = Sel(g, c);
                Assume(OrElse(IsNull(held),
                    AndAlso(AndAlso(Eq(Sel(root, held), Sel(root, c)), Ne(Sel(root, held), held)),
                        Ne(held, child))), Why.Linear);
            }
            Emit(MFieldStore.InContainer(take.Field, c, MLit.Null, take.At));
            _p.AddModifies("$root");
            _p.AddAnyWrite("$root");
            if (!_p.Locals.Any(l => l.Name == "split$"))
            {
                _p.AddLocal(KLocal.Of("split$", "[Ref]bool"));
            }
            Emit(new MRoots
            {
                Container = c,
                Child = child,
                Siblings = siblings,
            });
            AssumeInvariant(take.Type, child);
            Receive(child);
            return;
        }

        private void Give(KOwn give)
        {
            // Own.Give(ref c.F, x, v): x and its tree join c's under c.F, which must be empty; v, x's view, is handed over
            var c = Code(give.Obj);
            var x = Code(give.Value);
            var v = Code(give.ViewValue);
            Assert(Whole(c), At("CSV1016", give.At, $"'{give.SlotAt}' changes an [Owned] {give.Field.ContainingType.Name} without holding its view"));
            Assert(IsNull(Sel(FieldMap(give.Field), c)), At("CSV1016", give.At, $"'{give.SlotAt}' might still own an object: take it first"));
            Assert(Eq(v, x), At("CSV1016", give.At, $"'{give.ViewAt}' might not be the view of '{give.ValueAt}'"));
            Assert(Whole(x), At("CSV1016", give.At, $"'{give.ValueAt}' might have read shares out: join them back (Own.Unshare) first"));
            Assert(Ne(Sel("$root", c), x), At("CSV1016", give.At, $"'{give.ValueAt}' might own the container: ownership would be a cycle"));
            ProveInvariant(give.Type, x, give.At, "when it is given to its owner");
            Emit(MMapUpdate.Of("perm", x, MLit.False));
            Emit(MFieldStore.InContainer(give.Field, c, x, give.At));
            _p.AddModifies("$root");
            _p.AddAnyWrite("$root");
            Emit(new MRoots
            {
                Join = true,
                Container = c,
                Child = x,
            });
            return;
        }

        private void Invoke(KInvoke iv)
        {
            // (a call of a delegate: not null, and it accepts the arguments; what it gives is its $post)
            var d = Code(iv.Delegate);
            var args = iv.Args.Select(Code).ToArray();
            Assert(NotNull(d), NullAt(iv.At, iv.DelegateAt, $"'{iv.DelegateAt}' might be null in '{iv.At}'"));
            if (!iv.AcceptsAny)
            {
                Assert(new MOp(DelegateFunction(FunctionKind.DelegatePreIn, iv.Key), new[] { d, new MOp("$state") }.Concat(args).ToArray()),
                    At("CSV1001", iv.At, $"'{iv.DelegateAt}' might not accept these arguments: say what it accepts with Spec.Requires(Spec.Pre({iv.DelegateAt}, ...))"));
            }
            UnknownWithinFrame(d, iv.Key, args, iv.At);
            Emit(MInvoke.Of(iv, d, args));
            return;
        }

        private void Lambda(KLambda lam)
        {
            // (its facts are mathematics of its parameters and of what never changes)
            var r = new Dictionary<string, MExpr> { ["result"] = new MVar("r$q") };
            foreach (var kv in lam.Rename)
            {
                r[kv.Key] = MathTerms.Math(kv.Value);
            }
            var pre = lam.Pre == null ? null : SpecGiven(lam.Pre, r);
            var posts = lam.Posts.Select(x => SpecGiven(x, r)).ToList();
            var preS = lam.PreS == null ? null : SpecGiven(lam.PreS, r);
            var reads = lam.Reads == null ? null : SpecGiven(lam.Reads, r);
            var changes = lam.Changes == null ? null : SpecGiven(lam.Changes, r);
            var postsS = lam.PostsS.Select(x => SpecGiven(x, r)).ToList();
            Emit(MLambda.Of(lam, pre, posts, preS, reads, changes, postsS));
            // (its frame, where it says none: no object there is when it's called, while that is proved of its body)
            if (Framed && !lam.NoChange && changes == null && _program.ContractOf(lam.Code) is Contract code && Lowering.InfersFrame(code, lam.Code))
            {
                var use = At(FactUse, lam.At, "a delegate's inferred frame");
                use.Key = Fact.Frame(lam.Code);
                MExpr none = MQuant.ForAll("r$", "Ref", Not(Sel(new MOp(DelegateFunction(FunctionKind.DelegateFrame, lam.Key), new MExpr[] { new MVar(lam.Var) }.Concat(lam.Params.Select(p => (MExpr)new MVar(p.name))).ToArray()), new MVar("r$"))));
                foreach (var (name, type) in Enumerable.Reverse(lam.Params))
                {
                    none = MQuant.ForAll(name, type, none);
                }
                Emit(new MAssume { Cond = none, Check = use, Why = Why.Proved });
            }
            return;
        }

        private void Unpack(KOwn unpack)
        {
            // a view taken out of its package: in hand again, its invariant holding
            var x = Code(unpack.Obj);
            Assume(NotNull(x), Why.Contract);
            Emit(MMapUpdate.Of("pkg", x, MLit.False));
            Emit(MMapUpdate.Of("perm", x, MLit.True));
            AssumeInvariant(unpack.Type, x);
            if (KernelTypes.Trees)
            {
                Assume(Eq(Sel("$root", x), x), Why.Linear);
            }
            return;
        }

        private void NewObject(KNewObj n)
        {
            var args = Arguments(n.Ctor, n.Args, n.ArgsAt);
            // (a constructor exchanges permissions as any call does: about the new object, as this)
            var sig = n.Ctor != null && _p.UsesPerm ? _program.Signature(n.Ctor) : null;
            var given = sig == null ? null : Given(n.Ctor, new MVar(n.Var), args);
            if (sig != null)
            {
                foreach (var r in sig.Requires)
                {
                    Exhale(r.Expr, given, n.At, null);
                }
            }
            OwnGuardPasses(n.Passes);
            var check = n.Ctor == null ? null : At("CSV1001", n.At, $"'{n.At}'");
            Emit(MNewObj.Of(n, args, check));
            if (sig != null)
            {
                foreach (var e in sig.Ensures)
                {
                    Inhale(e.Expr, given, null);
                }
            }
            // (what its constructor left in its reference fields is allocated: it could store nothing else)
            if (n.Ctor != null)
            {
                foreach (var f in InstanceFields(n.Type).Where(f => IsRef(FieldType(f)) && _p.Fields.Contains(f)))
                {
                    Assume(Allocated(new MVar(n.Var), Sel(FieldMap(f), new MVar(n.Var))), Why.Stored);
                }
            }
            // (and its ghost sets of objects hold allocated ones)
            if (n.Ctor != null)
            {
                foreach (var f in InstanceFields(n.Type).Where(f => IsObjSet(IsGhost(FieldType(f)) ? GhostOf(FieldType(f)) : FieldType(f)) && _p.Fields.Contains(f)))
                {
                    Assume(new MOp("set.subset", Sel(FieldMap(f), new MVar(n.Var)), new MVar("$Alloc")), Why.Stored);
                }
            }
            if (n.Given == null && !n.Initialized)
            {
                ObjectInvariant(new MVar(n.Var), n.Type);
            }
            return;
        }

        private void RowWritten(KRow row)
        {
            var r = Code(row.Ref);
            if (row.At != null)
            {
                WithinFrame(r, row.At);
            }
            // (the program's write of a whole row, Array.Fill's say, under cell permissions: all its cells held)
            if (row.At != null && _p.UsesCells)
            {
                var i = new MVar("i$");
                Assert(OrElse(IsNull(r), MQuant.ForAll(
                    "i$",
                    Implication(AndAlso(Le(MLit.Zero, i), Lt(i, Length(r))), Ge(Cell(r, i), MLit.FullPermission)))),
                       At("CSV1016", row.At, $"'{row.At}' writes the whole array: this method needs Spec.Acc of all its cells"));
            }
            var v = Spec(row.Value, out _);
            _facts.Clear();
            Emit(MRow.Of(row.Map, r, v));
            return;
        }

        private void ElementStore(KStore st)
        {
            var value = Code(st.Value);
            var a = Code(st.Array);
            var i = Code(st.Index);
            if (st.Unchecked)
            {
                if (!st.NoNull)
                {
                    Assert(NotNull(a), NullAt(st.At, st.ArrayAt, $"'{st.ArrayAt}' might be null in '{st.At}'"));
                }
            }
            else
            {
                InBounds(a, i, st.At, st.ArrayAt);
            }
            WithinFrame(a, st.At);
            if (_p.UsesCells)
            {
                Assert(Ge(Cell(a, i), MLit.FullPermission), At("CSV1016", st.At, $"'{st.At}' writes a cell this method has no Spec.Acc for"));
            }
            // (a sequence made of the array once none of its elements was null has none still: Lowering.Filled)
            if (!st.Member && st.ArrayType is IArrayTypeSymbol { ElementType: var held } && MathTypes.SaysHeld(held))
            {
                Assert(MathTypes.Held(value, held), At("CSV1014", st.At, $"'{st.At}' might store null in an array of {held.ToDisplayString(SymbolDisplayFormat.MinimallyQualifiedFormat)}, which is not nullable"));
            }
            Emit(MStore.Of(st, a, i, value));
            return;
        }

        /// <summary>A map after a library call that may write any array: anything; of the boxes' map, anything at the arrays (a list's items are in it too).</summary>
        private static MExpr AnyArray(string map, string fresh) =>
            map != BoxItems ? new MVar(fresh)
            : MapLambda("o$", "Ref", Ite(new MOp("$arr", new MVar("o$")), Sel(fresh, new MVar("o$")), Sel(map, new MVar("o$"))));

        private void LibraryArrays(KLibraryArrays la)
        {
            // (under a frame: a library's member writes the arrays it is handed, no others: Engine.WritesArrays)
            if (la.Write && Framed)
            {
                foreach (var (array, _, _) in la.Arrays)
                {
                    var a = Code(array);
                    WithinOurs(OrElse(IsNull(a), InFrame(a)), la.At, $"'{la.At}' may write an array it's handed, which is not in this method's frame and was not allocated here");
                }
                if (la.Spans)
                {
                    WithinOurs(MLit.False, la.At, $"'{la.At}' may write the array its span is of, which isn't known to be in this method's frame", notAssumedAfter: true);
                }
            }
            if (!_p.UsesCells)
            {
                if (la.Write)
                {
                    foreach (var (map, fresh) in la.Fresh)
                    {
                        Emit(MRow.Of(map, null, AnyArray(map, fresh)));
                    }
                }
                return;
            }
            // (handed other objects, one that may write arrays may write those it reaches through them, whose cells this
            // method can't hold: CSV1016, and every array unknown after; one that only reads them, as any read)
            if (!la.Plain && la.Write)
            {
                Assert(MLit.False, At("CSV1016", la.At, $"'{la.At}' may write arrays it reaches through the objects it's handed, whose cells this method can't hold"), notAssumedAfter: true);
                foreach (var (map, fresh) in la.Fresh)
                {
                    Emit(MRow.Of(map, null, AnyArray(map, fresh)));
                }
                return;
            }
            foreach (var (array, map, row) in la.Arrays)
            {
                var a = Code(array);
                var i = new MVar("i$");
                var inRange = AndAlso(Le(MLit.Zero, i), Lt(i, Length(a)));
                Assert(OrElse(IsNull(a),
                               MQuant.ForAll(
                                   "i$",
                                   Implication(inRange, la.Write ? Ge(Cell(a, i), MLit.FullPermission) : Gt(Cell(a, i), MLit.NoPermission)))),
                       At("CSV1016", la.At, la.Write ? $"'{la.At}' may write the array it's handed: this method needs Spec.Acc of all its cells"
                                                     : $"'{la.At}' reads the array it's handed: this method needs Spec.Acc or Spec.AccRead of all its cells"));
                if (!la.Write)
                {
                    continue;
                }
                Emit(MHavoc.Of(row));
                Emit(MRow.Of(map, a, new MVar(row)));
            }
            return;
        }

        private void SpecStatement(KSpecStmt ss)
        {
            // (a permission as a condition: in hand)
            _held = true;
            MExpr term;
            List<MExpr> wf;
            try
            {
                term = Spec(ss.Spec, out wf);
            }
            finally
            {
                _held = false;
            }
            Facts();
            if (!ss.Free)
            {
                WellDefined(wf, ss.ArgumentAt, null);
            }
            if (ss.Assume)
            {
                Assume(term, Why.Trusted);
            }
            else
            {
                Assert(term, At("CSV1004", ss.At, $"assertion '{ss.ArgumentAt}'"));
            }
            return;
        }

        /// <summary>A postcondition at a return: of the parameters the body assigns, their values now (in old(...), at entry).</summary>
        private MExpr AtReturn(MExpr e) => _p.AssignedParams.Count == 0 ? e : e.Rewrite(x => x switch
        {
            MOp { Op: "old" } => x,
            MVar v when _p.AssignedParams.TryGetValue(v.Name, out var now) => new MVar(now),
            _ => null,
        });
    }
}
