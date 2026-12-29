using System.Collections.Generic;
using System.Linq;
using CsVerify.Analyzers;
using Microsoft.CodeAnalysis;
using Microsoft.CodeAnalysis.CSharp.Syntax;
using Microsoft.CodeAnalysis.FlowAnalysis;
using Microsoft.CodeAnalysis.Operations;
using static CsVerify.Verifier.Boogie.KernelTypes;
using static CsVerify.Verifier.Boogie.KOp;

namespace CsVerify.Verifier.Boogie
{
    /// <summary>
    /// Entity Framework Core's change tracker and transactions (StaticChecks.EfTracker,
    /// over the ghost state CsVerify.Ef.Tracker declares):
    /// - what a context tracks and how ($ef.State), its changes not saved ($ef.Unsaved), its open transaction ($ef.InTx):
    ///   maps of the program's state, which a call changes where its code does, and an await doesn't (CSV1036 has each
    ///   context this code's alone while it runs);
    /// - and the method's own record, none at entry (what its caller did isn't seen): a failed save or a rollback
    ///   (ef$failed), a save outside a transaction (ef$savedAlone), rows ExecuteUpdate changed behind the tracker
    ///   (ef$stale), what it read without tracking and their concurrency tokens (ef$read, ef$token...).
    /// Add, Attach, Update and Remove (and Entry(e).State) must not meet another tracked instance with the same key, and
    /// Update must not take along what the entity's navigations hold (CSV1033); SaveChanges must not follow a failed one
    /// or a rollback, nor write a stale row (CSV1033); Attach and Update find the tokens as read (CSV1034); two saves need
    /// one transaction, BeginTransaction none open, Commit the changes saved (CSV1035).
    /// </summary>
    internal sealed partial class Lowering
    {
        private const int EfDetached = 0, Unchanged = 1, Deleted = 2, Modified = 3, Added = 4;
        private const string StateMap = TrackerState, UnsavedMap = TrackerUnsaved, InTxMap = TrackerInTx;

        /// <summary>The method's own record (locals, set at entry), where the program references EF Core.</summary>
        private string _failed, _savedAlone, _stale, _read;

        /// <summary>
        /// The entities this method has changed, where an entity's class has invariants: those it wrote a column of,
        /// added, attached or set the state of, and those a call that runs no operation of EF's changed. [Ref]bool,
        /// none at entry.
        /// </summary>
        private string _touched;

        /// <summary>
        /// Those a call that may run EF's operations changed, of each context that held them before it (one a
        /// context came to hold in the call is the callee's, ValidAtReturn). [Ref][Ref]bool, none at entry. Kept
        /// where the method has such a call (_inherits): a save's check reads it there (_saved, made again once
        /// the method's code is all lowered).
        /// </summary>
        private string _called;
        private KLocal _calledAs;
        private bool _inherits;
        private readonly List<KStmt> _ofCalled = new List<KStmt>();
        private readonly List<(KCheck check, System.Func<KExpr> again)> _saved = new List<(KCheck, System.Func<KExpr>)>();

        /// <summary>
        /// What each context tracked at entry ([Ref][Ref]int): an entity one didn't hold then and writes at the
        /// return is the method's to answer for, not its caller's (ValidAtReturn). Kept where the method changes
        /// an entity (_touches) and may run an operation of EF's.
        /// </summary>
        private string _entered;
        private KStmt _enteredAt;
        private bool _touches;
        private readonly List<KStmt> _ofTouched = new List<KStmt>();

        /// <summary>
        /// Those of them it handed to a context: of each context, the entities whose state there an operation of its
        /// own changed (Add, Attach, Update, Remove, an entry's state set), but what a save of its own wrote since.
        /// [Ref][Ref]bool, none at entry. Kept where the method has such an operation (_hands): what is said of it
        /// elsewhere is left out (ValidAtReturn).
        /// </summary>
        private string _handed;
        private KLocal _handedAs;
        private bool _hands;
        private readonly List<KStmt> _ofHanded = new List<KStmt>();

        /// <summary>The concurrency tokens a context read, of each entity and token: [Ref][Ref] of the token's value.</summary>
        private readonly Dictionary<(EfModel.Entity, int), string> _tokenRead = new Dictionary<(EfModel.Entity, int), string>();

        private static readonly KLit Null = KLit.Null;

        private static KExpr I(int v) => KLit.Of(v);

        /// <summary>The tracker's maps, models of the program (Lowering.Ef's EfNotYet calls this first).</summary>
        private void TrackerModels()
        {
            _p.Models[StateMap] = MapOf(StateMap);
            _p.Models[UnsavedMap] = MapOf(UnsavedMap);
            _p.Models[InTxMap] = MapOf(InTxMap);
            _failed = "ef$failed";
            _savedAlone = "ef$savedAlone";
            _stale = "ef$stale";
            _read = "ef$read";
            _p.AddLocal(KLocal.Of(_failed, "[Ref]bool"));
            _p.AddLocal(KLocal.Of(_savedAlone, "[Ref]bool"));
            _p.AddLocal(KLocal.Of(_stale, "[Ref][Ref]bool"));
            _p.AddLocal(KLocal.Of(_read, "[Ref][Ref]bool"));
            if (EntitiesWithInvariants().Any())
            {
                _touched = "ef$touched";
                _touchedAs = KLocal.Of(_touched, "[Ref]bool");
                _touchedAs.Among = new List<string>();
                _p.AddLocal(_touchedAs);
                _handed = "ef$handed";
                _handedAs = KLocal.Of(_handed, "[Ref][Ref]bool");
                _handedAs.Among = new List<string>();
                _entered = "ef$entered";
                _called = "ef$called";
                _calledAs = KLocal.Of(_called, "[Ref][Ref]bool");
                _calledAs.Among = new List<string>();
            }
        }

        /// <summary>At entry: nothing of the method's own record (each, for every context, false).</summary>
        private void TrackerEntry()
        {
            if (_failed == null)
            {
                return;
            }
            void AtEntry(KStmt s)
            {
                _atEntry.Add(s);
                Emit(s);
            }
            foreach (var x in new[] { _failed, _savedAlone })
            {
                AtEntry(KAssign.Of(x, MapLambda("c$", "Ref", KLit.False)));
            }
            foreach (var x in new[] { _stale, _read })
            {
                AtEntry(KAssign.Of(x, MapLambda("c$", "Ref", MapLambda("o$", "Ref", KLit.False))));
            }
            if (_touched != null)
            {
                AtEntry(KAssign.Of(_touched, MapLambda("o$", "Ref", KLit.False)));
                OfHanded(KAssign.Of(_handed, MapLambda("c$", "Ref", MapLambda("o$", "Ref", KLit.False))));
                Emit(_enteredAt = KAssign.Of(_entered, new KVar(StateMap)));
                var none = KAssign.Of(_called, MapLambda("c$", "Ref", MapLambda("o$", "Ref", KLit.False)));
                _ofCalled.Add(none);
                Emit(none);
            }
        }

        private readonly List<KStmt> _atEntry = new List<KStmt>();

        /// <summary>
        /// A method that reads nothing of its record of the tracker has none: the statements that begin the record
        /// are left out (a lemma of arithmetic in a program with a context is proved as in one without).
        /// </summary>
        private void NoRecordUnread()
        {
            if (_failed == null)
            {
                return;
            }
            var record = new[] { _failed, _savedAlone, _stale, _read, _touched, _handed, _entered, _called }.Where(x => x != null).ToHashSet();
            bool Reads(KStmt s) => s is KAssign a && record.Contains(a.Var) || Parts(s.GetType()).Any(f => f.GetValue(s) switch
            {
                KExpr k => VarsIn(k).Any(record.Contains),
                IEnumerable<KExpr> ks => ks.Any(k => VarsIn(k).Any(record.Contains)),
                _ => false,
            });
            if (_p.Blocks.SelectMany(b => b.Stmts).Any(s => !_atEntry.Contains(s) && s != _enteredAt && !_ofHanded.Contains(s) && !_ofCalled.Contains(s) && Reads(s)))
            {
                return;
            }
            foreach (var b in _p.Blocks)
            {
                b.Stmts.RemoveAll(s => _atEntry.Contains(s) || s == _enteredAt || _ofHanded.Contains(s) || _ofCalled.Contains(s));
            }
        }

        /// <summary>Is y this method's to answer for at a save of c: one it changed, or one c held that a call of its changed?</summary>
        private KExpr Owed(KExpr y, KExpr c) => _inherits ? OrElse(Sel(_touched, y), Sel(_called, c, y)) : Sel(_touched, y);

        /// <summary>A statement of the handed record that isn't a handing: there only where the method hands anything.</summary>
        private void OfHanded(KStmt s)
        {
            _ofHanded.Add(s);
            Emit(s);
        }

        /// <summary>
        /// The record's declaration. It holds an object as an entity of a type the change could be of (the written
        /// expression's, the operation's, a callee's), so each member is of one of the types the method's changes
        /// name: its where clause, which holds after a loop too. None once a change is of any type.
        /// </summary>
        private KLocal _touchedAs;

        /// <summary>Is the object of one of these types (true for null: any)? Noted for the record's where clause.</summary>
        private static KExpr OfTypes(KLocal record, KExpr o, IEnumerable<EfModel.Entity> of)
        {
            if (of == null)
            {
                record.Among = null;
                return KLit.True;
            }
            var types = of.Distinct().ToList();
            foreach (var name in types.Select(t => IsaFunction(t.Type)))
            {
                if (record.Among != null && !record.Among.Contains(name))
                {
                    record.Among.Add(name);
                }
            }
            return OrAny(types.Select(t => Isa(o, t)));
        }

        /// <summary>The method changed o, of one of these types; handedTo: by an operation of this context, which it is handed to.</summary>
        private void Touched(KExpr o, IEnumerable<EfModel.Entity> of, KExpr handedTo = null)
        {
            if (_touched == null)
            {
                return;
            }
            _touches = true;
            Emit(KAssign.Of(_touched, Store(_touched, o, OrElse(Sel(_touched, o), OfTypes(_touchedAs, o, of)))));
            if (handedTo != null)
            {
                Hands();
                SetLocal(_handed, handedTo, o, OrElse(Sel(_handed, handedTo, o), OfTypes(_handedAs, o, of)));
            }
        }

        private void TouchedWhere(System.Func<KVar, KExpr> changed, IEnumerable<EfModel.Entity> of, KExpr handedTo = null)
        {
            if (_touched == null)
            {
                return;
            }
            var y = new KVar("y$");
            _touches = true;
            Emit(KAssign.Of(_touched, MapLambda("y$", "Ref", OrElse(Sel(_touched, y), AndAlso(changed(y), OfTypes(_touchedAs, y, of))))));
            if (handedTo != null)
            {
                Hands();
                SetLocal(_handed, handedTo, MapLambda("y$", "Ref", OrElse(Sel(_handed, handedTo, y), AndAlso(changed(y), OfTypes(_handedAs, y, of)))));
            }
        }

        private void Hands()
        {
            if (!_hands)
            {
                _hands = true;
                _p.AddLocal(_handedAs);
            }
        }

        /// <summary>The columns the invariants of entities read: what a row's validity is of.</summary>
        private List<IPropertySymbol> InvariantColumns() =>
            EntitiesWithInvariants().SelectMany(e => DataTypes.Invariants(e.Type)).SelectMany(i => KernelTypes.FieldReads?.Invoke(i.OriginalDefinition) ?? Enumerable.Empty<ISymbol>())
                .OfType<IPropertySymbol>().Where(IsField).Select(x => (IPropertySymbol)x.OriginalDefinition).Distinct<IPropertySymbol>(SymbolEqualityComparer.Default).ToList();

        /// <summary>
        /// Before a call of the program's that may write a column an invariant reads, or run EF's operations: the
        /// columns and what the contexts track as they are, to tell after it which entities it changed, and which
        /// a context came to hold in it.
        /// </summary>
        private (List<(IPropertySymbol column, string was)> columns, string states, string valid, string made)? EntitiesBeforeACall(IMethodSymbol callee, SyntaxNode at)
        {
            if (_touched == null || callee == null || callee.DeclaringSyntaxReferences.Length == 0)
            {
                return null;
            }
            var columns = InvariantColumns();
            // (what an operation of EF's writes of an entity, its model says; an override of the program's it may run is read as code is)
            var (written, all) = KernelTypes.FieldEffectsBut?.Invoke(callee.OriginalDefinition, OfEfAlone, true) ?? (null, true);
            bool writes = all || Dispatched(callee) || (written ?? Enumerable.Empty<ISymbol>()).Any(w => columns.Any(c => SymbolEqualityComparer.Default.Equals(c, w.OriginalDefinition)));
            var byEf = EfEffectsOf(callee);
            bool operates = Dispatched(callee) || byEf.Operates;
            // (by EF's operations: any column an entry's values are set in, a foreign key an operation follows)
            bool set = byEf.SetsColumns || byEf.SetsForeignKeys && KernelTypes.Ef.Entities.Any(e => e.ForeignKeys.Values.Any(k => columns.Any(c => SymbolEqualityComparer.Default.Equals(c, k.OriginalDefinition))));
            writes |= set;
            if (!writes && !operates)
            {
                return null;
            }
            // (where only code that isn't seen may write the columns, a library's or a delegate's, it keeps the valid ones: KeepsValid)
            string valid = null;
            if (_contractOf?.Invoke(callee)?.ModifiesAny == true)
            {
                // (its frame doesn't say which it changes: it has answered for each, ValidAtReturn)
                writes = false;
                valid = _touches || _inherits || _hands ? ValidNow(at) : null;
            }
            else if (all && !Dispatched(callee))
            {
                bool Unseen(IMethodSymbol m) => m.DeclaringSyntaxReferences.Length == 0 && _contractOf?.Invoke(m)?.Header == null;
                var (own, any) = KernelTypes.FieldEffectsBut(callee.OriginalDefinition, Unseen, false);
                if (!any && !set && !own.Any(w => columns.Any(c => SymbolEqualityComparer.Default.Equals(c, w.OriginalDefinition))))
                {
                    writes = false;
                    valid = _touches || _inherits || _hands ? ValidNow(at) : null;
                }
            }
            var kept = new List<(IPropertySymbol, string)>();
            // (the heap before the call: each column is read in it after)
            string heap = null;
            foreach (var column in writes ? columns : new List<IPropertySymbol>())
            {
                _p.AddField(column);
                if (heap == null)
                {
                    heap = LinqMap(HeapType);
                    Emit(KAssign.Of(heap, new KVar(HeapVar)));
                }
                kept.Add((column, heap));
            }
            string states = null;
            if (operates)
            {
                states = LinqMap("[Ref][Ref]int");
                Emit(KAssign.Of(states, new KVar(StateMap)));
            }
            // (an object made in the call is one no context held before it: where none is yet, a field's value says nothing)
            string made = null;
            if (kept.Count > 0)
            {
                made = LinqMap("[Ref]bool");
                Emit(KAssign.Of(made, new KVar("$Alloc")));
            }
            return (kept, states, valid, made);
        }

        /// <summary>
        /// After the call. An entity with a column (one an invariant reads) that differs is this method's to answer
        /// for: at a save of any context, where the callee runs no operation of EF's; of a context that held it
        /// before the call, where it may. One a context didn't hold before the call and writes after it is the
        /// callee's, which proved its invariants where it returned (ValidAtReturn), as each method that may run
        /// EF's operations does: its postcondition, assumed here.
        /// </summary>
        private void EntitiesAfterACall((List<(IPropertySymbol column, string was)> columns, string states, string valid, string made)? before, IMethodSymbol callee, SyntaxNode at)
        {
            if (before is var (columns, states, valid, made))
            {
                // (what EF generates in the call is no change of the callee's: it answers for what it adds, as for a row EF gives)
                columns = columns.Where(x => !OutsideFrame(callee, x.column)).ToList();
                if (valid != null)
                {
                    ValidStill(valid, at);
                }
                // (in one map: each one more is an axiom of its own in every proof of the program)
                var (c, y) = (new KVar("c$"), new KVar("y$"));
                var parts = columns.Select(x => AndAlso(Ne(Sel(FieldMap(x.column), y), Sel(new KOp(FieldIn, new KVar(x.was), new KLit(FieldMap(x.column))), y)), OfTypes(states == null ? _touchedAs : _calledAs, y, KernelTypes.Ef.Entities.Where(e => Inherits(e.Type, x.column.ContainingType))))).ToList();
                if (parts.Count > 0 && states == null)
                {
                    _touches = true;
                    // (of an object there was: where none is, a field's value says nothing)
                    Emit(KAssign.Of(_touched, MapLambda("y$", "Ref", OrElse(Sel(_touched, y), AndAlso(Sel(made, y), OrAny(parts))))));
                }
                else if (parts.Count > 0)
                {
                    if (!_inherits)
                    {
                        _inherits = true;
                        _p.AddLocal(_calledAs);
                    }
                    Emit(KAssign.Of(_called, MapLambda("c$", "Ref", MapLambda("y$", "Ref", OrElse(Sel(_called, c, y), AndAll(new[] { Sel(made, y), LiveAs(Sel(states, c, y)), OrAny(parts) }))))));
                }
                foreach (var e in states == null ? Enumerable.Empty<EfModel.Entity>() : EntitiesWithInvariants())
                {
                    Emit(KSpecStmt.AssumedFree(
                        KQuant.ForAll("c$", "Ref", KQuant.ForAll("y$", "Ref", Implies(
                            AndAll(new[] { Ne(y, Null), Isa(y, e), Not(LiveAs(Sel(states, c, y))), Written(y, c) }),
                            TrustedInvariant(e.Type, y, at)))),
                        at,
                        argumentAt: at));
                }
            }
        }

        /// <summary>
        /// A private method with a list parameter that each of its calls (in its type, on this) passes the rows a tracked
        /// query of the same context gives, awaited there (await q.ToListAsync()), its other arguments values that run
        /// nothing (a parameter, a local, a constant): at entry, its rows are different objects, each tracked by that
        /// context, as nothing runs between the query and the call (#129).
        /// </summary>
        private void TrackedListEntry()
        {
            if (_failed == null || _m.DeclaredAccessibility != Accessibility.Private || _m.MethodKind != MethodKind.Ordinary || _m.IsVirtual || _m.IsAbstract || _m.IsOverride ||
                _m.Parameters.Any(x => x.RefKind != RefKind.None))
            {
                return;
            }
            foreach (var p in _m.Parameters.Where(x => IsList(x.Type) && KernelTypes.Ef.EntityOf(ElementOf(x.Type)) != null))
            {
                TrackedListEntry(p, (INamedTypeSymbol)p.Type);
            }
        }

        private void TrackedListEntry(IParameterSymbol p, INamedTypeSymbol listType)
        {
            ISymbol context = null;
            IOperation contextOp = null;
            int calls = 0;
            foreach (var r in _m.ContainingType.DeclaringSyntaxReferences)
            {
                var node = r.GetSyntax();
                var model = _model.Compilation.ModelOf(node.SyntaxTree);
                if (node.DescendantNodes().OfType<Microsoft.CodeAnalysis.CSharp.Syntax.AssignmentExpressionSyntax>().Any(a => SymbolEqualityComparer.Default.Equals(model.GetSymbolInfo(a.Left).Symbol, p)))
                {
                    return;
                }
                foreach (var name in node.DescendantNodes().OfType<Microsoft.CodeAnalysis.CSharp.Syntax.SimpleNameSyntax>().Where(n => n.Identifier.Text == _m.Name))
                {
                    if (!SymbolEqualityComparer.Default.Equals(model.GetSymbolInfo(name).Symbol?.OriginalDefinition, _m.OriginalDefinition))
                    {
                        continue;
                    }
                    var at = name.Parent is Microsoft.CodeAnalysis.CSharp.Syntax.MemberAccessExpressionSyntax ma && ma.Name == name ? ma.Parent : name.Parent;
                    if (at is not Microsoft.CodeAnalysis.CSharp.Syntax.InvocationExpressionSyntax || model.GetOperation(at) is not IInvocationOperation call ||
                        !(call.Instance is null or IInstanceReferenceOperation) ||
                        call.Arguments.FirstOrDefault(a => SymbolEqualityComparer.Default.Equals(a.Parameter?.OriginalDefinition, p.OriginalDefinition)) is not { ArgumentKind: ArgumentKind.Explicit } arg ||
                        call.Arguments.Any(a => a != arg && !(Unconverted(a.Value) is IParameterReferenceOperation or ILocalReferenceOperation or IFieldReferenceOperation { Instance: null or IInstanceReferenceOperation } ||
                                                              a.Value.ConstantValue.HasValue)) ||
                        Unconverted(arg.Value) is not IAwaitOperation { Operation: IInvocationOperation to } || to.TargetMethod.Name is not ("ToListAsync" or "ToArrayAsync") ||
                        !IsEfMethod(to.TargetMethod) || DatabaseRootIn(to, out bool noTracking, null) == null || noTracking ||
                        QueryContext(to) is not (ISymbol c, IOperation cop) || context != null && !SymbolEqualityComparer.Default.Equals(context, c))
                    {
                        return;
                    }
                    context = c;
                    contextOp = cop;
                    calls++;
                }
            }
            // (a primary constructor's parameter its type's code doesn't assign: the same context here)
            if (calls == 0 || context is IParameterSymbol && _m.ContainingType.DeclaringSyntaxReferences.Any(r =>
                    r.GetSyntax().DescendantNodes().OfType<Microsoft.CodeAnalysis.CSharp.Syntax.AssignmentExpressionSyntax>()
                     .Any(a => SymbolEqualityComparer.Default.Equals(_model.Compilation.ModelOf(r.SyntaxTree).GetSymbolInfo(a.Left).Symbol, context))))
            {
                return;
            }
            foreach (var m in ModelsOf(listType))
            {
                _p.Models[m.Name] = m;
            }
            var list = new KVar(Local(p));
            var n = Sel(SizeMap, list);
            var ctx = Spec(contextOp, null);
            var i = Atom();
            var j = Atom();
            ShapeFact(Over(KLit.Zero, n, i, AndAlso(Ne(State(ctx, ListItem(listType, list, i)), I(EfDetached)),
                Over(KLit.Zero, i, j, Ne(ListItem(listType, list, j), ListItem(listType, list, i))))), _decl);
        }

        /// <summary>The context a query's table is read through, where it is this object's (a field, or a primary constructor's parameter).</summary>
        private static (ISymbol, IOperation)? QueryContext(IInvocationOperation q)
        {
            IOperation op = q;
            for (int depth = 0; depth < 64 && op is IInvocationOperation c; depth++)
            {
                if (c.TargetMethod.Name == "Set" && DbSetEntity(c.Type) != null)
                {
                    op = c.Instance;
                    break;
                }
                op = Unconverted(c.Instance ?? c.Arguments.OrderBy(a => a.Parameter.Ordinal).FirstOrDefault()?.Value);
                if (op is IPropertyReferenceOperation pr && DbSetEntity(pr.Type) != null)
                {
                    op = pr.Instance;
                    break;
                }
            }
            return Unconverted(op) switch
            {
                IParameterReferenceOperation { Parameter.ContainingSymbol: IMethodSymbol { MethodKind: MethodKind.Constructor } } pp => (pp.Parameter, pp),
                IFieldReferenceOperation { Instance: IInstanceReferenceOperation, Field.IsReadOnly: true } fr => (fr.Field, fr),
                _ => null,
            };
        }

        private string TokenRead(EfModel.Entity e, int j)
        {
            if (_tokenRead.TryGetValue((e, j), out var name))
            {
                return name;
            }
            name = "ef$token" + _tokenRead.Count;
            _p.AddLocal(KLocal.Of(name, "[Ref][Ref]" + TypeOf(e.Tokens[j].Type)));
            _tokenRead[(e, j)] = name;
            return name;
        }

        // ------------------------------------------------------------------ the maps

        private static KExpr States(KExpr c) => Sel(StateMap, c);
        private static KExpr State(KExpr c, KExpr o) => Sel(StateMap, c, o);
        private void SetStates(KExpr c, KExpr row) => Emit(KRow.Of(StateMap, c, row));
        private void SetStatesWhole(KExpr all) => Emit(KRow.Of(StateMap, null, all));
        private static KExpr Unsaved(KExpr c) => Sel(UnsavedMap, c);
        private void SetUnsaved(KExpr c, KExpr v) => Emit(KRow.Of(UnsavedMap, c, v));
        private static KExpr InTx(KExpr c) => Sel(InTxMap, c);
        private void SetInTx(KExpr c, KExpr v) => Emit(KRow.Of(InTxMap, c, v));
        private KExpr Failed(KExpr c) => Sel(_failed, c);
        private void SetLocal(string map, KExpr c, KExpr v) => Emit(KAssign.Of(map, Store(map, c, v)));
        private void SetLocal(string map, KExpr c, KExpr o, KExpr v) =>
            Emit(KAssign.Of(map, Store(map, c, Store(Sel(map, c), o, v))));

        /// <summary>An object of the entity's type (or one derived from it): null is none.</summary>
        private static KExpr Isa(KExpr o, EfModel.Entity e) => new KOp(IsaFunction(e.Type), o);

        /// <summary>What a reference of the entity's type may be: null, or an object of it.</summary>
        private static KExpr OfType(KExpr o, EfModel.Entity e) => OrElse(Eq(o, KLit.Null), Isa(o, e));

        public static string IsaFunction(ITypeSymbol t) => "$isa." + Ident(t.OriginalDefinition.ToDisplayString());


        /// <summary>
        /// Two entities' values of a key (the key, or an alternate key) are the same, as EF's identity map compares
        /// them: each property by its type's equality (a string's content, a record struct's fields).
        /// </summary>
        private KExpr KeyColumnsEqual(List<IPropertySymbol> key, KExpr a, KExpr b)
        {
            foreach (var p in key)
            {
                _p.AddField(p.OriginalDefinition);
            }
            return AndAll(key.Select(p => ValuesEqual(Column(p, a), Column(p, b), p.Type, _decl, 0) ?? Eq(Column(p, a), Column(p, b))));
        }

        /// <summary>A key whose properties are fields of types whose equality the kernel has: two entities' values of it compare.</summary>
        private bool Compared(List<IPropertySymbol> key) => key.All(p => IsField(p) && ValuesEqual(Null, Null, p.Type, _decl, 0) != null);

        /// <summary>
        /// A key's property EF gives a value when an entity is added with it left at its type's default: as EF's model
        /// says; where that wasn't read, a single integer key, EF's convention.
        /// </summary>
        private static bool Generated(EfModel.Entity e, IPropertySymbol p) =>
            e.Generated != null ? e.Generated.Contains(p.OriginalDefinition)
            : e.Key.Count == 1 && IsIntegral(p.Type) && SymbolEqualityComparer.Default.Equals(e.Key[0].OriginalDefinition, p.OriginalDefinition);

        /// <summary>A generated property not set: at its type's default, which EF takes for no value.</summary>
        private KExpr NotSet(IPropertySymbol p, KExpr value) => IsDefault(value, p.Type);

        /// <summary>
        /// A value is its type's default: a class's or a nullable value's is null, whatever its Equals compares; a
        /// struct's, each part's own. Mathematics: it reads no object, so a map or a quantifier may hold it.
        /// </summary>
        private KExpr IsDefault(KExpr value, ITypeSymbol t)
        {
            if (t.IsReferenceType || IsNullableValue(t))
            {
                return Eq(value, Default(t));
            }
            if (t is INamedTypeSymbol n && !IsTuple(n) && IsStruct(n) && (n.IsRecord || ValueIsEquality(n)) && !OwnEquals(n))
            {
                return AndAll(PartsOf(n).Select((part, k) => IsDefault(TupleItem(value, n, k), part)));
            }
            return ValuesEqual(value, Default(t), t, _decl, 0) ?? KLit.False;
        }

        /// <summary>A key (the key, or an alternate key) still to be generated: a property of it that EF generates isn't set.</summary>
        private KExpr KeyUnset(EfModel.Entity e, List<IPropertySymbol> key, KExpr o) =>
            OrAny(key.Where(p => Generated(e, p) && IsField(p)).Select(p => NotSet(p, Column(p, o))));

        /// <summary>The key still to be generated: EF takes the entity for a new one (Attach and Update add it).</summary>
        private KExpr KeyUnset(EfModel.Entity e, KExpr o) => KeyUnset(e, e.Key, o);

        /// <summary>No other instance of the type with o's value of this key is tracked by the context.</summary>
        private KExpr NoOtherWithKey(KExpr c, KExpr o, EfModel.Entity e, List<IPropertySymbol> key)
        {
            if (!Compared(key))
            {
                return KLit.False;
            }
            var y = new KVar("y$");
            var clash = AndAll(new KExpr[] { Ne(State(c, y), I(EfDetached)), Ne(y, o), Isa(y, e), KeyColumnsEqual(key, y, o) });
            return KQuant.ForAll("y$", "Ref", Not(clash));
        }

        /// <summary>
        /// The context tracks no other instance of the type with a key of o's, the key or an alternate key: EF keeps an
        /// identity map for each. A key still to be generated meets none: an alternate key's is generated where EF
        /// starts tracking the entity, the key's where it adds it (Add; Attach and Update, of one whose key isn't set).
        /// </summary>
        private KExpr NoOtherWithAKey(KExpr c, KExpr o, EfModel.Entity e, bool generated) =>
            AndAll(e.Keys.Select(key => generated || key != e.Key ? OrElse(KeyUnset(e, key, o), NoOtherWithKey(c, o, e, key)) : NoOtherWithKey(c, o, e, key)));

        /// <summary>"The same key", in a message: of an entity with alternate keys, which its keys are, as a clash of any throws.</summary>
        private static string SameKey(EfModel.Entity e) =>
            e.Alternate.Count == 0 ? "the same key" : $"the same key ({string.Join(" or ", e.Keys.Select(k => string.Join(", ", k.Select(p => p.Name))).Distinct())})";

        /// <summary>The entity types an entity's graph may hold: its own, and those its navigations lead to, at any depth.</summary>
        private static List<EfModel.Entity> Graph(EfModel.Entity e)
        {
            var seen = new List<EfModel.Entity> { e };
            for (int i = 0; i < seen.Count; i++)
            {
                foreach (var nav in seen[i].References.Concat(seen[i].Collections))
                {
                    var to = KernelTypes.Ef.EntityOf(nav.Type) ?? KernelTypes.Ef.EntityOf(nav.Type is IArrayTypeSymbol a ? a.ElementType : (nav.Type as INamedTypeSymbol)?.TypeArguments.FirstOrDefault());
                    if (to != null && !seen.Contains(to))
                    {
                        seen.Add(to);
                    }
                }
            }
            return seen;
        }

        /// <summary>
        /// A map an operation of EF's writes, of objects the program had, as its model says and no frame is asked
        /// of: what contexts track, and the columns the database gives a row saved (generated keys, row versions).
        /// </summary>
        public static bool WrittenByEf(string map) =>
            KernelTypes.MapOf(map) is { Kind: MapKind.Tracker } ||
            KernelTypes.Ef != null && GivenByTheDatabase.GetValue(KernelTypes.Ef, model => new HashSet<string>(
                model.Entities.SelectMany(e => GeneratedProperties(e).Concat(e.RowVersions.Where(IsField))).Select(p => FieldMap(p.OriginalDefinition)), System.StringComparer.Ordinal)).Contains(map);

        /// <summary>The maps of the columns the database gives a row saved, of a model: read from it once (it is asked of every map of every procedure printed).</summary>
        private static readonly System.Runtime.CompilerServices.ConditionalWeakTable<EfModel, HashSet<string>> GivenByTheDatabase =
            new System.Runtime.CompilerServices.ConditionalWeakTable<EfModel, HashSet<string>>();

        /// <summary>The properties of an entity's keys that EF generates, each once (as the entity has them: of its type, where its class is generic).</summary>
        private static IEnumerable<IPropertySymbol> GeneratedProperties(EfModel.Entity e) =>
            e.Keys.SelectMany(k => k).Where(p => Generated(e, p) && IsField(p)).GroupBy(p => p.OriginalDefinition, SymbolEqualityComparer.Default).Select(g => g.First());

        /// <summary>The generated properties an invariant reads, but a foreign key's, which fix-up sets too: its field, and that y's isn't set.</summary>
        private IEnumerable<(string field, KExpr unset)> GeneratedColumns(KExpr y)
        {
            var read = InvariantColumns();
            bool In(IEnumerable<IPropertySymbol> set, IPropertySymbol p) => set.Any(x => SymbolEqualityComparer.Default.Equals(x.OriginalDefinition, p.OriginalDefinition));
            return KernelTypes.Ef.Entities.SelectMany(GeneratedProperties).Where(p => In(read, p) && !KernelTypes.Ef.Entities.Any(e => In(e.ForeignKeys.Values, p)))
                .GroupBy(p => FieldMap(p.OriginalDefinition)).Select(g => (g.Key, NotSet(g.First(), ColumnOf(g.First(), y)))).ToList();
        }

        /// <summary>
        /// A column no callee's code changes, of an entity there was: none that has it can be one of the callee's frame, by
        /// the types the frame names. (EF may give it a value there, where it is a generated one that isn't set.)
        /// </summary>
        private bool OutsideFrame(IMethodSymbol callee, IPropertySymbol column)
        {
            var c = _contractOf?.Invoke(callee);
            var its = KernelTypes.Ef.Entities.Where(e => Inherits(e.Type, column.ContainingType)).Select(e => e.Type).ToList();
            return c != null && (c.Modifies != null ? !c.Modifies.DescendantsAndSelf().Any(MayBeOne) : c.Default == FrameDefault.Nothing) &&
                (!WrittenByEf(FieldMap(column)) || GeneratedColumns(Null).Any(g => g.field == FieldMap(column)));

            bool MayBeOne(IOperation o)
            {
                if (o is IConversionOperation { IsImplicit: true })
                {
                    return false;
                }
                if (SpecSymbols.IsObjSet(o.Type))
                {
                    // (one ObjSet's own members make is of the objects given them, which are here too)
                    var member = o is IInvocationOperation i ? i.TargetMethod : o is IMemberReferenceOperation r ? r.Member : null;
                    return member != null && !SpecSymbols.IsObjSet(member.ContainingType) || member is IMethodSymbol { TypeArguments: [var every] } && OfType(every);
                }
                return OfType(o.Type);
            }
            bool OfType(ITypeSymbol t) => t is { IsReferenceType: true } or ITypeParameterSymbol &&
                (t is ITypeParameterSymbol || t is IArrayTypeSymbol a && OfType(a.ElementType) || t is INamedTypeSymbol n && n.TypeArguments.Any(OfType) ||
                 its.Any(e => Inherits(e, t) || Inherits(t, e) || e.AllInterfaces.Any(i => SymbolEqualityComparer.Default.Equals(i.OriginalDefinition, t.OriginalDefinition))));
        }

        /// <summary>
        /// EF gives the generated properties of the entities it starts tracking their values. One not set (at its
        /// type's default) holds a value not known from here on: the default still, where EF keeps a temporary value
        /// to itself until the database gives the real one, or the one a generator made. An alternate key's is given
        /// where the entity was not tracked and now is; the key's, where the entity is now added.
        /// </summary>
        private void Generate(KExpr c, string before, IEnumerable<EfModel.Entity> entities, SyntaxNode at)
        {
            var y = new KVar("y$");
            var was = Sel(new KVar(before), y);
            foreach (var e in entities)
            {
                foreach (var p in GeneratedProperties(e))
                {
                    var map = FieldMap(p.OriginalDefinition);
                    _p.AddField(p.OriginalDefinition);
                    bool ofKey = e.Key.Any(k => SymbolEqualityComparer.Default.Equals(k.OriginalDefinition, p.OriginalDefinition));
                    var given = ofKey ? AndAlso(Eq(State(c, y), I(Added)), Ne(was, I(Added))) : AndAlso(Eq(was, I(EfDetached)), Ne(State(c, y), I(EfDetached)));
                    var value = new KVar(ValueMap(p.Type));
                    GeneratedGuids(p, value, at);
                    Emit(KRow.Of(map, null, MapLambda("y$", "Ref", Ite(AndAlso(AndAlso(HasColumn(p, y), given), NotSet(p, ColumnOf(p, y))), ToHold(p, Sel(value, y)), Sel(map, y)))));
                }
            }
        }

        /// <summary>The Guids EF or the database generates are Guids there are: none a later Guid.NewGuid gives.</summary>
        private void GeneratedGuids(IPropertySymbol p, KVar value, SyntaxNode at)
        {
            if (KernelTypes.FreshGuids && GuidsThere(Null, p.Type).Any())
            {
                Emit(KSpecStmt.AssumedFree(KQuant.ForAll("y$", "Ref", AndAll(GuidsThere(Sel(value, new KVar("y$")), p.Type))), at, argumentAt: at));
            }
        }

        /// <summary>
        /// What a state map says is tracked is allocated (the tracker's part of a well-formed heap, stated where the
        /// program makes new Guids: a new Guid is the key of nothing a context tracks).
        /// </summary>
        private void TracksAllocated(KExpr states, SyntaxNode at)
        {
            if (KernelTypes.FreshGuids)
            {
                var y = new KVar("y$");
                Emit(KSpecStmt.AssumedFree(KQuant.ForAll("y$", "Ref", Implies(Ne(Sel(states, y), I(EfDetached)), Sel(AllocMap, y))), at, argumentAt: at));
            }
        }

        /// <summary>The columns of an entity whose values hold Guids.</summary>
        private static IEnumerable<IPropertySymbol> GuidColumns(EfModel.Entity e) =>
            EfModel.PropertiesOf(e.Type).Where(p => IsField(p) && GuidsThere(KLit.Null, p.Type).Any());

        /// <summary>
        /// An entity the database gives (or null) is allocated from here on, the context's own or one made now, and the
        /// Guids in its columns are Guids there are: stated where the program makes new Guids.
        /// </summary>
        private void EntityThere(KExpr o, EfModel.Entity e)
        {
            if (!KernelTypes.FreshGuids)
            {
                return;
            }
            _p.AddModifies(AllocMap);
            _p.AddAnyWrite(AllocMap);
            var r = new KVar("r$");
            Emit(KRow.Of(AllocMap, null, MapLambda("r$", "Ref", OrElse(Sel(AllocMap, r), AndAlso(Ne(o, KLit.Null), Eq(r, o))))));
            foreach (var p in GuidColumns(e))
            {
                _p.AddField(p.OriginalDefinition);
                Emit(KAssume.Of(OrElse(Eq(o, KLit.Null), AndAll(GuidsThere(ColumnOf(p, o), p.Type))), Why.Library));
            }
        }

        /// <summary>What the context tracks, as it is now, kept for after a change of it.</summary>
        private string StatesNow(KExpr c)
        {
            var before = LinqMap("[Ref]int");
            Emit(KAssign.Of(before, States(c)));
            return before;
        }

        /// <summary>What o's navigations hold: nothing (each reference null, each collection null or empty)?</summary>
        private KExpr NavigationsEmpty(KExpr o, EfModel.Entity e)
        {
            var parts = new List<KExpr>();
            foreach (var p in e.References)
            {
                if (!IsField(p))
                {
                    return KLit.False;
                }
                _p.AddField(p.OriginalDefinition);
                parts.Add(Eq(Column(p, o), Null));
            }
            foreach (var p in e.Collections)
            {
                if (!IsField(p))
                {
                    return KLit.False;
                }
                _p.AddField(p.OriginalDefinition);
                var l = Column(p, o);
                if (IsList(p.Type))
                {
                    foreach (var m in ModelsOf((INamedTypeSymbol)p.Type))
                    {
                        _p.Models[m.Name] = m;
                    }
                    parts.Add(OrElse(Eq(l, Null), Eq(Sel(SizeMap, l), KLit.Zero)));
                }
                else
                {
                    parts.Add(Eq(l, Null));
                }
            }
            return AndAll(parts);
        }

        private void TrackerCheck(KExpr cond, string id, SyntaxNode at, string message) =>
            Emit(KCheck.Of(cond, id, at, message));

        /// <summary>A context SaveChanges failed on, or whose transaction rolled back, is done with (CSV1033).</summary>
        private void UsableContext(KExpr c, SyntaxNode at) =>
            TrackerCheck(Not(Failed(c)), "CSV1033", at,
                $"'{at}' uses a context after a failed SaveChanges or a rolled back transaction: what it tracks is no longer what the database holds. Use a new context");

        /// <summary>Where it may throw: the way it does (with what <paramref name="thrown"/> sets), then the way it doesn't.</summary>
        private void MayThrow(System.Action thrown = null, System.Action notThrown = null)
        {
            if (_cfgBlock != null && ThrowTarget(_cfgBlock.EnclosingRegion) is string target)
            {
                thrown?.Invoke();
                Emit(new KFork
                {
                    Overflow = KLit.False,
                    Target = target,
                    Exception = null,
                });
            }
            notThrown?.Invoke();
        }

        /// <summary>A context just made (new, or from an IDbContextFactory): it tracks nothing, and has nothing open.</summary>
        private void NewContext(KExpr c)
        {
            if (_failed == null)
            {
                return;
            }
            SetStates(c, MapLambda("o$", "Ref", I(EfDetached)));
            Emit(KAssign.Of(_stale, Store(_stale, c, MapLambda("o$", "Ref", KLit.False))));
            SetUnsaved(c, KLit.False);
            SetInTx(c, KLit.False);
            SetLocal(_failed, c, KLit.False);
        }

        // ------------------------------------------------------------------ the operations

        /// <summary>The value of an operand, in a temporary: read once.</summary>
        private KExpr Once(IOperation op, ITypeSymbol type = null)
        {
            var v = Expr(op);
            if (v is KVar || v is KLit)
            {
                return v;
            }
            var t = Declare("t$" + _temps++, type ?? op.Type);
            Emit(KAssign.Of(t, v));
            return new KVar(t);
        }

        private void NotNullHere(KExpr v, IOperation op, SyntaxNode at) =>
            Emit(KCheck.Of(Ne(v, Null), "CSV1013", op.Syntax, $"'{op.Syntax}' might be null in '{at}'"));

        /// <summary>A set kept in a local nothing assigns after, of a context that is the same one wherever it is read: that set; else the operation.</summary>
        private static IOperation SetKept(IOperation op)
        {
            if (op is not ILocalReferenceOperation local || Initializer(local) is not { } value)
            {
                return op;
            }
            var set = Unconverted(value);
            var context = set is IPropertyReferenceOperation p ? p.Instance : set is IInvocationOperation { TargetMethod.Name: "Set" } call ? call.Instance : null;
            if (context == null || !KernelTypes.Ef.IsContextType(context.Type))
            {
                return op;
            }
            bool same = Unconverted(context) switch
            {
                IInstanceReferenceOperation => true,
                // (a parameter or a local nothing writes after)
                IParameterReferenceOperation { Parameter: { RefKind: RefKind.None } handed } => NeverWrittenIn(handed.ContainingSymbol.DeclaringSyntaxReferences.FirstOrDefault()?.GetSyntax(), handed),
                ILocalReferenceOperation l => Initializer(l) != null,
                _ => SteadyContext(context) != null,
            };
            return same ? set : op;
        }

        /// <summary>The context of Set&lt;T&gt;() of a type parameter, a set of an entity not known here; null for any other.</summary>
        private static IOperation AnySet(IOperation op) =>
            op is IInvocationOperation { TargetMethod: { Name: "Set", TypeArguments: [var any] }, Arguments.Length: 0, Instance: { } context } && IsRefParameter(any) &&
            KernelTypes.Ef.IsContextType(context.Type) ? context : null;

        /// <summary>The context a receiver stands for (a context, or a DbSet of one), with the DbSet's entity.</summary>
        private KExpr ContextOf(IOperation receiver, out EfModel.Entity setEntity)
        {
            setEntity = null;
            if (receiver == null)
            {
                return null;
            }
            receiver = Unconverted(receiver);
            if (KernelTypes.Ef.IsContextType(receiver.Type))
            {
                var c = Once(receiver);
                NotNullHere(c, receiver, receiver.Syntax.Parent ?? receiver.Syntax);
                return c;
            }
            receiver = SetKept(receiver);
            // (the set of a type parameter: of an entity not known here)
            if (AnySet(receiver) is { } context)
            {
                var c = Once(context);
                NotNullHere(c, context, receiver.Syntax);
                return c;
            }
            if (TableOf(receiver) is DbTable t && !t.NoTracking && !t.IgnoreFilters && (receiver is IPropertyReferenceOperation || receiver is IInvocationOperation { TargetMethod.Name: "Set" }))
            {
                setEntity = t.Entity;
                var c = Once(((receiver as IPropertyReferenceOperation)?.Instance ?? ((IInvocationOperation)receiver).Instance), null);
                NotNullHere(c, (receiver as IPropertyReferenceOperation)?.Instance ?? ((IInvocationOperation)receiver).Instance, receiver.Syntax);
                return c;
            }
            return null;
        }

        private static string Plain(IMethodSymbol m) => m.Name.EndsWith("Async") ? m.Name.Substring(0, m.Name.Length - "Async".Length) : m.Name;

        /// <summary>
        /// The tracker's operations (Lowering.Ef's EfTrackerOp says which are read here): its value, or null for a call
        /// that isn't one. An ...Async one is read where it's awaited (<paramref name="awaited"/>), after other code ran.
        /// </summary>
        private (bool handled, KExpr value) TrackerCall(IInvocationOperation inv, bool awaited = false)
        {
            var (handled, value) = TrackerOperation(inv, awaited);
            // (an entity it gives: an instance of its class, as one read from a field is)
            var given = inv.Type is INamedTypeSymbol { Arity: 1, Name: "Task" or "ValueTask" } task ? task.TypeArguments[0] : inv.Type;
            return (handled, value != null && (awaited || ReferenceEquals(given, inv.Type)) && KernelTypes.Ef?.EntityOf(given) != null ? Read(value, given) : value);
        }

        private (bool handled, KExpr value) TrackerOperation(IInvocationOperation inv, bool awaited)
        {
            if (_failed == null || KernelTypes.Ef == null)
            {
                return (false, null);
            }
            var m = inv.TargetMethod;
            // (an ...Async one not awaited where it's called: what it does, and its task; CSV1036
            // is its static check's)
            if (m.Name.EndsWith("Async") && !awaited)
            {
                var (h, _) = TrackerCall(inv, awaited: true);
                if (!h)
                {
                    return (false, null);
                }
                // (a ValueTask is a value, of which nothing is known)
                if (inv.Type.IsValueType)
                {
                    return (true, Unknown(inv.Type));
                }
                var task = "t$" + _temps++;
                _p.AddLocal(KLocal.Of(task, "Ref"));
                Emit(KHavoc.Of(task));
                Emit(KAssume.Of(Ne(new KVar(task), Null), Why.Library));
                return (true, new KVar(task));
            }
            var name = Plain(m);
            var at = inv.Syntax;

            var args = inv.Arguments.OrderBy(a => a.Parameter.Ordinal).Where(a => !IsToken(a.Parameter.Type)).ToList();
            if (name is "ExecuteUpdate" or "ExecuteDelete" && IsEfMethod(m))
            {
                return (true, BulkUpdate(inv, args));
            }
            var receiver = TrackerReceiverOf(inv.Instance);
            // (a context disposed, by using or await using: it tracks nothing from here on, and writes nothing)
            if (name == "Dispose" && args.Count == 0 && receiver != null && KernelTypes.Ef.IsContextType(receiver.Type))
            {
                SetStates(Once(receiver), MapLambda("o$", "Ref", I(EfDetached)));
                return (true, null);
            }
            // (an entry: Entry(o).Reload())
            if (name == "Reload" && inv.Instance != null && IsEntryType(inv.Instance.Type) && !IsPropertyEntry(inv.Instance.Type))
            {
                var (ec0, eo0, ee) = EntryParts(inv.Instance, null, spec: false);
                if (ee == null)
                {
                    throw new NotTranslated("EF's Reload of an entry of what isn't an entity");
                }
                var ec = RefOnce(ec0);
                var eo = RefOnce(eo0);
                UsableContext(ec, at);
                foreach (var p in EfModel.PropertiesOf(ee.Type).Where(IsField))
                {
                    _p.AddField(p.OriginalDefinition);
                    // (the row's value: of the column's type, not null where the column isn't nullable)
                    var v = Unknown(null, p.Type, notNull: ee.NotNullColumn(p));
                    Emit(new KFieldStore
                    {
                        Field = p.OriginalDefinition,
                        Instance = eo,
                        Value = ToHold(p, v),
                        At = at,
                        InstanceAt = at,
                    });
                }
                RowValid(eo, ee, KLit.True, at);
                Relinked(ec, eo, ee, at);
                SetLocal(_stale, ec, eo, KLit.False);
                SetStates(ec, Store(States(ec), eo, I(Unchanged)));
                MayThrow();
                return (true, null);
            }
            if (name == "Load" && ReferenceLoaded(inv) is { } reference)
            {
                LoadReference(reference, at);
                return (true, null);
            }
            if (name == "Load" && NavigationLoaded(inv) is { } navigation)
            {
                LoadNavigation(navigation, at);
                return (true, null);
            }
            // (the values in a new object of the entity's class, which nothing tracks)
            if (name == "ToObject" && EntryValues(inv.Instance) is var (valuesOf, _))
            {
                var (vc, vo) = EntryPartsOfValues(inv.Instance, valuesOf);
                var of = RefOnce(vo);
                UsableContext(RefOnce(vc), at);
                var made = LibraryObject();
                Emit(KAssume.Of(AndAll(new KExpr[] { Sel(AllocMap, made), new KOp("sub", new KOp("dtype", made), new KOp("dtype", of)), Ne(made, of) }), Why.Library));
                ShapeFact(KQuant.ForAll("c$", "Ref", Eq(State(new KVar("c$"), made), I(EfDetached))), at);
                MayThrow();
                return (true, made);
            }
            if (name == "SetValues" && EntryValues(inv.Instance) != null)
            {
                SetValues(inv);
                return (true, null);
            }
            // (Database: BeginTransaction; ChangeTracker: Clear)
            if (receiver is IPropertyReferenceOperation { Property.Name: "Database" or "ChangeTracker" } facade && facade.Instance != null && KernelTypes.Ef.IsContextType(facade.Instance.Type))
            {
                var c = Once(facade.Instance);
                NotNullHere(c, facade.Instance, at);
                if (facade.Property.Name == "Database" && name == "BeginTransaction" && args.Count == 0)
                {
                    UsableContext(c, at);
                    TrackerCheck(Not(InTx(c)), "CSV1035", at,
                        $"'{at}' begins a transaction where one may be open already, and EF throws: join it (if Database.CurrentTransaction is not null, use it)");
                    MayThrow();
                    SetInTx(c, KLit.True);
                    return (true, FreshRef(m.ReturnType is INamedTypeSymbol { Name: "Task", Arity: 1 } tt ? tt.TypeArguments[0] : m.ReturnType));
                }
                if (facade.Property.Name == "ChangeTracker" && name == "Clear" && args.Count == 0)
                {
                    SetStates(c, MapLambda("o$", "Ref", I(EfDetached)));
                    Emit(KAssign.Of(_stale, Store(_stale, c, MapLambda("o$", "Ref", KLit.False))));
                    SetUnsaved(c, KLit.False);
                    return (true, null);
                }
                return (false, null);
            }
            // (a factory's new context: it tracks nothing, and has nothing open)
            if (name == "CreateDbContext" && receiver != null && IsEfFactory(receiver.Type) && args.Count == 0)
            {
                var f = Expr(receiver);
                NotNullHere(f, receiver, at);
                var ctxType = ((INamedTypeSymbol)receiver.Type).TypeArguments[0];
                var made = Declare("t$" + _temps++, ctxType);
                Emit(KHavoc.Of(made));
                Emit(KAssume.Of(Ne(new KVar(made), Null), Why.Library));
                NewContext(new KVar(made));
                MayThrow();
                return (true, new KVar(made));
            }
            // (a transaction: Commit, Rollback, Dispose)
            if (receiver is ILocalReferenceOperation txl && IsTransactionType(txl.Type) && TransactionContext(txl.Local) is IOperation txc)
            {
                var tx = Expr(receiver);
                NotNullHere(tx, receiver, at);
                var c = Once(txc);
                switch (name)
                {
                    case "Commit" when args.Count == 0:
                    {
                        TrackerCheck(Not(Unsaved(c)), "CSV1035", at, $"'{at}' commits with changes the context hasn't saved: they aren't in the transaction. SaveChanges first");
                        var was = Declare("t$" + _temps++, KernelTypes.Compilation.GetSpecialType(SpecialType.System_Boolean));
                        Emit(KAssign.Of(was, Failed(c)));
                        MayThrow(() =>
                        {
                            SetLocal(_failed, c, KLit.True);
                            SetInTx(c, KLit.False);
                        },
                                 () =>
                                 {
                                     SetLocal(_failed, c, new KVar(was));
                                     SetInTx(c, KLit.False);
                                 });
                        return (true, null);
                    }
                    case "Rollback" when args.Count == 0:
                    case "Dispose" when args.Count == 0:
                        // (a rollback, or a dispose of one not committed: the database as before, the tracker not)
                        SetLocal(_failed, c, OrElse(Failed(c), InTx(c)));
                        SetInTx(c, KLit.False);
                        return (true, null);
                }
                return (false, null);
            }
            if (receiver != null && IsTransactionType(receiver.Type) && args.Count == 0 && name is "Commit" or "Rollback" or "Dispose")
            {
                EndTransaction(name, receiver, at);
                return (true, null);
            }
            var ctx = ContextOf(receiver, out var setEntity);
            if (ctx == null)
            {
                return (false, null);
            }
            switch (name)
            {
                case "Add" or "Attach" or "Update" or "Remove" when args.Count == 1:
                {
                    var arg = args[0].Value;
                    var e = KernelTypes.Ef.EntityOf(arg.Type is ITypeParameterSymbol ? m.TypeArguments.FirstOrDefault() ?? arg.Type : Unconverted(arg).Type) ?? setEntity;
                    if (e == null && !IsRefParameter(Unconverted(arg).Type) && !IsRefParameter(arg.Type))
                    {
                        throw new NotTranslated("EF's " + m.Name + " of what isn't an entity");
                    }
                    var o = Once(IsRefParameter(arg.Type) ? arg : Unconverted(arg));
                    NotNullHere(o, arg, at);
                    if (e == null)
                    {
                        TrackAny(name, ctx, o, at);
                    }
                    else
                    {
                        Track(name, ctx, o, e, at);
                    }
                    // (what it gives, where it is used: the entity's entry)
                    return (true, Discarded(inv) ? null : new KOp("$entry", ctx, o));
                }
                // (AddRange(xs), AddRangeAsync(xs): Add of each element of a sequence the kernel reads, in order)
                case "AddRange" when args.Count == 1 && !(args[0].Parameter.IsParams && Unconverted(args[0].Value) is IArrayCreationOperation):
                {
                    var given = Unconverted(args[0].Value);
                    var e = setEntity ?? KernelTypes.Ef.EntityOf(ElementOf(given.Type));
                    if (e == null)
                    {
                        throw new NotTranslated("EF's " + m.Name + " of what isn't an entity");
                    }
                    AddEach(ctx, Sequence(given), e, at);
                    return (true, null);
                }
                case "RemoveRange" when args.Count == 1 && !(args[0].Parameter.IsParams && Unconverted(args[0].Value) is IArrayCreationOperation):
                {
                    var given = Unconverted(args[0].Value);
                    var e = setEntity ?? KernelTypes.Ef.EntityOf(ElementOf(given.Type)) ?? throw new NotTranslated("EF's " + m.Name + " of what isn't an entity");
                    RemoveEach(ctx, Sequence(given), e, at);
                    return (true, null);
                }
                // (each of those written out)
                case "AddRange" or "RemoveRange" when args.Count == 1 && Unconverted(args[0].Value) is IArrayCreationOperation { Initializer: { } each }:
                {
                    foreach (var one in each.ElementValues.Select(Unconverted))
                    {
                        var e = setEntity ?? KernelTypes.Ef.EntityOf(one.Type) ?? throw new NotTranslated("EF's " + m.Name + " of what isn't an entity");
                        var o = Once(one);
                        NotNullHere(o, one, at);
                        Track(name == "AddRange" ? "Add" : "Remove", ctx, o, e, at);
                    }
                    return (true, null);
                }
                case "SaveChanges" when args.Count == 0 || args.Count == 1 && args[0].Parameter.Type.SpecialType == SpecialType.System_Boolean:
                    foreach (var a in args)
                    {
                        Evaluate(a.Value);
                    }
                    return (true, SaveChanges(ctx, at));
                case "Find" when setEntity != null:
                    return (true, Find(inv, args, ctx, setEntity));
            }
            return (false, null);
        }

        /// <summary>A receiver, through what the control flow graph captured (a using's resource: its local).</summary>
        private IOperation TrackerReceiverOf(IOperation receiver)
        {
            if (receiver == null)
            {
                return null;
            }
            receiver = Unconverted(receiver);
            while (receiver is IFlowCaptureReferenceOperation r && _captured.TryGetValue(r.Id, out var v))
            {
                receiver = Unconverted(v);
            }
            return receiver;
        }

        private KExpr FreshRef(ITypeSymbol t)
        {
            var r = Declare("t$" + _temps++, t);
            Emit(KHavoc.Of(r));
            Emit(KAssume.Of(Ne(new KVar(r), Null), Why.Library));
            return new KVar(r);
        }

        private static bool IsTransactionType(ITypeSymbol t) =>
            t != null && (t.Name == "IDbContextTransaction" || t.AllInterfaces.Any(i => i.Name == "IDbContextTransaction"));

        /// <summary>Entry(o) on a context: the context, the entity, its type (null where it isn't one).</summary>
        private (KExpr c, KExpr o, EfModel.Entity e)? EntryOf(IInvocationOperation entry)
        {
            if (entry.Instance == null || !KernelTypes.Ef.IsContextType(entry.Instance.Type) || entry.Arguments.Length != 1)
            {
                return null;
            }
            var arg = Unconverted(entry.Arguments[0].Value);
            var e = KernelTypes.Ef.EntityOf(arg.Type);
            // (of a type parameter: whichever entity it is called with)
            if (e == null && !IsRefParameter(arg.Type))
            {
                return null;
            }
            var c = Once(entry.Instance);
            NotNullHere(c, entry.Instance, entry.Syntax);
            var o = Once(arg);
            NotNullHere(o, arg, entry.Syntax);
            if (e == null)
            {
                LinksDetected(c, entry.Syntax);
                return (c, o, null);
            }
            // (Entry detects the entity's changes: a foreign key written, and it is linked by it)
            Relinked(c, o, e, entry.Syntax, OrElse(Written(o, c), Eq(State(c, o), I(Deleted))));
            return (c, o, e);
        }

        /// <summary>
        /// Commit, Rollback or Dispose of a transaction whose context isn't known here (a field's, a parameter's, one a
        /// method gave): some context has none open now, and may be past use, after a rollback or a commit that failed.
        /// Whether that context had changes not saved isn't checked: a warning says so.
        /// </summary>
        private void EndTransaction(string name, IOperation receiver, SyntaxNode at)
        {
            NotNullHere(Expr(receiver), receiver, at);
            var (open, broken) = (new KVar(LinqMap("[Ref]bool")), new KVar(LinqMap("[Ref]bool")));
            var c = new KVar("c$");
            ShapeFact(KQuant.ForAll("c$", "Ref", AndAlso(Implies(Sel(open, c), InTx(c)), Implies(Failed(c), Sel(broken, c)))), at);
            void Broken() => Emit(KAssign.Of(_failed, broken));
            if (name == "Commit")
            {
                _p.AddWarning(new VerificationDiagnostic("CSV1900", false, $"'{at}': which context's transaction it commits isn't known here, so whether that context has changes it hasn't saved isn't checked", at.GetLocation().GetLineSpan()));
                MayThrow(Broken);
            }
            else
            {
                Broken();
            }
            Emit(KRow.Of(InTxMap, null, open));
        }

        /// <summary>
        /// The context a transaction local is of: every value it's given is a BeginTransaction (awaited), the
        /// CurrentTransaction of the Database of one context (a parameter or a local the method doesn't assign again), or null.
        /// </summary>
        private IOperation TransactionContext(ILocalSymbol tx)
        {
            IOperation context = null;
            ISymbol of = null;
            bool ok = true;
            var root = OperationAt(_decl);
            foreach (var op in root.DescendantsAndSelf())
            {
                if (op is IVariableDeclaratorOperation d && SymbolEqualityComparer.Default.Equals(d.Symbol, tx) && d.Initializer != null)
                {
                    TrackedValue(d.Initializer.Value, ref of, ref ok, ref context);
                }
                if (op is ISimpleAssignmentOperation a && a.Target is ILocalReferenceOperation tl && SymbolEqualityComparer.Default.Equals(tl.Local, tx))
                {
                    TrackedValue(a.Value, ref of, ref ok, ref context);
                }
            }
            // (the context, not assigned again)
            if (of != null && root.DescendantsAndSelf().OfType<IAssignmentOperation>().Any(a => a.Target is ILocalReferenceOperation al && SymbolEqualityComparer.Default.Equals(al.Local, of) &&
                !(a.Parent is IVariableInitializerOperation)) )
            {
                ok = false;
            }
            if (of is IParameterSymbol ps && root.DescendantsAndSelf().OfType<IAssignmentOperation>().Any(a => a.Target is IParameterReferenceOperation pr && SymbolEqualityComparer.Default.Equals(pr.Parameter, ps)))
            {
                ok = false;
            }
            return ok ? context : null;
        }

        private void TrackedValue(IOperation v, ref ISymbol of, ref bool ok, ref IOperation context)
        {
            v = Unconverted(v);
            switch (v)
            {
                case IAwaitOperation aw:
                    TrackedValue(aw.Operation, ref of, ref ok, ref context);
                    return;
                case IConditionalOperation cond:
                    TrackedValue(cond.WhenTrue, ref of, ref ok, ref context);
                    if (cond.WhenFalse != null)
                    {
                        TrackedValue(cond.WhenFalse, ref of, ref ok, ref context);
                    }
                    return;
                case ILiteralOperation { ConstantValue: { HasValue: true, Value: null } }: return;
                case IDefaultValueOperation: return;
                case IInvocationOperation { TargetMethod.Name: "BeginTransaction" or "BeginTransactionAsync", Instance: IPropertyReferenceOperation { Property.Name: "Database", Instance: { } db } }:
                    TrackedContext(db, ref of, ref ok, ref context);
                    return;
                case IPropertyReferenceOperation { Property.Name: "CurrentTransaction", Instance: IPropertyReferenceOperation { Property.Name: "Database", Instance: { } db2 } }:
                    TrackedContext(db2, ref of, ref ok, ref context);
                    return;
                default:
                    ok = false;
                    return;
            }
        }

        private void TrackedContext(IOperation db, ref ISymbol of, ref bool ok, ref IOperation context)
        {
            db = Unconverted(db);
            var s = db is IParameterReferenceOperation p ? (ISymbol)p.Parameter : db is ILocalReferenceOperation l ? l.Local
                // (this object's context, a readonly field: the same all through a method that isn't its constructor)
                : db is IFieldReferenceOperation { Field.IsReadOnly: true, Instance: IInstanceReferenceOperation } f && !_p.IsCtor ? f.Field : null;
            if (s == null || of != null && !SymbolEqualityComparer.Default.Equals(of, s))
            {
                ok = false;
                return;
            }
            of = s;
            context = db;
        }

        /// <summary>
        /// Add, Attach, Update or Remove of one entity, or its Entry's State set to Added or Deleted ("Delete": the
        /// state alone, with no attaching first).
        /// </summary>
        private void Track(string how, KExpr c, KExpr o, EfModel.Entity e, SyntaxNode at)
        {
            UsableContext(c, at);
            Emit(KAssume.Of(OfType(o, e), Why.Typed));
            var state = State(c, o);
            var unset = KeyUnset(e, o);
            // another instance of the same row already tracked: EF throws
            if (how != "Add" || e.Key.Count > 0)
            {
                TrackerCheck(OrElse(Ne(state, I(EfDetached)), NoOtherWithAKey(c, o, e, generated: true)), "CSV1033", at,
                    $"'{at}' may meet another {e.Type.Name} with {SameKey(e)} that the context already tracks, and EF throws: use the tracked one, or a context that tracks none");
            }
            // Remove attaches what isn't tracked as unchanged, then deletes it: a key the database is to generate has
            // only a temporary value then, and EF throws (a Guid's is generated here, a value of its own)
            if (how == "Remove")
            {
                var temporary = OrAny(e.Key.Where(p => Generated(e, p) && IsField(p) && IsIntegral(p.Type)).Select(p => NotSet(p, Column(p, o))));
                TrackerCheck(OrElse(Ne(state, I(EfDetached)), Not(temporary)), "CSV1033", at,
                    $"'{at}' removes a {e.Type.Name} the context doesn't track with its key not set, and EF throws (attached first, its key is a temporary value): remove the one read or found, or one with its key set");
            }
            // Update and Attach take the whole graph: what o's navigations hold is tracked too (and Update marks it modified)
            if (how == "Update")
            {
                TrackerCheck(NavigationsEmpty(o, e), "CSV1033", at,
                    $"'{at}' also marks what the {e.Type.Name}'s navigations hold as modified, and SaveChanges then writes every column of each: " +
                    "update only this entity (Entry(e).State = EntityState.Modified), or load the graph tracked and change what changes");
            }
            if (how is "Update" or "Attach")
            {
                TokensAsRead(c, o, e, at, "Attach first, then change it");
            }
            KExpr next = how switch
            {
                "Add" => I(Added),
                "Attach" => Ite(Eq(state, I(EfDetached)), Ite(unset, I(Added), I(Unchanged)), state),
                "Update" => Ite(unset, I(Added), Ite(Eq(state, I(Added)), state, I(Modified))),
                "Remove" or "Delete" => Ite(Eq(state, I(Added)), I(EfDetached), I(Deleted)),
                _ => state,
            };
            var empty = Declare("t$" + _temps++, KernelTypes.Compilation.GetSpecialType(SpecialType.System_Boolean));
            // (Remove of an entity tracked already attaches nothing; where its navigations all lead to its principals (a
            // reference with its foreign key here), nothing cascades to them, and the others are as they were, #129)
            bool toPrincipals = how is "Remove" or "Delete" && e.Collections.Count == 0 && e.References.All(r => e.ForeignKeys.ContainsKey(r));
            Emit(KAssign.Of(empty, toPrincipals ? OrElse(Ne(state, I(EfDetached)), NavigationsEmpty(o, e)) : NavigationsEmpty(o, e)));
            var unsetNow = Declare("t$" + _temps++, KernelTypes.Compilation.GetSpecialType(SpecialType.System_Boolean));
            Emit(KAssign.Of(unsetNow, unset));
            // what o's navigations lead to may be tracked now too (unless they hold nothing)
            var others = new KVar(LinqMap("[Ref]int"));
            TracksAllocated(others, at);
            var before = StatesNow(c);
            SetStates(c, Store(Ite(new KVar(empty), States(c), others), o, next));
            // (one made right here that holds no other entity brings no graph along: EF links it alone)
            var graph = how == "Add" && MadeAlone(at) ? new List<EfModel.Entity> { e } : null;
            TouchedWhere(y => Ne(State(c, y), Sel(before, y)), graph ?? Changed(how, e), handedTo: c);
            SetUnsaved(c, how == "Attach" ? OrElse(OrElse(Unsaved(c), new KVar(unsetNow)), Not(new KVar(empty))) : KLit.True);
            KeysMayFollow(c, at);
            // (EF links what it came to track with the rest; of what is deleted, it clears the links)
            if (how is "Remove" or "Delete")
            {
                NavigationsMayChange(Changed(how, e), at, (y, _) => Ne(State(c, y), I(EfDetached)), _ => KLit.True, c, linksOnly: false);
            }
            else
            {
                NavigationsMayLink(c, graph ?? Reached(new[] { e }), at, when: OrElse(Eq(Sel(before, o), I(EfDetached)), Not(new KVar(empty))));
            }
            Generate(c, before, Graph(e), at);
        }

        /// <summary>
        /// Is what a call is given an object made in it (<c>rows.Add(new Row { ... })</c>) that holds no other entity: its
        /// classes have no constructor of their own, and what they and the call set are plain values, or empty collections?
        /// </summary>
        private bool MadeAlone(SyntaxNode at)
        {
            if (at is not Microsoft.CodeAnalysis.CSharp.Syntax.InvocationExpressionSyntax { ArgumentList.Arguments: { Count: 1 } given } ||
                given[0].Expression is not Microsoft.CodeAnalysis.CSharp.Syntax.BaseObjectCreationExpressionSyntax made ||
                !KernelTypes.Compilation.HoldsTree(at.SyntaxTree) || ModelAt(at).GetTypeInfo(made).Type is not INamedTypeSymbol type)
            {
                return false;
            }
            static bool Plain(ITypeSymbol t) => t is { IsUnmanagedType: true } or { SpecialType: SpecialType.System_String };
            foreach (var set in made.Initializer?.Expressions ?? default)
            {
                if (set is not Microsoft.CodeAnalysis.CSharp.Syntax.AssignmentExpressionSyntax { Left: Microsoft.CodeAnalysis.CSharp.Syntax.IdentifierNameSyntax name } ||
                    ModelAt(at).GetSymbolInfo(name).Symbol is not ISymbol member || !IsField(member.OriginalDefinition) || !Plain(FieldType(member)))
                {
                    return false;
                }
            }
            for (var b = type; b.SpecialType != SpecialType.System_Object; b = b.BaseType)
            {
                if (b.DeclaringSyntaxReferences.Length == 0 || b.InstanceConstructors.Any(k => !k.IsImplicitlyDeclared) ||
                    b.GetMembers().Any(x => !x.IsStatic && x switch
                    {
                        IPropertySymbol p => !Plain(p.Type) && EmptyListInitializer(p) == null,
                        IFieldSymbol { IsImplicitlyDeclared: false } f => !Plain(f.Type),
                        _ => false,
                    }))
                {
                    return false;
                }
            }
            return true;
        }

        /// <summary>
        /// Track of an object of a type parameter, whichever entity it is called with: the context may come to track
        /// anything its graph holds, and generate any key. What EF would throw for (another instance of its row, a key not
        /// set, a graph marked modified) isn't checked: a warning says so.
        /// </summary>
        private void TrackAny(string how, KExpr c, KExpr o, SyntaxNode at)
        {
            UsableContext(c, at);
            _p.AddWarning(new VerificationDiagnostic("CSV1900", false,
                $"'{at}': which entity this is isn't known here, so whether the context tracks another with its key already isn't checked", at.GetLocation().GetLineSpan()));
            MayThrow();
            var before = StatesNow(c);
            var next = new KVar(LinqMap("[Ref]int"));
            TracksAllocated(next, at);
            ShapeFact(how switch
            {
                "Add" => Eq(Sel(next, o), I(Added)),
                "Remove" => OrElse(Eq(Sel(next, o), I(Deleted)), Eq(Sel(next, o), I(EfDetached))),
                "Modified" => Eq(Sel(next, o), I(Modified)),
                "Unchanged" => Eq(Sel(next, o), I(Unchanged)),
                "Detached" => Eq(Sel(next, o), I(EfDetached)),
                "Any" => KLit.True,
                _ => Ne(Sel(next, o), I(EfDetached)),
            }, at);
            SetStates(c, next);
            TouchedWhere(y => Ne(State(c, y), Sel(before, y)), null, handedTo: c);
            SetUnsaved(c, KLit.True);
            KeysMayFollow(c, at);
            NavigationsMayChange(null, at, (y, _) => Ne(State(c, y), I(EfDetached)), _ => KLit.True, c, linksOnly: false);
            Generate(c, before, KernelTypes.Ef.Entities, at);
        }

        /// <summary>
        /// Add of each element of a sequence (AddRange): each is tracked as added, the others as they were where none
        /// brings a graph along. EF throws where one meets another instance of its key: one the context tracks already,
        /// or another of the elements (CSV1033); not where its key is still to be generated, or it is tracked itself.
        /// </summary>
        private void AddEach(KExpr c, LSeq xs, EfModel.Entity e, SyntaxNode at)
        {
            UsableContext(c, at);
            var count = Declare("t$" + _temps++, KernelTypes.Compilation.GetSpecialType(SpecialType.System_Int32));
            Emit(KAssign.Of(count, xs.Length));
            var n = new KVar(count);
            var each = Atom();
            Emit(KSpecStmt.AssumedFree(Named(Over(KLit.Zero, n, each, OfType(xs.Elem.At(each), e))), at, argumentAt: at));
            if (IsNullable(xs.Type) && !NotNullable(xs.Type))
            {
                var some = Atom();
                TrackerCheck(Named(Over(KLit.Zero, n, some, NotNull(xs.Elem.At(some)))), "CSV1013", at, $"an element might be null in '{at}'");
            }
            if (e.Key.Count > 0)
            {
                var (i, k) = (Atom(), Atom());
                var x = xs.Elem.At(i);
                // (of a key: no instance the context tracks has the element's value of it, nor has another element)
                KExpr Alone(List<IPropertySymbol> key)
                {
                    var j = Atom();
                    return AndAlso(NoOtherWithKey(c, x, e, key), Over(KLit.Zero, n, j, OrElse(Eq(xs.Elem.At(j), x), Not(KeyColumnsEqual(key, xs.Elem.At(j), x)))));
                }
                var alone = AndAlso(Alone(e.Key), Over(KLit.Zero, n, k, NavigationsEmpty(xs.Elem.At(k), e)));
                var others = AndAll(e.Alternate.Select(key => OrElse(KeyUnset(e, key, x), Alone(key))));
                TrackerCheck(Named(Over(KLit.Zero, n, i, OrElse(Ne(State(c, x), I(EfDetached)), AndAlso(OrElse(KeyUnset(e, x), alone), others)))), "CSV1033", at,
                    $"'{at}' may meet another {e.Type.Name} with {SameKey(e)}, one the context already tracks or another it is given, and EF throws: " +
                    "add ones whose keys are still to be generated, or to a context that tracks none");
            }
            var plain = Declare("t$" + _temps++, KernelTypes.Compilation.GetSpecialType(SpecialType.System_Boolean));
            var p = Atom();
            Emit(KAssign.Of(plain, Named(Over(KLit.Zero, n, p, NavigationsEmpty(xs.Elem.At(p), e)))));
            var next = new KVar(LinqMap("[Ref]int"));
            TracksAllocated(next, at);
            var a = Atom();
            Emit(KSpecStmt.AssumedFree(Named(Over(KLit.Zero, n, a, Eq(Sel(next, xs.Elem.At(a)), I(Added)))), at, argumentAt: at));
            // (any other object: as it was, where no element's navigations bring more along)
            var q = Atom();
            var other = new KVar("y$");
            Emit(KSpecStmt.AssumedFree(Named(Implies(new KVar(plain),
                KQuant.ForAll("y$", "Ref", Implies(Over(KLit.Zero, n, q, Ne(xs.Elem.At(q), other)), Eq(Sel(next, other), State(c, other)))))), at, argumentAt: at));
            SetUnsaved(c, OrElse(Unsaved(c), Gt(n, KLit.Zero)));
            var before = StatesNow(c);
            SetStates(c, next);
            TouchedWhere(y => Ne(State(c, y), Sel(before, y)), Changed("Add", e), handedTo: c);
            KeysMayFollow(c, at);
            NavigationsMayLink(c, Reached(new[] { e }), at);
            Generate(c, before, Graph(e), at);
        }

        /// <summary>
        /// Remove of each element of a sequence (RemoveRange): each is deleted (one added, not tracked any more), the
        /// others as they were where none brings a graph along (<see cref="Track"/>).
        /// </summary>
        private void RemoveEach(KExpr c, LSeq xs, EfModel.Entity e, SyntaxNode at)
        {
            UsableContext(c, at);
            var count = Declare("t$" + _temps++, KernelTypes.Compilation.GetSpecialType(SpecialType.System_Int32));
            Emit(KAssign.Of(count, xs.Length));
            var n = new KVar(count);
            KExpr Each(System.Func<KExpr, KExpr> of)
            {
                var i = Atom();
                return Named(Over(KLit.Zero, n, i, of(xs.Elem.At(i))));
            }
            Emit(KSpecStmt.AssumedFree(Each(x => OfType(x, e)), at, argumentAt: at));
            if (IsNullable(xs.Type) && !NotNullable(xs.Type))
            {
                TrackerCheck(Each(NotNull), "CSV1013", at, $"an element might be null in '{at}'");
            }
            TrackerCheck(Each(x => OrElse(Ne(State(c, x), I(EfDetached)), NoOtherWithAKey(c, x, e, generated: true))), "CSV1033", at,
                $"'{at}' may meet another {e.Type.Name} with {SameKey(e)} that the context already tracks, and EF throws: use the tracked one, or a context that tracks none");
            var temporary = e.Key.Where(p => Generated(e, p) && IsField(p) && IsIntegral(p.Type)).ToList();
            TrackerCheck(Each(x => OrElse(Ne(State(c, x), I(EfDetached)), Not(OrAny(temporary.Select(p => NotSet(p, Column(p, x))))))), "CSV1033", at,
                $"'{at}' removes a {e.Type.Name} the context doesn't track with its key not set, and EF throws (attached first, its key is a temporary value): remove the ones read");
            bool toPrincipals = e.Collections.Count == 0 && e.References.All(r => e.ForeignKeys.ContainsKey(r));
            var plain = Declare("t$" + _temps++, KernelTypes.Compilation.GetSpecialType(SpecialType.System_Boolean));
            Emit(KAssign.Of(plain, Each(x => toPrincipals ? OrElse(Ne(State(c, x), I(EfDetached)), NavigationsEmpty(x, e)) : NavigationsEmpty(x, e))));
            var next = new KVar(LinqMap("[Ref]int"));
            TracksAllocated(next, at);
            Emit(KSpecStmt.AssumedFree(Each(x => Eq(Sel(next, x), Ite(Eq(State(c, x), I(Added)), I(EfDetached), I(Deleted)))), at, argumentAt: at));
            var other = new KVar("y$");
            Emit(KSpecStmt.AssumedFree(Named(Implies(new KVar(plain),
                KQuant.ForAll("y$", "Ref", Implies(Each(x => Ne(x, other)), Eq(Sel(next, other), State(c, other)))))), at, argumentAt: at));
            SetUnsaved(c, OrElse(Unsaved(c), Gt(n, KLit.Zero)));
            var before = StatesNow(c);
            SetStates(c, next);
            TouchedWhere(y => Ne(State(c, y), Sel(before, y)), Changed("Remove", e), handedTo: c);
            KeysMayFollow(c, at);
            NavigationsMayChange(Changed("Remove", e), at, (y, _) => Ne(State(c, y), I(EfDetached)), _ => KLit.True, c, linksOnly: false);
            Generate(c, before, Graph(e), at);
        }

        /// <summary>Every concurrency token of o is the value the context read (where it read o) (CSV1034).</summary>
        private void TokensAsRead(KExpr c, KExpr o, EfModel.Entity e, SyntaxNode at, string then)
        {
            if (e.Unread)
            {
                throw new NotTranslated($"{e.Type.Name}'s concurrency tokens: a library's OnModelCreating configures it, which the verifier doesn't read");
            }
            for (int j = 0; j < e.Tokens.Count; j++)
            {
                var token = e.Tokens[j];
                // (a token of a type the kernel doesn't have, a DateTime: not translated, CSV1902)
                if (!IsField(token))
                {
                    throw new NotTranslated($"{e.Type.Name}'s concurrency token {token.Name}, of {token.Type}");
                }
                _p.AddField(token.OriginalDefinition);
                var read = Sel(_read, c, o);
                TrackerCheck(Implies(read, Eq(Column(token, o), Sel(TokenRead(e, j), c, o))), "CSV1034", at,
                    $"'{at}' takes {token.Name}, a concurrency token, as the value the row had when read, but it was changed since: EF would check the row against the new value. {then}");
            }
        }

        /// <summary>The invariants of a mutable class, of o (HasTrustedInvariant): what trusted code is held to.</summary>
        private KExpr TrustedInvariant(ITypeSymbol type, KExpr o, SyntaxNode at)
        {
            KExpr all = KLit.True;
            foreach (var inv in DataTypes.Invariants(type))
            {
                if (!_isFunction(inv.OriginalDefinition))
                {
                    throw new NotTranslated("an invariant that isn't a function: " + inv.Name);
                }
                all = AndAlso(all, new KFnCall
                {
                    Callee = inv.OriginalDefinition,
                    Receiver = o,
                    Args = new KExpr[0],
                    At = at,
                });
            }
            return all;
        }

        /// <summary>The entities whose class has invariants a row is held to.</summary>
        private static IEnumerable<EfModel.Entity> EntitiesWithInvariants() =>
            KernelTypes.Ef == null ? Enumerable.Empty<EfModel.Entity>() : KernelTypes.Ef.Entities.Where(e => HasTrustedInvariant(e.Type));

        /// <summary>A row the database gave (o, or null) holds its class's invariants: the database is trusted code.</summary>
        private void RowValid(KExpr o, EfModel.Entity e, KExpr fromTheDatabase, SyntaxNode at)
        {
            if (HasTrustedInvariant(e.Type))
            {
                Emit(KSpecStmt.AssumedFree(Implies(AndAlso(Ne(o, Null), fromTheDatabase), TrustedInvariant(e.Type, o, at)), at, argumentAt: at));
            }
        }

        /// <summary>
        /// What a save writes holds its class's invariants (CSV1015): every entity the context has added or modified
        /// that this method changed (its records, Owed). One it didn't is its caller's, which proves the same of
        /// its own where it calls what may save. c: the context saved, or null for any (a call of what may save).
        /// </summary>
        private void SavedValid(KExpr c, SyntaxNode at, string when)
        {
            foreach (var e in _touched == null ? Enumerable.Empty<EfModel.Entity>() : EntitiesWithInvariants())
            {
                KExpr All()
                {
                    var y = new KVar("y$");
                    var ctx = c ?? new KVar("c$");
                    KExpr all = KQuant.ForAll("y$", "Ref", Implies(AndAll(new[] { Ne(y, Null), Isa(y, e), Written(y, ctx), Owed(y, ctx) }), TrustedInvariant(e.Type, y, at)));
                    return c == null ? KQuant.ForAll("c$", "Ref", all) : all;
                }
                var check = KCheck.Of(All(), "CSV1015", at,
                    $"invariant of {e.Type.Name} might not hold of an entity {when}: one this method added or changed, or one a call it made did");
                _saved.Add((check, All));
                Emit(check);
            }
            if (_touched != null)
            {
                Answered(at);
            }
        }

        /// <summary>
        /// After a save's proof: an entity the method changed that holds its invariants here is answered for,
        /// whichever context holds it. The records go on with the others, and with what changes from here on.
        /// </summary>
        private void Answered(SyntaxNode at)
        {
            var (c, y) = (new KVar("c$"), new KVar("y$"));
            KExpr Broken() => Not(AndAll(EntitiesWithInvariants().Select(e => (KExpr)Implies(Isa(y, e), TrustedInvariant(e.Type, y, at)))));
            var rest = LinqMap("[Ref]bool");
            var restOf = LinqMap("[Ref][Ref]bool");
            var touched = new KStmt[]
            {
                KSpecStmt.AssumedFree(KQuant.ForAll("y$", "Ref", Eq(Sel(rest, y), AndAlso(Sel(_touched, y), Broken()))), at, argumentAt: at),
                KAssign.Of(_touched, new KVar(rest)),
            };
            var called = new KStmt[]
            {
                KSpecStmt.AssumedFree(KQuant.ForAll("c$", "Ref", KQuant.ForAll("y$", "Ref", Eq(Sel(restOf, c, y), AndAlso(Sel(_called, c, y), Broken())))), at, argumentAt: at),
                KAssign.Of(_called, new KVar(restOf)),
            };
            _ofTouched.AddRange(touched);
            _ofCalled.AddRange(called);
            foreach (var x in touched.Concat(called))
            {
                Emit(x);
            }
        }

        /// <summary>
        /// Code that isn't seen runs in s: an entity that holds its invariants before it, and that a context writes
        /// after it, holds them after, as each method that such code can call has proved of what it changed (ValidAtReturn).
        /// </summary>
        private void KeepsValid(System.Action s, SyntaxNode at)
        {
            if (_touched == null || at == null || !(_touches || _inherits || _hands))
            {
                s();
                return;
            }
            var valid = ValidNow(at);
            s();
            ValidStill(valid, at);
        }

        /// <summary>Of an entity: its class's invariants hold.</summary>
        private KExpr Valid(KExpr y, SyntaxNode at) => AndAll(EntitiesWithInvariants().Select(e => (KExpr)Implies(Isa(y, e), TrustedInvariant(e.Type, y, at))));

        /// <summary>The objects that hold their invariants here.</summary>
        private string ValidNow(SyntaxNode at)
        {
            var y = new KVar("y$");
            var valid = LinqMap("[Ref]bool");
            Emit(KSpecStmt.AssumedFree(KQuant.ForAll("y$", "Ref", Eq(Sel(valid, y), Valid(y, at))), at, argumentAt: at));
            return valid;
        }

        private void ValidStill(string valid, SyntaxNode at)
        {
            var (c, y) = (new KVar("c$"), new KVar("y$"));
            Emit(KSpecStmt.AssumedFree(KQuant.ForAll("c$", "Ref", KQuant.ForAll("y$", "Ref", Implies(AndAll(new[] { Ne(y, Null), Sel(valid, y), Written(y, c) }), Valid(y, at)))), at, argumentAt: at));
        }

        /// <summary>
        /// At each return, two sets of entities hold their class's invariants (CSV1015), which no caller answers for
        /// at a save: its record has only entities a context held before the call, with a column the call changed.
        /// - What the method handed to a context, that the context still tracks (not as deleted).
        /// - What a context didn't hold at entry and writes now (one read, made or handed over in the method or a
        ///   call of its), that the method changed. Callers assume this of every such entity (EntitiesAfterACall):
        ///   one the method didn't change is as a callee left it, or as the database gave it. A method that runs
        ///   no operation of EF's, nor anything that might, makes no context hold an entity: nothing to prove.
        /// - Of a method that code not seen calls (KernelTypes.CalledUnseen: a lambda, an override of a library's
        ///   member), each entity it changed that a context writes, held at entry or not: no save of a caller's
        ///   is known to follow. So a call that runs code not seen keeps the entities that were valid (KeepsValid).
        ///   So too of a method whose frame has any object of a type (Contract.ModifiesAny): its caller can't tell
        ///   which it changed, and a call of it keeps the valid ones (EntitiesBeforeACall).
        /// A loop that changes a record keeps the same, as Houdini's candidate. A record the method doesn't use
        /// isn't kept at all.
        /// </summary>
        private void ValidAtReturn()
        {
            if (_touched == null)
            {
                return;
            }
            bool unnamed = _m != null && _contractOf?.Invoke(_m)?.ModifiesAny == true;
            bool alone = unnamed || _m != null && KernelTypes.CalledUnseen?.Invoke(_m) != false;
            bool answers = (_touches || _inherits) && (_m == null || EfEffectsOf(_m).Operates || alone);
            bool unseen = answers && alone;
            foreach (var b in _p.Blocks)
            {
                b.Stmts.RemoveAll(x => !_hands && _ofHanded.Contains(x) || !_inherits && _ofCalled.Contains(x) || !_touches && _ofTouched.Contains(x) || !answers && x == _enteredAt);
            }
            foreach (var (check, again) in _saved.Where(x => _inherits))
            {
                check.Cond = again();
            }
            if (answers)
            {
                _p.AddLocal(KLocal.Of(_entered, "[Ref][Ref]int"));
            }
            var (c, y) = (new KVar("c$"), new KVar("y$"));
            KExpr Hold(EfModel.Entity e, SyntaxNode at, params KExpr[] of) =>
                KQuant.ForAll("c$", "Ref", KQuant.ForAll("y$", "Ref", Implies(AndAll(new[] { Ne(y, Null), Isa(y, e) }.Concat(of)), TrustedInvariant(e.Type, y, at))));
            // (record: the handed one; null, those of what the method changed)
            var kinds = new List<(string record, System.Func<EfModel.Entity, SyntaxNode, KExpr> hold, string of)>();
            if (_hands)
            {
                kinds.Add((_handed, (e, at) => Hold(e, at, IsLive(y, c), Sel(_handed, c, y)),
                    "an entity this method handed to a context, when it returns: no caller answers for it at a save. Require it of the entity, or establish it before returning"));
            }
            if (answers)
            {
                // (what it handed is said above)
                kinds.Add((null, (e, at) => Hold(e, at, unseen ? KLit.True : Not(LiveAs(Sel(_entered, c, y))), Written(y, c), Owed(y, c), _hands ? Not(Sel(_handed, c, y)) : KLit.True),
                    unseen && unnamed ? "an entity this method changed, when it returns: its Spec.Modifies has any object of a type, not which, so no caller answers for the entity at a save. Establish it before returning"
                    : unseen ? "an entity this method changed, when it returns: code that isn't seen calls it, so no caller answers for the entity at a save. Establish it before returning"
                    : "an entity this method changed, which a context came to hold in it, when it returns: no caller answers for it at a save. Establish it before returning"));
            }
            var entities = EntitiesWithInvariants().ToList();
            // (what a loop may keep of the contexts, to prove the second after it: that they hold nothing they
            // didn't where it began; or that what they came to hold in the method is valid, as the rows a query read are)
            foreach (var head in answers ? _p.LoopBodies.Keys.OrderBy(x => x) : Enumerable.Empty<int>())
            {
                var at = _p.LoopSyntax.TryGetValue(head, out var loop) ? loop : _decl;
                if (!_p.Candidates.TryGetValue(head, out var kept))
                {
                    _p.Candidates[head] = kept = new List<KSpec>();
                }
                var began = "ef$began" + _temps++;
                _p.AddLocal(KLocal.Of(began, "[Ref][Ref]int"));
                AtLoopEntry(head, began, new KVar(StateMap));
                kept.Add(KSpec.Of(KQuant.ForAll("c$", "Ref", KQuant.ForAll("y$", "Ref", Implies(IsLive(y, c), LiveAs(Sel(began, c, y))))), at));
                kept.AddRange(entities.Select(e => KSpec.Of(Hold(e, at, Not(LiveAs(Sel(_entered, c, y))), IsLive(y, c)), at)));
            }
            foreach (var (record, hold, of) in kinds)
            {
                foreach (var (head, body) in _p.LoopBodies.OrderBy(x => x.Key))
                {
                    if (!_p.Blocks.Any(b => body.Contains(b.Ordinal) && b.Stmts.Any(x => x is KAssign a && (record != null ? a.Var == record : a.Var == _touched && !_ofTouched.Contains(a) || a.Var == _called && !_ofCalled.Contains(a)))))
                    {
                        continue;
                    }
                    var at = _p.LoopSyntax.TryGetValue(head, out var loop) ? loop : _decl;
                    if (!_p.Candidates.TryGetValue(head, out var kept))
                    {
                        _p.Candidates[head] = kept = new List<KSpec>();
                    }
                    kept.AddRange(entities.Select(e => KSpec.Of(hold(e, at), at)));
                }
                foreach (var b in _p.Blocks.Where(x => x.Jump is KReturn).ToList())
                {
                    var at = ((KReturn)b.Jump).At;
                    foreach (var e in entities)
                    {
                        b.AddStmt(KCheck.Of(hold(e, at), "CSV1015", at, $"invariant of {e.Type.Name} might not hold of {of}"));
                    }
                }
            }
        }

        /// <summary>A save awaited where it is called, whose entities were proved valid before the await (SavedBeforeTheAwait).</summary>
        private SyntaxNode _savedValid;

        /// <summary>
        /// await db.SaveChangesAsync(): what it writes is what the context holds when it is called, where EF detects the
        /// changes, so its entities hold their invariants there, before any other code runs.
        /// </summary>
        private void SavedBeforeTheAwait(IInvocationOperation save)
        {
            if (Plain(save.TargetMethod) != "SaveChanges" || _touched == null || TrackerReceiverOf(save.Instance) is not IOperation receiver ||
                !KernelTypes.Ef.IsContextType(receiver.Type))
            {
                return;
            }
            var c = Once(receiver);
            NotNullHere(c, receiver, save.Syntax);
            SavedValid(c, save.Syntax, $"'{save.Syntax}' writes");
            _savedValid = save.Syntax;
        }

        private KExpr SaveChanges(KExpr c, SyntaxNode at)
        {
            UsableContext(c, at);
            if (_savedValid != at)
            {
                SavedValid(c, at, $"'{at}' writes");
            }
            var y = new KVar("y$");
            // nothing ExecuteUpdate changed behind the tracker is written back
            TrackerCheck(KQuant.ForAll(
                "y$",
                "Ref",
                Implies(Eq(State(c, y), I(Modified)), Not(Sel(_stale, c, y)))),
                "CSV1033", at, $"'{at}' writes an entity that ExecuteUpdate or ExecuteDelete may have changed since it was read, overwriting what they wrote: reload it (Entry(e).Reload()) first");
            // two saves: one transaction around both, or the first stays if the second fails
            TrackerCheck(OrElse(InTx(c), Not(Sel(_savedAlone, c))), "CSV1035", at,
                $"'{at}' saves a second time on this context outside a transaction: if it fails, what the first saved stays. Begin a transaction before the first (Database.BeginTransaction), and commit after the last");
            // it may fail: then the context is done with
            var was = Declare("t$" + _temps++, KernelTypes.Compilation.GetSpecialType(SpecialType.System_Boolean));
            Emit(KAssign.Of(was, Failed(c)));
            MayThrow(() => SetLocal(_failed, c, KLit.True), () => SetLocal(_failed, c, new KVar(was)));
            foreach (var p in KernelTypes.Ef.Entities.SelectMany(e => e.RowVersions).Where(IsField).Select(p => p.OriginalDefinition).Distinct<IPropertySymbol>(SymbolEqualityComparer.Default))
            {
                _p.AddField(p);
                var fresh = new KVar(ValueMap(FieldType(p)));
                Emit(KRow.Of(
                    FieldMap(p),
                    null,
                    MapLambda("y$", "Ref", Ite(Written(y, c), Sel(fresh, y), Sel(FieldMap(p), y)))));
            }
            // the database gives the generated keys of what it inserts their values: none the type's default, which
            // EF takes for a key not set
            foreach (var p in KernelTypes.Ef.Entities.SelectMany(GeneratedProperties).GroupBy(p => p, SymbolEqualityComparer.Default).Select(g => g.First()))
            {
                var map = FieldMap(p.OriginalDefinition);
                _p.AddField(p.OriginalDefinition);
                var value = new KVar(ValueMap(p.Type));
                Emit(KSpecStmt.AssumedFree(KQuant.ForAll("y$", "Ref", Not(NotSet(p, Sel(value, y)))), at, argumentAt: at));
                GeneratedGuids(p, value, at);
                Emit(KRow.Of(map, null, MapLambda("y$", "Ref", Ite(AndAlso(AndAlso(HasColumn(p, y), Eq(State(c, y), I(Added))), NotSet(p, ColumnOf(p, y))), ToHold(p, Sel(value, y)), Sel(map, y)))));
            }
            LinksDetected(c, at);
            SetLocal(_savedAlone, c, OrElse(Sel(_savedAlone, c), Not(InTx(c))));
            // (what it wrote is answered for, here)
            if (_handed != null)
            {
                OfHanded(KAssign.Of(_handed, Store(_handed, c, MapLambda("y$", "Ref", AndAlso(Sel(_handed, c, y), Not(Written(y, c)))))));
            }
            SetStates(c, MapLambda("y$", "Ref", Ite(Written(y, c), I(Unchanged), Ite(Eq(State(c, y), I(Deleted)), I(EfDetached), State(c, y)))));
            SetUnsaved(c, KLit.False);
            var n = Declare("t$" + _temps++, KernelTypes.Compilation.GetSpecialType(SpecialType.System_Int32));
            Emit(KHavoc.Of(n));
            Emit(KAssume.Of(Le(KLit.Zero, new KVar(n)), Why.Library));
            return new KVar(n);
        }

        // the database sets the row versions of what it writes
        private KExpr Written(KExpr x, KExpr c) => OrElse(Eq(State(c, x), I(Added)), Eq(State(c, x), I(Modified)));

        /// <summary>Find(key), or Find(a, b) for a composite key, in the key's order: the tracked entity with that key, or the row read and tracked, or null.</summary>
        private KExpr Find(IInvocationOperation inv, List<IArgumentOperation> args, KExpr c, EfModel.Entity e)
        {
            if (e.Key.Count == 0 || !e.Key.All(IsField) || args.Count != 1)
            {
                throw new NotTranslated("EF's Find of " + e.Type.Name);
            }
            var keyArg = Unconverted(args[0].Value);
            var parts = keyArg is IArrayCreationOperation arr && arr.Initializer != null
                ? arr.Initializer.ElementValues.Select(v => Unconverted(v)).ToList()
                : keyArg is ICollectionExpressionOperation made && !made.Elements.Any(v => v is ISpreadOperation) ? made.Elements.Select(v => Unconverted(v)).ToList()
                : e.Key.Count == 1 ? new List<IOperation> { Unconverted(keyArg) } : null;
            if (parts == null || parts.Count != e.Key.Count)
            {
                throw new NotTranslated("EF's Find of " + e.Type.Name + " by another key");
            }
            // (each value of its column's type: EF throws for another, which is not read)
            for (int j = 0; j < parts.Count; j++)
            {
                if (!SymbolEqualityComparer.Default.Equals(parts[j].Type, e.Key[j].Type))
                {
                    throw new NotTranslated("EF's Find by a value of another type");
                }
            }
            UsableContext(c, inv.Syntax);
            var ks = parts.Select(p => Once(p)).ToList();
            // (a reference, which may be null)
            var r = "t$" + _temps++;
            _p.AddLocal(KLocal.Of(r, "Ref"));
            Emit(KHavoc.Of(r));
            var rv = new KVar(r);
            foreach (var p in e.Key)
            {
                _p.AddField(p.OriginalDefinition);
            }
            var match = AndAll(e.Key.Select((p, j) => IsString(p.Type) ? new KOp("streq", ColumnOf(p, rv), ks[j]) : (KExpr)Eq(ColumnOf(p, rv), ks[j])));
            Emit(KAssume.Of(OrElse(Eq(rv, Null), AndAlso(Isa(rv, e), match)), Why.Library));
            // (null: it looked among the tracked first, so the context tracks none with the key)
            if (Compared(e.Key))
            {
                var y = new KVar("y$");
                var same = AndAll(e.Key.Select((p, j) => ValuesEqual(Column(p, y), ks[j], p.Type, _decl, 0)));
                ShapeFact(KQuant.ForAll("y$", "Ref", Not(AndAll(new[] { Eq(rv, Null), Ne(State(c, y), I(EfDetached)), Isa(y, e), same }))), inv.Syntax);
            }
            EntityThere(rv, e);
            // (the tracked one as the program left it, or the row the database gave)
            RowValid(rv, e, Eq(State(c, rv), I(EfDetached)), inv.Syntax);
            NavigationsMayLink(c, new[] { e }, inv.Syntax, when: AndAlso(Ne(rv, Null), Eq(State(c, rv), I(EfDetached))));
            SetStates(c, Store(States(c), rv, Ite(AndAlso(Ne(rv, Null), Eq(State(c, rv), I(EfDetached))), I(Unchanged), State(c, rv))));
            MayThrow();
            return rv;
        }

        /// <summary>ExecuteUpdate or ExecuteDelete: rows changed in the database, not in the tracker.</summary>
        private KExpr BulkUpdate(IInvocationOperation inv, List<IArgumentOperation> args)
        {
            var source = args.FirstOrDefault()?.Value;
            var root = source == null ? null : RootTable(source);
            if (root == null)
            {
                throw new NotTranslated("EF's " + inv.TargetMethod.Name + " of a query not on a table");
            }
            var c = Once(root.Value.context);
            NotNullHere(c, root.Value.context, inv.Syntax);
            UsableContext(c, inv.Syntax);
            BulkKeepsInvariants(inv, root.Value.entity);
            var y = new KVar("o$");
            Emit(KAssign.Of(
                _stale,
                Store(_stale, c, MapLambda("o$", "Ref",
        OrElse(AndAlso(Ne(State(c, y), I(EfDetached)), Isa(y, root.Value.entity)), Sel(_stale, c, y))))));
            MayThrow();
            var n = Declare("t$" + _temps++, KernelTypes.Compilation.GetSpecialType(SpecialType.System_Int32));
            Emit(KHavoc.Of(n));
            Emit(KAssume.Of(Le(KLit.Zero, new KVar(n)), Why.Library));
            return new KVar(n);
        }

        /// <summary>
        /// ExecuteUpdate writes rows no save proves: it may set no column the entity's invariants read (CSV1015), or
        /// a row the next query gives might not hold them.
        /// </summary>
        private void BulkKeepsInvariants(IInvocationOperation inv, EfModel.Entity e)
        {
            if (Plain(inv.TargetMethod) != "ExecuteUpdate" || !HasTrustedInvariant(e.Type))
            {
                return;
            }
            var read = new HashSet<ISymbol>(DataTypes.Invariants(e.Type).SelectMany(i => KernelTypes.FieldReads?.Invoke(i.OriginalDefinition) ?? new List<ISymbol>())
                .Select(s => s.OriginalDefinition), SymbolEqualityComparer.Default);
            foreach (var set in inv.Syntax.DescendantNodes().OfType<InvocationExpressionSyntax>())
            {
                if (!(set.Expression is MemberAccessExpressionSyntax { Name.Identifier.Text: "SetProperty" }) || set.ArgumentList.Arguments.Count == 0)
                {
                    continue;
                }
                var column = set.ArgumentList.Arguments[0].Expression is LambdaExpressionSyntax { Body: ExpressionSyntax body }
                    ? _model.Compilation.ModelOf(body.SyntaxTree).GetSymbolInfo(body).Symbol : null;
                if (column == null || read.Contains(column.OriginalDefinition))
                {
                    Emit(KCheck.Of(
                        KLit.False,
                        "CSV1015",
                        set,
                        notAssumedAfter: true,
                        message: $"'{set}' sets {(column == null ? "a column" : column.Name)}, which an invariant of {e.Type.Name} reads, in rows no save proves it of: load the rows and change them, or set no column the invariant reads"));
                }
            }
        }

        /// <summary>The table a query reads, through its first sources: its context's operand and its entity.</summary>
        private (IOperation context, EfModel.Entity entity)? RootTable(IOperation op)
        {
            for (int depth = 0; depth < 64 && op != null; depth++)
            {
                op = Unconverted(op);
                switch (op)
                {
                    case IPropertyReferenceOperation pr when DbSetEntity(pr.Type) is EfModel.Entity e && pr.Instance != null && KernelTypes.Ef.IsContextType(pr.Instance.Type):
                        return (pr.Instance, e);
                    case IInvocationOperation set when set.TargetMethod.Name == "Set" && set.Instance != null && DbSetEntity(set.Type) is EfModel.Entity se:
                        return (set.Instance, se);
                    case ILocalReferenceOperation l when Initializer(l) is IOperation init:
                        op = init;
                        continue;
                    case ILocalReferenceOperation or IInvocationOperation when KeptQuery(op) is { Context: { } context } kept:
                        return (context, kept.Entity);
                    case IInvocationOperation q:
                        op = q.Instance ?? q.Arguments.OrderBy(a => a.Parameter.Ordinal).FirstOrDefault()?.Value;
                        continue;
                    default:
                        return null;
                }
            }
            return null;
        }

        /// <summary>
        /// A local view (DbSet.Local) as it is now: each entity of its type the context tracks and doesn't delete
        /// (Unchanged, Modified or Added) once, in some order, and every one. No two have the same value of the key or
        /// of an alternate key: EF keeps an identity map for each, and throws where a second instance would be tracked,
        /// or where it detects a tracked one's key changed to another's, as reading Local does. (Entities added whose
        /// key is still to be generated all have it unset.)
        /// </summary>
        private LSeq LocalView(IPropertyReferenceOperation local)
        {
            var set = Unconverted(local.Instance);
            if (_failed == null || !(TableOf(set) is DbTable t) || t.NoTracking || t.IgnoreFilters ||
                !(set is IPropertyReferenceOperation || set is IInvocationOperation { TargetMethod.Name: "Set" }))
            {
                throw new NotTranslated("EF's Local of " + set.Syntax);
            }
            var e = t.Entity;
            var ctxOp = (set as IPropertyReferenceOperation)?.Instance ?? ((IInvocationOperation)set).Instance;
            var c = Once(ctxOp);
            NotNullHere(c, ctxOp, local.Syntax);
            var at = local.Syntax;
            // (reading it detects changes)
            LinksDetected(c, at);
            var el = new KVar(LinqMap("[int]Ref"));
            var idx = new KVar(LinqMap("[Ref]int"));
            var n = Declare("t$" + _temps++, KernelTypes.Compilation.GetSpecialType(SpecialType.System_Int32));
            Emit(KHavoc.Of(n));
            var len = new KVar(n);
            var known = _known;
            _known = null;
            ShapeFact(Le(KLit.Zero, len), at);
            var i2 = Atom();
            ShapeFact(Over(KLit.Zero, len, i2, EachTracked(i2, idx, el, e, c)), at);
            ShapeFact(Implies(Lt(KLit.Zero, len), EachTracked(KLit.Zero, idx, el, e, c)), at);
            var y = new KVar("y$");
            ShapeFact(KQuant.ForAll(
                "y$",
                "Ref",
                Implies(AndAlso(Isa(y, e), IsLive(y, c)),
                AndAll(new KExpr[] { Le(KLit.Zero, Sel(idx, y)), Lt(Sel(idx, y), len), Eq(Sel(el, Sel(idx, y)), y) }))), at);
            foreach (var key in e.Keys.Where(Compared))
            {
                var (a, b) = (Atom(), Atom());
                var same = KeyColumnsEqual(key, Sel(el, a), Sel(el, b));
                var apart = OrElse(Not(same), KeyUnset(e, key, Sel(el, a)));
                ShapeFact(Over(KLit.Zero, len, a, Over(KLit.Zero, len, b, OrElse(Eq(a, b), apart))), at);
            }
            _known = known;
            var i = Atom();
            return new LSeq
            {
                Length = len,
                Elem = KAbs.Of(i, Sel(el, i)),
                Type = e.Type,
            };
        }

        private KExpr EachTracked(KExpr i, KVar idx, KVar el, EfModel.Entity e, KExpr c) => AndAll(new[] { Eq(Sel(idx, Sel(el, i)), i), Ne(Sel(el, i), Null), Isa(Sel(el, i), e), IsLive(Sel(el, i), c) });

        private KExpr IsLive(KExpr y, KExpr c) => LiveAs(State(c, y));

        private static KExpr LiveAs(KExpr state) => AndAlso(Ne(state, I(EfDetached)), Ne(state, I(Deleted)));

        private static bool IsLocalView(IOperation op) =>
            Unconverted(op) is IPropertyReferenceOperation { Property.Name: "Local", Instance: { } i } && DbSetEntity(Unconverted(i).Type) != null;

        // ------------------------------------------------------------------ properties, assignments, calls

        /// <summary>
        /// The context of a !db.ChangeTracker.HasChanges(), a conjunct of a specification: the tracker's record says
        /// what may be unsaved, so that nothing is can be said by it, and that something is can't.
        /// </summary>
        private static IOperation NothingUnsaved(IOperation e)
        {
            if (!(e is IUnaryOperation { OperatorKind: UnaryOperatorKind.Not } not && Unconverted(not.Operand) is IInvocationOperation { TargetMethod.Name: "HasChanges", Instance: { } tracker } &&
                  Unconverted(tracker) is IPropertyReferenceOperation { Property.Name: "ChangeTracker", Instance: { } db } && KernelTypes.Ef.IsContextType(db.Type)))
            {
                return null;
            }
            var up = e.Parent;
            while (up is IConversionOperation or IParenthesizedOperation or IArgumentOperation or IBinaryOperation { OperatorKind: BinaryOperatorKind.ConditionalAnd })
            {
                up = up.Parent;
            }
            return up is IInvocationOperation said && SpecSymbols.IsSpecClass(said.TargetMethod.ContainingType) && said.Type?.SpecialType == SpecialType.System_Void ? db : null;
        }

        /// <summary>A context's Database.CurrentTransaction compared with null: the context, and whether one open makes it true (else null).</summary>
        private static (IOperation db, bool open)? OpenTransaction(IOperation e)
        {
            static bool IsNull(IOperation x) => x?.ConstantValue is { HasValue: true, Value: null };
            var (read, open) = e switch
            {
                IBinaryOperation { OperatorKind: BinaryOperatorKind.Equals or BinaryOperatorKind.NotEquals } b when IsNull(b.LeftOperand) || IsNull(b.RightOperand) =>
                    (IsNull(b.LeftOperand) ? b.RightOperand : b.LeftOperand, b.OperatorKind == BinaryOperatorKind.NotEquals),
                IIsPatternOperation { Pattern: IConstantPatternOperation p } i when IsNull(p.Value) => (i.Value, false),
                IIsPatternOperation { Pattern: INegatedPatternOperation { Pattern: IConstantPatternOperation p } } i when IsNull(p.Value) => (i.Value, true),
                _ => (null, false),
            };
            return read != null && Unconverted(read) is IPropertyReferenceOperation { Property.Name: "CurrentTransaction", Instance: { } facade } &&
                Unconverted(facade) is IPropertyReferenceOperation { Property.Name: "Database", Instance: { } db } && KernelTypes.Ef.IsContextType(db.Type) ? (db, open) : null;
        }

        /// <summary>Database.CurrentTransaction, Entry(o).State: their values (null for another property).</summary>
        private KExpr TrackerRead(IPropertyReferenceOperation pr)
        {
            if (_failed == null || pr.Instance == null)
            {
                return null;
            }
            if (pr.Property.Name == "CurrentTransaction" && Unconverted(pr.Instance) is IPropertyReferenceOperation { Property.Name: "Database", Instance: { } db } && KernelTypes.Ef.IsContextType(db.Type))
            {
                var c = Once(db);
                NotNullHere(c, db, pr.Syntax);
                var t = Declare("t$" + _temps++, pr.Type);
                Emit(KHavoc.Of(t));
                Emit(KAssume.Of(Eq(Ne(new KVar(t), Null), InTx(c)), Why.Library));
                return new KVar(t);
            }
            // (a local view's Count)
            if (pr.Property.Name == "Count" && IsLocalView(pr.Instance))
            {
                return LocalView((IPropertyReferenceOperation)Unconverted(pr.Instance)).Length;
            }
            return null;
        }

        /// <summary>Entry(o).State = s: as Add, Attach, Update or Remove, by the state (Detached stops tracking). False for another assignment.</summary>
        private bool TrackerAssign(IOperation target, KExpr value)
        {
            if (_failed == null || target is not IPropertyReferenceOperation { Instance: { } held } pr || !IsEntryType(held.Type))
            {
                return false;
            }
            // (asked before its value is read, for a State known here: a column's value is read first)
            if (pr.Property.Name == "CurrentValue" && value == null)
            {
                return false;
            }
            // (a column's value: the entity's property written, where the column is known and the class has it)
            if (pr.Property.Name == "CurrentValue" && value != null && StaticColumn(held) is { p: { } column } set)
            {
                var (by, of, _) = EntryParts(held, null, spec: false);
                WriteColumn(column, RefOnce(by), RefOnce(of), set.e, value, target.Syntax);
                return true;
            }
            // (a shadow column that is only a value: none is kept of it, each read is one not known, and what tracks the
            // entity is told as of any column's write)
            if (pr.Property.Name == "CurrentValue" && value != null && StaticColumn(held) is { p: null, shadow: { } name } hidden && hidden.e.ShadowPlain.Contains(name) &&
                SymbolEqualityComparer.Default.Equals(pr.Type, hidden.type))
            {
                var (_, of, _) = EntryParts(held, null, spec: false);
                var row = RefOnce(of);
                if (IsNullable(hidden.type) && hidden.e.ShadowNotNull.Contains(name))
                {
                    Emit(KCheck.Of(NotNull(value), "CSV1014", target.Syntax, $"'{target.Syntax}' is set to a value that might be null, and the column {name} isn't nullable"));
                }
                ColumnWritten(row, new[] { hidden.e });
                return true;
            }
            if (pr.Property.Name == "CurrentValue" && value != null && ColumnOfParameter(held) is var (column1, type1) && SymbolEqualityComparer.Default.Equals(pr.Type, type1))
            {
                WriteColumnOfAny(column1, type1, RefOnce(EntryParts(held, null, spec: false).o), value, target.Syntax);
                return true;
            }
            if (pr.Property.Name != "State" || IsPropertyEntry(held.Type))
            {
                throw new NotTranslated("EF's " + pr.Property.Name + " of an entry, set");
            }
            var (c0, o0, e) = EntryParts(held, null, spec: false);
            var c = RefOnce(c0);
            var o = RefOnce(o0);
            var at = target.Parent?.Syntax ?? target.Syntax;
            // (of a type parameter, or an entry that doesn't say of what)
            if (e == null)
            {
                TrackAny(target.Parent is ISimpleAssignmentOperation { Value.ConstantValue: { HasValue: true, Value: int to } } ? to switch
                {
                    Modified => "Modified",
                    Added => "Add",
                    Deleted => "Remove",
                    Unchanged => "Unchanged",
                    EfDetached => "Detached",
                    _ => "Any",
                }
                : "Any", c, o, at);
                return true;
            }
            if (target.Parent is ISimpleAssignmentOperation a && a.Value.ConstantValue.HasValue && a.Value.ConstantValue.Value is int s)
            {
                switch (s)
                {
                    case Modified:
                        TrackAs(c, o, e, Modified, at);
                        return true;
                    case Added:
                        Track("Add", c, o, e, at);
                        return true;
                    case Deleted:
                        Track("Delete", c, o, e, at);
                        return true;
                    case Unchanged:
                        TrackAs(c, o, e, Unchanged, at);
                        return true;
                    case EfDetached:
                        SetStates(c, Store(States(c), o, I(EfDetached)));
                        return true;
                }
            }
            // (a state not known here: anything)
            SetStates(c, Store(States(c), o, value));
            KeysMayFollow(c, at);
            NavigationsMayChange(Reached(new[] { e }), at, (y, _) => Ne(State(c, y), I(EfDetached)), _ => KLit.True, c, linksOnly: false);
            Touched(o, new[] { e }, handedTo: c);
            var u = Declare("t$" + _temps++, KernelTypes.Compilation.GetSpecialType(SpecialType.System_Boolean));
            Emit(KHavoc.Of(u));
            SetUnsaved(c, new KVar(u));
            return true;
        }

        /// <summary>Entry(o).State = Modified or Unchanged: this entity alone (not its graph), checked for a clash as Attach is.</summary>
        private void TrackAs(KExpr c, KExpr o, EfModel.Entity e, int state, SyntaxNode at)
        {
            UsableContext(c, at);
            Emit(KAssume.Of(OfType(o, e), Why.Typed));
            TrackerCheck(OrElse(Ne(State(c, o), I(EfDetached)), NoOtherWithAKey(c, o, e, generated: false)), "CSV1033", at,
                $"'{at}' may meet another {e.Type.Name} with {SameKey(e)} that the context already tracks, and EF throws: use the tracked one, or a context that tracks none");
            if (state == Modified)
            {
                TokensAsRead(c, o, e, at, "Mark it modified first, then change it");
            }
            var before = StatesNow(c);
            SetStates(c, Store(States(c), o, I(state)));
            Touched(o, new[] { e }, handedTo: c);
            KeysMayFollow(c, at);
            NavigationsMayLink(c, new[] { e }, at, when: Eq(Sel(before, o), I(EfDetached)));
            if (state == Modified)
            {
                SetUnsaved(c, KLit.True);
            }
            Generate(c, before, new[] { e }, at);
        }

        /// <summary>
        /// A write of an entity's column: for every context tracking the entity unchanged, it is now modified, with changes
        /// to save. (A row version's write is checked in Lowering.Ef, CSV1034.)
        /// </summary>
        private void TrackerFieldWrite(ISymbol field, KExpr o, ITypeSymbol of, SyntaxNode at, bool building = false)
        {
            if (_failed == null || o == null || !(field is IPropertySymbol p))
            {
                return;
            }
            // (the entity it is a column of, or those that inherit it: of a base that isn't one, IdentityUser<TKey>)
            var entities = KernelTypes.Ef.EntityOf(p.ContainingType) is EfModel.Entity own ? new List<EfModel.Entity> { own }
                : KernelTypes.Ef.Entities.Where(x => Inherits(x.Type, p.ContainingType)).ToList();
            if (entities.Count == 0)
            {
                return;
            }
            // (a library base's column, of an entity a library's OnModelCreating configures unread: a row version, maybe)
            if (p.DeclaringSyntaxReferences.Length == 0 && entities.FirstOrDefault(x => x.Unread) is EfModel.Entity unread)
            {
                throw new NotTranslated($"a write of {p.Name}, of {unread.Type.Name}, which a library's OnModelCreating configures (its row versions aren't known)");
            }
            // (a row version is the database's to set, CSV1034)
            if (entities.Any(x => x.RowVersions.Contains(p.OriginalDefinition) || x.RowVersions.Contains(p)))
            {
                Emit(KCheck.Of(
                    KLit.False,
                    "CSV1034",
                    at,
                    notAssumedAfter: true,
                    message: $"'{at}' writes {p.Name}, a row version: the database sets it on every write, and EF checks the row against the value read"));
            }
            // (a key's, or an alternate key's: EF throws at the next DetectChanges where a context tracks it, unless added.
            // An added entity is tracked by the new value, and EF throws where another instance has it. A constructor's
            // object isn't tracked yet)
            if (entities.FirstOrDefault(x => x.IsKeyProperty(p)) is EfModel.Entity keyed && !building)
            {
                var t = new KVar("c$");
                var written = keyed.Keys.Where(k => k.Any(q => SymbolEqualityComparer.Default.Equals(q.OriginalDefinition, p.OriginalDefinition)));
                var added = AndAlso(Eq(State(t, o), I(Added)), AndAll(written.Select(key => NoOtherWithKey(t, o, keyed, key))));
                TrackerCheck(KQuant.ForAll("c$", "Ref", OrElse(Eq(State(t, o), I(EfDetached)), added)), "CSV1033", at,
                    $"'{at}' changes {p.Name}, part of a key of {keyed.Type.Name}, of an entity a context may track: EF throws where it detects the change (of an added entity, where the context tracks another with the new value). Make a new entity, or delete and add");
            }
            // (a constructor's object isn't tracked yet: no context's state changes)
            if (building)
            {
                return;
            }
            // (the object written is of its expression's type: an entity of that type, or of the nearest entity above
            // it; of a class that is none, one of the entities that have the column)
            EfModel.Entity typed = null;
            for (var b = of; b != null && typed == null; b = b.BaseType)
            {
                typed = KernelTypes.Ef.EntityOf(b);
            }
            ColumnWritten(o, typed != null ? new[] { typed } : entities);
        }

        /// <summary>A column of an entity was written: each context that tracks it has changes to save, and tracks it modified where it was unchanged.</summary>
        private void ColumnWritten(KExpr o, IReadOnlyCollection<EfModel.Entity> entities)
        {
            Touched(o, entities);
            var c = new KVar("c$");
            Emit(KRow.Of(UnsavedMap, null, MapLambda("c$", "Ref", OrElse(Ne(Sel(StateMap, c, o), I(EfDetached)), Unsaved(c)))));
            Emit(KRow.Of(
                StateMap,
                null,
                MapLambda("c$", "Ref",
        Store(States(c), o, Ite(Eq(Sel(StateMap, c, o), I(Unchanged)), I(Modified), Sel(StateMap, c, o))))));
        }

        /// <summary>Is the type, or one of its bases, of this definition?</summary>
        private static bool Inherits(ITypeSymbol t, ITypeSymbol of)
        {
            for (var b = t; b != null; b = b.BaseType)
            {
                if (SymbolEqualityComparer.Default.Equals(b.OriginalDefinition, of.OriginalDefinition))
                {
                    return true;
                }
            }
            return false;
        }

        /// <summary>A new entity: no context tracks it yet.</summary>
        private void NewEntity(ITypeSymbol type, KExpr o, SyntaxNode at)
        {
            if (_failed != null && KernelTypes.Ef?.EntityOf(type) != null)
            {
                Emit(KSpecStmt.AssumedFree(KQuant.ForAll("c$", "Ref", Eq(State(new KVar("c$"), o), I(EfDetached))), at, argumentAt: at));
            }
        }

        /// <summary>Rows read with tracking: tracked from here on (unchanged, those it didn't track).</summary>
        private void TrackedRows(KExpr c, KExpr isRow)
        {
            if (_failed == null)
            {
                return;
            }
            var y = new KVar("y$");
            SetStates(c, MapLambda("y$", "Ref", Ite(AndAlso(isRow, Eq(State(c, y), I(EfDetached))), I(Unchanged), State(c, y))));
        }

        /// <summary>Rows read without tracking: read by the context, with their tokens as they are (for CSV1034).</summary>
        private void ReadRows(KExpr c, EfModel.Entity e, KExpr isRow)
        {
            if (_failed == null || e.Tokens.Count == 0)
            {
                return;
            }
            var y = new KVar("y$");
            Emit(KAssign.Of(_read, Store(_read, c, MapLambda("y$", "Ref", OrElse(isRow, Sel(_read, c, y))))));
            for (int j = 0; j < e.Tokens.Count; j++)
            {
                // (a token of a type the kernel doesn't have isn't kept: an Attach or Update that would check it isn't translated)
                if (!IsField(e.Tokens[j]))
                {
                    continue;
                }
                var map = TokenRead(e, j);
                _p.AddField(e.Tokens[j].OriginalDefinition);
                Emit(KAssign.Of(
                    map,
                    Store(map, c, MapLambda("y$", "Ref",
            Ite(isRow, ColumnOf(e.Tokens[j], y), Sel(map, c, y))))));
            }
        }

        /// <summary>What a method of the program may do to a context that outlasts it, read from its code (and its callees').</summary>
        private sealed class EfEffects
        {
            public bool Breaks, Saves, BulkUpdates;
            /// <summary>It may have EF set columns of an entity, by an entry's values (SetValues, CurrentValue, Reload); or foreign keys, by what a context comes to track or delete.</summary>
            public bool SetsColumns, SetsForeignKeys;

            /// <summary>What a member it runs does to entities, it does.</summary>
            public void Sets(EfEffects by)
            {
                SetsColumns |= by.SetsColumns;
                SetsForeignKeys |= by.SetsForeignKeys;
            }
            /// <summary>It may run an operation of EF's, or code whose body isn't seen (a virtual or interface member, a delegate), which may.</summary>
            public bool Operates;
            /// <summary>Its code is read through (EfEffectsOf); and the callers, still being read then, whose effects it is short of.</summary>
            public bool Made;
            public readonly HashSet<IMethodSymbol> Lacks = new HashSet<IMethodSymbol>(SymbolEqualityComparer.Default);
        }

        /// <summary>A member of EF's: its code is EF's, which the tracker models (an override of the program's is a member of its own).</summary>
        private static bool OfEfAlone(IMethodSymbol m) =>
            m.DeclaringSyntaxReferences.Length == 0 &&
            (IsEfMethod(m) || m.ContainingType != null && (KernelTypes.Ef.IsContextType(m.ContainingType) || IsTransactionType(m.ContainingType)));

        /// <summary>Is the member's code not the one a call of it runs: abstract, an interface's, or one a class may override?</summary>
        private static bool Dispatched(IMethodSymbol m) =>
            m.IsAbstract || m.IsVirtual || m.IsOverride && !m.IsSealed && m.ContainingType?.IsSealed != true || m.ContainingType?.TypeKind == TypeKind.Interface;

        /// <summary>
        /// The entity types a graph that starts at an e may hold: what its members lead to (a field or a property of an
        /// entity's type, or a collection of one; EF's navigations are among them), and so on; with each type, those
        /// that derive from it.
        /// </summary>
        private static List<EfModel.Entity> Reached(IEnumerable<EfModel.Entity> from)
        {
            var seen = from.Distinct().ToList();
            void Add(ITypeSymbol t)
            {
                if (KernelTypes.Ef.EntityOf(t) is EfModel.Entity to && !seen.Contains(to))
                {
                    seen.Add(to);
                }
            }
            for (int i = 0; i < seen.Count; i++)
            {
                foreach (var derived in KernelTypes.Ef.Entities.Where(x => Inherits(x.Type, seen[i].Type)))
                {
                    Add(derived.Type);
                }
                for (var b = seen[i].Type; b != null; b = b.BaseType)
                {
                    foreach (var member in b.GetMembers().Where(x => !x.IsStatic))
                    {
                        var type = member switch { IFieldSymbol f => f.Type, IPropertySymbol q => q.Type, _ => null };
                        Add(type);
                        Add(type is IArrayTypeSymbol a ? a.ElementType : null);
                        foreach (var argument in (type as INamedTypeSymbol)?.TypeArguments ?? System.Collections.Immutable.ImmutableArray<ITypeSymbol>.Empty)
                        {
                            Add(argument);
                        }
                    }
                }
            }
            return seen;
        }

        /// <summary>
        /// The entity types whose state an operation on an e's graph may change: what the graph may hold; and, of
        /// Remove, what its cascade reaches, the dependents by a foreign key, with or without a navigation (null,
        /// any, where the model isn't EF's own: its foreign keys aren't all known).
        /// </summary>
        private static List<EfModel.Entity> Changed(string how, EfModel.Entity e)
        {
            if (how is not ("Remove" or "Delete"))
            {
                return Reached(new[] { e });
            }
            if (!KernelTypes.Ef.FromRuntime)
            {
                return null;
            }
            var seen = Reached(new[] { e });
            for (int i = 0; i < seen.Count; i++)
            {
                foreach (var next in Reached(seen[i].Dependents).Where(x => !seen.Contains(x)).ToList())
                {
                    seen.Add(next);
                }
            }
            return seen;
        }

        /// <summary>
        /// A method that runs no operation of EF's, nor anything that might: what contexts track changes in it only by
        /// its writes of entities' columns (an unchanged entity is modified then).
        /// </summary>
        internal static bool OnlyWritesColumns(IMethodSymbol m) =>
            KernelTypes.Ef != null && !m.IsVirtual && !m.IsAbstract && m.ContainingType?.TypeKind != TypeKind.Interface &&
            !(m.IsOverride && !m.IsSealed && !m.ContainingType.IsSealed) && !EfEffectsOf(m).Operates;

        /// <summary>A value of EF's: a context, a set, a query, an entry, a transaction, anything of its namespaces.</summary>
        private static bool OfEf(ITypeSymbol t) =>
            t != null && (KernelTypes.Ef.IsContextType(t) || t.ContainingNamespace?.ToDisplayString().StartsWith("Microsoft.EntityFrameworkCore") == true ||
                          t.Name is "IQueryable" or "IOrderedQueryable" || t.AllInterfaces.Any(i => i.Name == "IQueryable"));

        private static readonly Dictionary<IMethodSymbol, EfEffects> _efEffects = new Dictionary<IMethodSymbol, EfEffects>(SymbolEqualityComparer.Default);

        /// <summary>The summaries made short of a method still being summarized (a cycle of calls).</summary>
        private static readonly List<IMethodSymbol> _efEffectsShort = new List<IMethodSymbol>();

        /// <summary>
        /// The summary of a method: its own code's effects and its callees'. One is made at a time. In a cycle of
        /// calls, a callee's is short of the callers' still being made (Lacks); it serves those, and is made again
        /// once the caller it lacks is.
        /// </summary>
        private static EfEffects EfEffectsOf(IMethodSymbol m)
        {
            m = m.OriginalDefinition;
            lock (_efEffects)
            {
                if (_efEffects.TryGetValue(m, out var known))
                {
                    return known;
                }
                var e = new EfEffects();
                _efEffects[m] = e;
                Summarize(m, e);
                e.Made = true;
                e.Lacks.Remove(m);
                foreach (var callee in _efEffectsShort.Where(x => _efEffects[x].Lacks.Contains(m)).ToList())
                {
                    _efEffects.Remove(callee);
                    _efEffectsShort.Remove(callee);
                }
                if (e.Lacks.Count > 0)
                {
                    _efEffectsShort.Add(m);
                }
                return e;
            }
        }

        /// <summary>A callee's summary, for a caller's: what it lacks, the caller's lacks too.</summary>
        private static EfEffects Called(IMethodSymbol callee, EfEffects by)
        {
            var inner = EfEffectsOf(callee);
            if (!inner.Made)
            {
                by.Lacks.Add(callee.OriginalDefinition);
            }
            by.Lacks.UnionWith(inner.Lacks);
            return inner;
        }

        private static void Summarize(IMethodSymbol m, EfEffects e)
        {
            foreach (var r in m.DeclaringSyntaxReferences)
            {
                var node = r.GetSyntax();
                var model = KernelTypes.Compilation.ModelOf(node.SyntaxTree);
                // (anything of EF's in its hands may be run: a context, a set or a query it enumerates, an entry; and
                // the program's members it reaches other than by a call, a constructor's body or a property's)
                foreach (var x in node.DescendantNodes().OfType<ExpressionSyntax>())
                {
                    if (!(x is SimpleNameSyntax or MemberAccessExpressionSyntax or InvocationExpressionSyntax or BaseObjectCreationExpressionSyntax or ThisExpressionSyntax or ElementAccessExpressionSyntax))
                    {
                        continue;
                    }
                    var type = model.GetTypeInfo(x).Type;
                    // (what a dynamic runs is found as the program runs: any of it)
                    if (type is IDynamicTypeSymbol)
                    {
                        e.Operates = e.Saves = e.BulkUpdates = e.Breaks = e.SetsColumns = e.SetsForeignKeys = true;
                    }
                    if (OfEf(type))
                    {
                        e.Operates = true;
                    }
                    foreach (var reached in model.GetSymbolInfo(x).Symbol switch
                    {
                        IMethodSymbol { MethodKind: MethodKind.Constructor } made => new[] { made },
                        IPropertySymbol property => new[] { property.GetMethod, property.SetMethod },
                        _ => new IMethodSymbol[0],
                    })
                    {
                        if (reached != null && reached.DeclaringSyntaxReferences.Length > 0 && !SymbolEqualityComparer.Default.Equals(reached.OriginalDefinition, m))
                        {
                            var member = Called(reached, e);
                            e.Operates |= reached.IsAbstract || reached.IsVirtual || reached.IsOverride || member.Operates;
                            e.Sets(member);
                        }
                    }
                }
                // (an entry's value or state set)
                foreach (var set in node.DescendantNodes().OfType<AssignmentExpressionSyntax>())
                {
                    if (model.GetSymbolInfo(set.Left).Symbol is IPropertySymbol p && p.DeclaringSyntaxReferences.Length == 0 && OfEf(p.ContainingType))
                    {
                        e.SetsColumns |= p.IsIndexer || p.Name == "CurrentValue";
                        e.SetsForeignKeys |= p.Name == "State";
                    }
                }
                foreach (var inv in node.DescendantNodes().OfType<InvocationExpressionSyntax>())
                {
                    if (!(model.GetSymbolInfo(inv).Symbol is IMethodSymbol called))
                    {
                        continue;
                    }
                    var name = Plain(called);
                    // (in a try whose catch doesn't throw again: a failure there may be swallowed)
                    bool swallowed = inv.Ancestors().OfType<TryStatementSyntax>().Any(t => t.Block.Span.Contains(inv.Span) &&
                        t.Catches.Any(c => !c.Block.DescendantNodes().OfType<ThrowStatementSyntax>().Any()));
                    if (IsEfMethod(called) || called.ContainingType != null && KernelTypes.Ef.IsContextType(called.ContainingType) || IsTransactionType(called.ContainingType))
                    {
                        e.Operates = true;
                        e.SetsColumns |= name is "SetValues" or "Reload";
                        e.SetsForeignKeys |= name is "Add" or "AddRange" or "Attach" or "AttachRange" or "Update" or "UpdateRange" or "Remove" or "RemoveRange";
                        if (name == "SaveChanges")
                        {
                            e.Saves = true;
                            if (swallowed)
                            {
                                e.Breaks = true;
                            }
                        }
                        else if (name == "Commit" && swallowed || name == "Rollback")
                        {
                            e.Breaks = true;
                        }
                        else if (name is "ExecuteUpdate" or "ExecuteDelete" || name.StartsWith("ExecuteSql", System.StringComparison.Ordinal))
                        {
                            e.BulkUpdates = true;
                        }
                        // (a member of the program's own context: what its code does, too)
                        if (called.DeclaringSyntaxReferences.Length > 0 && !SymbolEqualityComparer.Default.Equals(called.OriginalDefinition, m))
                        {
                            var own = Called(called, e);
                            e.Saves |= own.Saves;
                            e.BulkUpdates |= own.BulkUpdates;
                            e.Sets(own);
                            e.Breaks |= own.Breaks || own.Saves && swallowed;
                        }
                    }
                    else if (called.MethodKind == MethodKind.DelegateInvoke)
                    {
                        e.Operates = true;
                    }
                    else if (called.DeclaringSyntaxReferences.Length > 0 && !SymbolEqualityComparer.Default.Equals(called.OriginalDefinition, m))
                    {
                        var inner = Called(called, e);
                        e.Operates |= inner.Operates || called.IsAbstract || called.IsVirtual || called.IsOverride || called.ContainingType?.TypeKind == TypeKind.Interface;
                        e.Saves |= inner.Saves;
                        e.BulkUpdates |= inner.BulkUpdates;
                        e.Sets(inner);
                        e.Breaks |= inner.Breaks || inner.Saves && swallowed;
                    }
                }
            }
        }

        /// <summary>
        /// After a call of the program's: what it may have done to any context, in this method's record. It may have
        /// broken one, saved outside the transaction the caller had open, or changed rows the caller tracks.
        /// </summary>
        /// <summary>
        /// Before a call of the program's that may save (its code, or code not seen: a virtual or interface member's):
        /// what this method changed holds its invariants, as at a save of its own.
        /// </summary>
        private void BeforeACallThatMaySave(IMethodSymbol callee, SyntaxNode at)
        {
            if (_touched == null || callee == null || callee.DeclaringSyntaxReferences.Length == 0 || !EfEffectsOf(callee).Saves && !Dispatched(callee))
            {
                return;
            }
            SavedValid(null, at, $"'{callee.Name}' may save");
        }

        private void TrackerCallEffects(IMethodSymbol callee, SyntaxNode at)
        {
            if (_failed == null || callee == null || callee.DeclaringSyntaxReferences.Length == 0)
            {
                return;
            }
            var e = EfEffectsOf(callee);
            var c = new KVar("c$");
            // (a navigation this method changed, or the callee, may have been detected in it)
            if (e.Operates)
            {
                KeysMayFollow(null, _decl);
                // (the callee takes the navigations it is given to be detected: what it says of them isn't so where this
                // method left a change of one)
                if ((LinksBefore(at) & (Links.References | Links.Collections)) != 0)
                {
                    NavigationsMayChange(null, _decl, (_, _) => KLit.True, _ => KLit.True, null, linksOnly: false);
                }
            }
            if (e.Breaks)
            {
                var may = new KVar(LinqMap("[Ref]bool"));
                Emit(KAssign.Of(_failed, MapLambda("c$", "Ref", OrElse(Sel(may, c), Failed(c)))));
            }
            if (e.Saves)
            {
                var may = new KVar(LinqMap("[Ref]bool"));
                Emit(KAssign.Of(
                    _savedAlone,
                    MapLambda("c$", "Ref",
            OrElse(AndAlso(Sel(may, c), Not(InTx(c))), Sel(_savedAlone, c)))));
            }
            if (e.BulkUpdates)
            {
                var may = new KVar(LinqMap("[Ref][Ref]bool"));
                Emit(KAssign.Of(
                    _stale,
                    MapLambda("c$", "Ref", MapLambda("o$", "Ref",
            OrElse(Sel(may, c, new KVar("o$")), Sel(_stale, c, new KVar("o$")))))));
            }
        }
    }
}
