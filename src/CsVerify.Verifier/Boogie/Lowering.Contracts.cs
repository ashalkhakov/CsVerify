using System;
using System.Collections.Generic;
using System.Linq;
using CsVerify.Analyzers;
using Microsoft.CodeAnalysis;
using Microsoft.CodeAnalysis.CSharp;
using Microsoft.CodeAnalysis.CSharp.Syntax;
using Microsoft.CodeAnalysis.Operations;
using static CsVerify.Verifier.Boogie.KernelTypes;
using static CsVerify.Verifier.Boogie.KOp;

namespace CsVerify.Verifier.Boogie
{
    /// <summary>Contracts: a method's requires, ensures, frames and measures as kernel specifications; callees' signatures; predicates and invariants.</summary>
    internal sealed partial class Lowering
    {
        /// <summary>
        /// A data type's invariant's body, of the value "this" (its own fields only: an invariant that calls anything, or
        /// reads anything but its fields, isn't translated).
        /// </summary>
        public static KExpr InvariantBody(IMethodSymbol inv, Func<IMethodSymbol, bool> isFunction, Func<string, string> literal, Func<IMethodSymbol, Contract> contractOf)
        {
            var c = contractOf(inv);
            if (c.PureBody == null)
            {
                throw new NotTranslated("an invariant without an expression body: " + inv.Name);
            }
            if (c.PureBody.DescendantsAndSelf().Any(o => o is IInvocationOperation call && !IsOfValues(call, isFunction) || o is IFieldReferenceOperation ||
                                                       o is IPropertyReferenceOperation pr && !(pr.Instance != null && IsData(pr.Instance.Type) && DataTypes.IsDataField(pr.Property.OriginalDefinition)) &&
                                                       !IsViewsObject(pr) && !(pr.Property.Name == "Value" && pr.Instance is IPropertyReferenceOperation inner && IsViewsObject(inner))))
            {
                // (one that reads mutable state is reported, from its declaration, by StaticChecks;
                // a value's validity then says nothing of it, which is sound, and a construction still checks it)
                return KLit.True;
            }
            var l = new Lowering(inv, c, null, c.Model, null, _ => false, isFunction, literal, contractOf);
            return l.Spec(c.PureBody, null);
        }

        // (a function it calls is of values alone: static, its parameters data or scalars, as the record's are)
        private static bool IsOfValues(IInvocationOperation call, Func<IMethodSymbol, bool> isFunction) => IntegerMath(call) ||
            isFunction(call.TargetMethod) && call.TargetMethod.IsStatic && call.TargetMethod.Parameters.All(x => x.RefKind == RefKind.None && (Scalar(x.Type) || IsData(x.Type)));

        /// <summary>
        /// The argument a record's header gives a parameter of its base's constructor, over the record's own
        /// constructor's parameters (Ind(Fact Prev) : Fact(Prev.N + 1, ...)).
        /// </summary>
        public static KExpr BaseArgument(INamedTypeSymbol c, IParameterSymbol parameter, Func<IMethodSymbol, bool> isFunction, Func<string, string> literal, Func<IMethodSymbol, Contract> contractOf)
        {
            var def = DataTypes.Def(c);
            var decl = def.DeclaringSyntaxReferences.Select(r => r.GetSyntax()).OfType<RecordDeclarationSyntax>()
                .FirstOrDefault(d => d.BaseList?.Types.OfType<PrimaryConstructorBaseTypeSyntax>().Any() == true);
            var baseType = decl?.BaseList.Types.OfType<PrimaryConstructorBaseTypeSyntax>().First() ?? throw new NotTranslated($"the base constructor's '{parameter.Name}' without its argument: {def.Name}");
            var ctor = DataTypes.PrimaryConstructor(def);
            var model = KernelTypes.Compilation.ModelOf(decl.SyntaxTree);
            var call = model.GetOperation(baseType)?.DescendantsAndSelf().OfType<IInvocationOperation>().FirstOrDefault(i => i.TargetMethod.MethodKind == MethodKind.Constructor)
                       ?? throw new NotTranslated("a base constructor call not found: " + c.Name);
            var arg = call.Arguments.FirstOrDefault(a => SymbolEqualityComparer.Default.Equals(a.Parameter?.OriginalDefinition, parameter.OriginalDefinition))
                      ?? throw new NotTranslated($"the base constructor's '{parameter.Name}' without its argument: {def.Name}");
            var l = new Lowering(ctor, contractOf(ctor), decl, model, null, _ => false, isFunction, literal, contractOf);
            return l.Spec(arg.Value, null);
        }

        /// <summary>A callee's contract alone (its requires and its measure, over its parameters): what a call of it is checked against.</summary>
        public static KProcedure Signature(IMethodSymbol m, Contract contract, Func<IMethodSymbol, bool> isFunction, Func<string, string> literal = null, Func<IMethodSymbol, Contract> contractOf = null)
        {
            var l = new Lowering(m, contract, null, null, null, _ => false, isFunction, literal, contractOf);
            // (a local function's: what it captures, inputs of its own, which its contract may name)
            if (IsNested(m) && KernelTypes.NestedGraphs != null && KernelTypes.NestedGraphs.TryGetValue(m.OriginalDefinition, out var lg))
            {
                l.Captures(lg);
            }
            // (the permissions its postconditions give back, and a predicate's body, for folding and unfolding it)
            ContractOf(l, contract);
            l.Framed(contract);
            if ((SpecSymbols.IsPredicate(m) || isFunction(m) && !Engine.IsOverridable(m)) && contract.PureBody != null)
            {
                // (a function whose expression is no specification's is of its contract alone, as its callers see it: its
                // own procedure says why it isn't verified)
                try
                {
                    l.DefinedBy(l.Spec(contract.PureBody, null));
                }
                catch (NotTranslated) when (!SpecSymbols.IsPredicate(m))
                {
                }
            }
            else if (isFunction(m) && !Engine.IsOverridable(m) && contract.PureStatements != null)
            {
                l.DefinedBy(l.PureStatements(contract.PureStatements, 0));
            }
            return l._p;
        }

        /// <summary>
        /// A function's body is its definition. One that may throw (Partial) is defined where it doesn't: its domain,
        /// which its procedure, where it returns, was in.
        /// </summary>
        private void DefinedBy(KExpr body)
        {
            _p.FunctionBody = body;
            if (body != null && !SpecSymbols.IsPredicate(_m) && Partial(_m))
            {
                _p.Partial = true;
                _p.AddEnsures(KSpec.Of(new KOp("$domain", body), _contract.Declaration ?? _decl));
            }
        }

        /// <summary>A read of the whole state: of a collection behind an interface, of a state function.</summary>
        internal static bool WholeStateRead(KExpr e) => e is KIfc || e is KOp { Op: "$state" } || e is KFnCall { Stub: true, Callee: { } read } && ReadsState(read);

        private sealed class WholeStateReads : KRewriter
        {
            public bool Found;

            protected override KExpr Rebuild(KExpr e)
            {
                Found |= WholeStateRead(e);
                return base.Rebuild(e);
            }
        }

        /// <summary>Does an expression read the whole state?</summary>
        internal static bool OfWholeState(KExpr e)
        {
            var reads = new WholeStateReads();
            reads.Visit(e);
            return reads.Found;
        }

        /// <summary>
        /// A function that may throw: its body has a throw, or reads a function that may. (JML's exceptional behaviour:
        /// code that calls it may see the exception; a specification may only read it where it returns.)
        /// </summary>
        private bool Partial(IMethodSymbol m, HashSet<IMethodSymbol> seen = null)
        {
            m = m.OriginalDefinition;
            if (!_isFunction(m) || Engine.IsOverridable(m) || !(_contractOf?.Invoke(m) is Contract c) || c.IsLemma)
            {
                return false;
            }
            var body = c.PureBody != null ? new[] { c.PureBody } : c.PureStatements;
            seen ??= new HashSet<IMethodSymbol>(SymbolEqualityComparer.Default);
            if (body == null || !seen.Add(m))
            {
                return false;
            }
            return body.SelectMany(b => b.DescendantsAndSelf()).Any(o => o is IThrowOperation ||
                // (a record built by a constructor that checks its arguments)
                o is IObjectCreationOperation { Constructor: { } made } && SpecSymbols.StoredChecks(made.ContainingType.OriginalDefinition).Count > 0 ||
                Called(o) is IMethodSymbol read && read.DeclaringSyntaxReferences.Length > 0 && Partial(read, seen));
        }

        /// <summary>The member an operation reads: a method called, a property's getter, a user-defined operator.</summary>
        private static IMethodSymbol Called(IOperation o) => o switch
        {
            IInvocationOperation i => i.TargetMethod,
            IPropertyReferenceOperation p => p.Property.GetMethod,
            IBinaryOperation b => b.OperatorMethod,
            IUnaryOperation u => u.OperatorMethod,
            IConversionOperation c => c.OperatorMethod,
            _ => null,
        };

        /// <summary>A throw where a value is expected: a value defined nowhere, so that what guards it bounds where a specification, or the function it is the body of, is defined.</summary>
        private static KExpr Thrown(ITypeSymbol type, SyntaxNode at) => new KCast
        {
            Value = Default(type),
            Test = KLit.False,
            At = at,
            Domain = true,
        };

        /// <summary>A member's read of a primary constructor's parameter: what the constructor set it to, as nothing assigns it after.</summary>
        private KExpr PrimaryRead(IParameterSymbol p)
        {
            if (!InSubset(p.Type) || p.RefKind != RefKind.None || !_p.HasThis)
            {
                throw new NotTranslated($"'{p.Name}', a primary constructor's parameter of {p.Type}");
            }
            if (PrimaryWritten(p))
            {
                throw new NotTranslated($"'{p.Name}', a primary constructor's parameter assigned after construction");
            }
            _p.AddFunction(PrimaryDeclaration(p));
            _p.PrimaryParameters.Add(p);
            return new KOp(PrimaryFunction(p), new KVar("this"));
        }

        /// <summary>
        /// The properties a record's primary constructor sets through its base records' (record Leaf(int X) : Point(X, 0)),
        /// each with what it is given: a parameter of this constructor, or a constant. Any other argument is left out.
        /// </summary>
        private static IEnumerable<(IPropertySymbol property, object value)> GivenToBases(IMethodSymbol ctor)
        {
            var given = ctor.Parameters.ToDictionary<IParameterSymbol, ISymbol, object>(p => p.OriginalDefinition, p => p, SymbolEqualityComparer.Default);
            while (ctor is { MethodKind: MethodKind.Constructor, ContainingType: { IsRecord: true, TypeKind: TypeKind.Class } t } &&
                   ctor.DeclaringSyntaxReferences.Select(r => r.GetSyntax()).OfType<TypeDeclarationSyntax>().FirstOrDefault() is { } declared &&
                   declared.BaseList?.Types.OfType<PrimaryConstructorBaseTypeSyntax>().FirstOrDefault() is { } call &&
                   KernelTypes.Compilation.ModelOf(call.SyntaxTree) is var model && model.GetSymbolInfo(call).Symbol is IMethodSymbol called)
            {
                var next = new Dictionary<ISymbol, object>(SymbolEqualityComparer.Default);
                foreach (var (a, k) in call.ArgumentList.Arguments.Select((a, k) => (a, k)))
                {
                    var to = a.NameColon == null ? called.Parameters.ElementAtOrDefault(k) : called.Parameters.FirstOrDefault(p => p.Name == a.NameColon.Name.Identifier.Text);
                    // (a conversion isn't what the parameter is: of its own type only)
                    if (to == null || to.IsParams || !SymbolEqualityComparer.Default.Equals(model.GetTypeInfo(a.Expression).Type, to.Type))
                    {
                        continue;
                    }
                    if (model.GetSymbolInfo(a.Expression).Symbol is IParameterSymbol p ? given.TryGetValue(p.OriginalDefinition, out var value)
                        : model.GetConstantValue(a.Expression) is { HasValue: true, Value: { } constant } && (value = constant) != null)
                    {
                        next[to.OriginalDefinition] = value;
                        if (PositionalField(to.OriginalDefinition) is IPropertySymbol property && InSubset(property.Type) && !property.Type.TypeKind.Equals(TypeKind.TypeParameter))
                        {
                            yield return (property, value);
                        }
                    }
                }
                given = next;
                ctor = called.OriginalDefinition;
            }
        }

        /// <summary>
        /// The contract: its requires, its ensures (an inherited one where its precondition was weakened: promised where the
        /// base's held on entry), its measure; an override's own precondition and each base's, and the bases' frames.
        /// </summary>
        private static void ContractOf(Lowering l, Contract contract)
        {
            if (contract.BodyLocal != null)
            {
                throw new NotTranslated($"its contract names '{contract.BodyLocal}', a local of its body (CSV0014)");
            }
            // (a primary constructor: it sets what its members read of its parameters)
            foreach (var p in l._m.MethodKind == MethodKind.Constructor ? l._m.Parameters.Where(IsPrimaryParameter) : Enumerable.Empty<IParameterSymbol>())
            {
                if (InSubset(p.Type) && p.RefKind == RefKind.None)
                {
                    l._p.AddFunction(PrimaryDeclaration(p));
                    l._p.PrimaryParameters.Add(p);
                }
            }
            // (a record's: the property a parameter declares is that parameter)
            foreach (var p in l._m.Parameters)
            {
                if (PositionalField(p) is IPropertySymbol property)
                {
                    var at = property.DeclaringSyntaxReferences[0].GetSyntax();
                    l._p.AddField(property);
                    l._p.AddEnsures(KSpec.Of(Eq(new KField { Field = property, Instance = new KVar("this"), OnThis = true, At = at, InstanceAt = at }, new KVar(Local(p))), at));
                }
            }
            // (and those of its base records: what it gives their constructors, a parameter of its own or a constant)
            foreach (var (property, value) in GivenToBases(l._m))
            {
                var at = l._decl ?? property.DeclaringSyntaxReferences[0].GetSyntax();
                l._p.AddField(property);
                l._p.AddEnsures(KSpec.Of(Eq(new KField { Field = property, Instance = new KVar("this"), OnThis = true, At = at, InstanceAt = at },
                    value is IParameterSymbol handed ? new KVar(Local(handed)) : l.Constant(value, property.Type)), at));
            }
            l.ValidParameters();
            foreach (var r in contract.Requires)
            {
                var held = l.Clause(r);
                if (Guard.Of(r) is Guard guard)
                {
                    var clause = KSpec.Of(held, guard.Syntax);
                    clause.Guard = guard.Of(l._m, here: !contract.IsStub);
                    l._p.AddRequires(clause);
                    continue;
                }
                // (a filter that code evaluated: it returned, so the functions it reads were in their domains)
                l._p.AddRequires(KSpec.Of(contract.Evaluated.Contains(r) ? AndAlso(new KOp("$domain", held), held) : held, r.Syntax));
            }
            foreach (var (type, cond, at) in contract.ThrowEnsures)
            {
                if (!IsException(type))
                {
                    throw new NotTranslated("Spec.EnsuresOnThrow of " + type);
                }
                l._p.AddThrowEnsure((type, l.Spec(cond, null), at));
                l._p.AddExceptionType(type);
            }
            foreach (var e in contract.Ensures)
            {
                var post = l.Spec(e.Expr, e.ResultParameter);
                if (e.Guard != null)
                {
                    post = Implies(Old(AndAll(e.Guard.Select(l.Clause))), post);
                }
                l._p.AddEnsures(KSpec.Of(post, e.Syntax));
            }
            // (a state function that a modeled collection implements, a set's Contains: where the object is one, its
            // value is the collection's own member's; as an override's is its base's, in Dafny)
            if (l.IsStateFunction(l._m) && l.Implemented(l._m) is IMethodSymbol own)
            {
                var at = contract.Stub.DeclaringSyntaxReferences.FirstOrDefault()?.GetSyntax();
                l._p.AddEnsures(KSpec.Of(
                    at: at,
                    expr: Implies(new KOp("$coll", new KVar("this")), Eq(new KVar("result"), new KFnCall
                    {
                        Callee = own,
                        Receiver = new KVar("this"),
                        Args = l._m.Parameters.Select((x, k) => Compared(new KVar(Local(x)), own.Parameters[k])).ToArray(),
                        At = at,
                        Stub = true,
                    }))));
            }
            // (a function over a predicate, with its body: its procedure gives its value, of the instance's snapshot, as
            // the body says where it unfolds it; so a call of it in code tells what a specification's use of it reads)
            if (l._m.IsStatic && l._isFunction(l._m) && contract.PureBody != null && contract.Requires.Any(HasAtoms) && l._m.DeclaringSyntaxReferences.Length > 0 &&
                l._m.DeclaringSyntaxReferences[0].GetSyntax().DescendantNodes().OfType<InvocationExpressionSyntax>().Any(i => IsSpecCall(i, "Unfold")))
            {
                l._p.AddEnsures(KSpec.Of(
                    at: l._m.DeclaringSyntaxReferences[0].GetSyntax(),
                    expr: Eq(new KVar("result"),
                   new KFnCall
                   {
                       Callee = l._m.OriginalDefinition,
                       Args = l._m.Parameters.Select(x => (KExpr)new KVar(Local(x))).ToArray(),
                       At = l._m.DeclaringSyntaxReferences[0].GetSyntax(),
                   })));
            }
            if (contract.Decreases != null)
            {
                l._p.Decreases = contract.Decreases.Select(d => l.Measure(d)).ToList();
            }
            // (a memory view parameter holds its cells: a Spec.Acc of them, taken, and given back where it's lent)
            var decl = l._m.DeclaringSyntaxReferences.FirstOrDefault()?.GetSyntax();
            foreach (var p in l._m.Parameters.Where(x => IsMemView(x.Type)))
            {
                if (p.RefKind != RefKind.Out)
                {
                    foreach (var c in MemCells(new KVar(Local(p)), p.Type, decl))
                    {
                        l._p.AddRequires(KSpec.Of(c, decl));
                    }
                }
                if (p.RefKind != RefKind.None)
                {
                    foreach (var c in MemCells(new KVar(Local(p)), p.Type, decl))
                    {
                        l._p.AddEnsures(KSpec.Of(c, decl));
                    }
                }
            }
            if (Returns(l._m) is ITypeSymbol rt && IsMemView(rt))
            {
                foreach (var c in MemCells(new KVar("result"), rt, decl))
                {
                    l._p.AddEnsures(KSpec.Of(c, decl));
                }
            }
            if (contract.Reads != null)
            {
                l._p.ReadsFrame = l.Spec(contract.Reads, null);
            }
            if (contract.OwnRequires.Count > 0)
            {
                l._p.OwnRequires = contract.OwnRequires.Select(r => l.Spec(r, null)).ToList();
                foreach (var b in contract.Bases)
                {
                    l._p.AddBaseRequire((b.Method, b.Requires.Select(l.Clause).ToList()));
                }
            }
            foreach (var (b, frame) in contract.BaseModifies.Where(x => !ReferenceEquals(x.Frame, contract.Modifies)))
            {
                l._p.AddBaseFrame((b.Method, l.Spec(frame, null)));
            }
            foreach (var (b, frame) in contract.BaseDefaults.Where(x => contract.Modifies != null || x.Frame != contract.Default))
            {
                l._p.AddBaseFrame((b.Method, FrameOf(contract, frame, l._m)));
            }
        }

        /// <summary>
        /// The type parameters of a generic method whose objects, or arrays, its contract speaks of (ObjSet.Any&lt;T&gt;(), x is
        /// T[]): which type each is, the caller says. Of a method that is called as itself: an override's type parameters aren't its base's.
        /// </summary>
        internal static IEnumerable<ITypeParameterSymbol> TypeInputs(IMethodSymbol m, Contract contract)
        {
            if (!m.IsGenericMethod || m.MethodKind != MethodKind.Ordinary || m.IsVirtual || m.IsAbstract || m.IsOverride || m.DeclaringSyntaxReferences.Length == 0 || contract == null ||
                m.ContainingType.AllInterfaces.SelectMany(i => i.GetMembers().OfType<IMethodSymbol>())
                    .Any(i => SymbolEqualityComparer.Default.Equals(m.ContainingType.FindImplementationForInterfaceMember(i)?.OriginalDefinition, m.OriginalDefinition)))
            {
                return Enumerable.Empty<ITypeParameterSymbol>();
            }
            return m.OriginalDefinition.TypeParameters.Where(t => IsRefParameter(t) && (NamesEvery(contract, t) || TestsForArrayOf(contract, t)));
        }

        private static IEnumerable<IOperation> Clauses(Contract contract) =>
            contract.Requires.Concat(contract.Ensures.Select(e => e.Expr)).Append(contract.Modifies).Where(x => x != null).SelectMany(x => x.DescendantsAndSelf());

        /// <summary>ObjSet.Any&lt;T&gt;() of a type parameter.</summary>
        private static bool NamesEvery(Contract contract, ITypeParameterSymbol t) => Clauses(contract).OfType<IInvocationOperation>()
            .Any(o => IsObjSet(o.TargetMethod.ContainingType) && o.TargetMethod.Name == "Any" && SymbolEqualityComparer.Default.Equals(o.TargetMethod.TypeArguments[0], t));

        /// <summary>x is T[], of a type parameter.</summary>
        private static bool TestsForArrayOf(Contract contract, ITypeParameterSymbol t) => Clauses(contract)
            .Select(o => o is IIsTypeOperation i ? i.TypeOperand : o is IDeclarationPatternOperation d ? d.MatchedType : o is ITypePatternOperation p ? p.MatchedType : null)
            .Any(x => x is IArrayTypeSymbol { IsSZArray: true } a && SymbolEqualityComparer.Default.Equals(a.ElementType, t));

        internal static string TypeInput(ITypeParameterSymbol t) => "$ty$" + t.Name;

        /// <summary>The type a call gives a type parameter its callee's contract speaks of the objects of.</summary>
        private KExpr TypeArgument(ITypeParameterSymbol of, ITypeSymbol given, Contract contract)
        {
            given = given.WithNullableAnnotation(NullableAnnotation.None);
            if (given is ITypeParameterSymbol own && _p.TypeInputs.FirstOrDefault(t => SymbolEqualityComparer.Default.Equals(t, own)) is { } mine)
            {
                return new KVar(TypeInput(mine));
            }
            if (!HasInstances(given))
            {
                // (named by a test alone: a type not known, which nothing here is of)
                if (!NamesEvery(contract, of))
                {
                    var unknown = "t$" + _temps++;
                    _p.AddLocal(KLocal.Of(unknown, "Ty"));
                    Emit(KHavoc.Of(unknown));
                    return new KVar(unknown);
                }
                throw new NotTranslated($"a call with {given} for {of.Name}, whose every object the contract speaks of (ObjSet.Any<{of.Name}>)");
            }
            _p.AddClassType(((INamedTypeSymbol)given).OriginalDefinition);
            NoCollection(given);
            return new KLit(TypeConst(given));
        }

        /// <summary>
        /// Dafny's dynamic frames: what the method may write (Spec.Modifies, or its default). A constructor's own object is
        /// allocated before it runs, and is always one it writes: its callers may not take that object to be as it was.
        /// </summary>
        private void Framed(Contract contract)
        {
            if (contract.Modifies != null)
            {
                _p.Frame = Spec(contract.Modifies, null);
                LentRoots(contract.Modifies);
            }
            else
            {
                _p.Frame = FrameOf(contract, contract.Default, _m);
                _p.FrameIsDefault = _p.Frame != null;
                _p.InfersFrame = InfersFrame(contract, _m) && !_p.Opaque;
            }
            if (_p.Frame != null && _p.IsCtor && _p.HasThis)
            {
                _p.Frame = new KOp("set.union", _p.Frame, new KOp("set.of", new KVar("this")));
            }
            if (_p.Frame != null && KernelTypes.Ef != null)
            {
                _p.GeneratedColumns.AddRange(GeneratedColumns(new KVar("o$")));
            }
        }

        /// <summary>
        /// Is a frame inferred for it, that it writes no object there was when it was called? One of the program's, whose
        /// body its calls choose, that says nothing of what it writes. (An iterator's body runs later, piece by piece.)
        /// </summary>
        internal static bool InfersFrame(Contract contract, IMethodSymbol m) =>
            contract.Modifies == null && contract.Default == FrameDefault.Inferred && !contract.IsPure && !contract.IsLemma && !contract.IsTrusted && !contract.IsStub &&
            m.OriginalDefinition.DeclaringSyntaxReferences.Length > 0 && !m.IsIterator && !Engine.IsOverridable(m.OriginalDefinition) &&
            !(m.ContainingType != null && SpecSymbols.IsOwned(m.ContainingType));

        /// <summary>
        /// The frame of a member that gives no Spec.Modifies, where it isn't the one its code is found to have: no
        /// object, or its own. (An [Owned] class's objects are framed by their views.)
        /// </summary>
        private static KExpr FrameOf(Contract contract, FrameDefault frame, IMethodSymbol m) =>
            m.ContainingType != null && SpecSymbols.IsOwned(m.ContainingType) ? null
            // (a library object's constructor, whose stub names no object it changes: the new one's state alone, unless its
            // library says that it writes other objects', or an array)
            : MakesLibraryObject(m) ? (contract.Header is { } header && (header.WritesAnything || header.WritesArrays || header.Writes.Count > 0) ? null : KLit.NoObjects) : frame switch
            {
                FrameDefault.Nothing => KLit.NoObjects,
                FrameDefault.Self => new KOp("set.of", new KVar("this")),
                _ => null,
            };

        /// <summary>
        /// A virtual member called on this: where this class (or a base of it) overrides it and nothing below may again
        /// (the override sealed, or the class), the call is of that override.
        /// </summary>
        private IMethodSymbol OnThis(IMethodSymbol m, IOperation instance)
        {
            m = m.OriginalDefinition;
            if (!(instance is IInstanceReferenceOperation) || !Engine.IsOverridable(m) || _m.ContainingType == null)
            {
                return m;
            }
            for (var t = _m.ContainingType; t != null; t = t.BaseType)
            {
                foreach (var o in t.GetMembers(m.Name).OfType<IMethodSymbol>())
                {
                    for (var b = o.OverriddenMethod; b != null; b = b.OverriddenMethod)
                    {
                        if (SymbolEqualityComparer.Default.Equals(b.OriginalDefinition, m))
                        {
                            return o.IsSealed || _m.ContainingType.IsSealed ? o.OriginalDefinition : m;
                        }
                    }
                }
            }
            return m;
        }

        /// <summary>A contract class's member means the member it specifies (the one it overrides or implements).</summary>
        private static IPropertySymbol Specified(IPropertySymbol p)
        {
            if (p == null || !SpecSymbols.IsContractsClass(p.ContainingType))
            {
                return p;
            }
            if (p.OverriddenProperty != null)
            {
                return p.OverriddenProperty;
            }
            var target = SpecSymbols.ContractClassTarget(p.ContainingType);
            return target?.GetMembers(p.Name).OfType<IPropertySymbol>().FirstOrDefault() ?? p;
        }

        /// <summary>Does a specification name permissions (Spec.Acc, or a predicate)?</summary>
        public static bool HasAtoms(IOperation op) =>
            op != null && op.DescendantsAndSelf().OfType<IInvocationOperation>().Any(i =>
                SpecSymbols.IsPredicate(i.TargetMethod.OriginalDefinition) || SpecSymbols.IsSpecClass(i.TargetMethod.ContainingType) && i.TargetMethod.Name is "Acc" or "AccRead");

        /// <summary>A predicate's own check: its body, its arithmetic as code's (checked), read left to right.</summary>
        private KProcedure Predicate()
        {
            if (!_m.IsStatic || _m.ReturnType.SpecialType != SpecialType.System_Boolean || _contract.PureBody == null)
            {
                throw new NotTranslated("a [Predicate] that isn't a static bool method of one expression");
            }
            // (ghost code: its arithmetic is mathematical, its reads and divisions checked)
            _p.IsPredicate = _p.UsesPerm = _p.Ghost = true;
            _codeArith = true;
            try
            {
                _p.FunctionBody = Spec(_contract.PureBody, null);
            }
            finally
            {
                _codeArith = false;
            }
            _p.AddBlock(KBlock.Of("b0", 0, jump: new KStop()));
            return _p;
        }

        /// <summary>In a predicate's own check: arithmetic is code's.</summary>
        private bool _codeArith;

        private bool _ownedModifies;

        /// <summary>Inside Spec.Old: a parameter the body assigns is the parameter, as it came in.</summary>
        private int _inOld;

        /// <summary>In a specification, a?.m's receiver, as m reads it.</summary>
        private readonly Stack<KExpr> _conditionalInstances = new Stack<KExpr>();

        /// <summary>A measure: a number, or a data value's rank (how deep it is).</summary>
        private KExpr Measure(IOperation d)
        {
            var v = Spec(d, null);
            return IsData(d.Type) ? new KOp("$rank", v) : v;
        }

        /// <summary>
        /// A [Pure] body of more than one expression, as one: local declarations
        /// bound in what follows, ifs as ?:, returns; Spec statements and lemmas skipped. Null where it's anything else
        /// (the function is then of its contract alone).
        /// </summary>
        private KExpr PureStatements(IReadOnlyList<IOperation> ops, int i)
        {
            if (i >= ops.Count)
            {
                return null;
            }
            var op = ops[i];
            try
            {
                switch (op)
                {
                    case IReturnOperation ret when ret.ReturnedValue != null:
                        return Spec(ret.ReturnedValue, null);
                    case IBlockOperation block:
                        return PureStatements(OperationsAfter(block, ops, i), 0);
                    case IVariableDeclarationGroupOperation group:
                    {
                        var binds = new List<(string, KExpr)>();
                        foreach (var decl in group.Declarations)
                        {
                            foreach (var v in decl.Declarators)
                            {
                                var init = v.Initializer?.Value ?? decl.Initializer?.Value;
                                if (init == null || !InSubset(v.Symbol.Type))
                                {
                                    return null;
                                }
                                binds.Add((Local(v.Symbol), Spec(init, null)));
                            }
                        }
                        var rest = PureStatements(ops, i + 1);
                        if (rest == null)
                        {
                            return null;
                        }
                        for (int k = binds.Count - 1; k >= 0; k--)
                        {
                            rest = KLet.Of(binds[k].Item1, binds[k].Item2, rest);
                        }
                        return rest;
                    }
                    case IConditionalOperation cond when cond.Type == null || cond.Type.SpecialType == SpecialType.System_Void:
                    {
                        var c = Spec(cond.Condition, null);
                        var yes = PureStatements(OperationsAfter(cond.WhenTrue, ops, i), 0);
                        var no = cond.WhenFalse != null ? PureStatements(OperationsAfter(cond.WhenFalse, ops, i), 0) : PureStatements(ops, i + 1);
                        return yes == null || no == null ? null : Ite(c, yes, no);
                    }
                    case IExpressionStatementOperation es when es.Operation is IInvocationOperation inv &&
                                                              (SpecSymbols.IsSpecClass(inv.TargetMethod.ContainingType) || _contractOf?.Invoke(inv.TargetMethod) is Contract lc && lc.IsLemma):
                        return PureStatements(ops, i + 1);
                    // (a throw: the function isn't defined here)
                    case IThrowOperation: case IExpressionStatementOperation { Operation: IThrowOperation }:
                        return InSubset(_m.ReturnType) ? Thrown(_m.ReturnType, op.Syntax) : null;
                    default:
                        return null;
                }
            }
            catch (NotTranslated)
            {
                return null;
            }
        }

        private IReadOnlyList<IOperation> OperationsAfter(IOperation first, IReadOnlyList<IOperation> ops, int i) =>
            (first is IBlockOperation b ? b.Operations : (IEnumerable<IOperation>)new[] { first }).Concat(ops.Skip(i + 1)).ToList();

        /// <summary>The trees a frame borrows: the roots of its Own.Tree(x).</summary>
        private void LentRoots(IOperation modifies)
        {
            foreach (var t in modifies.DescendantsAndSelf().OfType<IInvocationOperation>())
            {
                if (SpecSymbols.IsCsVerifyType(t.TargetMethod.ContainingType, "Own") && t.TargetMethod.Name == "Tree" && t.Arguments.Length == 1)
                {
                    _p.AddLentRoot(Spec(Unconverted(t.Arguments[0].Value), null));
                }
            }
        }

        /// <summary>
        /// A call of a procedure: a method, or a property's accessor (its indices the arguments, and a setter's value
        /// after them). A virtual one is of the member as bound here, whose contract every override keeps.
        /// </summary>
        // ------------------------------------------------------------------ delegates

        /// <summary>
        /// The Func and Action parameters whose Spec.Pre, Spec.Post or Spec.Total a method's specifications speak of: it
        /// takes them to be the same in every state, and its callers must give such ones (a lambda reading no state, or
        /// one of their own such parameters).
        /// </summary>
        private HashSet<IParameterSymbol> SteadyParams(IMethodSymbol m)
        {
            var named = new HashSet<IParameterSymbol>(SymbolEqualityComparer.Default);
            var reading = new HashSet<IParameterSymbol>(SymbolEqualityComparer.Default);
            var c = _contractOf?.Invoke(m);
            if (c == null)
            {
                return named;
            }
            foreach (var op in c.Requires.Concat(c.Ensures.Select(e => e.Expr)).Where(x => x != null).SelectMany(x => x.DescendantsAndSelf()).OfType<IInvocationOperation>())
            {
                if (SpecSymbols.IsSpecClass(op.TargetMethod.ContainingType) && op.Arguments.Length > 0 && Unconverted(op.Arguments[0].Value) is IParameterReferenceOperation pr &&
                    // (its own: not the result an Ensures' lambda names)
                    pr.Parameter.ContainingSymbol is IMethodSymbol { MethodKind: not MethodKind.AnonymousFunction })
                {
                    switch (op.TargetMethod.Name)
                    {
                        case "Pre": case "Post": case "Total":
                            named.Add(pr.Parameter.OriginalDefinition);
                            break;
                        case "Reads" when op.Arguments.Length == 2:
                            reading.Add(pr.Parameter.OriginalDefinition);
                            break;
                        case "ReadsOf":
                            reading.Add(pr.Parameter.OriginalDefinition);
                            break;
                    }
                }
            }
            named.ExceptWith(reading);
            return named;
        }

        /// <summary>
        /// A lambda or a local function knows what the method it is in requires of what never changes:
        /// its steady delegates, and its Spec.Pre and Spec.Total preconditions of them.
        /// </summary>
        private void EnclosingFacts()
        {
            if (!IsNested(_m))
            {
                return;
            }
            if (!(Enclosing(_m) is IMethodSymbol outer))
            {
                return;
            }
            // (its own parameters, or, of an inherited contract, the base's: by position)
            foreach (var cp in _capturedParams.Where(c => SymbolEqualityComparer.Default.Equals(c.ContainingSymbol.OriginalDefinition, outer.OriginalDefinition)))
            {
                foreach (var alias in _contractOf?.Invoke(outer)?.Aliases ?? Enumerable.Empty<IMethodSymbol>())
                {
                    if (cp.Ordinal < alias.Parameters.Length && alias.Parameters.Length == outer.Parameters.Length)
                    {
                        _ofEnclosing[alias.Parameters[cp.Ordinal].OriginalDefinition] = cp;
                    }
                }
                _ofEnclosing[cp.OriginalDefinition] = cp;
            }
            foreach (var sp in SteadyParams(outer).Where(x => IsFunc(x.Type)))
            {
                if (_ofEnclosing.TryGetValue(sp, out var cp) && NeverWritten(cp))
                {
                    _p.AddDelegateKey(FuncKey(cp.Type));
                    Emit(KAssume.Of(new KOp("$steady", new KVar(_capturedIn[cp])), Why.Contract));
                }
            }
            foreach (var req in _contractOf?.Invoke(outer)?.Requires ?? Enumerable.Empty<IOperation>())
            {
                if (req.DescendantsAndSelf().OfType<IInvocationOperation>().Any(i => SpecSymbols.IsSpecClass(i.TargetMethod.ContainingType) && i.TargetMethod.Name is "Pre" or "Total") &&
                    req.DescendantsAndSelf().All(o => o.ConstantValue.HasValue || o switch
                    {
                        IInvocationOperation i => SpecSymbols.IsSpecClass(i.TargetMethod.ContainingType) && i.TargetMethod.Name is "Pre" or "Total",
                        IParameterReferenceOperation x => _ofEnclosing.TryGetValue(x.Parameter.OriginalDefinition, out var cp) && NeverWritten(cp),
                        IArgumentOperation or IBinaryOperation or IUnaryOperation or IParenthesizedOperation or IConversionOperation => true,
                        _ => false,
                    }))
                {
                    Emit(KAssume.Of(Spec(req, null), Why.Contract));
                }
            }
        }

        /// <summary>In a lambda or a local function: the captured parameter each parameter named in its method's contract is.</summary>
        private readonly Dictionary<ISymbol, IParameterSymbol> _ofEnclosing = new Dictionary<ISymbol, IParameterSymbol>(SymbolEqualityComparer.Default);

        /// <summary>At a call: what the callee takes to be steady must be (CSV1001); a null one, which nothing calls, is.</summary>
        private void SteadyArguments(IMethodSymbol callee, KExpr[] args, SyntaxNode at)
        {
            foreach (var p in SteadyParams(callee).Where(p => p.Ordinal < args.Length && args[p.Ordinal] != null))
            {
                Emit(KCheck.Of(
                    OrElse(Eq(args[p.Ordinal], KLit.Null), new KOp("$steady", args[p.Ordinal])),
                    "CSV1001",
                    at,
                    $"'{callee.Name}' takes what '{p.Name}' accepts and gives to be the same in every state, but this might depend on state: " +
                    $"say what it reads with Spec.Requires(Spec.Reads({p.Name}, ...)) in '{callee.Name}'"));
            }
        }
    }
}
