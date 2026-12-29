using System;
using System.Collections.Generic;
using System.Linq;
using CsVerify.Analyzers;
using Microsoft.CodeAnalysis;
using Microsoft.CodeAnalysis.CSharp;
using Microsoft.CodeAnalysis.CSharp.Syntax;
using Microsoft.CodeAnalysis.FlowAnalysis;
using Microsoft.CodeAnalysis.Operations;
using static CsVerify.Verifier.Boogie.KernelTypes;
using static CsVerify.Verifier.Boogie.KOp;

namespace CsVerify.Verifier.Boogie
{
    /// <summary>Calls: of the program's methods (by their contracts), of library members (by stubs, or as library calls).</summary>
    internal sealed partial class Lowering
    {
        /// <summary>
        /// A [Pure] member of string whose stub contract the library gives (its parameters and result in the subset): a
        /// function of its arguments, which its contract describes.
        /// </summary>
        private bool IsStub(IMethodSymbol m) =>
            // (a string's [Pure] members; and a library's static ones over spans, BinaryPrimitives' reads say)
            // (and any static one of the library's, Math.Clamp say)
            (IsString(m.ContainingType) || m.IsStatic && m.DeclaringSyntaxReferences.Length == 0) &&
            _contractOf?.Invoke(m) is Contract c && c.IsStub && c.IsPure && GenericByStub(m, c) && !m.ReturnsVoid && InSubset(m.ReturnType) &&
            m.Parameters.All(x => x.RefKind == RefKind.None && InSubset(x.Type)) && c.Stub.Parameters.All(x => x.RefKind == RefKind.None && InSubset(x.Type));

        /// <summary>
        /// A library member that isn't generic, or one with a stub of the program's or a contract of its library's own, its type parameters
        /// ones the kernel has. (CsVerify's own stubs of generic members, Array.Fill's, are read by what calls them.)
        /// </summary>
        private static bool GenericByStub(IMethodSymbol m, Contract c) =>
            !IsGenericLibraryMember(m) ||
            (c.IsStub ? !c.Stub.IsAsync && c.Stub.ContainingAssembly?.Name != "CsVerify" && c.Stub.ContainingNamespace?.ToDisplayString().StartsWith("CsVerify") != true : c.Header != null) && !IsTaskLike(m.ReturnType) &&
            m.OriginalDefinition.ContainingType.TypeParameters.Concat(m.OriginalDefinition.TypeParameters).All(IsGenericParameter);

        /// <summary>
        /// A [Pure] member, by its stub, of an object whose state the kernel has no model of (a library object, a
        /// library's interface): a function of its receiver, its arguments and the state, which its contract describes
        /// (as Dafny's function without a body is of the heap). It changes nothing, whichever implementation runs: the
        /// library's are trusted to be as the contract says; the program's inherit it, and are [Pure] themselves (where
        /// one isn't, the member is called as a procedure, which may run it).
        /// </summary>
        private bool IsStateFunction(IMethodSymbol m) =>
            ReadsState(m) && _contractOf?.Invoke(m) is Contract c && c.IsStub && c.IsPure && c.Stub != null && !c.Stub.IsAsync && !m.ReturnsVoid && InSubset(m.ReturnType) &&
            m.Parameters.All(x => x.RefKind == RefKind.None && InSubset(x.Type)) &&
            (KernelTypes.OverridesOf?.Invoke(m.OriginalDefinition) ?? Enumerable.Empty<IMethodSymbol>()).All(o => _contractOf(o) is Contract oc && oc.IsPure);

        /// <summary>
        /// The modeled collection's member that implements a collection interface's, where one modeled collection
        /// implements the interface (a set's: HashSet's; a dictionary's: Dictionary's) and its member is a function of
        /// its models.
        /// </summary>
        private IMethodSymbol ModeledImplementation(IMethodSymbol m)
        {
            if (!(m.ContainingType is INamedTypeSymbol { TypeKind: TypeKind.Interface, IsGenericType: true } ifc) || KernelTypes.Compilation == null)
            {
                return null;
            }
            var found = new List<IMethodSymbol>();
            foreach (var d in ModeledCollections())
            {
                // (one outside the subset is no modeled collection: nothing says $coll of it)
                if (Implementing(d, ifc) is INamedTypeSymbol c && IsCollection(c))
                {
                    if (!(c.FindImplementationForInterfaceMember(m) is IMethodSymbol own && CollectionFunction(own) is IMethodSymbol function))
                    {
                        return null;
                    }
                    found.Add(function);
                }
            }
            return found.Count == 1 ? found[0] : null;
        }

        /// <summary>A generic class, at the type arguments where it implements an interface (Dictionary&lt;K, V&gt; for IReadOnlyCollection&lt;KeyValuePair&lt;K, V&gt;&gt;), or null.</summary>
        private static INamedTypeSymbol Implementing(INamedTypeSymbol d, INamedTypeSymbol ifc)
        {
            foreach (var i in d.AllInterfaces.Where(i => SymbolEqualityComparer.Default.Equals(i.OriginalDefinition, ifc.OriginalDefinition)))
            {
                var given = new Dictionary<ITypeSymbol, ITypeSymbol>(SymbolEqualityComparer.Default);
                if (i.TypeArguments.Zip(ifc.TypeArguments, (a, b) => Matches(a, b, given)).All(x => x) && d.TypeParameters.All(given.ContainsKey))
                {
                    return d.Construct(d.TypeParameters.Select(x => given[x]).ToArray());
                }
            }
            return null;
        }

        /// <summary>First-order matching: a type with type parameters against a type, the parameters' values collected.</summary>
        private static bool Matches(ITypeSymbol pattern, ITypeSymbol actual, Dictionary<ITypeSymbol, ITypeSymbol> given) => pattern switch
        {
            ITypeParameterSymbol p => given.TryGetValue(p, out var was) ? SymbolEqualityComparer.Default.Equals(was, actual) : given.TryAdd(p, actual),
            INamedTypeSymbol { IsGenericType: true } n => actual is INamedTypeSymbol a && SymbolEqualityComparer.Default.Equals(n.OriginalDefinition, a.OriginalDefinition) &&
                                                          n.TypeArguments.Zip(a.TypeArguments, (x, y) => Matches(x, y, given)).All(x => x),
            _ => SymbolEqualityComparer.Default.Equals(pattern, actual),
        };

        /// <summary>
        /// A state function's call: its receiver (not null) and arguments; its precondition checked, its value the
        /// function's of the state here.
        /// </summary>
        private KExpr StateFunctionCall(IMethodSymbol m, IOperation instance, IEnumerable<IOperation> arguments, SyntaxNode at, LowerMode mode)
        {
            // (in a stub's own contract, of its type parameters: the member of the type this stub's member is of)
            if (Constructed(m.ContainingType) is INamedTypeSymbol actual && !SymbolEqualityComparer.Default.Equals(actual, m.ContainingType))
            {
                m = actual.GetMembers(m.Name).OfType<IMethodSymbol>().First(x => SymbolEqualityComparer.Default.Equals(x.OriginalDefinition, m.OriginalDefinition));
            }
            // (a generic class's: one function for all its arguments, of their values' boxes)
            var called = m;
            m = OfAnyArguments(m);
            _p.AddStub(m);
            _p.UsesState = true;
            _p.Models[HiddenMap] = MapOf(HiddenMap);
            var ordered = arguments.ToArray();
            KExpr receiver;
            KExpr[] args;
            if (!mode.InSpec)
            {
                var v = Operands(new[] { instance }.Concat(ordered).ToArray());
                receiver = v[0];
                args = v.Skip(1).ToArray();
            }
            else
            {
                receiver = Lower(instance, mode);
                args = ordered.Select(x => Lower(x, mode)).ToArray();
            }
            // (the modeled collection's member, which its value is where the object is one: declared, with its models)
            Implemented(m);
            for (int k = 0; k < args.Length && !mode.InSpec; k++)
            {
                NotNullTypeArgument(args[k], called.Parameters[k], ordered[k].Syntax);
            }
            var value = Unbox(new KFnCall
            {
                Callee = m,
                Receiver = receiver,
                ReceiverAt = instance.Syntax,
                Args = args.Select((a, k) => Box(a, m.Parameters[k].Type, called.Parameters[k].Type)).ToArray(),
                At = at,
                Stub = true,
            }, m.ReturnType, called.ReturnType);
            if (!mode.InSpec && value is KOp && IsTypeParameter(m.ReturnType) && !Scalar(called.ReturnType) && !IsTypeParameter(called.ReturnType))
            {
                value = Hoisted(value, called.ReturnType);
                OfItsType(value, m.ReturnType, called.ReturnType);
            }
            // (a T that the type says is never null)
            if (!mode.InSpec && value is KOp or KVar && IsNullable(called.ReturnType) && NotNullResult(called))
            {
                value = Hoisted(value, called.ReturnType);
                Emit(KAssume.Of(NotNull(value), Why.Contract));
            }
            return value;
        }

        /// <summary>The modeled collection's member that implements a state function, if one does: a stub this procedure names, of models it has.</summary>
        private IMethodSymbol Implemented(IMethodSymbol m)
        {
            if (!(ModeledImplementation(m) is IMethodSymbol own))
            {
                return null;
            }
            foreach (var model in ModelsOf((INamedTypeSymbol)own.ContainingType).Concat(Checks.StubModels(own, _contractOf?.Invoke(own))))
            {
                _p.Models[model.Name] = model;
            }
            _p.AddStub(own);
            return own;
        }

        /// <summary>
        /// A library property without a stub that may change (not a field, nor a string's, an array's, a collection's or
        /// anything the kernel reads otherwise), of the subset's types: unknown where code reads it.
        /// </summary>
        private bool LibraryProperty(IPropertyReferenceOperation p) =>
            UnstubbedLibraryGetter(p) && (p.Instance == null || InSubset(p.Instance.Type) || IsLibraryObject(p.Instance.Type)) && !ReadOtherwise(p);

        /// <summary>
        /// A library's property with a getter, not a field, of the subset's type, not CsVerify's, with no stub that says
        /// something of it (a stub that says nothing, CancellationTokenSource.Token's, is as none).
        /// </summary>
        private bool UnstubbedLibraryGetter(IPropertyReferenceOperation p) =>
            p.Property.DeclaringSyntaxReferences.Length == 0 && p.Property.GetMethod != null && !IsField(p.Property.OriginalDefinition) && InSubset(p.Type) &&
            !(_contractOf?.Invoke(p.Property.GetMethod.OriginalDefinition) is Contract c && c.IsStub && (c.Ensures.Count > 0 || c.Requires.Count > 0)) &&
            p.Property.ContainingType.ContainingNamespace?.ToDisplayString() != SpecSymbols.Namespace;

        /// <summary>
        /// A property the kernel reads another way: a string's, an array's Length (or anything of an array or span), a
        /// collection's or its interface's, a pair's, a memory value's, a task's, an int?'s, a data value's, a tuple's, EF's.
        /// </summary>
        private bool ReadOtherwise(IPropertyReferenceOperation p) =>
            IsString(p.Instance?.Type) || IsString(p.Property.ContainingType) || p.Property.Name == "Length" && IsArray(ActualArray(p.Instance?.Type)) ||
            CollectionOf(p.Instance?.Type) != null || IsCollection(p.Property.ContainingType) || IsCollectionInterface(p.Property.ContainingType) || GenericCount(p) ||
            IsPair(p.Instance?.Type) || IsMemValue(p.Instance?.Type) || IsGivenTask(p.Instance?.Type) || IsNullableValue(p.Instance?.Type) ||
            IsSpan(p.Instance?.Type) || IsMultiArray(p.Instance?.Type) || IsArray(p.Instance?.Type) || IsData(p.Property.ContainingType) || IsTuple(p.Instance?.Type) ||
            KernelTypes.Ef != null && (KernelTypes.Ef.IsContextType(p.Property.ContainingType) && p.Property.Name != "Model" || DbSetEntity(p.Type) != null || IsEfTransaction(p.Instance?.Type) || IsEfTransaction(p.Type));

        /// <summary>
        /// LINQ to Objects' First, Any, Sum..., enumerated here, given a lambda that calls the library's code of what isn't
        /// plain values: which may run the program's.
        /// </summary>
        private bool RunsUnreadLambda(IInvocationOperation call)
        {
            if (!IsEnumerableCall(call.TargetMethod) || _inDatabase > 0 || IsSequence(call.Type) || ElementOf(call.Type) != null || IsLinqGroup(call.Type) || !InSubset(call.Type))
            {
                return false;
            }
            _quietCalls++;
            try
            {
                return call.Arguments.Any(a => IsFunc(a.Parameter.Type) && GivenLambda(a.Value) is { } lambda && PureLambda(a.Value) == null && MadeSelector(a.Value) == null &&
                                               // (one with a precondition is proved of each element it is given)
                                               !(KernelTypes.Compilation.HoldsTree(lambda.Syntax.SyntaxTree) && _contractOf?.Invoke(lambda.Symbol) is { OwnRequires.Count: > 0 }));
            }
            finally
            {
                _quietCalls--;
            }
        }

        /// <summary>
        /// A delegate handed to a library member: the member's call of it must be allowed. A
        /// stub that says what it needs of it (Spec.Pre, Spec.Total) has that proved, as its preconditions are; Parallel.For
        /// calls it with each index in its range; otherwise the library may pass it anything, so it must be total (CSV1029).
        /// </summary>
        private void HandedToLibrary(IMethodSymbol m, List<IArgumentOperation> ordered, KExpr[] args)
        {
            var callee = _contractOf?.Invoke(m);
            foreach (var a in ordered)
            {
                if (!(a.Parameter?.Type is INamedTypeSymbol type) || !IsDelegate(type) || type.DelegateInvokeMethod == null)
                {
                    continue;
                }
                if (callee != null && callee.IsStub && callee.Requires.Any(r => r.DescendantsAndSelf().OfType<IInvocationOperation>().Any(i =>
                        SpecSymbols.IsSpecClass(i.TargetMethod.ContainingType) && i.TargetMethod.Name is "Pre" or "Total" && i.Arguments.Length > 0 &&
                        Unconverted(i.Arguments[0].Value) is IParameterReferenceOperation p && p.Parameter.Name == a.Parameter.Name)))
                {
                    continue;
                }
                var value = Unconverted(a.Value);
                bool made = value is IDelegateCreationOperation;
                if (made && LambdaOf(((IDelegateCreationOperation)value).Target) is IAnonymousFunctionOperation af && _contractOf?.Invoke(af.Symbol) is Contract lc && lc.OwnRequires.Count == 0)
                {
                    continue;
                }
                var key = FuncKey(type);
                _p.AddDelegateKey(key);
                var d = args[a.Parameter.Ordinal];
                if (!(made || value is ILocalReferenceOperation or IParameterReferenceOperation or IFieldReferenceOperation))
                {
                    Emit(KCheck.Of(
                        KLit.False,
                        "CSV1029",
                        a.Syntax,
                        notAssumedAfter: true,
                        message: $"'{m.Name}' may call '{a.Value.Syntax}' with any arguments, but it isn't known to accept them all: keep it in a local said to be Spec.Total"));
                    continue;
                }
                // (Parallel.For(from, to, body): body(i) for each i in [from, to))
                if (m.ContainingType?.ToDisplayString() == "System.Threading.Tasks.Parallel" && m.Name == "For" && a.Parameter.Ordinal == 2 &&
                    type.DelegateInvokeMethod.Parameters.Length == 1 && type.DelegateInvokeMethod.Parameters[0].Type.SpecialType == SpecialType.System_Int32)
                {
                    var (lo, hi) = (args[0], args[1]);
                    Emit(KCheck.Of(
                        KQuant.ForAll(
                     "q$i",
                     Implies(AndAlso(Le(lo, new KVar("q$i")), Lt(new KVar("q$i"), hi)), new KOp(DelegateFunction(FunctionKind.DelegatePre, key), d, new KVar("q$i")))),
                        "CSV1001",
                        a.Syntax,
                        $"'{m.Name}' calls this with each index from {ordered[0].Value.Syntax} up to {ordered[1].Value.Syntax}, but it might not accept them all"));
                    continue;
                }
                Emit(KCheck.Of(
                    AcceptsAll(d, a.Value),
                    "CSV1029",
                    a.Syntax,
                    made ? $"'{m.Name}' may call this with any arguments, but its precondition might not hold for them all"
                                       : $"'{m.Name}' may call '{a.Value.Syntax}' with any arguments, but it isn't known to accept them all: say so with Spec.Requires(Spec.Total({a.Value.Syntax}))"));
            }
        }

        /// <summary>
        /// A delegate accepts every argument, whenever it is called: one whose contract reads no state ($total), or one
        /// known to in every state (what Spec.Total says of a delegate a method gives).
        /// </summary>
        private KExpr AcceptsAll(KExpr d, IOperation value)
        {
            var type = (INamedTypeSymbol)Unconverted(value).Type;
            var key = FuncKey(type);
            var always = new KOp(DelegateFunction(FunctionKind.DelegateTotal, key), d);
            if (Unconverted(value) is IDelegateCreationOperation or IAnonymousFunctionOperation or IFlowAnonymousFunctionOperation || type.DelegateInvokeMethod == null)
            {
                return always;
            }
            var ps = type.DelegateInvokeMethod.Parameters.Select((p, k) => (name: "x$tot" + k, type: TypeOf(p.Type))).Prepend((name: "s$tot", type: "St")).ToList();
            return OrElse(always, Forall(ps, new KOp(DelegateFunction(FunctionKind.DelegatePreIn, key), ps.Select(p => (KExpr)new KVar(p.name)).Prepend(d).ToArray())));
        }

        /// <summary>
        /// A library member that calls the delegate it is given with each element of a List or an array (the receiver, or
        /// the array first given), or each index of Parallel.For's range: "each", "write" where it also writes the
        /// sequence (Sort, RemoveAll), "index" for Parallel.For; null for any other.
        /// </summary>
        private string ElementwiseKind(IInvocationOperation call)
        {
            var m = call.TargetMethod;
            var del = call.Arguments.Where(a => a.Parameter != null && IsFunc(a.Parameter.Type)).ToList();
            if (del.Count != 1 || call.Arguments.Any(a => a.Parameter.RefKind != RefKind.None))
            {
                return null;
            }
            var owner = m.ContainingType?.OriginalDefinition.ToDisplayString();
            if (owner == "System.Threading.Tasks.Parallel" && m.Name == "For" && call.Arguments.Length == 3 && m.ReturnType.Name == "ParallelLoopResult" &&
                del[0].Parameter.Ordinal == 2 && ((INamedTypeSymbol)del[0].Parameter.Type).DelegateInvokeMethod.Parameters.Length == 1 &&
                ((INamedTypeSymbol)del[0].Parameter.Type).DelegateInvokeMethod.Parameters[0].Type.SpecialType == SpecialType.System_Int32)
            {
                return "index";
            }
            // (LINQ's Any, All and Count of an array or a List, with a lambda that isn't pure, a library's calls of values aside)
            if (owner == "System.Linq.Enumerable" && m.IsStatic && call.Arguments.Length == 2 && m.Name is "Any" or "All" or "Count" or "LongCount" &&
                del[0].Parameter.Ordinal == 1 && QuietLambda(del[0].Value) == null && Unconverted(call.Arguments.First(a => a.Parameter.Ordinal == 0).Value) is var ls &&
                (IsList(ls.Type) || ls.Type is IArrayTypeSymbol { Rank: 1 }) && ElementOf(ls.Type) is ITypeSymbol le && InSubset(le))
            {
                return "each";
            }
            bool onList = owner == "System.Collections.Generic.List<T>" && call.Instance != null && IsList(call.Instance.Type) && call.Arguments.Length == 1;
            bool onArray = owner == "System.Array" && m.IsStatic && call.Arguments.Length == 2 && IsArray(call.Arguments.First(a => a.Parameter.Ordinal == 0).Value.Type) &&
                           ((IArrayTypeSymbol)call.Arguments.First(a => a.Parameter.Ordinal == 0).Value.Type).Rank == 1;
            if (!onList && !onArray)
            {
                return null;
            }
            if (ElementOf(onList ? call.Instance.Type : call.Arguments.First(a => a.Parameter.Ordinal == 0).Value.Type) is not ITypeSymbol elem || !InSubset(elem))
            {
                return null;
            }
            return m.Name switch
            {
                "ForEach" or "Exists" or "Find" or "FindIndex" or "FindLast" or "FindLastIndex" or "TrueForAll" => "each",
                "Sort" or "RemoveAll" => "write",
                _ => null,
            };
        }

        /// <summary>
        /// A library member that calls a delegate with each element (or index): the
        /// delegate must accept each, where it changes nothing (a lambda that writes may change what the next is called
        /// with: total), or anything; what it gives back isn't known; what the delegate may change, changes, and what the
        /// member writes.
        /// </summary>
        private KExpr Elementwise(IInvocationOperation call)
        {
            var kind = ElementwiseKind(call);
            var m = call.TargetMethod;
            var at = call.Syntax;
            if (_p.UsesPerm && kind == "write")
            {
                throw new NotTranslated("a library call that writes, of a delegate, with permissions");
            }
            var da = call.Arguments.First(a => IsFunc(a.Parameter.Type));
            var type = (INamedTypeSymbol)da.Parameter.Type;
            var key = FuncKey(type);
            _p.AddDelegateKey(key);
            Assumed(m);
            var srcArg = kind == "index" || call.Instance != null ? null : call.Arguments.First(a => a.Parameter.Ordinal == 0);
            var srcOp = kind == "index" ? null : call.Instance ?? Unconverted(srcArg.Value);
            var others = call.Arguments.Where(a => a != da && a != srcArg).OrderBy(a => a.Parameter.Ordinal).ToList();
            var ops = (srcOp == null ? new IOperation[0] : new[] { srcOp }).Concat(others.Select(a => a.Value)).Append(da.Value).ToArray();
            var vals = Operands(ops);
            var d = vals[vals.Length - 1];
            var src = srcOp == null ? null : vals[0];
            // (the sequence and the delegate: not null, or it throws ArgumentNullException)
            if (src != null)
            {
                Emit(KCheck.Of(NotNull(src), "CSV1013", srcOp.Syntax, $"'{srcOp.Syntax}' might be null: '{m.Name}' would throw"));
            }
            Emit(KCheck.Of(NotNull(d), "CSV1013", da.Syntax, $"'{da.Value.Syntax}' might be null: '{m.Name}' would throw"));
            var (lambda, quiet, free) = Handed(da);
            if (!free)
            {
                KExpr each = null;
                string what = null;
                if (kind == "index")
                {
                    var (lo, hi) = (vals[0], vals[1]);
                    each = KQuant.ForAll(
                        "q$i",
                        Implies(AndAlso(Le(lo, new KVar("q$i")), Lt(new KVar("q$i"), hi)), new KOp(DelegateFunction(FunctionKind.DelegatePre, key), d, new KVar("q$i"))));
                    what = $"each index from {others[0].Value.Syntax} up to {others[1].Value.Syntax}";
                }
                else if (kind == "each" && quiet && type.DelegateInvokeMethod.Parameters.Length == 1)
                {
                    var st = srcOp.Type;
                    var qi = new KVar("q$i");
                    KExpr len;
                    KExpr element;
                    if (IsArray(st))
                    {
                        len = Length(src);
                        element = FromItem(Sel(Elements(st), src, qi), ((IArrayTypeSymbol)st).ElementType);
                    }
                    else
                    {
                        foreach (var model in ModelsOf((INamedTypeSymbol)st))
                        {
                            _p.Models[model.Name] = model;
                        }
                        len = Sel(SizeMap, src);
                        var items = ModelOf("Items", (INamedTypeSymbol)st).Name;
                        element = FromItem(Sel(items, src, qi), ((INamedTypeSymbol)st).TypeArguments[0]);
                    }
                    each = KQuant.ForAll("q$i", Implies(AndAlso(Le(KLit.Zero, qi), Lt(qi, len)), new KOp(DelegateFunction(FunctionKind.DelegatePre, key), d, element)));
                    what = $"each element of {srcOp.Syntax}";
                }
                if (each != null)
                {
                    Emit(KCheck.Of(each, "CSV1001", da.Syntax, $"'{m.Name}' calls this with {what}, but it might not accept them all"));
                }
                else
                {
                    Emit(KCheck.Of(
                        AcceptsAll(d, da.Value),
                        "CSV1029",
                        da.Syntax,
                        lambda != null ? $"'{m.Name}' may call this with anything (it may change what it is called with), but its precondition might not hold for them all"
                                                     : $"'{m.Name}' may call '{da.Value.Syntax}' with any arguments, but it isn't known to accept them all: say so with Spec.Requires(Spec.Total({da.Value.Syntax}))"));
                }
            }
            // (a count is of the elements there were: what the delegate does to a list ends the loop, or isn't seen by it)
            string many = null;
            if (m.Name is "Count" or "LongCount" && src != null)
            {
                many = Declare("t$" + _temps++, KernelTypes.Compilation.GetSpecialType(SpecialType.System_Int32));
                Emit(KAssign.Of(many, IsArray(srcOp.Type) ? Length(src) : Sel(SizeMap, src)));
            }
            // (what the delegate may change, and what the member writes: anything, unless the delegate changes nothing)
            // (holding permissions: the delegate is given none, so it may only be one that changes nothing)
            if (_p.UsesPerm)
            {
                Emit(KCheck.Of(
                    new KOp("$nochange", d),
                    "CSV1016",
                    da.Syntax,
                    $"'{m.Name}' calls '{da.Value.Syntax}', which may write anything, which this method's permissions don't allow (say it changes nothing with Spec.ChangesNothing)"));
            }
            // (one that changes nothing: the sequence is all that changes)
            else if (kind == "write" && quiet)
            {
                SequenceWritten(src, srcOp.Type, m.Name == "Sort", call.Syntax);
            }
            else if (kind == "write")
            {
                _p.HavocsAll = true;
                _p.CallsDelegates = true;
                Emit(new KHavocAll { At = da.Syntax, Delegate = d, Key = key, Also = src });
            }
            else if (!quiet)
            {
                _p.HavocsAll = true;
                _p.CallsDelegates = true;
                Emit(new KHavocAll { At = da.Syntax, Delegate = d, Key = key });
            }
            ThrownBy(lambda, quiet);
            if (call.Type == null || call.Type.SpecialType == SpecialType.System_Void || !InSubset(call.Type))
            {
                return null;
            }
            var r = Declare("t$" + _temps++, call.Type);
            Emit(KHavoc.Of(r));
            if (many != null)
            {
                Emit(KAssume.Of(AndAlso(Le(KLit.Zero, new KVar(r)), Le(new KVar(r), new KVar(many))), Why.Library));
            }
            if (m.Name is "FindIndex" or "FindLastIndex" && src != null)
            {
                var len = IsArray(srcOp.Type) ? Length(src) : Sel(SizeMap, src);
                Emit(KAssume.Of(AndAlso(Le(KLit.MinusOne, new KVar(r)), Lt(new KVar(r), len)), Why.Library));
            }
            return new KVar(r);
        }

        /// <summary>
        /// A delegate a library object keeps (Lazy's factory), to call later: it must write nothing, as nothing says when
        /// it runs; what the constructor's stub says it accepts (Spec.Pre), or anything (CSV1029).
        /// </summary>
        private void StoredInLibrary(IMethodSymbol ctor, IArgumentOperation x, KExpr d)
        {
            var (lambda, quiet, free) = Handed(x);
            if (!quiet)
            {
                throw new NotTranslated("a delegate that may write, kept by a library object");
            }
            if (free)
            {
                return;
            }
            var type = (INamedTypeSymbol)x.Parameter.Type;
            var key = FuncKey(type);
            _p.AddDelegateKey(key);
            var stub = _contractOf?.Invoke(ctor);
            bool pre = stub != null && stub.IsStub && type.DelegateInvokeMethod.Parameters.Length == 0 && stub.Requires.Any(r => r.DescendantsAndSelf().OfType<IInvocationOperation>().Any(i =>
                SpecSymbols.IsSpecClass(i.TargetMethod.ContainingType) && i.TargetMethod.Name is "Pre" or "Total" && i.Arguments.Length == 1 &&
                Unconverted(i.Arguments[0].Value) is IParameterReferenceOperation p && p.Parameter.Name == x.Parameter.Name));
            if (pre)
            {
                Assumed(ctor);
                Emit(KCheck.Of(
                    new KOp(DelegateFunction(FunctionKind.DelegatePre, key), d),
                    "CSV1001",
                    x.Syntax,
                    $"'{ctor.ContainingType.Name}' calls '{x.Value.Syntax}', but its precondition might not hold"));
            }
            else
            {
                Emit(KCheck.Of(
                    AcceptsAll(d, x.Value),
                    "CSV1029",
                    x.Syntax,
                    $"'{ctor.ContainingType.Name}' may call '{x.Value.Syntax}' with anything, but it isn't known to accept them all"));
            }
        }

        /// <summary>
        /// A collection's member without a stub (List.TrimExcess): it may change the collection it is called on, as any
        /// library member handed it may (against the caller's frame, CSV1017), and nothing else; what it gives isn't known.
        /// </summary>
        private KExpr CollectionUnstubbed(IMethodSymbol callee, IOperation instance, IReadOnlyList<IArgumentOperation> arguments, SyntaxNode at)
        {
            var recv = Expr(Unconverted(instance));
            Emit(KCheck.Of(NotNull(recv), "CSV1013", instance.Syntax, $"'{instance.Syntax}' might be null in '{at}'"));
            // (an argument boxed for it, to object: what it is, as the library's use of it isn't modeled)
            foreach (var a in arguments.OrderBy(a => a.Parameter.Ordinal))
            {
                Evaluate(a.Value is IConversionOperation { IsImplicit: true, Type.SpecialType: SpecialType.System_Object } box && InSubset(box.Operand.Type) ? box.Operand : a.Value);
            }
            foreach (var model in ModelsOf((INamedTypeSymbol)callee.ContainingType))
            {
                _p.Models[model.Name] = model;
                Emit(KRow.Of(model.Name, recv, new KVar(LinqMap(model.Row)), at: at));
            }
            if (SizeModelOf(callee) is string size)
            {
                Emit(KAssume.Of(Ge(Sel(size, recv), KLit.Zero), Why.Library));
            }
            if (callee.ReturnsVoid)
            {
                return null;
            }
            var r = Declare("t$" + _temps++, callee.ReturnType);
            Emit(KHavoc.Of(r));
            return new KVar(r);
        }

        /// <summary>A list's or an array's elements are others now, and nothing else changes: as many as there were (Sort), or no more (RemoveAll).</summary>
        private void SequenceWritten(KExpr sequence, ITypeSymbol type, bool asMany, SyntaxNode at)
        {
            if (IsArray(type))
            {
                Emit(KRow.Of(Elements(type), sequence, new KVar(LinqMap("[int]" + ElementValue(Elements(type)))), at: at));
                return;
            }
            var were = Declare("t$" + _temps++, KernelTypes.Compilation.GetSpecialType(SpecialType.System_Int32));
            foreach (var model in ModelsOf((INamedTypeSymbol)type))
            {
                _p.Models[model.Name] = model;
            }
            Emit(KAssign.Of(were, Sel(SizeMap, sequence)));
            foreach (var model in ModelsOf((INamedTypeSymbol)type))
            {
                Emit(KRow.Of(model.Name, sequence, new KVar(LinqMap(model.Row)), at: at));
            }
            var size = Sel(SizeMap, sequence);
            Emit(KAssume.Of(asMany ? Eq(size, new KVar(were)) : AndAlso(Le(KLit.Zero, size), Le(size, new KVar(were))), Why.Library));
        }

        private string SizeModelOf(IMethodSymbol m) => ModelsOf((INamedTypeSymbol)m.ContainingType).Any(x => x.Name == SizeMap) ? SizeMap : null;

        /// <summary>
        /// Array.Reverse(a), Array.Copy(src, dst, n) and (src, i, dst, j, n), Array.Resize(ref a, n), as their stubs have
        /// them: the array's elements now (Reverse's, the old ones the other way round; Copy's, those it doesn't copy as
        /// they were, the copied ones not known, as Copy converts); a new array of the size, nothing known of its
        /// elements, for Resize. Their preconditions, CSV1001; a null array, CSV1014.
        /// </summary>
        private (bool, KExpr) ArrayHelper(IInvocationOperation call)
        {
            var m = call.TargetMethod;
            var ordered = call.Arguments.OrderBy(a => a.Parameter.Ordinal).ToList();
            WrittenAsAny(call);
            // (Sort(a): a written, its order the comparer's, as its stub has it)
            if (m.Name == "Sort" && ordered.Count == 1 && IsArray(Unconverted(ordered[0].Value).Type))
            {
                var at = Unconverted(ordered[0].Value).Type;
                var a = Expr(Unconverted(ordered[0].Value));
                CheckNotNull(ordered[0], a, m);
                var map = Elements(at);
                Emit(KRow.Of(map, a, new KVar(LinqMap("[int]" + ElementValue(map))), at: call.Syntax));
                return (true, null);
            }
            // (IndexOf(a, v): -1, or an index of a, as its stub has it)
            if (m.Name == "IndexOf" && ordered.Count == 2 && IsArray(Unconverted(ordered[0].Value).Type) && m.ReturnType.SpecialType == SpecialType.System_Int32)
            {
                var a = Expr(Unconverted(ordered[0].Value));
                CheckNotNull(ordered[0], a, m);
                Evaluate(ordered[1].Value);
                var r = Declare("t$" + _temps++, m.ReturnType);
                Emit(KHavoc.Of(r));
                Emit(KAssume.Of(AndAlso(Le(KLit.MinusOne, new KVar(r)), Lt(new KVar(r), Length(a))), Why.Library));
                return (true, new KVar(r));
            }
            if (m.Name == "Reverse" && ordered.Count == 1 && IsArray(Unconverted(ordered[0].Value).Type))
            {
                var at = Unconverted(ordered[0].Value).Type;
                var a = Expr(Unconverted(ordered[0].Value));
                CheckNotNull(ordered[0], a, m);
                var map = Elements(at);
                var was = Declare("t$" + _temps++, _model.Compilation.GetSpecialType(SpecialType.System_Int32));
                var old = new KVar(LinqMap("[int]" + ElementValue(map)));
                Emit(KSpecStmt.AssumedFree(
                    KQuant.ForAll(
                 "i$r",
                 Eq(Sel(old, new KVar("i$r")), Sel(map, a, new KVar("i$r")))),
                    call.Syntax,
                    argumentAt: call.Syntax));
                var row = new KVar(LinqMap("[int]" + ElementValue(map)));
                Emit(KRow.Of(map, a, row, at: call.Syntax));
                var i = new KVar("i$r");
                Emit(KSpecStmt.AssumedFree(
                    KQuant.ForAll(
                 "i$r",
                 Implies(AndAlso(Le(KLit.Zero, i), Lt(i, Length(a))),
                                                                                            Eq(Sel(row, i), Sel(old, Minus(Minus(Length(a), KLit.One), i))))),
                    call.Syntax,
                    argumentAt: call.Syntax));
                return (true, null);
            }
            // (of a System.Array, whose elements' map isn't known: any array may be the one written)
            if (m.Name == "Copy" && m.ContainingType.SpecialType == SpecialType.System_Array &&
                ordered.Any(a => a.Parameter.Type.SpecialType == SpecialType.System_Array && !IsArray(Unconverted(a.Value).Type)))
            {
                foreach (var a in ordered)
                {
                    var given = Expr(Unconverted(a.Value));
                    if (a.Parameter.Type.SpecialType == SpecialType.System_Array)
                    {
                        CheckNotNull(a, given, m);
                    }
                }
                _p.AddWarning(new VerificationDiagnostic("CSV1900", false, $"'{call.Syntax}': whether the elements copied are there isn't checked, as the arrays' type isn't known", call.Syntax.GetLocation().GetLineSpan()));
                _p.HavocsAll = true;
                _p.CallsDelegates = true;
                Emit(new KHavocAll { At = call.Syntax });
                MayThrow();
                return (true, null);
            }
            if (m.Name == "Copy" && ordered.Count is 3 or 5 && ordered.All(a => a.Parameter.RefKind == RefKind.None) &&
                IsArray(Unconverted(ordered[0].Value).Type) && IsArray(Unconverted(ordered[ordered.Count == 3 ? 1 : 2].Value).Type))
            {
                var src = Expr(Unconverted(ordered[0].Value));
                CheckNotNull(ordered[0], src, m);
                KExpr si = ordered.Count == 5 ? Expr(ordered[1].Value) : KLit.Zero;
                var dstArg = ordered[ordered.Count == 3 ? 1 : 2];
                var dst = Expr(Unconverted(dstArg.Value));
                CheckNotNull(dstArg, dst, m);
                KExpr di = ordered.Count == 5 ? Expr(ordered[3].Value) : KLit.Zero;
                var n = Expr(ordered[ordered.Count - 1].Value);
                CheckPrecondition(AndAlso(AndAlso(Le(KLit.Zero, si), Le(KLit.Zero, di)),
                            AndAlso(Le(KLit.Zero, n), AndAlso(Le(si, Minus(Length(src), n)), Le(di, Minus(Length(dst), n))))), "0 <= sourceIndex && 0 <= destinationIndex && 0 <= length && sourceIndex <= sourceArray.Length - length && destinationIndex <= destinationArray.Length - length", call.Syntax, m.Name);
                var dt = Unconverted(dstArg.Value).Type;
                var map = Elements(dt);
                var old = new KVar(LinqMap("[int]" + ElementValue(map)));
                var i = new KVar("i$c");
                Emit(KSpecStmt.AssumedFree(KQuant.ForAll("i$c", Eq(Sel(old, i), Sel(map, dst, i))), call.Syntax, argumentAt: call.Syntax));
                var row = new KVar(LinqMap("[int]" + ElementValue(map)));
                Emit(KRow.Of(map, dst, row, at: call.Syntax));
                Emit(KSpecStmt.AssumedFree(
                    KQuant.ForAll(
                 "i$c",
                 Implies(OrElse(Lt(i, di), Le(Plus(di, n), i)),
                                                                                            Eq(Sel(row, i), Sel(old, i)))),
                    call.Syntax,
                    argumentAt: call.Syntax));
                return (true, null);
            }
            if (m.Name == "Resize" && ordered.Count == 2 && ordered[0].Parameter.RefKind == RefKind.Ref && m.IsGenericMethod && IsArray(ordered[0].Value.Type))
            {
                var resized = LentOf(ordered[0].Value, receiver: false) is Lent place ? Lend(ordered[0].Value, place, written: true) : throw new NotTranslated("Array.Resize of what isn't a variable or an array's cell");
                var n = Operands(ordered[0].Value, ordered[1].Value)[1];
                _lending.Remove(ordered[0].Value);
                CheckPrecondition(Ge(n, KLit.Zero), "newSize >= 0", call.Syntax, m.Name);
                var t = Declare("t$" + _temps++, ordered[0].Value.Type);
                Emit(KNew.Of(t, ordered[0].Value.Type, n));
                var map = Elements(ordered[0].Value.Type);
                Emit(KRow.Of(map, new KVar(t), new KVar(LinqMap("[int]" + ElementValue(map)))));
                Emit(KAssign.Of(resized.Given, new KVar(t)));
                CopyBack(new List<Lent> { resized });
                return (true, null);
            }
            return (false, null);
        }

        private void CheckNotNull(IArgumentOperation a, KExpr v, IMethodSymbol m) =>
            Emit(KCheck.Of(
                NotNull(v),
                "CSV1014",
                a.Syntax,
                $"'{a.Value.Syntax}' might be null, but parameter '{a.Parameter.Name}' of '{m.Name}' is not nullable"));

        /// <summary>Does this collection member call its elements' Equals or GetHashCode, of a class of the program's that has its own?</summary>
        private static bool RunsEquals(IMethodSymbol callee)
        {
            if (!(callee.ContainingType is INamedTypeSymbol ct) || ct.TypeArguments.Length == 0 || !ProgramEquality(ct.TypeArguments[0]))
            {
                return false;
            }
            var kind = CollectionKind(ct);
            var keyed = callee.OriginalDefinition.Parameters.Any(p => p.Type is ITypeParameterSymbol { Ordinal: 0 });
            return kind is "Dictionary" or "HashSet" ? keyed : callee.Name is "Contains" or "IndexOf" or "LastIndexOf" or "Remove" or "BinarySearch";
        }

        /// <summary>A delegate handed to a library member: the lambda it is, if it is one; whether it writes nothing; whether it accepts anything.</summary>
        private (IAnonymousFunctionOperation lambda, bool quiet, bool free) Handed(IArgumentOperation da)
        {
            var value = Unconverted(da.Value);
            var lambda = value is IDelegateCreationOperation dc ? LambdaOf(dc.Target) ?? LambdaBySymbol(dc.Target) : null;
            // (a method named, as where it is made a delegate)
            bool quiet = lambda != null ? WritesNothing(lambda) : value is IDelegateCreationOperation { Target: IMethodReferenceOperation { Method: var named } } && !Engine.IsOverridable(named) && WritesNothing(named);
            bool free = lambda != null && _contractOf?.Invoke(lambda.Symbol) is Contract lc && lc.OwnRequires.Count == 0;
            return (lambda, quiet, free);
        }

        /// <summary>A library member whose stub contract the proof assumes.</summary>
        private void Assumed(IMethodSymbol m)
        {
            if (_p.Result != null && _contractOf?.Invoke(m) is Contract c && c.IsStub)
            {
                lock (_p.Result.Assumptions) _p.Result.AddAssumption(c.Method.ToDisplayString());
            }
        }

        /// <summary>
        /// A library member called as a procedure: a plain one (not a [Pure] stub's, which is a function), of a stub's
        /// contract or none (its result unknown), where the effects analysis says what it may write, of the subset's
        /// types, static or of a string, a library object or interface or a token. (What a stub's Spec.Modifies names is
        /// its frame, as a method's of the program is; a constructor or a setter is one only by a stub, or its library's header.)
        /// </summary>
        private bool LibraryStub(IMethodSymbol m) =>
            PlainLibraryMember(m) && _contractOf?.Invoke(m) is Contract c && (c.IsStub || !ChangesReceiver(m) && (c.Header != null || !c.HasSource && !(m.MethodKind is MethodKind.Constructor or MethodKind.PropertySet))) && !c.IsTrusted &&
            KernelTypes.MayWriteHeap != null && KernelTypes.RunsUserCode != null &&
            m.Parameters.All(x => (x.RefKind == RefKind.None || x.RefKind == RefKind.Out && (c.IsStub || c.Header != null)) && InSubset(x.Type)) && (m.ReturnsVoid || InSubset(m.ReturnType)) &&
            (m.IsStatic || IsString(m.ContainingType) || IsLibraryObject(m.ContainingType) || IsLibraryStruct(m.ContainingType) || IsLibraryInterface(m.ContainingType) || IsToken(m.ContainingType));

        /// <summary>A struct's member that may change the struct it is called on, of which only a stub's contract says how.</summary>
        private static bool ChangesReceiver(IMethodSymbol m) => !m.IsStatic && m.MethodKind != MethodKind.Constructor && IsLibraryStruct(m.ContainingType) && !m.IsReadOnly;

        /// <summary>A collection of the library's that the kernel has no model of (Collection&lt;T&gt;, ObservableCollection&lt;T&gt;): a library object that can be enumerated.</summary>
        private static bool UnmodeledCollection(ITypeSymbol t) =>
            t != null && IsLibraryObject(t) && t.AllInterfaces.Any(i => i.OriginalDefinition.SpecialType == SpecialType.System_Collections_Generic_IEnumerable_T);

        /// <summary>A library's method, accessor or library object's constructor, not a collection's, not a [Pure] stub's, not async; a generic one by a stub alone.</summary>
        private bool PlainLibraryMember(IMethodSymbol m) =>
            m.DeclaringSyntaxReferences.Length == 0 && !IsCollection(m.ContainingType) && !IsStub(m) && _contractOf?.Invoke(m) is Contract gc && GenericByStub(m, gc) &&
            (m.ContainingType is INamedTypeSymbol { TypeKind: not TypeKind.Interface } || IsLibraryInterface(m.ContainingType)) &&
            (m.MethodKind is MethodKind.Ordinary or MethodKind.PropertyGet or MethodKind.PropertySet || MakesLibraryObject(m)) && !m.IsAsync;

        /// <summary>
        /// A library member without a stub: it may write the arrays it is handed (or the
        /// user code it runs does) where it may write memory at all (MayWriteHeap), any field where what it's handed
        /// may run the program's code or reach models (WritesFieldsAt), and nothing else; its ref and out arguments
        /// and its result are values not known (not null where they're declared so). Its receiver mustn't be null
        /// (CSV1013). Not where it is handed a delegate, where exceptions are seen, or cells are held.
        /// </summary>
        private (bool, KExpr) LibraryCall(IInvocationOperation call)
        {
            var outer = _cause;
            _cause = CallCause(call.TargetMethod) ?? outer;
            try
            {
                return LibraryCallCore(call);
            }
            finally
            {
                _cause = outer;
            }
        }

        private (bool, KExpr) LibraryCallCore(IInvocationOperation call)
        {
            var m = call.TargetMethod;
            if (m.DeclaringSyntaxReferences.Length > 0 || SpecSymbols.IsSpecClass(m.ContainingType) || m.ContainingNamespace?.ToDisplayString()?.StartsWith("CsVerify") == true ||
                KernelTypes.MayWriteHeap == null || KernelTypes.WritesFieldsAt == null || _p.Ghost || _contract.IsPure || _contract.IsLemma)
            {
                return (false, null);
            }
            // (a member with a stub is its stub's: Array.Fill, a list's)
            // (an async stub's, not awaited at once: the task is the library's, its contract of what it gives when awaited)
            bool asyncStub = KernelTypes.AsyncStub?.Invoke(m.OriginalDefinition) == true && !_awaiting;
            if (IsStub(m.OriginalDefinition) || !asyncStub && _contractOf?.Invoke(m) is Contract lc && (lc.IsStub || lc.IsPure))
            {
                return (false, null);
            }
            // (a member whose library says what it writes is the procedure of that header)
            if (_contractOf?.Invoke(m) is Contract { Header: not null } && LibraryStub(m.OriginalDefinition))
            {
                return (false, null);
            }
            // (a library struct's member without a stub, that may change it)
            if (call.Instance != null && ChangesReceiver(m))
            {
                throw new NotTranslated($"a call of {m.Name}, which has no stub and may change the {m.ContainingType.Name} it is called on");
            }
            // (a delegate it's handed may run the program's code; one left at its default, null, runs nothing; a Func or an
            // Action: it must accept anything, and what it may change, changes)
            var handed = call.Arguments.Where(a => (a.Value.Type?.TypeKind == TypeKind.Delegate || a.Parameter?.Type.TypeKind == TypeKind.Delegate) &&
                                                   !(a.ArgumentKind == ArgumentKind.DefaultValue && a.Value.ConstantValue is { HasValue: true, Value: null })).ToList();
            // (one that runs it alongside, a thread pool's, a timer's, a task's continuation: it may run at any moment from
            // now on, so it may only be one that changes nothing, CSV1027; holding permissions, one too, CSV1016)
            bool alongside = handed.Count > 0 && (IsTaskLike(m.ReturnType) || m.ContainingNamespace?.ToDisplayString() is "System.Threading" or "System.Threading.Tasks" || m.ContainingType?.Name == "Timer");
            // (a lambda of a delegate type of the library's (WaitCallback, TimerCallback) handed to run alongside: whether it
            // writes is its own (its body is verified on its own); nothing else of it is the call's)
            var alongLambdas = alongside ? handed.Where(a => !IsFunc(a.Parameter.Type) && a.Parameter.RefKind == RefKind.None &&
                                                             Unconverted(a.Value) is IDelegateCreationOperation adc && LambdaOf(adc.Target) != null).ToList()
                                         : new List<IArgumentOperation>();
            handed = handed.Except(alongLambdas).ToList();
            // (a Func or an Action run alongside, Task.Run's: a task's, not a library call's)
            // (awaited at once, and not one of the framework's, which run several at once: it is done with them by then)
            if (alongside && handed.Count > 0 && (!_awaiting || m.ContainingNamespace?.ToDisplayString() is string space && (space == "System" || space.StartsWith("System.", StringComparison.Ordinal))))
            {
                return (false, null);
            }
            if (handed.Any(a => !IsFunc(a.Parameter.Type) || a.Parameter.RefKind != RefKind.None))
            {
                return (false, null);
            }
            bool plain = handed.Count == 0 && ReachesOnlyArrays(call.Instance) && call.Arguments.All(a => a.ArgumentKind != ArgumentKind.Explicit || ReachesOnlyArrays(a.Value));
            if (!m.ReturnsVoid && !InSubset(m.ReturnType))
            {
                return (false, null);
            }
            // (a lock's object, a semaphore of a field, not null where it's declared so: a reference the kernel doesn't keep)
            bool lockObject = call.Instance is IFieldReferenceOperation { Field: var lof } && IsLockObject(lof) && NotNullable(lof.Type) && IsSemaphore(lof.Type) && m.Name == "Dispose";
            if (call.Instance != null && !lockObject && !(InSubset(call.Instance.Type) || IsLibraryObject(call.Instance.Type)))
            {
                return (false, null);
            }
            foreach (var a in call.Arguments.Where(a => a.ArgumentKind == ArgumentKind.Explicit && !alongLambdas.Contains(a)))
            {
                if (a.Parameter.RefKind != RefKind.Out && !InSubset(a.Value.Type) && !(a.Value is IConversionOperation { IsImplicit: true } ac && IsArray(ac.Operand.Type)) &&
                    !(a.Value is IInterpolatedStringOperation) && !IsQuoted(a.Value))
                {
                    return (false, null);
                }
            }
            foreach (var a in alongLambdas)
            {
                if (!WritesNothing(LambdaOf(((IDelegateCreationOperation)Unconverted(a.Value)).Target)))
                {
                    Emit(KCheck.Of(
                        KLit.False,
                        "CSV1027",
                        a.Syntax,
                        notAssumedAfter: true,
                        message: $"'{m.Name}' runs this alongside this code, at any moment from now on, and it writes: it may only be code that changes nothing"));
                }
            }
            // (the arrays it's handed, under cell permissions)
            var cellArrays = new List<(KExpr array, ITypeSymbol type)>();
            // (the library's collections it's handed, which the kernel has no model of)
            var unmodeled = new List<KExpr>();
            // (and the objects whose state the kernel has no model of)
            var hidden = new List<KExpr>();
            if (call.Instance != null && !lockObject)
            {
                var receiver = Expr(call.Instance);
                if (UnmodeledCollection(Unconverted(call.Instance).Type))
                {
                    unmodeled.Add(receiver);
                }
                if (HasHiddenState(Unconverted(call.Instance).Type))
                {
                    hidden.Add(receiver);
                }
                if (!m.IsStatic && !call.Instance.Type.IsValueType)
                {
                    Emit(KCheck.Of(NotNull(receiver), "CSV1013", call.Instance.Syntax, $"'{call.Instance.Syntax}' might be null in '{call.Syntax}'"));
                }
                if (IsArray(call.Instance.Type))
                {
                    cellArrays.Add((receiver, call.Instance.Type));
                }
            }
            // (an argument boxed or cast up to object for it: what it is, since the library's use of it isn't modeled)
            var delegates = new List<(IArgumentOperation arg, KExpr value)>();
            // (what it has by reference: a place, whose value it may leave another)
            var lent = new Dictionary<IArgumentOperation, Lent>();
            foreach (var a in call.Arguments)
            {
                if (a.Parameter.RefKind is RefKind.Ref or RefKind.Out && LentOf(a.Value is IDeclarationExpressionOperation declared ? declared.Expression : a.Value, receiver: false) is Lent place)
                {
                    lent[a] = Lend(a.Value, place, written: true);
                    LentHere(place);
                    _lending.Remove(a.Value);
                    if (a.Parameter.RefKind == RefKind.Ref)
                    {
                        CopyIn(new List<Lent> { place });
                    }
                }
                if (!(a.ArgumentKind == ArgumentKind.Explicit && a.Parameter.RefKind != RefKind.Out && !IsQuoted(a.Value) &&
                                                                                       (InSubset(a.Value.Type) || a.Value is IConversionOperation { IsImplicit: true } ac && IsArray(ac.Operand.Type))))
                {
                    continue;
                }
                // (an array as System.Array: the array)
                var taken = a.Value is IConversionOperation { IsImplicit: true } box && (box.Type.SpecialType == SpecialType.System_Object && InSubset(box.Operand.Type) || IsArray(box.Operand.Type) && !InSubset(box.Type)) ? box.Operand : a.Value;
                // (evaluated, once, whether or not anything below reads it: in a[i] i must be in range, though what the
                // library does with the element isn't known)
                var av = lent.TryGetValue(a, out var by) ? new KVar(by.Given) : Once(Expr(taken), taken.Type);
                if (handed.Contains(a))
                {
                    delegates.Add((a, av));
                }
                if (IsArray(Unconverted(a.Value).Type))
                {
                    cellArrays.Add((av, Unconverted(a.Value).Type));
                }
                if (UnmodeledCollection(Unconverted(a.Value).Type))
                {
                    unmodeled.Add(av);
                }
                if (HasHiddenState(Unconverted(a.Value).Type))
                {
                    hidden.Add(av);
                }
                // (a parameter not nullable: the caller proves its argument isn't null, CSV1014)
                if (a.Parameter.RefKind == RefKind.None && IsNullable(a.Value.Type) && StaticChecks.IsNonNullable(a.Parameter))
                {
                    Emit(KCheck.Of(
                        NotNull(av),
                        "CSV1014",
                        a.Syntax,
                        (a.Value.ConstantValue is { HasValue: true, Value: null } ? "null is passed" : $"'{a.Value.Syntax}' might be null,") + $" but parameter '{a.Parameter.Name}' of '{m.Name}' is not nullable"));
                }
            }
            if (delegates.Count != handed.Count)
            {
                throw new NotTranslated("a delegate handed to " + m.Name + " that isn't a value");
            }
            foreach (var (da, dv) in delegates)
            {
                var key = FuncKey(da.Parameter.Type);
                _p.AddDelegateKey(key);
                var (lambda, quiet, free) = Handed(da);
                if (!free)
                {
                    Emit(KCheck.Of(
                        AcceptsAll(dv, da.Value),
                        "CSV1029",
                        da.Syntax,
                        lambda != null ? $"'{m.Name}' may call this with any arguments, but its precondition might not hold for them all"
                                                     : $"'{m.Name}' may call '{da.Value.Syntax}' with any arguments, but it isn't known to accept them all: say so with Spec.Requires(Spec.Total({da.Value.Syntax}))"));
                }
                if (_p.UsesPerm && !quiet)
                {
                    Emit(KCheck.Of(
                        new KOp("$nochange", dv),
                        "CSV1016",
                        da.Syntax,
                        $"'{m.Name}' calls '{da.Value.Syntax}', which may write anything, which this method's permissions don't allow (say it changes nothing with Spec.ChangesNothing)"));
                }
                else if (!quiet)
                {
                    _p.HavocsAll = true;
                    _p.CallsDelegates = true;
                    Emit(new KHavocAll { At = da.Syntax, Delegate = dv, Key = key });
                }
                ThrownBy(lambda, quiet);
            }
            ReentryUnderLock(m, call.Syntax);
            // (an operator of LINQ to Objects changes nothing itself: only what it is handed may)
            bool silent = IsEnumerableCall(m) && handed.All(a => Handed(a).quiet) && KernelTypes.Fields?.RunsOtherCodeAt(call, _ => true) == false;
            bool arrays = !silent && KernelTypes.MayWriteHeap(m), fields = !silent && KernelTypes.WritesFieldsAt(call);
            if (fields)
            {
                _p.HavocsAll = true;
                _p.CallsDelegates = true;
                Emit(new KHavocAll { At = call.Syntax });
            }
            else if (arrays || cellArrays.Count > 0)
            {
                // (the arrays it may read or write: Checks's, which knows whether cells are held)
                var la = new KLibraryArrays
                {
                    Write = arrays,
                    Plain = plain,
                    Spans = call.Arguments.Any(a => a.ArgumentKind == ArgumentKind.Explicit && StaticChecks.IsWritableSequence(a.Parameter.Type) && !IsArray(Unconverted(a.Value).Type)) ||
                            !m.IsStatic && StaticChecks.IsWritableSequence(m.ContainingType) && !IsArray(call.Instance?.Type),
                    At = call.Syntax,
                };
                if (arrays)
                {
                    foreach (var t in ElementTypes)
                    {
                        la.AddFresh((ElementMap(t), LinqMap("[Ref][int]" + ElementValue(t))));
                    }
                    // (and the arrays whose cells are kept as boxes)
                    if (SharedKinds is { Count: > 0 })
                    {
                        _p.Models[BoxItems] = MapOf(BoxItems);
                        la.AddFresh((BoxItems, LinqMap("[Ref][int]Box")));
                    }
                }
                foreach (var (array, type) in cellArrays)
                {
                    la.AddArray((array, Elements(type), arrays ? LinqMap("[int]" + ElementValue(Elements(type))) : null));
                }
                Emit(la);
            }
            // (a collection of the library's it's handed, which the kernel has no model of: what a collection interface
            // reads of it is a value of the state ($oitem), and a method of the library's may change it. Its version, a
            // part of the state, is another after: so is every such value, as one may be a view of another)
            if (!fields && m.MethodKind == MethodKind.Ordinary)
            {
                foreach (var given in unmodeled)
                {
                    _p.Models[VersionMap] = MapOf(VersionMap);
                    var version = Declare("t$" + _temps++, KernelTypes.Compilation.GetSpecialType(SpecialType.System_Int32));
                    Emit(KHavoc.Of(version));
                    Emit(KRow.Of(VersionMap, given, new KVar(version)));
                    _p.Models[UnmodeledMap] = MapOf(UnmodeledMap);
                    var state = Declare("t$" + _temps++, KernelTypes.Compilation.GetSpecialType(SpecialType.System_Int32));
                    Emit(KHavoc.Of(state));
                    Emit(KRow.Of(UnmodeledMap, given, new KVar(state)));
                }
            }
            // (an object it's handed whose state the kernel has no model of: what a [Pure] member reads of it may be
            // another after, and of any other such object, as one may hold another)
            if (!fields)
            {
                foreach (var given in hidden)
                {
                    _p.Models[HiddenMap] = MapOf(HiddenMap);
                    var after = Declare("t$" + _temps++, KernelTypes.Compilation.GetSpecialType(SpecialType.System_Int32));
                    Emit(KHavoc.Of(after));
                    Emit(KRow.Of(HiddenMap, given, new KVar(after)));
                }
            }
            // (the library's nullability: a non-nullable out is not null, a [MaybeNullWhen(b)]
            // one not where it returns !b; a [NotNull] argument is not null after, a [NotNullWhen(b)] one where it returns b)
            var whenNotNull = new List<(KExpr value, bool when)>();
            foreach (var a in call.Arguments.Where(a => a.Parameter.RefKind is RefKind.Ref or RefKind.Out))
            {
                var v = lent.TryGetValue(a, out var place) ? place.Given : RefVariable(a);
                Emit(KHavoc.Of(v));
                if (StaticChecks.IsNonNullable(a.Parameter) && IsNullable(a.Parameter.Type))
                {
                    Emit(KAssume.Of(NotNull(new KVar(v)), Why.Contract));
                }
                else if (StaticChecks.NotNullWhen(a.Parameter) is bool when && IsNullable(a.Parameter.Type))
                {
                    whenNotNull.Add((new KVar(v), when));
                }
            }
            CopyBack(lent.Values.ToList());
            foreach (var a in call.Arguments.Where(a => a.Parameter != null && a.Parameter.RefKind == RefKind.None && IsNullable(a.Value.Type) && Unconverted(a.Value) is ILocalReferenceOperation or IParameterReferenceOperation))
            {
                foreach (var attr in a.Parameter.OriginalDefinition.GetAttributes())
                {
                    var name = attr.AttributeClass?.ToDisplayString();
                    var value = Expr(Unconverted(a.Value));
                    if (name == "System.Diagnostics.CodeAnalysis.NotNullAttribute")
                    {
                        Emit(KAssume.Of(NotNull(value), Why.Library));
                    }
                    else if (name == "System.Diagnostics.CodeAnalysis.NotNullWhenAttribute" && m.ReturnType.SpecialType == SpecialType.System_Boolean &&
                             attr.ConstructorArguments.Length == 1 && attr.ConstructorArguments[0].Value is bool w)
                    {
                        whenNotNull.Add((value, w));
                    }
                }
            }
            // (where exceptions are seen: it may throw, anything, once it has done what it does)
            if (_cfgBlock != null && ThrowTarget(_cfgBlock.EnclosingRegion) is string throwsTo)
            {
                Emit(new KFork
                {
                    Overflow = KLit.False,
                    Target = throwsTo,
                    Exception = null,
                });
            }
            if (m.ReturnsVoid)
            {
                return (true, null);
            }
            var r = Declare("t$" + _temps++, call.Type);
            Emit(KHavoc.Of(r));
            if (IsNullable(call.Type) && NotNullResult(m))
            {
                Emit(KAssume.Of(NotNull(new KVar(r)), Why.Library));
                // (an array of a type not nullable that the library hands back, Split's: none of what it holds is null, as it
                // says; as it is now, whatever is stored in it after)
                if (call.Type is IArrayTypeSymbol { Rank: 1, ElementType: { IsReferenceType: true, NullableAnnotation: NullableAnnotation.NotAnnotated } } filled && IsArray(filled))
                {
                    var each = Atom();
                    ShapeFact(Over(KLit.Zero, new KOp("len", new KVar(r)), each, NotNull(FromItem(Sel(Elements(filled), new KVar(r), each), filled.ElementType))), call.Syntax);
                }
            }
            foreach (var (value, when) in whenNotNull)
            {
                Emit(KAssume.Of(Implies(when ? new KVar(r) : Not(new KVar(r)), NotNull(value)), Why.Library));
            }
            return (true, new KVar(r));
        }

        // (a lambda quoted as an expression tree is data: EF's configuration, nothing that runs)
        private bool IsQuoted(IOperation v) => Unconverted(v) is IAnonymousFunctionOperation || v.Type is INamedTypeSymbol { Name: "Expression", Arity: 1 } && v.Type.ContainingNamespace?.ToDisplayString() == "System.Linq.Expressions";

        // (all it can reach is the arrays it's handed: no object of another kind, which under cell permissions it must be)
        private bool ReachesOnlyArrays(IOperation v) => v == null || v.ConstantValue.HasValue || Scalar(v.Type) || IsString(v.Type) || IsArray(Unconverted(v).Type);

        /// <summary>A stub's call: its receiver (not null) and arguments; its precondition checked, its value the function's.</summary>
        /// <summary>
        /// A collection's member with a [Pure] stub, of a value (List.IndexOf, Stack.Peek), as the collection's type is
        /// here (in a stub's own contract, its type parameters as this collection's): a function of the collection's models.
        /// </summary>
        /// <summary>
        /// An argument of a collection's stub, as the collection compares it: a dictionary's or a set's key by its
        /// class of equals (a type parameter's value's: $eqk of its box), a string by its content; any other value as it is.
        /// </summary>
        private static KExpr Compared(KExpr value, IParameterSymbol taken)
        {
            bool key = CollectionKind(taken.ContainingType) is "Dictionary" or "HashSet" && taken.OriginalDefinition.Type is ITypeParameterSymbol { Ordinal: 0 };
            return IsBoxElement(taken.Type) ? (key ? new KOp("$eqk", value) : value) : key || IsString(taken.Type) ? Keyed(value, taken.Type) : value;
        }

        private IMethodSymbol CollectionFunction(IMethodSymbol m)
        {
            if (m.ReturnsVoid || m.IsStatic || m.IsGenericMethod || !(m.ContainingType is INamedTypeSymbol t))
            {
                return null;
            }
            if (t.TypeArguments.Any(a => a is ITypeParameterSymbol))
            {
                // (of a type parameter's values: the collection's own parameter stands for it, one function for them all;
                // a list's, a stack's and a queue's elements no stub compares)
                var args = t.TypeArguments.Select(Actual).Select((a, k) => IsBoxElement(a) ? t.OriginalDefinition.TypeParameters[k] : a).ToArray();
                if (args.Any(a => a is ITypeParameterSymbol && !IsBoxElement(a)) ||
                    args.Any(IsBoxElement) && !(CollectionKind(t) is "Dictionary" or "HashSet") && m.Name is "Contains" or "IndexOf" or "LastIndexOf" or "BinarySearch")
                {
                    return null;
                }
                t = t.OriginalDefinition.Construct(args);
                m = t.GetMembers(m.Name).OfType<IMethodSymbol>().FirstOrDefault(x => SymbolEqualityComparer.Default.Equals(x.OriginalDefinition, m.OriginalDefinition));
                if (m == null)
                {
                    return null;
                }
            }
            if (!IsCollection(t) || !InSubset(m.ReturnType) || m.Parameters.Any(p => p.RefKind != RefKind.None || !InSubset(p.Type)))
            {
                return null;
            }
            return _contractOf?.Invoke(m) is Contract c && c.IsStub && c.IsPure && c.Stub != null ? m : null;
        }

        /// <summary>
        /// Is this read by the method's own code alone (its statements, what it asserts, a loop's invariant), and not by
        /// its callers: not a contract, a [Pure] member's body, or a lambda's, whose value goes where it goes?
        /// </summary>
        private bool StaysHere(SyntaxNode at, LowerMode mode) =>
            _phase == 0 && !_p.Ghost && !_contract.IsPure && !_contract.IsLemma && !_contract.IsStub && _m.MethodKind is not (MethodKind.AnonymousFunction or MethodKind.LocalFunction) && !_isFunction(_m.OriginalDefinition) &&
            !at.Ancestors().Any(a => a is AnonymousFunctionExpressionSyntax or LocalFunctionStatementSyntax or QueryExpressionSyntax) &&
            (!mode.InSpec || at.Ancestors().OfType<InvocationExpressionSyntax>().Any(i => IsSpecCall(i, "Assert", "Assume", "Invariant")));

        private KExpr StubCall(IInvocationOperation call, LowerMode mode)
        {
            var called = call.TargetMethod;
            var definition = called.OriginalDefinition;
            var tags = TypeTags(called, openTypes: StaysHere(call.Syntax, mode));
            if (!TypeParametersOf(called).Zip(called.ContainingType.TypeArguments.Concat(called.TypeArguments)).All(x => Instantiates(x.First, x.Second)))
            {
                throw new NotTranslated("a call of " + called.Name + " with its type arguments");
            }
            _p.AddStub(call.TargetMethod.OriginalDefinition);
            var ordered = call.Arguments.OrderBy(a => a.Parameter.Ordinal).Select(a => a.Value).ToList();
            KExpr receiver = null;
            KExpr[] args;
            if (!mode.InSpec)
            {
                var v = Operands((call.Instance == null ? new IOperation[0] : new[] { call.Instance }).Concat(ordered).ToArray());
                receiver = call.Instance == null ? null : v[0];
                args = call.Instance == null ? v : v.Skip(1).ToArray();
            }
            else
            {
                receiver = call.Instance == null ? null : Lower(call.Instance, mode);
                args = ordered.Select(x => Lower(x, mode)).ToArray();
            }
            for (int k = 0; k < args.Length && !mode.InSpec; k++)
            {
                NotNullTypeArgument(args[k], called.Parameters[k], ordered[k].Syntax);
            }
            var value = Unbox(new KFnCall
            {
                Callee = definition,
                Receiver = receiver,
                ReceiverAt = call.Instance?.Syntax,
                Args = args.Select((a, k) => Box(a, definition.Parameters[k].Type, called.Parameters[k].Type)).ToArray(),
                TypeTags = tags,
                At = call.Syntax,
                Stub = true,
            }, definition.ReturnType, called.ReturnType);
            if (!mode.InSpec && value is KOp && IsTypeParameter(definition.ReturnType) && !Scalar(called.ReturnType) && !IsTypeParameter(called.ReturnType))
            {
                value = Hoisted(value, called.ReturnType);
                OfItsType(value, definition.ReturnType, called.ReturnType);
            }
            if (!mode.InSpec && value is KOp or KVar && IsNullable(called.ReturnType) && NotNullResult(called))
            {
                value = Hoisted(value, called.ReturnType);
                Emit(KAssume.Of(NotNull(value), Why.Contract));
            }
            return value;
        }

        /// <summary>An argument of a type parameter's that this call's type argument says is never null (a Box&lt;string&gt;'s T): checked.</summary>
        private void NotNullTypeArgument(KExpr value, IParameterSymbol x, SyntaxNode at)
        {
            FilledArgument(value, x, at);
            if (x.OriginalDefinition.Type is ITypeParameterSymbol && x.OriginalDefinition.Type.NullableAnnotation != NullableAnnotation.Annotated && MathTypes.SaysHeld(x.Type))
            {
                Emit(KCheck.Of(Held(value, x.Type), "CSV1014", at, $"'{at}' might be null, but parameter '{x.Name}' of '{x.ContainingSymbol.Name}' is not nullable: its type is {x.Type.ToDisplayString()}"));
            }
        }

        private KExpr Call(IInvocationOperation call)
        {
            if (!ReferenceEquals(_lastStarted, call))
            {
                Starts(call);
            }
            _lastStarted = null;
            if (call.TargetMethod.MethodKind == MethodKind.LocalFunction)
            {
                HandsOverThis(call.TargetMethod.DeclaringSyntaxReferences.Select(r => OperationAt(r.GetSyntax())).FirstOrDefault());
            }
            if (SpanExpr(call, LowerMode.Code) is KExpr span)
            {
                return span;
            }
            // (EF's change tracker: Lowering.EfTracker)
            // (EF's entries: Entry(o) and Property(...), the values they are)
            if (KernelTypes.Ef != null && call.Instance != null && EntryReadOnly(call))
            {
                return EntryTerm(call, null, spec: false);
            }
            if (KernelTypes.Ef != null && NamedValueRead(call, null, spec: false) is KExpr named)
            {
                return named;
            }
            var (tracker, trackerValue) = TrackerCall(call);
            if (tracker)
            {
                return trackerValue;
            }
            // (one of the tracker's that isn't read here, whatever its form: it may change what it is called on)
            if (_failed != null && KernelTypes.Ef != null && call.Instance != null && IsEfMethod(call.TargetMethod) && EfTrackerOp(call) is string unread)
            {
                throw new NotTranslated(unread);
            }
            // (an EF query operator's ...Async form, not awaited where it's called (a method that returns its task): the
            // query read here, as the tracker's operations are, and its task; what the task gives is its awaiter's)
            if (_failed != null && !_awaiting && EfAsyncTwin(call.TargetMethod) is string twin && call.Type is INamedTypeSymbol { Arity: 1 } queryTask &&
                DatabaseRoot(call, out _) != null)
            {
                _tableReads = null;
                Linq(call, twin, queryTask.TypeArguments[0]);
                return FreshRef(call.Type);
            }
            // (a lock wrapper's [Releases]: its gate given back, its invariants proved; [Acquires], not awaited: taken)
            var releasedGate = WrapperGate(call, acquiring: false);
            if (releasedGate != null)
            {
                Give(releasedGate, call.Syntax);
            }
            // (a library's lock wrapper, of a stub: taking or giving back its lock is all it does that the kernel knows of)
            if (call.TargetMethod.DeclaringSyntaxReferences.Length == 0 && (releasedGate != null || KernelTypes.Locks?.Acquires(call.TargetMethod) == true))
            {
                LockReceiver(call.Instance);
                if (!_awaiting && WrapperGate(call, acquiring: true) is IFieldSymbol libTaken)
                {
                    Take(libTaken, call.Syntax);
                }
                return null;
            }
            BeforeACallThatMaySave(call.TargetMethod, call.Syntax);
            var entities = EntitiesBeforeACall(call.TargetMethod, call.Syntax);
            var value = CallCore(call);
            EntitiesAfterACall(entities, call.TargetMethod, call.Syntax);
            if (!_awaiting && WrapperGate(call, acquiring: true) is IFieldSymbol taken)
            {
                Take(taken, call.Syntax);
            }
            // (a method that takes queries, not async: what is inferred of its result, Lowering.HelperFacts)
            if (!_awaiting && !call.TargetMethod.IsAsync)
            {
                HelperFacts(call, value);
            }
            // (a call of the program's: what it may have done to a context, in this method's record)
            if (call.TargetMethod.DeclaringSyntaxReferences.Length > 0)
            {
                TrackerCallEffects(call.TargetMethod, call.Syntax);
            }
            return value;
        }

        /// <summary>
        /// The element type of a collection the code here knows the elements of (an array's, a List's, a collection
        /// interface's, a sequence's); null of anything else, and of a type parameter's.
        /// </summary>
        private static ITypeSymbol KnownElement(ITypeSymbol t) =>
            (t is IArrayTypeSymbol { IsSZArray: true } a && IsArray(t) ? a.ElementType
             : t is INamedTypeSymbol { TypeArguments: [var of] } n && (CollectionKind(n) == "List" && IsCollection(n) || IsCollectionInterface(n) || IsSequence(n)) ? of : null)
            is ITypeSymbol e && !(e is ITypeParameterSymbol) ? e : null;

        /// <summary>Is a collection whose element type the code here knows taken, by the code called, through a type parameter?</summary>
        private static bool ThroughTypeParameter(ITypeSymbol taken, ITypeSymbol given) => HandedOver(taken) && KnownElement(given) != null;

        /// <summary>
        /// One collection, two views of its elements: the code that knows their type reads them by its kind's maps
        /// (an array's cells, a list's items, by what the object is behind an interface), generic code by the boxes'.
        /// Where a collection crosses from one to the other (Call), the view it crosses to is the other's: boxed on the
        /// way in; unboxed on the way back, where the generic code may have written it, and for one that code returns.
        /// Its length is one, for both.
        /// </summary>
        private void ItemsAs(KExpr list, ITypeSymbol known, ITypeSymbol generic, bool boxes, SyntaxNode at, bool returned = false)
        {
            if (known is IArrayTypeSymbol || CollectionKind(known) == "List")
            {
                ItemsViewed(list, known, generic, boxes, at, returned);
                return;
            }
            // (behind an interface, what the kernel has no model of answers by the state ($ocount, $oitem), and a view
            // handed over writes the boxes' map, a part of it. That is no change of the program's: each collection's
            // count and items are what they were. Not that the two states are one: a state gives its maps back, so that
            // would say the map wasn't written)
            _p.UsesState = true;
            var was = new KVar(LinqMap("St"));
            Emit(KAssume.Of(Eq(was, new KOp("$state")), Why.Unchanged));
            ItemsViewed(list, known, generic, boxes, at, returned);
            var (o, i) = (new KVar("o$r"), new KVar("i$r"));
            KExpr Count(KExpr state) => new KOp("$ocount", o, state);
            void Say(KExpr fact) => Emit(KSpecStmt.AssumedFree(fact, at, argumentAt: at));
            Say(KQuant.Over(true, "o$r", "Ref", null, Eq(Count(new KOp("$state")), Count(was)), new[] { Count(new KOp("$state")) }));
            var kind = Kind(KnownElement(known));
            foreach (var k in _m.Parameters.Select(p => p.Type).OfType<INamedTypeSymbol>().Where(IsCollectionInterface).Select(t => Kind(t.TypeArguments[0])).Append(kind).Append(BoxKindName).Distinct())
            {
                KExpr Item(KExpr state) => new KOp("$oitem." + k, o, i, state);
                var inner = KQuant.Over(true, "i$r", "int", null, Eq(Item(new KOp("$state")), Item(was)), new[] { Item(new KOp("$state")) });
                var each = KQuant.Over(true, "o$r", "Ref", null, inner);
                each.Block = true;
                Say(each);
            }
            Say(ItemsWithin(new KOp("$oitem." + kind, list, i, new KOp("$state")), KnownElement(known)));
            // (and its items are one, as generic code reads them and as the code here does)
            var parameter = ((INamedTypeSymbol)generic).TypeArguments[0];
            var (box, own) = (new KOp("$oitem." + BoxKindName, list, i, new KOp("$state")), new KOp("$oitem." + kind, list, i, new KOp("$state")));
            Say(KQuant.Over(true, "i$r", "int", null, Eq(box, Box(own, parameter, KnownElement(known))), new KExpr[] { box, own }));
        }

        /// <summary>A collection's item at any index (i$r) is a value of its element type: a decimal's or a DateTime's within its range, so its box is one of the type's.</summary>
        private static KExpr ItemsWithin(KExpr item, ITypeSymbol element) => KQuant.Over(true, "i$r", "int", null,
            RangeWithin(element) != null && MathTypes.OfType(MathTerms.Math(item), element) is MExpr within ? KernelTerms.Of(within) : KLit.True, new[] { item });

        private void ItemsViewed(KExpr list, ITypeSymbol known, ITypeSymbol generic, bool boxes, SyntaxNode at, bool returned)
        {
            var element = KnownElement(known);
            var parameter = generic is IArrayTypeSymbol ga ? ga.ElementType : ((INamedTypeSymbol)generic).TypeArguments[0];
            // (of a shared kind: one storage for both, nothing to hand over. What the code that knows the type says of
            // it on the way in: each of its elements is a box of the type's value, as a collection of them holds)
            if (BoxStored(element))
            {
                if (boxes)
                {
                    _p.Models[BoxItems] = MapOf(BoxItems);
                    var each = new KVar("i$r");
                    Emit(KSpecStmt.AssumedFree(KQuant.ForAll("i$r", Eq(Sel(BoxItems, list, each), ToItem(FromItem(Sel(BoxItems, list, each), element), element))), at, argumentAt: at));
                }
                return;
            }
            var listOf = (INamedTypeSymbol)KernelTypes.Compilation.GetTypeByMetadataName("System.Collections.Generic.List`1").Construct(element);
            // (the maps the object's elements may be in: an array's, a list's; behind an interface, either)
            bool array = known is IArrayTypeSymbol, list0 = !array && CollectionKind(known) == "List";
            string cells = IsOpaqueKind(Kind(element)) || list0 ? null : Elements(array ? known : KernelTypes.Compilation.CreateArrayTypeSymbol(element));
            string items = array ? null : ModelOf("Items", listOf).Name;
            if (items != null)
            {
                foreach (var m in ModelsOf(listOf))
                {
                    _p.Models[m.Name] = m;
                }
            }
            var j = new KVar("i$r");
            if (boxes)
            {
                var read = array ? Sel(cells, list, j) : list0 ? Sel(items, list, j) : IfcRead(list, j, element);
                Emit(KSpecStmt.AssumedFree(ItemsWithin(read, element), at, argumentAt: at));
                var row = new KVar(LinqMap("[int]Box"));
                Emit(KSpecStmt.AssumedFree(KQuant.ForAll("i$r", Eq(Sel(row, j), Box(read, parameter, element))), at, argumentAt: at));
                Emit(KRow.Of(BoxItems, list, row));
                return;
            }
            // (back: of what generic code can write through, an array, a List, an IList or an ICollection; of what it returns)
            if (!returned && generic is INamedTypeSymbol { Name: "IReadOnlyList" or "IReadOnlyCollection" or "IEnumerable" })
            {
                return;
            }
            var unboxed = Unbox(Sel(BoxItems, list, j), parameter, element);
            foreach (var (map, type, mine) in new[] { (cells, cells == null ? null : "[int]" + ElementValue(cells), (KExpr)new KOp("$arr", list)), (items, "[int]" + BoogieOf(Kind(element)), new KOp("$seq", list)) })
            {
                if (map == null)
                {
                    continue;
                }
                var row = new KVar(LinqMap(type));
                // (behind an interface: the map the object's elements are in; the other's row is as it was)
                var value = array || list0 ? unboxed : Ite(mine, unboxed, Sel(map, list, j));
                Emit(KSpecStmt.AssumedFree(KQuant.ForAll("i$r", Eq(Sel(row, j), value)), at, argumentAt: at));
                Emit(KRow.Of(map, list, row));
            }
        }

        private KExpr CallCore(IInvocationOperation call)
        {
            // (EF's compiled query of a value: its query)
            if (CompiledQueryCall(call) is KExpr compiled)
            {
                return compiled;
            }
            // (a [Pure] member of a library object or interface, by its stub: a function of the state)
            if (call.Instance != null && IsStateFunction(call.TargetMethod))
            {
                Assumed(call.TargetMethod.OriginalDefinition);
                return StateFunctionCall(call.TargetMethod, call.Instance, call.Arguments.OrderBy(a => a.Parameter.Ordinal).Select(a => a.Value), call.Syntax, LowerMode.Code);
            }
            // (a collection's member through IList or ICollection that changes it: by what the object is)
            if (IfcCall(call) is var (ifcHandled, ifcValue) && ifcHandled)
            {
                return ifcValue;
            }
            if (MemCall(call, out var memValue))
            {
                return memValue;
            }
            if (SealedCall(call, out var sealedValue))
            {
                return sealedValue;
            }
            // (a member defined as a comprehension, the program's own or a library's by its definition: read as LINQ is)
            if (!IsEnumerableCall(call.TargetMethod) && !IsQueryableMethod(call.TargetMethod) && DefinitionOf(call.TargetMethod) is IMethodSymbol definition)
            {
                var read = definition.ReturnType is INamedTypeSymbol { Name: "IEnumerable" or "IOrderedEnumerable" }
                    ? QueryAsValue(call, call.Type)
                    : ReadByDefinition(call, sequence: false) is KExpr defined ? DefinedValue(defined, call.Type, call.Syntax) : null;
                if (read != null)
                {
                    return read;
                }
                // (the program's own has no other reading; a library's is read as it was before definitions were)
                if (IsComprehension((call.TargetMethod.ReducedFrom ?? call.TargetMethod).OriginalDefinition))
                {
                    throw new NotTranslated(NotRead(call));
                }
            }
            // (LINQ to Objects, read here: Lowering.Linq)
            if (IsEnumerableCall(call.TargetMethod) || IsQueryableMethod(call.TargetMethod) && call.Type is ITypeSymbol qt && !IsQueryHandle(qt))
            {
                _tableReads = null;
                // (one that gives no sequence, of a lambda that runs code not read: a library call, of a delegate)
                if (RunsUnreadLambda(call) && LibraryCall(call) is (true, var some))
                {
                    return some;
                }
                return Linq(call);
            }
            // (a list's predicate methods, of a pure lambda: as LINQ's)
            if (call.Instance != null && IsList(call.Instance.Type) && call.Arguments.Length == 1 && call.TargetMethod.Name is "Find" or "FindIndex" or "Exists" or "TrueForAll" &&
                PureLambda(call.Arguments[0].Value) != null)
            {
                return ListPredicate(call);
            }
            // (an enumerator's MoveNext: the collection mustn't have changed since (its version), CSV1001; whether there's another, not known)
            if (call.TargetMethod.Name == "MoveNext" && call.Arguments.Length == 0 && call.Instance is ILocalReferenceOperation { Local: var el } && _enumerators.TryGetValue(el, out var ev))
            {
                var what = CollectionKind(ev.Type) switch { "Dictionary" => "dictionary", "HashSet" => "set", "Stack" => "stack", "Queue" => "queue", _ => "list" };
                Emit(KCheck.Of(
                    Eq(Sel(VersionMap, new KVar(ev.Of)), new KVar(ev.Version)),
                    "CSV1001",
                    call.Syntax,
                    $"the {what} may have changed while it is enumerated: MoveNext would throw InvalidOperationException (collection was modified)"));
                var more = Declare("t$" + _temps++, _model.Compilation.GetSpecialType(SpecialType.System_Boolean));
                Emit(KHavoc.Of(more));
                return new KVar(more);
            }
            // (waiting for a task started here: blocking, but not known to have finished it)
            if (call.TargetMethod.Name == "Wait" && call.Arguments.Length == 0 && call.Instance is ILocalReferenceOperation { Local: var wl } && _tasks.ContainsKey(wl))
            {
                return null;
            }
            // (waiting for a task one is given: a library call that changes nothing here)
            if (call.TargetMethod.Name == "Wait" && call.Arguments.Length == 0 && call.Instance != null && IsGivenTask(call.Instance.Type))
            {
                Evaluate(call.Instance);
                return null;
            }
            // (a delegate type's contract: its Invoke is a procedure of it alone, as an interface member is)
            if (call.TargetMethod.MethodKind == MethodKind.DelegateInvoke && Contracted(call.TargetMethod.ContainingType))
            {
                return Invoke(call.TargetMethod, call.Instance, call.Arguments, call.Syntax, null);
            }
            if (call.TargetMethod.MethodKind == MethodKind.DelegateInvoke)
            {
                return DelegateCall(call);
            }
            if (ElementwiseKind(call) != null)
            {
                return Elementwise(call);
            }
            // (a lock statement's Monitor.Enter and Monitor.Exit)
            if (call.TargetMethod.ContainingType?.ToDisplayString() == "System.Threading.Monitor" && call.TargetMethod.Name is "Enter" or "Exit")
            {
                Monitor(call);
                return null;
            }
            // (Monitor.Wait gives the lock back and takes it again: its invariants hold for the others, what it guards may
            // have changed meanwhile, and its invariants hold again; Pulse changes nothing here. Whether the lock is held,
            // and nothing else is, is StaticChecks', CSV1023 and CSV1025)
            if (call.TargetMethod.ContainingType?.ToDisplayString() == "System.Threading.Monitor" && call.TargetMethod.Name is "Wait" or "Pulse" or "PulseAll" && call.Arguments.Length > 0)
            {
                var ordered = call.Arguments.OrderBy(a => a.Parameter.Ordinal).ToList();
                foreach (var a in ordered.Skip(1))
                {
                    if (InSubset(a.Value.Type))
                    {
                        Evaluate(a.Value);
                    }
                }
                if (call.TargetMethod.Name != "Wait")
                {
                    return null;
                }
                Waited(call);
                if (ordered.Count == 1)
                {
                    return KLit.True;
                }
                var pulsed = Declare("t$" + _temps++, call.TargetMethod.ReturnType);
                Emit(KHavoc.Of(pulsed));
                return new KVar(pulsed);
            }
            // (a try-lock's flag: taken by Interlocked where the if says it was free, given back in the finally)
            if (call.TargetMethod.ContainingType?.ToDisplayString() is "System.Threading.Interlocked" or "System.Threading.Volatile" && call.Arguments.Length > 0 &&
                FlagOf(call) is IFieldSymbol flag)
            {
                return FlagCall(call, flag);
            }
            // (Interlocked and Volatile of an atomic field: one step each)
            if (call.TargetMethod.ContainingType?.ToDisplayString() is "System.Threading.Interlocked" or "System.Threading.Volatile" && call.Arguments.Length > 0 &&
                call.Arguments.OrderBy(a => a.Parameter.Ordinal).First().Parameter.RefKind != RefKind.None)
            {
                return AtomicCall(call);
            }
            // (a lock primitive of this object's or a static one's: taking it forgets what it guards and gives its invariants;
            // giving it back proves them; its order is the static checks')
            if (Unconverted(call.Instance) is IFieldReferenceOperation { Field: IFieldSymbol pl } plr && IsLockPrimitive(pl.Type) && IsLockObject(pl) &&
                (pl.IsStatic || plr.Instance is IInstanceReferenceOperation))
            {
                foreach (var a in call.Arguments)
                {
                    if (InSubset(a.Value.Type) && a.Parameter.RefKind == RefKind.None)
                    {
                        Evaluate(a.Value);
                    }
                }
                var name = call.TargetMethod.Name;
                bool takes = name is "EnterReadLock" or "EnterWriteLock" or "EnterUpgradeableReadLock" or "WaitOne" or "Enter";
                bool gives = name is "ExitReadLock" or "ExitWriteLock" or "ExitUpgradeableReadLock" or "ReleaseMutex" or "Exit";
                if (!takes && !gives)
                {
                    throw new NotTranslated(name + " of a lock");
                }
                if (call.Arguments.Any(a => a.Parameter.RefKind != RefKind.None))
                {
                    throw new NotTranslated(name + " of a lock, with a variable it sets");
                }
                if (takes)
                {
                    Take(pl, call.Syntax);
                }
                else
                {
                    Give(pl, call.Syntax);
                }
                if (call.Type == null || call.Type.SpecialType == SpecialType.System_Void)
                {
                    return null;
                }
                var pr = Declare("t$" + _temps++, call.Type);
                Emit(KHavoc.Of(pr));
                return new KVar(pr);
            }
            // (in a lock wrapper itself, its semaphore is its callers' to hold)
            if (InWrapper && IsSemaphore(call.TargetMethod.ContainingType) && call.TargetMethod.Name is "Wait" or "Release" && call.Arguments.Length == 0)
            {
                if (call.Instance != null)
                {
                    Evaluate(Unconverted(call.Instance));
                }
                return null;
            }
            // (a lock wrapper's using ends: its gate is given back, its invariants proved)
            if (call.TargetMethod.ContainingType.ToDisplayString() == "System.IDisposable" && call.TargetMethod.Name == "Dispose" && KernelTypes.Locks != null &&
                UsingGate(call.Syntax) is IFieldSymbol usedGate)
            {
                Give(usedGate, call.Syntax);
                return null;
            }
            // (a gate: taken by Wait, given back by Release)
            if (IsSemaphore(call.TargetMethod.ContainingType) && call.TargetMethod.Name == "Wait" && call.Arguments.Length == 0)
            {
                if (GateOf(call) is IFieldSymbol wg)
                {
                    Take(wg, call.Syntax, _gateOwner);
                }
                return null;
            }
            if (IsSemaphore(call.TargetMethod.ContainingType) && call.TargetMethod.Name == "Release" && call.Arguments.Length == 0 &&
                Unconverted(call.Instance) is IFieldReferenceOperation { Field: IFieldSymbol plain } && GuardsNothing(plain))
            {
                return null;
            }
            if (IsSemaphore(call.TargetMethod.ContainingType) && call.TargetMethod.Name == "Release" && call.Arguments.Length == 0)
            {
                if (!(Unconverted(call.Instance) is IFieldReferenceOperation { Field: IFieldSymbol released } rf))
                {
                    throw new NotTranslated("a semaphore other than a gate");
                }
                KExpr relOwner = null;
                if (!released.IsStatic && !(rf.Instance is IInstanceReferenceOperation))
                {
                    if (!Fixed(rf.Instance))
                    {
                        throw new NotTranslated("a gate of an object that may change");
                    }
                    relOwner = Expr(rf.Instance);
                }
                Give(released, call.Syntax, of: relOwner);
                return null;
            }
            // (an async method's task is awaited at once, or it runs alongside: not yet)
            // (Task.Run(...) returned, or given on: it runs on, alongside the rest of this method, kept by whoever has it)
            if (!_awaiting && IsTaskRun(call, out var keptRun, out var keptLambda))
            {
                Detach(keptRun, keptLambda, kept: true);
                var kt = Declare("t$" + _temps++, call.Type);
                Emit(KHavoc.Of(kt));
                Emit(KAssume.Of(NotNull(new KVar(kt)), Why.Library));
                return new KVar(kt);
            }
            // (a task returned as it is made, return F(...) or a lambda's () => F(...): whoever has it awaits it)
            if (IsTaskMethod(call.TargetMethod) && !_awaiting &&
                (call.Syntax.Parent is ReturnStatementSyntax or ArrowExpressionClauseSyntax || call.Syntax.Parent is AnonymousFunctionExpressionSyntax af && af.ExpressionBody == call.Syntax))
            {
                return StartedTaskCall(call);
            }
            if (IsTaskMethod(call.TargetMethod) && !_awaiting)
            {
                throw new NotTranslated("a task that isn't awaited at once: " + call.TargetMethod.Name);
            }
            if (IsCollection(call.TargetMethod.ContainingType))
            {
                // (a builder's AppendFormat: its format checked, CSV1001)
                if (!_p.Ghost && !_contract.IsPure && !_contract.IsLemma && StaticChecks.FormatProblem(call) is var (cfat, cfmessage))
                {
                    Emit(KCheck.Of(KLit.False, "CSV1001", cfat, cfmessage));
                }
                return Invoke(call.TargetMethod, call.Instance, call.Arguments, call.Syntax, null);
            }
            // (IDisposable.Dispose of a class's object, as using calls it: that class's Dispose runs, its contract a
            // library interface's, so what it does isn't known: anything, as for a delegate)
            // (a library object's Dispose, as using calls it: the library's, which writes nothing of the program's, nor of
            // the library's where its spec assembly doesn't say so)
            if (call.TargetMethod.ContainingType.ToDisplayString() == "System.IDisposable" && call.TargetMethod.Name == "Dispose" && call.Instance != null &&
                IsLibraryObject(Unconverted(call.Instance).Type) && !IsSemaphore(Unconverted(call.Instance).Type) && InSubset(Unconverted(call.Instance).Type) &&
                KernelTypes.LibraryRuns?.Invoke(Unconverted(call.Instance).Type) != true)
            {
                Evaluate(Unconverted(call.Instance));
                return null;
            }
            if (call.TargetMethod.ContainingType.ToDisplayString() == "System.IDisposable" && call.TargetMethod.Name == "Dispose" && call.Instance != null &&
                (IsClass(Unconverted(call.Instance).Type) || KernelTypes.LibraryRuns?.Invoke(Unconverted(call.Instance).Type) == true))
            {
                DelegatesHere("a call of Dispose");
                Evaluate(Unconverted(call.Instance));
                _p.HavocsAll = true;
                _p.CallsDelegates = true;
                Emit(new KHavocAll { At = call.Syntax });
                return null;
            }
            var callee = call.TargetMethod.OriginalDefinition;
            if (StringEquals(call) is (IOperation ea, IOperation eb))
            {
                var v = Operands(ea, eb);
                if (call.Instance == null)
                {
                    return new KOp("streq", v[0], v[1]);
                }
                // (a.Equals(b) dereferences a: its length, read, is checked not null, and is never negative)
                var deref = new KLen
                {
                    String = true,
                    Array = v[0],
                    At = call.Syntax,
                    ArrayAt = call.Instance.Syntax,
                };
                return AndAlso(Ge(deref, KLit.Zero), new KOp("streq", v[0], v[1]));
            }
            // (a constant format string that would throw: CSV1001)
            if (!_p.Ghost && !_contract.IsPure && !_contract.IsLemma && StaticChecks.FormatProblem(call) is var (fat, fmessage))
            {
                Emit(KCheck.Of(KLit.False, "CSV1001", fat, fmessage));
            }
            // (Debug.Assert(c), Trace.Assert(c): c proved here, CSV1004, and known after; the message evaluated, not used)
            if (call.TargetMethod.Name == "Assert" && call.TargetMethod.IsStatic && call.TargetMethod.Parameters.Length >= 1 &&
                call.TargetMethod.Parameters[0].Type.SpecialType == SpecialType.System_Boolean &&
                call.TargetMethod.ContainingType?.ToDisplayString() is "System.Diagnostics.Debug" or "System.Diagnostics.Trace" && !_p.Ghost && !_contract.IsPure && !_contract.IsLemma)
            {
                var cond = call.Arguments.First(a => a.Parameter.Ordinal == 0).Value;
                var c = Expr(cond);
                foreach (var a in call.Arguments.Where(a => a.Parameter.Ordinal > 0 && a.ArgumentKind == ArgumentKind.Explicit).OrderBy(a => a.Parameter.Ordinal))
                {
                    if (InSubset(a.Value.Type))
                    {
                        Evaluate(a.Value);
                    }
                }
                Emit(KCheck.Of(c, "CSV1004", call.Syntax, $"'{call.TargetMethod.ContainingType.Name}.Assert({cond.Syntax})' might not hold"));
                return null;
            }
            if (LibraryGuard(call))
            {
                return null;
            }
            if (!_isProcedure(callee) && IsStub(callee))
            {
                Assumed(callee);
                return StubCall(call, LowerMode.Code);
            }
            // (a collection interface's Contains and IndexOf: of its elements, as the sequence they are)
            if (call.Instance != null && IsCollectionInterface(call.TargetMethod.ContainingType) && call.TargetMethod.Name is "Contains" or "IndexOf" && call.Arguments.Length == 1)
            {
                var src = Sequence(call.Instance);
                var x = Declare("t$" + _temps++, call.Arguments[0].Value.Type);
                Emit(KAssign.Of(x, Expr(call.Arguments[0].Value)));
                var k = Atom();
                var has = Over(KLit.Zero, src.Length, k, SameValue(src.Elem.At(k), new KVar(x), src.Type), forall: false);
                var r = Declare("t$" + _temps++, call.Type);
                Emit(KHavoc.Of(r));
                KExpr fact;
                if (call.TargetMethod.Name == "Contains")
                {
                    fact = Eq(new KVar(r), has);
                }
                else
                {
                    var rv = new KVar(r);
                    var at = AndAlso(AndAlso(Le(KLit.Zero, rv), Lt(rv, src.Length)), SameValue(src.Elem.At(rv), new KVar(x), src.Type));
                    var j = Atom();
                    var first = Over(KLit.Zero, rv, j, Not(SameValue(src.Elem.At(j), new KVar(x), src.Type)), forall: true);
                    fact = OrElse(AndAlso(Eq(rv, KLit.MinusOne), Not(has)), AndAlso(at, first));
                }
                ShapeFact(fact, call.Syntax);
                return new KVar(r);
            }
            // (a.GetLength(d) of a one-dimensional array: its length, d being 0, CSV1003)
            if (call.TargetMethod.Name == "GetLength" && call.TargetMethod.ContainingType?.SpecialType == SpecialType.System_Array && call.Instance != null &&
                Unconverted(call.Instance) is var gi && IsArray(gi.Type) && call.Arguments.Length == 1)
            {
                var v = Operands(gi, call.Arguments[0].Value);
                Emit(KCheck.Of(Eq(v[1], KLit.Zero), "CSV1003", call.Syntax, $"dimension in '{call.Syntax}' might be out of range"));
                return new KLen
                {
                    Array = v[0],
                    At = call.Syntax,
                    ArrayAt = gi.Syntax,
                };
            }
            // (Array.Fill(a, v), as its stub has it: a's elements all v, and nothing else changed)
            if (callee.ContainingType?.ToDisplayString() == "System.Array" && callee.Name == "Fill" && call.Arguments.Length == 2 &&
                call.Arguments.OrderBy(a => a.Parameter.Ordinal).First().Value is var fa && IsArray(fa.Type) && !_p.MemViews)
            {
                var ordered = call.Arguments.OrderBy(a => a.Parameter.Ordinal).ToList();
                var v = Operands(ordered[0].Value, ordered[1].Value);
                if (NotNullable(ordered[0].Parameter.OriginalDefinition.Type))
                {
                    Emit(KCheck.Of(
                        NotNull(v[0]),
                        "CSV1014",
                        ordered[0].Syntax,
                        (ordered[0].Value.ConstantValue is { HasValue: true, Value: null } ? "null is passed" : $"'{ordered[0].Value.Syntax}' might be null,") +
                                      $" but parameter '{ordered[0].Parameter.Name}' of 'Fill' is not nullable"));
                }
                var map = Elements(fa.Type);
                var elem = ((IArrayTypeSymbol)fa.Type).ElementType;
                if (MathTypes.SaysHeld(elem))
                {
                    Emit(KCheck.Of(Held(v[1], elem), "CSV1014", call.Syntax, $"'{call.Syntax}' might store null in an array of {elem.ToDisplayString(SymbolDisplayFormat.MinimallyQualifiedFormat)}, which is not nullable"));
                }
                var row = LinqMap("[int]" + ElementValue(map));
                Emit(KRow.Of(map, v[0], new KVar(row), at: call.Syntax));
                Emit(KSpecStmt.AssumedFree(KQuant.ForAll("i$f", Eq(Sel(row, new KVar("i$f")), ToItem(v[1], elem))), call.Syntax, argumentAt: call.Syntax));
                return null;
            }
            if (callee.ContainingType?.ToDisplayString() == "System.Array" && !_p.MemViews && ArrayHelper(call) is var (helped, hv) && helped)
            {
                return hv;
            }
            if (!_isProcedure(callee) && LibraryCall(call) is var (handled, lib) && handled)
            {
                return lib;
            }
            // (as called: a generic one's instantiation boxes its arguments and unboxes its result)
            return Invoke(call.TargetMethod, call.Instance, call.Arguments, call.Syntax, null);
        }

        private KExpr Invoke(IMethodSymbol callee, IOperation instance, IReadOnlyList<IArgumentOperation> arguments, SyntaxNode at, KExpr value)
        {
            var outer = _cause;
            _cause = CallCause(callee) ?? outer;
            // (this, which the flow graph captured before an argument that branches, M(a ?? b): this)
            instance = CapturedThis(instance) ?? instance;
            try
            {
                return InvokeCore(callee, instance, arguments, at, value);
            }
            finally
            {
                _cause = outer;
            }
        }

        private KExpr InvokeCore(IMethodSymbol callee, IOperation instance, IReadOnlyList<IArgumentOperation> arguments, SyntaxNode at, KExpr value)
        {
            // (a generic method's type arguments: references where its parameters are constrained to them)
            // (or a value the kernel compares by its contents, a string, a data value: handed over as an object that holds it)
            if (callee.IsGenericMethod && !callee.OriginalDefinition.TypeParameters.Zip(callee.TypeArguments).All(x => Instantiates(x.First, x.Second) || HandedAsObject(callee.OriginalDefinition, x.First, x.Second)))
            {
                throw new NotTranslated("a call of " + callee.Name + " with its type arguments");
            }
            // (a virtual [Pure] function called on an object made here: its class is known,
            // and that class's body answers: every write of the local an object of that class. A procedure is called
            // by the contract of the member as bound.)
            if ((callee.IsVirtual || callee.IsAbstract || callee.IsOverride) && !callee.ContainingType.IsSealed && _isFunction(callee.OriginalDefinition) &&
                Unconverted(instance) is ILocalReferenceOperation { Local: var recv } && MadeHere(recv) is var made && made.Count > 0)
            {
                var classes = made.Distinct<ITypeSymbol>(SymbolEqualityComparer.Default).ToList();
                if (classes.Count != 1 || classes[0] == null || !(Implementation(callee, (INamedTypeSymbol)classes[0]) is IMethodSymbol impl))
                {
                    throw new NotTranslated("a virtual call on an object made here");
                }
                callee = impl;
            }
            var constructed = callee;
            // (a list's member: the procedure of its stub, as it is for this list's kind)
            bool list = IsCollection(callee.ContainingType);
            // (so is a stub of a member of an object the kernel has no model of: its contract may name that type's state
            // functions, which are of the type's arguments too)
            bool typed = !list && ReadsState(callee);
            // (a collection of a type parameter's values: one stub for them all, of boxes where the collection's own
            // type parameter stands for it)
            if ((list || typed) && callee.ContainingType is INamedTypeSymbol { TypeArguments: var typeArguments } of && typeArguments.Any(IsBoxElement))
            {
                var own = of.OriginalDefinition.Construct(typeArguments.Select((a, k) => IsBoxElement(a) ? of.OriginalDefinition.TypeParameters[k] : a).ToArray());
                callee = own.GetMembers(callee.Name).OfType<IMethodSymbol>().First(m => SymbolEqualityComparer.Default.Equals(m.OriginalDefinition, callee.OriginalDefinition));
            }
            bool listCtor = list && callee.MethodKind == MethodKind.Constructor || callee.MethodKind == MethodKind.Constructor && IsStruct(callee.ContainingType) ||
                           instance == null && MakesLibraryObject(callee);
            if (list)
            {
                if (!(_contractOf?.Invoke(callee) is Contract lc && lc.IsStub))
                {
                    if (instance != null && !listCtor && callee.Parameters.All(p => p.RefKind == RefKind.None && InSubset(p.Type) && !IsDelegate(p.Type)) && (callee.ReturnsVoid || InSubset(callee.ReturnType)))
                    {
                        return CollectionUnstubbed(callee, instance, arguments, at);
                    }
                    throw new NotTranslated("a call of List's " + callee.Name + ", which has no stub contract");
                }
                if (_p.UsesPerm)
                {
                    throw new NotTranslated("a list with permissions");
                }
                _p.AddLibCall(callee);
                foreach (var model in ModelsOf((INamedTypeSymbol)callee.ContainingType))
                {
                    _p.Models[model.Name] = model;
                }
            }
            else if (IsGenericLibraryMember(callee))
            {
                // (a generic library class's, or a generic one: one procedure for all type arguments whose values box)
                if (!callee.OriginalDefinition.ContainingType.TypeParameters.Zip(constructed.ContainingType.TypeArguments).All(x => Instantiates(x.First, x.Second)))
                {
                    throw new NotTranslated($"a call of {callee.Name} of {constructed.ContainingType.ToDisplayString()}, whose type arguments' values the kernel doesn't box");
                }
                callee = Quiet(constructed) ?? callee.OriginalDefinition;
            }
            else if (!typed)
            {
                callee = callee.OriginalDefinition;
            }
            // (a library struct's: what changes the struct says so, its stub taking @this by ref)
            if (instance != null && IsLibraryStruct(callee.ContainingType) && !callee.IsReadOnly && !WritesStructThis(callee) && _contractOf?.Invoke(callee) is Contract { IsStub: true, IsPure: false })
            {
                throw new NotTranslated($"a call of {callee.Name}, which may change the {callee.ContainingType.Name} it is called on: its stub takes @this by value (ref @this, where it does; [Pure], where it changes nothing)");
            }
            // (a library member with a stub contract: a procedure of it. Not a base's constructor, run on this)
            bool lib = !list && LibraryStub(callee) && !(instance != null && MakesLibraryObject(callee));
            if (lib)
            {
                _p.AddLibCall(callee);
            }
            if (list || lib)
            {
                Assumed(callee);
            }
            if (!list && !lib && !_isProcedure(callee))
            {
                throw new NotTranslated("a call of " + callee.Name);
            }
            UnderLock(callee, at, instance, arguments);
            ReentryUnderLock(callee, at);
            _p.AddCall(callee);
            var ordered = arguments.OrderBy(a => a.Parameter.Ordinal).ToList();
            // (a local function's: what it captures, passed after its arguments, as they are here; and this, where it has it)
            var localCaptures = callee.MethodKind == MethodKind.LocalFunction ? LocalFunctionCaptures(callee) : null;
            bool localThis = localCaptures != null && !StaticContext(callee);
            if (!callee.IsStatic && instance == null && !listCtor && localCaptures == null)
            {
                throw new NotTranslated("a call of " + callee.Name + " without its receiver");
            }
            var call = (Instance: instance, Syntax: at);
            bool onThis = call.Instance is IInstanceReferenceOperation { ReferenceKind: not InstanceReferenceKind.PatternInput } || localThis;
            // (what it has by reference: places, lent to it; the rest of a ref or out argument, a discard, is a variable)
            var lent = new List<Lent>();
            Lent receives = null;
            bool writesThis = WritesStructThis(callee);
            if (call.Instance != null && !callee.IsStatic && callee.ContainingType.IsValueType && callee.MethodKind != MethodKind.Constructor && !Copied(call.Instance, callee) && LentOf(call.Instance, receiver: true) is Lent self)
            {
                lent.Add(receives = Lend(call.Instance, self, writesThis));
            }
            else if (writesThis && call.Instance is IPropertyReferenceOperation { Property.RefKind: RefKind.Ref } or IInvocationOperation { TargetMethod.RefKind: RefKind.Ref })
            {
                throw new NotTranslated($"a call of {callee.Name}, which writes this, on what a member gives by reference");
            }
            var lentArguments = new Dictionary<IArgumentOperation, Lent>();
            var refOuts = new List<(int Ordinal, string Item2)>();
            foreach (var a in ordered.Where(a => a.Parameter.RefKind is RefKind.Ref or RefKind.Out || a.Parameter.RefKind == RefKind.In && InValue(a.Parameter) && a.ArgumentKind == ArgumentKind.Explicit))
            {
                bool written = a.Parameter.RefKind != RefKind.In;
                if (LentOf(a.Value is IDeclarationExpressionOperation declared ? declared.Expression : a.Value, receiver: false) is Lent place)
                {
                    lent.Add(lentArguments[a] = Lend(a.Value, place, written));
                    _refVariables[a] = place.Given;
                }
                if (written)
                {
                    refOuts.Add((a.Parameter.Ordinal, lentArguments.TryGetValue(a, out var l) ? l.Given : RefVariable(a)));
                }
            }
            var ins = ordered.Where(a => a.Parameter.RefKind != RefKind.Out).ToList();
            // (by in, a value that is no place, a conversion's: the value; a field isn't supported, CSV1901)
            foreach (var ia in ins.Where(a => a.Parameter.RefKind == RefKind.In && InValue(a.Parameter) && a.ArgumentKind == ArgumentKind.Explicit && !lentArguments.ContainsKey(a)))
            {
                if (!(Unconverted(ia.Value) is ILocalReferenceOperation or IParameterReferenceOperation))
                {
                    Emit(KCheck.Of(
                        KLit.False,
                        "CSV1901",
                        ia.Syntax,
                        notAssumedAfter: true,
                        message: $"passing '{ia.Value.Syntax}' by in is not supported: only locals, parameters, array elements and their structs' members"));
                }
            }
            var operands = (call.Instance == null || onThis ? Enumerable.Empty<IOperation>() : new[] { call.Instance }).Concat(ins.Select(a => a.Value))
                .Concat(lentArguments.Keys.Where(a => a.Parameter.RefKind == RefKind.Out).Select(a => a.Value)).ToArray();
            // (a list handed to generic code: its boxes' view first, before the other arguments are made, where it is a
            // variable no argument writes, so that a lambda made for the call is made in the state the call is in)
            var viewed = new HashSet<int>();
            for (int k = 0; k < ins.Count && !list; k++)
            {
                var (taken, given) = (callee.Parameters[ins[k].Parameter.Ordinal].Type, ins[k].Parameter.Type);
                if (ThroughTypeParameter(taken, given) && Unconverted(ins[k].Value) is ILocalReferenceOperation or IParameterReferenceOperation &&
                    (Unconverted(ins[k].Value) is ILocalReferenceOperation l ? (ISymbol)l.Local : ((IParameterReferenceOperation)Unconverted(ins[k].Value)).Parameter) is ISymbol variable &&
                    NeverWrittenIn(call.Syntax, variable))
                {
                    ItemsAs(Expr(Unconverted(ins[k].Value)), given, taken, boxes: true, at);
                    viewed.Add(k);
                }
            }
            var values = Operands(operands);
            // (its arguments evaluated, the places lent are read, and are the call's until it returns)
            foreach (var l in _lending.Where(l => lent.Contains(l.Value)).Select(l => l.Key).ToList())
            {
                _lending.Remove(l);
            }
            LentApart(lent, callee, at);
            for (int k = 0; k < refOuts.Count; k++)
            {
                if (lentArguments.FirstOrDefault(l => l.Key.Parameter.Ordinal == refOuts[k].Ordinal) is { Key: { } a, Value: { } given })
                {
                    refOuts[k] = (refOuts[k].Ordinal, given.Given);
                    _refVariables[a] = given.Given;
                }
            }
            // (a variable given by reference to a parameter of a type parameter's: the callee has a box, the variable's
            // value boxed going in and what the callee left unboxed coming back)
            var boxed = new List<(string variable, string box, ITypeSymbol taken, ITypeSymbol given)>();
            for (int i = 0; i < refOuts.Count && !list; i++)
            {
                var (ordinal, variable) = refOuts[i];
                var (taken, given) = (callee.Parameters[ordinal].Type, constructed.Parameters[ordinal].Type);
                if (IsTypeParameter(taken) && !IsTypeParameter(given))
                {
                    var box = Declare("t$" + _temps++, taken);
                    boxed.Add((variable, box, taken, given));
                    refOuts[i] = (ordinal, box);
                }
            }
            CopyIn(lent);
            var receiver = localThis ? new KVar("this") : call.Instance == null ? null : onThis ? Expr(call.Instance) : values[0];
            var inValues = call.Instance == null || onThis ? values : values.Skip(1).ToArray();
            var args = new KExpr[ordered.Count + (value == null ? 0 : 1)];
            var raw = new Dictionary<int, KExpr>();
            for (int k = 0; k < ins.Count; k++)
            {
                var ordinal = ins[k].Parameter.Ordinal;
                raw[ordinal] = inValues[k];
                // (a dictionary has no null key, whatever its key's type says: its members throw)
                if (list && CollectionKind(callee.ContainingType) == "Dictionary" && callee.OriginalDefinition.Parameters[ordinal].Type is ITypeParameterSymbol { Ordinal: 0 } &&
                    !IsBoxElement(callee.Parameters[ordinal].Type) && IsNullable(callee.Parameters[ordinal].Type) && !NotNullParameter(callee.Parameters[ordinal]))
                {
                    Emit(KCheck.Of(NotNull(inValues[k]), "CSV1014", ins[k].Syntax, $"'{ins[k].Syntax}' might be null, which is no key of a dictionary"));
                }
                // (a collection's key, of a dictionary or a set: as it compares them; a list's elements are what they are)
                if (list && MathTypes.SaysNotNull(callee.Parameters[ordinal].Type) && callee.Parameters[ordinal].Type.IsValueType && Compared(inValues[k], callee.Parameters[ordinal]) is KOp key)
                {
                    // (as it is compared it holds null where it does: checked of the value itself)
                    var kt = callee.Parameters[ordinal].Type;
                    Emit(KCheck.Of(NoNulls(inValues[k], kt), "CSV1014", ins[k].Syntax, $"'{ins[k].Syntax}' might hold null, but its members of parameter '{callee.Parameters[ordinal].Name}' of '{callee.Name}' are not nullable"));
                    args[ordinal] = Hoisted(key, kt);
                    Emit(KAssume.Of(NoNulls(args[ordinal], kt), Why.Library));
                    continue;
                }
                args[ordinal] = list ? Compared(inValues[k], callee.Parameters[ordinal]) : AsObject(inValues[k], callee.Parameters[ordinal].Type, ins[k].Parameter.Type);
            }
            if (value != null)
            {
                args[ordered.Count] = list ? value : Box(value, callee.Parameters.Last().Type, constructed.Parameters.Last().Type);
            }
            foreach (var (ordinal, v) in refOuts)
            {
                args[ordinal] ??= new KVar(v);
            }
            // (a delegate handed to code that takes it through a type parameter: it is of the signature its type here says;
            // a list handed so: its items as that code reads them, boxes, are its items here, boxed)
            var handed = new List<(KExpr list, ITypeSymbol known, ITypeSymbol generic)>();
            for (int k = 0; k < ins.Count && !list; k++)
            {
                var (taken, given) = (callee.Parameters[ins[k].Parameter.Ordinal].Type, ins[k].Parameter.Type);
                if (IsFunc(taken) && IsFunc(given) && FuncKey(taken) != FuncKey(given))
                {
                    _p.AddDelegateKey(FuncKey(taken));
                    _p.AddDelegateKey(FuncKey(given));
                    Emit(KAssume.Of(OrElse(Eq(inValues[k], Null), new KOp(DelegateFunction(FunctionKind.DelegateHas, FuncKey(given)), inValues[k])), Why.Proved));
                }
                if (ThroughTypeParameter(taken, given))
                {
                    handed.Add((inValues[k], given, taken));
                    if (!viewed.Contains(k))
                    {
                        ItemsAs(inValues[k], given, taken, boxes: true, at);
                    }
                }
            }
            if (lib)
            {
                if (MakesLibraryObject(callee))
                {
                    foreach (var kept in ordered.Where(a => IsFunc(a.Parameter.Type)))
                    {
                        StoredInLibrary(callee, kept, args[kept.Parameter.Ordinal]);
                    }
                }
                else
                {
                    HandedToLibrary(callee, ordered, args.Select((x, k) => x == null || k >= callee.Parameters.Length ? x : Unbox(x, callee.Parameters[k].Type, constructed.Parameters[k].Type)).ToArray());
                }
            }
            var argsAt = ordered.Select(a => a.Value.Syntax).Concat(value == null ? new SyntaxNode[0] : new[] { at }).ToArray();
            if (localCaptures != null && localCaptures.Count > 0)
            {
                args = args.Concat(localCaptures).ToArray();
                argsAt = argsAt.Concat(localCaptures.Select(_ => at)).ToArray();
            }
            // (which types its contract speaks of every object of)
            var typeInputs = _contractOf?.Invoke(callee) is Contract its ? TypeInputs(callee, its).ToList() : new List<ITypeParameterSymbol>();
            if (typeInputs.Count > 0)
            {
                args = args.Concat(typeInputs.Select(t => TypeArgument(t, constructed.TypeArguments[t.Ordinal], _contractOf(callee)))).ToArray();
                argsAt = argsAt.Concat(typeInputs.Select(_ => at)).ToArray();
            }
            // (a T that the call's type arguments say is never null: its argument isn't, as what the member gives of T isn't)
            // (the callee's own types say the rest: Checks.Arguments)
            for (int k = 0; k < args.Length && k < callee.Parameters.Length && !_p.Ghost; k++)
            {
                if (callee.Parameters[k].RefKind != RefKind.Out && k < constructed.Parameters.Length && (callee.Parameters[k].Type is ITypeParameterSymbol || callee.Parameters[k].IsParams))
                {
                    NotNullTypeArgument(raw.TryGetValue(k, out var given) ? given : Unbox(args[k], callee.Parameters[k].Type, constructed.Parameters[k].Type), constructed.Parameters[k], argsAt[k]);
                }
            }
            var gives = Returns(constructed);
            var result = listCtor ? Declare("t$" + _temps++, callee.ContainingType) : gives == null ? null : Declare("t$" + _temps++, !list && Returns(callee) is ITypeParameterSymbol tp ? tp : gives);
            // (where exceptions are seen, a call of what may throw (not a proof) throws, or returns)
            // (a function that may throw does, outside its domain: a proof may not, unless it is such a function too)
            bool partial = Partial(callee);
            if (partial && (_p.Ghost || _contract.IsPure || _contract.IsLemma) && !(_p.Partial && !_p.Ghost))
            {
                throw new NotTranslated($"a read of '{callee.AssociatedSymbol?.Name ?? callee.Name}', which may throw, where nothing may (a lemma, ghost code, a [Pure] member that isn't its expression)");
            }
            var throwsTo = ThrownTo(callee);
            SteadyArguments(callee, args, call.Syntax);
            // (an async callee's awaits let other code run, which can't reach this method's confined objects)
            var keepers = IsTaskMethod(constructed) && !list ? Confined().Select(l => Declare(l, l.Type)).ToList() : new List<string>();
            int keepId = _keeps++;
            if (keepers.Count > 0)
            {
                Emit(new KKeep
                {
                    Id = keepId,
                    Keep = keepers,
                });
            }
            // (a struct's method that writes this: the receiver's new value, written back where it is; on this, this)
            string thisOut = null;
            if (writesThis)
            {
                if (_phase != 0)
                {
                    throw new NotTranslated("a struct's method that writes this, run alongside");
                }
                if (onThis && !_p.StructThis)
                {
                    throw new NotTranslated("a struct's method that writes this, called on this where this isn't written");
                }
                // (of a value that is no place, or that isn't writable here: on a copy of it, as C# calls it)
                thisOut = onThis ? "this" : receives?.Given ?? Declare("t$" + _temps++, call.Instance.Type);
            }
            foreach (var (variable, box, taken, given) in boxed.Where(b => refOuts.Any(r => r.Item2 == b.box && callee.Parameters[r.Ordinal].RefKind == RefKind.Ref)))
            {
                Emit(KAssign.Of(box, Box(new KVar(variable), taken, given)));
            }
            foreach (var l in lent)
            {
                OnlyLent(l, callee);
            }
            // (where it throws, what it has written by then of what it was given by reference is written all the same)
            void Back()
            {
                foreach (var (variable, box, taken, given) in boxed)
                {
                    Emit(KAssign.Of(variable, Unbox(new KVar(box), taken, given)));
                }
            }
            if (throwsTo != null && _phase != 1 && (boxed.Count > 0 || lent.Any(l => l.Written && l.Copied)))
            {
                var normal = _block;
                _block = new KBlock { Label = $"e${_edges++}", Ordinal = normal.Ordinal, Jump = new KGoto(throwsTo) };
                _p.AddBlock(_block);
                throwsTo = _block.Label;
                var places = _operandOf.ToList();
                Back();
                CopyBack(lent);
                _block = normal;
                foreach (var place in places)
                {
                    _operandOf[place.Key] = place.Value;
                }
            }
            var added = list && _phase == 0 && callee.Name == "AddRange" ? AddedRange(callee, receiver, args[0], ordered[0].Value) : null;
            Emit(new KCall
            {
                Callee = callee,
                Receiver = receiver,
                ReceiverIsThis = onThis,
                ReceiverAt = call.Instance?.Syntax,
                ThrowsTo = _phase == 1 ? null : throwsTo,
                Unguarded = ExpectsGuards(callee),
                Passes = OwnGuard(call.Syntax),
                Phase = _phase,
                Args = args,
                ArgsAt = argsAt,
                Result = result,
                ThisOut = thisOut,
                At = call.Syntax,
                RefOuts = refOuts,
            });
            Back();
            if (added != null)
            {
                Emit(KAssume.Of(added, Why.Library));
            }
            if (list)
            {
                KeysWritten(callee, receiver, args);
            }
            // (and back: the items of each list it was handed are here what that code left of them)
            foreach (var (given, known, generic) in handed)
            {
                ItemsAs(given, known, generic, boxes: false, at);
            }
            // (a collection that compares its elements with an Equals of the program's, or hashes them: that code runs, and
            // may change anything, unless the effects analysis finds it changes nothing)
            if (list && RunsEquals(callee))
            {
                if (KernelTypes.RunsUserCode?.Invoke(callee) != false)
                {
                    _p.HavocsAll = true;
                    _p.CallsDelegates = true;
                    Emit(new KHavocAll { At = call.Syntax, ProgramState = true });
                }
                else
                {
                    MayThrow();
                }
            }
            CopyBack(lent);
            if (keepers.Count > 0)
            {
                Emit(new KKeep
                {
                    Id = keepId,
                    After = true,
                    Keep = keepers,
                });
            }
            // (a member that computes a list: what is inferred of its result's count, Lowering.HelperFacts)
            if (!list && _phase == 0)
            {
                CountFacts(callee, receiver, onThis, args, result, call.Syntax);
                KindFact(callee, result, call.Syntax);
                HeldFact(callee, constructed, result, call.Syntax);
                FilledFact(callee, result, call.Syntax);
            }
            // (a [Pure] member an override may answer, called through its object: its value is the function's, as a call
            // of Dafny's function is, each override's function being that of its own objects. Not base.M(), which is
            // the base's body; nor where an override isn't [Pure], and so no function)
            if (!list && _phase == 0 && result != null && boxed.Count == 0 && receiver != null && args.Length == callee.Parameters.Length &&
                Engine.IsOverridable(callee) && _isFunction(callee.OriginalDefinition) && !Partial(callee.OriginalDefinition) &&
                !callee.IsGenericMethod && !callee.ContainingType.IsGenericType && !(call.Instance?.Syntax is BaseExpressionSyntax) &&
                (KernelTypes.OverridesOf?.Invoke(callee.OriginalDefinition) ?? Enumerable.Empty<IMethodSymbol>()).All(o => _contractOf?.Invoke(o.OriginalDefinition) is Contract { IsPure: true }))
            {
                Emit(KAssume.Of(Eq(new KVar(result), new KFnCall
                {
                    Callee = callee.OriginalDefinition,
                    Receiver = receiver,
                    ReceiverIsThis = onThis,
                    ReceiverAt = call.Instance?.Syntax,
                    Args = args,
                    At = call.Syntax,
                }), Why.Contract));
            }
            foreach (var (_, rv) in refOuts)
            {
                var ro = ordered.FirstOrDefault(a => RefVariableName(a) == rv);
                if (ro != null && HasInvariants(ro.Parameter.Type))
                {
                    AssumeValid(new KVar(rv), ro.Parameter.Type);
                }
            }
            // (the views it gives back, or lent it in, say what their cells hold now)
            foreach (var (ordinal, rv) in refOuts)
            {
                if (IsMemView(callee.Parameters[ordinal].Type))
                {
                    Emit(KAssume.Of(MemTie(new KVar(rv), callee.Parameters[ordinal].Type), Why.Contract));
                    MemLive(new KVar(rv), callee.Parameters[ordinal].Type, at, true);
                }
            }
            for (int k = 0; k < ins.Count; k++)
            {
                if (ins[k].Parameter.RefKind == RefKind.In && IsMemView(ins[k].Parameter.Type))
                {
                    Emit(KAssume.Of(MemTie(inValues[k], ins[k].Parameter.Type), Why.Contract));
                }
            }
            if (result != null && gives != null && IsMemView(gives))
            {
                Emit(KAssume.Of(MemTie(new KVar(result), gives), Why.Contract));
            }
            if (result == null)
            {
                return null;
            }
            // (a list generic code gives back: its items here are its boxes, unboxed)
            if (!list && gives != null && ThroughTypeParameter(Returns(callee), gives))
            {
                ItemsAs(new KVar(result), gives, Returns(callee), boxes: false, at, returned: true);
            }
            if (gives != null && HasInvariants(gives))
            {
                AssumeValid(new KVar(result), gives);
            }
            // (a T given back as an integer or a bool: a box of one, which its laws read)
            if (!list && gives != null && IsTypeParameter(Returns(callee)) && Scalar(gives))
            {
                Emit(KAssume.Of(Eq(new KVar(result), Box(Unbox(new KVar(result), Returns(callee), gives), Returns(callee), gives)), Why.Typed));
            }
            var given0 = list || gives == null ? new KVar(result) : Unbox(new KVar(result), Returns(callee), gives);
            // (what a library's member gives of a type parameter's is what it was given, each checked where it was)
            if ((list || IsGenericLibraryMember(constructed)) && constructed.OriginalDefinition.ReturnType is ITypeParameterSymbol { NullableAnnotation: not NullableAnnotation.Annotated } &&
                MathTypes.SaysHeld(gives) && !constructed.OriginalDefinition.GetReturnTypeAttributes().Any(a => a.AttributeClass?.Name == "MaybeNullAttribute"))
            {
                given0 = Hoisted(given0, gives);
                Emit(KAssume.Of(Held(given0, gives), Why.Library));
            }
            if (list || gives == null)
            {
                return given0;
            }
            if (IsRefParameter(Returns(callee)) && (IsException(gives) || IsDelegate(gives)))
            {
                return given0;
            }
            if (ByContents(Returns(callee), gives))
            {
                return FromObject(given0, gives);
            }
            OfItsType(given0, Returns(callee), gives);
            return given0;
        }

        /// <summary>
        /// May a method of the program's take values of this type for its T : class, which the kernel compares by their
        /// contents? T's == is of references, so each is handed over as an object that holds it: where the method takes
        /// and gives a T itself, not a list or a function of them.
        /// </summary>
        private static bool HandedAsObject(IMethodSymbol definition, ITypeParameterSymbol p, ITypeSymbol a)
        {
            bool Mentions(ITypeSymbol t) => SymbolEqualityComparer.Default.Equals(t, p) || t switch
            {
                IArrayTypeSymbol array => Mentions(array.ElementType),
                INamedTypeSymbol n => n.TypeArguments.Any(Mentions) || n.ContainingType != null && Mentions(n.ContainingType),
                _ => false,
            };
            bool Itself(ITypeSymbol t) => t == null || SymbolEqualityComparer.Default.Equals(t, p) || !Mentions(t);
            return ByContents(p, a) && definition.DeclaringSyntaxReferences.Length > 0 && Itself(Returns(definition)) &&
                   definition.Parameters.All(x => Itself(x.Type) && (x.RefKind == RefKind.None || !Mentions(x.Type)));
        }

        /// <summary>A string or a data value for a type parameter of references.</summary>
        private static bool ByContents(ITypeSymbol taken, ITypeSymbol given) => IsRefParameter(taken) && (IsString(given) || IsData(given));

        /// <summary>An argument as the callee takes it: boxed for a T, as an object that holds it for a T : class.</summary>
        private KExpr AsObject(KExpr v, ITypeSymbol taken, ITypeSymbol given) =>
            !ByContents(taken, given) ? Box(v, taken, given) : IsString(given) ? StringObject(v, taken) : DataObject(v, given, taken);

        /// <summary>The value that the T : class generic code gives holds, null where it is.</summary>
        private KExpr FromObject(KExpr o, ITypeSymbol given)
        {
            if (IsString(given))
            {
                var text = new KOp("$strOf", o);
                Emit(KAssume.Of(Eq(IsNull(text), IsNull(o)), Why.Typed));
                return text;
            }
            var (isOne, held) = Unboxed(o, given).Value;
            Emit(KAssume.Of(Implies(NotNull(o), AndAlso(isOne, NotNull(held))), Why.Typed));
            return Ite(IsNull(o), KLit.Null, held);
        }

        /// <summary>
        /// A T that generic code gives, where the code here knows the type: a value of it (a decimal within its range, a
        /// struct's parts each within theirs, a struct never null), as a box of the type's holds.
        /// </summary>
        private void OfItsType(KExpr value, ITypeSymbol taken, ITypeSymbol given)
        {
            if (!IsTypeParameter(taken) || IsTypeParameter(given) || !(IsDecimal(given) || IsOpaqueElement(given) || IsStruct(given) || IsLibraryStruct(given) || IsTuple(given)))
            {
                return;
            }
            var facts = MathTypes.PartsWithin(MathTerms.Math(value), given).Select(KernelTerms.Of).ToList();
            if (MathTypes.OfType(MathTerms.Math(value), given) is MExpr whole)
            {
                facts.Add(KernelTerms.Of(whole));
            }
            if (TypeOf(given) == "Ref")
            {
                facts.Add(NotNull(value));
            }
            foreach (var fact in facts)
            {
                Emit(KAssume.Of(fact, Why.Contract));
            }
        }

        /// <summary>
        /// The classes of the objects a local is given, where some write of it makes one (new C(...)): each write's (null
        /// for one that isn't a new object), in the method and its lambdas, by ref and out too. Empty where none is new.
        /// </summary>
        private List<ITypeSymbol> MadeHere(ILocalSymbol local)
        {
            var writes = new List<ExpressionSyntax>();
            foreach (var n in _decl.DescendantNodes())
            {
                switch (n)
                {
                    case VariableDeclaratorSyntax v when v.Initializer != null && SymbolEqualityComparer.Default.Equals(DeclaredAt(v), local):
                        writes.Add(v.Initializer.Value);
                        break;
                    case AssignmentExpressionSyntax asg when SymbolEqualityComparer.Default.Equals(SymbolAt(asg.Left).Symbol, local):
                        writes.Add(asg.IsKind(Microsoft.CodeAnalysis.CSharp.SyntaxKind.SimpleAssignmentExpression) ? asg.Right : null);
                        break;
                    case ArgumentSyntax arg when !arg.RefKindKeyword.IsKind(Microsoft.CodeAnalysis.CSharp.SyntaxKind.None) && arg.Expression is IdentifierNameSyntax or DeclarationExpressionSyntax &&
                                                 SymbolEqualityComparer.Default.Equals(arg.Expression is DeclarationExpressionSyntax { Designation: SingleVariableDesignationSyntax d } ? DeclaredAt(d) : SymbolAt(arg.Expression).Symbol, local):
                        writes.Add(null);
                        break;
                }
            }
            if (!writes.Any(w => w != null && Unwrapped(w) is BaseObjectCreationExpressionSyntax))
            {
                return new List<ITypeSymbol>();
            }
            return writes.Select(w => w != null && Unwrapped(w) is BaseObjectCreationExpressionSyntax oc ? TypeAt(oc).Type : null).ToList();
        }

        private ExpressionSyntax Unwrapped(ExpressionSyntax e) => e is ParenthesizedExpressionSyntax p ? Unwrapped(p.Expression) : e is CastExpressionSyntax c ? Unwrapped(c.Expression) : e;

        /// <summary>The method that runs for a call of m on an object whose class is c: m's override in c or its nearest base, or c's implementation of an interface's m.</summary>
        private static IMethodSymbol Implementation(IMethodSymbol m, INamedTypeSymbol c)
        {
            var def = m.OriginalDefinition;
            if (def.ContainingType.TypeKind == TypeKind.Interface)
            {
                return c.FindImplementationForInterfaceMember(def) as IMethodSymbol;
            }
            for (var t = c; t != null; t = t.BaseType)
            {
                foreach (var x in t.GetMembers(def.Name).OfType<IMethodSymbol>())
                {
                    for (var o = x; o != null; o = o.OverriddenMethod)
                    {
                        if (SymbolEqualityComparer.Default.Equals(o.OriginalDefinition, def))
                        {
                            return x.IsAbstract ? null : x;
                        }
                    }
                }
            }
            return null;
        }
    }
}
