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
    /// <summary>Delegates: lambdas and method groups made into delegates, their calls, what they capture and write.</summary>
    internal sealed partial class Lowering
    {
        private static AnonymousFunctionExpressionSyntax LambdaSyntax(IArgumentOperation a) =>
            (a.Syntax as ArgumentSyntax)?.Expression as AnonymousFunctionExpressionSyntax ?? a.Value.Syntax as AnonymousFunctionExpressionSyntax;

        /// <summary>
        /// May the statement run code of the program's that isn't here (a call, a constructor, a delegate, what anything may
        /// do)? What is known of the shared variables across it is said after it (StillKnown); what else it changes, its effects say.
        /// </summary>
        private bool RunsOtherCode(KStmt s) => s switch
        {
            KCall call => !(_contractOf?.Invoke(call.Callee) is Contract c && (c.IsPure || c.IsLemma)),
            KNewObj { Ctor: not null } or KInvoke or KHavocAll or KAwait => true,
            _ => false,
        };

        /// <summary>A lambda, as written (the control-flow graph has its own operation for it).</summary>
        private IAnonymousFunctionOperation LambdaOf(IOperation target) => target switch
        {
            IAnonymousFunctionOperation af => af,
            IFlowAnonymousFunctionOperation ff => ff.Symbol.DeclaringSyntaxReferences.FirstOrDefault()?.GetSyntax() is SyntaxNode syn ? OperationAt(syn) as IAnonymousFunctionOperation : null,
            _ => null,
        };

        private bool Contracted(ITypeSymbol t) =>
            t is INamedTypeSymbol { TypeKind: TypeKind.Delegate } d && d.DelegateInvokeMethod != null && IsDelegate(d) && _contractOf?.Invoke(d.DelegateInvokeMethod) is Contract c && c.OfDelegate;

        /// <summary>A library's own delegate type, which has no contract: neither one read here, nor one its assembly was proved with.</summary>
        private bool IsLibraryDelegate(ITypeSymbol t) =>
            t is INamedTypeSymbol { DeclaringSyntaxReferences.Length: 0 } d && !IsFunc(d) && IsDelegate(d) && !Contracted(d) && !ContractedInItsAssembly(d);

        private static bool ContractedInItsAssembly(INamedTypeSymbol d)
        {
            bool In(INamespaceOrTypeSymbol outer) => outer.GetMembers().OfType<INamespaceOrTypeSymbol>().Any(t =>
                t is INamedTypeSymbol c && SymbolEqualityComparer.Default.Equals(SpecSymbols.ContractClassTarget(c)?.OriginalDefinition, d.OriginalDefinition) || In(t));
            return d.ContainingAssembly.Modules.Any(m => m.ReferencedAssemblies.Any(a => a.Name.StartsWith("CsVerify"))) && In(d.ContainingAssembly.GlobalNamespace);
        }

        private void DelegatesHere(string what)
        {
            // (under Spec.Modifies, its frame is checked as for any write: a call of one that may change anything breaks it)
            if (_p.UsesPerm)
            {
                throw new NotTranslated(what + " with permissions");
            }
        }

        /// <summary>Does the lambda read a variable of the method's that holds permissions (a view, a share, a package)?</summary>
        private bool CapturesPermissions(IAnonymousFunctionOperation af) =>
            af.Body.DescendantsAndSelf().Any(o => (o is ILocalReferenceOperation l && !SymbolEqualityComparer.Default.Equals(l.Local.ContainingSymbol, af.Symbol) ? l.Local.Type :
                                                   o is IParameterReferenceOperation p && !SymbolEqualityComparer.Default.Equals(p.Parameter.ContainingSymbol, af.Symbol) ? p.Parameter.Type : null)
                                                  is ITypeSymbol t && (IsView(t) || IsMemView(t) || IsShare(t) || IsPackage(t)));

        private KExpr DelegateCall(IInvocationOperation call)
        {
            if (!IsFunc(call.Instance?.Type) && !IsLibraryDelegate(call.Instance?.Type))
            {
                throw new NotTranslated("a call of a delegate of " + call.Instance?.Type);
            }
            var throwsTo = _cfgBlock != null ? ThrowTarget(_cfgBlock.EnclosingRegion, unfinished: true) : null;
            var values = Operands(new[] { call.Instance }.Concat(call.Arguments.OrderBy(a => a.Parameter.Ordinal).Select(a => a.Value)).ToArray());
            var key = FuncKey(call.Instance.Type);
            // (the code it runs takes its arguments to be what its parameters' types say)
            foreach (var (a, k) in call.Arguments.OrderBy(a => a.Parameter.Ordinal).Select((a, k) => (a, k + 1)).Where(x => MathTypes.SaysHeld(x.a.Parameter.Type)))
            {
                Emit(KCheck.Of(Held(values[k], a.Parameter.Type), "CSV1014", a.Syntax, $"'{a.Value.Syntax}' might be null, but parameter '{a.Parameter.Name}' of {call.Instance.Type.ToDisplayString(SymbolDisplayFormat.MinimallyQualifiedFormat)} is not nullable"));
            }
            _p.AddDelegateKey(key);
            _p.CallsDelegates = true;
            var result = call.TargetMethod.ReturnsVoid ? null : Declare("t$" + _temps++, call.TargetMethod.ReturnType);
            // (holding permissions: a delegate without a contract is given none, so it may only be one that changes nothing)
            if (_p.UsesPerm && _contract.Modifies == null)
            {
                Emit(KCheck.Of(
                    new KOp("$nochange", values[0]),
                    "CSV1016",
                    call.Syntax,
                    $"'{call.Syntax}' calls a delegate that may write anything, which this method's permissions don't allow (say it changes nothing with Spec.ChangesNothing)"));
            }
            Emit(new KInvoke
            {
                Result = result,
                Delegate = values[0],
                Args = values.Skip(1).ToArray(),
                Key = key,
                AcceptsAny = !IsFunc(call.Instance.Type) && !Contracted(call.Instance.Type),
                At = call.Syntax,
                DelegateAt = call.Instance.Syntax,
            });
            // (what it gives isn't null where its type says so: each lambda and method made one is checked to, CSV1014)
            if (result != null && MathTypes.SaysHeld(call.TargetMethod.ReturnType))
            {
                Emit(KAssume.Of(Held(new KVar(result), call.TargetMethod.ReturnType), Why.Contract));
            }
            // (a value of its type: a decimal's or a DateTime's within its range)
            if (result != null && RangeWithin(call.TargetMethod.ReturnType) != null && MathTypes.OfType(new MVar(result), call.TargetMethod.ReturnType) is MExpr within)
            {
                Emit(KAssume.Of(KernelTerms.Of(within), Why.Typed));
            }
            // (where exceptions are seen: it may throw, anything)
            if (throwsTo != null)
            {
                Emit(new KFork
                {
                    Overflow = KLit.False,
                    Target = throwsTo,
                    Exception = null,
                });
            }
            return result == null ? null : new KVar(result);
        }

        /// <summary>
        /// A lambda made a Func or an Action: what it accepts is its Spec.Requires, what it gives its postconditions and an
        /// expression's value, as far as they depend on its parameters and what never changes (the rest left out); it
        /// changes nothing if it writes nothing. Its body is verified on its own.
        /// </summary>
        private KExpr Lambda(IDelegateCreationOperation dc, IAnonymousFunctionOperation af)
        {
            // (made, it changes nothing: under Spec.Modifies, and holding permissions, too; but one that captures a view, a
            // share or a package would hold its permissions twice)
            if (_p.UsesPerm && CapturesPermissions(af))
            {
                throw new NotTranslated("a lambda that captures a view, a share or a package");
            }
            var fn = af.Symbol;
            var c = _contractOf?.Invoke(fn) ?? throw new NotTranslated("a lambda without its contract");
            var own = new HashSet<ISymbol>(fn.Parameters, SymbolEqualityComparer.Default);
            var key = FuncKey(dc.Type);
            _p.AddDelegateKey(key);
            var invoke = ((INamedTypeSymbol)dc.Type).DelegateInvokeMethod;
            var t = Declare("t$" + _temps++, dc.Type);
            var lam = new KLambda
            {
                Var = t,
                Key = key,
                ResultType = invoke.ReturnsVoid ? null : TypeOf(invoke.ReturnType),
                NoChange = WritesNothing(af),
                Code = fn,
                At = dc.Syntax,
                Steady = true,
            };
            foreach (var p in fn.Parameters)
            {
                lam.AddParam(("q$" + p.Name, TypeOf(p.Type)));
            }
            if (!c.OwnRequires.All(r => Steady(r, own)))
            {
                // (one that reads state says what with its own Spec.Reads: its precondition is of the state it's made in,
                // and holds while what it reads stays as it is; what the precondition reads must be in that frame)
                var objects = new List<IOperation>();
                if (c.Reads == null || !Steady(c.Reads, own) || !c.OwnRequires.All(r => StateRead(r, own, objects)))
                {
                    Emit(KCheck.Of(
                        KLit.False,
                        "CSV1029",
                        notAssumedAfter: true,
                        at: dc.Syntax,
                        message: $"the precondition of what is made a '{dc.Type.Name}' here depends on state that may change: " +
                                               "say what it reads with Spec.Reads(...) in the lambda (fields and array cells of the objects it names), or use a delegate type with a contract"));
                    Emit(new KNewObj
                    {
                        Var = t,
                        Type = dc.Type,
                        At = dc.Syntax,
                        Args = new KExpr[0],
                        ArgsAt = new SyntaxNode[0],
                    });
                    return new KVar(t);
                }
                lam.Steady = false;
                var frame = Spec(c.Reads, null);
                lam.PreS = AndAll(c.OwnRequires.Select(r => Spec(r, null)));
                lam.Reads = frame;
                foreach (var o in objects)
                {
                    Emit(KCheck.Of(
                        Forall(lam.Params, Sel(frame, Spec(o, null))),
                        "CSV1029",
                        notAssumedAfter: true,
                        at: o.Syntax,
                        message: $"the precondition reads '{o.Syntax}', which isn't in its Spec.Reads"));
                }
                // (what it gives, where it changes nothing and reads only its frame: of the state it's made in, as its precondition)
                if (lam.NoChange)
                {
                    foreach (var post in c.Ensures.Where(e => e.Guard == null))
                    {
                        var mine = new HashSet<ISymbol>(own, SymbolEqualityComparer.Default);
                        if (post.ResultParameter != null)
                        {
                            mine.Add(post.ResultParameter);
                        }
                        var read = new List<IOperation>();
                        var postBody = Unconverted(post.Expr);
                        if (postBody is IDelegateCreationOperation pd)
                        {
                            postBody = Unconverted(pd.Target);
                        }
                        if (postBody is IAnonymousFunctionOperation pf && pf.Body.Operations.Length == 1 && pf.Body.Operations[0] is IReturnOperation { ReturnedValue: { } pv })
                        {
                            postBody = pv;
                            foreach (var x in pf.Symbol.Parameters)
                            {
                                mine.Add(x);
                            }
                        }
                        if (!StateRead(postBody, mine, read))
                        {
                            continue;
                        }
                        if (!read.All(o => objects.Any(x => x.Syntax.IsEquivalentTo(o.Syntax))))
                        {
                            continue;
                        }
                        lam.AddPostS(Spec(post.Expr, post.ResultParameter));
                    }
                }
            }
            else if (c.OwnRequires.Count > 0)
            {
                lam.Pre = AndAll(c.OwnRequires.Select(r => Spec(r, null)));
            }
            if (c.Modifies != null && Steady(c.Modifies, own))
            {
                lam.Changes = Spec(c.Modifies, null);
                lam.NoChange = false;
            }
            foreach (var post in c.Ensures.Where(e => e.Guard == null && lam.Steady))
            {
                var mine = new HashSet<ISymbol>(own, SymbolEqualityComparer.Default);
                if (post.ResultParameter != null)
                {
                    mine.Add(post.ResultParameter);
                }
                if (!Steady(post.Expr, mine))
                {
                    continue;
                }
                lam.AddPost(Spec(post.Expr, post.ResultParameter));
            }
            // (of Spec.Reads, changing nothing: the value it returns, where its body is specifications and a return, of its frame)
            if (!lam.Steady && lam.NoChange && lam.Reads != null && !invoke.ReturnsVoid && fn.DeclaringSyntaxReferences.FirstOrDefault()?.GetSyntax() is AnonymousFunctionExpressionSyntax lfn)
            {
                var returned = ReturnedOf(lfn);
                var frameObjects = new List<IOperation>();
                foreach (var r in c.OwnRequires)
                {
                    StateRead(r, own, frameObjects);
                }
                var valueRead = new List<IOperation>();
                if (returned != null && OperationAt(returned) is IOperation rv && StateRead(rv, own, valueRead) && valueRead.All(o => frameObjects.Any(x => x.Syntax.IsEquivalentTo(o.Syntax))))
                {
                    try
                    {
                        lam.AddPostS(Eq(new KVar("result"), Spec(rv, null)));
                    }
                    catch (NotTranslated) { }
                }
            }
            // (an expression's value)
            if (lam.Steady && !invoke.ReturnsVoid && fn.DeclaringSyntaxReferences.FirstOrDefault()?.GetSyntax() is AnonymousFunctionExpressionSyntax sfn && ReturnedOf(sfn) is ExpressionSyntax body &&
                OperationAt(body) is IOperation value && Steady(value, own))
            {
                try
                {
                    lam.AddPost(Eq(new KVar("result"), Spec(value, null)));
                }
                catch (NotTranslated) { }
            }
            Emit(lam);
            return new KVar(t);
        }

        /// <summary>What a lambda returns, where its body is that expression, or specifications and a return of it; null otherwise.</summary>
        private static ExpressionSyntax ReturnedOf(AnonymousFunctionExpressionSyntax f)
        {
            if (f.ExpressionBody is ExpressionSyntax e)
            {
                return e;
            }
            if (f.Block is BlockSyntax b && b.Statements.Count > 0 && b.Statements.Last() is ReturnStatementSyntax { Expression: { } r } &&
                b.Statements.Take(b.Statements.Count - 1).All(st => st is ExpressionStatementSyntax es && es.Expression is InvocationExpressionSyntax si && IsSpecCall(si)))
            {
                return r;
            }
            return null;
        }

        /// <summary>
        /// A static method made a Func or an Action: what it accepts is its precondition, what it gives its
        /// postconditions, as far as they're steady; it changes nothing if it's [Pure].
        /// </summary>
        private KExpr MethodGroup(IDelegateCreationOperation dc, IMethodSymbol fn, IOperation instance)
        {
            // (holding permissions: of an [Owned] object, the delegate would need its view, which it isn't given)
            if (_p.UsesPerm && (instance != null && IsOwnedClass(instance.Type) || fn.Parameters.Any(p => IsView(p.Type) || IsShare(p.Type) || IsPackage(p.Type))))
            {
                throw new NotTranslated("a method group of an [Owned] object's, or of views, with permissions");
            }
            var c = _contractOf?.Invoke(fn) ?? throw new NotTranslated("a method group without its contract");
            var invoke = ((INamedTypeSymbol)dc.Type).DelegateInvokeMethod;
            if (invoke.Parameters.Length != fn.Parameters.Length || fn.Parameters.Any(p => p.RefKind != RefKind.None))
            {
                throw new NotTranslated("a method group of another shape");
            }
            if (c.Modifies != null || c.Reads != null)
            {
                throw new NotTranslated("a method group with Spec.Modifies or Spec.Reads");
            }
            // (a generic method's, Id<int>: its contract is of the definition's parameters, boxes where they're of a T)
            var def = fn.OriginalDefinition;
            var own = new HashSet<ISymbol>(def.Parameters, SymbolEqualityComparer.Default);
            if (!c.Requires.All(r => Guard.Of(r) != null || Steady(r, own)))
            {
                throw new NotTranslated("a method group whose precondition depends on state");
            }
            // (o.M: o evaluated once, where the delegate is made (null throws), the method's this)
            string receiver = null;
            if (instance != null)
            {
                receiver = Declare("t$" + _temps++, instance.Type);
                Emit(KAssign.Of(receiver, Expr(instance)));
                Emit(KCheck.Of(NotNull(new KVar(receiver)), "CSV1013", instance.Syntax, $"'{instance.Syntax}' might be null in '{dc.Syntax}'"));
            }
            var key = FuncKey(dc.Type);
            _p.AddDelegateKey(key);
            var t = Declare("t$" + _temps++, dc.Type);
            var lam = new KLambda
            {
                Var = t,
                Key = key,
                ResultType = invoke.ReturnsVoid ? null : TypeOf(invoke.ReturnType),
                NoChange = !Engine.IsOverridable(fn) && WritesNothing(fn),
                Code = def,
                At = dc.Syntax,
                Steady = true,
            };
            if (receiver != null)
            {
                lam.Rename["this"] = new KVar(receiver);
            }
            foreach (var p in fn.Parameters)
            {
                lam.AddParam(("q$" + p.Name, TypeOf(p.Type)));
                lam.Rename[Local(p)] = Box(new KVar("q$" + p.Name), def.Parameters[p.Ordinal].Type, p.Type);
            }
            if (!fn.ReturnsVoid)
            {
                lam.Rename["result"] = Box(new KVar("r$q"), def.ReturnType, fn.ReturnType);
            }
            if (c.Requires.Count > 0)
            {
                lam.Pre = AndAll(c.Requires.Select(Clause));
            }
            foreach (var post in c.Ensures.Where(e => e.Guard == null))
            {
                var mine = new HashSet<ISymbol>(own, SymbolEqualityComparer.Default);
                if (post.ResultParameter != null)
                {
                    mine.Add(post.ResultParameter);
                }
                if (Steady(post.Expr, mine))
                {
                    lam.AddPost(Spec(post.Expr, post.ResultParameter));
                }
            }
            Emit(lam);
            return new KVar(t);
        }

        /// <summary>
        /// A method's contract against a delegate type's, where both depend only on their parameters (and the method's
        /// this, the receiver): that it accepts every argument the type does, and gives what the type says there. Null
        /// where either depends on more.
        /// </summary>
        private (KExpr accepts, KExpr gives)? Refines(IMethodSymbol m, IMethodSymbol invoke, KExpr receiver)
        {
            var mc = _contractOf?.Invoke(m.OriginalDefinition);
            var dc = _contractOf?.Invoke(invoke);
            if (mc == null || dc == null || m.IsGenericMethod || m.Parameters.Length != invoke.Parameters.Length || m.Parameters.Any(p => p.RefKind != RefKind.None) ||
                mc.Modifies != null || mc.Reads != null)
            {
                return null;
            }
            var vars = invoke.Parameters.Select((p, k) => ("q$" + k, TypeOf(p.Type))).ToList();
            var withResult = invoke.ReturnsVoid ? vars : vars.Append(("r$", TypeOf(invoke.ReturnType))).ToList();
            var dPre = dc.Requires.Select(r => ContractPart(r, null, receiver)).ToList();
            var mPre = mc.Requires.Select(r => ContractPart(r, null, receiver)).ToList();
            var mPost = mc.Ensures.Where(e => e.Guard == null).Select(e => ContractPart(e.Expr, e.ResultParameter, receiver)).ToList();
            var dPost = dc.Ensures.Where(e => e.Guard == null).Select(e => ContractPart(e.Expr, e.ResultParameter, receiver)).ToList();
            if (dPre.Concat(mPre).Concat(mPost).Concat(dPost).Any(x => x == null))
            {
                return null;
            }
            return (Forall(vars, Implies(AndAll(dPre), AndAll(mPre))),
                    Forall(withResult, Implies(AndAlso(AndAlso(AndAll(dPre), AndAll(mPre)), AndAll(mPost)), AndAll(dPost))));
        }

        // (each contract's parameters, by position, to the bound variables; its result to r$; the method's this to the receiver)
        private KExpr ContractPart(IOperation op, IParameterSymbol result, KExpr receiver)
        {
            var own = new HashSet<ISymbol>(op.DescendantsAndSelf().OfType<IParameterReferenceOperation>().Select(p => p.Parameter), SymbolEqualityComparer.Default);
            if (Guard.Of(op) == null && !Steady(op, own))
            {
                return null;
            }
            var given = own.OfType<IParameterSymbol>().Where(p => !SymbolEqualityComparer.Default.Equals(p, result)).ToDictionary(p => Local(p), p => (KExpr)new KVar("q$" + p.Ordinal));
            given["result"] = new KVar("r$");
            if (receiver != null)
            {
                given["this"] = receiver;
            }
            // (a contract of code's reads, an element or a call, isn't compared: its well-definedness is Checks')
            var spec = Guard.Of(op) == null ? Spec(op, result) : Clause(op);
            return spec.IsMath() ? spec.Rewrite(x => x is KVar v && given.TryGetValue(v.Name, out var value) ? value : null) : null;
        }

        /// <summary>For every value of these variables (none: the body itself).</summary>
        private static KExpr Forall(List<(string name, string type)> vars, KExpr body)
        {
            for (int k = vars.Count - 1; k >= 0; k--)
            {
                body = KQuant.ForAll(vars[k].name, vars[k].type, body);
            }
            return body;
        }

        /// <summary>
        /// Of state that a frame can say: fields and array cells of steady objects (each added to <paramref name="objects"/>),
        /// array lengths, and what's steady.
        /// </summary>
        private bool StateRead(IOperation op, ISet<ISymbol> own, List<IOperation> objects)
        {
            if (op == null)
            {
                return false;
            }
            if (op.ConstantValue.HasValue)
            {
                return true;
            }
            switch (op)
            {
                // (a field of an object, an auto-property's too: the kernel's field)
                case IMemberReferenceOperation { Member: IFieldSymbol or IPropertySymbol, Instance: not null } fr when !fr.Member.IsStatic && IsField(fr.Member):
                    objects.Add(fr.Instance);
                    return StateRead(fr.Instance, own, objects);
                case IArrayElementReferenceOperation ae:
                    objects.Add(ae.ArrayReference);
                    return StateRead(ae.ArrayReference, own, objects) && ae.Indices.All(i => StateRead(i, own, objects));
                case IPropertyReferenceOperation len when len.Property.Name == "Length" && len.Instance?.Type is IArrayTypeSymbol:
                    return StateRead(len.Instance, own, objects);
                case IBinaryOperation _: case IUnaryOperation _: case IConversionOperation _: case IParenthesizedOperation _: case IConditionalOperation _:
                    return op.ChildOperations.All(ch => StateRead(ch, own, objects));
                default:
                    return Steady(op, own);
            }
        }

        /// <summary>A local or parameter assigned nowhere after its declaration (nor passed by ref or out).</summary>
        private bool NeverWritten(ISymbol s) => NeverWrittenIn(s.ContainingSymbol?.DeclaringSyntaxReferences.FirstOrDefault()?.GetSyntax(), s);

        /// <summary>Assigned nowhere in this code (nor passed by ref or out), whole or a struct's member of it.</summary>
        private static bool NeverWrittenIn(SyntaxNode owner, ISymbol s)
        {
            if (owner == null)
            {
                return false;
            }
            var model = KernelTypes.Compilation.ModelOf(owner.SyntaxTree);
            foreach (var id in owner.DescendantNodes().OfType<IdentifierNameSyntax>())
            {
                if (id.Identifier.Text != s.Name || !SymbolEqualityComparer.Default.Equals(model.GetSymbolInfo(id).Symbol, s))
                {
                    continue;
                }
                if (Writes.At(id, model))
                {
                    return false;
                }
            }
            return true;
        }

        /// <summary>A lambda that writes no field, array cell or captured variable, makes no object and calls only what writes nothing.</summary>
        private bool WritesNothing(IAnonymousFunctionOperation af) => KernelTypes.ChangesNothing?.Invoke(af) != false && CodeWritesNothing(af.Body);

        private readonly Dictionary<IMethodSymbol, bool> _writesNothing = new Dictionary<IMethodSymbol, bool>(SymbolEqualityComparer.Default);

        /// <summary>
        /// A method that writes nothing: a [Pure] one; one of the program's whose code doesn't; a library's handed only
        /// plain values (DateTime.CompareTo), through which it reaches no object of the program's.
        /// </summary>
        private bool WritesNothing(IMethodSymbol m)
        {
            if (_contractOf?.Invoke(m) is Contract { IsPure: true } || IsValueOrDefault(m))
            {
                return true;
            }
            var of = (m.ReducedFrom ?? m).OriginalDefinition;
            if (of.DeclaringSyntaxReferences.Length == 0)
            {
                // (a struct of the program's isn't: the library may call its CompareTo)
                static bool Plain(ITypeSymbol t) => t.SpecialType == SpecialType.System_String || t.TypeKind == TypeKind.Enum ||
                    t is INamedTypeSymbol { IsUnmanagedType: true, IsRefLikeType: false } n && n.DeclaringSyntaxReferences.Length == 0 && n.TypeArguments.All(Plain);
                // (one that makes a value of others that never change, expression trees: it has no way to write)
                if (m.IsStatic && m.MethodKind == MethodKind.Ordinary && IsExpressionTree(m.ReturnType) && _contractOf?.Invoke(m)?.Modifies == null && KernelTypes.RunsUserCode?.Invoke(m) == false &&
                    m.Parameters.All(p => p.RefKind == RefKind.None && (Plain(p.Type) || IsExpressionTree(p.Type))))
                {
                    return true;
                }
                // (given nothing at all, it may make something: Guid.NewGuid)
                return (!m.IsStatic || m.Parameters.Length > 0) && _contractOf?.Invoke(m)?.Modifies == null && !m.ReturnsVoid && Plain(m.ReturnType) && (m.IsStatic || m.ContainingType.IsReadOnly || m.IsReadOnly || m.ContainingType.SpecialType != SpecialType.None) &&
                    (m.IsStatic || Plain(m.ContainingType)) && m.TypeArguments.All(Plain) && m.Parameters.All(p => p.RefKind == RefKind.None && Plain(p.Type));
            }
            if (_writesNothing.TryGetValue(of, out var known))
            {
                return known;
            }
            // (one that calls itself: not looked into)
            _writesNothing[of] = false;
            var declared = of.DeclaringSyntaxReferences.Length == 1 ? of.DeclaringSyntaxReferences[0].GetSyntax() : null;
            return _writesNothing[of] = of.MethodKind == MethodKind.Ordinary && !of.IsAsync && !of.IsIterator && !of.IsExtern && of.PartialImplementationPart == null && !Engine.IsOverridable(of) &&
                _contractOf?.Invoke(of) is Contract { IsStub: false, IsTrusted: false, Modifies: null } && KernelTypes.MayWriteHeap?.Invoke(of) == false &&
                KernelTypes.Fields?.WritesOf(of) is ({ Count: 0 }, false) && declared is BaseMethodDeclarationSyntax && OperationAt(declared) is IOperation body && CodeWritesNothing(body);
        }

        /// <summary>An expression tree: an object of the framework's that never changes.</summary>
        private static bool IsExpressionTree(ITypeSymbol t)
        {
            for (var b = t; b != null && b.DeclaringSyntaxReferences.Length == 0; b = b.BaseType)
            {
                if (b is INamedTypeSymbol { Name: "Expression", Arity: 0 } && b.ContainingNamespace?.ToDisplayString() == "System.Linq.Expressions")
                {
                    return true;
                }
            }
            return false;
        }

        private bool CodeWritesNothing(IOperation code)
        {
            foreach (var op in code.DescendantsAndSelf())
            {
                if (InSpec(op.Syntax))
                {
                    continue;
                }
                switch (op)
                {
                    case IAssignmentOperation a when !(a.Target is ILocalReferenceOperation || a.Target is IParameterReferenceOperation { Parameter.RefKind: RefKind.None }):
                    case IIncrementOrDecrementOperation i when !(i.Target is ILocalReferenceOperation || i.Target is IParameterReferenceOperation):
                    case IDeconstructionAssignmentOperation _:
                    case IArrayCreationOperation _:
                        return false;
                    // (a data value, a record's: no object)
                    case IObjectCreationOperation made when !(IsData(made.Type) && made.Constructor != null && made.Initializer == null):
                        return false;
                    case IArgumentOperation arg when arg.Parameter?.RefKind != RefKind.None && arg.Parameter?.RefKind != RefKind.In:
                        return false;
                    case IInvocationOperation inv when !(SpecSymbols.IsSpecClass(inv.TargetMethod.ContainingType) || WritesNothing(inv.TargetMethod)):
                        return false;
                }
            }
            return true;
        }
    }
}
