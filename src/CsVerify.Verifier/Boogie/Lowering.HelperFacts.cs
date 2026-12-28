using System.Collections.Generic;
using System.Linq;
using Microsoft.CodeAnalysis;
using Microsoft.CodeAnalysis.CSharp.Syntax;
using Microsoft.CodeAnalysis.FlowAnalysis;
using Microsoft.CodeAnalysis.Operations;
using static CsVerify.Verifier.Boogie.KernelTypes;
using static CsVerify.Verifier.Boogie.KOp;

namespace CsVerify.Verifier.Boogie
{
    /// <summary>
    /// Inferred postconditions of methods that take a query. Such a method is verified once, whatever its body does; of
    /// each query parameter q it is given a ghost input, "q has one row at most" (which holds of every reading of q, and
    /// of what filters, orders and maps it), and a candidate postcondition, proved in its body like a loop's inferred
    /// fact: if so, its result (a list, an array) has one element at most, and is new, no one else's. A caller whose
    /// argument's relational type says one row at most (Lowering.Relations) assumes the result's; where the candidate
    /// doesn't hold, the caller is verified again without it.
    /// </summary>
    internal sealed partial class Lowering
    {
        /// <summary>A method that takes a query and returns a list or an array: its result's type, else null.</summary>
        private static ITypeSymbol SummarizedResult(IMethodSymbol m)
        {
            if (KernelTypes.Ef == null || m.MethodKind != MethodKind.Ordinary || m.IsVirtual || m.IsAbstract || m.IsOverride || m.IsExtern ||
                m.DeclaringSyntaxReferences.Length == 0 || !m.Parameters.Any(p => IsQueryHandle(p.Type)) || m.Parameters.Any(p => p.RefKind != RefKind.None))
            {
                return null;
            }
            var t = m.ReturnType is INamedTypeSymbol { Name: "Task" or "ValueTask", Arity: 1 } task ? task.TypeArguments[0] : m.ReturnType;
            return ElementOf(t) is ITypeSymbol e && InSubset(e) && (IsArray(t) || IsList(t) || IsCollectionInterface(t)) ? t : null;
        }

        private static Fact FactKey(IMethodSymbol m, IParameterSymbol p) => new Fact(m, "rows:" + p.Ordinal);

        /// <summary>The ghost input of a query parameter of this method: has the query one row at most?</summary>
        private string OneRow(IParameterSymbol p) => Declare("q$one$" + p.Name, KernelTypes.Compilation.GetSpecialType(SpecialType.System_Boolean));

        /// <summary>How many elements a list or an array has.</summary>
        private KExpr CountOf(KExpr x, ITypeSymbol t)
        {
            if (IsArray(t))
            {
                return Length(x);
            }
            var list = IsList(t) ? (INamedTypeSymbol)t : (INamedTypeSymbol)KernelTypes.Compilation.GetTypeByMetadataName("System.Collections.Generic.List`1").Construct(ElementOf(t));
            foreach (var m in ModelsOf(list))
            {
                _p.Models[m.Name] = m;
            }
            if (IsList(t))
            {
                return Sel(SizeMap, x);
            }
            _p.UsesState = true;
            return IfcRead(x, null, ElementOf(t));
        }

        /// <summary>A list's element, or a list interface's (CountOf's of the same).</summary>
        private KExpr ElementAt(KExpr x, KExpr index, ITypeSymbol t)
        {
            CountOf(x, t);
            var e = ElementOf(t);
            return IsList(t) ? FromItem(Sel(ModelOf("Items", (INamedTypeSymbol)t).Name, x, index), e) : IfcRead(x, index, e);
        }

        /// <summary>
        /// At a return of a method that takes queries: of each, the candidate that, where it has one row at most, so has
        /// the result; none holds of a result that isn't new here (a list other code may reach can change at an await).
        /// </summary>
        private void HelperCandidates(IOperation returned)
        {
            if (_m == null || SummarizedResult(_m) is not ITypeSymbol t)
            {
                return;
            }
            bool isNew = Unconverted(returned) is ILocalReferenceOperation l && Confined().Contains(l.Local, SymbolEqualityComparer.Default) ||
                         returned.Syntax is ExpressionSyntax made && Fresh(made);
            // (of a list, its own count: through the interface it is given as, it is the same, but a value of the whole state)
            t = Unconverted(returned).Type is ITypeSymbol made0 && IsList(made0) ? made0 : t;
            foreach (var p in _m.Parameters.Where(p => IsQueryHandle(p.Type)))
            {
                KExpr fact = isNew ? Implies(new KVar(OneRow(p)), AndAlso(NotNull(new KVar("result")), Le(CountOf(new KVar("result"), t), KLit.One))) : KLit.False;
                var check = KCheck.Of(fact, Checks.Candidate, returned.Syntax, "a query helper's inferred fact");
                check.Key = FactKey(_m, p);
                Emit(check);
            }
        }

        /// <summary>
        /// After a call of a method that takes queries (its value, once it has returned): its result has one element at
        /// most where an argument has one row at most, by its relational type, or by this method's own ghost input for
        /// a query it was given and passes on.
        /// </summary>
        private void HelperFacts(IInvocationOperation call, KExpr value)
        {
            var m = call.TargetMethod;
            if (value == null || SummarizedResult(m) is not ITypeSymbol t)
            {
                return;
            }
            foreach (var a in call.Arguments.Where(a => a.Parameter != null && IsQueryHandle(a.Parameter.Type) && a.ArgumentKind == ArgumentKind.Explicit))
            {
                KExpr when = RelOf(a.Value) is { AtMostOne: true } ? KLit.True
                    : _m != null && SummarizedResult(_m) != null && GivenRows(a.Value) is IParameterSymbol given ? new KVar(OneRow(given)) : null;
                if (when == null)
                {
                    continue;
                }
                Emit(new KFactUse
                {
                    Cond = Implies(when, AndAlso(NotNull(value), Le(CountOf(value, t), KLit.One))),
                    Key = FactKey(m, a.Parameter.OriginalDefinition),
                    At = call.Syntax,
                });
            }
        }

        // ------------------------------------------------------------------ a computed list's count

        /// <summary>A list, an array or a list through an interface, of the subset's elements.</summary>
        private static bool Listed(ITypeSymbol t) => t != null && ElementOf(t) is ITypeSymbol e && InSubset(e) && (IsArray(t) || IsList(t) || IsCollectionInterface(t));

        private static readonly System.Runtime.CompilerServices.ConditionalWeakTable<IMethodSymbol, List<ISymbol>> _countSources =
            new System.Runtime.CompilerServices.ConditionalWeakTable<IMethodSymbol, List<ISymbol>>();

        /// <summary>
        /// A member of one expression that returns a list (public IReadOnlyList&lt;Guid&gt; Items => lines.Select(l => l.Item).ToList()):
        /// it can state no contract, and where it makes the list it is no function. The collections its expression
        /// names, a field of its object or a parameter: of each, a candidate postcondition, that the result has as many
        /// elements, proved in its body as a loop's inferred fact is and assumed where it is called while it holds.
        /// </summary>
        private static List<ISymbol> CountSources(IMethodSymbol m) => _countSources.GetValue(m.OriginalDefinition, def =>
        {
            var none = new List<ISymbol>();
            if (def.MethodKind is not (MethodKind.Ordinary or MethodKind.PropertyGet) || def.IsAbstract || def.IsVirtual || def.IsOverride || def.IsExtern || def.IsAsync ||
                def.IsGenericMethod || def.ContainingType.IsGenericType || def.Parameters.Any(p => p.RefKind != RefKind.None) || !Listed(def.ReturnType) ||
                (def.AssociatedSymbol ?? def).DeclaringSyntaxReferences.Length != 1)
            {
                return none;
            }
            var body = (def.AssociatedSymbol ?? def).DeclaringSyntaxReferences[0].GetSyntax() switch
            {
                PropertyDeclarationSyntax p => p.ExpressionBody?.Expression ?? p.AccessorList?.Accessors.FirstOrDefault(a => a.Keyword.Text == "get")?.ExpressionBody?.Expression,
                MethodDeclarationSyntax d => d.ExpressionBody?.Expression,
                _ => null,
            };
            if (body == null || KernelTypes.Compilation == null)
            {
                return none;
            }
            var model = CsVerify.Analyzers.Compilations.ModelOf(KernelTypes.Compilation, body.SyntaxTree);
            return body.DescendantNodesAndSelf().OfType<SimpleNameSyntax>()
                // (a field of this: named alone, or this.f)
                .Where(n => !(n.Parent is MemberAccessExpressionSyntax ma && ma.Name == n && !(ma.Expression is ThisExpressionSyntax)))
                .Select(n => model.GetSymbolInfo(n).Symbol?.OriginalDefinition)
                .Where(s => s is IParameterSymbol p && SymbolEqualityComparer.Default.Equals(p.ContainingSymbol, def) && Listed(p.Type) ||
                            (s is IFieldSymbol || s is IPropertySymbol) && !s.IsStatic && IsField(s) && SymbolEqualityComparer.Default.Equals(s.ContainingType, def.ContainingType) && Listed(FieldType(s)))
                .Distinct(SymbolEqualityComparer.Default).ToList();
        });

        private static Fact CountKey(IMethodSymbol m, ISymbol source) => new Fact(m, "count:" + source.Name);

        /// <summary>The result has as many elements as the collection, where that isn't null.</summary>
        private KExpr SameCount(KExpr result, ITypeSymbol resultType, KExpr source, ITypeSymbol sourceType) =>
            Implies(NotNull(source), AndAlso(NotNull(result), Eq(CountOf(result, resultType), CountOf(source, sourceType))));

        /// <summary>At the return of such a member: of each collection it names, the candidate that its result has as many elements.</summary>
        private void CountCandidates(IOperation returned)
        {
            if (_m == null || _contract.IsPure || _contract.Ensures.Count > 0)
            {
                return;
            }
            foreach (var s in CountSources(_m))
            {
                KExpr source = s is IParameterSymbol p ? new KVar(Local(p)) : new KField { Field = s, Instance = new KVar("this"), OnThis = true, At = returned.Syntax };
                var check = KCheck.Of(SameCount(new KVar("result"), _m.ReturnType, source, s is IParameterSymbol sp ? sp.Type : FieldType(s)),
                    Checks.Candidate, returned.Syntax, "a computed list's inferred count");
                check.Key = CountKey(_m, s);
                Emit(check);
            }
        }

        /// <summary>After a call of such a member: its result has as many elements as each collection whose candidate holds.</summary>
        private void CountFacts(IMethodSymbol callee, KExpr receiver, bool onThis, KExpr[] args, string result, SyntaxNode at)
        {
            if (result == null || _awaiting || _contractOf?.Invoke(callee) is not Contract c || c.IsPure || c.Ensures.Count > 0)
            {
                return;
            }
            foreach (var s in CountSources(callee))
            {
                KExpr source = s is IParameterSymbol p ? (p.Ordinal < args.Length ? args[p.Ordinal] : null)
                    : receiver == null ? null : new KField { Field = s, Instance = receiver, OnThis = onThis, NoNull = true, At = at };
                if (source == null)
                {
                    continue;
                }
                Emit(new KFactUse
                {
                    Cond = SameCount(new KVar(result), callee.OriginalDefinition.ReturnType, source, s is IParameterSymbol sp ? sp.Type : FieldType(s)),
                    Key = CountKey(callee, s),
                    At = at,
                });
            }
        }

        // ------------------------------------------------------------------ what a returned list interface is

        private static readonly System.Runtime.CompilerServices.ConditionalWeakTable<IMethodSymbol, string> _returnedKind =
            new System.Runtime.CompilerServices.ConditionalWeakTable<IMethodSymbol, string>();

        /// <summary>
        /// A member that returns a list through an interface (public IReadOnlyList&lt;Part&gt; Parts => parts): what each
        /// expression it returns is by its type, an array ("$arr") or a modeled collection ("$coll"), where they are all
        /// one; else null. What a collection behind an interface is goes with it where it is converted, in the member:
        /// that its result is one is a candidate postcondition, as a computed list's count is, so that a caller reads
        /// the list, not a collection it knows nothing of.
        /// </summary>
        private static string ReturnedKind(IMethodSymbol m) => _returnedKind.GetValue(m.OriginalDefinition, def =>
        {
            if (def.MethodKind is not (MethodKind.Ordinary or MethodKind.PropertyGet) || def.IsAbstract || def.IsVirtual || def.IsOverride || def.IsExtern || def.IsAsync ||
                !IsCollectionInterface(def.ReturnType) || (def.AssociatedSymbol ?? def).DeclaringSyntaxReferences.Length != 1 || KernelTypes.Compilation == null)
            {
                return null;
            }
            var decl = (def.AssociatedSymbol ?? def).DeclaringSyntaxReferences[0].GetSyntax();
            var getter = (decl as PropertyDeclarationSyntax)?.AccessorList?.Accessors.FirstOrDefault(a => a.Keyword.Text == "get");
            SyntaxNode body = decl switch
            {
                PropertyDeclarationSyntax p => p.ExpressionBody?.Expression ?? getter?.ExpressionBody?.Expression ?? (SyntaxNode)getter?.Body,
                MethodDeclarationSyntax d => d.ExpressionBody?.Expression ?? (SyntaxNode)d.Body,
                _ => null,
            };
            if (body == null)
            {
                return null;
            }
            var returned = body is ExpressionSyntax one ? new List<ExpressionSyntax> { one }
                : body.DescendantNodes(n => !(n is AnonymousFunctionExpressionSyntax || n is LocalFunctionStatementSyntax)).OfType<ReturnStatementSyntax>().Select(r => r.Expression).ToList();
            var model = CsVerify.Analyzers.Compilations.ModelOf(KernelTypes.Compilation, body.SyntaxTree);
            var kinds = returned.Select(e => e == null ? null : model.GetTypeInfo(e).Type is ITypeSymbol t ? (IsArray(t) ? "$arr" : IsCollection(t) ? "$coll" : null) : null).Distinct().ToList();
            return kinds.Count == 1 ? kinds[0] : null;
        });

        private static Fact KindKey(IMethodSymbol m) => new Fact(m, "is:" + ReturnedKind(m));

        /// <summary>At a return of such a member: the candidate that its result is what its type said where it was converted.</summary>
        private void KindCandidate(IOperation returned)
        {
            if (_m == null || ReturnedKind(_m) is not string kind)
            {
                return;
            }
            var check = KCheck.Of(OrElse(IsNull(new KVar("result")), new KOp(kind, new KVar("result"))), Checks.Candidate, returned.Syntax, "what a returned list is");
            check.Key = KindKey(_m);
            Emit(check);
        }

        /// <summary>After a call of such a member: its result is an array, or a modeled collection, while the candidate holds.</summary>
        private void KindFact(IMethodSymbol callee, string result, SyntaxNode at)
        {
            if (result == null || _awaiting || ReturnedKind(callee) is not string kind)
            {
                return;
            }
            Emit(new KFactUse
            {
                Cond = OrElse(IsNull(new KVar(result)), new KOp(kind, new KVar(result))),
                Key = KindKey(callee),
                At = at,
            });
        }

        // ------------------------------------------------------------------ a generic method's result

        /// <summary>
        /// A method that gives a type parameter's value may give a default(T), which its caller's type argument may say
        /// it isn't: so nothing is known of it by its type. That each return gives what the type argument says (one of
        /// its arguments, a collection's element) is a candidate postcondition.
        /// </summary>
        private static bool GivesOfParameter(IMethodSymbol m) =>
            m.OriginalDefinition is { MethodKind: MethodKind.Ordinary or MethodKind.PropertyGet, IsAbstract: false, IsVirtual: false, IsOverride: false, IsExtern: false, IsAsync: false, ReturnType: ITypeParameterSymbol } def &&
            (def.AssociatedSymbol ?? def).DeclaringSyntaxReferences.Length == 1 && MathTypes.SaysHeld(def.ReturnType);

        private static Fact HeldKey(IMethodSymbol m) => new Fact(m, "held");

        private void HeldCandidate(IOperation returned)
        {
            if (_m == null || !GivesOfParameter(_m) || _p.Ghost || _contract.IsPure)
            {
                return;
            }
            var check = KCheck.Of(Held(new KVar("result"), _m.OriginalDefinition.ReturnType), Checks.Candidate, returned.Syntax, "a generic method's result");
            check.Key = HeldKey(_m);
            Emit(check);
        }

        private void HeldFact(IMethodSymbol callee, IMethodSymbol constructed, string result, SyntaxNode at)
        {
            if (result == null || _awaiting || !GivesOfParameter(callee) || _contractOf?.Invoke(callee) is not Contract { IsPure: false } || !MathTypes.SaysHeld(Returns(constructed)))
            {
                return;
            }
            Emit(new KFactUse
            {
                Cond = Held(Unbox(new KVar(result), Returns(callee), Returns(constructed)), Returns(constructed)),
                Key = HeldKey(callee),
                At = at,
            });
        }

        // ------------------------------------------------------------------ what a returned array holds

        /// <summary>
        /// A member that returns an array whose elements' type isn't nullable: new string[n] is one too, so a caller
        /// knows nothing of its elements by their type. That none is null where it returns is a candidate postcondition.
        /// The element type; null for any other member.
        /// </summary>
        private static ITypeSymbol FilledResult(IMethodSymbol m) =>
            m.OriginalDefinition is { MethodKind: MethodKind.Ordinary or MethodKind.PropertyGet, IsAbstract: false, IsVirtual: false, IsOverride: false, IsExtern: false, IsAsync: false, ReturnType: IArrayTypeSymbol { Rank: 1 } array } def &&
            (def.AssociatedSymbol ?? def).DeclaringSyntaxReferences.Length == 1 && IsArray(array) && MathTypes.SaysHeld(array.ElementType) && !HasTypeParameter(array.ElementType) ? array.ElementType : null;

        private static bool HasTypeParameter(ITypeSymbol t) =>
            t is ITypeParameterSymbol || t is IArrayTypeSymbol a && HasTypeParameter(a.ElementType) || t is INamedTypeSymbol n && n.TypeArguments.Any(HasTypeParameter);

        private static Fact FilledKey(IMethodSymbol m) => new Fact(m, "filled");

        private KExpr NoneIsNull(KExpr array, ITypeSymbol type, ITypeSymbol element)
        {
            var i = Atom();
            return OrElse(IsNull(array), Over(KLit.Zero, Length(array), i, KernelTerms.Of(MathTypes.Held(MathTerms.Math(FromItem(Sel(Elements(type), array, i), element)), element))));
        }

        private void FilledCandidate(IOperation returned)
        {
            if (_m == null || FilledResult(_m) is not ITypeSymbol element || _p.Ghost || _contract.IsPure)
            {
                return;
            }
            var check = KCheck.Of(NoneIsNull(new KVar("result"), _m.OriginalDefinition.ReturnType, element), Checks.Candidate, returned.Syntax, "what a returned array holds");
            check.Key = FilledKey(_m);
            Emit(check);
        }

        private void FilledFact(IMethodSymbol callee, string result, SyntaxNode at)
        {
            if (result == null || _awaiting || FilledResult(callee) is not ITypeSymbol element || _contractOf?.Invoke(callee) is not Contract { IsPure: false })
            {
                return;
            }
            Emit(new KFactUse { Cond = NoneIsNull(new KVar(result), callee.OriginalDefinition.ReturnType, element), Key = FilledKey(callee), At = at });
        }

        /// <summary>The query parameter of this method a query reads, through operators that keep, drop or map its rows one to one; else null.</summary>
        private IParameterSymbol GivenRows(IOperation op)
        {
            for (int depth = 0; depth < 64 && op != null; depth++)
            {
                op = Unconverted(op);
                switch (op)
                {
                    case IParameterReferenceOperation p when IsQueryHandle(p.Type) && SymbolEqualityComparer.Default.Equals(p.Parameter.ContainingSymbol, _m) && !_assigned.ContainsKey(p.Parameter):
                        return p.Parameter;
                    case ILocalReferenceOperation l when Initializer(l) is IOperation init:
                        op = init;
                        continue;
                    case IFlowCaptureReferenceOperation c when _captured.TryGetValue(c.Id, out var cv):
                        op = cv;
                        continue;
                    case IInvocationOperation c when (IsQueryableMethod(c.TargetMethod) || IsEfMethod(c.TargetMethod)) && c.Arguments.Length > 0 &&
                                                     c.TargetMethod.Name is "Where" or "OrderBy" or "OrderByDescending" or "ThenBy" or "ThenByDescending" or "Select" or "Distinct" or "Skip" or "Take" or
                                                         "AsNoTracking" or "AsNoTrackingWithIdentityResolution" or "AsTracking" or "Include" or "ThenInclude" or "AsSplitQuery" or "AsSingleQuery" or
                                                         "IgnoreQueryFilters" or "IgnoreAutoIncludes" or "TagWith" or "TagWithCallSite":
                        op = c.Arguments.OrderBy(a => a.Parameter.Ordinal).First().Value;
                        continue;
                    default:
                        return null;
                }
            }
            return null;
        }
    }
}
