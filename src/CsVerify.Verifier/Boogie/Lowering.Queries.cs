using System;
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
    /// LINQ, read from its definitions. Each System.Linq.Enumerable member is defined by a [Comprehensions] method of
    /// the Spec library (Bcl/Linq.cs), written with CsVerify.Q: For, If and Yield, over Range, Count and At. A call is
    /// read by running its definition here on what the call was given: the definition's body is lowered as a term,
    /// with Q's operations building a comprehension (Qry), the program's lambdas applied where the definition calls
    /// them, and the definition's Spec.Requires checked where the call is. A comprehension is put into normal form
    /// (for-yield, for-if, for-for) and compiled onto the sequences' primitives: a map, a filter.
    ///
    /// What an operator does is what its definition says, here and where the definitions are run against LINQ
    /// (QueryConformanceTests). This file knows Q's constructs, and no operator by name.
    /// </summary>
    internal sealed partial class Lowering
    {
        /// <summary>A comprehension, as a definition gives it: compiled (once) into a sequence when it is read.</summary>
        private abstract class Qry
        {
            public ITypeSymbol ElementType;
            public LSeq Compiled;
        }

        /// <summary>A sequence of its own: a source the program gave, a range.</summary>
        private sealed class QSeq : Qry
        {
            public Func<LSeq> Make;
            /// <summary>A value of each element of a comprehension (a lambda's list of it): made anew at each, never kept.</summary>
            public bool OfEach;
        }

        /// <summary>For each element of the source, in order: the body's comprehension for it.</summary>
        private sealed class QFor : Qry
        {
            public Qry Source;
            public Func<KExpr, Qry> Body;
        }

        /// <summary>The comprehension where the condition holds, else nothing.</summary>
        private sealed class QIf : Qry
        {
            public KExpr Condition;
            public Qry Then;
        }

        private sealed class QYield : Qry
        {
            public KExpr Value;
        }

        private sealed class QEmpty : Qry
        {
        }

        /// <summary>A stable sort of the source by the program's keys, the first the most significant.</summary>
        private sealed class QSort : Qry
        {
            public Qry Source;
            public List<((IOperation, IParameterSymbol, IParameterSymbol) key, ITypeSymbol type, bool down)> Keys;
        }

        /// <summary>Where a definition runs: its type parameters as the call has them, the call, the member's name.</summary>
        private sealed class DefinitionRun
        {
            public Dictionary<ITypeSymbol, ITypeSymbol> Types = new Dictionary<ITypeSymbol, ITypeSymbol>(SymbolEqualityComparer.Default);
            public SyntaxNode At;
            public string Member;
        }

        /// <summary>What a definition's names stand for where one of its lambdas is read later: its parameters and its locals.</summary>
        private sealed class DefinitionEnv
        {
            public Dictionary<IParameterSymbol, KExpr> Params;
            public Dictionary<ILocalSymbol, KExpr> Locals;
            public DefinitionRun Run;
        }

        private Stack<DefinitionRun> _defining = new Stack<DefinitionRun>();

        /// <summary>
        /// The program's code read in the middle of a definition's run (a lambda it was given, applied; a source it was
        /// given, read): the program's, not the definition's, so no definition is being read while it is.
        /// </summary>
        private T OfProgram<T>(Func<T> read)
        {
            var running = _defining;
            _defining = new Stack<DefinitionRun>();
            try
            {
                return read();
            }
            finally
            {
                _defining = running;
            }
        }

        /// <summary>The comprehensions and the program's lambdas a definition's terms stand for, by the term's name.</summary>
        private readonly Dictionary<string, Qry> _queryTerms = new Dictionary<string, Qry>();
        private readonly Dictionary<string, (IOperation body, IParameterSymbol p1, IParameterSymbol p2)> _lambdaTerms =
            new Dictionary<string, (IOperation, IParameterSymbol, IParameterSymbol)>();
        private int _queryIds;

        /// <summary>Which elements of a comprehension are the first of their value (Q.Unseen), once for each comprehension.</summary>
        private readonly Dictionary<Qry, KAbs> _unseen = new Dictionary<Qry, KAbs>();

        /// <summary>Q's constructs this reads: the comprehension's, and a sequence's count and elements.</summary>
        private static readonly HashSet<string> Constructs = new HashSet<string> { "For", "If", "Yield", "Empty", "Range", "Count", "At", "Sort", "ThenSort", "Fold", "Scan", "Unseen" };

        [ThreadStatic] private static Dictionary<IMethodSymbol, bool> _readable;

        private static bool IsQ(ITypeSymbol t) => SpecSymbols.IsCsVerifyType(t, "Q");

        private static bool IsDefinitions(ITypeSymbol t) => t != null && SpecSymbols.HasAttribute(t, "ComprehensionsAttribute");

        [ThreadStatic] private static Dictionary<IMethodSymbol, bool> _comprehension;

        /// <summary>
        /// What defines a member as a comprehension: its [Comprehensions] definition (LINQ's, Bcl/Linq.cs; a library's,
        /// by the program's), or itself, a method of the program's whose body is one. Null: a method called by its contract.
        /// </summary>
        public static IMethodSymbol DefinitionOf(IMethodSymbol m)
        {
            if (m == null)
            {
                return null;
            }
            if (KernelTypes.QueryOf?.Invoke(m) is IMethodSymbol definition)
            {
                return definition;
            }
            var own = (m.ReducedFrom ?? m).OriginalDefinition;
            // (a definition another one calls: itself)
            return IsDefinitions(own.ContainingType) && SpecSymbols.IsContractsClass(own.ContainingType) || IsComprehension(own) ? own : null;
        }

        /// <summary>
        /// A method of the program's that is its own definition, as a function is in Dafny: static, its body a
        /// comprehension this reads (of Q's constructs, or in a [Comprehensions] class), read where it is called, the
        /// lambdas it is given checked on what it applies them to there. It promises nothing by Spec.Ensures: what
        /// it gives is what its body gives.
        /// </summary>
        public static bool IsComprehension(IMethodSymbol m)
        {
            if (m == null || !m.IsStatic || m.MethodKind != MethodKind.Ordinary || m.DeclaringSyntaxReferences.Length != 1 || m.ReturnsVoid ||
                IsQ(m.ContainingType) || SpecSymbols.IsContractsClass(m.ContainingType))
            {
                return false;
            }
            _comprehension ??= new Dictionary<IMethodSymbol, bool>(SymbolEqualityComparer.Default);
            if (_comprehension.TryGetValue(m, out bool known))
            {
                return known;
            }
            _comprehension[m] = false;
            var body = BodyOf(m);
            bool marked = IsDefinitions(m.ContainingType) ||
                          body != null && body.Descendants().OfType<IInvocationOperation>().Any(i => IsQ(i.TargetMethod.ContainingType));
            return _comprehension[m] = marked &&
                !body.Operations.Any(s => s is IExpressionStatementOperation { Operation: IInvocationOperation { TargetMethod: { Name: "Ensures" } e } } && SpecSymbols.IsSpecClass(e.ContainingType)) &&
                Readable(m);
        }

        private static IBlockOperation BodyOf(IMethodSymbol definition) =>
            definition.DeclaringSyntaxReferences.Length == 1 && definition.DeclaringSyntaxReferences[0].GetSyntax() is MethodDeclarationSyntax decl &&
            KernelTypes.Compilation?.ModelOf(decl.SyntaxTree).GetOperation(decl) is IMethodBodyOperation body ? body.ExpressionBody ?? body.BlockBody : null;

        /// <summary>
        /// Is a definition one this reads: its statements Spec.Requires, locals and one return; what it calls Q's
        /// constructs (above), other such definitions, the lambdas it is given, and integer Min and Max; a lambda of its
        /// own only a For's body, with no For in it (one comprehension for each element is not read yet).
        /// </summary>
        private static bool Readable(IMethodSymbol definition)
        {
            _readable ??= new Dictionary<IMethodSymbol, bool>(SymbolEqualityComparer.Default);
            if (_readable.TryGetValue(definition, out bool known))
            {
                return known;
            }
            // (taken to be, while it is read: a definition that reads itself is refused below, not here)
            _readable[definition] = false;
            var block = BodyOf(definition);
            // (its last statement its value, or a throw: a definition that says only where the member throws, its value the library's)
            bool ok = block != null && block.Operations.Length > 0 && (block.Operations[^1] is IReturnOperation { ReturnedValue: not null } || IsThrow(block.Operations[^1])) &&
                      block.Operations.Take(block.Operations.Length - 1).All(s =>
                          s is IExpressionStatementOperation { Operation: IInvocationOperation { TargetMethod: { Name: "Requires" or "Ensures" } rm } } && SpecSymbols.IsSpecClass(rm.ContainingType) ||
                          s is IVariableDeclarationGroupOperation { Declarations: [{ Declarators: [var d] } g] } && (d.Initializer ?? g.Initializer) != null);
            foreach (var op in ok ? block.Descendants() : Enumerable.Empty<IOperation>())
            {
                switch (op)
                {
                    // (a fold's accumulator: an integer, or a type parameter of the definition, which the call says)
                    case IInvocationOperation { TargetMethod: { Name: "Fold" or "Scan" } m } when IsQ(m.ContainingType):
                        ok &= Folded(m.TypeArguments[1]) || m.TypeArguments[1] is ITypeParameterSymbol a && SymbolEqualityComparer.Default.Equals(a.ContainingSymbol, definition);
                        break;
                    case IInvocationOperation { TargetMethod: var m } when IsQ(m.ContainingType):
                        ok &= Constructs.Contains(m.Name);
                        break;
                    // (another definition: one this reads, whose folds don't wait for a call's type arguments)
                    case IInvocationOperation { TargetMethod: var m } when m.MethodKind != MethodKind.DelegateInvoke && !SpecSymbols.IsSpecClass(m.ContainingType) && DefinitionOf(m) is IMethodSymbol other:
                        ok &= Readable(other) && !GenericFolds(other).Any();
                        break;
                    // (a quantifier under a comprehension's bound element, a left join's "no inner element matches": read
                    // exactly, but the solver doesn't count through it; the tailored reading of Lowering.Linq stays for those)
                    case IInvocationOperation { TargetMethod: { Name: "Forall" or "Exists" } m } when SpecSymbols.IsSpecClass(m.ContainingType) && UnderLambda(op):
                        ok = false;
                        break;
                    case IInvocationOperation { TargetMethod: var m }:
                        // (a lambda the definition was given, applied to values: not to a comprehension, which a lambda reads as a group)
                        ok &= m.MethodKind == MethodKind.DelegateInvoke && !((IInvocationOperation)op).Arguments.Any(a => a.Value.Type is INamedTypeSymbol { Name: "IEnumerable" }) ||
                              SpecSymbols.IsSpecClass(m.ContainingType) && m.Name is "Requires" or "Ensures" or "Forall" or "Exists" or "Equal" ||
                              SpecSymbols.IsCsVerifyType(m.ContainingType, "Ghost") && m.Name == "Of" ||
                              m.ContainingType?.ToDisplayString() == "System.Math" && m.Name is "Min" or "Max" ||
                              m.ContainingType?.SpecialType is SpecialType.System_Double or SpecialType.System_Single && m.Name == "IsNaN";
                        break;
                    // (an object of a type of its own: the definition's types aren't the call's there)
                    case IObjectCreationOperation or IAnonymousObjectCreationOperation:
                        ok = false;
                        break;
                    case IAnonymousFunctionOperation fn:
                    {
                        IOperation up = fn.Parent;
                        while (up is IDelegateCreationOperation or IConversionOperation)
                        {
                            up = up.Parent;
                        }
                        if (up is IArgumentOperation { Parent: IInvocationOperation { TargetMethod: { Name: "Ensures" or "Forall" or "Exists" } sm } } && SpecSymbols.IsSpecClass(sm.ContainingType))
                        {
                            break;
                        }
                        ok &= up is IArgumentOperation { Parent: IInvocationOperation { TargetMethod: var fm } } use && IsQ(fm.ContainingType) &&
                              (fm.Name == "For" && use.Parameter.Ordinal == 1 || fm.Name is "Fold" or "Scan" && use.Parameter.Ordinal == 2) &&
                              fn.Body.Operations is [IReturnOperation { ReturnedValue: not null }];
                        break;
                    }
                }
            }
            return _readable[definition] = ok;
        }

        /// <summary>Is the operation in a lambda that binds an element (not Spec.Ensures's, which names the definition's value)?</summary>
        private static bool UnderLambda(IOperation op)
        {
            for (var up = op.Parent; up != null; up = up.Parent)
            {
                if (up is IAnonymousFunctionOperation fn)
                {
                    IOperation use = fn.Parent;
                    while (use is IDelegateCreationOperation or IConversionOperation)
                    {
                        use = use.Parent;
                    }
                    if (!(use is IArgumentOperation { Parent: IInvocationOperation { TargetMethod: { Name: "Ensures" } e } } && SpecSymbols.IsSpecClass(e.ContainingType)))
                    {
                        return true;
                    }
                }
            }
            return false;
        }

        /// <summary>Is the operation in the lambda of a Spec.Forall or a Spec.Exists?</summary>
        private static bool Quantified(IOperation op)
        {
            for (var up = op.Parent; up != null; up = up.Parent)
            {
                if (up is IInvocationOperation { TargetMethod: { Name: "Forall" or "Exists" } m } && SpecSymbols.IsSpecClass(m.ContainingType))
                {
                    return true;
                }
            }
            return false;
        }

        /// <summary>A fold's accumulator this computes with: an integer, a bool, a float, a decimal.</summary>
        private static bool Folded(ITypeSymbol t) => IsIntegral(t) || t?.SpecialType == SpecialType.System_Boolean || IsFloating(t) || IsDecimal(t);

        /// <summary>A lambda that is a function of its arguments, a library's calls of values in it allowed (each a value of the element it is applied to).</summary>
        private (IOperation body, IParameterSymbol p1, IParameterSymbol p2)? QuietLambda(IOperation arg)
        {
            _quietCalls++;
            try
            {
                return PureLambda(arg);
            }
            finally
            {
                _quietCalls--;
            }
        }

        /// <summary>The type parameters of a definition that are a fold's accumulator in it.</summary>
        private static IEnumerable<ITypeParameterSymbol> GenericFolds(IMethodSymbol definition) =>
            (BodyOf(definition)?.Descendants() ?? Enumerable.Empty<IOperation>()).OfType<IInvocationOperation>()
                .Where(i => i.TargetMethod.Name is "Fold" or "Scan" && IsQ(i.TargetMethod.ContainingType)).Select(i => i.TargetMethod.TypeArguments[1]).OfType<ITypeParameterSymbol>();

        /// <summary>
        /// A call of a member with a definition this reads, of LINQ to Objects: the sequence it gives (an LSeq) or its
        /// value (a KExpr), its definition run on the call's arguments. Null where there is none, or where an argument
        /// is one a definition isn't run on (a lambda that isn't a function of its arguments): the call is then read
        /// as it was before definitions were.
        /// </summary>
        private object ReadByDefinition(IInvocationOperation call, bool sequence)
        {
            var value = DefinitionValue(call, sequence);
            if (value is KVar q && _queryTerms.TryGetValue(q.Name, out var query))
            {
                var read = Compile(query, call.Syntax);
                return new LSeq
                {
                    Length = read.Length,
                    Elem = read.Elem,
                    Type = ElementOf(call.Type) is ITypeSymbol e && InSubset(e) ? e : read.Type,
                    Index = read.Index,
                };
            }
            return value;
        }

        /// <summary>A call of a member with a definition that isn't read by it: why, for the method that isn't verified.</summary>
        private string NotRead(IInvocationOperation call) =>
            $"a call of {call.TargetMethod.Name}, defined as a comprehension, that isn't read by its definition here" +
            (_inDatabase > 0 ? " (in a database query)" : _applying > 0 || _inBinder > 0 ? " (in a lambda)" :
             DefinitionOf(call.TargetMethod) is IMethodSymbol d && !Readable(d) ? " (its definition isn't one this reads)" : " (an argument isn't a sequence, a value, or a lambda that is a function of its arguments)");

        /// <summary>
        /// What a call's definition gives for it: a value, or a term that stands for its comprehension, not yet
        /// compiled (so that a member read of it reads the comprehension: ThenBy of an OrderBy, its sort). Null where
        /// the call isn't read by its definition.
        /// </summary>
        private KExpr DefinitionValue(IInvocationOperation call, bool sequence)
        {
            if (Environment.GetEnvironmentVariable("CSVERIFY_TRACE") == "q" && DefinitionOf(call.TargetMethod) is IMethodSymbol traced && !Readable(traced))
            {
                Console.Error.WriteLine($"[not read] {traced.Name}/{traced.Parameters.Length}: {call.Syntax}");
            }
            if (_inDatabase > 0 || _applying > 0 || _inBinder > 0 || _cfgBlock == null || DefinitionOf(call.TargetMethod) is not IMethodSymbol definition ||
                !Readable(definition) || sequence != definition.ReturnType is INamedTypeSymbol { Name: "IEnumerable" or "IOrderedEnumerable" })
            {
                return null;
            }
            // (a fold of an accumulator this doesn't compute with: a string, a float, a decimal)
            var constructed = call.TargetMethod.ReducedFrom ?? call.TargetMethod;
            var (formal, actual) = (TypeParameters(definition), TypeArguments(constructed));
            if (GenericFolds(definition).Any(a => formal.IndexOf(a) is var at && (at < 0 || at >= actual.Count || !Folded(actual[at]))))
            {
                return null;
            }
            var given = (call.Instance == null ? Enumerable.Empty<IOperation>() : new[] { call.Instance })
                .Concat(call.Arguments.OrderBy(a => a.Parameter.Ordinal).Where(a => a.ArgumentKind == ArgumentKind.Explicit).Select(a => a.Value)).ToList();
            if (given.Count != definition.Parameters.Length)
            {
                return null;
            }
            // (a sequence of groups: what a group is, its key and its elements, isn't read from definitions yet)
            if (given.Any(g => ElementOf(Unconverted(g).Type) is ITypeSymbol e && IsLinqGroup(e) || IsLinqGroup(Unconverted(g).Type)))
            {
                return null;
            }
            var lambdas = new Dictionary<int, (IOperation body, IParameterSymbol p1, IParameterSymbol p2)>();
            for (int k = 0; k < given.Count; k++)
            {
                if (definition.Parameters[k].Type.TypeKind != TypeKind.Delegate)
                {
                    continue;
                }
                // (a library's call of values in it is a value of each element, not known: of one parameter, the element)
                if (MadeSelector(given[k]) != null || QuietLambda(given[k]) is not { } lambda || lambda.p2 != null && HasQuietCalls(lambda.body, 0))
                {
                    return null;
                }
                lambdas[k] = lambda;
            }
            var values = new List<KExpr>();
            for (int k = 0; k < given.Count; k++)
            {
                var arg = given[k];
                var type = definition.Parameters[k].Type;
                if (lambdas.TryGetValue(k, out var lambda))
                {
                    var name = "lam$" + _queryIds++;
                    _lambdaTerms[name] = lambda;
                    values.Add(new KVar(name));
                }
                else if (type is IArrayTypeSymbol || type is INamedTypeSymbol { Arity: 1 } && type.SpecialType != SpecialType.System_Nullable_T && !Scalar(type))
                {
                    // (a call that is read by its definition too: its comprehension; any other source, its sequence)
                    var source = Unconverted(arg);
                    while (source is IFlowCaptureReferenceOperation c && _captured.TryGetValue(c.Id, out var kept) && !_branched.Contains(c.Id))
                    {
                        source = Unconverted(kept);
                    }
                    values.Add(source is IInvocationOperation inner && DefinitionValue(inner, sequence: true) is KExpr composed
                        ? composed
                        : QueryTerm(new QSeq { Make = () => Sequence(arg), ElementType = ElementOf(Unconverted(arg).Type) }));
                }
                else
                {
                    values.Add(Expr(arg));
                }
            }
            if (Environment.GetEnvironmentVariable("CSVERIFY_TRACE") == "q")
            {
                Console.Error.WriteLine($"[definition] {definition.Name}/{definition.Parameters.Length}: {call.Syntax}");
            }
            // (a library's call in a lambda may throw, where the elements are read)
            if (lambdas.Values.Any(l => HasQuietCalls(l.body, 0)))
            {
                MayThrow();
            }
            // (a sort continued: of a sort this read, or the call is the old case's)
            if (BodyOf(definition).Descendants().OfType<IInvocationOperation>().Any(i => i.TargetMethod.Name == "ThenSort" && IsQ(i.TargetMethod.ContainingType)) &&
                !(values[0] is KVar first && _queryTerms.TryGetValue(first.Name, out var sorted) && sorted is QSort))
            {
                return null;
            }
            return RunDefinition(definition, values, call.TargetMethod.ReducedFrom ?? call.TargetMethod, call.Syntax, called: true);
        }

        /// <summary>
        /// A definition, run on these values (a comprehension's and a lambda's each a term that stands for it): its
        /// Spec.Requires checked where the call is, its locals bound, its value.
        /// </summary>
        private KExpr RunDefinition(IMethodSymbol definition, IReadOnlyList<KExpr> values, IMethodSymbol constructed, SyntaxNode at, bool called = false)
        {
            var block = BodyOf(definition) ?? throw new NotTranslated("LINQ's " + definition.Name + ": its definition");
            // (one the program calls is its own run; one a definition calls is part of that definition's)
            var outer = called || _defining.Count == 0 ? null : _defining.Peek();
            var run = new DefinitionRun { At = outer?.At ?? at, Member = outer?.Member ?? definition.Name };
            var (formal, given) = (TypeParameters(definition), TypeArguments(constructed));
            for (int k = 0; k < formal.Count && k < given.Count; k++)
            {
                run.Types[formal[k]] = outer == null ? given[k] : Resolve(given[k]);
            }
            var env = new DefinitionEnv
            {
                Params = definition.Parameters.Select((p, k) => (p, v: values[k])).ToDictionary(x => x.p, x => x.v, (IEqualityComparer<IParameterSymbol>)SymbolEqualityComparer.Default),
                Locals = new Dictionary<ILocalSymbol, KExpr>(SymbolEqualityComparer.Default),
                Run = run,
            };
            return InDefinition(env, () =>
            {
                // (what the definition says of its value, Spec.Ensures: so, where the value is)
                var promised = new List<IAnonymousFunctionOperation>();
                foreach (var s in block.Operations)
                {
                    switch (s)
                    {
                        case IExpressionStatementOperation { Operation: IInvocationOperation { TargetMethod.Name: "Ensures" } ensures }:
                            if (Unconverted(ensures.Arguments[0].Value) is IDelegateCreationOperation { Target: IAnonymousFunctionOperation { Body.Operations: [IReturnOperation { ReturnedValue: not null }] } of })
                            {
                                promised.Add(of);
                            }
                            break;
                        case IExpressionStatementOperation { Operation: IInvocationOperation requires }:
                        {
                            var said = requires.Arguments[0].Value;
                            _showing++;
                            try
                            {
                                CheckPrecondition(Spec(said, null), said.Syntax.ToString(), run.At, run.Member);
                            }
                            finally
                            {
                                _showing--;
                            }
                            break;
                        }
                        case IVariableDeclarationGroupOperation { Declarations: [{ Declarators: [var d] } g] }:
                            _bound[d.Symbol] = Spec((d.Initializer ?? g.Initializer).Value, null);
                            break;
                        case IReturnOperation { ReturnedValue: { } result }:
                        {
                            var value = Spec(result, null);
                            foreach (var said in promised)
                            {
                                _boundParams[said.Symbol.Parameters[0]] = value;
                                LinqFact(Spec(((IReturnOperation)said.Body.Operations[0]).ReturnedValue, null), run.At);
                            }
                            return value;
                        }
                    }
                }
                // (a definition that ends in a throw says where the member throws, and of its value only what it ensures:
                // a value of the library's, of the call's type, not null)
                if (IsThrow(block.Operations[^1]) && promised.Count == 0)
                {
                    return Unspecified;
                }
                if (IsThrow(block.Operations[^1]) && Resolve(definition.ReturnType) is ITypeSymbol given && InSubset(given))
                {
                    var unknown = new KVar(Declare("t$" + _temps++, given));
                    Emit(KHavoc.Of(unknown.Name));
                    if (IsNullable(given))
                    {
                        ShapeFact(NotNull(unknown), run.At);
                    }
                    foreach (var said in promised)
                    {
                        _boundParams[said.Symbol.Parameters[0]] = unknown;
                        LinqFact(Spec(((IReturnOperation)said.Body.Operations[0]).ReturnedValue, null), run.At);
                    }
                    return unknown;
                }
                throw new NotTranslated("LINQ's " + definition.Name + ": a definition without a value");
            });
        }

        /// <summary>
        /// What a definition gives that says where its member throws and nothing of its value (ToHashSet's, ToDictionary's:
        /// "the set itself is a library value"): the value is the kernel's own construction of it, where it has one.
        /// </summary>
        private static readonly KVar Unspecified = new KVar("$unspecified");

        /// <summary>A value a definition gave, or, where it gave none, some value of the type (not null).</summary>
        private KExpr DefinedValue(KExpr defined, ITypeSymbol type, SyntaxNode at)
        {
            if (!ReferenceEquals(defined, Unspecified))
            {
                return LinqValue(defined, type, at);
            }
            var unknown = new KVar(Declare("t$" + _temps++, type));
            Emit(KHavoc.Of(unknown.Name));
            if (IsNullable(type))
            {
                ShapeFact(NotNull(unknown), at);
            }
            return unknown;
        }

        private static bool IsThrow(IOperation statement) => statement is IThrowOperation || statement is IExpressionStatementOperation { Operation: IThrowOperation };

        /// <summary>
        /// The type arguments a definition's type parameters stand for at a call: its class's, for a member of a generic
        /// class (List&lt;T&gt;.Find, defined by Find&lt;T&gt;), then the member's own.
        /// </summary>
        private static IReadOnlyList<ITypeSymbol> TypeArguments(IMethodSymbol constructed) =>
            (constructed.ContainingType?.TypeArguments ?? System.Collections.Immutable.ImmutableArray<ITypeSymbol>.Empty).Concat(constructed.TypeArguments).ToList();

        /// <summary>A definition's type parameters, in that order: its class's (ListQueries&lt;T&gt;), then its own.</summary>
        private static List<ITypeSymbol> TypeParameters(IMethodSymbol definition) =>
            definition.ContainingType.TypeParameters.Concat<ITypeSymbol>(definition.TypeParameters).ToList();

        /// <summary>The definition's names as they are now: for a lambda of its own, read where the comprehension is compiled.</summary>
        private DefinitionEnv Captured() => new DefinitionEnv
        {
            Params = new Dictionary<IParameterSymbol, KExpr>(_boundParams, SymbolEqualityComparer.Default),
            Locals = new Dictionary<ILocalSymbol, KExpr>(_bound, SymbolEqualityComparer.Default),
            Run = _defining.Peek(),
        };

        /// <summary>Reads a definition's code with its names bound; the names bound before are back after.</summary>
        private T InDefinition<T>(DefinitionEnv env, Func<T> read)
        {
            var (ps, ls) = (new Dictionary<IParameterSymbol, KExpr>(_boundParams, SymbolEqualityComparer.Default), new Dictionary<ILocalSymbol, KExpr>(_bound, SymbolEqualityComparer.Default));
            foreach (var (p, v) in env.Params)
            {
                _boundParams[p] = v;
            }
            foreach (var (l, v) in env.Locals)
            {
                _bound[l] = v;
            }
            _defining.Push(env.Run);
            try
            {
                return read();
            }
            finally
            {
                _defining.Pop();
                _boundParams.Clear();
                foreach (var (p, v) in ps)
                {
                    _boundParams[p] = v;
                }
                _bound.Clear();
                foreach (var (l, v) in ls)
                {
                    _bound[l] = v;
                }
            }
        }

        /// <summary>A type of a definition's, as the call has it: its type parameters the call's type arguments.</summary>
        private ITypeSymbol Resolve(ITypeSymbol t)
        {
            if (t == null || _defining.Count == 0)
            {
                return t;
            }
            var types = _defining.Peek().Types;
            if (types.TryGetValue(t, out var actual))
            {
                return actual;
            }
            if (t is INamedTypeSymbol { IsGenericType: true } n && n.TypeArguments.Any(a => !SymbolEqualityComparer.Default.Equals(a, Resolve(a))))
            {
                return n.OriginalDefinition.Construct(n.TypeArguments.Select(Resolve).ToArray());
            }
            return t;
        }

        private KExpr QueryTerm(Qry q)
        {
            var name = "qry$" + _queryIds++;
            _queryTerms[name] = q;
            return new KVar(name);
        }

        private Qry QryOf(KExpr term) =>
            term is KVar v && _queryTerms.TryGetValue(v.Name, out var q) ? q
            // (a lambda's value that is an array or a List: its elements)
            : _sequenceTerms.TryGetValue(term, out var type) ? new QSeq { Make = () => Inner(term, type), OfEach = true, ElementType = ElementOf(type) }
            : throw new NotTranslated("LINQ: a sequence a definition doesn't give");

        /// <summary>The lambdas' values that are sequences (an array's, a List's), each with its type: read where a comprehension is over one.</summary>
        private readonly Dictionary<KExpr, ITypeSymbol> _sequenceTerms = new Dictionary<KExpr, ITypeSymbol>(ReferenceEqualityComparer.Instance);

        /// <summary>
        /// Inside a definition: one of the lambdas it was given, applied; another member's definition, run here; one of
        /// Q's constructs. Null for any other call.
        /// </summary>
        /// <summary>
        /// What a definition's run has read already: a comprehension or a definition's call, by how it is written and
        /// what its names are bound to. A definition says the same comprehension more than once (FindIndex counts it,
        /// then takes its first; First requires one of a filter, then gives it), and it is one: read once, so that
        /// what is known of it where it is counted is known where its element is taken.
        /// </summary>
        /// <summary>A definition's Spec.Requires is being read: what it says is to be shown where the call is.</summary>
        private int _showing;

        private readonly Dictionary<(DefinitionRun run, string written, string bound), KExpr> _readOnce = new Dictionary<(DefinitionRun, string, string), KExpr>();

        private KExpr DefinitionOperation(IInvocationOperation inv, IParameterSymbol result)
        {
            var target = inv.TargetMethod;
            // (not while a lambda's applications are being checked at an element of their own: that reading is no one's but its own)
            if (_checking > 0 || _defining.Count == 0 || target.MethodKind == MethodKind.DelegateInvoke || SpecSymbols.IsSpecClass(target.ContainingType) ||
                !(IsQ(target.ContainingType) || DefinitionOf(target) != null))
            {
                return DefinitionOperationOnce(inv, result);
            }
            var names = inv.Descendants().Select(o => o switch
            {
                IParameterReferenceOperation p when _boundParams.TryGetValue(p.Parameter.OriginalDefinition, out var v) || _boundParams.TryGetValue(p.Parameter, out v) => (ISymbol)p.Parameter is var s ? (s, v) : default,
                ILocalReferenceOperation l when _bound.TryGetValue(l.Local, out var v) => (l.Local, v),
                _ => default((ISymbol, KExpr)),
            }).Where(x => x.Item1 != null).GroupBy(x => x.Item1.Name).OrderBy(g => g.Key, StringComparer.Ordinal)
                .Select(g => g.Key + "=" + System.Runtime.CompilerServices.RuntimeHelpers.GetHashCode(g.First().Item2));
            var key = (_defining.Peek(), inv.Syntax.ToString(), string.Join(",", names));
            if (_readOnce.TryGetValue(key, out var read))
            {
                return read;
            }
            var value = DefinitionOperationOnce(inv, result);
            if (value != null)
            {
                _readOnce[key] = value;
            }
            return value;
        }

        private KExpr DefinitionOperationOnce(IInvocationOperation inv, IParameterSymbol result)
        {
            var m = inv.TargetMethod;
            if (m.MethodKind == MethodKind.DelegateInvoke && inv.Instance != null && Unconverted(inv.Instance) is IParameterReferenceOperation given &&
                _boundParams.TryGetValue(given.Parameter.OriginalDefinition, out var bound) && bound is KVar name && _lambdaTerms.TryGetValue(name.Name, out var lambda))
            {
                var a = inv.Arguments.OrderBy(x => x.Parameter.Ordinal).Select(x => Spec(x.Value, result)).ToList();
                return ApplyGiven(lambda, a);
            }
            // (Spec.Equal(Ghost.Of(a), Ghost.Of(b)): the same value, as the type the call has for them compares its values)
            if (m.Name == "Equal" && SpecSymbols.IsSpecClass(m.ContainingType) && inv.Arguments.Length == 2 &&
                Unconverted(inv.Arguments[0].Value) is IInvocationOperation { TargetMethod.Name: "Of", Arguments: [var left] } &&
                Unconverted(inv.Arguments[1].Value) is IInvocationOperation { TargetMethod.Name: "Of", Arguments: [var right] })
            {
                return SameValue(Spec(left.Value, result), Spec(right.Value, result), Resolve(Unconverted(left.Value).Type));
            }
            // (Spec.Forall and Spec.Exists: a bound index too, of a range; the lambdas applied under it checked at an arbitrary one)
            if (m.Name is "Forall" or "Exists" && SpecSymbols.IsSpecClass(m.ContainingType) && inv.Arguments.Length == 3 &&
                Unconverted(inv.Arguments[2].Value) is IDelegateCreationOperation { Target: IAnonymousFunctionOperation { Body.Operations: [IReturnOperation { ReturnedValue: { } held }] } quantified })
            {
                var (from, to) = (Spec(inv.Arguments[0].Value, result), Spec(inv.Arguments[1].Value, result));
                var env = Captured();
                var each = OverBinder(from, to, i => InDefinition(env, () =>
                {
                    _boundParams[quantified.Symbol.Parameters[0]] = i;
                    return Spec(held, null);
                }), _defining.Peek().At);
                var j = Atom();
                return Over(from, to, j, each.At(j), forall: m.Name == "Forall");
            }
            if (!IsQ(m.ContainingType) && DefinitionOf(m) is IMethodSymbol other)
            {
                var values = other.Parameters.Select(p => Spec(inv.Arguments.First(a => a.Parameter.Ordinal == p.Ordinal).Value, result)).ToList();
                return RunDefinition(other, values, m, inv.Syntax);
            }
            return IsQ(m.ContainingType) ? QOperation(inv, result) : null;
        }

        private KExpr QOperation(IInvocationOperation inv, IParameterSymbol result)
        {
            var m = inv.TargetMethod;
            IOperation Op(int k) => inv.Arguments.First(a => a.Parameter.Ordinal == k).Value;
            KExpr A(int k) => Spec(Op(k), result);
            Qry S(int k) => QryOf(A(k));
            var element = Resolve(ElementOf(m.ReturnType));
            switch (m.Name)
            {
                case "For":
                {
                    var fn = Unconverted(Op(1)) is IDelegateCreationOperation { Target: IAnonymousFunctionOperation body } ? body : throw new NotTranslated("Q.For of what isn't a lambda");
                    var value = fn.Body.Operations is [IReturnOperation { ReturnedValue: { } v }] ? v : throw new NotTranslated("Q.For of a lambda that isn't one expression");
                    var env = Captured();
                    var x = fn.Symbol.Parameters[0];
                    return QueryTerm(new QFor
                    {
                        Source = S(0),
                        ElementType = element,
                        Body = e => InDefinition(env, () =>
                        {
                            _boundParams[x] = e;
                            return QryOf(Spec(value, null));
                        }),
                    });
                }
                case "If":
                {
                    // (where the comprehension is checked of an arbitrary element: what is under the If is reached where it holds)
                    var condition = A(0);
                    if (_checking > 0)
                    {
                        Emit(KSpecStmt.AssumedFree(condition, _defining.Peek().At));
                    }
                    return QueryTerm(new QIf { Condition = condition, Then = S(1), ElementType = element });
                }
                case "Yield":
                    return QueryTerm(new QYield { Value = A(0), ElementType = element });
                case "Empty":
                    return QueryTerm(new QEmpty { ElementType = element });
                case "Range":
                {
                    var (lo, hi) = (A(0), A(1));
                    var at = Atom();
                    // (from 0: the indices themselves; up to a count, which is no less than 0: as many as it. So the indices
                    // of a sequence, Range(0, Count(s)), are of its length, and index i is i: plain terms the solver matches)
                    bool fromZero = Op(0).ConstantValue is { HasValue: true, Value: 0 };
                    bool toCount = Unconverted(Op(1)) is IInvocationOperation { TargetMethod: { Name: "Count" } counted } && IsQ(counted.ContainingType);
                    var range = new LSeq
                    {
                        Length = fromZero && toCount ? hi : Ite(Lt(lo, hi), fromZero ? hi : Minus(hi, lo), KLit.Zero),
                        Elem = KAbs.Of(at, fromZero ? at : Plus(lo, at)),
                        Type = element,
                    };
                    return QueryTerm(new QSeq { Make = () => range, ElementType = element });
                }
                case "Sort":
                case "ThenSort":
                {
                    var source = S(0);
                    if (!(A(1) is KVar name && _lambdaTerms.TryGetValue(name.Name, out var key)) || Op(2).ConstantValue is not { HasValue: true, Value: bool down })
                    {
                        throw new NotTranslated("Q." + m.Name + " by what isn't a lambda the call gave");
                    }
                    var entry = (key, Resolve(m.TypeArguments[1]), down);
                    var keys = new List<((IOperation, IParameterSymbol, IParameterSymbol), ITypeSymbol, bool)>();
                    if (m.Name == "ThenSort")
                    {
                        var sorted = source as QSort ?? throw new NotTranslated("Q.ThenSort of what isn't a sort");
                        (source, keys) = (sorted.Source, sorted.Keys.ToList());
                    }
                    keys.Add(entry);
                    return QueryTerm(new QSort { Source = source, Keys = keys, ElementType = element });
                }
                case "Fold":
                case "Scan":
                {
                    var at = _defining.Peek().At;
                    var s = Compile(S(0), at);
                    var accumulator = Resolve(m.TypeArguments[1]);
                    if (!Folded(accumulator))
                    {
                        throw new NotTranslated("LINQ: a fold of " + accumulator);
                    }
                    var seed = A(1);
                    Func<KExpr, KExpr, KExpr> step;
                    if (Unconverted(Op(2)) is IDelegateCreationOperation { Target: IAnonymousFunctionOperation { Body.Operations: [IReturnOperation { ReturnedValue: { } stepped }] } fn })
                    {
                        var env = Captured();
                        step = (a, x) => InDefinition(env, () =>
                        {
                            _boundParams[fn.Symbol.Parameters[0]] = a;
                            _boundParams[fn.Symbol.Parameters[1]] = x;
                            return Spec(stepped, null);
                        });
                    }
                    else if (A(2) is KVar name && _lambdaTerms.TryGetValue(name.Name, out var given))
                    {
                        step = (a, x) => ApplyGiven(given, new List<KExpr> { a, x });
                    }
                    else
                    {
                        throw new NotTranslated("Q." + m.Name + " by what isn't a lambda");
                    }
                    // (acc[0] the seed, acc[j + 1] the step of acc[j] and element j)
                    var acc = new KVar(LinqMap("[int]" + TypeOf(accumulator)));
                    ShapeFact(Eq(Sel(acc, KLit.Zero), seed), at);
                    var next = OverBinder(s.Length, j => step(Sel(acc, j), s.Elem.At(j)), at);
                    var j2 = Atom();
                    LinqFact(Over(KLit.Zero, s.Length, j2, Eq(Sel(acc, Plus(j2, KLit.One)), next.At(j2))), at);
                    if (m.Name == "Fold")
                    {
                        return Sel(acc, s.Length);
                    }
                    var i = Atom();
                    var scanned = new LSeq { Length = s.Length, Elem = KAbs.Of(i, Sel(acc, Plus(i, KLit.One))), Type = accumulator };
                    return QueryTerm(new QSeq { Make = () => scanned, ElementType = accumulator });
                }
                case "Unseen":
                {
                    // (no element before it the same, as the elements' type compares them)
                    var q = S(0);
                    var at = _defining.Peek().At;
                    // (where it is to be shown, a precondition's: what it says, of the elements; where it is known, a
                    // comprehension's condition, a name for it with what it says: Unseen)
                    if (_showing > 0)
                    {
                        var shown = Compile(q, at);
                        var (before, it) = (Atom(), A(1));
                        return Over(KLit.Zero, it, before, Not(SameValue(shown.Elem.At(before), shown.Elem.At(it), Resolve(m.TypeArguments[0]))));
                    }
                    if (!_unseen.TryGetValue(q, out var unseen))
                    {
                        var s = Compile(q, at);
                        var compared = Resolve(m.TypeArguments[0]);
                        var (earlier, later) = (Atom(), Atom());
                        unseen = Unseen(s.Length, KAbs.Of(earlier, later, SameValue(s.Elem.At(earlier), s.Elem.At(later), compared)), at);
                        // (not kept from a reading that checks, on a path of its own: what is said there isn't said after)
                        if (_checking == 0)
                        {
                            _unseen[q] = unseen;
                        }
                    }
                    return unseen.At(A(1));
                }
                case "Count":
                    return Compile(S(0), _defining.Peek().At).Length;
                case "At":
                    return Compile(S(0), _defining.Peek().At).Elem.At(A(1));
            }
            throw new NotTranslated("Q." + m.Name);
        }

        // ------------------------------------------------------------------ what an applied lambda must show

        /// <summary>A comprehension's element is being read: at a bound index (a term over it), or at an arbitrary one, checked.</summary>
        private int _inBinder, _checking, _applications, _appliedCalls;

        /// <summary>The indices bound around what is being read, the innermost last: which element a lambda is applied to.</summary>
        private readonly Stack<KExpr> _boundIndex = new Stack<KExpr>();
        private bool _checkingCompile;

        /// <summary>A lambda is applied by a definition (not by a case of Lowering.Linq, whose lambdas are verified on their own).</summary>
        private int _fromDefinition;

        /// <summary>A lambda a definition was given, applied to these values: checked of them (Applied), and its value.</summary>
        private KExpr ApplyGiven((IOperation body, IParameterSymbol p1, IParameterSymbol p2) lambda, List<KExpr> values)
        {
            Applied(lambda, values);
            _fromDefinition++;
            try
            {
                // (a library's call in it: a value of the element at this index, QuietValue)
                var index = values.Count == 1 && _boundIndex.Count > 0 && HasQuietCalls(lambda.body, 0) ? _boundIndex.Peek() : null;
                var value = OfProgram(() => Apply(lambda, values[0], values.Count > 1 ? values[1] : index));
                if (Unconverted(lambda.body).Type is ITypeSymbol type && (IsArray(type) || IsList(type)))
                {
                    _sequenceTerms[value] = type;
                }
                return value;
            }
            finally
            {
                _fromDefinition--;
            }
        }

        /// <summary>
        /// A term of each index below a length (a fold's step, a sort's key): read at a bound index, and, where a
        /// lambda is applied in it, once more at an arbitrary one, on a path of its own, to check it there.
        /// </summary>
        private KAbs OverBinder(KExpr length, Func<KExpr, KExpr> term, SyntaxNode at) => OverBinder(KLit.Zero, length, term, at);

        private KAbs OverBinder(KExpr from, KExpr to, Func<KExpr, KExpr> term, SyntaxNode at)
        {
            int checking = _checking, applications = _applications;
            // (under another bound index, not being checked: a term; that binder's check reads this again)
            bool here = _inBinder == 0 || _checking > 0;
            var i = Atom();
            KExpr body;
            _checking = 0;
            _inBinder++;
            try
            {
                _boundIndex.Push(i);
                try
                {
                    body = term(i);
                }
                finally
                {
                    _boundIndex.Pop();
                }
                if (_applications > applications && here)
                {
                    Emit(new KSide());
                    var any = Declare("t$" + _temps++, KernelTypes.Compilation.GetSpecialType(SpecialType.System_Int32));
                    Emit(KHavoc.Of(any));
                    Emit(KSpecStmt.AssumedFree(AndAlso(Le(from, new KVar(any)), Lt(new KVar(any), to)), at));
                    _checking = 1;
                    _boundIndex.Push(new KVar(any));
                    try
                    {
                        term(new KVar(any));
                    }
                    finally
                    {
                        _boundIndex.Pop();
                    }
                    Emit(new KSide { End = true });
                }
            }
            finally
            {
                _inBinder--;
                _checking = checking;
            }
            return KAbs.Of(i, body);
        }

        /// <summary>
        /// A lambda of the program's, applied by a definition to these values. What its body must show (a member not
        /// null, a divisor not zero, a callee's precondition, arithmetic in range) it must show of them: its own
        /// procedure is called on them here, which Boogie inlines, where they are values of the program's (not a
        /// comprehension's bound index: there the comprehension is checked of an arbitrary one, CompileDomain, and
        /// this is reached again). So a lambda after a filter is given what passed the filter, and one given a
        /// list's elements what is known of them: its Requires is what its body needs, and what the comprehension
        /// binds and guards is what provides it. A lambda this can't call (it has no procedure of its own, or
        /// captures what this method doesn't have) is verified on its own, for every argument.
        /// </summary>
        private void Applied((IOperation body, IParameterSymbol p1, IParameterSymbol p2) f, List<KExpr> values)
        {
            _applications++;
            if (f.p1?.ContainingSymbol is not IMethodSymbol { MethodKind: MethodKind.AnonymousFunction } lambda ||
                KernelTypes.NestedGraphs?.ContainsKey(lambda.OriginalDefinition) != true)
            {
                return;
            }
            // (a lambda that isn't of this run, as a helper's under --only: no procedure to call)
            if (KernelTypes.LambdaOfRun?.Invoke(lambda.OriginalDefinition) != true)
            {
                return;
            }
            if (_inBinder > 0 && _checking == 0)
            {
                return;
            }
            List<KExpr> captured = null;
            try
            {
                captured = lambda.Parameters.Length == values.Count && lambda.Parameters.All(p => InSubset(p.Type)) && (lambda.ReturnsVoid || InSubset(lambda.ReturnType))
                    ? LocalFunctionCaptures(lambda) : null;
            }
            catch (NotTranslated)
            {
            }
            if (captured == null)
            {
                _p.UncheckedLambdas.Add(lambda.OriginalDefinition);
                return;
            }
            bool own = _checking == 0;
            if (own)
            {
                Emit(new KSide());
            }
            var at = lambda.DeclaringSyntaxReferences.FirstOrDefault()?.GetSyntax() ?? _defining.Peek().At;
            var given = new List<KExpr>();
            for (int k = 0; k < values.Count; k++)
            {
                // (a value that is a term, another lambda's or a sequence's element: said of a variable, not computed)
                var x = Declare("t$" + _temps++, lambda.Parameters[k].Type);
                Emit(KHavoc.Of(x));
                ShapeFact(Eq(new KVar(x), values[k]), at);
                // (a value of the parameter's type: not null where that has no null, as the lambda takes it)
                if (IsNullable(lambda.Parameters[k].Type) && NotNullable(lambda.Parameters[k].Type))
                {
                    Emit(KAssume.Of(NotNull(new KVar(x))));
                }
                given.Add(new KVar(x));
            }
            bool onThis = !StaticContext(lambda);
            _appliedCalls++;
            _p.AddCall(lambda);
            Emit(new KCall
            {
                Callee = lambda,
                Receiver = onThis ? new KVar("this") : null,
                ReceiverIsThis = onThis,
                Args = given.Concat(captured).ToArray(),
                ArgsAt = Enumerable.Repeat(at, given.Count + captured.Count).ToArray(),
                Result = lambda.ReturnsVoid ? null : Declare("t$" + _temps++, lambda.ReturnType),
                At = at,
            });
            if (own)
            {
                Emit(new KSide { End = true });
            }
            _p.AppliedLambdas.Add(lambda.OriginalDefinition);
        }

        /// <summary>
        /// The rest of a comprehension at an arbitrary index, read to check it: what is under an If (its condition
        /// assumed where it was read), and a For's body for the one value its source yields.
        /// </summary>
        private void CheckRest(Qry rest, SyntaxNode at)
        {
            for (int steps = 0; steps < 64; steps++)
            {
                switch (rest)
                {
                    case QIf c:
                        rest = c.Then;
                        continue;
                    case QFor { Source: QYield y } f:
                        rest = f.Body(y.Value);
                        continue;
                    case QFor { Source: QIf c } f:
                        rest = new QFor { Source = c.Then, Body = f.Body, ElementType = f.ElementType };
                        continue;
                    case QFor { Source: QFor g } f:
                        rest = new QFor { Source = g.Source, Body = e => new QFor { Source = g.Body(e), Body = f.Body, ElementType = f.ElementType }, ElementType = f.ElementType };
                        continue;
                    // (a sequence of its own: an arbitrary element of it)
                    case QFor f:
                    {
                        var source = Compile(f.Source, at);
                        var any = Declare("t$" + _temps++, KernelTypes.Compilation.GetSpecialType(SpecialType.System_Int32));
                        Emit(KHavoc.Of(any));
                        Emit(KSpecStmt.AssumedFree(Between(KLit.Zero, new KVar(any), source.Length), at));
                        rest = f.Body(source.Elem.At(new KVar(any)));
                        continue;
                    }
                    default:
                        return;
                }
            }
        }

        // ------------------------------------------------------------------ compiling

        private LSeq NoElements(ITypeSymbol elementType) =>
            new LSeq { Length = KLit.Zero, Elem = KAbs.Of(Atom(), Default(elementType) ?? KLit.Zero), Type = elementType };

        /// <summary>A comprehension's sequence (once for each comprehension).</summary>
        private LSeq Compile(Qry q, SyntaxNode at)
        {
            if (q.Compiled != null)
            {
                return q.Compiled;
            }
            // (read to check it at an arbitrary index, on a path of its own: what is said of it there isn't said after)
            if (_checking > 0)
            {
                var (was, on) = (_checking, _checkingCompile);
                if (!on)
                {
                    _checkingCompile = true;
                    try
                    {
                        var read = Compile(q, at);
                        q.Compiled = null;
                        return read;
                    }
                    finally
                    {
                        _checkingCompile = false;
                    }
                }
            }
            switch (q)
            {
                case QSeq { OfEach: true } s:
                    return OfProgram(s.Make);
                case QSeq s:
                    return q.Compiled = OfProgram(s.Make);
                case QYield y:
                    return q.Compiled = new LSeq { Length = KLit.One, Elem = KAbs.Of(Atom(), y.Value), Type = q.ElementType };
                case QEmpty _:
                    return q.Compiled = NoElements(q.ElementType);
                case QIf c:
                {
                    var then = Compile(c.Then, at);
                    return q.Compiled = new LSeq { Length = Ite(c.Condition, then.Length, KLit.Zero), Elem = then.Elem, Type = q.ElementType ?? then.Type };
                }
                case QFor f:
                    return q.Compiled = CompileFor(f, at);
                case QSort x:
                {
                    var source = Compile(x.Source, at);
                    // (each key, of each element: what its lambda must show, checked of an arbitrary one)
                    foreach (var (key, _, _) in x.Keys)
                    {
                        OverBinder(source.Length, i =>
                        {
                            Applied(key, new List<KExpr> { source.Elem.At(i) });
                            return KLit.True;
                        }, at);
                    }
                    _fromDefinition++;
                    try
                    {
                        return q.Compiled = Sort(source, x.Keys, at);
                    }
                    finally
                    {
                        _fromDefinition--;
                    }
                }
            }
            throw new NotTranslated("LINQ: a comprehension");
        }

        /// <summary>A For: its source in normal form (never a comprehension), then each element's rest of the comprehension.</summary>
        private LSeq CompileFor(QFor q, SyntaxNode at)
        {
            var source = q.Source;
            var body = q.Body;
            while (true)
            {
                switch (source)
                {
                    // for-yield
                    case QYield y:
                        return Compile(body(y.Value), at);
                    case QEmpty _:
                        return NoElements(q.ElementType);
                    // for-if
                    case QIf c:
                        return Compile(new QIf { Condition = c.Condition, Then = new QFor { Source = c.Then, Body = body, ElementType = q.ElementType }, ElementType = q.ElementType }, at);
                }
                break;
            }
            // (a comprehension over a comprehension reads the one compiled for it, not a copy fused into this one: a
            // definition names its source more than once (DistinctBy counts it, reads it, and selects its keys), and
            // what is known of one reading is known of the others only where they are one sequence)
            var d = Compile(source, at);
            return CompileDomain(d.Length, i => body(d.Elem.At(i)), q.ElementType, at);
        }

        /// <summary>
        /// The sequence of the indices below a length, each with the rest of its comprehension, whose shape is the same
        /// at every index: a Yield is the sequence of the values; an If keeps the indices where it holds (conditions in
        /// a row are one); a For of one value is its body of that value.
        /// </summary>
        private LSeq CompileDomain(KExpr length, Func<KExpr, Qry> rest, ITypeSymbol elementType, SyntaxNode at)
        {
            // (what the lambdas applied in it must show, of an arbitrary index: once, for the comprehension as given, and
            // before what the comprehension itself says, which the lambdas' obligations don't wait for. Where it applies
            // none, there is nothing to show: what was written for it is taken back)
            if (_lambdaTerms.Count > 0)
            {
                var (block, written, calls) = (_block, _block.Stmts.Count, _appliedCalls);
                Emit(new KSide());
                var any = Declare("t$" + _temps++, KernelTypes.Compilation.GetSpecialType(SpecialType.System_Int32));
                Emit(KHavoc.Of(any));
                Emit(KAssume.Of(Between(KLit.Zero, new KVar(any), length)));
                int outer = _checking;
                _checking = 1;
                _inBinder++;
                _boundIndex.Push(new KVar(any));
                try
                {
                    CheckRest(rest(new KVar(any)), at);
                }
                finally
                {
                    _boundIndex.Pop();
                    _inBinder--;
                    _checking = outer;
                }
                Emit(new KSide { End = true });
                if (_appliedCalls == calls && ReferenceEquals(block, _block))
                {
                    block.Stmts.RemoveRange(written, block.Stmts.Count - written);
                }
            }
            return CompileShape(length, rest, elementType, at);
        }

        private LSeq CompileShape(KExpr length, Func<KExpr, Qry> rest, ITypeSymbol elementType, SyntaxNode at)
        {
            // (the rest at a bound index, all of it read under the binder: a term, nothing checked)
            Qry Read(Func<KExpr, Qry> of, KExpr i, int checking)
            {
                int outer = _checking;
                _checking = checking;
                _inBinder++;
                _boundIndex.Push(i);
                try
                {
                    return of(i);
                }
                finally
                {
                    _boundIndex.Pop();
                    _inBinder--;
                    _checking = outer;
                }
            }
            for (int steps = 0; steps < 64; steps++)
            {
                var each = rest;
                var shape = Read(rest, Atom(), 0);
                switch (shape)
                {
                    case QYield _:
                    {
                        var i = Atom();
                        return new LSeq { Length = length, Elem = KAbs.Of(i, ((QYield)Read(each, i, 0)).Value), Type = elementType };
                    }
                    case QEmpty _:
                        return NoElements(elementType);
                    case QIf _:
                    {
                        KExpr Condition(KExpr i)
                        {
                            KExpr c = KLit.True;
                            for (var r = Read(each, i, 0); r is QIf x; r = x.Then)
                            {
                                c = AndAlso(c, x.Condition);
                            }
                            return c;
                        }
                        Qry Then(KExpr i)
                        {
                            var r = Read(each, i, 0);
                            while (r is QIf x)
                            {
                                r = x.Then;
                            }
                            return r;
                        }
                        var (a, j) = (Atom(), Atom());
                        var kept = FilterAt(new LSeq { Length = length, Elem = KAbs.Of(a, a), Type = KernelTypes.Compilation.GetSpecialType(SpecialType.System_Int32) }, KAbs.Of(j, Condition(j)), at);
                        length = kept.Length;
                        rest = k => Then(kept.Elem.At(k));
                        continue;
                    }
                    case QFor { Source: QYield _ }:
                        rest = i =>
                        {
                            var x = (QFor)each(i);
                            return x.Body(((QYield)x.Source).Value);
                        };
                        continue;
                    case QFor { Source: QEmpty _ }:
                        return NoElements(elementType);
                    case QFor { Source: QIf _ }:
                        rest = i =>
                        {
                            var x = (QFor)each(i);
                            var c = (QIf)x.Source;
                            return new QIf { Condition = c.Condition, Then = new QFor { Source = c.Then, Body = x.Body, ElementType = x.ElementType }, ElementType = x.ElementType };
                        };
                        continue;
                    case QFor { Source: QFor _ }:
                        rest = i =>
                        {
                            var x = (QFor)each(i);
                            var y = (QFor)x.Source;
                            return new QFor { Source = y.Source, Body = e => new QFor { Source = y.Body(e), Body = x.Body, ElementType = x.ElementType }, ElementType = x.ElementType };
                        };
                        continue;
                    // (each index's source, one after another: the same for every index, or a value of each)
                    case QFor { Source: QSeq } first:
                    {
                        var at0 = Atom();
                        var inner = Compile(((QFor)Read(each, at0, 0)).Source, at);
                        var a = Atom();
                        var indices = new LSeq { Length = length, Elem = KAbs.Of(a, a), Type = KernelTypes.Compilation.GetSpecialType(SpecialType.System_Int32) };
                        var flat = Flatten(indices, at0, inner, at, out var outer, out _, whole: !(first.Source is QSeq { OfEach: true }));
                        length = flat.Length;
                        rest = k => ((QFor)each(outer.At(k))).Body(flat.Elem.At(k));
                        continue;
                    }
                    default:
                        throw new NotTranslated("LINQ: a comprehension of this shape");
                }
            }
            throw new NotTranslated("LINQ: a comprehension without a normal form");
        }
    }
}
