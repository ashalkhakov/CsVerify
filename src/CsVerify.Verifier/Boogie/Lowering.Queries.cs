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
            /// <summary>
            /// The bound indices it was made under (Lowering.Linq's _lift): what it may depend on, and so what it is
            /// compiled of. Null: those it is compiled under.
            /// </summary>
            public List<(KVar atom, KExpr lo, KExpr hi)> Lift;
            /// <summary>The term that stands for it.</summary>
            public KExpr Term;
            /// <summary>Made in a lambda's body read as a term (TermOnly): compiled as one, nothing checked.</summary>
            public bool InTerm;
            /// <summary>It as a value (Lowering.Linq's model of a sequence made), once it is one: of each index it was made under.</summary>
            public KExpr Value;
            /// <summary>What a loop's step of it reads (ShapeOf), once it is known: one element for each of its source's; several of one.</summary>
            public (bool one, bool many)? Shape;
        }

        /// <summary>A sequence of its own: a source the program gave, a range.</summary>
        private sealed class QSeq : Qry
        {
            public Func<LSeq> Make;
            /// <summary>A value of each element of a comprehension (a lambda's list of it): made anew at each, never kept.</summary>
            public bool OfEach;
            /// <summary>Of a loop read step by step: how it is read in the state a step is in; or that nothing is known of its elements.</summary>
            public Func<LSeq> Again;
            public bool Unknown;
            /// <summary>The type of the collection a lambda gave.</summary>
            public ITypeSymbol Given;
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

        /// <summary>
        /// The type the call has for a value a definition reads as an object: an element of a sequence that doesn't say
        /// its elements' type (Q.Objects), which is of the type of the elements of the sequence the call gave.
        /// </summary>
        private readonly Dictionary<KExpr, ITypeSymbol> _elementTypes = new Dictionary<KExpr, ITypeSymbol>(ReferenceEqualityComparer.Instance);

        private KExpr ElementOfType(KExpr element, ITypeSymbol declared, ITypeSymbol given)
        {
            if (declared?.SpecialType == SpecialType.System_Object && given != null && given.SpecialType != SpecialType.System_Object)
            {
                _elementTypes[element] = given;
            }
            return element;
        }

        /// <summary>Q's constructs this reads: the comprehension's, a group, and a sequence's count and elements.</summary>
        private static readonly HashSet<string> Constructs = new HashSet<string> { "For", "If", "Yield", "Empty", "Range", "Count", "At", "Sort", "ThenSort", "Fold", "Scan", "Unseen", "Group", "Objects" };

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
        /// own a For's body, a Group's elements or a fold's step, of one expression.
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
                    case IInvocationOperation { TargetMethod: var m }:
                        // (a lambda the definition was given, applied: to values, to a comprehension, to a group)
                        ok &= m.MethodKind == MethodKind.DelegateInvoke ||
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
                              (fm.Name is "For" or "Group" or "Sort" or "ThenSort" && use.Parameter.Ordinal == 1 || fm.Name is "Fold" or "Scan" && use.Parameter.Ordinal == 2) &&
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
                return PureLambda(arg, contract: true);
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
            var (block, written, declinable, allocated) = (_block, _block.Stmts.Count, _declinable, _madeAllocated);
            var applied = new HashSet<IMethodSymbol>(_p.AppliedLambdas, SymbolEqualityComparer.Default);
            _declinable = false;
            try
            {
                var value = DefinitionValue(call, sequence);
                if (sequence && value != null && QueryOf(value) is Qry query)
                {
                    var read = Compile(query, call.Syntax);
                    var each = Atom();
                    var given = new LSeq
                    {
                        Length = Leaving(read.Length),
                        Elem = KAbs.Of(each, Leaving(read.Elem.At(each))),
                        Type = ElementOf(call.Type) is ITypeSymbol e && InSubset(e) ? e : read.Type,
                        Index = read.Index,
                    };
                    MadeAreAllocated();
                    return given;
                }
                var one = value == null || ReferenceEquals(value, Unspecified) ? value : Leaving(value);
                MadeAreAllocated();
                return one;
            }
            // (a library's member, where this can't read what only this reads: as it was read before definitions were)
            catch (NotTranslated declined) when (_declinable && ReferenceEquals(block, _block) && !IsComprehension((call.TargetMethod.ReducedFrom ?? call.TargetMethod).OriginalDefinition))
            {
                if (Environment.GetEnvironmentVariable("CSVERIFY_TRACE") == "q")
                {
                    Console.Error.WriteLine($"[declined] {call.TargetMethod.Name}: {declined.Message}");
                }
                block.Stmts.RemoveRange(written, block.Stmts.Count - written);
                _p.AppliedLambdas.IntersectWith(applied);
                _madeAllocated = allocated;
                return null;
            }
            finally
            {
                _declinable = declinable;
            }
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
            // (in a lambda's body the reader applies: a term, TermOnly)
            bool nested = TermOnly;
            if (_inDatabase > 0 || (nested ? _fromDefinition == 0 : _inBinder > 0) || _cfgBlock == null || DefinitionOf(call.TargetMethod) is not IMethodSymbol definition ||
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
            // (a loop's, read step by step: all of it read before its first element, where the loop starts)
            var starting = nested ? null : _loopStarting;
            if (starting != null && Buffers(definition))
            {
                return Snapshot(() => ReadByDefinition(call, sequence: true) as LSeq) is Qry kept ? QueryTerm(kept) : null;
            }
            _declinable |= nested || BodyOf(definition).Descendants().OfType<IInvocationOperation>().Any(i =>
                i.TargetMethod.Name == "Group" && IsQ(i.TargetMethod.ContainingType) ||
                i.TargetMethod.MethodKind == MethodKind.DelegateInvoke && i.Arguments.Any(a => a.Value.Type is INamedTypeSymbol { Name: "IEnumerable" or "IGrouping" }));
            var lambdas = new Dictionary<int, (IOperation body, IParameterSymbol p1, IParameterSymbol p2)>();
            for (int k = 0; k < given.Count; k++)
            {
                if (definition.Parameters[k].Type.TypeKind != TypeKind.Delegate)
                {
                    continue;
                }
                // (a lambda that makes an object: a new object of each element it is applied to, MadeOfEach)
                if (GivenLambda(given[k]) is { Symbol.Parameters: { Length: 1 or 2 } taken } maker && MadeBy(maker) is var (made, members, through))
                {
                    var body = ((IReturnOperation)maker.Body.Operations[0]).ReturnedValue;
                    _makers[body] = (made, members, through);
                    if (!nested && starting == null && (members.Any(m => Throws(m.value)) || through != null && Throws(through)))
                    {
                        MayThrow();
                    }
                    lambdas[k] = (body, taken[0], taken.Length > 1 ? taken[1] : null);
                    continue;
                }
                // (a call in it of a member with a definition: read there by its definition)
                int reads = _nestedReads;
                _nestedReads = 1;
                (IOperation body, IParameterSymbol p1, IParameterSymbol p2)? quiet;
                try
                {
                    quiet = QuietLambda(given[k]);
                    _declinable |= _nestedReads > 1;
                }
                finally
                {
                    _nestedReads = reads;
                }
                if (quiet is not { } lambda || lambda.p2 != null && HasQuietCalls(lambda.body, 0))
                {
                    return !nested && starting == null && sequence && definition.Name == "GroupBy" && given.Count == 2 ? GroupedOnce(call, given[0]) : null;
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
                else if (type is IArrayTypeSymbol || type is INamedTypeSymbol { Arity: 1 } && type.SpecialType != SpecialType.System_Nullable_T && !Scalar(type) ||
                         type.SpecialType == SpecialType.System_Collections_IEnumerable)
                {
                    if (starting != null && Buffers(definition.Parameters[k]))
                    {
                        if (Snapshot(() => Sequence(arg)) is not Qry before)
                        {
                            return null;
                        }
                        values.Add(QueryTerm(before));
                        continue;
                    }
                    // (a call that is read by its definition too: its comprehension; any other source, its sequence)
                    var source = Unconverted(arg);
                    while (source is IFlowCaptureReferenceOperation c && _captured.TryGetValue(c.Id, out var kept) && !_branched.Contains(c.Id))
                    {
                        source = Unconverted(kept);
                    }
                    // (a parameter that is a comprehension or a group, of a lambda or a definition: that one)
                    if (source is IParameterReferenceOperation held && _boundParams.TryGetValue(held.Parameter.OriginalDefinition, out var bound) && QueryOf(bound) is Qry of)
                    {
                        values.Add(QueryTerm(of));
                    }
                    else if (source is IInvocationOperation inner && DefinitionValue(inner, sequence: true) is KExpr composed)
                    {
                        values.Add(composed);
                    }
                    else if (starting != null)
                    {
                        values.Add(QueryTerm(AtEachStep(arg)));
                    }
                    else if (!nested)
                    {
                        values.Add(QueryTerm(new QSeq { Make = () => Sequence(arg), ElementType = ElementOf(Unconverted(arg).Type) }));
                    }
                    // (in a lambda's body: an array's or a List's elements, a term)
                    else if (Unconverted(arg).Type is ITypeSymbol listed && (IsArray(listed) || IsList(listed)))
                    {
                        var list = Spec(arg, null);
                        values.Add(QueryTerm(new QSeq { Make = () => Inner(list, listed), OfEach = true, ElementType = ElementOf(listed), Given = listed }));
                    }
                    else
                    {
                        return null;
                    }
                }
                else
                {
                    var value = nested ? Spec(arg, null) : Expr(arg);
                    // (one the sequence it gives has as an element: what the elements' type says)
                    if (!nested && sequence && type is ITypeParameterSymbol && call.Syntax is ExpressionSyntax && ElementOf(TypeAt(call.Syntax).Type) is ITypeSymbol element && MathTypes.SaysHeld(element) &&
                        ElementOf(definition.ReturnType) is ITypeSymbol gives && SymbolEqualityComparer.Default.Equals(gives, type))
                    {
                        value = Hoisted(value, element);
                        PutIn(value, element, arg.Syntax, call.TargetMethod.Name);
                    }
                    else if (starting != null && value is not KLit && InSubset(arg.Type))
                    {
                        value = Hoisted(value, arg.Type);
                    }
                    values.Add(value);
                }
            }
            if (Environment.GetEnvironmentVariable("CSVERIFY_TRACE") == "q")
            {
                Console.Error.WriteLine($"[definition] {definition.Name}/{definition.Parameters.Length}: {call.Syntax}");
            }
            // (what a lambda does may throw, where the elements are read, and so may a sum of decimals)
            if (!nested && starting == null && (lambdas.Values.Any(l => Throws(l.body)) || Overflows(BodyOf(definition), new HashSet<IMethodSymbol>(SymbolEqualityComparer.Default))))
            {
                MayThrow();
            }
            // (a sort continued: of a sort this read, or the call is the old case's)
            if (BodyOf(definition).Descendants().OfType<IInvocationOperation>().Any(i => i.TargetMethod.Name == "ThenSort" && IsQ(i.TargetMethod.ContainingType)) &&
                !(values[0] is KVar first && _queryTerms.TryGetValue(first.Name, out var sorted) && sorted is QSort))
            {
                return null;
            }
            if (starting != null)
            {
                return sequence ? DefinedAtEachStep(definition, values, lambdas, call) : null;
            }
            return RunDefinition(definition, values, call.TargetMethod.ReducedFrom ?? call.TargetMethod, call.Syntax, called: true);
        }

        /// <summary>Functions of an element's index a definition is given for its lambdas (GroupedOnce), by their terms' names.</summary>
        private readonly Dictionary<string, KAbs> _ofIndex = new Dictionary<string, KAbs>();

        /// <summary>
        /// GroupBy by a key that isn't a function of the element (a library's call, whose value nothing is known of, nor
        /// that it is the same again): .NET asks for each element's key once, so there is one key of each index. The
        /// groups of the indices by those keys, each index then the element at it: GroupBy(indices, i => keys[i], i => source[i]).
        /// </summary>
        private KExpr GroupedOnce(IInvocationOperation call, IOperation source)
        {
            var called = call.TargetMethod.ReducedFrom ?? call.TargetMethod;
            var withElements = called.ContainingType.GetMembers("GroupBy").OfType<IMethodSymbol>()
                .FirstOrDefault(m => m.Arity == 3 && m.Parameters.Length == 3 && m.Parameters[2].Type is INamedTypeSymbol { Name: "Func" } f && SymbolEqualityComparer.Default.Equals(f.TypeArguments[1], m.TypeParameters[2]) &&
                                     SymbolEqualityComparer.Default.Equals(f.TypeArguments[0], m.TypeParameters[0]));
            if (withElements == null || DefinitionOf(withElements) is not { } definition || !Readable(definition))
            {
                return null;
            }
            var integer = KernelTypes.Compilation.GetSpecialType(SpecialType.System_Int32);
            var constructed = withElements.Construct(integer, called.TypeArguments[1], called.TypeArguments[0]);
            var elements = Sequence(source);
            var key = LambdaArg(call, 1);
            KExpr Function(KAbs of)
            {
                var name = "lam$" + _queryIds++;
                _ofIndex[name] = of;
                return new KVar(name);
            }
            var (i, j, k) = (Atom(), Atom(), Atom());
            var values = new List<KExpr>
            {
                QueryTerm(new QSeq { Make = () => new LSeq { Length = elements.Length, Elem = KAbs.Of(k, k), Type = integer }, ElementType = integer }),
                Function(KAbs.Of(i, Apply(key, elements.Elem.At(i), i))),
                Function(KAbs.Of(j, elements.Elem.At(j))),
            };
            MayThrow();
            return RunDefinition(definition, values, constructed, call.Syntax, called: true);
        }

        /// <summary>
        /// A definition, run on these values (a comprehension's and a lambda's each a term that stands for it): its
        /// Spec.Requires checked where the call is, its locals bound, its value.
        /// </summary>
        private KExpr RunDefinition(IMethodSymbol definition, IReadOnlyList<KExpr> values, IMethodSymbol constructed, SyntaxNode at, bool called = false, bool requires = false)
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
                    // (a loop's, where it starts: what it requires of its arguments; at a step, of the element there)
                    if (requires || Stepping)
                    {
                        bool said = s is IExpressionStatementOperation { Operation: IInvocationOperation { TargetMethod.Name: "Requires" } };
                        if (Stepping && OfEachElement(s))
                        {
                            RequiredNow(((IInvocationOperation)((IExpressionStatementOperation)s).Operation).Arguments[0].Value, run);
                        }
                        if (said ? Stepping || OfEachElement(s) : requires || s is IExpressionStatementOperation)
                        {
                            continue;
                        }
                    }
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
                            // (in a lambda's body read as a term: the lambda's own procedure checks it)
                            if (TermOnly)
                            {
                                break;
                            }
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
                if (requires)
                {
                    return null;
                }
                // (a definition that ends in a throw says where the member throws, and of its value only what it ensures:
                // a value of the library's, of the call's type, not null)
                if (IsThrow(block.Operations[^1]) && promised.Count == 0)
                {
                    return Unspecified;
                }
                if (IsThrow(block.Operations[^1]) && !TermOnly && Resolve(definition.ReturnType) is ITypeSymbol given && InSubset(given))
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

        /// <summary>
        /// A term that stands for a comprehension. One made under bound indices is a term of them: where the term is
        /// read at other values of the indices (another element's), it stands for the comprehension at those.
        /// </summary>
        private KExpr QueryTerm(Qry q)
        {
            if (q.Term != null)
            {
                return q.Term;
            }
            q.Lift ??= new List<(KVar, KExpr, KExpr)>(_lift);
            q.InTerm |= TermOnly;
            var name = "qry$" + _queryIds++;
            _queryTerms[name] = q;
            return q.Term = q.Lift.Count == 0 ? new KVar(name) : new KOp(name, q.Lift.Select(b => (KExpr)b.atom).ToArray());
        }

        /// <summary>
        /// A lambda's body is being read as a term (a call in it read by its definition, Lowering.Specs): nothing is
        /// checked or called there. What the body must show, the lambda's own procedure shows, where the lambda is
        /// applied (Applied) or on its own.
        /// </summary>
        private bool TermOnly => _applying > 0 || _termOnly > 0;
        private int _termOnly;

        /// <summary>The call being read has what only this reads (a group, a comprehension of each element, a call in a lambda): where it can't be, the call is read as it was before.</summary>
        private bool _declinable;

        /// <summary>A call in a lambda's body the reader applies, of a member with a definition: what the definition gives, a term. Null where it isn't read so.</summary>
        private KExpr NestedValue(IInvocationOperation call)
        {
            if (_inDatabase > 0 || DefinitionOf(call.TargetMethod) is not IMethodSymbol definition)
            {
                return null;
            }
            var value = DefinitionValue(call, definition.ReturnType is INamedTypeSymbol { Name: "IEnumerable" or "IOrderedEnumerable" });
            return ReferenceEquals(value, Unspecified) ? throw new NotTranslated(NotRead(call)) : value;
        }

        /// <summary>A group a definition makes (Q.Group): its key, and its elements, a comprehension.</summary>
        private sealed class Grp
        {
            public KExpr Key;
            public Qry Elements;
            public ITypeSymbol KeyType, ElementType;
            public SyntaxNode At;
            public List<(KVar atom, KExpr lo, KExpr hi)> Lift;
            /// <summary>The group as a value (Lowering.Linq's model of one), once it is one: of each index it was made under.</summary>
            public KExpr Value;
        }

        private readonly Dictionary<string, Grp> _groupTerms = new Dictionary<string, Grp>();

        private KExpr GroupTerm(Grp g)
        {
            g.Lift = new List<(KVar, KExpr, KExpr)>(_lift);
            var name = "grp$" + _queryIds++;
            _groupTerms[name] = g;
            return g.Lift.Count == 0 ? new KVar(name) : new KOp(name, g.Lift.Select(b => (KExpr)b.atom).ToArray());
        }

        /// <summary>The indices a term has other values for than those its comprehension was made under, each with its value.</summary>
        private static List<(KVar index, KExpr value)> Indices(List<(KVar atom, KExpr lo, KExpr hi)> made, KExpr[] read)
        {
            var at = new List<(KVar, KExpr)>();
            for (int k = 0; k < made.Count && k < read.Length; k++)
            {
                if (!(read[k] is KVar same && same.Name == made[k].atom.Name))
                {
                    at.Add((made[k].atom, read[k]));
                }
            }
            return at;
        }

        /// <summary>The group a term stands for, at the indices the term has; null for any other term.</summary>
        private Grp GroupOf(KExpr term)
        {
            if (term is KVar v && _groupTerms.TryGetValue(v.Name, out var g))
            {
                return g;
            }
            if (term is KOp op && _groupTerms.TryGetValue(op.Op, out var made))
            {
                var at = Indices(made.Lift, op.Args);
                return at.Count == 0 ? made : new Grp { Key = TermWith(made.Key, at), Elements = QryWith(made.Elements, at), KeyType = made.KeyType, ElementType = made.ElementType, At = made.At };
            }
            return null;
        }

        /// <summary>The comprehension a term stands for (a group: its elements); null for any other term.</summary>
        private Qry QueryOf(KExpr term) =>
            term is KVar v && _queryTerms.TryGetValue(v.Name, out var q) ? q
            : term is KOp op && _queryTerms.TryGetValue(op.Op, out var made) ? QryWith(made, Indices(made.Lift, op.Args))
            : GroupOf(term)?.Elements;

        private Qry QryOf(KExpr term) =>
            QueryOf(term)
            // (a lambda's value that is an array or a List: its elements)
            ?? (_sequenceTerms.TryGetValue(term, out var type) ? new QSeq { Make = () => Inner(term, type), OfEach = true, ElementType = ElementOf(type), Given = type }
            : term is KVar earlier && _earlierSequences.TryGetValue(earlier.Name, out var then) ? new QSeq { Unknown = true, ElementType = ElementOf(then), Given = then }
            : throw new NotTranslated("LINQ: a sequence a definition doesn't give"));

        /// <summary>
        /// A term as it leaves the reading of definitions, for the program's code or for the solver: a group in it is
        /// the value it is (GroupValue), and a comprehension the sequence made for it (SequenceValue).
        /// </summary>
        private KExpr Leaving(KExpr term) => _queryTerms.Count > 0 || _groupTerms.Count > 0 ? new Leave(this).Visit(term) : term;

        private sealed class Leave : KRewriter
        {
            private readonly Lowering _lowering;

            public Leave(Lowering lowering)
            {
                _lowering = lowering;
            }

            protected override KExpr VisitVar(KVar v) =>
                _lowering._groupTerms.TryGetValue(v.Name, out var g) ? _lowering.GroupValue(g, new KExpr[0])
                : _lowering._queryTerms.ContainsKey(v.Name) ? _lowering.SequenceValue(v, null, null)
                : v;

            protected override KExpr Rebuild(KExpr e) =>
                e is KOp op && _lowering._groupTerms.TryGetValue(op.Op, out var g) ? _lowering.GroupValue(g, All(op.Args))
                : e is KOp of && _lowering._queryTerms.ContainsKey(of.Op) ? _lowering.SequenceValue(new KOp(of.Op, All(of.Args)), null, null)
                : base.Rebuild(e);
        }

        /// <summary>
        /// A group as a value, at these values of the indices it was made under: a value of its own for each, whose
        /// key, length and elements (Lowering.Linq's model of a group) are the group's. Said once, of every index.
        /// </summary>
        private KExpr GroupValue(Grp g, KExpr[] at)
        {
            if (g.Value == null)
            {
                var (lift, inBinder, checking) = (_lift, _inBinder, _checking);
                _lift = g.Lift;
                if (_lift.Count > 0)
                {
                    _inBinder++;
                    _checking = 0;
                }
                try
                {
                    var value = g.Value = LinqMapTerm("int");
                    if (_side > 0)
                    {
                        _sideGroups.Add(g);
                    }
                    var elements = Compile(g.Elements, g.At);
                    // (each said where it is read of the value: its key where its key is, its elements where one is)
                    ShapeFact(Eq(GroupKey(value, g.KeyType), g.Key), g.At, GroupKey(value, g.KeyType));
                    ShapeFact(Eq(GroupLength(value), elements.Length), g.At, GroupLength(value));
                    var i = Atom();
                    ShapeFact(Over(KLit.Zero, elements.Length, i, Eq(GroupElement(value, i, g.ElementType), elements.Elem.At(i)), trigger: new[] { GroupElement(value, i, g.ElementType) }), g.At);
                }
                finally
                {
                    (_lift, _inBinder, _checking) = (lift, inBinder, checking);
                }
            }
            return TermWith(g.Value, Indices(g.Lift, at));
        }

        private readonly List<Grp> _sideGroups = new List<Grp>();

        /// <summary>
        /// A comprehension (or a group, as its elements) as a value a lambda takes as a sequence: an object of its own
        /// for each index it was made under, whose length and elements are the comprehension's. Said once, of every index.
        /// </summary>
        private KExpr SequenceValue(KExpr term, ITypeSymbol element, SyntaxNode at)
        {
            var (q, lift, read) = term switch
            {
                KVar v when _queryTerms.TryGetValue(v.Name, out var made) => (made, made.Lift, new KExpr[0]),
                KOp op when _queryTerms.TryGetValue(op.Op, out var made) => (made, made.Lift, op.Args),
                KVar v when _groupTerms.TryGetValue(v.Name, out var g) => (g.Elements, g.Lift, new KExpr[0]),
                KOp op when _groupTerms.TryGetValue(op.Op, out var g) => (g.Elements, g.Lift, op.Args),
                _ => throw new NotTranslated("LINQ: a sequence a definition doesn't give"),
            };
            if (q.Value == null)
            {
                var (was, inBinder, checking) = (_lift, _inBinder, _checking);
                _lift = lift;
                if (_lift.Count > 0)
                {
                    _inBinder++;
                    _checking = 0;
                }
                try
                {
                    at ??= _decl;
                    var elements = Compile(q, at);
                    element ??= q.ElementType ?? elements.Type;
                    var value = q.Value = LinqMapTerm("Ref");
                    if (_side > 0)
                    {
                        _sideValues.Add(q);
                    }
                    ShapeFact(AndAlso(NotNull(value), SequenceMade(value)), at);
                    ShapeFact(Eq(SequenceLength(value), elements.Length), at, SequenceLength(value));
                    var i = Atom();
                    ShapeFact(Over(KLit.Zero, elements.Length, i, Eq(SequenceElement(value, i, element), elements.Elem.At(i)), trigger: new[] { SequenceElement(value, i, element) }), at);
                }
                finally
                {
                    (_lift, _inBinder, _checking) = (was, inBinder, checking);
                }
            }
            return TermWith(q.Value, Indices(lift, read));
        }

        private readonly List<Qry> _sideValues = new List<Qry>();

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
            if (_checking > 0 || _side > 0 || _defining.Count == 0 || target.MethodKind == MethodKind.DelegateInvoke || SpecSymbols.IsSpecClass(target.ContainingType) ||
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
            if (m.MethodKind == MethodKind.DelegateInvoke && inv.Arguments.Length == 1 && inv.Instance != null && Unconverted(inv.Instance) is IParameterReferenceOperation once &&
                _boundParams.TryGetValue(once.Parameter.OriginalDefinition, out var function) && function is KVar indexed && _ofIndex.TryGetValue(indexed.Name, out var valueAt))
            {
                return valueAt.At(Spec(inv.Arguments[0].Value, result));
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
                // (what the body says of no index, a comprehension or a fold that doesn't name the index: read here, once,
                // before the index is bound. Read under it, it would be one of each index: a running sum of every prefix)
                var index = quantified.Symbol.Parameters[0];
                var closed = new List<IInvocationOperation>();
                foreach (var part in held.DescendantsAndSelf().OfType<IInvocationOperation>())
                {
                    if (IsQ(part.TargetMethod.ContainingType) && !closed.Any(c => part.Syntax.Span != c.Syntax.Span && c.Syntax.Span.Contains(part.Syntax.Span)) &&
                        !part.DescendantsAndSelf().OfType<IParameterReferenceOperation>().Any(x => SymbolEqualityComparer.Default.Equals(x.Parameter, index)))
                    {
                        closed.Add(part);
                        DefinitionOperation(part, result);
                    }
                }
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

        /// <summary>A fold's step: of what it has, and an element.</summary>
        private Func<KExpr, KExpr, KExpr> FoldStep(IOperation written, Func<KExpr> value, IMethodSymbol m)
        {
            if (Unconverted(written) is IDelegateCreationOperation { Target: IAnonymousFunctionOperation { Body.Operations: [IReturnOperation { ReturnedValue: { } stepped }] } fn })
            {
                var env = Captured();
                return (a, x) => InDefinition(env, () =>
                {
                    _boundParams[fn.Symbol.Parameters[0]] = a;
                    _boundParams[fn.Symbol.Parameters[1]] = x;
                    return Spec(stepped, null);
                });
            }
            if (value() is KVar name && _lambdaTerms.TryGetValue(name.Name, out var given))
            {
                return (a, x) => ApplyGiven(given, new List<KExpr> { a, x });
            }
            throw new NotTranslated("Q." + m.Name + " by what isn't a lambda");
        }

        private KExpr QOperation(IInvocationOperation inv, IParameterSymbol result)
        {
            var m = inv.TargetMethod;
            IOperation Op(int k) => inv.Arguments.First(a => a.Parameter.Ordinal == k).Value;
            KExpr A(int k) => Spec(Op(k), result);
            Qry S(int k) => QryOf(A(k));
            var element = Resolve(ElementOf(m.ReturnType));
            if (Stepping && StepOperation(m, A, S, () => FoldStep(Op(2), () => A(2), m)) is KExpr now)
            {
                return now;
            }
            switch (m.Name)
            {
                case "For":
                {
                    var fn = Unconverted(Op(1)) is IDelegateCreationOperation { Target: IAnonymousFunctionOperation body } ? body : throw new NotTranslated("Q.For of what isn't a lambda");
                    var value = fn.Body.Operations is [IReturnOperation { ReturnedValue: { } v }] ? v : throw new NotTranslated("Q.For of a lambda that isn't one expression");
                    var env = Captured();
                    var x = fn.Symbol.Parameters[0];
                    bool inTerm = TermOnly;
                    var source = S(0);
                    return QueryTerm(new QFor
                    {
                        Source = source,
                        ElementType = element,
                        Body = e => InDefinition(env, () =>
                        {
                            _boundParams[x] = ElementOfType(e, x.Type, source.ElementType);
                            _termOnly += inTerm ? 1 : 0;
                            try
                            {
                                return QryOf(Spec(value, null));
                            }
                            finally
                            {
                                _termOnly -= inTerm ? 1 : 0;
                            }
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
                // (a group: its key, and the comprehension its function gives for the key)
                case "Group":
                {
                    var fn = Unconverted(Op(1)) is IDelegateCreationOperation { Target: IAnonymousFunctionOperation { Body.Operations: [IReturnOperation { ReturnedValue: not null }] } of } ? of
                        : throw new NotTranslated("Q.Group of what isn't a lambda of one expression");
                    var key = A(0);
                    var elements = InDefinition(Captured(), () =>
                    {
                        _boundParams[fn.Symbol.Parameters[0]] = key;
                        return QryOf(Spec(((IReturnOperation)fn.Body.Operations[0]).ReturnedValue, null));
                    });
                    return GroupTerm(new Grp { Key = key, Elements = elements, KeyType = Resolve(m.TypeArguments[0]), ElementType = Resolve(m.TypeArguments[1]), At = _defining.Peek().At });
                }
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
                    (IOperation, IParameterSymbol, IParameterSymbol) key;
                    // (a key of the definition's own, a function of the element alone: x => x)
                    if (Unconverted(Op(1)) is IDelegateCreationOperation { Target: IAnonymousFunctionOperation { Body.Operations: [IReturnOperation { ReturnedValue: { } keyed }], Symbol.Parameters: [var of] } } &&
                        keyed.DescendantsAndSelf().All(o => o is not (IParameterReferenceOperation or ILocalReferenceOperation or IInstanceReferenceOperation) ||
                                                           o is IParameterReferenceOperation r && SymbolEqualityComparer.Default.Equals(r.Parameter, of)))
                    {
                        key = (keyed, of, null);
                    }
                    else if (A(1) is KVar name && _lambdaTerms.TryGetValue(name.Name, out var given))
                    {
                        key = given;
                    }
                    else
                    {
                        throw new NotTranslated("Q." + m.Name + " by what isn't a lambda the call gave, or a function of the element alone");
                    }
                    if (Op(2).ConstantValue is not { HasValue: true, Value: bool down })
                    {
                        throw new NotTranslated("Q." + m.Name + " in an order that isn't a constant");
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
                    var step = FoldStep(Op(2), () => A(2), m);
                    // (acc[0] the seed, acc[j + 1] the step of acc[j] and element j: a running value, Running. The step is
                    // read once, of an accumulator named here, which each layer's recurrence then has as the layer below;
                    // where its lambda is checked, at an arbitrary index, it is the accumulator there)
                    var folded = "q$acc" + _queryIds++;
                    var layers = RunningLayers(TypeOf(accumulator));
                    var (acc, kept) = ReadsOf(layers);
                    var next = OverBinder(s.Length, j => step(_checking > 0 ? kept(j) : new KVar(folded), s.Elem.At(j)), at);
                    Recurs(layers, KLit.Zero, seed, s.Length, (before, j) => KLet.Of(folded, before, next.At(j)), at);
                    if (m.Name == "Fold")
                    {
                        return acc(s.Length);
                    }
                    var i = Atom();
                    var scanned = new LSeq { Length = s.Length, Elem = KAbs.Of(i, acc(Plus(i, KLit.One))), Type = accumulator };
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
                        // (of the comprehension alone: of the bound indices it was made under, not of those this is read under)
                        var lift = _lift;
                        _lift = q.Lift ?? _lift;
                        try
                        {
                            unseen = Unseen(s.Length, KAbs.Of(earlier, later, SameValue(s.Elem.At(earlier), s.Elem.At(later), compared)), at);
                        }
                        finally
                        {
                            _lift = lift;
                        }
                        // (not kept from a reading that checks, on a path of its own: what is said there isn't said after)
                        if (_checking == 0 && _side == 0)
                        {
                            _unseen[q] = unseen;
                        }
                    }
                    return unseen.At(A(1));
                }
                case "Count":
                    return Compile(S(0), _defining.Peek().At).Length;
                case "At":
                {
                    var source = S(0);
                    return ElementOfType(Compile(source, _defining.Peek().At).Elem.At(A(1)), m.ReturnType, source.ElementType);
                }
                // (a sequence as one of objects: the same one, where its elements are references; a value as an object is
                // a box of it, a new object)
                case "Objects":
                {
                    var objects = A(0);
                    if (QryOf(objects)?.ElementType is not { } of || TypeOf(of) != "Ref")
                    {
                        throw new NotTranslated($"LINQ: a sequence of {QryOf(objects)?.ElementType?.ToDisplayString() ?? "values of a type not known"} read as objects");
                    }
                    return objects;
                }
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

        /// <summary>
        /// What the term being read has decided where it is: the condition of each c ? a : b around it (negated in
        /// b), and the left of each &amp;&amp; (and of each ||, negated). C# evaluates what is there only where these
        /// hold, so a lambda applied there is checked where they do (Applied).
        /// </summary>
        private readonly Stack<KExpr> _decided = new Stack<KExpr>();

        private KExpr Under(KExpr decided, Func<KExpr> term)
        {
            _decided.Push(decided);
            try
            {
                return term();
            }
            finally
            {
                _decided.Pop();
            }
        }

        /// <summary>A lambda a definition was given, applied to these values: checked of them (Applied), and its value.</summary>
        private KExpr ApplyGiven((IOperation body, IParameterSymbol p1, IParameterSymbol p2) lambda, List<KExpr> values)
        {
            if (Stepping && NotAppliedNow(lambda, values) is KExpr before)
            {
                return before;
            }
            Applied(lambda, values);
            _fromDefinition++;
            try
            {
                // (a library's call in it: a value of the element at this index, QuietValue)
                var index = values.Count == 1 && _boundIndex.Count > 0 && HasQuietCalls(lambda.body, 0) ? _boundIndex.Peek() : null;
                var value = OfProgram(() => ApplyBound(lambda, values[0], values.Count > 1 ? values[1] : index));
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

        /// <summary>The lambdas that make an object (MadeBy), by their bodies: what each makes.</summary>
        private readonly Dictionary<IOperation, (IObjectCreationOperation made, List<(ISymbol member, IOperation value)> members, IInvocationOperation through)> _makers =
            new Dictionary<IOperation, (IObjectCreationOperation, List<(ISymbol, IOperation)>, IInvocationOperation)>();

        /// <summary>What is allocated once the objects made in the comprehension being read are (MadeOfEach); null where none was made.</summary>
        private KExpr _madeAllocated;

        /// <summary>
        /// The object a lambda makes, of the element it is applied to: one for each index the lambda is applied under,
        /// a map of them (a new object of each element, of each pair of a join, of each element of each element).
        /// Different at different indices, none allocated before, its properties the values the lambda gives them, of
        /// that element. They are allocated where the comprehension has been read (MadeAreAllocated). Where the
        /// lambda's applications are being checked, at an arbitrary element on a path of its own, the lambda's own
        /// procedure makes the object: here it is some object.
        /// </summary>
        private KExpr MadeOfEach(IObjectCreationOperation made, List<(ISymbol member, IOperation value)> members, IInvocationOperation through)
        {
            var at = made.Syntax;
            KExpr Value(IOperation v) => InItsFile(v, () => _inDatabase == 0 && MakesOnly(v) ? MadeIn(v, through)
                : through != null ? WithInlined(through, null, _ => Spec(v, null)) : Spec(v, null));
            if ((_checking > 0 || _side > 0) && !(_step != null && _lift.Count == 0))
            {
                var some = Declare("t$" + _temps++, made.Type);
                Emit(KHavoc.Of(some));
                Emit(KAssume.Of(NotNull(new KVar(some)), Why.Library));
                return new KVar(some);
            }
            var one = NewOfEach(at);
            if (KernelTypes.Ef?.EntityOf(made.Type) is EfModel.Entity entity)
            {
                ShapeFact(Isa(one, entity), at);
            }
            foreach (var (member, value) in members)
            {
                _p.AddField(member.OriginalDefinition);
                ShapeFact(Eq(Member(member, one), Value(value)), at);
            }
            // (a constructor that runs only initializers: each field that has none, and the object's sets nothing, is its type's default)
            if (!(made.Initializer == null && PositionalRecord(made.Constructor)))
            {
                foreach (var f in InstanceFields(made.Type).Where(f => !IsTypeParameter(FieldType(f)) && !members.Any(m => SymbolEqualityComparer.Default.Equals(m.member.OriginalDefinition, f))))
                {
                    _p.AddField(f);
                    ShapeFact(Eq(new KField { Field = f, Instance = one, OnThis = false, At = _decl, InstanceAt = _decl }, Default(FieldType(f))), at);
                }
            }
            return one;
        }

        /// <summary>
        /// A new object of each index a lambda is applied under: a map of them, different at different indices, none
        /// null, none allocated before (nor made before it in this comprehension). What is allocated after is what
        /// was and these, each the object of its indices (MadeAreAllocated writes it).
        /// </summary>
        private KExpr NewOfEach(SyntaxNode at)
        {
            // (a loop's step makes one)
            if (_step != null && _lift.Count == 0)
            {
                var made = new KVar(Declare("t$" + _temps++, KernelTypes.Compilation.GetSpecialType(SpecialType.System_Object)));
                Emit(KHavoc.Of(made.Name));
                ShapeFact(AndAlso(NotNull(made), Not(Sel(AllocMap, made))), at);
                _p.AddModifies(AllocMap);
                _p.AddAnyWrite(AllocMap);
                Emit(KRow.Of(AllocMap, null, Store(new KVar(AllocMap), made, KLit.True)));
                return made;
            }
            if (_lift.Count == 0)
            {
                throw new NotTranslated("LINQ: an object made by a lambda that is applied to no element of a comprehension");
            }
            var lift = _lift.ToList();
            var one = LinqMapTerm("Ref");
            // (the index of each: an object is of one)
            var index = lift.Select(_ => (KExpr)new KVar(LinqMap("[Ref]int", lifted: true))).ToList();
            KExpr before = _madeAllocated ?? new KVar("$Alloc");
            KExpr fresh = AndAlso(NotNull(one), Not(Sel(before, one)));
            for (int k = 0; k < lift.Count; k++)
            {
                fresh = AndAlso(fresh, Eq(Sel(index[k], one), lift[k].atom));
            }
            ShapeFact(fresh, at);
            // (allocated after: what was, and these, each the object of its index)
            var r = new KVar("r$");
            var of = lift.Select((b, k) => (index: b.atom, value: (KExpr)Sel(index[k], r))).ToList();
            KExpr mine = Ne(r, KLit.Null);
            for (int k = 0; k < lift.Count; k++)
            {
                mine = AndAlso(mine, Between(TermWith(lift[k].lo, of), Sel(index[k], r), TermWith(lift[k].hi, of)));
            }
            mine = AndAlso(mine, Eq(TermWith(one, of), r));
            var after = new KVar(LinqMap("[Ref]bool", lifted: true));
            _lift = new List<(KVar, KExpr, KExpr)>();
            try
            {
                ShapeFact(KQuant.ForAll("r$", "Ref", Eq(Sel(after, r), OrElse(Sel(before, r), mine))), at);
            }
            finally
            {
                _lift = lift;
            }
            _madeAllocated = after;
            return one;
        }

        /// <summary>
        /// The object a member's value makes (MakesOnly), of each object a lambda makes: a class of the program's, made
        /// as the lambda's own is; a library's collection, a new one of which its constructor's contract holds.
        /// </summary>
        private KExpr MadeIn(IOperation value, IInvocationOperation through)
        {
            if (CollectionMade(value) is not var (constructor, arguments))
            {
                var inner = (IObjectCreationOperation)Unconverted(value);
                return MadeOfEach(inner, MembersMade(inner, out _), through);
            }
            var at = value.Syntax;
            var type = (INamedTypeSymbol)constructor.ContainingType;
            foreach (var m in ModelsOf(type))
            {
                _p.Models[m.Name] = m;
            }
            // (the contract as the constructor's own procedure has it, of this collection's type arguments: Signature)
            var signature = Signature(constructor, _contractOf(constructor.OriginalDefinition), _isFunction, _literal, _contractOf);
            var given = new Dictionary<string, KExpr>();
            for (int k = 0; k < arguments.Count && k < constructor.Parameters.Length; k++)
            {
                given[Local(constructor.Parameters[k])] = Spec(arguments[k], null);
            }
            var one = NewOfEach(at);
            given["result"] = one;
            ShapeFact(AndAlso(new KOp("$coll", one), Not(new KOp("$arr", one))), at);
            KExpr Here(KExpr clause) => clause.Rewrite(x => x is KVar v && given.TryGetValue(v.Name, out var held) ? held : null);
            foreach (var requires in signature.Requires)
            {
                CheckPrecondition(Here(requires.Expr), requires.At.ToString(), at, type.Name);
            }
            foreach (var ensures in signature.Ensures)
            {
                ShapeFact(Here(ensures.Expr), at);
            }
            return one;
        }

        /// <summary>The comprehension has been read: the objects its lambdas made (MadeOfEach) are allocated, and no other.</summary>
        private void MadeAreAllocated()
        {
            if (_madeAllocated == null || _lift.Count > 0 || TermOnly || _checking > 0 || _side > 0)
            {
                return;
            }
            _p.AddModifies("$Alloc");
            _p.AddAnyWrite("$Alloc");
            Emit(KRow.Of("$Alloc", null, _madeAllocated));
            _madeAllocated = null;
        }

        /// <summary>
        /// A lambda's body of these values, its parameters bound to them (not let: a value may be a comprehension or a
        /// group, which the body reads as one, and what a call in the body says is said of the values).
        /// </summary>
        private KExpr ApplyBound((IOperation body, IParameterSymbol p1, IParameterSymbol p2) f, KExpr x, KExpr i)
        {
            var held = new Dictionary<IParameterSymbol, KExpr>(_boundParams, SymbolEqualityComparer.Default);
            var outer = _applyIndex;
            bool quiet = i != null && f.p2 == null && _inDatabase == 0;
            _applying++;
            _applyIndex = i;
            _quietCalls += quiet ? 1 : 0;
            _boundParams[f.p1] = x;
            if (f.p2 != null)
            {
                _boundParams[f.p2] = i ?? throw new NotTranslated("a lambda of an index");
            }
            try
            {
                return _makers.TryGetValue(f.body, out var maker) ? MadeOfEach(maker.made, maker.members, maker.through) : Spec(f.body, null);
            }
            finally
            {
                _quietCalls -= quiet ? 1 : 0;
                _applying--;
                _applyIndex = outer;
                _boundParams.Clear();
                foreach (var (p, v) in held)
                {
                    _boundParams[p] = v;
                }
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
                var lift = _lift;
                _lift = new List<(KVar, KExpr, KExpr)>(lift) { (i, from, to) };
                try
                {
                    body = term(i);
                }
                finally
                {
                    _lift = lift;
                    _boundIndex.Pop();
                }
                if (_applications > applications && here && !TermOnly)
                {
                    SideBegins();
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
                    SideEnds();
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
            // (a loop's step that reads its element: checked where the loop moved on to it)
            if (_step is { Quiet: true })
            {
                return;
            }
            _applications++;
            if (TermOnly)
            {
                return;
            }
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
            // (given a comprehension, or a group: the value it is to a parameter of its kind, a group or a sequence;
            // to any other parameter there is no value to call it with, so the lambda is checked on its own, of any)
            values = new List<KExpr>(values);
            for (int k = 0; k < values.Count && k < lambda.Parameters.Length; k++)
            {
                var taken = lambda.Parameters[k].Type;
                if (QueryOf(values[k]) == null || GroupOf(values[k]) != null && IsLinqGroup(taken))
                {
                    continue;
                }
                if (!IsSequence(taken) || ElementOf(taken) is not ITypeSymbol element || !InSubset(element))
                {
                    _p.UncheckedLambdas.Add(lambda.OriginalDefinition);
                    return;
                }
                values[k] = SequenceValue(values[k], element, lambda.DeclaringSyntaxReferences.FirstOrDefault()?.GetSyntax() ?? _defining.Peek().At);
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
            // (on a path of its own, where what the term has decided around it holds)
            bool own = _checking == 0 || _decided.Count > 0;
            var at = lambda.DeclaringSyntaxReferences.FirstOrDefault()?.GetSyntax() ?? _defining.Peek().At;
            if (own)
            {
                SideBegins();
                foreach (var decided in _decided.Reverse())
                {
                    Emit(KSpecStmt.AssumedFree(decided, at));
                }
            }
            var given = new List<KExpr>();
            for (int k = 0; k < values.Count; k++)
            {
                // (a value that is a term, another lambda's or a sequence's element: said of a variable, not computed)
                var x = Declare("t$" + _temps++, lambda.Parameters[k].Type);
                Emit(KHavoc.Of(x));
                ShapeFact(Eq(new KVar(x), values[k]), at);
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
                Applies = true,
                Result = lambda.ReturnsVoid ? null : Declare("t$" + _temps++, lambda.ReturnType),
                At = at,
            });
            if (own)
            {
                SideEnds();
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
                    // (what it yields that is a group, or a comprehension of its own: read too, which checks the lambdas
                    // applied in it at an arbitrary element of it)
                    case QYield y:
                    {
                        var yielded = new Yielded(this);
                        yielded.Visit(y.Value);
                        foreach (var of in yielded.Found)
                        {
                            Compile(of, at);
                        }
                        return;
                    }
                    default:
                        return;
                }
            }
        }

        /// <summary>The comprehensions a term has in it: those it stands for, and its groups' elements.</summary>
        private sealed class Yielded : KRewriter
        {
            private readonly Lowering _lowering;
            public readonly List<Qry> Found = new List<Qry>();

            public Yielded(Lowering lowering)
            {
                _lowering = lowering;
            }

            protected override KExpr VisitVar(KVar v)
            {
                if (_lowering.QueryOf(v) is Qry q)
                {
                    Found.Add(q);
                }
                return v;
            }

            protected override KExpr Rebuild(KExpr e)
            {
                if (e is KOp && _lowering.QueryOf(e) is Qry q)
                {
                    Found.Add(q);
                }
                return base.Rebuild(e);
            }
        }

        // ------------------------------------------------------------------ compiling

        private LSeq NoElements(ITypeSymbol elementType) =>
            new LSeq { Length = KLit.Zero, Elem = KAbs.Of(Atom(), Default(elementType) ?? KLit.Zero), Type = elementType };

        /// <summary>
        /// Side paths being written (a lambda's check at an arbitrary element): what is compiled there is said there,
        /// not after, so it is compiled again where it is read after.
        /// </summary>
        private int _side;
        private readonly List<Qry> _sideCompiled = new List<Qry>();

        /// <summary>For each side path open, the innermost last: how much had been compiled where it began.</summary>
        private readonly Stack<(int compiled, int groups, int values)> _sideFrom = new Stack<(int, int, int)>();

        private void SideBegins()
        {
            Emit(new KSide());
            _side++;
            _sideFrom.Push((_sideCompiled.Count, _sideGroups.Count, _sideValues.Count));
        }

        private void SideEnds()
        {
            Emit(new KSide { End = true });
            _side--;
            var (compiled, groups, values) = _sideFrom.Pop();
            foreach (var q in _sideCompiled.Skip(compiled))
            {
                q.Compiled = null;
            }
            _sideCompiled.RemoveRange(compiled, _sideCompiled.Count - compiled);
            foreach (var g in _sideGroups.Skip(groups))
            {
                g.Value = null;
            }
            _sideGroups.RemoveRange(groups, _sideGroups.Count - groups);
            foreach (var q in _sideValues.Skip(values))
            {
                q.Value = null;
            }
            _sideValues.RemoveRange(values, _sideValues.Count - values);
        }

        /// <summary>A comprehension's sequence (once for each comprehension).</summary>
        private LSeq Compile(Qry q, SyntaxNode at)
        {
            if (q.Compiled != null)
            {
                return q.Compiled;
            }
            if (q is QSeq { Again: { } again })
            {
                return Stepping ? Now(q) : OfProgram(again);
            }
            // (at a loop's step, all of a comprehension isn't what the loop is given)
            if (Stepping && !q.InTerm && q is not (QSeq { Unknown: false } or QYield or QEmpty))
            {
                throw new NotTranslated("LINQ: a step that reads all of a comprehension");
            }
            if (_side > 0)
            {
                _sideCompiled.Add(q);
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
            // (of the bound indices it was made under, not of those it happens to be read under: a source named in a
            // comprehension's body is one sequence, not one for each element)
            var (lift, inBinder, checking) = (_lift, _inBinder, _checking);
            _lift = q.Lift ?? _lift;
            if (_lift.Count > 0)
            {
                _inBinder++;
                _checking = 0;
            }
            _termOnly += q.InTerm ? 1 : 0;
            try
            {
                return CompileHere(q, at);
            }
            finally
            {
                _termOnly -= q.InTerm ? 1 : 0;
                (_lift, _inBinder, _checking) = (lift, inBinder, checking);
            }
        }

        private LSeq CompileHere(Qry q, SyntaxNode at)
        {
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
            // (of each element of another comprehension, it is checked where that one is, at an arbitrary element of it)
            if (_lambdaTerms.Count > 0 && _lift.Count == 0 && !TermOnly)
            {
                var (block, written, calls) = (_block, _block.Stmts.Count, _appliedCalls);
                SideBegins();
                var any = Declare("t$" + _temps++, KernelTypes.Compilation.GetSpecialType(SpecialType.System_Int32));
                Emit(KHavoc.Of(any));
                Emit(KAssume.Of(Between(KLit.Zero, new KVar(any), length), Why.Made));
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
                SideEnds();
                if (_appliedCalls == calls && ReferenceEquals(block, _block))
                {
                    block.Stmts.RemoveRange(written, block.Stmts.Count - written);
                }
            }
            return CompileShape(length, rest, elementType, at);
        }

        private LSeq CompileShape(KExpr length, Func<KExpr, Qry> rest, ITypeSymbol elementType, SyntaxNode at)
        {
            // (the rest at a bound index, read once, under it: a term of the index, nothing checked. What is compiled
            // there is of every such index, and what is read is carried to another index by substitution, not read again:
            // read twice, a comprehension in it would be two)
            var (lift, checking) = (_lift, _checking);
            var integer = KernelTypes.Compilation.GetSpecialType(SpecialType.System_Int32);
            var a = Atom();
            void Under(KVar index, KExpr upTo) => _lift = new List<(KVar, KExpr, KExpr)>(lift) { (index, KLit.Zero, upTo) };
            _checking = 0;
            _inBinder++;
            _boundIndex.Push(a);
            try
            {
                Under(a, length);
                var shape = rest(a);
                for (int steps = 0; steps < 64; steps++)
                {
                    switch (shape)
                    {
                        case QYield y:
                            return new LSeq { Length = length, Elem = KAbs.Of(a, y.Value), Type = elementType };
                        case QEmpty _:
                            return NoElements(elementType);
                        case QIf _:
                        {
                            // (conditions in a row are one: the indices where they hold, then what is under them there)
                            KExpr condition = null;
                            var then = shape;
                            while (then is QIf c)
                            {
                                condition = condition == null ? c.Condition : AndAlso(condition, c.Condition);
                                then = c.Then;
                            }
                            _lift = lift;
                            var index = Atom();
                            var kept = FilterAt(new LSeq { Length = length, Elem = KAbs.Of(index, index), Type = integer }, KAbs.Of(a, condition), at);
                            var before = length;
                            length = kept.Length;
                            var next = Atom();
                            Under(next, length);
                            shape = QryWith(then, a, kept.Elem.At(next), new List<(KVar, KExpr, KExpr)>(lift) { (a, KLit.Zero, before) });
                            _boundIndex.Pop();
                            _boundIndex.Push(a = next);
                            continue;
                        }
                        case QFor { Source: QYield y } x:
                            shape = x.Body(y.Value);
                            continue;
                        case QFor { Source: QEmpty _ }:
                            return NoElements(elementType);
                        case QFor { Source: QIf c } x:
                            shape = new QIf { Condition = c.Condition, Then = new QFor { Source = c.Then, Body = x.Body, ElementType = x.ElementType }, ElementType = x.ElementType };
                            continue;
                        case QFor { Source: QFor y } x:
                            shape = new QFor { Source = y.Source, Body = e => new QFor { Source = y.Body(e), Body = x.Body, ElementType = x.ElementType }, ElementType = x.ElementType };
                            continue;
                        // (each index's source, one after another: the same for every index, or one of each)
                        case QFor { Source: QSeq } first:
                        {
                            var inner = Compile(first.Source, at);
                            // (its body, of an element of the source of an index: under both)
                            var (within, next) = (Atom(), Atom());
                            _lift = new List<(KVar, KExpr, KExpr)>(lift) { (a, KLit.Zero, length), (within, KLit.Zero, inner.Length) };
                            _boundIndex.Push(next);
                            Qry body;
                            try
                            {
                                body = first.Body(inner.Elem.At(within));
                            }
                            finally
                            {
                                _boundIndex.Pop();
                            }
                            _lift = lift;
                            var index = Atom();
                            var indices = new LSeq { Length = length, Elem = KAbs.Of(index, index), Type = integer };
                            var flat = Flatten(indices, a, inner, at, out var outer, out var offset, whole: !(first.Source is QSeq { OfEach: true }));
                            var before = length;
                            length = flat.Length;
                            Under(next, length);
                            shape = QryWith(body, new List<(KVar, KExpr)> { (within, offset.At(next)), (a, outer.At(next)) },
                                new List<(KVar, KExpr, KExpr)>(lift) { (a, KLit.Zero, before), (within, KLit.Zero, inner.Length) });
                            _boundIndex.Pop();
                            _boundIndex.Push(a = next);
                            continue;
                        }
                        default:
                            throw new NotTranslated("LINQ: a comprehension of this shape");
                    }
                }
                throw new NotTranslated("LINQ: a comprehension without a normal form");
            }
            finally
            {
                _boundIndex.Pop();
                _inBinder--;
                _checking = checking;
                _lift = lift;
            }
        }

        /// <summary>
        /// A comprehension read at bound indices, of other values of them: its terms with the values for them, what
        /// was compiled of it at the values (compiled of every index), and what it reads later read under the indices
        /// first. One made outside the indices doesn't depend on them: itself.
        /// </summary>
        private Qry QryWith(Qry q, KVar index, KExpr value, List<(KVar, KExpr, KExpr)> under = null) => QryWith(q, new List<(KVar, KExpr)> { (index, value) }, under);

        /// <param name="under">The indices the comprehension was read under, with their ranges, where it doesn't say (it is none a term names): what it reads later is read under them.</param>
        private Qry QryWith(Qry q, List<(KVar index, KExpr value)> at, List<(KVar, KExpr, KExpr)> under = null)
        {
            bool Given(KVar atom) => at.Any(s => s.index.Name == atom.Name);
            if (at.Count == 0 || q.Lift != null && !q.Lift.Any(b => Given(b.atom)))
            {
                return q;
            }
            // (what it reads later, a For's body: under the indices it was made under too, then of the values)
            Qry Later(Func<Qry> read)
            {
                var lift = _lift;
                _lift = new List<(KVar, KExpr, KExpr)>(lift);
                // (a lambda it applies then may read a variable bound to a value of these indices: what it makes is of them)
                _lift.AddRange((q.Lift ?? under ?? lift).Where(b => !lift.Any(x => x.atom.Name == b.atom.Name)));
                try
                {
                    return QryWith(read(), at, under);
                }
                finally
                {
                    _lift = lift;
                }
            }
            Qry r = q switch
            {
                // (a sequence of its own: as it is compiled of the indices it was made under, at the values)
                QSeq s => new QSeq { Make = () => SeqWith(Compile(q, null), at), OfEach = s.OfEach },
                QFor f => new QFor { Source = QryWith(f.Source, at, under), Body = e => Later(() => f.Body(e)) },
                QIf c => new QIf { Condition = TermWith(c.Condition, at), Then = QryWith(c.Then, at, under) },
                QYield y => new QYield { Value = TermWith(y.Value, at) },
                QEmpty _ => new QEmpty(),
                QSort x => new QSort { Source = QryWith(x.Source, at, under), Keys = x.Keys },
                _ => throw new NotTranslated("LINQ: a comprehension"),
            };
            r.ElementType = q.ElementType;
            r.InTerm = q.InTerm;
            r.Compiled = q.Compiled == null ? null : SeqWith(q.Compiled, at);
            if (q.Lift != null)
            {
                // (it depends on what the values do, of the indices bound here: those in place of the first it had a value for)
                var mentioned = _lift.Where(b => !q.Lift.Any(x => x.atom.Name == b.atom.Name) && at.Any(s => Mentions(s.value, b.atom))).ToList();
                r.Lift = new List<(KVar, KExpr, KExpr)>();
                foreach (var b in q.Lift)
                {
                    if (!Given(b.atom))
                    {
                        r.Lift.Add((b.atom, TermWith(b.lo, at), TermWith(b.hi, at)));
                    }
                    else if (mentioned != null)
                    {
                        r.Lift.AddRange(mentioned);
                        mentioned = null;
                    }
                }
            }
            return r;
        }

        /// <summary>A term read at bound indices, of other values of them (all at once: a value may be of another's name).</summary>
        private KExpr TermWith(KExpr term, List<(KVar index, KExpr value)> at)
        {
            var with = term;
            if (at.Count == 1)
            {
                with = Nameless.Substitute(with, at[0].index, at[0].value);
            }
            else
            {
                var own = at.Select(_ => Atom()).ToList();
                for (int k = 0; k < at.Count; k++)
                {
                    with = Nameless.Substitute(with, at[k].index, own[k]);
                }
                for (int k = 0; k < at.Count; k++)
                {
                    with = Nameless.Substitute(with, own[k], at[k].value);
                }
            }
            if (_sequenceTerms.TryGetValue(term, out var type))
            {
                _sequenceTerms[with] = type;
            }
            return with;
        }

        private LSeq SeqWith(LSeq s, List<(KVar index, KExpr value)> at)
        {
            if (at.Count == 1)
            {
                return s.With(at[0].index, at[0].value);
            }
            var own = at.Select(_ => Atom()).ToList();
            for (int k = 0; k < at.Count; k++)
            {
                s = s.With(at[k].index, own[k]);
            }
            for (int k = 0; k < at.Count; k++)
            {
                s = s.With(own[k], at[k].value);
            }
            return s;
        }

        private static bool Mentions(KExpr term, KVar atom)
        {
            var seen = new Seen(atom.Name);
            seen.Visit(term);
            return seen.Found;
        }

        private sealed class Seen : KRewriter
        {
            private readonly string _name;
            public bool Found;

            public Seen(string name)
            {
                _name = name;
            }

            protected override KExpr VisitVar(KVar v)
            {
                Found |= v.Name == _name;
                return v;
            }
        }
    }
}
