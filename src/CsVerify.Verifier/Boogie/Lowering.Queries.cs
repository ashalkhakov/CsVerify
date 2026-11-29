using System;
using System.Collections.Generic;
using System.Linq;
using CsVerify.Analyzers;
using Microsoft.CodeAnalysis;
using Microsoft.CodeAnalysis.CSharp.Syntax;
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

        private readonly Stack<DefinitionRun> _defining = new Stack<DefinitionRun>();

        /// <summary>The comprehensions and the program's lambdas a definition's terms stand for, by the term's name.</summary>
        private readonly Dictionary<string, Qry> _queryTerms = new Dictionary<string, Qry>();
        private readonly Dictionary<string, (IOperation body, IParameterSymbol p1, IParameterSymbol p2)> _lambdaTerms =
            new Dictionary<string, (IOperation, IParameterSymbol, IParameterSymbol)>();
        private int _queryIds;

        /// <summary>Q's constructs this reads: the comprehension's, and a sequence's count and elements.</summary>
        private static readonly HashSet<string> Constructs = new HashSet<string> { "For", "If", "Yield", "Empty", "Range", "Count", "At" };

        [ThreadStatic] private static Dictionary<IMethodSymbol, bool> _readable;

        private static bool IsQ(ITypeSymbol t) => SpecSymbols.IsCsVerifyType(t, "Q");

        private static bool IsDefinitions(ITypeSymbol t) => t != null && SpecSymbols.HasAttribute(t, "ComprehensionsAttribute");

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
            bool ok = block != null && block.Operations.Length > 0 && block.Operations[^1] is IReturnOperation { ReturnedValue: not null } &&
                      block.Operations.Take(block.Operations.Length - 1).All(s =>
                          s is IExpressionStatementOperation { Operation: IInvocationOperation { TargetMethod: { Name: "Requires" } rm } } && SpecSymbols.IsSpecClass(rm.ContainingType) ||
                          s is IVariableDeclarationGroupOperation { Declarations: [{ Declarators: [var d] } g] } && (d.Initializer ?? g.Initializer) != null);
            foreach (var op in ok ? block.Descendants() : Enumerable.Empty<IOperation>())
            {
                switch (op)
                {
                    case IInvocationOperation { TargetMethod: var m } when IsQ(m.ContainingType):
                        ok &= Constructs.Contains(m.Name);
                        break;
                    case IInvocationOperation { TargetMethod: var m } when IsDefinitions(m.ContainingType):
                        ok &= Readable(m.OriginalDefinition);
                        break;
                    case IInvocationOperation { TargetMethod: var m }:
                        ok &= m.MethodKind == MethodKind.DelegateInvoke || SpecSymbols.IsSpecClass(m.ContainingType) && m.Name == "Requires" ||
                              m.ContainingType?.ToDisplayString() == "System.Math" && m.Name is "Min" or "Max";
                        break;
                    // (a value of a type of its own, a tuple of a T: the definition's types aren't the call's yet)
                    case ITupleOperation or IObjectCreationOperation or IAnonymousObjectCreationOperation:
                        ok = false;
                        break;
                    case IAnonymousFunctionOperation fn:
                    {
                        IOperation up = fn.Parent;
                        while (up is IDelegateCreationOperation or IConversionOperation)
                        {
                            up = up.Parent;
                        }
                        ok &= up is IArgumentOperation { Parameter.Ordinal: 1, Parent: IInvocationOperation { TargetMethod: { Name: "For" } fm } } && IsQ(fm.ContainingType) &&
                              !fn.Descendants().OfType<IInvocationOperation>().Any(inner => inner.TargetMethod.Name == "For" && IsQ(inner.TargetMethod.ContainingType));
                        break;
                    }
                }
            }
            return _readable[definition] = ok;
        }

        /// <summary>
        /// A call of a member with a definition this reads, of LINQ to Objects: the sequence it gives (an LSeq) or its
        /// value (a KExpr), its definition run on the call's arguments. Null where there is none, or where an argument
        /// is one a definition isn't run on (a lambda that isn't a function of its arguments): the call is then read
        /// as it was before definitions were.
        /// </summary>
        private object ReadByDefinition(IInvocationOperation call, bool sequence)
        {
            if (_inDatabase > 0 || _applying > 0 || _inBinder > 0 || _cfgBlock == null || KernelTypes.QueryOf?.Invoke(call.TargetMethod) is not IMethodSymbol definition ||
                !Readable(definition) || sequence != definition.ReturnType is INamedTypeSymbol { Name: "IEnumerable" or "IOrderedEnumerable" })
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
                if (MadeSelector(given[k]) != null || PureLambda(given[k]) is not { } lambda || HasQuietCalls(lambda.body, 0))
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
                    values.Add(QueryTerm(new QSeq { Make = () => Sequence(arg), ElementType = ElementOf(Unconverted(arg).Type) }));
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
            var value = RunDefinition(definition, values, call.TargetMethod.ReducedFrom ?? call.TargetMethod, call.Syntax, called: true);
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
            for (int k = 0; k < definition.TypeParameters.Length && k < constructed.TypeArguments.Length; k++)
            {
                run.Types[definition.TypeParameters[k]] = outer == null ? constructed.TypeArguments[k] : Resolve(constructed.TypeArguments[k]);
            }
            var env = new DefinitionEnv
            {
                Params = definition.Parameters.Select((p, k) => (p, v: values[k])).ToDictionary(x => x.p, x => x.v, (IEqualityComparer<IParameterSymbol>)SymbolEqualityComparer.Default),
                Locals = new Dictionary<ILocalSymbol, KExpr>(SymbolEqualityComparer.Default),
                Run = run,
            };
            return InDefinition(env, () =>
            {
                foreach (var s in block.Operations)
                {
                    switch (s)
                    {
                        case IExpressionStatementOperation { Operation: IInvocationOperation requires }:
                        {
                            var said = requires.Arguments[0].Value;
                            CheckPrecondition(Spec(said, null), said.Syntax.ToString(), run.At, run.Member);
                            break;
                        }
                        case IVariableDeclarationGroupOperation { Declarations: [{ Declarators: [var d] } g] }:
                            _bound[d.Symbol] = Spec((d.Initializer ?? g.Initializer).Value, null);
                            break;
                        case IReturnOperation { ReturnedValue: { } result }:
                            return Spec(result, null);
                    }
                }
                throw new NotTranslated("LINQ's " + definition.Name + ": a definition without a value");
            });
        }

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
            term is KVar v && _queryTerms.TryGetValue(v.Name, out var q) ? q : throw new NotTranslated("LINQ: a sequence a definition doesn't give");

        /// <summary>
        /// Inside a definition: one of the lambdas it was given, applied; another member's definition, run here; one of
        /// Q's constructs. Null for any other call.
        /// </summary>
        private KExpr DefinitionOperation(IInvocationOperation inv, IParameterSymbol result)
        {
            var m = inv.TargetMethod;
            if (m.MethodKind == MethodKind.DelegateInvoke && inv.Instance != null && Unconverted(inv.Instance) is IParameterReferenceOperation given &&
                _boundParams.TryGetValue(given.Parameter.OriginalDefinition, out var bound) && bound is KVar name && _lambdaTerms.TryGetValue(name.Name, out var lambda))
            {
                var a = inv.Arguments.OrderBy(x => x.Parameter.Ordinal).Select(x => Spec(x.Value, result)).ToList();
                Applied(lambda, a);
                _fromDefinition = true;
                try
                {
                    return Apply(lambda, a[0], a.Count > 1 ? a[1] : null);
                }
                finally
                {
                    _fromDefinition = false;
                }
            }
            if (IsDefinitions(m.ContainingType))
            {
                var values = m.OriginalDefinition.Parameters.Select(p => Spec(inv.Arguments.First(a => a.Parameter.Ordinal == p.Ordinal).Value, result)).ToList();
                return RunDefinition(m.OriginalDefinition, values, m, inv.Syntax);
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
                    var range = new LSeq { Length = Ite(Lt(lo, hi), Minus(hi, lo), KLit.Zero), Elem = KAbs.Of(at, Plus(lo, at)), Type = element };
                    return QueryTerm(new QSeq { Make = () => range, ElementType = element });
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
        private int _inBinder, _checking, _applications;

        /// <summary>A lambda is applied by a definition (not by a case of Lowering.Linq, whose lambdas are verified on their own).</summary>
        private bool _fromDefinition;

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
        private void CheckRest(Qry rest)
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
                    case QFor _:
                        throw new NotTranslated("LINQ: a sequence made for each element");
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
            switch (q)
            {
                case QSeq s:
                    return q.Compiled = s.Make();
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
                    // for-for
                    case QFor inner:
                    {
                        var (first, second) = (inner.Body, body);
                        source = inner.Source;
                        body = x => new QFor { Source = first(x), Body = second, ElementType = q.ElementType };
                        continue;
                    }
                }
                break;
            }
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
            var unbound = rest;
            rest = i =>
            {
                _inBinder++;
                try
                {
                    return unbound(i);
                }
                finally
                {
                    _inBinder--;
                }
            };
            for (int steps = 0; steps < 64; steps++)
            {
                var each = rest;
                int applications = _applications;
                var shape = rest(Atom());
                // (what the lambdas applied in it must show, of an arbitrary index: once, for the comprehension as given)
                if (steps == 0 && _applications > applications && _checking == 0)
                {
                    Emit(new KSide());
                    var any = Declare("t$" + _temps++, KernelTypes.Compilation.GetSpecialType(SpecialType.System_Int32));
                    Emit(KHavoc.Of(any));
                    Emit(KAssume.Of(Between(KLit.Zero, new KVar(any), length)));
                    _checking++;
                    try
                    {
                        CheckRest(rest(new KVar(any)));
                    }
                    finally
                    {
                        _checking--;
                    }
                    Emit(new KSide { End = true });
                }
                switch (shape)
                {
                    case QYield _:
                    {
                        var i = Atom();
                        return new LSeq { Length = length, Elem = KAbs.Of(i, ((QYield)each(i)).Value), Type = elementType };
                    }
                    case QEmpty _:
                        return NoElements(elementType);
                    case QIf _:
                    {
                        KExpr Condition(KExpr i)
                        {
                            KExpr c = KLit.True;
                            for (var r = each(i); r is QIf x; r = x.Then)
                            {
                                c = AndAlso(c, x.Condition);
                            }
                            return c;
                        }
                        Qry Then(KExpr i)
                        {
                            var r = each(i);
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
                    default:
                        throw new NotTranslated("LINQ: a sequence made for each element");
                }
            }
            throw new NotTranslated("LINQ: a comprehension without a normal form");
        }
    }
}
