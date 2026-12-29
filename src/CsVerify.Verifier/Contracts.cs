using System.Collections.Generic;
using System.Linq;
using CsVerify.Analyzers;
using Microsoft.CodeAnalysis;
using Microsoft.CodeAnalysis.CSharp.Syntax;
using Microsoft.CodeAnalysis.Operations;

namespace CsVerify.Verifier
{
    /// <summary>A postcondition: an expression, optionally the body of <c>r =&gt; ...</c> whose parameter is the result.</summary>
    public sealed class Postcondition
    {
        public IOperation Expr;
        public IParameterSymbol ResultParameter;
        public SyntaxNode Syntax;
        /// <summary>
        /// For a postcondition inherited by an override that weakened the precondition: the base's preconditions,
        /// under which alone the base promised it (evaluated in the entry state).
        /// </summary>
        public IReadOnlyList<IOperation> Guard;

        /// <summary>This postcondition, promised only under these preconditions.</summary>
        public Postcondition Guarded(IReadOnlyList<IOperation> guard) => new Postcondition
        {
            Expr = Expr,
            ResultParameter = ResultParameter,
            Syntax = Syntax,
            Guard = guard,
        };
    }

    /// <summary>
    /// The frame of a member that gives no Spec.Modifies. Inferred: what the effects analysis finds its code writes.
    /// Of a member whose body a call doesn't choose (an interface's, an abstract or a virtual one), as Dafny's of a
    /// method with no modifies clause: Nothing; a setter's, which stands for a field's write, Self (its object).
    /// </summary>
    public enum FrameDefault { Inferred, Nothing, Self }

    /// <summary>A method's contract, read from the Spec.* statements at the top level of its body.</summary>
    public sealed class Contract
    {
        public IMethodSymbol Method;
        public SyntaxNode Declaration;
        public SemanticModel Model;
        /// <summary>The effective precondition: the method's own, or else the one it inherits; and its guards' (Guard.Of says which).</summary>
        public readonly List<IOperation> Requires = new List<IOperation>();
        /// <summary>A local of the body that a contract names (CSV0014): the contract has no meaning, nothing is translated.</summary>
        public string BodyLocal;
        /// <summary>Its guards (Guards) have been read, and are among its preconditions.</summary>
        internal bool WithGuards;
        /// <summary>The effective postcondition: its own and everything it inherits.</summary>
        public readonly List<Postcondition> Ensures = new List<Postcondition>();
        /// <summary>Spec.EnsuresOnThrow&lt;E&gt;(cond): what holds if the method exits by throwing an E.</summary>
        public readonly List<(ITypeSymbol exception, IOperation condition, SyntaxNode syntax)> ThrowEnsures = new List<(ITypeSymbol, IOperation, SyntaxNode)>();
        /// <summary>The preconditions written on this method itself (or its contract class).</summary>
        public readonly List<IOperation> OwnRequires = new List<IOperation>();
        /// <summary>The members it overrides or implements (their effective contracts), which it must honour.</summary>
        public readonly List<Contract> Bases = new List<Contract>();
        /// <summary>The frames (Spec.Modifies) of the members it overrides: its own frame must lie within each.</summary>
        public readonly List<(Contract Base, IOperation Frame)> BaseModifies = new List<(Contract, IOperation)>();
        /// <summary>Its frame where it gives no Spec.Modifies and inherits none; and the default frames of the members it overrides.</summary>
        public FrameDefault Default;
        public readonly List<(Contract Base, FrameDefault Frame)> BaseDefaults = new List<(Contract, FrameDefault)>();
        /// <summary>Methods whose parameters stand for this one's in the specifications (a contract class's method, bases).</summary>
        public readonly List<IMethodSymbol> Aliases = new List<IMethodSymbol>();
        /// <summary>The preconditions that code evaluated before (a filter a LINQ lambda comes after): where one held, it was defined.</summary>
        public readonly HashSet<IOperation> Evaluated = new HashSet<IOperation>();
        /// <summary>The termination measure's components, compared lexicographically; null without Spec.Decreases.</summary>
        public IReadOnlyList<IOperation> Decreases;
        /// <summary>
        /// Does the frame have every object of a type (ObjSet.Any&lt;T&gt;()), or does one it lies within? It doesn't say
        /// which of them the method changes, so its caller can't answer for them.
        /// </summary>
        public bool ModifiesAny => BaseModifies.Select(b => b.Frame).Append(Modifies).Any(f => f != null && f.DescendantsAndSelf().Any(o =>
            o is IInvocationOperation { TargetMethod: { Name: "Any", TypeArguments.Length: 1 } any } && SpecSymbols.IsObjSet(any.ContainingType)));

        /// <summary>Is its frame said to be none, Spec.Modifies(ObjSet.Empty)?</summary>
        public bool ModifiesNothing => Modifies is IPropertyReferenceOperation { Property: { Name: "Empty", IsStatic: true } none } && SpecSymbols.IsObjSet(none.ContainingType);

        /// <summary>Spec.Modifies: the objects whose fields the method may write (besides those it allocates); null if none given.</summary>
        public IOperation Modifies;
        /// <summary>Spec.Reads: the objects whose fields a [Pure] function may read; null if none given.</summary>
        public IOperation Reads;
        /// <summary>For [Pure] methods whose body is a single return: the returned expression (the definition).</summary>
        public IOperation PureBody;
        /// <summary>
        /// For other [Pure] methods: the body's statements (contract calls removed), from which a definition is read if
        /// they are local declarations, ifs and returns (StaticChecks.PureStatementsTerm).
        /// </summary>
        public IReadOnlyList<IOperation> PureStatements;
        public bool HasSource => Declaration != null;
        /// <summary>
        /// The Invoke of a delegate type with a [ContractClassFor] contract: a call of the delegate proves its precondition
        /// and assumes its postcondition, as for an interface member, and what it may change is anything (its body isn't known).
        /// </summary>
        public bool OfDelegate;
        public bool IsTrusted, IsLemma, IsPure;
        /// <summary>IsPure, of a member nothing says is [Pure]: its body is an expression with no effects (ExpressionFunctions).</summary>
        public bool InferredPure;
        /// <summary>
        /// For an external member with a [ContractsFor] stub: the stub method, whose contract this is (trusted: assumed
        /// at calls, never proved). Its parameters are an alias of the member's, after <c>@this</c> if it has one.
        /// </summary>
        public IMethodSymbol Stub;
        public bool IsStub => Stub != null;
        /// <summary>
        /// For a library's member: the rest of its procedure's header, where the library's spec assembly gives it (what it
        /// writes, its default frame, what no stub can say of it); null of any other.
        /// </summary>
        public MemberHeader Header;
        /// <summary>The stub's <c>@this</c> parameter, which stands for the receiver; null for a static member.</summary>
        public IParameterSymbol StubReceiver;
        /// <summary>
        /// For a [Pure] stub with a postcondition <c>r == E</c> (or <c>Ghost.Of(r) == E</c>, or a conjunct of one): E,
        /// the member's value, used in its place (list[i] is the model's element itself, not a function of it).
        /// </summary>
        public IOperation StubDefinition;
        /// <summary>A stub that promises a fresh result (<c>Spec.Fresh(r)</c>): a returned array is a new one.</summary>
        public bool StubFreshResult;

        /// <summary>
        /// The value a member returns for this expression: the expression converted to the member's type, where C#
        /// converts it without a cast (an int to an int?, a value to its base). Not a conversion to the type the
        /// expression already has (a conditional's, typed by what it is assigned to).
        /// </summary>
        /// <summary>An expression's operation: unchecked(e), which has none of its own, is e's (what is within reads its context from its syntax).</summary>
        private static IOperation OperationOf(SemanticModel model, ExpressionSyntax e)
        {
            while (e is CheckedExpressionSyntax or ParenthesizedExpressionSyntax)
            {
                e = e is CheckedExpressionSyntax c ? c.Expression : ((ParenthesizedExpressionSyntax)e).Expression;
            }
            return model.GetOperation(e);
        }

        private static IOperation Returned(IOperation value)
        {
            while (value?.Parent is IConversionOperation { IsImplicit: true } c && c.Syntax == value.Syntax)
            {
                value = c;
            }
            while (value is IConversionOperation { IsImplicit: true } same && same.Syntax == same.Operand.Syntax &&
                   SymbolEqualityComparer.Default.Equals(same.Type, same.Operand.Type))
            {
                value = same.Operand;
            }
            return value;
        }

        /// <summary>The contract an external member gets from its stub.</summary>
        public static Contract ReadStub(IMethodSymbol member, IMethodSymbol stub, Compilation compilation)
        {
            var c = Read(stub, compilation, isStub: true);
            c.Method = member.OriginalDefinition;
            c.Stub = stub.OriginalDefinition;
            if (ContractStubs.TakesReceiver(stub))
            {
                c.StubReceiver = c.Stub.Parameters[0];
            }
            c.Aliases.Add(c.Stub);
            if (c.IsPure)
            {
                c.StubDefinition = c.Ensures.Select(e => Definition(e.Expr, e.ResultParameter)).FirstOrDefault(d => d != null);
            }
            c.StubFreshResult = c.Ensures.Any(e => e.Expr != null && e.Expr.DescendantsAndSelf().OfType<IInvocationOperation>().Any(i =>
                SpecSymbols.IsSpecClass(i.TargetMethod.ContainingType) && i.TargetMethod.Name == "Fresh" && Mentions(i.Arguments[0].Value, e.ResultParameter)));
            return c;
        }

        /// <summary>E, if <paramref name="post"/> is (a conjunction with) <c>r == E</c>, r the result.</summary>
        private static IOperation Definition(IOperation post, IParameterSymbol result)
        {
            post = Unwrap(post);
            if (!(post is IBinaryOperation b))
            {
                return null;
            }
            if (b.OperatorKind == BinaryOperatorKind.ConditionalAnd)
            {
                return Definition(b.LeftOperand, result) ?? Definition(b.RightOperand, result);
            }
            if (b.OperatorKind != BinaryOperatorKind.Equals)
            {
                return null;
            }
            if (IsResult(b.LeftOperand, result) && !Mentions(b.RightOperand, result))
            {
                return b.RightOperand;
            }
            if (IsResult(b.RightOperand, result) && !Mentions(b.LeftOperand, result))
            {
                return b.LeftOperand;
            }
            return null;
        }

        private static bool IsResult(IOperation o, IParameterSymbol result)
        {
            o = Unwrap(o);
            if (o is IInvocationOperation g && SpecSymbols.IsGhostOf(g.TargetMethod))
            {
                o = Unwrap(g.Arguments[0].Value);
            }
            return o is IParameterReferenceOperation p && result != null && SymbolEqualityComparer.Default.Equals(p.Parameter, result) ||
                   o is IInvocationOperation r && SpecSymbols.IsSpecClass(r.TargetMethod.ContainingType) && r.TargetMethod.Name == "Result";
        }

        private static IOperation Unwrap(IOperation o)
        {
            while (o is IConversionOperation conv && conv.IsImplicit)
            {
                o = conv.Operand;
            }
            while (o is IParenthesizedOperation p)
            {
                o = p.Operand;
            }
            return o;
        }

        private static bool Mentions(IOperation o, IParameterSymbol result) =>
            o.DescendantsAndSelf().Any(x => x is IParameterReferenceOperation p && SymbolEqualityComparer.Default.Equals(p.Parameter, result) ||
                                            x is IInvocationOperation r && SpecSymbols.IsSpecClass(r.TargetMethod.ContainingType) && r.TargetMethod.Name == "Result");

        public static Contract Read(IMethodSymbol method, Compilation compilation) => Read(method, compilation, isStub: false);

        private static Contract Read(IMethodSymbol method, Compilation compilation, bool isStub)
        {
            method = method.OriginalDefinition;
            if (method.ReducedFrom != null)
            {
                method = method.ReducedFrom;
            }
            var c = new Contract
            {
                Method = method,
                IsTrusted = SpecSymbols.IsTrusted(method),
                IsLemma = SpecSymbols.IsLemma(method),
                IsPure = SpecSymbols.IsPure(method),
            };
            // (or a member whose body is an expression with no effects: ExpressionFunctions)
            if (!c.IsPure && !isStub && ExpressionFunctions.Inferred(method, compilation))
            {
                c.IsPure = c.InferredPure = true;
            }
            // (a partial method's body is its other part's, wherever that is written: a source generator's, say)
            var syntax = (method.PartialImplementationPart ?? method).DeclaringSyntaxReferences.Select(r => r.GetSyntax()).FirstOrDefault();
            BlockSyntax block;
            ExpressionSyntax exprBody;
            IEnumerable<StatementSyntax> statements = null;
            switch (syntax)
            {
                case MethodDeclarationSyntax m:
                    block = m.Body;
                    exprBody = m.ExpressionBody?.Expression;
                    break;
                case OperatorDeclarationSyntax op:
                    block = op.Body;
                    exprBody = op.ExpressionBody?.Expression;
                    break;
                case ConversionOperatorDeclarationSyntax conv:
                    block = conv.Body;
                    exprBody = conv.ExpressionBody?.Expression;
                    break;
                case LocalFunctionStatementSyntax lf:
                    block = lf.Body;
                    exprBody = lf.ExpressionBody?.Expression;
                    break;
                case ConstructorDeclarationSyntax ctor:
                    block = ctor.Body;
                    exprBody = ctor.ExpressionBody?.Expression;
                    break;
                case AccessorDeclarationSyntax acc:
                    block = acc.Body;
                    exprBody = acc.ExpressionBody?.Expression;
                    break;
                case ArrowExpressionClauseSyntax arrow:
                    block = null;
                    exprBody = arrow.Expression;
                    break; // int P => ... // int P => ...
                case AnonymousFunctionExpressionSyntax lambda:
                    block = lambda.Block;
                    exprBody = lambda.ExpressionBody;
                    break; // x => ... // x => ...
                // (a program's top-level statements: its Main)
                case CompilationUnitSyntax program:
                    block = null;
                    exprBody = null;
                    statements = program.Members.OfType<GlobalStatementSyntax>().Select(g => g.Statement);
                    break;
                case SyntaxNode clause when method.MethodKind == MethodKind.AnonymousFunction:
                    // a query clause's lambda (select x + y, where p, let y = ...): its expression, without a specification
                    c.Declaration = clause;
                    c.Model = compilation.ModelOf(clause.SyntaxTree);
                    return c;
                default: return c;
            }
            c.Declaration = syntax;
            c.Model = compilation.ModelOf(syntax.SyntaxTree);
            // (void M() => Spec.Requires(...): a contract of one clause)
            if (exprBody != null && c.ReadClause(exprBody))
            {
                return c;
            }
            if (exprBody != null)
            {
                if (isStub)
                {
                    return c; // (a stub's body is not a definition)
                } // (a stub's body is not a definition)
                if ((c.IsPure || SpecSymbols.IsPredicate(method)) && !c.IsTrusted)
                {
                    c.PureBody = Returned(OperationOf(c.Model, exprBody));
                }
                return c;
            }
            statements ??= block?.Statements;
            if (statements == null)
            {
                return c;
            }
            var rest = statements.Where(stmt => !(stmt is ExpressionStatementSyntax es && c.ReadClause(es.Expression))).ToList();
            // (Spec.Unfold statements before the return only give the definition's checks the predicate's facts)
            if (isStub)
            {
                return c;
            }
            rest.RemoveAll(s => s is ExpressionStatementSyntax es && es.Expression is InvocationExpressionSyntax inv &&
                                c.Model.GetOperation(inv) is IInvocationOperation op && SpecSymbols.IsSpecClass(op.TargetMethod.ContainingType) && op.TargetMethod.Name == "Unfold");
            // (unchecked { return e; }: what is within reads its context from its syntax)
            while (rest.Count == 1 && rest[0] is CheckedStatementSyntax within)
            {
                rest = within.Block.Statements.ToList();
            }
            if ((c.IsPure || SpecSymbols.IsPredicate(method)) && !c.IsTrusted && rest.Count == 1 && rest[0] is ReturnStatementSyntax ret && ret.Expression != null)
            {
                c.PureBody = Returned(OperationOf(c.Model, ret.Expression));
            }
            else if (c.IsPure && !c.IsTrusted && rest.Count > 0)
            {
                c.PureStatements = rest.Select(st => c.Model.GetOperation(st)).ToList();
            }
            return c;
        }

        /// <summary>A clause of the contract (Spec.Requires(...), ...), added to it; false for any other expression.</summary>
        private bool ReadClause(ExpressionSyntax e)
        {
            if (!(e is InvocationExpressionSyntax inv && Model.GetOperation(inv) is IInvocationOperation op && SpecSymbols.IsSpecClass(op.TargetMethod.ContainingType)))
            {
                return false;
            }
            var arg = op.Arguments.Length > 0 ? op.Arguments[0].Value : null;
            if (SpecSymbols.ContractNames.Contains(op.TargetMethod.Name))
            {
                BodyLocal ??= SpecSymbols.BodyLocalIn(op, e.Parent is StatementSyntax ? e.Parent : e)?.Name;
            }
            switch (op.TargetMethod.Name)
            {
                case "Requires":
                    Requires.Add(arg);
                    OwnRequires.Add(arg);
                    return true;
                case "Decreases":
                    Decreases = op.Arguments.Select(a => a.Value).ToList();
                    return true;
                case "Ensures":
                    Ensures.Add(ReadEnsures(arg, inv));
                    return true;
                case "EnsuresOnThrow":
                    ThrowEnsures.Add((op.TargetMethod.TypeArguments[0], arg, inv));
                    return true;
                case "Modifies":
                    Modifies = arg;
                    return true;
                case "Reads":
                    Reads = arg;
                    return true;
                default:
                    return false;
            }
        }

        /// <summary>
        /// Adds what a member without a body (interface, abstract) declares in its contract class, and what an override
        /// or implementation inherits: the base's postconditions always, its precondition when it gives none of its own.
        /// </summary>
        internal void Inherit(Contract contractClassMethod, IEnumerable<Contract> bases)
        {
            if (contractClassMethod != null)
            {
                Requires.AddRange(contractClassMethod.Requires);
                OwnRequires.AddRange(contractClassMethod.Requires);
                Ensures.AddRange(contractClassMethod.Ensures);
                ThrowEnsures.AddRange(contractClassMethod.ThrowEnsures);
                Modifies ??= contractClassMethod.Modifies;
                Reads ??= contractClassMethod.Reads;
                Aliases.Add(contractClassMethod.Method);
            }
            foreach (var b in bases)
            {
                Bases.Add(b);
                Aliases.Add(b.Method);
                Aliases.AddRange(b.Aliases);
                bool weakened = OwnRequires.Count > 0 && b.Requires.Count > 0;
                foreach (var post in b.Ensures)
                {
                    Ensures.Add(weakened && post.Guard == null ? post.Guarded(b.Requires) : post);
                }
                ThrowEnsures.AddRange(b.ThrowEnsures); // (what the base promises on a throw, every override does)
                if (OwnRequires.Count == 0 && Requires.Count == 0)
                {
                    Requires.AddRange(b.Requires);
                }
                if (b.Modifies != null)
                {
                    BaseModifies.Add((b, b.Modifies));
                }
                else if (b.Default != FrameDefault.Inferred)
                {
                    BaseDefaults.Add((b, b.Default));
                }
                Modifies ??= b.Modifies;
                Reads ??= b.Reads;
            }
            // (with no frame said, here or above: the least of the bases' defaults, which is within each)
            if (Modifies == null && BaseDefaults.Count > 0)
            {
                Default = BaseDefaults.Min(x => x.Frame);
            }
        }

        private static Postcondition ReadEnsures(IOperation arg, SyntaxNode syntax)
        {
            if (arg is IDelegateCreationOperation dc && dc.Target is IAnonymousFunctionOperation fn)
            {
                var body = fn.Body.Operations.OfType<IReturnOperation>().FirstOrDefault()?.ReturnedValue;
                return new Postcondition
                {
                    Expr = body,
                    ResultParameter = fn.Symbol.Parameters.FirstOrDefault(),
                    Syntax = syntax,
                };
            }
            return new Postcondition
            {
                Expr = arg,
                Syntax = syntax,
            };
        }
    }
}
