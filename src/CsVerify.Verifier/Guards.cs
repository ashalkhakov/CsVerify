using System;
using System.Collections.Generic;
using System.Linq;
using CsVerify.Analyzers;
using Microsoft.CodeAnalysis;
using Microsoft.CodeAnalysis.CSharp.Syntax;
using Microsoft.CodeAnalysis.Operations;

namespace CsVerify.Verifier
{
    /// <summary>
    /// A guard clause: code that throws an ArgumentException unless a condition of the parameters holds. That condition
    /// is a precondition of the method (Contract.Requires has the guard's operation as a clause). One of: a condition
    /// tested, a value that may not be null, a library's guard, a call of a member with guards of its own.
    /// </summary>
    internal sealed class Guard
    {
        /// <summary>The guard in the code: the clause that stands for it among the preconditions.</summary>
        public IOperation At;
        /// <summary>What it throws, each a kind of ArgumentException.</summary>
        public IReadOnlyList<ITypeSymbol> Throws;
        /// <summary>if (Test) throw …; Passes is the value of Test with which it goes on.</summary>
        public IOperation Test;
        public bool Passes;
        /// <summary>Value ?? throw …: a value that may not be null.</summary>
        public IOperation Value;
        /// <summary>A library's guard (ArgumentException.ThrowIfNullOrEmpty), or a call of a member with guards (Inner); and the arguments they check.</summary>
        public IMethodSymbol Called;
        public IReadOnlyList<IArgumentOperation> Arguments;
        public IReadOnlyList<Guard> Inner;

        /// <summary>The parameters it checks, as its code names them.</summary>
        public IEnumerable<IParameterSymbol> Parameters => (Test != null ? new[] { Test } : Value != null ? new[] { Value } : Arguments.Select(a => a.Value))
            .SelectMany(e => e.DescendantsAndSelf()).OfType<IParameterReferenceOperation>().Select(p => p.Parameter).Distinct<IParameterSymbol>(SymbolEqualityComparer.Default);

        /// <summary>Which argument of a call a parameter is: a stub's after its receiver.</summary>
        public static int Position(IParameterSymbol p) => p.Ordinal - (p.ContainingSymbol is IMethodSymbol m && ContractStubs.TakesReceiver(m) ? 1 : 0);

        /// <summary>The guard as a message quotes it: the condition of an if, without what it throws.</summary>
        public string Text => Test != null && At.Syntax is IfStatementSyntax ? $"if ({Test.Syntax})" : At.Syntax.ToString();

        private static readonly System.Runtime.CompilerServices.ConditionalWeakTable<IOperation, Guard> Clauses = new System.Runtime.CompilerServices.ConditionalWeakTable<IOperation, Guard>();

        /// <summary>Where a message points: the condition of an if, not all of it.</summary>
        public SyntaxNode Syntax => Test?.Syntax ?? At.Syntax;

        /// <summary>
        /// The guard as a caller's error names it: which, of which member, where; and one checked in a member it calls,
        /// as the guard there too.
        /// </summary>
        public string Of(IMethodSymbol m, bool here)
        {
            string name = m.MethodKind == MethodKind.Constructor ? m.ContainingType.Name : m.Name;
            var at = At.Syntax.GetLocation().GetLineSpan();
            string place = here ? $" ({System.IO.Path.GetFileName(at.Path)}:{at.StartLinePosition.Line + 1})" : "";
            string within = Inner == null ? "" : ", which checks " + string.Join(" and ", Inner.Select(g => g.Of(Called, here)));
            return $"the guard '{Text}' of '{name}'{place}{within}";
        }

        /// <summary>The guard a precondition's clause is; null of a written one.</summary>
        public static Guard Of(IOperation clause) => clause != null && Clauses.TryGetValue(clause, out var g) ? g : null;

        public Guard Registered()
        {
            Clauses.AddOrUpdate(At, this);
            return this;
        }
    }

    /// <summary>
    /// The guards a member starts with. They are read in order, from the first statement on, for as long as what comes
    /// between them has no effect but on the object a constructor is making. A guard counts where its condition is of
    /// the values passed alone, and no code before it has used those of its parameters: so whatever comes before it is
    /// as well defined with a bad argument as with a good one, and a bad argument always reaches the guard.
    /// </summary>
    internal sealed class Guards
    {
        private readonly Func<IMethodSymbol, Contract> _contractOf;
        private readonly Func<IMethodSymbol, bool> _hasBases;
        private readonly INamedTypeSymbol _argumentException, _exception;
        private readonly Compilation _compilation;
        private readonly Dictionary<IMethodSymbol, (List<Guard> guards, bool only)> _known = new Dictionary<IMethodSymbol, (List<Guard>, bool)>(SymbolEqualityComparer.Default);
        private List<IMethodSymbol> _reading = new List<IMethodSymbol>();
        private bool _cycle;

        /// <param name="contractOf">A member's contract as written, without its guards.</param>
        /// <param name="hasBases">Does it override or implement another?</param>
        public Guards(Compilation compilation, Func<IMethodSymbol, Contract> contractOf, Func<IMethodSymbol, bool> hasBases)
        {
            _compilation = compilation;
            _contractOf = contractOf;
            _hasBases = hasBases;
            _argumentException = compilation.GetTypeByMetadataName("System.ArgumentException");
            _exception = compilation.GetTypeByMetadataName("System.Exception");
        }

        /// <summary>
        /// A member's guards. None of a member that others answer for or that answers for others by a contract it can't
        /// strengthen (an override, an implementation), nor of one a call of which doesn't run its code (an iterator), nor
        /// of a function (what it throws for is outside its domain), a lambda, or a program's entry.
        /// </summary>
        public IReadOnlyList<Guard> Of(Contract c)
        {
            var m = c.Method;
            if (Code(c) == null || c.IsPure || c.IsLemma || _hasBases(m) || SpecSymbols.IsGhostMethod(m) || SpecSymbols.IsPredicate(m) ||
                m.MethodKind is MethodKind.AnonymousFunction or MethodKind.StaticConstructor or MethodKind.Destructor || _argumentException == null)
            {
                return Array.Empty<Guard>();
            }
            // (read on its own, whatever is being read when it is asked for: what is found doesn't depend on who asks)
            var (reading, cycle) = (_reading, _cycle);
            (_reading, _cycle) = (new List<IMethodSymbol>(), false);
            try
            {
                return Read(c).guards;
            }
            finally
            {
                (_reading, _cycle) = (reading, cycle);
            }
        }

        /// <summary>Where a member's code is written: its declaration, or for a primary constructor its type's.</summary>
        private static SyntaxNode Code(Contract c) => c.Declaration ??
            (c.Method.MethodKind == MethodKind.Constructor ? c.Method.DeclaringSyntaxReferences.Select(r => r.GetSyntax()).OfType<TypeDeclarationSyntax>().FirstOrDefault() : null);

        /// <summary>A member's guards, and whether they are all it does.</summary>
        private (List<Guard> guards, bool only) Read(Contract c)
        {
            var key = c.Stub ?? c.Method;
            if (_known.TryGetValue(key, out var known))
            {
                return known;
            }
            // (one that calls itself, or others that call it: what it checks is what it checks before that)
            int at = _reading.FindIndex(m => SymbolEqualityComparer.Default.Equals(m, key));
            if (at >= 0)
            {
                _cycle |= at < _reading.Count - 1;
                return (new List<Guard>(), false);
            }
            bool outer = _cycle;
            _cycle = false;
            _reading.Add(key);
            var reader = new Reader(this, c, key);
            var read = reader.Read();
            _reading.RemoveAt(_reading.Count - 1);
            // (found where a call of one being read wasn't followed: another reading of it may find more)
            if (!_cycle)
            {
                _known[key] = read;
            }
            _cycle |= outer;
            return read;
        }

        /// <summary>Is a type that class, or one derived from it?</summary>
        public static bool Is(ITypeSymbol t, ITypeSymbol of)
        {
            for (; t != null; t = t.BaseType)
            {
                if (SymbolEqualityComparer.Default.Equals(t.OriginalDefinition, of))
                {
                    return true;
                }
            }
            return false;
        }

        /// <summary>
        /// Does code that catches this exception expect a guard's? It names what the guard throws, or a kind of
        /// ArgumentException above it. (A catch of every Exception is of whatever goes wrong.)
        /// </summary>
        public static bool Expects(ITypeSymbol caught, Guard g)
        {
            bool argument = false;
            for (var t = caught; t != null; t = t.BaseType)
            {
                argument |= t.ToDisplayString() == "System.ArgumentException";
            }
            return argument && g.Throws.All(x => Is(x, caught.OriginalDefinition));
        }

        /// <summary>
        /// ArgumentOutOfRangeException's guards of integers, which are generic, so that a stub can't compare their
        /// values: the relation that holds when they return, to the other argument or to zero. Null for any other member.
        /// </summary>
        public static (string relation, bool zero)? Relation(IMethodSymbol m)
        {
            if (m.ContainingType?.ToDisplayString() != "System.ArgumentOutOfRangeException" || !m.IsStatic || m.TypeArguments.Length != 1)
            {
                return null;
            }
            (string relation, bool zero)? relation = m.Name switch
            {
                "ThrowIfNegative" => (">=", true),
                "ThrowIfNegativeOrZero" => (">", true),
                "ThrowIfZero" => ("!=", true),
                "ThrowIfGreaterThan" => ("<=", false),
                "ThrowIfGreaterThanOrEqual" => ("<", false),
                "ThrowIfLessThan" => (">=", false),
                "ThrowIfLessThanOrEqual" => (">", false),
                "ThrowIfEqual" => ("!=", false),
                "ThrowIfNotEqual" => ("==", false),
                _ => null,
            };
            return relation is (_, false) && !(m.Parameters.Length > 1 && SymbolEqualityComparer.Default.Equals(m.Parameters[1].Type, m.TypeArguments[0])) ? null
                : Boogie.KernelTypes.IsIntegral(m.TypeArguments[0]) ? relation : null;
        }

        /// <summary>ArgumentNullException.ThrowIfNull(object): it runs nothing of its argument's, which a stub of an object can't say.</summary>
        public static bool IsNullGuard(IMethodSymbol m) =>
            m is { Name: "ThrowIfNull", IsStatic: true } && m.ContainingType?.ToDisplayString() == "System.ArgumentNullException" && m.Parameters[0].Type.SpecialType == SpecialType.System_Object;

        /// <summary>What a value is without parentheses and the conversions that change nothing of it (C#'s implicit ones, written or not).</summary>
        public static IOperation Plain(IOperation e) => e switch
        {
            IConversionOperation c when Widens(c) => Plain(c.Operand),
            IParenthesizedOperation p => Plain(p.Operand),
            _ => e,
        };

        private static bool Widens(IConversionOperation c) => c.OperatorMethod == null && (c.IsImplicit || Microsoft.CodeAnalysis.CSharp.CSharpExtensions.GetConversion(c).IsImplicit);

        /// <summary>A library's guard whose check is known here: it runs nothing of its argument's, and changes nothing.</summary>
        public static bool BuiltIn(IMethodSymbol m) => IsNullGuard(m) || Relation(m) != null;

        /// <summary>One member's code, read from its start.</summary>
        private sealed class Reader
        {
            private readonly Guards _guards;
            private readonly Contract _contract;
            private readonly IMethodSymbol _method;
            private readonly List<Guard> _found = new List<Guard>();
            /// <summary>The parameters that code has used by now, other than to check them or to copy them.</summary>
            private readonly HashSet<IParameterSymbol> _used = new HashSet<IParameterSymbol>(SymbolEqualityComparer.Default);
            /// <summary>Those a guard found has checked.</summary>
            private readonly HashSet<IParameterSymbol> _checked = new HashSet<IParameterSymbol>(SymbolEqualityComparer.Default);

            public Reader(Guards guards, Contract contract, IMethodSymbol method)
            {
                _guards = guards;
                _contract = contract;
                _method = method;
            }

            public (List<Guard> guards, bool only) Read()
            {
                // (an iterator's code runs where what it returns is enumerated)
                var code = Code(_contract);
                if (code is TypeDeclarationSyntax type)
                {
                    return (_found, Primary(type));
                }
                bool iterator = code.DescendantNodes(n => n == code || n is not (AnonymousFunctionExpressionSyntax or LocalFunctionStatementSyntax)).Any(n => n is YieldStatementSyntax);
                bool all = !iterator && _contract.Model.GetOperation(code) switch
                {
                    IConstructorBodyOperation ctor => (ctor.Initializer == null || Initializer(ctor.Initializer)) && Statement(ctor.BlockBody ?? ctor.ExpressionBody),
                    IMethodBodyBaseOperation b => (b.BlockBody ?? b.ExpressionBody) is { } body && Statement(body),
                    ILocalFunctionOperation f => f.Body != null && Statement(f.Body),
                    IBlockOperation b => Statement(b),
                    _ => false,
                };
                return (_found, all);
            }

            /// <summary>
            /// A primary constructor: its class's initializers, in order, then its base's constructor. (An initializer that
            /// names no parameter is what any constructor runs before its code: the same for one argument as for another.)
            /// </summary>
            private bool Primary(TypeDeclarationSyntax type)
            {
                IOperation At(SyntaxNode n) => _guards._compilation.ModelOf(n.SyntaxTree).GetOperation(n);
                foreach (var (member, init) in FieldEffects.Initializers(_method.ContainingType))
                {
                    if (At(init) is not ISymbolInitializerOperation { Value: var value })
                    {
                        return false;
                    }
                    if (Boogie.KernelTypes.NotNullable((member as IFieldSymbol)?.Type ?? ((IPropertySymbol)member).Type))
                    {
                        NotNull(value);
                    }
                    if (!Evaluated(value) && References(value).Any())
                    {
                        return false;
                    }
                }
                var written = type.BaseList?.Types.OfType<PrimaryConstructorBaseTypeSyntax>().FirstOrDefault();
                return written == null || Initializer(At(written));
            }

            // ------------------------------------------------------------------ statements: each says whether to read on

            private bool Statement(IOperation s)
            {
                switch (s)
                {
                    case IBlockOperation b:
                        return b.Operations.All(Statement);
                    case IEmptyOperation or ILocalFunctionOperation:
                        return true;
                    case IExpressionStatementOperation e:
                        return Evaluated(e.Operation);
                    case IVariableDeclarationGroupOperation g:
                        return g.Declarations.All(d => d.Declarators.All(x => (x.Initializer ?? d.Initializer) is not { } i || Evaluated(i.Value)));
                    // (returned: the last of it. An expression body's value is returned too)
                    case IReturnOperation r:
                        return r.ReturnedValue == null || Evaluated(r.ReturnedValue) && r.IsImplicit && _method.ReturnsVoid;
                    case IConditionalOperation { Type: null } c:
                        return Conditional(c, Statement);
                    default:
                        return false;
                }
            }

            /// <summary>
            /// base(…) or this(…): what it checks of what it is given. What it does is to the object being made, which
            /// nobody has where the constructor throws.
            /// </summary>
            private bool Initializer(IOperation initializer)
            {
                var call = (initializer as IExpressionStatementOperation)?.Operation as IInvocationOperation ?? initializer as IInvocationOperation;
                if (call == null || !call.Arguments.All(a => Quiet(a.Value)))
                {
                    return false;
                }
                Call(call.TargetMethod, call.Arguments, call);
                return true;
            }

            /// <summary>An expression evaluated where its statement is.</summary>
            private bool Evaluated(IOperation e)
            {
                e = Plain(e);
                switch (e)
                {
                    case IAwaitOperation a:
                        Evaluated(a.Operation);
                        return false;
                    case ISimpleAssignmentOperation a when a.Target is IDiscardOperation || _method.MethodKind == MethodKind.Constructor && OwnField(a.Target):
                        if (Boogie.KernelTypes.NotNullable(a.Target.Type))
                        {
                            NotNull(a.Value);
                        }
                        return Evaluated(a.Value);
                    // (a copy: it uses nothing of the value)
                    case IParameterReferenceOperation:
                        return true;
                    case ICoalesceOperation { WhenNull: var other } c when Thrown(other) is { } thrown:
                        if (!Quiet(c.Value))
                        {
                            return false;
                        }
                        Reads(c.Value);
                        Add(new Guard { At = c, Value = c.Value, Throws = new[] { thrown } }, c.Value);
                        return true;
                    case IConditionalOperation c when Thrown(c.WhenTrue) != null || Thrown(c.WhenFalse) != null:
                        return Conditional(c, Evaluated);
                    case IInvocationOperation call when SpecSymbols.IsSpecClass(call.TargetMethod.ContainingType):
                        return true;
                    case IInvocationOperation call:
                    {
                        if (!(call.Instance == null || Quiet(call.Instance)) || !call.Arguments.All(a => Quiet(a.Value)))
                        {
                            return false;
                        }
                        return Call(call.TargetMethod, call.Arguments, call);
                    }
                    case IObjectCreationOperation { Constructor: { } ctor } made when made.Arguments.All(a => Quiet(a.Value)):
                        Call(ctor, made.Arguments, made);
                        return false;
                    default:
                        if (!Quiet(e))
                        {
                            return false;
                        }
                        Uses(e);
                        return true;
                }
            }

            /// <summary>if (c) throw … else …, and c ? throw … : …: the condition, then the branch that goes on.</summary>
            private bool Conditional(IConditionalOperation c, Func<IOperation, bool> rest)
            {
                bool first = Thrown(c.WhenTrue) != null;
                var thrown = Thrown(first ? c.WhenTrue : c.WhenFalse);
                if (thrown == null || !Quiet(c.Condition))
                {
                    return false;
                }
                Reads(c.Condition);
                Add(new Guard { At = c, Test = c.Condition, Passes = !first, Throws = new[] { thrown } }, c.Condition);
                var other = first ? c.WhenFalse : c.WhenTrue;
                return other == null || rest(other);
            }

            /// <summary>
            /// A call at the start of the code: a library's guard, or a member of the program's whose own guards then
            /// check what it is given. Whether it does nothing more. (Not a member an override may answer for, which needn't
            /// check, nor a task's that isn't awaited or returned: what it throws stays in the task.)
            /// </summary>
            private bool Call(IMethodSymbol called, IReadOnlyList<IArgumentOperation> arguments, IOperation at)
            {
                var definition = (called.ReducedFrom ?? called).OriginalDefinition;
                if (definition.DeclaringSyntaxReferences.Length == 0 && called.IsStatic && called.ReturnsVoid && Is(called.ContainingType, _guards._exception))
                {
                    foreach (var a in arguments)
                    {
                        Reads(a.Value);
                    }
                    if (Is(called.ContainingType, _guards._argumentException) && Library(called, arguments) is { } checks)
                    {
                        Add(new Guard { At = at, Called = called, Arguments = checks, Throws = new ITypeSymbol[] { called.ContainingType } }, checks.Select(a => a.Value).ToArray());
                    }
                    // (a member of an exception's class that returns nothing throws, or does nothing)
                    return true;
                }
                bool fromTask = called.IsAsync || called.ReturnType.ToDisplayString().StartsWith("System.Threading.Tasks.", StringComparison.Ordinal);
                // (what its arguments are worked out of, and what is asked of them: before anything it does)
                foreach (var a in arguments)
                {
                    Uses(a.Value);
                    if (StaticChecks.IsNonNullable(a.Parameter))
                    {
                        NotNull(a.Value);
                    }
                }
                if (Engine.IsOverridable(definition) || fromTask && !(Outside(at) is IAwaitOperation or IReturnOperation) || called.IsAsync && _method.IsAsync && !(Outside(at) is IAwaitOperation))
                {
                    return false;
                }
                var contract = _guards._contractOf(definition);
                if (contract.IsPure || contract.IsLemma || _guards._hasBases(contract.Method) || Code(contract) == null || !SameTypes(definition, called))
                {
                    return false;
                }
                if (contract.Requires.Any(r => Guard.Of(r) == null))
                {
                    foreach (var a in arguments)
                    {
                        _used.UnionWith(References(a.Value));
                    }
                }
                var (inner, only) = _guards.Read(contract);
                // (of what this one is given: one of a constant is the call's to meet, not its callers')
                var ofParameters = arguments.Where(a => References(a.Value).Any()).Select(a => a.Parameter.Ordinal).ToHashSet();
                inner = inner.Where(g => g.Parameters.Any(p => ofParameters.Contains(Guard.Position(p)))).ToList();
                if (inner.Count > 0)
                {
                    var positions = inner.SelectMany(g => g.Parameters).Select(Guard.Position).ToHashSet();
                    var checks = arguments.Where(a => positions.Contains(a.Parameter.Ordinal)).ToList();
                    Add(new Guard { At = at, Called = called, Arguments = checks, Inner = inner, Throws = inner.SelectMany(g => g.Throws).ToList() }, checks.Select(a => a.Value).ToArray());
                }
                return only && called.ReturnsVoid;
            }

            /// <summary>The arguments a library's guard checks, if what it checks is known: built in, or its stub's postcondition.</summary>
            private IArgumentOperation[] Library(IMethodSymbol called, IReadOnlyList<IArgumentOperation> arguments)
            {
                IArgumentOperation Given(int ordinal) => arguments.First(a => a.Parameter.Ordinal == ordinal);
                var contract = _guards._contractOf(called.OriginalDefinition);
                if (contract.IsStub)
                {
                    // (one that asks for what it checks (Spec.Requires) is no guard: each call of it proves that)
                    return contract.Requires.Count > 0 || contract.Modifies != null || contract.Ensures.Count == 0 || contract.Ensures.Any(e => e.Expr == null || e.ResultParameter != null) ? null
                        : contract.Stub.Parameters.Where(p => contract.Ensures.Any(e => e.Expr.DescendantsAndSelf().Any(o => o is IParameterReferenceOperation r && SymbolEqualityComparer.Default.Equals(r.Parameter, p))))
                            .Select(p => Given(p.Ordinal)).ToArray();
                }
                if (Relation(called) is var (_, zero))
                {
                    return zero ? new[] { Given(0) } : new[] { Given(0), Given(1) };
                }
                return IsNullGuard(called) && Plain(Given(0).Value).Type is { IsReferenceType: true } ? new[] { Given(0) } : null;
            }

            /// <summary>
            /// A guard found: a precondition where what it checks is of the values passed, none of them used before, and
            /// the member's contract doesn't say what holds when it throws (Spec.EnsuresOnThrow: throwing is then what it
            /// is for).
            /// </summary>
            private void Add(Guard g, params IOperation[] checks)
            {
                var parameters = checks.SelectMany(References).ToList();
                if (parameters.Count > 0 && checks.All(OfValues) && !parameters.Any(_used.Contains) && !Speaks(_contract, g))
                {
                    _found.Add(g.Registered());
                    _checked.UnionWith(parameters);
                }
            }

            private static bool Speaks(Contract c, Guard g) => c.ThrowEnsures.Any(t => g.Throws.Any(x => Is(x, t.exception) || Is(t.exception, x)));

            // ------------------------------------------------------------------ expressions

            private static IEnumerable<IParameterSymbol> References(IOperation e) => e.DescendantsAndSelf().OfType<IParameterReferenceOperation>().Select(p => p.Parameter);

            /// <summary>Code computes with a value: it has used the parameters in it.</summary>
            private void Uses(IOperation e)
            {
                if (!(Plain(e) is IParameterReferenceOperation))
                {
                    _used.UnionWith(References(e));
                }
            }

            /// <summary>
            /// A guard reads a value. Comparing a parameter is as well defined for one as for another; what is read of a
            /// parameter that may be null (s.Length) is not, unless a guard before it has checked that one, or this one has first
            /// (s == null || s.Length == 0).
            /// </summary>
            private void Reads(IOperation e)
            {
                if (!OfValues(e))
                {
                    Uses(e);
                    return;
                }
                foreach (var first in e.DescendantsAndSelf().OfType<IParameterReferenceOperation>().GroupBy<IParameterReferenceOperation, ISymbol>(p => p.Parameter, SymbolEqualityComparer.Default).Select(g => g.First()))
                {
                    var read = first.Parameter;
                    if (Outside(first) is IPropertyReferenceOperation && !_checked.Contains(read) && Boogie.KernelTypes.IsNullable(read.Type) && !StaticChecks.IsNonNullable(read))
                    {
                        _used.Add(read);
                    }
                }
            }

            /// <summary>Code gives a value where null may not go: a parameter that may be null, it has used.</summary>
            private void NotNull(IOperation value)
            {
                if (Plain(value) is IParameterReferenceOperation { Parameter: var p } && !_checked.Contains(p) && !StaticChecks.IsNonNullable(p))
                {
                    _used.Add(p);
                }
            }

            /// <summary>What a call's value goes to: an await, a return, or neither.</summary>
            private static IOperation Outside(IOperation call)
            {
                var at = call.Parent;
                while (at is IConversionOperation or IParenthesizedOperation)
                {
                    at = at.Parent;
                }
                return at;
            }

            /// <summary>The ArgumentException a branch throws, where that is all it does.</summary>
            private ITypeSymbol Thrown(IOperation branch)
            {
                switch (branch)
                {
                    case IBlockOperation { Operations: [var only] }:
                        return Thrown(only);
                    case IExpressionStatementOperation s:
                        return Thrown(s.Operation);
                    case IConversionOperation c:
                        return Thrown(c.Operand);
                    case IThrowOperation { Exception: { } thrown }:
                        while (thrown is IConversionOperation { IsImplicit: true } c)
                        {
                            thrown = c.Operand;
                        }
                        return Is(thrown.Type, _guards._argumentException) ? thrown.Type : null;
                    default:
                        return null;
                }
            }

            /// <summary>A field of the object being made, or a property that is one.</summary>
            private static bool OwnField(IOperation target) => target switch
            {
                IFieldReferenceOperation { Field.IsStatic: false, Instance: IInstanceReferenceOperation } => true,
                IPropertyReferenceOperation { Property: { IsStatic: false } p, Instance: IInstanceReferenceOperation } => FieldEffects.IsAutoProperty(p) && !Engine.IsOverridable(p.SetMethod ?? p.GetMethod),
                _ => false,
            };

            /// <summary>
            /// Is it of the values passed: the parameters, constants, and comparisons and tests of them? What a parameter
            /// refers to is not (a list's Count, an array's cell: they are what they are at the time), but for what never
            /// changes, a string and an array's length. Nor is arithmetic, which wraps in code and doesn't in a contract.
            /// </summary>
            private bool OfValues(IOperation e)
            {
                if (e.ConstantValue.HasValue)
                {
                    return true;
                }
                return e switch
                {
                    IParameterReferenceOperation { Parameter: { RefKind: RefKind.None, ContainingSymbol: IMethodSymbol of } x } => Guard.Position(x) >= 0 &&
                        (SymbolEqualityComparer.Default.Equals(of.OriginalDefinition, _method) || SymbolEqualityComparer.Default.Equals(of.PartialDefinitionPart, _method)),
                    IBinaryOperation b => b.OperatorMethod?.DeclaringSyntaxReferences.Length is null or 0 &&
                        b.OperatorKind is BinaryOperatorKind.Equals or BinaryOperatorKind.NotEquals or BinaryOperatorKind.LessThan or BinaryOperatorKind.LessThanOrEqual or
                            BinaryOperatorKind.GreaterThan or BinaryOperatorKind.GreaterThanOrEqual or BinaryOperatorKind.ConditionalAnd or BinaryOperatorKind.ConditionalOr or
                            BinaryOperatorKind.And or BinaryOperatorKind.Or or BinaryOperatorKind.ExclusiveOr &&
                        (b.OperatorKind is not (BinaryOperatorKind.And or BinaryOperatorKind.Or or BinaryOperatorKind.ExclusiveOr) || b.Type.SpecialType == SpecialType.System_Boolean),
                    IUnaryOperation u => u.OperatorKind == UnaryOperatorKind.Not && u.OperatorMethod == null,
                    IConversionOperation c => Widens(c),
                    IParenthesizedOperation or IIsTypeOperation or IIsPatternOperation or IConstantPatternOperation or IRelationalPatternOperation or INegatedPatternOperation or
                        IBinaryPatternOperation or ITypePatternOperation or IConditionalOperation or ICoalesceOperation or IArgumentOperation or IDefaultValueOperation => true,
                    IFieldReferenceOperation { Field: { IsStatic: true, IsReadOnly: true } f } => f.DeclaringSyntaxReferences.Length == 0,
                    IPropertyReferenceOperation { Instance: { } of, Property: var p } =>
                        p.ContainingType.SpecialType == SpecialType.System_String || p.ContainingType.OriginalDefinition.SpecialType == SpecialType.System_Nullable_T ||
                        p.Name == "Length" && of.Type is IArrayTypeSymbol,
                    IInvocationOperation { TargetMethod: { IsStatic: true } f } => _guards._contractOf(f.OriginalDefinition) is { IsPure: true } || Boogie.Lowering.AsciiTest(f),
                    _ => false,
                } && e.ChildOperations.All(OfValues);
            }

            /// <summary>Does evaluating it change nothing: it is of values, or reads variables and fields, and computes?</summary>
            private bool Quiet(IOperation e) => OfValues(e) || e switch
            {
                IAnonymousFunctionOperation => true,
                IBinaryOperation b => b.OperatorMethod?.DeclaringSyntaxReferences.Length is null or 0,
                IUnaryOperation u => u.OperatorMethod?.DeclaringSyntaxReferences.Length is null or 0,
                IConversionOperation c => c.OperatorMethod == null,
                IParameterReferenceOperation or ILocalReferenceOperation or IInstanceReferenceOperation or IFieldReferenceOperation or IArrayElementReferenceOperation or
                    IDelegateCreationOperation or IParenthesizedOperation or IConditionalOperation or ICoalesceOperation or IArgumentOperation or
                    IIsTypeOperation or IIsPatternOperation or IConstantPatternOperation or IRelationalPatternOperation or INegatedPatternOperation or IBinaryPatternOperation or ITypePatternOperation => true,
                IPropertyReferenceOperation { Property: var p } => p.ContainingType.SpecialType == SpecialType.System_String || p.Name == "Length" && p.ContainingType.SpecialType == SpecialType.System_Array ||
                    p.ContainingType.OriginalDefinition.SpecialType == SpecialType.System_Nullable_T || FieldEffects.IsAutoProperty(p) && !Engine.IsOverridable(p.GetMethod),
                _ => false,
            } && (e is IAnonymousFunctionOperation || e.ChildOperations.All(Quiet));

            /// <summary>Does the call give its parameters the types they are declared with (no type argument a guard's condition would be of)?</summary>
            private static bool SameTypes(IMethodSymbol definition, IMethodSymbol called) =>
                definition.Parameters.Zip((called.ReducedFrom ?? called).Parameters).All(x => SymbolEqualityComparer.Default.Equals(x.First.Type, x.Second.Type));
        }
    }
}
