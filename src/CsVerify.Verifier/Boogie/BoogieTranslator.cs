using System;
using System.Collections.Generic;
using System.Linq;
using CsVerify.Analyzers;
using Microsoft.CodeAnalysis;
using Microsoft.CodeAnalysis.CSharp.Syntax;
using Microsoft.CodeAnalysis.FlowAnalysis;
using static CsVerify.Verifier.Boogie.KernelTypes;
using static CsVerify.Verifier.Boogie.MOp;

namespace CsVerify.Verifier.Boogie
{
    /// <summary>What a line of the Boogie program checks: the diagnostic it is, and where in the C# source.</summary>
    internal sealed class Check
    {
        public string Id;
        public string Message;
        public FileLinePositionSpan Span;
        public MethodResult Method;
        /// <summary>For a requires or an ensures (Id Aux): the diagnostic a failure of it is (CSV1001 or CSV1014; CSV1002 or CSV1014).</summary>
        public string ReportAs;
        /// <summary>The inferred fact, of its candidates (Id Checks.Candidate) and of what assumes it (Id Checks.FactUse).</summary>
        public Fact Key;
        /// <summary>Of a call, under a frame: the callee's inferred frame (Fact.Frame), which it holds by; null: none can be.</summary>
        public Fact From;
        /// <summary>What the unknown values its conditions read come from (the library report's causes).</summary>
        public readonly HashSet<string> Causes = new HashSet<string>();

        public void AddCauses(IEnumerable<string> other) => Causes.UnionWith(other);
    }

    /// <summary>A construct outside the subset the Boogie translation covers: the method is verified the other way.</summary>
    internal sealed class NotTranslated : Exception
    {
        public NotTranslated(string why) : base(why) { }
    }

    /// <summary>
    /// C# to Boogie (docs/boogie.md), in passes over a kernel language (Kernel.cs): <see cref="Lowering"/> (Roslyn's
    /// control-flow graph to kernel blocks), <see cref="Checks"/> (C#'s meaning made mathematics, each obligation an
    /// assert), <see cref="Heap"/> (arrays as Dafny encodes them), <see cref="BoogiePrinter"/> (the text, and which line
    /// is which check). This class holds the program together: which methods are procedures and functions, their
    /// recursion groups, and what each modifies, closed over calls.
    /// </summary>
    internal sealed class BoogieTranslator : IProgramFacts
    {
        private readonly BoogiePrinter _printer = new BoogiePrinter();

        /// <summary>The check each line of the program is (1-based, as Boogie reports).</summary>
        public Dictionary<int, Check> Lines => _printer.Lines;

        /// <summary>The lines of loop facts left out (see BoogieRunner).</summary>
        public HashSet<int> Disabled => _printer.Disabled;

        /// <summary>How many obligations each procedure has.</summary>
        public readonly Dictionary<MethodResult, int> Obligations = new Dictionary<MethodResult, int>();

        /// <summary>The lines each method's declarations were printed on (its procedure, implementation, function; its twins).</summary>
        public readonly List<(int from, int to, MethodResult result)> Spans = new List<(int, int, MethodResult)>();

        /// <summary>The Boogie procedures of each method: its own, and its contract's well-formedness check.</summary>
        public readonly Dictionary<MethodResult, List<string>> Procedures = new Dictionary<MethodResult, List<string>>();

        /// <summary>
        /// The procedures that prove a method's preconditions and its guards can't both hold, each with its method and
        /// the guard: one that Boogie proves is an error, one that it doesn't is nothing.
        /// </summary>
        public readonly Dictionary<string, (MethodResult method, SyntaxNode at)> Contradictions = new Dictionary<string, (MethodResult, SyntaxNode)>();
        /// <summary>Those Boogie proved (BoogieRunner).</summary>
        public readonly System.Collections.Concurrent.ConcurrentDictionary<string, bool> Contradicted = new System.Collections.Concurrent.ConcurrentDictionary<string, bool>();

        /// <summary>A lambda checked where it is applied: the methods whose procedures it is inlined in, which prove it.</summary>
        public readonly Dictionary<MethodResult, HashSet<MethodResult>> AppliedIn = new Dictionary<MethodResult, HashSet<MethodResult>>();

        /// <summary>The warnings of a method's procedure (none if it isn't one).</summary>
        public IEnumerable<VerificationDiagnostic> Warnings(MethodResult r) => _warnings.TryGetValue(r, out var w) ? w : Enumerable.Empty<VerificationDiagnostic>();

        private readonly Dictionary<MethodResult, List<VerificationDiagnostic>> _warnings = new Dictionary<MethodResult, List<VerificationDiagnostic>>();

        /// <summary>A line that says what a failure is about (a requires, an ensures, a return), not a check of its own.</summary>
        internal const string Aux = "aux";

        /// <summary>A procedure's own line: what Boogie reports there (a timeout, running out of resources) isn't a check's failure.</summary>
        internal const string Undecided = "undecided";

        private readonly HashSet<IMethodSymbol> _procedures = new HashSet<IMethodSymbol>(SymbolEqualityComparer.Default);
        private readonly bool _checkOverflow;

        /// <summary>The procedures translated, written when all are (their modifies need what each calls).</summary>
        private readonly List<HProcedure> _pending = new List<HProcedure>();

        public BoogieTranslator(bool checkOverflow, Func<string, bool> asserted)
        {
            _checkOverflow = checkOverflow;
            _printer.Asserted = asserted;
        }

        public string Text => _printer.Text;

        /// <summary>What the heap, one variable, leaves unchecked by Boogie: a write a header doesn't name, a read a function isn't of.</summary>
        public List<(int line, string message)> HeapErrors => _printer.HeapErrors;

        // ------------------------------------------------------------------ the subset

        /// <summary>Could this method be a procedure (before its body is looked at)?</summary>
        public static bool Candidate(IMethodSymbol m, Contract c, bool asContract = false)
        {
            if (DataConstructor(m))
            {
                return true;
            }
            return KindInSubset(m, c) &&
                   AsyncInSubset(m, c) &&
                   GenericInSubset(m) &&
                   KnownAttributes(m) &&
                   ReturnsInSubset(m) &&
                   m.Parameters.All(ParameterInSubset) &&
                   ReadsInSubset(m, c) &&
                   (asContract || !c.IsTrusted) &&
                   c.Bases.All(InheritsNoUnseenContract);
        }

        /// <summary>A data constructor's argument for a case's init property.</summary>
        private static string InitParam(IPropertySymbol p) => "i$" + p.Name;

        /// <summary>A kind of method the translation takes, where it is declared.</summary>
        private static bool KindInSubset(IMethodSymbol m, Contract c)
        {
            if (m.MethodKind == MethodKind.DelegateInvoke)
            {
                return c.OfDelegate && IsDelegate(m.ContainingType);
            }
            // (a lambda or a local function: a unit of its own, in a class's member, a data type's, or a static one)
            if (IsNested(m))
            {
                return StaticContext(m) || IsClass(m.ContainingType) || IsData(m.ContainingType);
            }
            // (an interface's static abstract member: no procedure, as nothing holds its implementations to its contract, Lowering.StaticMembers)
            if (Lowering.IsStaticInterfaceMember(m))
            {
                return false;
            }
            if (m.IsStatic)
            {
                return m.MethodKind is MethodKind.Ordinary or MethodKind.ExplicitInterfaceImplementation or MethodKind.StaticConstructor or MethodKind.PropertyGet or MethodKind.PropertySet or MethodKind.UserDefinedOperator or MethodKind.Conversion;
            }
            var ofItsType = OwnerTakesInstanceMember(m) && InstanceKindInSubset(m);
            return ofItsType || StructConstructor(m) || StructReader(m) || IsData(m.ContainingType) && Verifier.DataTypes.Delegates(m);
        }

        /// <summary>A member of a class, an interface's abstract one, or a data type's plain method or getter.</summary>
        private static bool OwnerTakesInstanceMember(IMethodSymbol m)
        {
            var t = m.ContainingType;
            var plainMethod = m.MethodKind is MethodKind.Ordinary or MethodKind.PropertyGet && !m.IsVirtual && !m.IsAbstract && (!m.IsOverride || Formats(m)) && !m.IsImplicitlyDeclared;
            return IsClass(t) || IsInterface(t) && m.IsAbstract || IsData(t) && plainMethod;
        }

        /// <summary>
        /// A value type's or a data type's own ToString: it says how a value is written, and nothing of what the value
        /// is (as its Equals or GetHashCode would), so it is a method like its others.
        /// </summary>
        private static bool Formats(IMethodSymbol m) =>
            m.IsOverride && m.Name == "ToString" && m.Parameters.Length == 0 &&
            m.OverriddenMethod?.ContainingType.SpecialType is SpecialType.System_Object or SpecialType.System_ValueType;

        /// <summary>A method or a property's accessor; a constructor or an explicit interface implementation only of a class.</summary>
        private static bool InstanceKindInSubset(IMethodSymbol m)
        {
            if (m.MethodKind is MethodKind.Ordinary or MethodKind.PropertyGet or MethodKind.PropertySet)
            {
                return true;
            }
            var classOnly = m.MethodKind is MethodKind.Constructor or MethodKind.ExplicitInterfaceImplementation;
            return classOnly && IsClass(m.ContainingType);
        }

        private static bool StructConstructor(IMethodSymbol m) => m.MethodKind == MethodKind.Constructor && IsStruct(m.ContainingType);

        /// <summary>A struct's member that reads it (this, a value); one that writes it isn't translated: not verified, CSV1902.</summary>
        private static bool StructReader(IMethodSymbol m)
        {
            var reads = m.MethodKind is MethodKind.Ordinary or MethodKind.PropertyGet;
            return IsStruct(m.ContainingType) && reads && !m.IsVirtual && (!m.IsOverride || Formats(m));
        }

        /// <summary>Not async, or async returning a task, and code (not [Pure], not a lemma).</summary>
        private static bool AsyncInSubset(IMethodSymbol m, Contract c) => !m.IsAsync || IsTaskLike(m.ReturnType) && !c.IsPure && !c.IsLemma;

        /// <summary>
        /// Not generic, or each type parameter one the translation models. A virtual one too: an override's T and the
        /// overridden member's are the same type at a call, and values of either are boxes.
        /// </summary>
        private static bool GenericInSubset(IMethodSymbol m) => !m.IsGenericMethod || m.TypeParameters.All(IsGenericParameter);

        /// <summary>It gives back nothing, or a value of a type of the subset.</summary>
        private static bool ReturnsInSubset(IMethodSymbol m)
        {
            var returns = Returns(m);
            return returns == null || InSubset(returns) && !NestsBoxCollection(returns);
        }

        /// <summary>
        /// A parameter of a type of the subset, not ref readonly; an in one only a share it holds, a memory view or a value;
        /// a share only one it holds.
        /// </summary>
        private static bool ParameterInSubset(IParameterSymbol p)
        {
            var inTaken = p.RefKind != RefKind.In || HoldsShare(p) || IsMemView(p.Type) || InValue(p);
            var shareHeld = !IsShare(p.Type) || HoldsShare(p);
            return inTaken && p.RefKind != RefKind.RefReadOnlyParameter && InSubset(p.Type) && shareHeld && !NestsBoxCollection(p.Type);
        }

        /// <summary>Spec.Reads only of a [Pure] one, a getter, or a lambda or local function.</summary>
        private static bool ReadsInSubset(IMethodSymbol m, Contract c) =>
            c.Reads == null || c.IsPure || m.MethodKind == MethodKind.PropertyGet || IsNested(m);

        /// <summary>A base's contract, seen: one of the program's, or a library's with none (IDisposable.Dispose, say).</summary>
        private static bool InheritsNoUnseenContract(Contract b)
        {
            // (a library interface's or class's, by a stub of it that takes the object: its clauses are read of this one)
            if (b.Method.DeclaringSyntaxReferences.Length > 0 || b.IsStub && b.StubReceiver != null)
            {
                return true;
            }
            return b.Requires.Count == 0 && b.Ensures.Count == 0 && b.ThrowEnsures.Count == 0 && b.Modifies == null;
        }

        /// <summary>
        /// A data type's constructor that its values' definition already says all of: one that does nothing (a closed
        /// base's private Avl() { }), or one that only stores its parameters (DataTypes.Stored). Nothing to verify.
        /// </summary>
        public static bool DataConstructor(IMethodSymbol m) =>
            m.MethodKind == MethodKind.Constructor && !m.IsStatic && IsData(m.ContainingType) &&
            m.DeclaringSyntaxReferences.Length == 1 && m.DeclaringSyntaxReferences[0].GetSyntax() is Microsoft.CodeAnalysis.CSharp.Syntax.ConstructorDeclarationSyntax syntax &&
            (m.Parameters.Length == 0 ? syntax is { Initializer: null, ExpressionBody: null, Body: { Statements.Count: 0 } } : Verifier.DataTypes.Stored(m.ContainingType) != null);

        /// <summary>CsVerify's attributes that the translation knows; any other (an atomic step, a lock's) is StaticChecks' to check.</summary>
        private static readonly HashSet<string> Known = new HashSet<string>
        {
            "PureAttribute", "GhostFunctionAttribute", "LemmaAttribute", "PredicateAttribute", "InvariantAttribute", "GuardedByAttribute", "LockInvariantAttribute",
            "RunsConcurrentlyAttribute", "TakesNoLocksAttribute",
            // (the taint analysis's and sealed values', the analyzer's to check: an [Unseals] method's access check is its precondition)
            "SensitiveAttribute", "LogSinkAttribute", "DeclassifyAttribute", "UnsealsAttribute",
            // (a lock wrapper's: what it holds is the static checks' to follow, LockGuards; its body is code as any other)
            "AcquiresAttribute", "ReleasesAttribute", "TrustedAttribute", "NonlinearAttribute", "OpaqueAttribute",
        };

        private static bool KnownAttributes(IMethodSymbol m) =>
            m.GetAttributes().All(a => a.AttributeClass?.ContainingNamespace?.ToDisplayString() != SpecSymbols.Namespace || Known.Contains(a.AttributeClass.Name)) &&
            // (nor one another member's attribute names: an atomic field's step, a lock's invariant)
            !m.ContainingType.GetMembers().SelectMany(x => x.GetAttributes())
                .Where(a => a.AttributeClass?.ContainingNamespace?.ToDisplayString() == SpecSymbols.Namespace && a.AttributeClass.Name != "AtomicAttribute")
                .Any(a => a.ConstructorArguments.Concat(a.NamedArguments.Select(n => n.Value)).Any(v => v.Value is string name && name == m.Name));

        /// <summary>Why a method isn't a candidate (for CSVERIFY_TRACE).</summary>
        public static string WhyNot(IMethodSymbol m, Contract c)
        {
            var t = m.ContainingType;
            if (!StaticContext(m) && !IsClass(t) && !IsInterface(t) && !DataConstructor(m))
            {
                return "a member of " + t.Name + ", a type outside the subset" + (WhyNotClass(t) is string why ? ": it " + why : "");
            }
            if (m.IsAsync && !IsTaskLike(m.ReturnType))
            {
                return "async void";
            }
            if (!GenericInSubset(m))
            {
                return m.IsVirtual || m.IsAbstract || m.IsOverride ? "generic and virtual"
                    : m.TypeParameters.First(p => !IsGenericParameter(p)) is var parameter ? $"generic, its type parameter {parameter.Name} constrained to {ConstraintOf(parameter)}" : null;
            }
            if (!KnownAttributes(m))
            {
                return "an attribute of CsVerify's the translation doesn't know";
            }
            if (!TakenKind(m))
            {
                return m.MethodKind.ToString();
            }
            if (!ReturnsInSubset(m))
            {
                return "returns " + m.ReturnType;
            }
            if (m.Parameters.FirstOrDefault(p => !ParameterInSubset(p)) is IParameterSymbol bad)
            {
                var refKind = bad.RefKind != RefKind.None ? bad.RefKind + " " : "";
                return $"a parameter of {refKind}{bad.Type}";
            }
            if (c.Reads != null)
            {
                return "Spec.Reads of what isn't [Pure]";
            }
            if (c.ThrowEnsures.Count > 0)
            {
                return "Spec.EnsuresOnThrow";
            }
            if (c.IsTrusted)
            {
                return "[Trusted]";
            }
            return "an inherited contract";
        }

        /// <summary>The constraint of a type parameter that puts it outside the subset, as it is written.</summary>
        private static string ConstraintOf(ITypeParameterSymbol p) =>
            p.HasUnmanagedTypeConstraint ? "unmanaged" : p.HasValueTypeConstraint ? "struct"
            : string.Join(", ", p.ConstraintTypes.Where(c => !IsRef(c)).DefaultIfEmpty(p.ConstraintTypes.FirstOrDefault()).Select(c => c?.ToDisplayString()));

        /// <summary>A kind of method the translation takes somewhere: a method, an accessor, a constructor, a lambda or local function.</summary>
        private static bool TakenKind(IMethodSymbol m)
        {
            var taken = m.MethodKind is MethodKind.Ordinary or MethodKind.StaticConstructor or MethodKind.PropertyGet or MethodKind.PropertySet or MethodKind.ExplicitInterfaceImplementation or
                MethodKind.UserDefinedOperator or MethodKind.Conversion;
            var instanceConstructor = m.MethodKind == MethodKind.Constructor && !m.IsStatic;
            return taken || instanceConstructor || IsNested(m);
        }

        /// <summary>Each method's contract (CsVerify's reading of its Spec statements).</summary>
        public Func<IMethodSymbol, Contract> ContractOf;

        /// <summary>What each procedure calls, directly or not (its recursion groups: each other's).</summary>
        private readonly Dictionary<IMethodSymbol, HashSet<IMethodSymbol>> _reaches = new Dictionary<IMethodSymbol, HashSet<IMethodSymbol>>(SymbolEqualityComparer.Default);

        /// <summary>
        /// What each may run, directly or not: what it calls, and of a proof's member an override may answer (a [Pure] one, a
        /// lemma), what any override of it calls. One whose value or promise leads back to itself so needs a measure.
        /// </summary>
        private readonly Dictionary<IMethodSymbol, HashSet<IMethodSymbol>> _mayRun = new Dictionary<IMethodSymbol, HashSet<IMethodSymbol>>(SymbolEqualityComparer.Default);

        /// <summary>From each, everything the edges lead to.</summary>
        private static void Closure(Dictionary<IMethodSymbol, HashSet<IMethodSymbol>> edges, Dictionary<IMethodSymbol, HashSet<IMethodSymbol>> into)
        {
            foreach (var m in edges.Keys)
            {
                var seen = new HashSet<IMethodSymbol>(SymbolEqualityComparer.Default);
                var work = new Stack<IMethodSymbol>(edges[m]);
                while (work.Count > 0)
                {
                    var x = work.Pop();
                    if (!seen.Add(x))
                    {
                        continue;
                    }
                    if (edges.TryGetValue(x, out var next))
                    {
                        foreach (var y in next)
                        {
                            work.Push(y);
                        }
                    }
                }
                into[m] = seen;
            }
        }

        /// <summary>The procedures in the program (each candidate whose body translates): calls of them are calls.</summary>
        public void Declare(IEnumerable<(IMethodSymbol method, SyntaxNode decl, SemanticModel model)> procedures)
        {
            var list = procedures.ToList();
            // (a lambda: nothing calls it as a procedure; a local function's calls do)
            foreach (var p in list.Where(x => x.method.MethodKind != MethodKind.AnonymousFunction))
            {
                _procedures.Add(p.method.OriginalDefinition);
            }
            KernelTypes.WholeStateFunction = TakesState;
            // (the lambdas of this run: each a procedure a comprehension that applies it calls, Lowering.Queries)
            var lambdas = new HashSet<IMethodSymbol>(list.Where(x => x.method.MethodKind == MethodKind.AnonymousFunction).Select(x => x.method.OriginalDefinition), SymbolEqualityComparer.Default);
            KernelTypes.LambdaOfRun = lambdas.Contains;
            var calls = new Dictionary<IMethodSymbol, HashSet<IMethodSymbol>>(SymbolEqualityComparer.Default);
            var runs = new Dictionary<IMethodSymbol, HashSet<IMethodSymbol>>(SymbolEqualityComparer.Default);
            foreach (var (m, decl, model) in list)
            {
                // (a library's too: an override of the program's may answer it)
                runs[m.OriginalDefinition] = new HashSet<IMethodSymbol>(decl.DescendantNodes().Where(n => n is InvocationExpressionSyntax or BaseObjectCreationExpressionSyntax or BinaryExpressionSyntax or PrefixUnaryExpressionSyntax or PostfixUnaryExpressionSyntax or CastExpressionSyntax)
                    .Select(i => (model.GetSymbolInfo(i).Symbol as IMethodSymbol)?.OriginalDefinition)
                    // (and the getters of the properties it reads)
                    .Concat(decl.DescendantNodes().Where(n => n is SimpleNameSyntax or ElementAccessExpressionSyntax or ElementBindingExpressionSyntax).Select(n => (model.GetSymbolInfo(n).Symbol as IPropertySymbol)?.GetMethod?.OriginalDefinition))
                    .Where(x => x != null), SymbolEqualityComparer.Default);
                calls[m.OriginalDefinition] = new HashSet<IMethodSymbol>(runs[m.OriginalDefinition].Where(_procedures.Contains), SymbolEqualityComparer.Default);
                var named = decl.DescendantNodes().OfType<SimpleNameSyntax>().Select(n => model.GetSymbolInfo(n).Symbol).Where(x => x != null).ToList();
                _fieldsRead[m.OriginalDefinition] = new HashSet<ISymbol>(named.Where(IsField).Select(x => x.OriginalDefinition), SymbolEqualityComparer.Default);
                // (one that names a collection behind an interface, or a sequence: what it reads of it is of whatever is
                // behind it, the whole state)
                if (named.Select(TypeNamed).Any(t => t != null && (IsCollectionInterface(t) || IsSequence(t) || IsDictionaryInterface(t))))
                {
                    _wholeState.Add(m.OriginalDefinition);
                }
                // (one that names a state function, a library object's [Pure] member: of the whole state too, and of what
                // the kernel has no model of)
                if (named.Concat(decl.DescendantNodes().OfType<ElementAccessExpressionSyntax>().Select(n => model.GetSymbolInfo(n).Symbol)).Any(StateFunctionNamed))
                {
                    _wholeState.Add(m.OriginalDefinition);
                    _readsHidden = true;
                }
                // (and an overridable one whose value may be of a static field's, or of a library's object: whoever overrides
                // it may read others, so a call that may run anything may change its value)
                _readsHidden |= Engine.IsOverridable(m) && ContractOf?.Invoke(m) is Contract { IsPure: true } && KernelTypes.ReadsOutsideObjects(m);
                // (the collections it names, by their types: their models are memory a function of it reads, as fields are)
                _modelsRead[m.OriginalDefinition] = named.Select(TypeNamed).Concat(m.Parameters.Select(x => x.Type)).Append(m.ContainingType)
                    .SelectMany(ModelsNamed).GroupBy(x => x.Name).Select(g => g.First()).ToList();
            }
            Closure(calls, _reaches);
            // (from each member to those that may answer a call of it: up from each, through a library's too)
            foreach (var m in calls.Keys.Where(m => ContractOf?.Invoke(m) is Contract c && (Pure(m, c) || c.IsLemma)).ToList())
            {
                var seen = new HashSet<IMethodSymbol>(SymbolEqualityComparer.Default) { m };
                for (var up = new Stack<IMethodSymbol>(seen); up.Count > 0;)
                {
                    foreach (var b in BasesOf(up.Pop()).Select(b => b.OriginalDefinition).Where(seen.Add).ToList())
                    {
                        (runs.TryGetValue(b, out var answers) ? answers : runs[b] = new HashSet<IMethodSymbol>(SymbolEqualityComparer.Default)).Add(m);
                        up.Push(b);
                    }
                }
            }
            Closure(runs, _mayRun);
            // (a member taken as [Pure] for its body (ExpressionFunctions) is a function only where its expression is a
            // specification's; one that isn't stays code, as it was. Until none changes: one may read another)
            for (bool changed = true; changed;)
            {
                changed = false;
                foreach (var (m, _, _) in list)
                {
                    if (ContractOf?.Invoke(m) is Contract c && c.InferredPure)
                    {
                        bool defined;
                        try
                        {
                            defined = Lowering.Signature(m, c, IsFunction, Literal, ContractOf).FunctionBody != null;
                        }
                        catch (NotTranslated)
                        {
                            defined = false;
                        }
                        // (nor one that would need a measure, which nobody asked its author for)
                        if (!defined || c.Decreases == null && LeadsBack(m, m) && !Recursive(m, m))
                        {
                            c.IsPure = c.InferredPure = false;
                            c.PureBody = null;
                            changed = true;
                        }
                    }
                }
            }
            // (the classes whose objects go down their fields, where a member recurses with no measure of its own; and
            // those they derive from, whose fields such a member goes down too)
            _downFields = new HashSet<INamedTypeSymbol>(calls.Keys.Where(m => !m.IsStatic && m.ContainingType is { TypeKind: TypeKind.Class } &&
                    ContractOf?.Invoke(m) is Contract { Decreases: null } c && (Pure(m, c) || c.IsLemma) && LeadsBack(m, m))
                .SelectMany(m => WithBases(m.ContainingType)).Where(t => IsClass(t) && !SpecSymbols.IsOwned(t) && KernelTypes.Immutable(t))
                .Select(t => t.OriginalDefinition), SymbolEqualityComparer.Default);
            KernelTypes.GoesDownItsFields = t => t != null && _downFields.Contains(t.OriginalDefinition);
        }

        private static IEnumerable<INamedTypeSymbol> WithBases(INamedTypeSymbol t)
        {
            for (; t != null; t = t.BaseType)
            {
                yield return t;
            }
        }

        public bool Uses(IMethodSymbol a, IMethodSymbol b) =>
            SymbolEqualityComparer.Default.Equals(a.OriginalDefinition, b.OriginalDefinition) || _reaches.TryGetValue(a.OriginalDefinition, out var from) && from.Contains(b.OriginalDefinition);

        private HashSet<INamedTypeSymbol> _downFields = new HashSet<INamedTypeSymbol>(SymbolEqualityComparer.Default);

        public bool LeadsBack(IMethodSymbol a, IMethodSymbol b) =>
            _mayRun.TryGetValue(b.OriginalDefinition, out var fromB) && fromB.Contains(a.OriginalDefinition) && _mayRun.TryGetValue(a.OriginalDefinition, out var fromA) && fromA.Contains(b.OriginalDefinition);

        public bool Recursive(IMethodSymbol a, IMethodSymbol b) =>
            _reaches.TryGetValue(b, out var fromB) && fromB.Contains(a) && _reaches.TryGetValue(a, out var fromA) && fromA.Contains(b);

        /// <summary>
        /// A [Pure] or [GhostFunction] method with a single expression for its body: a Boogie function too, which
        /// specifications call (as Dafny's functions, with fuel: one unfolding per use).
        /// </summary>
        /// <summary>
        /// (an abstract [Pure] member too, of its contract alone; and a virtual one, which an override may answer: of its
        /// contract alone; and one whose body is more than an expression, of its contract alone: its procedure proves the contract, and gives the function's value)
        /// </summary>
        private bool IsFunction(IMethodSymbol m) => _procedures.Contains(m.OriginalDefinition) && !SpecSymbols.IsPredicate(m.OriginalDefinition) &&
                                                     ContractOf?.Invoke(m) is Contract c && Pure(m, c) && (c.PureBody != null || m.IsAbstract || !m.ReturnsVoid && m.DeclaringSyntaxReferences.Length > 0);

        /// <summary>[Pure]: the method, or (a getter) its property.</summary>
        private static bool Pure(IMethodSymbol m, Contract c) => c.IsPure || m.MethodKind == MethodKind.PropertyGet && m.AssociatedSymbol != null && SpecSymbols.IsPure(m.AssociatedSymbol);

        /// <summary>The procedures whose declarations read a collection behind an interface: a function of one is of the whole state.</summary>
        private readonly HashSet<IMethodSymbol> _wholeState = new HashSet<IMethodSymbol>(SymbolEqualityComparer.Default);

        /// <summary>Some procedure's declaration names a state function: a function of the whole state takes what the kernel has no model of.</summary>
        private bool _readsHidden;

        /// <summary>A state function, named: a [Pure] member, by its stub, of an object the kernel has no model of (or the property it gets).</summary>
        private bool StateFunctionNamed(ISymbol s) =>
            (s is IPropertySymbol p ? p.GetMethod : s as IMethodSymbol) is IMethodSymbol g && ReadsState(g) && ContractOf?.Invoke(g) is Contract { IsStub: true, IsPure: true };

        /// <summary>
        /// Is a function one of the state, taking every map of it, as Dafny's function that reads the heap takes the
        /// heap? One whose definition or contract reads the state (a collection behind an interface, a state function);
        /// one with no definition, to say what it reads, whose declaration names such a collection or function; one an
        /// override may answer, which reads what any of them might; and one that calls such a function.
        /// </summary>
        public bool TakesState(IMethodSymbol m)
        {
            if (_takesState == null)
            {
                // (asked while they are found, by a signature's lowering: no)
                if (_findingState)
                {
                    return false;
                }
                _findingState = true;
                try
                {
                    _takesState = StateFunctions();
                }
                finally
                {
                    _findingState = false;
                }
            }
            return _takesState.Contains(m.OriginalDefinition);
        }

        /// <summary>
        /// May a function's value depend on state in no object of the program's: by its code (FieldEffects), or as it is
        /// lowered, which may name none of it.
        /// </summary>
        private bool ReadsOutsideObjects(IMethodSymbol m) => KernelTypes.ReadsOutsideObjects(m) || KernelTypes.RunsOf(m).Any(r => _readsState.Contains(r.OriginalDefinition));

        /// <summary>The functions that read the whole state themselves, as they are lowered.</summary>
        private readonly HashSet<IMethodSymbol> _readsState = new HashSet<IMethodSymbol>(SymbolEqualityComparer.Default);

        private HashSet<IMethodSymbol> _takesState;
        private bool _findingState;

        private HashSet<IMethodSymbol> StateFunctions()
        {
            var takes = new HashSet<IMethodSymbol>(SymbolEqualityComparer.Default);
            var calls = new Dictionary<IMethodSymbol, List<IMethodSymbol>>(SymbolEqualityComparer.Default);
            foreach (var m in _procedures.Where(IsFunction).ToList())
            {
                var called = new FunctionsCalled();
                bool defined = false;
                try
                {
                    var sig = ((IProgramFacts)this).Signature(m);
                    defined = sig.FunctionBody != null;
                    foreach (var e in new[] { sig.FunctionBody, sig.ReadsFrame }.Concat(sig.Requires.Select(r => r.Expr)).Concat(sig.Ensures.Select(x => x.Expr)).Where(e => e != null))
                    {
                        called.Visit(e);
                    }
                }
                catch (NotTranslated)
                {
                }
                if (called.LibraryState)
                {
                    _readsState.Add(m);
                }
                if (Engine.IsOverridable(m) || called.WholeState || !defined && _wholeState.Contains(m))
                {
                    takes.Add(m);
                }
                // (what a definition calls, it says; without one, what its declaration calls)
                calls[m] = called.Found.Concat(!defined && _reaches.TryGetValue(m, out var r) ? r : Enumerable.Empty<IMethodSymbol>()).ToList();
            }
            for (bool grew = true; grew;)
            {
                grew = false;
                foreach (var (m, callees) in calls)
                {
                    grew |= !takes.Contains(m) && callees.Any(takes.Contains) && takes.Add(m);
                }
            }
            return takes;
        }

        /// <summary>The state's maps a function of it takes, the arrays' aside: every field's and model's (once they are declared).</summary>
        private List<string> _stateFields;

        /// <summary>The fields each procedure's declaration names.</summary>
        private readonly Dictionary<IMethodSymbol, HashSet<ISymbol>> _fieldsRead = new Dictionary<IMethodSymbol, HashSet<ISymbol>>(SymbolEqualityComparer.Default);

        /// <summary>The collection models each procedure's declaration may read: those of the collection types it names.</summary>
        private readonly Dictionary<IMethodSymbol, List<HeapMap>> _modelsRead = new Dictionary<IMethodSymbol, List<HeapMap>>(SymbolEqualityComparer.Default);

        /// <summary>The models some function takes: declared, though no code may read them.</summary>
        private readonly Dictionary<string, HeapMap> _functionModels = new Dictionary<string, HeapMap>();

        private static ITypeSymbol TypeNamed(ISymbol s) => s switch
        {
            ILocalSymbol l => l.Type,
            IParameterSymbol p => p.Type,
            IFieldSymbol f => f.Type,
            IPropertySymbol p => p.Type,
            IMethodSymbol m => m.MethodKind == MethodKind.Constructor ? m.ContainingType : m.ReturnType,
            _ => null,
        };

        /// <summary>A collection's models, or (a list interface's) those of the list it may be.</summary>
        private static IEnumerable<HeapMap> ModelsNamed(ITypeSymbol t) =>
            t is INamedTypeSymbol c && IsCollection(c) ? KernelTypes.ModelsOf(c)
            : t is INamedTypeSymbol i && IsCollectionInterface(i) ? KernelTypes.ModelsOf(KernelTypes.Compilation.GetTypeByMetadataName("System.Collections.Generic.List`1").Construct(i.TypeArguments[0]))
            : Enumerable.Empty<HeapMap>();

        /// <summary>The models a function may read: those it, or what it calls, may (every one, of one an override may answer).</summary>
        private IEnumerable<string> ModelsRead(IMethodSymbol m)
        {
            m = m.OriginalDefinition;
            var of = TakesState(m) ? _modelsRead.Values.SelectMany(x => x).Concat(_readsHidden ? new[] { MapOf(HiddenMap) } : new HeapMap[0])
                : new[] { m }.Concat(_reaches.TryGetValue(m, out var r) ? r : Enumerable.Empty<IMethodSymbol>()).SelectMany(x => _modelsRead.TryGetValue(x, out var ms) ? ms : Enumerable.Empty<HeapMap>());
            foreach (var model in of.Where(x => x != null))
            {
                _functionModels[model.Name] = model;
                yield return model.Name;
            }
        }

        /// <summary>The fields a function may read: those it, or what it calls, names.</summary>
        private HashSet<ISymbol> FieldsOf(IMethodSymbol m)
        {
            m = m.OriginalDefinition;
            var all = new HashSet<ISymbol>(SymbolEqualityComparer.Default);
            // (one of the state: every field the program names, until the state's maps are declared)
            if (TakesState(m))
            {
                foreach (var f in _fieldsRead.Values)
                {
                    all.UnionWith(f);
                }
                return all;
            }
            foreach (var x in new[] { m }.Concat(_reaches.TryGetValue(m, out var r) ? r : Enumerable.Empty<IMethodSymbol>()))
            {
                if (_fieldsRead.TryGetValue(x, out var f))
                {
                    all.UnionWith(f);
                }
            }
            return all;
        }

        public List<string> FunctionFields(IMethodSymbol m)
        {
            if (_stateFields != null && TakesState(m))
            {
                return _stateFields;
            }
            if (_memory == null)
            {
                Memory();
            }
            return (_memory.TryGetValue(m.OriginalDefinition, out var all) ? all : FieldsOf(m).Select(FieldMap).Concat(ModelsRead(m)).Distinct())
                // (one that reads the boxes' map only at its own arrays takes their rows, not the map)
                .Where(x => x != BoxItems || _printer.OwnArrays(m) == null)
                .OrderBy(x => x, StringComparer.Ordinal).ToList();
        }

        /// <summary>The functions an expression calls.</summary>
        private sealed class FunctionsCalled : KRewriter
        {
            public readonly List<IMethodSymbol> Found = new List<IMethodSymbol>();
            /// <summary>It reads a collection through an interface: a value of the whole state, which no function takes.</summary>
            public bool WholeState;
            /// <summary>And not only by a verified library's member that reads none but the program's own objects.</summary>
            public bool LibraryState;
            /// <summary>It reads an array's cells where they are kept as boxes: the boxes' map is of its memory.</summary>
            public bool BoxCells;

            protected override KExpr Rebuild(KExpr e)
            {
                if (e is KFnCall { Callee: { } callee })
                {
                    Found.Add(callee.OriginalDefinition);
                }
                WholeState |= Lowering.WholeStateRead(e);
                LibraryState |= Lowering.WholeStateRead(e) && !(e is KFnCall { Stub: true, Callee: { } member } && !KernelTypes.ReadsOutsideObjects(member));
                BoxCells |= e is KElem { String: false, Model: null, ArrayType: IArrayTypeSymbol read } && Elements(read) == BoxItems ||
                            e is KMultiset { ArrayType: IArrayTypeSymbol bag } && Elements(bag) == BoxItems;
                return base.Rebuild(e);
            }
        }

        /// <summary>Each function's memory: the maps of the fields and collection models it may read.</summary>
        private Dictionary<IMethodSymbol, HashSet<string>> _memory;

        /// <summary>
        /// The functions' memory. What a function's declaration names, and what its contract and its definition read as
        /// lowered (a record's == reads its fields, a list's Count its model, naming neither), and what the functions
        /// they read take, in turn.
        /// </summary>
        private void Memory()
        {
            _memory = new Dictionary<IMethodSymbol, HashSet<string>>(SymbolEqualityComparer.Default);
            var reads = new Dictionary<IMethodSymbol, List<IMethodSymbol>>(SymbolEqualityComparer.Default);
            foreach (var m in _procedures.Where(IsFunction).ToList())
            {
                var all = new HashSet<string>(FieldsOf(m).Select(FieldMap).Concat(ModelsRead(m)));
                var callees = new List<IMethodSymbol>();
                KProcedure sig = null;
                try
                {
                    sig = ((IProgramFacts)this).Signature(m);
                }
                catch (NotTranslated)
                {
                }
                if (sig != null)
                {
                    all.UnionWith(sig.Fields.Where(IsField).Select(FieldMap));
                    foreach (var model in sig.Models.Values)
                    {
                        _functionModels[model.Name] = model;
                        all.Add(model.Name);
                    }
                    var called = new FunctionsCalled();
                    foreach (var e in new[] { sig.FunctionBody, sig.ReadsFrame }.Concat(sig.Requires.Select(r => r.Expr)).Concat(sig.Ensures.Select(x => x.Expr)).Where(e => e != null))
                    {
                        called.Visit(e);
                    }
                    callees.AddRange(called.Found);
                    // (and where it calls a function of an array kept so: the array's row is read from the map)
                    if (called.BoxCells || called.Found.Any(f => f.Parameters.Any(x => IsArray(x.Type) && Elements(x.Type) == BoxItems)))
                    {
                        all.Add(BoxItems);
                    }
                }
                _memory[m] = all;
                reads[m] = callees.Distinct<IMethodSymbol>(SymbolEqualityComparer.Default).ToList();
            }
            for (bool grew = true; grew;)
            {
                grew = false;
                foreach (var (m, callees) in reads)
                {
                    int before = _memory[m].Count;
                    foreach (var c in callees.Where(_memory.ContainsKey))
                    {
                        _memory[m].UnionWith(_memory[c]);
                    }
                    grew |= _memory[m].Count != before;
                }
            }
        }

        public IEnumerable<ISymbol> FunctionFieldSymbols(IMethodSymbol m) => FieldsOf(m);

        bool IProgramFacts.CheckOverflow => _checkOverflow;

        bool IProgramFacts.IsFunction(IMethodSymbol m) => IsFunction(m);

        /// <summary>Does the program use permissions at all (Spec.Acc, Spec.AccRead: array writes are checked against cells then)?</summary>
        public bool UsesPermissions { get; set; }

        public bool UsesFieldPermissions { get; set; }

        /// <summary>The overrides of a virtual member, in the program: a call of it may run any of them.</summary>
        public Func<IMethodSymbol, IEnumerable<IMethodSymbol>> OverridesOf = _ => Enumerable.Empty<IMethodSymbol>();
        /// <summary>The members one overrides or implements (one level).</summary>
        public Func<IMethodSymbol, IEnumerable<IMethodSymbol>> BasesOf = _ => Enumerable.Empty<IMethodSymbol>();

        /// <summary>
        /// The string literals: one constant per contents, named by a hash of it (so a method's translation, and its key in
        /// the cache, doesn't change when other literals are added).
        /// </summary>
        private readonly Dictionary<string, string> _literals = new Dictionary<string, string>(StringComparer.Ordinal);

        private string Literal(string s)
        {
            if (!_literals.TryGetValue(s, out var name))
            {
                name = "s#" + ResultCache.Hash(s).Substring(0, 16);
                // (two contents of one hash: the second numbered)
                if (_literals.ContainsValue(name))
                {
                    name += "$" + _literals.Count;
                }
                _literals[s] = name;
            }
            return name;
        }

        private readonly Dictionary<IMethodSymbol, (IMethodSymbol pred, int[] arg)?> _over = new Dictionary<IMethodSymbol, (IMethodSymbol, int[])?>(SymbolEqualityComparer.Default);

        public (IMethodSymbol pred, int[] arg)? OverPredicate(IMethodSymbol f)
        {
            f = f.OriginalDefinition;
            if (_over.TryGetValue(f, out var known))
            {
                return known;
            }
            (IMethodSymbol, int[])? over = null;
            try
            {
                // (static, its precondition holding one instance, whose arguments are its parameters, each once; its
                // other parameters (an index) not of the instance: -1)
                if (f.IsStatic && IsFunction(f) && ContractOf(f).Requires.Any(Lowering.HasAtoms))
                {
                    var sig = ((IProgramFacts)this).Signature(f);
                    var atoms = sig.Requires.SelectMany(r => r.Expr.Atoms()).ToList();
                    if (atoms.Count == 1 && atoms[0] is KInst q && q.Args.All(a => a is KVar))
                    {
                        var names = q.Args.Select(a => ((KVar)a).Name).ToList();
                        var map = f.Parameters.Select(x => names.IndexOf(Local(x))).ToArray();
                        var used = map.Where(j => j >= 0).ToList();
                        if (used.Distinct().Count() == used.Count && used.Count == names.Count && names.Distinct().Count() == names.Count)
                        {
                            over = (q.Pred, map);
                        }
                    }
                    // (over more than one instance, or one not of its parameters: an ordinary function of the memory, framed
                    // by what it reads, as Dafny's are, defined in every state)
                }
            }
            catch (NotTranslated)
            {
                _over[f] = null;
                throw;
            }
            return _over[f] = over;
        }

        public IEnumerable<IMethodSymbol> FunctionsOver(IMethodSymbol pred)
        {
            foreach (var f in _procedures)
            {
                (IMethodSymbol pred, int[] arg)? over;
                try
                {
                    over = OverPredicate(f);
                }
                catch (NotTranslated)
                {
                    continue;
                }
                if (over is (IMethodSymbol p, _) && SymbolEqualityComparer.Default.Equals(p, pred.OriginalDefinition))
                {
                    yield return f;
                }
            }
        }

        private readonly Dictionary<ISymbol, int> _fieldIds = new Dictionary<ISymbol, int>(SymbolEqualityComparer.Default);

        public int FieldId(ISymbol field)
        {
            field = field.OriginalDefinition;
            if (!_fieldIds.TryGetValue(field, out var id))
            {
                _fieldIds[field] = id = _fieldIds.Count + 1;
            }
            return id;
        }

        Contract IProgramFacts.ContractOf(IMethodSymbol m) => ContractOf(m);

        private readonly Dictionary<IMethodSymbol, KProcedure> _signatures = new Dictionary<IMethodSymbol, KProcedure>(SymbolEqualityComparer.Default);

        KProcedure IProgramFacts.Signature(IMethodSymbol m)
        {
            // (a collection's member, and a state function, as its type is constructed: its contract of that type's values)
            if (!PerConstruction(m))
            {
                m = m.OriginalDefinition;
            }
            if (!_signatures.TryGetValue(m, out var sig))
            {
                _signatures[m] = sig = Lowering.Signature(m, ContractOf(m), IsFunction, Literal, ContractOf);
            }
            return sig;
        }

        // ------------------------------------------------------------------ the program

        /// <summary>What every program has: C#'s division, fuel, and the heap of arrays (Dafny's encoding).</summary>
        public void Prelude() => _printer.Prelude();

        /// <summary>The method as a procedure; throws <see cref="NotTranslated"/> for one outside the subset (then nothing is kept).</summary>
        public void Procedure(IMethodSymbol m, Contract contract, SyntaxNode decl, SemanticModel model, MethodResult result, ControlFlowGraph graph = null)
        {
            // (the passes: level 0 to 1, 1 to 2, 2 to 3)
            // (again, where a loop's body may change what its query has yet to read: that loop's query is then read as the
            // loop reaches it, not where the loop starts)
            var stepped = new HashSet<int>();
            KProcedure k;
            HProcedure p;
            while (true)
            {
                k = Lowering.Lower(m, contract, decl, model, result, x => _procedures.Contains(x.OriginalDefinition), IsFunction, Literal, ContractOf, graph: graph, stepped: stepped);
                var checkedOf = Closures.Run(Checks.Run(k, this));
                p = Heap.Run(checkedOf);
                var changed = QueryLoops.Changed(checkedOf, p, ContractOf).Where(h => !stepped.Contains(h)).ToList();
                if (changed.Count == 0)
                {
                    break;
                }
                stepped.UnionWith(changed);
            }
            // (the library members it calls: each a procedure of its stub's contract, once; one that doesn't translate refuses this)
            var lib = new List<HProcedure>();
            foreach (var callee in k.LibCalls.Where(c => !_libraries.Contains(c)))
            {
                try
                {
                    var lk = Lowering.Lower(callee, ContractOf(callee), null, null, new MethodResult(), x => _procedures.Contains(x.OriginalDefinition), IsFunction, Literal, ContractOf);
                    lib.Add(Heap.Run(Closures.Run(Checks.Run(lk, this))));
                }
                catch (NotTranslated why)
                {
                    throw new NotTranslated("a call of List's " + callee.Name + ": " + why.Message);
                }
            }
            foreach (var lp in lib)
            {
                _libraries.Add(lp.Source.Method);
                _pending.Add(lp);
            }
            _pending.Add(p);
        }

        private readonly HashSet<IMethodSymbol> _libraries = new HashSet<IMethodSymbol>(ByProcedure);

        /// <summary>
        /// A method whose body doesn't translate, as its callers see it: a procedure of its contract alone (nothing of it
        /// verified here). It may write what CsVerify's effects analysis says it may: the fields it and its callees write
        /// (any, where that says so), every array unless it writes none. Throws <see cref="NotTranslated"/> where the
        /// contract doesn't translate either.
        /// </summary>
        public void ContractOnly(IMethodSymbol m, Contract contract, SyntaxNode decl, SemanticModel model, MethodResult result, ControlFlowGraph graph = null)
        {
            var k = Lowering.Lower(m, contract, decl, model, result, x => _procedures.Contains(x.OriginalDefinition), IsFunction, Literal, ContractOf, contractOnly: true, graph: graph);
            _pending.Add(Heap.Run(Closures.Run(Checks.Run(k, this))));
        }

        /// <summary>Writes the functions and the procedures: each modifies what it writes, and what what it calls does.</summary>
        public void Finish()
        {
            var fields = new HashSet<ISymbol>(_pending.SelectMany(p => p.Source.Fields).Concat(_signatures.Values.SelectMany(g => g.Fields.Where(IsField))), SymbolEqualityComparer.Default);
            foreach (var p in _pending.Where(p => IsFunction(p.Source.Method)))
            {
                fields.UnionWith(FieldsOf(p.Source.Method));
            }
            // the predicates named, and those their bodies name
            var preds = new HashSet<IMethodSymbol>(_pending.SelectMany(p => p.Source.Preds), SymbolEqualityComparer.Default);
            for (var work = new Stack<IMethodSymbol>(preds); work.Count > 0;)
            {
                var pred = work.Pop();
                // (a predicate whose body isn't translated: its procedure was refused, and so were those that name it)
                IEnumerable<IMethodSymbol> inner;
                try
                {
                    inner = ((IProgramFacts)this).Signature(pred).Preds;
                }
                catch (NotTranslated)
                {
                    inner = Enumerable.Empty<IMethodSymbol>();
                }
                foreach (var q in inner)
                {
                    if (preds.Add(q))
                    {
                        work.Push(q);
                    }
                }
            }
            if (_pending.Any(p => p.Source.UsesPerm))
            {
                _printer.Instances(preds);
            }
            // the library stubs used (a string's [Pure] members): functions their contracts describe
            // (and the stubs those stubs' contracts call)
            var stubs = new HashSet<IMethodSymbol>(_pending.SelectMany(p => p.Source.Stubs).Concat(_signatures.Values.SelectMany(s => s.Stubs)), SymbolEqualityComparer.Default);
            var stubMath = new Dictionary<IMethodSymbol, (List<MExpr> requires, List<MExpr> ensures)>(SymbolEqualityComparer.Default);
            for (var work = new Stack<IMethodSymbol>(stubs); work.Count > 0;)
            {
                var s = work.Pop();
                var sig = ((IProgramFacts)this).Signature(s);
                stubMath[s] = (sig.Requires.Select(r => Checks.MathOf(r.Expr, this, s)).ToList(), sig.Ensures.Select(e => Checks.MathOf(e.Expr, this, s)).ToList());
                foreach (var t in sig.Stubs.Concat(_signatures.Values.SelectMany(x => x.Stubs)))
                {
                    if (stubs.Add(t))
                    {
                        work.Push(t);
                    }
                }
            }
            foreach (var s in stubs.OrderBy(x => x.ToDisplayString(), StringComparer.Ordinal))
            {
                _printer.Stub(s, ContractOf(s), stubMath[s].requires, stubMath[s].ensures);
            }
            // (the literals last: the stubs' contracts may have some)
            _printer.Literals(_literals);
            _printer.Fields(fields);
            // (before the data types: their invariants may call functions, which read no arrays)
            OwnArrays();
            DataTypes(fields);
            // (the lists' models: maps as fields are)
            foreach (var p in _pending.Where(p => IsFunction(p.Source.Method)))
            {
                FunctionFields(p.Source.Method);
            }
            // (generic code may read an array's cells as boxes: the boxes' rows, declared where there is generic code)
            var boxes = SharedKinds is { Count: > 0 } || _pending.Any(p => p.Source.Method.IsGenericMethod || p.Source.Method.ContainingType?.IsGenericType == true)
                ? new[] { MapOf(BoxItems) } : new HeapMap[0];
            var models = _pending.SelectMany(p => p.Source.Models.Values).Concat(_signatures.Values.SelectMany(s => s.Models.Values)).Concat(_functionModels.Values).Concat(boxes)
                .GroupBy(m => m.Name).Select(g => g.First()).OrderBy(m => m.Name, StringComparer.Ordinal).ToList();
            _printer.Models(models, _pending.SelectMany(p => p.Source.Pairs).Concat(_signatures.Values.SelectMany(s => s.Pairs)).Distinct().ToList());
            _stateFields = _printer.StateFields;
            _printer.Declarations(_pending.SelectMany(p => p.Source.Functions).Concat(_signatures.Values.SelectMany(s => s.Functions)).Distinct().OrderBy(x => x, StringComparer.Ordinal),
                _pending.SelectMany(p => p.Source.Applied).Concat(_signatures.Values.SelectMany(s => s.Applied)));
            _printer.OwnedMaps = fields.Where(IsOwnedField).Select(FieldMap).ToHashSet();
            _printer.Recursive = (a, b) => Recursive(a.OriginalDefinition, b.OriginalDefinition);
            // (the lambdas checked where a comprehension applies them: every use of one checked so, and its procedure there to inline)
            var applied = new HashSet<IMethodSymbol>(_pending.SelectMany(p => p.Source.AppliedLambdas), SymbolEqualityComparer.Default);
            applied.ExceptWith(_pending.SelectMany(p => p.Source.UncheckedLambdas));
            applied.IntersectWith(_pending.Where(p => !p.Source.Abstract).Select(p => p.Source.Method.OriginalDefinition));
            _printer.CheckedWhereApplied = m => applied.Contains(m.OriginalDefinition);
            _printer.ReadsOutsideObjects = ReadsOutsideObjects;
            _printer.KeptState(_pending.Where(p => IsFunction(p.Source.Method) && !p.Source.IsPredicate).ToList(), fields);
            foreach (var p in _pending.Where(p => IsFunction(p.Source.Method) && !p.Source.IsPredicate))
            {
                // (its lines are its method's: a definition Boogie doesn't type check leaves that method out, not all)
                var from = _printer.NextLine;
                if (OverPredicate(p.Source.Method) is (IMethodSymbol over, int[] map))
                {
                    _printer.FunctionOverPredicate(p, over, map);
                }
                else
                {
                    _printer.Function(p, FunctionFields(p.Source.Method), fields,
                                           ((IProgramFacts)this).Signature(p.Source.Method).Requires.SelectMany(r => r.Expr.Atoms()).Any(a => a is KInst));
                }
                Spans.Add((from, _printer.NextLine - 1, p.Source.Result));
            }
            // (a [Pure] override, of an object whose dynamic type is exactly its class: the base member's value is its)
            foreach (var p in _pending.Where(p => IsFunction(p.Source.Method) && !p.Source.IsPredicate && OverPredicate(p.Source.Method) == null && p.Source.Method.IsOverride))
            {
                for (var b = p.Source.Method.OverriddenMethod?.OriginalDefinition; b != null; b = b.OverriddenMethod?.OriginalDefinition)
                {
                    if (IsFunction(b) && OverPredicate(b) == null && IsModeledClass(p.Source.Method.ContainingType))
                    {
                        _printer.Dispatch(b, FunctionFields(b), p.Source.Method, FunctionFields(p.Source.Method), fields);
                    }
                }
            }
            // (the atomic fields' steps, kept wherever the fields are forgotten)
            foreach (var f in fields.Where(f => Atomics.IsAtomic(f) && Atomics.StepOf(f) != null && IsFunction(Atomics.StepOf(f).OriginalDefinition)))
            {
                var step = Atomics.StepOf(f).OriginalDefinition;
                var (a, b) = (new MVar("x$old"), new MVar("x$now"));
                _printer.AtomicSteps[FieldMap(f)] = OrElse(Eq(a, b), Checks.MathOf(new KFnCall
                {
                    Callee = step,
                    Args = new KExpr[] { new KVar("x$old"), new KVar("x$now") },
                }, this, step));
            }
            _allMaps = new[] { "$Alloc" }.Concat(ElementTypes.Select(ElementMap)).Concat(fields.Select(FieldMap))
                .Concat(models.Select(m => m.Name)).Concat(KernelTypes.Trees ? new[] { "$root" } : new string[0]).ToHashSet();
            var writes = Closed(p => p.Source.CallsDelegates ? new HashSet<string>(p.Source.Modifies.Concat(_allMaps)) : p.Source.Modifies, selfWrites: true);
            var any = Closed(p => p.Source.CallsDelegates ? new HashSet<string>(p.Source.AnyWrites.Concat(_allMaps)) : p.Source.AnyWrites, atExisting: true);
            _printer.MayAllocate = m => !(writes.TryGetValue(m, out var written) || writes.TryGetValue(m.OriginalDefinition, out written)) || written.Contains("$Alloc");
            _printer.UsesState |= _pending.Any(p => p.Source.UsesState);
            _printer.Delegates(_pending.SelectMany(p => p.Source.DelegateKeys).Concat(_signatures.Values.SelectMany(s => s.DelegateKeys)), _allMaps);
            if (_pending.Any(p => p.Source.HavocsAll))
            {
                _printer.Havoc(_allMaps);
            }
            if (_pending.Any(p => p.Source.Awaits))
            {
                _printer.Await(_allMaps);
                // (each method's own, of the fields it can tell apart: #90)
                var awaits = new Dictionary<string, string>();
                foreach (var p in _pending.Where(p => p.Source.Awaits))
                {
                    if (!(AwaitMaps(p, writes) is HashSet<string> maps))
                    {
                        continue;
                    }
                    var key = string.Join(",", maps.OrderBy(x => x, StringComparer.Ordinal));
                    if (!awaits.TryGetValue(key, out var suffix))
                    {
                        awaits[key] = suffix = "$" + awaits.Count;
                        _printer.Await(maps, suffix);
                    }
                    p.Source.AwaitSuffix = suffix;
                }
            }
            // around each call that exchanges permissions: the [Owned] maps it may write, kept where the caller holds them
            foreach (var p in _pending)
            {
                foreach (var frame in p.Blocks.SelectMany(b => b.Stmts).OfType<MCallFrame>().Where(f => !f.After))
                {
                    frame.AddMaps((writes.TryGetValue(frame.Callee, out var w) || writes.TryGetValue(frame.Callee.OriginalDefinition, out w) ? w : new HashSet<string>())
                        .Where(_printer.OwnedMaps.Contains).OrderBy(x => x, StringComparer.Ordinal));
                    p.Source.AddLocal(KLocal.Of($"s{frame.Id}$perm", "[Ref]bool"));
                    p.Source.AddLocal(KLocal.Of($"s{frame.Id}$pinst", "[Inst]int"));
                    p.Source.AddLocal(KLocal.Of($"s{frame.Id}$owner", "[Ref]Inst"));
                    p.Source.AddLocal(KLocal.Of($"s{frame.Id}$psnap", "[Inst]int"));
                    p.Source.AddLocal(KLocal.Of($"s{frame.Id}$Alloc", "[Ref]bool"));
                    if (KernelTypes.Trees)
                    {
                        p.Source.AddLocal(KLocal.Of($"s{frame.Id}$root", "[Ref]Ref"));
                    }
                    if (frame.Maps.Count > 0)
                    {
                        frame.AddOldGlobal(HeapVar);
                    }
                    foreach (var map in frame.Maps)
                    {
                        frame.FieldIds[map] = FieldId(fields.First(f => FieldMap(f) == map));
                    }
                    if (frame.Fields)
                    {
                        p.Source.AddLocal(KLocal.Of($"s{frame.Id}$fperm", "[Ref][int]bool"));
                        p.Source.AddLocal(KLocal.Of($"s{frame.Id}$fowner", "[Ref][int]Inst"));
                    }
                    if (frame.Cells)
                    {
                        frame.AddElementMaps((w ?? new HashSet<string>()).Where(x => IsElementMap(x) || x == BoxItems).OrderBy(x => x, StringComparer.Ordinal));
                        p.Source.AddLocal(KLocal.Of($"s{frame.Id}$cells", "[Ref][int]real"));
                        p.Source.AddLocal(KLocal.Of($"s{frame.Id}$cowner", "[Ref][int]Inst"));
                        foreach (var map in frame.ElementMaps)
                        {
                            p.Source.AddLocal(KLocal.Of($"s{frame.Id}{map}", "[Ref][int]" + ElementValue(map)));
                        }
                    }
                    // (and the globals its postconditions read as they were: the state's, where they read a function of it)
                    if (frame.OldState)
                    {
                        foreach (var map in ElementTypes.Select(ElementMap).Concat(_stateFields))
                        {
                            frame.AddOldGlobal(map);
                        }
                    }
                    // (an element map, the boxes' where arrays are kept so, a model's; of the fields, the heap)
                    foreach (var (name, raw) in frame.OldGlobals.Where(g => IsElementMap(g) || g == BoxItems || g == HeapVar || InHeap(g) || models.Any(x => x.Name == g))
                                 .Select(g => Kept($"s{frame.Id}", g)).Distinct().ToList())
                    {
                        if (!p.Source.Locals.Any(l => l.Name == name))
                        {
                            p.Source.AddLocal(KLocal.Of(name, raw));
                        }
                    }
                }
            }
            // (the shared variables and fields each may read or write: those it names, or anything where it runs code unknown;
            // of a body not translated, any but another method's variables)
            // (a library's member has no name of the program's fields, unless it runs the program's code)
            bool Unseen(KProcedure p) => p.Opaque && (p.Method.DeclaringSyntaxReferences.Length > 0 || KernelTypes.RunsUserCode?.Invoke(p.Method) != false);
            var touches = Closed(p => p.Source.CallsDelegates ? new HashSet<string>(_allMaps)
                : p.Source.Cells.Values.Select(c => CellMap(c.variable).Name).Concat(p.Source.Fields.Select(FieldMap)).Concat(Unseen(p.Source) ? _allMaps.Where(x => !Closures.IsCell(x)) : new string[0]).ToHashSet());
            foreach (var a in _pending.SelectMany(p => p.Blocks).SelectMany(b => b.Stmts).OfType<MAssert>().Where(a => a.UnlessMap != null))
            {
                var callee = a.UnlessWritesArrays;
                var reached = a.UnlessWrites ? any : touches;
                // (one that writes only arrays it makes, as the Engine's MayWriteHeap infers it: none of ours)
                bool itsOwn = a.UnlessWrites && (IsElementMap(a.UnlessMap) || a.UnlessMap == BoxItems) && callee.DeclaringSyntaxReferences.Length > 0 && KernelTypes.MayWriteHeap?.Invoke(callee) == false;
                if (itsOwn || !(reached.TryGetValue(callee, out var touched) || reached.TryGetValue(callee.OriginalDefinition, out touched)
                    ? touched.Contains(a.UnlessMap)
                    : callee.DeclaringSyntaxReferences.Length > 0 || KernelTypes.RunsUserCode?.Invoke(callee) != false))
                {
                    a.Cond = MLit.True;
                }
            }
            // (a call, in array mode, that may write any array: reported only if it may)
            foreach (var a in _pending.SelectMany(p => p.Blocks).SelectMany(b => b.Stmts).OfType<MAssert>().Where(a => a.UnlessWritesArrays != null && a.UnlessMap == null))
            {
                var cw = writes.TryGetValue(a.UnlessWritesArrays, out var w) || writes.TryGetValue(a.UnlessWritesArrays.OriginalDefinition, out w) ? w : new HashSet<string>();
                // (what the kernel has no model of is no object's field: no frame is of it, as none is of what a library call changes)
                bool arrays = cw.Any(x => IsElementMap(x) || x == BoxItems), writesFields = cw.Any(x => IsObjectMap(x) && !Closures.IsCell(x) && !IsLibraryState(x) && !_printer.OwnedMaps.Contains(x));
                // (one that writes only arrays it makes, as the Engine's MayWriteHeap infers it: none of ours, as its header says)
                var uw = a.UnlessWritesArrays;
                if (arrays && KernelTypes.MayWriteHeap != null && !KernelTypes.MayWriteHeap(uw))
                {
                    arrays = false;
                }
                bool stands = a.UnlessKind switch { "fields" => writesFields && !arrays, "any" => writesFields || arrays, _ => arrays };
                if (!stands)
                {
                    a.Cond = MLit.True;
                    a.Check.From = null;
                }
            }
            InferredFrames();
            // (around a call of an async method: a copy of each map, for the confined objects it can't reach)
            foreach (var p in _pending)
            {
                foreach (var keep in p.Blocks.SelectMany(b => b.Stmts).OfType<MKeep>().Where(k => !k.After))
                {
                    foreach (var (name, type) in _printer.StateMaps.Select(m => (m.Name, m.Type)))
                    {
                        p.Source.AddLocal(KLocal.Of($"k${keep.Id}{name}", type));
                    }
                }
            }
            // (each confined frame's snapshot of every state map)
            foreach (var p in _pending)
            {
                foreach (var cf in p.Blocks.SelectMany(b => b.Stmts).OfType<HConfinedFrame>())
                {
                    foreach (var (name, type) in _printer.StateMaps.Select(m => (m.Name, m.Type)))
                    {
                        p.Source.AddLocal(KLocal.Of($"c${cf.Head}{name}", type));
                    }
                }
            }
            // each loop's frame: of each map it writes, the objects it keeps (HLoopFrame)
            var procedures = new Dictionary<IMethodSymbol, HProcedure>(SymbolEqualityComparer.Default);
            foreach (var p in _pending)
            {
                procedures[p.Source.Method] = p;
            }
            foreach (var p in _pending)
            {
                foreach (var frame in p.Blocks.SelectMany(b => b.Stmts).OfType<HLoopFrame>())
                {
                    frame.Allocates |= frame.Calls.Any(c => !(writes.TryGetValue(c.callee, out var cw) || writes.TryGetValue(c.callee.OriginalDefinition, out cw)) || cw.Contains("$Alloc"));
                    foreach (var (map, type) in _printer.StateMaps.Where(m => m.Kind != MapKind.Heap).Select(m => (m.Name, m.Type)))
                    {
                        if (LoopKeeps(frame, map, procedures, writes, any) is HLoopFrame.Kept kept)
                        {
                            frame.Keeps.Add(kept);
                            p.Source.AddLocal(KLocal.Of($"s${frame.Head}{map}", type));
                        }
                    }
                    // (and of each field in the heap, read in the heap kept on the loop's entry; and of the heap, an
                    // object's fields all together, Dafny's object granularity: every object but those that some
                    // field's frame leaves out, where each field the loop writes has a frame)
                    var whole = new HLoopFrame.Kept { Map = HeapVar, Exact = false };
                    foreach (var field in _printer.HeapFields)
                    {
                        if (LoopKeeps(frame, field, procedures, writes, any) is HLoopFrame.Kept kept)
                        {
                            frame.Keeps.Add(kept);
                            whole?.Objects.AddRange(kept.Objects);
                            whole?.Sets.AddRange(kept.Sets);
                            whole?.Delegates.AddRange(kept.Delegates.Where(d => !whole.Delegates.Any(w => w.key == d.key && ((MVar)w.called).Name == ((MVar)d.called).Name)));
                        } else if (LoopWrites(frame, field, writes))
                        {
                            whole = null;
                        }
                    }
                    if (whole != null)
                    {
                        frame.Keeps.Add(whole);
                    }
                    p.Source.AddLocal(KLocal.Of($"s${frame.Head}$Heap", HeapType));
                    p.Source.AddLocal(KLocal.Of($"s${frame.Head}$Alloc", "[Ref]bool"));
                }
            }
            // the exception types named, and how they derive
            var exceptions = new HashSet<ITypeSymbol>(_pending.SelectMany(p => p.Source.ExceptionTypes).Concat(_signatures.Values.SelectMany(s => s.ExceptionTypes)), SymbolEqualityComparer.Default);
            // (a throw and a way out by one are Checks' to make into these: an exception assigned, a fork)
            bool throws = _pending.Any(p => p.Blocks.SelectMany(b => b.Stmts).Any(s => s is MFork || s is MNewExc));
            var classes = new HashSet<ITypeSymbol>(_pending.SelectMany(p => p.Source.ClassTypes).Concat(_signatures.Values.SelectMany(s => s.ClassTypes)), SymbolEqualityComparer.Default);
            foreach (var p in _pending.Where(p => IsFunction(p.Source.Method) && !p.Source.IsPredicate && OverPredicate(p.Source.Method) == null && p.Source.Method.IsOverride && IsModeledClass(p.Source.Method.ContainingType)))
            {
                if (p.Source.Method.OverriddenMethod is IMethodSymbol ob && IsFunction(ob.OriginalDefinition))
                {
                    classes.Add(p.Source.Method.ContainingType.OriginalDefinition);
                }
            }
            foreach (var p in _pending)
            {
                // (the function's value is its body's: not where an override may answer the call, nor where it has
                // no body here to say it, and may be one for one type argument and another for another)
                var from = _printer.NextLine;
                // (one with guards: its header asks its callers for what they check, and its body is proved without it. So
                // what comes before a guard holds for every argument, and what comes after by the guard. An override's are its
                // base's: no code of its own checks them, and every call of it proves them)
                var body = p;
                if (!p.Source.Abstract && p.Requires.Any(r => r.Guard) && ContractOf(p.Source.Method).Bases.Count == 0)
                {
                    _printer.Procedure(p, writes[p.Source.Method], any[p.Source.Method], null, header: true);
                    body = p.Clone();
                    body.Source.Name = p.Source.Name + "$body";
                    body.Requires = p.Requires.Where(r => !r.Guard).ToList();
                }
                _printer.Procedure(body, writes[p.Source.Method], any[p.Source.Method], IsFunction(p.Source.Method) && !p.Source.IsPredicate && OverPredicate(p.Source.Method) == null && !Engine.IsOverridable(p.Source.Method) &&
                                   !((p.FunctionBody == null || SpecSymbols.IsTrusted(p.Source.Method)) && KernelTypes.AsksItsType(p.Source.Method, SpecSymbols.IsTrusted(p.Source.Method))) ? FunctionFields(p.Source.Method) : null);
                Spans.Add((from, _printer.NextLine - 1, p.Source.Result));
                if (p.Source.Result != null)
                {
                    (Procedures.TryGetValue(p.Source.Result, out var names) ? names : Procedures[p.Source.Result] = new List<string>())
                        .AddRange(new[] { body.Source.Name, body.Source.Name + "$wf" });
                }
                Obligations[p.Source.Result] = p.Obligations;
                // (written preconditions, and guards: can both hold? If not, no call returns: Contradictions)
                if (p.Source.Result != null && !p.Source.Abstract && p.Requires.Any(r => r.Guard) && p.Requires.Any(r => !r.Guard))
                {
                    _printer.Contradiction(p);
                    Procedures[p.Source.Result].Add(p.Source.Name + "$guards");
                    var guard = p.Requires.First(r => r.Guard);
                    Contradictions[p.Source.Name + "$guards"] = (p.Source.Result, guard.At);
                }
            }
            // (a lambda checked where it is applied is proved where it is inlined: by its callers' procedures, and theirs)
            for (bool more = true; more;)
            {
                more = false;
                foreach (var caller in _pending.Where(c => c.Source.Result != null && Procedures.ContainsKey(c.Source.Result)))
                {
                    foreach (var lambda in _pending.Where(l => l.Source.Result != null && caller.Source.AppliedLambdas.Contains(l.Source.Method.OriginalDefinition) &&
                                                               _printer.CheckedWhereApplied(l.Source.Method) && Procedures.ContainsKey(l.Source.Result)))
                    {
                        (AppliedIn.TryGetValue(lambda.Source.Result, out var callers) ? callers : AppliedIn[lambda.Source.Result] = new HashSet<MethodResult>()).Add(caller.Source.Result);
                        foreach (var name in Procedures[caller.Source.Result].Where(n => !Procedures[lambda.Source.Result].Contains(n)).ToList())
                        {
                            Procedures[lambda.Source.Result].Add(name);
                            more = true;
                        }
                    }
                }
            }
            // the twins of what throws, for the ways calls of them throw
            foreach (var callee in _printer.Throwing.OrderBy(x => x.ToDisplayString(), StringComparer.Ordinal).ToList())
            {
                var sig = ((IProgramFacts)this).Signature(callee);
                var clauses = sig.ThrowEnsures.Select(t => (t.type, Closures.Read(Checks.MathOf(t.cond, this, callee), sig.Cells))).ToList();
                _printer.Throws(sig, writes.TryGetValue(callee, out var w) || writes.TryGetValue(callee.OriginalDefinition, out w) ? w : _allMaps, clauses);
            }
            _printer.ClearThrowing();
            // the twins of what's started as a task or a thread: its preconditions free, as its start checked them
            foreach (var callee in _printer.Started.ToList())
            {
                Twin(callee, "$started", twin => twin.Source.FreeRequires = true);
            }
            _printer.ClearStarted();
            // and of what's called where the exceptions of its guards are expected: it may be given what they throw for,
            // and where it returns they held
            foreach (var callee in _printer.Unguarded.ToList())
            {
                Twin(callee, "$unguarded", twin =>
                {
                    twin.Ensures = twin.Ensures.Concat(twin.Requires.Where(r => r.Guard)).ToList();
                    twin.Requires = twin.Requires.Where(r => !r.Guard).ToList();
                });
            }
            _printer.Unguarded.Clear();
            void Twin(IMethodSymbol callee, string suffix, Action<HProcedure> change)
            {
                var p = _pending.FirstOrDefault(x => SymbolEqualityComparer.Default.Equals(x.Source.Method, callee.OriginalDefinition));
                if (p == null)
                {
                    return;
                }
                var twin = p.Clone();
                twin.Source.Name = p.Source.Name + suffix;
                twin.Source.Abstract = true;
                change(twin);
                var start = _printer.NextLine;
                _printer.Procedure(twin, writes[p.Source.Method], any[p.Source.Method], null);
                Spans.Add((start, _printer.NextLine - 1, p.Source.Result));
            }
            _printer.Tuples();
            _printer.StaticReadonlyFacts();
            // (the type table last: with the classes the declarations above said values are instances of)
            classes.UnionWith(_printer.StaticTypes);
            if (_compilationException != null && (exceptions.Count > 0 || throws) || classes.Count > 0)
            {
                _printer.ExceptionTypes(exceptions, _compilationException != null && (exceptions.Count > 0 || throws) ? _compilationException : null, classes);
            }
            foreach (var p in _pending.Where(p => p.Source.Result != null && p.Source.Warnings.Count > 0))
            {
                (_warnings.TryGetValue(p.Source.Result, out var w) ? w : _warnings[p.Source.Result] = new List<VerificationDiagnostic>()).AddRange(p.Source.Warnings);
            }
            _pending.Clear();
        }

        /// <summary>
        /// What a data field's value is, of its type: one of its cases, in its range; not null, a reference its type says
        /// isn't (each construction checks its arguments, CSV1014).
        /// </summary>
        private static MExpr FieldOfType(MExpr v, ITypeSymbol t)
        {
            // (a struct's or a tuple's parts, a nullable struct's value's where it has one: each within its type's range)
            var parts = MathTypes.PartsWithin(v, t).ToList();
            var whole = MathTypes.OfType(v, t) ?? (!IsData(t) && TypeOf(t) == "Ref" && IsNullable(t) && NotNullable(t) ? NotNull(v) : null);
            return parts.Count == 0 ? whole : MOp.AndAll(whole == null ? parts : parts.Prepend(whole));
        }

        /// <summary>What a function of a data value d gives, of its type: a data value one of its cases (or null, where its type allows), any other as FieldOfType.</summary>
        private static MExpr FieldFact(string function, ITypeSymbol type)
        {
            var read = new MOp(function, new MVar("d"));
            if (!IsData(type))
            {
                return FieldOfType(read, type);
            }
            return NotNullable(type) ? MathTypes.IsCase(read, type) : OrElse(IsNull(read), MathTypes.IsCase(read, type));
        }

        /// <summary>
        /// A record's field, of its constructor's parameters: its own the parameter it holds; a base's what the base makes
        /// of its constructor's parameters, each the argument the record's header gives it (an integer one wrapped into
        /// its parameter's range, as unchecked arithmetic does).
        /// </summary>
        private MExpr FieldValue(INamedTypeSymbol c, IPropertySymbol field)
        {
            var def = Verifier.DataTypes.Def(c);
            var ctor = Verifier.DataTypes.Constructor(def) ?? throw new NotTranslated("a data record without its constructor: " + def.Name);
            if (Verifier.DataTypes.Held(def, field) is IParameterSymbol held)
            {
                return new MVar(Local(held));
            }
            if (!(Verifier.DataTypes.Def(def.BaseType) is INamedTypeSymbol b) || SymbolEqualityComparer.Default.Equals(field.OriginalDefinition.ContainingType, def))
            {
                throw new NotTranslated("a field no parameter of its record's constructor gives: " + field.Name);
            }
            var inBase = FieldValue(b, field);
            var given = new Dictionary<string, MExpr>();
            foreach (var p in Verifier.DataTypes.Constructor(b).Parameters.Where(p => inBase.Mentions(new HashSet<string> { Local(p) })))
            {
                var arg = Checks.MathOf(Lowering.BaseArgument(def, p, IsFunction, Literal, ContractOf), this, ctor);
                // (the field's own value is wrapped where it is declared)
                given[Local(p)] = arg is MVar || inBase is MVar || !IsIntegral(p.Type) ? arg : MathTypes.Wrap(arg, p.Type);
            }
            return inBase.Substitute(given);
        }

        /// <summary>The data types named, their cases and the data types of their fields: Dafny's datatypes.</summary>
        private void DataTypes(IEnumerable<ISymbol> heapFields)
        {
            var defs = new HashSet<INamedTypeSymbol>(_pending.SelectMany(p => p.Source.DataTypes).Concat(_signatures.Values.SelectMany(s => s.DataTypes)), SymbolEqualityComparer.Default);
            // (the types of the fields: each map says its values are of its type's cases)
            foreach (var t in heapFields.Select(FieldType).Where(t => IsData(t) && !t.IsValueType))
            {
                defs.Add(Verifier.DataTypes.Def(t));
            }
            // (the types of the procedures' parameters and results: their facts name them, a body or none)
            foreach (var t in _pending.Select(p => p.Source).Concat(_signatures.Values).SelectMany(p => p.Method.Parameters.Select(x => x.Type).Append(Returns(p.Method))).Where(t => t != null && IsData(t)))
            {
                defs.Add(Verifier.DataTypes.Def(t));
            }
            if (defs.Count == 0)
            {
                return;
            }
            var cases = new HashSet<INamedTypeSymbol>(SymbolEqualityComparer.Default);
            for (var work = new Stack<INamedTypeSymbol>(defs); work.Count > 0;)
            {
                var d = work.Pop();
                foreach (var c in Data.KnownCases(Verifier.DataTypes.Def(d)) ?? new INamedTypeSymbol[0])
                {
                    if (cases.Add(c))
                    {
                        foreach (var f in Data.Fields(c).Where(f => IsData(f.Type)))
                        {
                            work.Push(Verifier.DataTypes.Def(f.Type));
                        }
                    }
                }
            }
            var list = new List<BoogiePrinter.DataCase>();
            var fields = new Dictionary<string, (string type, MExpr fact)>();
            foreach (var c in cases.OrderBy(x => Data.TagOf(x)))
            {
                var ctor = Verifier.DataTypes.Constructor(c) ?? throw new NotTranslated("a data case without its constructor: " + c.Name);
                var dc = new BoogiePrinter.DataCase
                {
                    Type = c,
                    Name = CaseName(c),
                    Test = CaseTest(c),
                    Tag = Data.TagOf(c),
                };
                foreach (var p in ctor.Parameters)
                {
                    // (read back from the field that holds it; one no field holds (D(int N) : A(N + 1)), from a function of
                    // its own: some argument the value was built of)
                    var back = Data.Holder(c, p) is IPropertySymbol holder ? FieldFunction(holder) : "$arg." + CaseKey(c) + "." + Ident(p.Name);
                    if (Data.Holder(c, p) == null && !fields.ContainsKey(back))
                    {
                        fields[back] = (TypeOf(p.Type), FieldFact(back, p.Type));
                    }
                    dc.AddParam((Local(p), TypeOf(p.Type), IsData(p.Type), back));
                    if (FieldOfType(new MVar(Local(p)), p.Type) is MExpr typed)
                    {
                        dc.AddGuard(typed);
                    }
                }
                // (a case's init properties: arguments after the positional ones)
                foreach (var ip in Verifier.DataTypes.InitFields(c))
                {
                    dc.AddParam((InitParam(ip), TypeOf(ip.Type), IsData(ip.Type), FieldFunction(ip)));
                    if (FieldOfType(new MVar(InitParam(ip)), ip.Type) is MExpr typed)
                    {
                        dc.AddGuard(typed);
                    }
                }
                foreach (var prop in Data.Fields(c))
                {
                    var fn = FieldFunction(prop);
                    MExpr value = Verifier.DataTypes.IsInitField(prop) ? new MVar(InitParam(prop)) : FieldValue(c, prop);
                    // (a computed one, as a base's argument: an integer the C# value, wrapped into the field's range as unchecked
                    // arithmetic does (checked, one that overflows throws, so there is no such value); a data value the
                    // field's where it is of the field's type)
                    var type = prop.OriginalDefinition.Type;
                    if (value is MVar)
                    {
                        dc.AddField((fn, value, null));
                    }
                    else if (IsIntegral(type))
                    {
                        dc.AddField((fn, MathTypes.Wrap(value, type), null));
                    }
                    else
                    {
                        dc.AddField((fn, value, FieldOfType(value, type)));
                    }
                    // (a field of data type: one of its cases, and not null where its type says so, as each construction is checked;
                    // an integer one in its type's range)
                    if (!fields.ContainsKey(fn))
                    {
                        fields[fn] = (TypeOf(prop.OriginalDefinition.Type), FieldFact(fn, prop.OriginalDefinition.Type));
                    }
                }
                list.Add(dc);
            }
            _printer.Data(list, fields.OrderBy(kv => kv.Key, StringComparer.Ordinal).Select(kv => (kv.Key, kv.Value.type, kv.Value.fact)).ToList());
            // (valid values: their invariants hold, and their parts with invariants are valid, case by case)
            var valid = new HashSet<INamedTypeSymbol>(_pending.SelectMany(p => p.Source.Valid).Concat(_signatures.Values.SelectMany(s => s.Valid)), SymbolEqualityComparer.Default);
            for (var work = new Stack<INamedTypeSymbol>(valid); work.Count > 0;)
            {
                foreach (var c in Data.KnownCases(work.Pop()) ?? new INamedTypeSymbol[0])
                {
                    // (a base's value is valid as the case it is)
                    if (HasInvariants(c) && valid.Add(c))
                    {
                        work.Push(c);
                    }
                    foreach (var f in Data.Fields(c).Where(f => HasInvariants(f.Type)))
                    {
                        if (valid.Add(Verifier.DataTypes.Def(f.Type)))
                        {
                            work.Push(Verifier.DataTypes.Def(f.Type));
                        }
                    }
                }
            }
            var dv = new MVar("d");
            var validity = new List<(string name, INamedTypeSymbol[] of, MExpr invariant, List<(string isCase, MExpr part)> parts)>();
            foreach (var t in valid.OrderBy(x => x.ToDisplayString(), StringComparer.Ordinal))
            {
                var invs = Verifier.DataTypes.Invariants(t).Select(inv => Checks.MathOf(Lowering.InvariantBody(inv.OriginalDefinition, IsFunction, Literal, ContractOf), this, inv.OriginalDefinition).Substitute("this", dv)).ToList();
                var parts = new List<(string, MExpr)>();
                foreach (var c in Data.KnownCases(t).Where(c => !SymbolEqualityComparer.Default.Equals(c, t) && HasInvariants(c)))
                {
                    parts.Add((CaseTest(c), new MOp(ValidName(c), dv)));
                }
                foreach (var c in Data.KnownCases(t))
                {
                    foreach (var f in Data.Fields(c).Where(f => HasInvariants(f.Type)))
                    {
                        parts.Add((CaseTest(c), OrElse(IsNull(new MOp(FieldFunction(f), dv)), new MOp(ValidName(f.Type), new MOp(FieldFunction(f), dv)))));
                    }
                }
                validity.Add((ValidName(t), Data.KnownCases(t).ToArray(), invs.Count == 0 ? MLit.True : AndAll(invs), parts));
            }
            _printer.Valid(validity);
        }

        /// <summary>System.Exception, of the program's compilation (what every exception is).</summary>
        public ITypeSymbol ExceptionType { set => _compilationException = value; }
        private ITypeSymbol _compilationException;

        /// <summary>
        /// Which functions read arrays only through their own array parameters (and call only such functions, on
        /// them): their value depends on those arrays' elements alone, so a write of another
        /// array leaves it as it was. The others depend on the element maps whole.
        /// </summary>
        private void OwnArrays()
        {
            var functions = _pending.Where(p => (p.FunctionBody != null || IsFunction(p.Source.Method) && ReadsNothing(p.Source.Method)) && !p.Source.IsPredicate && OverPredicate(p.Source.Method) == null && !TakesState(p.Source.Method)).ToDictionary(p => p.Source.Method, p => p, (IEqualityComparer<IMethodSymbol>)SymbolEqualityComparer.Default);
            var own = functions.Keys.ToHashSet<IMethodSymbol>(SymbolEqualityComparer.Default);
            for (bool shrank = true; shrank;)
            {
                shrank = false;
                foreach (var p in functions.Values.Where(p => own.Contains(p.Source.Method)).ToList())
                {
                    var mine = ArrayParams(p.Source.Method).Select(o => o.param).ToHashSet();
                    if (!new[] { p.FunctionBody }.Where(x => x != null).Concat(p.Requires.Select(r => r.Expr)).Concat(p.Ensures.Select(x => x.Expr)).All(x => Reads(x, mine, own)))
                    {
                        own.Remove(p.Source.Method);
                        shrank = true;
                    }
                }
            }
            _printer.OwnArrays = m => own.Contains(m.OriginalDefinition) ? ArrayParams(m.OriginalDefinition) : null;
        }

        private bool Reads(MExpr e, HashSet<string> mine, HashSet<IMethodSymbol> own) => e switch
        {
            // (an array's cells: its element type's map, or the boxes' where they are kept so, which a list's items are in too)
            MOp { Op: "sel" } s when s.Args.Length == 3 && s.Args[0] is MVar map && (IsElementMap(map.Name) || map.Name == BoxItems) =>
                s.Args[1] is MVar a && mine.Contains(a.Name) && Reads(s.Args[2], mine, own),
            MOp op => op.Args.All(x => Reads(x, mine, own)),
            MQuant q => (q.Range == null || Reads(q.Range, mine, own)) && Reads(q.Body, mine, own),
            MMapLambda l => Reads(l.Body, mine, own),
            MFnApp f => own.Contains(f.Callee) && ArrayParams(f.Callee).All(o => f.Args[o.arg] is MVar a && mine.Contains(a.Name)) && f.Args.All(x => Reads(x, mine, own)),
            _ => true,
        };

        private List<(int arg, string param, string map)> ArrayParams(IMethodSymbol m) =>
            m.Parameters.Where(x => IsArray(x.Type)).Select(x => (x.Ordinal + (m.IsStatic ? 0 : 1), Local(x), Elements(x.Type))).ToList();

        // (and a function of its contract alone whose body reads nothing of the memory: no array, no field, calling only
        // such functions or mathematics; its procedure's value is then of its arguments alone too)
        private bool ReadsNothing(IMethodSymbol m) => m.IsStatic && !m.IsAbstract && !Engine.IsOverridable(m) && m.Parameters.All(x => Scalar(x.Type)) && FieldsOf(m).Count == 0 &&
            m.DeclaringSyntaxReferences.Select(r => r.GetSyntax()).All(d => !d.DescendantNodes().Any(n => n is ElementAccessExpressionSyntax || n is ObjectCreationExpressionSyntax ||
                n is InvocationExpressionSyntax inv && !(Lowering.IsSpecCall(inv) || Lowering.Called(inv)?.ContainingType?.ToDisplayString() == "System.Math")));

        private HashSet<string> _allMaps = new HashSet<string>();

        /// <summary>
        /// What an await in this procedure may change, as far as its proof can tell (#90): every map but the class fields,
        /// and the fields its code and contract name, the contracts of what it calls, the functions it calls read. A
        /// field none of them names is never read here, so its value after the await can't matter. Null (all of them)
        /// where it can't be told: delegates, predicates.
        /// </summary>
        private HashSet<string> AwaitMaps(HProcedure p, Dictionary<IMethodSymbol, HashSet<string>> writes)
        {
            // (a delegate it invokes may read anything; one only made, a query's lambda, runs nothing here)
            if (p.Blocks.SelectMany(b => b.Stmts).Any(st => st is MInvoke) || p.Source.Preds.Count > 0 || p.Source.DelegateKeys.Count > 0)
            {
                return null;
            }
            if (_byMethod == null)
            {
                _byMethod = new Dictionary<IMethodSymbol, KProcedure>(SymbolEqualityComparer.Default);
                foreach (var q in _pending)
                {
                    _byMethod.TryAdd(q.Source.Method.OriginalDefinition, q.Source);
                }
                _classFields = _pending.SelectMany(q => q.Source.Fields).Select(FieldMap).ToHashSet();
            }
            var fields = new HashSet<ISymbol>(p.Source.Fields, SymbolEqualityComparer.Default);
            foreach (var c in p.Source.Calls.Concat(p.Source.LibCalls).Select(c => c.OriginalDefinition))
            {
                var callee = _byMethod.TryGetValue(c, out var own) ? own : _signatures.TryGetValue(c, out var sig) ? sig : null;
                // (one without a procedure isn't a Boogie call: lowered here, EF's and LINQ's, its fields this procedure's own)
                if (callee != null)
                {
                    fields.UnionWith(callee.Fields);
                }
                if (IsFunction(c))
                {
                    fields.UnionWith(FieldsOf(c));
                }
            }
            var named = fields.Select(FieldMap).ToHashSet();
            var mine = writes.TryGetValue(p.Source.Method, out var w) ? w : _allMaps;
            return _allMaps.Where(m => mine.Contains(m) && (!_classFields.Contains(m) || named.Contains(m))).ToHashSet();
        }

        /// <summary>
        /// The inferred frames asked for: of what a method with a frame calls, and of what those call in turn. One that a
        /// write or a call refutes whatever the state is left out here, with those that hold only by it; the others are
        /// the solver's to refute (Houdini's greatest fixpoint: methods that call each other hold together, or none does).
        /// </summary>
        private void InferredFrames()
        {
            var candidates = _pending.ToDictionary(p => p, p => p.Blocks.SelectMany(b => b.Stmts).OfType<MAssert>().Where(a => a.Check is { Id: Checks.Candidate, Key.IsFrame: true }).ToList());
            var ofFact = candidates.Where(kv => kv.Value.Count > 0).GroupBy(kv => kv.Value[0].Check.Key).ToDictionary(g => g.Key, g => g.SelectMany(kv => kv.Value).ToList());
            var refuted = ofFact.Where(kv => kv.Value.Any(a => a.Cond is MLit && a.Cond.Equals(MLit.False))).Select(kv => kv.Key).ToHashSet();
            // (a lambda checked only where it is applied: proved of those arguments, not of every one)
            refuted.UnionWith(candidates.Where(kv => kv.Value.Count > 0 && _printer.CheckedWhereApplied(kv.Key.Source.Method)).Select(kv => kv.Value[0].Check.Key));
            // (a delegate's frame, assumed where the delegate is made)
            var made = _pending.ToDictionary(p => p, p =>
            {
                var called = p.Blocks.SelectMany(b => b.Stmts).OfType<MAssert>().Where(a => a.Check?.From != null).Select(a => a.Check.From).ToHashSet();
                return p.Blocks.SelectMany(b => b.Stmts).OfType<MAssume>().Where(a => a.Check is { Id: Checks.FactUse, Key.IsFrame: true }).Select(a => a.Check.Key).Where(k => !called.Contains(k)).ToHashSet();
            });
            for (bool more = true; more;)
            {
                more = false;
                foreach (var (fact, checks) in ofFact)
                {
                    more |= checks.Any(a => a.Check.From != null && refuted.Contains(a.Check.From)) && refuted.Add(fact);
                }
            }
            var asked = new HashSet<Fact>();
            var work = new Stack<Fact>(_pending.SelectMany(p => p.Blocks).SelectMany(b => b.Stmts).OfType<MAssert>()
                .Where(a => a.Check?.From != null && a.Check.Id != Checks.Candidate).Select(a => a.Check.From).Concat(_pending.Where(p => p.Frame != null).SelectMany(p => made[p])));
            var makes = candidates.Where(kv => kv.Value.Count > 0).ToLookup(kv => kv.Value[0].Check.Key, kv => made[kv.Key]);
            while (work.Count > 0)
            {
                var fact = work.Pop();
                if (!refuted.Contains(fact) && asked.Add(fact) && ofFact.TryGetValue(fact, out var checks))
                {
                    foreach (var other in checks.Where(a => a.Check.From != null).Select(a => a.Check.From).Concat(makes[fact].SelectMany(x => x)))
                    {
                        work.Push(other);
                    }
                }
            }
            foreach (var p in _pending)
            {
                bool proves = candidates[p].Count > 0 && asked.Contains(candidates[p][0].Check.Key);
                var by = p.Blocks.SelectMany(b => b.Stmts).OfType<MAssert>().Where(a => a.Check?.From != null && (proves || a.Check.Id != Checks.Candidate)).Select(a => a.Check.From).ToHashSet();
                if (proves || p.Frame != null)
                {
                    by.UnionWith(made[p]);
                }
                foreach (var b in p.Blocks)
                {
                    b.Stmts.RemoveAll(s => s is MAssert { Check: { Id: Checks.Candidate, Key.IsFrame: true } } && !proves ||
                                           s is MAssume { Check: { Id: Checks.FactUse, Key.IsFrame: true } use } && !(asked.Contains(use.Key) && by.Contains(use.Key)));
                }
            }
        }

        private Dictionary<IMethodSymbol, KProcedure> _byMethod;
        private HashSet<string> _classFields;

        public bool AddDisabled(int disabled) => Disabled.Add(disabled);

        /// <summary>
        /// Where a candidate of an inferred fact is left out, every candidate and assumption of that fact is: those newly
        /// left out here, each with its method and that method's procedures.
        /// </summary>
        public List<(MethodResult method, List<string> procedures)> LeaveOutUses()
        {
            var keys = new HashSet<Fact>(Disabled.Where(Lines.ContainsKey).Select(l => Lines[l].Key).Where(k => k != null));
            // (a frame that holds only by one left out: left out too)
            for (bool more = keys.Any(k => k.IsFrame); more;)
            {
                more = false;
                foreach (var c in Lines.Values.Where(c => c.Id == Checks.Candidate && c.From != null && keys.Contains(c.From)))
                {
                    more |= keys.Add(c.Key);
                }
            }
            var touched = new List<(MethodResult, List<string>)>();
            foreach (var (line, c) in Lines)
            {
                if (c.Key != null && keys.Contains(c.Key) && Disabled.Add(line) && c.Method != null)
                {
                    touched.Add((c.Method, Procedures.TryGetValue(c.Method, out var ps) ? ps : new List<string>()));
                }
            }
            return touched;
        }

        /// <summary>
        /// The inferred facts' procedures, by fact: those that prove it and those that assume it. They are verified
        /// together: an assumption stands only by a proof of this run.
        /// </summary>
        public Dictionary<Fact, (HashSet<string> proving, HashSet<string> assuming)> FactProcedures()
        {
            var groups = new Dictionary<Fact, (HashSet<string>, HashSet<string>)>();
            foreach (var c in Lines.Values.Where(c => c.Key != null && c.Method != null))
            {
                if (!groups.TryGetValue(c.Key, out var g))
                {
                    groups[c.Key] = g = (new HashSet<string>(), new HashSet<string>());
                }
                (c.Id == Checks.Candidate ? g.Item1 : g.Item2).UnionWith(Procedures.TryGetValue(c.Method, out var ps) ? ps : new List<string>());
            }
            return groups;
        }

        /// <summary>Leaves out every assumption of a fact (one no candidate of this run proves).</summary>
        public void LeaveOutFact(Fact key)
        {
            foreach (var (line, c) in Lines)
            {
                if (key.Equals(c.Key))
                {
                    Disabled.Add(line);
                }
            }
        }

        /// <summary>A set of globals of each procedure's, with those of everything it calls.</summary>
        /// <param name="selfWrites">With the fields of the new object a constructor not translated sets (written there only).</param>
        /// <summary>
        /// What a loop keeps of a map it writes: every object but those its statements may write, each by its own
        /// frame, said of what the loop doesn't change (so the same at every iteration). Null: the map isn't written
        /// in the loop, or a statement's frame isn't known, or isn't the same at every iteration.
        /// </summary>
        /// <summary>May a loop's statements write this map: a store to it, a call of what writes it or isn't known, a delegate's call.</summary>
        private static bool LoopWrites(HLoopFrame frame, string map, Dictionary<IMethodSymbol, HashSet<string>> writes) =>
            frame.Stores.Any(s => s.map == map) || frame.Invokes.Count > 0 ||
            frame.Calls.Any(c => !(writes.TryGetValue(c.callee, out var w) || writes.TryGetValue(c.callee.OriginalDefinition, out w)) || w.Contains(map));

        private HLoopFrame.Kept LoopKeeps(HLoopFrame frame, string map, Dictionary<IMethodSymbol, HProcedure> procedures,
            Dictionary<IMethodSymbol, HashSet<string>> writes, Dictionary<IMethodSymbol, HashSet<string>> any)
        {
            var kept = new HLoopFrame.Kept { Map = map };
            bool written = false;
            bool Same(MExpr e) => e is MLit || e is MVar v && !frame.Assigned.Contains(v.Name) && !IsHeapMap(v.Name);
            // (a set of objects that reads no state: these, and their unions)
            bool SameSet(MExpr e) => Same(e) || e is MOp { Op: "set.union" } u && u.Args.All(SameSet) || e is MOp { Op: "set.of" or "set.ofbox", Args: [var of] } && Same(of);
            foreach (var (_, at) in frame.Stores.Where(s => s.map == map))
            {
                written = true;
                if (at == null || !Same(at))
                {
                    return null;
                }
                // (an object made in the loop: its row is written, and it wasn't there when the loop was entered)
                kept.Exact &= at is MVar;
                kept.Objects.Add(at);
            }
            foreach (var (callee, receiver, args, known) in frame.Calls)
            {
                var m = writes.ContainsKey(callee) ? callee : callee.OriginalDefinition;
                if (!writes.TryGetValue(m, out var w))
                {
                    return null;
                }
                if (!w.Contains(map))
                {
                    continue;
                }
                written = true;
                // (a callee that makes no object writes only what was there: its frame's objects, at every object)
                kept.Exact &= !w.Contains("$Alloc");
                if (!known || !procedures.TryGetValue(m, out var procedure))
                {
                    return null;
                }
                var (says, set, self) = _printer.ChangedBy(procedure, map, w, any.TryGetValue(m, out var a) ? a : _allMaps);
                if (!says || self && !(receiver != null && Same(receiver)))
                {
                    return null;
                }
                if (self)
                {
                    kept.Objects.Add(receiver);
                }
                if (set != null)
                {
                    var given = new Dictionary<string, MExpr>();
                    if (receiver != null)
                    {
                        given["this"] = receiver;
                    }
                    for (int k = 0; k < m.Parameters.Length && k < args.Length; k++)
                    {
                        given[Local(m.Parameters[k])] = args[k];
                    }
                    if (set.Subterms().Any(x => x is MVar v && !given.ContainsKey(v.Name)))
                    {
                        return null;
                    }
                    var here = set.Substitute(given);
                    if (!SameSet(here))
                    {
                        return null;
                    }
                    kept.Sets.Add(here);
                    kept.Exact &= ObjectsOf(here, kept.Objects);
                }
            }
            foreach (var (called, key) in frame.Invokes)
            {
                written = true;
                kept.Exact = false;
                // (a delegate's frame says nothing of a shared variable's cell)
                if (!(called is MVar && Same(called)) || Closures.IsCell(map))
                {
                    return null;
                }
                if (!kept.Delegates.Any(d => d.key == key && ((MVar)d.called).Name == ((MVar)called).Name))
                {
                    kept.Delegates.Add((called, key));
                }
            }
            return written ? kept : null;
        }

        /// <summary>The objects of a set that is some objects' (ObjSet.Of, their unions, the empty set), added; false of any other set.</summary>
        private static bool ObjectsOf(MExpr set, List<MExpr> objects)
        {
            switch (set)
            {
                case MOp { Op: "set.of", Args: [var one] }:
                    objects.Add(one);
                    return true;
                case MOp { Op: "set.ofbox", Args: [var boxed] }:
                    objects.Add(new MOp("$unbox.Ref", boxed));
                    return true;
                case MOp { Op: "set.union" } union:
                    return union.Args.All(a => ObjectsOf(a, objects));
                case MLit { IsNoObjects: true }:
                    return true;
                default:
                    return false;
            }
        }

        /// <summary>
        /// Is a map one a write of a [Model] function's values changes: its own, or, of a collection's (Size, Items),
        /// any the collections have, whose names are of their elements' kinds?
        /// </summary>
        internal static bool IsModelOf(string map, IMethodSymbol model) =>
            map == UserModel(model).Name ||
            CollectionKind(model.Parameters[0].Type) != null && IsModelMap(map) && !IsLibraryState(map) && !map.StartsWith(UserModelPrefix, StringComparison.Ordinal);

        private Dictionary<IMethodSymbol, HashSet<string>> Closed(Func<HProcedure, HashSet<string>> own, bool selfWrites = false, bool atExisting = false)
        {
            // (a List<string>'s and a List<string?>'s member are one symbol here, and write the same)
            var each = _pending.GroupBy<HProcedure, IMethodSymbol>(p => p.Source.Method, SymbolEqualityComparer.Default).Select(g => g.First()).ToList();
            var ofModel = new Dictionary<IMethodSymbol, HashSet<string>>(SymbolEqualityComparer.Default);
            HashSet<string> MapsOf(IMethodSymbol model) =>
                ofModel.TryGetValue(model, out var maps) ? maps : ofModel[model] = new HashSet<string>(_allMaps.Where(x => IsModelOf(x, model)));
            var sets = each.ToDictionary(p => p.Source.Method, p => new HashSet<string>(own(p)), (IEqualityComparer<IMethodSymbol>)SymbolEqualityComparer.Default);
            // (a virtual member's call may run any override: what each does, it does; one of them not here, anything)
            // (of the writes at objects a caller had: not a collection's member called only on collections made here)
            var edges = each.ToDictionary(p => p.Source.Method, p => p.Source.Calls.Where(c => !atExisting || !p.Source.CallsOnItsOwn.Contains(c)).ToList(), (IEqualityComparer<IMethodSymbol>)SymbolEqualityComparer.Default);
            foreach (var p in _pending.Where(p => p.Source.Method.IsVirtual || p.Source.Method.IsAbstract || p.Source.Method.IsOverride))
            {
                // (a [Pure] member whose every override is [Pure] too: no call of it writes anything, whichever runs)
                if (IsFunction(p.Source.Method) && OverridesOf(p.Source.Method).All(o => ContractOf(o.OriginalDefinition) is Contract oc && oc.IsPure))
                {
                    continue;
                }
                foreach (var o in OverridesOf(p.Source.Method).Select(o => o.OriginalDefinition))
                {
                    if (sets.ContainsKey(o))
                    {
                        edges[p.Source.Method].Add(o);
                    }
                    else
                    {
                        sets[p.Source.Method].UnionWith(_allMaps);
                    }
                }
                // (a call that may run an override not seen changes any map: of its objects' state, what the
                // member's frame allows, written or default)
                // (a library member's stub: what it says, unless it may run the program's code)
                // (a [Pure] stub says it changes nothing, whichever of the library's runs: trusted, like all it says)
                bool library = p.Source.Method.DeclaringSyntaxReferences.Length == 0 && ContractOf(p.Source.Method) is Contract pc && pc.IsStub;
                if (Engine.IsOverridable(p.Source.Method) &&
                    !(library && (ContractOf(p.Source.Method).IsPure || KernelTypes.RunsUserCode != null && !KernelTypes.RunsUserCode(p.Source.Method))))
                {
                    sets[p.Source.Method].UnionWith(_allMaps);
                }
            }
            // (a body not translated: what CsVerify's effects analysis says it writes, which is anything but the fields it doesn't)
            // (a lemma's or a ghost method's call runs nothing: the state after it is the state before it)
            foreach (var p in _pending.Where(p => p.Source.Opaque && !SpecSymbols.IsGhostMethod(p.Source.Method)))
            {
                var (written, all) = KernelTypes.FieldEffectsOf?.Invoke(p.Source.Method) ?? (null, true);
                // (a [Pure] one is a function of the state: it writes no array and makes no object a caller sees, so two
                // calls with nothing written between them give one value; a field only where the analysis finds a write)
                if (!all && ContractOf(p.Source.Method) is Contract { IsPure: true })
                {
                    sets[p.Source.Method].UnionWith(written.Select(FieldMap).Where(_allMaps.Contains));
                    continue;
                }
                // (the boxes' map holds arrays' cells too: kept only where the body writes no array a caller had)
                // (nor what the kernel has no model of: a library's member, or a body that calls one, may change it, but for one
                // whose library says it doesn't)
                // (nor the variables a lambda or a local function shares with what it is in: the analysis is of fields)
                var kept = all ? new HashSet<string>() : new HashSet<string>(_allMaps.Where(x => IsObjectMap(x) && (!IsLibraryState(x) || ContractOf(p.Source.Method) is Contract { Header.WritesHidden: false }) && !(IsNested(p.Source.Method) && Closures.IsCell(x)) &&
                    (x != BoxItems || KernelTypes.MayWriteHeap != null && !KernelTypes.MayWriteHeap(p.Source.Method))));
                if (!all)
                {
                    // (a constructor's: and the new object's fields it sets)
                    var self = selfWrites && p.Source.Method.MethodKind == MethodKind.Constructor ? KernelTypes.SelfWritesOf?.Invoke(p.Source.Method) : null;
                    foreach (var f in written.Concat(self ?? Enumerable.Empty<ISymbol>()))
                    {
                        if (f is IMethodSymbol model)
                        {
                            kept.ExceptWith(MapsOf(model));
                        }
                        else
                        {
                            kept.Remove(FieldMap(f));
                        }
                    }
                }
                sets[p.Source.Method].UnionWith(_allMaps.Where(x => !kept.Contains(x)));
            }
            // (a delegate's call runs whichever body it was made of: anything)
            foreach (var p in _pending.Where(p => p.Source.Method.MethodKind == MethodKind.DelegateInvoke))
            {
                sets[p.Source.Method].UnionWith(_allMaps);
            }
            // (the least fixed point: a member whose set grew is propagated to its callers again)
            var callers = edges.SelectMany(e => e.Value.Select(c => (caller: e.Key, callee: c))).Where(e => sets.ContainsKey(e.callee))
                .ToLookup(e => e.callee, e => e.caller, (IEqualityComparer<IMethodSymbol>)SymbolEqualityComparer.Default);
            var work = new Queue<IMethodSymbol>(sets.Keys);
            var waiting = new HashSet<IMethodSymbol>(work, SymbolEqualityComparer.Default);
            while (work.Count > 0)
            {
                var callee = work.Dequeue();
                waiting.Remove(callee);
                foreach (var caller in callers[callee])
                {
                    var set = sets[caller];
                    int before = set.Count;
                    if (!ReferenceEquals(set, sets[callee]))
                    {
                        set.UnionWith(sets[callee]);
                    }
                    if (set.Count > before && waiting.Add(caller))
                    {
                        work.Enqueue(caller);
                    }
                }
            }
            return sets;
        }
    }
}
