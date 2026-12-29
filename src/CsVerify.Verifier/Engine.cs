using System;
using System.Collections.Generic;
using System.IO;
using System.Linq;
using CsVerify.Analyzers;
using Microsoft.CodeAnalysis;
using Microsoft.CodeAnalysis.CSharp;
using Microsoft.CodeAnalysis.CSharp.Syntax;
using Microsoft.CodeAnalysis.Diagnostics;
using Microsoft.CodeAnalysis.FlowAnalysis;
using Microsoft.CodeAnalysis.Operations;

namespace CsVerify.Verifier
{
    public sealed class VerifierOptions
    {
        /// <summary>
        /// Bounded integers (the default): run-time integer arithmetic and narrowing conversions are C#'s, so
        /// overflow is reported unless it throws (checked) or wraps on purpose (unchecked). False makes every
        /// integer mathematical, which is unsound for code that can overflow.
        /// </summary>
        public bool CheckOverflow = true;
        /// <summary>
        /// The nullable context the sources are compiled in (the project's &lt;Nullable&gt;). Non-nullable reference
        /// types are contracts; oblivious ones (nullable disabled) are maybe-null, so only an enabled context lets
        /// the verifier know anything is not null.
        /// </summary>
        public NullableContextOptions Nullable = NullableContextOptions.Enable;
        /// <summary>
        /// Read the EF model from the configuration's source only, without loading the program to ask EF for its own
        /// (which runs the program's contexts' constructors and model configuration).
        /// </summary>
        public bool EfStaticModel;
        public int TimeoutMs = 10000;
        public int MaxPaths = 5000;
        /// <summary>
        /// The most time a method's verification may take, all rounds included (milliseconds; 0 for no limit). Past it,
        /// its remaining obligations are not proved (CSV1901): the method is reported not verified, never verified.
        /// </summary>
        public int MethodBudgetMs;
        /// <summary>The solvers run side by side (Boogie's /vcsCores); 0 for one a core.</summary>
        public int Cores;
        /// <summary>Verify only the methods whose name (Type.Method) contains one of these; all, if empty.</summary>
        public List<string> Only = new List<string>();
        internal bool Selects(string method) => Only.Count == 0 || Only.Any(o => method.Contains(o, StringComparison.Ordinal));

        /// <summary>Selected by its name (Type.Method) or its full one (Outer.Type.Method, a nested type's).</summary>
        internal bool Selects(string method, IMethodSymbol m) => Selects(method) || Selects(FullName(m));

        internal static string FullName(IMethodSymbol m)
        {
            var name = m.Name;
            for (var t = m.ContainingType; t != null; t = t.ContainingType)
            {
                name = t.Name + "." + name;
            }
            return name;
        }
        public string Z3Path;
        /// <summary>The file of the methods proved before (--cache): one whose proof depends on nothing changed isn't proved again.</summary>
        public string CachePath;
        /// <summary>Where to write the Boogie program the engine verifies (to read the translation), if anywhere.</summary>
        public string BoogieOut;
        /// <summary>
        /// Let the solver reason about products of two variables and quotients by one itself. Off unless asked for:
        /// its arithmetic is linear, as ATS's constraint solver's is (and Dafny's under --disable-nonlinear-arithmetic),
        /// and a proof that needs a nonlinear fact states it (CsVerify.Arith's lemmas). On, such proofs need less
        /// said and are less steady: one that fails may take a moment or all the time it is given.
        /// </summary>
        public bool NonlinearArithmetic;
        /// <summary>The program's assembly name (the project's), so that what InternalsVisibleTo grants it is visible.</summary>
        public string AssemblyName = "CsVerifyTarget";
        public List<string> Defines = new List<string>();
        public List<string> References = new List<string>();
        /// <summary>Analyzer assemblies whose source generators run on the program (the project's @(Analyzer)), and the analyzer config they read.</summary>
        public List<string> Analyzers = new List<string>();
        public List<string> AnalyzerConfigs = new List<string>();
        /// <summary>The kinds of check proved (<see cref="Verifier.Checks"/>); null for all. The rest are assumed.</summary>
        public HashSet<string> CheckKinds;

        /// <summary>Adds preprocessor symbols: one, or a list of them as the compiler takes it.</summary>
        public void AddDefine(string define) => Defines.AddRange(PreprocessorSymbols.Split(define));

        public void AddOnly(string only) => Only.Add(only);

        public void AddReference(string reference) => References.Add(reference);

        /// <summary>
        /// The projects the program references (--project-reference), as their builds describe them: each compiled as a
        /// project of its own, which the program's compilation references in place of its assembly.
        /// </summary>
        public List<ProjectReference> ProjectReferences = new List<ProjectReference>();
        /// <summary>
        /// The native libraries the program's packages bring (--native, the MSBuild target's): what a database provider
        /// loads where EF's model is built (SQLite's e_sqlite3).
        /// </summary>
        public List<string> NativeLibraries = new List<string>();

        /// <summary>Is an obligation (or a diagnostic) with this id checked in the profile?</summary>
        internal bool Checked(string id) => CheckKinds == null || !(Verifier.Checks.KindOf(id) is string kind) || CheckKinds.Contains(kind);
    }

    public sealed class VerificationDiagnostic
    {
        public readonly string Id;
        public readonly bool IsError;
        public readonly string Message;
        public readonly FileLinePositionSpan Span;

        public VerificationDiagnostic(string id, bool isError, string message, FileLinePositionSpan span)
        {
            Id = id;
            IsError = isError;
            Message = message;
            Span = span;
        }

        public int Line => Span.StartLinePosition.Line + 1;

        /// <summary>Of an inferred fact that didn't hold (Checks.Candidate, never reported): the program's line it is on.</summary>
        internal int FactLine;

        /// <summary>
        /// For a failed obligation, where the unknown values its condition mentions come from (the library report):
        /// "library M" (a library member without a contract: its result, or what it may have changed), "source M" (a
        /// method of the program without postconditions), "a loop without invariants". Empty if it mentions none.
        /// </summary>
        public IReadOnlyCollection<string> Causes = Array.Empty<string>();

        public override string ToString() => Format(withEnd: false);

        /// <summary>
        /// The diagnostic in MSBuild's canonical format, on one line: MSBuild reads its tools' output line by line, and
        /// a message that quotes a call written on several lines would be cut at the first. With its end,
        /// file(line,col,endLine,endCol), an IDE can underline all of the code it is about.
        /// </summary>
        public string Format(bool withEnd)
        {
            var (start, end) = (Span.StartLinePosition, Span.EndLinePosition);
            var position = $"{start.Line + 1},{start.Character + 1}" + (withEnd ? $",{end.Line + 1},{end.Character + 1}" : "");
            var message = System.Text.RegularExpressions.Regex.Replace(Message, @"\s*[\r\n]\s*", " ");
            return $"{Span.Path}({position}): {(IsError ? "error" : "warning")} {Id}: {message}";
        }
    }

    public sealed class MethodResult
    {
        public string Name;
        /// <summary>A method --only leaves out: its contract, which its callers call; it isn't verified or reported.</summary>
        internal bool Unselected;
        /// <summary>Where it is declared (file and line): which of several overloads it is.</summary>
        public string Declared;
        public int Obligations, Proved;
        /// <summary>How long solving it took (milliseconds), all rounds included.</summary>
        public long Milliseconds;
        /// <summary>Proved before, with what its proof depends on unchanged (--cache): not given to the solver this time.</summary>
        public bool Cached;
        public readonly List<VerificationDiagnostic> Diagnostics = new List<VerificationDiagnostic>();
        /// <summary>The external members whose (trusted) stub contracts the proof of this method assumed.</summary>
        public readonly SortedSet<string> Assumptions = new SortedSet<string>(StringComparer.Ordinal);
        /// <summary>The calls (and property reads) in this method of library members without a contract: each
        /// member, and where (file and position).</summary>
        public readonly HashSet<(string member, string at)> LibraryCalls = new HashSet<(string, string)>();
        /// <summary>Obligations outside the check profile: assumed, not proved.</summary>
        public int AssumedObligations;
        /// <summary>Constructs the verifier does not model, treated as unknown values (only within a check profile).</summary>
        public int Unmodeled;
        /// <summary>The method isn't verified (CSV1902: its body isn't translated, or Boogie couldn't decide it).</summary>
        public bool NotVerified;
        public bool Verified => !NotVerified && Diagnostics.All(d => !d.IsError);
        /// <summary>A lambda's or a local function's flow graph (its enclosing method's gives it).</summary>
        internal Microsoft.CodeAnalysis.FlowAnalysis.ControlFlowGraph Graph;

        public bool AddAssumption(string assumption) => Assumptions.Add(assumption);

        public void AddAssumptions(IEnumerable<string> other) => Assumptions.UnionWith(other);

        public void AddDiagnostic(VerificationDiagnostic diagnostic) => Diagnostics.Add(diagnostic);

        public void AddDiagnostics(IEnumerable<VerificationDiagnostic> collection) => Diagnostics.AddRange(collection);

        public bool AddLibraryCall((string member, string at) libraryCall) => LibraryCalls.Add(libraryCall);

        public void AddLibraryCalls(IEnumerable<(string member, string at)> other) => LibraryCalls.UnionWith(other);

        public int RemoveDiagnostics(Predicate<VerificationDiagnostic> match) => Diagnostics.RemoveAll(match);

        /// <summary>Starts the method's results over (for a run again: see Engine.RunMethod).</summary>
        internal void Clear()
        {
            Obligations = Proved = AssumedObligations = Unmodeled = 0;
            NotVerified = false;
            Diagnostics.Clear();
            Assumptions.Clear();
            LibraryCalls.Clear();
        }
    }

    public sealed class VerificationResult
    {
        public readonly List<MethodResult> Methods = new List<MethodResult>();
        public readonly List<VerificationDiagnostic> CompilationErrors = new List<VerificationDiagnostic>();
        /// <summary>Why Boogie verified nothing, when it failed (its methods are then not verified, CSV1902, with this reason).</summary>
        public string BoogieFailure;
        /// <summary>Analyzer errors outside any method body (a linear field in a non-linear type, say).</summary>
        public readonly List<VerificationDiagnostic> AnalyzerErrors = new List<VerificationDiagnostic>();
        /// <summary>The external members whose (trusted) stub contracts some proof assumed.</summary>
        public readonly SortedSet<string> Assumptions = new SortedSet<string>(StringComparer.Ordinal);
        /// <summary>What the run warns of (printed as it runs): a source generator that failed, a project a compilation retargets.</summary>
        public readonly List<string> Warnings = new List<string>();
        /// <summary>How long each phase of the run took (milliseconds), in order: compiling, translating, solving...</summary>
        public readonly List<(string phase, long ms)> Phases = new List<(string, long)>();

        /// <summary>The phase that ends now: the time since the clock last started, which starts again.</summary>
        internal void Lap(string phase, System.Diagnostics.Stopwatch clock)
        {
            Phases.Add((phase, clock.ElapsedMilliseconds));
            clock.Restart();
        }

        public void AddAnalyzerError(VerificationDiagnostic analyzerError) => AnalyzerErrors.Add(analyzerError);

        public void AddAssumptions(IEnumerable<string> other) => Assumptions.UnionWith(other);

        public void AddCompilationError(VerificationDiagnostic compilationError) => CompilationErrors.Add(compilationError);

        public void AddMethod(MethodResult method) => Methods.Add(method);
        public IEnumerable<VerificationDiagnostic> Diagnostics =>
            CompilationErrors.Concat(AnalyzerErrors).Concat(Methods.SelectMany(m => m.Diagnostics));
        public bool Success => !Diagnostics.Any(d => d.IsError);
        public MethodResult this[string name] => Methods.FirstOrDefault(m => m.Name == name || m.Name.EndsWith("." + name));

        /// <summary>The results of programs verified separately, as one.</summary>
        public static VerificationResult Combine(IReadOnlyList<VerificationResult> results)
        {
            if (results.Count == 1)
            {
                return results[0];
            }
            var all = new VerificationResult();
            foreach (var r in results)
            {
                all.Methods.AddRange(r.Methods);
                all.CompilationErrors.AddRange(r.CompilationErrors);
                all.AnalyzerErrors.AddRange(r.AnalyzerErrors);
                all.Assumptions.UnionWith(r.Assumptions);
                all.Warnings.AddRange(r.Warnings);
                foreach (var (phase, ms) in r.Phases)
                {
                    var k = all.Phases.FindIndex(p => p.phase == phase);
                    if (k < 0)
                    {
                        all.Phases.Add((phase, ms));
                    }
                    else
                    {
                        all.Phases[k] = (phase, all.Phases[k].ms + ms);
                    }
                }
            }
            return all;
        }
    }

    /// <summary>Builds the compilation (with CSVERIFY_SPEC defined) and verifies every method with a body.</summary>
    public sealed class Engine : IDisposable
    {
        public readonly VerifierOptions Options;
        private readonly Compilation _compilation;
        internal Compilation Compilation => _compilation;
        private readonly Dictionary<IMethodSymbol, Contract> _contracts = new Dictionary<IMethodSymbol, Contract>(SymbolEqualityComparer.Default);

        internal readonly DataTypes Data;
        internal readonly FieldEffects Fields;
        internal readonly EnumeratedCollections Enumerated;
        internal readonly StaticInitialization Statics;
        /// <summary>The program's types, each once (a partial one has several declarations).</summary>
        internal readonly IReadOnlyList<INamedTypeSymbol> SourceTypes;
        /// <summary>Does the program use dynamic frames (Spec.Modifies/Reads/Fresh, ObjSet)? Allocation is tracked only then.</summary>
        internal readonly bool UsesDynamicFrames;
        internal readonly LockGuards Locks;
        internal readonly LockLevels Levels;
        /// <summary>The Entity Framework Core model, or null for a program that doesn't reference EF Core.</summary>
        internal readonly EfModel Ef;

        internal readonly Atomics Atomics;
        /// <summary>Are there [Owned] classes? Then the ownership-tree map Root is tracked.</summary>
        internal readonly bool UsesOwnership;
        /// <summary>The program uses ATS's manual memory (Mem, Ptr and the views of its cells).</summary>
        internal readonly bool UsesMemory;
        /// <summary>The program speaks of permissions (Spec.Acc): to objects, or to array cells.</summary>
        internal readonly bool UsesPermissions;
        private readonly Dictionary<ISymbol, int> _fieldIds = new Dictionary<ISymbol, int>(SymbolEqualityComparer.Default);

        /// <summary>A number for each field, for masks indexed by field (permissions to single fields).</summary>
        internal int FieldId(ISymbol field)
        {
            if (!_fieldIds.TryGetValue(field, out var id))
            {
                _fieldIds[field] = id = _fieldIds.Count + 1;
            }
            return id;
        }

        /// <summary>The [Predicate] methods of the program.</summary>
        internal readonly List<IMethodSymbol> Predicates;

        /// <summary>The [ContractsFor] stubs: contracts for members without sources, and [Model] functions.</summary>
        internal readonly ContractStubs Stubs;

        /// <summary>
        /// The [Model] functions the program may use: ghost fields of external objects (empty unless the sources
        /// mention a type some stub specifies, or a model function, so nothing changes for programs that do not).
        /// </summary>
        internal readonly IReadOnlyList<IMethodSymbol> Models;

        /// <summary>The program's sources: the project's own and its referenced projects'.</summary>
        internal IReadOnlyList<SyntaxTree> UserTrees { get; }

        /// <summary>The referenced projects' sources: their code is called by its contracts, not verified.</summary>
        private readonly HashSet<SyntaxTree> _referencedTrees;

        /// <summary>Is the code of this source verified (the project's own), or only called (a referenced project's)?</summary>
        internal bool Verifies(SyntaxTree tree) => !_referencedTrees.Contains(tree);

        /// <summary>Are some of the program's methods there only for their callers (--only, a referenced project's)?</summary>
        internal bool Partial => Options.Only.Count > 0 || _referencedTrees.Count > 0;

        private Engine(Compilation compilation, VerifierOptions options, IEnumerable<SyntaxTree> userTrees, IEnumerable<SyntaxTree> referencedTrees)
        {
            _referencedTrees = new HashSet<SyntaxTree>(referencedTrees);
            UserTrees = userTrees.Concat(_referencedTrees).ToList();
            _compilation = compilation;
            Stubs = ContractStubs.For(compilation);
            // (and the list interfaces, which read a List's models: StaticChecks.Interfaces)
            var names = new HashSet<string>(Stubs.Models.Select(m => m.Name)
                .Concat(Stubs.Models.Select(m => m.Parameters[0].Type.Name))
                .Concat(new[] { "IReadOnlyList", "IList", "IReadOnlyCollection", "ICollection" }));
            // (nor where a library's own contracts are referenced: the program may use its objects and name no type of its)
            Models = compilation.SourceModule.ReferencedAssemblySymbols.Any(a => SpecSymbols.HasAttribute(a, "SpecAssemblyAttribute")) || UserTrees.Any(t => t.GetRoot().DescendantNodes().OfType<SimpleNameSyntax>().Any(n => names.Contains(n.Identifier.Text)))
                ? Stubs.Models : new List<IMethodSymbol>();
            Data = new DataTypes(compilation, UserTrees);
            Fields = new FieldEffects(this);
            Enumerated = new EnumeratedCollections(this);
            Statics = new StaticInitialization(this);
            Locks = new LockGuards(compilation, UserTrees);
            UsesDynamicFrames = UserTrees.Any(t => t.GetRoot().DescendantNodes().OfType<IdentifierNameSyntax>()
                .Any(n => n.Identifier.Text == "Modifies" || n.Identifier.Text == "Reads" || n.Identifier.Text == "Fresh" || n.Identifier.Text == "ObjSet"))
                || Models.Count > 0; // (stubs frame model state with Spec.Modifies)
            SourceTypes = UserTrees.SelectMany(t => t.GetRoot().DescendantNodes().OfType<BaseTypeDeclarationSyntax>()
                .Select(d => compilation.ModelOf(t).GetDeclaredSymbol(d)).OfType<INamedTypeSymbol>()).Distinct<INamedTypeSymbol>(SymbolEqualityComparer.Default).ToList();
            Levels = new LockLevels(compilation, Locks, SourceTypes);
            Atomics = new Atomics(SourceTypes);
            Ef = EfModel.For(compilation, UserTrees, SourceTypes, !options.EfStaticModel,
                options.NativeLibraries.Concat(options.ProjectReferences.SelectMany(p => p.NativeLibraries)).ToList());
            MetadataEntities.Current = Ef == null ? null : MetadataEntities.For(compilation, Ef.Entities.Select(e => e.Type));
            Predicates = SourceTypes.SelectMany(t => t.GetMembers().OfType<IMethodSymbol>()).Where(SpecSymbols.IsPredicate).ToList();
            // (a predicate needs the permission state even with no [Owned] class: over arrays alone, say)
            UsesOwnership = SourceTypes.Any(SpecSymbols.IsOwned) || Predicates.Count > 0;
            UsesMemory = userTrees.Any(t => t.GetRoot().DescendantNodes().OfType<IdentifierNameSyntax>()
                .Any(n => n.Identifier.Text == "PointsTo" || n.Identifier.Text == "ArrayView" || n.Identifier.Text == "ArrayHole" || n.Identifier.Text == "Mem"));
            UsesPermissions = userTrees.Any(t => t.GetRoot().DescendantNodes().OfType<IdentifierNameSyntax>().Any(n => n.Identifier.Text == "Acc" || n.Identifier.Text == "AccRead"));

            Options = options;
            // (Z3, which Boogie runs: there, or this says it isn't)
            Z3.Find(options.Z3Path);
        }

        public void Dispose() { }

        private readonly Dictionary<IMethodSymbol, bool> _writesHeap = new Dictionary<IMethodSymbol, bool>(SymbolEqualityComparer.Default);

        /// <summary>
        /// Inferred frame condition: may a call change array contents? True when the body (transitively) writes an
        /// element or passes one by ref; for code without source, when it takes an array or span.
        /// </summary>
        internal bool MayWriteHeap(IMethodSymbol m) => Reaches(m, _writesHeap, WritesArrays);

        /// <summary>
        /// Does a call of the method come to code that does something: what it calls, directly or through others, is looked
        /// at once each, so that methods that call each other are answered alike, whichever is asked first.
        /// </summary>
        private bool Reaches(IMethodSymbol m, Dictionary<IMethodSymbol, bool> known, Func<IMethodSymbol, Action<IMethodSymbol>, bool> does)
        {
            IMethodSymbol Key(IMethodSymbol x)
            {
                var key = (x.ReducedFrom ?? x).OriginalDefinition;
                // a library method as called: what a generic one may do depends on its type arguments
                return key.DeclaringSyntaxReferences.Length == 0 ? x.ReducedFrom ?? x : key;
            }
            var from = Key(m);
            if (known.TryGetValue(from, out var answer))
            {
                return answer;
            }
            var seen = new HashSet<IMethodSymbol>(SymbolEqualityComparer.Default) { from };
            var work = new Stack<IMethodSymbol>(seen);
            while (work.Count > 0)
            {
                var next = work.Pop();
                if (known.TryGetValue(next, out var before) ? before : does(next, callee =>
                    {
                        if (!SpecSymbols.IsSpecClass(callee.ContainingType) && seen.Add(Key(callee)))
                        {
                            work.Push(Key(callee));
                        }
                    }))
                {
                    known[next] = true;
                    return known[from] = true;
                }
            }
            foreach (var x in seen)
            {
                known[x] = false;
            }
            return false;
        }

        /// <summary>May the method itself write an array's element (one it didn't make), and what does it call?</summary>
        private bool WritesArrays(IMethodSymbol key, Action<IMethodSymbol> calls)
        {
            var c = ContractOf(key.OriginalDefinition);
            if (c.IsPure || c.IsLemma || Boogie.Lowering.IsValueOrDefault(key))
            {
                return false;
            }
            // Mem and Ptr change only Mem's memory, whose cells change by their own rule (StaticChecks.KeepHeldMemory)
            if (SpecSymbols.IsCsVerifyType(key.ContainingType, "Mem") || SpecSymbols.IsCsVerifyType(key.ContainingType, "Ptr`1"))
            {
                return false;
            }
            // (a member whose library says what it writes; and what the program's own code does where the library runs it)
            if (c.Header != null && !IsOverridable(key))
            {
                return c.Header.WritesArrays || Fields.RunsUserCode(key);
            }
            // (a stub whose frame names an array it isn't handed, @this.Buffer(): that one too)
            if (c.IsStub && c.Modifies != null && c.Modifies.DescendantsAndSelf().Any(o => StaticChecks.IsWritableSequence(o.Type)))
            {
                return true;
            }
            // (a type's initialization: an array it makes for its own static field, no caller has yet)
            if (key.MethodKind == MethodKind.StaticConstructor)
            {
                return StaticInitialization.CodeOf(key.ContainingType).SelectMany(x => x.DescendantNodesAndSelf()).Any(n =>
                    n is ElementAccessExpressionSyntax or ElementBindingExpressionSyntax && Writes.At((ExpressionSyntax)n, ModelOf(n.SyntaxTree)) &&
                    !(n is ElementAccessExpressionSyntax { Expression: var array } && MadeAtStart(array, key.ContainingType)) ||
                    n is ForEachStatementSyntax { Type: RefTypeSyntax { ReadOnlyKeyword.RawKind: 0 } }) || Run();
            }
            bool overridable = IsOverridable(key), source = key.ContainingType?.DeclaringSyntaxReferences.Length > 0;
            // which override runs is not known: any of them may write arrays (a stubbed library member's own
            // overrides in the library are trusted to keep its contract; the sources' are looked at)
            if (overridable && !c.IsStub)
            {
                return true;
            }
            if (overridable)
            {
                foreach (var o in Fields.Overrides(key))
                {
                    calls(o);
                }
            }
            // (one of the program's nobody wrote a body for: an accessor, a constructor, which runs the initializers)
            else if (source && !c.HasSource && key.MethodKind != MethodKind.DelegateInvoke && !Boogie.Lowering.IsStaticInterfaceMember(key))
            {
                return Run();
            }
            // a library method: through arrays (or spans) it is handed, not strings, the array or span it is of (one that
            // gives nothing is called for what it does: Fill, Clear), or user code it runs (a delegate writing arrays it captured)
            if (!c.HasSource || c.IsStub)
            {
                return key.Parameters.Any(p => StaticChecks.IsWritableSequence(p.Type)) || Fields.RunsUserCode(key) || Boogie.Lowering.IsStaticInterfaceMember(key) ||
                       !key.IsStatic && key.ReturnsVoid && key.MethodKind == MethodKind.Ordinary && StaticChecks.IsWritableSequence(key.ContainingType);
            }
            foreach (var n in c.Declaration.DescendantNodes())
            {
                switch (n)
                {
                    // (an element, or a member of the struct in it; a reference to it counts where it is taken: a write
                    // through it needs no element access, and a method can return it)
                    case ElementAccessExpressionSyntax cell when Writes.At(cell, c.Model) && !IsOwnNewArray(cell.Expression, c):
                    case ElementBindingExpressionSyntax bound when Writes.At(bound, c.Model):
                    // (each element of a span by reference)
                    case ForEachStatementSyntax { Type: RefTypeSyntax { ReadOnlyKeyword.RawKind: 0 } }:
                        return true;
                    // (a lambda's calls too, wherever it is run)
                    case InvocationExpressionSyntax inv when c.Model.GetSymbolInfo(inv).Symbol is IMethodSymbol callee:
                        calls(callee);
                        break;
                }
            }
            return Run();

            // what it calls, written as a call or not; unknown code may write anything
            bool Run()
            {
                var (callees, unknown) = Fields.CallsOf(key);
                foreach (var callee in callees.Concat(Fields.StartsOf(key).Where(Statics.ReachesOthers)))
                {
                    calls(callee);
                }
                return unknown;
            }
        }

        /// <summary>A type's own static readonly field, given only new arrays by the type's initialization.</summary>
        private bool MadeAtStart(ExpressionSyntax array, INamedTypeSymbol type)
        {
            if (ModelOf(array.SyntaxTree).GetSymbolInfo(array).Symbol is not IFieldSymbol { IsStatic: true, IsReadOnly: true, Type: IArrayTypeSymbol } field ||
                !SymbolEqualityComparer.Default.Equals(field.ContainingType, type))
            {
                return false;
            }
            static bool New(ExpressionSyntax e) => e is ArrayCreationExpressionSyntax or ImplicitArrayCreationExpressionSyntax or InitializerExpressionSyntax or CollectionExpressionSyntax;
            return StaticInitialization.CodeOf(type).OfType<ConstructorDeclarationSyntax>().SelectMany(c => c.DescendantNodes().OfType<IdentifierNameSyntax>())
                       .Where(n => n.Identifier.Text == field.Name && Writes.At(n, ModelOf(n.SyntaxTree)) && SymbolEqualityComparer.Default.Equals(ModelOf(n.SyntaxTree).GetSymbolInfo(n).Symbol, field))
                       .All(n => n.Parent is AssignmentExpressionSyntax set && set.Left == n && New(set.Right)) &&
                   FieldEffects.Initializers(type, ofStatic: true).Where(x => SymbolEqualityComparer.Default.Equals(x.member, field)).All(x => New(x.init.Value));
        }

        /// <summary>
        /// A local that only ever holds an array this method allocated: a write through it changes nothing that existed
        /// when the method was called. All it is assigned is a new array or another such local (or a choice of them). Passed
        /// by ref, it might hold any array. Captured by a lambda or a local function, a write might run after the method
        /// returns, when the caller already has the array and believes what it knew of it.
        /// </summary>
        private static bool IsOwnNewArray(ExpressionSyntax array, Contract c)
        {
            while (array is ParenthesizedExpressionSyntax p)
            {
                array = p.Expression;
            }
            return array is IdentifierNameSyntax id && c.Model.GetSymbolInfo(id).Symbol is ILocalSymbol local &&
                   HoldsOnlyNewArrays(local, c, new HashSet<ILocalSymbol>(SymbolEqualityComparer.Default));
        }

        /// <summary>(visiting: locals assigned from each other hold only new arrays if nothing else gets in)</summary>
        private static bool HoldsOnlyNewArrays(ILocalSymbol local, Contract c, HashSet<ILocalSymbol> visiting)
        {
            if (!visiting.Add(local))
            {
                return true;
            }
            if (local.IsRef || local.Type.TypeKind != TypeKind.Array ||
                !(local.DeclaringSyntaxReferences.FirstOrDefault()?.GetSyntax() is VariableDeclaratorSyntax declarator) ||
                // (captured from around a local function: the method around it has it, and this looks only inside)
                !c.Declaration.Contains(declarator))
            {
                return false;
            }
            if (declarator.Initializer != null && !Allowed(declarator.Initializer.Value, c, visiting))
            {
                return false;
            }
            foreach (var n in c.Declaration.DescendantNodes())
            {
                switch (n)
                {
                    case AssignmentExpressionSyntax a when IsLocal(a.Left, c, local):
                        if (!Allowed(a.Right, c, visiting))
                        {
                            return false;
                        }
                        break;
                    // (assigned in a tuple or by a foreach, or by reference: from something this doesn't follow)
                    case IdentifierNameSyntax id when IsLocal(id, c, local) && Writes.At(id, c.Model) && !(id.Parent is AssignmentExpressionSyntax whole && whole.Left == id): return false;
                    // (a specification's lambda never runs)
                    case AnonymousFunctionExpressionSyntax f when SpecSymbols.EnclosingSpecCall(f, c.Model) == null && f.DescendantNodes().OfType<IdentifierNameSyntax>().Any(e => IsLocal(e, c, local)): return false;
                    case LocalFunctionStatementSyntax f when f.DescendantNodes().OfType<IdentifierNameSyntax>().Any(e => IsLocal(e, c, local)): return false;
                }
            }
            return true;
        }

        private static bool Allowed(ExpressionSyntax e, Contract c, HashSet<ILocalSymbol> visiting)
        {
            switch (e)
            {
                case ArrayCreationExpressionSyntax _:
                case ImplicitArrayCreationExpressionSyntax _:
                    return true;
                case ParenthesizedExpressionSyntax p: return Allowed(p.Expression, c, visiting);
                case ConditionalExpressionSyntax q: return Allowed(q.WhenTrue, c, visiting) && Allowed(q.WhenFalse, c, visiting);
                case IdentifierNameSyntax n: return c.Model.GetSymbolInfo(n).Symbol is ILocalSymbol other && HoldsOnlyNewArrays(other, c, visiting);
                default: return false;
            }
        }

        private static bool IsLocal(ExpressionSyntax e, Contract c, ILocalSymbol local) => e is IdentifierNameSyntax n && SymbolEqualityComparer.Default.Equals(c.Model.GetSymbolInfo(n).Symbol, local);

        private readonly Dictionary<IMethodSymbol, bool> _touchesArrays = new Dictionary<IMethodSymbol, bool>(SymbolEqualityComparer.Default);

        /// <summary>
        /// May a call read or write array (or span) contents, in code, directly or through anything it calls? A
        /// method that does not can be handed an array element by ref: copying the cell in and out is then what
        /// happens, since nothing else looks at the cell while the callee has it. Specifications and lemmas are
        /// ghost and do not count. A library method may when it is handed anything but values and strings.
        /// </summary>
        internal bool MayTouchArrays(IMethodSymbol m) => Reaches(m, _touchesArrays, TouchesArrays);

        /// <summary>May the method itself read or write an array's (or a span's) contents, and what does it call?</summary>
        private bool TouchesArrays(IMethodSymbol key, Action<IMethodSymbol> calls)
        {
            var c = ContractOf(key.OriginalDefinition);
            if (c.IsLemma)
            {
                return false;
            }
            if (IsOverridable(key))
            {
                return true;
            }
            if (!c.HasSource)
            {
                return Fields.RunsUserCode(key) || key.Parameters.Any(p => ReachesObjects(p.Type)) ||
                                             !key.IsStatic && ReachesObjects(key.ContainingType) || key.IsGenericMethod;
            }
            var body = c.Model.GetOperation(c.Declaration);
            // (no operation tree: an auto-property's accessor touches nothing, anything else cannot be told)
            bool touches = body == null && !(c.Declaration is AccessorDeclarationSyntax ad && ad.Body == null && ad.ExpressionBody == null);
            foreach (var op in body?.DescendantsAndSelf() ?? Enumerable.Empty<IOperation>())
            {
                if (SpecSymbols.EnclosingSpecCall(op.Syntax, c.Model) != null)
                {
                    continue;
                }
                IMethodSymbol callee = null;
                switch (op)
                {
                    case IArrayElementReferenceOperation _:
                        touches = true;
                        break;
                    // a sequence's indexer reads its contents, its Length does not
                    case IPropertyReferenceOperation pr when pr.Instance != null && StaticChecks.IsSequence(pr.Instance.Type):
                        touches = pr.Property.IsIndexer;
                        break;
                    case IPropertyReferenceOperation pr:
                        foreach (var accessor in new[] { pr.Property.GetMethod, pr.Property.SetMethod }.Where(x => x != null))
                        {
                            calls(accessor);
                        }
                        break;
                    case IInvocationOperation inv:
                        callee = inv.TargetMethod;
                        break;
                    case IObjectCreationOperation oc:
                        callee = oc.Constructor;
                        break;
                    case IBinaryOperation b:
                        callee = b.OperatorMethod;
                        break;
                    case IUnaryOperation u:
                        callee = u.OperatorMethod;
                        break;
                    case IConversionOperation cv:
                        callee = cv.OperatorMethod;
                        break;
                    case IIncrementOrDecrementOperation id:
                        callee = id.OperatorMethod;
                        break;
                    case ICompoundAssignmentOperation ca:
                        callee = ca.OperatorMethod;
                        break;
                    case IForEachLoopOperation fe when fe.Syntax is CommonForEachStatementSyntax fs:
                        var info = c.Model.GetForEachStatementInfo(fs);
                        foreach (var run in new[] { info.GetEnumeratorMethod, info.MoveNextMethod, info.CurrentProperty?.GetMethod, info.DisposeMethod }.Where(x => x != null))
                        {
                            calls(run);
                        }
                        touches = Unwrap(fe.Collection).Type is IArrayTypeSymbol;
                        break;
                }
                if (callee != null)
                {
                    calls(callee);
                }
                if (touches)
                {
                    return true;
                }
            }
            if (c.Declaration != null)
            {
                foreach (var callee in Fields.CallsOf(key).callees.Concat(Fields.StartsOf(key).Where(Statics.ReachesOthers)))
                {
                    calls(callee);
                }
            }
            return touches;
        }

        private bool ReachesObjects(ITypeSymbol t) => t != null && !t.IsValueType && t.SpecialType != SpecialType.System_String;

        private static IOperation Unwrap(IOperation op)
        {
            while (op is IConversionOperation c && c.IsImplicit)
            {
                op = c.Operand;
            }
            return op;
        }

        private readonly Dictionary<IMethodSymbol, HashSet<IMethodSymbol>> _callees = new Dictionary<IMethodSymbol, HashSet<IMethodSymbol>>(SymbolEqualityComparer.Default);

        /// <summary>
        /// Is a call from <paramref name="caller"/> to <paramref name="callee"/> recursive: does the callee (directly or
        /// through other methods) call the caller back? Calls inside specifications are ghost and do not count.
        /// </summary>
        internal bool IsRecursiveCall(IMethodSymbol caller, IMethodSymbol callee)
        {
            caller = (caller.ReducedFrom ?? caller).OriginalDefinition;
            callee = (callee.ReducedFrom ?? callee).OriginalDefinition;
            var seen = new HashSet<IMethodSymbol>(SymbolEqualityComparer.Default);
            var work = new Stack<IMethodSymbol>();
            work.Push(callee);
            while (work.Count > 0)
            {
                var m = work.Pop();
                if (SymbolEqualityComparer.Default.Equals(m, caller))
                {
                    return true;
                }
                if (!seen.Add(m))
                {
                    continue;
                }
                foreach (var next in CalleesOf(m))
                {
                    work.Push(next);
                }
            }
            return false;
        }

        private HashSet<IMethodSymbol> CalleesOf(IMethodSymbol m)
        {
            if (_callees.TryGetValue(m, out var known))
            {
                return known;
            }
            var result = new HashSet<IMethodSymbol>(SymbolEqualityComparer.Default);
            _callees[m] = result;
            var c = ContractOf(m);
            if (!c.HasSource)
            {
                return result;
            }
            foreach (var inv in c.Declaration.DescendantNodes().OfType<InvocationExpressionSyntax>())
            {
                if (c.Model.GetSymbolInfo(inv).Symbol is IMethodSymbol callee && SpecSymbols.EnclosingSpecCall(inv, c.Model) == null)
                {
                    result.Add((callee.ReducedFrom ?? callee).OriginalDefinition);
                }
            }
            return result;
        }

        internal SemanticModel ModelOf(SyntaxTree tree) => _models.GetOrAdd(tree, t => _compilation.ModelOf(t));

        private readonly System.Collections.Concurrent.ConcurrentDictionary<SyntaxTree, SemanticModel> _models = new System.Collections.Concurrent.ConcurrentDictionary<SyntaxTree, SemanticModel>();

        private HashSet<IMethodSymbol> _underInvariants;

        /// <summary>
        /// Does an [Invariant] method depend on this one (runs it, in any way code or a specification can, or an override of
        /// what it runs, directly or not)? Then verifying it, and any lambda of it, may not assume invariants: the invariant
        /// would be proved at construction with facts that were themselves derived from it.
        /// </summary>
        internal bool IsUnderInvariant(IMethodSymbol m)
        {
            if (_underInvariants == null)
            {
                _underInvariants = new HashSet<IMethodSymbol>(SymbolEqualityComparer.Default);
                var work = new Stack<IMethodSymbol>();
                foreach (var tree in _compilation.ProgramTrees())
                {
                    var model = _compilation.ModelOf(tree);
                    foreach (var decl in tree.GetRoot().DescendantNodes().OfType<MethodDeclarationSyntax>())
                    {
                        if (model.GetDeclaredSymbol(decl) is IMethodSymbol im && SpecSymbols.IsInvariant(im))
                        {
                            work.Push(im);
                        }
                    }
                }
                while (work.Count > 0)
                {
                    var next = work.Pop();
                    if (!_underInvariants.Add(next))
                    {
                        continue;
                    }
                    foreach (var overriding in IsOverridable(next) ? Fields.Overrides(next) : Enumerable.Empty<IMethodSymbol>())
                    {
                        work.Push(overriding);
                    }
                    var c = ContractOf(next);
                    if (!c.HasSource)
                    {
                        continue;
                    }
                    // (what its body runs, as the effects analysis has it, and what its text names, its clauses' too)
                    var clauses = c.Requires.Concat(c.Ensures.Select(e => e.Expr)).Where(x => x != null).SelectMany(x => x.DescendantsAndSelf())
                        .Select(x => x is IInvocationOperation call ? call.TargetMethod : (x as IPropertyReferenceOperation)?.Property.GetMethod);
                    var named = c.Declaration.DescendantNodes().OfType<ExpressionSyntax>().Select(x => c.Model.GetSymbolInfo(x).Symbol)
                        .Select(x => x as IMethodSymbol ?? (x as IPropertySymbol)?.GetMethod);
                    foreach (var callee in clauses.Concat(named).Concat(Fields.Calls(next)))
                    {
                        if (callee != null)
                        {
                            work.Push((callee.ReducedFrom ?? callee).OriginalDefinition);
                        }
                    }
                }
            }
            return Boogie.KernelTypes.Enclosing(m) is IMethodSymbol around && _underInvariants.Contains((around.ReducedFrom ?? around).OriginalDefinition);
        }

        private readonly Dictionary<IMethodSymbol, Contract> _libraryContracts = new Dictionary<IMethodSymbol, Contract>(SymbolEqualityComparer.Default);

        /// <summary>A library member's contract as if it had no stub: what an async stub's member gives when not awaited.</summary>
        internal Contract LibraryContractOf(IMethodSymbol m)
        {
            var key = (m.ReducedFrom ?? m).OriginalDefinition;
            return _libraryContracts.TryGetValue(key, out var c) ? c : _libraryContracts[key] = Contract.Read(key, _compilation);
        }

        private StartedDelegates _startedDelegates;
        internal StartedDelegates StartedDelegates => _startedDelegates ??= new StartedDelegates(this, _compilation);

        private Guards _guards;

        /// <summary>A member's contract: what is written, what it inherits, and what its guards check (Guards).</summary>
        internal Contract ContractOf(IMethodSymbol m)
        {
            var c = WrittenContractOf(m);
            if (!c.WithGuards)
            {
                c.WithGuards = true;
                _guards ??= new Guards(_compilation, WrittenContractOf, x => BaseMembers(x).Any());
                c.Requires.AddRange(_guards.Of(c).Select(g => g.At));
            }
            return c;
        }

        private Contract WrittenContractOf(IMethodSymbol m)
        {
            var key = (m.ReducedFrom ?? m).OriginalDefinition;
            if (_contracts.TryGetValue(key, out var c))
            {
                return c;
            }
            // a member without sources, specified by a stub
            if (key.DeclaringSyntaxReferences.Length == 0 && StubOrInherited(key) is IMethodSymbol stub)
            {
                return _contracts[key] = WithHeader(Contract.ReadStub(key, stub, _compilation));
            }
            // a contract class's member, named in its own specifications, stands for the member it specifies
            if (SpecSymbols.ContractClassTarget(key.ContainingType) != null && SpecifiedMember(key) is IMethodSymbol target)
            {
                return _contracts[key] = ContractOf(target);
            }
            _contracts[key] = c = Contract.Read(key, _compilation);
            // behavioural subtyping: an abstract or interface member's contract comes from its contract class, and
            // an override or implementation inherits the contracts of what it overrides or implements
            var spec = ContractClassMethod(key);
            var bases = BaseMembers(key).Select(ContractOf);
            // a delegate type's contract is its contract class's Invoke; a lambda made one inherits it, as an override does
            if (key.MethodKind == MethodKind.DelegateInvoke && DelegateContractMethod(key) is IMethodSymbol invoke)
            {
                spec = invoke;
                c.OfDelegate = true;
            }
            if (key.MethodKind == MethodKind.AnonymousFunction && DelegateTypeOf(key)?.DelegateInvokeMethod is IMethodSymbol made && ContractOf(made).OfDelegate)
            {
                bases = bases.Append(ContractOf(made));
            }
            c.Inherit(spec != null ? Contract.Read(spec, _compilation) : null, bases.ToList());
            // (Dafny's default: a member of the program's whose body a call doesn't choose, with no Spec.Modifies,
            // changes nothing; each body that may answer the call inherits that, and is held to it)
            if (c.Modifies == null && c.Default == FrameDefault.Inferred && key.DeclaringSyntaxReferences.Length > 0 && IsOverridable(key) &&
                !c.IsPure && !c.IsTrusted && !c.IsStub && !SpecSymbols.IsOwned(key.ContainingType) && c.Bases.All(SeenWhole))
            {
                c.Default = key.MethodKind is MethodKind.PropertySet or MethodKind.EventAdd or MethodKind.EventRemove ? FrameDefault.Self : FrameDefault.Nothing;
            }
            return WithHeader(c);
        }

        /// <summary>A library's member's contract, with the header its library's spec assembly gives it: its default frame is the one the library was verified with.</summary>
        private Contract WithHeader(Contract c)
        {
            c.Header = Stubs.HeaderOf(c.Method);
            if (c.Header != null && c.Modifies == null)
            {
                c.Default = c.Header.Frame switch
                {
                    "Nothing" => FrameDefault.Nothing,
                    "Self" => FrameDefault.Self,
                    _ => FrameDefault.Inferred,
                };
            }
            return c;
        }

        /// <summary>
        /// The program's classes of which a contract that callers rely on isn't proved: one that implements a library's
        /// member, or overrides it, where the library's spec assembly can't say all that the library assumes of one; and
        /// one that has another assembly's class (a library's, another project's) implement an interface it doesn't know,
        /// whose code nobody holds to it. (A referenced project's class with code of its own is held to it in that project's run.)
        /// </summary>
        internal IEnumerable<(INamedTypeSymbol type, IMethodSymbol member, string why)> UnkeptContracts() =>
            (from x in Implemented().Select(x => (x.type, x.member))
                 .Concat(SourceTypes.SelectMany(t => t.GetMembers().OfType<IMethodSymbol>().Where(m => m.OverriddenMethod != null).Select(m => (type: t, member: m.OverriddenMethod))))
             let why = Stubs.HeaderOf(x.member)?.UnsaidToImplementers
             where why != null
             select (x.type, x.member, why))
            // (a value the library takes to be of the program's objects alone, kept by whatever changes none of them)
            .Concat(from x in Implemented().Concat(SourceTypes.SelectMany(t => t.GetMembers().OfType<IMethodSymbol>().Where(m => m.OverriddenMethod != null).Select(m => (type: t, member: m.OverriddenMethod, code: m))))
                    where Stubs.HeaderOf(x.member) is { ReadsOnlyOwnState: true } && Fields.ReadsOutsideObjects(x.code)
                    select (x.type, x.member, "its value may depend on a static field or on the state of a library's object (a stream's, a collection's without a model), which any call may change"))
            .Concat(from x in Implemented()
                    where !SymbolEqualityComparer.Default.Equals(x.code.ContainingAssembly, x.type.ContainingAssembly) && !x.code.IsImplicitlyDeclared &&
                          x.type.BaseType?.AllInterfaces.Contains(x.member.ContainingType, SymbolEqualityComparer.Default) != true && Promises(x.member, x.code)
                    select (x.type, x.member, $"{x.code.ContainingType.Name}.{x.code.AssociatedSymbol?.Name ?? x.code.Name}, which implements it, is verified without it, in another assembly (write the member in {x.type.Name}, and call it there)"));

        /// <summary>Does an interface's member promise more of what implements it than is known of another assembly's?</summary>
        private bool Promises(IMethodSymbol member, IMethodSymbol code)
        {
            var c = ContractOf(member.OriginalDefinition);
            // (an auto-property's accessor reads or writes its own field, and no more)
            if (code.AssociatedSymbol is IPropertySymbol property && MetadataEntities.Current?.Fields.Contains(property.OriginalDefinition) == true && c.Ensures.Count == 0 && c.ThrowEnsures.Count == 0)
            {
                return false;
            }
            return (c.HasSource || c.Header != null || member.OriginalDefinition.DeclaringSyntaxReferences.Length > 0) &&
                (c.Ensures.Count > 0 || c.ThrowEnsures.Count > 0 || c.IsPure && !ContractOf(code.OriginalDefinition).IsPure || ContractOf(code.OriginalDefinition).Requires.Count > 0 ||
                 MayWriteHeap(code.OriginalDefinition) || Fields.WritesOf(code.OriginalDefinition) is not ({ Count: 0 }, false));
        }

        /// <summary>
        /// May code that isn't seen call a method of the program's: a lambda; a method made a delegate somewhere; an
        /// override of a library's member, or an implementation of its interface's?
        /// </summary>
        internal bool CalledUnseen(IMethodSymbol m)
        {
            m = m.OriginalDefinition;
            bool OfLibrary(IMethodSymbol of) => of.DeclaringSyntaxReferences.Length == 0;
            for (var b = m.OverriddenMethod; b != null; b = b.OverriddenMethod)
            {
                if (OfLibrary(b.OriginalDefinition))
                {
                    return true;
                }
            }
            return m.MethodKind == MethodKind.AnonymousFunction || Implementations.MembersOf(m, Compilation).Any(i => OfLibrary(i.OriginalDefinition)) || MadeDelegate(m);
        }

        private Dictionary<string, List<SimpleNameSyntax>> _namedAlone;

        /// <summary>Is a method made a delegate by its name (rows.ForEach(Close)) in the program?</summary>
        private bool MadeDelegate(IMethodSymbol m)
        {
            // (each name that isn't what a call names)
            _namedAlone ??= UserTrees.SelectMany(t => t.GetRoot().DescendantNodes().OfType<SimpleNameSyntax>())
                .Where(n => (n.Parent is MemberAccessExpressionSyntax a && a.Name == n ? a : (SyntaxNode)n).Parent is not (InvocationExpressionSyntax or NameSyntax or TypeSyntax))
                .GroupBy(n => n.Identifier.ValueText).ToDictionary(g => g.Key, g => g.ToList());
            return m.MethodKind is MethodKind.Ordinary or MethodKind.LocalFunction && _namedAlone.TryGetValue(m.Name, out var names) && names.Any(n =>
                _compilation.ModelOf(n.SyntaxTree).GetSymbolInfo(n) is var info && info.CandidateSymbols.Append(info.Symbol).OfType<IMethodSymbol>()
                    .Any(x => SymbolEqualityComparer.Default.Equals((x.ReducedFrom ?? x).OriginalDefinition, m)));
        }

        /// <summary>Does the spec assembly of its library give a member's header?</summary>
        internal bool HasHeader(IMethodSymbol m) => m != null && Stubs.HeaderOf(m) != null;

        /// <summary>Is the member, and each it overrides, the program's own? A library's member has the contract its stub gives it.</summary>
        private static bool SeenWhole(Contract c) => c.Method.DeclaringSyntaxReferences.Length > 0 && c.Bases.All(SeenWhole);

        /// <summary>The Invoke of a delegate type's [ContractClassFor] class.</summary>
        private IMethodSymbol DelegateContractMethod(IMethodSymbol invoke) =>
            ContractClassOf(invoke.ContainingType)?.GetMembers("Invoke").OfType<IMethodSymbol>().FirstOrDefault(o => o.Parameters.Length == invoke.Parameters.Length);

        /// <summary>The delegate type a lambda is made into, if it's made into one.</summary>
        internal INamedTypeSymbol DelegateTypeOf(IMethodSymbol lambda)
        {
            if (lambda.MethodKind != MethodKind.AnonymousFunction || !(lambda.DeclaringSyntaxReferences.FirstOrDefault()?.GetSyntax() is AnonymousFunctionExpressionSyntax syntax))
            {
                return null;
            }
            var op = _compilation.ModelOf(syntax.SyntaxTree).GetOperation(syntax);
            while (op?.Parent is IConversionOperation || op?.Parent is IParenthesizedOperation)
            {
                op = op.Parent;
            }
            return op?.Parent is IDelegateCreationOperation dc ? dc.Type as INamedTypeSymbol : (op?.Type as INamedTypeSymbol);
        }

        /// <summary>Does calling a delegate of this type prove and assume a contract?</summary>
        internal bool HasDelegateContract(ITypeSymbol type) =>
            type is INamedTypeSymbol { TypeKind: TypeKind.Delegate } d && d.DelegateInvokeMethod != null && ContractOf(d.DelegateInvokeMethod).OfDelegate;

        /// <summary>
        /// The stub of a library member, or else of the member it overrides (StreamWriter.Write(string) keeps
        /// TextWriter.Write(string)'s contract: behavioural subtyping, trusted for the library's own overrides).
        /// </summary>
        private IMethodSymbol StubOrInherited(IMethodSymbol m)
        {
            for (var cur = m; cur != null && cur.DeclaringSyntaxReferences.Length == 0; cur = cur.OverriddenMethod?.OriginalDefinition)
            {
                if (Stubs.StubOf(cur) is IMethodSymbol stub)
                {
                    return stub;
                }
            }
            return null;
        }

        /// <summary>Does this library member have a contract from a stub (its own, or the member's it overrides)?</summary>
        internal bool HasStub(IMethodSymbol m) =>
            m != null && (m.ReducedFrom ?? m).OriginalDefinition is IMethodSymbol key && key.DeclaringSyntaxReferences.Length == 0 && StubOrInherited(key) != null;

        private Dictionary<INamedTypeSymbol, INamedTypeSymbol> _contractClasses;

        /// <summary>The [ContractClassFor] class of an interface or abstract class, if any.</summary>
        internal INamedTypeSymbol ContractClassOf(INamedTypeSymbol type)
        {
            if (_contractClasses == null)
            {
                _contractClasses = new Dictionary<INamedTypeSymbol, INamedTypeSymbol>(SymbolEqualityComparer.Default);
                foreach (var t in SourceTypes)
                {
                    if (SpecSymbols.ContractClassTarget(t) is INamedTypeSymbol target)
                    {
                        _contractClasses[target.OriginalDefinition] = t;
                    }
                }
            }
            return type != null && _contractClasses.TryGetValue(type.OriginalDefinition, out var cc) ? cc : null;
        }

        /// <summary>The contract-class method that specifies an interface or abstract member.</summary>
        private IMethodSymbol ContractClassMethod(IMethodSymbol m)
        {
            if (!(m.IsAbstract || m.ContainingType?.TypeKind == TypeKind.Interface) || !(ContractClassOf(m.ContainingType) is INamedTypeSymbol cc))
            {
                return null;
            }
            if (m.ContainingType.TypeKind == TypeKind.Interface)
            {
                // (a generic interface's member, of the instantiation the contract class implements: IKey<T> of KeyContract<T>)
                var def = m.OriginalDefinition;
                var im = cc.AllInterfaces.Where(i => SymbolEqualityComparer.Default.Equals(i.OriginalDefinition, def.ContainingType))
                    .SelectMany(i => i.GetMembers(def.Name)).OfType<IMethodSymbol>().FirstOrDefault(x => SymbolEqualityComparer.Default.Equals(x.OriginalDefinition, def));
                return cc.FindImplementationForInterfaceMember(im ?? m) as IMethodSymbol;
            }
            return cc.GetMembers(m.Name).OfType<IMethodSymbol>().FirstOrDefault(o => SymbolEqualityComparer.Default.Equals(o.OverriddenMethod?.OriginalDefinition, m));
        }

        /// <summary>The interface or abstract member a contract class's method specifies.</summary>
        private static IMethodSymbol SpecifiedMember(IMethodSymbol m)
        {
            if (m.OverriddenMethod != null)
            {
                return m.OverriddenMethod.OriginalDefinition;
            }
            foreach (var iface in m.ContainingType.AllInterfaces)
            {
                foreach (var im in iface.GetMembers().OfType<IMethodSymbol>())
                {
                    if (SymbolEqualityComparer.Default.Equals(m.ContainingType.FindImplementationForInterfaceMember(im)?.OriginalDefinition, m))
                    {
                        return im.OriginalDefinition;
                    }
                }
            }
            return null;
        }

        /// <summary>The members a method overrides or implements (one level: their own contracts carry the rest).</summary>
        internal IEnumerable<IMethodSymbol> BaseMembers(IMethodSymbol m)
        {
            if (m.IsStatic || m.ContainingType == null || SpecSymbols.ContractClassTarget(m.ContainingType) != null)
            {
                yield break;
            }
            if (m.OverriddenMethod != null)
            {
                yield return m.OverriddenMethod.OriginalDefinition;
            }
            // (in a class that inherits it too: a call through the interface runs it there, so it keeps the interface's contract)
            foreach (var im in Implementations.MembersOf(m, Compilation).Select(x => x.OriginalDefinition).Distinct<IMethodSymbol>(SymbolEqualityComparer.Default))
            {
                yield return im;
            }
        }

        /// <summary>What answers each interface member in each of the program's types.</summary>
        private IEnumerable<(INamedTypeSymbol type, IMethodSymbol member, IMethodSymbol code)> Implemented() =>
            from type in SourceTypes
            where SpecSymbols.ContractClassTarget(type) == null
            from x in Implementations.Of(type)
            select (type, x.member, x.code);

        /// <summary>
        /// For the Boogie engine, which doesn't check races yet: the method doesn't run alongside other code, and reads
        /// no field a lock guards.
        /// </summary>
        private static bool Sequential(Engine engine, IMethodSymbol method, SyntaxNode decl, SemanticModel model) =>
            !decl.DescendantNodes().OfType<Microsoft.CodeAnalysis.CSharp.Syntax.SimpleNameSyntax>()
                .Any(n => model.GetSymbolInfo(n).Symbol is ISymbol s && (s is IFieldSymbol || s is IPropertySymbol) && engine.Locks.GuardOf(s) is ISymbol g &&
                          // (a lock statement's lock, an object: Boogie's; a semaphore or a flag: not yet)
                          !Boogie.KernelTypes.IsLockObject(g) && !engine.Locks.IsFlag(g) && !(g is IFieldSymbol gf && engine.Locks.IsMutexGate(gf)));

        /// <summary>
        /// Could an initializer throw, or need something proved? Not one that is only constants, new library objects of
        /// no arguments, arrays of such, lambdas (units of their own) and variables read.
        /// </summary>
        private static bool MayFail(IOperation op)
        {
            switch (op)
            {
                case null: case IAnonymousFunctionOperation: return false;
                case { ConstantValue.HasValue: true }: return false;
                // (text made of constants: no code of the program's runs)
                case IInterpolatedStringOperation text: return text.Parts.OfType<IInterpolationOperation>().Any(p => MayFail(p.Expression) || p.Expression.Type?.IsValueType != true);
                case IObjectCreationOperation oc when oc.Arguments.Length > 0 || oc.Constructor?.DeclaringSyntaxReferences.Length > 0 || oc.Type?.DeclaringSyntaxReferences.Length > 0: return true;
                case IConversionOperation { OperatorMethod: null } c: return !(c.IsImplicit || c.Operand.ConstantValue.HasValue || c.Operand is IDefaultValueOperation) || MayFail(c.Operand);
                case IFieldReferenceOperation { Field.IsStatic: true }:
                case IFieldInitializerOperation: case IPropertyInitializerOperation: case IObjectCreationOperation: case IArrayCreationOperation: case IArrayInitializerOperation:
                case IDelegateCreationOperation: case IDefaultValueOperation: case IParameterReferenceOperation: case IInstanceReferenceOperation: case ITypeOfOperation: case ITupleOperation:
                    return op.ChildOperations.Any(MayFail);
                default: return true;
            }
        }

        /// <summary>The methods a file declares with a declaration of their own, and the one its top-level statements are.</summary>
        private static IEnumerable<SyntaxNode> MethodsIn(SyntaxTree tree) =>
            tree.GetRoot().DescendantNodes().OfType<BaseMethodDeclarationSyntax>().Concat<SyntaxNode>(HasTopLevelCode(tree) ? new[] { tree.GetRoot() } : new SyntaxNode[0]);

        internal static bool HasTopLevelCode(SyntaxTree tree) => tree.GetRoot() is CompilationUnitSyntax unit && unit.Members.Any(m => m is GlobalStatementSyntax);

        /// <summary>What these files are compiled to: a program where one has top-level statements (a library has none, CS8805), else a library.</summary>
        internal static OutputKind OutputOf(IEnumerable<SyntaxTree> trees) => trees.Any(HasTopLevelCode) ? OutputKind.ConsoleApplication : OutputKind.DynamicallyLinkedLibrary;

        /// <summary>
        /// A member whose body is not known at the call: virtual, abstract, an interface member (not sealed); a static one
        /// only where it is an interface's, abstract or virtual, called through a type parameter.
        /// </summary>
        internal static bool IsOverridable(IMethodSymbol m) =>
            (m.IsVirtual || m.IsAbstract || m.IsOverride || m.ContainingType?.TypeKind == TypeKind.Interface) &&
            !m.IsSealed && m.ContainingType?.IsSealed != true && (!m.IsStatic || Boogie.Lowering.IsStaticInterfaceMember(m));

        public static VerificationResult VerifyFiles(IEnumerable<string> paths, VerifierOptions options) =>
            VerifySources(paths.Select(p => (p, File.ReadAllText(p))), options);

        /// <summary>
        /// Generated code, by the convention analyzers follow (Roslyn's GeneratedCodeUtilities): a file named *.g.cs,
        /// *.g.i.cs, *.generated.cs or *.designer.cs, or one whose leading comment says &lt;auto-generated&gt;.
        /// </summary>
        internal static bool IsGenerated(SyntaxTree tree)
        {
            var name = System.IO.Path.GetFileName(tree.FilePath ?? "").ToLowerInvariant();
            if (name.EndsWith(".g.cs") || name.EndsWith(".g.i.cs") || name.EndsWith(".generated.cs") || name.EndsWith(".designer.cs") ||
                name.StartsWith("temporarygeneratedfile_"))
            {
                return true;
            }
            return tree.GetRoot().GetLeadingTrivia().Any(t => (t.IsKind(SyntaxKind.SingleLineCommentTrivia) || t.IsKind(SyntaxKind.MultiLineCommentTrivia)) &&
                                                              (t.ToString().Contains("<auto-generated") || t.ToString().Contains("<autogenerated")));
        }

        /// <summary>The Entity Framework model the verifier reads of a program, compiled as VerifySources compiles it (for EfConformanceTests).</summary>
        internal static EfModel EfModelOf(IEnumerable<(string path, string text)> sources, VerifierOptions options)
        {
            var parse = PreprocessorSymbols.Parse(options.Defines);
            var trees = sources.Select(s => CSharpSyntaxTree.ParseText(s.text, parse, s.path)).ToList();
            var compilation = new ProgramCompilations(options, parse).Compile(options.AssemblyName, trees, parse, options.References, options.Nullable, options.Analyzers, options.AnalyzerConfigs, out _);
            var userTrees = trees.Where(t => !IsGenerated(t)).ToList();
            var types = userTrees.SelectMany(t => t.GetRoot().DescendantNodes().OfType<BaseTypeDeclarationSyntax>()
                .Select(d => compilation.ModelOf(t).GetDeclaredSymbol(d)).OfType<INamedTypeSymbol>()).ToList();
            return EfModel.For(compilation, userTrees, types);
        }

        /// <summary>What the kernel's rules about types ask of the program, for the run this thread is in.</summary>
        private void SetKernelTypes(CSharpCompilation compilation)
        {
            var engine = this;
            Boogie.KernelTypes.Data = engine.Data;
            Boogie.KernelTypes.Compilation = compilation;
            Boogie.KernelTypes.ForgetHeapMaps();
            Boogie.KernelTypes.RefArrays = Boogie.KernelTypes.NamesRefArrays(compilation);
            Boogie.KernelTypes.FloatArrays = Boogie.KernelTypes.NamesFloatArrays(compilation);
            Boogie.KernelTypes.ScalarArrays = Boogie.KernelTypes.NamesScalarArrays(compilation, engine.UserTrees);
            Boogie.KernelTypes.SharedKinds = Boogie.SharedItems.Kinds(compilation, engine.UserTrees);
            Boogie.KernelTypes.LinearArithmetic = !engine.Options.NonlinearArithmetic && Environment.GetEnvironmentVariable("CSVERIFY_NONLINEAR") != "1";
            if (Boogie.KernelTypes.SharedKinds.Count > 0)
            {
                Trace("collections kept as boxes, of the kinds generic types are given: " + string.Join(", ", Boogie.KernelTypes.SharedKinds.OrderBy(x => x, StringComparer.Ordinal)));
            }
            Boogie.KernelTypes.StaticReadonlyIds = new Dictionary<string, int>();
            Boogie.KernelTypes.StaticReadonlyNonNull = new HashSet<int>();
            Boogie.KernelTypes.StaticReadonlyTypes = new Dictionary<int, ITypeSymbol>();
            Boogie.KernelTypes.Locks = engine.Locks;
            Boogie.KernelTypes.SteppedBy = m => engine.Atomics.SteppedBy(m).Where(f => Atomics.StepOf(f) != null);
            Boogie.KernelTypes.UnderInvariant = engine.IsUnderInvariant;
            Boogie.KernelTypes.Started = engine.StartedDelegates;
            Boogie.KernelTypes.Levels = engine.Levels;
            Boogie.KernelTypes.MayWriteHeap = engine.MayWriteHeap;
            Boogie.KernelTypes.CallsOf = engine.Fields.Calls;
            Boogie.KernelTypes.ChangesNothing = engine.Fields.ChangesNothing;
            Boogie.KernelTypes.QueryOf = engine.Stubs.QueryOf;
            Boogie.KernelTypes.StubbedStruct = engine.Stubs.IsStubbedStruct;
            Boogie.KernelTypes.StubOf = engine.Stubs.StubOf;
            Boogie.KernelTypes.AsyncStub = m => m.DeclaringSyntaxReferences.Length == 0 && engine.ContractOf(m) is Contract sc && sc.IsStub && sc.Stub?.IsAsync == true;
            Boogie.KernelTypes.NestedGraphs = new Dictionary<IMethodSymbol, ControlFlowGraph>(SymbolEqualityComparer.Default);
            Boogie.KernelTypes.WritesFieldsAt = engine.Fields.WritesFieldsAt;
            Boogie.KernelTypes.CalledUnseen = engine.CalledUnseen;
            Boogie.KernelTypes.WritesAsEnumerated = (c, sequence) => StaticChecks.WritesAsEnumerated(engine, c, sequence);
            Boogie.KernelTypes.Enumerated = engine.Enumerated;
            Boogie.KernelTypes.RunsUserCode = engine.Fields.RunsUserCode;
            var equalsBelow = new Dictionary<ITypeSymbol, bool>(SymbolEqualityComparer.Default);
            Boogie.KernelTypes.EqualsBelow = t => equalsBelow.TryGetValue(t.OriginalDefinition, out var known) ? known
                : equalsBelow[t.OriginalDefinition] = engine.SourceTypes.Any(s => Boogie.KernelTypes.ComparesItself(s) &&
                    (t.SpecialType == SpecialType.System_Object || DataTypes.Derives(s, t.OriginalDefinition) ||
                     s.AllInterfaces.Any(i => SymbolEqualityComparer.Default.Equals(i.OriginalDefinition, t.OriginalDefinition))));
            Boogie.KernelTypes.OverridesOf = engine.Fields.Overrides;
            Boogie.KernelTypes.Ef = engine.Ef;
            Boogie.KernelTypes.FieldWrites = m => engine.Fields.WritesOf(m).fields;
            Boogie.KernelTypes.FieldReads = engine.Fields.ReadsOf;
            Boogie.KernelTypes.SelfWritesOf = engine.Fields.SelfWritesOf;
            Boogie.KernelTypes.TreeModel = engine.ModelOf;
            Boogie.KernelTypes.StringOfWrites = engine.Fields.StringOfWrites;
            Boogie.KernelTypes.HandsOver = engine.Fields.HandsOver;
            Boogie.KernelTypes.LibraryRuns = engine.Fields.LibraryObjectRuns;
            Boogie.KernelTypes.ReadsOutsideObjects = engine.Fields.ReadsOutsideObjects;
            Boogie.KernelTypes.ReadsStatics = engine.Fields.ReadsStatics;
            Boogie.KernelTypes.RunsOf = engine.Fields.Runs;
            Boogie.KernelTypes.FieldEffectsOf = m =>
            {
                var (f, all) = engine.Fields.WritesOf(m);
                return (f, all);
            };
            Boogie.KernelTypes.FieldEffectsBut = (m, modelled, through) =>
            {
                var (f, all) = engine.Fields.WritesOf(m, modelled, through);
                return (f, all);
            };
            Boogie.KernelTypes.MayTouchArrays = engine.MayTouchArrays;
            Boogie.KernelTypes.Statics = engine.Statics;
            Boogie.KernelTypes.Fields = engine.Fields;
            Boogie.KernelTypes.Trees = engine.UserTrees.Any(t => t.GetRoot().DescendantNodes().OfType<Microsoft.CodeAnalysis.CSharp.Syntax.FieldDeclarationSyntax>()
                .Any(f => f.AttributeLists.SelectMany(l => l.Attributes).Any(a => a.Name.ToString() is "Owns" or "OwnsAttribute")));
            Boogie.KernelTypes.FreshGuids = engine.UserTrees.Any(t => t.GetRoot().DescendantNodes().OfType<Microsoft.CodeAnalysis.CSharp.Syntax.IdentifierNameSyntax>()
                .Any(n => n.Identifier.ValueText == "NewGuid"));
        }

        /// <summary>
        /// Writes a library's spec assembly (<see cref="SpecAssembly"/>): the contracts of its public members, from its
        /// sources, as stubs over the assembly its build made (<paramref name="library"/>).
        /// </summary>
        /// <param name="csverify">The CsVerify assembly the library references, which the spec assembly references too.</param>
        public static SpecAssemblyResult WriteSpecAssembly(IEnumerable<(string path, string text)> sources, VerifierOptions options, string library, string csverify, string output)
        {
            var parse = PreprocessorSymbols.Parse(options.Defines);
            var trees = sources.Select(s => CSharpSyntaxTree.ParseText(s.text, parse, s.path)).ToList();
            var program = new ProgramCompilations(options, parse);
            var compilation = program.Compile(options.AssemblyName, trees, parse, options.References, options.Nullable, options.Analyzers, options.AnalyzerConfigs, out _);
            var failed = new SpecAssemblyResult();
            failed.Errors.AddRange(compilation.Referenced().SelectMany(c => c.GetDiagnostics()).Where(d => d.Severity == DiagnosticSeverity.Error)
                .Select(d => new VerificationDiagnostic(d.Id, true, d.GetMessage(), d.Location.GetLineSpan())));
            if (failed.Errors.Count > 0)
            {
                return failed;
            }
            using var engine = new Engine(compilation, options, trees.Where(t => !IsGenerated(t)), program.ProjectTrees.Where(t => !IsGenerated(t)));
            engine.SetKernelTypes(compilation);
            // (its users' view of it: assemblies, no sources)
            var references = FrameworkReferences().Concat(options.References.Where(r => !_frameworkFiles.Value.Contains(Path.GetFileName(r))).Concat(new[] { library, csverify })
                .Distinct(StringComparer.OrdinalIgnoreCase).Select(r => (MetadataReference)MetadataReference.CreateFromFile(r))).ToList();
            var result = new SpecWriter(engine, options.AssemblyName).Write(source => SpecAssembly.Compile(options.AssemblyName, source, references));
            SpecAssembly.Write(SpecAssembly.Compile(options.AssemblyName, result.Source, references), options.AssemblyName, result.Source, output);
            return result;
        }

        /// <summary>Is a unit one of this file's? (Classes nested in different ones may have one name.)</summary>
        private static bool In(MethodResult unit, SyntaxTree tree) => unit.Declared == null || unit.Declared.StartsWith(tree.GetRoot().GetLocation().GetLineSpan().Path + ":", StringComparison.Ordinal);

        private static string LineOf(SyntaxNode at) => at.GetLocation().GetLineSpan() is var span ? span.Path + ":" + (span.StartLinePosition.Line + 1) : null;

        public static VerificationResult VerifySources(IEnumerable<(string path, string text)> sources, VerifierOptions options)
        {
            var clock = System.Diagnostics.Stopwatch.StartNew();
            var result = new VerificationResult();
            var parse = PreprocessorSymbols.Parse(options.Defines);
            var trees = sources.Select(s => CSharpSyntaxTree.ParseText(s.text, parse, s.path)).ToList();
            // (generated code, a source generator's or the SDK's global usings: compiled with the program, not verified)
            var generatedTrees = trees.Where(IsGenerated).ToList();
            var userTrees = trees.Except(generatedTrees).ToList();
            var program = new ProgramCompilations(options, parse);
            var compilation = program.Compile(options.AssemblyName, trees, parse, options.References, options.Nullable, options.Analyzers, options.AnalyzerConfigs, out var added);
            generatedTrees.AddRange(added);
            foreach (var w in program.Warnings.Concat(program.Retargeted(compilation)))
            {
                result.Warnings.Add(w);
                Console.Error.WriteLine("csverify: warning: " + w);
            }
            // (the program's errors, and its referenced projects')
            foreach (var d in compilation.Referenced().SelectMany(c => c.GetDiagnostics()).Where(d => d.Severity == DiagnosticSeverity.Error))
            {
                result.AddCompilationError(new VerificationDiagnostic(d.Id, true, d.GetMessage(), d.Location.GetLineSpan()));
            }
            result.Lap("compile", clock);
            if (result.CompilationErrors.Count > 0)
            {
                return result;
            }

            var declarations = new List<(SyntaxNode decl, MethodResult result)>();
            using var engine = new Engine(compilation, options, userTrees, program.ProjectTrees.Where(t => !IsGenerated(t)));
            foreach (var (context, why) in engine.Ef?.RuntimeFailures ?? new List<(string, string)>())
            {
                var w = $"EF's model of '{context}' couldn't be built ({why}): its configuration is read from the source instead, which may miss what the source doesn't say plainly";
                result.Warnings.Add(w);
                Console.Error.WriteLine("csverify: warning: " + w);
            }
            foreach (var group in (engine.Ef?.RuntimeStoodIn ?? new List<(string context, string service)>()).GroupBy(x => x.context))
            {
                var w = $"EF's model of '{group.Key}' was built without its host: the context asks the host for {string.Join(", ", group.Select(x => "'" + x.service + "'"))}, " +
                        "which nothing among the program's references implements, and a stand-in answered (false, 0, null). " +
                        $"Where the model depends on the answers, give the service in an IDesignTimeDbContextFactory<{group.Key.Split('.').Last()}>";
                result.Warnings.Add(w);
                Console.Error.WriteLine("csverify: warning: " + w);
            }
            engine.SetKernelTypes(compilation);
            result.Lap("analyze", clock);
            var forBoogie = new List<(IMethodSymbol method, Contract contract, SyntaxNode decl, MethodResult result)>();
            var boogieAccessors = new HashSet<SyntaxNode>();
            // (the Spec library's trusted lemmas the program calls, Ieee's: procedures of their contracts, as a trusted method of its own is)
            var libraryLemmas = new HashSet<IMethodSymbol>(SymbolEqualityComparer.Default);
            foreach (var tree in engine.UserTrees)
            {
                var model = compilation.ModelOf(tree);
                foreach (var inv in tree.GetRoot().DescendantNodes().OfType<InvocationExpressionSyntax>())
                {
                    if (model.GetSymbolInfo(inv).Symbol is IMethodSymbol lm && lm.ContainingNamespace?.ToDisplayString() == SpecSymbols.Namespace && SpecSymbols.IsTrusted(lm) &&
                        !SpecSymbols.IsCsVerifyType(lm.ContainingType, "Sealed") &&
                        lm.DeclaringSyntaxReferences.Length == 1 && !engine.UserTrees.Contains(lm.DeclaringSyntaxReferences[0].SyntaxTree) && libraryLemmas.Add(lm.OriginalDefinition) &&
                        Boogie.BoogieTranslator.Candidate(lm.OriginalDefinition, engine.ContractOf(lm.OriginalDefinition), asContract: true))
                    {
                        forBoogie.Add((lm.OriginalDefinition, engine.ContractOf(lm.OriginalDefinition), lm.DeclaringSyntaxReferences[0].GetSyntax(), new MethodResult { Name = null }));
                    }
                    else if (model.GetSymbolInfo(inv).Symbol is IMethodSymbol nl && libraryLemmas.Contains(nl.OriginalDefinition) &&
                             !forBoogie.Any(x => SymbolEqualityComparer.Default.Equals(x.method, nl.OriginalDefinition)))
                    {
                        Trace($"not a procedure of its contract: {nl.ContainingType.Name}.{nl.Name}: {Boogie.BoogieTranslator.WhyNot(nl.OriginalDefinition, engine.ContractOf(nl.OriginalDefinition))}");
                    }
                }
            }
            foreach (var tree in engine.UserTrees)
            {
                var model = compilation.ModelOf(tree);
                // a delegate type with a contract: for Boogie, its Invoke is a procedure of it alone, as an abstract member is
                foreach (var dd in tree.GetRoot().DescendantNodes().OfType<DelegateDeclarationSyntax>())
                {
                    if (model.GetDeclaredSymbol(dd) is INamedTypeSymbol dt && dt.DelegateInvokeMethod is IMethodSymbol di &&
                        engine.HasDelegateContract(dt) && Boogie.BoogieTranslator.Candidate(di, engine.ContractOf(di)))
                    {
                        forBoogie.Add((di, engine.ContractOf(di), dd, new MethodResult { Name = null }));
                    }
                }
                foreach (var decl in MethodsIn(tree))
                {
                    if (decl is BaseMethodDeclarationSyntax { Body: null, ExpressionBody: null })
                    {
                        // an abstract member: for Boogie, a procedure with no body, which calls through the base go to
                        // (nothing of its own to verify: it has no result)
                        if (model.GetDeclaredSymbol(decl) is IMethodSymbol am && am.IsAbstract && Boogie.BoogieTranslator.Candidate(am, engine.ContractOf(am)))
                        {
                            forBoogie.Add((am, engine.ContractOf(am), decl, new MethodResult { Name = null }));
                        }
                        // (a partial method whose body a source generator writes, [GeneratedRegex]'s: code the run compiles
                        // and doesn't verify. Called by its contract, and by what its body may change, as a method of a
                        // referenced project is)
                        else if (model.GetDeclaredSymbol(decl) is IMethodSymbol { PartialImplementationPart: { } written } declared &&
                                 written.DeclaringSyntaxReferences.FirstOrDefault()?.GetSyntax() is SyntaxNode body && IsGenerated(body.SyntaxTree))
                        {
                            Unselected(declared, engine.ContractOf(declared), body, forBoogie);
                        }
                        continue;
                    }
                    if (!(model.GetDeclaredSymbol(decl) is IMethodSymbol method))
                    {
                        continue;
                    }
                    // (a trusted method: its body skipped, its contract its callers' procedure, nothing of it verified)
                    if (SpecSymbols.IsTrusted(method))
                    {
                        if (Boogie.BoogieTranslator.Candidate(method, engine.ContractOf(method), asContract: true))
                        {
                            forBoogie.Add((method, engine.ContractOf(method), decl, new MethodResult { Name = null }));
                        }
                        continue;
                    }
                    if (SpecSymbols.IsContractsClass(method.ContainingType) || SpecSymbols.IsModel(method))
                    {
                        continue; // contracts, not code
                    } // contracts, not code
                    var contract = engine.ContractOf(method);
                    var span = decl.GetLocation().GetLineSpan();
                    var mr = new MethodResult
                    {
                        Name = method.ContainingType.Name + "." + (decl is CompilationUnitSyntax ? "Main" : method.Name),
                        Declared = span.Path + ":" + (span.StartLinePosition.Line + 1),
                    };
                    // (its lambdas and local functions, each a unit of its own: selected or not, as it is; a referenced
                    // project's, called by its contract)
                    if (!engine.Verifies(tree) || !options.Selects(mr.Name, method))
                    {
                        Unselected(method, contract, decl, forBoogie);
                        RunNested(engine, decl, model, mr.Name, result, declarations, options, forBoogie);
                        continue;
                    }
                    // (a comprehension: its own definition, read where it is called; nothing of it to prove here)
                    if (Boogie.Lowering.IsComprehension(method))
                    {
                        result.AddMethod(mr);
                        continue;
                    }
                    result.AddMethod(mr);
                    declarations.Add((decl, mr));
                    if (Boogie.BoogieTranslator.Candidate(method, contract) && Sequential(engine, method, decl, model))
                    {
                        forBoogie.Add((method, contract, decl, mr));
                    }
                    else
                    {
                        NotVerified(engine, contract, mr, decl.GetLocation(), null, Boogie.BoogieTranslator.Candidate(method, contract) ? "a field guarded by a semaphore or a flag" : Boogie.BoogieTranslator.WhyNot(method, contract));
                    }
                    // its lambdas and local functions, each a unit of its own
                    RunNested(engine, decl, model, mr.Name, result, declarations, options, forBoogie);
                }
            }
            // the constructors with no body: one nobody wrote, instance or static, and a class's primary one. What their
            // classes' initializers do, no other method verifies, so where any of it may fail each is a unit of its own
            // (C..ctor, C..cctor); a primary one that isn't is a procedure of its contract, so new calls it
            foreach (var type in engine.SourceTypes.Where(t => t.TypeKind is TypeKind.Class or TypeKind.Struct && !SpecSymbols.IsContractsClass(t)))
            {
                foreach (var ctor in type.StaticConstructors.Concat(type.TypeKind == TypeKind.Class && !engine.Data.IsData(type) ? type.InstanceConstructors : Enumerable.Empty<IMethodSymbol>()))
                {
                    var parts = type.DeclaringSyntaxReferences.Select(r => r.GetSyntax()).OfType<TypeDeclarationSyntax>().ToList();
                    var primary = parts.FirstOrDefault(td => ctor.DeclaringSyntaxReferences.Any(r => r.GetSyntax() == td));
                    if (primary == null && !ctor.IsImplicitlyDeclared || ctor.Parameters.Length == 1 && ctor.IsImplicitlyDeclared || parts.Count == 0)
                    {
                        continue; // (one written, a method like the others; a record's copy constructor)
                    }
                    var inits = FieldEffects.Initializers(type, ctor.IsStatic).Where(x => !Boogie.KernelTypes.IsLockObject(x.member)).Select(x => x.init)
                        .Where(x => MayFail(compilation.ModelOf(x.SyntaxTree).GetOperation(x) as ISymbolInitializerOperation)).ToList();
                    // (what is known of its static members once it is initialized, where that isn't plain from the initializers themselves)
                    bool sets = ctor.IsStatic && (engine.Statics.IsToProve(type) || StaticInitialization.RunsAnyTime(ctor) && engine.Statics.ChangesOutside(ctor));
                    var decl = primary ?? inits.FirstOrDefault()?.Ancestors().OfType<TypeDeclarationSyntax>().First() ?? parts[0];
                    var contract = engine.ContractOf(ctor);
                    // (what is assumed of every object of the class is a primary constructor's to prove)
                    bool code = inits.Count > 0 || sets || primary != null && !ctor.IsStatic && Boogie.KernelTypes.HasObjectInvariant(type) || engine.Locks.InvariantsIn(type).Any(x => x.lockField.IsStatic == ctor.IsStatic) ||
                                !ctor.IsStatic && (primary?.BaseList?.Types.OfType<PrimaryConstructorBaseTypeSyntax>().Any(b => b.ArgumentList.Arguments.Count > 0) == true ||
                                                   FieldEffects.ImplicitBase(type) is { IsImplicitlyDeclared: false } based && engine.ContractOf(based).Requires.Count > 0);
                    var where = decl.Identifier.GetLocation().GetLineSpan();
                    var mr = new MethodResult
                    {
                        Name = type.Name + "." + ctor.Name,
                        Declared = where.Path + ":" + (where.StartLinePosition.Line + 1),
                    };
                    if (!code || !engine.Verifies(decl.SyntaxTree) || !options.Selects(mr.Name, ctor))
                    {
                        // (and one other code calls: a primary one, and a static one that changes what others know of)
                        if ((primary != null || ctor.IsStatic && engine.Statics.ChangesOutside(ctor)) && Boogie.BoogieTranslator.Candidate(ctor, contract, asContract: true))
                        {
                            forBoogie.Add((ctor, contract, decl, new MethodResult { Name = null }));
                        }
                        continue;
                    }
                    result.AddMethod(mr);
                    foreach (var init in inits)
                    {
                        declarations.Add((init, mr));
                    }
                    bool candidate = Boogie.BoogieTranslator.Candidate(ctor, contract);
                    if (candidate && inits.All(x => Sequential(engine, ctor, x, compilation.ModelOf(x.SyntaxTree))))
                    {
                        forBoogie.Add((ctor, contract, decl, mr));
                    }
                    else
                    {
                        NotVerified(engine, contract, mr, decl.Identifier.GetLocation(), null, candidate ? "a field guarded by a semaphore or a flag" : Boogie.BoogieTranslator.WhyNot(ctor, contract));
                    }
                }
            }
            // accessors with code: properties are methods too (Boogie's, where they are in its subset; an abstract or an
            // interface one is a procedure of its contract, which has nothing of its own to verify)
            foreach (var tree in engine.UserTrees)
            {
                var model = compilation.ModelOf(tree);
                foreach (var node in tree.GetRoot().DescendantNodes())
                {
                    IMethodSymbol accessor = node switch
                    {
                        AccessorDeclarationSyntax acc => model.GetDeclaredSymbol(acc) as IMethodSymbol,
                        ArrowExpressionClauseSyntax arrow when arrow.Parent is BasePropertyDeclarationSyntax prop => (model.GetDeclaredSymbol(prop) as IPropertySymbol)?.GetMethod,
                        _ => null,
                    };
                    if (accessor == null || SpecSymbols.IsTrusted(accessor) || SpecSymbols.IsContractsClass(accessor.ContainingType) ||
                        accessor.ContainingType?.ContainingNamespace?.ToDisplayString() == SpecSymbols.Namespace)
                    {
                        continue;
                    }
                    bool hasCode = node is ArrowExpressionClauseSyntax || node is AccessorDeclarationSyntax a && (a.Body != null || a.ExpressionBody != null);
                    if (!hasCode && !accessor.IsAbstract)
                    {
                        continue; // (an auto-property's: a field)
                    } // (an auto-property's: a field)
                    var contract = engine.ContractOf(accessor);
                    if (!Boogie.BoogieTranslator.Candidate(accessor, contract) || !Sequential(engine, accessor, node, model))
                    {
                        Trace($"not translated to Boogie: {accessor.ContainingType.Name}.{accessor.Name}: {(Boogie.BoogieTranslator.Candidate(accessor, contract) ? "a field guarded by a semaphore or a flag" : Boogie.BoogieTranslator.WhyNot(accessor, contract))}");
                        continue;
                    }
                    var span = node.GetLocation().GetLineSpan();
                    var mr = new MethodResult
                    {
                        Name = hasCode ? accessor.ContainingType.Name + "." + accessor.Name : null,
                        Declared = span.Path + ":" + (span.StartLinePosition.Line + 1),
                    };
                    if (hasCode && (!engine.Verifies(tree) || !options.Selects(mr.Name, accessor)))
                    {
                        Unselected(accessor, contract, node, forBoogie);
                        continue;
                    }
                    if (hasCode)
                    {
                        result.AddMethod(mr);
                        declarations.Add((node, mr));
                        boogieAccessors.Add(node);
                    }
                    forBoogie.Add((accessor, contract, node, mr));
                }
            }
            // the lambdas and local functions in properties' code
            foreach (var tree in engine.UserTrees)
            {
                var model = compilation.ModelOf(tree);
                foreach (var node in tree.GetRoot().DescendantNodes())
                {
                    IMethodSymbol accessor = node switch
                    {
                        AccessorDeclarationSyntax acc when acc.Body != null || acc.ExpressionBody != null => model.GetDeclaredSymbol(acc) as IMethodSymbol,
                        ArrowExpressionClauseSyntax arrow when arrow.Parent is BasePropertyDeclarationSyntax prop => (model.GetDeclaredSymbol(prop) as IPropertySymbol)?.GetMethod,
                        _ => null,
                    };
                    if (accessor == null || SpecSymbols.IsTrusted(accessor) || SpecSymbols.IsContractsClass(accessor.ContainingType) ||
                        accessor.ContainingType?.ContainingNamespace?.ToDisplayString() == SpecSymbols.Namespace)
                    {
                        continue;
                    }
                    RunNested(engine, node, model, accessor.ContainingType.Name + "." + accessor.Name, result, declarations, options, forBoogie);
                }
            }
            // the lambdas in field and property initializers (static readonly Pricing Flat = q => 100 * q): no method has them
            foreach (var tree in engine.UserTrees)
            {
                var model = compilation.ModelOf(tree);
                foreach (var init in tree.GetRoot().DescendantNodes().OfType<EqualsValueClauseSyntax>())
                {
                    if (!(init.Parent is VariableDeclaratorSyntax && init.Parent.Parent?.Parent is FieldDeclarationSyntax || init.Parent is PropertyDeclarationSyntax))
                    {
                        continue;
                    }
                    if (!init.DescendantNodes().OfType<AnonymousFunctionExpressionSyntax>().Any())
                    {
                        continue;
                    }
                    var member = init.Parent is VariableDeclaratorSyntax vd ? model.GetDeclaredSymbol(vd) : model.GetDeclaredSymbol(init.Parent);
                    if (member?.ContainingType == null || SpecSymbols.IsContractsClass(member.ContainingType))
                    {
                        continue;
                    }
                    RunNested(engine, init, model, member.ContainingType.Name + "." + member.Name, result, declarations, options, forBoogie);
                }
            }
            result.Lap("collect", clock);
            if (forBoogie.Count > 0)
            {
                result.BoogieFailure = RunBoogie(engine, compilation, forBoogie, result);
            }
            clock.Restart();
            // accessors with code: properties are methods too
            foreach (var tree in engine.UserTrees)
            {
                var model = compilation.ModelOf(tree);
                foreach (var node in tree.GetRoot().DescendantNodes())
                {
                    IMethodSymbol accessor = node switch
                    {
                        AccessorDeclarationSyntax acc when acc.Body != null || acc.ExpressionBody != null => model.GetDeclaredSymbol(acc) as IMethodSymbol,
                        ArrowExpressionClauseSyntax arrow when arrow.Parent is BasePropertyDeclarationSyntax prop => (model.GetDeclaredSymbol(prop) as IPropertySymbol)?.GetMethod,
                        _ => null,
                    };
                    if (accessor == null || SpecSymbols.IsTrusted(accessor) || SpecSymbols.IsContractsClass(accessor.ContainingType) ||
                        accessor.ContainingType?.ContainingNamespace?.ToDisplayString() == SpecSymbols.Namespace)
                    {
                        continue;
                    }
                    // (Boogie's: verified there, or as always if it couldn't; its lambdas, as always)
                    if (boogieAccessors.Contains(node))
                    {
                        continue;
                    }
                    var where = node.GetLocation().GetLineSpan();
                    var mr = new MethodResult
                    {
                        Name = accessor.ContainingType.Name + "." + accessor.Name,
                        Declared = where.Path + ":" + (where.StartLinePosition.Line + 1),
                    };
                    if (!engine.Verifies(tree) || !options.Selects(mr.Name))
                    {
                        continue;
                    }
                    result.AddMethod(mr);
                    declarations.Add((node, mr));
                    NotVerified(engine, engine.ContractOf(accessor), mr, node.GetLocation(), null,
                                Boogie.BoogieTranslator.Candidate(accessor, engine.ContractOf(accessor)) ? "a field guarded by a semaphore or a flag" : Boogie.BoogieTranslator.WhyNot(accessor, engine.ContractOf(accessor)));
                }
            }
            // classes with no constructor body of their own: their fields' initializers, which no method verifies
            if (options.Checked("CSV1014"))
            {
                foreach (var (at, message) in NullabilityMismatches.Of(compilation, userTrees, engine.HasHeader))
                {
                    // (the unit it is in; outside of any, the member's own)
                    var member = at.AncestorsAndSelf().FirstOrDefault(a => a is BaseMethodDeclarationSyntax or AccessorDeclarationSyntax or BasePropertyDeclarationSyntax or VariableDeclaratorSyntax { Parent.Parent: FieldDeclarationSyntax } or TypeDeclarationSyntax);
                    var symbol = member == null ? null : compilation.ModelOf(at.SyntaxTree).GetDeclaredSymbol(member);
                    var holder = symbol?.ContainingType == null || symbol is ITypeSymbol ? symbol?.Name : symbol.ContainingType.Name + "." + symbol.Name;
                    if (holder == null || !options.Selects(holder))
                    {
                        continue;
                    }
                    var unit = result.Methods.FirstOrDefault(x => x.Name == holder && In(x, at.SyntaxTree));
                    if (unit == null)
                    {
                        result.Methods.Add(unit = new MethodResult { Name = holder, Declared = LineOf(member) });
                    }
                    unit.Obligations++;
                    unit.AddDiagnostic(new VerificationDiagnostic("CSV1014", true, message, at.GetLocation().GetLineSpan()));
                }
                foreach (var tree in userTrees)
                {
                    var model = compilation.ModelOf(tree);
                    foreach (var cd in tree.GetRoot().DescendantNodes().OfType<ClassDeclarationSyntax>())
                    {
                        if (!(model.GetDeclaredSymbol(cd) is INamedTypeSymbol type) || SpecSymbols.IsContractsClass(type))
                        {
                            continue;
                        }
                        var nulls = StaticChecks.ImplicitConstructorNulls(type, t => compilation.ModelOf(t)).ToList();
                        var name = type.Name + "..ctor";
                        if (nulls.Count == 0 || !options.Selects(name))
                        {
                            continue;
                        }
                        // (its constructor's, where that is a unit)
                        var mr = result.Methods.FirstOrDefault(x => x.Name == name && In(x, nulls[0].Item2.SyntaxTree)) ?? new MethodResult { Name = name, Declared = LineOf(nulls[0].Item2) };
                        mr.Obligations += nulls.Count;
                        foreach (var (_, at, message) in nulls)
                        {
                            mr.AddDiagnostic(new VerificationDiagnostic("CSV1014", true, message, at.GetLocation().GetLineSpan()));
                        }
                        if (!result.Methods.Contains(mr))
                        {
                            result.AddMethod(mr);
                        }
                    }
                }
            }
            // a stub that specifies nothing (a typo in a name or a parameter type) would silently leave a member unspecified
            foreach (var (stubMethod, message) in engine.Stubs.Errors)
            {
                var location = stubMethod?.Locations.FirstOrDefault();
                if (location == null || !userTrees.Contains(location.SourceTree) && !(location.SourceTree?.FilePath.StartsWith("<CsVerify.Spec>") == true) &&
                    !SpecAssembly.IsSource(location.SourceTree))
                {
                    continue;
                }
                result.AddAnalyzerError(new VerificationDiagnostic("CSV1021", true, message, location.GetLineSpan()));
            }
            result.AddAssumptions(result.Methods.SelectMany(mr => mr.Assumptions));
            result.Lap("the rest", clock);
            foreach (var (type, member, why) in engine.UnkeptContracts())
            {
                result.AddAnalyzerError(new VerificationDiagnostic("CSV1018", true,
                    $"{type.Name} can't be held to the contract of {member.ContainingType.Name}.{member.AssociatedSymbol?.Name ?? member.Name}, which its library's proofs assume of every implementation: {why}", type.Locations[0].GetLineSpan()));
            }
            AddAnalyzerErrors(compilation, userTrees, declarations, result, options);
            result.Lap("analyzers", clock);
            return result;
        }

        /// <summary>
        /// Runs the CsVerify analyzers over the same compilation. Their checks (linearity, ghost hygiene, purity of
        /// proofs) are premises of the verification, so their errors count against the method they are in.
        /// </summary>
        /// <summary>
        /// Verifies one method. Facts inferred for loops without invariants (StaticChecks.LoopFacts) are assumed at
        /// their heads; a run in which one might not hold at a back edge is redone without it, until a run assumes only
        /// facts it also proved. (After a few rounds, the last is run with none.)
        /// </summary>
        /// <summary>
        /// The lambdas and local functions of a method (nested in each other too), with their flow graphs: each is
        /// verified as a method of its own. Its parameters are as its delegate type declares them, and what it captures
        /// is some value of its type, since it may run at any time. Lambdas in specifications are ghost, not code.
        /// </summary>
        /// <summary>The lambdas and local functions in a property's code or an initializer, each verified as a unit of its own.</summary>
        private static void RunNested(Engine engine, SyntaxNode code, SemanticModel model, string owner, VerificationResult result,
                                      List<(SyntaxNode decl, MethodResult result)> declarations, VerifierOptions options,
                                      List<(IMethodSymbol method, Contract contract, SyntaxNode decl, MethodResult result)> forBoogie)
        {
            foreach (var (nested, graph) in NestedFunctions(code, model))
            {
                // (nothing but a call with permissions: it is proved where it starts)
                var syntax = nested.DeclaringSyntaxReferences[0].GetSyntax();
                if (syntax is AnonymousFunctionExpressionSyntax started && engine.StartedDelegates.CallOf(started) != null)
                {
                    continue;
                }
                // (a lambda EF translates to SQL isn't run as C#: its translation is checked at its query, CSV1032. A query
                // clause's has no syntax of its own; its graph's is it)
                if ((graph.OriginalOperation as IAnonymousFunctionOperation ?? (syntax is AnonymousFunctionExpressionSyntax translated ? model.GetOperation(translated) as IAnonymousFunctionOperation : null)) is { } sql &&
                    Boogie.Lowering.TranslatedToSql(sql))
                {
                    continue;
                }
                var where = nested.Locations[0].GetLineSpan();
                if (Boogie.KernelTypes.NestedGraphs != null)
                {
                    Boogie.KernelTypes.NestedGraphs[nested.OriginalDefinition] = graph;
                }
                var nmr = new MethodResult
                {
                    Name = owner + "." + NestedName(nested),
                    Graph = graph,
                    Declared = where.Path + ":" + (where.StartLinePosition.Line + 1) + ":" + (where.StartLinePosition.Character + 1),
                };
                if (!engine.Verifies(code.SyntaxTree) || !options.Selects(nmr.Name))
                {
                    continue;
                }
                result.AddMethod(nmr);
                declarations.Add((syntax, nmr));
                var contract = engine.ContractOf(nested);
                if (Boogie.BoogieTranslator.Candidate(nested, contract) && Sequential(engine, nested, syntax, model))
                {
                    forBoogie.Add((nested, contract, syntax, nmr));
                }
                else
                {
                    NotVerified(engine, contract, nmr, nested.Locations[0], graph, Boogie.BoogieTranslator.Candidate(nested, contract) ? "a field guarded by a semaphore or a flag" : Boogie.BoogieTranslator.WhyNot(nested, contract));
                }
            }
        }

        private static IEnumerable<(IMethodSymbol symbol, ControlFlowGraph graph)> NestedFunctions(SyntaxNode decl, SemanticModel model)
        {
            // (none without a local function, a query (its clauses are lambdas) or a lambda outside specifications in its
            // syntax: no flow graph to build)
            if (!decl.DescendantNodes().Any(n => n is LocalFunctionStatementSyntax || n is QueryExpressionSyntax q && !SpecSymbols.IsInGhostContext(q, model) ||
                                                 n is AnonymousFunctionExpressionSyntax a && !SpecSymbols.IsInGhostContext(a, model)))
            {
                yield break;
            }
            ControlFlowGraph root;
            switch (model.GetOperation(decl))
            {
                case IMethodBodyOperation mb:
                    root = ControlFlowGraph.Create(mb);
                    break;
                case IConstructorBodyOperation cb:
                    root = ControlFlowGraph.Create(cb);
                    break;
                case IFieldInitializerOperation fi:
                    root = ControlFlowGraph.Create(fi);
                    break;
                case IPropertyInitializerOperation pi:
                    root = ControlFlowGraph.Create(pi);
                    break;
                case IBlockOperation b when b.Parent == null:
                    root = ControlFlowGraph.Create(b);
                    break;
                default: yield break;
            }
            var todo = new Stack<ControlFlowGraph>();
            todo.Push(root);
            while (todo.Count > 0)
            {
                var g = todo.Pop();
                foreach (var lf in g.LocalFunctions)
                {
                    var lg = g.GetLocalFunctionControlFlowGraph(lf);
                    todo.Push(lg);
                    if (!SpecSymbols.IsTrusted(lf))
                    {
                        yield return (lf, lg);
                    }
                }
                foreach (var fa in g.Blocks.SelectMany(b => b.Operations.Concat(b.BranchValue != null ? new[] { b.BranchValue } : new IOperation[0]))
                             .SelectMany(o => o.DescendantsAndSelf()).OfType<IFlowAnonymousFunctionOperation>())
                {
                    var ag = g.GetAnonymousFunctionControlFlowGraph(fa);
                    todo.Push(ag);
                    if (!SpecSymbols.IsInGhostContext(fa.Syntax, model))
                    {
                        yield return (fa.Symbol, ag);
                    }
                }
            }
        }

        private static readonly object TraceLock = new object();

        /// <summary>
        /// Why a method isn't translated to Boogie, or isn't decided: on stderr with CSVERIFY_TRACE, and appended to the file
        /// CSVERIFY_TRACE_FILE names (a test run's, whose stderr isn't shown).
        /// </summary>
        private static void Trace(string line)
        {
            if (Environment.GetEnvironmentVariable("CSVERIFY_TRACE") != null)
            {
                Console.Error.WriteLine(line);
            }
            if (Environment.GetEnvironmentVariable("CSVERIFY_TRACE_FILE") is string file)
            {
                lock (TraceLock) System.IO.File.AppendAllText(file, line + "\n");
            }
        }

        private static string NestedName(IMethodSymbol m) =>
            m.MethodKind == MethodKind.LocalFunction ? m.Name : "<lambda:" + (m.Locations[0].GetLineSpan().StartLinePosition.Line + 1) + ">";

        /// <summary>
        /// The methods held back for Boogie: those whose bodies translate (and whose callees do), as one program, verified
        /// by it; the rest as always. If Boogie fails, they are all verified as always, and that is said.
        /// </summary>
        private static string RunBoogie(Engine engine, CSharpCompilation compilation, List<(IMethodSymbol method, Contract contract, SyntaxNode decl, MethodResult result)> held,
            VerificationResult run)
        {
            var clock = System.Diagnostics.Stopwatch.StartNew();
            var lap = System.Diagnostics.Stopwatch.StartNew();
            long typeCheck = 0;
            // (with --only, what the selected methods reach; the whole program again if that doesn't type check)
            var whole = held.ToList();
            var reached = engine.Partial ? Reached(engine, compilation, held) : null;
            var included = reached ?? whole;
            // (those whose bodies don't translate but whose contracts do: procedures of their contracts alone, which
            // their callers call; their bodies are verified as always)
            var opaque = new HashSet<MethodResult>(held.Where(x => SpecSymbols.IsTrusted(x.method) || x.result.Unselected || x.decl is TypeDeclarationSyntax && x.result.Name == null).Select(x => x.result));
            var why = new Dictionary<MethodResult, string>();
            // (methods not selected whose bodies are translated all the same: they prove a fact a selected method assumes)
            var provers = new HashSet<MethodResult>();
            Boogie.BoogieTranslator translator;
            // (a method that doesn't translate leaves out those that call it: until none is left out)
            while (true)
            {
                translator = new Boogie.BoogieTranslator(engine.Options.CheckOverflow, engine.Options.Checked);
                translator.Prelude();
                translator.ContractOf = engine.ContractOf;
                // (and memory views hold cells, as Spec.Acc of an array's does)
                translator.UsesPermissions = engine.UsesPermissions || compilation.ProgramTrees().Any(t => t.GetRoot().DescendantNodes().OfType<IdentifierNameSyntax>()
                    .Any(n => n.Identifier.Text is "PointsTo" or "ArrayView" or "ArrayHole"));
                translator.ExceptionType = compilation.GetTypeByMetadataName("System.Exception");
                translator.OverridesOf = m => engine.Fields.Overrides(m);
                translator.BasesOf = engine.BaseMembers;
                translator.UsesFieldPermissions = engine.UsesPermissions && compilation.ProgramTrees().Any(t => t.GetRoot().DescendantNodes().OfType<Microsoft.CodeAnalysis.CSharp.Syntax.InvocationExpressionSyntax>()
                    .Any(i => i.Expression.ToString().EndsWith("Acc") && i.ArgumentList.Arguments.Count == 2 && i.ArgumentList.Arguments[1].Expression.ToString().StartsWith("nameof")));
                translator.Declare(included.Select(x => (x.method, x.decl, (SemanticModel)compilation.ModelOf(x.decl.SyntaxTree))));
                var refused = new List<(IMethodSymbol, Contract, SyntaxNode, MethodResult)>();
                foreach (var x in included)
                {
                    var model = compilation.ModelOf(x.decl.SyntaxTree);
                    if (!opaque.Contains(x.result))
                    {
                        try
                        {
                            translator.Procedure(x.method, x.contract, x.decl, model, x.result, x.result.Graph);
                            continue;
                        }
                        catch (Boogie.NotTranslated nt)
                        {
                            Trace($"not translated to Boogie: {x.result.Name ?? x.method.ContainingType.Name + "." + x.method.Name + " (abstract)"}: {(Environment.GetEnvironmentVariable("CSVERIFY_TRACE") == "2" ? nt.ToString() : nt.Message)}");
                            why[x.result] = nt.Message;
                            if (x.result.Name == null && !provers.Contains(x.result))
                            {
                                refused.Add(x);
                                continue;
                            }
                            opaque.Add(x.result);
                            // (a lambda: nothing calls it, so no contract of it is needed; a local function's calls do)
                            if (x.method.MethodKind == MethodKind.AnonymousFunction)
                            {
                                continue;
                            }
                        }
                    }
                    try
                    {
                        translator.ContractOnly(x.method, x.contract, x.decl, model, x.result, x.result.Graph);
                    }
                    catch (Boogie.NotTranslated nc)
                    {
                        refused.Add(x);
                        opaque.Remove(x.result);
                        if (!why.ContainsKey(x.result))
                        {
                            why[x.result] = nc.Message;
                        }
                        Trace($"not translated to Boogie, nor its contract: {x.result.Name}: {nc.Message}");
                    }
                }
                if (refused.Count > 0)
                {
                    included = included.Except(refused).ToList();
                    continue;
                }
                translator.Finish();
                // (a method whose translation Boogie doesn't type check: left out, as one that doesn't translate is, and
                // the rest translated again, its callers left out too. An error outside every method's: all fail, below)
                var typing = System.Diagnostics.Stopwatch.StartNew();
                var errors = Boogie.BoogieRunner.TypeErrors(translator.Text).Concat(translator.HeapErrors)
                    .Select(e => (e.message, result: translator.Spans.FirstOrDefault(s => s.from <= e.line && e.line <= s.to).result)).ToList();
                typeCheck += typing.ElapsedMilliseconds;
                // (CSVERIFY_TRACE_BPL: the program as it was where it didn't type check, to debug a translation)
                if (errors.Count > 0 && Environment.GetEnvironmentVariable("CSVERIFY_TRACE_BPL") is string dump)
                {
                    System.IO.File.WriteAllText(dump, translator.Text);
                }
                if (reached != null && errors.Count > 0)
                {
                    Trace($"--only: what the selected methods reach doesn't type check ({errors[0].message}); the whole program instead");
                    reached = null;
                    included = whole;
                    why.Clear();
                    opaque = new HashSet<MethodResult>(held.Where(x => SpecSymbols.IsTrusted(x.method) || x.result.Unselected || x.decl is TypeDeclarationSyntax && x.result.Name == null).Select(x => x.result));
                    continue;
                }
                // (--only, or a project's run with the projects it references: a fact a method of this run assumes, of a
                // helper that isn't one of them, is proved here too. The helper's body is translated for it, and what
                // that one assumes of others in turn: a method is proved as a run of the whole proves it)
                if (errors.Count == 0 && engine.Partial)
                {
                    var running = included.Where(x => x.result.Name != null || provers.Contains(x.result))
                        .SelectMany(x => translator.Procedures.TryGetValue(x.result, out var ps) ? ps : new List<string>()).ToHashSet();
                    var unproved = translator.FactProcedures().Where(f => f.Value.proving.Count == 0 && f.Value.assuming.Any(running.Contains)).Select(f => f.Key).ToList();
                    var helpers = included.Where(x => x.result.Unselected && !provers.Contains(x.result) && !(x.decl is TypeDeclarationSyntax) && !SpecSymbols.IsTrusted(x.method) &&
                                                      unproved.Any(fact => fact.Of(x.method))).ToList();
                    if (helpers.Count > 0)
                    {
                        foreach (var x in helpers)
                        {
                            provers.Add(x.result);
                            x.result.Unselected = false;
                            opaque.Remove(x.result);
                        }
                        continue;
                    }
                }
                if (errors.Count == 0 || errors.Any(e => e.result == null))
                {
                    break;
                }
                foreach (var (message, result) in errors)
                {
                    why.TryAdd(result, "its translation doesn't type check: " + message);
                    Trace($"not type checked by Boogie: {result.Name}: {message}");
                }
                var illTyped = errors.Select(e => e.result).ToHashSet();
                int before = included.Count;
                included = included.Where(x => !illTyped.Contains(x.result)).ToList();
                // (an error in what no method left out would take away, a stub's contract: as one outside every method's)
                if (included.Count == before)
                {
                    break;
                }
            }
            run.Phases.Add(("translate", lap.ElapsedMilliseconds - typeCheck));
            run.Phases.Add(("type check", typeCheck));
            lap.Restart();
            // (CSVERIFY_BOOGIE_OUT: the program of a run that has no --boogie-out, a test's)
            if ((engine.Options.BoogieOut ?? Environment.GetEnvironmentVariable("CSVERIFY_BOOGIE_OUT")) is string programOut)
            {
                System.IO.File.WriteAllText(programOut, translator.Text);
            }
            // (a method a callee's refusal left out: its calls weren't translated)
            foreach (var x in held.Except(included).Concat(included.Where(x => opaque.Contains(x.result))).Where(x => x.result.Name != null))
            {
                NotVerified(engine, x.contract, x.result, x.decl.GetLocation(), x.result.Graph, why.TryGetValue(x.result, out var w) ? w : "a call of a method that isn't translated");
            }
            included = included.Where(x => !opaque.Contains(x.result)).ToList();
            if (included.Count == 0)
            {
                return null;
            }
            List<(MethodResult method, VerificationDiagnostic diagnostic)> failures;
            var times = new Dictionary<MethodResult, long>();
            // (with --only, the selected methods' procedures: the others are there for their callers, not to be verified)
            var only = !engine.Partial ? null
                : included.Where(x => x.result.Name != null).SelectMany(x => translator.Procedures.TryGetValue(x.result, out var p) ? p : new List<string>()).Distinct().ToList();
            included = included.Where(x => only == null || x.result.Name != null).ToList();
            // (the procedures selected, before those proved before are taken out)
            var selected = only;
            // (--cache: a method proved before, what its proof depends on unchanged, is proved; it isn't given to the solver)
            var cache = engine.Options.CachePath != null ? Boogie.ResultCache.Load(engine.Options.CachePath) : null;
            var keys = new Dictionary<MethodResult, string>();
            if (cache != null)
            {
                var named = included.Where(x => x.result.Name != null && translator.Procedures.ContainsKey(x.result)).ToList();
                var procKeys = Boogie.ResultCache.Keys(translator.Text, named.SelectMany(x => translator.Procedures[x.result]), Salt(engine));
                foreach (var x in named)
                {
                    var mine = translator.Procedures[x.result].Where(procKeys.ContainsKey).Select(p => procKeys[p]).ToList();
                    if (mine.Count > 0)
                    {
                        keys[x.result] = Boogie.ResultCache.Hash(string.Join("\n", mine));
                        x.result.Cached = cache.Proved(keys[x.result]);
                    }
                }
                // (a procedure may prove several methods, a lambda applied in its caller's: left out only when all are proved)
                only = (only ?? named.SelectMany(x => translator.Procedures[x.result]).Distinct().ToList())
                    .Where(p => named.Where(x => translator.Procedures[x.result].Contains(p)).Any(x => !x.result.Cached)).ToList();
            }
            // (--only: a fact a selected method assumes is proved in this run too, so the helper that proves it is
            // verified with it, and what that helper assumes in turn; a selected method is proved as a run of every
            // method proves it)
            var facts = translator.FactProcedures();
            var needed = selected == null ? null : new HashSet<string>(selected);
            for (bool more = needed != null; more;)
            {
                more = false;
                foreach (var (proving, assuming) in facts.Values.Where(f => f.proving.Count > 0 && f.assuming.Any(needed.Contains)))
                {
                    int before = needed.Count;
                    needed.UnionWith(proving);
                    more |= needed.Count > before;
                }
            }
            if (needed != null)
            {
                only = only.Union(needed.Except(selected)).ToList();
            }
            // (inferred facts: one no candidate proves, or that no method of this run assumes, is left out; else those
            // that prove it and those that assume it are verified together, a proof kept from before aside)
            foreach (var (key, (proving, assuming0)) in facts)
            {
                var assuming = needed == null ? assuming0 : new HashSet<string>(assuming0.Where(needed.Contains));
                if (proving.Count == 0 || needed != null && !proving.All(needed.Contains))
                {
                    translator.LeaveOutFact(key);
                    continue;
                }
                if (only != null && proving.Concat(assuming).Any(only.Contains) && !proving.Concat(assuming).All(only.Contains))
                {
                    only = only.Union(proving).Union(assuming).ToList();
                    foreach (var x in included.Where(x => x.result.Cached && translator.Procedures.TryGetValue(x.result, out var ps) && ps.Any(p => proving.Contains(p) || assuming.Contains(p))))
                    {
                        x.result.Cached = false;
                    }
                }
            }
            try
            {
                failures = only?.Count == 0 ? new List<(MethodResult, VerificationDiagnostic)>()
                    : Boogie.BoogieRunner.Verify(translator, Z3.Find(engine.Options.Z3Path), engine.Options.TimeoutMs, engine.Options.Cores, only, times);
            }
            catch (Exception e)
            {
                if (Environment.GetEnvironmentVariable("CSVERIFY_TRACE") != null)
                {
                    Console.Error.WriteLine("Boogie failed: " + e);
                }
                foreach (var x in included.Where(x => x.result.Name != null))
                {
                    NotVerified(engine, x.contract, x.result, x.decl.GetLocation(), x.result.Graph, "Boogie failed: " + e.Message.Split('\n')[0]);
                }
                return e.GetType().Name + ": " + e.Message + "\n" + string.Join("\n", (e.StackTrace ?? "").Split('\n').Take(6));
            }
            run.Phases.Add(("solve", lap.ElapsedMilliseconds));
            lap.Restart();
            // (what Boogie proved, nothing of it reported: kept for the next run)
            var proved = new List<string>();
            foreach (var x in included)
            {
                var mine = failures.Where(f => f.method == x.result).Select(f => f.diagnostic).ToList();
                if (mine.Count == 0 && keys.TryGetValue(x.result, out var key))
                {
                    proved.Add(key);
                }
                // (Boogie couldn't decide it, in the time it had: not verified, what it did decide reported)
                var undecided = mine.FirstOrDefault(d => d.Id == "CSV1900");
                if (undecided != null)
                {
                    mine = mine.Where(d => d.Id != "CSV1900").ToList();
                    Trace($"undecided by Boogie: {x.result.Name}: {undecided.Message}");
                }
                // (the library's members its code calls, as its translation listed them: kept)
                var libraryCalls = x.result.LibraryCalls.ToList();
                var assumed = x.result.Assumptions.ToList();
                x.result.Clear();
                x.result.AddLibraryCalls(libraryCalls);
                x.result.AddAssumptions(assumed);
                // (a failed check of a warning's: the warning, CSV1900, not an error)
                mine = mine.Select(d => d.Id == Boogie.Lowering.Warning ? new VerificationDiagnostic("CSV1900", false, d.Message.Replace(" (boogie)", ""), d.Span) : d).ToList();
                // (outside the check profile: assumed, not proved: BoogiePrinter.Text)
                if (engine.Options.CheckKinds != null)
                {
                    x.result.AssumedObligations += translator.Lines.Values.Distinct().Count(c => c.Method == x.result && Checks.KindOf(c.Id) != null && !engine.Options.Checked(c.Id));
                }
                // (within a check profile, a construct not modeled is a warning, its value unknown)
                if (engine.Options.CheckKinds != null)
                {
                    mine = mine.Select(d =>
                    {
                        if (d.Id != "CSV1901" || !d.IsError)
                        {
                            return d;
                        }
                        x.result.Unmodeled++;
                        return new VerificationDiagnostic("CSV1901", false, d.Message.Replace(" (boogie)", "") + " (not modeled: treated as unknown)", d.Span);
                    }).ToList();
                }
                mine = mine.Where(d => !d.IsError || engine.Options.Checked(d.Id)).ToList();
                x.result.AddDiagnostics(mine);
                if (undecided != null)
                {
                    NotVerifiedDiagnostic(engine, x.result, $"Boogie couldn't decide it in time ({undecided.Message})", x.decl.GetLocation());
                }
                // (what's checked from the syntax and the declarations, as for any method: locking, concurrency marks, ...)
                if (x.result.Name != null)
                {
                    var staticResult = new MethodResult();
                    try
                    {
                        new StaticChecks(engine, x.contract, staticResult) { NestedGraph = x.result.Graph }.Run();
                    }
                    catch (Exception e)
                    {
                        Trace($"internal error: {x.result.Name}: {e}");
                        staticResult.AddDiagnostic(new VerificationDiagnostic("CSV1999", true, "internal verifier error: " + e.Message, x.decl.GetLocation().GetLineSpan()));
                    }
                    x.result.AddDiagnostics(staticResult.Diagnostics);
                }
                x.result.AddDiagnostics(translator.Warnings(x.result));
                x.result.Obligations = translator.Obligations.TryGetValue(x.result, out var n) ? n : 0;
                // (undecided: which obligations are left isn't known, so none is counted as proved)
                x.result.Proved = undecided != null ? 0 : Math.Max(0, x.result.Obligations - mine.Count(d => d.IsError));
                x.result.Milliseconds = times.TryGetValue(x.result, out var ms) ? ms : 0;
                // (past its time budget: not verified, never verified)
                var budget = engine.Options.MethodBudgetMs * Boogie.BoogieRunner.TimeScale;
                if (budget > 0 && x.result.Milliseconds > budget)
                {
                    x.result.AddDiagnostic(new VerificationDiagnostic("CSV1901", true,
                        $"time budget ({budget} ms) reached; the rest of '{x.result.Name}' is not verified", x.decl.GetLocation().GetLineSpan()));
                }
            }
            // (a run of all the methods keeps only theirs; one of some, the others' too)
            cache?.Save(proved, keepOthers: engine.Options.Only.Count > 0);
            run.Phases.Add(("static checks", lap.ElapsedMilliseconds));
            return null;
        }

        /// <summary>
        /// What a cached proof depends on beyond the program: the options that change what's proved or how long the solver
        /// has, and the builds of the verifier, Boogie and the solver.
        /// </summary>
        private static string Salt(Engine engine)
        {
            var o = engine.Options;
            return string.Join("|", typeof(Engine).Assembly.ManifestModule.ModuleVersionId, typeof(Microsoft.Boogie.ExecutionEngine).Assembly.GetName().Version,
                SolverVersion(Z3.Find(o.Z3Path)), o.TimeoutMs, Boogie.BoogieRunner.TimeScale, o.CheckOverflow, o.Nullable,
                o.CheckKinds == null ? "all" : string.Join(",", o.CheckKinds.OrderBy(k => k, StringComparer.Ordinal)),
                Environment.GetEnvironmentVariable("CSVERIFY_BOOGIE_OPTIONS"), Boogie.KernelTypes.LinearArithmetic);
        }

        private static readonly System.Collections.Concurrent.ConcurrentDictionary<string, string> _solverVersions =
            new System.Collections.Concurrent.ConcurrentDictionary<string, string>();

        /// <summary>What `z3 --version` says (the same on every machine with that release); the file's size where it can't be run.</summary>
        private static string SolverVersion(string z3) => _solverVersions.GetOrAdd(z3 ?? "", path =>
        {
            try
            {
                using var p = System.Diagnostics.Process.Start(new System.Diagnostics.ProcessStartInfo(path, "--version")
                    { RedirectStandardOutput = true, UseShellExecute = false, CreateNoWindow = true });
                var version = p.StandardOutput.ReadToEnd().Trim();
                p.WaitForExit(10000);
                return version;
            }
            catch (Exception e) when (e is System.ComponentModel.Win32Exception || e is InvalidOperationException || e is IOException)
            {
                return File.Exists(path) ? new FileInfo(path).Length.ToString() : path;
            }
        });

        /// <summary>
        /// With --only, what the selected methods reach: what their code and contracts name (and the lambdas in them), the
        /// members a virtual call may run or an override's contract comes from, and of each type they use its invariants,
        /// operators, conversions, constructors and the members C# calls without naming them (GetEnumerator, Dispose,
        /// Deconstruct, GetAwaiter...); and so on from those. The Spec library's lemmas and delegate types' contracts are
        /// kept. The rest isn't translated.
        /// </summary>
        private static List<(IMethodSymbol method, Contract contract, SyntaxNode decl, MethodResult result)> Reached(
            Engine engine, Compilation compilation, List<(IMethodSymbol method, Contract contract, SyntaxNode decl, MethodResult result)> held)
        {
            var bySymbol = held.GroupBy(x => x.method.OriginalDefinition, SymbolEqualityComparer.Default)
                .ToDictionary(g => (IMethodSymbol)g.Key, g => g.ToList(), SymbolEqualityComparer.Default);
            var byType = held.Where(x => x.method.ContainingType != null).GroupBy(x => x.method.ContainingType.OriginalDefinition, SymbolEqualityComparer.Default)
                .ToDictionary(g => (ITypeSymbol)g.Key, g => g.ToList(), SymbolEqualityComparer.Default);
            var reached = new HashSet<SyntaxNode>();
            var types = new HashSet<ITypeSymbol>(SymbolEqualityComparer.Default);
            var methods = new HashSet<IMethodSymbol>(SymbolEqualityComparer.Default);
            var code = new Stack<SyntaxNode>();
            var scanned = new HashSet<SyntaxNode>();
            var work = new Stack<(IMethodSymbol method, Contract contract, SyntaxNode decl, MethodResult result)>(
                held.Where(x => x.result.Name != null || x.method.MethodKind == MethodKind.DelegateInvoke ||
                                x.decl.SyntaxTree.FilePath.StartsWith("<CsVerify.Spec>") || !engine.UserTrees.Contains(x.decl.SyntaxTree)));
            void Method(IMethodSymbol m)
            {
                if (m == null)
                {
                    return;
                }
                m = (m.ReducedFrom ?? m).OriginalDefinition;
                if (!methods.Add(m))
                {
                    return;
                }
                foreach (var x in bySymbol.TryGetValue(m, out var xs) ? xs : new List<(IMethodSymbol method, Contract contract, SyntaxNode decl, MethodResult result)>())
                {
                    work.Push(x);
                }
                Type(m.ContainingType);
                // (what a virtual call may run, and where an override's contract comes from)
                if (IsOverridable(m))
                {
                    foreach (var o in engine.Fields.Overrides(m))
                    {
                        Method(o);
                    }
                }
                Method(m.OverriddenMethod);
                foreach (var i in Implementations.MembersOf(m, engine.Compilation))
                {
                    Method(i);
                }
            }
            void Symbol(ISymbol s)
            {
                switch (s)
                {
                    case IMethodSymbol m:
                        Method(m);
                        break;
                    case IPropertySymbol p:
                        Method(p.GetMethod);
                        Method(p.SetMethod);
                        Type(p.Type);
                        break;
                    case IFieldSymbol f:
                        Type(f.ContainingType);
                        Type(f.Type);
                        break;
                    case ILocalSymbol l:
                        Type(l.Type);
                        break;
                    case IParameterSymbol p:
                        Type(p.Type);
                        break;
                    case ITypeSymbol t:
                        Type(t);
                        break;
                }
            }
            void Scan(SyntaxNode syntax, SemanticModel model)
            {
                foreach (var node in syntax.DescendantNodesAndSelf())
                {
                    var info = model.GetSymbolInfo(node);
                    Symbol(info.Symbol);
                    foreach (var c in info.CandidateSymbols)
                    {
                        Symbol(c);
                    }
                    if (node is ExpressionSyntax e)
                    {
                        var ti = model.GetTypeInfo(e);
                        Type(ti.Type);
                        Type(ti.ConvertedType);
                        Method(model.GetConversion(e).MethodSymbol);
                    }
                    if (model.GetDeclaredSymbol(node) is ISymbol d)
                    {
                        Symbol(d);
                    }
                }
            }
            void Type(ITypeSymbol t)
            {
                if (t == null || !types.Add(t.OriginalDefinition))
                {
                    return;
                }
                // (its contract class: the contracts of its abstract members)
                if (t is INamedTypeSymbol nt && engine.ContractClassOf(nt) is INamedTypeSymbol cc)
                {
                    foreach (var r in cc.DeclaringSyntaxReferences)
                    {
                        code.Push(r.GetSyntax());
                    }
                }
                foreach (var a in (t as INamedTypeSymbol)?.TypeArguments ?? System.Collections.Immutable.ImmutableArray<ITypeSymbol>.Empty)
                {
                    Type(a);
                }
                if (t is IArrayTypeSymbol at)
                {
                    Type(at.ElementType);
                }
                Type(t.BaseType);
                foreach (var i in t.AllInterfaces)
                {
                    Type(i);
                }
                Type(t.ContainingType);
                foreach (var x in byType.TryGetValue(t.OriginalDefinition, out var xs) ? xs : new List<(IMethodSymbol method, Contract contract, SyntaxNode decl, MethodResult result)>())
                {
                    var m = x.method;
                    if (SpecSymbols.IsInvariant(m) || m.MethodKind is MethodKind.UserDefinedOperator or MethodKind.Conversion or MethodKind.Constructor or MethodKind.StaticConstructor ||
                        m.Name is "GetEnumerator" or "MoveNext" or "get_Current" or "Dispose" or "DisposeAsync" or "Deconstruct" or "GetAwaiter" or "GetResult" or "get_IsCompleted" or "Add" ||
                        m.AssociatedSymbol != null && SpecSymbols.IsInvariant(m.AssociatedSymbol))
                    {
                        work.Push(x);
                    }
                }
            }
            // (a save proves the invariants of any entity of its context's, which no code need name)
            foreach (var inv in engine.Ef?.Entities.Where(e => Boogie.KernelTypes.HasTrustedInvariant(e.Type)).SelectMany(e => DataTypes.Invariants(e.Type)) ?? Enumerable.Empty<IMethodSymbol>())
            {
                Method(inv);
            }
            while (work.Count > 0 || code.Count > 0)
            {
                // (the code, contracts and contract classes reached: what they name)
                if (code.Count > 0)
                {
                    var c = code.Pop();
                    // (of any tree of the program: a referenced project's contract class names its project's functions)
                    if (scanned.Add(c) && compilation.HoldsTree(c.SyntaxTree))
                    {
                        Scan(c, compilation.ModelOf(c.SyntaxTree));
                    }
                    continue;
                }
                var x = work.Pop();
                if (!reached.Add(x.decl))
                {
                    continue;
                }
                Method(x.method);
                // (a referenced project's method is called by its contract: what its specifications name is reached,
                // not what its body calls; a [Pure] one's body is its definition, read as the project's own is)
                if (engine.Verifies(x.decl.SyntaxTree) || x.contract == null || x.contract.IsPure)
                {
                    code.Push(x.decl);
                }
                else
                {
                    foreach (var spec in x.contract.Requires.Concat(x.contract.Ensures.Select(e => e.Expr)).Concat(x.contract.ThrowEnsures.Select(e => e.condition))
                                 .Concat(x.contract.Decreases ?? new IOperation[0]).Append(x.contract.Modifies).Append(x.contract.Reads).Where(o => o?.Syntax != null))
                    {
                        code.Push(spec.Syntax);
                    }
                }
                if (x.contract?.Declaration != null && x.contract.Declaration != x.decl)
                {
                    code.Push(x.contract.Declaration);
                }
                // (its lambdas and local functions: units of their own)
                foreach (var y in held.Where(y => y.decl != x.decl && y.decl.SyntaxTree == x.decl.SyntaxTree && x.decl.Span.Contains(y.decl.Span)))
                {
                    work.Push(y);
                }
            }
            if (Environment.GetEnvironmentVariable("CSVERIFY_TRACE") == "2")
            {
                Trace("--only reaches: " + string.Join(", ", held.Where(x => reached.Contains(x.decl)).Select(x => x.method.ContainingType?.Name + "." + x.method.Name)));
            }
            return held.Where(x => reached.Contains(x.decl)).ToList();
        }

        /// <summary>
        /// A method --only leaves out, for its callers: the procedure of its contract alone, or a [Pure] one's function (its
        /// body is what its callers know of it); neither verified nor reported.
        /// </summary>
        private static void Unselected(IMethodSymbol method, Contract contract, SyntaxNode decl, List<(IMethodSymbol, Contract, SyntaxNode, MethodResult)> forBoogie)
        {
            var pure = contract.IsPure && Boogie.BoogieTranslator.Candidate(method, contract);
            if (pure || Boogie.BoogieTranslator.Candidate(method, contract, asContract: true))
            {
                forBoogie.Add((method, contract, decl, new MethodResult { Name = null, Unselected = !pure }));
            }
        }

        /// <summary>
        /// A method Boogie doesn't verify (its body isn't translated, or Boogie couldn't decide it): what's checked from
        /// the syntax and the declarations, and CSV1902 saying why.
        /// </summary>
        private static void NotVerified(Engine engine, Contract contract, MethodResult mr, Location at, ControlFlowGraph nested, string reason)
        {
            mr.Clear();
            var staticResult = new MethodResult();
            try
            {
                new StaticChecks(engine, contract, staticResult) { NestedGraph = nested }.Run();
            }
            catch (Exception e)
            {
                Trace($"internal error: {mr.Name}: {e}");
                staticResult.AddDiagnostic(new VerificationDiagnostic("CSV1999", true, "internal verifier error: " + e.Message, at.GetLineSpan()));
            }
            mr.AddDiagnostics(staticResult.Diagnostics);
            NotVerifiedDiagnostic(engine, mr, reason, at);
            Trace($"not verified: {mr.Name}: {reason}");
        }

        /// <summary>CSV1902, saying why: an error, but within a check profile, which proves what it can and counts the rest.</summary>
        private static void NotVerifiedDiagnostic(Engine engine, MethodResult mr, string reason, Location at)
        {
            mr.NotVerified = true;
            mr.AddDiagnostic(new VerificationDiagnostic("CSV1902", engine.Options.CheckKinds == null, $"'{mr.Name}' is not verified: {reason}", at.GetLineSpan()));
        }

        private static void AddAnalyzerErrors(Compilation compilation, List<SyntaxTree> userTrees,
            List<(SyntaxNode decl, MethodResult result)> declarations, VerificationResult result, VerifierOptions options)
        {
            var analyzers = System.Collections.Immutable.ImmutableArray.Create<Microsoft.CodeAnalysis.Diagnostics.DiagnosticAnalyzer>(
                new LinearityAnalyzer(), new GhostAnalyzer(), new PurityAnalyzer(), new DisposalAnalyzer(), new TaintAnalyzer(), new ArrayVarianceAnalyzer());
            var diagnostics = compilation.WithAnalyzers(analyzers).GetAnalyzerDiagnosticsAsync().GetAwaiter().GetResult();
            foreach (var d in diagnostics.Where(d => d.Severity == DiagnosticSeverity.Error && userTrees.Contains(d.Location.SourceTree) && options.Checked(d.Id)))
            {
                var vd = new VerificationDiagnostic(d.Id, true, d.GetMessage(), d.Location.GetLineSpan());
                var owner = declarations.FirstOrDefault(x => x.decl.SyntaxTree == d.Location.SourceTree && x.decl.FullSpan.Contains(d.Location.SourceSpan));
                if (owner.result != null)
                {
                    // (a method with an analyzer error isn't verified: that it isn't translated isn't news, CSV1902 goes)
                    owner.result.RemoveDiagnostics(x => x.Id == "CSV1902");
                    owner.result.AddDiagnostic(vd);
                }
                else
                {
                    result.AddAnalyzerError(vd);
                }
            }
        }

        // Syntax trees and metadata are immutable: one copy serves every verification in the process (a test run
        // verifies hundreds of programs at once; a copy each held gigabytes).
        private static readonly System.Collections.Concurrent.ConcurrentDictionary<string, IReadOnlyList<SyntaxTree>> _specTrees =
            new System.Collections.Concurrent.ConcurrentDictionary<string, IReadOnlyList<SyntaxTree>>();
        private static readonly Lazy<IReadOnlyList<MetadataReference>> _framework =
            new Lazy<IReadOnlyList<MetadataReference>>(() => LoadFrameworkReferences().ToList());

        /// <summary>
        /// The Spec library's sources (and EF Core's model, with EF Core; Identity's, with its EF Core stores), parsed
        /// once per set of preprocessor symbols.
        /// </summary>
        private static IReadOnlyList<SyntaxTree> SpecTrees(CSharpParseOptions parse, bool efCore, bool identity) =>
            _specTrees.GetOrAdd(parse.LanguageVersion + "|" + efCore + "|" + identity + "|" + string.Join(",", parse.PreprocessorSymbolNames.OrderBy(x => x)),
                _ => SpecSources(efCore, identity).Select(s => CSharpSyntaxTree.ParseText(s.text, parse, s.name)).ToList());

        internal static IEnumerable<(string name, string text)> SpecSources(bool efCore = false, bool identity = false)
        {
            var asm = typeof(Engine).Assembly;
            foreach (var name in asm.GetManifestResourceNames().Where(n => (n.StartsWith("CsVerify.Spec.") || efCore && n.StartsWith("CsVerify.Ef.") ||
                                                                             efCore && identity && n.StartsWith("CsVerify.EfIdentity.")) && n.EndsWith(".cs")))
            {
                using var reader = new StreamReader(asm.GetManifestResourceStream(name));
                var prefix = new[] { "CsVerify.EfIdentity.", "CsVerify.Ef.", "CsVerify.Spec." }.First(name.StartsWith);
                yield return ("<" + prefix.TrimEnd('.') + ">/" + name.Substring(prefix.Length), reader.ReadToEnd());
            }
        }

        /// <summary>Does the program reference ASP.NET Core Identity's EF Core stores (so Identity's model is compiled in)?</summary>
        private static bool ReferencesIdentity(IEnumerable<MetadataReference> references) =>
            references.OfType<PortableExecutableReference>().Any(r => Path.GetFileName(r.FilePath ?? "") == "Microsoft.AspNetCore.Identity.EntityFrameworkCore.dll");

        /// <summary>Does the program reference Entity Framework Core (so its model is compiled in)?</summary>
        private static bool ReferencesEfCore(IEnumerable<MetadataReference> references) =>
            references.OfType<PortableExecutableReference>().Any(r => Path.GetFileName(r.FilePath ?? "") == "Microsoft.EntityFrameworkCore.dll");

        /// <summary>
        /// The program's compilations: the Spec library's, each referenced project's (--project-reference) with its own
        /// sources, nullable context and source generators, and the program's. Each references the projects it references
        /// as compilations (CompilationReference) in place of their assemblies, as the IDE's workspace does, and the Spec
        /// library's. They share one set of references (ReferenceSet), and the program's has its projects' too, so that a
        /// symbol is the same seen from each.
        /// </summary>
        private sealed class ProgramCompilations
        {
            private readonly VerifierOptions _options;
            private readonly Dictionary<string, ProjectReference> _projects;
            private readonly Dictionary<string, CSharpCompilation> _compiled = new Dictionary<string, CSharpCompilation>();
            private readonly ReferenceSet _set;
            private readonly Dictionary<string, System.Reflection.AssemblyName> _names = new Dictionary<string, System.Reflection.AssemblyName>(StringComparer.OrdinalIgnoreCase);
            private readonly HashSet<string> _compiling = new HashSet<string>();

            public readonly List<string> Warnings = new List<string>();

            /// <summary>The referenced projects' sources (and what their generators add).</summary>
            public IEnumerable<SyntaxTree> ProjectTrees => _compiled.Values.SelectMany(c => c.SyntaxTrees);

            public ProgramCompilations(VerifierOptions options, CSharpParseOptions parse)
            {
                _options = options;
                _projects = options.ProjectReferences.GroupBy(p => p.AssemblyName).ToDictionary(g => g.Key, g => g.First());
                // (one file per assembly, as the build resolves them: the program's, else the highest version a project references)
                var unified = new Dictionary<string, string>(StringComparer.OrdinalIgnoreCase);
                foreach (var f in Files(options.References))
                {
                    unified.TryAdd(NameOf(f), f);
                }
                var programs = new HashSet<string>(unified.Keys, StringComparer.OrdinalIgnoreCase);
                foreach (var f in Files(options.ProjectReferences.SelectMany(p => p.References)))
                {
                    var name = NameOf(f);
                    if (!programs.Contains(name) && (!unified.TryGetValue(name, out var other) || VersionOf(f) > VersionOf(other)))
                    {
                        unified[name] = f;
                    }
                }
                _set = ReferenceSet.For(unified.Where(u => !_projects.ContainsKey(u.Key)).Select(u => u.Value), parse, options.Nullable);
            }

            public CSharpCompilation Compile(string assembly, IEnumerable<SyntaxTree> trees, CSharpParseOptions parse, IEnumerable<string> references, NullableContextOptions nullable,
                IReadOnlyList<string> analyzers, IReadOnlyList<string> configs, out List<SyntaxTree> added)
            {
                // (every compilation of the program binds the same references, the program's: a project bound to others
                // than a compilation that references it would be retargeted, and its types two types)
                var refs = _set.Framework.Concat(_set.Files).ToList();
                var projects = assembly == _options.AssemblyName ? _projects.Values.Where(p => p.AssemblyName != assembly) : ProjectsOf(references);
                refs.AddRange(projects.Select(p => Project(p).ToMetadataReference()));
                refs.Add(_set.Spec);
                refs.AddRange(_set.Contracts);
                var compilation = CSharpCompilation.Create(assembly, trees, refs,
                    new CSharpCompilationOptions(OutputOf(trees), allowUnsafe: true, nullableContextOptions: nullable));
                added = new List<SyntaxTree>();
                if (analyzers.Count > 0)
                {
                    (compilation, added) = Generators.Run(compilation, parse, analyzers, configs, Warnings);
                }
                return compilation;
            }

            private CSharpCompilation Project(ProjectReference p)
            {
                if (_compiled.TryGetValue(p.AssemblyName, out var done))
                {
                    return done;
                }
                if (!_compiling.Add(p.AssemblyName))
                {
                    throw new ArgumentException("project references in a cycle: " + p.AssemblyName);
                }
                var parse = PreprocessorSymbols.Parse(p.Defines);
                var trees = p.Sources.Where(System.IO.File.Exists).Select(f => CSharpSyntaxTree.ParseText(System.IO.File.ReadAllText(f), parse, f)).ToList();
                var c = Compile(p.AssemblyName, trees, parse, p.References, p.Nullable, p.Analyzers, p.AnalyzerConfigs, out _);
                _compiling.Remove(p.AssemblyName);
                return _compiled[p.AssemblyName] = c;
            }

            /// <summary>
            /// The compilations of the program that see a project (or the Spec library) as another assembly than its own
            /// compilation is: Roslyn retargets a referenced compilation whose references bind to other symbols, and its
            /// types are then two types.
            /// </summary>
            public IEnumerable<string> Retargeted(CSharpCompilation program)
            {
                var own = _compiled.Values.Select(c => c.Assembly).Append(((CompilationReference)_set.Spec).Compilation.Assembly)
                    .ToDictionary(a => a.Name, a => (IAssemblySymbol)a);
                foreach (var c in _compiled.Values.Append(program))
                {
                    foreach (var a in c.SourceModule.ReferencedAssemblySymbols)
                    {
                        if (own.TryGetValue(a.Name, out var o) && !SymbolEqualityComparer.Default.Equals(a, o))
                        {
                            yield return c.AssemblyName + "'s compilation binds " + a.Name + " to other references than its own: its types are two types to the verifier";
                        }
                    }
                }
            }

            /// <summary>The projects a project references, and those they reference, whose symbols theirs name.</summary>
            private IEnumerable<ProjectReference> ProjectsOf(IEnumerable<string> references)
            {
                var seen = new HashSet<string>(StringComparer.Ordinal);
                var work = new Stack<string>(references.Select(NameOf).Where(_projects.ContainsKey));
                while (work.Count > 0)
                {
                    var name = work.Pop();
                    if (seen.Add(name))
                    {
                        yield return _projects[name];
                        foreach (var r in _projects[name].References.Select(NameOf).Where(_projects.ContainsKey))
                        {
                            work.Push(r);
                        }
                    }
                }
            }

            /// <summary>A project's reference files but the shared framework's, which the verifier has a copy of.</summary>
            private static IEnumerable<string> Files(IEnumerable<string> references) => references.Where(f => FrameworkFile(f) == null);

            // (a reference assembly of the framework's, from a project's references, would make its types ambiguous)
            private static string FrameworkFile(string f) => _frameworkFiles.Value.Contains(Path.GetFileName(f)) ? f : null;

            /// <summary>The assembly a reference file is (the project it is the output of, where it is one).</summary>
            private string NameOf(string path) => AssemblyOf(path).Name;

            private Version VersionOf(string path) => AssemblyOf(path).Version ?? new Version();

            private System.Reflection.AssemblyName AssemblyOf(string path)
            {
                if (!_names.TryGetValue(path, out var name))
                {
                    try
                    {
                        name = System.Reflection.AssemblyName.GetAssemblyName(path);
                    }
                    catch (Exception e) when (e is IOException || e is BadImageFormatException || e is UnauthorizedAccessException)
                    {
                        name = new System.Reflection.AssemblyName(Path.GetFileNameWithoutExtension(path));
                    }
                    _names[path] = name;
                }
                return name;
            }
        }

        /// <summary>
        /// One program's references: the shared framework's and its files', each of its own metadata, and the Spec library
        /// compiled against them. Roslyn reuses an assembly's symbols where its metadata is the
        /// same object and retargets a referenced compilation whose references are bound to others: with a set of their
        /// own, the compilations of a program bind each assembly to the same symbols, whatever other programs (a parallel
        /// test's) are compiled meanwhile. Sets are kept by what they are made of, and a program of the same references
        /// reuses one (and its Spec library).
        /// </summary>
        private sealed class ReferenceSet
        {
            private static readonly System.Collections.Concurrent.ConcurrentDictionary<string, Lazy<ReferenceSet>> _sets =
                new System.Collections.Concurrent.ConcurrentDictionary<string, Lazy<ReferenceSet>>();

            public readonly IReadOnlyList<MetadataReference> Framework;
            public readonly MetadataReference Spec;
            public readonly IReadOnlyList<MetadataReference> Files;
            /// <summary>The spec assemblies among the files, each compiled from the source it carries.</summary>
            public readonly IReadOnlyList<MetadataReference> Contracts;

            private ReferenceSet(IReadOnlyList<string> files, CSharpParseOptions parse, NullableContextOptions nullable)
            {
                Framework = FrameworkReferences().OfType<PortableExecutableReference>().Select(r => Own(r.FilePath)).ToList();
                var contracts = files.Select(f => (file: f, read: SpecAssembly.Read(f))).Where(x => x.read != null).ToList();
                Files = files.Except(contracts.Select(x => x.file)).Select(Own).ToList();
                var all = Framework.Concat(Files).ToList();
                Spec = CSharpCompilation.Create("CsVerify.Spec", SpecTrees(parse, ReferencesEfCore(all), ReferencesIdentity(all)), all,
                    new CSharpCompilationOptions(OutputKind.DynamicallyLinkedLibrary, allowUnsafe: true, nullableContextOptions: nullable)).ToMetadataReference();
                // (a library that isn't referenced, or that the program's build describes as a project: its contracts are
                // of no use, or its own)
                var names = files.Select(f => Path.GetFileNameWithoutExtension(f)).ToHashSet(StringComparer.OrdinalIgnoreCase);
                Contracts = contracts.Where(x => names.Contains(x.read.Value.library))
                    .Select(x => (MetadataReference)SpecAssembly.Compile(x.read.Value.library, x.read.Value.source, all.Append(Spec)).ToMetadataReference()).ToList();
            }

            private static MetadataReference Own(string path) => MetadataReference.CreateFromFile(path);

            public static ReferenceSet For(IEnumerable<string> files, CSharpParseOptions parse, NullableContextOptions nullable)
            {
                var list = files.Distinct(StringComparer.OrdinalIgnoreCase).OrderBy(f => f, StringComparer.OrdinalIgnoreCase).ToList();
                var key = nullable + "|" + string.Join(",", parse.PreprocessorSymbolNames.OrderBy(x => x)) + "|" + string.Join("|", list);
                // (a few at a time: those of a run's temporary files would pile up)
                if (_sets.Count > 16)
                {
                    _sets.Clear();
                }
                return _sets.GetOrAdd(key, _ => new Lazy<ReferenceSet>(() => new ReferenceSet(list, parse, nullable))).Value;
            }
        }

        private static readonly Lazy<HashSet<string>> _frameworkFiles = new Lazy<HashSet<string>>(() =>
            new HashSet<string>(FrameworkReferences().OfType<PortableExecutableReference>().Select(r => Path.GetFileName(r.FilePath ?? "")), StringComparer.OrdinalIgnoreCase));

        public static IEnumerable<MetadataReference> FrameworkReferences() => _framework.Value;

        private static IEnumerable<MetadataReference> LoadFrameworkReferences()
        {
            var frameworkDir = Path.GetDirectoryName(typeof(object).Assembly.Location);
            var tpa = ((string)AppContext.GetData("TRUSTED_PLATFORM_ASSEMBLIES") ?? "").Split(Path.PathSeparator);
            foreach (var path in tpa.Where(p => Path.GetDirectoryName(p) == frameworkDir && p.EndsWith(".dll")))
            {
                yield return MetadataReference.CreateFromFile(path);
            }
        }
    }
}
