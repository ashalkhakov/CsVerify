using System.Collections.Concurrent;
using System.Collections.Generic;
using System.Collections.Immutable;
using System.Linq;
using Microsoft.CodeAnalysis;
using Microsoft.CodeAnalysis.Diagnostics;
using Microsoft.CodeAnalysis.Operations;

namespace CsVerify.Analyzers
{
    /// <summary>
    /// Array covariance (CSV0040). C# lets a string[] be used as an object[], and the runtime checks each store: one of
    /// a value that isn't a string throws ArrayTypeMismatchException. So an expression of type T[] holds an array made
    /// as a T[], unless a conversion on the way says otherwise: from an array of another element type, or from a type
    /// that doesn't say which (object). Such a view of an array may be read, kept in a local, and handed to a method
    /// that only reads it. It may not be written through, and may not go where its type is all that is known of it: a
    /// field, a result, an element, a method that may write it or keep it. So every other array of type T[] takes any T.
    /// (An IList&lt;T&gt; may be an array too, and is held to the same.)
    /// </summary>
    [DiagnosticAnalyzer(LanguageNames.CSharp)]
    public sealed class ArrayVarianceAnalyzer : DiagnosticAnalyzer
    {
        public override ImmutableArray<DiagnosticDescriptor> SupportedDiagnostics => ImmutableArray.Create(Descriptors.ArrayVariance);

        public override void Initialize(AnalysisContext context)
        {
            context.ConfigureGeneratedCodeAnalysis(GeneratedCodeAnalysisFlags.None);
            context.EnableConcurrentExecution();
            context.RegisterCompilationStartAction(start =>
            {
                var views = new Views(start.Compilation);
                start.RegisterOperationBlockAction(c =>
                {
                    foreach (var block in c.OperationBlocks)
                    {
                        foreach (var (at, why) in views.Misused(Root(block), null))
                        {
                            // (a member's blocks have one root: each use is one block's)
                            if (block.Syntax.Span.Contains(at.Span))
                            {
                                c.ReportDiagnostic(Diagnostic.Create(Descriptors.ArrayVariance, at.GetLocation(), why));
                            }
                        }
                    }
                });
                start.RegisterSymbolAction(c =>
                {
                    var m = (IMethodSymbol)c.Symbol;
                    if (m.OverriddenMethod is IMethodSymbol based && Differ(m.ReturnType, based.ReturnType))
                    {
                        c.ReportDiagnostic(Diagnostic.Create(Descriptors.ArrayVariance, m.Locations.FirstOrDefault(),
                            $"'{m.Name}' gives a {Show(m.ReturnType)} where the member it overrides gives a {Show(based.ReturnType)}"));
                    }
                }, SymbolKind.Method);
            });
        }

        private static IOperation Root(IOperation op)
        {
            while (op.Parent != null)
            {
                op = op.Parent;
            }
            return op;
        }

        private static string Show(ITypeSymbol t) => t.ToDisplayString(SymbolDisplayFormat.MinimallyQualifiedFormat);

        private static bool Same(ISymbol a, ISymbol b) => SymbolEqualityComparer.Default.Equals(a, b);

        /// <summary>The element type of an array, or of what may be one and be written through; null of any other type.</summary>
        private static ITypeSymbol Element(ITypeSymbol t) => t switch
        {
            IArrayTypeSymbol a => a.ElementType,
            INamedTypeSymbol { OriginalDefinition.SpecialType: SpecialType.System_Collections_Generic_IList_T } list => list.TypeArguments[0],
            _ => null,
        };

        /// <summary>May an array whose elements are of this type have been made of another? (Not one of values, nor of a sealed class: each is of that type alone.)</summary>
        private static bool Varies(ITypeSymbol element) => element switch
        {
            null => false,
            IArrayTypeSymbol a => Varies(a.ElementType),
            ITypeParameterSymbol p => !p.HasValueTypeConstraint,
            _ => element.IsReferenceType && (!element.IsSealed || element.TypeKind == TypeKind.Delegate && element is INamedTypeSymbol { IsGenericType: true }),
        };

        private static bool IsView(ITypeSymbol t) => Varies(Element(t));

        /// <summary>Is it a part of an array, whose elements may be written through it?</summary>
        private static bool WritesThrough(ITypeSymbol t) => t is INamedTypeSymbol { Name: "Span" or "Memory" or "ArraySegment", Arity: 1, ContainingNamespace: { Name: "System", ContainingNamespace.IsGlobalNamespace: true } };

        /// <summary>Two types of which one says of an array in it what the other doesn't.</summary>
        private static bool Differ(ITypeSymbol a, ITypeSymbol b) => !Same(a, b) && (Mentions(a) || Mentions(b)) && a.SpecialType != SpecialType.System_Void && b.SpecialType != SpecialType.System_Void;

        private static bool Mentions(ITypeSymbol t) => IsView(t) || t is INamedTypeSymbol n && n.TypeArguments.Any(Mentions);

        /// <summary>The views of arrays in a program, by where they are made and where they go.</summary>
        private sealed class Views
        {
            private readonly Compilation _compilation;
            private readonly ConcurrentDictionary<IParameterSymbol, bool> _read = new ConcurrentDictionary<IParameterSymbol, bool>(SymbolEqualityComparer.Default);
            private readonly INamedTypeSymbol _array;

            public Views(Compilation compilation)
            {
                _compilation = compilation;
                _array = compilation.GetSpecialType(SpecialType.System_Array);
            }

            /// <summary>Each place in some code where a view of an array is used as only an array of its own type may be.</summary>
            /// <param name="root">The code.</param>
            /// <param name="given">A parameter of it that is given such a view.</param>
            /// <param name="assumed">The parameters being looked at: taken to be only read, until found otherwise.</param>
            public List<(SyntaxNode at, string why)> Misused(IOperation root, IParameterSymbol given, HashSet<ISymbol> assumed = null)
            {
                var found = new List<(SyntaxNode, string)>();
                var all = root.DescendantsAndSelf().ToList();
                if (given == null && !all.Any(o => o is IConversionOperation or ICoalesceOperation or IPatternOperation or IDelegateCreationOperation or IInvocationOperation or IDeconstructionAssignmentOperation))
                {
                    return found;
                }
                assumed ??= new HashSet<ISymbol>(SymbolEqualityComparer.Default);
                // (the variables that may hold one)
                var variables = new HashSet<ISymbol>(SymbolEqualityComparer.Default);
                if (given != null)
                {
                    variables.Add(given);
                }
                for (int before = -1; before != variables.Count;)
                {
                    before = variables.Count;
                    foreach (var o in all)
                    {
                        switch (o)
                        {
                            case IVariableDeclaratorOperation { Symbol: var local } d when ((d.Initializer ?? (d.Parent as IVariableDeclarationOperation)?.Initializer)?.Value) is { } value && Is(value, variables):
                                variables.Add(local);
                                break;
                            case IAssignmentOperation a when Variable(a.Target) is ISymbol target && Is(a.Value, variables):
                                variables.Add(target);
                                break;
                            case IDeclarationPatternOperation { DeclaredSymbol: { } bound } p when IsView(p.NarrowedType) && !Same(p.InputType, p.NarrowedType):
                                variables.Add(bound);
                                break;
                            case IRecursivePatternOperation { DeclaredSymbol: { } bound } p when IsView(p.NarrowedType) && !Same(p.InputType, p.NarrowedType):
                                variables.Add(bound);
                                break;
                            case IForEachLoopOperation { LoopControlVariable: IVariableDeclaratorOperation { Symbol: var each } } loop when IsView(each.Type) && Is(Unconverted(loop.Collection), variables):
                                variables.Add(each);
                                break;
                        }
                    }
                }
                foreach (var o in all)
                {
                    if (o is IConversionOperation { OperatorMethod: null, Conversion.IsIdentity: false } c && !IsView(c.Type) && Mentions(c.Type) && c.Operand.Type != null && !Has(c.Operand.Type, c.Type))
                    {
                        found.Add((o.Syntax, $"'{o.Syntax}' takes a {Show(c.Operand.Type)} for a {Show(c.Type)}, whose arrays may not be the ones it says"));
                    }
                    else if (o is IDelegateCreationOperation { Target: IMethodReferenceOperation { Method: var m }, Type: INamedTypeSymbol { DelegateInvokeMethod: { } invoke } } &&
                             (Differ(m.ReturnType, invoke.ReturnType) || m.Parameters.Length == invoke.Parameters.Length && m.Parameters.Zip(invoke.Parameters, (x, y) => Differ(x.Type, y.Type)).Any(x => x)))
                    {
                        found.Add((o.Syntax, $"'{o.Syntax}' takes or gives arrays of other element types than {Show(o.Type)} says"));
                    }
                    // (a tuple taken apart: each part converted, no conversion written)
                    else if (o is IDeconstructionAssignmentOperation { Target.Type: INamedTypeSymbol { IsTupleType: true } parts, Value.Type: INamedTypeSymbol { IsTupleType: true } tuple } &&
                             parts.TupleElements.Zip(tuple.TupleElements, (x, y) => Differ(x.Type, y.Type)).Any(x => x))
                    {
                        found.Add((o.Syntax, $"'{o.Syntax}' takes a {Show(tuple)} for a {Show(parts)}, whose arrays may not be the ones it says"));
                    }
                    else if (o is IInvocationOperation call && CopiesAcross(call, variables))
                    {
                        found.Add((o.Syntax, $"'{o.Syntax}' copies between arrays of different element types: an element might not be one of the array it is stored in"));
                    }
                    else if (Is(o, variables) && Misuse(o, variables, assumed) is string why)
                    {
                        found.Add((o.Syntax, why));
                    }
                }
                return found;
            }

            private static ISymbol Variable(IOperation o) => o switch
            {
                ILocalReferenceOperation l => l.Local,
                IParameterReferenceOperation { Parameter: { RefKind: RefKind.None } p } => p,
                IDeclarationExpressionOperation d => Variable(d.Expression),
                _ => null,
            };

            private static IOperation Unconverted(IOperation o)
            {
                while (o is IConversionOperation { OperatorMethod: null } c)
                {
                    o = c.Operand;
                }
                return o;
            }

            /// <summary>Is a type, or one it derives from or implements, this one?</summary>
            private static bool Has(ITypeSymbol t, ITypeSymbol sought)
            {
                for (var b = t; b != null; b = b.BaseType)
                {
                    if (Same(b, sought))
                    {
                        return true;
                    }
                }
                return t.AllInterfaces.Any(i => Same(i, sought)) || t is IArrayTypeSymbol a && sought is INamedTypeSymbol { TypeArguments: { Length: 1 } of } && Same(a.ElementType, of[0]);
            }

            /// <summary>May an expression's value be an array made with elements of another type than the expression's says?</summary>
            private static bool Is(IOperation o, HashSet<ISymbol> variables)
            {
                if (!IsView(o.Type))
                {
                    return false;
                }
                switch (o)
                {
                    case IConversionOperation { OperatorMethod: null } c:
                        return c.Operand.Type != null && (Element(c.Operand.Type) is { } from && Same(from, Element(c.Type)) ? Is(c.Operand, variables) : MayBeOther(c, variables));
                    case ILocalReferenceOperation or IParameterReferenceOperation:
                        return Variable(o) is ISymbol v && variables.Contains(v);
                    case IParenthesizedOperation p:
                        return Is(p.Operand, variables);
                    case IConditionalOperation choice:
                        return Is(choice.WhenTrue, variables) || choice.WhenFalse != null && Is(choice.WhenFalse, variables);
                    case ICoalesceOperation or:
                        return !Same(Element(or.Value.Type), Element(or.Type)) || Is(or.Value, variables) || Is(or.WhenNull, variables);
                    case ISwitchExpressionOperation s:
                        return s.Arms.Any(a => Is(a.Value, variables));
                    case IAssignmentOperation a:
                        return Is(a.Value, variables);
                    // (an array of arrays: its elements may be such too)
                    case IArrayElementReferenceOperation e:
                        return Is(e.ArrayReference, variables);
                    case IPropertyReferenceOperation { Property.IsIndexer: true, Instance: { } list }:
                        return Is(list, variables);
                    case IConditionalAccessInstanceOperation:
                        for (var up = o.Parent; up != null; up = up.Parent)
                        {
                            if (up is IConditionalAccessOperation access)
                            {
                                return Is(access.Operation, variables);
                            }
                        }
                        return false;
                    default:
                        return false;
                }
            }

            /// <summary>A conversion to an array's type from one that isn't: does the type converted from leave open what the array was made as?</summary>
            private static bool MayBeOther(IConversionOperation c, HashSet<ISymbol> variables)
            {
                if (c.Operand.ConstantValue.HasValue || c.Operand.Type is INamedTypeSymbol { TypeKind: TypeKind.Class or TypeKind.Struct, SpecialType: not (SpecialType.System_Object or SpecialType.System_Array) })
                {
                    return false;
                }
                // ((T[])a.Clone(): of what a is)
                return !(Unconverted(c.Operand) is IInvocationOperation { TargetMethod: { Name: "Clone", ContainingType.SpecialType: SpecialType.System_Array }, Instance: { } cloned } &&
                         Same(Unconverted(cloned).Type, c.Type) && !Is(Unconverted(cloned), variables));
            }

            /// <summary>What is wrong with where a view of an array goes; null if it is only read there.</summary>
            private string Misuse(IOperation o, HashSet<ISymbol> variables, HashSet<ISymbol> assumed)
            {
                string Stored(string where) => $"'{o.Syntax}' may be an array made with another element type than {Show(o.Type)}'s: {where}";
                var p = o.Parent;
                switch (p)
                {
                    // (its value is this one's: looked at there)
                    case IOperation when p != null && Is(p, variables) && !(p is IArrayElementReferenceOperation or IPropertyReferenceOperation) && !(p is IAssignmentOperation set && set.Target == o):
                        return p is IAssignmentOperation into && Variable(into.Target) == null ? Stored("what it is stored in is taken to hold only its own") : null;
                    case null or IExpressionStatementOperation or IVariableInitializerOperation or IIsTypeOperation or IIsPatternOperation or IBinaryOperation or INameOfOperation or
                         IInterpolationOperation or IConditionalAccessOperation or IForEachLoopOperation or IUsingOperation or ISwitchOperation or IParenthesizedOperation or ICoalesceOperation or
                         ISwitchExpressionOperation or IDiscardOperation or IDeclarationExpressionOperation:
                        return p is IVariableInitializerOperation { Parent: IVariableDeclaratorOperation { Symbol.IsRef: true } } ? Stored("it might be written through") : null;
                    case IAssignmentOperation a:
                        return a.Target == o || Variable(a.Target) != null || a.Target is IDiscardOperation ? null : Stored("what it is stored in is taken to hold only its own");
                    // (as an object, or a sequence only read; and what is made of it by a library's conversion, a read-only span or not)
                    case IConversionOperation c:
                        return (c.OperatorMethod == null ? !WritesThrough(c.Type) : c.Type?.Name is "ReadOnlySpan" or "ReadOnlyMemory") ? null : Stored($"a {Show(c.Type)} of it may not be made");
                    case IArrayElementReferenceOperation e when e.ArrayReference == o:
                        return Written(e) ? Stored($"storing in '{e.Syntax}' might throw ArrayTypeMismatchException") : null;
                    case IPropertyReferenceOperation r when r.Instance == o:
                        return Written(r) ? Stored($"storing in '{r.Syntax}' might throw ArrayTypeMismatchException") : null;
                    case IMemberReferenceOperation r when r.Instance == o:
                        return null;
                    case IInvocationOperation call when call.Instance == o:
                        return Supplies(call.TargetMethod, null) ? Stored($"'{call.TargetMethod.Name}' might store in it") : null;
                    case IArgumentOperation { Parameter: { } to } given:
                        return OnlyRead(to, assumed) ? null : Stored($"'{(to.ContainingSymbol as IMethodSymbol)?.Name ?? to.ContainingSymbol?.Name}' may write it or keep it");
                }
                return p.Kind.ToString() == "Spread" ? null : Stored("where it goes, it is taken to be one of its own");
            }

            /// <summary>Is an element written, or a reference to it taken? (Null may be stored in any.)</summary>
            private static bool Written(IOperation element)
            {
                var o = element;
                while (o.Parent is IParenthesizedOperation or ITupleOperation)
                {
                    o = o.Parent;
                }
                return o.Parent switch
                {
                    ISimpleAssignmentOperation { IsRef: false } a => a.Target == o && !(a.Value.ConstantValue is { HasValue: true, Value: null }),
                    IAssignmentOperation a => a.Target == o || a is ISimpleAssignmentOperation { IsRef: true },
                    IIncrementOrDecrementOperation => true,
                    IArgumentOperation { Parameter.RefKind: not RefKind.None } => true,
                    IVariableInitializerOperation { Parent: IVariableDeclaratorOperation { Symbol.IsRef: true } } => true,
                    IReturnOperation => element.Syntax.Parent is Microsoft.CodeAnalysis.CSharp.Syntax.RefExpressionSyntax,
                    IForEachLoopOperation each => each.LoopControlVariable == o,
                    _ => element.Syntax.Parent is Microsoft.CodeAnalysis.CSharp.Syntax.RefExpressionSyntax,
                };
            }

            /// <summary>Does a method only read the array a parameter is given: not write it, nor keep it, nor give it back?</summary>
            private bool OnlyRead(IParameterSymbol p, HashSet<ISymbol> assumed)
            {
                p = p.OriginalDefinition;
                if (!(p.ContainingSymbol is IMethodSymbol m) || p.RefKind != RefKind.None || m.MethodKind == MethodKind.DelegateInvoke)
                {
                    return false;
                }
                if (SpecSymbols.IsSpecClass(m.ContainingType))
                {
                    return true;
                }
                if (m.DeclaringSyntaxReferences.Length == 0)
                {
                    // (a library's: one that gives a list of values, params; or has no value to store in it, and nothing to keep it in)
                    return p.IsParams || m.MethodKind != MethodKind.Constructor && m.IsStatic && Element(p.Type) != null && !Supplies(m, p) && !Mentions(m.ReturnType) && !WritesThrough(m.ReturnType) && !m.ReturnsByRef;
                }
                // (a type parameter's value, which may be an array: not known there to be one)
                if (!IsView(p.Type))
                {
                    return false;
                }
                if (_read.TryGetValue(p, out var known))
                {
                    return known;
                }
                if (!assumed.Add(p))
                {
                    return true;
                }
                bool top = assumed.Count == 1, only = true;
                foreach (var body in Implementations(m))
                {
                    var given = body.Parameters[p.Ordinal];
                    var code = body.DeclaringSyntaxReferences.Select(r => r.GetSyntax()).ToList();
                    foreach (var syntax in code)
                    {
                        var operation = _compilation.ModelOf(syntax.SyntaxTree)?.GetOperation(syntax);
                        // (a primary constructor's parameter: any member's)
                        if (operation == null)
                        {
                            only &= body.IsAbstract || body.IsExtern;
                            continue;
                        }
                        only &= Misused(operation, given, assumed).Count == Misused(operation, null, assumed).Count;
                    }
                }
                // (found while another was assumed: known only once that one is)
                if (top || !only)
                {
                    _read[p] = only;
                }
                if (top)
                {
                    assumed.Clear();
                }
                return only;
            }

            /// <summary>The methods a call of one may run, of the program's.</summary>
            private IEnumerable<IMethodSymbol> Implementations(IMethodSymbol m)
            {
                if (!m.IsVirtual && !m.IsAbstract && !m.IsOverride)
                {
                    return new[] { m };
                }
                var all = _compilation.Assembly.GlobalNamespace.GetNamespaceMembers().SelectMany(Types).Concat(_compilation.Assembly.GlobalNamespace.GetTypeMembers().SelectMany(Nested));
                return all.SelectMany(t => m.ContainingType.TypeKind == TypeKind.Interface
                        ? t.AllInterfaces.Where(i => Same(i.OriginalDefinition, m.ContainingType.OriginalDefinition)).SelectMany(i => i.GetMembers(m.Name)).OfType<IMethodSymbol>()
                            .Where(x => Same(x.OriginalDefinition, m)).Select(x => t.FindImplementationForInterfaceMember(x)).OfType<IMethodSymbol>().Select(x => x.OriginalDefinition)
                        : t.GetMembers(m.Name).OfType<IMethodSymbol>().Where(x => Overrides(x, m)))
                    .Concat(new[] { m }).Distinct<IMethodSymbol>(SymbolEqualityComparer.Default);
            }

            private static bool Overrides(IMethodSymbol x, IMethodSymbol m)
            {
                for (var o = x.OverriddenMethod; o != null; o = o.OverriddenMethod)
                {
                    if (Same(o.OriginalDefinition, m))
                    {
                        return true;
                    }
                }
                return false;
            }

            private static IEnumerable<INamedTypeSymbol> Types(INamespaceSymbol n) => n.GetTypeMembers().SelectMany(Nested).Concat(n.GetNamespaceMembers().SelectMany(Types));

            private static IEnumerable<INamedTypeSymbol> Nested(INamedTypeSymbol t) => new[] { t }.Concat(t.GetTypeMembers().SelectMany(Nested));

            /// <summary>Is a library's method given, beside the array, anything it could store in it?</summary>
            private static bool Supplies(IMethodSymbol m, IParameterSymbol array) =>
                m.OriginalDefinition.Parameters.Any(x => !Same(x, array) && !(x.Type.IsValueType && !(x.Type is INamedTypeSymbol { IsGenericType: true })) &&
                                                        x.Type.TypeKind != TypeKind.Delegate && x.Type.SpecialType is not (SpecialType.System_String or SpecialType.System_Array));

            /// <summary>Does a library's method take two arrays as of any type (Array.Copy, CopyTo), which don't have elements of one type?</summary>
            private bool CopiesAcross(IInvocationOperation call, HashSet<ISymbol> variables)
            {
                if (call.TargetMethod.DeclaringSyntaxReferences.Length > 0)
                {
                    return false;
                }
                var arrays = call.Arguments.Where(a => Same(a.Parameter?.Type, _array)).Select(a => Unconverted(a.Value)).ToList();
                if (arrays.Count > 0 && call.Instance != null && (call.Instance.Type is IArrayTypeSymbol || Same(call.Instance.Type, _array)))
                {
                    arrays.Insert(0, Unconverted(call.Instance));
                }
                // (each element of the first one of the second's; each array made as its type says)
                return arrays.Count > 1 && !(arrays[0].Type is IArrayTypeSymbol from && arrays[1].Type is IArrayTypeSymbol to &&
                    (Same(from.ElementType, to.ElementType) || _compilation.ClassifyCommonConversion(from.ElementType, to.ElementType) is { Exists: true, IsImplicit: true }) &&
                    !Is(arrays[1], variables));
            }
        }
    }
}
