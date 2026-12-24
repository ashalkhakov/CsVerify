using System;
using System.Collections.Generic;
using System.Collections.Immutable;
using System.Linq;
using CsVerify.Analyzers;
using Microsoft.CodeAnalysis;
using Microsoft.CodeAnalysis.CSharp;
using Microsoft.CodeAnalysis.CSharp.Syntax;
using Microsoft.CodeAnalysis.Operations;

namespace CsVerify.Verifier
{
    internal sealed partial class SpecWriter
    {
        /// <summary>What the names of a clause stand for where it is written out: in a stub, or in the place of a call.</summary>
        private sealed record Env
        {
            /// <summary>The object <c>this</c> is; null where there is none.</summary>
            public string Self;
            /// <summary>What the object's fields are, of one being made, which nothing else can be said of (Self is null then).</summary>
            public Dictionary<ISymbol, string> Fields;
            public Dictionary<IParameterSymbol, string> Parameters;
            /// <summary>The type parameters that stand for others: of a function written out, those its call gives.</summary>
            public Dictionary<ITypeParameterSymbol, ITypeSymbol> Types;
            /// <summary>Whose type parameters the stub has.</summary>
            public IMethodSymbol Member;
            /// <summary>The functions being written out: one that calls itself has no last word.</summary>
            public ImmutableHashSet<IMethodSymbol> Inlined;
            /// <summary>What a function's lambda parameters are renamed with, so that they capture no name of its arguments.</summary>
            public string Suffix;
        }

        private int _suffix;

        private Env Environment(IMethodSymbol m, Contract c)
        {
            var parameters = new Dictionary<IParameterSymbol, string>(SymbolEqualityComparer.Default);
            string self = m.IsStatic || m.MethodKind == MethodKind.Constructor ? null : "@this";
            foreach (var alias in c.Aliases.Prepend(m).SelectMany(a => new[] { a, a.PartialDefinitionPart, a.PartialImplementationPart, a.OriginalDefinition }).Where(a => a != null))
            {
                // (a stub's, of the library member this one overrides: after its receiver)
                int skip = alias.Parameters.Length == m.Parameters.Length + 1 && ContractStubs.TakesReceiver(alias) ? 1 : 0;
                if (skip == 1)
                {
                    parameters[alias.Parameters[0]] = self;
                }
                for (int i = skip; i < alias.Parameters.Length && i - skip < m.Parameters.Length; i++)
                {
                    parameters[alias.Parameters[i]] = Escape(m.Parameters[i - skip].Name);
                }
            }
            return new Env
            {
                Self = self,
                Parameters = parameters,
                Types = TypesOf(m, c),
                Member = m,
                Inlined = ImmutableHashSet.Create<IMethodSymbol>(SymbolEqualityComparer.Default),
                Suffix = "",
            };
        }

        /// <summary>
        /// What the type parameters of the declarations a contract is read from are of the member's: a contract class's
        /// (ConvContract&lt;T&gt; of IConv&lt;T&gt;), a base's (T of IConv&lt;T&gt;, of a class that implements IConv&lt;int&gt;), and a
        /// generic method's, one for one.
        /// </summary>
        private static Dictionary<ITypeParameterSymbol, ITypeSymbol> TypesOf(IMethodSymbol m, Contract c)
        {
            var types = new Dictionary<ITypeParameterSymbol, ITypeSymbol>(SymbolEqualityComparer.Default);
            void Is(ITypeSymbol p, ITypeSymbol given)
            {
                if (p is ITypeParameterSymbol of && !SymbolEqualityComparer.Default.Equals(p, given))
                {
                    types.TryAdd(of, given);
                }
            }
            var own = WithBases(SelfType(m.ContainingType)).ToList();
            foreach (var alias in c.Aliases.Select(a => a.OriginalDefinition).Where(a => !SymbolEqualityComparer.Default.Equals(a, m)))
            {
                foreach (var (p, given) in alias.TypeParameters.Zip(m.TypeParameters))
                {
                    Is(p, given);
                }
                // (a stub's class has no base: its receiver's type says what its parameters are)
                var from = ContractStubs.TakesReceiver(alias) ? alias.Parameters[0].Type : alias.ContainingType;
                foreach (var theirs in WithBases(from))
                {
                    if (own.FirstOrDefault(t => SymbolEqualityComparer.Default.Equals(t.OriginalDefinition, theirs.OriginalDefinition)) is { } ours)
                    {
                        foreach (var (p, given) in theirs.TypeArguments.Zip(ours.TypeArguments))
                        {
                            Is(p, given);
                        }
                    }
                }
            }
            return types;
        }

        private static IEnumerable<INamedTypeSymbol> WithBases(ITypeSymbol type)
        {
            for (var t = type as INamedTypeSymbol; t != null; t = t.BaseType)
            {
                yield return t;
            }
            foreach (var i in type?.AllInterfaces ?? ImmutableArray<INamedTypeSymbol>.Empty)
            {
                yield return i;
            }
        }

        /// <summary>A specification's expression as text that means the same in a stub.</summary>
        private string Translate(SyntaxNode e, Env env) =>
            new Translator(this, _engine.ModelOf(e.SyntaxTree), env).Visit(e).NormalizeWhitespace(indentation: "", eol: " ").ToFullString();

        /// <summary>A guard, as a statement of a stub's that checks the same.</summary>
        private string Written(Guard g, Env env)
        {
            string Throw() => $"throw default({TypeName(g.Throws[0] is { } t && Public(t) ? t : _engine.Compilation.GetTypeByMetadataName("System.ArgumentException"))})!;";
            if (g.Test != null)
            {
                var test = Translate(g.Test.Syntax, env);
                return $"if ({(g.Passes ? $"!({test})" : test)}) {Throw()}";
            }
            if (g.Value != null)
            {
                return $"if (({Translate(g.Value.Syntax, env)}) == null) {Throw()}";
            }
            var given = g.Arguments.ToDictionary(a => a.Parameter.Ordinal, a => new Translator(this, _engine.ModelOf(g.At.Syntax.SyntaxTree), env).Argument(a));
            if (g.Inner == null)
            {
                return $"{TypeName(g.Called.ContainingType)}.{g.Called.Name}({string.Join(", ", g.Arguments.OrderBy(a => a.Parameter.Ordinal).Select(a => $"{Escape(a.Parameter.Name)}: {given[a.Parameter.Ordinal]}"))});";
            }
            var parameters = new Dictionary<IParameterSymbol, string>(SymbolEqualityComparer.Default);
            foreach (var p in g.Inner.SelectMany(x => x.Parameters))
            {
                parameters[p] = given[Guard.Position(p)];
            }
            return string.Join("\n", g.Inner.Select(x => Written(x, env with { Parameters = parameters })));
        }

        private static string Converted(ITypeSymbol from, ITypeSymbol to, string value) =>
            from != null && !SymbolEqualityComparer.Default.Equals(from, to) && to is not ITypeParameterSymbol && Public(to) ? $"({TypeName(to)})({value})" : value;

        private sealed class Translator : CSharpSyntaxRewriter
        {
            private readonly SpecWriter _writer;
            private readonly SemanticModel _model;
            private readonly Env _env;

            public Translator(SpecWriter writer, SemanticModel model, Env env)
            {
                _writer = writer;
                _model = model;
                _env = env;
            }

            private static ExpressionSyntax Parse(string text) => SyntaxFactory.ParseExpression(text);

            private static ExpressionSyntax Parenthesized(string text) => Parse(SyntaxFacts.IsValidIdentifier(text.TrimStart('@')) ? text : "(" + text + ")");

            public override SyntaxTriviaList VisitList(SyntaxTriviaList list) => default;

            public override SyntaxNode Visit(SyntaxNode node)
            {
                if (node is ExpressionSyntax e && node is not (LambdaExpressionSyntax or ThrowExpressionSyntax))
                {
                    if (e is TypeSyntax and not (IdentifierNameSyntax { IsVar: true } or OmittedTypeArgumentSyntax) && _model.GetSymbolInfo(e).Symbol is ITypeSymbol t)
                    {
                        return SyntaxFactory.ParseTypeName(Type(t));
                    }
                    // (a constant is its value: the field that names it may not be public)
                    if (e is not LiteralExpressionSyntax { RawKind: not (int)SyntaxKind.StringLiteralExpression } && _model.GetConstantValue(e) is { HasValue: true, Value: var constant } &&
                        _model.GetTypeInfo(e).Type is ITypeSymbol ct && (e is LiteralExpressionSyntax or IdentifierNameSyntax or MemberAccessExpressionSyntax or InvocationExpressionSyntax))
                    {
                        return Constant(constant, ct);
                    }
                    if (_model.GetConversion(e) is { IsUserDefined: true, MethodSymbol: var conversion })
                    {
                        Operator(conversion);
                    }
                }
                return base.Visit(node);
            }

            /// <summary>A type by its full name, with the type parameters the stub has.</summary>
            private string Type(ITypeSymbol t)
            {
                t = Substituted(t);
                if (!Public(t))
                {
                    throw new Unsayable($"'{t.ToDisplayString()}' isn't public");
                }
                return TypeName(t);
            }

            private ITypeSymbol Substituted(ITypeSymbol t)
            {
                switch (t)
                {
                    case ITypeParameterSymbol p when _env.Types.TryGetValue(p, out var given):
                        return given;
                    case ITypeParameterSymbol p:
                        return p.ContainingSymbol is { } of && (SymbolEqualityComparer.Default.Equals(of, _env.Member) || SymbolEqualityComparer.Default.Equals(of, _env.Member.ContainingType))
                            ? p : throw new Unsayable($"the type parameter '{p.Name}' is another's");
                    case IArrayTypeSymbol a:
                        return _writer._engine.Compilation.CreateArrayTypeSymbol(Substituted(a.ElementType), a.Rank, a.ElementNullableAnnotation).WithNullableAnnotation(a.NullableAnnotation);
                    case INamedTypeSymbol { IsUnboundGenericType: false, TypeArguments.Length: > 0, ContainingType: null, IsTupleType: false } n:
                        return n.OriginalDefinition.Construct(n.TypeArguments.Select(Substituted).ToImmutableArray(), n.TypeArgumentNullableAnnotations).WithNullableAnnotation(n.NullableAnnotation);
                    case INamedTypeSymbol n:
                        foreach (var x in n.TypeArguments)
                        {
                            if (!SymbolEqualityComparer.Default.Equals(Substituted(x), x))
                            {
                                throw new Unsayable($"the type '{n.ToDisplayString()}'");
                            }
                        }
                        return n;
                    default:
                        return t;
                }
            }

            private ExpressionSyntax Constant(object value, ITypeSymbol type)
            {
                if (value == null)
                {
                    return Parse("null");
                }
                if (type.TypeKind == TypeKind.Enum)
                {
                    return Parse($"(({Type(type)})({System.Convert.ToString(value, System.Globalization.CultureInfo.InvariantCulture)}))");
                }
                return Parse(value switch
                {
                    string s => SymbolDisplay.FormatLiteral(s, true),
                    char ch => SymbolDisplay.FormatLiteral(ch, true),
                    bool b => b ? "true" : "false",
                    int i => i < 0 ? $"({i.ToString(System.Globalization.CultureInfo.InvariantCulture)})" : i.ToString(System.Globalization.CultureInfo.InvariantCulture),
                    double d when double.IsNaN(d) || double.IsInfinity(d) => throw new Unsayable("a constant that is no number"),
                    float f when float.IsNaN(f) || float.IsInfinity(f) => throw new Unsayable("a constant that is no number"),
                    double d => $"({d.ToString("R", System.Globalization.CultureInfo.InvariantCulture)}D)",
                    float f => $"({f.ToString("R", System.Globalization.CultureInfo.InvariantCulture)}F)",
                    decimal m => $"({m.ToString(System.Globalization.CultureInfo.InvariantCulture)}M)",
                    long l => l == long.MinValue ? "long.MinValue" : $"({l.ToString(System.Globalization.CultureInfo.InvariantCulture)}L)",
                    ulong u => $"{u}UL",
                    uint u => $"{u}U",
                    IFormattable small => $"(({TypeName(type)})({small.ToString(null, System.Globalization.CultureInfo.InvariantCulture)}))",
                    _ => throw new Unsayable($"the constant '{value}'"),
                });
            }

            // ============================================================================= names

            public override SyntaxNode VisitIdentifierName(IdentifierNameSyntax node) => Named(node, node) ?? base.VisitIdentifierName(node);

            public override SyntaxNode VisitGenericName(GenericNameSyntax node) => Named(node, node) ?? base.VisitGenericName(node);

            /// <summary>A name written alone: a parameter, a variable, or a member of this or of the class around it.</summary>
            private SyntaxNode Named(SimpleNameSyntax node, ExpressionSyntax at)
            {
                // (an argument's name, a tuple element's, an object initializer's member)
                if (node.Parent is NameColonSyntax or NameEqualsSyntax || node.Parent is AssignmentExpressionSyntax { Parent: InitializerExpressionSyntax } a && a.Left == node)
                {
                    return node is IdentifierNameSyntax ? node : throw new Unsayable($"'{node}'");
                }
                if (node.IsVar)
                {
                    return node;
                }
                switch (_model.GetSymbolInfo(node).Symbol)
                {
                    case IParameterSymbol p when _env.Parameters.TryGetValue(p, out var given):
                        return given == null ? throw new Unsayable($"'{p.Name}'") : Parenthesized(given);
                    case IParameterSymbol { ContainingSymbol: IMethodSymbol { MethodKind: MethodKind.AnonymousFunction } } p:
                        return SyntaxFactory.IdentifierName(Renamed(p.Name));
                    // (a variable the clause itself declares: is int n, from x in xs)
                    case ILocalSymbol or IRangeVariableSymbol when _env.Suffix.Length == 0:
                        return node;
                    case IFieldSymbol or IPropertySymbol:
                        return Member(_model.GetSymbolInfo(node).Symbol, null, at);
                    case IMethodSymbol m:
                        throw new Unsayable($"the method '{m.Name}' as a value");
                    default:
                        throw new Unsayable($"'{node}'");
                }
            }

            private string Renamed(string name) => _env.Suffix.Length == 0 ? Escape(name) : name.TrimStart('@') + _env.Suffix;

            public override SyntaxNode VisitParameter(ParameterSyntax node)
            {
                var type = node.Type == null ? null : (TypeSyntax)Visit(node.Type);
                return SyntaxFactory.Parameter(SyntaxFactory.Identifier(Renamed(node.Identifier.Text))).WithType(type);
            }

            public override SyntaxNode VisitThisExpression(ThisExpressionSyntax node) => Self();

            private ExpressionSyntax Self() => _env.Self == null ? throw new Unsayable("the object being made") : Parenthesized(_env.Self);

            /// <summary>What a type parameter is: a stub's clause is read once for all of them.</summary>
            public override SyntaxNode VisitTypeOfExpression(TypeOfExpressionSyntax node) =>
                _model.GetTypeInfo(node.Type).Type is { } t && Boogie.KernelTypes.HasTypeParameter(Substituted(t)) ? throw new Unsayable($"'{node}' asks what the type argument is") : base.VisitTypeOfExpression(node);

            public override SyntaxNode VisitIsPatternExpression(IsPatternExpressionSyntax node) => _model.GetTypeInfo(node.Expression).Type is { } t && Substituted(t) is ITypeParameterSymbol &&
                node.Pattern is not (ConstantPatternSyntax { Expression.RawKind: (int)SyntaxKind.NullLiteralExpression } or UnaryPatternSyntax { Pattern: ConstantPatternSyntax { Expression.RawKind: (int)SyntaxKind.NullLiteralExpression } })
                    ? throw new Unsayable($"'{node}' asks what the type argument is") : base.VisitIsPatternExpression(node);

            public override SyntaxNode VisitBaseExpression(BaseExpressionSyntax node) => throw new Unsayable("a base class's member");

            public override SyntaxNode VisitMemberAccessExpression(MemberAccessExpressionSyntax node)
            {
                var symbol = _model.GetSymbolInfo(node).Symbol;
                switch (symbol)
                {
                    case IFieldSymbol or IPropertySymbol:
                        // (a tuple's element, by the name it has here)
                        if (symbol.ContainingType?.IsTupleType == true)
                        {
                            return SyntaxFactory.MemberAccessExpression(SyntaxKind.SimpleMemberAccessExpression, (ExpressionSyntax)Visit(node.Expression), node.Name);
                        }
                        return Member(symbol, node.Expression, node);
                    case IMethodSymbol m:
                        throw new Unsayable($"the method '{m.Name}' as a value");
                    default:
                        throw new Unsayable($"'{node}'");
                }
            }

            public override SyntaxNode VisitElementAccessExpression(ElementAccessExpressionSyntax node)
            {
                if (_model.GetSymbolInfo(node).Symbol is IPropertySymbol p && _writer.Own(p))
                {
                    var get = p.GetMethod?.OriginalDefinition;
                    if (get == null || p.IsStatic || !_writer.Function(get))
                    {
                        throw new Unsayable($"'{node}' is no function a stub can give");
                    }
                    _writer.Stub(get);
                }
                return base.VisitElementAccessExpression(node);
            }

            public override SyntaxNode VisitMemberBindingExpression(MemberBindingExpressionSyntax node)
            {
                var symbol = _model.GetSymbolInfo(node).Symbol;
                if (symbol is IPropertySymbol { IsStatic: false, GetMethod: { } get } p && (!_writer.Own(p) ? Public((ISymbol)p) : Usable(get)))
                {
                    return node;
                }
                throw new Unsayable($"'{node.Name}' after '?.'");
            }

            /// <summary>A field or a property of an object (of this, where the receiver is null) or of a class.</summary>
            private ExpressionSyntax Member(ISymbol s, ExpressionSyntax receiver, ExpressionSyntax at)
            {
                if (s.IsStatic)
                {
                    if (!Public(s) || _writer.Own(s) && !(s is IPropertySymbol { GetMethod: { } g } && Usable(g)))
                    {
                        throw new Unsayable($"'{at}' is static, and " + (Public(s) ? "what it holds isn't in a contract" : "isn't public"));
                    }
                    return Parse($"{Type(s.ContainingType)}.{Escape(s.Name)}");
                }
                if (_env.Fields != null && receiver is null or ThisExpressionSyntax && _env.Fields.TryGetValue(s.OriginalDefinition, out var made))
                {
                    return Parenthesized(made);
                }
                // (a computed property of the object being made: its definition, of those fields)
                if (_env.Fields != null && receiver is null or ThisExpressionSyntax && !IsState(s) && s is IPropertySymbol { GetMethod: { } computed } && _writer.Own(s))
                {
                    return Inline(computed.OriginalDefinition, computed, null, new Dictionary<IParameterSymbol, string>(SymbolEqualityComparer.Default), at);
                }
                var on = receiver == null ? Self() : (ExpressionSyntax)Visit(receiver);
                var member = SyntaxFactory.MemberAccessExpression(SyntaxKind.SimpleMemberAccessExpression, Wrapped(on), SyntaxFactory.IdentifierName(Escape(s.Name)));
                if (!_writer.Own(s))
                {
                    return Public(s) ? member : throw new Unsayable($"'{at}' isn't public");
                }
                if (IsOpenField(s))
                {
                    return member;
                }
                if (s is IPropertySymbol { GetMethod: { } get })
                {
                    if (Usable(get))
                    {
                        return member;
                    }
                    if (!IsState(s))
                    {
                        return Inline(get.OriginalDefinition, get, on.ToString(), new Dictionary<IParameterSymbol, string>(SymbolEqualityComparer.Default), at);
                    }
                }
                if (!_writer.Modelled(s))
                {
                    throw new Unsayable($"'{at}' is state a stub can't give");
                }
                return Parse($"{_writer.Model(s)}({on})");
            }

            private static ExpressionSyntax Wrapped(ExpressionSyntax e) =>
                e is IdentifierNameSyntax or MemberAccessExpressionSyntax or InvocationExpressionSyntax or ElementAccessExpressionSyntax or ParenthesizedExpressionSyntax or ThisExpressionSyntax
                    ? e : SyntaxFactory.ParenthesizedExpression(e);

            /// <summary>Can a clause call it, as a function its users have the stub of?</summary>
            private bool Usable(IMethodSymbol m)
            {
                m = m.OriginalDefinition;
                if (!_writer.Function(m))
                {
                    return false;
                }
                _writer.Stub(m);
                return true;
            }

            // ============================================================================= calls

            public override SyntaxNode VisitInvocationExpression(InvocationExpressionSyntax node)
            {
                if (_model.GetOperation(node) is not IInvocationOperation call)
                {
                    throw new Unsayable($"'{node}'");
                }
                var m = call.TargetMethod;
                if (SpecSymbols.IsSpecClass(m.ContainingType) && m.Name is "Acc" or "AccRead" or "Fold" or "Unfold" or "HandOver")
                {
                    throw new Unsayable("it speaks of permissions");
                }
                if (_writer.Own(m))
                {
                    // (as called: its arguments in the order of its parameters, each given)
                    bool ofMade = _env.Fields != null && call.Instance is IInstanceReferenceOperation;
                    if (ofMade || !Usable(m))
                    {
                        var arguments = new Dictionary<IParameterSymbol, string>(SymbolEqualityComparer.Default);
                        foreach (var a in call.Arguments)
                        {
                            if (a.ArgumentKind is not (ArgumentKind.Explicit or ArgumentKind.DefaultValue) || a.Parameter.RefKind != RefKind.None)
                            {
                                throw new Unsayable($"the arguments of '{node}'");
                            }
                            arguments[a.Parameter.OriginalDefinition] = Argument(a);
                        }
                        var on = m.IsStatic || ofMade ? null : call.Instance is IInstanceReferenceOperation ? Self().ToString() : Visit(call.Instance.Syntax).ToString();
                        return Inline(m.OriginalDefinition, m, on, arguments, node);
                    }
                }
                else if (!Public((ISymbol)m))
                {
                    throw new Unsayable($"'{node.Expression}' isn't public");
                }
                if (m.MethodKind == MethodKind.DelegateInvoke)
                {
                    throw new Unsayable($"'{node}' runs a delegate");
                }
                // (type arguments, where they are written)
                var name = node.Expression switch
                {
                    MemberAccessExpressionSyntax ma => ma.Name,
                    SimpleNameSyntax sn => sn,
                    _ => throw new Unsayable($"'{node}'"),
                };
                SimpleNameSyntax called = name is GenericNameSyntax g
                    ? SyntaxFactory.GenericName(SyntaxFactory.Identifier(Escape(m.Name)), (TypeArgumentListSyntax)Visit(g.TypeArgumentList))
                    : SyntaxFactory.IdentifierName(Escape(m.Name));
                var given = (ArgumentListSyntax)Visit(node.ArgumentList);
                ExpressionSyntax target;
                if (m.IsStatic)
                {
                    target = Parse(Type(m.ContainingType));
                    // (an extension method, called as the static one it is: the namespace it is found by isn't open here)
                    if (_model.GetSymbolInfo(node).Symbol is IMethodSymbol { ReducedFrom: not null } && node.Expression is MemberAccessExpressionSyntax receiver)
                    {
                        given = given.WithArguments(given.Arguments.Insert(0, SyntaxFactory.Argument((ExpressionSyntax)Visit(receiver.Expression))));
                    }
                }
                else
                {
                    target = Wrapped(node.Expression is MemberAccessExpressionSyntax ma ? (ExpressionSyntax)Visit(ma.Expression) : Self());
                }
                return SyntaxFactory.InvocationExpression(SyntaxFactory.MemberAccessExpression(SyntaxKind.SimpleMemberAccessExpression, target, called), given);
            }

            public string Argument(IArgumentOperation a)
            {
                if (a.ArgumentKind == ArgumentKind.DefaultValue)
                {
                    return a.Value.ConstantValue is { HasValue: true, Value: var value } ? Constant(value, a.Parameter.Type).ToString() : throw new Unsayable("a default argument");
                }
                var syntax = a.Value.Syntax is ArgumentSyntax wrapped ? wrapped.Expression : (ExpressionSyntax)a.Value.Syntax;
                var text = Visit(syntax).NormalizeWhitespace(indentation: "", eol: " ").ToFullString();
                return _model.GetTypeInfo(syntax) is { Type: var from } && a.Parameter.Type is { } to && from != null && !SymbolEqualityComparer.Default.Equals(from, to) && to.TypeKind != TypeKind.Delegate
                    ? $"({Type(to)})({text})" : text;
            }

            /// <summary>A function the stubs can't have, at a call of it: its definition, of the call's arguments.</summary>
            private ExpressionSyntax Inline(IMethodSymbol m, IMethodSymbol called, string self, Dictionary<IParameterSymbol, string> arguments, SyntaxNode at)
            {
                var c = _writer._engine.ContractOf(m);
                if (_env.Inlined.Contains(m))
                {
                    throw new Unsayable($"'{at}' is a recursive function that isn't public, or that a stub can't be");
                }
                if (!(c.IsPure || SpecSymbols.IsGhostFunction(m)) || Body(m, c) is not { } body)
                {
                    throw new Unsayable($"'{at}' isn't public (or a stub can't be it), and has no definition of one expression to write out");
                }
                var types = new Dictionary<ITypeParameterSymbol, ITypeSymbol>(SymbolEqualityComparer.Default);
                foreach (var (p, a) in m.TypeParameters.Zip(called.TypeArguments).Concat(m.ContainingType.TypeParameters.Zip(called.ContainingType.TypeArguments)))
                {
                    types[p] = Substituted(a);
                }
                var text = _writer.Translate(body, _env with
                {
                    Self = self,
                    Fields = self == null ? _env.Fields : null,
                    Parameters = arguments,
                    Types = types,
                    Inlined = _env.Inlined.Add(m),
                    Suffix = "_" + ++_writer._suffix,
                });
                var from = _writer._engine.ModelOf(body.SyntaxTree).GetTypeInfo(body).Type;
                var to = called.ReturnType;
                return Parse(from != null && !SymbolEqualityComparer.Default.Equals(from, m.ReturnType) ? $"(({Type(to)})({text}))" : $"({text})");
            }

            private static ExpressionSyntax Body(IMethodSymbol m, Contract c)
            {
                if (SpecSymbols.IsOpaque(m) || SpecSymbols.IsTrusted(m) || Engine.IsOverridable(m))
                {
                    return null;
                }
                if (c.PureBody?.Syntax is ExpressionSyntax pure)
                {
                    return pure;
                }
                // (a [GhostFunction]: the same, of a proof's)
                return c.Declaration switch
                {
                    MethodDeclarationSyntax { ExpressionBody.Expression: { } e } => e,
                    MethodDeclarationSyntax { Body.Statements: { Count: 1 } only } when only[0] is ReturnStatementSyntax { Expression: { } e } => e,
                    _ => null,
                };
            }

            // ============================================================================= what else runs the library's code

            private void Operator(IMethodSymbol m)
            {
                if (m != null && _writer.Own(m))
                {
                    throw new Unsayable($"the operator '{m.ContainingType.Name}.{m.Name}'");
                }
            }

            public override SyntaxNode VisitBinaryExpression(BinaryExpressionSyntax node)
            {
                Operator((_model.GetOperation(node) as IBinaryOperation)?.OperatorMethod);
                if (node.RawKind is (int)SyntaxKind.IsExpression or (int)SyntaxKind.AsExpression && _model.GetTypeInfo(node.Left).Type is { } left &&
                    (Substituted(left) is ITypeParameterSymbol || _model.GetTypeInfo(node.Right).Type is { } right && Boogie.KernelTypes.HasTypeParameter(Substituted(right))))
                {
                    throw new Unsayable($"'{node}' asks what the type argument is");
                }
                return base.VisitBinaryExpression(node);
            }

            public override SyntaxNode VisitPrefixUnaryExpression(PrefixUnaryExpressionSyntax node)
            {
                Operator((_model.GetOperation(node) as IUnaryOperation)?.OperatorMethod);
                return base.VisitPrefixUnaryExpression(node);
            }

            public override SyntaxNode VisitObjectCreationExpression(ObjectCreationExpressionSyntax node) =>
                _model.GetSymbolInfo(node).Symbol is { } made && !_writer.Own(made) && Public(made) ? base.VisitObjectCreationExpression(node) : throw new Unsayable($"'{node}'");

            public override SyntaxNode VisitImplicitObjectCreationExpression(ImplicitObjectCreationExpressionSyntax node) => throw new Unsayable($"'{node}'");

            public override SyntaxNode VisitWithExpression(WithExpressionSyntax node) => throw new Unsayable($"'{node}'");

            // (a pattern names members of its own way: only constants', comparisons' and types' are written as they are)
            public override SyntaxNode VisitSubpattern(SubpatternSyntax node) => throw new Unsayable($"the pattern '{node.Parent}'");

            public override SyntaxNode VisitSingleVariableDesignation(SingleVariableDesignationSyntax node) =>
                _env.Suffix.Length == 0 ? node : throw new Unsayable($"the variable '{node}'");

            public override SyntaxNode VisitQueryExpression(QueryExpressionSyntax node) => throw new Unsayable($"the query '{node}'");
        }
    }
}
