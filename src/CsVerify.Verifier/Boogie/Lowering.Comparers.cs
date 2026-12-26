using System.Collections.Generic;
using System.Linq;
using Microsoft.CodeAnalysis;
using Microsoft.CodeAnalysis.CSharp;
using Microsoft.CodeAnalysis.CSharp.Syntax;
using Microsoft.CodeAnalysis.Operations;
using static CsVerify.Verifier.Boogie.KernelTypes;
using static CsVerify.Verifier.Boogie.KOp;

namespace CsVerify.Verifier.Boogie
{
    /// <summary>
    /// Sets and dictionaries made with a comparer. A collection's keys are modeled as the keys it answers for: k is one
    /// where Contains(k) or ContainsKey(k) is true. Every query's contract holds of that model whatever the comparer;
    /// what a write's says, that no other key changes, holds only where keys are equal as EqualityComparer&lt;T&gt;.Default
    /// has them. So after a write to a collection not known to compare so ($default), its keys are known at the one
    /// written only. Where the program makes no collection with another comparer, every one compares by the default.
    /// </summary>
    internal sealed partial class Lowering
    {
        private static readonly System.Runtime.CompilerServices.ConditionalWeakTable<Compilation, object> _otherComparers =
            new System.Runtime.CompilerServices.ConditionalWeakTable<Compilation, object>();

        /// <summary>Does the program make a collection that compares strings otherwise than by their contents (StringComparer.OrdinalIgnoreCase)?</summary>
        private static bool OtherComparers => KernelTypes.Compilation != null && (bool)_otherComparers.GetValue(KernelTypes.Compilation, compilation =>
            compilation.SyntaxTrees.Any(tree => tree.GetRoot().DescendantNodes().OfType<ArgumentSyntax>().Any(a =>
                a.Parent?.Parent is BaseObjectCreationExpressionSyntax && a.ToString().Contains("Comparer") &&
                CsVerify.Analyzers.Compilations.ModelOf(compilation, tree).GetOperation(a.Expression) is { } given && IsStringComparer(given) && !IsDefaultComparer(given))));

        private static bool IsComparer(ITypeSymbol t) =>
            t is INamedTypeSymbol { Name: "IEqualityComparer", Arity: 1 } c && c.ContainingNamespace?.ToDisplayString() == "System.Collections.Generic";

        /// <summary>One of StringComparer's own.</summary>
        private static bool IsStringComparer(IOperation given) =>
            Unconverted(given) is IPropertyReferenceOperation { Instance: null } p && p.Property.ContainingType.ToDisplayString() == "System.StringComparer";

        /// <summary>A comparer that compares as EqualityComparer&lt;T&gt;.Default does: that one, none (null), or for strings StringComparer.Ordinal.</summary>
        private static bool IsDefaultComparer(IOperation given) =>
            given.ConstantValue is { HasValue: true, Value: null } || Unconverted(given) is { ConstantValue: { HasValue: true, Value: null } } ||
            IsStringComparer(given) && ((IPropertyReferenceOperation)Unconverted(given)).Property.Name == "Ordinal" ||
            Unconverted(given) is IPropertyReferenceOperation { Instance: null, Property: { Name: "Default", ContainingType: { Name: "EqualityComparer", Arity: 1 } of } } &&
            of.ContainingNamespace?.ToDisplayString() == "System.Collections.Generic";

        /// <summary>The comparer a set or a dictionary is made with; null where it is given none.</summary>
        private static IOperation ComparerOf(IObjectCreationOperation made) =>
            CollectionKind(made.Type) is "HashSet" or "Dictionary" ? made.Arguments.FirstOrDefault(a => IsComparer(a.Parameter?.Type))?.Value : null;

        /// <summary>A set or a dictionary made with a comparer: as one made without it, but for how it compares.</summary>
        private KExpr MadeWithComparer(IObjectCreationOperation made, IOperation comparer)
        {
            var type = (INamedTypeSymbol)made.Type;
            bool other = !IsDefaultComparer(comparer);
            if (other && !IsStringComparer(comparer))
            {
                throw new NotTranslated($"a {type.Name} made with a comparer that isn't the library's");
            }
            var rest = made.Arguments.Where(a => a.Value != comparer).OrderBy(a => a.Parameter.Ordinal).ToList();
            if (rest.Count == 1 && Copied(rest[0].Value) is { } source)
            {
                return CollectionCopy(made, source, other);
            }
            var without = type.InstanceConstructors.FirstOrDefault(c => c.Parameters.Length == rest.Count && c.Parameters.Zip(rest).All(x => SymbolEqualityComparer.Default.Equals(x.First.Type, x.Second.Parameter.Type)));
            if (without == null || !(_contractOf?.Invoke(without.OriginalDefinition) is Contract { IsStub: true }))
            {
                throw new NotTranslated($"a constructor of {type.Name}, which has no stub contract");
            }
            var t = Invoke(without, null, rest, made.Syntax, null);
            if (other && t != null && ((IPropertyReferenceOperation)Unconverted(comparer)).Property.Name == "OrdinalIgnoreCase")
            {
                Emit(KAssume.Of(ByOrdinal(t), Why.Made));
            }
            return other ? t : ComparesByDefault(t);
        }

        /// <summary>A new collection that compares keys by the default.</summary>
        private KExpr ComparesByDefault(KExpr made)
        {
            if (OtherComparers && made != null)
            {
                Emit(KAssume.Of(ByDefault(made), Why.Made));
            }
            return made;
        }

        private KExpr ByDefault(KExpr collection)
        {
            _p.AddFunction("function $default(o: Ref): bool;");
            return new KOp("$default", collection);
        }

        /// <summary>It compares strings character by character (StringComparer.OrdinalIgnoreCase): equal ones are of one length.</summary>
        private KExpr ByOrdinal(KExpr collection)
        {
            _p.AddFunction("function $ordinal(o: Ref): bool;");
            return new KOp("$ordinal", collection);
        }

        /// <summary>After a write to one key of a collection that may compare keys otherwise: what it says of the others isn't known.</summary>
        private void KeysWritten(IMethodSymbol callee, KExpr receiver, KExpr[] args)
        {
            var type = callee.ContainingType;
            if (!OtherComparers || receiver == null || CollectionKind(type) is not ("HashSet" or "Dictionary") || callee.MethodKind == MethodKind.Constructor || args.Length == 0 ||
                !(type.TypeArguments[0].SpecialType == SpecialType.System_String || IsBoxElement(type.TypeArguments[0])) || _contractOf?.Invoke(callee) is { IsPure: true })
            {
                return;
            }
            var key = Key(args[0], type.TypeArguments[0]);
            foreach (var model in ModelsOf(type).Where(m => m.KeyKind != null).ToList())
            {
                var row = new KVar(LinqMap(model.Row));
                Emit(KAssume.Of(Implies(ByDefault(receiver), Eq(row, Sel(model.Name, receiver))), Why.Made));
                Emit(KAssume.Of(Eq(Sel(row, key), Sel(model.Name, receiver, key)), Why.Made));
                if (IsString(type.TypeArguments[0]))
                {
                    var other = Atom();
                    var same = Nameless.Close(Implies(Ne(new KOp("slen", other), new KOp("slen", key)), Eq(Sel(row, other), Sel(model.Name, receiver, other))), other);
                    LinqFact(Implies(ByOrdinal(receiver), new KQuant(true, "Ref", null, same, new[] { Nameless.Close(Sel(row, other), other) })), _decl);
                }
                Emit(KRow.Of(model.Name, receiver, row));
            }
        }
    }
}
