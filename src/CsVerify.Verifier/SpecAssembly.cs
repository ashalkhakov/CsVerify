using System;
using System.Collections.Generic;
using System.Collections.Immutable;
using System.IO;
using System.Linq;
using System.Reflection.Metadata;
using System.Reflection.PortableExecutable;
using System.Text;
using CsVerify.Analyzers;
using Microsoft.CodeAnalysis;
using Microsoft.CodeAnalysis.CSharp;

namespace CsVerify.Verifier
{
    /// <summary>
    /// A library's spec assembly (Acme.Ranges.Spec.dll, for Acme.Ranges.dll): its public contracts as [ContractsFor]
    /// stubs and nothing else, as .NET Code Contracts' reference assemblies (Acme.Ranges.Contracts.dll) had them. It
    /// is compiled, so that the analyzers and the IDE see its [Pure] members and [Model] functions, and it carries its
    /// source, which the verifier reads (it reads contracts from source code).
    /// </summary>
    internal static class SpecAssembly
    {
        /// <summary>The resource the source is in: this, then the library's assembly name.</summary>
        private const string Resource = "CsVerify.Contracts/";

        public const string Extension = ".Spec";

        /// <summary>The path the verifier gives a spec assembly's source.</summary>
        public static string SourcePath(string library) => "<" + library + Extension + ">/Contracts.cs";

        /// <summary>Is the tree a spec assembly's source?</summary>
        public static bool IsSource(SyntaxTree tree) => tree?.FilePath is string p && p.StartsWith("<") && p.EndsWith(Extension + ">/Contracts.cs");

        /// <summary>The library a spec assembly is for, and its source; null for any other file.</summary>
        public static (string library, string source)? Read(string path)
        {
            try
            {
                using var pe = new PEReader(File.OpenRead(path));
                if (!pe.HasMetadata || pe.PEHeaders.CorHeader is not { ResourcesDirectory.Size: > 0 } header)
                {
                    return null;
                }
                var md = pe.GetMetadataReader();
                foreach (var r in md.ManifestResources.Select(md.GetManifestResource).Where(r => r.Implementation.IsNil))
                {
                    var name = md.GetString(r.Name);
                    if (name.StartsWith(Resource))
                    {
                        var at = pe.GetSectionData(header.ResourcesDirectory.RelativeVirtualAddress).GetReader();
                        at.Offset = (int)r.Offset;
                        int length = at.ReadInt32();
                        return (name.Substring(Resource.Length), Encoding.UTF8.GetString(at.ReadBytes(length)));
                    }
                }
                return null;
            }
            catch (Exception e) when (e is IOException || e is BadImageFormatException || e is UnauthorizedAccessException)
            {
                return null;
            }
        }

        /// <summary>The spec assembly's compilation, of its source: against the library's assembly and the CsVerify assembly.</summary>
        public static CSharpCompilation Compile(string library, string source, IEnumerable<MetadataReference> references) =>
            CSharpCompilation.Create(library + Extension,
                new[] { CSharpSyntaxTree.ParseText(source, PreprocessorSymbols.Parse(new string[0]), SourcePath(library), Encoding.UTF8) }, references,
                new CSharpCompilationOptions(OutputKind.DynamicallyLinkedLibrary, nullableContextOptions: NullableContextOptions.Enable, deterministic: true));

        /// <summary>Writes the assembly, its source with it.</summary>
        public static void Write(CSharpCompilation compilation, string library, string source, string path)
        {
            Directory.CreateDirectory(Path.GetDirectoryName(Path.GetFullPath(path)));
            using var pe = new MemoryStream();
            var emitted = compilation.Emit(pe, manifestResources: new[]
            {
                new ResourceDescription(Resource + library, () => new MemoryStream(Encoding.UTF8.GetBytes(source)), isPublic: true),
            });
            if (!emitted.Success)
            {
                throw new ArgumentException("the spec assembly doesn't compile: " + string.Join("; ", emitted.Diagnostics.Where(d => d.Severity == DiagnosticSeverity.Error)));
            }
            File.WriteAllBytes(path, pe.ToArray());
            // (to read: what the library's users are given)
            File.WriteAllText(Path.ChangeExtension(path, ".cs"), source);
        }
    }

    /// <summary>What writing a spec assembly did.</summary>
    public sealed class SpecAssemblyResult
    {
        public string Source;
        /// <summary>The library members with a contract in it.</summary>
        public readonly List<string> Members = new List<string>();
        /// <summary>The program's errors (nothing is written then).</summary>
        public readonly List<VerificationDiagnostic> Errors = new List<VerificationDiagnostic>();
        /// <summary>The contracts it leaves out, and why (CSV1038).</summary>
        public readonly List<VerificationDiagnostic> LeftOut = new List<VerificationDiagnostic>();
    }
}
