#!/usr/bin/env bash
# End-to-end check of CsVerify as users get it: packs the CsVerify package and the dotnet-csverify tool, uses them
# in a copy of samples/Shop (the package by PackageReference, the tool as a local tool), verifies it, checks that a
# planted bug fails the build, erases the proofs, and runs the tests through Tarp (dotnet-tarp, from nuget.org) on
# the erased program; then verifies samples/Layered, a solution of several projects.
#
#   samples/e2e.sh [nupkg directory]   (default: pack the working tree)
set -euo pipefail

repo=$(cd "$(dirname "$0")/.." && pwd)
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
tarp_version=0.7.0

if [ $# -ge 1 ]; then
    nupkg=$(cd "$1" && pwd)
else
    nupkg="$work/nupkg"
    # a version of its own: NuGet would use a package of the same version from its cache
    version=0.0.0-e2e.$(date +%s)
    dotnet pack "$repo/src/CsVerify.Spec" -c Release -o "$nupkg" -p:Version=$version
    dotnet pack "$repo/src/CsVerify.Verifier" -c Release -o "$nupkg" -p:Version=$version
fi
# the packages this script makes for its own checks: apart from those it is given, which a release publishes
packages="$work/packages"
mkdir "$packages"
# NuGet.config needs a path dotnet can read: on Windows (Git Bash), /tmp/... is not one
if command -v cygpath > /dev/null; then nupkg=$(cygpath -m "$nupkg"); packages=$(cygpath -m "$packages"); fi
version=$(ls "$nupkg" | sed -n 's/^dotnet-csverify\.\(.*\)\.nupkg$/\1/p' | head -1)

cp -R "$repo/samples/Shop" "$work/Shop"
cd "$work/Shop"
cat > NuGet.config <<CONFIG
<?xml version="1.0" encoding="utf-8"?>
<configuration>
  <packageSources>
    <add key="csverify" value="$nupkg" />
    <add key="e2e" value="$packages" />
    <add key="nuget.org" value="https://api.nuget.org/v3/index.json" />
  </packageSources>
</configuration>
CONFIG
echo "<Project><PropertyGroup><CsVerifyVersion>$version</CsVerifyVersion></PropertyGroup></Project>" > Directory.Build.props

dotnet new tool-manifest
dotnet tool install dotnet-csverify --version "$version"
dotnet tool install dotnet-tarp --version "$tarp_version"

# verify, in the build: the library is proved, the test project is not looked at
dotnet build -p:CsVerifyEnabled=true | tee build.txt
grep -F "csverify: 5 of 5 methods verified, 43/43 obligations proved" build.txt

# and from the command line
dotnet csverify Shop.Core | tee verify.txt
grep -F "csverify: 5 of 5 methods verified" verify.txt

# a bug fails the build, with the verifier's diagnostic as a build error at its line
printf 'namespace Shop.Core;\npublic static class Planted\n{\n    public static int First(int[] a) => a[0];\n}\n' > Shop.Core/Planted.cs
if dotnet build -p:CsVerifyEnabled=true > bug.txt 2>&1; then
    echo "error: the build passed with a planted out-of-bounds read" >&2
    exit 1
fi
# (with its end, as MSBuild reads it: file(line,col,endLine,endCol); and no "exited with code 1" beside it)
grep -E "Planted\.cs\(4,41,4,45\): error CSV1003: index in 'a\[0\]' might be out of range" bug.txt
grep -F "error CSV1000: Shop.Core is not verified" bug.txt
if grep -F "MSB3073" bug.txt; then
    echo "error: the build reports the verifier's exit code" >&2
    exit 1
fi
rm Shop.Core/Planted.cs

# (and at its file, whose name may have letters the console's code page lacks)
if command -v chcp.com > /dev/null; then chcp.com 437 > /dev/null || true; fi
printf 'namespace Shop.Core;\npublic static class Named\n{\n    public static int First(int[] a) => a[0];\n}\n' > Shop.Core/Файл.cs
if dotnet build -tl:off -p:CsVerifyEnabled=true > named.txt 2>&1; then
    echo "error: the build passed with a planted out-of-bounds read" >&2
    exit 1
fi
grep -F "Файл.cs(4,41,4,45): error CSV1003" named.txt
rm Shop.Core/Файл.cs

# generated code: the SDK's global usings and a source generator's output reach the verifier and erasure, compiled
# with the program, not verified
printf 'using System.Text.RegularExpressions;\nnamespace Shop.Core;\npublic static partial class Codes\n{\n    [GeneratedRegex("^[A-Z]{3}$")]\n    public static partial Regex ThreeLetters();\n    public static int Count(List<int> xs) => xs.Count;\n}\n' > Shop.Core/Codes.cs
dotnet build -p:CsVerifyEnabled=true -p:ImplicitUsings=enable | tee generated.txt
grep -F "csverify: 6 of 6 methods verified" generated.txt
dotnet build -p:CsVerifyErase=true -p:ImplicitUsings=enable
rm Shop.Core/Codes.cs

# code under a symbol of the project's DefineConstants, or of the SDK's, is verified; and erased, its specifications too
printf 'using CsVerify;\nnamespace Shop.Core;\npublic static class Symbols\n{\n#if SHOP\n    public static int First(int[] a) { Spec.Requires(a.Length > 0); return a[0]; }\n#endif\n#if NET10_0_OR_GREATER\n    public static int Second(int[] a) => a[1];\n#endif\n}\n' > Shop.Core/Symbols.cs
if dotnet build Shop.Core -p:CsVerifyEnabled=true '-p:DefineConstants="TRACE;SHOP"' > symbols.txt 2>&1; then
    echo "error: the build passed with an out-of-bounds read under #if" >&2
    exit 1
fi
grep -E "Symbols\.cs\(9,[0-9]+,9,[0-9]+\): error CSV1003" symbols.txt
grep -F "csverify: 6 of 7 methods verified" symbols.txt
dotnet build Shop.Core -p:CsVerifyErase=true '-p:DefineConstants="TRACE;SHOP"'
rm Shop.Core/Symbols.cs

# erasure: the program without its proofs, compiled without the CsVerify assembly
dotnet build -p:CsVerifyErase=true
erased=Shop.Core/obj/csverify-erased/Debug/net10.0
ls "$erased"/*Orders.cs
if grep -q "Spec\." "$erased"/*Orders.cs; then
    echo "error: the erased sources still have specifications" >&2
    exit 1
fi
# (Orders.Last's ghost parameter is CsVerify's Ghost<int>: gone, so nothing refers to CsVerify, nor do the tests)
for dll in Shop.Core/bin/Debug/net10.0/Shop.Core.dll Shop.Core.Tests/bin/Debug/net10.0/Shop.Core.Tests.dll; do
    if grep -a -q "CsVerify.Spec" "$dll"; then
        echo "error: the erased $dll still refers to CsVerify" >&2
        exit 1
    fi
done

# Tarp on the erased program: the decisions are the code's (5), not the specifications', and all of them run
dotnet tarp test -p:CsVerifyErase=true --tarp-report report.txt
cat report.txt
grep -E "^  Lines +11/11 " report.txt
grep -F "Summary: 5 decisions (0 never executed), 4/8 conditions shown (50.0%), 0 decisions not instrumented" report.txt
grep -F "c1 total >= 100: NOT shown, missing false" report.txt

# a normal build afterwards compiles the original sources again, against CsVerify (Ghost<int>)
dotnet build
grep -a -q "CsVerify.Spec" Shop.Core/bin/Debug/net10.0/Shop.Core.dll

# a project that uses Shop.Core's internals (InternalsVisibleTo) and ASP.NET Core's logging: the verifier compiles it
# under its assembly name, with the shared frameworks' references other than Microsoft.NETCore.App's
printf '[assembly: System.Runtime.CompilerServices.InternalsVisibleTo("Shop.Rows")]\nnamespace Shop.Core;\npublic sealed class Row\n{\n    internal long Id { get; set; }\n}\n' > Shop.Core/Row.cs
mkdir Shop.Rows
cat > Shop.Rows/Shop.Rows.csproj <<'PROJECT'
<Project Sdk="Microsoft.NET.Sdk">
  <PropertyGroup><TargetFramework>net10.0</TargetFramework><Nullable>enable</Nullable></PropertyGroup>
  <ItemGroup>
    <FrameworkReference Include="Microsoft.AspNetCore.App" />
    <ProjectReference Include="../Shop.Core/Shop.Core.csproj" />
    <PackageReference Include="CsVerify" Version="$(CsVerifyVersion)" />
  </ItemGroup>
</Project>
PROJECT
printf 'using Microsoft.Extensions.Logging;\nusing Shop.Core;\nnamespace Shop.Rows;\npublic static class Rows\n{\n    public static long RowOf(Row r) => r.Id;\n    public static bool Loud(LogLevel level) => level >= LogLevel.Warning;\n}\n' > Shop.Rows/Rows.cs
dotnet build Shop.Rows -p:CsVerifyEnabled=true | tee rows.txt
grep -F "csverify: 2 of 2 methods verified" rows.txt
# (Shop.Core's implementation assembly, not its reference assembly, which has no backing fields: #86)
# (Windows' paths have backslashes: as slashes)
tr '\\' '/' < Shop.Rows/obj/Debug/net10.0/csverify.rsp > rsp.txt
grep -E "Shop\.Core/bin/Debug/net10\.0/Shop\.Core\.dll" rsp.txt
if grep -E "/ref/Shop\.Core\.dll" rsp.txt; then
    echo "error: the verifier was given Shop.Core's reference assembly" >&2
    exit 1
fi
dotnet build Shop.Rows -p:CsVerifyErase=true

# a package's other version is verified against, though both were packed before the first run: a library's contracts,
# shipped as source, of which version 2 promises less
mkdir Prices Prices.Use
cat > Prices/Prices.csproj <<'PROJECT'
<Project Sdk="Microsoft.NET.Sdk">
  <PropertyGroup><TargetFramework>net10.0</TargetFramework><PackageId>Shop.Prices.E2e</PackageId></PropertyGroup>
  <ItemGroup>
    <Compile Remove="contracts/**" />
    <None Include="contracts/$(Version)/Contracts.cs" Pack="true" PackagePath="contentFiles/cs/any/Contracts.cs" BuildAction="Compile" />
  </ItemGroup>
</Project>
PROJECT
printf 'namespace Prices;\npublic static class Price\n{\n    public static int Of(int item) => item;\n}\n' > Prices/Price.cs
prices=e2e.$(date +%s)
for floor in 0 -1; do
    v=$([ "$floor" = 0 ] && echo 1.0.0 || echo 2.0.0)-$prices
    mkdir -p "Prices/contracts/$v"
    printf 'using CsVerify;\n[ContractsFor(typeof(Prices.Price))]\ninternal static class PriceContracts\n{\n    public static int Of(int item) { Spec.Ensures<int>(r => r >= %s); return 0; }\n}\n' "$floor" > "Prices/contracts/$v/Contracts.cs"
    dotnet pack Prices -o "$packages" -p:Version="$v"
done
cat > Prices.Use/Prices.Use.csproj <<'PROJECT'
<Project Sdk="Microsoft.NET.Sdk">
  <PropertyGroup><TargetFramework>net10.0</TargetFramework></PropertyGroup>
  <ItemGroup>
    <PackageReference Include="CsVerify" Version="$(CsVerifyVersion)" />
    <PackageReference Include="Shop.Prices.E2e" Version="$(PricesVersion)" />
  </ItemGroup>
</Project>
PROJECT
printf 'using CsVerify;\npublic static class Uses\n{\n    public static int Of(int item) { Spec.Ensures<int>(r => r >= 0); return Prices.Price.Of(item); }\n}\n' > Prices.Use/Uses.cs
dotnet build Prices.Use -p:CsVerifyEnabled=true -p:PricesVersion="1.0.0-$prices" | tee prices.txt
grep -F "csverify: 1 of 1 methods verified" prices.txt
if dotnet build Prices.Use -p:CsVerifyEnabled=true -p:PricesVersion="2.0.0-$prices" > prices2.txt 2>&1; then
    echo "error: the build passed with a package's weaker contract" >&2
    exit 1
fi
grep -F "error CSV1002" prices2.txt

# a library's spec assembly (CsVerifySpecAssembly), packed beside its assembly: a program that references the package is
# verified against its contracts, with no source of them, and carries none of it in its output
mkdir -p "$work/Shop/Acme.Tally" "$work/Shop/Acme.App"
cat > Acme.Tally/Acme.Tally.csproj <<PROJECT
<Project Sdk="Microsoft.NET.Sdk">
  <PropertyGroup>
    <TargetFramework>net10.0</TargetFramework>
    <Nullable>enable</Nullable>
    <PackageId>Acme.Tally</PackageId>
    <PackageOutputPath>$packages</PackageOutputPath>
    <CsVerifySpecAssembly>true</CsVerifySpecAssembly>
  </PropertyGroup>
  <ItemGroup><PackageReference Include="CsVerify" Version="$version" /></ItemGroup>
</Project>
PROJECT
cat > Acme.Tally/Tally.cs <<'SOURCE'
using CsVerify;
namespace Acme;
public sealed class Tally
{
    private int _count;
    public int Count => _count;
    public Tally() { Spec.Ensures(_count == 0); }
    public void Add(int n)
    {
        Spec.Requires(n > 0 && _count <= 1000 && n <= 1000);
        Spec.Modifies(ObjSet.Of(this));
        Spec.Ensures(_count == Spec.Old(_count) + n);
        _count += n;
    }
}
SOURCE
cat > Acme.App/Acme.App.csproj <<PROJECT
<Project Sdk="Microsoft.NET.Sdk">
  <PropertyGroup><TargetFramework>net10.0</TargetFramework><Nullable>enable</Nullable></PropertyGroup>
  <ItemGroup>
    <PackageReference Include="CsVerify" Version="$version" />
    <PackageReference Include="Acme.Tally" Version="$version" />
  </ItemGroup>
</Project>
PROJECT
printf 'using Acme;\nusing CsVerify;\npublic static class Program2\n{\n    public static int Three() { Spec.Ensures<int>(r => r == 3); var t = new Tally(); t.Add(3); return t.Count; }\n}\n' > Acme.App/Program2.cs
dotnet build Acme.Tally -p:CsVerifyEnabled=true | tee tally.txt
grep -F "the contracts of 3 member(s)" tally.txt
dotnet pack Acme.Tally -c Release -p:Version="$version" -p:CsVerifyEnabled=true
dotnet build Acme.App -p:CsVerifyEnabled=true | tee tallied.txt
grep -F "csverify: 1 of 1 methods verified" tallied.txt
if ls Acme.App/bin/Debug/net10.0 | grep -F "Acme.Tally.Spec"; then
    echo "error: the spec assembly is in the program's output" >&2
    exit 1
fi
# (a call that breaks a contract is an error; and the same from the command line)
printf 'public static class Broken { public static void None(Acme.Tally t) { t.Add(0); } }\n' > Acme.App/Broken.cs
if dotnet csverify Acme.App/Acme.App.csproj > untallied.txt 2>&1; then
    echo "error: a call that breaks a packed contract verifies" >&2
    exit 1
fi
grep -F "CSV1001" untallied.txt
rm -r Acme.Tally Acme.App

# a layered solution (samples/Layered): a domain project and a data project, excluded, and the application, verified,
# with the others as projects of their own that its compilation references. Every method of it verifies. (Under
# Shop, for its NuGet.config, its CsVerify version and its tools)
cp -R "$repo/samples/Layered" Layered
dotnet build Layered/Layered.App -p:CsVerifyEnabled=true 2>&1 | tee layered.txt
grep -F "csverify: 18 of 18 methods verified" layered.txt
# (the same from the command line, the solution as an argument: its excluded projects left out)
dotnet csverify Layered/Layered.slnx 2>&1 | tee layered-solution.txt
grep -F "csverify: 18 of 18 methods verified" layered-solution.txt
# (App alone, the others built before: their descriptions as complete, Model's InternalsVisibleTo among them, #116)
# (which its options say: with no cache, it is verified again)
dotnet build Layered/Layered.App --no-restore --no-dependencies -p:CsVerifyEnabled=true -p:CsVerifyCache=false 2>&1 | tee layered-alone.txt
grep -F "csverify: 18 of 18 methods verified" layered-alone.txt
grep -F "AssemblyInfo.cs" Layered/Layered.Model/obj/Debug/net10.0/csverify.project.rsp
tr '\\' '/' < Layered/Layered.App/obj/Debug/net10.0/csverify.rsp > layered-rsp.txt
grep -E -- "--project-reference .*Layered\.Model/obj/Debug/net10\.0/csverify\.project\.rsp" layered-rsp.txt
grep -E -- "--project-reference .*Layered\.Data/obj/Debug/net10\.0/csverify\.project\.rsp" layered-rsp.txt
grep -F -- "--nullable enable" Layered/Layered.Model/obj/Debug/net10.0/csverify.project.rsp

# an EF Core project with the SQLite provider from its package (samples/EfSqlite): the verifier builds EF's own model
# of it, which loads the provider's native library from the packages, on this system. Its lookups verify only by that
# model (a renamed column in an index's filter, a composite index with a shadow foreign key, keys named by constants):
# read from the sources instead, they fail
cp -R "$repo/samples/EfSqlite" EfSqlite
dotnet build EfSqlite -p:CsVerifyEnabled=true 2>&1 | tee efsqlite.txt
grep -F "csverify: 23 of 23 methods verified" efsqlite.txt
if grep -F "couldn't be built" efsqlite.txt; then
    echo "error: EF's model of the SQLite sample wasn't built" >&2
    exit 1
fi
grep -F -- "--native" EfSqlite/obj/Debug/net10.0/csverify.rsp > /dev/null

# the same model in a library project, its context derived from ASP.NET Core Identity's, both projects referencing the
# ASP.NET Core shared framework (samples/EfAspNet): the verifier is given the targeting pack's reference assemblies,
# and loads the shared framework's in their place. Both projects verify, by EF's model. The library references no
# provider (its host, the application, picks the database): its model is built with the verifier's own provider, the
# application's with the provider it references
cp -R "$repo/samples/EfAspNet" EfAspNet
CSVERIFY_EF_MODEL_TRACE=1 dotnet build EfAspNet/App -p:CsVerifyEnabled=true 2>&1 | tee efaspnet.txt
grep -F "csverify: 14 of 14 methods verified" efaspnet.txt
grep -F "csverify: 4 of 4 methods verified" efaspnet.txt
if grep -F "couldn't be built" efaspnet.txt; then
    echo "error: EF's model of the ASP.NET sample wasn't built" >&2
    exit 1
fi
grep -F "EfAspNet.Db: built with the verifier's own provider" efaspnet.txt
grep -F "EfAspNet.Db: built with the program's provider" efaspnet.txt
tr '\\' '/' < EfAspNet/App/obj/Debug/net10.0/csverify.rsp > efaspnet-rsp.txt
grep -E "packs/Microsoft\.AspNetCore\.App\.Ref/.*/ref/" efaspnet-rsp.txt > /dev/null
if grep -iE "sqlite|sqlserver" EfAspNet/Lib/obj/Debug/net10.0/csverify.rsp; then
    echo "error: the ASP.NET sample's library references a provider" >&2
    exit 1
fi

# a library that references EF Core alone, no provider and no relational package (samples/EfCoreOnly): EF's model is
# built with the verifier's own provider and EF's relational package from the packages folder (restored above, of the
# same version). Its lookup verifies only by that model (a unique index over a shadow foreign key)
cp -R "$repo/samples/EfCoreOnly" EfCoreOnly
CSVERIFY_EF_MODEL_TRACE=1 dotnet build EfCoreOnly -p:CsVerifyEnabled=true 2>&1 | tee efcoreonly.txt
grep -F "csverify: 3 of 3 methods verified" efcoreonly.txt
if grep -F "couldn't be built" efcoreonly.txt; then
    echo "error: EF's model of the EF-Core-only sample wasn't built" >&2
    exit 1
fi
grep -F "EfCoreOnly.Db: built with the verifier's own provider" efcoreonly.txt
if grep -F "Relational" EfCoreOnly/obj/Debug/net10.0/csverify.rsp; then
    echo "error: the EF-Core-only sample references EF's relational package" >&2
    exit 1
fi

echo "e2e: OK"
