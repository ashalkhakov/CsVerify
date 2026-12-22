using Microsoft.VisualStudio.Extensibility;
using Microsoft.VisualStudio.Extensibility.Settings;

namespace CsVerify.VisualStudio;

/// <summary>The extension's settings (Tools, Options, CsVerify): the VS Code extension's.</summary>
internal static class SettingDefinitions
{
    [VisualStudioContribution]
    internal static SettingCategory Category { get; } = new("csverify", "CsVerify")
    {
        Description = "Verification of C# with CsVerify.",
    };

    [VisualStudioContribution]
    internal static Setting.Boolean VerifyOnSave { get; } = new("verifyOnSave", "Verify on save", Category, defaultValue: true)
    {
        Description = "Verify a project when one of its C# files is saved.",
    };

    [VisualStudioContribution]
    internal static Setting.Integer Delay { get; } = new("delay", "Delay after a save (ms)", Category, defaultValue: 500)
    {
        Description = "Milliseconds to wait after a save before verifying, so that saving several files verifies once.",
        Minimum = 0,
        Maximum = 600_000,
    };

    [VisualStudioContribution]
    internal static Setting.String DotnetPath { get; } = new("dotnetPath", "dotnet command", Category, defaultValue: "dotnet")
    {
        Description = "The dotnet command that builds and verifies the project.",
    };

    [VisualStudioContribution]
    internal static Setting.String BuildArguments { get; } = new("buildArguments", "Build arguments", Category, defaultValue: "")
    {
        Description = "More arguments for the build, e.g. -c Release or \"-p:CsVerifyArgs=--checks null\".",
    };
}
