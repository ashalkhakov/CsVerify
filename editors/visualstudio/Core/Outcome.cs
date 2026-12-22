namespace CsVerify.VisualStudio;

internal enum OutcomeKind
{
    /// <summary>The verifier ran, and its diagnostics replace the last ones.</summary>
    Verified,
    /// <summary>Verified before, and nothing it depends on changed since: what it reported then stands.</summary>
    UpToDate,
    /// <summary>The build failed before the verifier: the compiler's errors, which Visual Studio shows.</summary>
    DoesNotBuild,
    /// <summary>The build ran no verifier: no project of it has the CsVerify package.</summary>
    NotUsed,
}

/// <summary>How a run went, and that in words.</summary>
internal sealed record Outcome(OutcomeKind Kind, string Text)
{
    public static Outcome Of(string name, int exitCode, BuildOutput output, Func<bool> usesCsVerify)
    {
        if (output.Summaries.Count > 0 || output.Findings.Count > 0)
            return new(OutcomeKind.Verified,
                $"{name}: {(output.Summaries.Count > 0 ? string.Join("; ", output.Summaries) : "not verified")}");
        if (exitCode != 0)
            return new(OutcomeKind.DoesNotBuild, $"{name} doesn't build, so it isn't verified: the CsVerify pane of the Output window says why");
        return usesCsVerify()
            ? new(OutcomeKind.UpToDate, $"{name}: up to date")
            : new(OutcomeKind.NotUsed, $"{name} doesn't use CsVerify: reference the CsVerify package to verify it");
    }
}
