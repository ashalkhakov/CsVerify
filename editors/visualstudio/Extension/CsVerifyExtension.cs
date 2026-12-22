// CsVerify in Visual Studio: a project is verified when one of its files is saved (or on the command), by its own build
// with CsVerifyEnabled=true, and the verifier's diagnostics are in the Error List and underlined in the editor.

using Microsoft.Extensions.DependencyInjection;
using Microsoft.ServiceHub.Framework;
using Microsoft.VisualStudio.Extensibility;

namespace CsVerify.VisualStudio;

[VisualStudioContribution]
internal class CsVerifyExtension : Extension
{
    public override ExtensionConfiguration ExtensionConfiguration => new()
    {
        Metadata = new(
            id: "CsVerify.VisualStudio.5b0f3c1e-7a0e-4a55-9c0b-2f6d1c0a7e41",
            version: ExtensionAssemblyVersion,
            publisherName: "Artyom Shalkhakov",
            displayName: "CsVerify",
            description: "Verifies C# with CsVerify when you save, and shows what it can't prove at the code.")
        {
            Icon = "icon.png",
            PreviewImage = "icon.png",
        },
        // (to hear of the saves; until a solution is open, nothing of it runs)
        LoadedWhen = ActivationConstraint.SolutionState(SolutionState.Exists),
    };

    protected override void InitializeServices(IServiceCollection services)
    {
        base.InitializeServices(services);
        services.AddSingleton<Verifier>();
    }

    protected override async Task OnInitializedAsync(VisualStudioExtensibility extensibility, CancellationToken cancellationToken)
    {
        await base.OnInitializedAsync(extensibility, cancellationToken);
        await ServiceProvider.GetRequiredService<Verifier>().StartAsync(extensibility, ServiceProvider.GetRequiredService<IServiceBroker>(), cancellationToken);
    }
}
