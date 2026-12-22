// The extension in Visual Studio: unpacks its .vsix in an instance of its own (a root suffix, apart from the user's
// settings and extensions), opens a solution of two projects there, and saves files by Visual Studio's automation: the
// verifier's errors are to be in the Error List, at the code, and to go when it is fixed. The projects use this
// repository's build of the verifier and its targets (build src/CsVerify.Verifier and src/CsVerify.Spec first, and the
// extension, in Release).
//
//   dotnet run --project editors/visualstudio/Integration [-- [--install] [<Visual Studio's folder>]]
//
// With --install it is installed as a user installs it, for the Visual Studio there is, by an administrator: in CI.

using System.Diagnostics;
using System.IO;
using System.IO.Compression;
using System.Runtime.InteropServices;
using System.Runtime.InteropServices.ComTypes;
using System.Windows.Automation;
using System.Xml.Linq;
using EnvDTE80;
using Process = System.Diagnostics.Process;

bool install = args.Contains("--install");
args = [.. args.Where(a => a != "--install")];
string suffix = install ? "" : "CsVerifyTest";
string instance = install ? "" : $"/RootSuffix {suffix} ";
string repo = AppContext.BaseDirectory;
while (!File.Exists(Path.Combine(repo, "CsVerify.sln")))
    repo = Path.GetDirectoryName(repo) ?? throw new Exception("not in the repository");
string Built(string file, string how) => File.Exists(Path.Combine(repo, file)) ? Path.Combine(repo, file) : throw new Exception($"{file} isn't built: {how}");
string targets = Built("src/CsVerify.Verifier/bin/Release/net10.0/build/CsVerify.Verifier.targets", "dotnet build src/CsVerify.Verifier -c Release");
string spec = Built("src/CsVerify.Spec/bin/Release/net10.0/CsVerify.Spec.dll", "dotnet build src/CsVerify.Spec -c Release");
string vsix = Built("editors/visualstudio/Extension/bin/Release/CsVerify.VisualStudio.vsix", "dotnet build editors/visualstudio/Extension -c Release");

string vswhere = Path.Combine(Environment.GetFolderPath(Environment.SpecialFolder.ProgramFilesX86), "Microsoft Visual Studio", "Installer", "vswhere.exe");
// (not every product of its family: SQL Server Management Studio is one)
string visualStudio = args.Length > 0 ? args[0]
    : Output(vswhere, "-latest -products Microsoft.VisualStudio.Product.Community Microsoft.VisualStudio.Product.Professional Microsoft.VisualStudio.Product.Enterprise -property installationPath");
string ide = Path.Combine(visualStudio, "Common7", "IDE");
Log($"Visual Studio: {visualStudio} ({FileVersionInfo.GetVersionInfo(Path.Combine(ide, "devenv.exe")).ProductVersion})");

// (the instance's folder of extensions)
string installed = Path.Combine(Environment.GetFolderPath(Environment.SpecialFolder.LocalApplicationData), "Microsoft", "VisualStudio",
    Output(vswhere, $"-path \"{visualStudio}\" -property installationVersion").Split('.')[0] + ".0_" +
    Output(vswhere, $"-path \"{visualStudio}\" -property instanceId") + suffix, "Extensions", "CsVerify");

string root = Directory.CreateTempSubdirectory("csverify-vs-").FullName;
Process? devenv = null;
dynamic? automation = null;
int exitCode = 1;
var main = new Thread(() =>
{
    try
    {
        Run();
        Log("OK");
        exitCode = 0;
    }
    catch (Exception e)
    {
        Log(e.ToString());
        try
        {
            Log("the CsVerify pane:\n" + Pane());
            Picture("failed");
        }
        catch (Exception why)
        {
            Log($"no pane: {why.Message}");
        }
    }
});
// (COM's message filter, which waits while Visual Studio is busy, is a single-threaded apartment's)
main.SetApartmentState(ApartmentState.STA);
main.Start();
main.Join();
devenv?.Kill(entireProcessTree: true);
devenv?.WaitForExit();
try
{
    Directory.Delete(root, recursive: true);
}
catch (Exception e) when (e is IOException or UnauthorizedAccessException)
{
    Log($"{root} is left: {e.Message}");
}
return exitCode;

void Run()
{
    string solution = Workspace();
    string calls = Path.Combine(root, "App", "Calls.cs"), project = Path.Combine(root, "App", "App.csproj");

    if (install)
        Install();
    else
        Unpack();
    // (a new instance asks to sign in and for its settings: not when it is started once with these, to end at once)
    StartOnce("/ResetSettings General /Command File.Exit");
    if (!install)
        Enable();
    StartOnce("/UpdateConfiguration");
    Log("Visual Studio is set up");
    string log = Environment.GetEnvironmentVariable("CSVERIFY_PICTURES") is { Length: > 0 } folder ? $" /Log \"{Path.Combine(folder, "activity.xml")}\"" : "";
    devenv = Start($"{instance}\"{solution}\" /NoSplash{log}");
    MessageFilter.Register();
    dynamic dte = automation = Wait("Visual Studio's automation", 300, () => Automation(devenv.Id));
    Wait("the solution", 120, () => (bool)dte.Solution.IsOpen && (int)dte.Solution.Projects.Count == 2 ? "" : null);
    Log("the solution is open");
    dte.ExecuteCommand("View.ErrorList");

    // (a call on two lines, whose precondition fails, and an index that may be out of range. The extension is loaded some
    // time after the solution: the file is saved again until it hears)
    string text = """
        using CsVerify;
        namespace App;
        public static class Calls
        {
            static int Half(int n) { Spec.Requires(n > 0); return n / 2; }
            public static int Use(int m)
            {
                return Half(
                    m);
            }
            public static int First(int[] a) => a[0];
        }

        """;
    List<Reported> items = [];
    for (int attempt = 1; ; attempt++)
    {
        Save(dte, calls, text + new string('\n', attempt));
        try
        {
            items = Wait("the verifier's errors", 20, () => Errors(dte) is { Count: >= 3 } found ? found : null);
            break;
        }
        catch (TimeoutException) when (attempt < 8)
        {
            Log($"saved, and nothing yet; the CsVerify pane:\n{Pane()}");
        }
    }
    items.ForEach(i => Log($"  {i}"));
    // (a project's own, CSV1000, is on its file)
    Equal(3, items.Count);
    Reported call = items.Single(i => i.Text.StartsWith("'Half( m)' might throw"));
    Equal((calls, 8, 16), (call.File, call.Line, call.Column));
    Reported index = items.Single(i => i.Text.StartsWith("index in 'a[0]'"));
    Equal((calls, 11, 41), (index.File, index.Line, index.Column));
    Equal(project, items.Single(i => i.Text.StartsWith("App is not verified")).File);
    Picture("errors");

    // fixed: they go, the project's too
    Save(dte, calls, """
        using CsVerify;
        namespace App;
        public static class Calls
        {
            static int Half(int n) { Spec.Requires(n > 0); return n / 2; }
            public static int Use(int m)
            {
                Spec.Requires(m > 0);
                return Half(m);
            }
            public static int First(int[] a) { Spec.Requires(a.Length > 0); return a[0]; }
        }

        """);
    Wait("the errors to go", 90, () => Errors(dte).Count == 0 ? "" : null);
    Log("fixed: no errors");

    // the commands, on the errors again. (The solution's: both projects, the one without CsVerify too)
    Save(dte, calls, text);
    Wait("the errors again", 90, () => Errors(dte).Count == 3 ? "" : null);
    foreach (string command in new[] { "Verify Solution with CsVerify", "Verify Project with CsVerify" })
    {
        Command("Clear CsVerify Diagnostics");
        Wait("them to be cleared", 30, () => Errors(dte).Count == 0 ? "" : null);
        Command(command);
        Wait($"the errors of {command}", 90, () => Errors(dte).Count == 3 ? "" : null);
        Log($"{command}: the errors");
    }

    // (closed, its errors go with it)
    dte.Solution.Close(false);
    Wait("the closed solution's errors to go", 30, () => Errors(dte).Count == 0 ? "" : null);
    Log("closed: no errors");
}

void StartOnce(string arguments)
{
    using Process p = Start(instance + arguments);
    if (p.WaitForExit(TimeSpan.FromMinutes(5)))
        return;
    p.Kill(entireProcessTree: true);
    throw new Exception($"Visual Studio doesn't end: {arguments}");
}

Process Start(string arguments)
{
    var start = new ProcessStartInfo(Path.Combine(ide, "devenv.exe"), arguments) { UseShellExecute = false };
    // (the .NET this runs on isn't Visual Studio's to have)
    foreach (string name in start.Environment.Keys.Where(k => k.StartsWith("DOTNET_") || k.StartsWith("MSBuild", StringComparison.OrdinalIgnoreCase)).ToArray())
        start.Environment.Remove(name);
    return Process.Start(start)!;
}

string Workspace()
{
    void Write(string file, string text)
    {
        string path = Path.Combine(root, file);
        Directory.CreateDirectory(Path.GetDirectoryName(path)!);
        File.WriteAllText(path, text);
    }
    // (nothing of a folder above)
    Write("Directory.Build.props", "<Project />");
    Write("Directory.Build.targets", "<Project />");
    Write("App/App.csproj", $"""
        <Project Sdk="Microsoft.NET.Sdk">
          <PropertyGroup><TargetFramework>net10.0</TargetFramework><Nullable>enable</Nullable></PropertyGroup>
          <ItemGroup><Reference Include="{spec}" /></ItemGroup>
          <Import Project="{targets}" />
        </Project>
        """);
    Write("App/Calls.cs", "namespace App;\npublic static class Calls\n{\n}\n");
    Write("Plain/Plain.csproj", "<Project Sdk=\"Microsoft.NET.Sdk\"><PropertyGroup><TargetFramework>net10.0</TargetFramework></PropertyGroup></Project>");
    Write("Plain/Rows.cs", "public static class Rows { public static int First(int[] a) => a[0]; }\n");
    Output("dotnet", "new sln --format sln -n All", root);
    Output("dotnet", "sln All.sln add App Plain", root);
    return Path.Combine(root, "All.sln");
}

// Has the Visual Studio Installer install the extension, as opening its .vsix does (VSIXInstaller hands it one of this
// model): for all users, so by an administrator. Without its window it takes one in a .vsconfig only
void Install()
{
    string config = Path.Combine(root, "extension.vsconfig");
    File.WriteAllText(config, $$"""{ "version": "1.0", "components": [], "extensions": [ "{{Path.GetFullPath(vsix).Replace("\\", "\\\\")}}" ] }""");
    using Process p = Process.Start(new ProcessStartInfo(Path.Combine(Path.GetDirectoryName(vswhere)!, "setup.exe"),
        $"modify --installPath \"{visualStudio}\" --config \"{config}\" --allowUnsignedExtensions --quiet --norestart --force") { UseShellExecute = false })!;
    bool ended = p.WaitForExit(TimeSpan.FromMinutes(10));
    // (3010: Windows is to be restarted)
    if (!ended || p.ExitCode is not (0 or 3010))
        throw new Exception($"the Visual Studio Installer: {(ended ? $"exit code {p.ExitCode}" : "doesn't end")}");
    string[] places = Directory.Exists(Path.Combine(ide, "VSExtensions"))
        ? Directory.GetFiles(Path.Combine(ide, "VSExtensions"), "CsVerify.VisualStudio.dll", SearchOption.AllDirectories) : [];
    if (places.Length == 0)
        throw new Exception("the Visual Studio Installer ended, and the extension isn't in Visual Studio's folder");
    Log($"the extension is installed in {Path.GetDirectoryName(places[0])}");
}

// Unpacks the extension into the instance's own folder, as Visual Studio does to debug one: no
// administrator, and nothing in the user's own Visual Studio
void Unpack()
{
    if (Directory.Exists(installed))
        Directory.Delete(installed, recursive: true);
    ZipFile.ExtractToDirectory(vsix, installed);
    Log($"the extension is in {installed}");
}

// ... and tells the instance of it, in its private registry
void Enable()
{
    XElement identity = XDocument.Load(Path.Combine(installed, "extension.vsixmanifest")).Descendants().First(e => e.Name.LocalName == "Identity");
    Output(Path.Combine(ide, "VsRegEdit.exe"), $"set \"{visualStudio}\" {suffix} HKCU ExtensionManager\\EnabledExtensions " +
        $"\"{identity.Attribute("Id")!.Value},{identity.Attribute("Version")!.Value}\" string \"{installed}\\\\\"");
    File.WriteAllText(Path.Combine(Path.GetDirectoryName(installed)!, "extensions.configurationchanged"), "");
}

// the verifier's errors in the Error List (the C# compiler's and the analyzers' aren't the extension's)
List<Reported> Errors(dynamic dte)
{
    var found = new List<Reported>();
    ErrorItems items = ((DTE2)dte).ToolWindows.ErrorList.ErrorItems;
    for (int i = 1; i <= items.Count; i++)
    {
        ErrorItem e = items.Item(i);
        string text = e.Description;
        if (text.Contains("might ") || text.Contains("is not verified"))
            found.Add(new Reported(e.FileName, e.Line, e.Column, text));
    }
    return found;
}

// the extension's output
string Pane()
{
    dynamic panes = automation!.Windows.Item("{34E76E81-EE4A-11D0-AE2E-00A0C90FFFC3}").Object.OutputWindowPanes;
    var names = new List<string>();
    for (int i = 1; i <= (int)panes.Count; i++)
    {
        dynamic pane = panes.Item(i);
        names.Add(pane.Name);
        if (pane.Name == "CsVerify")
            return pane.TextDocument.StartPoint.CreateEditPoint().GetText(pane.TextDocument.EndPoint);
    }
    return $"(none; there are {string.Join(", ", names)})";
}

void Save(dynamic dte, string file, string text)
{
    dynamic document = dte.ItemOperations.OpenFile(file).Document;
    dynamic lines = document.Object("TextDocument");
    lines.StartPoint.CreateEditPoint().ReplaceText(lines.EndPoint, text, 0);
    document.Save();
}

// chooses it in the menu Extensions, CsVerify, as a user does (an extension's command has no name to execute it by, and the
// menu is empty until it is opened)
void Command(string text)
{
    AutomationElement window = AutomationElement.FromHandle((nint)(long)automation!.MainWindow.HWnd);
    foreach (string name in new[] { "Extensions", "CsVerify" })
    {
        object menu = Wait($"the menu {name}", 30, () => Item(name)).GetCurrentPattern(ExpandCollapsePattern.Pattern);
        ((ExpandCollapsePattern)menu).Expand();
    }
    object item = Wait($"{text} in the menu", 30, () => Item(text)).GetCurrentPattern(InvokePattern.Pattern);
    ((InvokePattern)item).Invoke();

    // (an open menu is a window of its own, a child of the main one or of the desktop)
    AutomationElement? Item(string name)
    {
        var condition = new AndCondition(
            new PropertyCondition(AutomationElement.ControlTypeProperty, ControlType.MenuItem),
            new PropertyCondition(AutomationElement.NameProperty, name));
        if (window.FindFirst(TreeScope.Descendants, condition) is { } found)
            return found;
        var windows = AutomationElement.RootElement.FindAll(TreeScope.Children, new PropertyCondition(AutomationElement.ProcessIdProperty, devenv!.Id));
        return windows.Cast<AutomationElement>().Select(w => w.FindFirst(TreeScope.Descendants, condition)).FirstOrDefault(e => e != null);
    }
}

object? Automation(int process)
{
    if (devenv!.HasExited)
        throw new Exception($"Visual Studio ended with exit code {devenv.ExitCode}");
    Marshal.ThrowExceptionForHR(Ole.GetRunningObjectTable(0, out IRunningObjectTable table));
    Marshal.ThrowExceptionForHR(Ole.CreateBindCtx(0, out IBindCtx context));
    table.EnumRunning(out IEnumMoniker monikers);
    var next = new IMoniker[1];
    while (monikers.Next(1, next, 0) == 0)
    {
        next[0].GetDisplayName(context, null, out string name);
        if (name.StartsWith("!VisualStudio.DTE.") && name.EndsWith($":{process}"))
        {
            table.GetObject(next[0], out object dte);
            return dte;
        }
    }
    return null;
}

// (to look at by hand: only where CSVERIFY_PICTURES names a folder, and the session has a screen)
void Picture(string name)
{
    if (Environment.GetEnvironmentVariable("CSVERIFY_PICTURES") is not { Length: > 0 } folder)
        return;
    automation!.MainWindow.WindowState = 2; // (vsWindowStateMaximize)
    automation.MainWindow.Activate();
    automation.ExecuteCommand("View.ErrorList");
    Thread.Sleep(3000);
    string file = Path.Combine(folder, name + ".png");
    Output("powershell", "-NoProfile -Command \"Add-Type -AssemblyName System.Windows.Forms,System.Drawing; $b=[Windows.Forms.SystemInformation]::VirtualScreen; " +
        "$i=New-Object Drawing.Bitmap $b.Width,$b.Height; [Drawing.Graphics]::FromImage($i).CopyFromScreen($b.Location,[Drawing.Point]::Empty,$b.Size); $i.Save('" + file + "')\"");
}

T Wait<T>(string what, int seconds, Func<T?> get) where T : class
{
    var watch = Stopwatch.StartNew();
    while (watch.Elapsed < TimeSpan.FromSeconds(seconds))
    {
        try
        {
            if (get() is { } found)
                return found;
        }
        catch (COMException e) when (e.HResult is unchecked((int)0x80010001) or unchecked((int)0x8001010A))
        {
            // (busy: later)
        }
        Thread.Sleep(500);
    }
    throw new TimeoutException($"waited {seconds} s for {what}");
}

static void Equal<T>(T expected, T actual)
{
    if (!EqualityComparer<T>.Default.Equals(expected, actual))
        throw new Exception($"expected {expected}, was {actual}");
}

static string Output(string file, string arguments, string? folder = null)
{
    using Process p = Process.Start(new ProcessStartInfo(file, arguments) { RedirectStandardOutput = true, UseShellExecute = false, WorkingDirectory = folder ?? "" })!;
    string output = p.StandardOutput.ReadToEnd();
    p.WaitForExit();
    return p.ExitCode == 0 ? output.Trim() : throw new Exception($"{file} {arguments}: exit code {p.ExitCode}\n{output}");
}

static void Log(string text) => Console.WriteLine($"{DateTime.Now:HH:mm:ss} {text}");

internal sealed record Reported(string File, int Line, int Column, string Text);

internal static class Ole
{
    [DllImport("ole32.dll")]
    public static extern int GetRunningObjectTable(int reserved, out IRunningObjectTable table);
    [DllImport("ole32.dll")]
    public static extern int CreateBindCtx(int reserved, out IBindCtx context);
}

[ComImport, Guid("00000016-0000-0000-C000-000000000046"), InterfaceType(ComInterfaceType.InterfaceIsIUnknown)]
internal interface IOleMessageFilter
{
    [PreserveSig] int HandleInComingCall(int type, nint caller, int ticks, nint info);
    [PreserveSig] int RetryRejectedCall(nint callee, int ticks, int type);
    [PreserveSig] int MessagePending(nint callee, int ticks, int type);
}

/// <summary>Asks again when Visual Studio is busy and rejects a call.</summary>
internal sealed class MessageFilter : IOleMessageFilter
{
    [DllImport("ole32.dll")]
    private static extern int CoRegisterMessageFilter(IOleMessageFilter filter, out IOleMessageFilter? last);
    public static void Register() => Marshal.ThrowExceptionForHR(CoRegisterMessageFilter(new MessageFilter(), out _));
    public int HandleInComingCall(int type, nint caller, int ticks, nint info) => 0;
    // (again in a quarter of a second, for a minute)
    public int RetryRejectedCall(nint callee, int ticks, int type) => ticks < 60_000 ? 250 : -1;
    public int MessagePending(nint callee, int ticks, int type) => 2;
}
