namespace CsVerify.VisualStudio;

/// <summary>
/// The runs asked for, one at a time: two builds would write the same obj/ where one project references the other. A run
/// going on verifies what was there when it began, so one asked for meanwhile follows it. It isn't stopped: a build
/// stopped halfway may leave the verifier's cache half written.
/// </summary>
/// <typeparam name="T">How a run went.</typeparam>
internal sealed class Runs<T>(Func<string, Task<T>> run)
{
    private readonly object _gate = new();
    private readonly List<(string Target, TaskCompletionSource<T> Done)> _pending = [];
    private readonly Dictionary<string, CancellationTokenSource> _soon = new(StringComparer.OrdinalIgnoreCase);
    private bool _running;

    /// <summary>Verifies the target, after what is running or was asked for before; done when that run ends.</summary>
    public Task<T> RequestAsync(string target)
    {
        lock (_gate)
        {
            // (a save's delay is over)
            if (_soon.Remove(target, out CancellationTokenSource? timer))
                timer.Cancel();
            foreach ((string pending, TaskCompletionSource<T> pendingDone) in _pending)
            {
                if (string.Equals(pending, target, StringComparison.OrdinalIgnoreCase))
                    return pendingDone.Task;
            }
            var done = new TaskCompletionSource<T>(TaskCreationOptions.RunContinuationsAsynchronously);
            _pending.Add((target, done));
            if (!_running)
            {
                _running = true;
                _ = Task.Run(DrainAsync);
            }
            return done.Task;
        }
    }

    /// <summary>Verifies the target once nothing asked for it for the delay: saving several files at once verifies once.</summary>
    public void RequestSoon(string target, TimeSpan delay)
    {
        var timer = new CancellationTokenSource();
        lock (_gate)
        {
            if (_soon.Remove(target, out CancellationTokenSource? last))
                last.Cancel();
            _soon[target] = timer;
        }
        _ = WaitAsync();

        async Task WaitAsync()
        {
            try
            {
                await Task.Delay(delay, timer.Token).ConfigureAwait(false);
            }
            catch (OperationCanceledException)
            {
                return;
            }
            lock (_gate)
            {
                // (another took its place between the delay's end and here)
                if (!_soon.TryGetValue(target, out CancellationTokenSource? current) || current != timer)
                    return;
            }
            _ = RequestAsync(target);
        }
    }

    private async Task DrainAsync()
    {
        for (;;)
        {
            (string Target, TaskCompletionSource<T> Done) next;
            lock (_gate)
            {
                if (_pending.Count == 0)
                {
                    _running = false;
                    return;
                }
                next = _pending[0];
                _pending.RemoveAt(0);
            }
            try
            {
                next.Done.SetResult(await run(next.Target).ConfigureAwait(false));
            }
            catch (Exception e)
            {
                // (whoever waits for it hears; the next ones run)
                next.Done.SetException(e);
                _ = next.Done.Task.Exception;
            }
        }
    }
}
