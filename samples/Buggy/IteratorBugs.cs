using System.Collections.Generic;
using CsVerify;

namespace Samples.Buggy
{
    public sealed class Progress { public int Done; }

    public static class IteratorBugs
    {
        // BUG: a consumer that stops at the first item runs the finally before anything is counted (CSV1009)
        public static IEnumerable<int> Counted(int[] items, Progress progress)
        {
            Spec.Modifies(ObjSet.Of(progress));
            int count = 0;
            try
            {
                foreach (var item in items)
                {
                    Spec.Invariant(0 <= count && count <= 1000);
                    yield return item;
                    if (count < 1000) count++;
                }
            }
            finally { progress.Done = 1000 / count; }
        }

        private static IEnumerable<int> Tracked(Progress progress)
        {
            Spec.Modifies(ObjSet.Of(progress));
            try { yield return 1; yield return 2; }
            finally { progress.Done = -1; }
        }

        // BUG: leaving the loop disposes of the iterator, and its finally writes Done after this does (CSV1002)
        public static int FirstTracked(Progress progress)
        {
            Spec.Modifies(ObjSet.Of(progress));
            Spec.Ensures(progress.Done == 1);
            foreach (var item in Tracked(progress))
            {
                progress.Done = 1;
                return item;
            }
            progress.Done = 1;
            return 0;
        }

        // BUG: a batch is cut past the end of the items when size does not divide their number (CSV1003)
        public static IEnumerable<int> Heads(int[] items, int size)
        {
            Spec.Requires(size > 0 && size <= 100 && items.Length <= 1000000);
            for (int start = 0; start < items.Length; start += size)
            {
                Spec.Invariant(0 <= start && start <= items.Length + size);
                yield return items[start + size - 1];
            }
        }
    }
}
