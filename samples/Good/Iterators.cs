// Written for this repository, to show iterators: a yield return method hands control to its consumer at each yield,
// and the consumer may never come back. Whichever way its loop is left, disposal runs the finally blocks around the
// yield the iterator stopped at, and nothing after them: that is what the finally blocks here are checked for.
using System;
using System.Collections.Generic;
using CsVerify;

namespace IteratorsSample
{
    /// <summary>What an iterator leaves behind for whoever wants to know how far it got.</summary>
    public sealed class Report { public long Last; }

    public static class Sequences
    {
        /// <summary>Slices of at most size elements. Each is checked where it is cut, however few the consumer takes.</summary>
        public static IEnumerable<int[]> InBatches(int[] items, int size)
        {
            Spec.Requires(size > 0);
            for (int start = 0; start < items.Length;)
            {
                Spec.Invariant(0 <= start && start <= items.Length);
                Spec.Decreases(items.Length - start);
                int count = Math.Min(size, items.Length - start);
                var batch = new int[count];
                for (int i = 0; i < count; i++)
                {
                    Spec.Invariant(0 <= i && i <= count && batch.Length == count && start + count <= items.Length);
                    batch[i] = items[start + i];
                }
                yield return batch;
                start += count;
            }
        }

        /// <summary>An endless sequence: its consumer decides when to stop.</summary>
        public static IEnumerable<int> Collatz(int from)
        {
            Spec.Requires(from > 0);
            int n = from;
            while (true)
            {
                Spec.Invariant(n > 0);
                yield return n;
                if (n % 2 == 0) n /= 2;
                else if (n <= (int.MaxValue - 1) / 3) n = 3 * n + 1;
                else yield break;
            }
        }

        /// <summary>
        /// The average of what has come so far, for at most a thousand items. The finally runs wherever the consumer
        /// stops, before the first item too, when there is nothing to divide by.
        /// </summary>
        public static IEnumerable<long> Averages(IEnumerable<int> items, Report report)
        {
            Spec.Modifies(ObjSet.Of(report));
            long sum = 0;
            int count = 0;
            try
            {
                foreach (var item in items)
                {
                    Spec.Invariant(0 <= count && count <= 1000 && -(1L << 31) * count <= sum && sum <= (1L << 31) * count);
                    if (count == 1000) yield break;
                    sum += item;
                    count++;
                    yield return sum / count;
                }
            }
            finally
            {
                report.Last = count == 0 ? 0 : sum / count;
            }
        }

        /// <summary>A search that leaves the loop as it finds something: what the loop knows is what it returns.</summary>
        public static int FirstPositive(IEnumerable<int> items)
        {
            Spec.Ensures<int>(r => r >= 0);
            foreach (var item in items)
            {
                if (item > 0) return item;
            }
            return 0;
        }

        public static int Peak(int from, int steps)
        {
            Spec.Requires(from > 0 && steps >= 0);
            Spec.Ensures<int>(r => r >= from);
            int peak = from;
            foreach (var n in Collatz(from))
            {
                Spec.Invariant(peak >= from && steps >= 0);
                if (steps == 0) break;
                steps--;
                if (n > peak) peak = n;
            }
            return peak;
        }
    }
}
