using System.Linq;
using Xunit;

namespace CsVerify.Tests
{
    /// <summary>
    /// A tuple taken apart into places: what finds each target is evaluated first, then the value, then each target is
    /// written, in order (C# 12.21.2), whatever the targets are, and whether or not the value branches.
    /// </summary>
    public class DeconstructionTests
    {
        private const string Program = @"#nullable enable
public enum Stage { Open, Done, Broken }
public sealed class Job
{
    public Stage State { get; private set; }
    public string? Note { get; private set; }
    public int Tries;
    private Job? _next;
    public Job(Job? next) { _next = next; }

    public void Finish(bool broke, string? why)
    {
        Spec.Ensures(State == (broke ? Stage.Broken : Stage.Done));
        Spec.Ensures(!broke || Note == null);
        (State, Note) = broke ? (Stage.Broken, (string?)null) : why is not null ? (Stage.Done, why) : (Stage.Done, null);
    }
    public void FinishWrong(bool broke)
    {
        Spec.Ensures(State == Stage.Done);
        (State, Note) = broke ? (Stage.Broken, (string?)null) : (Stage.Done, null);
    }
    public Stage? Last { get; private set; }
    public long? Size;
    public object? Tag;
    public void Close(bool broke, string? why)
    {
        Spec.Ensures(Last == (broke ? Stage.Broken : Stage.Done));
        (Last, Note) = broke ? (Stage.Broken, (string?)null) : why is not null ? (Stage.Done, why) : (Stage.Done, null);
    }
    public void CloseWrong(bool broke)
    {
        Spec.Ensures(Last == null);
        (Last, Note) = broke ? (Stage.Broken, (string?)null) : (Stage.Done, null);
    }
    public void Widen(int n, int? m, Job j)
    {
        Spec.Ensures(Size == m && Tag == j);
        long k;
        (k, Size, Tag) = (n, m, j);
        Spec.Assert(k == n);
    }
    public void Swap(Job other)
    {
        Spec.Ensures(this == other || Tries == Spec.Old(other.Tries) && other.Tries == Spec.Old(Tries));
        (Tries, other.Tries) = (other.Tries, Tries);
    }
    public void SwapWrong(Job other)
    {
        Spec.Ensures(Tries == Spec.Old(Tries));
        (Tries, other.Tries) = (other.Tries, Tries);
    }
    public void ThroughNext(bool b)
    {
        Spec.Requires(_next != null);
        Spec.Ensures(Spec.Old(_next)!.Tries == (b ? 1 : 2));
        (_next!.Tries, _next) = b ? (1, (Job?)null) : (2, null);
    }
    public void MayBeNull(bool b) { (_next!.Tries, Tries) = b ? (1, 2) : (2, 1); }
}
public static class Uses
{
    public static int IndexFirst(int[] a)
    {
        Spec.Requires(a.Length == 3);
        Spec.Ensures(a[0] == 7 && Spec.Result<int>() == 2);
        var i = 0;
        (i, a[i]) = (2, 7);
        return i;
    }
    public static int IndexFirstWrong(int[] a)
    {
        Spec.Requires(a.Length == 3);
        Spec.Ensures(a[2] == 7);
        var i = 0;
        (i, a[i]) = (2, 7);
        return i;
    }
    public static int Nested()
    {
        Spec.Ensures(Spec.Result<int>() == 6);
        int a, b, c;
        (a, (b, c)) = (1, (2, 3));
        return a + b + c;
    }
    public static int NestedWrong()
    {
        Spec.Ensures(Spec.Result<int>() == 5);
        int a, b, c;
        (a, (b, c)) = (1, (2, 3));
        return a + b + c;
    }
    public static int Mixed(Job j)
    {
        Spec.Ensures(Spec.Result<int>() == 4 && j.Tries == 9);
        (var x, j.Tries) = (4, 9);
        return x;
    }
#pragma warning disable CS8600, CS8619, CS8602
    public static int NullKept(string? s)
    {
        string t; int n;
        (t, n) = (s, 1);
        return t.Length + n;
    }
}";

        [Theory]
        [InlineData("Job.Finish")]
        [InlineData("Job.Close")]
        [InlineData("Job.Widen")]
        [InlineData("Job.Swap")]
        [InlineData("Job.ThroughNext")]
        [InlineData("Uses.IndexFirst")]
        [InlineData("Uses.Nested")]
        [InlineData("Uses.Mixed")]
        public void EachPlaceIsWritten(string method)
        {
            var r = Harness.Verify(Program, only: method);
            Assert.True(r.Errors(method.Split('.')[1]).Length == 0, r.Explain(method.Split('.')[1]));
        }

        [Theory]
        [InlineData("Job.FinishWrong", "CSV1002")]
        [InlineData("Job.CloseWrong", "CSV1002")]
        [InlineData("Job.SwapWrong", "CSV1002")]
        [InlineData("Uses.IndexFirstWrong", "CSV1002")]
        [InlineData("Uses.NestedWrong", "CSV1002")]
        [InlineData("Job.MayBeNull", "CSV1013")]
        public void WhatIsNotSo_IsReported(string method, string id)
        {
            Assert.Contains(id, Harness.Verify(Program, only: method).Errors(method.Split('.')[1]));
        }

        [Fact]
        public void ANullTakenApart_IsNotKeptInAVariableThatHoldsNone()
        {
            var r = Harness.Verify(Program, only: "Uses.NullKept");
            Assert.NotEmpty(r.Errors("NullKept"));
        }
    }
}
