using System.Linq;
using Xunit;

namespace CsVerify.Tests
{
    /// <summary>ObjSet.Any&lt;T&gt;(): every object there is of a type, in a frame of a method that doesn't say which it changes.</summary>
    public class FrameOfTypeTests
    {
        private const string Common = @"using System; using System.Collections.Generic; using CsVerify;
public class Order { public int Total; public Order? Next; }
public sealed class Urgent : Order { public int Level; }
public sealed class Client { public int Orders; public Order? Last; }
public sealed record Line(Order Of, int Count);
public interface IPriced { int Price { get; set; } }
public sealed class Ware : IPriced { public int Price { get; set; } }
";

        [Fact]
        public void AFrameOfAType_AllowsItsObjects_AndNoOthers()
        {
            var r = Harness.Verify(Common + @"
public static class P
{
    public static void Last(Client c) { Spec.Modifies(ObjSet.Any<Order>()); if (c.Last != null) c.Last.Total = 0; }
    public static void Each(Order[] os) { Spec.Modifies(ObjSet.Any<Order>()); foreach (var o in os) if (o != null) o.Total = 1; }
    public static void EachOfList(List<Order> os) { Spec.Modifies(ObjSet.Any<Order>()); foreach (var o in os) o.Total = 1; }
    public static void Indexed(List<Order> os, Dictionary<int, Order> d, Order[] a)
    {
        Spec.Requires(os.Count > 0 && d.ContainsKey(1) && a.Length > 0);
        Spec.Modifies(ObjSet.Any<Order>());
        os[0].Total = 1;
        d[1].Total = 1;
        if (a[0] != null) a[0].Total = 1;
        foreach (var v in d.Values) v.Total = 1;
    }
    public static void Projected(Order o, Client c) { Spec.Modifies(ObjSet.Any<Order>()); var x = new { Order = o, Client = c }; x.Order.Total = 1; }
    public static void Tupled((Order First, Client Second) x) { Spec.Modifies(ObjSet.Any<Order>()); x.First.Total = 1; }
    public static void Deconstructed((Order First, Client Second) x) { Spec.Modifies(ObjSet.Any<Order>()); var (o, c) = x; o.Total = 1; }
    public static void Paired(Dictionary<int, Order> d) { Spec.Modifies(ObjSet.Any<Order>()); foreach (var p in d) p.Value.Total = 1; }
    public static void Recorded(Line l) { Spec.Modifies(ObjSet.Any<Order>()); l.Of.Total = 1; }
    public static void AnotherProjected(Order o, Client c) { Spec.Modifies(ObjSet.Any<Order>()); var x = new { Order = o, Client = c }; x.Client.Orders = 1; }
    public static void Chain(Order? o) { Spec.Modifies(ObjSet.Any<Order>()); while (o != null) { o.Total = 1; o = o.Next; } }
    public static void Derived(Urgent u) { Spec.Modifies(ObjSet.Any<Order>()); u.Level = 1; u.Total = 2; }
    public static void Priced(Ware w) { Spec.Modifies(ObjSet.Any<IPriced>()); w.Price = 1; }
    public static void Both(Client c) { Spec.Modifies(ObjSet.Of(c).Union(ObjSet.Any<Order>())); c.Orders = 1; if (c.Last != null) c.Last.Total = 0; }
    public static void Calls(Client c) { Spec.Modifies(ObjSet.Any<Order>()); Last(c); }
    public static void CallsNarrow(Order o) { Spec.Modifies(ObjSet.Any<Order>()); Zero(o); }
    public static void Zero(Order o) { Spec.Modifies(ObjSet.Of(o)); o.Total = 0; }

    public static void AnotherType(Client c) { Spec.Modifies(ObjSet.Any<Order>()); c.Orders = 1; }
    public static void Base(Order o) { Spec.Modifies(ObjSet.Any<Urgent>()); o.Total = 1; }
    public static void CallsWider(Order o, Client c) { Spec.Modifies(ObjSet.Of(o)); Last(c); }
    public static void AnArray(int[] a) { Spec.Requires(a.Length > 0); Spec.Modifies(ObjSet.Any<Order>()); a[0] = 1; }
}");
            foreach (var m in new[] { "Last", "Each", "EachOfList", "Indexed", "Projected", "Tupled", "Deconstructed", "Paired", "Recorded", "Chain", "Derived", "Priced", "Both", "Calls", "CallsNarrow", "Zero" })
            {
                Assert.True(r.Errors("P." + m).Length == 0, m + r.Explain("P." + m));
            }
            foreach (var m in new[] { "AnotherType", "AnotherProjected", "Base", "CallsWider", "AnArray" })
            {
                Assert.True(r.Errors("P." + m).SequenceEqual(new[] { "CSV1017" }), m + r.Explain("P." + m));
            }
        }

        [Fact]
        public void ACallersFacts_OfOtherTypesStay_AndOfThatTypeAreForgotten()
        {
            var r = Harness.Verify(Common + @"
public interface IOrders { void Settle(int id); }
public sealed class Orders : IOrders
{
    private readonly Client c = new();
    public void Settle(int id) { Spec.Modifies(ObjSet.Any<Order>()); if (c.Last != null) c.Last.Total = id; }
}
[ContractClassFor(typeof(IOrders))]
internal abstract class OrdersContract : IOrders { public void Settle(int id) { Spec.Modifies(ObjSet.Any<Order>()); } }
public interface IWriters { void Close(int id); }
[ContractClassFor(typeof(IWriters))]
internal abstract class WritersContract : IWriters { public void Close(int id) { Spec.Modifies(ObjSet.Any<MarshalByRefObject>()); } }
public static class Q
{
    public static void OtherType(IOrders s, Client c) { Spec.Requires(c.Orders == 3); s.Settle(1); Spec.Assert(c.Orders == 3); }
    public static void AnArray(IOrders s, int[] a) { Spec.Requires(a.Length > 0 && a[0] == 3); s.Settle(1); Spec.Assert(a[0] == 3); }
    public static void AList(IOrders s, List<int> l) { Spec.Requires(l.Count == 3); s.Settle(1); Spec.Assert(l.Count == 3); }
    public static void NoneFalse(IWriters s, System.IO.TextWriter w) { s.Close(1); Spec.Assert(false); }
    public static void SameType(IOrders s, Order o) { Spec.Requires(o.Total == 3); s.Settle(1); Spec.Assert(o.Total == 3); }
    public static void Below(IOrders s, Urgent o) { Spec.Requires(o.Level == 3); s.Settle(1); Spec.Assert(o.Level == 3); }
    public static void MadeHere(IOrders s) { var o = new Order { Total = 3 }; s.Settle(1); Spec.Assert(o.Total == 3); }
    public static void NothingFalse(IOrders s, Order o) { s.Settle(1); var n = new Order(); s.Settle(2); Spec.Assert(false); }
}");
            foreach (var m in new[] { "OtherType", "AnArray", "AList" })
            {
                Assert.True(r.Errors("Q." + m).Length == 0, m + r.Explain("Q." + m));
            }
            Assert.True(r.Errors("Orders.Settle").Length == 0, r.Explain("Orders.Settle"));
            foreach (var m in new[] { "SameType", "Below", "MadeHere", "NothingFalse", "NoneFalse" })
            {
                Assert.True(r.Errors("Q." + m).SequenceEqual(new[] { "CSV1004" }), m + r.Explain("Q." + m));
            }
        }

        /// <summary>ObjSet.Any&lt;object&gt;(): a method that runs code it is given may change anything, and its callers keep nothing.</summary>
        [Fact]
        public void AFrameOfEveryObject_AllowsAnyCode_AndItsCallersForgetAll()
        {
            var r = Harness.Verify(Common + @"
public interface IRunner { void Run(Action<Client> act, Client c); }
[ContractClassFor(typeof(IRunner))]
internal abstract class RunnerContract : IRunner
{
    public void Run(Action<Client> act, Client c) { Spec.Requires(Spec.Total(act)); Spec.Modifies(ObjSet.Any<object>()); }
}
public sealed class Runner : IRunner
{
    public static int Ran;
    private readonly IServiceProvider services;
    public Runner(IServiceProvider services) { this.services = services; }
    public void Run(Action<Client> act, Client c) { services.GetService(typeof(int)); Unframed(c); act(c); c.Orders = 1; Ran = 1; }
    private void Unframed(Client c) { services.GetService(typeof(int)); c.Orders = 2; }
}
public static class S
{
    public static void Everything(int[] a, List<int> l, Order o) { Spec.Requires(a.Length > 0); Spec.Modifies(ObjSet.Any<object>()); a[0] = 1; l.Add(1); o.Total = 1; }
    public static void Within(IRunner r, Client c) { Spec.Modifies(ObjSet.Any<object>()); r.Run(x => { }, c); }
    public sealed class Refused : Exception { public static int Told; public override string Message { get { Told++; return """"; } } }
    public static string TypeOf(Exception e) { Spec.Modifies(ObjSet.Empty); return e.GetType().Name; }
    public static void Made(IRunner r, Client c) { r.Run(x => { }, c); var n = new Order { Total = 3 }; Spec.Assert(n.Total == 3); }

    public static void Narrow(IRunner r, Client c) { Spec.Modifies(ObjSet.Any<Order>().Union(ObjSet.Any<Client>())); r.Run(x => { }, c); }
    public static void NarrowDelegate(Action<Client> act, Client c) { Spec.Requires(Spec.Total(act)); Spec.Modifies(ObjSet.Any<Client>()); act(c); }
    public static void NarrowLibrary(IServiceProvider s) { Spec.Modifies(ObjSet.Any<Client>()); s.GetService(typeof(int)); }

    public static void AField(IRunner r, Client c, Order o) { Spec.Requires(o.Total == 3); r.Run(x => { }, c); Spec.Assert(o.Total == 3); }
    public static void AnArray(IRunner r, Client c, int[] a) { Spec.Requires(a.Length > 0 && a[0] == 3); r.Run(x => { }, c); Spec.Assert(a[0] == 3); }
    public static void AList(IRunner r, Client c, List<int> l) { Spec.Requires(l.Count == 3); r.Run(x => { }, c); Spec.Assert(l.Count == 3); }
    public static void AStatic(IRunner r, Client c) { Runner.Ran = 3; r.Run(x => { }, c); Spec.Assert(Runner.Ran == 3); }
    public static void NothingFalse(IRunner r, Client c) { r.Run(x => { }, c); r.Run(x => { }, c); Spec.Assert(false); }
}");
            foreach (var m in new[] { "Runner.Run", "S.Everything", "S.Within", "S.Made", "S.TypeOf" })
            {
                Assert.True(r.Errors(m).Length == 0, m + r.Explain(m));
            }
            foreach (var m in new[] { "Narrow", "NarrowDelegate", "NarrowLibrary" })
            {
                Assert.True(r.Errors("S." + m).SequenceEqual(new[] { "CSV1017" }), m + r.Explain("S." + m));
            }
            foreach (var m in new[] { "AField", "AnArray", "AList", "AStatic", "NothingFalse" })
            {
                Assert.True(r.Errors("S." + m).SequenceEqual(new[] { "CSV1004" }), m + r.Explain("S." + m));
            }
        }

        /// <summary>A lambda knows of the delegates it captures what its method's contract says, an interface's too; a null one asks nothing.</summary>
        [Fact]
        public void ALambda_KnowsWhatItsMethodInheritsOfItsDelegates()
        {
            var r = Harness.Verify(Common + @"
public interface IRetry { void Retry(Action attempt, Action? onConflict = null); void Weak(Action attempt); }
[ContractClassFor(typeof(IRetry))]
internal abstract class RetryContract : IRetry
{
    public void Retry(Action attempt, Action? onConflict = null) { Spec.Requires(Spec.Total(attempt)); Spec.Requires(onConflict == null || Spec.Total(onConflict)); Spec.Modifies(ObjSet.Any<object>()); }
    public void Weak(Action attempt) { Spec.Requires(attempt != null); Spec.Modifies(ObjSet.Any<object>()); }
}
public interface ICommands { void Run(Client c, Action<Client> command, Action<Client>? before = null); }
[ContractClassFor(typeof(ICommands))]
internal abstract class CommandsContract : ICommands
{
    public void Run(Client given, Action<Client> of, Action<Client>? first = null) { Spec.Requires(Spec.Total(of)); Spec.Requires(first == null || Spec.Total(first)); Spec.Modifies(ObjSet.Any<object>()); }
}
public sealed class Commands : ICommands
{
    private readonly IRetry retry;
    public Commands(IRetry retry) { this.retry = retry; }
    public void Run(Client c, Action<Client> command, Action<Client>? before = null) { retry.Retry(() => { if (before != null) before(c); command(c); }); }
}
public sealed class Careless : ICommands
{
    private readonly IRetry retry;
    public Careless(IRetry retry) { this.retry = retry; }
    public void Run(Client c, Action<Client> command, Action<Client>? before = null) { retry.Retry(() => { before(c); }); }
}
public sealed class Replaced : ICommands
{
    private readonly IRetry retry;
    private readonly Action<Client> other;
    public Replaced(IRetry retry, Action<Client> other) { this.retry = retry; this.other = other; }
    public void Run(Client c, Action<Client> command, Action<Client>? before = null) { command = other; retry.Weak(() => { command(c); }); }
}
public static class S { public static void NotTotal(IRetry r, Action a) { Spec.Requires(a != null); r.Retry(a); } }");
            // (a lambda's errors are its own unit's)
            string[] In(string name) => r.Methods.Where(m => m.Name.Contains(name)).SelectMany(m => m.Diagnostics).Where(d => d.IsError).Select(d => d.Id + " " + d.Message).ToArray();
            Assert.Empty(In("Commands.Run"));
            Assert.NotEmpty(In("Careless.Run"));
            Assert.NotEmpty(In("Replaced.Run"));
            Assert.NotEmpty(In("S.NotTotal"));
        }

        /// <summary>A set kept in an object's field is of objects there were: one made later isn't in it.</summary>
        [Fact]
        public void ASetKept_IsOfTheObjectsThereWere()
        {
            var r = Harness.Verify(Common + @"
public sealed class Book
{
    public Ghost<ObjSet> All;
    public Book() { Spec.Ensures(All.Value == ObjSet.Any<Order>()); All = Ghost.Of(ObjSet.Any<Order>()); }
}
public static class R
{
    public static void Had(Order o) { var b = new Book(); Spec.Assert(b.All.Value.Contains(o)); }
    public static void Later() { var b = new Book(); var o = new Order(); Spec.Assert(!b.All.Value.Contains(o)); }
    public static void NothingFalse() { var b = new Book(); var o = new Order(); var c = new Book(); Spec.Assert(false); }
}");
            foreach (var m in new[] { "R.Had", "R.Later" })
            {
                Assert.True(r.Errors(m).Length == 0, m + r.Explain(m));
            }
            Assert.Equal(new[] { "CSV1004" }, r.Errors("R.NothingFalse"));
        }

        [Fact]
        public void AnOverrideKeepsWithinIt_AndADelegateMay()
        {
            var r = Harness.Verify(Common + @"
public abstract class Desk { public virtual void Tidy(Order o, Client c) { Spec.Modifies(ObjSet.Any<Order>()); o.Total = 0; } }
public sealed class Narrow : Desk { public override void Tidy(Order o, Client c) { Spec.Modifies(ObjSet.Of(o)); o.Total = 1; } }
public sealed class Wide : Desk { public override void Tidy(Order o, Client c) { Spec.Modifies(ObjSet.Of(c)); c.Orders = 1; } }
public static class D
{
    public static void Run(Action<Order> a, Order o, Client c)
    {
        Spec.Requires(Spec.Pre(a, o) && Spec.Changes(a, x => ObjSet.Any<Order>()) && c.Orders == 3);
        Spec.Modifies(ObjSet.Any<Order>());
        a(o);
        Spec.Assert(c.Orders == 3);
    }
}");
            foreach (var m in new[] { "Desk.Tidy", "Narrow.Tidy", "D.Run" })
            {
                Assert.True(r.Errors(m).Length == 0, m + r.Explain(m));
            }
            Assert.Contains("CSV1018", r.Errors("Wide.Tidy"));
        }

        /// <summary>A library's stub that may change any object of a type changes what is known of it, whatever it is handed.</summary>
        [Fact]
        public void AStubsFrameOfAType_ChangesItsModel()
        {
            var r = Harness.Verify(@"using System; using CsVerify; using System.Text;
public sealed class Gauge { public int Level; }
[ContractsFor(typeof(Random))]
public static class RandomContracts
{
    public static int Next(Random @this) { Spec.Modifies(ObjSet.Any<StringBuilder>()); return default; }
}
public static class S
{
    public static void Kept(Random x, Gauge g) { Spec.Requires(g.Level == 2); x.Next(); Spec.Assert(g.Level == 2); }
    public static void Text(Random x, StringBuilder b) { Spec.Requires(b.Length == 2); x.Next(); Spec.Assert(b.Length == 2); }
}");
            Assert.True(r.Errors("S.Kept").Length == 0, r.Explain("S.Kept"));
            Assert.True(r.Errors("S.Text").SequenceEqual(new[] { "CSV1004" }), r.Explain("S.Text"));
        }

        [Fact]
        public void ATypeWithoutObjectsOfItsOwn_IsRefused()
        {
            var r = Harness.Verify(Common + @"
public static class T
{
    public static void Lists(List<int> l) { Spec.Modifies(ObjSet.Any<List<int>>()); l.Clear(); }
    public static void Given<X>(Order o) where X : class { Spec.Modifies(ObjSet.Any<X>()); o.Total = 1; }
}");
            foreach (var m in new[] { "Lists", "Given" })
            {
                Assert.True(r.Errors("T." + m).Length == 1, m + r.Explain("T." + m));
            }
        }
    }
}
