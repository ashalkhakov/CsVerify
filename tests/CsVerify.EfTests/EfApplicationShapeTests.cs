using System.Linq;
using Xunit;

namespace CsVerify.Tests
{
    /// <summary>Shapes a data-access project uses (#145): each verifies, and what is false of it isn't proved.</summary>
    public class EfApplicationShapeTests
    {
        private const string Model = @"
#nullable enable
public sealed class Code { public long Id { get; set; } public int N { get; set; } public string Value { get; set; } = """"; }
public sealed class Db : DbContext { public Db(DbContextOptions<Db> o) : base(o) { } public DbSet<Code> Codes => Set<Code>(); }
";

        [Fact]
        public void AQueryAMethodBuildsOfItsArguments_IsReadWhereItIsCalled()
        {
            var r = EfHarness.VerifyEf(Model + @"
public static class Q
{
    private static IQueryable<Code> Over(Db db, int n) => db.Codes.Where(c => c.N > n);
    private static IQueryable<Code> Loop(int n) => Loop(n);
    public static async Task Ok(Db db, int k) { var l = await Over(db, k).Select(c => c.N).ToListAsync(); if (l.Count > 0) Spec.Assert(l[0] > k); }
    public static async Task Const(Db db) { var l = await Over(db, 5).Select(c => c.N).ToListAsync(); if (l.Count > 0) Spec.Assert(l[0] > 5); }
    public static async Task False_(Db db, int k) { var l = await Over(db, k).Select(c => c.N).ToListAsync(); if (l.Count > 0) Spec.Assert(l[0] > k + 1); }
    public static async Task Twice(Db db, int a, int b) { var x = await Over(db, a).Select(c => c.N).ToListAsync(); var y = await Over(db, b).Select(c => c.N).ToListAsync(); if (y.Count > 0) Spec.Assert(y[0] > a); }
    public static async Task Written(Db db, int k) { var q = Over(db, k); k = 9; var l = await q.Select(c => c.N).ToListAsync(); if (l.Count > 0) Spec.Assert(l[0] > 9); }
    public static async Task Loops() { var l = await Loop(1).ToListAsync(); }
    public static async Task LoopsFalse() { var l = await Loop(1).ToListAsync(); Spec.Assert(l.Count == 0); }
}", overflow: false);
            Assert.Empty(r.Errors("Q.Ok"));
            Assert.Empty(r.Errors("Q.Const"));
            Assert.Equal(new[] { "CSV1004" }, r.Errors("Q.False_"));
            // (an argument written after the call: some rows of the table, not which)
            Assert.Equal(new[] { "CSV1004" }, r.Errors("Q.Written"));
            // (another at a second call: not read)
            Assert.Equal(new[] { "CSV1902" }, r.Errors("Q.Twice"));
            // (one that only calls itself: some rows, nothing known of them)
            Assert.Empty(r.Errors("Q.Loops"));
            Assert.Equal(new[] { "CSV1004" }, r.Errors("Q.LoopsFalse"));
        }

        [Fact]
        public void AnEntrysEntityAndColumns_AreTheObjects()
        {
            var r = EfHarness.VerifyEf(Model + @"
public sealed class E
{
    private readonly Db db; public E(Db db) => this.db = db;
    public void Set(Code c) => db.Entry(c).Property(x => x.N).CurrentValue = 7;
    public void SetIt(Code c, int n) { db.Entry(c).Property(x => x.N).CurrentValue = n; Spec.Assert(c.N == n); }
    public void Entity(Code c) { var e = db.Entry(c).Entity; Spec.Assert(e == c); }
    public bool Modified(Code c) => db.Entry(c).Property(x => x.N).IsModified;
    public void FalseSet(Code c) { db.Entry(c).Property(x => x.N).CurrentValue = 7; Spec.Assert(c.N == 8); }
    public void FalseCall(Code c) { c.N = 1; Set(c); Spec.Assert(c.N == 1); }
    public void FalseEntity(Code c, Code d) { var e = db.Entry(c).Entity; Spec.Assert(e == d); }
    public void FalseModified(Code c) { var m = db.Entry(c).Property(x => x.N).IsModified; Spec.Assert(m); }
    public void Null(Code c, string? s) { db.Entry(c).Property(x => x.Value).CurrentValue = s!; }
    public void Key(Code c) { db.Entry(c).Property(x => x.Id).CurrentValue = 7; }
}", overflow: false);
            foreach (var m in new[] { "E.Set", "E.SetIt", "E.Entity", "E.Modified" })
                Assert.True(r.Errors(m).Length == 0, r.Explain(m));
            foreach (var m in new[] { "E.FalseSet", "E.FalseCall", "E.FalseEntity", "E.FalseModified" })
                Assert.Equal(new[] { "CSV1004" }, r.Errors(m));
            Assert.Equal(new[] { "CSV1014" }, r.Errors("E.Null"));
            Assert.Equal(new[] { "CSV1033" }, r.Errors("E.Key"));
        }

        [Fact]
        public void FindAsync_AndATransactionOfAFieldsContext()
        {
            var r = EfHarness.VerifyEf(Model + @"
public sealed class F
{
    private readonly Db db; public F(Db db) => this.db = db;
    public async Task Found(long id) { var c = await db.Codes.FindAsync(id); if (c != null) Spec.Assert(c.Id == id); }
    public async Task<int> Missing(long id) { var c = await db.Codes.FindAsync(id); return c.N; }
    public async Task Unsaved(Code c) { await using var t = await db.Database.BeginTransactionAsync(); c.N = 1; db.Update(c); await t.CommitAsync(); }
}", overflow: false);
            Assert.Empty(r.Errors("F.Found"));
            Assert.Equal(new[] { "CSV1013" }, r.Errors("F.Missing"));
            Assert.Contains("CSV1035", r.Errors("F.Unsaved"));
        }

        private const string Linked = @"
#nullable enable
public sealed class Owner { public long Id { get; set; } public string Name { get; set; } = """"; public List<Code> Codes { get; set; } = new(); }
public sealed class Code { public long Id { get; set; } public int N { get; set; } public string Value { get; set; } = """"; public string? Note { get; set; } public long OwnerId { get; set; } public Owner? Owner { get; set; } }
public sealed class CodeDto { public int N { get; set; } public string? Note { get; set; } public string Extra { get; set; } = """"; }
public sealed class NullDto { public string? Value { get; set; } }
public class OpenDto { public int N { get; set; } }
public sealed class MoreDto : OpenDto { public long Id { get; set; } }
public sealed class Db : DbContext { public Db(DbContextOptions<Db> o) : base(o) { } public DbSet<Code> Codes => Set<Code>(); public DbSet<Owner> Owners => Set<Owner>(); }
";

        /// <summary>#145: an entry's values by name, and SetValues from an entity or another object.</summary>
        [Fact]
        public void AnEntrysValues_ByName_AndSetValues()
        {
            var r = EfHarness.VerifyEf(Linked + @"
public static class F
{
    public static string Original(Db db, Code c) => (string)db.Entry(c).OriginalValues[nameof(Code.Value)]!;
    public static int OriginalOf(Db db, Code c) => db.Entry(c).OriginalValues.GetValue<int>(""N"");
    public static string NullOriginal(Db db, Code c) => (string)db.Entry(c).OriginalValues[""Note""]!;
    public static void FalseOriginal(Db db, Code c) { Spec.Assert(db.Entry(c).OriginalValues.GetValue<int>(""N"") == c.N); }
    public static void Current(Db db, Code c) { c.N = 3; var n = (int)db.Entry(c).CurrentValues[""N""]!; Spec.Assert(n == 3); }
    public static void Set(Db db, Code c) { db.Entry(c).CurrentValues[""N""] = 5; Spec.Assert(c.N == 5); }
    public static void FalseSet(Db db, Code c) { db.Entry(c).CurrentValues[""N""] = 5; Spec.Assert(c.N == 6); }
    public static void Copy(Db db, Code c, Code from) { Spec.Requires(c.Id == from.Id); db.Entry(c).CurrentValues.SetValues(from); Spec.Assert(c.N == from.N && c.Value == from.Value && c.Id == from.Id); }
    public static void CopyKey(Db db, Code c, Code from) { db.Entry(c).CurrentValues.SetValues(from); }
    public static void CopyDto(Db db, Code c, CodeDto d) { var v = c.Value; db.Entry(c).CurrentValues.SetValues(d); Spec.Assert(c.N == d.N && c.Note == d.Note && c.Value == v); }
    public static void FalseCopy(Db db, Code c, CodeDto d) { int n = c.N; db.Entry(c).CurrentValues.SetValues(d); Spec.Assert(c.N == n); }
    public static void CopyNull(Db db, Code c, NullDto d) { db.Entry(c).CurrentValues.SetValues(d); }
    public static void CopyOpen(Db db, Code c, OpenDto d) { db.Entry(c).CurrentValues.SetValues(d); }
}", overflow: false);
            foreach (var m in new[] { "F.Original", "F.OriginalOf", "F.Current", "F.Set", "F.Copy", "F.CopyDto" })
                Assert.True(r.Errors(m).Length == 0, r.Explain(m));
            foreach (var m in new[] { "F.FalseOriginal", "F.FalseSet", "F.FalseCopy" })
                Assert.Equal(new[] { "CSV1004" }, r.Errors(m));
            Assert.Equal(new[] { "CSV1014" }, r.Errors("F.NullOriginal"));
            Assert.Equal(new[] { "CSV1033" }, r.Errors("F.CopyKey"));
            Assert.Equal(new[] { "CSV1014" }, r.Errors("F.CopyNull"));
            // (it may be a MoreDto, whose Id EF would set)
            Assert.Equal(new[] { "CSV1902" }, r.Errors("F.CopyOpen"));
        }

        /// <summary>SetValues keeps a key of a record struct: compared by its value, as EF does, and not by the object that holds it.</summary>
        [Fact]
        public void SetValues_ComparesAKeyOfARecordStruct_ByValue()
        {
            var r = EfHarness.VerifyEf(@"
public readonly record struct WeekId(long Value) { public override string ToString() => Value.ToString(); }
public sealed class Week { public WeekId Id { get; private set; } public int Start { get; private set; } }
public sealed class Db : DbContext
{
    public DbSet<Week> Weeks => Set<Week>();
    protected override void OnModelCreating(ModelBuilder b) { b.Entity<Week>().Property(x => x.Id).HasConversion(i => i.Value, v => new WeekId(v)); }
}
public static class F
{
    public static void Copy(Db db, Week a, Week b) { Spec.Requires(a.Id == b.Id); db.Entry(a).CurrentValues.SetValues(b); Spec.Assert(a.Start == b.Start); }
    public static void CopyKey(Db db, Week a, Week b) { db.Entry(a).CurrentValues.SetValues(b); }
}");
            Assert.True(r.Errors("F.Copy").Length == 0, r.Explain("F.Copy"));
            Assert.Equal(new[] { "CSV1033" }, r.Errors("F.CopyKey"));
        }

        /// <summary>#145: a reference loaded explicitly: the row the foreign key names, which EF links to what else it tracks.</summary>
        [Fact]
        public void AReferenceLoaded_IsTheRowItsKeyNames()
        {
            var r = EfHarness.VerifyEf(Linked + @"
public static class F
{
    private const EntityState Not = EntityState.Detached;
    public static async Task<string> Loaded(Db db) { var c = await db.Codes.FirstOrDefaultAsync(x => x.Id == 1); if (c == null) return """"; await db.Entry(c).Reference(x => x.Owner).LoadAsync(); return c.Owner?.Name ?? """"; }
    public static Task Given(Db db, Code c) { Spec.Requires(db.Entry(c).State != Not); return db.Entry(c).Reference(""Owner"").LoadAsync(); }
    public static Task Untracked(Db db, Code c) => db.Entry(c).Reference(x => x.Owner).LoadAsync();
    public static async Task<string> Missing(Db db) { var c = await db.Codes.FirstOrDefaultAsync(x => x.Id == 1); if (c == null) return """"; await db.Entry(c).Reference(x => x.Owner).LoadAsync(); return c.Owner!.Name; }
    public static void Row(Db db, Code c) { Spec.Requires(db.Entry(c).State != Not && c.Owner == null); c.N = 3; db.Entry(c).Reference(x => x.Owner).Load(); Spec.Assert(c.N == 3); Spec.Assert(c.Owner == null || c.Owner.Id == c.OwnerId && db.Entry(c.Owner).State != Not); }
    public static void FalseTracked(Db db, Code c) { Spec.Requires(c.Owner == null); db.Entry(c).Reference(x => x.Owner).Load(); Spec.Assert(c.Owner == null || db.Entry(c.Owner).State != Not); }
    public static void FalseNull(Db db, Code c) { Spec.Requires(db.Entry(c).State != Not && c.Owner == null); db.Entry(c).Reference(x => x.Owner).Load(); Spec.Assert(c.Owner == null); }
    public static void FalseOther(Db db, Code c, Code d) { Spec.Requires(db.Entry(c).State != Not && db.Entry(d).State != Not && d.Owner == null); db.Entry(c).Reference(x => x.Owner).Load(); Spec.Assert(d.Owner == null); }
    public static void FalseList(Db db, Code c, Owner o) { Spec.Requires(db.Entry(c).State != Not && db.Entry(o).State != Not && o.Codes.Count == 0); db.Entry(c).Reference(x => x.Owner).Load(); Spec.Assert(o.Codes.Count == 0); }
    public static async Task Each(Db db) { var cs = await db.Codes.Where(x => x.N > 3).ToListAsync(); foreach (var c in cs) { await db.Entry(c).Reference(x => x.Owner).LoadAsync(); } }
    public static void FalseEach(Db db) { var cs = db.Codes.Where(x => x.N > 3).ToList(); foreach (var c in cs) { db.Entry(c).Reference(x => x.Owner).Load(); Spec.Assert(false); } }
}", overflow: false);
            foreach (var m in new[] { "F.Loaded", "F.Given", "F.Untracked", "F.Row", "F.Each" })
                Assert.True(r.Errors(m).Length == 0, r.Explain(m));
            Assert.Equal(new[] { "CSV1013" }, r.Errors("F.Missing"));
            foreach (var m in new[] { "F.FalseTracked", "F.FalseNull", "F.FalseOther", "F.FalseList", "F.FalseEach" })
                Assert.Equal(new[] { "CSV1004" }, r.Errors(m));
        }

        /// <summary>
        /// EF links what it comes to track with what it tracked, by their keys, and clears the links of what is deleted: a
        /// navigation that held nothing isn't known to after a query, Find, Attach, SaveChanges, or Entry. What a query
        /// without tracking or of columns reads links nothing; a reference that is set stays set, and collections only grow.
        /// </summary>
        [Fact]
        public void Navigations_MayBeLinked_ByWhatEfTracks()
        {
            var r = EfHarness.VerifyEf(Linked + @"
public static class Bad
{
    public static void Query(Db db) { var c = db.Codes.FirstOrDefault(x => x.Id == 1); if (c != null && c.Owner == null) { var o = db.Owners.FirstOrDefault(x => x.Id == c.OwnerId); Spec.Assert(c.Owner == null); } }
    public static void QueryList(Db db) { var o = db.Owners.FirstOrDefault(x => x.Id == 1); if (o != null && o.Codes.Count == 0) { var c = db.Codes.Where(x => x.OwnerId == 1).ToList(); Spec.Assert(o.Codes.Count == 0); } }
    public static void Find(Db db, Code c) { Spec.Requires(db.Entry(c).State != EntityState.Detached && c.Owner == null); var o = db.Owners.Find(1L); Spec.Assert(c.Owner == null); }
    public static void Attach(Db db, Code c) { Spec.Requires(db.Entry(c).State != EntityState.Detached && c.Owner == null); db.Attach(new Owner { Id = 1 }); Spec.Assert(c.Owner == null); }
    public static void Remove(Db db, Code c, Owner o) { Spec.Requires(db.Entry(c).State != EntityState.Detached && c.Owner == o && o.Codes.Count == 1 && db.Entry(o).State != EntityState.Detached); db.Remove(o); Spec.Assert(c.Owner == o); }
    public static void RemoveList(Db db, Owner o) { Spec.Requires(o.Codes.Count == 1 && db.Entry(o).State != EntityState.Detached); db.Remove(o); Spec.Assert(o.Codes.Count == 1); }
    public static void Save(Db db, Code c) { Spec.Requires(db.Entry(c).State != EntityState.Detached && c.Owner == null); c.OwnerId = 2; db.SaveChanges(); Spec.Assert(c.Owner == null); }
    public static void Entry(Db db, Code c) { Spec.Requires(db.Entry(c).State != EntityState.Detached && c.Owner == null); c.OwnerId = 2; var s = db.Entry(c).State; Spec.Assert(c.Owner == null); }
    public static void Key(Db db, Code c) { Spec.Requires(db.Entry(c).State != EntityState.Detached && c.Owner == null); db.Entry(c).Property(x => x.OwnerId).CurrentValue = 2; Spec.Assert(c.Owner == null); }
    static void Q(Db db) { var l = db.Owners.ToList(); }
    public static void Call(Db db, Code c) { Spec.Requires(db.Entry(c).State != EntityState.Detached && c.Owner == null); Q(db); Spec.Assert(c.Owner == null); }
}
public static class Good
{
    public static void Columns(Db db) { var c = db.Codes.FirstOrDefault(x => x.Id == 1); if (c != null && c.N == 4) { var o = db.Owners.ToList(); Spec.Assert(c.N == 4); } }
    public static void NoTracking(Db db) { var c = db.Codes.FirstOrDefault(x => x.Id == 1); if (c != null && c.Owner == null) { var o = db.Owners.AsNoTracking().FirstOrDefault(x => x.Id == 1); Spec.Assert(c.Owner == null); } }
    public static void Projection(Db db) { var c = db.Codes.FirstOrDefault(x => x.Id == 1); if (c != null && c.Owner == null) { var o = db.Owners.Select(x => x.Name).ToList(); Spec.Assert(c.Owner == null); } }
    public static void StaysSet(Db db, Code c) { if (c.Owner != null) { var o = db.Owners.ToList(); Spec.Assert(c.Owner != null); } }
    public static void Untracked(Db db, Code c) { Spec.Requires(db.Entry(c).State == EntityState.Detached && c.Owner == null); var o = db.Owners.ToList(); Spec.Assert(db.Entry(c).State != EntityState.Detached || c.Owner == null); }
    public static void Grows(Db db, Owner o) { if (o.Codes.Count > 0) { var f = o.Codes[0]; var l = db.Codes.ToList(); Spec.Assert(o.Codes.Count > 0 && o.Codes[0] == f); } }
    public static void SaveUnchanged(Db db) { var c = db.Codes.FirstOrDefault(x => x.Id == 1); if (c != null) { var o = c.Owner; c.N = 4; db.SaveChanges(); Spec.Assert(c.N == 4); } }
    public static void Own(Db db) { var xs = new List<Code> { new Code() }; var l = db.Codes.ToList(); Spec.Assert(xs.Count == 1); }
    public static void Adds(Db db) { var xs = new List<Code>(); xs.Add(new Code()); var l = db.Codes.ToList(); Spec.Assert(xs.Count == 1); }
}
public static class Bad2
{
    public static void Leaked(Db db, Owner o) { Spec.Requires(db.Entry(o).State != EntityState.Detached); var xs = new List<Code>(); o.Codes = xs; var l = db.Codes.ToList(); Spec.Assert(xs.Count == 0); }
}", overflow: false);
            foreach (var m in new[] { "Bad.Query", "Bad.QueryList", "Bad.Find", "Bad.Attach", "Bad.Remove", "Bad.RemoveList", "Bad.Save", "Bad.Entry", "Bad.Key", "Bad.Call", "Bad2.Leaked" })
                Assert.Contains("CSV1004", r.Errors(m));
            foreach (var m in new[] { "Columns", "NoTracking", "Projection", "StaysSet", "Untracked", "Grows", "SaveUnchanged", "Own", "Adds" })
                Assert.Empty(r.Errors("Good." + m));
        }

        /// <summary>
        /// A loop that adds an entity for each element: EF puts it in navigations' lists, which a list of what is no entity
        /// isn't. A loop over a list that may be a navigation's, or a query that may read one, is reported.
        /// </summary>
        [Fact]
        public void ALoopThatAdds_ChangesNavigationsListsAlone()
        {
            var r = EfHarness.VerifyEf(Linked + @"
public sealed class Note { public int N { get; set; } }
public static class Good
{
    public static void Notes(Db db, IReadOnlyList<Note> ns) { foreach (var n in ns) { db.Codes.Add(new Code { N = n.N }); } }
    public static void List(Db db, List<Note> ns) { foreach (var n in ns) { db.Codes.Add(new Code { N = n.N }); } }
    public static void Array(Db db, IReadOnlyList<Code> cs) { Spec.Requires(cs is Code[]); foreach (var c in cs) { db.Codes.Add(new Code { N = c.N }); } }
}
public static class Bad
{
    public static void Own(Db db, Owner o) { Spec.Requires(db.Entry(o).State != EntityState.Detached); foreach (var c in o.Codes) { db.Codes.Add(new Code { Owner = o }); } }
    public static void Codes(Db db, List<Code> cs) { foreach (var c in cs) { db.Codes.Add(new Code { N = c.N }); } }
    public static void Query(Db db, IEnumerable<Note> ns) { foreach (var n in ns) { db.Codes.Add(new Code { N = n.N }); } }
    public static void Object(Db db, IEnumerable<object> xs) { Spec.Requires(xs is List<Code>); foreach (var x in xs) { db.Codes.Add(new Code()); } }
}", overflow: false);
            Assert.Equal("", string.Join("; ", new[] { "Notes", "List", "Array" }.Where(m => r.Errors("Good." + m).Length > 0)));
            Assert.Equal("", string.Join("; ", new[] { "Own", "Codes", "Query", "Object" }.Where(m => !r.Errors("Bad." + m).Contains("CSV1001"))));
        }

        /// <summary>
        /// #163: EF sets a foreign key from the navigations where it detects changes or comes to track a graph, whoever changed
        /// them; a nullable one it clears. An entity whose navigations no code here changes keeps its key through a save.
        /// </summary>
        [Fact]
        public void ForeignKeys_FollowTheNavigations()
        {
            var r = EfHarness.VerifyEf(@"
#nullable enable
public sealed class Owner { public long Id { get; set; } public string Name { get; set; } = """"; public List<Code> Codes { get; set; } = new(); public List<Opt> Opts { get; set; } = new(); }
public sealed class Code { public long Id { get; set; } public int N { get; set; } public long OwnerId { get; set; } public Owner? Owner { get; set; } }
public sealed class Opt { public long Id { get; set; } public int N { get; set; } public long? OwnerId { get; set; } public Owner? Owner { get; set; } }
public sealed class Db : DbContext { public Db(DbContextOptions<Db> o) : base(o) { } public DbSet<Code> Codes => Set<Code>(); public DbSet<Owner> Owners => Set<Owner>(); public DbSet<Opt> Opts => Set<Opt>(); }
public static class Bad
{
    static void Move(Code c, Owner o) { c.Owner = o; }
    static void Save(Db db) { db.SaveChanges(); }
    static void MoveAndSave(Db db, Code c, Owner o) { c.Owner = o; db.SaveChanges(); }
    public static void Nav(Db db, Code c, Owner o) { Spec.Requires(db.Entry(c).State != EntityState.Detached && db.Entry(o).State != EntityState.Detached && c.OwnerId == 1 && o.Id == 2); c.Owner = o; db.SaveChanges(); Spec.Assert(c.OwnerId == 1); }
    public static void NavEntry(Db db, Code c, Owner o) { Spec.Requires(db.Entry(c).State != EntityState.Detached && db.Entry(o).State != EntityState.Detached && c.OwnerId == 1 && o.Id == 2); c.Owner = o; var s = db.Entry(c).State; Spec.Assert(c.OwnerId == 1); }
    public static void Graph(Db db) { var o = new Owner(); var c = new Code { OwnerId = 0 }; o.Codes.Add(c); db.Owners.Add(o); db.SaveChanges(); Spec.Assert(c.OwnerId == 0); }
    public static void NewWithOwner(Db db, Owner o) { Spec.Requires(db.Entry(o).State != EntityState.Detached && o.Id == 2); var c = new Code { Owner = o, OwnerId = 1 }; db.Codes.Add(c); Spec.Assert(c.OwnerId == 1); }
    public static void Attached(Db db) { var o = new Owner { Id = 2 }; var c = new Code { Id = 1, Owner = o, OwnerId = 1 }; db.Attach(c); Spec.Assert(c.OwnerId == 1); }
    public static void IntoCollection(Db db, Code c, Owner o) { Spec.Requires(db.Entry(c).State != EntityState.Detached && db.Entry(o).State != EntityState.Detached && c.OwnerId == 1 && o.Id == 2); o.Codes.Add(c); db.SaveChanges(); Spec.Assert(c.OwnerId == 1); }
    public static void IntoCollectionNav(Db db, Code c, Owner o) { Spec.Requires(db.Entry(c).State != EntityState.Detached && db.Entry(o).State != EntityState.Detached && c.OwnerId == 1 && o.Id == 2); Spec.Requires(c.Owner == null); o.Codes.Add(c); db.SaveChanges(); Spec.Assert(c.Owner == null); }
    public static void IntoCollectionEntry(Db db, Code c, Owner o) { Spec.Requires(db.Entry(c).State != EntityState.Detached && db.Entry(o).State != EntityState.Detached && c.OwnerId == 1 && o.Id == 2); o.Codes.Add(c); var s = db.Entry(o).State; Spec.Assert(c.OwnerId == 1); }
    public static void Cleared(Db db, Opt c) { Spec.Requires(db.Entry(c).State != EntityState.Detached && c.OwnerId == 1); c.Owner = null; db.SaveChanges(); Spec.Assert(c.OwnerId == 1); }
    public static void Removed(Db db, Opt c, Owner o) { Spec.Requires(db.Entry(c).State != EntityState.Detached && db.Entry(o).State != EntityState.Detached && c.OwnerId == 1 && o.Id == 1); db.Remove(o); Spec.Assert(c.OwnerId == 1); }
    public static void RemovedByState(Db db, Opt c, Owner o) { Spec.Requires(db.Entry(c).State != EntityState.Detached && db.Entry(o).State != EntityState.Detached && c.OwnerId == 1 && o.Id == 1); db.Entry(o).State = EntityState.Deleted; Spec.Assert(c.OwnerId == 1); }
    public static void ByCallee(Db db, Code c, Owner o) { Spec.Requires(db.Entry(c).State != EntityState.Detached && db.Entry(o).State != EntityState.Detached && c.OwnerId == 1 && o.Id == 2); Move(c, o); db.SaveChanges(); Spec.Assert(c.OwnerId == 1); }
    public static void SavedByCallee(Db db, Code c, Owner o) { Spec.Requires(db.Entry(c).State != EntityState.Detached && db.Entry(o).State != EntityState.Detached && c.OwnerId == 1 && o.Id == 2); c.Owner = o; Save(db); Spec.Assert(c.OwnerId == 1); }
    public static void BothByCallee(Db db, Code c, Owner o) { Spec.Requires(db.Entry(c).State != EntityState.Detached && db.Entry(o).State != EntityState.Detached && c.OwnerId == 1 && o.Id == 2); MoveAndSave(db, c, o); Spec.Assert(c.OwnerId == 1); }
    public static void ByDelegate(Db db, Code c, Owner o, Action f) { Spec.Requires(Spec.Total(f)); Spec.Requires(db.Entry(c).State != EntityState.Detached && db.Entry(o).State != EntityState.Detached && c.OwnerId == 1 && o.Id == 2); f(); var k = c.OwnerId; db.SaveChanges(); Spec.Assert(c.OwnerId == k); }
    public static void LocalReads(Db db, Code c) { Spec.Requires(db.Entry(c).State != EntityState.Detached && c.Owner == null); c.OwnerId = 2; var n = db.Codes.Local.Count; Spec.Assert(c.Owner == null); }
    public static void LocalKey(Db db, Code c, Owner o) { Spec.Requires(db.Entry(c).State != EntityState.Detached && db.Entry(o).State != EntityState.Detached && c.OwnerId == 1 && o.Id == 2); c.Owner = o; var n = db.Codes.Local.Count; Spec.Assert(c.OwnerId == 1); }
    public static void Aliased(Db db, Code c, Owner o) { Spec.Requires(db.Entry(c).State != EntityState.Detached && db.Entry(o).State != EntityState.Detached && c.OwnerId == 1 && o.Id == 2); var l = o.Codes; l.Add(c); db.SaveChanges(); Spec.Assert(c.OwnerId == 1); }
}
public static class Good
{
    static void Save(Db db) { db.SaveChanges(); }
    public static void Edit(Db db) { var c = db.Codes.FirstOrDefault(x => x.Id == 1); if (c != null) { var k = c.OwnerId; c.N = 4; db.SaveChanges(); Spec.Assert(c.OwnerId == k); } }
    public static void EditOpt(Db db) { var c = db.Opts.FirstOrDefault(x => x.Id == 1); if (c != null) { var k = c.OwnerId; c.N = 4; db.SaveChanges(); Spec.Assert(c.OwnerId == k); } }
    public static void AddByKey(Db db, long id) { var c = new Code { OwnerId = id }; db.Codes.Add(c); db.SaveChanges(); Spec.Assert(c.OwnerId == id); }
    public static void KeySet(Db db, Code c) { Spec.Requires(db.Entry(c).State != EntityState.Detached); c.OwnerId = 2; db.SaveChanges(); Spec.Assert(c.OwnerId == 2); }
    public static void OtherKept(Db db, Code c, Owner o, Code d) { Spec.Requires(db.Entry(c).State != EntityState.Detached && db.Entry(o).State != EntityState.Detached && c != d && d.Owner == null && d.OwnerId == 5); c.Owner = o; var s = db.Entry(c).State; Spec.Assert(d.OwnerId == 5); }
    public static void RemoveRequired(Db db, Code c, Owner o) { Spec.Requires(db.Entry(c).State != EntityState.Detached && db.Entry(o).State != EntityState.Detached && c.OwnerId == 1); db.Remove(o); Spec.Assert(c.OwnerId == 1); }
    public static void ReadsList(Db db, Owner o, Code c) { Spec.Requires(db.Entry(c).State != EntityState.Detached && c.OwnerId == 3); var n = o.Codes.Count; foreach (var x in o.Codes) { n = x.N; } db.SaveChanges(); Spec.Assert(c.OwnerId == 3); }
    public static void CalleeSaves(Db db, Code c) { Spec.Requires(db.Entry(c).State != EntityState.Detached && c.OwnerId == 1); c.N = 3; Save(db); Spec.Assert(c.OwnerId == 1); }
}", overflow: false);
            foreach (var m in new[] { "Nav", "NavEntry", "Graph", "NewWithOwner", "Attached", "IntoCollection", "IntoCollectionNav", "IntoCollectionEntry", "Cleared", "Removed", "RemovedByState", "ByCallee", "SavedByCallee", "BothByCallee", "ByDelegate", "LocalReads", "LocalKey", "Aliased" })
                Assert.Contains("CSV1004", r.Errors("Bad." + m));
            foreach (var m in new[] { "Edit", "EditOpt", "AddByKey", "KeySet", "OtherKept", "RemoveRequired", "ReadsList", "CalleeSaves" })
                Assert.Empty(r.Errors("Good." + m));
        }

        /// <summary>#145: raw SQL is rejected, whatever runs it; in a [Trusted] method, what it may have changed is stale.</summary>
        [Fact]
        public void RawSql_IsRejected()
        {
            var r = EfHarness.VerifyEf(Model + @"
public static class S
{
    public static Task<List<int>> Scalar(Db db) => db.Database.SqlQueryRaw<int>(""SELECT 1 AS Value"").ToListAsync();
    public static Task<int> Statement(Db db, long c) => db.Database.ExecuteSqlInterpolatedAsync($""UPDATE Codes SET N = 0 WHERE Id = {c}"");
    public static int Now(Db db) => db.Database.ExecuteSqlRaw(""DELETE FROM Codes"");
    public static async Task<List<Code>> Rows(Db db, long c) => await db.Codes.FromSql($""SELECT * FROM Codes WHERE Id = {c}"").Where(x => x.N > 3).ToListAsync();
    public static async Task<Code?> Later(Db db, long c) { var q = db.Codes.FromSqlInterpolated($""SELECT * FROM Codes WHERE Id = {c}""); return await q.FirstOrDefaultAsync(); }
    [Trusted] public static Task<int> Kept(Db db) => db.Database.ExecuteSqlRawAsync(""DELETE FROM Codes"");
    public static async Task Stale(Db db) { var c = await db.Codes.FirstOrDefaultAsync(x => x.Id == 1); await Kept(db); if (c != null) { c.N = 4; await db.SaveChangesAsync(); } }
}", overflow: false);
            foreach (var m in new[] { "S.Scalar", "S.Statement", "S.Now", "S.Rows", "S.Later" })
                Assert.Equal(new[] { "CSV1902" }, r.Errors(m));
            Assert.DoesNotContain(r.Diagnostics, d => d.Message.Contains("Kept"));
            Assert.Contains("CSV1033", r.Errors("S.Stale"));
        }

        /// <summary>#145: ExecuteUpdate's arithmetic on the row is SQL Server's to fail on; another database may store it wrapped.</summary>
        [Theory]
        [InlineData("UseSqlServer", false)]
        [InlineData("UseSqlite", true)]
        [InlineData(null, true)]
        public void ExecuteUpdatesArithmetic_IsCheckedByProvider(string? provider, bool reported)
        {
            // (the provider by the name the program calls)
            var r = EfHarness.VerifyEf(Model + (provider == null ? "" : @"
public static class Provider { public static DbContextOptionsBuilder " + provider + @"(this DbContextOptionsBuilder b, string s) => b; }
public static class Startup { public static void Use(DbContextOptionsBuilder b) { b." + provider + @"(""x""); } }") + @"
public static class U
{
    public static async Task Up(Db db) { await db.Codes.Where(x => x.Id == 1).ExecuteUpdateAsync(s => s.SetProperty(c => c.N, c => c.N + 1)); }
}
public static class V
{
    public static async Task Client(Db db, int k) { await db.Codes.Where(x => x.Id == 1).ExecuteUpdateAsync(s => s.SetProperty(c => c.N, c => c.N + (k + 1))); }
    public static int Own(int n) => n + 1;
}");
            var up = r.Diagnostics.Where(d => d.Id == "CSV1010").Select(d => d.Message).ToList();
            Assert.Equal(reported, up.Any(m => m.Contains("'c.N + 1'")));
            // (what doesn't read the row, EF computes in C#)
            Assert.Contains(up, m => m.Contains("'k + 1'"));
            Assert.Contains(up, m => m.Contains("'n + 1'"));
        }
    }
}
