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
}", overflow: false);
            Assert.Empty(r.Errors("Q.Ok"));
            Assert.Empty(r.Errors("Q.Const"));
            Assert.Equal(new[] { "CSV1004" }, r.Errors("Q.False_"));
            // (an argument written after the call, or another at a second call: not read)
            foreach (var m in new[] { "Q.Twice", "Q.Written", "Q.Loops" })
                Assert.Equal(new[] { "CSV1902" }, r.Errors(m));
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
                Assert.Empty(r.Errors(m));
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
    }
}
