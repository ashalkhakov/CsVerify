using System.Linq;
using Xunit;
using static CsVerify.Tests.EfHarness;

namespace CsVerify.Tests
{
    /// <summary>Entity Framework Core: queries, the change tracker, transactions, one operation at a time.</summary>
    public class EntityFrameworkTests
    {
        // A shop's database, written for these tests.
        private const string Model = @"
public sealed class Customer
{
    public int Id { get; set; }
    public string Email { get; set; } = """";
    public string Name { get; set; } = """";
    public List<Order> Orders { get; set; } = new List<Order>();
    public string Display => Name + "" <"" + Email + "">"";
    [System.ComponentModel.DataAnnotations.Timestamp] public byte[]? Version { get; set; }
}
public sealed class Order
{
    public int Id { get; set; }
    public int CustomerId { get; set; }
    public Customer? Customer { get; set; }
    public int Total { get; set; }
    public bool Shipped { get; set; }
    public bool IsDeleted { get; set; }
    public int? Rating { get; set; }
    [System.ComponentModel.DataAnnotations.ConcurrencyCheck] public System.DateTime Updated { get; set; }
}
public sealed class Shop : DbContext
{
    public DbSet<Customer> Customers => Set<Customer>();
    public DbSet<Order> Orders => Set<Order>();
    protected override void OnModelCreating(ModelBuilder b)
    {
        b.Entity<Customer>().HasIndex(c => c.Email).IsUnique();
        b.Entity<Order>().HasQueryFilter(o => !o.IsDeleted);
    }
}
";

        private static string[] Errors(string method, string source, bool overflow = true) => VerifyEf(Model + source, overflow).Errors(method);

        private static void AssertNone(int which, string[] errors) => Assert.True(errors.Length == 0, $"case {which}: " + string.Join(", ", errors));

        // ---- queries ----------------------------------------------------------------------------------------

        [Fact]
        public void Where_RowsPassThePredicate() => Assert.Empty(Errors("M",
            "public static class C { public static async Task M(Shop db) { var r = await db.Orders.AsNoTracking().Where(o => o.Total > 5).ToListAsync(); " +
            "Spec.Assert(Spec.Forall(0, r.Count, i => r[i].Total > 5)); } }"));

        [Fact]
        public void Where_SaysNothingElse() => Assert.NotEmpty(Errors("M",
            "public static class C { public static async Task M(Shop db) { var r = await db.Orders.AsNoTracking().Where(o => o.Total > 5).ToListAsync(); " +
            "Spec.Assert(Spec.Forall(0, r.Count, i => r[i].Total > 6)); } }"));

        [Fact]
        public void Sync_CountIsNotNegative() => Assert.Empty(Errors("M",
            "public static class C { public static int M(Shop db) { Spec.Ensures<int>(r => r >= 0); return db.Orders.Where(o => o.Total > 5).Count(); } }"));

        [Fact]
        public void QueryFilter_HidesDeletedRows() => Assert.Empty(Errors("M",
            "public static class C { public static async Task M(Shop db) { var r = await db.Orders.AsNoTracking().ToListAsync(); " +
            "Spec.Assert(Spec.Forall(0, r.Count, i => !r[i].IsDeleted)); } }"));

        [Fact]
        public void IgnoreQueryFilters_ShowsThem() => Assert.NotEmpty(Errors("M",
            "public static class C { public static async Task M(Shop db) { var r = await db.Orders.AsNoTracking().IgnoreQueryFilters().ToListAsync(); " +
            "Spec.Assert(Spec.Forall(0, r.Count, i => !r[i].IsDeleted)); } }"));

        [Fact]
        public void First_GivesARowPassingItsPredicate() => Assert.Empty(Errors("M",
            "public static class C { public static async Task M(Shop db, int id) { var o = await db.Orders.AsNoTracking().FirstOrDefaultAsync(x => x.Id == id); " +
            "if (o != null) Spec.Assert(o.Id == id); var p = await db.Orders.AsNoTracking().OrderBy(x => x.Id).FirstOrDefaultAsync(x => !x.Shipped); if (p != null) Spec.Assert(!p.Shipped); } }"));

        [Fact]
        public void Single_ByKey_MatchesAtMostOne() => Assert.Empty(Errors("M",
            "public static class C { public static Customer? M(Shop db, int id) { return db.Customers.AsNoTracking().SingleOrDefault(c => c.Id == id); } }"));

        [Fact]
        public void Single_MayFindNone() => Assert.Equal(new[] { "CSV1001" }, Errors("M",
            "public static class C { public static Customer M(Shop db, int id) { return db.Customers.AsNoTracking().Single(c => c.Id == id); } }"));

        [Fact]
        public void Single_ByUniqueIndex_MatchesAtMostOne() => Assert.Empty(Errors("M",
            "public static class C { public static async Task<Customer?> M(Shop db, string email) { return await db.Customers.AsNoTracking().SingleOrDefaultAsync(c => c.Email == email); } }"));

        [Fact]
        public void First_OfAProjection_ByUniqueIndex_MatchesAtMostOne()
        {
            // (#110: Select gives one value per row, so a filter that keeps at most one row keeps at most one value)
            AssertNone(1, Errors("M",
                "public static class C { public static async Task<string?> M(Shop db, string email) => " +
                "await db.Customers.AsNoTracking().Where(c => c.Email == email).Select(c => c.Name).FirstOrDefaultAsync(); }"));
            AssertNone(2, Errors("M",
                "public static class C { public static async Task<int> M(Shop db, string email) => " +
                "await db.Customers.AsNoTracking().Where(c => c.Email == email).Select(c => c.Id).SingleOrDefaultAsync(); }"));
            AssertNone(3, Errors("M",
                "public static class C { public static async Task<int?> M(Shop db, string email) => " +
                "(await db.Customers.AsNoTracking().Where(c => c.Email == email).Select(c => new { c.Id }).FirstOrDefaultAsync())?.Id; }"));
            Assert.Equal(new[] { "CSV1031" }, Errors("M",
                "public static class C { public static async Task<string?> M(Shop db, string name) => " +
                "await db.Customers.AsNoTracking().Where(c => c.Name == name).Select(c => c.Email).FirstOrDefaultAsync(); }"));
        }

        private const string Identity = @"using Microsoft.AspNetCore.Identity;
using Microsoft.AspNetCore.Identity.EntityFrameworkCore;
public class AppUser : IdentityUser<long>
{
    public Guid ExternalId { get; set; }
}
public sealed class Users : IdentityDbContext<AppUser, IdentityRole<long>, long>
{
    protected override void OnModelCreating(ModelBuilder modelBuilder)
    {
        base.OnModelCreating(modelBuilder);
        modelBuilder.Entity<AppUser>().HasAlternateKey(u => u.ExternalId);
    }
}
";

        [Fact]
        public void AnIdentityUser_IsAnEntity_KeyedByItsId()
        {
            // (#113: what it inherits from Identity's IdentityUser<TKey> is read from its metadata; Users is its table)
            var r = VerifyEf(Identity + @"public static class Store
{
    public static async Task<AppUser?> ByKey(Users db, long id) => await db.Set<AppUser>().AsNoTracking().FirstOrDefaultAsync(u => u.Id == id);
    public static async Task<AppUser?> ByExternalId(Users db, Guid g) => await db.Users.AsNoTracking().FirstOrDefaultAsync(u => u.ExternalId == g);
    public static async Task<string?> NameOf(Users db, long id) => await db.Users.AsNoTracking().Where(u => u.Id == id).Select(u => u.UserName).FirstOrDefaultAsync();
    public static async Task<AppUser?> ByName(Users db, string name) => await db.Users.AsNoTracking().FirstOrDefaultAsync(u => u.Email == name);
}");
            foreach (var m in new[] { "ByKey", "ByExternalId", "NameOf" })
            {
                Assert.True(r.Errors(m).Length == 0, r.Explain(m));
            }
            Assert.Equal(new[] { "CSV1031" }, r.Errors("ByName"));
        }

        [Fact]
        public void AnIdentityUser_HasIdentitysIndexAndToken()
        {
            // (the Spec library's model of Identity's OnModelCreating: NormalizedUserName unique, ConcurrencyStamp a token)
            var r = VerifyEf(Identity + @"public static class Store
{
    public static async Task<AppUser?> ByName(Users db, string name) => await db.Users.AsNoTracking().FirstOrDefaultAsync(u => u.NormalizedUserName == name);
    public static async Task Stamp(long id)
    {
        using var db = new Users();
        var u = await db.Users.AsNoTracking().FirstOrDefaultAsync(x => x.Id == id);
        if (u == null) return;
        u.ConcurrencyStamp = ""new"";
        db.Update(u);
        await db.SaveChangesAsync();
    }
}");
            Assert.True(r.Errors("ByName").Length == 0, r.Explain("ByName"));
            Assert.Equal(new[] { "CSV1034" }, r.Errors("Stamp"));
        }

        [Fact]
        public void AnEntityALibrarysContextConfigures_WithoutAModel_IsReadNoFurther()
        {
            // (a library context's OnModelCreating, of no model of the Spec library's: read from the source alone, its key
            // and tokens are unknown; EF's own model has them)
            foreach (var staticModel in new[] { true, false })
            {
            var r = EfHarness.VerifyEfWithContextLibrary(@"namespace Lib
{
    public class Member { public long Id { get; set; } public string Name { get; set; } = """"; }
    public class Members<TMember> : DbContext where TMember : Member
    {
        public DbSet<TMember> All { get; set; } = null!;
        protected override void OnModelCreating(ModelBuilder modelBuilder) => modelBuilder.Entity<TMember>().HasKey(m => m.Name);
    }
}", @"public sealed class Mine : Lib.Member { }
public sealed class Club : Lib.Members<Mine> { }
public static class Store
{
    public static async Task<Mine?> ById(Club db, long id) => await db.All.AsNoTracking().FirstOrDefaultAsync(m => m.Id == id);
    public static async Task Attach(Mine m) { using var db = new Club(); db.Attach(m); await db.SaveChangesAsync(); }
}", sources: false, staticModel: staticModel);
            // (the key is Name, as the library says: an order by Id is none)
            Assert.Equal(new[] { "CSV1031" }, r.Errors("ById"));
            if (staticModel)
            {
                Assert.Contains(r["Attach"].Diagnostics, d => d.Id == "CSV1902" && d.Message.Contains("a library's OnModelCreating configures it"));
            }
            else
            {
                Assert.DoesNotContain(r["Attach"].Diagnostics, d => d.Id == "CSV1902");
            }
            }
        }

        [Fact]
        public void Single_ByAnotherColumn_MayMatchMore() => Assert.Equal(new[] { "CSV1001" }, Errors("M",
            "public static class C { public static Customer? M(Shop db, string name) { return db.Customers.AsNoTracking().SingleOrDefault(c => c.Name == name); } }"));

        [Fact]
        public void Strings_AreComparedByTheDatabase() => Assert.NotEmpty(Errors("M",
            "public static class C { public static async Task M(Shop db, string email) { var c = await db.Customers.AsNoTracking().SingleOrDefaultAsync(c => c.Email == email); " +
            "if (c != null) Spec.Assert(c.Email == email); } }"));

        private const string OnSqlite = "public static class Configure { public static void Sqlite(DbContextOptionsBuilder o) => o.UseSqlite(\"Data Source=shop.db\"); }\n";

        [Fact]
        public void Strings_OnSqlite_AreComparedExactly() => Assert.Empty(VerifyEf(Model + OnSqlite +
            "public static class C { public static async Task M(Shop db, string email) { var c = await db.Customers.AsNoTracking().SingleOrDefaultAsync(c => c.Email == email); " +
            "if (c != null) Spec.Assert(c.Email == email); } }", sqlite: true).Errors("M"));

        [Fact]
        public void Strings_OnSqlite_WithACollation_AreNot() => Assert.NotEmpty(VerifyEf(Model + OnSqlite +
            "public static class Collated { public static void Configure(ModelBuilder b) => b.UseCollation(\"NOCASE\"); }\n" +
            "public static class C { public static async Task M(Shop db, string email) { var c = await db.Customers.AsNoTracking().SingleOrDefaultAsync(c => c.Email == email); " +
            "if (c != null) Spec.Assert(c.Email == email); } }", sqlite: true).Errors("M"));

        // ---- joins ----

        [Fact]
        public void Join_OnAKey_MatchesEqualKeys() => Assert.Empty(Errors("M",
            "public static class C { public static async Task M(Shop db) { var r = await db.Orders.AsNoTracking().Join(db.Customers.AsNoTracking(), o => o.CustomerId, c => c.Id, " +
            "(o, c) => new { o.CustomerId, CustomerKey = c.Id, o.Total }).Where(x => x.Total > 5).ToListAsync(); " +
            "Spec.Assert(Spec.Forall(0, r.Count, i => r[i].CustomerId == r[i].CustomerKey && r[i].Total > 5)); } }"));

        [Fact]
        public void Join_InQuerySyntax_MatchesEqualKeys() => Assert.Empty(Errors("M",
            "public static class C { public static async Task M(Shop db) { var r = await (from o in db.Orders.AsNoTracking() join c in db.Customers.AsNoTracking() on o.CustomerId equals c.Id " +
            "where !o.Shipped select new { o.Shipped, o.CustomerId, CustomerKey = c.Id }).ToListAsync(); " +
            "Spec.Assert(Spec.Forall(0, r.Count, i => r[i].CustomerId == r[i].CustomerKey && !r[i].Shipped)); } }"));

        [Fact]
        public void Join_OnKeys_SingleMatchesAtMostOne() => Assert.Empty(Errors("M",
            "public static class C { public static async Task<int> M(Shop db, int id) { var row = await db.Orders.AsNoTracking().Where(o => o.Id == id)" +
            ".Join(db.Customers.AsNoTracking(), o => o.CustomerId, c => c.Id, (o, c) => new { Order = o, Customer = c }).SingleOrDefaultAsync(); " +
            "if (row != null) Spec.Assert(row.Customer.Id == row.Order.CustomerId && row.Order.Id == id); return 0; } }"));

        [Fact]
        public void Join_SaysNothingElse() => Assert.NotEmpty(Errors("M",
            "public static class C { public static async Task M(Shop db) { var r = await db.Orders.AsNoTracking().Join(db.Customers.AsNoTracking(), o => o.CustomerId, c => c.Id, " +
            "(o, c) => new { o.Total, CustomerKey = c.Id }).ToListAsync(); Spec.Assert(Spec.Forall(0, r.Count, i => r[i].Total == r[i].CustomerKey)); } }"));

        [Fact]
        public void Join_CountIsNotNegative() => Assert.Empty(Errors("M",
            "public static class C { public static int M(Shop db) { Spec.Ensures<int>(r => r >= 0); " +
            "return db.Orders.Join(db.Customers, o => o.CustomerId, c => c.Id, (o, c) => o.Total).Count(); } }"));

        [Fact]
        public void LeftJoin_MatchesEqualKeys_OrNone() => Assert.Empty(Errors("M",
            "public static class C { public static async Task M(Shop db) { var r = await db.Orders.AsNoTracking().LeftJoin(db.Customers.AsNoTracking(), o => o.CustomerId, c => c.Id, " +
            "(o, c) => new { o.CustomerId, Found = c != null, CustomerKey = c == null ? 0 : c.Id }).ToListAsync(); " +
            "Spec.Assert(Spec.Forall(0, r.Count, i => !r[i].Found || r[i].CustomerId == r[i].CustomerKey)); } }"));

        [Fact]
        public void RightJoin_IsNotRead() => Assert.NotEmpty(Errors("M", // (EF Core filters the left side after the join)
            "public static class C { public static async Task M(Shop db) { var r = await db.Orders.AsNoTracking().RightJoin(db.Customers.AsNoTracking(), o => o.CustomerId, c => c.Id, " +
            "(o, c) => new { OrderCustomer = o == null ? -1 : o.CustomerId, c.Id }).ToListAsync(); " +
            "Spec.Assert(Spec.Forall(0, r.Count, i => r[i].OrderCustomer == -1 || r[i].OrderCustomer == r[i].Id)); } }"));

        [Fact]
        public void LeftJoin_IsInNoOrder() => Assert.NotEmpty(Errors("M",
            "public static class C { public static async Task M(Shop db) { var r = await db.Orders.AsNoTracking().LeftJoin(db.Customers.AsNoTracking(), o => o.CustomerId, c => c.Id, " +
            "(o, c) => c != null).ToListAsync(); Spec.Assert(r.Count == 0 || r[0] || !r.Contains(true)); } }"));

        [Fact]
        public void Join_OnANullableKey_MatchesEqualValues() => Assert.Empty(Errors("M",
            "public static class C { public static async Task M(Shop db) { var r = await db.Orders.AsNoTracking().Join(db.Customers.AsNoTracking(), o => (int?)o.CustomerId, c => (int?)c.Id, " +
            "(o, c) => new { o.CustomerId, CustomerKey = c.Id }).ToListAsync(); Spec.Assert(Spec.Forall(0, r.Count, i => r[i].CustomerId == r[i].CustomerKey)); } }"));

        [Fact]
        public void Join_OnANullKey_MatchesNothing() => Assert.Empty(Errors("M",
            "public static class C { public static async Task M(Shop db) { var r = await db.Orders.AsNoTracking().Join(db.Customers.AsNoTracking(), o => o.Total > 5 ? (int?)o.CustomerId : null, c => (int?)c.Id, " +
            "(o, c) => o.Total).ToListAsync(); Spec.Assert(Spec.Forall(0, r.Count, i => r[i] > 5)); } }"));

        [Fact]
        public void Join_OnStrings_OnSqlite_MatchesEqualStrings() => Assert.Empty(VerifyEf(Model + OnSqlite +
            "public static class C { public static async Task M(Shop db) { var r = await db.Customers.AsNoTracking().Join(db.Customers.AsNoTracking(), a => a.Name, b => b.Email, " +
            "(a, b) => new { a.Name, b.Email }).ToListAsync(); Spec.Assert(Spec.Forall(0, r.Count, i => r[i].Name == r[i].Email)); } }", sqlite: true).Errors("M"));

        [Fact]
        public void Join_OnStrings_ComparesByCollation() => Assert.NotEmpty(Errors("M",
            "public static class C { public static async Task M(Shop db) { var r = await db.Customers.AsNoTracking().Join(db.Customers.AsNoTracking(), a => a.Name, b => b.Email, " +
            "(a, b) => new { a.Name, b.Email }).ToListAsync(); Spec.Assert(Spec.Forall(0, r.Count, i => r[i].Name == r[i].Email)); } }"));

        // ---- nulls ----

        private const string RelationalNulls =
            "public static class Options { public static void Relational<B, E>(Microsoft.EntityFrameworkCore.Infrastructure.RelationalDbContextOptionsBuilder<B, E> x) " +
            "where B : Microsoft.EntityFrameworkCore.Infrastructure.RelationalDbContextOptionsBuilder<B, E> where E : Microsoft.EntityFrameworkCore.Infrastructure.RelationalOptionsExtension, new() " +
            "=> x.UseRelationalNulls(); }\n";

        private const string EitherRating = "public static class C { public static bool M(Shop db) { Spec.Ensures<bool>(r => r); return db.Orders.All(o => o.Rating != 3 || o.Rating == 3); } }";

        [Fact]
        public void Nulls_ByDefault_CompareAsInCSharp() => Assert.Empty(Errors("M", EitherRating));

        [Fact]
        public void Nulls_Relational_AComparisonWithNullIsUnknown() => Assert.NotEmpty(Errors("M", RelationalNulls + EitherRating));

        [Fact]
        public void Nulls_Relational_WhatHasNoNullIsAsBefore() => Assert.Empty(Errors("M", RelationalNulls +
            "public static class C { public static async Task M(Shop db) { var r = await db.Orders.AsNoTracking().Where(o => o.Rating != 3 && o.Total > 5).ToListAsync(); " +
            "Spec.Assert(Spec.Forall(0, r.Count, i => r[i].Total > 5 && r[i].Rating != 3)); } }"));

        // (objects: a navigation that may be null compared with another is SQL's unknown there; with the literal null, IS NULL)
        private const string EitherCustomer = "public static class C { public static bool M(Shop db, Customer c) { Spec.Requires(c != null); Spec.Ensures<bool>(r => r); return db.Orders.All(o => o.Customer != c || o.Customer == c); } }";

        [Fact]
        public void Nulls_Relational_ObjectsComparedAreUnknownWhereNull() => Assert.Equal(new[] { "CSV1002" }, Errors("M", RelationalNulls + EitherCustomer));

        [Fact]
        public void Nulls_ByDefault_ObjectsCompareAsInCSharp() => Assert.Empty(Errors("M", EitherCustomer));

        [Fact]
        public void Nulls_Relational_IsNullIsExact() => Assert.Empty(Errors("M", RelationalNulls +
            "public static class C { public static bool M(Shop db) { Spec.Ensures<bool>(r => r); return db.Orders.All(o => o.Customer == null || o.Customer != null); } }"));

        // ---- what compares values: groups, Distinct, set operators ----

        [Fact]
        public void Contains_OnKeys_IsRead() => Assert.Empty(Errors("M",
            "public static class C { public static bool M(Shop db) { Spec.Ensures<bool>(r => !r); return db.Orders.Where(o => o.Total > 5).Select(o => o.Total).Contains(3); } }"));

        [Fact]
        public void Distinct_OnKeys_IsRead() => Assert.Empty(Errors("M",
            "public static class C { public static async Task M(Shop db) { var r = await db.Orders.Where(o => o.Total > 5).Select(o => o.Total).Distinct().ToListAsync(); " +
            "Spec.Assert(Spec.Forall(0, r.Count, i => r[i] > 5)); } }"));

        // (no two the same by the collation, which isn't known: not, as LINQ's, no two the same as C# compares them)
        [Fact]
        public void Distinct_OnStrings_ComparesByCollation() => Assert.NotEmpty(Errors("M",
            "public static class C { public static async Task M(Shop db) { var r = await db.Customers.Where(c => c.Id > 5).Select(c => c.Name).Distinct().ToListAsync(); " +
            "Spec.Assert(r.Count < 2 || r[0] != r[1]); } }"));

        [Fact]
        public void GroupBy_OnKeys_GivesGroupsOfThatKey() => Assert.Empty(Errors("M",
            "public static class C { public static async Task M(Shop db) { var r = await db.Orders.AsNoTracking().GroupBy(o => o.CustomerId).Select(g => new { g.Key, N = g.Count() }).ToListAsync(); " +
            "Spec.Assert(Spec.Forall(0, r.Count, i => r[i].N > 0)); } }"));

        [Fact]
        public void GroupJoin_OnKeys_GivesTheMatches() => Assert.Empty(Errors("M",
            "public static class C { public static async Task M(Shop db) { var r = await db.Customers.AsNoTracking().GroupJoin(db.Orders, c => c.Id, o => o.CustomerId, (c, os) => new { c.Id, N = os.Count() }).ToListAsync(); " +
            "Spec.Assert(Spec.Forall(0, r.Count, i => r[i].N >= 0)); } }"));

        [Fact]
        public void Union_IsInNoOrder() => Assert.NotEmpty(Errors("M",
            "public static class C { public static async Task M(Shop db) { var r = await db.Orders.Select(o => o.Id).Union(db.Customers.Select(c => c.Id)).ToListAsync(); " +
            "var o0 = await db.Orders.Select(o => o.Id).ToListAsync(); Spec.Assert(r.Count == 0 || o0.Count == 0 || r[0] == o0[0]); } }"));

        // ---- rows by their place: an order the database fixes (CSV1031) ----

        [Fact]
        public void First_WithoutOrder_IsReported() => Assert.Equal(new[] { "CSV1031" }, Errors("M",
            "public static class C { public static Order? M(Shop db) { return db.Orders.AsNoTracking().Where(o => o.Total > 0).FirstOrDefault(); } }"));

        [Fact]
        public void First_OrderedByAKey_IsDeterministic() => Assert.Empty(Errors("M",
            "public static class C { public static async Task<Order?> M(Shop db) { return await db.Orders.AsNoTracking().OrderBy(o => o.Total).ThenBy(o => o.Id).FirstOrDefaultAsync(); } }"));

        [Fact]
        public void First_OrderedByAColumn_IsReported() => Assert.Equal(new[] { "CSV1031" }, Errors("M",
            "public static class C { public static async Task<Order?> M(Shop db) { return await db.Orders.AsNoTracking().OrderBy(o => o.Total).FirstOrDefaultAsync(); } }"));

        [Fact]
        public void First_OfOneRow_NeedsNoOrder() => Assert.Empty(Errors("M",
            "public static class C { public static async Task<Customer?> M(Shop db, string email) { return await db.Customers.AsNoTracking().FirstOrDefaultAsync(c => c.Email == email); } }"));

        [Fact]
        public void Take_WithoutOrder_IsReported() => Assert.Equal(new[] { "CSV1031" }, Errors("M",
            "public static class C { public static async Task<List<Order>> M(Shop db) { return await db.Orders.AsNoTracking().Take(10).ToListAsync(); } }"));

        [Fact]
        public void Paging_ByKey_IsDeterministic() => Assert.Empty(Errors("M",
            "public static class C { public static async Task<List<Order>> M(Shop db, int page) { Spec.Requires(0 <= page && page < 1000); " +
            "return await db.Orders.AsNoTracking().OrderByDescending(o => o.Id).Skip(page * 10).Take(10).ToListAsync(); } }"));

        // ---- what EF translates (CSV1032) ----

        [Fact]
        public void Translate_ProgramMethodOnARow_IsReported() => Assert.Equal(new[] { "CSV1032" }, Errors("M",
            "public static class C { [Pure] static bool Big(Order o) => o.Total > 100; " +
            "public static async Task<int> M(Shop db) { return await db.Orders.CountAsync(o => Big(o)); } }"));

        [Fact]
        public void Translate_ProgramMethodOfCapturedValues_IsEvaluatedFirst() => Assert.Empty(Errors("M",
            "public static class C { [Pure] static int Limit(int x) => x * 2; " +
            "public static async Task<int> M(Shop db, int x) { Spec.Requires(0 <= x && x < 1000); return await db.Orders.CountAsync(o => o.Total > Limit(x)); } }"));

        [Fact]
        public void Translate_StringsAndLists_Translate() => Assert.Empty(Errors("M",
            "public static class C { public static async Task<int> M(Shop db, List<int> ids) { return await db.Customers.CountAsync(c => c.Name.StartsWith(\"A\") && ids.Contains(c.Id)); } }"));

        [Fact]
        public void Translate_ComputedProperty_IsReported() => Assert.Equal(new[] { "CSV1032" }, VerifyEf(Model +
            "public static class Extra { } public static class C { public static async Task<int> M(Shop db) { return await db.Customers.CountAsync(c => c.Display.Length > 3); } }" +
            "").Errors("M").Distinct().ToArray());

        // ---- navigations ----

        [Fact]
        public void Navigation_NotIncluded_IsNull() => Assert.Empty(Errors("M",
            "public static class C { public static async Task M(Shop db) { var r = await db.Orders.AsNoTracking().ToListAsync(); " +
            "Spec.Assert(Spec.Forall(0, r.Count, i => r[i].Customer == null)); } }"));

        [Fact]
        public void Navigation_Included_IsLoaded() => Assert.NotEmpty(Errors("M",
            "public static class C { public static async Task M(Shop db) { var r = await db.Orders.AsNoTracking().Include(o => o.Customer).ToListAsync(); " +
            "Spec.Assert(Spec.Forall(0, r.Count, i => r[i].Customer == null)); } }"));

        [Fact]
        public void Include_GivesTheRowTheForeignKeyNames() => Assert.Empty(Errors("M",
            "public static class C { public static async Task M(Shop db) { var r = await db.Orders.AsNoTracking().Include(o => o.Customer).ToListAsync(); " +
            "Spec.Assert(Spec.Forall(0, r.Count, i => r[i].Customer != null && r[i].Customer!.Id == r[i].CustomerId)); } }"));

        [Fact]
        public void Include_ACollection_HoldsTheRowsWithThisKey() => Assert.Empty(Errors("M",
            "public static class C { public static async Task M(Shop db) { var r = await db.Customers.AsNoTracking().Include(c => c.Orders).ToListAsync(); " +
            "Spec.Assert(Spec.Forall(0, r.Count, i => Spec.Forall(0, r[i].Orders.Count, j => r[i].Orders[j].CustomerId == r[i].Id && !r[i].Orders[j].IsDeleted))); } }"));

        [Fact]
        public void Collection_NotIncluded_IsAsItsInitializerMadeIt() => Assert.Empty(Errors("M",
            "public static class C { public static async Task M(Shop db) { var r = await db.Customers.AsNoTracking().ToListAsync(); " +
            "Spec.Assert(Spec.Forall(0, r.Count, i => r[i].Orders.Count == 0)); } }"));

        [Fact]
        public void NavigationFacts_LeaveTheRowsAsMany() => Assert.NotEmpty(Errors("M", // (they don't contradict each other: any number of rows)
            "public static class C { public static async Task M(Shop db) { var r = await db.Customers.AsNoTracking().Include(c => c.Orders).ToListAsync(); " +
            "var s = await db.Customers.AsNoTracking().ToListAsync(); var o = await db.Orders.AsNoTracking().Include(x => x.Customer).ToListAsync(); " +
            "Spec.Assert(r.Count <= 1 || s.Count <= 1 || o.Count <= 1); } }"));

        private const string People =
            "public sealed class Addr { public string City { get; set; } = \"\"; }\n" +
            "[Microsoft.EntityFrameworkCore.Owned] public sealed class Phone { public string Number { get; set; } = \"\"; }\n" +
            "public sealed class Person { public int Id { get; set; } public Addr Home { get; set; } = new Addr(); public Phone? Phone { get; set; } }\n" +
            "public sealed class People : DbContext { public DbSet<Person> All => Set<Person>(); protected override void OnModelCreating(ModelBuilder b) { b.Entity<Person>().OwnsOne(p => p.Home); } }\n";

        [Fact]
        public void Owned_IsLoadedWithItsOwner_NotSaidNull() => Assert.NotEmpty(Errors("M", People +
            "public static class C { public static async Task M(People db) { var r = await db.All.AsNoTracking().ToListAsync(); Spec.Assert(Spec.Forall(0, r.Count, i => r[i].Home == null)); } }"));

        [Fact]
        public void Owned_ByItsAttribute_NotSaidNull() => Assert.NotEmpty(Errors("M", People +
            "public static class C { public static async Task M(People db) { var r = await db.All.AsNoTracking().ToListAsync(); Spec.Assert(Spec.Forall(0, r.Count, i => r[i].Phone == null)); } }"));

        private const string Store =
            "public sealed class Prod { public int Id { get; set; } public string Name { get; set; } = \"\"; public List<Ord> Ords { get; set; } = new List<Ord>(); }\n" +
            "public sealed class Ln { public int Id { get; set; } public int OrdId { get; set; } public int ProdId { get; set; } public Prod? Prod { get; set; } }\n" +
            "public sealed class Ord { public int Id { get; set; } public int? FeaturedId { get; set; } public Prod? Featured { get; set; } public List<Ln> Lns { get; set; } = new List<Ln>(); }\n" +
            "public sealed class Store : DbContext { public DbSet<Ord> Ords => Set<Ord>(); public DbSet<Ln> Lns => Set<Ln>(); public DbSet<Prod> Prods => Set<Prod>(); }\n";

        [Fact]
        public void ThenInclude_LoadsTheNextLevel() => Assert.Empty(Errors("M", Store +
            "public static class C { public static async Task M(Store db) { var r = await db.Ords.AsNoTracking().Include(o => o.Lns).ThenInclude(l => l.Prod).ToListAsync(); " +
            "Spec.Assert(Spec.Forall(0, r.Count, i => Spec.Forall(0, r[i].Lns.Count, j => r[i].Lns[j].OrdId == r[i].Id && r[i].Lns[j].Prod != null && r[i].Lns[j].Prod!.Id == r[i].Lns[j].ProdId))); } }"));

        private const string Interfaces =
            "public sealed class Item { public int Id { get; set; } public int BagId { get; set; } public int ShelfId { get; set; } }\n" +
            "public sealed class Bag { public int Id { get; set; } public ICollection<Item> Items { get; set; } = new List<Item>(); }\n" +
            "public sealed class Shelf { public int Id { get; set; } public IList<Item> Items { get; set; } = null!; }\n" +
            "public sealed class Room : DbContext { public DbSet<Bag> Bags => Set<Bag>(); public DbSet<Shelf> Shelves => Set<Shelf>(); public DbSet<Item> Items => Set<Item>(); }\n";

        private const string Posts =
            "public sealed class Tag { public int Id { get; set; } public int PostId { get; set; } public bool Hidden { get; set; } }\n" +
            "public sealed class Post { public int Id { get; set; } public HashSet<Tag> Tags { get; set; } = new HashSet<Tag>(); }\n" +
            "public sealed class Blog : DbContext { public DbSet<Post> Posts => Set<Post>(); public DbSet<Tag> Tags => Set<Tag>(); " +
            "protected override void OnModelCreating(ModelBuilder b) { b.Entity<Tag>().HasQueryFilter(t => !t.Hidden); } }\n";

        [Fact]
        public void Include_AHashSet_HoldsTheRowsWithThisKey() => Assert.Empty(Errors("M", Posts +
            "public static class C { public static async Task M(Blog db) { var r = await db.Posts.AsNoTracking().Include(p => p.Tags).ToListAsync(); " +
            "if (r.Count == 0) return; var p = r[0]; foreach (var t in p.Tags) Spec.Assert(t.PostId == p.Id && !t.Hidden); } }"));

        [Fact]
        public void Collection_AHashSetNotIncluded_IsEmpty() => Assert.Empty(Errors("M", Posts +
            "public static class C { public static async Task M(Blog db) { var r = await db.Posts.AsNoTracking().ToListAsync(); Spec.Assert(Spec.Forall(0, r.Count, i => r[i].Tags.Count == 0)); } }"));

        [Fact]
        public void Include_AHashSet_SaysNothingElse() => Assert.NotEmpty(Errors("M", Posts +
            "public static class C { public static async Task M(Blog db) { var r = await db.Posts.AsNoTracking().Include(p => p.Tags).ToListAsync(); " +
            "if (r.Count == 0) return; var p = r[0]; foreach (var t in p.Tags) Spec.Assert(t.Id == p.Id); } }"));

        private const string Notes =
            "public sealed class Note { public int Id { get; set; } public int TagId { get; set; } }\n" +
            "public sealed class Tag { public int Id { get; set; } public int PostId { get; set; } public HashSet<Note> Notes { get; set; } = new HashSet<Note>(); }\n" +
            "public sealed class Post { public int Id { get; set; } public HashSet<Tag> Tags { get; set; } = new HashSet<Tag>(); }\n" +
            "public sealed class Blog : DbContext { public DbSet<Post> Posts => Set<Post>(); public DbSet<Tag> Tags => Set<Tag>(); public DbSet<Note> Notes => Set<Note>(); }\n";

        // (a set under a set: each note is its own tag's, not one the inner set's variable stands for)
        [Fact]
        public void ThenInclude_AHashSetUnderAHashSet_HoldsTheRowsWithItsParentsKey() => Assert.Empty(Errors("M", Notes +
            "public static class C { public static async Task M(Blog db) { var r = await db.Posts.AsNoTracking().Include(p => p.Tags).ThenInclude(t => t.Notes).ToListAsync(); " +
            "if (r.Count == 0) return; var p = r[0]; foreach (var t in p.Tags) { foreach (var n in t.Notes) Spec.Assert(n.TagId == t.Id); } } }"));

        [Fact]
        public void Include_AnIList_HoldsTheRowsWithThisKey() => Assert.Empty(Errors("M", Interfaces +
            "public static class C { public static async Task M(Room db) { var r = await db.Shelves.AsNoTracking().Include(b => b.Items).ToListAsync(); " +
            "if (r.Count == 0) return; var s = r[0]; var items = s.Items; if (items.Count == 0) return; var it = items[0]; Spec.Assert(it.ShelfId == s.Id); } }"));

        [Fact]
        public void Collection_AnICollectionNotIncluded_IsEmpty() => Assert.Empty(Errors("M", Interfaces +
            "public static class C { public static async Task M(Room db) { var r = await db.Bags.AsNoTracking().ToListAsync(); Spec.Assert(Spec.Forall(0, r.Count, i => r[i].Items.Count == 0)); } }"));

        [Fact]
        public void ThenInclude_Tracked_ACollectionBelow_HoldsTheRowsWithItsKey() => Assert.Empty(Errors("M", Store +
            "public static class C { public static void M() { using var db = new Store(); var r = db.Ords.Include(o => o.Featured).ThenInclude(p => p!.Ords).ToList(); " +
            "Spec.Assert(r.Count == 0 || r[0].Featured == null || r[0].Featured!.Ords.Count == 0 || r[0].Featured!.Ords[0].FeaturedId == r[0].Featured!.Id); } }"));

        [Fact]
        public void Navigation_ToATypeAPathLoads_IsNotSaidNull() => Assert.NotEmpty(Errors("M", Store +
            "public static class C { public static async Task M(Store db) { var r = await db.Ords.AsNoTracking().Include(o => o.Lns).ThenInclude(l => l.Prod).ToListAsync(); " +
            "Spec.Assert(Spec.Forall(0, r.Count, i => r[i].Featured == null)); } }"));

        [Fact]
        public void Navigation_ToATypeNoPathLoads_IsNull() => Assert.Empty(Errors("M", Store +
            "public static class C { public static async Task M(Store db) { var r = await db.Ords.AsNoTracking().Include(o => o.Lns).ToListAsync(); " +
            "Spec.Assert(Spec.Forall(0, r.Count, i => r[i].Featured == null)); } }"));

        [Fact]
        public void Include_Tracked_IsTheRowTheForeignKeyNames() => Assert.Empty(Errors("M",
            "public static class C { public static async Task M() { using var db = new Shop(); var r = await db.Orders.Include(o => o.Customer).ToListAsync(); " +
            "Spec.Assert(Spec.Forall(0, r.Count, i => r[i].Customer == null || r[i].Customer!.Id == r[i].CustomerId)); } }"));

        [Fact]
        public void ThenInclude_Tracked_OnANewContext_LoadsTheNextLevel() => Assert.Empty(Errors("M", Store +
            "public static class C { public static void M() { using var db = new Store(); var r = db.Ords.Include(o => o.Lns).ThenInclude(l => l.Prod).ToList(); " +
            "Spec.Assert(Spec.Forall(0, r.Count, i => Spec.Forall(0, r[i].Lns.Count, j => r[i].Lns[j].OrdId == r[i].Id && r[i].Lns[j].Prod != null && r[i].Lns[j].Prod!.Id == r[i].Lns[j].ProdId))); } }"));

        [Fact]
        public void ThenInclude_Tracked_AfterTheContextTrackedSome_SaysNothing() => Assert.NotEmpty(Errors("M", Store +
            "public static class C { public static async Task M() { using var db = new Store(); var p = await db.Prods.ToListAsync(); var r = await db.Ords.Include(o => o.Lns).ThenInclude(l => l.Prod).ToListAsync(); " +
            "Spec.Assert(Spec.Forall(0, r.Count, i => Spec.Forall(0, r[i].Lns.Count, j => r[i].Lns[j].OrdId == r[i].Id && r[i].Lns[j].Prod != null && r[i].Lns[j].Prod!.Id == r[i].Lns[j].ProdId))); } }"));

        [Fact]
        public void Include_Tracked_WhatItLoadsIsTrackedAfter() => Assert.NotEmpty(Errors("M", Store +
            "public static class C { public static async Task M() { using var db = new Store(); var os = await db.Ords.Include(o => o.Lns).ToListAsync(); " +
            "var r = await db.Lns.Where(l => l.ProdId > 5).ToListAsync(); Spec.Assert(Spec.Forall(0, r.Count, i => r[i].ProdId > 5)); } }"));

        [Fact]
        public void Include_Tracked_InAContextPassedIn_SaysNothing() => Assert.NotEmpty(Errors("M",
            "public static class C { public static async Task M(Shop db) { var r = await db.Orders.Include(o => o.Customer).ToListAsync(); " +
            "Spec.Assert(Spec.Forall(0, r.Count, i => r[i].Customer == null || r[i].Customer!.Id == r[i].CustomerId)); } }"));

        [Fact]
        public void Include_ByName_SaysNothing() => Assert.NotEmpty(Errors("M",
            "public static class C { public static async Task M(Shop db) { var r = await db.Orders.AsNoTracking().Include(\"Customer\").ToListAsync(); " +
            "Spec.Assert(Spec.Forall(0, r.Count, i => r[i].Customer == null)); } }"));

        [Fact]
        public void IdentityResolution_SaysNothingOfNavigations() => Assert.NotEmpty(Errors("M",
            "public static class C { public static async Task M(Shop db) { var r = await db.Orders.AsNoTrackingWithIdentityResolution().ToListAsync(); " +
            "Spec.Assert(Spec.Forall(0, r.Count, i => r[i].Customer == null)); } }"));

        [Fact]
        public void Include_ACycleWithoutTracking_IsReported() => Assert.Equal(new[] { "CSV1032" }, Errors("M",
            "public static class C { public static async Task<int> M(Shop db) { var r = await db.Orders.AsNoTracking().Include(o => o.Customer).ThenInclude(c => c!.Orders).ToListAsync(); return r.Count; } }"));

        [Fact]
        public void Include_ACycleTracked_IsNot() => Assert.Empty(Errors("M",
            "public static class C { public static async Task<int> M(Shop db) { var r = await db.Orders.Include(o => o.Customer).ThenInclude(c => c!.Orders).ToListAsync(); return r.Count; } }"));

        // ---- the change tracker (CSV1033) ----

        [Fact]
        public void Tracked_LoadChangeSave_Verifies() => Assert.Empty(Errors("M",
            "public static class C { public static async Task M(int id) { using var db = new Shop(); " +
            "var o = await db.Orders.FirstOrDefaultAsync(o => o.Id == id); if (o == null) return; o.Total = 5; await db.SaveChangesAsync(); } }"));

        [Fact]
        public void Attach_ToANewContext_Verifies() => Assert.Empty(Errors("M",
            "public static class C { public static void M() { using var db = new Shop(); db.Attach(new Order { Id = 1 }); } }"));

        [Fact]
        public void Attach_SameKeyTwice_IsReported() => Assert.Equal(new[] { "CSV1033" }, Errors("M",
            "public static class C { public static void M() { using var db = new Shop(); db.Attach(new Order { Id = 1 }); db.Attach(new Order { Id = 1 }); } }"));

        [Fact]
        public void Attach_ToAContextTrackingWhoKnowsWhat_IsReported() => Assert.Equal(new[] { "CSV1033" }, Errors("M",
            "public static class C { public static void M(Shop db) { db.Attach(new Order { Id = 1 }); } }"));

        [Fact]
        public void Add_WithAGeneratedKey_NeverClashes() => Assert.Empty(Errors("M",
            "public static class C { public static async Task M(Shop db) { db.Orders.Add(new Order { Total = 3 }); await db.SaveChangesAsync(); } }"));

        [Fact]
        public void Update_ALoadedGraph_IsReported() => Assert.Equal(new[] { "CSV1033" }, Errors("M",
            "public static class C { public static async Task M(int id) { using var db = new Shop(); " +
            "var o = await db.Orders.AsNoTracking().Include(x => x.Customer).FirstOrDefaultAsync(x => x.Id == id); if (o == null) return; " +
            "db.Update(o); await db.SaveChangesAsync(); } }"));

        // (a failure the solver has to search for: found in a fraction of a second, so within a small limit. Whether an
        // object is a row is a question that makes no row; where it did, the search went on to the limit, CSV1902)
        [Fact]
        public void Update_ALoadedGraph_IsReportedWithinASmallLimit() => Assert.Equal(new[] { "CSV1033" }, VerifyEf(Model +
            "public static class C { public static async Task M(int id) { using var db = new Shop(); " +
            "var o = await db.Orders.AsNoTracking().Include(x => x.Customer).FirstOrDefaultAsync(x => x.Id == id); if (o == null) return; " +
            "db.Update(o); await db.SaveChangesAsync(); } }", o => o.TimeoutMs = 3000).Errors("M"));

        [Fact]
        public void Update_ARowAlone_Verifies() => Assert.Empty(Errors("M",
            "public static class C { public static async Task M(int id) { using var db = new Shop(); " +
            "var o = await db.Orders.AsNoTracking().FirstOrDefaultAsync(x => x.Id == id); if (o == null) return; " +
            "db.Update(o); o.Total = 1; await db.SaveChangesAsync(); } }"));

        [Fact]
        public void AfterAFailedSave_TheContextIsDoneWith() => Assert.Equal(new[] { "CSV1033" }, Errors("M",
            "public static class C { public static async Task M(Shop db) { try { await db.SaveChangesAsync(); } catch (DbUpdateConcurrencyException) { await db.SaveChangesAsync(); } } }"));

        [Fact]
        public void ExecuteUpdate_ThenSavingAStaleCopy_IsReported() => Assert.Equal(new[] { "CSV1033" }, Errors("M",
            "public static class C { public static async Task M(int id) { using var db = new Shop(); " +
            "var o = await db.Orders.FirstOrDefaultAsync(x => x.Id == id); if (o == null) return; " +
            "await db.Orders.Where(x => x.Id == id).ExecuteUpdateAsync(s => s.SetProperty(x => x.Shipped, true)); o.Total = 2; await db.SaveChangesAsync(); } }"));

        [Fact]
        public void ExecuteUpdate_ThenReload_Verifies() => Assert.Empty(Errors("M",
            "public static class C { public static async Task M(int id) { using var db = new Shop(); " +
            "var o = await db.Orders.FirstOrDefaultAsync(x => x.Id == id); if (o == null) return; " +
            "await db.Orders.Where(x => x.Id == id).ExecuteUpdateAsync(s => s.SetProperty(x => x.Shipped, true)); await db.Entry(o).ReloadAsync(); o.Total = 2; await db.SaveChangesAsync(); } }"));

        // ---- concurrency tokens (CSV1034) ----

        [Fact]
        public void RowVersion_WrittenByTheProgram_IsReported() => Assert.Equal(new[] { "CSV1034" }, Errors("M",
            "public static class C { public static void M(Customer c) { c.Version = new byte[8]; } }"));

        [Fact]
        public void Token_ChangedBeforeUpdate_IsReported() => Assert.Equal(new[] { "CSV1034" }, Errors("M",
            "public static class C { public static async Task M(int id, System.DateTime now) { using var db = new Shop(); " +
            "var o = await db.Orders.AsNoTracking().FirstOrDefaultAsync(x => x.Id == id); if (o == null) return; " +
            "o.Updated = now; db.Update(o); await db.SaveChangesAsync(); } }"));

        [Fact]
        public void Token_EachOfTwo_IsFollowed() => Assert.Equal(new[] { "CSV1034" }, Errors("M",
            "public sealed class Doc { public int Id { get; set; } [System.ComponentModel.DataAnnotations.ConcurrencyCheck] public int A { get; set; } " +
            "[System.ComponentModel.DataAnnotations.ConcurrencyCheck] public int B { get; set; } }\n" +
            "public sealed class Docs : DbContext { public DbSet<Doc> All => Set<Doc>(); }\n" +
            "public static class C { public static async Task M(int id) { using var db = new Docs(); var d = await db.All.AsNoTracking().FirstOrDefaultAsync(x => x.Id == id); if (d == null) return; " +
            "d.B = 5; db.Update(d); await db.SaveChangesAsync(); } }"));

        [Fact]
        public void Token_ChangedAfterUpdate_Verifies() => Assert.Empty(Errors("M",
            "public static class C { public static async Task M(int id, System.DateTime now) { using var db = new Shop(); " +
            "var o = await db.Orders.AsNoTracking().FirstOrDefaultAsync(x => x.Id == id); if (o == null) return; " +
            "db.Update(o); o.Updated = now; await db.SaveChangesAsync(); } }"));

        [Fact]
        public void Token_AwaitBetweenReadAndUpdate_Verifies() => Assert.Empty(Errors("M",
            "public static class C { public static async Task M(int id, System.DateTime now) { using var db = new Shop(); " +
            "var o = await db.Orders.AsNoTracking().FirstOrDefaultAsync(x => x.Id == id); if (o == null) return; " +
            "await using var tx = await db.Database.BeginTransactionAsync(); db.Update(o); o.Updated = now; await db.SaveChangesAsync(); await tx.CommitAsync(); } }"));

        [Fact]
        public void Token_AwaitAfterTheEntityWentOut_IsReported() => Assert.Contains("CSV1034", Errors("M",
            "public static class C { public static Order? Last; public static async Task M(int id) { using var db = new Shop(); " +
            "var o = await db.Orders.AsNoTracking().FirstOrDefaultAsync(x => x.Id == id); if (o == null) return; Last = o; " +
            "await using var tx = await db.Database.BeginTransactionAsync(); db.Update(o); await db.SaveChangesAsync(); await tx.CommitAsync(); } }"));

        [Fact]
        public void Unshared_ColumnsKeptAcrossAwait() => Assert.Empty(Errors("M",
            "public static class C { public static async Task M(int id) { using var db = new Shop(); " +
            "var o = await db.Orders.AsNoTracking().FirstOrDefaultAsync(x => x.Id == id); if (o == null) return; var t = o.Total; " +
            "await db.Customers.CountAsync(); Spec.Assert(o.Total == t); } }"));

        [Fact]
        public void Unshared_LetOut_ColumnsForgottenAcrossAwait() => Assert.NotEmpty(Errors("M",
            "public static class C { public static void Keep(Order o) { } public static async Task M(int id) { using var db = new Shop(); " +
            "var o = await db.Orders.AsNoTracking().FirstOrDefaultAsync(x => x.Id == id); if (o == null) return; var t = o.Total; Keep(o); " +
            "await db.Customers.CountAsync(); Spec.Assert(o.Total == t); } }"));

        [Fact]
        public void RowVersion_SetByTheDatabaseOnSave() => Assert.NotEmpty(Errors("M",
            "public static class C { public static async Task M(int id) { using var db = new Shop(); " +
            "var c = await db.Customers.AsNoTracking().FirstOrDefaultAsync(x => x.Id == id); if (c == null) return; var v = c.Version; " +
            "db.Entry(c).State = EntityState.Modified; await db.SaveChangesAsync(); Spec.Assert(c.Version == v); } }"));

        // ---- Find ----

        private const string Lines =
            "public sealed class Line { public int OrderId { get; set; } public int No { get; set; } public int Qty { get; set; } }\n" +
            "public sealed class LineShop : DbContext { public DbSet<Line> Lines => Set<Line>(); " +
            "protected override void OnModelCreating(ModelBuilder b) { b.Entity<Line>().HasKey(l => new { l.OrderId, l.No }); } }\n";

        [Fact]
        public void Find_ByAKey_GivesItsRow() => Assert.Empty(Errors("M",
            "public static class C { public static void M(Shop db, int id) { var o = db.Orders.Find(id); if (o != null) Spec.Assert(o.Id == id); } }"));

        [Fact]
        public void Find_ByACompositeKey_InTheKeysOrder() => Assert.Empty(Errors("M", Lines +
            "public static class C { public static void M(LineShop db, int order, int no) { var l = db.Lines.Find(order, no); if (l != null) Spec.Assert(l.OrderId == order && l.No == no); } }"));

        [Fact]
        public void Find_ByACompositeKey_NotInAnotherOrder() => Assert.NotEmpty(Errors("M", Lines +
            "public static class C { public static void M(LineShop db, int order, int no) { var l = db.Lines.Find(no, order); if (l != null) Spec.Assert(l.OrderId == order); } }"));

        // ---- inheritance ----

        private const string Zoo =
            "public abstract class Animal { public int Id { get; set; } public string Name { get; set; } = \"\"; public bool Gone { get; set; } }\n" +
            "public sealed class Dog : Animal { public int Barks { get; set; } }\n" +
            "public sealed class Cat : Animal { public int Lives { get; set; } }\n" +
            "public sealed class ZooDb : DbContext { public DbSet<Animal> Animals => Set<Animal>(); " +
            "protected override void OnModelCreating(ModelBuilder b) { b.Entity<Dog>(); b.Entity<Cat>(); b.Entity<Animal>().HasQueryFilter(a => !a.Gone).HasIndex(a => a.Name).IsUnique(); } }\n";

        [Fact]
        public void Inheritance_ADerivedType_HasItsRootsKey() => Assert.Empty(Errors("M", Zoo +
            "public static class C { public static void M(ZooDb db, int id) { var d = db.Set<Dog>().Find(id); if (d != null) Spec.Assert(d.Id == id); } }"));

        [Fact]
        public void Inheritance_ADerivedType_HasItsRootsFilter() => Assert.Empty(Errors("M", Zoo +
            "public static class C { public static async Task M(ZooDb db) { var r = await db.Set<Dog>().AsNoTracking().ToListAsync(); Spec.Assert(Spec.Forall(0, r.Count, i => !r[i].Gone)); } }"));

        [Fact]
        public void Inheritance_ADerivedType_HasItsRootsUniqueIndex() => Assert.Empty(Errors("M", Zoo +
            "public static class C { public static Dog? M(ZooDb db, string name) { return db.Set<Dog>().AsNoTracking().SingleOrDefault(d => d.Name == name); } }"));

        [Fact]
        public void Inheritance_ADerivedType_OnAnotherColumn_MayMatchMore() => Assert.Equal(new[] { "CSV1001" }, Errors("M", Zoo +
            "public static class C { public static Dog? M(ZooDb db, int barks) { return db.Set<Dog>().AsNoTracking().SingleOrDefault(d => d.Barks == barks); } }"));

        // ---- across calls ----

        private const string Helpers =
            "public static class H { public static async Task TrySave(Shop db) { try { await db.SaveChangesAsync(); } catch (DbUpdateException) { } } " +
            "public static async Task Save(Shop db) { await db.SaveChangesAsync(); } " +
            "public static async Task ShipAll(Shop db) { await db.Orders.ExecuteUpdateAsync(s => s.SetProperty(o => o.Shipped, true)); } }\n";

        [Fact]
        public void Calls_ACalleeThatSwallowsAFailedSave_LeavesTheContextBroken() => Assert.Equal(new[] { "CSV1033" }, Errors("M", Helpers +
            "public static class C { public static async Task M() { using var db = new Shop(); db.Orders.Add(new Order()); await H.TrySave(db); db.Orders.Add(new Order()); } }"));

        [Fact]
        public void Calls_ACalleeThatSaves_LeavesTheContextUsable() => Assert.Empty(Errors("M", Helpers +
            "public static class C { public static async Task M() { using var db = new Shop(); db.Orders.Add(new Order()); await H.Save(db); db.Orders.Add(new Order()); } }"));

        [Fact]
        public void Calls_ACalleesSave_AndTheCallers_AreTwoOutsideATransaction() => Assert.Equal(new[] { "CSV1035" }, Errors("M", Helpers +
            "public static class C { public static async Task M() { using var db = new Shop(); db.Orders.Add(new Order()); await H.Save(db); db.Orders.Add(new Order()); await db.SaveChangesAsync(); } }"));

        [Fact]
        public void Calls_ACalleesBulkUpdate_MakesTrackedRowsStale() => Assert.Equal(new[] { "CSV1033" }, Errors("M", Helpers +
            "public static class C { public static async Task M(int id) { using var db = new Shop(); var o = await db.Orders.FirstOrDefaultAsync(x => x.Id == id); if (o == null) return; " +
            "await H.ShipAll(db); o.Total = 1; await db.SaveChangesAsync(); } }"));

        // ---- compiled queries ----

        private const string Compiled =
            "public static class Q { public static readonly Func<Shop, int, IEnumerable<Order>> Large = EF.CompileQuery((Shop db, int above) => db.Orders.AsNoTracking().Where(o => o.Total > above)); " +
            "public static readonly Func<Shop, int, Order?> ById = EF.CompileQuery((Shop db, int id) => db.Orders.AsNoTracking().FirstOrDefault(o => o.Id == id)); " +
            "public static readonly Func<Shop, Order?> AnyOne = EF.CompileQuery((Shop db) => db.Orders.AsNoTracking().FirstOrDefault()); }\n";

        [Fact]
        public void CompiledQuery_OfAValue_IsTheQueryItsLambdaWrites() => Assert.Empty(Errors("M", Compiled +
            "public static class C { public static void M(Shop db, int id) { var o = Q.ById(db, id); if (o != null) Spec.Assert(o.Id == id); } }"));

        [Fact]
        public void CompiledQuery_OfAValue_IsCheckedAsItsQuery() => Assert.Contains("CSV1031", Errors("M", Compiled +
            "public static class C { public static Order? M(Shop db) => Q.AnyOne(db); }"));

        [Fact]
        public void CompiledQuery_OfASequence_IsALibraryCall() => Assert.NotEmpty(Errors("M", Compiled +
            "public static class C { public static void M(Shop db) { var r = Q.Large(db, 5).ToList(); Spec.Assert(Spec.Forall(0, r.Count, i => r[i].Total > 5)); } }"));

        // ---- the local view ----

        [Fact]
        public void Local_OfANewContext_IsEmpty() => Assert.Empty(Errors("M",
            "public static class C { public static void M() { using var db = new Shop(); var n = db.Orders.Local.Count; var any = db.Orders.Local.Any(); Spec.Assert(n == 0 && !any); } }"));

        [Fact]
        public void Local_HasWhatIsAdded() => Assert.Empty(Errors("M",
            "public static class C { public static void M() { using var db = new Shop(); db.Orders.Add(new Order { Total = 3 }); " +
            "var any = db.Orders.Local.Any(x => x.Total == 3); var all = db.Orders.Local.All(x => x.Total == 3); Spec.Assert(any && all); } }"));

        [Fact]
        public void Local_NotWhatIsRemoved() => Assert.Empty(Errors("M",
            "public static class C { public static void M() { using var db = new Shop(); var o = new Order { Total = 3 }; db.Orders.Add(o); db.Orders.Remove(o); " +
            "var n = db.Orders.Local.Count; Spec.Assert(n == 0); } }"));

        [Fact]
        public void Local_OfTwoAdded_IsNotOne() => Assert.NotEmpty(Errors("M",
            "public static class C { public static void M() { using var db = new Shop(); db.Orders.Add(new Order { Total = 3 }); db.Orders.Add(new Order { Total = 4 }); " +
            "var n = db.Orders.Local.Count; Spec.Assert(n <= 1); } }"));

        [Fact]
        public void Local_OfAContextPassedIn_IsUnknown() => Assert.NotEmpty(Errors("M",
            "public static class C { public static void M(Shop db) { var n = db.Orders.Local.Count; Spec.Assert(n == 0); } }"));

        [Fact]
        public void Local_HoldsOneEntityOfAKey_AndOfAnAlternateKey()
        {
            // (EF keeps an identity map for the key and for each alternate key: a second instance with a key's value
            // isn't tracked, EF throws. A unique index is checked by the database, when the context saves)
            var r = VerifyEf(@"using CsVerify.Ef;
public sealed class Locker
{
    public long Id { get; set; }
    public Guid Tag { get; set; }
    public int Slot { get; set; }
    public bool Closed { get; set; }
}
public sealed class Db(DbContextOptions<Db> options) : DbContext(options)
{
    protected override void OnModelCreating(ModelBuilder b)
    {
        b.Entity<Locker>().HasAlternateKey(l => l.Tag);
        b.Entity<Locker>().HasIndex(l => l.Slot).IsUnique();
    }
}
public static class C
{
    public static Locker? ByTag(Db db, Guid tag) => db.Set<Locker>().Local.SingleOrDefault(l => l.Tag == tag && !l.Closed);
    public static Locker? BySlot(Db db, int slot) => db.Set<Locker>().Local.SingleOrDefault(l => l.Slot == slot);
    public static Locker? ById(Db db, long id)
    {
        Spec.Requires(id != 0);
        return db.Set<Locker>().Local.SingleOrDefault(l => l.Id == id);
    }
    public static Locker? ByAnyId(Db db, long id) => db.Set<Locker>().Local.SingleOrDefault(l => l.Id == id);
    public static void AddToAny(Db db, Guid tag) => db.Set<Locker>().Add(new Locker { Tag = tag });
    public static void AddWhereNoneHasIt(Db db, Guid tag)
    {
        Spec.Requires(!db.Tracks<Locker>(l => l.Tag == tag));
        Spec.Ensures(db.Tracks<Locker>(l => l.Tag == tag));
        db.Set<Locker>().Add(new Locker { Tag = tag });
    }
    public static void AddWhereAnotherMayHaveIt(Db db, Guid tag, Guid other)
    {
        Spec.Requires(!db.Tracks<Locker>(l => l.Tag == other));
        db.Set<Locker>().Add(new Locker { Tag = tag });
    }
    public static void AddTwiceWhereNoneHasIt(Db db, Guid tag)
    {
        Spec.Requires(!db.Tracks<Locker>(l => l.Tag == tag));
        AddWhereNoneHasIt(db, tag);
        AddWhereNoneHasIt(db, tag);
    }
    public static void AddToNewByContract(DbContextOptions<Db> options, Guid tag)
    {
        using var db = new Db(options);
        AddWhereNoneHasIt(db, tag);
    }
    public static void AddToNew(DbContextOptions<Db> options, Guid tag)
    {
        using var db = new Db(options);
        db.Set<Locker>().Add(new Locker { Tag = tag });
    }
    public static void AddTwoApart(DbContextOptions<Db> options, Guid a, Guid b)
    {
        Spec.Requires(a != b);
        using var db = new Db(options);
        db.Set<Locker>().Add(new Locker { Tag = a });
        db.Set<Locker>().Add(new Locker { Tag = b });
    }
    public static void AddTwoOfATag(DbContextOptions<Db> options, Guid tag)
    {
        using var db = new Db(options);
        db.Set<Locker>().Add(new Locker { Tag = tag });
        db.Set<Locker>().Add(new Locker { Tag = tag });
    }
    public static void AttachOfATag(DbContextOptions<Db> options, Guid tag)
    {
        using var db = new Db(options);
        db.Set<Locker>().Add(new Locker { Tag = tag });
        db.Set<Locker>().Attach(new Locker { Id = 5, Tag = tag });
    }
    public static void Retag(DbContextOptions<Db> options, Guid a, Guid b)
    {
        Spec.Requires(a != b);
        using var db = new Db(options);
        db.Set<Locker>().Add(new Locker { Tag = a });
        var other = new Locker { Tag = b };
        db.Set<Locker>().Add(other);
        other.Tag = a;
    }
}");
            foreach (var ok in new[] { "ByTag", "ById", "AddToNew", "AddTwoApart", "AddWhereNoneHasIt", "AddToNewByContract" })
            {
                Assert.True(r.Errors(ok).Length == 0, r.Explain(ok));
            }
            // (a unique index says nothing of what is tracked; two entities added and not saved both have the key 0)
            Assert.Equal(new[] { "CSV1001" }, r.Errors("BySlot"));
            Assert.Equal(new[] { "CSV1001" }, r.Errors("ByAnyId"));
            // (a second instance of an alternate key's value: EF throws at Add and Attach, and where it finds an added
            // entity's changed to it. A context passed in may track one with any value)
            foreach (var clash in new[] { "AddToAny", "AddTwoOfATag", "AttachOfATag", "Retag", "AddWhereAnotherMayHaveIt" })
            {
                Assert.Equal(new[] { "CSV1033" }, r.Errors(clash));
            }
            // (which keys may clash: the key, unset here, isn't the one)
            Assert.Contains("the same key (Id or Tag)", r.Explain("AddToAny"));
            // (what a context passed in tracks is its caller's to say, Tracks: the second call's precondition fails)
            Assert.Equal(new[] { "CSV1001" }, r.Errors("AddTwiceWhereNoneHasIt"));
        }

        [Fact]
        public void Local_ByAnAlternateKeyOfAConvertedStruct_HoldsOne()
        {
            // (a key's values are compared as their type compares them: a record struct a column converts to, by its
            // fields, as its == does. Whether the key is a foreign key too changes nothing)
            var r = VerifyEf(@"
public readonly record struct DepotId(Guid Value);
public sealed class Depot { public long Key { get; set; } public DepotId Id { get; set; } }
public sealed class Parcel { public long Id { get; set; } public DepotId DepotId { get; set; } public bool Gone { get; set; } }
public sealed class Crate { public long Id { get; set; } public DepotId DepotId { get; set; } public bool Gone { get; set; } }
public sealed class Db(DbContextOptions<Db> options) : DbContext(options)
{
    protected override void OnModelCreating(ModelBuilder b)
    {
        b.Entity<Depot>().HasKey(d => d.Key);
        b.Entity<Depot>().Property(d => d.Id).HasConversion(id => id.Value, v => new DepotId(v));
        b.Entity<Depot>().HasAlternateKey(d => d.Id);
        b.Entity<Parcel>().HasOne<Depot>().WithMany().HasForeignKey(x => x.DepotId).HasPrincipalKey(d => d.Id);
        b.Entity<Parcel>().Property(x => x.DepotId).HasConversion(id => id.Value, v => new DepotId(v));
        b.Entity<Parcel>().HasAlternateKey(x => x.DepotId);
        b.Entity<Crate>().Property(x => x.DepotId).HasConversion(id => id.Value, v => new DepotId(v));
        b.Entity<Crate>().HasAlternateKey(x => x.DepotId);
    }
}
public static class C
{
    public static Parcel? OfDepot(Db db, DepotId id) => db.Set<Parcel>().Local.SingleOrDefault(o => o.DepotId == id && !o.Gone);
    public static Parcel? OfDepotByValue(Db db, Guid id) => db.Set<Parcel>().Local.SingleOrDefault(o => o.DepotId.Value == id && !o.Gone);
    public static Crate? CrateOfDepot(Db db, DepotId id) => db.Set<Crate>().Local.SingleOrDefault(o => o.DepotId == id && !o.Gone);
    public static void AddOfOneValue(DbContextOptions<Db> options, DepotId a, DepotId b)
    {
        Spec.Requires(a.Value == b.Value);
        using var db = new Db(options);
        db.Set<Crate>().Add(new Crate { DepotId = a });
        db.Set<Crate>().Add(new Crate { DepotId = b });
    }
    public static void AddApart(DbContextOptions<Db> options, DepotId a, DepotId b)
    {
        Spec.Requires(a != b);
        using var db = new Db(options);
        db.Set<Crate>().Add(new Crate { DepotId = a });
        db.Set<Crate>().Add(new Crate { DepotId = b });
    }
}");
            foreach (var ok in new[] { "OfDepot", "OfDepotByValue", "CrateOfDepot", "AddApart" })
            {
                Assert.True(r.Errors(ok).Length == 0, r.Explain(ok));
            }
            // (two structs of one value are one key's value, whichever structs they are)
            Assert.Equal(new[] { "CSV1033" }, r.Errors("AddOfOneValue"));
        }

        [Fact]
        public void AKeyEfGenerates_LeftUnset_MeetsNone_AndIsGivenItsValue()
        {
            // (which properties EF generates is its model's to say: an alternate key's too, ValueGeneratedOnAdd; a key
            // configured ValueGeneratedNever isn't. One left at its type's default is given a value where EF starts
            // tracking the entity, so it is no second instance of another's; the database's is there after the save)
            var r = VerifyEf(@"
public sealed class Change { public long Id { get; set; } public Guid Code { get; set; } public int Action { get; set; } }
public sealed class Stamp { public int Id { get; set; } public int No { get; set; } }
public sealed class Db(DbContextOptions<Db> options) : DbContext(options)
{
    protected override void OnModelCreating(ModelBuilder b)
    {
        b.Entity<Change>().HasAlternateKey(x => x.Code);
        b.Entity<Change>().Property(x => x.Code).ValueGeneratedOnAdd();
        b.Entity<Stamp>().Property(x => x.Id).ValueGeneratedNever();
    }
}
public static class C
{
    public static void AddNew(Db db, int action) => db.Set<Change>().Add(new Change { Action = action });
    public static void AddGiven(Db db, Change change) => db.Set<Change>().Add(change);
    public static void AddGivenUnset(Db db, Change change)
    {
        Spec.Requires(change.Id == 0 && change.Code == Guid.Empty);
        db.Set<Change>().Add(change);
    }
    public static void AddSet(Db db, Guid code) => db.Set<Change>().Add(new Change { Code = code });
    public static void AddEach(Db db) => db.Set<Change>().AddRange(new List<Change> { new Change(), new Change() });
    public static void AttachKeyed(DbContextOptions<Db> options)
    {
        using var db = new Db(options);
        db.Set<Change>().Attach(new Change { Id = 50 });
        db.Set<Change>().Attach(new Change { Id = 51 });
    }
    public static void NeverGenerated(DbContextOptions<Db> options)
    {
        using var db = new Db(options);
        db.Set<Stamp>().Add(new Stamp { No = 1 });
        db.Set<Stamp>().Add(new Stamp { No = 2 });
    }
    public static void StillUnset(Db db)
    {
        var x = new Change();
        db.Set<Change>().Add(x);
        Spec.Assert(x.Code == Guid.Empty);
    }
    public static void KeyStillUnset(Db db)
    {
        var x = new Change();
        db.Set<Change>().Add(x);
        Spec.Assert(x.Id == 0);
    }
    public static void SavedIsSet(Db db)
    {
        var x = new Change();
        db.Set<Change>().Add(x);
        db.SaveChanges();
        Spec.Assert(x.Code != Guid.Empty && x.Id != 0);
    }
    public static void Save(Db db) { db.SaveChanges(); }
    public static void SavedElsewhere(Db db)
    {
        var x = new Change();
        db.Set<Change>().Add(x);
        Save(db);
        Spec.Assert(x.Id == 0);
    }
    public static Change? ByCode(Db db, Guid code)
    {
        Spec.Requires(code != Guid.Empty);
        return db.Set<Change>().Local.SingleOrDefault(x => x.Code == code);
    }
    public static Change? ByAnyCode(Db db, Guid code) => db.Set<Change>().Local.SingleOrDefault(x => x.Code == code);
}");
            foreach (var ok in new[] { "AddNew", "AddGivenUnset", "AddEach", "AttachKeyed", "SavedIsSet", "ByCode" })
            {
                Assert.True(r.Errors(ok).Length == 0, r.Explain(ok));
            }
            // (a value the program set may be another tracked entity's; a key never generated is the program's at 0 too)
            foreach (var clash in new[] { "AddGiven", "AddSet", "NeverGenerated" })
            {
                Assert.Equal(new[] { "CSV1033" }, r.Errors(clash));
            }
            // (after Add the property holds a value not known: a generator's, or the default still while EF keeps a
            // temporary one; after a save, here or in a method called, the database's)
            foreach (var unknown in new[] { "StillUnset", "KeyStillUnset", "SavedElsewhere" })
            {
                Assert.Equal(new[] { "CSV1004" }, r.Errors(unknown));
            }
            // (entities added and not saved may all have the key unset)
            Assert.Equal(new[] { "CSV1001" }, r.Errors("ByAnyCode"));
        }

        [Theory]
        [InlineData("Ticket?")]
        [InlineData("Holder")]
        public void AGeneratedKeyOfAValueObject_IsUnsetWhereItIsNull(string key)
        {
            // (EF takes a key at its type's default for not set: null for a class, whose own Equals compares its fields,
            // and for a record struct one that holds such a null. It reads no object, so what EF gives every entity it
            // starts tracking, or saves, says it)
            var r = VerifyEf(@"
public sealed record Ticket { public Ticket(string text) { Text = text; } public string Text { get; } }
public readonly record struct Holder(Ticket? Held);
public sealed class Change { public long Id { get; set; } public KEY Code { get; set; } public int Action { get; set; } }
public sealed class Db(DbContextOptions<Db> options) : DbContext(options)
{
    protected override void OnModelCreating(ModelBuilder b)
    {
        b.Entity<Change>().Property(x => x.Code).HasConversion(c => TEXT, s => MADE).ValueGeneratedOnAdd();
        b.Entity<Change>().HasAlternateKey(x => x.Code);
    }
}
public static class C
{
    public static void AddNew(Db db, int action) => db.Set<Change>().Add(new Change { Action = action });
    public static void AddSet(Db db, KEY code) { Spec.Requires(ISSET); db.Set<Change>().Add(new Change { Code = code }); }
    public static void SavedIsSet(Db db)
    {
        var x = new Change();
        db.Set<Change>().Add(x);
        db.SaveChanges();
        var code = x.Code;
        Spec.Assert(ISSET && x.Id != 0);
    }
    public static void StillUnset(Db db)
    {
        var x = new Change();
        db.Set<Change>().Add(x);
        var code = x.Code;
        Spec.Assert(!(ISSET));
    }
}".Replace("KEY", key).Replace("TEXT", key == "Ticket?" ? "c!.Text" : "c.Held!.Text").Replace("MADE", key == "Ticket?" ? "new Ticket(s)" : "new Holder(new Ticket(s))")
                .Replace("ISSET", key == "Ticket?" ? "code is not null" : "code.Held is not null"));
            foreach (var ok in new[] { "AddNew", "SavedIsSet" })
            {
                Assert.True(r.Errors(ok).Length == 0, r.Explain(ok));
            }
            Assert.Equal(new[] { "CSV1033" }, r.Errors("AddSet"));
            Assert.Equal(new[] { "CSV1004" }, r.Errors("StillUnset"));
        }

        [Fact]
        public void ATrackedQuery_OfAContextHeldInAField_LinksWhatItReads()
        {
            // (what the query tracks may be linked to what the context tracked before: the context is read once, wherever it
            // is held, and an entity written through another's navigation too)
            var r = VerifyEf(@"
public sealed class Owner { public long Id { get; set; } public string Name { get; set; } = """"; public List<Pet> Pets { get; set; } = new(); }
public sealed class Pet { public long Id { get; set; } public long? OwnerId { get; set; } public Owner? Owner { get; set; } }
public sealed class Db(DbContextOptions<Db> options) : DbContext(options)
{
    public DbSet<Owner> Owners => Set<Owner>();
    public DbSet<Pet> Pets => Set<Pet>();
}
public sealed class Primary(Db db)
{
    public List<Owner> Read() => db.Set<Owner>().ToList();
    public List<Pet> ReadWithOwners() => db.Pets.Include(p => p.Owner).ToList();
    public void MayLink(Pet p) { Spec.Requires(p.Owner == null); var all = db.Set<Owner>().ToList(); Spec.Assert(p.Owner == null); }
    public void Untracked(Pet p) { Spec.Requires(p.Owner == null); var all = db.Set<Owner>().AsNoTracking().ToList(); Spec.Assert(p.Owner == null); }
    public void Rename(Pet p) { Spec.Requires(p.Owner != null); p.Owner!.Name = ""x""; Spec.Assert(p.Owner!.Name == ""x""); }
}
public sealed class InAField
{
    private readonly Db _db;
    public InAField(Db db) { _db = db; }
    public List<Owner> ReadField() => _db.Owners.ToList();
}");
            foreach (var ok in new[] { "Read", "ReadWithOwners", "Untracked", "Rename", "ReadField" })
            {
                Assert.True(r.Errors(ok).Length == 0, r.Explain(ok));
            }
            Assert.Equal(new[] { "CSV1004" }, r.Errors("MayLink"));
        }

        [Theory]
        [InlineData("long", "Id != 0", "1")]
        [InlineData("string", "Id != null", "\"a\"")]
        public void AColumnOfAGenericBase_IsReadAndWrittenAsItsEntityHasIt(string key, string set, string value)
        {
            // (a class of the program's own that the entities derive from, by two instantiations: its column holds a value of
            // any type, which each entity reads as its own)
            var r = VerifyEf(@"
public abstract class Keyed<TKey> { public TKey Id { get; set; } = default!; }
public abstract class Linked<TKey> { public TKey? OwnerId { get; set; } }
public sealed class Owner : Keyed<KEY> { public string Name { get; set; } = """"; public List<Pet> Pets { get; set; } = new(); }
public sealed class Pet : Linked<KEY> { public long Id { get; set; } public Owner? Owner { get; set; } }
public sealed class Tag : Keyed<Guid> { public string Name { get; set; } = """"; }
public sealed class Db(DbContextOptions<Db> options) : DbContext(options)
{
    protected override void OnModelCreating(ModelBuilder b)
    {
        b.Entity<Owner>().Property(x => x.Id).ValueGeneratedOnAdd();
        b.Entity<Pet>().HasOne(x => x.Owner).WithMany(x => x.Pets).HasForeignKey(x => x.OwnerId);
        b.Entity<Tag>().Property(x => x.Id).ValueGeneratedNever();
    }
}
public static class C
{
    public static void AddNew(Db db) => db.Set<Owner>().Add(new Owner { Name = ""x"" });
    public static void SavedIsSet(Db db)
    {
        var x = new Owner();
        db.Set<Owner>().Add(x);
        db.SaveChanges();
        Spec.Assert(x.SET);
    }
    public static void StillUnset(Db db)
    {
        var x = new Owner();
        db.Set<Owner>().Add(x);
        Spec.Assert(!(x.SET));
    }
    public static void AnothersKeyStays(Db db, Guid id)
    {
        var t = db.Set<Tag>().Find(id);
        if (t == null) return;
        db.Set<Owner>().Add(new Owner());
        db.SaveChanges();
        Spec.Assert(t.Id == id);
    }
    public static void Relink(Db db, Pet p, Owner o) { p.Owner = o; db.SaveChanges(); }
    public static void KeyFollows(Db db, Pet p, Owner o)
    {
        var before = p.OwnerId;
        p.Owner = o;
        db.SaveChanges();
        Spec.Assert(p.OwnerId == before);
    }
    public static Owner? Find(Db db) => db.Set<Owner>().Find(VALUE);
    public static void SetByEntry(Db db, Pet p) { db.Entry(p).Property(x => x.OwnerId).CurrentValue = VALUE; Spec.Assert(p.OwnerId == VALUE); }
}".Replace("KEY", key).Replace("SET", set).Replace("VALUE", key == "long" ? "1L" : value));
            // (a new string key isn't known to be null, as its type says it never is: it may be one the context tracks)
            string[] But(string method) => r.Errors(method).Where(x => key == "long" || x != "CSV1033").ToArray();
            foreach (var ok in new[] { "AddNew", "SavedIsSet", "AnothersKeyStays", "Relink", "Find" })
            {
                Assert.True(But(ok).Length == 0, ok + ": " + r.Explain(ok));
            }
            Assert.Equal(new[] { "CSV1004" }, But("StillUnset"));
            Assert.Equal(new[] { "CSV1004" }, r.Errors("KeyFollows"));
            Assert.DoesNotContain("CSV1902", r.Errors("SetByEntry"));
        }

        [Fact]
        public void AnEntityRemoved_OfAnIdentityContext_IsVerified()
        {
            // (EF may change the foreign keys of what it tracks: Identity's, of its generic classes, among them)
            var r = VerifyEf(@"using Microsoft.AspNetCore.Identity;
using Microsoft.AspNetCore.Identity.EntityFrameworkCore;
public sealed class Other { public long Id { get; set; } public string Name { get; set; } = """"; }
public sealed class User : IdentityUser<long> { public string Nick { get; set; } = """"; }
public sealed class Db(DbContextOptions<Db> options) : IdentityDbContext<User, IdentityRole<long>, long>(options) { public DbSet<Other> Others => Set<Other>(); }
public static class C
{
    public static void RemoveOther(Db db, Other o) { Spec.Requires(o.Id != 0); db.Remove(o); Spec.Assert(false); }
    public static void RemoveAndSave(Db db) { foreach (var o in db.Others.ToList()) db.Remove(o); db.SaveChanges(); }
    public static void AddUser(Db db) => db.Set<User>().Add(new User { Nick = ""x"" });
}");
            Assert.Contains("CSV1004", r.Errors("RemoveOther"));
            Assert.True(r.Errors("RemoveAndSave").Length == 0, r.Explain("RemoveAndSave"));
            Assert.True(r.Errors("AddUser").Length == 0, r.Explain("AddUser"));
        }

        [Fact]
        public void ANewGuid_IsNoKeyTheContextTracks()
        {
            // (Guid.NewGuid gives a Guid there wasn't, as new gives an object there wasn't: no entity the context
            // tracks has it in a key, whether it was read, found, added or given its value by EF. A constructor that
            // sets one says so with Spec.Fresh; an initializer needs nothing said. A constructor's own object isn't
            // tracked yet, so what it sets changes no context: what the caller knew of one is still so. In a loop
            // too: what the context tracked at an iteration's start was there then)
            var r = VerifyEf(@"using CsVerify.Ef;
public sealed class Change
{
    public long Id { get; set; }
    public Guid Code { get; set; }
    public Change() { Spec.Ensures(Spec.Fresh(Code)); Code = Guid.NewGuid(); }
}
public sealed class Unsaid { public long Id { get; set; } public Guid Code { get; set; } public Unsaid() { Code = Guid.NewGuid(); } }
public sealed class Plain { public long Id { get; set; } public Guid Code { get; set; } }
public sealed class Auto { public long Id { get; set; } public Guid Code { get; set; } = Guid.NewGuid(); }
public sealed class Keyed
{
    public long Id { get; set; }
    public Guid Code { get; set; }
    public Keyed(Guid code) { Spec.Ensures(Code == code && Id == 0); Code = code; }
}
public sealed class Db(DbContextOptions<Db> options) : DbContext(options)
{
    protected override void OnModelCreating(ModelBuilder b)
    {
        b.Entity<Keyed>().HasAlternateKey(x => x.Code);
        b.Entity<Change>().HasAlternateKey(x => x.Code);
        b.Entity<Change>().Property(x => x.Code).ValueGeneratedOnAdd();
        b.Entity<Unsaid>().HasAlternateKey(x => x.Code);
        b.Entity<Plain>().HasAlternateKey(x => x.Code);
        b.Entity<Auto>().HasAlternateKey(x => x.Code);
        b.Entity<Auto>().Property(x => x.Code).ValueGeneratedOnAdd();
    }
}
public static class C
{
    public static void AddMade(Db db) => db.Set<Change>().Add(new Change());
    public static void AddTwoMade(Db db) { db.Set<Change>().Add(new Change()); db.Set<Change>().Add(new Change()); }
    public static void AddInitialized(Db db) => db.Set<Plain>().Add(new Plain { Code = Guid.NewGuid() });
    public static void AddAuto(Db db) { db.Set<Auto>().Add(new Auto()); db.Set<Auto>().Add(new Auto()); }
    public static void AddAfterQuery(Db db)
    {
        var all = db.Set<Plain>().ToList();
        db.Set<Plain>().Add(new Plain { Code = Guid.NewGuid() });
    }
    public static void AddAfterFind(Db db, long id)
    {
        var found = db.Set<Plain>().Find(id);
        db.Set<Plain>().Add(new Plain { Code = Guid.NewGuid() });
    }
    public static void AddAfterSave(Db db)
    {
        db.Set<Plain>().Add(new Plain { Code = Guid.NewGuid() });
        db.SaveChanges();
        db.Set<Plain>().Add(new Plain { Code = Guid.NewGuid() });
    }
    public static void AddAfterGenerated(Db db, Auto given)
    {
        Spec.Requires(given.Id == 0 && given.Code == Guid.Empty);
        db.Set<Auto>().Add(given);
        db.Set<Auto>().Add(new Auto());
    }
    public static void AddConstructed(Db db, Guid code)
    {
        Spec.Requires(!db.Tracks<Keyed>(x => x.Code == code));
        db.Set<Keyed>().Add(new Keyed(code));
    }
    public static void AddUnsaid(Db db) => db.Set<Unsaid>().Add(new Unsaid());
    public static void AddSame(Db db)
    {
        var code = Guid.NewGuid();
        db.Set<Plain>().Add(new Plain { Code = code });
        db.Set<Plain>().Add(new Plain { Code = code });
    }
    public static void AddInALoop(Db db, int n)
    {
        for (int i = 0; i < n; i++)
        {
            db.Set<Plain>().Add(new Plain { Code = Guid.NewGuid() });
        }
    }
    public static void AddMadeInALoop(Db db, int n)
    {
        for (int i = 0; i < n; i++)
        {
            db.Set<Change>().Add(new Change());
        }
    }
    public static void AddSameInALoop(Db db, int n)
    {
        var code = Guid.NewGuid();
        for (int i = 0; i < n; i++)
        {
            db.Set<Plain>().Add(new Plain { Code = code });
        }
    }
    public static void Other(Db db) => db.Set<Plain>().Add(new Plain { Code = Guid.NewGuid() });
    public static void MadeBefore(Db db)
    {
        var code = Guid.NewGuid();
        Other(db);
        db.Set<Plain>().Add(new Plain { Code = code });
    }
    public static void StillSound(Db db)
    {
        var all = db.Set<Plain>().ToList();
        db.Set<Plain>().Add(new Plain { Code = Guid.NewGuid() });
        db.SaveChanges();
        Spec.Assert(false);
    }
}");
            foreach (var ok in new[] { "AddMade", "AddTwoMade", "AddInitialized", "AddAuto", "AddAfterQuery", "AddAfterFind", "AddAfterSave", "AddAfterGenerated", "AddConstructed", "AddInALoop", "AddMadeInALoop", "Other", "Change..ctor" })
            {
                Assert.True(r.Errors(ok).Length == 0, r.Explain(ok));
            }
            // (a constructor that doesn't say its Guid is new gives one that may be any; one Guid twice is one key's
            // value twice; and what a method called tracks isn't known, so a Guid made before it may be there)
            foreach (var clash in new[] { "AddUnsaid", "AddSame", "AddSameInALoop", "MadeBefore" })
            {
                Assert.Equal(new[] { "CSV1033" }, r.Errors(clash));
            }
            Assert.Equal(new[] { "CSV1004" }, r.Errors("StillSound"));
        }

        [Fact]
        public void WhatAContextPassedInTracks_IsItsCallersToSay()
        {
            // (Tracks, of the Spec library: the context tracks an entity of the type that the condition holds of. A
            // repository's context is a field; the fact is of the context, whoever holds it)
            var r = VerifyEf(@"using CsVerify.Ef;
public sealed class Locker
{
    public long Id { get; set; }
    public Guid Tag { get; set; }
    public int Slot { get; set; }
}
public sealed class Db(DbContextOptions<Db> options) : DbContext(options)
{
    protected override void OnModelCreating(ModelBuilder b) => b.Entity<Locker>().HasAlternateKey(l => l.Tag);
}
public sealed class Lockers
{
    private readonly Db _db;
    public Lockers(Db db) { Spec.Ensures(_db == db); _db = db; }
    public void Add(Guid tag, int slot)
    {
        Spec.Requires(!_db.Tracks<Locker>(l => l.Tag == tag));
        Spec.Ensures(_db.Tracks<Locker>(l => l.Tag == tag && l.Slot == slot));
        _db.Set<Locker>().Add(new Locker { Tag = tag, Slot = slot });
    }
    public void AddAny(Guid tag) => _db.Set<Locker>().Add(new Locker { Tag = tag });
    public void Attach(long id, Guid tag)
    {
        Spec.Requires(id != 0 && !_db.Tracks<Locker>(l => l.Id == id || l.Tag == tag));
        _db.Set<Locker>().Attach(new Locker { Id = id, Tag = tag });
    }
    public void AttachByTagAlone(long id, Guid tag)
    {
        Spec.Requires(id != 0 && !_db.Tracks<Locker>(l => l.Tag == tag));
        _db.Set<Locker>().Attach(new Locker { Id = id, Tag = tag });
    }
    public void AddTwo(Guid a, Guid b)
    {
        Spec.Requires(a != b && !_db.Tracks<Locker>(l => l.Tag == a || l.Tag == b));
        _db.Set<Locker>().Add(new Locker { Tag = a });
        _db.Set<Locker>().Add(new Locker { Tag = b });
    }
    public void Nothing(Guid tag)
    {
        Spec.Requires(!_db.Tracks<Locker>(l => true));
        _db.Set<Locker>().Add(new Locker { Tag = tag });
    }
}
public static class C
{
    public static void New(DbContextOptions<Db> options, Guid tag)
    {
        using var db = new Db(options);
        Spec.Assert(!db.Tracks<Locker>(l => true));
        var lockers = new Lockers(db);
        lockers.Add(tag, 3);
        Spec.Assert(db.Tracks<Locker>(l => l.Slot == 3));
    }
    public static void Twice(DbContextOptions<Db> options, Guid tag)
    {
        using var db = new Db(options);
        var lockers = new Lockers(db);
        lockers.Add(tag, 3);
        lockers.Add(tag, 4);
    }
    public static bool NotAContext(object o) { Spec.Requires(!o.Tracks<Locker>(l => true)); return true; }
    public static bool NotAnEntity(Db db) { Spec.Requires(!db.Tracks<string>(s => s.Length > 0)); return true; }
}");
            foreach (var ok in new[] { "Lockers.Add", "Lockers.Attach", "Lockers.AddTwo", "Lockers.Nothing", "C.New" })
            {
                Assert.True(r.Errors(ok).Length == 0, r.Explain(ok));
            }
            Assert.Equal(new[] { "CSV1033" }, r.Errors("Lockers.AddAny"));
            Assert.Equal(new[] { "CSV1033" }, r.Errors("Lockers.AttachByTagAlone"));
            Assert.Equal(new[] { "CSV1001" }, r.Errors("C.Twice"));
            Assert.Equal(new[] { "CSV1902" }, r.Errors("C.NotAContext"));
            Assert.Equal(new[] { "CSV1902" }, r.Errors("C.NotAnEntity"));
        }

        [Fact]
        public void WhatAnyContextTracks_IsForAContractGivenNoContext()
        {
            // (Tracked.Any: some context tracks an entity of the type that the condition holds of. An interface's
            // contract names no context, so it says it of all; the class that implements it has it of its own, and a
            // caller proves it of a Guid just made, requires it in turn, or is told. What the call tracks isn't known
            // after it, in any context)
            var r = VerifyEf(@"using CsVerify.Ef;
public sealed class Member { public long Id { get; set; } public Guid Code { get; set; } }
public sealed class Db(DbContextOptions<Db> options) : DbContext(options)
{
    protected override void OnModelCreating(ModelBuilder b) => b.Entity<Member>().HasAlternateKey(m => m.Code);
}
public interface IMembers { void Add(Member member); }
[ContractClassFor(typeof(IMembers))]
internal abstract class MembersContract : IMembers
{
    public void Add(Member member)
    {
        Spec.Requires(member != null && member.Id == 0 && !Tracked.Any<Member>(m => m.Code == member.Code));
    }
}
public sealed class Members : IMembers
{
    private readonly Db _db;
    public Members(Db db) { _db = db; }
    public void Add(Member member) { _db.Set<Member>().Add(member); }
}
public static class C
{
    public static void New(IMembers members) { Spec.Requires(members != null); members.Add(new Member { Code = Guid.NewGuid() }); }
    public static void TwoNew(IMembers members)
    {
        Spec.Requires(members != null);
        members.Add(new Member { Code = Guid.NewGuid() });
        members.Add(new Member { Code = Guid.NewGuid() });
    }
    public static void Required(IMembers members, Guid code)
    {
        Spec.Requires(members != null && !Tracked.Any<Member>(m => m.Code == code));
        members.Add(new Member { Code = code });
    }
    public static void WithAContext(Db db, Guid code)
    {
        Spec.Requires(!Tracked.Any<Member>(m => m.Code == code));
        Spec.Assert(!db.Tracks<Member>(m => m.Code == code));
        db.Set<Member>().Add(new Member { Code = code });
        Spec.Assert(Tracked.Any<Member>(m => m.Code == code));
    }
    public static void Given(IMembers members, Guid code) { Spec.Requires(members != null); members.Add(new Member { Code = code }); }
    public static void Twice(IMembers members)
    {
        Spec.Requires(members != null);
        var code = Guid.NewGuid();
        members.Add(new Member { Code = code });
        members.Add(new Member { Code = code });
    }
    public static void After(Db db, IMembers members, Guid code)
    {
        Spec.Requires(members != null && !Tracked.Any<Member>(m => m.Code == code));
        members.Add(new Member { Code = code });
        Spec.Assert(!db.Tracks<Member>(m => m.Code == code));
    }
    public static void StillSound(IMembers members) { Spec.Requires(members != null); members.Add(new Member { Code = Guid.NewGuid() }); Spec.Assert(false); }
    public static bool NotAnEntity() { Spec.Requires(!Tracked.Any<string>(s => s.Length > 0)); return true; }
}");
            foreach (var ok in new[] { "Members.Add", "C.New", "C.TwoNew", "C.Required", "C.WithAContext" })
            {
                Assert.True(r.Errors(ok).Length == 0, r.Explain(ok));
            }
            Assert.Equal(new[] { "CSV1001" }, r.Errors("C.Given"));
            Assert.Equal(new[] { "CSV1001" }, r.Errors("C.Twice"));
            Assert.Equal(new[] { "CSV1004" }, r.Errors("C.After"));
            Assert.Equal(new[] { "CSV1004" }, r.Errors("C.StillSound"));
            Assert.Equal(new[] { "CSV1902" }, r.Errors("C.NotAnEntity"));
        }

        [Fact]
        public void Remove_OfOneNotTracked_NeedsItsKey()
        {
            // (Remove attaches what the context doesn't track, as unchanged, then deletes it: a key the database is to
            // generate has only a temporary value then, and EF throws. Not of one read, found or added, nor with its
            // key set; a Guid key is generated where the entity is attached; the state set to Deleted attaches nothing)
            var r = VerifyEf(@"using CsVerify.Ef;
public sealed class Member { public long Id { get; set; } public string Name { get; set; } = """"; }
public sealed class Parcel { public Guid Id { get; set; } public int Weight { get; set; } }
public sealed class Db(DbContextOptions<Db> options) : DbContext(options)
{
    protected override void OnModelCreating(ModelBuilder b) { b.Entity<Member>(); b.Entity<Parcel>(); }
}
public static class C
{
    public static void New(Db db) { db.Set<Member>().Remove(new Member()); }
    public static void Given(Db db, Member m) { Spec.Requires(m != null && !db.Tracks<Member>(x => true)); db.Remove(m); }
    public static void Keyed(Db db) { Spec.Requires(!db.Tracks<Member>(m => m.Id == 5)); db.Set<Member>().Remove(new Member { Id = 5 }); }
    public static void GivenKeyed(Db db, Member m) { Spec.Requires(m != null && m.Id != 0 && !db.Tracks<Member>(x => true)); db.Remove(m); }
    public static void Found(Db db) { var m = db.Set<Member>().Find(1L); if (m != null) { db.Remove(m); } }
    public static void Added(Db db) { var m = new Member(); db.Add(m); db.Remove(m); }
    public static void StateSet(Db db) { Spec.Requires(!db.Tracks<Member>(x => true)); db.Entry(new Member()).State = EntityState.Deleted; }
    public static void AGuidKey(Db db) { db.Remove(new Parcel()); }
    public static void StillSound(Db db) { db.Remove(new Parcel()); Spec.Assert(false); }
}");
            foreach (var ok in new[] { "Keyed", "GivenKeyed", "Found", "Added", "StateSet", "AGuidKey" })
            {
                Assert.True(r.Errors(ok).Length == 0, r.Explain(ok));
            }
            Assert.Equal(new[] { "CSV1033" }, r.Errors("New"));
            Assert.Equal(new[] { "CSV1033" }, r.Errors("Given"));
            Assert.Equal(new[] { "CSV1004" }, r.Errors("StillSound"));
        }

        // ---- transactions (CSV1035) ----

        [Fact]
        public void TwoSaves_OutsideATransaction_AreReported() => Assert.Equal(new[] { "CSV1035" }, Errors("M",
            "public static class C { public static async Task M() { using var db = new Shop(); db.Orders.Add(new Order()); await db.SaveChangesAsync(); " +
            "db.Orders.Add(new Order()); await db.SaveChangesAsync(); } }"));

        [Fact]
        public void TwoSaves_InOneTransaction_Verify() => Assert.Empty(Errors("M",
            "public static class C { public static async Task M() { using var db = new Shop(); await using var tx = await db.Database.BeginTransactionAsync(); " +
            "db.Orders.Add(new Order()); await db.SaveChangesAsync(); db.Orders.Add(new Order()); await db.SaveChangesAsync(); await tx.CommitAsync(); } }"));

        [Fact]
        public void BeginTransaction_WithOneOpen_IsReported() => Assert.Equal(new[] { "CSV1035" }, Errors("M",
            "public static class C { public static async Task M(Shop db) { await using var tx = await db.Database.BeginTransactionAsync(); await db.SaveChangesAsync(); await tx.CommitAsync(); } }"));

        [Fact]
        public void BeginTransaction_JoiningOneOpen_Verifies() => Assert.Empty(Errors("M",
            "public static class C { public static async Task M(Shop db) { " +
            "var own = db.Database.CurrentTransaction == null ? await db.Database.BeginTransactionAsync() : null; " +
            "await db.SaveChangesAsync(); if (own != null) { await own.CommitAsync(); await own.DisposeAsync(); } } }"));

        [Fact]
        public void WhetherATransactionIsOpen_IsRequiredAndAsked()
        {
            var r = VerifyEf(Model + @"public static class C
{
    public static async Task Begin(Shop db) { Spec.Requires(db.Database.CurrentTransaction == null); await using var tx = await db.Database.BeginTransactionAsync(); await db.SaveChangesAsync(); await tx.CommitAsync(); }
    public static void Guarded(Shop db) { if (db.Database.CurrentTransaction is not null) return; using var tx = db.Database.BeginTransaction(); db.SaveChanges(); tx.Commit(); }
    public static void Wrong(Shop db) { if (db.Database.CurrentTransaction is null) return; using var tx = db.Database.BeginTransaction(); db.SaveChanges(); tx.Commit(); }
    public static async Task Calls(Shop db) { using var tx = db.Database.BeginTransaction(); await Begin(db); }
    public static async Task Good() { using var db = new Shop(); await Begin(db); }
}
public sealed class Unit
{
    private readonly Shop _db;
    public Unit(Shop db) => _db = db;
    public async Task<object> BeginAsync() { if (_db.Database.CurrentTransaction is not null) { throw new InvalidOperationException(""open""); } return new Held(await _db.Database.BeginTransactionAsync()); }
    private sealed class Held { private readonly Microsoft.EntityFrameworkCore.Storage.IDbContextTransaction _inner; public Held(Microsoft.EntityFrameworkCore.Storage.IDbContextTransaction inner) => _inner = inner; }
}");
            foreach (var m in new[] { "C.Begin", "C.Guarded", "C.Good", "Unit.BeginAsync" })
            {
                Assert.True(r.Errors(m).Length == 0, r.Explain(m));
            }
            Assert.Equal(new[] { "CSV1035" }, r.Errors("C.Wrong"));
            Assert.Contains("CSV1001", r.Errors("C.Calls"));
        }

        [Fact]
        public void ThatNothingIsUnsaved_IsSaidInAContract()
        {
            var r = VerifyEf(Model + @"public static class C
{
    public static void Add(Shop db) { Spec.Requires(!db.ChangeTracker.HasChanges()); Spec.Ensures(!db.ChangeTracker.HasChanges()); db.Orders.Add(new Order()); try { db.SaveChanges(); } catch (DbUpdateException) { db.ChangeTracker.Clear(); } }
    public static void Left(Shop db) { Spec.Ensures(!db.ChangeTracker.HasChanges()); db.Orders.Add(new Order()); }
    public static void Good() { using var db = new Shop(); using var tx = db.Database.BeginTransaction(); db.Orders.Add(new Order()); db.SaveChanges(); Add(db); tx.Commit(); }
    public static void Unsaved(Shop db) { Spec.Requires(db.Database.CurrentTransaction == null); db.Orders.Add(new Order()); Add(db); }
    public static void Claims(Shop db) { Spec.Ensures(db.ChangeTracker.HasChanges()); db.Orders.Add(new Order()); }
    public static void ClaimsSo(Shop db) { Spec.Ensures(!(!db.ChangeTracker.HasChanges())); db.Orders.Add(new Order()); }
}");
            foreach (var m in new[] { "C.Add", "C.Good" })
            {
                Assert.True(r.Errors(m).Length == 0, r.Explain(m));
            }
            Assert.Equal(new[] { "CSV1002" }, r.Errors("C.Left"));
            Assert.Contains("CSV1001", r.Errors("C.Unsaved"));
            Assert.NotEmpty(r.Errors("C.Claims"));
            Assert.NotEmpty(r.Errors("C.ClaimsSo"));
        }

        [Fact]
        public void Commit_WithChangesNotSaved_IsReported() => Assert.Equal(new[] { "CSV1035" }, Errors("M",
            "public static class C { public static async Task M() { using var db = new Shop(); await using var tx = await db.Database.BeginTransactionAsync(); " +
            "db.Orders.Add(new Order()); await tx.CommitAsync(); } }"));

        // ---- one operation at a time on a context (CSV1036) ----

        [Fact]
        public void TwoQueriesAtOnce_AreReported() => Assert.Equal(new[] { "CSV1036", "CSV1036" }, Errors("M",
            "public static class C { public static async Task M(Shop db) { var a = db.Orders.ToListAsync(); var b = db.Customers.ToListAsync(); await Task.WhenAll(a, b); } }"));

        [Fact]
        public void QueriesOneAfterAnother_Verify() => Assert.Empty(Errors("M",
            "public static class C { public static async Task<int> M(Shop db) { var a = await db.Orders.AsNoTracking().CountAsync(); var b = await db.Customers.CountAsync().ConfigureAwait(false); return a + b; } }", overflow: false));

        [Fact]
        public void ReturningTheTask_LeavesItToTheCaller() => Assert.Empty(Errors("M",
            "public static class C { public static Task<int> M(Shop db) { return db.SaveChangesAsync(); } }"));

        /// <summary>
        /// One of two tasks, by a conditional or a switch expression, is one operation started: returned, or awaited,
        /// as the whole is (#152). Two started and one awaited is still two.
        /// </summary>
        [Fact]
        public void OneOfTwoTasks_IsOneOperation()
        {
            Assert.Empty(Errors("M", "public static class C { public static Task<Order?> M(Shop db, int? id) => id is null ? db.Orders.OrderByDescending(o => o.Id).FirstOrDefaultAsync() : db.Orders.FirstOrDefaultAsync(o => o.Id == id); }"));
            Assert.Empty(Errors("M", "public static class C { public static Task<int> M(Shop db, int k) => k switch { 0 => db.Orders.CountAsync(), _ => db.Customers.CountAsync() }; }"));
            Assert.Empty(Errors("M", "public static class C { public static async Task<int> M(Shop db, bool all) { return await (all ? db.Orders.CountAsync() : db.Customers.CountAsync()); } }"));
            Assert.Equal(new[] { "CSV1036", "CSV1036" }, Errors("M", "public static class C { public static async Task<int> M(Shop db, bool all) { var a = db.Orders.CountAsync(); var b = db.Customers.CountAsync(); return await (all ? a : b); } }"));
        }

        [Fact]
        public void AContextInTaskRun_IsReported() => Assert.Equal(new[] { "CSV1036" }, Errors("M",
            "public static class C { public static async Task M(Shop db) { await Task.Run(() => db.Orders.Count()); } }"));

        [Fact]
        public void AContextMadeInTaskRun_Verifies() => Assert.Empty(Errors("M",
            "public static class C { public static async Task M(IDbContextFactory<Shop> factory) { await Task.Run(() => { using var db = factory.CreateDbContext(); return db.Orders.Count(); }); } }"));

        // (a call EF translates, in a database lambda: the database's function of its arguments)
        [Fact]
        public void ATranslatedCallInAQuery_Verifies() => Assert.Empty(Errors("M",
            "public static class C { public static int M(Shop db) { return db.Customers.Where(c => c.Name.ToUpper() == \"A\").Count(); } }"));

        [Fact]
        public void GroupsAndGroupJoins_OnTheDatabase_Verify() => Assert.Empty(Errors("M",
            "public static class C { public static int M(Shop db) { return db.Orders.GroupBy(o => o.CustomerId).Select(g => g.Count()).Count() + " +
            "db.Customers.GroupJoin(db.Orders, c => c.Id, o => o.CustomerId, (c, os) => new { c.Id, N = os.Count() }).Count(); } }", overflow: false));

        [Fact]
        public void AContextOfAPrimaryConstructor_IsTranslated()
        {
            // (#83: the captured context in a query that isn't awaited, and in Add)
            var r = VerifyEf(@"public class Payee { public long Id { get; set; } public string Name { get; set; } = """"; }
public sealed class Db(DbContextOptions<Db> options) : DbContext(options)
{
    protected override void OnModelCreating(ModelBuilder modelBuilder) => modelBuilder.Entity<Payee>();
}
public sealed class Store(Db db)
{
    public async Task<Payee?> FindPayee(long id) => await db.Set<Payee>().AsNoTracking().SingleOrDefaultAsync(p => p.Id == id);
    public Task<Payee?> ByName(string name) => db.Set<Payee>().AsNoTracking().OrderBy(p => p.Id).FirstOrDefaultAsync(p => p.Name == name);
    public Task<Payee?> AnyByName(string name) => db.Set<Payee>().AsNoTracking().FirstOrDefaultAsync(p => p.Name == name);
    public async Task Add(string name)
    {
        db.Set<Payee>().Add(new Payee { Name = name });
        await db.SaveChangesAsync();
    }
}");
            Assert.True(r.Errors("FindPayee").Length == 0, r.Explain("FindPayee"));
            Assert.True(r.Errors("Add").Length == 0, r.Explain("Add"));
            // (a query's task returned by a method that isn't async: the caller's to await, as ReturningTheTask_LeavesItToTheCaller;
            // the query is read where it is made, and checked as an awaited one is)
            Assert.True(r.Errors("ByName").Length == 0, r.Explain("ByName"));
            Assert.Equal(new[] { "CSV1031" }, r.Errors("AnyByName"));
        }

        [Fact]
        public void ABaseOfAReferenceAssembly_HasItsAutoPropertiesAsColumns()
        {
            // (#129's review: a targeting pack's assembly, IdentityUser's under the ASP.NET Core framework reference, has no
            // backing fields; its auto-properties' accessors are the compiler's, and they are columns. One with code isn't)
            var r = VerifyEfWithLibrary(@"namespace Lib
{
    public class Row<TKey>
    {
        public virtual TKey Id { get; set; } = default!;
        public virtual string? UserName { get; set; }
        public string Display => UserName + ""!"";
    }
}", @"using Lib;
public class User : Row<long> { }
public sealed class Db(DbContextOptions<Db> options) : DbContext(options)
{
    public DbSet<User> Users => Set<User>();
}
public sealed class Users(Db db)
{
    public async Task<List<long>> Ids() => await db.Users.AsNoTracking().Select(u => u.Id).ToListAsync();
    public async Task<List<string?>> Names() => await db.Users.AsNoTracking().Select(u => u.UserName).ToListAsync();
    public async Task<List<string>> Displays() => await db.Users.AsNoTracking().Select(u => u.Display).ToListAsync();
}", referenceAssembly: true);
            // (nothing of a reference assembly can be loaded, so EF's own model isn't built: a warning says so, and the
            // model is read from the sources and the assembly's metadata)
            Assert.Contains(r.Warnings, w => w.Contains("couldn't be built"));
            foreach (var ok in new[] { "Ids", "Names" })
            {
                Assert.True(r.Errors("Users." + ok).Length == 0, ok + ": " + r.Explain("Users." + ok));
            }
            Assert.NotEmpty(r.Errors("Users.Displays"));
        }

        [Fact]
        public void EntitiesOfAReferencedAssembly_AndConfigurationsOfAGenericBase_AreRead()
        {
            // (#82: the entities in a domain assembly; a configuration from a generic base whose key is named by the
            // derived class's lambda, a string computed from it)
            var r = VerifyEfWithLibrary(@"namespace EfLib
{
    public class Payee
    {
        public long Id { get; set; }
        public string Name { get; set; } = """";
        public string Display => Name + ""!"";
    }
    public class Transfer
    {
        internal long RowId { get; private set; }
        public string Reference { get; set; } = """";
    }
}", @"using System.Linq.Expressions;
using EfLib;
using Microsoft.EntityFrameworkCore.Metadata.Builders;
public sealed class Db(DbContextOptions<Db> options) : DbContext(options)
{
    protected override void OnModelCreating(ModelBuilder modelBuilder)
    {
        modelBuilder.Entity<Payee>();
        modelBuilder.ApplyConfiguration(new TransferConfiguration());
    }
}
public abstract class KeyedConfiguration<T> : IEntityTypeConfiguration<T> where T : class
{
    protected abstract Expression<Func<T, long>> Key { get; }
    public void Configure(EntityTypeBuilder<T> builder)
    {
        builder.Property(Key).HasColumnName(""Id"");
        builder.HasKey(((MemberExpression)Key.Body).Member.Name);
    }
}
public sealed class TransferConfiguration : KeyedConfiguration<Transfer>
{
    protected override Expression<Func<Transfer, long>> Key => x => x.RowId;
}
public sealed class Store(Db db)
{
    public async Task<Payee?> FindPayee(long id) =>
        await db.Set<Payee>().AsNoTracking().SingleOrDefaultAsync(p => p.Id == id);
    public async Task<Transfer?> Find(long row) =>
        await db.Set<Transfer>().AsNoTracking().SingleOrDefaultAsync(t => t.RowId == row);
    public async Task<string> Named(long id)
    {
        var p = await db.Set<Payee>().AsNoTracking().SingleOrDefaultAsync(p => p.Id == id);
        if (p == null) return """";
        Spec.Assert(p.Id == id);
        return p.Name;
    }
    public async Task<int> ByDisplay(string d) => await db.Set<Payee>().CountAsync(p => p.Display == d);
    public async Task AddTransfer(string reference)
    {
        db.Set<Transfer>().Add(new Transfer { Reference = reference });
        await db.SaveChangesAsync();
    }
}");
            foreach (var ok in new[] { "FindPayee", "Find", "Named", "AddTransfer" })
            {
                Assert.True(r.Errors(ok).Length == 0, r.Explain(ok));
            }
            // (a computed property of a referenced entity isn't a column)
            Assert.Equal(new[] { "CSV1032" }, r.Errors("ByDisplay"));
        }

        [Fact]
        public void AContextOfAReferencedProject_IsReadFromItsSources()
        {
            // (#102: the context and its configuration in one project, the queries in another)
            var r = EfHarness.VerifyEfWithContextLibrary(@"
namespace Lib;
public class Payee { public long Id { get; set; } public string Name { get; set; } = """"; }
public sealed class Db(DbContextOptions<Db> options) : DbContext(options)
{
    protected override void OnModelCreating(ModelBuilder modelBuilder) { modelBuilder.Entity<Payee>().HasIndex(p => p.Name).IsUnique(); }
}", @"
using Lib;
public sealed class Store(Db db)
{
    public async Task<Payee?> ByName(string name) => await db.Set<Payee>().FirstOrDefaultAsync(p => p.Name == name);
    public async Task<Payee?> After(long id) => await db.Set<Payee>().FirstOrDefaultAsync(p => p.Id > id);
    public async Task<string> Named(long id)
    {
        var p = await db.Set<Payee>().AsNoTracking().SingleOrDefaultAsync(p => p.Id == id);
        return p == null ? """" : p.Name;
    }
}");
            Assert.True(r.Errors("ByName").Length == 0, r.Explain("ByName"));
            Assert.True(r.Errors("Named").Length == 0, r.Explain("Named"));
            Assert.Equal(new[] { "CSV1031" }, r.Errors("After"));
            Assert.DoesNotContain(r.Diagnostics, d => d.Id is "CSV1900" or "CSV1902");
        }

        [Fact]
        public void AnAwait_KeepsOnlyTheColumnsTheMethodReaches()
        {
            // (#90: a method of one entity awaits and keeps that entity's columns only, not the whole model's)
            var boogie = System.IO.Path.Combine(System.IO.Path.GetTempPath(), "csverify-await-" + System.Guid.NewGuid().ToString("N") + ".bpl");
            var options = Options();
            options.BoogieOut = boogie;
            var r = CsVerify.Verifier.Engine.VerifySources(new[] { ("Test.cs", "using System; using CsVerify; using System.Linq; using System.Threading.Tasks; using Microsoft.EntityFrameworkCore;\n" + @"
public sealed class Payee { public long Id { get; set; } public string Name { get; set; } = """"; }
public sealed class Ledger { public long Id { get; set; } public int Total { get; set; } }
public sealed class Db(DbContextOptions<Db> options) : DbContext(options)
{
    protected override void OnModelCreating(ModelBuilder b) { b.Entity<Payee>(); b.Entity<Ledger>(); }
}
public sealed class Store(Db db)
{
    public async Task<Payee?> Find(long id) => await db.Set<Payee>().AsNoTracking().SingleOrDefaultAsync(p => p.Id == id);
}") }, options);
            try
            {
                Assert.True(r.Errors("Find").Length == 0, r.Explain("Find"));
                var text = System.IO.File.ReadAllText(boogie);
                var find = text.Substring(text.IndexOf("procedure Store.Find"));
                find = find.Substring(0, find.IndexOf("\n}\n"));
                var awaited = System.Text.RegularExpressions.Regex.Match(find, @"call (\$await\$\d+)\(").Groups[1].Value;
                Assert.NotEqual("", awaited);
                var declaration = text.Substring(text.IndexOf("procedure " + awaited + "("));
                declaration = declaration.Substring(0, declaration.IndexOf("\nprocedure "));
                Assert.Contains("$F.Payee.Name", declaration);
                Assert.DoesNotContain("$F.Ledger.Total", declaration);
                // (its body keeps no column of the other entity across the await)
                Assert.DoesNotContain("$F.Ledger.Total", find.Substring(find.IndexOf("{")));
            }
            finally { try { System.IO.File.Delete(boogie); } catch (System.IO.IOException) { } }
        }

        [Fact]
        public void TranslatedLambdas_Converters_AndSingle_AreReadAsEfRunsThem()
        {
            // (#93: a query's lambdas are SQL, where a null member is a null, not a throw; a converter isn't given null;
            // SingleAsync gives its row or throws; a readonly array field's initializer says its length)
            var r = VerifyEfWithLibrary(@"namespace Lib
{
    using System;
    public sealed record MemberId(Guid Value);
    public sealed record ProviderRef(string Value)
    {
        public static ProviderRef? ParseOptional(string? value) => string.IsNullOrEmpty(value) ? null : new ProviderRef(value);
    }
    public class Card
    {
        public long Id { get; set; }
        public string Provider { get; set; } = """";
    }
    public class Member
    {
        public Member(MemberId id) => Id = id;
        private Member() { Id = new MemberId(Guid.Empty); }
        public long RowId { get; private set; }
        public MemberId Id { get; }
        public string? Email { get; set; }
        public Card? Card { get; set; }
        public long? CardId { get; set; }
        public DateTime? StartedAt { get; set; }
        public ProviderRef? Portfolio { get; set; }
        public void Touch(DateTime at) => StartedAt = at;
    }
}", @"using Lib;
public sealed class Db(DbContextOptions<Db> options) : DbContext(options)
{
    protected override void OnModelCreating(ModelBuilder modelBuilder)
    {
        modelBuilder.Entity<Card>();
        modelBuilder.Entity<Member>(b =>
        {
            b.HasKey(m => m.RowId);
            b.Property(m => m.Id).HasColumnName(""ExternalId"").HasConversion(id => id.Value, value => new MemberId(value));
            b.HasAlternateKey(m => m.Id);
            b.HasOne(m => m.Card).WithMany().HasForeignKey(m => m.CardId);
            b.Property(m => m.Portfolio).HasConversion(reference => reference!.Value, value => ProviderRef.ParseOptional(value)!);
        });
    }
}
public sealed record HeldCard(long CardId, long MemberRow);
public sealed class Store(Db db)
{
    private readonly char[] digits = ""0123456789"".ToCharArray();
    public async Task<HeldCard?> Held(string provider) =>
        await db.Set<Member>().AsNoTracking()
            .Where(m => m.Card!.Provider == provider)
            .Select(m => new HeldCard(m.Card!.Id, m.RowId))
            .FirstOrDefaultAsync();
    public async Task<List<DateTime>> Started(DateTime before) =>
        await db.Set<Member>().AsNoTracking()
            .Where(m => m.StartedAt != null && m.StartedAt <= before)
            .Select(m => m.StartedAt!.Value)
            .ToListAsync();
    public async Task<Member?> ById(Guid id) =>
        await db.Set<Member>().AsNoTracking().SingleOrDefaultAsync(m => m.Id == new MemberId(id));
    public async Task Touch(long row, DateTime at)
    {
        var member = await db.Set<Member>().SingleAsync(m => m.RowId == row);
        member.Touch(at);
    }
    public async Task<long> Read(long row)
    {
        var member = await db.Set<Member>().AsNoTracking().SingleOrDefaultAsync(m => m.RowId == row) ?? throw new InvalidOperationException($""no member {row}"");
        return member.RowId;
    }
    public void AddCard(Card card) => db.Set<Card>().Add(card);
    public void AddNewCard(Card card)
    {
        Spec.Requires(card.Id == 0);
        db.Set<Card>().Add(card);
    }
    public string Code(int length) { Spec.Requires(0 <= length);
        return string.Concat(Enumerable.Range(1, length).Select(_ => digits[System.Security.Cryptography.RandomNumberGenerator.GetInt32(digits.Length)])); }
    public async Task<Member?> ByEmail(string email) =>
        await db.Set<Member>().AsNoTracking().FirstOrDefaultAsync(m => m.Email!.Equals(email));
}");
            // (the converter's lambdas: EF gives them no null)
            Assert.DoesNotContain(r.Methods.Where(m => m.Name == "Db.OnModelCreating.<lambda:14>").SelectMany(m => m.Diagnostics), d => d.IsError);
            foreach (var ok in new[] { "Read", "AddNewCard" })
            {
                Assert.True(r.Errors(ok).Length == 0, r.Explain(ok));
            }
            // (a null member in the lambda is SQL's null, no dereference; First of a filter no index makes unique, in no
            // order, is reported as Held's is. It passed while MemberId, a record a column converts to, was taken for
            // an entity whose navigation wasn't included: null and, by its type, not null, so anything followed)
            Assert.Equal(new[] { "CSV1031" }, r.Errors("ByEmail"));
            // (and these report nothing but what isn't verified yet: a list's task, LINQ's Select)
            foreach (var ok in new[] { "Started", "ById", "Code" })
            {
                Assert.True(r.Errors(ok).All(id => id == "CSV1902"), r.Explain(ok));
            }
            // (#129: a projection's record, a data value, is read: First of a filter no index makes unique, in no order)
            Assert.Equal(new[] { "CSV1031" }, r.Errors("Held"));
            // (no lambda of a query is verified as C#; Code's, LINQ to Objects', is, and knows digits' length)
            Assert.Equal(new[] { "Store.Code.<lambda:51>" }, r.Methods.Where(m => m.Name.StartsWith("Store.") && m.Name.Contains("<lambda:")).Select(m => m.Name));
            Assert.True(r.Errors("Store.Code.<lambda:51>").Length == 0, r.Explain("Store.Code.<lambda:51>"));
            // (SingleAsync's row isn't null; that there is one is still its precondition. Add of an entity passed in may
            // meet a tracked one with its key, unless the caller says it is new: a store-generated key's default)
            Assert.Equal(new[] { "CSV1001" }, r.Errors("Touch"));
            Assert.Equal(new[] { "CSV1033" }, r.Errors("AddCard"));
        }

        [Fact]
        public void QueriesFromALocal_QuerySyntax_AndMembersOfTuplesAndAnonymousTypes_AreNotNull()
        {
            // (#96: a query is SQL whatever local holds it, and in query syntax too; a lambda returning a tuple's or an
            // anonymous type's non-nullable member returns no null)
            var r = VerifyEfWithLibrary(@"namespace Lib
{
    using System;
    public sealed record MemberId(Guid Value);
    public class Card
    {
        public long Id { get; set; }
        public string Provider { get; set; } = """";
    }
    public class Member
    {
        public Member(MemberId id) => Id = id;
        private Member() { Id = new MemberId(Guid.Empty); }
        public long RowId { get; private set; }
        public MemberId Id { get; }
        public Card? Card { get; set; }
        public long? CardId { get; set; }
    }
}", @"using Lib;
public sealed class Db(DbContextOptions<Db> options) : DbContext(options)
{
    protected override void OnModelCreating(ModelBuilder modelBuilder)
    {
        modelBuilder.Entity<Card>();
        modelBuilder.Entity<Member>(b =>
        {
            b.HasKey(m => m.RowId);
            b.Property(m => m.Id).HasColumnName(""ExternalId"").HasConversion(id => id.Value, value => new MemberId(value));
            b.HasOne(m => m.Card).WithMany().HasForeignKey(m => m.CardId);
        });
    }
}
public sealed record HeldCard(long CardId, long MemberRow);
public sealed class Store(Db db)
{
    public async Task<HeldCard?> Held(string provider, bool includeDeleted)
    {
        var members = includeDeleted ? db.Set<Member>().IgnoreQueryFilters() : db.Set<Member>();
        return await members.AsNoTracking()
            .Where(m => m.Card!.Provider == provider)
            .Select(m => new HeldCard(m.Card!.Id, m.RowId))
            .FirstOrDefaultAsync();
    }
    public static async Task<HeldCard?> From(IQueryable<Member> members, string provider) =>
        await members.Where(m => m.Card!.Provider == provider).Select(m => new HeldCard(m.Card!.Id, m.RowId)).FirstOrDefaultAsync();
    public async Task<List<long>> CardsOf(string provider) =>
        await (
                from member in db.Set<Member>().AsNoTracking()
                join card in db.Set<Card>() on member.Card!.Id equals card.Id
                where card.Provider == provider
                select card.Id)
            .ToListAsync();
    public static Dictionary<long, MemberId> ById(IEnumerable<(long Row, MemberId Id)> members) =>
        members.ToDictionary(m => m.Row, m => m.Id);
    public async Task<List<Member>> WithCards()
    {
        var rows = await db.Set<Member>().Select(m => new { Member = m, Provider = m.Card!.Provider }).ToListAsync();
        return rows.Select(r => r.Member).ToList();
    }
}");
            // (an IQueryable parameter may be a list's AsQueryable(), where a null member throws: its lambdas are C#)
            Assert.Equal(new[] { "CSV1013", "CSV1013" }, r.Methods.Where(m => m.Name == "Store.From.<lambda:28>").SelectMany(m => m.Diagnostics).Where(d => d.IsError).Select(d => d.Id));
            // (one of two queries is read: First of a filter no index makes unique, in no order)
            Assert.Equal(new[] { "CSV1031" }, r.Errors("Held"));
            foreach (var ok in new[] { "From", "CardsOf", "ById", "WithCards" })
            {
                Assert.True(r.Errors(ok).All(id => id == "CSV1902"), r.Explain(ok));
            }
            // (no lambda of a query is verified as C#, in query syntax either; LINQ to Objects' are, and return no null)
            var lambdas = r.Methods.Where(m => m.Name.StartsWith("Store.") && m.Name.Contains("<lambda:")).ToList();
            Assert.Equal(new[] { "Store.ById.<lambda:37>", "Store.ById.<lambda:37>", "Store.From.<lambda:28>", "Store.From.<lambda:28>", "Store.WithCards.<lambda:41>" },
                lambdas.Select(m => m.Name).OrderBy(n => n, System.StringComparer.Ordinal));
            Assert.DoesNotContain(lambdas.Where(m => m.Name != "Store.From.<lambda:28>").SelectMany(m => m.Diagnostics), d => d.IsError);
        }

        [Fact]
        public void ATrackedQueryByKey_MatchesTheRowsTheDatabaseDoes_AndAKeyIsNotChanged()
        {
            // (a tracked entity's key, or alternate key, is its row's: EF throws where one changes. So a tracked filter by
            // key matches the rows the database does, whatever the context tracked; one by another column may not)
            var r = VerifyEf(@"public sealed class Member
{
    public long RowId { get; set; }
    public Guid Code { get; set; }
    public int Badge { get; set; }
    public string Name { get; set; } = """";
}
public sealed class Db(DbContextOptions<Db> options) : DbContext(options)
{
    protected override void OnModelCreating(ModelBuilder b)
    {
        b.Entity<Member>().HasKey(m => m.RowId);
        b.Entity<Member>().HasAlternateKey(m => m.Code);
        b.Entity<Member>().HasIndex(m => m.Badge).IsUnique();
    }
}
public static class C
{
    public static async Task<string> ByKey(Db db, long row) =>
        (await db.Set<Member>().SingleOrDefaultAsync(m => m.RowId == row) ?? throw new InvalidOperationException()).Name;
    public static async Task<string> ByCode(Db db, Guid code) =>
        (await db.Set<Member>().SingleOrDefaultAsync(m => m.Code == code) ?? throw new InvalidOperationException()).Name;
    public static async Task<string> WhereByKey(Db db, long row) =>
        (await db.Set<Member>().Where(m => m.RowId == row).SingleOrDefaultAsync() ?? throw new InvalidOperationException()).Name;
    public static async Task<string> ByBadge(Db db, int badge) =>
        (await db.Set<Member>().SingleOrDefaultAsync(m => m.Badge == badge) ?? throw new InvalidOperationException()).Name;
    public static async Task<string> ByName(Db db, string name) =>
        (await db.Set<Member>().SingleOrDefaultAsync(m => m.Name == name) ?? throw new InvalidOperationException()).Name;
    public static async Task Rekey(Db db, long row)
    {
        var m = await db.Set<Member>().FirstOrDefaultAsync(x => x.RowId == row) ?? throw new InvalidOperationException();
        m.Code = Guid.NewGuid();
    }
    public static void Added(DbContextOptions<Db> options)
    {
        using var db = new Db(options);
        var m = new Member { Code = Guid.NewGuid() };
        db.Set<Member>().Add(m);
        m.Code = Guid.NewGuid();
    }
}");
            // (#125: a unique index's column may differ from its row's in a tracked entity, but not how many rows match)
            foreach (var ok in new[] { "ByKey", "ByCode", "WhereByKey", "ByBadge", "Added" })
            {
                Assert.True(r.Errors(ok).Length == 0, r.Explain(ok));
            }
            // (a column no index makes unique; a tracked entity's key mustn't change)
            Assert.Equal(new[] { "CSV1001" }, r.Errors("ByName"));
            Assert.Equal(new[] { "CSV1033" }, r.Errors("Rekey"));
        }

        [Fact]
        public void ATrackedQueryByATypedKey_GivesTheRowAskedFor()
        {
            // (a key of a record struct a converter stores is compared by its parts: as a Guid is where it holds one, not
            // as a string is, which the database's collation compares, nor where the struct has an Equals of its own)
            var r = VerifyEf(@"public readonly record struct ParcelId(Guid Value);
public readonly record struct Label(string Value);
public readonly record struct Slot(int Value)
{
    [Pure] public bool Equals(Slot other) => Value % 10 == other.Value % 10;
    public override int GetHashCode() => Value % 10;
}
public sealed class Parcel
{
    public long RowId { get; private set; }
    public ParcelId Id { get; private set; }
    public ParcelId Former { get; set; }
    public Label Label { get; private set; }
    public Slot Slot { get; private set; }
}
public sealed class Db(DbContextOptions<Db> options) : DbContext(options)
{
    protected override void OnModelCreating(ModelBuilder b)
    {
        b.Entity<Parcel>().HasKey(x => x.RowId);
        b.Entity<Parcel>().Property(x => x.Id).HasConversion(i => i.Value, v => new ParcelId(v));
        b.Entity<Parcel>().Property(x => x.Former).HasConversion(i => i.Value, v => new ParcelId(v));
        b.Entity<Parcel>().Property(x => x.Label).HasConversion(i => i.Value, v => new Label(v));
        b.Entity<Parcel>().Property(x => x.Slot).HasConversion(i => i.Value, v => new Slot(v));
        b.Entity<Parcel>().HasAlternateKey(x => x.Id);
        b.Entity<Parcel>().HasAlternateKey(x => x.Label);
        b.Entity<Parcel>().HasAlternateKey(x => x.Slot);
        b.Entity<Parcel>().HasIndex(x => x.Former).IsUnique();
    }
}
public sealed class Store(Db db)
{
    public async Task<Parcel?> ById(ParcelId id)
    {
        Spec.Ensures<Parcel?>(r => r == null || r.Id == id);
        return await db.Set<Parcel>().SingleOrDefaultAsync(x => x.Id == id);
    }
    public async Task<List<Parcel>> Among(List<ParcelId> ids)
    {
        Spec.Ensures<List<Parcel>>(r => Spec.Forall(0, r.Count, i => ids.Contains(r[i].Id)));
        return await db.Set<Parcel>().Where(x => ids.Contains(x.Id)).ToListAsync();
    }
    public async Task<Parcel?> WrongId(ParcelId id, ParcelId other)
    {
        Spec.Ensures<Parcel?>(r => r == null || r.Id == other);
        return await db.Set<Parcel>().SingleOrDefaultAsync(x => x.Id == id);
    }
    public async Task<Parcel?> ByFormer(ParcelId id)
    {
        Spec.Ensures<Parcel?>(r => r == null || r.Former == id);
        return await db.Set<Parcel>().SingleOrDefaultAsync(x => x.Former == id);
    }
    public async Task<Parcel?> ByLabel(Label label)
    {
        Spec.Ensures<Parcel?>(r => r == null || r.Label == label);
        return await db.Set<Parcel>().SingleOrDefaultAsync(x => x.Label == label);
    }
    public async Task<Parcel?> BySlot(Slot slot)
    {
        Spec.Ensures<Parcel?>(r => r == null || r.Slot.Value == slot.Value);
        return await db.Set<Parcel>().FirstOrDefaultAsync(x => x.Slot == slot);
    }
}");
            foreach (var ok in new[] { "ById", "Among" })
            {
                Assert.True(r.Errors("Store." + ok).Length == 0, r.Explain("Store." + ok));
            }
            // (another id; a unique index's column, which the program may have changed in memory)
            foreach (var bad in new[] { "WrongId", "ByFormer", "ByLabel" })
            {
                Assert.True(r.Errors("Store." + bad).Contains("CSV1002"), bad + ": " + r.Explain("Store." + bad));
            }
            // (an Equals of its own isn't read in a query)
            Assert.Equal(new[] { "CSV1902" }, r.Errors("Store.BySlot"));
        }

        [Fact]
        public void ATrackedQueryOnAUniqueIndex_MatchesOneRowAtMost()
        {
            // (#125: the database's rows are distinct by key and by each unique index; tracking changes which instance a
            // row is, not how many there are. A filter fixing one, whatever else it adds, keeps one row at most)
            var r = VerifyEf(@"public sealed class Item
{
    public long Id { get; set; }
    public Guid ExternalId { get; set; }
    public DateTime CreatedAt { get; set; }
    public Guid? Other { get; set; }
}
public sealed class Db(DbContextOptions<Db> options) : DbContext(options)
{
    protected override void OnModelCreating(ModelBuilder b)
    {
        b.Entity<Item>().HasIndex(x => x.ExternalId).IsUnique();
        b.Entity<Item>().HasIndex(x => x.Other).IsUnique();
    }
}
public sealed class Store(Db db)
{
    public async Task<Item?> UntrackedQuery(Guid id) =>
        await db.Set<Item>().AsNoTracking().Where(t => t.ExternalId == id).SingleOrDefaultAsync();
    public async Task<Item?> TrackedByKey(long id) =>
        await db.Set<Item>().Where(t => t.Id == id).SingleOrDefaultAsync();
    public async Task<Item?> TrackedQuery(Guid id) =>
        await db.Set<Item>().Where(t => t.ExternalId == id).SingleOrDefaultAsync();
    public async Task<Item?> TrackedList(Guid id) =>
        (await db.Set<Item>().Where(t => t.ExternalId == id).ToListAsync()).SingleOrDefault();
    public async Task<Item?> TrackedByKeyAndColumn(long id, DateTime at) =>
        await db.Set<Item>().SingleOrDefaultAsync(t => t.Id == id && t.CreatedAt == at);
    public async Task<Item?> TrackedOrdered(Guid id) =>
        await db.Set<Item>().Where(t => t.CreatedAt > DateTime.MinValue).OrderBy(t => t.Id).Where(t => id == t.ExternalId).SingleOrDefaultAsync();
    public async Task<Item?> ByColumn(DateTime at) =>
        await db.Set<Item>().SingleOrDefaultAsync(t => t.CreatedAt == at);
    public async Task<Item?> EitherIndex(Guid id, long key) =>
        await db.Set<Item>().SingleOrDefaultAsync(t => t.ExternalId == id || t.Id == key);
    public async Task<Item?> NullableIndex(Guid? other) =>
        await db.Set<Item>().SingleOrDefaultAsync(t => t.Other == other);
}");
            foreach (var ok in new[] { "UntrackedQuery", "TrackedByKey", "TrackedQuery", "TrackedList", "TrackedByKeyAndColumn", "TrackedOrdered" })
            {
                Assert.True(r.Errors("Store." + ok).Length == 0, r.Explain("Store." + ok));
            }
            // (a column no index makes unique; either of two; a nullable one, where null matches every null)
            foreach (var bad in new[] { "ByColumn", "EitherIndex", "NullableIndex" })
            {
                Assert.True(r.Errors("Store." + bad).SequenceEqual(new[] { "CSV1001" }), bad + ": " + r.Explain("Store." + bad));
            }
        }

        [Fact]
        public void AQueryHelper_IsTranslated_AndReadAtItsCall()
        {
            // (#126: a helper taking a query is translated, its query rows nothing is known of; a private one returning one
            // expression is read where it is awaited, on the query passed in)
            var r = VerifyEf(@"public sealed class Tag
{
    public long Id { get; set; }
    public long ItemId { get; set; }
}
public sealed class Item
{
    public long Id { get; set; }
    public Guid ExternalId { get; set; }
    public DateTime CreatedAt { get; set; }
    public List<Tag> Tags { get; set; } = new List<Tag>();
}
public sealed class Db(DbContextOptions<Db> options) : DbContext(options)
{
    protected override void OnModelCreating(ModelBuilder b) => b.Entity<Item>().HasIndex(x => x.ExternalId).IsUnique();
}
public sealed class Store(Db db)
{
    public async Task<Item?> Inline(Guid id) =>
        (await db.Set<Item>().AsNoTracking().Where(t => t.ExternalId == id).OrderBy(t => t.CreatedAt).ThenBy(t => t.Id).ToListAsync()).SingleOrDefault();
    public async Task<Item?> ThroughHelper(Guid id) =>
        (await Load(db.Set<Item>().AsNoTracking().Where(t => t.ExternalId == id))).SingleOrDefault();
    public async Task<Item?> ThroughIncluding(Guid id) =>
        (await LoadWithTags(db.Set<Item>().Where(t => t.ExternalId == id))).SingleOrDefault();
    public async Task<Item?> ThroughTaking(Guid id, int n) =>
        (await LoadSome(db.Set<Item>().Where(t => t.ExternalId == id), n)).SingleOrDefault();
    public async Task<Item?> ByColumn(DateTime at) =>
        (await Load(db.Set<Item>().Where(t => t.CreatedAt == at))).SingleOrDefault();
    public async Task<Item?> ThroughPublic(Guid id) =>
        (await LoadPublic(db.Set<Item>().Where(t => t.ExternalId == id))).SingleOrDefault();
    private static async Task<IReadOnlyList<Item>> Load(IQueryable<Item> query) =>
        await query.OrderBy(t => t.CreatedAt).ThenBy(t => t.Id).ToListAsync();
    private static async Task<IReadOnlyList<Item>> LoadWithTags(IQueryable<Item> query) =>
        await query.Include(t => t.Tags).OrderBy(t => t.Id).ToListAsync();
    private async Task<List<Item>> LoadSome(IQueryable<Item> query, int n)
    {
        return await query.OrderBy(t => t.Id).Take(n).ToListAsync();
    }
    public static async Task<IReadOnlyList<Item>> LoadPublic(IQueryable<Item> query) =>
        await query.OrderBy(t => t.Id).ToListAsync();
}");
            // (a public helper's too: what is inferred of its result is proved in its body, whoever calls it, #132)
            foreach (var ok in new[] { "Inline", "ThroughHelper", "ThroughIncluding", "ThroughTaking", "ThroughPublic", "Load", "LoadWithTags", "LoadSome", "LoadPublic" })
            {
                Assert.True(r.Errors("Store." + ok).Length == 0, ok + ": " + r.Explain("Store." + ok));
            }
            // (a column no index makes unique)
            foreach (var bad in new[] { "ByColumn" })
            {
                Assert.True(r.Errors("Store." + bad).SequenceEqual(new[] { "CSV1001" }), bad + ": " + r.Explain("Store." + bad));
            }
        }

        [Fact]
        public void AColumnWrittenOnlyWhenMade_IsKeptAcrossAnAwait()
        {
            // (#127: no code writes a private setter's column outside its constructors, nor an init one's after; an await
            // leaves it as it was, entities let out or not. A public setter's, or one a method assigns, may change)
            var r = VerifyEf(@"public sealed class Report
{
    public Report(string eventId) => EventId = eventId;
    public long RowId { get; private set; }
    public string EventId { get; private set; }
    public int Tries { get; private set; }
    public int Seen { get; set; }
    public Guid Batch { get; init; }
    public void Retry() => Tries++;
}
public sealed class Db(DbContextOptions<Db> options) : DbContext(options)
{
    protected override void OnModelCreating(ModelBuilder b) => b.Entity<Report>().HasKey(x => x.RowId);
}
public sealed class Store(Db db)
{
    public void AddNow(Report report)
    {
        Spec.Requires(report.RowId == 0);
        db.Set<Report>().Add(report);
    }
    public async Task<bool> AddOnceAsync(Report report)
    {
        Spec.Requires(report.RowId == 0);
        if (await db.Set<Report>().AsNoTracking().AnyAsync(r => r.EventId == report.EventId))
        {
            return false;
        }
        db.Set<Report>().Add(report);
        return true;
    }
    public async Task KeptInit(Report report, Guid b)
    {
        Spec.Requires(report.Batch == b && report.RowId == 0);
        db.Set<Report>().Add(report);
        await Task.Yield();
        Spec.Assert(report.Batch == b);
    }
    public async Task Tried(Report report)
    {
        Spec.Requires(report.Tries == 0 && report.RowId == 0);
        db.Set<Report>().Add(report);
        await Task.Yield();
        Spec.Assert(report.Tries == 0);
    }
    public async Task Public(Report report)
    {
        Spec.Requires(report.Seen == 0 && report.RowId == 0);
        db.Set<Report>().Add(report);
        await Task.Yield();
        Spec.Assert(report.Seen == 0);
    }
}");
            foreach (var ok in new[] { "AddNow", "AddOnceAsync", "KeptInit" })
            {
                Assert.True(r.Errors("Store." + ok).Length == 0, ok + ": " + r.Explain("Store." + ok));
            }
            foreach (var bad in new[] { "Tried", "Public" })
            {
                Assert.True(r.Errors("Store." + bad).SequenceEqual(new[] { "CSV1004" }), bad + ": " + r.Explain("Store." + bad));
            }
        }

        [Fact]
        public void EachRowATrackedQueryListed_IsTheTrackedInstance()
        {
            // (#128: a tracked query's rows are distinct instances, each the one its context tracks; removing one changes
            // only its own state, so each still tracked where the loop reaches it)
            var r = VerifyEf(@"public sealed class Item
{
    public long Id { get; set; }
    public Guid ExternalId { get; set; }
}
public sealed class Db(DbContextOptions<Db> options) : DbContext(options)
{
    protected override void OnModelCreating(ModelBuilder b) => b.Entity<Item>();
}
public sealed class Store(Db db)
{
    public async Task RemoveOne(long id)
    {
        if (await db.Set<Item>().FirstOrDefaultAsync(t => t.Id == id) is { } item)
        {
            db.Remove(item);
        }
    }
    public async Task RemoveFound(Guid id)
    {
        foreach (var item in await db.Set<Item>().Where(t => t.ExternalId == id).ToListAsync())
        {
            db.Remove(item);
        }
        await db.SaveChangesAsync();
    }
    public async Task UpdateFound(Guid id)
    {
        foreach (var item in await db.Set<Item>().Where(t => t.ExternalId == id).ToListAsync())
        {
            db.Update(item);
        }
    }
    public async Task RemoveUntracked(Guid id)
    {
        foreach (var item in await db.Set<Item>().AsNoTracking().Where(t => t.ExternalId == id).ToListAsync())
        {
            db.Remove(item);
        }
    }
    public async Task AttachCopies(Guid id)
    {
        foreach (var item in await db.Set<Item>().Where(t => t.ExternalId == id).ToListAsync())
        {
            db.Attach(new Item { Id = item.Id });
        }
    }
}");
            foreach (var ok in new[] { "RemoveOne", "RemoveFound", "UpdateFound" })
            {
                Assert.True(r.Errors("Store." + ok).Length == 0, ok + ": " + r.Explain("Store." + ok));
            }
            // (rows read without tracking are new objects, which the context may track others of; a new one with a tracked
            // row's key)
            foreach (var bad in new[] { "RemoveUntracked", "AttachCopies" })
            {
                Assert.True(r.Errors("Store." + bad).Contains("CSV1033"), bad + ": " + r.Explain("Store." + bad));
            }
        }

        [Fact]
        public void ARepositorysShapes_SourceHelpersGuardsAndListsPassedOn()
        {
            // (#129's review: a private source helper's query is read where it's used; ThrowIfNull changes nothing; a private
            // method a tracked list is passed to says what it needs of its rows, and Remove of a tracked dependent leaves the
            // other rows' tracking as it was)
            var r = VerifyEf(@"public sealed class Owner { public long Id { get; set; } }
public sealed class Item
{
    public long Id { get; set; }
    public Guid ExternalId { get; set; }
    public DateTime CreatedAt { get; set; }
    public long? OwnerId { get; set; }
    public Owner? Owner { get; set; }
}
public sealed class Report
{
    public Report(string eventId) => EventId = eventId;
    internal long RowId { get; private set; }
    public string EventId { get; private set; }
}
public sealed class Db(DbContextOptions<Db> options) : DbContext(options)
{
    protected override void OnModelCreating(ModelBuilder b)
    {
        b.Entity<Owner>();
        b.Entity<Item>().HasIndex(x => x.ExternalId).IsUnique();
        b.Entity<Report>().HasKey(x => x.RowId);
    }
}
public sealed class Store(Db db)
{
    public async Task<Item?> FromSourceHelper(Guid id) =>
        (await Load(Items().Where(t => t.ExternalId == id))).SingleOrDefault();
    public async Task<Item?> FromSourceByColumn(DateTime at) =>
        (await Load(Items().Where(t => t.CreatedAt == at))).SingleOrDefault();
    private IQueryable<Item> Items() => db.Set<Item>().Include(t => t.Owner);
    private async Task<IReadOnlyList<Item>> Load(IQueryable<Item> query) =>
        await query.OrderBy(t => t.CreatedAt).ThenBy(t => t.Id).ToListAsync();
    public async Task<bool> Guarded(Item item, Report report)
    {
        Spec.Requires(report.RowId == 0);
        ArgumentNullException.ThrowIfNull(item);
        ArgumentNullException.ThrowIfNull(report);
        if (await db.Set<Report>().AsNoTracking().AnyAsync(r => r.EventId == report.EventId))
        {
            return false;
        }
        db.Set<Report>().Add(report);
        return true;
    }
    public async Task RemoveFound(Guid id) =>
        await Remove(await db.Set<Item>().Where(t => t.ExternalId == id).ToListAsync());
    public void RemoveGiven(List<Item> items)
    {
        foreach (var item in items)
        {
            db.Remove(item);
        }
    }
    private async Task Remove(List<Item> items)
    {
        foreach (var item in items)
        {
            db.Remove(item);
        }
        await db.SaveChangesAsync();
    }
    public async Task RemoveUntracked(Guid id) =>
        await Detach(await db.Set<Item>().AsNoTracking().Where(t => t.ExternalId == id).ToListAsync());
    public async Task RemoveTracked(Guid id) =>
        await Detach(await db.Set<Item>().Where(t => t.ExternalId == id).ToListAsync());
    private async Task Detach(List<Item> items)
    {
        foreach (var item in items)
        {
            db.Remove(item);
        }
        await db.SaveChangesAsync();
    }
}");
            foreach (var ok in new[] { "FromSourceHelper", "Items", "Guarded", "RemoveFound", "Remove" })
            {
                Assert.True(r.Errors("Store." + ok).Length == 0, ok + ": " + r.Explain("Store." + ok));
            }
            // (a column no index makes unique; a list of rows not known tracked; one a call passes rows read without tracking)
            Assert.True(r.Errors("Store.FromSourceByColumn").SequenceEqual(new[] { "CSV1001" }), r.Explain("Store.FromSourceByColumn"));
            Assert.True(r.Errors("Store.RemoveGiven").SequenceEqual(new[] { "CSV1033" }), r.Explain("Store.RemoveGiven"));
            Assert.True(r.Errors("Store.Detach").SequenceEqual(new[] { "CSV1033" }), r.Explain("Store.Detach"));
        }

        [Fact]
        public void KeysByName_ConvertedAndStringColumns_AndListsPassedWithOthers()
        {
            // (#129's review: an alternate key named by a string; a unique column of a converted record struct, or of
            // strings, keeps one row at most, as the database keeps it unique; a tracked list passed with a flag)
            var r = VerifyEf(@"public sealed class Account
{
    public long Id { get; set; }
    public Guid ExternalId { get; set; }
}
public readonly record struct OwnerId(Guid Value);
public sealed class Owner { public long RowId { get; set; } }
public sealed class Holder
{
    public long RowId { get; set; }
    public OwnerId Id { get; set; }
    public Owner? Owner { get; set; }
}
public sealed class Purchase
{
    public long Id { get; set; }
    public string Reference { get; set; } = """";
    public string Note { get; set; } = """";
    public string? Code { get; set; }
}
public sealed class Code
{
    public long Id { get; set; }
    public Guid ExternalId { get; set; }
    public bool IsDeleted { get; set; }
}
public sealed class Db(DbContextOptions<Db> options) : DbContext(options)
{
    protected override void OnModelCreating(ModelBuilder b)
    {
        b.Entity<Owner>().HasKey(x => x.RowId);
        b.Entity<Account>().HasAlternateKey(""ExternalId"");
        b.Entity<Holder>().HasKey(x => x.RowId);
        b.Entity<Holder>().Property(x => x.Id).HasConversion(id => id.Value, value => new OwnerId(value));
        b.Entity<Holder>().HasAlternateKey(x => x.Id);
        b.Entity<Purchase>().HasIndex(x => x.Reference).IsUnique();
        b.Entity<Purchase>().HasIndex(""Code"").IsUnique();
        b.Entity<Code>();
    }
}
public sealed class Store(Db db)
{
    public async Task<long?> ByNamedAlternateKey(Guid id) =>
        await db.Set<Account>().AsNoTracking().Where(a => a.ExternalId == id).Select(a => (long?)a.Id).SingleOrDefaultAsync();
    public async Task<long?> ByConvertedAlternateKey(Guid id)
    {
        var holder = new OwnerId(id);
        return await db.Set<Holder>().AsNoTracking().Where(h => h.Id == holder && h.Owner != null).Select(h => (long?)h.Owner!.RowId).FirstOrDefaultAsync();
    }
    public async Task<Purchase?> ByReference(string reference) =>
        await db.Set<Purchase>().SingleOrDefaultAsync(t => t.Reference == reference);
    public async Task<Purchase?> ByNote(string note) =>
        await db.Set<Purchase>().SingleOrDefaultAsync(t => t.Note == note);
    public async Task<Purchase?> ByCode(string code) =>
        await db.Set<Purchase>().SingleOrDefaultAsync(t => t.Code == code);
    public async Task<Purchase?> ByNullableCode(string? code) =>
        await db.Set<Purchase>().SingleOrDefaultAsync(t => t.Code == code);
    public async Task DeleteAsync(Guid id, bool permanent) =>
        await Delete(await db.Set<Code>().Where(c => c.ExternalId == id).ToListAsync(), permanent);
    private async Task Delete(List<Code> codes, bool permanent)
    {
        foreach (var code in codes)
        {
            if (permanent)
            {
                db.Remove(code);
            }
            else
            {
                code.IsDeleted = true;
            }
        }
        await db.SaveChangesAsync();
    }
}");
            // (a nullable column compared to a value not null: its null rows don't match, #130)
            foreach (var ok in new[] { "ByNamedAlternateKey", "ByConvertedAlternateKey", "ByReference", "ByCode", "DeleteAsync", "Delete" })
            {
                Assert.True(r.Errors("Store." + ok).Length == 0, ok + ": " + r.Explain("Store." + ok));
            }
            // (a string column no index makes unique; a nullable one compared to a value that may be null, which matches every null)
            foreach (var bad in new[] { "ByNote", "ByNullableCode" })
            {
                Assert.True(r.Errors("Store." + bad).SequenceEqual(new[] { "CSV1001" }), bad + ": " + r.Explain("Store." + bad));
            }
        }

        [Fact]
        public void AnIncludeCycle_IsANavigationThenItsInverse()
        {
            // (#129's review: EF refuses, without tracking, a path that follows a navigation and then its inverse; a
            // navigation back to its own type with none, or one whose inverse isn't on the path, it runs)
            var r = VerifyEf(@"public sealed class Posting
{
    public long Id { get; set; }
    public long? OffsetPostingId { get; set; }
    public Posting? OffsetPosting { get; set; }
    public long? ParentPostingId { get; set; }
    public Posting? ParentPosting { get; set; }
    public List<Posting> ChildPostings { get; set; } = [];
}
public sealed class Db(DbContextOptions<Db> options) : DbContext(options)
{
    protected override void OnModelCreating(ModelBuilder b)
    {
        b.Entity<Posting>().HasOne(x => x.ParentPosting).WithMany(x => x.ChildPostings).HasForeignKey(x => x.ParentPostingId).IsRequired(false);
        b.Entity<Posting>().HasOne(x => x.OffsetPosting).WithMany().HasForeignKey(x => x.OffsetPostingId);
    }
}
public sealed class Store(Db db)
{
    public async Task<List<Posting>> WithOffset() =>
        await db.Set<Posting>().AsNoTracking().Include(p => p.OffsetPosting).ToListAsync();
    public async Task<List<Posting>> WithParent() =>
        await db.Set<Posting>().AsNoTracking().Include(p => p.ParentPosting).ToListAsync();
    public async Task<List<Posting>> OffsetOfOffset() =>
        await db.Set<Posting>().AsNoTracking().Include(p => p.OffsetPosting).ThenInclude(p => p!.OffsetPosting).ToListAsync();
    public async Task<List<Posting>> Cycle() =>
        await db.Set<Posting>().AsNoTracking().Include(p => p.ParentPosting).ThenInclude(p => p!.ChildPostings).ToListAsync();
    public async Task<List<Posting>> TrackedCycle() =>
        await db.Set<Posting>().Include(p => p.ParentPosting).ThenInclude(p => p!.ChildPostings).ToListAsync();
}");
            foreach (var ok in new[] { "WithOffset", "WithParent", "OffsetOfOffset", "TrackedCycle" })
            {
                Assert.DoesNotContain("CSV1032", r.Errors("Store." + ok));
            }
            Assert.Contains("CSV1032", r.Errors("Store.Cycle"));
        }

        [Fact]
        public void AHelpersShapes_VirtualNavigationsInitializersContainsRecordsIncludesAndRequiredColumns()
        {
            // (#129's review: a virtual navigation nothing overrides; a projection into an initializer of auto-properties, or
            // a record's data value; Contains of a captured list; a tracked Include by a shadow key; a required column of
            // an entity without nullable annotations, unique)
            var r = VerifyEf(@"public sealed class Profile
{
    public long RowId { get; private set; }
}

public sealed class Customer
{
    public long RowId { get; private set; }

    public Profile? Profile { get; private set; }
}
public class User
{
    public long Id { get; set; }

    public Guid ExternalId { get; set; }

    public virtual Customer Customer { get; set; } = null!;
}
public class Member
{
    public long Id { get; set; }

    public Guid ExternalId { get; set; }

    public Customer Customer { get; set; } = null!;
}

public sealed class ProfileOfMember
{
    public required Profile Profile { get; init; }

    public required long MemberId { get; init; }
}

public sealed record HeldProfile(long Row, Profile Profile);

public sealed class Account
{
    public long RowId { get; private set; }

    public Profile? Client { get; set; }
}
#nullable disable
public sealed class Purchase
{
    public long Id { get; set; }

    public string Reference { get; set; }
    public string Label { get; set; }
}
#nullable enable
public sealed class Note
{
    public long Id { get; set; }

    public string Reference { get; set; } = """";
}

public sealed class Db(DbContextOptions<Db> options) : DbContext(options)
{
    protected override void OnModelCreating(ModelBuilder b)
    {
        b.Entity<Profile>().HasKey(x => x.RowId);
        b.Entity<Customer>().HasKey(x => x.RowId);
        b.Entity<Customer>().HasOne(c => c.Profile).WithOne().HasForeignKey<Profile>(""CustomerId"");
        b.Entity<User>().HasKey(x => x.Id);
        b.Entity<User>().HasAlternateKey(x => x.ExternalId);
        b.Entity<User>().HasOne(u => u.Customer).WithOne().HasForeignKey<Customer>(""UserId"");
        b.Entity<Member>().HasKey(x => x.Id);
        b.Entity<Member>().HasAlternateKey(x => x.ExternalId);
        b.Entity<Member>().HasOne(u => u.Customer).WithOne().HasForeignKey<Customer>(""MemberId"");
        b.Entity<Account>().HasKey(x => x.RowId);
        b.Entity<Account>().HasOne(x => x.Client).WithMany().HasForeignKey(""ClientId"");
        b.Entity<Purchase>().HasKey(x => x.Id);
        b.Entity<Purchase>().HasIndex(x => x.Reference).IsUnique();
        b.Entity<Purchase>().Property(x => x.Reference).HasMaxLength(128).IsRequired();
        b.Entity<Purchase>().Property(x => x.Label).IsRequired();
        b.Entity<Note>().HasKey(x => x.Id);
        b.Entity<Note>().HasIndex(x => x.Reference).IsUnique();
    }
}

public sealed class Store(Db db)
{
    public async Task<Profile?> ProfileOfUser(Guid user) =>
        await db.Set<User>().AsNoTracking().Where(u => u.ExternalId == user).Select(u => u.Customer.Profile).SingleOrDefaultAsync();
    public async Task<Profile?> ProfileOfMember(Guid member) =>
        await db.Set<Member>().AsNoTracking().Where(u => u.ExternalId == member).Select(u => u.Customer.Profile).SingleOrDefaultAsync();
    public async Task<ProfileOfMember?> Initialized(Guid member) =>
        await db.Set<Member>().AsNoTracking()
            .Where(u => u.ExternalId == member && u.Customer.Profile != null)
            .Select(u => new ProfileOfMember { Profile = u.Customer.Profile!, MemberId = u.Id })
            .SingleOrDefaultAsync();
    public async Task<long?> Anonymous(Guid member) =>
        (await db.Set<Member>().AsNoTracking()
            .Where(u => u.ExternalId == member && u.Customer.Profile != null)
            .Select(u => new { Profile = u.Customer.Profile!, MemberId = u.Id })
            .SingleOrDefaultAsync())?.MemberId;
    public async Task<List<Profile>> Filtered(IReadOnlyList<long> rows) =>
        await db.Set<Profile>().AsNoTracking().Where(p => rows.Contains(p.RowId)).ToListAsync();
    public async Task<List<Profile>> FilteredOne(long row) =>
        await db.Set<Profile>().AsNoTracking().Where(p => p.RowId == row).ToListAsync();
    public async Task<List<HeldProfile>> Listed(long row) =>
        (await db.Set<Profile>().AsNoTracking().Where(p => p.RowId == row).ToListAsync())
            .Select(p => new HeldProfile(p.RowId, p))
            .ToList();
    public async Task<Dictionary<long, Profile>> Keyed(long row) =>
        (await db.Set<Profile>().AsNoTracking().Where(p => p.RowId == row).ToListAsync())
            .ToDictionary(p => p.RowId);
    public async Task<List<Account>> Tracked(long row) =>
        await db.Set<Account>().Include(a => a.Client).Where(a => a.RowId == row).ToListAsync();
    public async Task<List<Account>> Untracked(long row) =>
        await db.Set<Account>().AsNoTracking().Include(a => a.Client).Where(a => a.RowId == row).ToListAsync();
    public async Task<Purchase?> PurchaseOf(string reference) =>
        await db.Set<Purchase>().SingleOrDefaultAsync(t => t.Reference == reference);
    public async Task<Note?> NoteOf(string reference) =>
        await db.Set<Note>().SingleOrDefaultAsync(t => t.Reference == reference);
    public async Task<Purchase?> PurchaseByLabel(string label) =>
        await db.Set<Purchase>().SingleOrDefaultAsync(t => t.Label == label);
    public async Task<ProfileOfMember?> InitializedById(long id) =>
        await db.Set<Member>().AsNoTracking()
            .Where(u => u.Id > id && u.Customer.Profile != null)
            .Select(u => new ProfileOfMember { Profile = u.Customer.Profile!, MemberId = u.Id })
            .SingleOrDefaultAsync();
}");
            foreach (var ok in new[] { "ProfileOfUser", "ProfileOfMember", "Initialized", "Anonymous", "Filtered", "FilteredOne", "Listed", "Keyed", "Tracked", "Untracked", "PurchaseOf", "NoteOf" })
            {
                Assert.True(r.Errors("Store." + ok).Length == 0, ok + ": " + r.Explain("Store." + ok));
            }
            // (a required column no index makes unique; a projection of a filter that fixes no key)
            foreach (var bad in new[] { "PurchaseByLabel", "InitializedById" })
            {
                Assert.True(r.Errors("Store." + bad).SequenceEqual(new[] { "CSV1001" }), bad + ": " + r.Explain("Store." + bad));
            }
        }

        [Fact]
        public void AListBuiltOfAQuerysRows_HasNoMoreThanItsRows()
        {
            // (#129's review: a list a loop builds, Add by Add, of a query's rows has at most as many as the rows times the
            // Adds of a round, inline or in a helper read at its call)
            var r = VerifyEf(@"public sealed class Account
{
    public long RowId { get; private set; }
    public bool Open { get; set; }
    public int Rank { get; set; }
}
public sealed record Held(long Row, Account Account);
public sealed class Db(DbContextOptions<Db> options) : DbContext(options)
{
    protected override void OnModelCreating(ModelBuilder b) => b.Entity<Account>().HasKey(x => x.RowId);
}
public sealed class Store(Db db)
{
    public async Task<Account?> FindListed(long row) =>
        (await Listed(db.Set<Account>().Where(a => a.RowId == row))).SingleOrDefault();
    public async Task<Held?> FindAll(long row) =>
        (await HeldAll(db.Set<Account>().Where(a => a.RowId == row))).SingleOrDefault();
    public async Task<Held?> FindSome(long row) =>
        (await HeldSome(db.Set<Account>().Where(a => a.RowId == row))).SingleOrDefault();
    public async Task<Held?> FindInline(long row)
    {
        var accounts = await db.Set<Account>().Where(a => a.RowId == row).ToListAsync();
        var held = new List<Held>();
        foreach (var account in accounts)
        {
            held.Add(new Held(account.RowId, account));
        }
        return held.SingleOrDefault();
    }
    public async Task<Held?> FindTwice(long row)
    {
        var accounts = await db.Set<Account>().Where(a => a.RowId == row).ToListAsync();
        var held = new List<Held>();
        foreach (var account in accounts)
        {
            held.Add(new Held(account.RowId, account));
            held.Add(new Held(account.RowId, account));
        }
        return held.SingleOrDefault();
    }
    public async Task<Held?> FindByRank(int rank) =>
        (await HeldAll(db.Set<Account>().Where(a => a.Rank == rank))).SingleOrDefault();
    private static async Task<IReadOnlyList<Account>> Listed(IQueryable<Account> query) =>
        await query.OrderBy(a => a.RowId).ToListAsync();
    private static async Task<IReadOnlyList<Held>> HeldAll(IQueryable<Account> query)
    {
        var accounts = await query.OrderBy(a => a.RowId).ToListAsync();
        var held = new List<Held>();
        foreach (var account in accounts)
        {
            held.Add(new Held(account.RowId, account));
        }
        return held;
    }
    private static async Task<IReadOnlyList<Held>> HeldSome(IQueryable<Account> query)
    {
        var accounts = await query.OrderBy(a => a.RowId).ToListAsync();
        var held = new List<Held>();
        foreach (var account in accounts)
        {
            if (account.Open)
            {
                held.Add(new Held(account.RowId, account));
            }
        }
        return held;
    }
}");
            foreach (var ok in new[] { "FindListed", "FindAll", "FindSome", "FindInline", "HeldAll", "HeldSome" })
            {
                Assert.True(r.Errors("Store." + ok).Length == 0, ok + ": " + r.Explain("Store." + ok));
            }
            // (two a row; a column no index makes unique)
            foreach (var bad in new[] { "FindTwice", "FindByRank" })
            {
                Assert.True(r.Errors("Store." + bad).SequenceEqual(new[] { "CSV1001" }), bad + ": " + r.Explain("Store." + bad));
            }
            Assert.DoesNotContain(r.Warnings, w => w.Contains("'Current'"));
        }

        [Fact]
        public void QueryFilters_OfShadowColumnsAndBaseConfigurations()
        {
            // (#129's review: EF.Property(x, name) is the column of the name, a shadow one's a value of the row not known;
            // a filter's lambda isn't run as C#; a filter the kernel doesn't read says nothing, the query still read)
            var r = VerifyEf(@"public abstract class Base
{
    public long Id { get; set; }
    public bool IsDeleted { get; set; }
}
public sealed class Item : Base { public Guid ExternalId { get; set; } }
public sealed class Other
{
    public long Id { get; set; }
    public Guid ExternalId { get; set; }
    public int Rank { get; set; }
}
public abstract class BaseConfiguration<T> : IEntityTypeConfiguration<T> where T : Base
{
    public virtual void Configure(Microsoft.EntityFrameworkCore.Metadata.Builders.EntityTypeBuilder<T> builder) => builder.HasQueryFilter(x => x.IsDeleted == false);
}
public sealed class ItemConfiguration : BaseConfiguration<Item>
{
    public override void Configure(Microsoft.EntityFrameworkCore.Metadata.Builders.EntityTypeBuilder<Item> builder)
    {
        base.Configure(builder);
        builder.HasIndex(x => x.ExternalId).IsUnique();
    }
}
public sealed class Db(DbContextOptions<Db> options) : DbContext(options)
{
    protected override void OnModelCreating(ModelBuilder b)
    {
        new ItemConfiguration().Configure(b.Entity<Item>());
        b.Entity<Other>().Property<bool>(""IsDeleted"");
        b.Entity<Other>().HasQueryFilter(x => !EF.Property<bool>(x, ""IsDeleted"") && EF.Property<int>(x, ""Rank"") > 0);
        b.Entity<Other>().HasIndex(x => x.ExternalId).IsUnique();
    }
}
public sealed class Store(Db db)
{
    public async Task<Item?> GenericFilter(Guid id) =>
        await db.Set<Item>().Where(t => t.ExternalId == id).SingleOrDefaultAsync();
    public async Task<Other?> ShadowFilter(Guid id) =>
        await db.Set<Other>().Where(t => t.ExternalId == id).SingleOrDefaultAsync();
    public async Task<List<Other>> Ranked() =>
        await db.Set<Other>().AsNoTracking().ToListAsync();
    public async Task<List<Other>> Shadowed() =>
        await db.Set<Other>().AsNoTracking().IgnoreQueryFilters().Where(t => EF.Property<bool>(t, ""IsDeleted"")).ToListAsync();
}");
            foreach (var ok in new[] { "GenericFilter", "ShadowFilter", "Ranked", "Shadowed" })
            {
                Assert.True(r.Errors("Store." + ok).Length == 0, ok + ": " + r.Explain("Store." + ok));
            }
            Assert.DoesNotContain(r.Methods, m => m.Name.Contains("<lambda") && m.Name.Contains("Configure") || m.Name.Contains("OnModelCreating.<lambda"));
        }

        [Fact]
        public void AQueryHelperOfStatements_IsReadAtItsCall()
        {
            // (#129's review: a private helper of declarations, ifs that return, loops that set fields, awaits and a return is
            // read where it's awaited; a correlated subquery in a projection is a value of its row; LoadAsync tracks what it
            // reads; a list ToListAsync made keeps its rows across an await)
            var r = VerifyEf(@"public sealed class Owner { public long Id { get; set; } }
public sealed class Item
{
    public long Id { get; set; }
    public Guid ExternalId { get; set; }
    public DateTime CreatedAt { get; set; }
    public long? OwnerId { get; set; }
    public Owner? Owner { get; set; }
    public string? Note { get; set; }
}
public sealed class Db(DbContextOptions<Db> options) : DbContext(options)
{
    protected override void OnModelCreating(ModelBuilder b)
    {
        b.Entity<Owner>();
        b.Entity<Item>().HasIndex(x => x.ExternalId).IsUnique();
    }
}
public sealed class Store(Db db)
{
    public async Task<Item?> ThroughLongHelper(Guid id) =>
        (await LoadMore(db.Set<Item>().Where(t => t.ExternalId == id))).SingleOrDefault();
    public async Task<Item?> ThroughProjection(Guid id) =>
        (await WithNotes(db.Set<Item>().Where(t => t.ExternalId == id))).SingleOrDefault();
    public async Task<Item?> LongByColumn(DateTime at) =>
        (await LoadMore(db.Set<Item>().Where(t => t.CreatedAt == at))).SingleOrDefault();
    public async Task<Item?> NotEveryWay(Guid id) =>
        (await Halfway(db.Set<Item>().Where(t => t.ExternalId == id))).SingleOrDefault();
    public async Task LoadedThenAttached(long id)
    {
        await db.Set<Owner>().Where(o => o.Id == id).LoadAsync();
        db.Attach(new Owner { Id = id });
    }
    private async Task<IReadOnlyList<Item>> LoadMore(IQueryable<Item> query)
    {
        var items = await query.Include(t => t.Owner).OrderBy(t => t.CreatedAt).ThenBy(t => t.Id).ToListAsync();
        if (items.Count == 0)
        {
            return items;
        }
        var owners = items.Where(t => t.OwnerId != null).Select(t => t.OwnerId!.Value).Distinct().ToList();
        await db.Set<Owner>().Where(o => owners.Contains(o.Id)).LoadAsync();
        return items;
    }
    private async Task<IReadOnlyList<Item>> WithNotes(IQueryable<Item> query)
    {
        var rows = await query.Select(t => new { Item = t, Owner = db.Set<Owner>().Where(o => o.Id == t.OwnerId).Select(o => o.Id).FirstOrDefault() }).ToListAsync();
        foreach (var row in rows)
        {
            row.Item.Note = row.Owner.ToString();
        }
        return rows.Select(r => r.Item).ToList();
    }
    private async Task<List<Item>> Halfway(IQueryable<Item> query)
    {
        var items = await query.ToListAsync();
        if (items.Count > 0)
        {
            items.Add(items[0]);
        }
        return items;
    }
}");
            foreach (var ok in new[] { "ThroughLongHelper", "ThroughProjection", "LoadMore", "WithNotes", "Halfway" })
            {
                Assert.True(r.Errors("Store." + ok).Length == 0, ok + ": " + r.Explain("Store." + ok));
            }
            // (a column no index makes unique; a helper that adds a row; a row LoadAsync tracked, met again)
            Assert.True(r.Errors("Store.LongByColumn").SequenceEqual(new[] { "CSV1001" }), r.Explain("Store.LongByColumn"));
            Assert.True(r.Errors("Store.NotEveryWay").SequenceEqual(new[] { "CSV1001" }), r.Explain("Store.NotEveryWay"));
            Assert.True(r.Errors("Store.LoadedThenAttached").SequenceEqual(new[] { "CSV1033" }), r.Explain("Store.LoadedThenAttached"));
        }

        [Fact]
        public void AKeyAGenericBaseConfigurationSets_IsTheEntitysKey_AndAColumnOnlyWrittenIsDeclared()
        {
            // (#100: HasKey(c => c.Id) over T : IHasId names the entity's Id, which implements IHasId.Id; Provider is
            // only written)
            var r = VerifyEfWithLibrary(@"namespace Lib
{
    public interface IHasId { long Id { get; set; } }
    public class Card : IHasId
    {
        public long Id { get; set; }
        public string Provider { get; set; } = """";
    }
    public class Wallet
    {
        public long Id { get; set; }
        public string Provider { get; set; } = """";
    }
}", @"using Lib;
using Microsoft.EntityFrameworkCore.Metadata.Builders;
public sealed class Db(DbContextOptions<Db> options) : DbContext(options)
{
    protected override void OnModelCreating(ModelBuilder modelBuilder)
    {
        modelBuilder.ApplyConfiguration(new CardConfiguration());
        modelBuilder.Entity<Wallet>(b => b.HasKey(w => w.Id));
    }
}
public abstract class BaseConfiguration<T> : IEntityTypeConfiguration<T> where T : class, IHasId
{
    public virtual void Configure(EntityTypeBuilder<T> builder) => builder.HasKey(c => c.Id);
}
public sealed class CardConfiguration : BaseConfiguration<Card> { }
public sealed class Store(Db db)
{
    public long AddCard(string provider)
    {
        var card = new Card { Provider = provider };
        db.Set<Card>().Add(card);
        return card.Id;
    }
    public long AddWallet(string provider)
    {
        var wallet = new Wallet { Provider = provider };
        db.Set<Wallet>().Add(wallet);
        return wallet.Id;
    }
    public void AddGiven(Card card)
    {
        Spec.Requires(card.Id == 0);
        db.Set<Card>().Add(card);
    }
}");
            foreach (var ok in new[] { "AddCard", "AddWallet", "AddGiven" })
            {
                Assert.True(r.Errors(ok).Length == 0, r.Explain(ok));
            }
        }

        [Fact]
        public void AGetOnlyPropertyTheConfigurationNames_IsAColumn()
        {
            // (#93: EF maps a property without a setter where Property(...) names it)
            var r = VerifyEf(@"public sealed class Account
{
    public Account(string code) { Code = code; }
    private Account() { Code = """"; }
    public long Id { get; set; }
    public string Code { get; }
}
public sealed class Db(DbContextOptions<Db> options) : DbContext(options)
{
    protected override void OnModelCreating(ModelBuilder b) { b.Entity<Account>().Property(a => a.Code).HasColumnName(""AccountCode""); }
}
public static class C { public static async Task<int> M(Db db, string code) => await db.Set<Account>().AsNoTracking().CountAsync(a => a.Code == code); }");
            Assert.True(r.Errors("M").Length == 0, r.Explain("M"));
        }

        [Fact]
        public void AUniqueFilter_ThroughOneToOneNavigations()
        {
            // #130: a one-to-one's foreign key is unique, so a row a one-to-one end of it leads to fixes it too
            var r = VerifyEf(@"public sealed class Invoice
{
    public long Id { get; set; }
    public Guid ExternalId { get; set; }
    public string Note { get; set; } = """";
}
public sealed class Payment
{
    public long Id { get; set; }
    public Guid ExternalId { get; set; }
    public Invoice? Invoice { get; set; }
    public decimal Amount { get; set; }
}
public sealed class Line
{
    public long Id { get; set; }
    public Invoice? Invoice { get; set; }
}
public sealed class Account
{
    public long Id { get; set; }
    public Member Member { get; set; } = null!;
}
public sealed class Member
{
    public long Id { get; set; }
    public Badge? Badge { get; set; }
}
public sealed class Badge
{
    public long Id { get; set; }
    public string? Code { get; set; }
    public string Serial { get; set; } = """";
    public bool Revoked { get; set; }
}
public sealed class Ledger
{
    public long RowId { get; set; }
    public Guid ExternalId { get; set; }
}
public sealed class Entry
{
    public long Id { get; set; }
    public Guid ExternalId { get; set; }
    public Ledger? Ledger { get; set; }
}
public sealed class Db(DbContextOptions<Db> options) : DbContext(options)
{
    protected override void OnModelCreating(ModelBuilder b)
    {
        b.Entity<Invoice>().HasAlternateKey(x => x.ExternalId);
        b.Entity<Payment>().HasAlternateKey(x => x.ExternalId);
        b.Entity<Payment>().HasOne(x => x.Invoice).WithOne().HasForeignKey<Payment>(""InvoiceId"");
        b.Entity<Line>().HasOne(x => x.Invoice).WithMany();
        b.Entity<Account>();
        b.Entity<Ledger>().HasKey(x => x.RowId);
        b.Entity<Entry>().HasOne(x => x.Ledger).WithOne().HasForeignKey<Entry>(""LedgerRowId"");
        b.Entity<Member>().HasOne<Account>().WithOne(a => a.Member).HasForeignKey<Member>(""AccountId"");
        b.Entity<Badge>().HasOne<Member>().WithOne(m => m.Badge).HasForeignKey<Badge>(""MemberId"");
        b.Entity<Badge>().HasIndex(x => x.Code).IsUnique().HasFilter(""[Code] IS NOT NULL"");
        b.Entity<Badge>().HasIndex(x => x.Serial).IsUnique().HasFilter(""[Revoked] = 0"");
    }
}
public sealed record Paid(Guid Payment, decimal Amount);
public sealed record InvoicePaid(Guid Invoice, Guid Payment);
public sealed class Store(Db db)
{
    public async Task<Paid?> PaymentOf(Guid invoice) =>
        (await db.Set<Payment>().AsNoTracking()
            .Where(p => p.Invoice!.ExternalId == invoice)
            .Select(p => new { p.ExternalId, p.Amount })
            .ToListAsync())
        .Select(p => new Paid(p.ExternalId, p.Amount))
        .SingleOrDefault();
    public async Task<List<InvoicePaid>> PaymentsOfInvoices() =>
        (await db.Set<Invoice>().AsNoTracking()
            .Select(i => new
            {
                i.ExternalId,
                Payment = db.Set<Payment>().Where(p => p.Invoice!.Id == i.Id).Select(p => p.ExternalId).SingleOrDefault(),
            })
            .ToListAsync())
        .Select(r => new InvoicePaid(r.ExternalId, r.Payment))
        .ToList();
    public async Task<IReadOnlyList<Ledger>> OpenLedgers() => await WithEntries(db.Set<Ledger>());
    private async Task<IReadOnlyList<Ledger>> WithEntries(IQueryable<Ledger> query)
    {
        var rows = await query
            .Select(l => new
            {
                Ledger = l,
                Entry = db.Set<Entry>().Where(e => e.Ledger!.RowId == l.RowId).Select(e => (Guid?)e.ExternalId).SingleOrDefault(),
            })
            .ToListAsync();
        foreach (var row in rows)
        {
            row.Ledger.ExternalId = row.Entry ?? row.Ledger.ExternalId;
        }
        return rows.Select(r => r.Ledger).ToList();
    }
    public async Task<Account?> AccountOfBadge(string code) =>
        await db.Set<Account>().Where(a => a.Member.Badge!.Code == code).SingleOrDefaultAsync();
    public async Task<Payment?> PaymentOfAmount(decimal amount) =>
        await db.Set<Payment>().Where(p => p.Amount == amount).SingleOrDefaultAsync();
    public async Task<Payment?> PaymentOfNote(string note) =>
        await db.Set<Payment>().Where(p => p.Invoice!.Note == note).SingleOrDefaultAsync();
    public async Task<Line?> LineOf(Guid invoice) =>
        await db.Set<Line>().Where(l => l.Invoice!.ExternalId == invoice).SingleOrDefaultAsync();
    public async Task<Badge?> BadgeOfSerial(string serial) =>
        await db.Set<Badge>().Where(b => b.Serial == serial).SingleOrDefaultAsync();
    public async Task<Badge?> BadgeOfCode(string? code) =>
        await db.Set<Badge>().Where(b => b.Code == code).SingleOrDefaultAsync();
}");
            foreach (var ok in new[] { "PaymentOf", "PaymentsOfInvoices", "OpenLedgers", "WithEntries", "AccountOfBadge" })
            {
                Assert.True(r.Errors("Store." + ok).Length == 0, ok + ": " + r.Explain("Store." + ok));
            }
            // (a column no index makes unique; a navigation of a one-to-many; an index unique only where a filter of
            // another column holds; a value that may be null, which matches each row whose column is)
            foreach (var bad in new[] { "PaymentOfAmount", "PaymentOfNote", "LineOf", "BadgeOfSerial", "BadgeOfCode" })
            {
                Assert.True(r.Errors("Store." + bad).SequenceEqual(new[] { "CSV1001" }), bad + ": " + r.Explain("Store." + bad));
            }
        }

        [Fact]
        public void AnOrder_IsFixedByTheColumnsAmongItsKeys()
        {
            // #143, F1: OrderBy(x => x.A ?? x.B).ThenBy(x => x.Id). A sort key that is no column sorts by what it sorts by
            // and leaves its ties to the keys after it: the order is fixed where the columns among the keys hold a key
            var r = VerifyEf(@"public sealed class Visit { public long Id { get; set; } public long Owner { get; set; } public DateTime Made { get; set; } public DateTime? SeenAt { get; set; } }
public sealed class Db(DbContextOptions<Db> options) : DbContext(options)
{
    protected override void OnModelCreating(ModelBuilder b) => b.Entity<Visit>().HasKey(x => x.Id);
}
public sealed class Visits(Db db)
{
    public async Task<List<Visit>> BySeenOrMade(long owner, int take) =>
        await db.Set<Visit>().AsNoTracking().Where(x => x.Owner == owner).OrderByDescending(x => x.SeenAt ?? x.Made).ThenByDescending(x => x.Id).Take(take).ToListAsync();
    public async Task<List<Visit>> KeyFirst(int take) =>
        await db.Set<Visit>().AsNoTracking().OrderBy(x => x.Id).ThenByDescending(x => x.SeenAt ?? x.Made).Take(take).ToListAsync();
    public async Task<List<Visit>> BySeenOnly(long owner, int take) =>
        await db.Set<Visit>().AsNoTracking().Where(x => x.Owner == owner).OrderByDescending(x => x.SeenAt ?? x.Made).Take(take).ToListAsync();
    public async Task<List<Visit>> ThenOwner(int take) =>
        await db.Set<Visit>().AsNoTracking().OrderByDescending(x => x.SeenAt ?? x.Made).ThenBy(x => x.Owner).Take(take).ToListAsync();
}");
            foreach (var ok in new[] { "BySeenOrMade", "KeyFirst" })
            {
                Assert.True(r.Errors(ok).Length == 0, r.Explain(ok));
            }
            Assert.Equal(new[] { "CSV1031" }, r.Errors("BySeenOnly"));
            Assert.Equal(new[] { "CSV1031" }, r.Errors("ThenOwner"));
        }

        [Fact]
        public void SelectMany_ThroughAOneToManyNavigation_GivesRowsOfTheTableItHolds()
        {
            // #143, F2: db.Set<Team>().Where(...).SelectMany(t => t.Badges): rows of Badge's table, each once (a badge is
            // of one team), so Badge's keys hold of them; which rows, those of the teams the query keeps, isn't said.
            // The navigation is a read-only list kept in a field
            var r = VerifyEf(@"public sealed class Badge { public long RowId { get; private set; } public DateTime? GivenAt { get; private set; } }
public sealed class Team
{
    private readonly List<Badge> badges = new();
    public long Id { get; private set; }
    public IReadOnlyList<Badge> Badges => badges;
}
public sealed class Db(DbContextOptions<Db> options) : DbContext(options)
{
    protected override void OnModelCreating(ModelBuilder b)
    {
        b.Entity<Team>().HasKey(x => x.Id);
        b.Entity<Team>().HasMany(x => x.Badges).WithOne().HasForeignKey(""TeamId"");
        b.Entity<Team>().Navigation(x => x.Badges).HasField(""badges"").UsePropertyAccessMode(PropertyAccessMode.Field);
        b.Entity<Badge>().HasKey(x => x.RowId);
    }
}
public sealed class Teams(Db db)
{
    public async Task<List<Badge>> Given(long team, int take)
    {
        Spec.Ensures<List<Badge>>(r => Spec.Forall(0, r.Count, i => r[i].GivenAt != null));
        return await db.Set<Team>().AsNoTracking().Where(t => t.Id == team).SelectMany(t => t.Badges)
            .Where(b => b.GivenAt != null).OrderByDescending(b => b.GivenAt).ThenByDescending(b => b.RowId).Take(take).ToListAsync();
    }
    public async Task<List<Badge>> NotGiven(long team, int take)
    {
        Spec.Ensures<List<Badge>>(r => Spec.Forall(0, r.Count, i => r[i].GivenAt == null));
        return await db.Set<Team>().AsNoTracking().Where(t => t.Id == team).SelectMany(t => t.Badges)
            .Where(b => b.GivenAt != null).OrderByDescending(b => b.RowId).Take(take).ToListAsync();
    }
    public async Task<List<Badge>> ByDateOnly(long team, int take) =>
        await db.Set<Team>().AsNoTracking().Where(t => t.Id == team).SelectMany(t => t.Badges).OrderByDescending(b => b.GivenAt).Take(take).ToListAsync();
    public async Task<Badge?> One(long team, long row) =>
        await db.Set<Team>().AsNoTracking().Where(t => t.Id == team).SelectMany(t => t.Badges).SingleOrDefaultAsync(b => b.RowId == row);
    public async Task<Badge?> Any(long team) =>
        await db.Set<Team>().AsNoTracking().Where(t => t.Id == team).SelectMany(t => t.Badges).SingleOrDefaultAsync();
}");
            foreach (var ok in new[] { "Given", "One" })
            {
                Assert.True(r.Errors(ok).Length == 0, r.Explain(ok));
            }
            Assert.Equal(new[] { "CSV1002" }, r.Errors("NotGiven"));
            Assert.Equal(new[] { "CSV1031" }, r.Errors("ByDateOnly"));
            Assert.Equal(new[] { "CSV1001" }, r.Errors("Any"));
        }

        [Fact]
        public void AddRange_AddsEachElement_AndALibrarysGenericInterfaceIsAReference()
        {
            // #143, D5: AddRange(xs) is Add of each element: EF throws where one meets another instance of its key, so the
            // keys are still to be generated, or it is CSV1033 as a single Add is. ILogger<T>: a reference of a library's.
            // AddAsync and AddRangeAsync await only a value generator that does: where the model has none they add where
            // they are called, so what the caller says of the entities holds; with one, other code runs first
            const string seeder = @"using Microsoft.Extensions.Logging;
public sealed class Slot { public long Id { get; set; } public int Start { get; set; } }
public sealed class Store : DbContext
{
    public Store(DbContextOptions<Store> options) : base(options) { }
    public DbSet<Slot> Slots => Set<Slot>();
    protected override void OnModelCreating(ModelBuilder b) { b.Entity<Slot>().HasKey(x => x.Id); /*generator*/ }
}
public sealed class Ids : Microsoft.EntityFrameworkCore.ValueGeneration.ValueGenerator<long>
{
    public override bool GeneratesTemporaryValues => false;
    public override long Next(Microsoft.EntityFrameworkCore.ChangeTracking.EntityEntry entry) => 1;
}
public sealed class Seeder
{
    private readonly ILogger<Seeder> logger;
    public Seeder(ILogger<Seeder> logger) => this.logger = logger;
    public void AddNew(Store store, List<Slot> missing)
    {
        Spec.Requires(Spec.Forall(0, missing.Count, i => missing[i] != null && missing[i].Id == 0));
        if (missing.Count == 0) { return; }
        store.Slots.AddRange(missing);
        logger.LogInformation(""Adding {Count} slots"", missing.Count);
    }
    public void AddKeyed(Store store, List<Slot> missing) { store.Slots.AddRange(missing); }
    public async Task AddLater(Store store, List<Slot> missing) { await store.Slots.AddRangeAsync(missing); }
    public async Task AddNewLater(Store store, IReadOnlyList<Slot> missing)
    {
        Spec.Requires(Spec.Forall(0, missing.Count, i => missing[i] != null && missing[i].Id == 0));
        await store.Slots.AddRangeAsync(missing);
        try { await store.SaveChangesAsync(); } catch (DbUpdateException) { }
    }
    public async Task OneLater(Store store, Slot s)
    {
        Spec.Requires(s.Id == 0);
        await store.Slots.AddAsync(s);
        Spec.Assert(store.Entry(s).State == EntityState.Added);
    }
    public async Task Made(Store store, List<int> starts) { await store.Slots.AddRangeAsync(starts.Select(s => new Slot { Start = s })); }
    public void MadeList(Store store, List<int> starts) { var xs = starts.Select(s => new Slot { Start = s }).ToList(); store.Slots.AddRange(xs); }
    public void MadeKeyed(Store store, List<int> starts) { store.Slots.AddRange(starts.Select(s => new Slot { Id = s, Start = s })); }
}";
            var r = VerifyEf(seeder);
            foreach (var ok in new[] { "Seeder..ctor", "AddNew", "AddNewLater", "OneLater", "Made", "MadeList" })
            {
                Assert.True(r.Errors(ok).Length == 0, r.Explain(ok));
            }
            foreach (var keyed in new[] { "AddKeyed", "AddLater", "MadeKeyed" })
            {
                Assert.Equal(new[] { "CSV1033" }, r.Errors(keyed));
            }
            // (a value generator of the program's may await: the entities are as other code left them)
            var g = VerifyEf(seeder.Replace("/*generator*/", "b.Entity<Slot>().Property(x => x.Id).HasValueGenerator<Ids>();"));
            Assert.True(g.Errors("AddNew").Length == 0, g.Explain("AddNew"));
            Assert.True(g.Errors("Made").Length == 0, g.Explain("Made"));
            Assert.Equal(new[] { "CSV1033" }, g.Errors("AddNewLater"));
            Assert.Equal(new[] { "CSV1033" }, g.Errors("OneLater"));
        }

        [Fact]
        public void AddRange_OfElementsASelectMakes_LeavesEveryGeneratedKeyUnset()
        {
            // PR 150's comment of 2026-12-10: an entity whose class has an initializer (Text = """") is one a Select makes
            // too: what the object's initializer doesn't set is its own initializer's value or its default, so a key
            // the database generates (an alternate key too, a Guid with a default) is still to be generated. A list
            // made of the sequence where it is given is read as one held by a local is
            const string seeder = @"using Microsoft.EntityFrameworkCore.Metadata.Builders;
public class Voucher { public long Id { get; set; } public Guid Reference { get; set; } public string Text { get; set; } = """"; }
public class Batch { public long Id { get; set; } public string Name { get; set; } = """"; public List<Voucher> Vouchers { get; set; } = new(); }
public sealed class VoucherConfiguration : IEntityTypeConfiguration<Voucher>
{
    public void Configure(EntityTypeBuilder<Voucher> builder)
    {
        builder.HasKey(x => x.Id);
        builder.HasAlternateKey(x => x.Reference);
        builder.Property(x => x.Reference).HasDefaultValueSql(""NEWID()"");
    }
}
public sealed class Store : DbContext
{
    public DbSet<Voucher> Vouchers { get; set; } = null!;
    public DbSet<Batch> Batches { get; set; } = null!;
    protected override void OnModelCreating(ModelBuilder b) => b.ApplyConfiguration(new VoucherConfiguration());
}
public sealed class Seeder
{
    private readonly Store store;
    public Seeder(Store store) => this.store = store;
    public async Task Later(List<string> texts)
    {
        var rows = texts.Select(t => new Voucher { Text = t });
        await store.Vouchers.AddRangeAsync(rows);
    }
    public void Now(List<string> texts) => store.Vouchers.AddRange(texts.Select(t => new Voucher { Text = t }));
    public void OfInts(List<int> values) => store.Vouchers.AddRange(values.Select(v => new Voucher()));
    public void OfAList(List<string> texts) => store.Vouchers.AddRange(texts.Select(t => new Voucher { Text = t }).ToList());
    public void One(string text) => store.Vouchers.Add(new Voucher { Text = text });
    public void Referenced(List<Guid> references) => store.Vouchers.AddRange(references.Select(r => new Voucher { Reference = r }));
    public void Batches(List<string> names) => store.Batches.AddRange(names.Select(n => new Batch { Name = n }));
}";
            var r = VerifyEf(seeder);
            // (a collection navigation's initializer makes a new list of each entity, empty: nothing comes along)
            foreach (var ok in new[] { "Later", "Now", "OfInts", "OfAList", "One", "Batches" })
            {
                Assert.True(r.Errors(ok).Length == 0, r.Explain(ok));
            }
            Assert.Equal(new[] { "CSV1033" }, r.Errors("Referenced"));
            // (each is read, not left out: no "is not verified")
            foreach (var read in new[] { "Later", "Now", "OfInts", "OfAList", "Referenced", "Batches" })
            {
                Assert.DoesNotContain(r.Methods.Single(m => m.Name.EndsWith("." + read)).Diagnostics, d => d.Id == "CSV1902");
            }
        }

        [Fact]
        public void AFilteredUniqueIndex_CountsWhereTheQueryMeetsItsFilter()
        {
            // #137, AB: a unique index is one among the rows its filter keeps, so it fixes a row for a query whose rows
            // all meet the filter: a conjunct [C] <> v where the query states C != v, or fixes C to a value that isn't v
            // (v as a value of the property's type: what its converter reads v as; none where it reads none).
            // AC: a column kept in a field written by hand, which EF maps its property to, through two one-to-one navigations
            var r = VerifyEf(@"public enum JobState { Queued, Running, Done }
public sealed record Code
{
    private Code(string value) { Value = value; }
    public string Value { get; }
    public static Code Parse(string value) => value.Length > 0 ? new Code(value) : throw new ArgumentException(""empty"", nameof(value));
}
public readonly record struct Tag(string Value);
public readonly record struct ShipmentId(Guid Value);
public sealed class Job
{
    public long Id { get; set; }
    public long OwnerRowId { get; set; }
    public JobState State { get; set; }
}
public sealed class Parcel
{
    public long Id { get; set; }
    public Code? Code { get; set; }
    public Tag Tag { get; set; }
    public string Label { get; set; } = """";
}
public sealed class Shipment
{
    public long Id { get; set; }
    public ShipmentId Made { get; set; }
    public int Lane { get; set; }
}
public sealed class Licence
{
    private string? number;
    public long Id { get; set; }
    public string? Number { get => number; init => number = value; }
    public bool IsDeleted { get; set; }
}
public sealed class Carrier
{
    public long Id { get; set; }
    public Licence? Licence { get; set; }
}
public enum Phase { Drafted, Signed, Ended }
public sealed class Lease
{
    public long Id { get; set; }
    public long UnitRowId { get; set; }
    public long TenantRowId { get; set; }
    public bool IsCurrent { get; set; }
    public Phase Phase { get; set; }
}
public sealed class Driver
{
    public long Id { get; set; }
    public Carrier Carrier { get; set; } = null!;
}
public sealed class Db(DbContextOptions<Db> options) : DbContext(options)
{
    protected override void OnModelCreating(ModelBuilder b)
    {
        b.Entity<Job>().Property(x => x.State).HasConversion<string>();
        b.Entity<Job>().HasIndex(x => x.OwnerRowId).IsUnique().HasFilter(""[State] <> 'Done'"");
        b.Entity<Parcel>().Property(x => x.Code).HasConversion(c => c!.Value, v => Code.Parse(v));
        b.Entity<Parcel>().HasIndex(x => x.Code).IsUnique().HasFilter(""[Code] IS NOT NULL AND [Code] <> ''"");
        b.Entity<Parcel>().Property(x => x.Tag).HasConversion(t => t.Value, v => new Tag(v));
        b.Entity<Parcel>().HasIndex(x => x.Tag).IsUnique().HasFilter(""[Tag] <> ''"");
        b.Entity<Parcel>().HasIndex(x => x.Label).IsUnique().HasFilter(""[Label] <> ''"");
        b.Entity<Shipment>().Property(x => x.Made).HasConversion(m => m.Value, v => new ShipmentId(v));
        b.Entity<Shipment>().HasIndex(x => x.Made).IsUnique().HasFilter(""[Made] <> '00000000-0000-0000-0000-000000000000'"");
        b.Entity<Shipment>().HasIndex(x => x.Lane).IsUnique().HasFilter(""[Lane] <> 0"");
        b.Entity<Licence>().HasQueryFilter(x => !x.IsDeleted);
        b.Entity<Licence>().Property(x => x.Number).HasColumnName(""LicenceNo"");
        b.Entity<Licence>().HasIndex(x => x.Number).IsUnique().HasFilter(""[LicenceNo] IS NOT NULL AND [IsDeleted] = 0"");
        b.Entity<Carrier>().HasOne(c => c.Licence).WithOne().HasForeignKey<Licence>(""CarrierId"");
        b.Entity<Driver>().HasOne(d => d.Carrier).WithOne().HasForeignKey<Driver>(""CarrierId"");
        b.Entity<Lease>().Property(x => x.Phase).HasConversion<string>();
        b.Entity<Lease>().HasIndex(x => x.UnitRowId).IsUnique().HasFilter(""[IsCurrent] = 1"");
        b.Entity<Lease>().HasIndex(x => x.TenantRowId).IsUnique().HasFilter(""[Phase] = 'Signed'"");
    }
}
public sealed class Store(Db db)
{
    public async Task<Lease?> Current(long unit, CancellationToken ct) =>
        await db.Set<Lease>().Where(l => l.UnitRowId == unit && l.IsCurrent).SingleOrDefaultAsync(ct);
    public async Task<Lease?> CurrentSaid(long unit, CancellationToken ct) =>
        await db.Set<Lease>().SingleOrDefaultAsync(l => l.UnitRowId == unit && l.IsCurrent == true, ct);
    public async Task<Lease?> Past(long unit, CancellationToken ct) =>
        await db.Set<Lease>().Where(l => l.UnitRowId == unit && !l.IsCurrent).SingleOrDefaultAsync(ct);
    public async Task<Lease?> AnyLease(long unit, CancellationToken ct) =>
        await db.Set<Lease>().Where(l => l.UnitRowId == unit).SingleOrDefaultAsync(ct);
    public async Task<Lease?> Signed(long tenant, CancellationToken ct) =>
        await db.Set<Lease>().Where(l => l.TenantRowId == tenant && l.Phase == Phase.Signed).SingleOrDefaultAsync(ct);
    public async Task<Lease?> InPhase(long tenant, Phase phase, CancellationToken ct)
    {
        Spec.Requires(phase == Phase.Signed);
        return await db.Set<Lease>().Where(l => l.TenantRowId == tenant && l.Phase == phase).SingleOrDefaultAsync(ct);
    }
    public async Task<Lease?> InAnyPhase(long tenant, Phase phase, CancellationToken ct) =>
        await db.Set<Lease>().Where(l => l.TenantRowId == tenant && l.Phase == phase).SingleOrDefaultAsync(ct);
    public async Task<Lease?> NotEnded(long tenant, CancellationToken ct) =>
        await db.Set<Lease>().Where(l => l.TenantRowId == tenant && l.Phase != Phase.Ended).SingleOrDefaultAsync(ct);
    public async Task<Job?> Open(long owner, CancellationToken ct) =>
        await db.Set<Job>().Where(j => j.OwnerRowId == owner && j.State != JobState.Done).SingleOrDefaultAsync(ct);
    public async Task<Job?> Running(long owner, CancellationToken ct) =>
        await db.Set<Job>().Where(j => j.OwnerRowId == owner && j.State == JobState.Running).SingleOrDefaultAsync(ct);
    public async Task<Job?> InState(long owner, JobState state, CancellationToken ct)
    {
        Spec.Requires(state != JobState.Done);
        return await db.Set<Job>().Where(j => j.OwnerRowId == owner && j.State == state).SingleOrDefaultAsync(ct);
    }
    public async Task<Job?> AnyOf(long owner, CancellationToken ct) =>
        await db.Set<Job>().Where(j => j.OwnerRowId == owner).SingleOrDefaultAsync(ct);
    public async Task<Job?> Finished(long owner, CancellationToken ct) =>
        await db.Set<Job>().Where(j => j.OwnerRowId == owner && j.State == JobState.Done).SingleOrDefaultAsync(ct);
    public async Task<Job?> InAnyState(long owner, JobState state, CancellationToken ct) =>
        await db.Set<Job>().Where(j => j.OwnerRowId == owner && j.State == state).SingleOrDefaultAsync(ct);
    public async Task<Parcel?> Labelled(string label, CancellationToken ct)
    {
        Spec.Requires(label.Length > 0);
        return await db.Set<Parcel>().Where(p => p.Label == label).SingleOrDefaultAsync(ct);
    }
    public async Task<Parcel?> LabelledAny(string label, CancellationToken ct) =>
        await db.Set<Parcel>().Where(p => p.Label == label).SingleOrDefaultAsync(ct);
    public async Task<Parcel?> Coded(Code code, CancellationToken ct) =>
        await db.Set<Parcel>().Where(p => p.Code == code).SingleOrDefaultAsync(ct);
    public async Task<Parcel?> Tagged(Tag tag, CancellationToken ct) =>
        await db.Set<Parcel>().Where(p => p.Tag == tag).SingleOrDefaultAsync(ct);
    public async Task<Shipment?> Made(ShipmentId made, CancellationToken ct)
    {
        if (made.Value == Guid.Empty)
        {
            return null;
        }
        return await db.Set<Shipment>().Where(s => s.Made == made).SingleOrDefaultAsync(ct);
    }
    public async Task<Shipment?> MadeAny(ShipmentId made, CancellationToken ct) =>
        await db.Set<Shipment>().Where(s => s.Made == made).SingleOrDefaultAsync(ct);
    public async Task<Shipment?> InLane(int lane, CancellationToken ct)
    {
        Spec.Requires(lane > 0);
        return await db.Set<Shipment>().Where(s => s.Lane == lane).SingleOrDefaultAsync(ct);
    }
    public async Task<Driver?> Licensed(string number, CancellationToken ct) =>
        await db.Set<Driver>().Where(d => d.Carrier.Licence!.Number == number).SingleOrDefaultAsync(ct);
}");
            var wrong = new System.Collections.Generic.List<string>();
            // (#152: a filter [C] = v, a key among the rows that hold v in C: a bool column the query has as a conjunct, or
            // a column it fixes to v)
            foreach (var ok in new[] { "Open", "Running", "InState", "Labelled", "Coded", "Made", "InLane", "Licensed", "Current", "CurrentSaid", "Signed", "InPhase" })
            {
                if (r.Errors("Store." + ok).Length != 0)
                {
                    wrong.Add(r.Explain("Store." + ok));
                }
            }
            // (nothing said of the filter's column; fixed to the value the filter leaves out; to a value that may be it;
            // a value the model can't name: its converter reads '' as one)
            // (of [C] = v: the column fixed to another value, not fixed, fixed to a value that may not be v, or only
            // said not to be another)
            foreach (var bad in new[] { "AnyOf", "Finished", "InAnyState", "LabelledAny", "MadeAny", "Tagged", "Past", "AnyLease", "InAnyPhase", "NotEnded" })
            {
                if (!r.Errors("Store." + bad).SequenceEqual(new[] { "CSV1001" }))
                {
                    wrong.Add(bad + " verifies: " + r.Explain("Store." + bad));
                }
            }
            Assert.True(wrong.Count == 0, string.Join("\n", wrong));
        }

        [Fact]
        public void AnIncludedCollection_HasNoTwoRowsAlikeByAKey()
        {
            // #152: the rows an Include loads are rows of one table, read at once, so no two are alike by a key of their
            // type, a filtered unique index among them. What an entity needs of its collection is a precondition of
            // its method (a predicate, as Dafny's Valid()), which the code that loads the entity proves
            var r = VerifyEf(@"using CsVerify.Ef;
public sealed class Lease
{
    public long Id { get; set; }
    public long UnitId { get; set; }
    public int Floor { get; set; }
    public bool IsCurrent { get; set; }
}
public sealed class Meter
{
    public long Id { get; set; }
    public long UnitId { get; set; }
    public bool IsMain { get; set; }
}
public sealed class Unit
{
    public long Id { get; set; }
    public List<Lease> Leases { get; set; } = new List<Lease>();
    public HashSet<Meter> Meters { get; set; } = new HashSet<Meter>();

    [GhostFunction] public bool OneCurrent() => Spec.Forall(0, Leases.Count, i => Spec.Forall(0, Leases.Count, j => i == j || !Leases[i].IsCurrent || !Leases[j].IsCurrent));

    public Lease? Current()
    {
        Spec.Requires(OneCurrent());
        return Leases.SingleOrDefault(l => l.IsCurrent);
    }
}
public sealed class Db(DbContextOptions<Db> options) : DbContext(options)
{
    protected override void OnModelCreating(ModelBuilder b)
    {
        b.Entity<Unit>().HasMany(u => u.Leases).WithOne().HasForeignKey(l => l.UnitId);
        b.Entity<Lease>().HasIndex(l => l.UnitId).IsUnique().HasFilter(""[IsCurrent] = 1"");
        b.Entity<Lease>().HasIndex(l => new { l.UnitId, l.Floor }).IsUnique();
        b.Entity<Unit>().HasMany(u => u.Meters).WithOne().HasForeignKey(m => m.UnitId);
        b.Entity<Meter>().HasIndex(m => m.UnitId).IsUnique().HasFilter(""[IsMain] = 1"");
    }
}
public sealed class Store(Db db)
{
    public async Task<Lease?> CurrentOf(long id)
    {
        var u = await db.Set<Unit>().AsNoTracking().Include(x => x.Leases).SingleOrDefaultAsync(x => x.Id == id);
        return u == null ? null : u.Current();
    }
    public async Task<Lease?> Direct(long id)
    {
        var u = await db.Set<Unit>().AsNoTracking().Include(x => x.Leases).SingleOrDefaultAsync(x => x.Id == id);
        return u == null ? null : u.Leases.SingleOrDefault(l => l.IsCurrent);
    }
    public async Task<Lease?> OnFloor(long id, int floor)
    {
        var u = await db.Set<Unit>().AsNoTracking().Include(x => x.Leases).SingleOrDefaultAsync(x => x.Id == id);
        return u == null ? null : u.Leases.SingleOrDefault(l => l.Floor == floor);
    }
    public async Task<Lease?> ById(long id, long lease)
    {
        var u = await db.Set<Unit>().AsNoTracking().Include(x => x.Leases).SingleOrDefaultAsync(x => x.Id == id);
        return u == null ? null : u.Leases.SingleOrDefault(l => l.Id == lease);
    }
    public async Task<Meter?> Main(long id)
    {
        var u = await db.Set<Unit>().AsNoTracking().Include(x => x.Meters).SingleOrDefaultAsync(x => x.Id == id);
        return u == null ? null : u.Meters.SingleOrDefault(m => m.IsMain);
    }
    public async Task<Lease?> Past(long id)
    {
        var u = await db.Set<Unit>().AsNoTracking().Include(x => x.Leases).SingleOrDefaultAsync(x => x.Id == id);
        return u == null ? null : u.Leases.SingleOrDefault(l => !l.IsCurrent);
    }
    public async Task<Lease?> Changed(long id)
    {
        var u = await db.Set<Unit>().AsNoTracking().Include(x => x.Leases).SingleOrDefaultAsync(x => x.Id == id);
        if (u == null || u.Leases.Count < 2)
        {
            return null;
        }
        u.Leases[0].IsCurrent = true;
        return u.Current();
    }
    public async Task<Lease?> Tracked(long id)
    {
        var u = await db.Set<Unit>().Include(x => x.Leases).SingleOrDefaultAsync(x => x.Id == id);
        return u == null ? null : u.Current();
    }
    public async Task<Lease?> TrackedFirst(long id)
    {
        Spec.Requires(!db.Tracks<Unit>(x => true) && !db.Tracks<Lease>(x => true));
        var u = await db.Set<Unit>().Include(x => x.Leases).SingleOrDefaultAsync(x => x.Id == id);
        return u == null ? null : u.Current();
    }
}");
            var wrong = new System.Collections.Generic.List<string>();
            foreach (var ok in new[] { "Unit.OneCurrent", "Unit.Current", "Store.CurrentOf", "Store.Direct", "Store.OnFloor", "Store.ById", "Store.TrackedFirst", "Store.Main" })
            {
                if (r.Errors(ok).Length != 0)
                {
                    wrong.Add(r.Explain(ok));
                }
            }
            // (no key says it; the program changed a row since; a context that may have tracked the rows, as the
            // program left them)
            foreach (var bad in new[] { "Past", "Changed", "Tracked" })
            {
                if (!r.Errors("Store." + bad).SequenceEqual(new[] { "CSV1001" }))
                {
                    wrong.Add(bad + ": " + r.Explain("Store." + bad));
                }
            }
            Assert.True(wrong.Count == 0, string.Join("\n", wrong));
        }

        [Fact]
        public void AnAlternateKey_OfAnInternalProperty_OfAReferencedProject()
        {
            // #137, AD: a key column the entity's project keeps internal, which the program's assembly may read
            var r = VerifyEfWithProjects(@"public sealed class Db(DbContextOptions<Db> options) : DbContext(options)
{
    protected override void OnModelCreating(ModelBuilder b)
    {
        b.Entity<Crate>().HasKey(x => x.RowId);
        b.Entity<Crate>().Property(x => x.ExternalId).HasConversion(i => i.Value, v => new CrateId(v));
        b.Entity<Crate>().HasAlternateKey(""ExternalId"");
        b.Entity<Pallet>().Property(x => x.ExternalId).HasConversion(i => i.Value, v => new CrateId(v));
        b.Entity<Pallet>().HasAlternateKey(""ExternalId"");
    }
}
public sealed class Store(Db db)
{
    public async Task<Crate?> CrateOf(CrateId id, CancellationToken ct) => await db.Set<Crate>().SingleOrDefaultAsync(c => c.ExternalId == id, ct);
    public async Task<Pallet?> PalletOf(CrateId id, CancellationToken ct) => await db.Set<Pallet>().SingleOrDefaultAsync(c => c.ExternalId == id, ct);
    public async Task<Crate?> Labelled(string label, CancellationToken ct) => await db.Set<Crate>().SingleOrDefaultAsync(c => c.Label == label, ct);
}",
                new Project("Domain", @"[assembly: System.Runtime.CompilerServices.InternalsVisibleTo(""App"")]
public readonly record struct CrateId(Guid Value);
public sealed class Crate
{
    public long RowId { get; private set; }
    public CrateId Id => ExternalId;
    internal CrateId ExternalId { get; private set; }
    public string Label { get; private set; } = """";
}
public sealed class Pallet
{
    public long Id { get; private set; }
    public CrateId ExternalId { get; private set; }
}", new string[0], Ef: false));
            Assert.True(r.Errors("Store.CrateOf").Length == 0, r.Explain("Store.CrateOf"));
            Assert.True(r.Errors("Store.PalletOf").Length == 0, r.Explain("Store.PalletOf"));
            Assert.Equal(new[] { "CSV1001" }, r.Errors("Store.Labelled"));
        }

        [Fact]
        public void AnOrderByTheKey_IsKeptAcrossASelect()
        {
            // #130: a Select maps the rows one to one, in their order
            var r = VerifyEf(@"public sealed class Charge
{
    public long Id { get; set; }
    public long AccountId { get; set; }
    public DateTime? Collected { get; set; }
}
public sealed class Db(DbContextOptions<Db> options) : DbContext(options)
{
    protected override void OnModelCreating(ModelBuilder b) => b.Entity<Charge>();
}
public sealed class Store(Db db)
{
    public async Task<DateTime?> LastCollected(long account) =>
        (await db.Set<Charge>().AsNoTracking()
            .Where(c => c.AccountId == account)
            .OrderByDescending(c => c.Id)
            .Select(c => new { c.Collected })
            .FirstOrDefaultAsync())?.Collected;
    public async Task<DateTime?> LastCollectedMember(long account) =>
        await db.Set<Charge>().AsNoTracking()
            .Where(c => c.AccountId == account)
            .OrderByDescending(c => c.Id)
            .Select(c => c.Collected)
            .FirstOrDefaultAsync();
    public async Task<DateTime?> LastCollectedByDate(long account) =>
        (await db.Set<Charge>().AsNoTracking()
            .Where(c => c.AccountId == account)
            .OrderByDescending(c => c.Collected)
            .Select(c => new { c.Collected })
            .FirstOrDefaultAsync())?.Collected;
    public async Task<DateTime?> OrderedAfter(long account) =>
        await db.Set<Charge>().AsNoTracking()
            .Where(c => c.AccountId == account)
            .Select(c => new { c.Id, c.Collected })
            .OrderByDescending(c => c.Id)
            .Select(c => c.Collected)
            .FirstOrDefaultAsync();
    public async Task<DateTime?> OrderedAfterByDate(long account) =>
        await db.Set<Charge>().AsNoTracking()
            .Where(c => c.AccountId == account)
            .Select(c => new { c.Id, c.Collected })
            .OrderByDescending(c => c.Collected)
            .Select(c => c.Collected)
            .FirstOrDefaultAsync();
    public async Task<DateTime?> OrderedThenDistinct(long account) =>
        await db.Set<Charge>().AsNoTracking()
            .Where(c => c.AccountId == account)
            .OrderByDescending(c => c.Id)
            .Select(c => c.Collected)
            .Distinct()
            .FirstOrDefaultAsync();
    public async Task<long> DistinctOfOneValue(long account) =>
        await db.Set<Charge>().AsNoTracking()
            .Where(c => c.AccountId == account)
            .OrderByDescending(c => c.Id)
            .Select(c => c.AccountId)
            .Distinct()
            .FirstOrDefaultAsync();
}");
            // (an order by a projection's member is by the column it is)
            // (and the distinct values of rows that all have one are at most that one: its first is no choice)
            foreach (var ok in new[] { "LastCollected", "LastCollectedMember", "OrderedAfter", "DistinctOfOneValue" })
            {
                Assert.True(r.Errors("Store." + ok).Length == 0, ok + ": " + r.Explain("Store." + ok));
            }
            // (a column that isn't unique, the row's or a projection's; an order Distinct doesn't keep)
            foreach (var bad in new[] { "LastCollectedByDate", "OrderedAfterByDate", "OrderedThenDistinct" })
            {
                Assert.True(r.Errors("Store." + bad).SequenceEqual(new[] { "CSV1031" }), bad + ": " + r.Explain("Store." + bad));
            }
        }

        [Fact]
        public void AddAsyncOfANewRow_IsAsAdd()
        {
            // #130: the row made before the await is no one else's while it runs
            var r = VerifyEf(@"public sealed class Charge
{
    public long Id { get; set; }
    public long AccountId { get; set; }
}
public sealed class Db(DbContextOptions<Db> options) : DbContext(options)
{
    protected override void OnModelCreating(ModelBuilder b) => b.Entity<Charge>();
}
public sealed class Store(Db db)
{
    public void AddCharge()
    {
        db.Set<Charge>().Add(new Charge { AccountId = 1 });
        db.SaveChanges();
    }
    public async Task AddChargeAsync()
    {
        await db.Set<Charge>().AddAsync(new Charge { AccountId = 1 });
        await db.SaveChangesAsync();
    }
    public async Task AddKeyedAsync(long id)
    {
        await db.Set<Charge>().AddAsync(new Charge { Id = id, AccountId = 1 });
        await db.SaveChangesAsync();
    }
}");
            foreach (var ok in new[] { "AddCharge", "AddChargeAsync" })
            {
                Assert.True(r.Errors("Store." + ok).Length == 0, ok + ": " + r.Explain("Store." + ok));
            }
            // (a key given: another the context tracks may have it)
            Assert.True(r.Errors("Store.AddKeyedAsync").SequenceEqual(new[] { "CSV1033" }), r.Explain("Store.AddKeyedAsync"));
        }

        [Fact]
        public void AnEntrysValues_AreRead()
        {
            // #130: Entry(o).Property(x => x.P).CurrentValue is o.P; OriginalValue, a value of its type; neither writes anything
            var r = VerifyEf(@"public sealed class Invoice
{
    public long Id { get; set; }
    public Guid ExternalId { get; set; }
    public string Note { get; set; } = """";
}
public sealed class Db(DbContextOptions<Db> options) : DbContext(options)
{
    protected override void OnModelCreating(ModelBuilder b) => b.Entity<Invoice>().HasAlternateKey(x => x.ExternalId);
}
public sealed record Held(Invoice Invoice, string OriginalNote);
public sealed class Store(Db db)
{
    public async Task<Held?> HeldInvoice(Guid invoice) =>
        (await HeldAsync(db.Set<Invoice>().Where(i => i.ExternalId == invoice))).SingleOrDefault();
    private async Task<List<Held>> HeldAsync(IQueryable<Invoice> query)
    {
        var held = new List<Held>();
        foreach (var invoice in await query.OrderBy(i => i.Id).ToListAsync())
        {
            held.Add(new Held(invoice, db.Entry(invoice).Property(i => i.Note).OriginalValue));
        }
        return held;
    }
    public void Current(Invoice invoice)
    {
        var note = db.Entry(invoice).Property(i => i.Note).CurrentValue;
        Spec.Assert(note == invoice.Note);
    }
    public void Original(Invoice invoice)
    {
        var note = db.Entry(invoice).Property(i => i.Note).OriginalValue;
        Spec.Assert(note == invoice.Note);
    }
    public void SetCurrent(Invoice invoice)
    {
        db.Entry(invoice).Property(i => i.Note).CurrentValue = ""x"";
        Spec.Assert(invoice.Note == ""x"");
    }
}");
            foreach (var ok in new[] { "HeldInvoice", "HeldAsync", "Current", "SetCurrent" })
            {
                Assert.True(r.Errors("Store." + ok).Length == 0, ok + ": " + r.Explain("Store." + ok));
            }
            // (the original value isn't the current one)
            Assert.NotEmpty(r.Errors("Store.Original"));
        }

        [Fact]
        public void AConvertedRecordColumn_UnderAFilteredUniqueIndex()
        {
            // (PR #131: a column stored by a converter compares by its stored value, as a scalar's does)
            var r = VerifyEf(@"public sealed record Ref
{
    private Ref(string value) => Value = value;
    public string Value { get; }
    public static Ref Parse(string value) => new(value);
}
public sealed class Holder
{
    public long Id { get; set; }
    public Tag? Tag { get; set; }
}
public sealed class Tag
{
    public long Id { get; set; }
    public Ref? Code { get; set; }
    public Ref? Group { get; set; }
}
public class Login
{
    public long Id { get; set; }
    public Holder Holder { get; set; } = null!;
}
public sealed class Db(DbContextOptions<Db> options) : DbContext(options)
{
    protected override void OnModelCreating(ModelBuilder b)
    {
        b.Entity<Login>();
        b.Entity<Holder>().HasOne<Login>().WithOne(l => l.Holder).HasForeignKey<Holder>(""LoginId"");
        b.Entity<Tag>().HasOne<Holder>().WithOne(h => h.Tag).HasForeignKey<Tag>(""HolderId"");
        b.Entity<Tag>().Property(x => x.Code).HasConversion(r => r!.Value, v => Ref.Parse(v));
        b.Entity<Tag>().Property(x => x.Group).HasConversion(r => r!.Value, v => Ref.Parse(v));
        b.Entity<Tag>().HasIndex(x => x.Code).IsUnique().HasFilter(""[Code] IS NOT NULL"");
    }
}
public sealed class Store(Db db)
{
    public async Task<Login?> LoginOfTag(Ref code) =>
        await db.Set<Login>().Where(l => l.Holder.Tag!.Code == code).SingleOrDefaultAsync();
    public async Task<Tag?> TagOfCode(Ref code) =>
        await db.Set<Tag>().Where(t => t.Code == code).SingleOrDefaultAsync();
    public async Task<Tag?> TagOfMaybeCode(Ref? code) =>
        await db.Set<Tag>().Where(t => t.Code == code).SingleOrDefaultAsync();
    public async Task<Tag?> TagOfGroup(Ref group) =>
        await db.Set<Tag>().Where(t => t.Group == group).SingleOrDefaultAsync();
}");
            foreach (var ok in new[] { "LoginOfTag", "TagOfCode" })
            {
                Assert.True(r.Errors("Store." + ok).Length == 0, ok + ": " + r.Explain("Store." + ok));
            }
            // (a value that may be null; a converted column no index makes unique)
            foreach (var bad in new[] { "TagOfMaybeCode", "TagOfGroup" })
            {
                Assert.True(r.Errors("Store." + bad).SequenceEqual(new[] { "CSV1001" }), bad + ": " + r.Explain("Store." + bad));
            }
        }

        [Fact]
        public void AOneToOne_ByConvention()
        {
            // (EF pairs two reference navigations to each other into a one-to-one)
            var r = VerifyEf(@"public sealed class User
{
    public long Id { get; set; }
    public Profile? Profile { get; set; }
}
public sealed class Profile
{
    public long Id { get; set; }
    public long UserId { get; set; }
    public User User { get; set; } = null!;
    public string Handle { get; set; } = """";
    public string Name { get; set; } = """";
}
public sealed class Db(DbContextOptions<Db> options) : DbContext(options)
{
    protected override void OnModelCreating(ModelBuilder b)
    {
        b.Entity<User>();
        b.Entity<Profile>().HasIndex(x => x.Handle).IsUnique();
    }
}
public sealed class Store(Db db)
{
    public async Task<User?> ByHandle(string handle) =>
        await db.Set<User>().Where(u => u.Profile!.Handle == handle).SingleOrDefaultAsync();
    public async Task<User?> ByName(string name) =>
        await db.Set<User>().Where(u => u.Profile!.Name == name).SingleOrDefaultAsync();
}");
            Assert.True(r.Errors("Store.ByHandle").Length == 0, r.Explain("Store.ByHandle"));
            Assert.True(r.Errors("Store.ByName").SequenceEqual(new[] { "CSV1001" }), r.Explain("Store.ByName"));
        }

        [Fact]
        public void AShadowColumn_ThatIsOnlyAValue_MayBeSet()
        {
            var r = VerifyEf(@"public sealed class Parcel
{
    public long Id { get; set; }
    public Guid ExternalId { get; set; }
    public string Note { get; set; } = """";
}
public sealed class Slip { public long Id { get; set; } }
public sealed class Db(DbContextOptions<Db> options) : DbContext(options)
{
    protected override void OnModelCreating(ModelBuilder b)
    {
        b.Entity<Parcel>().Property<DateTime?>(""Updated"").IsConcurrencyToken();
        b.Entity<Parcel>().Property<string>(""Label"").IsRequired();
        b.Entity<Parcel>().Property<string>(""Code"");
        b.Entity<Parcel>().HasIndex(""Code"").IsUnique();
        b.Entity<Slip>().Property<long>(""ParcelId"");
        b.Entity<Slip>().HasOne<Parcel>().WithMany().HasForeignKey(""ParcelId"");
    }
}
public static class Columns
{
    public static Microsoft.EntityFrameworkCore.ChangeTracking.PropertyEntry<T, DateTime?> Updated<T>(this Microsoft.EntityFrameworkCore.ChangeTracking.EntityEntry<T> row)
        where T : class => row.Property<DateTime?>(""Updated"");
}
public sealed class Store(Db db)
{
    public void Stamp(Parcel p, DateTime now)
    {
        var note = p.Note;
        db.Entry(p).Updated().CurrentValue = now;
        Spec.Assert(p.Note == note);
    }
    public void Unstamp(Parcel p) { db.Entry(p).Property<DateTime?>(""Updated"").CurrentValue = null; }
    public void StampedIs(Parcel p, DateTime now)
    {
        db.Entry(p).Updated().CurrentValue = now;
        var read = db.Entry(p).Updated().CurrentValue;
        Spec.Assert(read == null);
    }
    public void StaysUnchanged(Parcel p, DateTime now)
    {
        Spec.Requires(db.Entry(p).State == EntityState.Unchanged);
        db.Entry(p).Updated().CurrentValue = now;
        Spec.Assert(db.Entry(p).State == EntityState.Unchanged);
    }
    public void NoLabel(Parcel p, string? label) { db.Entry(p).Property<string>(""Label"").CurrentValue = label!; }
    public void Indexed(Parcel p) { db.Entry(p).Property<string>(""Code"").CurrentValue = ""a""; }
    public void Linked(Slip s) { db.Entry(s).Property<long>(""ParcelId"").CurrentValue = 1; }
}");
            foreach (var ok in new[] { "Store.Stamp", "Store.Unstamp" })
            {
                Assert.True(r.Errors(ok).Length == 0, r.Explain(ok));
            }
            Assert.Equal(new[] { "CSV1004" }, r.Errors("Store.StampedIs"));
            Assert.Equal(new[] { "CSV1004" }, r.Errors("Store.StaysUnchanged"));
            Assert.Equal(new[] { "CSV1014" }, r.Errors("Store.NoLabel"));
            // (a column of a key, an index or a foreign key identifies or links rows: not only a value)
            Assert.Equal(new[] { "CSV1902" }, r.Errors("Store.Indexed"));
            Assert.Equal(new[] { "CSV1902" }, r.Errors("Store.Linked"));
        }

        [Fact]
        public void AnEntry_IsAValue()
        {
            // (PR #131: an entry in a local, a column by its name, a shadow one, and a method a Select calls that reads one)
            var r = VerifyEf(@"public sealed class Invoice
{
    public long Id { get; set; }
    public Guid ExternalId { get; set; }
    public string Note { get; set; } = """";
}
public sealed class Db(DbContextOptions<Db> options) : DbContext(options)
{
    protected override void OnModelCreating(ModelBuilder b)
    {
        b.Entity<Invoice>().HasAlternateKey(x => x.ExternalId);
        b.Entity<Invoice>().Property<DateTime>(""Created"");
    }
}
public sealed record Stamped(Invoice Invoice, DateTime Created);
public static class Columns
{
    internal const string CreatedName = ""Created"";
    public static Microsoft.EntityFrameworkCore.ChangeTracking.PropertyEntry<T, DateTime> Created<T>(this Microsoft.EntityFrameworkCore.ChangeTracking.EntityEntry<T> row)
        where T : class => row.Property<DateTime>(CreatedName);
    public static Microsoft.EntityFrameworkCore.ChangeTracking.PropertyEntry<Invoice, string> Note(this Microsoft.EntityFrameworkCore.ChangeTracking.EntityEntry<Invoice> row) =>
        row.Property(i => i.Note);
}
public sealed class Store(Db db)
{
    public async Task<Stamped?> StampedInvoice(Guid invoice) =>
        (await StampedAsync(db.Set<Invoice>().Where(i => i.ExternalId == invoice))).SingleOrDefault();
    private async Task<List<Stamped>> StampedAsync(IQueryable<Invoice> query) =>
        (await query.OrderBy(i => i.Id).ToListAsync()).Select(Stamp).ToList();
    private Stamped Stamp(Invoice invoice)
    {
        var entry = db.Entry(invoice);
        return new Stamped(invoice, entry.Property<DateTime>(""Created"").CurrentValue);
    }
    public DateTime CreatedOf(Invoice invoice) => db.Entry(invoice).Property<DateTime>(""Created"").CurrentValue;
    public string NoteOf(Invoice invoice)
    {
        var entry = db.Entry(invoice);
        var note = entry.Property(i => i.Note);
        Spec.Assert(note.CurrentValue == invoice.Note);
        Spec.Assert(entry.Property<string>(""Note"").CurrentValue == invoice.Note);
        return note.CurrentValue;
    }
    public void Missing(Invoice invoice)
    {
        var at = db.Entry(invoice).Property<DateTime>(""Missing"").CurrentValue;
    }
    public void Handed(Invoice invoice) => Keep(db.Entry(invoice));
    private static void Keep(object o) { }
    public DateTime CreatedBy(Invoice invoice) => db.Entry(invoice).Created().CurrentValue;
    public string NoteBy(Invoice invoice)
    {
        var note = db.Entry(invoice).Note().CurrentValue;
        Spec.Assert(note == invoice.Note);
        return note;
    }
    public void Original(Invoice invoice)
    {
        var entry = db.Entry(invoice);
        Spec.Assert(entry.Property(i => i.Note).OriginalValue == invoice.Note);
    }
    public List<string> OfMaybe(List<Invoice?> invoices) =>
        invoices.Select(i => db.Entry(i!).Property(x => x.Note).OriginalValue).ToList();
}");
            foreach (var ok in new[] { "StampedInvoice", "StampedAsync", "Stamp", "CreatedOf", "NoteOf" })
            {
                Assert.True(r.Errors("Store." + ok).Length == 0, ok + ": " + r.Explain("Store." + ok));
            }
            // (a column the model hasn't)
            Assert.Contains(r["Store.Missing"].Diagnostics, d => d.Id == "CSV1902");
            // (an entry is a value: handed on, returned by the program's own methods, a generic extension's among them, #132)
            foreach (var ok in new[] { "Handed", "CreatedBy", "NoteBy" })
            {
                Assert.True(r.Errors("Store." + ok).Length == 0, ok + ": " + r.Explain("Store." + ok));
            }
            Assert.True(r.Errors("Columns.Created").Length == 0, r.Explain("Columns.Created"));
            Assert.DoesNotContain(r.Diagnostics, d => d.Id == "CSV1902" && d.Message.Contains("Columns."));
            // (the original value isn't the current one; an entry of what may be null throws)
            Assert.NotEmpty(r.Errors("Store.Original"));
            Assert.Contains(r.Diagnostics, d => d.Id == "CSV1013" && d.Message.Contains("db.Entry(i!)"));
        }

        [Fact]
        public void TheModelEfBuilds_HelpersOfQueries_AndEntriesAsValues()
        {
            // (#132: the model is EF's own, of configuration classes, a base one's constants and a renamed column; a
            // helper with a second query proves its result's count itself; an entry goes through the program's methods;
            // rows mapped through one-to-one navigations keep distinct keys)
            var r = VerifyEf(@"using System.Linq.Expressions;
using Microsoft.EntityFrameworkCore.ChangeTracking;
using Microsoft.EntityFrameworkCore.Metadata.Builders;
public sealed record Ref
{
    private Ref(string value) => Value = value;

    public string Value { get; }

    public static Ref Parse(string? value) => new(Text.Required(value));
}

public static class Text
{
    public static string Required(string? value) => value ?? throw new ArgumentException(""required"");
}

public sealed class Login
{
    public long Id { get; set; }

    public Guid ExternalId { get; set; }

    public Holder Holder { get; set; } = null!;
}

public sealed class Holder
{
    public long RowId { get; set; }

    public Tag? Tag { get; private set; }

    public Profile? Profile { get; private set; }
}

public sealed class Tag
{
    public long RowId { get; set; }

    public Ref? Code { get; set; }
}

public sealed class Profile
{
    public long RowId { get; set; }

    public Ref? Client { get; set; }

    public List<Account> Accounts { get; } = [];
}

public sealed class Account
{
    public long RowId { get; set; }

    public Guid ExternalId { get; set; }

    public Profile? Client { get; internal set; }
}

/// <summary>The shadow columns every row has, read by name.</summary>
public static class Columns
{
    internal const string CreatedName = ""Created"";

    public static PropertyEntry<T, DateTime> Created<T>(this EntityEntry<T> row)
        where T : class =>
        row.Property<DateTime>(CreatedName);
}

/// <summary>A base configuration: the key named by an expression, shadow bookkeeping columns and a soft-delete filter.</summary>
public abstract class RowConfiguration<T> : IEntityTypeConfiguration<T>
    where T : class
{
    protected abstract Expression<Func<T, long>> Key { get; }

    public virtual void Configure(EntityTypeBuilder<T> builder)
    {
        builder.Property(Key).HasColumnName(""Id"");
        builder.HasKey(((MemberExpression)Key.Body).Member.Name);
        builder.Property<DateTime>(Columns.CreatedName);
        builder.Property<bool>(""IsDeleted"");
        builder.HasQueryFilter(x => !EF.Property<bool>(x, ""IsDeleted""));
    }
}

internal sealed class LoginConfiguration : IEntityTypeConfiguration<Login>
{
    public void Configure(EntityTypeBuilder<Login> builder)
    {
        builder.Navigation(l => l.Holder).AutoInclude();
    }
}

internal sealed class HolderConfiguration : RowConfiguration<Holder>
{
    protected override Expression<Func<Holder, long>> Key => x => x.RowId;

    public override void Configure(EntityTypeBuilder<Holder> builder)
    {
        base.Configure(builder);
        builder.HasOne<Login>().WithOne(l => l.Holder).HasForeignKey<Holder>(""LoginId"");
        builder.HasOne(h => h.Tag).WithOne().HasForeignKey<Tag>(""HolderId"");
        builder.HasOne(h => h.Profile).WithOne().HasForeignKey<Profile>(""HolderId"");
    }
}

internal sealed class TagConfiguration : RowConfiguration<Tag>
{
    protected override Expression<Func<Tag, long>> Key => x => x.RowId;

    public override void Configure(EntityTypeBuilder<Tag> builder)
    {
        base.Configure(builder);
        builder.Property<long>(""HolderId"");
        builder.HasIndex(""HolderId"").IsUnique();
        builder.Property(x => x.Code)
            .HasColumnName(""CodeId"")
            .HasMaxLength(128)
            .HasConversion(r => r!.Value, v => Ref.Parse(v));
        builder.HasIndex(x => x.Code).IsUnique().HasFilter(""[CodeId] IS NOT NULL"");
    }
}

internal sealed class ProfileConfiguration : RowConfiguration<Profile>
{
    protected override Expression<Func<Profile, long>> Key => x => x.RowId;

    public override void Configure(EntityTypeBuilder<Profile> builder)
    {
        base.Configure(builder);
        builder.Property<long>(""HolderId"");
        builder.HasMany(p => p.Accounts).WithOne(a => a.Client).HasForeignKey(""ProfileId"").IsRequired();
        builder.HasIndex(""HolderId"").IsUnique().HasFilter(""[IsDeleted] = 0"");
        builder.Property(x => x.Client).HasConversion(r => r!.Value, v => Ref.Parse(v));
    }
}

internal sealed class AccountConfiguration : RowConfiguration<Account>
{
    protected override Expression<Func<Account, long>> Key => x => x.RowId;

    public override void Configure(EntityTypeBuilder<Account> builder)
    {
        base.Configure(builder);
        builder.HasAlternateKey(x => x.ExternalId);
    }
}

public sealed class Db(DbContextOptions<Db> options) : DbContext(options)
{
    protected override void OnModelCreating(ModelBuilder b)
    {
        b.ApplyConfigurationsFromAssembly(typeof(Db).Assembly);
        b.Entity<Slot>().HasIndex(x => x.Name).IsUnique().HasFilter(""[Spare] = 0"");
    }
}

public sealed class Slot
{
    public long Id { get; set; }

    public string Name { get; set; } = """";

    public bool Spare { get; set; }
}

public sealed record HeldClient(long Row, long LoginId, Guid Client, DateTime Created, Profile Profile);

public sealed record HeldAccount(long Row, Account Account, HeldClient Client);

public sealed class Store(Db db)
{
    // A. The login of a tag's unique code, through two one-to-one navigations, as configured above.
    public async Task<Login?> LoginOfTag(Ref code) =>
        await db.Set<Login>().Where(l => l.Holder.Tag!.Code == code).SingleOrDefaultAsync();

    // B. An account by its alternate key, through a helper that pairs each account with its client.
    public async Task<HeldAccount?> AccountOf(Guid account) =>
        (await HeldAsync(db.Set<Account>().Where(a => a.ExternalId == account))).SingleOrDefault();

    private IQueryable<ClientOfLogin> Clients() =>
        db.Set<Login>()
            .Where(l => l.Holder.Profile != null)
            .Select(l => new ClientOfLogin { Profile = l.Holder.Profile!, LoginId = l.Id });

    private sealed class ClientOfLogin
    {
        public required Profile Profile { get; init; }

        public required long LoginId { get; init; }
    }

    private async Task<IReadOnlyList<HeldAccount>> HeldAsync(IQueryable<Account> query)
    {
        var accounts = await query.Include(a => a.Client).OrderBy(a => a.RowId).ToListAsync();
        var clientRows = accounts.Where(a => a.Client is not null).Select(a => a.Client!.RowId).Distinct().ToList();
        var clients = (await Clients().Where(c => clientRows.Contains(c.Profile.RowId)).ToListAsync())
            .Select(c => Held(c.Profile, c.LoginId))
            .ToDictionary(c => c.Row);
        var held = new List<HeldAccount>();
        foreach (var account in accounts)
        {
            if (account.Client is { } client && clients.TryGetValue(client.RowId, out var heldClient))
            {
                held.Add(new HeldAccount(account.RowId, account, heldClient));
            }
        }

        return held;
    }

    // (an index unique only among the rows of a flag no query filter keeps)
    public async Task<Slot?> SlotOf(string name) =>
        await db.Set<Slot>().Where(s => s.Name == name).SingleOrDefaultAsync();

    // (with the query filters, a holder has one profile at most; ignoring them, a deleted one too)
    public async Task<Holder?> HolderOfProfile(long row) =>
        await db.Set<Holder>().Where(h => h.Profile!.RowId == row).SingleOrDefaultAsync();

    public async Task<Holder?> HolderOfProfileIgnoring(long row) =>
        await db.Set<Holder>().IgnoreQueryFilters().Where(h => h.Profile!.RowId == row).SingleOrDefaultAsync();

    // (a helper whose list other code can reach says nothing of its count)
    private List<Account> _kept = new();

    public async Task<Account?> KeptOf(Guid account) =>
        (await Kept(db.Set<Account>().Where(a => a.ExternalId == account))).SingleOrDefault();

    private async Task<IReadOnlyList<Account>> Kept(IQueryable<Account> query)
    {
        _kept = await query.ToListAsync();
        return _kept;
    }

    // (a helper that may add an account twice)
    public async Task<Account?> TwiceOf(Guid account) =>
        (await Twice(db.Set<Account>().Where(a => a.ExternalId == account))).SingleOrDefault();

    private async Task<List<Account>> Twice(IQueryable<Account> query)
    {
        var twice = new List<Account>();
        foreach (var a in await query.ToListAsync())
        {
            twice.Add(a);
            twice.Add(a);
        }

        return twice;
    }

    private HeldClient Held(Profile profile, long loginId)
    {
        var entry = db.Entry(profile);
        return new HeldClient(
            entry.Property(r => r.RowId).CurrentValue,
            loginId,
            Guid.Parse(profile.Client!.Value),
            entry.Created().CurrentValue,
            profile);
    }
}");
            Assert.DoesNotContain(r.Warnings, w => w.Contains("couldn't be built"));
            // (every check, not only the contracts the issue ran: the dictionary's distinct keys, what TryGetValue gives)
            foreach (var ok in new[] { "Store.LoginOfTag", "Store.AccountOf", "Store.HeldAsync", "Columns.Created", "Store.HolderOfProfile", "Store.Kept", "Store.Twice",
                                       "Db.OnModelCreating", "HolderConfiguration.get_Key", "RowConfiguration.Configure" })
            {
                Assert.True(r.Errors(ok).Length == 0, ok + ": " + r.Explain(ok));
            }
            // (every method is verified: the configuration's typeof and quoted lambdas, the loop over a list by its enumerator)
            Assert.DoesNotContain(r.Diagnostics, d => d.Id is "CSV1902" or "CSV1901");
            Assert.DoesNotContain(r.Diagnostics, d => d.Message.Contains("'Current'"));
            // (what the file does leave to chance, by a null-forgiving operator the verifier doesn't take on trust: a
            // nullable column dereferenced, reported as that and not as the argument it is part of; a navigation left null)
            Assert.True(r.Errors("Store.Held").SequenceEqual(new[] { "CSV1013" }), r.Explain("Store.Held"));
            Assert.Contains(r.Diagnostics, d => d.Id == "CSV1013" && d.Message.Contains("'profile.Client' might be null"));
            Assert.Contains(r.Diagnostics, d => d.Id == "CSV1014" && d.Message.Contains("'Holder' is not nullable"));
            Assert.Equal(6, r.Diagnostics.Count(d => d.IsError));
            // (a soft-deleted profile's holder; a list other code reaches; two a row; an index filtered by another flag)
            foreach (var bad in new[] { "Store.HolderOfProfileIgnoring", "Store.KeptOf", "Store.TwiceOf", "Store.SlotOf" })
            {
                Assert.True(r.Errors(bad).SequenceEqual(new[] { "CSV1001" }), bad + ": " + r.Explain(bad));
            }
        }

        [Fact]
        public void ANavigationNotIncluded_IsNull_WhateverItsTypeSays()
        {
            // (a reference navigation of a type that isn't nullable: EF leaves it null where the query doesn't include
            // it. Read, it may be null (CSV1013); and nothing follows from its type saying otherwise: an assertion
            // that doesn't hold of the row is reported. v0.5.27 took the row's navigation for null and for not null at
            // once, and proved anything of such a row)
            var r = VerifyEf(@"
public sealed class Owner
{
    public int Id { get; set; }
    public string Name { get; set; } = """";
}
public sealed class Pet
{
    public int Id { get; set; }
    public int OwnerId { get; set; }
    public Owner Owner { get; set; } = null!;
    public int Weight { get; set; }
}
public sealed class Db(DbContextOptions<Db> options) : DbContext(options)
{
    public DbSet<Pet> Pets => Set<Pet>();
}
public static class Reads
{
    public static async Task NotSo(Db db, int id)
    {
        var pet = await db.Pets.AsNoTracking().FirstOrDefaultAsync(p => p.Id == id);
        if (pet == null) return;
        Spec.Assert(pet.Weight == 12345);
    }
    public static async Task<string> NotIncluded(Db db, int id)
    {
        var pet = await db.Pets.AsNoTracking().FirstOrDefaultAsync(p => p.Id == id);
        return pet == null ? """" : pet.Owner.Name;
    }
    public static async Task<string> Included(Db db, int id)
    {
        var pet = await db.Pets.AsNoTracking().Include(p => p.Owner).FirstOrDefaultAsync(p => p.Id == id);
        return pet == null ? """" : pet.Owner.Name;
    }
}");
            Assert.NotEmpty(r.Errors("Reads.NotSo"));
            Assert.True(r.Errors("Reads.NotIncluded").SequenceEqual(new[] { "CSV1013" }), r.Explain("Reads.NotIncluded"));
            Assert.True(r.Errors("Reads.Included").Length == 0, r.Explain("Reads.Included"));
        }

        [Fact]
        public void AValueObjectAColumnConvertsTo_IsNoEntity_AndASubqueryGivesOne()
        {
            // (a class a column converts to by a convention the sources' reading doesn't follow: no entity, by EF's
            // model. A correlated subquery that selects such a column gives an object of the class, or null: the
            // helper it is in is verified, and its caller's lookup by the alternate key is of one row at most)
            var source = @"using Microsoft.EntityFrameworkCore.Storage.ValueConversion;
public sealed record Reference
{
    private Reference(string value) => Value = value;
    public string Value { get; }
    public static Reference Parse(string value) => new Reference(value);
}
public sealed class ReferenceConverter : ValueConverter<Reference, string>
{
    public ReferenceConverter() : base(reference => reference.Value, value => Reference.Parse(value)) { }
}
public sealed class Shipment
{
    public long Id { get; set; }
    public Guid Code { get; set; }
    public Reference? Carrier { get; set; }
}
public sealed class Label
{
    public long Id { get; set; }
    public Shipment? Shipment { get; set; }
    public Reference? Carrier { get; set; }
}
public sealed class Db(DbContextOptions<Db> options) : DbContext(options)
{
    protected override void ConfigureConventions(ModelConfigurationBuilder configuration) =>
        configuration.Properties<Reference>().HaveConversion<ReferenceConverter>();

    protected override void OnModelCreating(ModelBuilder b)
    {
        b.Entity<Shipment>().HasAlternateKey(s => s.Code);
        b.Entity<Shipment>().Ignore(s => s.Carrier);
        b.Entity<Label>().HasOne(l => l.Shipment).WithOne().HasForeignKey<Label>(""ShipmentId"");
    }
}
public sealed class Store(Db db)
{
    public async Task<Shipment?> ByCode(Guid code) =>
        (await WithCarriers(db.Set<Shipment>().Where(s => s.Code == code))).SingleOrDefault();

    public async Task<Shipment?> Any() =>
        (await WithCarriers(db.Set<Shipment>().Where(s => s.Id > 0))).SingleOrDefault();

    private async Task<IReadOnlyList<Shipment>> WithCarriers(IQueryable<Shipment> query)
    {
        var rows = await query
            .Select(s => new
            {
                Shipment = s,
                Carrier = db.Set<Label>().Where(l => l.Shipment!.Id == s.Id).Select(l => l.Carrier).SingleOrDefault(),
            })
            .ToListAsync();
        foreach (var row in rows)
        {
            row.Shipment.Carrier = row.Carrier;
        }

        return rows.Select(row => row.Shipment).ToList();
    }
}";
            var r = VerifyEf(source);
            Assert.DoesNotContain(r.Diagnostics, d => d.Id == "CSV1902" && d.Message.Contains("WithCarriers"));
            Assert.True(r.Errors("Store.WithCarriers").Length == 0, r.Explain("Store.WithCarriers"));
            Assert.True(r.Errors("Store.ByCode").Length == 0, r.Explain("Store.ByCode"));
            Assert.True(r.Errors("Store.Any").SequenceEqual(new[] { "CSV1001" }), r.Explain("Store.Any"));
            // (--only the caller: the helper isn't selected, and is verified all the same for the fact the caller
            // assumes of it, so the caller is proved as the whole run proves it; the one that isn't still isn't)
            var only = VerifyEf(source, options => options.Only.Add("Store.ByCode"));
            Assert.True(only.Errors("Store.ByCode").Length == 0, only.Explain("Store.ByCode"));
            Assert.DoesNotContain(only.Diagnostics, d => d.Id == "CSV1902");
            only = VerifyEf(source, options => options.Only.Add("Store.Any"));
            Assert.True(only.Errors("Store.Any").SequenceEqual(new[] { "CSV1001" }), only.Explain("Store.Any"));
        }

        [Fact]
        public void KeysOfShadowColumns_AndThroughForeignKeys()
        {
            // (PR #133's review: a unique foreign key of a WithMany navigation; a composite unique index with a shadow
            // foreign key, fixed by the owner's key or by EF.Property; keys and columns named by constants, by EF's model)
            var r = VerifyEf(@"using System.Linq.Expressions;
using Microsoft.EntityFrameworkCore.Metadata.Builders;
public readonly record struct OwnerId(Guid Value);

public readonly record struct PaymentId
{
    public PaymentId(Guid value)
    {
        if (value == Guid.Empty)
        {
            throw new ArgumentException(""empty"", nameof(value));
        }

        Value = value;
    }

    public Guid Value { get; }
}

public sealed class Owner
{
    public long RowId { get; set; }

    public OwnerId Id { get; set; }
}

public sealed class Receipt
{
    public long RowId { get; set; }

    public string? Number { get; set; }
}

public sealed class Payment
{
    public long RowId { get; set; }

    public PaymentId ExternalId { get; set; }

    public Owner? Holder { get; private set; }

    public long? ReceiptRowId { get; set; }

    public Receipt? Receipt { get; private set; }

    public Guid? IdempotencyKey { get; set; }
}

public sealed class Order
{
    public long RowId { get; set; }

    public Guid? PlatformOrder { get; set; }

    public Payment? Payment { get; set; }
}

/// <summary>As before: the key named by an expression, a Guid ExternalId when the class has none, an alternate key on it, a soft-delete filter.</summary>
public abstract class RowConfiguration<T> : IEntityTypeConfiguration<T>
    where T : class
{
    protected abstract Expression<Func<T, long>> Key { get; }

    public virtual void Configure(EntityTypeBuilder<T> builder)
    {
        builder.Property(Key).HasColumnName(""Id"");
        builder.HasKey(((MemberExpression)Key.Body).Member.Name);
        if (typeof(T).GetProperty(""ExternalId"") is null)
        {
            builder.Property<Guid>(""ExternalId"");
        }

        builder.HasAlternateKey(""ExternalId"");
        builder.Property<bool>(""IsDeleted"");
        builder.HasQueryFilter(x => !EF.Property<bool>(x, ""IsDeleted""));
    }
}

internal sealed class OwnerConfiguration : IEntityTypeConfiguration<Owner>
{
    public void Configure(EntityTypeBuilder<Owner> builder)
    {
        builder.HasKey(o => o.RowId);
        builder.Property(o => o.Id).HasColumnName(""ExternalId"").HasConversion(id => id.Value, v => new OwnerId(v));
        builder.HasAlternateKey(o => o.Id);
    }
}

internal sealed class ReceiptConfiguration : RowConfiguration<Receipt>
{
    protected override Expression<Func<Receipt, long>> Key => x => x.RowId;

    public override void Configure(EntityTypeBuilder<Receipt> builder)
    {
        base.Configure(builder);
        builder.HasIndex(r => r.Number).IsUnique().HasFilter(""[Number] IS NOT NULL"");
    }
}

internal sealed class PaymentConfiguration : RowConfiguration<Payment>
{
    private const string Owner = ""OwnerId"";

    protected override Expression<Func<Payment, long>> Key => x => x.RowId;

    public override void Configure(EntityTypeBuilder<Payment> builder)
    {
        builder.Property(x => x.ExternalId).HasConversion(id => id.Value, v => new PaymentId(v));
        base.Configure(builder);
        builder.HasOne(x => x.Holder).WithMany().HasForeignKey(Owner).IsRequired();
        builder.Property(x => x.ReceiptRowId).HasColumnName(""ReceiptId"");
        builder.HasOne(x => x.Receipt).WithMany().HasForeignKey(x => x.ReceiptRowId);
        builder.HasIndex(Owner, nameof(Payment.IdempotencyKey)).IsUnique().HasFilter(""[IdempotencyKey] IS NOT NULL AND [IsDeleted] = 0"");
        builder.HasIndex(x => x.ReceiptRowId).IsUnique().HasFilter(""[ReceiptId] IS NOT NULL"");
    }
}

internal sealed class OrderConfiguration : RowConfiguration<Order>
{
    protected override Expression<Func<Order, long>> Key => x => x.RowId;

    public override void Configure(EntityTypeBuilder<Order> builder)
    {
        base.Configure(builder);
        builder.HasOne(x => x.Payment).WithOne().HasForeignKey<Order>(""PaymentId"");
    }
}

public sealed class Db(DbContextOptions<Db> options) : DbContext(options)
{
    protected override void OnModelCreating(ModelBuilder b) => b.ApplyConfigurationsFromAssembly(typeof(Db).Assembly);
}

public sealed class Store(Db db)
{
    // C1. A payment by its receipt's unique number: the receipt is unique, and so is its payment (the filtered index on ReceiptRowId).
    public async Task<Payment?> ByReceipt(string number) =>
        await db.Set<Payment>().Where(p => p.Receipt!.Number == number).SingleOrDefaultAsync();

    // C2. A payment by its owner's alternate key and its idempotency key: (OwnerId, IdempotencyKey) is unique among live rows.
    public async Task<Payment?> ByIdempotencyKey(OwnerId owner, Guid key) =>
        await db.Set<Payment>().Where(p => p.Holder!.Id == owner && p.IdempotencyKey == key).SingleOrDefaultAsync();

    // C2'. The same, by the foreign key itself.
    public async Task<Payment?> ByIdempotencyKeyRow(long owner, Guid key) =>
        await db.Set<Payment>().Where(p => EF.Property<long>(p, ""OwnerId"") == owner && p.IdempotencyKey == key).SingleOrDefaultAsync();

    // C3. A payment by its converted ExternalId, the alternate key the base declares by name.
    public async Task<Payment?> ById(PaymentId id) =>
        await db.Set<Payment>().Where(p => p.ExternalId == id).SingleOrDefaultAsync();

    // C3'. C3 through a helper that sets each row's order from a correlated subquery.
    public async Task<Payment?> ByIdWithOrder(PaymentId id) =>
        (await WithOrders(db.Set<Payment>().Include(p => p.Holder).Where(p => p.ExternalId == id))).SingleOrDefault();

    // negatives
    public async Task<Payment?> N1(OwnerId owner) =>
        await db.Set<Payment>().Where(p => p.Holder!.Id == owner).SingleOrDefaultAsync();

    public async Task<Payment?> N2(Guid key) =>
        await db.Set<Payment>().Where(p => p.IdempotencyKey == key).SingleOrDefaultAsync();

    public async Task<Payment?> N3(OwnerId owner, Guid key) =>
        await db.Set<Payment>().IgnoreQueryFilters().Where(p => p.Holder!.Id == owner && p.IdempotencyKey == key).SingleOrDefaultAsync();

    public async Task<Payment?> N4(string? number) =>
        await db.Set<Payment>().Where(p => p.Receipt!.Number == number).SingleOrDefaultAsync();

    public async Task<Payment?> N5(OwnerId owner, Guid? key) =>
        await db.Set<Payment>().Where(p => p.Holder!.Id == owner && p.IdempotencyKey == key).SingleOrDefaultAsync();

    public async Task<Order?> N6(PaymentId id) =>
        await db.Set<Order>().IgnoreQueryFilters().Where(o => o.Payment!.ExternalId == id).SingleOrDefaultAsync();

    // positives beside them
    public async Task<Order?> P1(PaymentId id) =>
        await db.Set<Order>().Where(o => o.Payment!.ExternalId == id).SingleOrDefaultAsync();

    public async Task<Payment?> P2(long receipt) =>
        await db.Set<Payment>().Where(p => p.Receipt!.RowId == receipt).SingleOrDefaultAsync();

    private async Task<IReadOnlyList<Payment>> WithOrders(IQueryable<Payment> query)
    {
        var rows = await query
            .Select(p => new
            {
                Payment = p,
                Order = db.Set<Order>().Where(o => o.Payment!.RowId == p.RowId).Select(o => o.PlatformOrder).SingleOrDefault(),
            })
            .ToListAsync();
        foreach (var row in rows)
        {
            row.Payment.IdempotencyKey = row.Order;
        }

        return rows.Select(r => r.Payment).ToList();
    }
}");
            Assert.DoesNotContain(r.Warnings, w => w.Contains("couldn't be built"));
            Assert.DoesNotContain(r.Diagnostics, d => d.Id is "CSV1902" or "CSV1901");
            foreach (var ok in new[] { "ByReceipt", "ByIdempotencyKey", "ByIdempotencyKeyRow", "ById", "ByIdWithOrder", "WithOrders", "N6", "P1", "P2" })
            {
                Assert.True(r.Errors("Store." + ok).Length == 0, ok + ": " + r.Explain("Store." + ok));
            }
            // (an owner has many payments; an idempotency key alone is none; the composite index is one among live rows
            // only; a value that may be null; a nullable key compared to a nullable value)
            foreach (var bad in new[] { "N1", "N2", "N3", "N4", "N5" })
            {
                Assert.True(r.Errors("Store." + bad).SequenceEqual(new[] { "CSV1001" }), bad + ": " + r.Explain("Store." + bad));
            }
            Assert.Equal(5, r.Diagnostics.Count(d => d.IsError));
        }

        [Fact]
        public void AnEntityOnlyEfsModelHas_IsOne()
        {
            // (PR #133's review: Login is declared only as the other side of a HasOne<Login>())
            var r = VerifyEf(@"public sealed class Login
{
    public long Id { get; set; }
    public Holder? Holder { get; set; }
}
public sealed class Holder
{
    public long Id { get; set; }
    public string Code { get; set; } = """";
    public string Name { get; set; } = """";
}
public sealed class Db(DbContextOptions<Db> options) : DbContext(options)
{
    protected override void OnModelCreating(ModelBuilder b)
    {
        b.Entity<Holder>().HasOne<Login>().WithOne(l => l.Holder).HasForeignKey<Holder>(""LoginId"");
        b.Entity<Holder>().HasIndex(h => h.Code).IsUnique();
    }
}
public sealed class Store(Db db)
{
    public async Task<Login?> ByCode(string code) =>
        await db.Set<Login>().Where(l => l.Holder!.Code == code).SingleOrDefaultAsync();
    public async Task<Login?> ByName(string name) =>
        await db.Set<Login>().Where(l => l.Holder!.Name == name).SingleOrDefaultAsync();
}");
            Assert.DoesNotContain(r.Diagnostics, d => d.Id == "CSV1902");
            Assert.True(r.Errors("Store.ByCode").Length == 0, r.Explain("Store.ByCode"));
            Assert.True(r.Errors("Store.ByName").SequenceEqual(new[] { "CSV1001" }), r.Explain("Store.ByName"));
        }

        [Fact]
        public void ALibrarysOwnEntity_IsOneByEfsModel()
        {
            // (a library's own class that EF's model has as an entity, Identity's IdentityUser<long> and IdentityRole<long>
            // through the context's sets: its columns, its key and its unique index are the model's)
            var r = VerifyEf(@"using Microsoft.AspNetCore.Identity;
using Microsoft.AspNetCore.Identity.EntityFrameworkCore;
public sealed class Db(DbContextOptions<Db> options) : IdentityDbContext<IdentityUser<long>, IdentityRole<long>, long>(options)
{
}
public sealed class Store(Db db)
{
    public async Task<IdentityUser<long>?> ById(long id) => await db.Users.Where(u => u.Id == id).SingleOrDefaultAsync();
    public async Task<IdentityUser<long>?> ByNormalizedName(string name) => await db.Users.Where(u => u.NormalizedUserName == name).SingleOrDefaultAsync();
    public async Task<IdentityRole<long>?> RoleByNormalizedName(string name) => await db.Roles.AsNoTracking().Where(x => x.NormalizedName == name).SingleOrDefaultAsync();
    public async Task<IdentityUser<long>?> ByEmail(string email) => await db.Users.Where(u => u.Email == email).SingleOrDefaultAsync();
    public async Task<IdentityUser<long>?> ByMaybeName(string? name) => await db.Users.Where(u => u.NormalizedUserName == name).SingleOrDefaultAsync();
    public async Task<string?> NameOf(long id) => (await db.Users.AsNoTracking().FirstOrDefaultAsync(u => u.Id == id))?.UserName;
    public async Task<long> Rename(long id, string name)
    {
        var user = await db.Users.Where(u => u.Id == id).SingleOrDefaultAsync();
        if (user == null) return 0;
        user.UserName = name;
        await db.SaveChangesAsync();
        return user.Id;
    }
}");
            Assert.DoesNotContain(r.Diagnostics, d => d.Id is "CSV1902" or "CSV1032" or "CSV1900");
            foreach (var ok in new[] { "ById", "ByNormalizedName", "RoleByNormalizedName", "NameOf", "Rename" })
            {
                Assert.True(r.Errors("Store." + ok).Length == 0, ok + ": " + r.Explain("Store." + ok));
            }
            // (an email isn't unique in Identity's model; a name that may be null matches each user without one)
            foreach (var bad in new[] { "ByEmail", "ByMaybeName" })
            {
                Assert.True(r.Errors("Store." + bad).SequenceEqual(new[] { "CSV1001" }), bad + ": " + r.Explain("Store." + bad));
            }
        }

        [Fact]
        public void Smoke_CompilesAndRuns() => Assert.NotNull(VerifyEf(Model +
            "public static class C { public static int M(Shop db) { return db.Orders.Where(o => o.Total > 0).Count(); } }").Methods);
    }
}
