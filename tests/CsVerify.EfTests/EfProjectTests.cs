using System;
using System.IO;
using System.Linq;
using Xunit;
using static CsVerify.Tests.EfHarness;

namespace CsVerify.Tests
{
    /// <summary>A context of the program whose entities and configurations are referenced projects of their own.</summary>
    public class EfProjectTests
    {
        private const string Entities = @"namespace Domain
{
    public class Parcel
    {
        public long Id { get; set; }
        public string Code { get; set; } = """";
        public long Weight { get; set; }
    }
}";

        private const string Configurations = @"using Domain;
using Microsoft.EntityFrameworkCore.Metadata.Builders;
namespace Data
{
    public sealed class ParcelConfiguration : IEntityTypeConfiguration<Parcel>
    {
        public void Configure(EntityTypeBuilder<Parcel> b) { b.HasKey(p => p.Id); b.HasIndex(p => p.Code).IsUnique(); }
    }
}";

        private const string Program = @"using Domain;
public sealed class Shop : DbContext
{
    public Shop(DbContextOptions<Shop> options) : base(options) { }
    public DbSet<Parcel> Parcels { get; set; } = null!;
    protected override void OnModelCreating(ModelBuilder b) => b.ApplyConfigurationsFromAssembly(typeof(Data.ParcelConfiguration).Assembly);
}
public sealed class Parcels
{
    private readonly Shop _shop;
    public Parcels(Shop shop) { _shop = shop; }
    public IReadOnlyList<Parcel> All() => _shop.Set<Parcel>().ToList();
    public long WeightOf(string code)
    {
        var p = _shop.Parcels.AsNoTracking().SingleOrDefault(x => x.Code == code);
        return p == null ? 0 : p.Weight;
    }
    // (#118: a box of a decimal isn't modeled: not verified, and the rest as they would be without it)
    public static bool IsDuplicate(Exception e) => e.InnerException?.GetType().GetProperty(""Number"")?.GetValue(e.InnerException) is 2601m or 2627m;
}";

        [Fact]
        public void AnIdentityUsersId_FromAReferencedProject_IsItsColumn()
        {
            // (#129's review: User : IdentityUser<long>, IRow in a domain project, IRow.Id the library's Id)
            var r = VerifyEfWithProjects(@"public sealed class Users
{
    private readonly Shop _shop;
    public Users(Shop shop) { _shop = shop; }
    public async Task<long?> IdOf(string name) =>
        await _shop.Set<User>().AsNoTracking().Where(u => u.UserName == name).Select(u => (long?)u.Id).FirstOrDefaultAsync();
    public async Task<List<long>> Ids() =>
        await _shop.Set<User>().AsNoTracking().Select(u => u.Id).ToListAsync();
}",
                new Project("Domain", @"using Microsoft.AspNetCore.Identity;
public interface IRow { long Id { get; set; } }
public class User : IdentityUser<long>, IRow { }", new string[0]),
                new Project("Data", @"using Microsoft.AspNetCore.Identity;
using Microsoft.AspNetCore.Identity.EntityFrameworkCore;
public sealed class Shop : IdentityDbContext<User, IdentityRole<long>, long>
{
    public Shop(DbContextOptions<Shop> o) : base(o) { }
}", new[] { "Domain" }));
            Assert.True(r.Errors("Ids").Length == 0, r.Explain("Ids"));
        }

        /// <summary>A save proves the invariants of its context's entities, of those too that the saving code doesn't name.</summary>
        [Fact]
        public void AnInvariantOfAReferencedProjectsEntity_IsProvedAtASaveThatDoesntNameIt()
        {
            var r = VerifyEfWithProjects(@"public sealed class Tags
{
    private readonly Shop _shop;
    public Tags(Shop shop) { _shop = shop; }
    public void Add(string name) { _shop.Set<Tag>().Add(new Tag { Name = name }); _shop.SaveChanges(); }
    public void Break() { _shop.Set<Row>().Add(new Row { Size = -1 }); _shop.SaveChanges(); }
}",
                new Project("Domain", @"using CsVerify;
public class Tag { public int Id { get; set; } public string Name { get; set; } = """"; }
public class Row { public int Id { get; set; } public int Size { get; set; } [Invariant, Pure] public bool Sized() => Size >= 0; }", new string[0], Spec: true),
                new Project("Data", @"public sealed class Shop : DbContext
{
    public Shop(DbContextOptions<Shop> o) : base(o) { }
    public DbSet<Tag> Tags { get; set; } = null!;
    public DbSet<Row> Rows { get; set; } = null!;
}", new[] { "Domain" }));
            Assert.DoesNotContain(r.Methods.SelectMany(m => m.Diagnostics), d => d.Message.Contains("invariant that isn't a function"));
            Assert.Contains("CSV1015", r.Errors("Break"));
        }

        [Fact]
        public void AContractClassOfAReferencedProject_SaysWhatAnyContextTracks()
        {
            // (the interface, its contract class and the entity in a project of their own, which has no context: the
            // contract's Tracked.Any and its lambda are that project's syntax, read for the program's class that
            // implements the interface with its context, and for the interface's callers)
            var r = VerifyEfWithProjects(@"using Club;
public sealed class Db(DbContextOptions<Db> options) : DbContext(options)
{
    protected override void OnModelCreating(ModelBuilder b) => b.Entity<Member>().HasAlternateKey(m => m.Code);
}
public sealed class Members : IMembers
{
    private readonly Db _db;
    public Members(Db db) { _db = db; }
    public void Add(Member member) { _db.Set<Member>().Add(member); }
}
public sealed class Careless
{
    private readonly Db _db;
    public Careless(Db db) { _db = db; }
    public void Add(Member member) { Spec.Requires(member != null && member.Id == 0); _db.Set<Member>().Add(member); }
}
public static class C
{
    public static void New(IMembers members) { Spec.Requires(members != null); members.Add(new Member { Code = Guid.NewGuid() }); }
    public static void Given(IMembers members, Guid code) { Spec.Requires(members != null); members.Add(new Member { Code = code }); }
    public static void Twice(IMembers members)
    {
        Spec.Requires(members != null);
        var code = Guid.NewGuid();
        members.Add(new Member { Code = code });
        members.Add(new Member { Code = code });
    }
    public static void StillSound(IMembers members) { Spec.Requires(members != null); members.Add(new Member { Code = Guid.NewGuid() }); Spec.Assert(false); }
}",
                new Project("Club", @"using CsVerify;
using CsVerify.Ef;
namespace Club
{
    public sealed class Member { public long Id { get; set; } public Guid Code { get; set; } }
    public interface IMembers { void Add(Member member); }
    [ContractClassFor(typeof(IMembers))]
    internal abstract class MembersContract : IMembers
    {
        public void Add(Member member)
        {
            Spec.Requires(member != null && member.Id == 0 && !Tracked.Any<Member>(m => m.Code == member.Code));
        }
    }
}", new string[0], Ef: false, Spec: true));
            foreach (var ok in new[] { "Members.Add", "C.New" })
            {
                Assert.True(r.Errors(ok).Length == 0, r.Explain(ok));
            }
            Assert.Equal(new[] { "CSV1033" }, r.Errors("Careless.Add"));
            Assert.Equal(new[] { "CSV1001" }, r.Errors("C.Given"));
            Assert.Equal(new[] { "CSV1001" }, r.Errors("C.Twice"));
            Assert.Equal(new[] { "CSV1004" }, r.Errors("C.StillSound"));
        }

        [Fact]
        public void AnEntityOfOneProject_ConfiguredInAnother_IsOneType()
        {
            // (#119: each type, field and procedure declared once)
            // (the program of more references than its projects: SQLite's provider, say)
            var r = VerifyEfWithProjects(Program, o => o.References.AddRange(EfReferences(sqlite: true).Except(o.References)),
                new Project("Domain", Entities, new string[0], Ef: false),
                new Project("Data", Configurations, new[] { "Domain" }));
            // (a project of fewer references than the program's, as the Spec library is compiled with, is not retargeted)
            Assert.Empty(r.Warnings);
            foreach (var m in new[] { "All", "WeightOf", "IsDuplicate" })
            {
                Assert.True(r.Errors(m).Length == 0, r.Explain(m));
            }
        }

        [Fact]
        public void AContextOfAFrameworksTargetingPack_HasEfsModel()
        {
            // (PR #134's review: a project with <FrameworkReference Include="Microsoft.AspNetCore.App" /> gives the verifier
            // the targeting pack's reference assemblies, which can't be loaded; the shared framework's are, in their
            // place, and the context, derived from ASP.NET Core Identity's, gets EF's own model)
            var dotnet = Path.GetFullPath(Path.Combine(Path.GetDirectoryName(typeof(object).Assembly.Location), "..", "..", ".."));
            var packs = Path.Combine(dotnet, "packs", "Microsoft.AspNetCore.App.Ref");
            Assert.True(Directory.Exists(packs), "the SDK's ASP.NET Core targeting pack, at " + packs);
            var major = Environment.Version.Major.ToString();
            var version = Directory.GetDirectories(packs).Where(d => Path.GetFileName(d).Split('.')[0] == major).OrderBy(d => d, StringComparer.Ordinal).Last();
            var pack = Directory.EnumerateFiles(Directory.GetDirectories(Path.Combine(version, "ref")).Single(), "*.dll").ToList();
            var names = pack.Select(Path.GetFileNameWithoutExtension).ToHashSet(StringComparer.OrdinalIgnoreCase);
            var r = EfHarness.VerifyEf(@"using Microsoft.AspNetCore.Identity;
using Microsoft.AspNetCore.Identity.EntityFrameworkCore;
public sealed class Tag
{
    public long Id { get; set; }
    public string? Code { get; set; }
    public string Name { get; set; } = """";
}
public sealed class Db(DbContextOptions<Db> options) : IdentityDbContext<IdentityUser<long>, IdentityRole<long>, long>(options)
{
    protected override void OnModelCreating(ModelBuilder b)
    {
        base.OnModelCreating(b);
        b.Entity<Tag>().Property(t => t.Code).HasColumnName(""CodeId"");
        b.Entity<Tag>().HasIndex(t => t.Code).IsUnique().HasFilter(""[CodeId] IS NOT NULL"");
    }
}
public sealed class Store(Db db)
{
    public async Task<Tag?> ByCode(string code) => await db.Set<Tag>().Where(t => t.Code == code).SingleOrDefaultAsync();
    public async Task<Tag?> ByName(string name) => await db.Set<Tag>().Where(t => t.Name == name).SingleOrDefaultAsync();
    public async Task<IdentityUser<long>?> ById(long id) => await db.Users.Where(u => u.Id == id).SingleOrDefaultAsync();
    public async Task<IdentityUser<long>?> ByNormalizedName(string name) => await db.Users.Where(u => u.NormalizedUserName == name).SingleOrDefaultAsync();
    public async Task<IdentityUser<long>?> ByEmail(string email) => await db.Users.Where(u => u.Email == email).SingleOrDefaultAsync();
    public async Task<long> Rename(long id, string name)
    {
        var user = await db.Users.Where(u => u.Id == id).SingleOrDefaultAsync();
        if (user == null) return 0;
        user.UserName = name;
        await db.SaveChangesAsync();
        return user.Id;
    }
}", options =>
            {
                // (as a build has them: the framework's, in place of the packages' of the same names)
                options.References.RemoveAll(reference => names.Contains(Path.GetFileNameWithoutExtension(reference)));
                options.References.AddRange(pack);
            });
            Assert.DoesNotContain(r.Diagnostics, d => d.Id == "CSV1902");
            // (a library's own entity, Identity's IdentityUser<long> through db.Users: its key and its unique index, as
            // EF's model has them)
            foreach (var ok in new[] { "ByCode", "ById", "ByNormalizedName", "Rename" })
            {
                Assert.True(r.Errors("Store." + ok).Length == 0, ok + ": " + r.Explain("Store." + ok));
            }
            // (an email isn't unique by Identity's model)
            Assert.True(r.Errors("Store.ByEmail").SequenceEqual(new[] { "CSV1001" }), r.Explain("Store.ByEmail"));
            Assert.True(r.Errors("Store.ByName").SequenceEqual(new[] { "CSV1001" }), r.Explain("Store.ByName"));
        }

        // (a configuration the sources' reading doesn't follow: an index's filter that names a renamed column, a unique
        // index over a shadow foreign key. Verified only where EF's own model was built)
        private const string HostPicksTheDatabase = @"
public sealed class Tag
{
    public long Id { get; set; }
    public string? Code { get; set; }
    public string Name { get; set; } = """";
}
public sealed class Owner
{
    public long RowId { get; set; }
}
public sealed class Payment
{
    public long RowId { get; set; }
    public Owner? Holder { get; private set; }
    public Guid? IdempotencyKey { get; set; }
}
public sealed class Db : DbContext
{
    CONSTRUCTORS
    protected override void OnModelCreating(ModelBuilder b)
    {
        b.Entity<Tag>().Property(t => t.Code).HasColumnName(""CodeId"");
        b.Entity<Tag>().HasIndex(t => t.Code).IsUnique().HasFilter(""[CodeId] IS NOT NULL"");
        b.Entity<Owner>().HasKey(o => o.RowId);
        b.Entity<Payment>().HasKey(p => p.RowId);
        b.Entity<Payment>().HasOne(p => p.Holder).WithMany().HasForeignKey(""OwnerId"").IsRequired();
        b.Entity<Payment>().HasIndex(""OwnerId"", nameof(Payment.IdempotencyKey)).IsUnique();
    }
}
public sealed class Store(Db db)
{
    public async Task<Tag?> ByCode(string code) => await db.Set<Tag>().Where(t => t.Code == code).SingleOrDefaultAsync();
    public async Task<Tag?> ByName(string name) => await db.Set<Tag>().Where(t => t.Name == name).SingleOrDefaultAsync();
    public async Task<Payment?> ByKey(long owner, Guid key) =>
        await db.Set<Payment>().Where(p => EF.Property<long>(p, ""OwnerId"") == owner && p.IdempotencyKey == key).SingleOrDefaultAsync();
}";

        private const string OptionsConstructor = "public Db(DbContextOptions<Db> options) : base(options) { }";

        private const string FailingFactory = @"
public sealed class DbFactory : Microsoft.EntityFrameworkCore.Design.IDesignTimeDbContextFactory<Db>
{
    public Db CreateDbContext(string[] args) => throw new InvalidOperationException(""the connection string isn't configured"");
}";

        private static void AssertEfsModel(CsVerify.Verifier.VerificationResult r)
        {
            Assert.DoesNotContain(r.Diagnostics, d => d.Id == "CSV1902");
            Assert.True(r.Errors("Store.ByCode").Length == 0, r.Explain("Store.ByCode"));
            Assert.True(r.Errors("Store.ByKey").Length == 0, r.Explain("Store.ByKey"));
            Assert.True(r.Errors("Store.ByName").SequenceEqual(new[] { "CSV1001" }), r.Explain("Store.ByName"));
        }

        // (PR #134's review, the third: a library's project references EF Core and no provider, its host picks the
        // database; EF's model is built with the verifier's own provider, of no database. A context with the options'
        // constructor; with a parameterless one too; with only that one, and no OnConfiguring)
        [Theory]
        [InlineData(OptionsConstructor)]
        [InlineData("public Db() { } " + OptionsConstructor)]
        [InlineData("public Db() { }")]
        public void AContextWhoseProjectReferencesNoProvider_HasEfsModel(string constructors) =>
            AssertEfsModel(VerifyEfWithoutAProvider(HostPicksTheDatabase.Replace("CONSTRUCTORS", constructors)));

        // (a design-time factory that can't make the context here, one that reads a configuration: the context is made
        // by its constructor; with the provider the program references, or with the verifier's own)
        [Fact]
        public void AContextWhoseFactoryFails_IsMadeByItsConstructor()
        {
            var source = HostPicksTheDatabase.Replace("CONSTRUCTORS", OptionsConstructor) + FailingFactory;
            AssertEfsModel(VerifyEf(source));
            AssertEfsModel(VerifyEfWithoutAProvider(source));
        }

        // (a context whose model asks its host for a service, GetService<T>() in OnModelCreating: the code's index is
        // unique where the service says so)
        private const string AsksItsHost = @"
public interface ICatalogRules
{
    bool UniqueCodes { get; }
}
public sealed class Item
{
    public long Id { get; set; }
    public string Code { get; set; } = """";
}
public sealed class Db : DbContext
{
    public Db(DbContextOptions<Db> options) : base(options) { }
    protected override void OnModelCreating(ModelBuilder b)
    {
        var rules = Microsoft.EntityFrameworkCore.Infrastructure.AccessorExtensions.GetService<ICatalogRules>(this);
        var code = b.Entity<Item>().HasIndex(i => i.Code);
        if (rules.UniqueCodes)
        {
            code.IsUnique();
        }
    }
}
public sealed class Store(Db db)
{
    public async Task<Item?> ByCode(string code) => await db.Set<Item>().Where(i => i.Code == code).SingleOrDefaultAsync();
}";

        // (the host isn't among the program's references, and nothing there implements the service: a stand-in answers,
        // false, and a warning says so; the model is EF's own all the same)
        [Fact]
        public void AServiceOfTheHosts_NothingImplements_IsStoodInFor()
        {
            foreach (var r in new[] { VerifyEf(AsksItsHost), VerifyEfWithoutAProvider(AsksItsHost) })
            {
                Assert.Contains(r.Warnings, w => w.Contains("was built without its host") && w.Contains("'ICatalogRules'"));
                Assert.True(r.Errors("Store.ByCode").SequenceEqual(new[] { "CSV1001" }), r.Explain("Store.ByCode"));
            }
        }

        // (an implementation among the program's own classes is the service: its answer, not a stand-in's)
        [Fact]
        public void AServiceOfTheHosts_TheProgramImplements_IsThatOne()
        {
            var source = AsksItsHost + @"
public sealed class StrictRules : ICatalogRules
{
    public bool UniqueCodes => true;
}";
            foreach (var r in new[] { VerifyEf(source), VerifyEfWithoutAProvider(source) })
            {
                Assert.DoesNotContain(r.Warnings, w => w.Contains("was built without its host"));
                Assert.True(r.Errors("Store.ByCode").Length == 0, r.Explain("Store.ByCode"));
            }
        }

        // (a design-time factory gives the host's services, and no provider: the context it makes is given one. The
        // factory's service is the one asked: the class made by its constructor alone would answer false)
        [Fact]
        public void AServiceOfTheHosts_ADesignTimeFactoryGives_IsThatOne()
        {
            var source = AsksItsHost + @"
public sealed class RulesOf(bool unique) : ICatalogRules
{
    public bool UniqueCodes => unique;
}
public sealed class DesignTimeServices : IServiceProvider
{
    public object? GetService(Type service) => service == typeof(ICatalogRules) ? new RulesOf(true) : null;
}
public sealed class DbFactory : Microsoft.EntityFrameworkCore.Design.IDesignTimeDbContextFactory<Db>
{
    public Db CreateDbContext(string[] args) =>
        new Db(new DbContextOptionsBuilder<Db>().UseApplicationServiceProvider(new DesignTimeServices()).Options);
}";
            foreach (var r in new[] { VerifyEf(source), VerifyEfWithoutAProvider(source) })
            {
                Assert.DoesNotContain(r.Warnings, w => w.Contains("was built without its host"));
                Assert.True(r.Errors("Store.ByCode").Length == 0, r.Explain("Store.ByCode"));
            }
        }
    }
}
