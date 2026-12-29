# Data types and objects

## Data types and object invariants

A **data record** is a record class whose whole state is its positional properties. An abstract base may also keep state without a parameter list, where its one constructor only stores its parameters in get-only properties (`private protected Command(DateTime now) => Now = now;`): that is a primary constructor written out. A hierarchy of them is **closed** when the abstract root can't be extended from outside: its constructors are private (cases nested inside it), or the type isn't visible outside the assembly. The verifier then treats it as an algebraic data type:
- **Construction** `new Cons(h, t)` is the term `Cons(h, t)`. Its fields read back, it is not null, its tag is `Cons`'s, and its size is one more than its parts'. A case's base fields are computed from its header (`Ind(Prev) : Fact(Prev.N + 1, ...)` gives `N == Prev.N + 1`), through every level of bases.
- **Downcasts.** `(Cons)xs` throws unless `xs` is a `Cons`. Ordinary code that goes on may assume it was. A lemma, a `[Pure]` function or a specification may not throw, so there the cast must be proved (CSV1011, or CSV1012 in a specification).
- **Case analysis.** `is`, `switch` statements and switch expressions test the tag. A value of a closed type is one of its cases, and on each branch it is that case's constructor applied to its own fields. A switch expression that misses a case throws `SwitchExpressionException`. Ordinary code may not do that either: the switch must cover every value it can get (CSV1022), as an index must be in range. An enum may hold any value of its underlying type, so a switch over one needs a `_` arm even when it names every member. In a `[Pure]` function or lemma, a missed case is CSV1011, and in a specification CSV1012. A `switch` statement that matches nothing does nothing, which is not an error.
- **Equality.** The synthesized record `==` is equality of values, as long as every field compares the way the verifier models it (integers, booleans, `DateTime`s, `TimeSpan`s, `Guid`s, arrays by reference, data records).
- **No identity.** A data value is its contents, so reference identity (`ReferenceEquals`, or `==` at type `object` or an interface) is not modeled. Only comparisons with `null` are known.
- **Structural recursion.** `Spec.Decreases(xs)` measures the value's size, so recursion on a sub-value terminates, and a lemma recursing that way is a proof by structural induction.
- **Fields keep their nullability.** A positional field of a non-nullable type is not null, because the constructor's argument was proved not null.
- **Generic records** (`List<T>`, `Option<T>` with cases `Some<T>`, `None<T>`) are one data type for all instantiations. Tags, constructors and fields are those of the definition, so the `List<int>` a caller builds is what a generic `Length<T>` and its lemmas take apart. Two limits follow from that:
  - **Nullability.** A field of type `T` is maybe-null even in a `List<string>`, because generic code with an unconstrained `T` can build a `List<string>` holding null.
  - **Equality.** `==` is value equality when the type arguments compare as modeled: `List<int>` does, `List<string>` doesn't. In that case the result is unknown, with a warning.

An **object invariant** is a `[Pure]` parameterless `bool` method marked `[Invariant]` on a data record or its base. It is proved at every `new` and `with` (CSV1015), once the initializer has run, and assumed of every object of the type, since the fields never change afterwards. While verifying the invariant itself, or anything it calls, it is not assumed: otherwise a helper could be "proved" from the very invariant it defines. Invariants may read fields and their lengths but not array contents, which can change. Nor may they read any mutable state: an invariant is assumed of objects nobody re-checks, so whatever it reads must be unable to change behind its back (CSV1015 on the invariant). For a data record that means only positional fields and functions of them. For an `[Owned]` class it means only its own owned fields, read through `this` (and its `[Owns]` children's, one level down). That rules out static helpers, other objects, and array elements, since anyone holding the array can write it; array lengths are fine.

**Constructors** of other classes are calls: `new C(args)` checks the constructor's `Spec.Requires` and assumes its `Spec.Ensures`, about the new object as `this`.

## Mutable objects

**Heap fields.** An instance field or auto-property of a class in the sources is a map from object to value, and so is a mutable static field (a field of one statics object, which no reference aliases):
- **Reads, writes and aliasing.** `o.F` reads the map and `o.F = v` updates it, so two references to the same object see each other's writes, and different objects don't.
- **Calls.** A call forgets only the fields its callee, or anything it reaches, may write: an inferred frame condition per field. A virtual or interface call forgets only what its declared member's `Spec.Modifies` allows, which every override is checked against. Without one it changes nothing, as Dafny's method with no `modifies` clause (see Frames, under [Object-oriented code](#object-oriented-code)). Building a data value writes nothing.
- **Loops** forget only the fields they write.
- **`[Pure]` functions** take the field maps they read as arguments, so their value is never stale after a write. The same goes for arrays: a function that reads array elements only through its own array parameters depends on those arrays' contents, so writing another array leaves it as it was. A function that reaches arrays any other way (through a field, say) depends on the whole array heap.
- **Constructors.**
  - Verifying one: the new object's fields start at their defaults and the field initializers run.
  - At `new C(...)`: the constructor's preconditions are checked and its postconditions assumed about the new object. That object is distinct from every reference in scope, and its fields are their defaults unless the constructor or an initializer sets them. A class without a written constructor has its initializers' values (`private readonly List<Line> lines = new();` is an empty list) and then what its base's constructor ensures.
  - A class's primary constructor (`class Store(Db db)`) is called by its contract: its parameters' types (a non-nullable one is checked not null at each call), and what it may write, the effects analysis's; its initializers aren't verified. A parameter its members read is a function of the object, what the constructor was given, as C# keeps it in a hidden field. One assigned after construction (`x = y` in a member) is not translated, which the methods that use it say (CSV1902).
- **Nullability.** A field of non-nullable type is never null once its object is built. Every write proves it (CSV1014); a constructor must set it before returning, except a `required` one, which every object initializer sets; and `this` may leave a constructor (as an argument, a call's receiver, a value stored) only once every such field is set (CSV1015), after which a call on it leaves them set. In a class others derive from, it may not where a derived class's constructor is yet to set a field of its own (one without an initializer). A static field is not null when its initializer makes an object.

**Owned objects (ATS style).** A class marked `[Owned]` is written only through its object's **view**, `Own<C>`. That is a zero-size `[Linear]` token, so the linearity analyzer ensures at most one exists per object. Views erase like the other proof types.
- **Making a view.** `Own.New(new C(...), out var view)` takes ownership of a new object, and only a new one (CSV1016).
- **Writing.** Writing an owned field needs a live view of the object in hand (CSV1016): a local, a `ref` parameter (an `in` parameter is read-only), or `this` inside the class's own methods. Calling a method of the class needs the receiver's view.
- **Exact frames for free.** A call can change an owned object only if its view goes in (by `ref` or by value), comes out, or the object is the receiver. So even unknown code, such as an interface call, leaves every other owned object as it was, with no frame annotations.
- **Distinctness.** Two views in hand own two different objects, so `(a, ref va, b, ref vb)` needs no `a != b` precondition.
- **The class's `[Invariant]` travels with the view.** It is assumed where a view is received (a parameter, a call's result, and `this` at entry to the class's methods). It is proved where the view is handed over or given back (CSV1015): a call's `ref` or by-value argument, a `ref`/`out` parameter or `this` at return, and `Own.New`. In between, the holder may break it temporarily. Without the view nothing is assumed, because whoever holds it may be mid-update.
- **Reads need no view.** Objects are garbage-collected, and while a method runs nobody else holds a view it lent.
- **Giving up.** `Own.Drop(view)` gives the object up for good.
- **The ATS idiom.** Methods take the object and its view side by side, `Transfer(Account from, ref Own<Account> fromView, ...)`, tied by `Spec.Requires(fromView.Obj.Value == from)`.

**Ownership trees (ATS's nested views).** A field of an `[Owned]` class marked `[Owns]` owns the object it refers to: that object's view is inside the container.
- **Unfold and fold.** To work on an owned object, take it out with `Own.Take(ref c.F, out var view)`, which leaves the field null. Give it back with `Own.Give(ref c.F, x, view)`. Both need the container's view and are real run-time helpers; erasure keeps them without the view argument.
- **What is rejected (CSV1016):** writing an owned object in place, setting an `[Owns]` field directly, giving into a field that still owns something, and giving an object to its own descendant (a cycle).
- **Children's invariants.** An owned child's own invariant is known only once it is taken out, so a container's invariant must state what it relies on about its children (`Head.Len >= 1`).
- **Invariants.** An owned object at rest can't change, so its invariant held when it went in still holds when it comes out. The container's invariant may read its children's fields, one level down. A sorted list is then every node's `Next == null || Val <= Next.Val`.
- **Frames.** The verifier tracks each object's tree root, a ghost map maintained exactly by `Own.New`, `Take` and `Give`. A call that gets a root's view may change that root's whole tree and nothing else, so two lists stay independent. For classes no `[Owns]` field can hold, every object is its own root and only the objects whose views go in change.

**Owned objects and the frame rule.** An ownership tree is a footprint: the root and everything it owns, transitively.
- **`Own.Tree(x)`** is that footprint as a ghost `ObjSet`, for Dafny-style specifications such as `Spec.Reads(Own.Tree(list))` on a static query.
- **Queries read their tree.** A `[Pure]` method or property of an `[Owned]` class without its own `Spec.Reads` reads its tree. Its body is checked to read nothing outside the tree (CSV1017); invariants keep their stricter rule.
- **The frame rule applies.** Every owned change knows its footprint:
  - a field write: one object;
  - `Own.Take`/`Own.Give`: the container's tree;
  - a call: the trees of the views it gets, plus the callee's `Spec.Modifies`.
  
  So a query on one list keeps its value across any change to another list. `Spec.Reads` may be given on owned classes; `Spec.Modifies` may not, since writes go through views.

**Permissions and lending (the permission core).** Internally, write access to owned objects is a permission mask: object → fraction, where 1 lets the holder write. It's granted by:
- a view in hand;
- `this` in the class's own methods;
- a tree lent through a frame.

It's revoked when the view goes: consumed, moved, dropped, or lent by `ref`. Writes check it (CSV1016).
- **Lending.** A Dafny-style method with `Spec.Modifies(Own.Tree(x))` borrows `x`'s whole ownership tree for the call. Its caller must hold that tree (its root's view), the method may then write any object in it without a view, and afterwards the caller knows that tree, and nothing else, may have changed. That bridges ATS-style ownership and Dafny-style frames: framed code works on owned data without threading views through its signature.
- **What stays.** This is the Carbon-style encoding of permissions (Viper's VC-generating backend): the heap stays a map per field, so reads remain free, and the ownership `Root` map and the frame links stay. Predicates build on the same mask (below).

**Packages of views.** A `[Linear]` positional `readonly record struct` keeps views together with ordinary values, as ATS pairs a view with its pointer: `[Linear] readonly record struct OwnedTally(Own<Tally> View, Tally Obj)`.
- **Building one** with `new` hands its views over: their invariants are proved, and the variables no longer hold them.
- **Deconstructing it** (`var (view, t) = tally;`) gives them back, alive, with their invariants and permissions. Reading a view out of a package that still holds it (`tally.View`) would copy it, and is rejected (CSV0004).
- **A package's own invariant** can tie its parts together: `[Invariant, GhostFunction] bool Valid() => View.Obj.Value == Obj`. It is proved where the package is built and known wherever it is read.
- **Calls.** A call that gets a package may change only the objects whose views are in it. The views in a package that arrives (a parameter, a call's result, a `ref` argument) are distinct from each other and from the views in hand. See samples/Good/Packages.cs.
- **Erasure.** It removes the proof parts: the package keeps its run-time fields, and a deconstruction keeps only those.

**Read shares (fractions).** `Own.Share(ref v, out Shared<T> s)` splits a read share off a view, and `Own.Unshare(ref v, s)` joins it back. This is the fractional permission of ATS's early prototype, in its counting form: every share holds the same small fraction ε, so a view with k shares out holds 1 − kε and is whole again only when all k are back.
- **Holding a share.** A `Shared<T>` is linear: it is passed, returned or dropped (`Own.Drop(s)`), never copied. Its holder relies on the object's invariant, which is proved when the share is handed over, and on nobody writing the object while the share is out. It cannot write the object itself.
- **The view while shares are out.** It cannot write the object, hand it to code that may (by `ref` or by value), or give it to an owner (`Own.Give`). A share given away for good leaves the object read-only for good.
- **Aliasing.** Shares may alias: two shares of one object are fine, as in `Within(in s1, g, in s2, g)` (samples/Good/Shares.cs).
- **`in Own<T>`.** A view lent `in` is a share for the call. Two `in` views may be the same view, and the invariant is proved when it is lent. Both used to be assumed, which was unsound.

**Predicates (Viper style; ATS's dataviews).** `Spec.Acc(o)` is write permission to an [Owned] object. A `[Predicate]` is a static bool method whose one-expression body describes permissions and facts. Permissions are `Spec.Acc` or other predicates, joined by `&&` or in the branches of `?:`. Predicates may be recursive. ATS's list segment `slseg_v` becomes:

```csharp
[Predicate]
public static bool Seg(SNode? from, SNode? to, int n) =>
    n == 0 ? from == to : n > 0 && from != null && Spec.Acc(from) && Seg(from.Next, to, n - 1);
```

- **Instances.** An instance `Seg(a, b, n)` is held like a view. `Spec.Fold(Seg(a, b, n))` puts the body's permissions into it, and its facts must hold (CSV1019). `Spec.Unfold` takes them out again, and the facts hold. Nobody can write a folded footprint.
- **Self-framing.** A predicate's body may read only objects it has `Spec.Acc` for, to its left (CSV1016, checked where it is declared). So what a held instance says cannot change behind its back.
- **Left to right.** Permissions in a body, precondition or invariant are taken in order, as in Viper: a fact that needs one (a read, or a function over a predicate, like `Buf(h, n).Length`) must come after it. Write `Heap(h, n) && n < Buf(h, n).Length`, not the other way round.
- **Contracts.** Permissions in `Spec.Requires` and `Spec.Ensures` are given by the caller and received by the callee, then back. A call changes only the footprints it gets. In a loop invariant, permissions go round the loop. The loop body may not use up permissions held outside it (CSV1016). Lemmas exchange permissions too (ATS's `slseg_v_extend` is a recursive lemma).
- **As a condition.** Elsewhere, `Spec.Acc(o)` and `Seg(a, b, n)` mean "in hand".
- **Functions over predicates.** A `[Pure]` or `[GhostFunction]` with a predicate in its precondition may `Spec.Unfold` it in its body, and it reads exactly that footprint. Its value then survives any change outside the footprint (the frame rule). For example, `Sum(keep, null, n)` is unchanged by reversing another list.
- **Views and `Spec.Acc`.** `Own.ToAcc(view)` turns a view into a plain permission, for folding. `Own.FromAcc(o, out view)` turns it back.
- **The sample.** samples/Good/ListSegments.cs has cons, length (walking with a segment from the head to the cursor), in-place reverse, and a ghost sum.
- **Limits.** Two copies of one instance are allowed only when its footprint is empty. A `[Pure]` callee must hold the predicates its precondition names (it is given nothing).

**Single fields.** `Spec.Acc(o, nameof(C.F))` is permission to write one field of an [Owned] object (Viper's `acc(o.f)`). Different code may hold different fields of one object.
- **Writing `o.F`** needs the whole object (a view, `Spec.Acc(o)`) or that field.
- **Split and rejoin.** Giving a field out of a whole object splits it: the other fields stay in hand, one by one. With every field in hand again, the object is whole, and its view can be handed over again.
- **Calls and predicates.** A call that gets a field changes only that field, so the rest of the object stays known. Fields can be folded into predicates like objects (samples/Good/FieldPermissions.cs).
- **Limits.** Only for sealed classes without an `[Invariant]`, and not `[Owns]` fields: invariants and ownership trees are about whole objects.

**Array cells.** `Spec.Acc(a, from, to)` is permission to write the cells `a[from..to)`, and `Spec.Acc(a)` is the whole array (Viper's quantified permissions over a range). Array permissions are opt-in per method: they apply in a method whose contract mentions them.
- **Such a method writes only cells in hand** (CSV1016). Its permissions come from its preconditions and from arrays it creates.
- **Calls to it change only the cells it gets,** plus arrays it allocates. Every other array keeps its contents, so `Halves` in samples/Good/ArrayPermissions.cs fills `a` twice and still knows `other` and the first half.
- **Disjointness.** Two permissions to one cell cannot both be in hand. So `SwapCells(a, i, j)`, given `Spec.Acc(a, i, i + 1) && Spec.Acc(a, j, j + 1)`, knows `i != j`, and `SwapCells(a, 1, 1)` is rejected at the call.
- **Calls from it.** It may not call a method that could write any array without saying which cells.
- **Methods without array permissions** hold every cell and hand cells out at calls. Their writes are checked too, but only cells they gave away (to a callee, or folded into a predicate) are missing.
- **In predicates.** A predicate's body may hold cells: ATS's viewtypes whose view includes an `array_v`. `CellStacks.Stack(s, n)` in samples/Good/CellStacks.cs holds the stack object and its array's cells. Folding gives the cells up into the instance, so nobody writes them while folded. A body may read only cells it has permission to. A call that gets the instance changes only its cells. A method that folds, unfolds or receives such a predicate starts with no cells but those it is given.
- **Constructors** exchange permissions like any call, so `new` can hand back the cells of an array it creates.
- **Read shares.** `Spec.AccRead(a, from, to)` is a share of permission to read those cells. A method holding one can't write them, and a call that takes one changes none of them, so tasks can share them ([Async and concurrency](semantics.md#async-and-concurrency)). Not in predicates.
- **Limits.** Only C# arrays and `Mem` memory: a method with array permissions cannot write through a `Span` (whose base may be any array's cells), and reads through one are unknown values.

**Mem memory, on the same model.** ATS's manual memory (`Mem`, `Ptr<T>`) and its views (`PointsTo<T>` is `T @ l`, `ArrayView<T>` is `array_v`, `ArrayHole<T>`) are cells of the same heap as C# arrays, a row of its own, under the same cell permissions.
- **A view in hand holds its cells.** Two non-empty views in hand are of different cells, and a cell in hand is none of an array view's (samples/Good/MemoryModel.cs). ATS gets this from linearity, unstated; here it is a fact the solver can use.
- **Contents.** A view's contents (`Elems`, `Value`) are its own ghost value, as in ATS, tied to its cells whenever it comes into hand. Nobody changes cells that are held, so the tie stays true.
- **Calls.** A call changes only the cells whose views it gets, plus memory it allocates or frees; every view still in hand keeps its contents. `Split`, `Join`, `TakeOut`, `PutBack`, `Get` and `Read` change nothing. `Mem` writes no C# array, so memory code and array code frame each other: copying a view into an array with `Spec.Acc(target)` leaves the view's contents, and the array's other cells, known.
- **The API is unchanged**, and so are the samples that use it.

**One write rule.** A write of `o.F` is allowed if:
- `o` is `[Owned]` and its view is in hand (a live view, or `this` in its class's methods) — a `Spec.Modifies` frame does not count, since the view's holder relies on its invariant;
- or `o` is in the method's `Spec.Modifies` frame;
- or `o` was allocated in the method.

The styles mix: a method can have a `Spec.Modifies` frame and hold views, and an `[Owned]` class's methods can call framed methods.

## Arrays of another element type

C# lets a `string[]` be used as an `object[]`, and throws `ArrayTypeMismatchException` when something else is stored in it.
CsVerify takes an array of type `T[]` for one made as a `T[]`. A converted one may be read, kept in a local, and passed to a
method that only reads it. Anything else is reported (CSV0040): storing in it, taking a reference to an element, making a
`Span<T>`, `Memory<T>` or `ArraySegment<T>` of it, returning it, keeping it in a field or a collection. Make a `T[]` and copy the elements, or take an
`IReadOnlyList<T>` or `ReadOnlySpan<T>` where you only read. Arrays of values, and of sealed classes such as `string`, have
no such problem.

## What a static constructor does

A type's static constructor runs at the first use of a static member or a constructor of it. What it changes outside its
own static members is therefore part of what each such use may change, and of the frame of the method that uses it. If it
may throw, so may the use (`TypeInitializationException`). Static initializers of a type with no static constructor may run at
any earlier time, so such ones may change only their own type's static members and the objects they make (CSV1040).

## Object-oriented code

Verification is modular, with behavioural subtyping (Liskov), as in Dafny, Spec# and JML. A call through a base type is checked against the base's contract, and every override is checked against that contract too.
- **Contracts of abstract and interface members.** They have no body, so their `Spec` statements go in a *contract class*, the .NET Code Contracts pattern: `[ContractClassFor(typeof(IShape))] internal abstract class ShapeContract : IShape { ... }`. Its methods carry only specifications. It is not verified or run, and inside it a member's name means the member it specifies. For types without sources (the BCL, other assemblies) use a `[ContractsFor]` stub instead (see [Contracts for code without sources](library-contracts.md)).
- **Static interface members** (`static abstract`) are not part of this: an implementation inherits no contract from the interface, a call of it by its class (`Result.Error(m)`) is by its own contract, and a use through a type parameter (`T.Error(m)`) is not verified ([Limitations](limitations.md)).
- **Overrides inherit.** An override or implementation inherits its base's postconditions and frame, and its precondition unless it states its own.
  - **Preconditions:** it may require less, not more (CSV1018). If it weakens the precondition, the inherited postconditions are promised only where the base's precondition held.
  - **Postconditions:** it may promise more.
  - **Frames:** its `Spec.Modifies` must lie within the base's (CSV1018).
  - **No `Spec.Modifies` is "changes nothing"**, for a member of the program's whose body a call doesn't choose: an interface's, an abstract one, a virtual one or an override that may be overridden again. This is Dafny's default. A call of it keeps everything the caller knew of its objects, and each body that may answer the call inherits the empty frame and is held to it (CSV1017 where it writes a field of an object it didn't make, or calls what may). A member that changes its object says so, in the contract class for an interface's or an abstract one:

    ```csharp
    public interface ICounter { void Bump(); }

    [ContractClassFor(typeof(ICounter))]
    internal abstract class CounterContract : ICounter
    {
        public void Bump() { Spec.Modifies(ObjSet.Of(this)); }
    }
    ```

    - A setter (and an event's `add` and `remove`) stands for a field's write: without `Spec.Modifies` its frame is its own object, so an auto-property implements an interface's `{ get; set; }` as it is.
    - A method that isn't virtual and implements no member of the program's keeps the frame its code is found to have.
    - A member of a library's (`IDisposable.Dispose`, an override of `ToString`) has the contract its stub gives it; an implementation of one is framed by its code, as before.
    - `[Pure]` and `[Trusted]` members, and `[Owned]` classes (framed by their views), are as before.
    - What an operation of Entity Framework's writes isn't in this frame, nor in a written one of a method that may run any: what a context tracks, and the columns the database gives a row it saves (generated keys, row versions). A member behind an interface may save or track, for all its caller knows ([Entity Framework](entity-framework.md)).
    - Types tell references apart where C# says they can't be one object: two unrelated classes, and a sealed class and an interface it doesn't implement. After `s.Step()` with `Spec.Modifies(ObjSet.Of(this))`, a `Cell k` of a sealed class that isn't an `IStep` is as it was. An open class (a subclass may implement the interface) or one that implements it needs `(object)s != k`.
- **Contracts of delegates.** A delegate type of the program gets one the same way, from a contract class whose `Invoke` has the delegate's parameters:

  ```csharp
  public delegate int Step(int x);

  [ContractClassFor(typeof(Step))]
  internal abstract class StepContract
  {
      public int Invoke(int x) { Spec.Requires(0 < x && x < 1000); Spec.Ensures<int>(r => r > x); return default; }
  }
  ```

  - **Calls.** `g(1)` proves the precondition and assumes the postcondition, permissions included. Which code runs isn't known, so the call may change any field, and any array cell it isn't held off by a permission.
  - **Lambdas.** `Step s = x => x + 1` is proved against the contract, as an override is: it assumes the precondition, or its own if it requires no more (CSV1018), and must ensure the postcondition.
  - **Method groups (CSV1029).** A method group made a contracted delegate (`Step s = F`) is reported, as its contract isn't compared with the type's; `x => F(x)` says the same thing, checked.
  - **Without a contract.** A `Func`, an `Action`, or a delegate type with no contract class is spoken of with `Spec.Pre` and `Spec.Post` (see [Delegates](specifications.md#delegates)).
  - **Concurrency.** `[RunsConcurrently]` on a delegate type makes every lambda made one concurrent code, and a call of one from concurrent code needs that mark (CSV1028).
- **Virtual `[Pure]` queries** (`Area()`, an abstract `[Pure]` property `Balance`):
  - **One function.** A query and all its overrides are one function, named after the root declaration, so `s.Area()` means the same whatever the static type of `s`.
  - **Overrides are queries too.** An override of a `[Pure]` member is `[Pure]` itself, and the analyzer checks its body.
  - **Postconditions.** An override's extra postconditions hold for instances of its class.
  - **Bodies.** Its body defines the query only where it is the one that runs, a `sealed` override, for instances of its class. So after `Shape s = new Square(3)`, `s.Area() == 9` is provable.
  - **In code.** A call of a query through its object has the query's value: after `var v = rule.Allows(x);`, `v == rule.Allows(x)` holds in a specification until something the query reads is written. `base.Area()` runs the base's body, and is known by its contract.
  - **Recursion.** An override that asks the same query of another object (`Not.Value() => !E.Value()`) recurses, whichever override answers. Where a `readonly` field of an immutable class holds that object, that is enough: it was built before this one. Of anything else, a settable field or a list's elements, the query needs `Spec.Decreases` (CSV1011). `base.Value()` in a `[Pure]` override is CSV1011 too: in a definition it is this object's own value.
  - **What keeps it.** Its value is the same after a call that changes nothing (`Spec.Modifies` left out, or empty), after a constructor and after `new`. So a visitor is proved from what its members promise, `Spec.Ensures<int>(r => r == a.Value())`, with nothing added for the proof (`HigherOrderObjectsTests.AVisitor_IsProvedByWhatItsMembersPromise`). In a loop too: what a variable holds is an object there is (`AnObjectALoopAssigns_IsOneThereIs`). A query with an override that reads a static field, a stream, or a list behind an interface isn't kept by a call whose body isn't known, since no `Spec.Modifies` is of those (`AValueReadOfALibrarysObject_IsKeptByNoCall`). A plain method that only calls such members says `Spec.Modifies(ObjSet.Empty)`, or its callers know only which fields it may write (`Optimizer.Run` in samples/Good/Visitors.cs).
  - **What it reads.** A query an override may answer is a function of the whole state, since an override may read anything, a collection behind an interface included (`InterfaceTests.AVirtualPureMember_IsOneFunctionOfTheState_WhateverItsOverridesRead`).
- **Dynamic types.**
  - **What is known.** A value of a static type is an instance of it and its supertypes, and an object made by `new C()` is exactly a `C`. It is known of `this`, every parameter, local and result, and of a field and an array's element where code reads them (as Dafny knows the type of each), and at a test, a cast, and a conversion to a base type (`Rule r = positive;`), so a query read through `r` is the sealed class's. Not of a string, nor of what a collection holds, nor of a field read only in a specification.
  - **Disjointness.** Unrelated classes share no instances (single inheritance), and neither do a sealed class and anything not above it: an object of a sealed class is none of an interface the class doesn't implement.
  - **Tests and casts.** `is`, `as`, patterns and casts use this. A downcast is assumed in ordinary code (a failed cast throws) and must be proved in proofs (CSV1011). A test for a collection, an array, a delegate or an interface of the library's (`xs is List<int>`) holds of what was converted from one, and is not known of anything else.
  - **Generics.** Generic types are not modelled.
- **Constructors.** `base(...)` and `this(...)` are checked calls on the object being built: preconditions checked, postconditions assumed. Field initializers run before `base(...)`, and not with `this(...)`.
- **Tuples and anonymous objects.** Their members of a non-nullable reference type aren't null where one is a parameter (a lambda's over a `List<(long Row, MemberId Id)>` too); a call given a tuple that might hold null there is CSV1014. The same goes for a struct's fields: one nothing has set yet (`default`, `new S()`, a new array's element, an object's field) holds nulls, and can't be handed over as if it didn't.
- **Readonly arrays.** A `readonly` instance field of a class that only its initializer sets, to an array whose length it says (`new T[n]`, an array initializer, a collection expression of elements, a string literal's `ToCharArray()`), is that long in every built object: `digits.Length == 10` after `readonly char[] digits = "0123456789".ToCharArray()`.
- **Properties with code** are methods. A getter or setter with a body is verified and called with its contract, and so is an abstract, virtual or interface accessor. A `[Pure]` property is a function usable in specifications.
- **Invariants of immutable classes.** In a class whose instance fields, its own and its bases', are all `readonly` or auto-properties without a setter (a sealed record that is no data type too), an `[Invariant]`:
  - is proved where the object has been built (CSV1015), and assumed wherever fields are read. A constructor proves it where it returns. A constructor nobody wrote has no body to prove it, so each `new C()` does. Where an initializer sets `init` members after the constructor (`new C { X = 1 }`, `c with { X = 1 }`), it is proved once the initializer has run, and a class with a `required` member, which only an initializer sets, is proved only there;
  - may not be relied on early: `this` may not escape a constructor before the invariant holds, nor may the constructor write a field after it has (CSV1015).

An `[Invariant]` on a mutable class is the contract of **trusted code** about that class, the code whose body the verifier doesn't check:

- **out of trusted code** it is assumed: of what a `[Trusted]` method returns (its result, its `ref` and `out` arguments, the object a `[Trusted]` constructor built), and of a row an Entity Framework query reads from the database ([An entity's invariant](entity-framework.md#an-entitys-invariant));
- **into trusted code** it is proved (CSV1015): of the object a `[Trusted]` method is called on or given, and of every entity a `SaveChanges` writes;
- **in the program's own code** nothing is assumed of it, and nothing proved. A method that needs it says so, `Spec.Requires(Valid())`, and one that keeps it says `Spec.Ensures(Valid())`: Dafny's `Valid()`.

So a class gets "assumed where it is loaded, proved where it is saved" by marking its loader and its saver `[Trusted]` (the methods, or their class):

```csharp
public sealed class Ticket
{
    public string? Holder { get; private set; }
    public int Seat { get; private set; }

    [Invariant, Pure] public bool Valid() => (Holder == null) == (Seat == 0);

    public void Free() { Spec.Requires(Valid()); Spec.Ensures(Valid()); Holder = null; Seat = 0; }
}

[Trusted]
public sealed class Booth
{
    public Ticket Load(int id) => ...;      // what it gives is valid
    public void Save(Ticket t) => ...;      // what it is given is proved valid
}

var t = booth.Load(id);
t.Free();           // its precondition, from the load
booth.Save(t);      // CSV1015 if t might not be valid here
```

What a `[Trusted]` method hands back is taken to be valid whatever it is, an object the program gave it earlier too: that is its author's promise, as any contract of a `[Trusted]` method is. A library's collection is not trusted code in this sense (a list gives back the object it was given, as it is now). The invariant is a `[Pure]` `bool` method of the object with no parameters; an `[Invariant]` that isn't one gets a warning and is not used. Across an `await`, what is known of an object other code may reach is forgotten, a valid object's validity with it.

**Dafny-style objects (dynamic frames).** For ordinary mutable classes, Dafny's `Valid()`/`Repr` idiom is available:
- **The pieces.** An object keeps a ghost set of the objects it is made of, `Ghost<ObjSet> Repr`, which is erased like every ghost. `ObjSet` has `Empty`, `Of`, `Any`, `Add`, `Union`, `Contains`, `IsSubsetOf` and `IsDisjointFrom`. A ghost `[GhostFunction] bool Valid()` states the object's invariant over `Repr`.
- **`Spec.Modifies(W)`:** the method writes fields and array cells only of objects in `W` (as on entry) or of objects it allocates (CSV1017). An array is named by itself: `ObjSet.Of(o)` doesn't cover the array in `o.A`, which needs `ObjSet.Of(o).Add(o.A)`. Every way of writing counts, including a `ref` to a cell, a span and a call. A callee that may write arrays must have a frame within this one. So a call to `Fill(int[] x)` with `Spec.Modifies(ObjSet.Of(x))` keeps what the caller knows of every array that isn't `x`, as long as it knows they differ: `a != b`, or a `new` or `Spec.Fresh` array. A loop that makes such a call still forgets all arrays at its head, unless its invariants say otherwise. A callee that writes fields but has no frame, or a wider one, is reported there too. **A helper needs no frame** where it writes nothing the caller had: a method that isn't virtual and gives no `Spec.Modifies` is proved, of its body, to write no object that existed when it was called, and while that holds it is within every frame. One that sets a field of its argument needs `Spec.Modifies(ObjSet.Of(x))`. Code that isn't seen is held to the frame too: a delegate must be known to change nothing outside it (`Spec.ChangesNothing`, `Spec.Changes`), an array handed to a library's member that may write it must be in it, and a call that may run any code of the program (`Dispose` of a class's object, a `ToString` that writes) is reported. A call to such a method changes nothing outside `W`: every other object's fields stay as they were, and only the callee's own Modifies is needed, not inferred effects.
- **Objects a method finds itself:** `Spec.Modifies(ObjSet.Any<Order>())` says it may change some orders, which its caller can't name, and nothing that isn't one. It is an upper limit, not a promise to change them all. It is what a repository says that loads an order and changes it before handing it back: the caller may already hold that order (a context has one object for each row), so what it knew of any order's fields is forgotten, and what it knew of its clients, lists and arrays stays. `Any<T>()` is of the objects there are when the method is called, of `T` and the types below it. The lists an order keeps aren't orders, so a change of one needs naming too. `T` is a class or an interface that isn't generic, or a type parameter of the method constrained to `class`: a call then speaks of the objects of its type argument (`static void Stamp<T>(DbContext c, IEnumerable<T> rows)` called with orders changes orders). The method can't be virtual or implement an interface's, and a type argument that is itself a type parameter must be the caller's own that it says the same of.
- **Code a method is given:** `Spec.Modifies(ObjSet.Any<object>())` says it may change anything: every object, array and collection there is, and any static field. It is what a method says that runs code nothing is known of (a callback, a service from a container), and lets it call a method without a frame. Its callers keep only what they make after it. Where the callback's own frame is known, say that instead (`Spec.ChangesNothing(act)`, `Spec.Changes(act, x => ObjSet.Of(x))`).
- **`Spec.Reads(R)`:** a `[Pure]` or `[GhostFunction]` reads fields only of objects in `R` (CSV1017), and calls only functions whose `Reads` are within `R`. Its value then survives any change of fields that touches nothing in `R`. The verifier follows each change back (a field write touches one object, a call touches its `Modifies` and what it allocates) and keeps the old value whenever the change is disjoint from `R`. So `q.Valid()` survives `p.Swap()` when their representations are disjoint.
- **`Spec.Fresh(x)` / `Spec.Fresh(set)`** in a postcondition: allocated by the method, as Dafny's `fresh`. Of a `Guid`, `Spec.Fresh(id)`: made by the method with `Guid.NewGuid()`, so it is no Guid a parameter, a variable, a field or a collection held before (`Spec.Ensures(Spec.Fresh(Code))` in a constructor that sets `Code = Guid.NewGuid()`). A constructor that ensures `Spec.Fresh(Repr.Value)` lets clients know two new objects have disjoint representations.
- **Allocation is tracked** (which objects exist), in programs that use dynamic frames or `[Owned]` classes. A new object is then none of the objects reachable through fields.
- **Arrays are outside dynamic frames.** Their contents are the array heap, as before, and any change to it ends the frame reasoning for `[Pure]` functions.
- **One style per class.** An `[Owned]` class is framed by its views; `Spec.Modifies`/`Spec.Reads` on its methods is an error (CSV1017).
