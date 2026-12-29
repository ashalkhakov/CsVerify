# The Boogie engine

CsVerify works the way Dafny and Spec# do: C# is lowered to [Boogie](https://github.com/boogie-org/boogie), an
intermediate verification language with a small, documented semantics (formalized in Isabelle, with its
verification-condition generation validated per run: Parthasarathy, Müller and Summers, CAV 2021), and Boogie does the
rest. What CsVerify has to get right is the lowering, one construct at a time, and the models, written as Boogie.

Neither side is designed here: the source is Roslyn's own lowering of C#, its control-flow graph (`foreach`, `using`,
`lock`, `?.`, `&&`, patterns and compound assignments already turned into blocks), and the target is Boogie.

```bash
dotnet csverify src/                          # every method, by Boogie
dotnet csverify --boogie-out out.bpl src/     # and the Boogie program it verified
CSVERIFY_TRACE=1 dotnet csverify src/         # and why each method left out was
CSVERIFY_TRACE=q dotnet csverify src/         # and how each LINQ call was read: by its definition, or by a case
CSVERIFY_TRACE_BPL=bad.bpl dotnet csverify src/   # the program as it was where Boogie didn't type check it
CSVERIFY_SHARE_ALL=1 dotnet csverify src/     # every collection's elements kept as boxes (a test of that storage)
CSVERIFY_FUEL=4 dotnet csverify src/          # how far back a running count or sum unfolds (2, unless said)
CSVERIFY_BOOGIE_OUT=out.bpl dotnet test ...   # the Boogie program of a run that has no --boogie-out (a test's)
```

## The pipeline

1. **Which methods.** Every method whose signature and contract are in [the subset](#the-subset) is held back; the rest
   is not verified (CSV1902, an error, saying why), with the checks made from the syntax and the declarations alone
   (`StaticChecks`: locking, lock levels, atomics, concurrency marks) still reported. Those held back are translated
   together; one whose body has something outside the subset is a procedure of its contract alone, which its callers
   call, and is not verified itself (CSV1902); one whose contract doesn't translate either is left out, and so is each
   method that calls it, until none is.
2. **One program.** Each method goes through [the passes](#the-passes), and the methods translated are one Boogie
   program: [the prelude](#the-prelude), a function for each `[Pure]` or `[GhostFunction]` method, and a procedure
   for each method.
3. **Boogie verifies it,** in the same process (the `Boogie.ExecutionEngine` package), with the Z3 CsVerify uses.
4. **Back to C#.** Every check is an `assert` on a line of its own, and the translator keeps a table from line to the C#
   location and the CsVerify diagnostic it is; each failure Boogie reports is found there.

## The passes

The translation is five passes over a small kernel language (`Boogie/Kernel.cs`), so that each concern is in one
place: Roslyn's lowering in the first, what C# means in the second, which variables are memory in the third, how
memory is encoded in the fourth, Boogie's syntax in the last. The kernel is Boogie's own shape (blocks of statements, each ending in a jump), with a few nodes
that carry C#'s meaning until the pass that gives it.

| Pass | File | In | Out |
|---|---|---|---|
| Lowering | `Lowering.cs` | a method's control-flow graph and its contract | a kernel procedure: blocks, typed nodes, unchecked |
| Checks | `Checks.cs` | that | mathematics, and each obligation an `assert` |
| Closures | `Closures.cs` | that | no variable shared between methods: each is in a cell |
| Heap | `Heap.cs` | that | arrays as element maps and allocation; what it modifies |
| Printer | `BoogiePrinter.cs` | that | Boogie text, and the table from line to check |

`BoogieTranslator.cs` holds them together: which methods are procedures and which are functions, the recursion groups,
and what each procedure modifies, closed over what it calls (which needs all of them, so procedures are printed last).

**Lowering** reads Roslyn's control-flow graph block for block. Each operation becomes a kernel statement: an
assignment, an array write (`KStore`), an allocation (`KNew`), a call (`KCall`, its result in a temporary), an assume,
or a `Spec.Assert` or `Spec.Assume` (`KSpecStmt`). What C# means is kept, not yet given: arithmetic is a `KArith` with
its type and its context (default, checked, unchecked, or mathematical in ghost code), an explicit conversion a
`KConv`, an array read a `KElem`, a length a `KLen`, a function's call in a specification a `KFnCall`. A branch's
condition is evaluated once, into a temporary in its block, and each way assumes it or its negation. Where a later
operand is a call or an allocation (a statement before the expression), each earlier one is evaluated into a
temporary first, so its checks and its reads of memory come first, as in C#. Specifications are read whole, from the
operation the source has, and what the graph lowers their arguments to is left out. The contract, each loop's
invariants and measure (by its head), and a function's body are kernel expressions too. Anything outside the subset
throws `NotTranslated`, and the method is not verified (CSV1902, saying why).

**Checks** turns each typed node into mathematics and emits what it needs before it, in the order C# evaluates:
- an array read or write: `a != null` (CSV1013), then `0 <= i && i < len(a)` (CSV1003); a length: `a != null`;
- arithmetic and narrowing conversions: in range (CSV1010), assumed in range, wrapped, or nothing, by context;
  division: the divisor not zero (CSV1009), and not `MinValue / -1`;
- a call: each argument's checks, a non-nullable array argument not null (CSV1014), the termination of a call in its
  recursion group (CSV1008, CSV1011), then the call (its precondition, CSV1001);
- a specification: what makes it well-defined, under the guards of `&&`, `||`, `?:` and the quantifiers' ranges, as
  Dafny's (CSV1012), then its assert (CSV1004) or assume.

It also places the contract: the preconditions well-defined at entry; at each loop head its invariants (CSV1005,
CSV1006) and the measure's value; on each edge back to a head, the measure gone down (CSV1007); at each return, the
result not null and each postcondition well-defined and holding (CSV1002). A callee's requires and measure are its
contract lowered over its parameters, given the arguments.

**Closures** is closure conversion. After Checks a procedure is of a small core: assignment to a variable of its own,
allocation, a read or write of the heap at an object, calls, assertions and assumptions, jumps. One thing in it is not
yet what it seems: a variable that a lambda, a local function or a query captures is not the procedure's own. The pass
puts it in an object, its **cell**, as the C# compiler does (and as Guha et al.'s λJS makes every variable a
reference). Each such variable is a map of its own, from cells to values (`$F.$cell.<method>.<variable>$<position>`),
beside `$Heap` as a collection's model is:
- a captured variable written anywhere but where it is declared is *shared*. Its cell is allocated where its scope is
  entered, so each iteration of a loop has its own;
- a read of it is a read of that map at the cell, a write a store there, in code and in specifications (`old(x)` is
  the map's old value);
- what captures it takes the cell as its input, not a value;
- a captured variable never written after it has its value stays a value, given to each.

So nothing asks which lambda may run where: what may change a shared variable is what may write its map, found by
Heap and the closure over calls as for any map, whether the writer is the lambda itself, another one beside it, or
the method while the lambda is suspended at an `await`. A frame (`Spec.Modifies`, a default frame, a delegate's
`Spec.Changes`) names objects a contract can name, so it says nothing of cells. Two facts are assumed after code that
may run others: a variable that only its own method writes is as it was, for that method; and one of a
non-nullable type is not null, if it wasn't before.

A shared variable passed by reference is a place lent to the call, as below.

**Evaluation order and places** (`Lowering.Places.cs`). C# evaluates operands left to right, each once (C# 12.4.1). An
expression here is a term, read where the statement that holds it is, so a value a later operand may change is kept in
a temporary where C# reads it:
- a variable that another part of the same expression writes, `x + (x = 5)`, and a shared one;
- any term that isn't a variable, once a later operand is a statement of its own (a call, an assignment);
- a call's arguments in the order they are written, whatever their parameters' (`F(b: x = 5, a: x)`).

A **place** is what an assignment writes, or a call has by reference (`ref`, `out`, `in`, and the struct a method is
called on). It is its operands' values, an array and an index or an object, taken once, in order. After that it is read
and written through them: in `a[i] = (i = 1)` the cell is the one `i` named before. The same holds where the flow graph
captures a place because what follows it branches.

A callee's `ref` parameter is a variable of its own. So at the call, all its arguments evaluated, each place's value is
copied in, and what the callee leaves is copied back after. A plain variable is given itself. That is what a reference
does where the callee reaches the place in no other way, which is checked at the call:
- not by another of the call's places, one the same as the other or a part of it, where either is written (CSV1020). Two
  variables are compared by name, two cells by array and index, two members of a struct by the path to each;
- not in memory (CSV1901): a shared variable's cell or a field, that the callee neither reads nor writes it; an array's
  cell, that it uses no arrays, or, if it only reads the place, that it doesn't write such cells.

A struct's method that writes `this`, called on a readonly place (a `readonly` field, an `in` parameter, a `foreach`
variable) or on a property's value, is called on a copy, as in C#.

**Heap** gives memory Dafny's encoding: an array write is an update of its element type's map, a field write an
update of the heap at the object and the field (`KMapUpdate`); an array allocation is a reference not allocated before, of the length, then
allocated, with its elements the default or the initializer's; `new C(...)` allocates an object the same way, sets its
fields to their defaults and calls the constructor on it. What a procedure writes is what it modifies; a field it
writes only at the object its constructor builds, or at objects it allocates, keeps its value at every other object.
A constructor's `Spec.Modifies` has its own object in it, named or not: the object is allocated before its constructor runs.
It also gives each loop its frame: what none of its statements may write is as it was when the loop was entered
(below, "A loop keeps what it doesn't write").

**What the heap holds is allocated.** A reference held in a field, an array's cell or a collection's model, of an
allocated object, is null or allocated, in every state. A field's by the heap's own predicate, `$there.heap(h, a)`
of a heap and what is allocated with it (Dafny's good heap, whose `alloc` is a field of it; here `$Alloc` is a map
beside it still): it is in `$Heap`'s `where` clause, so known at entry, after each call that writes the heap and
at each loop head, and one axiom for each reference field unfolds it where the field is read
(`$there.heap(h, a) && a[o] && f(h, o) != null ==> a[f(h, o)]`, triggered by the predicate and the read). A
procedure's text has no line for it. What an `[Owns]` field holds is in its container's tree the same way
(`$trees.heap(h, a, root)`, one line at entry and one of what writes such a field or the roots). A cell's and a
model's row by `$held.K(map, $Alloc)`, a predicate an
axiom unfolds (`$held.int(m, a) && a[o] ==> m[o][j] == null || a[m[o][j]]`). The second is said where a delegate's
frame may ask it: in a procedure that speaks of a delegate in a state (`$preS`, `$postS`, `$readsS`, `$frame`,
itself or in the contract of what it calls), at entry, after each call and at each loop head. So what a list held
before a call was allocated then, and the call's frame says what became of it. A procedure that only hands a
delegate on (a comparison to a sort) has neither this nor its state's name (`$named`): both give the solver the
state's maps as a function's arguments, and it then tries which maps of one type are equal, so that each map's
facts are used of every other map's reads (CsLemon's `ResortStates` took 16 s for that one line, 0.3 s without). It is said of allocated
objects only: a new list's row is assumed where the list is made, of objects that may be made with it.

**Printer** writes the [prelude](#the-prelude), each function's axioms (in a function, the maps are its parameters and
the layer is `ly`), and each procedure: the header (ranges, allocation, the contract, what it modifies), the locals
(an integer one with its range as a `where` clause), and the blocks. Each assert is on a line of its own, with the
check it is.

## An example

```csharp
public static int Max(int[] a)
{
    Spec.Requires(a.Length > 0);
    Spec.Ensures<int>(r => Spec.Forall(0, a.Length, k => a[k] <= r));
    int m = a[0];
    for (int i = 1; i < a.Length; i++)
    {
        Spec.Invariant(1 <= i && i <= a.Length && Spec.Forall(0, i, k => a[k] <= m));
        if (a[i] > m) m = a[i];
    }
    return m;
}
```

becomes (`--boogie-out`, abridged: the blocks the invariant's `&&` lowers to, which do nothing, are left out):

```boogie
procedure Example.Max$int__(p$a: Ref) returns (result: int)
  free requires $InRange($E.SByte, $E.Byte, …);              // what is read from memory is in range
  free requires p$a == null || $Alloc[p$a];
  free requires p$a != null;                                  // checked at each call's argument (CSV1014)
  requires (len(p$a) > 0);                                    // checked at each call (CSV1001)
  free ensures (forall q$k: int :: ((0 <= q$k) && (q$k < len(p$a))) ==> ($E.Int32[p$a][q$k] <= result));
  free ensures (((-2147483648) <= result) && (result <= 2147483647));
{
  var l$i$237: int where (((-2147483648) <= l$i$237) && (l$i$237 <= 2147483647));
  var l$m$210: int where (((-2147483648) <= l$m$210) && (l$m$210 <= 2147483647));
  var g$3: bool;                                              // the loop's condition, evaluated once
  var g$9: bool;
    assert {:subsumption 0} (p$a != null);                    // the precondition well-defined (CSV1012)
  b0:
    goto b1;
  b1:
    assert (p$a != null);                                     // CSV1013
    assert ((0 <= 0) && (0 < len(p$a)));                      // CSV1003
    l$m$210 := $E.Int32[p$a][0];
    goto b2;
  b2:
    l$i$237 := 1;
    goto b3;
  b3:                                                         // the loop head: its asserts are the invariant
    assert {:subsumption 0} …;                                // the invariant well-defined (CSV1012)
    assert (((1 <= l$i$237) && (l$i$237 <= len(p$a))) &&
           (forall q$k: int :: ((0 <= q$k) && (q$k < l$i$237)) ==> ($E.Int32[p$a][q$k] <= l$m$210)));  // CSV1005, CSV1006
    assert (p$a != null);                                     // a.Length (CSV1013)
    g$3 := (l$i$237 < len(p$a));
    goto b3$then, b3$else;
  b3$then:
    assume !(g$3);
    goto b12;
  b3$else:
    assume !(!(g$3));
    goto b4;
  …
  b9:
    assert (p$a != null);
    assert ((0 <= l$i$237) && (l$i$237 < len(p$a)));
    g$9 := ($E.Int32[p$a][l$i$237] > l$m$210);
    goto b9$then, b9$else;
  b9$then:
    assume !(g$9);
    goto b11;
  b9$else:
    assume !(!(g$9));
    goto b10;
  b10:
    assert (p$a != null);
    assert ((0 <= l$i$237) && (l$i$237 < len(p$a)));
    l$m$210 := $E.Int32[p$a][l$i$237];
    goto b11;
  b11:
    assert (((-2147483648) <= (l$i$237 + 1)) && ((l$i$237 + 1) <= 2147483647));   // i++ (CSV1010)
    l$i$237 := (l$i$237 + 1);
    goto b3;
  b12:
    result := l$m$210;
    assert {:subsumption 0} …;                                // the postcondition well-defined (CSV1012)
    assert (forall q$k: int :: ((0 <= q$k) && (q$k < len(p$a))) ==> ($E.Int32[p$a][q$k] <= result));   // CSV1002, here
    return;
  b13:                                                        // the exit: reached only by a return
    assume false;
    return;
}
```

## The prelude

| Declaration | What it is |
|---|---|
| `cs#div`, `cs#divI`, `cs#remI` | C#'s `/` and `%`, which truncate toward zero (Boogie's `div` and `mod` are Euclidean): a quotient of index arithmetic (variables and literals: a heap's parent `(j - 1) / 2`) the function `cs#div` (declared where it's used), which keeps the triggers of quantifiers over indices simple; other quotients and every remainder `cs#divI`, `cs#remI`, inlined, so the solver reasons on `div` and `mod` themselves (`i % 4 == o % 4` gives `(i - o) % 4 == 0`) |
| `cs#mulU`, `cs#divU`, `cs#remU`, `$lit` | linear arithmetic (the default): a product of two that are no constants, and a quotient and a remainder by what is no constant, are functions the solver isn't given the definitions of. Axioms give what is linear of them: a product's sign, that two 32-bit factors make a 64-bit product, `cs#mulU(a, b) == cs#mulU(b, a)`; a quotient's and a remainder's signs and bounds; a dividend nearer zero than the divisor; and `a == cs#mulU(b, cs#divU(a, b)) + cs#remU(a, b)`, triggered on the quotient and the remainder together (on every quotient, it made a failing proof run until its time was up). A number the program writes is a literal, as Dafny's `LitInt`, by Dafny's rule: kept as one where it is assigned, passed, stored, returned or compared with `==`, `!=`, `<=`, `>=`, not where it is an operand of arithmetic, `<` or `>` (arithmetic of literals alone is a literal), and never in a trigger; a conditional's branches keep it too, where Dafny's lose it. In an axiom (a function's definition, a library contract) it is marked where it stands, `$lit(k)`, with `axiom (forall k: int :: { $lit(k) } $lit(k) == k)`. In a procedure the number stays as written, which the solver simplifies with, and `$lit(k) == k` is assumed where the body starts, of the literals of the body, of its contract and of the contracts it calls (marked in place there, the same program took a quarter to a half longer to solve). They are assumed only where something in the procedure can ask for a literal: a product or a quotient not by a number, a running value, or a term an axiom elsewhere defines (a function's application, a map made for a comprehension). In a method of floats alone each was one more integer term for the solver to tell from the others, and a cast's proof that took 2 s no longer ended. So `{ cs#divU(a, b), $lit(b) }` gives the definition where the divisor's term is such a number (`int y = 2; x / y`), as Dafny unfolds a function of `Lit` arguments; likewise a product. A `[Nonlinear]` method's body starts with the three definitions assumed, so the solver's own nonlinear reasoning proves it. With `--nonlinear-arithmetic` none of this is printed: `*`, `cs#divI`, `cs#remI` |
| `$bit.and32`, `$bit.or64`, …, `$pow32`, `$pow64` | bitwise operators of two variables; a shift count's power of two |
| `LayerType`, `$LZ`, `$LS` | fuel, as Dafny's: how many times a function's definition may unfold |
| `Ref`, `null`, `$Alloc` | references, and the allocated ones |
| `len(a)` | an array's length: a function (it never changes), between 0 and `int.MaxValue` |
| `$E.Int32`, `$E.Char`, `$E.Boolean`, … | the elements of the arrays of each element type: `[Ref][int]int` (or `bool`) |
| `$InRange(…)` | every element of each map is in its type's range |

A section of the prelude that not every program needs (multisets, what a collection behind an interface is, string
keys, floats, manual memory) is written only in a program that applies one of its functions. The printer notes each
such function where it writes an application of it (`BoogiePrinter.Apply`), a declaration the lowering wrote says
which it applies (`KProgram.AddFunction`), and once the program is printed each of the section's lines is its text or
a blank line (`BoogiePrinter.Optional`): the lines' numbers, which the checks are found by, are the same either way.

## The translation, construct by construct

**Methods.** Each is a procedure. Its parameters are in-parameters (`p$x`; one the body assigns is a local of the body,
below), its result is `result`. `Spec.Requires` is a `requires`, checked at each
call (CSV1001); `Spec.Ensures` is a `free ensures`, assumed at each call, and asserted at each return (CSV1002), so that
each return path is reported. `Spec.Ensures<R>(r => …)` binds `r` to `result`,
`Spec.Old(e)` is `old(e)`, `Spec.Result<R>()` is `result`.

**Bodies.** The control-flow graph, block for block, as an unstructured Boogie procedure: each block `b`*n*, its
operations, then where it goes. A conditional branch's condition is evaluated once, into `g$`*n*, and goes through two
blocks of its own (`b`*n*`$then`, `$else`), each assuming it or its negation, so that the blocks the graph has stay plain: a loop's head, which a later block jumps back to,
starts with its invariants. A throw ends the path (`assume false`): a path that throws need not meet the postcondition.

**Checks not assumed after.** A check that isn't assumed after it fails (a race, an order of locks,
a task not awaited, what isn't modeled) is an `assert` on a branch of its own that ends (`goto nc$k, nc$k$go`): Boogie,
once it has reported a failure, assumes it where it looks for the next, which would hide the failures after it on the
same path (a check that no task is running, assumed, makes the rest unreachable).

**Guard clauses.** A guard's clause is a `requires` of the procedure its callers call, `F`, its operand the guard's own
code. `F` is a header alone: the body is that of `F$body`, which has the written preconditions and not the guards', so
what comes before a guard is proved for every argument. In it a call that is a guard (a helper's, a base constructor's)
assumes what that guard checks once its arguments are checked (`KCall.Passes`): it holds, or the call throws. An
override's inherited guards are ordinary preconditions, as no code of its own checks them. A call in code that
expects what the guards throw (a handler of it) calls the twin `F$unguarded`, whose guards are promised where it returns
instead of asked for; the way it throws, `F$throws`, goes to the handler as any call's does. A method that has written
preconditions and guards has a procedure `F$guards` too, which assumes them all and asserts false: where Boogie proves
it, no call returns, and that is reported (CSV1001). Its failure, or a timeout, says nothing.

**Specifications in bodies.** `Spec.Assert` is an `assert` (CSV1004), `Spec.Assume` an `assume`; an asserted
conjunction is asserted a conjunct at a time, each known for the next, as Dafny splits them (so that Z3 needn't find
what the first says while it proves the second). `Debug.Assert(c)` and `Trace.Assert(c)` are asserted too (CSV1004,
their message evaluated, not used), and the guard clauses (`ArgumentOutOfRangeException.ThrowIfNegative(i)`,
`ThrowIfGreaterThanOrEqual(i, n)`, ...) may throw and give, when they return, what they checked. A guard at the start
of a member is its precondition too (`Guards.cs` finds them, `Lowering.Guards` says what each checks). A call with a constant
composite format string that would throw `FormatException` (`string.Format`, `Console.WriteLine`, a `TextWriter`'s,
`AppendFormat`) is CSV1001 (`StaticChecks.FormatProblem`). In a `[Pure]`
member or a lemma, a checked overflow, `MinValue / -1` and `Math.Abs(MinValue)` are CSV1010 (it may not throw).
`a.GetLength(0)` of a one-dimensional array is its length (another dimension, CSV1003). `IList`'s and `ICollection`'s
`Contains` and `IndexOf` are of the elements, as LINQ's are read (strings by content). Their `Add`, `Insert`,
`Remove`, `RemoveAt`, `Clear` and indexer writes go by what the object is: an array's are of a fixed size (the first
five throw `NotSupportedException`, the indexer writes its cell), a `List`'s are the `List`'s stubs, any other's a
library call that says nothing of what it then holds. With a check profile
(`--checks`), a check of another kind is an `assume` in place of the `assert` (`BoogiePrinter.Text`). Warnings
(CSV1900: races, recursion without measures, an enumerator's `Current`) are a procedure's own, reported where Boogie
verifies it. `Spec.Invariant` is an
`assert` at the start of its loop's head, which Boogie takes as the loop's invariant: checked on entry (CSV1005) and
kept by each iteration (CSV1006). The graph lowers `&&`, `||` and `?:` in a specification's argument into blocks and
captures too, but specification arguments never run: what they lower to is left out, and each of their branches is a
choice of either way, which meet again at the `Spec` call. The specification itself is read whole, from the operation
the source has.

**Integers.** Every C# integer type is a Boogie `int` kept in its range: a parameter by a `free requires`, a result
and an `out` or `ref` parameter by a `free ensures`, a local by a `where` clause (which Boogie assumes after a loop
havocs it too). The same holds of every type with a range (a `decimal`, a `DateTime`'s or a `TimeSpan`'s ticks), and
of each part of a struct or a tuple at any depth: one definition (`MathTypes.Within`) says what the range is, and
each of those places states it, as a record's member's function does of its value and its parts, and an axiom of
each static readonly field's constant and of each `[Pure]` function's result (a nullable struct's parts are its value's, where it has one). A record's
constructor function is defined on values of its members' types, so a record made of a value whose range weren't
known wouldn't be known to exist (CSV1014 where it is returned). A float cast to an integer in a specification must fit (CSV1012), as a divisor mustn't be zero. As
[the semantics](semantics.md#bounded-integers) says, `+ - *`, `++`, compound assignments, unary minus and explicit
narrowing conversions are:
- in the default context, an `assert` that the value is in range (CSV1010);
- in a checked one, an `assume`: overflow throws, which ends the path;
- in an unchecked one, the value wrapped around (two's complement, as Euclidean `mod` of 2 to the type's bits).

`/` and `%` assert a divisor that isn't zero (CSV1009) and assume not `MinValue / -1`, which throws in .NET.

`x op= y` of a type smaller than `int` is `(T)(x op y)`, computed as `int`s: a shift's or a quotient's value is
converted back, as that cast is (`sbyte b = -128; b /= -1` is 128, which doesn't fit, and unchecked is -128 again).

`Math.Max` and `Math.Min` of integers are `if`s; `Math.Abs(x)` is `x >= 0 ? x : checked(0 - x)`: `Abs(MinValue)`
throws, as checked negation does.

**Bitwise operators** (Boogie/Bits.cs): integer arithmetic over the two's
complement bits, which Boogie's Euclidean `div` and `mod` by a power of two read for negative values too
(bitvectors would make the solver convert between them and integers, which timed out on Base64's round trip).
- With one operand constant, each is exact and linear: `x >> k` is `x div 2^k`, `x << k` is `x * 2^k` wrapped into
  the type, `x & C` a sum of runs of `x`'s bits, `x | C` is `(x & ~C) + C`, `x ^ C` likewise, `~x` is `-1 - x` (or
  `2^w - 1 - x` unsigned). A shift's count is taken modulo the width; an unknown one is `$pow32(k mod 32)`.
- With neither constant, the result is `$bit.and32(x, y)` (or, xor; 64), of the type's range, with what is known of
  it: if one operand has no bits where the other may (a value shifted by k, and one below 2^k, as when a word is
  packed), their sum (or 0 for `&`); otherwise bit by bit, each bit of the result from the operands', and the value
  they add up to. In a specification it is translated only where it stands in a statement (`Spec.Assert`), whose
  facts are assumed just before it; not in a contract, nor of a variable that isn't the method's own (a quantifier's,
  a lambda's).
- Types narrower than `int` are computed as `int` and narrowed, as `x op= y` is.

**Arrays.** Dafny's encoding: an array is a `Ref`; `a.Length` is `len(a)`; `a[i]` is `$E.T[a][i]`. A read or a write
asserts `a != null` (CSV1013) and `0 <= i && i < len(a)` (CSV1003). `new T[n]` is a reference not allocated before (`havoc`, then
`assume !$Alloc[t]`), now allocated, of length `n`, its elements the default (or the initializer's): assumed of its
row, not written, as nothing was known of the cells of an object not allocated, so making an array changes no element
map (a `params` array made for a call leaves what a collection behind an interface holds, a value of the state, as it
was). A non-nullable
array parameter is asserted not null at each call's argument (CSV1014), and assumed in the callee; a non-nullable
result is asserted where it's returned.

**Spans.** A `Span<T>` or `ReadOnlySpan<T>` is a value viewing memory: a base
array (`$sbase`), an offset into it (`$soff`) and a length (`len`). `s[i]` checks `0 <= i < len` (CSV1003) and is the
base's cell at offset + i, so what one span or the array writes, another sees. An array converted, `new Span<T>(a, start,
length)` and `a.AsSpan(...)` have the array as their base (a null one an empty span); `Slice` moves the offset, checked
within the span (CSV1001); `CopyTo` (the destination long enough, CSV1001), `TryCopyTo`, `Fill` and `Clear` write their
cells, as memmove does; `stackalloc` makes a new base. A span parameter's cells are some array's, within its length. A
library's static `[Pure]` stubs over spans (`BinaryPrimitives`' reads) are functions of their contracts.

**Rectangular arrays.** An `int[,]` (of any rank, of any element type) is a `Ref` as an array is, with a length per dimension
(`$dim(a, d)`, `GetLength(d)` for `0 <= d < rank`, CSV1003 otherwise) and its cells in its element type's map, cell
`[i, j]` at `$cell(i, j)` (`[i, j, k]` at `$cell($cell(i, j), k)`): an injective pairing, its inverses an axiom, so
two cells are the same exactly when their indices are, without `i * n + j`. Each
index is checked within its dimension (CSV1003, `index d in ...`), `Length` is the lengths' product, `new int[m, n]`
checks its sizes aren't negative (CSV1003) and fills its initializer's cells.

**Objects.** A class of the program whose objects are plain mutable state (not generic, not a record, derived from
`object`, with no virtual members or interfaces but `IEquatable<C>` of itself or a base and a library's outside
`System` (a referenced project's: its members are the class's own methods, checked against the interface's contract,
which for a library's is none), and none of CsVerify's attributes: not `[Owned]`, no `[Invariant]`,
no locks or atomics) is a `Ref`, as an array is. Its fields and auto-properties are in the heap, which is Dafny's:
one variable, `$Heap`, each object's fields to their values, boxed (Dafny's `[ref][Field]Box`). A field is a constant,
`const unique $F.C.f: Field`; its value at an object is `$Unbox(read($Heap, o, $F.C.f)): T`, and a write is
`$Heap := update($Heap, o, $F.C.f, $Box(v))`, after which the heap is a good one (`assume $IsGoodHeap($Heap)`). A
static field is the field's value at `null`, the one object no reference aliases. A field whose type has a range (an
integer; a decimal; a `DateTime`'s or a `TimeSpan`'s ticks), or is a struct with such a part (a nullable struct's
value's too), has Dafny's type axiom, which keeps its value in the range in every good heap; one of a data type's
says each value is null or one of the type's cases, by its tag:

```boogie
const unique $F.Account.Balance: Field;
axiom (forall $h: Heap, o: Ref :: { read($h, o, $F.Account.Balance) }
  $IsGoodHeap($h) ==> -2147483648 <= ($Unbox(read($h, o, $F.Account.Balance)): int) && ... <= 2147483647);
```

To the solver a heap is a value of its own, and its cells are one array. Dafny has Boogie write its maps as
functions with the two axioms of select and store (`/typeEncoding:a`, no theory of arrays), so its heap is no array
of the solver's: nothing decides which of two heaps are equal. That is kept: `Heap` is a type of its own. But the two
axioms are matched to a depth, and read through a chain of sixty stores a field's value is lost (a method that sets
sixty fields can't prove the first one's value; Dafny raises the solver's threshold, `smt.qi.eager_threshold`, and has
the limit further out), where a constructor of a class of many fields writes more. So a heap's cells are an array of
the theory, which decides select and store at any depth:

```boogie
type Heap;
function $cells(h: Heap): [Ref, Field]Box;
function {:inline} read(H: Heap, r: Ref, f: Field): Box { $cells(H)[r, f] }
function update(H: Heap, r: Ref, f: Field, v: Box): Heap;
axiom (forall h: Heap, r: Ref, f: Field, v: Box :: { update(h, r, f, v) } $cells(update(h, r, f, v)) == $cells(h)[r, f := v]);
```

An array of cells is an argument of no function and a value in no other array, so the theory makes no question of
which two are equal. (With `Heap` itself an array, `[Ref][Field]Box`, it did: a heap is an argument of predicates and
functions, `$IsGoodHeap`, `$HeapSucc`, every function that reads a field; for each two heaps of a body that differ the
theory made an object they differ at, whose fields were then read in every heap, and a proof that fails ran until
its time was up. Turning the theory's extensionality off stops that, and with it the proofs that two multisets or
two sequences are equal because they hold the same.) An object's fields together are `$fields(h, o)`, equal in two
heaps where the object is as it was; `$cells(h)[o, f] == $at($fields(h, o), f)`, said where either is a term.

`$HeapSucc` is transitive through an anchor (`{ $IsHeapAnchor(a), $HeapSucc(a, b), $HeapSucc(b, c) }`): Dafny's
frame axiom of a function asks it of an anchor and a later heap only, and of every three of a hundred heaps written
one after another the axiom was a million instances.

Fields given a value at every object one after another (the foreign keys an `Add` may change, one for each relationship
of the model) are one step of the heap where no value reads a field given one before it: a fact of any other field is
carried over one heap, not ninety (`BoogiePrinter.Together`).

So a program's declarations grow with its fields, and a procedure's text doesn't: it modifies `$Heap`, however many
fields it or what it calls may write. (With a map for each field, each procedure named every map it might write and
framed each: a program of 1,500 fields and 2,000 procedures was 450 MB of text.) The arrays' cells, the collections'
models and EF's tracker are maps of their own still, a fixed few.
Each field and each of those maps has a declaration in the engine (`HeapMap`: what it is of, a field, arrays' cells, a
collection's model, EF's tracker; the types of its indices after the object; its values' type), made where it is
named. A pass that asks whether a name is a field's or the cells', or what a model's row is, asks the declaration.
- `o.f` reads the heap at `o` and `$F.C.f`, and `o.f = v` updates it, each asserting `o != null` first (CSV1013; `this` needs none).
- A field of non-nullable type is never null once its object is built: each write asserts it (CSV1014), each read
  assumes it (but `this`'s, in its constructor; and but an EF entity's reference navigation, which EF sets, to the
  row it loads or to nothing: [Entity Framework](entity-framework.md)), and a constructor asserts at each return that it set it (CSV1014),
  as is a static one whose initializer makes an object, is a string literal or calls a method whose return type isn't
  nullable (a static one that starts null, `= null!`, promises nothing; an instance one may start so, and an assignment
  in a constructor may set it so: an error only where the object is handed over, or its constructor returns, with it still null),
  unless it is `required`. A specification that reads one assumes it where it is evaluated.
- A function's value has its type (Dafny's consequence axiom): a specification that applies a function whose result
  type isn't nullable assumes the value isn't null, where the function is defined (its receiver not null, its
  precondition holding), as code that calls it does. Not of `this` in its constructor, until it is built. So
  `Spec.Requires(View.Contains(k))` is well-defined where `View` is a getter of a non-nullable type.
- A local of non-nullable reference type has each write asserted not null (CSV1014).
- An instance method is a procedure with `this` (not null, allocated) first; `o.M(...)` asserts `o != null`.
  A virtual call is a call of the static target's contract, which overrides are checked against (see Inheritance).
- A constructor is a procedure on `this`, whose fields are their defaults at entry; it runs the field initializers,
  then its body. `new C(args)` allocates the object, sets its fields to their defaults and calls the constructor. A
  constructor nobody wrote has no contract to be called by, so what it does is done where the object is made (and
  where a written constructor chains to it): each of its class's initializers stores its value in its member (a new
  `List` is empty; a value that doesn't translate is unknown), then its base's constructor runs, called by its
  contract where it is written and the same again where it isn't. A non-nullable member without an initializer is
  unknown, as whoever makes the object sets it. The class's invariant is assumed after that. A constructor that
  chains to `this(...)` skips the initializers and calls the other constructor on `this`, as `base(...)` is called
  (its arguments evaluated first, branching or not). `this` may be handed over (`a[0] = this`, a call with it or on it, a
  property's accessor): whoever gets it takes it for an object of its class, so it must be built there, each
  non-nullable field set and its invariant holding (CSV1015, naming the field). A flag, `built$`, says whether it
  has been: from there on it is an object like any other, so a non-nullable field a call may have written is not
  null, where it is read and where the constructor returns, and a field of an immutable class with an invariant may
  not be written again (CSV1015), as the invariant is relied on already. An object of a derived class isn't built
  while its base's constructor runs, where its own constructor is yet to set a non-nullable field (one with no
  initializer, which would run first) or to establish an invariant: `this` may not leave the base's constructor
  then (CSV1015, naming the derived class). Nor may it leave a constructor where an invariant reads an init-only
  property, which the object's initializer may set after (CSV1015, naming the property). The same three rules hold of
  an immutable class whose fields a function's default measure goes down (Termination), invariant or not. A function a specification in the
  constructor applies to `this` (`Spec.Ensures(Get() == x)`) is of it where it is built, and well-defined only there
  (CSV1012). An object
  initializer's assignments are field stores on the new object (the control-flow graph spells them out).
- A constructor nobody wrote is checked too, though no declaration of its own says so. Where an initializer may fail
  (a call, an index, a division, a dereference: `Engine.MayFail`) or the base's constructor has something to prove, the
  type's instance or static initializers, or its primary constructor, are a unit of their own, `C..ctor` or `C..cctor`.
  Each initializer is read from its own control-flow graph, so one that branches is read as code that does. A lock's
  invariant is proved once, where the constructor ends (CSV1024), not after its initializers.
- A term's checks are made where a statement holds it. So what a statement evaluates and doesn't use (an argument of a
  library call that nothing is said of, a hole of an interpolated string, `_ = a[i]`, an exception's message) is a
  statement of its own, `KEval`: its checks, and no effect.
- A program's top-level statements are its `Main`, verified as `Program.Main`: `args` isn't null, and local functions
  and lambdas in them are units as in any method. Sources with such statements are compiled as a program.
- A conversion the program declares (`implicit` or `explicit operator`) is a call of it wherever C# makes one: its
  precondition is proved, and what it writes is in its caller's frame.
- A collection expression makes what its target type is: an array or a list of its elements, a spread's (not null,
  CSV1013) among them in order; for an interface, a value read as one.
- A method that runs alongside other code (`[RunsConcurrently]`, or started as a task or thread), or reads a field a
  lock guards, is checked for races (CSV1027, and warnings: `Lowering.Races`).

**Ownership.** An `[Owned]` class is in the subset too, with its `[Invariant]`s, as
[objects.md](objects.md#mutable-objects) describes it. A view `Own<C>` is the object it owns (a `Ref`); a procedure
keeps a local `perm: [Ref]bool`, the objects whose views it holds:
- at entry, `this` (in a method of the class that isn't `[Pure]`, and its constructor) and each view parameter, each
  not null, holding its invariant, and none another (views are linear);
- `Own.New(new C(...), out v)` proves the new object's invariant (CSV1015) and adds it; `Own.Drop(v)` removes it;
- writing an `[Owned]` object's field needs it in `perm` (CSV1016), as does calling a method of the class on it, which
  also proves its invariant (CSV1015) and assumes it after;
- a view handed to a call (by value or `ref`) is proved whole (CSV1016) and its invariant (CSV1015), and leaves
  `perm`; a `ref` or `out` view that comes back is in hand again, its invariant holding, and isn't one already in hand;
- at each return, a `ref` or `out` view given back, and `this`, hold their invariants again (CSV1015).

A call changes an `[Owned]` object's fields only where it holds the view: `this`, the views it gets, and objects it
makes. So a procedure that writes such a field ensures it unchanged at every other object allocated before:
`free ensures (forall o: Ref, f: Field :: { read($Heap, o, f) } f == $F.C.f && old($Alloc[o]) && o != this && o != p$v ==> read($Heap, o, f) == read(old($Heap), o, f))`. Its
preconditions are checked well-defined with the views' invariants assumed, as at entry. `v.Obj.Value` in a
specification is the view's object. `Own.ToAcc` and `Own.FromAcc` change nothing here: a view and `Spec.Acc` are one
permission.

**Ownership trees.** An `[Owns]` field of an `[Owned]` class holds an object whose view its container keeps
([objects.md](objects.md#mutable-objects)). Where the program has one, a global `$root: [Ref]Ref` maps each object to
its tree's root: an object whose view is in hand (made, received, given back) is its own root, and what an `[Owns]`
field holds is in its container's tree, and isn't its root.
- `Own.Take(ref c.F, out v)` needs c (CSV1016) and c.F not null (CSV1016); the object comes out with its view, its
  invariant holding, and c.F is null. c's tree splits: the object is a root now, and of the rest of c's tree, a havocked
  `split$` says what goes with it, never c and never what c's other `[Owns]` fields hold (those stay in c's tree, each
  a different object, and different from the one taken).
- `Own.Give(ref c.F, x, v)` needs c and x (CSV1016), c.F null, v x's view, x not c's root (a cycle, CSV1016), and x's
  invariant (CSV1015, "when it is given to its owner"); x's tree joins c's:
  `$root := (lambda y: Ref :: (if $root[y] == x then $root[c] else $root[y]))`.
- Any other write of an `[Owns]` field is CSV1016; a read of one in code assumes the tree fact of what it holds.
- `Own.Tree(x)` in a specification is the set of objects in x's tree.
- A call's frame is the trees it doesn't own: a procedure that writes `[Owned]` fields ensures each unchanged at every
  object allocated before whose root then wasn't the root of `this`, of a view it got, or of an object its precondition
  gives it `Spec.Acc` of (one that takes a predicate says nothing itself: the caller keeps what it still holds) (`old($root[o]) !=
  old($root[this])`), and `$root` unchanged there too; a constructor's `this` is new, so its frame stays `o != this`.
- Where a view's invariant is assumed, so is that its reference fields hold allocated objects, so a constructor called
  in between can't have changed them.

**Read shares.** Fractional permissions (a view is 1, each share ε): beside `perm`, a procedure keeps
`pk: [Ref]int`, the shares of each object in hand less those given away for good. A view is whole, so it may write,
hand itself to code that may, or be given to an owner, when it is in `perm` and `pk` isn't negative (CSV1016).
- A `Shared<C>` is its object (a `Ref`). `Own.Share(ref v, out s)` makes `s` of `v`: one share less with the view, one
  more in hand, so nothing changes. `Own.Unshare(ref v, s)` checks that `s` is of `v` (CSV1016), and again nothing changes.
- `Own.Drop(s)` and a share handed to a call by value give up a share: `pk[o]` goes down by one.
- A share parameter, or a view lent `in`, arrives with its invariant, as one share in hand: `pk[o] := 1`. It may
  alias other shares, but an `in` view isn't a view in hand. Handing either one to a call proves the invariant
  (CSV1015). A procedure's frame doesn't name them, so a call that gets only shares changes nothing of theirs.

**Packages.** A `[Linear]` positional `readonly record struct` is a data value (a datatype) whose views are its fields.
Beside `perm`, a procedure keeps `pkg: [Ref]bool`, the objects whose views are in packages it holds.
- Building one (`new P(v, o)`) proves each view's invariant (CSV1015, "when it is packed into P"), and moves it from
  `perm` to `pkg`. Deconstructing one (`var (v, o) = p;`) moves each view back to `perm`, its invariant holding.
- A package that arrives (a parameter, a call's result, a `ref` or `out` argument) brings its views into `pkg`. Each
  is different from the others and from every view in hand (`Receive` assumes a view isn't in `pkg` either).
- A call that gets a package (by value, or by `ref`) gets its views. Its procedure's frame names
  `$d.P.View(p$x$in)` as it names a view parameter.
- A struct is never null, and neither are its non-nullable references, which each construction checked. Each of
  them is allocated. A parameter's free requires and a result's free ensures say so.

A view moves from one variable to another (`view = back`) with its permission, which is its object's.

**Predicates.** Viper's, over the same permissions (as [objects.md](objects.md#mutable-objects) describes them, and as
Viper's Boogie backend, Carbon, encodes them). Instances are a type of their own, `Inst`, each `[Predicate]` an
injective constructor of its arguments (`i$Seg(from, to, n)`). Beside `perm`, a procedure keeps `pinst: [Inst]int`, how
many of each instance it holds, and `owner: [Ref]Inst`, which instance each folded object is in (`i#none`: none).
- A permission assertion (a precondition, a postcondition, an invariant, a predicate's body) is read left to right:
  `&&` and the branches of `?:` are followed, `Spec.Acc(o)` and instances are permissions under the condition they are
  in, and the rest are facts. In the assertion as Boogie sees it, the permissions read as `true`.
- Received (inhaled: a precondition at entry, a callee's postcondition after the call, an invariant at the loop head):
  `Spec.Acc(o)` is an object not null, not already in hand and folded nowhere, now in hand, its invariant holding; an
  instance's count goes up.
- Given up (exhaled: a callee's precondition at the call, a postcondition at a return, an invariant on the way into the
  loop's head): each must be in hand (CSV1016), an object's invariant holding (CSV1015).
- `Spec.Fold(P(args))` exhales the body (its facts must hold: CSV1019), and its objects, and what the instances in it
  own, are owned by the instance now. `Spec.Unfold` needs the instance (CSV1016) and inhales the body: its objects
  come back (they were owned by it), its facts hold, and the rest of its footprint goes to one of the instances in it.
- A call can change only what it was given. The caller snapshots, before the call, what it still holds (in hand, or
  folded into an instance it holds) and assumes it unchanged after: the `[Owned]` field maps the callee writes, and
  `owner`. Each of these facts has the map's read after the call as its trigger, as every frame has (Calls and
  frames): with the solver's choice, the snapshot's reads are triggers too, and after a few calls each fact is
  instantiated at every object of every state before. (The facts of cells below are left to the solver's choice: a
  cell read before the call is a trigger too, so what an array literal's cells hold is known after a call that
  compares another array's with them, `buf[i] == str[i]`, where nothing reads them after it.)
- A loop that exchanges permissions (folds, unfolds, or calls what gives or takes them) has its invariant's go round
  it: given up on the way in and on each back edge, received at the head with what was held outside it, and at each
  back edge nothing held outside it may have been used up (CSV1016).
- A predicate's body is checked where it is declared, as ghost code: read left to right, each field read needs a
  `Spec.Acc` to its left (CSV1016), and each read is checked not null under the conditions before it.
- As a condition elsewhere (`Spec.Assert(Seg(...))`), a permission means "in hand".
- A constructor exchanges permissions as any call does, about the new object.
- A field of an allocated object refers to an allocated object: assumed where one is read (Dafny's good heap).

**Array cells.** `Spec.Acc(a, lo, hi)` is permission to the cells `a[lo..hi)`, `Spec.Acc(a)` to all of them, and
`Spec.AccRead` a read share of them (Viper's quantified permissions over a range). A procedure that exchanges cells (its
contract names some, it folds or unfolds a predicate holding some, or it calls what takes some) keeps
`cells: [Ref][int]real` (1.0 whole, ε a share) and `cowner: [Ref][int]Inst`:
- one whose contract names cells holds none but those it is given; any other holds every cell, but those it gives (and never more than all of one: a new
  array that comes with its `Spec.Acc` is not held twice);
- writing `a[i]` needs the whole cell (CSV1016); a new array's cells are all in hand;
- received cells are added (and, where it holds only what it is given, weren't whole already); given ones must be in
  hand (CSV1016); folded ones are owned by the instance, and unfolding splits them as objects are split;
- a call that takes cells changes only those it got, and those folded into the instances it got, unless they are still
  in hand, and arrays it allocates: every other cell keeps its value (`assume` against a snapshot taken before it);
- in a procedure that holds only what it is given, calling what may write any array without saying which cells is
  CSV1016;
- a predicate's body may read only cells it has a `Spec.Acc` for (CSV1016), and holds no `Spec.AccRead`.

`Spec.Fresh(r)` is `!old($Alloc[r])`.

**Single fields.** `Spec.Acc(o, nameof(C.F))` is permission to one field (Viper's `acc(o.f)`), of a sealed class
without an `[Invariant]`. Where the program uses them, a procedure keeps `fperm: [Ref][int]bool` and `fowner` (by
field id):
- writing `o.F` (and, in a predicate's body, reading it) needs the whole object or that field (CSV1016);
- giving one field of a whole object splits it: the other fields stay in hand, one by one; receiving the last of them
  makes it whole again; a whole object received holds none of its fields apart;
- a field is folded and unfolded as an object is, and a call keeps a field the caller holds, alone or folded.

**Functions over predicates.** A `[Pure]` or `[GhostFunction]` whose precondition holds one predicate instance (of
its parameters) reads that instance's footprint, and its value survives any change outside it (Viper's functions
over predicates). As Carbon does it, with snapshots: a procedure keeps `psnap: [Inst]int`, a snapshot of each
instance it holds, new where the instance is received or folded (unless a copy is in hand already, whose footprint is
then empty). Such a function is a Boogie function of the snapshot and its arguments, `f$Sum(psnap[i$Seg(from, to, n)],
from, to, n)`, with no definition of its own: at each fold and unfold of the instance, where its precondition holds,
its value for the instance's snapshot is its body, read then (nobody writes a folded footprint, so that is what it
was folded with). A snapshot is the procedure's own state, so a precondition or postcondition that names one is
checked and assumed in the body (at a call, at entry, after the call), not in Boogie's header; `old(...)` of it is of
the snapshots at entry (`psnap$entry`), or, in a caller, of those and of the memory just before the call.

Its axioms (its definition, and its postconditions that read no memory) hold where it is defined: of a snapshot of the
instance (`$snapOf(s, i)`, said only where a snapshot is made or received, with the body's facts), where its whole
precondition holds in the snapshot's state. In its own proof its value goes by another name (`f#own`), defined where the
instance is unfolded and by nothing else: its postconditions' axioms would prove them. What calls it isn't defined there.

A function over a predicate may take more than the instance's parameters (`Key(t, i)` over `Table(t)`): at a fold or
unfold its value is defined for every value of the others. A snapshot has a state too (`$sst(s)`, of the memory's
maps, `$st.m($sst(s))`), in which the predicate's body's facts hold (they did when it was folded: assumed wherever a
snapshot is made or received), and a function over the predicate whose body reads no other snapshot is its body read
in that state: so `Contains(t, k)`, `Key(t, i)` and `Count(t)` of one snapshot agree, where nothing unfolds. One that unfolds its predicate in its body (`Spec.Unfold(Table(t));
return t.Count;`) ensures `result == Count(t)`, so its call in code tells what its uses in specifications read. A loop
head doesn't refresh a snapshot (the loop havocs those it changes, and Boogie assumes the invariants' facts of them),
and `old(...)` in an invariant is of the snapshots at entry, as in a postcondition. Where an instance is inhaled under
a guard that reads a snapshot (`r < Hedges(m) && Mesh(m)`), the guard is kept in a local before the snapshot changes.

A `[Pure]` method whose body is more than an expression is a function too: its body of local declarations, `if`s and
`return`s is one expression (each local a `let` over what follows), its
definition; a body of anything else leaves it a function of its contract alone (its procedure proves the contract,
and gives the function's value). One that reads nothing of the memory (scalar parameters, no field, no array, no call
but `Spec` and `Math`) takes no memory, so its value is the same before and after a write.

A function whose precondition holds more than one instance, or one not of its parameters, is an ordinary function of
the memory (Dafny's), defined by its body; its axioms are about every memory, where the instances' facts needn't
hold, so they're only its definition: its postconditions and range come from its calls, where its precondition is
checked. One whose body reads a snapshot (`Get(p.L)`, of an instance not of its parameters) is a function of its
contract alone. An ordinary function may call one over a predicate.

**Floats.** `float` and `double` are IEEE 754 binary32 and binary64, Boogie's `float24e8` and `float53e11`
(Z3's floating point): `+ - * /` round to nearest (`$fp.add32` and the like, declared
`{:builtin "fp.add RNE"}`), `==` is IEEE's (`fp.eq`: NaN isn't itself, -0.0 is 0.0), `<` and the rest are false at
NaN, a literal is its bits (`$fp.bits32(1065353216bv32)`). An integer converts through the reals (`(_ to_fp 8 24) RNE`
of `real(i)`), a float to the other float type rounds; a float cast to an integer type truncates and must fit, not
NaN, infinite or out of range (CSV1010), its value then the number of SMT-LIB's conversion to a bit-vector of the
type's width (`fp.to_sbv`, `fp.to_ubv`, toward zero), not `int(fp.to_real(trunc(x)))`: of a float's real value the
solver reasons through rationals, and the same proof took it 6 seconds or more than 5 minutes by its random seed.
An integer of 32 bits or fewer becomes a float through its bits (`$fp.ofs32to64`), not the reals, for the same reason.
A cast of such an integer divided by, or times, a constant double (`Scaled`) isn't of floats at all: it is a function
of the integer (`$fp.quotient.`*bits*), with linear facts of the truncated value `t` (`ScaledFacts`): with `x` the exact
quotient, a rational, `x >= t(1 - 2^-53)` and `x < (t + 1)(1 - 2^-54)`, which is where rounding to nearest may cross an
integer. `float.IsNaN` and the other tests
are Z3's, `Math.Abs`, `Sqrt`, `Floor`, `Ceiling`, `Truncate`, `Round` (to even), `FusedMultiplyAdd` exact, `Min` and
`Max` .NET's (NaN if either is; -0.0 below 0.0); `Sin`, `Exp` and the like are values not known. `%` is C's `fmod`: IEEE's
remainder (`fp.rem`) moved by `|y|` to `x`'s sign where it differs, which is exact. Fields, records and arrays of floats hold them as they are (`$E.Single`,
`$E.Double` where the program has float arrays), +0.0 by default.

**Tuples.** A tuple of the subset's values is a value whose elements are functions of it (`$tup.0.int(t)`): `(x, y)`
makes one (a literal at the type it's converted to too), `t.k` reads one, `var (a, b) = t` and `(a, b) = (b, a)` read
every element before assigning any. `t == u` of tuples of integers, enums, chars and bools evaluates the left's
elements, then the right's, and compares them element by element; `!=` is its negation.

**Structs.** A struct of the program whose instance fields (an auto-property's backing field too) are the subset's
values, structs and tuples among them, is a value as a tuple is, its fields its elements in declaration order: `p.X`
reads one, `s.From.X` one of its struct's; `p.X = v` (of a local, a parameter, a `ref` parameter, an array's cell, an
object initializer's; `s.From.X = v` at any depth) makes a new value of the others and `v` and writes it where `p` is,
as far out as the variable (a struct in a class's field written in place is
refused, CSV1901), so a copy is a copy. `default(S)`, `new S()` and a new array's cells are the default value; a
constructor is a procedure giving the value it makes (`returns (this: Ref)`, the default to begin with). A member
that reads `this` is a procedure of it, a value never null. One that writes it (a member, `this` itself, or by calling
such a method on it) has `this` by reference, as C# does: in as `this$in`, out as `this`, `Spec.Old` of the value
in; a call writes the value out back to the receiver (a local, a parameter, an array's cell, a struct's member). A
struct value's integer fields, at any depth, are in their types' ranges. A property pattern (`l is { Price.Amount: > 0m
}`) reads its members, a record struct's positional one (`m is (> 0m, "USD")`) its primary constructor's.

A generic struct (`Wrap<T>`, of type parameters whose values are boxes) is one struct for all its instantiations, as a
generic data type is: its values are of its definition's elements, a `T`'s a box, so `$tupmk.Box` for `Wrap<int>` as
for `Wrap<T>`; a read unboxes (`$unbox.Int32($tup.0.Box(w))`), and making one or writing a member boxes. A box whose
class of equals is an integer's or a bool's box is that box (`$eqk`), so a value that comes back through generic code
(`Get(Of(x))`, of `EqualityComparer<T>` postconditions) is the value.

**Enums.** An enum is an integer of its underlying type (any value of it, not only the named ones); conversions to
and from integers are the integers'. A switch expression no arm of which matches throws
`SwitchExpressionException`: CSV1022.

**Nullable values.** An `int?` (a `Nullable<T>` of an integer type, `bool`, `decimal`, `DateTime`, `TimeSpan`, `DateOnly` or `Guid`) is a reference: `null` where it has no
value, `$nmk.Int32(v)` where it has `v`, one reference per value (`$nmk` and `$nv`, its value, are each other's
inverse; where the type has a range, an integer's, a `decimal`'s, a `DateTime`'s or a `TimeSpan`'s, `$nmk` is
defined on it and `$nv` is within it), so the lifted `==` is the references' (a `DateTime?`'s too, which C# lifts
from `DateTime`'s own operator). A nullable struct of the subset (`AccountKey?` of a `readonly record struct
AccountKey(Guid Value)`) is one too, `$nmk.S$AccountKey(v)` of the struct's value `v`; a record struct's lifted `==`
is both null, or neither and the two values equal as the struct's `==` has them (with the literal `null`, whether it
has a value). Conversions wrap (`null` and `default` are
`null`), `(int)x` and `x.Value` unwrap (CSV1013 where it may be null), `HasValue` is `!= null`, `GetValueOrDefault` an
`if`, the lifted comparisons false where either is null, and patterns (`x is int k`, `x is null`, `x is > 0`) test the
value where there is one. Lifted arithmetic (`x + 1`) is `null` where an operand is, else the operation on the values.

**Strings, as values.** `a + b` of strings is as long as both and has their characters
(one too long throws OutOfMemoryException, a path not followed); `==` of strings in a specification gets the fact a
comparison in code does (of one length and different, they differ somewhere).

**LINQ.** LINQ to Objects is read member by member as its definitions (`Bcl/Linq.cs`) say
(Lowering.Linq): a source the verifier indexes (an array, a List, a list interface, a string's chars) is a sequence
of a length and elements, read where the call is (not null, CSV1013). Where it is read, the elements of a collection or
a sequence of a type that has no null are not null, all of them (`OfElementType`; checked where each was put in, `Lowering.Filled`); an array's are
what the heap holds. So are the elements of a sequence of which only the type is known (`SomeOf`: what a lambda that
is called gives, where its own procedure shows it returns none; a query's rows), and what a library's call gives in a
lambda (`QuietValue`), by its result's type. That is where a lambda's argument gets it from: a parameter the lambda gives no type (a query
clause's range variable too, which C# types without its nullability) takes what it is given, and the lambda's body
is checked with that, so `rows.Where(r => r.Id > 0)` and `from r in rows where r.Id > 0 ...` are one thing, proved
over a `List<Row>` and reported over a `List<Row?>` or an array that may hold null (CSV1013, at `r.Id`). A lambda a
definition applies inside `c ? a : b`, or to the right of `&&` or `||`, is checked where C# would evaluate it
(`Under`). A static method group (`char.IsAsciiLetter`) is
the lambda it stands for. `Select` maps it (with an index too), `Where` (with an index
too) and `Distinct` filter it (a running count `c` of the matches and each match's index `ix`, increasing; over elements
written out, that the match at `j` is the `c[j]`-th, for each literal `j`), `Take` and
`Skip` keep the first `n` or the rest (`n` clamped to the length), `TakeLast` and `SkipLast` the last `n` or all
but them, `TakeWhile` and `SkipWhile` up to the first element the predicate rejects or from it on (its index a
fresh variable, of its definition), `Reverse` reads it backwards, `Append` and `Prepend` add one, `DefaultIfEmpty`
gives one default for an empty source, `Concat` puts one after the other and `Union` is the `Distinct` of that,
`Intersect` and `Except` keep the first source's first occurrences that the second has, or hasn't, `DistinctBy` the
elements whose key no earlier one has, `OrderBy` and `ThenBy`
permute it stably in their keys' order (a bijection `p` and its inverse; keys are ordered where they are integers or
chars), `Zip` pairs two, `SelectMany` flattens (running offsets, monotone, and each element's outer index), `Join`
filters the pairs of a flattening (a nullable key that is null matches nothing), `LeftJoin` adds each outer element
no inner one matches, with none; `Count`, `Any`, `All`, `Contains`, `First`, `Last` (and `OrDefault`), `Max`, `Min`,
`Sum` (every partial sum in range, CSV1001, as .NET adds them checked), `Average`, `MinBy` and `MaxBy` (the first
element whose integer key is least, or greatest; null of no elements, where their type has one) and `SequenceEqual` read it, their definitions' preconditions
CSV1001 (an empty sequence has no `First`); a List's `Find`, `FindIndex`, `Exists` and `TrueForAll` of a pure lambda
are its first match (or the default), the first match's index (or -1), `Any` and `All`; `Index` pairs each element with its
index; `ToDictionary` is a dictionary of the library's (what's in it unknown), its definition's precondition checked
(no key null or an earlier one's, CSV1001); `ToArray` and `ToList` copy it into a new object, and `ToHashSet` makes a
new set whose members are what some element is (as many as the elements where no two are the same, else fewer, and
some where there are any). Each is a reference not allocated before whose cells or models are assumed to be what it is
made with (`KNew`'s cells, `KNewCollection`), as a new array's are: no map is written, so a copy changes nothing a
list behind an interface holds. A sequence of unknown origin (an `IEnumerable<T>` parameter, a field's, a call's result) is read as a value of the
state, nothing written: a static check (CSV1037, `StaticChecks.Sequences`) has every sequence that would write as it
is enumerated enumerated where it is made. A double `Sum` adds in order from 0.0, rounding at each step; a `decimal` one from 0,
each sum as decimal `+` gives it (`$dround`). A `foreach` over a query, or over a list interface of any
expression (a parameter, a property, a call's result), reads it into a map where the loop starts, unless the loop may
change what it reads (Queries read step by step, below); `GroupBy` (with a result selector of the key and the group too) gives each key's first element's index, a
selector reading its `Key` and `Count()` (exact: a running count of the source's elements of that key; a database's
are bounds); over a database's `GroupBy`, each group is its key's first element's index, its `Key` that element's key, and a `foreach`
over it the source's elements of that key, as read when the groups were (LINQ to Objects' groups are values, below). Lambdas are inlined where they are pure
expressions (anonymous objects and tuples in them are tuples, made by a function of their parts); the running counts
and permutations are maps havocked where the call is, their definitions assumed, so a call in a loop gets new ones each
time round. Query syntax (`from s in xs let b = ... where ... select b`) is the calls it is. A `GroupJoin` whose rows
keep their matches (`from c in cs join o in os on k(c) equals k'(o) into g select new { c, g }`) is read like any
other: each row a tuple whose part is the sequence made for that row's matches (below), which a loop over `row.g`
or a member called on it reads. The members not named here are not translated (CSV1902).

**A comprehension for each element.** A definition's body may yield a comprehension or a group for each element
it binds (`GroupBy`'s groups, `GroupJoin`'s matches), and a lambda's body may call a member on its element's own
list (`r => r.Parts.Count(p => p > 5)`, read by the member's definition where the reader applies the lambda,
`NestedValue`). Such a comprehension is compiled once, for every element: the bound indices it is under are a
list (`_lift`), each map made for it is one map of those indices and of its own together (`LinqMapTerm`:
`ix[r, i]`, not `ix[r][i]`), and each fact said of it is one quantifier of the bound indices and of its own
variable (`Lifted`: `forall r, i :: ...`), used of the applications of the map a proof names. That is Dafny's
shape, a function of several arguments and a quantifier of them all. In the terms, the quantifier of `r` is
marked one block with the one of `i` (`KQuant.Block`), whose triggers are the block's; the map at the bound
indices is `part(ix, r)`, and the types of the indices it has yet to be given are those its declaration has past
the bound ones (`KLocal.Indices`): read at one, it is `ix[r, i]`, and where it is a value, the map
`(lambda i: int :: ix[r, i])`. A map of rows makes each row an array of
its own: the solver compares two rows as arrays, reads both where they differ (`array-ext(ix[r1], ix[r2])` in
its trace), and those reads are elements no proof named, of which every fact of the comprehension is then an
instance. A failing proof over a count for each outer element ran until its time was up that way. The comprehension's term carries the indices
(`qry$N(a)`, `grp$N(a)`), so reading it at another element is a substitution (`QryWith`), and a comprehension's
body is read once at a bound index and carried to a filter's or a flattening's index the same way
(`CompileShape`); nothing is read twice. Nothing is checked in a lambda's body read as a term (`TermOnly`): its
own procedure shows what the body must, called at an arbitrary element (above), which reads the yielded group's
or comprehension's lambdas there too (`CheckRest`). What a carried comprehension reads later (a `For`'s body, read
when it is compiled) is read under the indices it was first read under, so that a lambda in it that reads the
outer lambda's parameter (`xs.SelectMany(x => ys.Select(y => x * y))`) makes a term of those indices, which the
substitution then carries too. And what a definition's `Spec.Forall` says of no index (a `Q.Scan` of the whole
source, in `Sum`'s "every partial sum is in range") is read once, before the index is bound: read under it, it
would be one of each index.

**Objects made for each element.** A lambda whose body makes an object (`MadeBy`: a positional record's
constructor, or a constructor that runs only initializers with an initializer of auto-properties, each value pure) is
read as any lambda the reader applies, and where it is applied under bound indices it gives a map of objects, one of each
(`MadeOfEach`): not null, not allocated before, each the object of its indices alone (a map from an object back to
each index), with the properties the lambda gives them, of that element. What is allocated afterwards is what was
and these objects, written once the comprehension has been read (`MadeAreAllocated`); two lambdas' objects, and
two readings', are apart because each is made outside what the one before it allocated. Where a lambda's
applications are checked, at an arbitrary element on a path of its own, the lambda's own procedure makes the
object, so what its body must show is shown of the element it was given. A constructor that runs only initializers
(`InitializersRun`) is one nobody wrote, or an empty one, of the class and of each base the program declares, as
`ImplicitConstructor` reads it where the object is made by a statement: a member the object's initializer doesn't
set is its own initializer's value where it has one, and its type's default where it has none. A value is a
function (`Pure`), or it makes an object and nothing else (`MakesOnly`), written in the lambda or in the class: a
class of the program's by such a creation in turn, which is made as the lambda's own object is (`MadeIn`, a second
map of objects, each outside what was allocated and what the comprehension made before it); or a library's
collection by a constructor that has a contract (`new List<T>()`, and `[]` where C# makes it with one), a new
object of which the contract's postconditions hold and its preconditions are checked. A class with a constructor
that has a body, or an initializer that calls what writes, makes an array or copies a collection, isn't read so:
its lambda is a delegate the library calls, which may change anything and gives elements nothing is known of. In
a database query's `Select` (`MadeSequence`) a value that makes an object isn't read either. The hand-written case for `Select` is a
database query's only.

**Groups and sequences as values.** A group (`IGrouping`, Boogie's `int`) is a value with a key, a length and
elements: `$grp.key.T(g)`, `$grp.len(g)`, `$grp.elem.T(g, i)`. One `Q.Group` makes (`GroupValue`, where its term
leaves the reader: `Leaving`) is a value of its own for each index it was made under, with those three said of it,
each used where it is read (its own term the trigger); one a method is given is a value nothing more is known of,
with one element at least (`Q.Group` throws on none). So `g.Key`, `g.Count()`, a `foreach` over a group and a
lambda's procedure called with a group all read the same functions. A comprehension a lambda takes as an
`IEnumerable<T>` (`(k, g) => g.Sum()`, `(x, ys) => ys.Count()`), or that a row keeps (`new { c, os }`), is
likewise an object made for it, marked `$seq.made(s)`, with `$seq.len(s)` and `$seq.elem.T(s, i)`
(`SequenceValue`); a sequence a method is given, or a tuple's part, has those where it is one made. Where a call
has what only the reader reads and the reader can't finish (a lambda's body it has no term for), the call is read
as it was before definitions were (`_declinable`, what was written for it taken back). The cases of
`Lowering.Linq` for groups and joins are a database's now; LINQ to Objects has none of its own for them.

**Quantifier weights.** A fact that names a new element of each element it is used of (`Unseen`'s witness: where
an element isn't the first of its value, `seen[j]` is an earlier one that is) is an instance generator: each
element it names is one every fact of the source's elements is then used of, this one too. It carries a weight
(`{:weight 16}`, `Late`: the quantifier's `Weight`), so the solver uses it late and only of terms made in few steps: a failing proof over a loop of groups
then ends in under a second, not in the time limit.

A member of one expression that makes a list (`public IReadOnlyList<Guid> Items => lines.Select(l => l.Item).ToList();`)
is no function, as each call makes a new list, and can state no contract. Of each collection its expression names (a
field of its object, a parameter), that its result has as many elements is a candidate postcondition: checked where it
returns, as a loop's inferred fact is at its back edge (Houdini), and assumed after a call of it while it holds
(`Items.Count == lines.Count`, at that moment); where it doesn't (a `Where` keeps fewer), nothing is said, and no one
is the worse. So is what a returned list interface is: where each expression a member returns is a list by its type (or
each an array), `public IReadOnlyList<Part> Parts => parts;`, that its result is a modeled collection (an array) is
such a candidate, and a caller's `Parts[0]` and `Parts.Count` read the list. A candidate the solver doesn't decide in
time is left out too, where the method is otherwise undecided: it and the callers that assumed one are verified again.

**Entity Framework.** EF Core is read with a model of it (`EfModel`: entities, keys, unique indexes,
query filters, navigations, tokens; Lowering.Ef, Lowering.EfTracker):
- A query on a context's `DbSet` (or `Set<T>()`, through `AsNoTracking`, `IgnoreQueryFilters`, `AsTracking`, tags) is
  LINQ over the table as it is when the query runs (an `...Async` operator awaited where it's called is its operator,
  read after the await): a sequence in no order the database promises, of entities (`$isa`) not null, each a different
  object, no two with the same key or the same value of a unique index, each through the entity's query filters
  unless ignored. Its lambdas are the database's: strings compare by its collation (as having the same `$ckey`: an
  equivalence, which equal strings are in, with no axioms for the solver to go round) unless the only providers are
  ones that compare them exactly. That no two rows have a key is a map from a key's values to a row's index
  (`of[key(rows[i])] == i`), one fact a row where a fact of each two would be one a pair. `First` and `Last` keep a row by
  its place: unless the query is ordered by a key (or a unique index), at most one row may match (CSV1031). A `Join`
  on keys the database and .NET compare alike is LINQ's, in no order.
- Rows read without tracking are new objects (allocated where read); a reference navigation not included is null
  (whatever its type says: a navigation of a non-nullable type is read as it is, never assumed not null, so
  `order.Customer.Name` of a row read without its customer is CSV1013), a
  collection one as its initializer made it (a new empty `List`, or null), but where an Include path loads its type.
  An included reference is the row its foreign key names (or null, where the key can be), an included `List` (or
  `HashSet`) holds the rows whose foreign key is this row's key, each through its type's filters, new objects each, and so on down a `ThenInclude` path; a path that follows
  a navigation back by its inverse (or one the model doesn't pair, back to the type it left) is CSV1032. An await leaves their columns as they were where no other code reaches them (the
  method lets none out: `EntitiesStayHere`): the columns of the entities the method's code can reach, those of its
  expressions' types and what their navigations lead to, not the whole model's. Which objects are a read's rows is a
  map of its own, and which row an object is (the inverse of the rows' map) is stated of an object that is one, at
  the question whether it is: so the question, asked of any object (is it allocated, was it read), makes no term for
  a row, whose included objects would be asked the same without end.
- Rows read with tracking may be instances the context tracked already, as the program left them: what LINQ says of
  them (a filter's predicate, an order) holds only where the context tracked no entity of the type before
  (`Known`), and the count's bounds and the results' definitions whatever they hold, one row at most among them
  where a filter fixes the key or a non-nullable unique index (`AtMostOneRow`). Their
  includes are as without tracking where the context tracked none of the types the paths load either. They are
  tracked from here on. `DbSet.Local` is what the context tracks of a type and doesn't delete, once each.
- The change tracker is state of the program's (`$F.$ef.State`: how each context tracks each object, `$F.$ef.Unsaved`,
  `$F.$ef.InTx`), which a call changes where its code does, and an await doesn't (a context is this code's alone while
  it runs, CSV1036); and the method's own record, none at entry: a failed save or rollback, a save outside a
  transaction, rows `ExecuteUpdate` changed behind the tracker, rows read without tracking and their tokens. `Add`,
  `Attach`, `Update`, `Remove`, `Entry(e).State =`, `SaveChanges`, `Find`, `Entry(e).Reload`, `CurrentValues.SetValues`, `Reference(...).Load`, `Database.BeginTransaction`,
  `CurrentTransaction`, a transaction's `Commit`, `Rollback` and `Dispose`, `ChangeTracker.Clear`, `ExecuteUpdate` and
  `ExecuteDelete`, a write of an entity's column, and what a call of the program's may do (break a context, save, bulk
  update: read from its code) are checked (`Lowering.EfTracker`): CSV1033 (another tracked instance with the key or an alternate key's value,
  an `Update` of a graph, a context done with, a stale row written), CSV1034 (a token changed since read), CSV1035 (two
  saves outside a transaction, a transaction begun with one open, a commit with changes not saved).
- A database query's lambdas are checked translatable (CSV1032: a call of the
  program's, a property computed in C#); such a query throws where it runs, so what it gives isn't known. An operator
  that compares what the database and .NET don't compare alike (strings by collation, rows by every column), and
  `RightJoin`, say nothing of what they give, as a library call. `Distinct` and `Contains` of values
  compared alike are LINQ's (`Distinct` in no order); a join on nullable keys matches none that is null. With SQL's
  nulls (`UseRelationalNulls`), `==` and `!=` where a nullable value is null are unknown, for each comparison. A row
  version written is CSV1034 where it's written. CSV1036 is the static check's, as for every method Boogie verifies.
- A compiled query (`EF.CompileQuery`, a static readonly field of this file) of a value, called, is the query its
  lambda writes, on the arguments; of a sequence, a library call that says nothing of its rows.
- A call EF translates to SQL in a database query's lambda that the kernel has no function of (`c.Name.ToUpper()`)
  is the database's function of its arguments (`$db.`*member*), apart from C#'s: SQL's `UPPER` needn't be .NET's.
- With SQL's nulls (`UseRelationalNulls`), objects compared in a database query's lambda (`o.Customer == c`) are SQL's
  unknown where one that may be null is, as strings and nullable values are; against the literal null, `IS NULL`, exact.

**Opaque library values.** A `DateTime` is an `int`: a field holds it, a parameter takes it, a call gives it, and an
EF concurrency token is compared by it. That int is its `Ticks` (0 to `DateTime.MaxValue`'s; a `TimeSpan`'s, a
`long`'s range), so `==`, `!=`, `<` and the rest of two `DateTime`s, or two `TimeSpan`s, compare it, as .NET's do,
and `.Ticks` is it. `DateTime ± TimeSpan`, `DateTime - DateTime` and `TimeSpan ± TimeSpan` are the ticks' sum or
difference: past `DateTime`'s range they throw an `ArgumentOutOfRangeException`, past `TimeSpan`'s an
`OverflowException`. The methods those operators are do the same: `d.Add(t)`, `d.Subtract(t)` (of a `TimeSpan` or a
`DateTime`), `d.AddTicks(n)`, `t.Add(u)`, `t.Subtract(u)`; an expression function may call them. `MinValue`,
`MaxValue` and `TimeSpan.Zero` are their ticks. Any other property of such a value (`d.Year`, `d.DayOfWeek`,
`t.Days`, a `DateOnly`'s `Month`) is a function of it, `$vp.System.DateTime.Year(d)`, within its type's range, of
which nothing more is known: the value is all there is to it, so `d.Year == d.Year`. A `DateTime`'s `Kind` isn't
one, as its ticks don't say it: it is unknown at each read (CSV1900). Their other operators and methods are
not translated (CSV1902). A `DateOnly` and a `TimeOnly` are kept so too (a day's number, a time's ticks, within
`DateTime`'s range): held, handed on and compared, nothing more. A `Guid` is an `int` too, of which `==` and `!=` are
all there is: `Guid.Empty` and `default(Guid)` are 0. `Guid.NewGuid()` gives a Guid there wasn't, as `new` gives an
object there wasn't: every Guid `g` has an object, `$guid.obj(g)`, a Guid there is is 0 or has its object allocated,
and `NewGuid` gives one that isn't 0 whose object it allocates. A Guid in a parameter, in a variable (its `where`
clause, as Dafny's `$IsAlloc`), in a static field (a `free requires` and `free ensures`), in a call's result or in a
column EF reads or generates is one there is, so a new one is none of them; a struct's, a tuple's and a nullable's
Guids are read the same, and an object such a part is, is null or allocated. What the heap holds is there too, by its
kind (Dafny's `$IsAlloc`, of each type constructor), in every state, as Dafny's heap is a good one wherever it is
forgotten: a `where` clause of each map, which Boogie assumes at a procedure's entry, after a call that modifies the
map and at the head of a loop that does. An allocated object's field (the field's map), an allocated collection's
elements, members, keys and values, and an allocated array's cells (each model's map): a Guid is one there is, a
reference null or allocated, a box either. What a context tracks is allocated (the tracker's map). (All of this as `where` clauses
is said where the program makes new Guids. In every program, that a reference an allocated collection or array holds
is allocated is a `free requires` of each procedure that reads the map, and a `free ensures` of one that writes it
(`$held.K(map, $Alloc)`, as `$there.heap` is of the fields): a call's frame is of the objects allocated before it, so
without it a list's other elements are not known to be as they were after a call that changes one. It is said per
procedure, not as the map's `where` clause, which would put a quantifier into every proof: a lemma of products, which
the solver's nonlinear arithmetic decides only undisturbed, went from half a second to no answer. (So is a
method's own record of the tracker, `ef$failed`, `ef$read` and the others: the statements that begin it at entry
are left out of a method none of whose other statements reads it.) An entity a
context tracks is allocated in every program too, and so is a row a tracked query gives, from the query on.) The parts of a
struct's, a tuple's or a nullable's value that is allocated, which one a collection holds is: `$there($Alloc)`, said
where `$Alloc` is declared and after each write of it (`$there(a) && a[t]` gives each part of `t` there in `a`). So a
new Guid is in no list, set, dictionary or array, bare or in a typed id, at any depth. What a collection interface
reads of an object that is neither an array nor a modeled collection (`$oitem`) is a value of the state: before each
allocation and each call that may allocate (`$Alloc` among what the callee modifies), `$there.state(s, $Alloc)` says
that the state then holds what is allocated then, so what is made next is none of it (a nonce is fresh where it isn't
among those used so far). It is said of a state an item is read in, `forall s, r, i :: { $oitem.K(r, i, s) } s ==
$st(...) ==> $there.state(s, $Alloc)`: the state's term is an application to every map of the program, which the
solver would otherwise have to consider on every path, read or not. After a write the state is another, and what it
holds may be what was written. An `IEnumerable` that is no collection is code: what it yields is
a call's results. A loop that allocates forgets `$Alloc` at its head, where the objects the procedure's variables
hold are still allocated; a Guid's object is too, `forall g :: { $Alloc[$guid.obj(g)] } before[$guid.obj(g)] ==>
$Alloc[$guid.obj(g)]`, so a Guid made in an iteration is none there was when the loop was entered, and, by the maps'
`where` clauses, none an earlier iteration left in the heap. These facts are stated only in a program that names `NewGuid`. `Spec.Fresh(g)` in a postcondition
is `g != 0 && !old($Alloc)[$guid.obj(g)]`: the method made it. `x.CompareTo(y)`
of integers, decimals, `DateTime`s and `TimeSpan`s is the sign of `x - y`, and `char`'s ASCII tests
(`char.IsAsciiDigit`, `IsAsciiLetter`, `IsAsciiLetterUpper`, ...) are ranges of the code. Its tests of a Unicode
category (`IsLetter`, `IsDigit`, `IsUpper`, ...) are `[Pure]` stubs: functions of the character, of which nothing more is said;
`char.IsWhiteSpace`'s stub says exactly which characters it holds for.

**Decimals.** A `decimal` is an `int`, its value in units of 10^-28 (every decimal is *m* / 10^*e*, |*m*| < 2^96,
0 <= *e* <= 28), so comparisons are exact. `+` and `-` are `$dround` of the exact result, and `*` and `/` are
`$dq(n, d)` of the exact result *n* / *d* (in units, *a* · *b* / 10^28 and *a* · 10^28 / *b*): the result itself where
it is representable (`$drep`, *m* / 10^*e* for some *e*), else a rounded value of its sign, as .NET's, whose rounding
depends on the exact result alone, and within `decimal`'s range where the exact result is within half a unit of it
(past that the operation throws). A `decimal` parameter, result, local and struct's part is within that range, as an
integer is within its type's. A sum or a difference that isn't zero doesn't round to zero (a whole number of
units under 2^96 is representable), so `total - fee > 0m` where `total > fee`; `(total - fee) + fee == total` isn't
known, as either may round. Past `MaxValue` they throw an `OverflowException`. `%` is exact (`cs#remI` of the
units), and `/` or `%` by zero is CSV1009, as for integers. An integer converts exactly. `Math.Max`, `Min` and `Abs`
are the integers' (`Abs` can't overflow: the range is symmetric).

**Static lists of constants.** A `static readonly` field or get-only property of type `IReadOnlyList<T>` or
`IReadOnlyCollection<T>`, whose initializer makes an array of at most 32 constants of an integer type or an enum,
holds them for good, if nothing else assigns it and no code in the program casts, tests or matches anything to a type
that could change it (an array of integers or enums, `List<T>`, `IList<T>`). Each read then assumes its count and its
elements, so `Early.Contains(state)` says which states those are.

**Record structs.** A positional `record struct` of the subset (`readonly record struct OrderId(Guid Value)`) is a
struct: its primary constructor gives the struct of its arguments, and its `==` compares its fields, each as
`EqualityComparer<T>.Default` does (integers, `DateTime`s, `Guid`s and data of value equality as values, a string's
contents, a decimal's value, a record's own `==`), unless it declares its own `Equals`. A struct's field of a non-nullable
reference type is not null where code reads it, as C#'s nullable analysis has it (`default(S)`'s is).

**Operators.** A user-defined operator (`public static Price operator +(Price a, Price b)`) is a static method of
the program's, and `a + b` a call of it, of its contract: a precondition there (`Spec.Requires(a.Currency ==
b.Currency)`) is checked at each `a + b` (CSV1001).

**Value objects.** A sealed record class that isn't data (its state not its constructor's parameters: a private constructor that
validates, get-only properties) is a class of the program's. Its `==` is C#'s: the same reference, or neither null
and each field equal (integers and enums, strings by content, decimals, dates, record structs, data, other value
objects). Where the record declares its own `Equals`, its `==` is the same reference or that `Equals`: its function,
where it is one (an expression with no effects), else a value not known; with `null`, whether it is null (nothing
equals null: `Equals`' law). `[Sensitive]` on it, or on a member, is the taint analysis's to follow, and changes nothing
here. `string.Empty` is the empty string.

**Library nullness.** A library member's non-nullable result is not null, an out
parameter `[MaybeNullWhen(b)]` is not null where the member returns `!b` (in a collection stub's procedure too), a
`[NotNull]` argument is not null after the call, a `[NotNullWhen(b)]` one where it returns `b`, and an argument for a
parameter that isn't nullable is checked (CSV1014). A null check's message says where the null may come from (a
parameter declared nullable, a call that may return null, a call between a check of a field and its use).

**A verified library's members.** A library's spec assembly gives each of its members the header its own proof gave it:
the stub's clauses, and `[SpecHeader]`'s default frame and written maps (`MemberHeader`, `Contract.Header`). A call is a
call of that procedure, with a stub or without (`Lowering.LibraryStub`): it modifies the maps the header names, by the names of
their `[Model]` functions, within the frame (`FieldEffects.ByHeader`). `$Hidden`, the state no model gives, changes where
the header says so. The library was a closed world: what it runs of its own, of a delegate or of an interface of its own is in
the header, and what it couldn't know, that the program has a class below one of its parameters' types, is added here
(`FieldEffects.RunsOwnCode`). A type has a header too where its objects' overrides or interface members change something
(`FieldEffects.LibraryObjectRuns`): a value of it made a string, or disposed of, may change anything. A clause no stub can
say is an obligation nobody could meet, and the header says whose: a body that calls such a member is refused
(`Lowering.RefuseUnsaid`, CSV1902), and so is a class that implements it (`Engine.UnkeptContracts`, CSV1018).

**Library calls without a stub.** A library member with neither a stub nor sources is a library call: what it is
handed decides what it may change. It may write the arrays it's handed (any of the element maps, then) where the
Engine's analysis says it may write memory (`MayWriteHeap`), and anything where what it's handed may run
the program's code or reach a model (`WritesFieldsAt`: `$havoc`); nothing else. One handed a `Func` or an `Action`
(`Array.Exists(a, x => x > 0)`) may call it on anything: the lambda's body is verified for every argument, and what
it may change changes. A lambda of the library's own delegate type that it runs alongside (`ThreadPool`'s
`WaitCallback`, a `Timer`'s callback) may run at any moment from then on, so it may only be one that changes nothing
(CSV1027); a `Func` or an `Action` run alongside (`Task.Run`, a continuation) is a task's (see Tasks). Its `ref` and `out` arguments and its
result are values not known, not null where they're declared so; its receiver mustn't be null (CSV1013). A library
object (`Random`) is a reference, its `new` a new one; an argument boxed to `object` for it is evaluated as what it is.
So is a library interface of none of the kernel's models (`IServiceProvider`, `IServiceScopeFactory`, a
referenced project's; a generic one too where it is not `System`'s or EF Core's own, as `ILogger<T>` and `IOptions<T>`
are): a call through it may run any implementation, the program's too, so it may change anything.
Where exceptions are seen it may throw, once it has done what it does (a fork to the handlers). A collection's element
written with a value that branches (`d[k] = c ? a : b`) is its setter's call, of its receiver and index as they are
then. Under cell permissions (`Spec.Acc`), where it's handed only arrays, scalars and strings, all the cells of each
array it's handed must be held (wholly where it may write, CSV1016), and only those arrays' cells change; handed any
other object there, one that only reads is as anywhere, and one that may write arrays may write those it reaches
through that object, whose cells the method can't hold: CSV1016. `Mem`'s cells are no array's: no library call reaches them.

**Manual memory.** ATS's views of `Mem`'s cells: the cells are the element maps' rows at
`null` (`$E.Int32[null][a]`), and a view holds permissions to its cells as `Spec.Acc` holds an array's (array mode).
A `Ptr<T>`, `PointsTo<T>`, `ArrayView<T>`, `ArrayHole<T>` or `FreeGc<T>` of scalars is a value whose ghost properties
are functions of it (`$mem.Addr`, `$mem.Length`, `$mem.Index`, `$mem.Value.Int32`, `$mem.Elems.Int32`); a `Seq<T>` of
scalars is an `[int]` map. A view parameter holds its cells (`[Addr, Addr + Length)`, one for `PointsTo`, a hole's all
but its index): a `Spec.Acc` of them in its method's requires, and in its ensures where it's lent (`ref`, `in`) or
given (`out`, a result), so two views in hand are of different cells, and a call changes only the cells it gets. A view
that comes into hand (on entry, from a call, from `Mem`) says what its cells hold: its `Value` or `Elems` is the
memory there. `Mem`'s operations are its contracts, lowered at their instantiation: `Alloc` and `AllocArray` grant new
cells (not held before) and write them, `Read` and `Get` read the view, `Write` and `Set` write the view and the
memory, `Free` and `FreeArray` give the cells up, and `Split`, `Join`, `TakeOut`, `PutBack` (and `LengthIsNatural`)
trade views without touching memory; `p.Offset(k)` is `Addr + k`. Their preconditions are CSV1001. A new view's room is
said at the first cells of the views granted before it too (two intervals overlap only where one starts inside the
other). The cells live (`$live`) are those held on entry and those `Mem` grants, less those it frees: a view given
back (`ref`, `out`, a result) is of live cells. Linearity (a view used once, given back) is the analyzer's (CSV0001 and on); a call
that gives one view by `ref` twice is that error (CSV0007), and goes no further.

**ref and out parameters.** A `ref` parameter comes in as `p$x$in` and goes out as `p$x` (a requires, and `old`, read
`p$x$in`); an `out` one only goes out. A `ref` or `out` argument is a local or a `ref`/`out` parameter, which the call
assigns, or an array's cell or a struct's member: a variable of the callee's, copied in and written back after the
call, which is what happens where the callee doesn't touch arrays itself (one that may is refused, CSV1901). Two arguments by reference that might be the same cell or variable are
CSV1020.

**Parameters the body assigns.** Boogie's parameters are constants, so a by-value parameter the body writes is a local
of the body, `p$x$v`, which starts as `p$x`. The contract is read of the parameter: a precondition, and `old(x)`, are
of its value at entry. A postcondition is checked at each return of the local (the
parameter's value then). Callers don't see that value, so a postcondition that names such a parameter (outside
`old`) isn't one they assume. A lambda that reads one reads its own input, the value when it runs (the parameter
isn't steady, so the lambda's postconditions don't name it); one a lambda or local function writes is, like a local
it writes, forgotten after each call that may run it.

**Strings.** As [the semantics](semantics.md#strings) says, a string is its value: a `Ref` (so that null is one), with
a length `slen(s)` and UTF-16 code units `sat(s, i)` in `0..65535`, functions of the value. A literal is a unique
constant of its own, not null, of its length and characters. `a + b` is `scat(a, b)`: not null, its characters `a`'s
then `b`'s (null counts as empty); a concatenation too long for a string throws, which ends the path. `==`, `!=` and
ordinal `Equals` compare values; where two strings are compared, two different ones of one length differ at some
index (`sdiff`), so a string is its characters. `s.Length` and `s[i]` are checked not null (CSV1013) and in bounds
(CSV1003). A `[Pure]` member of string with a stub contract (`Substring`, `IndexOf`, `Contains`, `StartsWith` with
`StringComparison.Ordinal`, ...) is a Boogie function of its arguments, its postconditions axioms where its
preconditions hold, its non-nullable result not null; a call checks its receiver (CSV1013) and its precondition
(CSV1001). A string as an object (`(object)s`, `ReferenceEquals`) is a reference whose contents are `$strOf(o)`:
the same object is the same string; equal strings may be different objects. Other library members of string (`ToUpper`, `Trim`, `Split`) are, in code,
library calls whose results aren't known (not null where declared so); a specification reads only the `[Pure]` ones with stubs.

**Quantifiers in code.** A `Spec.Forall` or `Spec.Exists` in code (a `[Pure]` or ghost function's body) is
mathematics, read as the source has it; its body's checks (null, bounds, division, a function's precondition) are
asserted for every value in its range, under the conditions before them. A collection's element there (`xs[i]` in a `[GhostFunction]`'s body, a
dictionary's `d[k]`) is its model's, checked as its indexer is: the collection not null, the index within it
(CSV1003) or the key in it (CSV1001).

**Inheritance.** A class of the subset may derive from another, and have virtual, abstract and override methods (an
override only of the program's members, an abstract member's contract from its contract class), as
[objects.md](objects.md#object-oriented-code) says:
- a call is of the member as bound there: its procedure, whose contract every override keeps (behavioural
  subtyping); an abstract member is a procedure with no body;
- an override inherits its bases' contracts: their postconditions always (where it weakened the precondition,
  promised only where the base's held on entry: `old(requires) ==> ensures`), their precondition when it gives
  none; a base's contract names its parameters, which are the override's by position;
- in its `$wf` procedure, where its own precondition isn't assumed, an override's precondition follows from each
  base's, and its `Spec.Modifies` lies within theirs (CSV1018);
- a member of the program's that may be overridden (an interface's, abstract, virtual) and gives no `Spec.Modifies`
  has Dafny's default frame, no object (`Contract.Default`, set in `Engine.ContractOf`; `FrameDefault.Self`, its own
  object, for a setter and an event's accessors); a body that overrides or implements it inherits that frame
  (`Contract.Inherit`, `Lowering.FrameOf`) and is held to it as to a written one (CSV1017), and one that says more
  is CSV1018 (`Contract.BaseDefaults`). A member a call may dispatch modifies every map, its frame written or
  default (a body not seen may write any field of the frame's objects), and its frame conditions keep the objects'
  state outside the frame; under a default frame, but for the maps EF's own operations write
  (`KProcedure.FrameIsDefault`, `Lowering.WrittenByEf`: the tracker's, generated keys, row versions), which no
  frame is asked of. Not a member that overrides or implements a library's (but one whose spec assembly gives its default frame), nor a `[Pure]`, a
  `[Trusted]` or an `[Owned]` class's: those are as their stubs, definitions and views say, and without a frame a
  virtual member's procedure modifies everything (an override not seen may write anything);
- `base(...)` in a constructor calls the base class's constructor on `this`; a new object's fields, inherited ones
  too, are their defaults; a constructor ensures the non-nullable fields it sets aren't null.

- interfaces of the program's (abstract members and constants only, their contracts from a contract class; `[RunsConcurrently]` too)
  are references, as parameters, locals, fields and results; their members are procedures with no body, and an
  implementation inherits their contracts as an override does. So does a method that a class below its own implements
  the interface by (`class Mine : Counter, ISource`, with `Next()` in `Counter`: `Implementations.MembersOf`); where that method is a
  library's or another project's, which nobody holds to the contract, the class is refused if there is something to hold it to (CSV1018). A member that returns a task is awaited as an async
  method of the program is: a call of it, its contract of the task's result, other code running meanwhile (what the
  method doesn't hold is forgotten, its confined objects kept);
- an interface's `static abstract` member is no procedure: an implementation inherits nothing of it (a class's static
  method is verified and called by its own contract), so no contract holds of every implementation. A body that uses
  one through a type parameter is refused (`Lowering.RefuseStaticDispatch`, CSV1902); to its callers it is its
  contract, and modifies everything (`Engine.IsOverridable`). A `[Pure]` one is no function either: a function's
  arguments leave out the type argument that chose the implementation, so `F<A>()` and `F<B>()` would be equal. An
  implementation of a static member that has a contract is refused too, as it isn't checked against it (CSV1018 and
  the inherited postconditions are an instance member's);
- a property with code (or an abstract or an interface one) is its accessors: a read calls its getter, a write its
  setter; a `[Pure]` one is a function;
- **expression functions** (SPARK's): a getter, a method or an operator whose body is one expression with no effects
  (not virtual, nor an override) is a function without saying so, `[Pure]` by its body (`ExpressionFunctions`). The
  expression: fields and such members read, operators, conditionals, patterns, `[Pure]` calls, throw expressions.
  Such a member can state no contract (a contract is a statement, and a struct's lambda can't read `this`), so its
  expression is what is known of it: code that reads `fee.IsZero` knows `fee.Amount == 0m`, `a <= b` of
  `operator <=(Weight l, Weight r) => l.CompareTo(r) <= 0` is what `CompareTo` says, and a specification may read
  one or call it (CSV0013 doesn't ask it to say `[Pure]`). What a throw is handed isn't its value: it
  must write nothing, and may call a helper of the program that builds the exception and writes nothing either
  (`Stored ?? throw Missing("phase")`). Left as code, known by its contract (none): one that reads itself; one whose
  arithmetic throws where it overflows (a `checked` operation, an integer's `/` or `%` by what may be zero or -1,
  `Math.Abs`), which in code ends the path; one whose expression isn't a specification's. One that reads a collection
  through an interface is a function of the state (below, Functions of the state), as one marked `[Pure]` is. A computed property that is none of these, in a contract,
  is CSV1902, saying so; an abstract or virtual `[Pure]` member is a function of its contract alone (an
  override may answer the call), of the state (below, Functions of the state), with no definition; a call of one
  through its object, in code, assumes its result is the function's (as a call of Dafny's function is the function's
  value) where every override is `[Pure]`, and `base.M()`, the base's body, does not;
- on `this`, a member whose override in this class (or a base) is sealed, or whose class is, is that override;
  a contract class's member is the member it specifies;
- A function of the whole state keeps its value where nothing that was there changes. `$kept(before, after, there)`
  says so of two states and the objects allocated in the first: every one of them is as it was. A call ensures it where
  its frame rules keep each map it writes at every such object (an empty frame, a constructor's), and an allocation
  gives it. One axiom of each function, triggered on `$kept` and the value after, says the value is the one before
  where its arguments were there, since an object that was there refers only to others that were. It is of a function whose
  value is a scalar or a string, and there is none in a program with a function that ranges over all references.
  Which maps a call writes is asked by the name of each, a field's too, though all fields are in one heap: a
  constructor that writes another object's field keeps nothing.
- Two kinds of state are in no object of the program's, no frame is of them, and `$kept` says nothing of them: the
  static fields, and what a library keeps in its objects (`KernelTypes.IsLibraryState`: `$F.$M.Hidden`, of what the
  kernel has no model of, and `$F.$M.Unmodeled`, of a library's collection without one, which an `IReadOnlyList` may
  be). A call that may run anything writes them all. A function that may read some (`FieldEffects.ReadsOutsideObjects`:
  a mutable static field, a member of a library's object, a delegate's call, in it or in what it runs) has its axiom only
  where they are as they were. Of any other, a second axiom says its value is the same whatever the library's state.
  Across packages, `[SpecHeader(ReadsOnlyOwnState = true)]` says of a `[Pure]` member that its library's proofs took it
  for one that reads none, and an implementation that may is reported (`Engine.UnkeptContracts`, CSV1018).
- `Spec.Reads(R)` of a `[Pure]` member is Dafny's frame axiom: two memories that agree on every object in `R` give it
  one value; its body reads only objects in `R` (CSV1017).

A mutable class's `[Invariant]`s (neither immutable nor `[Owned]`: `KernelTypes.HasTrustedInvariant`) are what
trusted code is held to. A call of a `[Trusted]` method of the program proves them of its receiver and its arguments
(`Checks.GivenToTrustedCode`, CSV1015) and assumes them of its result, its `ref` and `out` arguments and the object
its constructor built (`GivenByTrustedCode`); nothing else assumes or proves them. A `[Trusted]` class is a class of
the subset like any other: its objects are passed and kept, its methods are called by their contracts. Entity
Framework is trusted code too: a row read holds them (`RowValid`, and the rows of `ReadTable`), and a save proves
them of the entities the method changed (`SavedValid`, over `ef$touched`, the method's record: set where it writes a
column, where it tracks an entity, and after a call that runs no operation of EF's, of the objects whose columns
differ from a snapshot taken before it). The record holds an object only as an entity of a type the change could be
of: each update is `ef$touched[o] := ef$touched[o] || $isa.T(o) || ...`, of the written expression's type, of the
types an `Add`'s graph reaches (`Lowering.Reached`), of those and a `Remove`'s dependents by foreign key
(`Lowering.Changed`). Its variable says so in a `where` clause (`KLocal.Among`), which a loop's head and a call keep, so
`SavedValid` of an entity type the method changed none of is proved from the record alone. After a call that may run
EF's operations (its code, or code not seen), the objects whose columns differ go to a record of each context,
`ef$called[c][o]`, for the contexts that held them before the call (a snapshot of `$ef.State`): an entity a context
came to hold in the call is the callee's. Whether a callee writes those columns is the effects analysis' answer
less EF's own members (`FieldEffects.WritesOf` with `OfEfAlone`): what they write, the tracker's model says, and an
`async` callee's frame holds every field only for what ran while it awaited. A call of code not seen is one that
may save, as one whose code saves is.
Once a save's checks are made, each record keeps only the entities that don't hold their invariants there
(`Answered`: a fresh map, said equal to the record less those). A third record,
`ef$handed`, is of each context: the entities whose state there an operation of the method's own changed (`Add`,
`Attach`, `Update`, `Remove`, an entry's state set), less what a save of its own wrote since. Each return
(`ValidAtReturn`, CSV1015) proves the invariants of those the context still tracks, but as deleted; and of the
entities of the other two records that a context didn't hold at entry (`ef$entered`, `$ef.State` there) and writes
now, in a procedure that may run EF's operations. The second is each such procedure's postcondition, which
`EntitiesAfterACall` assumes of every entity a context didn't hold before the call and writes after it: one the
callee didn't change is as its own callee left it, or as the database gave it. A loop that changes a record keeps
the same as Houdini's candidate; and each loop of such a procedure, that a context holds nothing it didn't where
the loop began (`ef$began`), and that what one came to hold since entry is valid. A record, its entry and its saves' statements are there only in a procedure that
uses it. A procedure that runs no operation of EF's (`Lowering.OnlyWritesColumns`,
from its code and its callees') ensures, of the tracker's states, that each entry is as it was or went from unchanged
to modified, of an entity in its frame where it has one.

An immutable class (each instance field readonly, its bases' too; a sealed record that is no data type is one) may
have `[Invariant]`s, as a data type does. They are proved where an object has been built (CSV1015): at each return of
a constructor ("when the constructor of C returns"); at `new C()` of a constructor nobody wrote, which has no
procedure; and, where an initializer sets init-only members after the constructor (an object initializer, a `with`),
once it has run, at the next read of the object (`KConstructed`, "of the object '...' builds"). A class with a
`required` member is built only by its initializers, so its constructor proves nothing. What is proved, and assumed, of
an object of a class is `KernelTypes.ObjectInvariants`: the class's own invariants and its bases', and, of a mutable class,
those of its nearest immutable base. They are assumed of every object of the
class that comes in: a parameter, `this` (except in an invariant, or what one calls), a field read, a call's result,
a new object. `object` is a reference type of the subset.

**Resolved by class.** A virtual `[Pure]` function called on a local that every write gives an object of one class
(`Shape s = new Square(3); s.Area()`: its declaration, assignments, `ref` and `out` too, each a `new Square(...)`) is
that class's implementation, whose body answers. A procedure called so is called by the
contract of the member as bound (the override's contract would prove more); a local
given objects of different classes, or one made elsewhere too, is not translated (CSV1902).

**Generic classes.** A class with type parameters (`Cell<T>`) is one class: its procedures and field maps are the
definition's, and a field of `T` holds a `Box`, as generic data's do. Where it's used at a type (`Cell<int>`), a read
of that field unboxes (`$unbox.Int32`), a write, an argument and a constructor's argument box, a result unboxes; the
arguments must be values that box (scalars, references, data, type parameters). A new object's field of `T` is the
default of a `T` the class doesn't know: a box nothing is known of, so a caller learns its value only from contracts.

**Constrained type parameters.** A type parameter constrained to references (`where T : class`, or to interfaces and
classes of the program's: `where T : IKeyed`) has references for values: `Ref`, not boxes; its members are its
constraints' (`a.Key()` calls `IKeyed.Key`). Its instantiations must be references: objects,
exceptions and delegates. A string or a data value is compared by its contents in the kernel and by reference in the
generic code, so a call hands it over as an object of its own that holds it (`$strOf`, `$valbox.of`), and what the call
gives is what the object holds; only where the method takes and gives a `T` itself, not a `List<T>` (that call is not
translated). A value of a type parameter may be null even under `where T : class`
(`K?` instantiates it), so dereferencing one is checked (CSV1013). Generic instance methods are
procedures as generic static ones are, an interface's and a virtual one too: an implementation is held to the contract
whatever it calls its type parameter, for values of either are boxes. A generic interface (`IKey<T>`) is one interface, as a generic class is one
class, its contract class `[ContractClassFor(typeof(IKey<>))]`. Well-formedness is coinductive: a constraint that
names its own parameter (`where T : IKey<T>`), or a class that instantiates an interface with itself
(`Kk : IKey<Kk>`), is checked assuming the type it is checking.

**Arrays of objects.** An array of references (`Shape[]`, `string[]`, `string?[]`, `object[]`, an interface's) has its
elements in one map, `$E.Object: [Ref][int]Ref`, beside the scalars' maps; a new one's elements are null. An element
read in code is allocated where it isn't null, as a field's value is, and of its class's invariant. An element may be
null whatever its type says (C# lets `new string[n]` hold nulls): a precondition rules nulls
out. A value stored is checked (CSV1014), in an initializer (`new Shape[] { a, b }`) too. That an array a method returns
holds no null, where its elements' type says so, is an inferred postcondition (`Lowering.HelperFacts`): its callers know
it where each return proves it (`FilledArrayTests`). An array of static type `Shape[]` was made as one: a `Square[]` converted to it may only be read
(CSV0040, `ArrayVarianceAnalyzer`), so a store needs no check of its own. A null pattern of a reference (`x is null`, `is not null`, `is { } y`, `is C y` of its own class) is
a null test.

A `[Pure]` member whose every override is `[Pure]` writes nothing when called, whichever override runs.

**Dynamic types.** Objects of the program's classes and interfaces (not generic, not `object`, a record, an exception
or a delegate) have the exceptions' `dtype` and `sub`: `o is C` is `o != null &&
sub(dtype(o), T#C)`; `new C(...)` is exactly a C (`dtype(o) == T#C`). A reference is null or an instance of its static type, Dafny's
`$Is` of every variable, field and result: `this`, a parameter (`free requires`), a `ref` or `out` one and a result
(`free ensures`) and a local (`where`, so wherever it is forgotten: a loop's head) each
have `v == null || sub(dtype(v), T#C)` (`MathTypes.OfClass`, with the type's other facts in the printer's `Ranges`). A type's
constant is named by the type as C# shows it without the `?` of a reference that may be null: an anonymous type with
such a member is shown with the `?` where a query makes it and without it where a lambda takes it, and it is one type.
A field's value and an array's element have it where code reads them (`Lowering.Read`: the value in a temporary, the
fact assumed of it). Not on the field's map: a `where` of every object's field is asked of every field term the
solver has, at each entry, call and loop head, and a program of a thousand methods took two and a half times as long
with it. So a field read only in a specification has no type. Not a string (a value here, as in Dafny), nor what a
collection holds. In code, a value is an instance of
its static type also where it's tested, and where it is converted to a base type (`Rule r = e;`). `sub` is C#'s
derivation, base
types and interfaces; unrelated classes have no instance in common, nor have a sealed type and one not above it, and a
sealed type's instances are of it exactly: an object of a sealed class is none of an interface the class doesn't
implement, so a call through the interface that changes its own object leaves it as it was. A named type that
derives from another says so (`sub(T#D, T#B)`), and a type below one is below what that one derives from, one axiom
for each such pair (`sub(t, T#D) ==> sub(t, T#B)`, asked at `sub(t, T#D)`). That no other named type is below one is
one axiom a type: `sub(t, T#B) && $tnamed(t) ==> t == T#B || t == T#D || ..`, with `$tnamed` of each constant. So the
table grows with the derivations the program has, not with the pairs of its types (every class a value is declared
of is named: a fact for each pair was a third of a million lines for six hundred classes). Dafny has `implements$J`
of the classes that extend a trait and nothing of those that don't; a C# class's interfaces are its declaration's,
so here it is said. There is no transitivity axiom: the solver would instantiate it for every three types named, in
every procedure of the program. Unrelated
classes are apart by the class a type is under at their nearest common ancestor, Boogie's own encoding of its partial
orders: `sub(t, T#C) ==> $under(T#B, t) == T#C` for each class `C`, with `B` the nearest class named above it (or
`T$top`); one axiom a class, where one for each pair would again be instantiated for every third. Type tests (`is C`, `is C x`, `is not C`, `switch` on them), `as` (`o`
where it's an instance, else null; a data value where it's of the case, by its tag, else null) and casts (`(C)o`: in code it throws unless `o` is null or an instance;
an upcast written as a cast, `(object)o`, is `o`). A `[Pure]` virtual or abstract member
called on another object is its function, which each `[Pure]` override defines for objects of exactly its class
(`dtype(this) == T#D ==> f$B(..) == f$D(..)`).

**Patterns.** Besides the null patterns: `x is { } v` of a nullable value (an `int?`, an enum's, a `DateOnly?`: where
it has one, `v` is it); a list's, an array's or a string's count (`xs is { Count: > 0 }`, `s is { Length: 3 }`: not
null, and its count as the pattern says); a class's property pattern (`p is { Age: >= 18 }`: not null, each field
read unchecked; a computed property's getter, in code, called only where what is before it matched, and in a contract
a `[Pure]` one's function); an array's, a list's or a list interface's list pattern (`a is [1, .., 9]`, `[_, 0]`, `[>= 9, ..]`: not null, of the length,
each element as its pattern says, those after a slice counted from the end; in code, a slice with a pattern of its own
(`.. var rest`) matches a new array of the elements between, as C#'s `GetSubArray` makes; in a specification, which
makes nothing, `rest` is the slice itself: its `Length` the count between, `rest[i]` `a[start + i]`, defined where
`0 <= i < rest.Length` (CSV1012), nothing else of it; `a is [1, ..] b` binds `b` to the array); a string's constant pattern (`s is "a"`, a string's value). A boxed value is an object of
its own. A box of an integer, a `bool`, a `char` or an enum holds its value: boxing says so, and a pattern that tests
an `object` (or an interface) as that type (`o is 2601`, `o is int n`, `o is > 0`, `o is Status.Open`) holds where the
object isn't null, is a box of that type, and the value it holds is as the pattern says. A nullable value boxes as
C# has it: to null where it has no value, to its value's box where it has one (`Lowering.Boxed`). A box of another
value type (a `decimal`, a struct) is not modeled: a pattern that unboxes one is not translated (CSV1902, unboxing).

**Frames.** `Spec.Modifies(W)`, Dafny's dynamic frames: `W` is an `ObjSet` (`ObjSet.Empty`, `ObjSet.Of(x)`, `.Add(x)`,
`.Union(s)`, `.Contains(x)`), a `[Ref]bool`. Its procedure writes a field or an array's cell only of an object in `W`
as it was on entry (`w$entry`), or allocated since (CSV1017; a constructor's own object counts as new); it calls only
what writes within that: a callee's frame inside ours, or none needed (a callee that may write fields or arrays without
one is CSV1017, but for an inferred one, next). Code not seen is held to it the same way (`Checks.UnknownWithinFrame`):
a delegate's own frame (`$frame.K(d, args)`; for every argument, where a library calls it) is within ours or it changes
nothing, the arrays a library's member may write are ours, and code of which nothing is known (`KHavocAll`) breaks it.
A sequence that is enumerated is no such code: one handed on writes nothing then (CSV1037). It ensures every field and cell of an object allocated before the call, and not in `old(W)`, is as it
was; but not the maps EF's operations write (`Lowering.WrittenByEf`), where it may run one: those are held to no frame.
`[Owned]` classes are framed by their views instead. `ObjSet.Any<T>()` is `r != null && $Alloc[r] && sub(dtype(r), T)`,
every object allocated in the state it is read in (so a set stored in a field holds none made later). Of a type parameter `T`,
it is of a type the procedure takes as an input (`$ty$T: Ty`, given by each call from its type argument), of which each
parameter and element of type `T` is. No array and no
modeled collection is an instance of a class with no such base (`KernelTypes.IsNoCollection`), which an axiom of `T` says.
`ObjSet.Any<object>()` is every object allocated. Code of which nothing is known is within a frame that holds every
object there was at entry (`Checks.AnythingInFrame`).

**Inferred frames.** A method that isn't overridable and gives no `Spec.Modifies` (`Lowering.InfersFrame`) may have a
frame of no object: that each of its writes is at an object allocated since entry, and each call within that, are
candidates (Houdini's, `Fact.Frame`), proved with its body and never reported. A caller under a frame (written, default
or inferred itself) has a variable `quiet$k` for each such callee, assumed while the callee's candidates hold and
asserted at the call: one refuted leaves the assumption out, so the call is CSV1017 as before. So methods that call each
other have their frames together or not at all (the greatest fixpoint), which is sound by induction on the depth of the
calls. A delegate made of a lambda or a method group has its code's inferred frame (`$frame.K(d, args)` empty, assumed
where it is made), unless the lambda is checked only where it is applied. `BoogieTranslator.InferredFrames` keeps only the candidates some framed method needs, and leaves out at once those
refuted whatever the state, and what holds only by them; the solver decides the rest. A spec assembly is written without
a proof, so it gives no inferred frame: a library's helper needs its `Spec.Modifies`. An iterator has none (its body runs
where its sequence is enumerated): calling one that the effects analysis finds to write nothing is within any frame. So is
building an expression tree or a query with the framework's own methods, which only make a value.

A ghost `ObjSet` field (`Ghost<ObjSet> Repr`, the Dafny tutorial's representation set) is a field map of `[Ref]bool`
values, empty by default; `ObjSet`'s members and `==` are mathematics in ghost code too, and `Spec.Fresh(s)` says every
object in `s` is new since entry (a constructor's own object counts as new). A new object's reference fields are
allocated or null after its constructor, and its `ObjSet` fields hold allocated objects: a constructor could store
nothing else. A predicate's body's facts, and what a field read in a specification says (a reference allocated, a
non-nullable field set), are assumed where an instance is unfolded or inhaled.

`Own.Tree(x)` is `x`'s tree (`$tree`), or `{x}` where the program has no `[Owns]` fields; with `Spec.Modifies` a method
borrows it: it writes the tree's objects without their views, and can't fold them away (CSV1016); its caller lends
the tree only where the root's view is in hand. An `[Owns]` field's object is in its owner's tree (free at entry and
exit), an owned query (a `[Pure]` member of an owned receiver) reads its tree (CSV1017), and a call that keeps a
tree keeps what its owned queries say of it. An exclusive predicate is inhaled only where none of its instances is
held.

**Calls and frames.** A call of another translated method is a Boogie `call`. A procedure `modifies` the maps it
writes (an element map, a field map, or `$Alloc` when it allocates), and those of everything it calls; after a call,
what the callee modifies is unknown. Allocation
only grows: `free ensures (forall r: Ref :: old($Alloc[r]) ==> $Alloc[r])`. A field written only at objects allocated
since the call began (a constructor's own object, or a new one's defaults) is unchanged at every other:
`free ensures (forall o: Ref, f: Field :: { read($Heap, o, f) } $fs.3(f) && old($Alloc[o]) ==> read($Heap, o, f) == read(old($Heap), o, f))`: a constructor's writes to its own
object aren't the caller's. Every such fact (this one, an `[Owned]` field's, `Spec.Modifies`'s, an atomic field's
steps) is Dafny's frame condition, with the heap's read after the call as its trigger: it is asked where the caller
reads a field.

**A procedure's frame of the heap.** A procedure that may write a field modifies `$Heap`, and says what stays:
- the heap follows the one it was called in, `free ensures $HeapSucc(old($Heap), $Heap)`;
- of the fields it may write, each rule above (written only at new objects; an `[Owned]` field outside the views;
  outside `Spec.Modifies`'s objects) is one line over the fields the rule is of, with the rule's guard on `o`:
  `free ensures (forall o: Ref, f: Field :: { read($Heap, o, f) } $fs.3(f) && old($Alloc[o]) && !w[o] ==> read($Heap, o, f) == read(old($Heap), o, f))`;
- every other field is as it was at every object, Dafny's frame condition (a location is unchanged unless it is one
  the procedure may write): `!($fs.2(f) || $fs.3(f) || $fs.7(f)) ==> read($Heap, o, f) == read(old($Heap), o, f)`,
  said with the rules' own sets and the set of the written fields no rule is of. A `Field` is not known to be one
  of the program's constants, so "the fields it doesn't write" can't be a list of them: a function of the whole heap
  (one an override may answer) is unchanged where every field is, and whether an arbitrary field is under a rule or
  under this line is decided by the same predicates;
- where a rule is of every field it writes, Dafny's object granularity too: `$Heap[o] == old($Heap)[o]` of each
  such object, its fields all together, which is what two states that agree on an object are compared by.

A set of fields is written out where it has a few (`f == $F.C.a || f == $F.C.b`), and named where it has many:
`function $fs.7(f: Field): bool`, defined once by one axiom (`$fs.7(f) <==> f == ... || ...`), however many
procedures write that set. So a frame's text is a few lines whatever the program's size.

**A field at every object is no value**: there is no map of one field to copy, compare or assign. A statement that
gives a field a value at every object (a context that saves its rows' keys) is Dafny's forall statement: the heap is
kept (`$hv := $Heap`), havocked, assumed to follow the kept one with every other field as it was, and to have the field
at each object as the statement says, read in the kept heap. Fields to be the same after a statement as before it (an
entity's columns across an `await`, the columns an invariant reads across a call) are compared with a kept heap too:
one local of type `Heap`, and one frame of it for the fields kept at every object, one for those kept at a set of
objects, whatever the number of columns. So is what a constructor keeps across a call it makes before its object is
handed to anyone (the object's fields are as in the heap before the call: `forall f :: S(f) ==> read($Heap, this, f) ==
read(own$0, this, f)`): a local for each field, read before each call, was a read through the whole chain of writes
at every call of a constructor of a hundred fields.

```boogie
ef$kept0 := $Heap;
call $await$0(...);
assume (forall o$k: Ref, f$k: Field :: { read($Heap, o$k, f$k) } $fs.3(f$k) ==> read($Heap, o$k, f$k) == read(ef$kept0, o$k, f$k));
assume (forall o$k: Ref, f$k: Field :: { read($Heap, o$k, f$k) } $fs.4(f$k) && ef$unshared[o$k] ==> read($Heap, o$k, f$k) == read(ef$kept0, o$k, f$k));
```

**A function that reads fields takes the heap** (`h$Heap: Heap`, once, whatever fields it reads), and has Dafny's
frame axiom, of the fields it reads (those of its body and contract, and of the functions it applies): in a heap that
follows another and has those fields as they were, at every object, its value is what it was.

```boogie
axiom (forall ly: LayerType, h$Heap: Heap, this: Ref, g$Heap: Heap ::
  { $IsHeapAnchor(h$Heap), $HeapSucc(h$Heap, g$Heap), f$C.Total(ly, g$Heap, this) }
  $IsGoodHeap(h$Heap) && $IsGoodHeap(g$Heap) && $IsHeapAnchor(h$Heap) && $HeapSucc(h$Heap, g$Heap) ==>
  (forall o: Ref, f: Field :: (f == $F.C.a || f == $F.C.b) ==> read(h$Heap, o, f) == read(g$Heap, o, f)) ==>
  f$C.Total(ly, h$Heap, this) == f$C.Total(ly, g$Heap, this));
```

So a write of another field, or a call that writes none of them, leaves it as it was: what a function of the two
fields' maps alone had by being applied to the same maps. One with `Spec.Reads` has the axiom of the objects too
(two heaps that agree on those fields at the objects it reads).

**What Boogie checked of a map for each field, the translation checks of the heap.** Boogie checks that a body
assigns only the variables its header modifies, and that a function's axioms name only its parameters. The heap is
one variable and one parameter, so of fields these are checked where the program is printed (`HeapErrors`): each
write of a field in a body, and each call's callee's fields, are among those the procedure's header frames; each
field a function's axioms read is one its frame axiom is of. One that fails is a translation error at its line, as a
type error is: its method is not verified. Left to the solver, `$Alloc[o]` is a trigger too, and then every object known
allocated has every field read, each read gives an object known allocated (the good heap below), and so on. A method without `Spec.Modifies` that writes only arrays it
makes (`MayWriteHeap` infers it) leaves every array allocated before as it was (a free
postcondition), and so may be called under a caller's `Spec.Modifies`. The same holds of any collection a method
makes (`Heap.MadeHere`): a local that is only ever assigned an allocation (a new array, a new object, a
collection's constructor) or another such local holds an object no caller had, so a store through it, and a
collection's member called only on such locals (`l.Add(x)` of `var l = new List<int>()`), is none of the
procedure's writes at objects allocated before the call: the map is as it was at every one of those. Dafny's good heap: a reference in a field of an
allocated object is to an allocated object (`$there.heap($Heap, $Alloc)`, the heap's `where` clause), so
a new object is none of them.

**Methods whose bodies don't translate.** A method whose contract translates but whose body doesn't is a procedure of
its contract alone for its callers (as an abstract member is), so they are Boogie's still; it may write what the
effects analysis (`FieldEffects`) says it and its callees write (any field, where that says so), and every array
unless it writes none (`MayWriteHeap`); a constructor, the fields of the new object it sets too, at that object only.
A lemma or a ghost method whose body isn't translated (`Arith.MulMonotone`, a `[Trusted]` lemma) modifies nothing: its
call is erased, so the state after it is the state before it (Dafny's `$Heap == old($Heap)` of a lemma), and what was
read of the state before the call, a function of it or a collection behind an interface, is what it is after.
The analysis reads what the code does, which is more than the calls written in it. A constructor runs its class's
initializers and then the constructor it chains to (`this(...)`, or `base(...)`, written or not), so what those set
and write, it sets and writes; a primary constructor and one nobody wrote are their initializers and their base's
constructor. A property's or an indexer's accessor, an operator, a conversion, `Deconstruct` (in an assignment, a
`foreach`, a pattern), an enumerator's members, a `using`'s `Dispose`, an event's accessor and the `ToString` of a
value made a string (`$"{o}"`, `"a" + o`) are calls of those members, of the program's or (an object of any class)
of anything. A part of a tuple that is assigned (`(a, o.F) = ...`) and a field taken by reference (`ref o.F`) are
written. A translated body that makes a string of an object whose `ToString` may write forgets everything, as at
any call that may run the program's code.
A `[Pure]` one is a function of the state as any `[Pure]` member is: it writes no array and makes no object a caller
sees (a field only where the analysis finds a write), so two reads of it with nothing it reads written between them
give one value, and what a precondition says of it holds where the body reads it.
Its own body is not verified (CSV1902, saying why). So is a method `--only` leaves out, for its callers. The
analysis judges a library member no class overrides by what each call hands it: the lambdas and the methods it is
handed it runs, so what they write, it writes; a LINQ query made where it is handed on (`xs.Where(f)` in
`xs.Where(f).ToList()`) runs what its own call was handed; an object runs its class's overrides and interface
implementations, which hand nothing over where they write no field, model or array cell and read no cell (a record's
own compare, hash and print its fields, so those must hand nothing over either); a list interface is a library
collection, or an object of a class of the program's that implements it. Anything else of an interface type, an
`object` or a delegate may run anything. A translated body's frame is what it writes: a library call handed a lambda
that writes nothing, and a collection comparing elements whose `Equals` changes nothing, write nothing.

**A loop keeps what it doesn't write.** Boogie forgets at a loop head every map the loop modifies. The loop's frame
gives back what no statement of the loop may write (Dafny's rule for a loop's frame). Each statement has a frame of
its own: a store writes the object it stores to (a field's, an array's cell); a call writes what its callee's header
says it may (the objects of its `Spec.Modifies`, as a set over the arguments; nothing allocated before, where the
callee writes a map only at the objects it makes); a delegate's call writes what its `$frame` holds, for any
arguments, which is nothing where `Spec.ChangesNothing` is known of it. So the translation snapshots, on the way in,
the heap (`s$`*h*`$Heap`), each map the loop writes (`s$`*h*`$E.T`, a collection's models) and what is allocated
(`s$`*h*`$Alloc`), and assumes at the head, for each such map and each field in the heap it writes, that every object
allocated then and outside those frames is as it was:

```boogie
assume (forall r: Ref :: { $F.$M.Size[r] } s$3$Alloc[r] && !(lambda r$: Ref :: r$ == l$ys)[r] &&
        (forall x0: int :: { $frame.Int32.Int32(p$f, x0)[r] } !$frame.Int32.Int32(p$f, x0)[r]) ==> $F.$M.Size[r] == s$3$F.$M.Size[r]);
```

Where the loop writes a map only by stores at objects it doesn't reassign (no call or delegate may write it, and no
object made in the loop has it written), the same is said without a quantifier: the map is the entry's but for those
rows, `assume $F.$M.Size == s$3$F.$M.Size[l$x := $F.$M.Size[l$x]];`. The solver then has nothing to satisfy when it
refutes an inferred loop fact that doesn't hold. Of a field in the heap it is the field at every object but those,
`(forall r: Ref :: { read($Heap, r, $F.C.f) } r != l$x ==> read($Heap, r, $F.C.f) == read(s$3$Heap, r, $F.C.f))`.

The heap is one variable, so Boogie forgets all of it at the head of a loop that writes any field. Dafny's loop
frame gives the rest back: the fields the loop's body doesn't write, by its own statements or through what it calls
(each callee writes what its header says), are what they were in the heap kept on entry, and the heap follows that
one:

```boogie
assume (forall o: Ref, f: Field :: { read($Heap, o, f) } !(f == $F.C.n) ==> read($Heap, o, f) == read(s$3$Heap, o, f))
    && $HeapSucc(s$3$Heap, $Heap);
```

A frame counts only where it is the same at every iteration: said of variables the loop doesn't assign, and reading
no state. A store through a variable the loop assigns counts where the variable holds, whatever the path from the
head, an object made since the loop was entered (it was assigned a new object, a collection's constructor's, or such
a variable): that object wasn't there then, so the store writes none that was, as a new object's own fields
(Dafny's `fresh`; `Heap.MadeSinceEntry`, a forward analysis of the loop's blocks, nothing made at its head). So is
a call on such an object. Where a statement's frame isn't the same (a store through a variable that may hold an
object from before, a callee without a frame, a delegate held in a variable the loop assigns, an await), the map is
kept nowhere, as before. What was allocated when the loop
was entered still is: said of the objects the procedure's variables hold (`assume s$3$Alloc[l$ys] ==> $Alloc[l$ys];`),
each an instance of it, not of every object, which the solver would carry through every later state and every
frame. And a map's frame is said only where the procedure reads the map, itself or in the contract of what it
calls: a method with six loops and calls that may write any array has thirty facts of arrays it never reads
otherwise. The printer notes the maps each line names as it writes the line (a map as it is now: not a snapshot,
not a frame, not the ranges of what the memory holds), and whom the procedure calls; once the program is printed,
a procedure's reads are its own lines' and its callees' contracts' (the body too of a lambda inlined where it is
applied), and each frame's line is its text or a blank line (`BoogiePrinter.WhereRead`). So a field the loop
changes only through a call, and the method reads only through a contract, is still kept through the loop. A confined local's object (one the method
made and never hands on) that the loop doesn't reassign is as it was on the way in, but for what the loop writes
through that local, even where the loop awaits or calls what may change anything (`c$`*h* snapshots of every map).

**A loop's blocks.** What a loop writes decides what is kept across it: the frames, the snapshots and the facts at its
head. Its blocks are its natural loop in the lowered graph (Lowering.Loops): those that go back to the head without
passing it, through the finally run on the way and from the handler an exception goes to. A block's place in the graph
doesn't tell: an inner loop's body and a finally come after the jump back. A cycle entered at more than one block (a
`goto` into a loop) is CSV1901.

**Loop facts.** A `for`, `while` or `do` loop without invariants gets facts inferred for it
(Lowering.LoopFacts): from its condition (`i < n` suggests `i <= n` at the head) and, for each integer in it,
that it never goes below, or above, its value on entry (taken on each way in). Each is an assertion at the head, an
invariant to Boogie. One that fails (on entry, or at a back edge) is left out (its line is `assert true;`) and the
program verified again, until every fact assumed held; that run's failures
are what's reported. In a constructor, a loop that sets a field whose type isn't nullable suggests that the field isn't
null at its head. Any loop that writes a local whose type may be null, as a `var`'s always is, suggests the same of the
local, if C#'s flow analysis says no assignment of it gives null (Lowering.NoNullsAtHeads). (Houdini's `/contractInfer` does the same, but which failures it reports varied from run to run.)

**Exceptions.** A method is verified for partial correctness on its exceptional paths too: they are checked only
where something sees them, a `catch` or a `Spec.EnsuresOnThrow`. Exceptions are references, of a type given by
`dtype(r): Ty`; each exception type named is a `const unique T#…: Ty`, `sub` is C#'s derivation between them (axioms
from Roslyn's base types: reflexive, each pair's, and what is below a type is below its bases), and every type derives from `System.Exception` (every
exception type, where classes have dynamic types too: see "Dynamic types").
- `throw e` checks `e` isn't null (CSV1013), puts it in `ex$`, and jumps to the innermost handler; `new E(...)` of an
  exception type is a fresh reference with `dtype` `T#E` (its arguments evaluated, nothing else of it known).
- A `try` with catches is a dispatch: for each `catch (E)` in order, a block that assumes `sub(dtype(ex$), T#E)` and
  goes to the handler, and one that assumes it doesn't and goes on to the next; past the last, outward (the enclosing
  `try`'s dispatch, or the method's exit). `catch (Exception)` and `catch` take everything; `throw;` rethrows `ex$`.
- A call where an exception would be seen forks before it: one way, `call ex$ := P$throws(args)`, a twin procedure
  with the callee's inputs, its `modifies`, and only `free ensures (sub(dtype(ex), T#E) ==> cond)` of its
  `Spec.EnsuresOnThrow<E>(cond)` clauses (none of its postconditions), then the jump; the other, the call. Checked
  arithmetic out of range, and `int.MinValue / -1`, fork the same way with an `OverflowException`.
- The method's exit for exceptions (`x$exit`, where no handler catches) asserts each `Spec.EnsuresOnThrow<E>(cond)`
  as `sub(dtype(ex$), T#E) ==> cond`, with `Spec.Old` of the entry state (CSV1002).
- Everything that may throw has that way out: a constructor, as a call (its twin called on the new object); a checked
  conversion, as checked arithmetic; an array of a negative size; and code the kernel doesn't know, which may throw
  anything wherever it may change anything: a delegate a library is handed, a `Dispose` through its interface, an
  `Equals` a collection runs, a `ToString` a string is made by. A LINQ lambda read as a function of each element has it
  where the lambda may throw (`Throws`: a throw, a checked operation, a division, `decimal`'s arithmetic, a library's
  code, a member that may). A call of a `[Pure]` member has it only if the member is partial, or does arithmetic that is
  assumed to fit (`Overflows`: `decimal`, `TimeSpan`). Any other member of the program's has it unless its code throws
  nothing (`ThrowsNothing`): it is made only of operations that don't, its obligations met, and calls of such members.
- Where nothing sees an exception (no enclosing `catch`, no `EnsuresOnThrow`), a throw ends the path;
  proofs (lemmas, `[Pure]` and ghost code) never throw.
- A function may throw where its body is its definition: `public State Current => Stored ?? throw new
  InvalidOperationException(...)`, a `c ? a : throw ...`, a switch arm's `_ => throw ...`, an `if (...) throw ...;`
  before its `return`. It is a partial function (JML's exceptional behaviour, Spec#'s `otherwise`), defined where
  its body reaches no throw, its domain: `"$domain"` of its body, each throw's guards false, and each function it
  reads in its own domain. In code a read of it is a call that may throw: the path ends, or goes to the caller's
  handlers, and where it returns the function was in its domain (a postcondition of its procedure). A specification
  may read it only in its domain: that is part of what makes the specification well-defined (CSV1012), as a
  function's precondition is. Its other postconditions are axioms of the function within its domain, and its value
  outside it is its type's default, of which nothing is said. A postcondition that holds is well-defined (each
  return checks it, under the postconditions before it), and a procedure promises that with it: after a call whose
  postcondition reads the function, the caller's own may read it too, with no read of its own on the way. So with a
  filter that code evaluated: a LINQ lambda after a `Where` has the filter as its precondition, in its domain
  (`parcels.Where(p => p.Current == Phase.Ready).OrderBy(p => p.Weight)`: where the filter held, it returned). A lemma,
  ghost code and a `[Pure]` member whose body
  isn't its definition may not read one (CSV1902): they may not throw. A throw in a `try` of the function's own
  stays CSV1011.

- A `finally` runs on every way out of its `try`: each edge that leaves it (a fall-through, a `return`, a `break`, a
  jump out of a loop) sets the finally's continuation `fin$`*n* to a number of its own and goes to the finally; the
  finally's end goes on, by that number, to where the edge was going (through the next finally out, for nested ones). A
  throw in the `try` runs it too, then goes on outward (to the handlers around it, the method's exit, or nowhere);
  inside a `try` with a `finally`, exceptions are seen, so calls and checked arithmetic fork as they do in a `try` with
  catches. A `return`'s value is kept before the finally runs.
- `using` is its `try`/`finally`: the resource disposed if it isn't null. A program class may implement `IDisposable`;
  its `Dispose` called through the interface, as `using` calls it, is code whose contract isn't known (its contract is
  partly the library interface's), so it may change anything (`$havoc`), as for a delegate. An interface of the
  program may extend `IDisposable` or `IAsyncDisposable` and stays an interface of the program: its own members are
  called by their contracts, a `Task` of it is a task of a reference, and `Dispose` or `DisposeAsync` through it
  (written out, or by `using` and `await using`) is that same call of code not known.

- An exception filter (`catch (E e) when (cond)`): the handler's type is tested, then its filter runs; false, the
  exception goes on to the next handler (or outward) as if the type hadn't matched. An exception thrown inside a filter
  makes it false, as in .NET. The search for a handler comes before the `finally` blocks on the way to it, as the CLR's
  first pass does: where a filter may run beyond a `finally`, each raise's way out carries which are still to run
  (`Search`, `Dispatch`), and they run once a handler takes the exception (`Unwind`). A `finally` that awaits is run where
  it is come to: the compiler makes it a catch and a new throw. A call's own cleanup hasn't run either: a filter that
  reads what the call may write is of either value, and one that relies on it, or changes it, is reported (CSV1041).

- A program's exception class is a class: its fields are on the heap, `new E(...)` runs its constructor (a library
  base's constructor, `base(message)`, keeps nothing), and it has `dtype` and `sub` like any class, so `catch`, `is`,
  `as` and casts test it. A library exception's members (`Message`) are unknown values (CSV1900).

**foreach.** A `foreach` over a one-dimensional array or a string is what C# compiles it to: the collection
evaluated once into `fe$`*n*`$a` (its length read, so a null one is CSV1013), an index `fe$`*n*`$i` from 0, the head's
`MoveNext()` the test `i < len(a)`, `Current` the element `a[i]` (widened to the iteration variable's type), and every
edge back to the head (the body's end, a `continue`) `i := i + 1`. The enumerator's `try`/`finally`, which disposes it,
isn't there: C# emits none for an array. `Spec.Index(x)` is the index: the number of elements gone through in the
loop's invariants, and `x`'s own in the body. The loop's first invariant is `0 <= i && i <= len(a)`, which holds by
itself.

A `foreach` over a collection: a `List<T>` whose loop changes no list (it calls only specifications, `[Pure]` members and lists'
`[Pure]` members) is the same loop over the list's model: the index up to `Size()`, each element `Items()[i]`, and
`Spec.Index` the index. A loop that may change a list, and one over any other collection, goes through the
enumerator, as C# does: `GetEnumerator()` keeps the collection's `Version()`, each `MoveNext()` checks the
collection's is still that (else it throws: CSV1001) and gives an unknown answer, and `Current` is unknown, but for a
list's, the element at the index (`Items()[i]`: `MoveNext`, which has just returned true, took it from the list as it
is), and a dictionary's: a pair it has (`Domain[key]`, and `Entries[key]` its value; a `KeyValuePair`'s `Key` and `Value` are
functions of it, `$kvp.Key.`*K* and `$kvp.Value.`*V*). `Spec.Index` of such a loop is the number of edges back to
its head, as for an array, at most the `Count` the collection had where the loop began (`fe$`*n*`$c`): `MoveNext`
gives another only while fewer have gone, and, where the `Count` is still that, all of them (a dictionary's `Remove`
may go on while it's enumerated, so fewer may be given). A dictionary's `Keys` or `Values` are enumerated as the
dictionary is; a query's, or an interface's list's, elements are read where the loop starts, if the loop doesn't change
what they are read from; any other `IEnumerable<T>` is an enumerator whose elements aren't known (see Iterators).

**Queries read step by step.** C# runs a query lazily: a `MoveNext` reads the source and calls the lambdas in the state
the body has left. Reading it all where the loop starts is the same thing only if the loop changes nothing it reads. So a
procedure is lowered so first, with what is read there marked (`KLoopReads`). Once the heap is maps and each loop's
frame is known, `QueryLoops.Changed` compares the two: the maps and variables read against those the loop writes, but
for objects made in the method that nothing else reaches (confined), and what calls in the loop may change by their
frames. If a loop changes what it reads, the procedure is lowered again with that loop *stepped*
(`Lowering.QueryLoops`):

- Where the loop starts, the sources and arguments are evaluated (C# evaluates them once), and what a definition reads
  before its first element (`[Buffers]`) is read into maps, as before.
- At each `MoveNext` the definitions are run again, in the state there, for one arbitrary element: a source gives an
  element it has now, a `Q.If` assumes its condition, and a lambda is checked of what it is applied to. The answer is
  unknown, but for a comprehension with one element for each of its source's, which goes on while the index is below the
  source's length now; there the element is that index's.
- `Current` is what the definitions give in that state. A part read at an earlier step (the outer element of a
  `SelectMany` whose inner sequence goes on) is a value of its type, and what the query's conditions said of it then isn't
  assumed now; so is every element of a definition that keeps some back (`[Lags]`).
- Where a definition can't be run so (it scans, or a lambda isn't an expression), the element is unknown, and each
  lambda is verified by itself, of any argument in any state.

A database's query is not stepped: its rows are what the reader gave. The operators of LINQ to Objects after it are.

A loop that isn't over a snapshot also keeps the version of each collection it enumerates, set after each `MoveNext`
(`fe$v`*n*) and compared on each edge back to the head (CSV1001): of the query's sources, of any `IEnumerable<T>` that is
a modeled collection (`$coll`), and of one arbitrary collection standing for those the sequence reads that the loop doesn't
name: those a lambda gives (`SelectMany`), and those a sequence made elsewhere was made of. `EnumeratedCollections.ReadBy`
follows a sequence to where it is made: through locals, patterns and conditionals, the arguments and results of members that
can't be overridden, and the init-only properties of objects made in view (`decision.Events`, where `Decide` made the
decision of an array). A private method's parameter is what its callers give it, all of them in its class. It gives the
types of the collections found, none for an array, nor for a list that a call made, filled and handed out only as a
read-only interface (nobody can change that one, unless the program casts one back: then it counts;
a cast to a type parameter is to what the program gives it, and a `dynamic` value is what it is used as); of one handed in, or
that goes through anything else, they are any its type allows. The arbitrary collection is none that is confined, nor one of `EnumeratedCollections.OwnFields`: a private
field whose collection is made in its class, and which nothing in the class hands on, itself or in a lazy sequence; or, in a
constructor that hands its object to nothing, a field it gives a new collection. Not so a field that a local sequence of the
method's names or reads.
Those versions stay across a `MoveNext` of an inner loop's sequence, which writes nothing, across an iterator's `yield` (what
its caller does to them then, the caller's own loop is checked for), and across a call of a method without a frame that
changes only kept fields' collections, or those of other types (`EnumeratedCollections.ChangesOthers`). So does the
version of a collection only the method reaches, across any call: a new one the loop enumerates (`foreach (var x in
xs.ToList())`), or a confined local's, in a statement that doesn't name the local (`Lowering.OutOfReach`). A call that is handed a collection of a type the enumerated one can't have is told that they are
two objects. So is a navigation's list, which EF puts entities in, where the enumerated one can't be of the navigation's type (`Lowering.EnumeratedAround`).
A list or an array LINQ makes for the loop (`foreach (var x in xs.ToArray())`) is only its enumerator's
(`Lowering.LoopCopies`): it is as it was at each head and after each `await`, whatever may write any list or array.
A `MoveNext` that may run a throwing lambda has an exceptional edge.

A sequence known to be a modeled collection (`$coll`) or an array (`$arr`) reads itself alone, so the check of the
collections it may be read from is under `!($coll(xs) || $arr(xs))`. `xs is List<T>` says so: `$isa.List_T_(xs)`, a
function of the object with `$isa.List_T_(o) ==> $coll(o)`, known of what is converted from a `List<T>`. The same
function is what `is`, `as` and patterns test, for each type whose objects have no dynamic type here. A sequence
that every expression it may be of makes as an array is known to be one (`EnumeratedCollections.IsArray`).
Nor does such a sequence run code: the havoc of an `IEnumerable`'s `MoveNext` is under the same condition. The empty
sequence of `xs ?? Enumerable.Empty<T>()` meets it too (`ForEach.Views`). An object that a frame names
(`ObjSet.Of(o)`, `s.Add(o)`) is neither where its class is no collection, so a list is out of a frame of such objects.

**Collections.** A `List<T>`, `Dictionary<K, V>`, `HashSet<T>`, `Stack<T>` or `Queue<T>` of the subset's values is an object whose contents
are CsVerify.Bcl's models: maps as fields are, `$F.$M.Size: [Ref]int` (an `int`'s, never negative), `$F.$M.Version: [Ref]int`, and
per kind of value `$F.$M.Items.`*T*`: [Ref][int]`*T* (a list's, stack's or queue's), `$F.$M.Members.`*T*`: [Ref][T]bool`
(a set's), `$F.$M.Domain.`*K*`: [Ref][K]bool` and `$F.$M.Entries.`*K*`.`*V*`: [Ref][K]V` (a dictionary's), an integer
type's values in its range, so frames, modifies clauses and delegates' states take them in as they do fields, and a
function that may read a collection takes its models as it takes the fields it reads (`public int Count =>
items.Count` is a function of `items` and of `$F.$M.Size`). A
`DateTime`, a `TimeSpan`, a `DateOnly` or a `TimeOnly` in a collection is the integer the kernel keeps for
it (its ticks, its day's number), of kind `Value`, an `int` of no range: `$F.$M.Items.Value`, a dictionary's
keys compared as the integers are. A `Guid` is its id, of a kind of its own, `$F.$M.Items.Guid`: what those maps
hold are Guids there are (above). A struct is an element as a data value is (a list's, a dictionary's value), and a
record struct whose equality is its value's (a typed id, `ItemId(Guid Value)`) is a key or a set's member too: a
struct's value is one reference, which the collection compares. In
specifications the models read them, `Count` is `Size`, `l[i]` is `Items[l][i]` (well-defined where `0 <= i < Size`,
CSV1012), `d[k]` is `Entries[d][k]` (where `Domain[d][k]`), `d.ContainsKey(k)` is `Domain[d][k]`, and `s.Contains(x)`
is `Members[s][x]`. A `StringBuilder` is a collection of one model, its length (`Size`), and a `TextWriter` one of
none: their members are their stubs', as a list's are, and a stub without `Spec.Modifies` changes nothing (unless it
may run the program's code). `Array.Fill(a, v)` is its stub: `a`'s row a map that is `v`
everywhere, the rest as it was; `Array.Sort(a)` a new row of `a` (its order the comparer's). `Sort(f)` and `RemoveAll(f)` with an `f` that writes nothing
are new rows of the list's models or of the array, of the same size after `Sort` and no greater after `RemoveAll`; with
any other `f`, what a call of it may change changes too. And `Array.IndexOf(a, v)`
`-1` or an index of `a`. Under cell permissions, a write of `a`'s whole row needs all its cells (CSV1016). A list stub's `T[]` (`ToArray`'s) is an array of the list's element type. A `Map<K, V>` is a Boogie map (`m[k]`, `Update`, `Map.Const`, `==`), and a `Ghost<T>`'s `Value`
the value.

A dictionary's string keys (a set's string members) index the models by reference, as every string is: a string is
its characters, so two of one content are one reference where the verifier knows it. A key given to a collection's
member, or read in a specification (`d[k]`, `d.ContainsKey(k)`, `s.Contains(x)`), is `$keyed(k)`: the string itself,
marked; any two marked keys get the fact assumed where two strings are compared (of one length and
different, they differ at some index), so `d["a"]` and `d[x]` where `x == "a"` are one entry, and only keys pay for it.

A `foreach` over a dictionary's `Keys` or `Values` enumerates the dictionary (its version checked at each `MoveNext`,
CSV1001): a key is one it has, never null; a value isn't known. `Keys.Count` and
`Values.Count` are its `Count`.

Through their interfaces (`IList<T>`, `IReadOnlyList<T>`, `ICollection<T>`, `IReadOnlyCollection<T>`, and a set's,
`IReadOnlySet<T>` and `ISet<T>`, whose queries are state functions, below), a collection is
a reference of one of three kinds: an array (`$arr`), a modeled collection (`$coll`: a `List`'s, or another's whose
`Count` is `Size`), or anything else; a conversion from an array or a collection says which, and a value of an array's
or a modeled collection's type is one wherever it comes from: one made, a parameter, a result, a field (its map's
`where`), so a getter that gives a list field as `IReadOnlyList<T>` reads that list in a specification too. `Count` is
`if $arr(x) then len(x) else if $coll(x) then Size[x] else $ocount(x, $st(...))`, and `x[i]` the array's cell, the
`Items` of one that enumerates them in their order (`$seq`, a `List` or a `Queue`: `$seq(x) ==> $coll(x)`), or
`$oitem(x, i, $st(...))`, a `Stack`'s, a set's and a dictionary's too: a value of the whole state, so the same until something changes (an
`l.Clear()` of a list that `x` may be changes `x.Count`). A collection of the library's that has no model
(`Collection<T>`, `ObservableCollection<T>`) is "anything else" too, and a method of the library's that is handed one,
as its object or an argument, may change it: its `Version`, a map of the state, is another after, so every such value
is (one may be a view of another); a getter changes nothing. An array of `Guid`s has no element map (it is outside the
subset), so behind an interface it is "anything else": its elements the state's, a write to one a library call. `$st` takes every map of the program, so an expression
that reads the state more than once names it once, `(var $stNow := $st(...); ...)`: a contract's well-definedness
repeats each read in what guards the later ones, and written out the state would be most of the program's text
(not inside `old(...)`, whose maps are the entry's, nor in a trigger). Where the program implements one of
these interfaces itself, each read through them is a new unknown. `x[i]` checks `0 <= i < Count` (CSV1003). Writes
through `IList`/`ICollection` (`Add`, `Insert`, `Remove`, `RemoveAt`, `Clear`, `x[i] = v`) branch on the three kinds: an
array's throw `NotSupportedException` (its indexer writes its cell), a `List`'s are its stub's, anything else's are
library calls that may change anything. Other members (`Contains`, `IndexOf`) and `foreach` over them are library
calls: values not known.

**Multisets.** A `Bag` is an `[int]int` map from value to count: `Bag.Empty` (`$bag.empty`), `Bag.Of(x)`, `Add`
(`$badd`), `Union` (`$bunion`), `Count(x)` (a read), `Contains(x)` (`0 <` its count), `==`. `Spec.Multiset(a, n)` of an
integer array is `$bag(ly, $E.T[a], n)`, well-defined where `a` isn't null and `0 <= n <= a.Length` (CSV1012; in ghost
code CSV1013 and CSV1003), with axioms: the empty prefix is the empty bag, and a write inside the
prefix trades the old element for the new one, outside it changes nothing. Each is triggered only by the multiset of
a written array. A use unfolds one element (`$LS($LZ)`, Dafny's fuel), and every element where `n` is a literal
(a concrete array), by Dafny's literal axiom: `{ $bag($LS(ly), r, $lit(n)) }` unfolds on the same layer, to
`$lit(n - 1)`. So a swap keeps the multiset with no lemma, and the sorts prove they permute.

A `Seq<T>` is an `[int]` map:
`s[i]`, `s.Update(i, v)` (a store), `s.Drop(k)` and `s.Concat(k, t)` (lambdas), `Seq.Const(v)`, `==`; `Ghost.Of(x)`
is `x`, and `Spec.Equal` is `==`. In code every member of a collection is a call of a procedure of its stub contract
(`ListContracts<T>`, `DictionaryContracts<K, V>`, …, its `@this` the receiver, its type parameters the collection's
arguments), named for the collection's type: `Count`, the indexers (CSV1001 out of range or for a missing key), `Add`,
`TryGetValue`, `Remove`, `Push`, … modify only their own collection's models (their `Spec.Modifies`), and a
constructor returns a new collection. `Spec.Old` of a list's element is well-defined where it was in the old state.

**Delegates, with frames.** A lambda with `Spec.Reads` has its precondition, and, where it changes nothing and reads
only its frame, its postconditions and the value it returns (an expression, or specifications and a return), as
functions of any state (`$preS`, `$postS` over `$st.M(s)`), so a call after a write outside its frame still knows them.
A lambda that reads nothing gives its value too where its body is specifications and a return.

**Delegates.** A `Func` or an `Action` of the subset's values is a reference; what it accepts, gives and changes are
functions of it and the arguments, per signature (`Int32.Int32` for `Func<int, int>`), as Dafny's `f.requires` and
`f.ensures` of its `->` arrows, the same in every state:
- `Spec.Pre(f, x)` is `$pre.K(f, x)`, `Spec.Post(f, x, r)` is `$post.K(f, x, r)`, `Spec.Total(f)` is `$total.K(f)`
  (an axiom makes it `$pre.K(f, x)` for every `x`), and `Spec.ChangesNothing(f)` is `$nochange(f)`.
- A call `f(x)` checks `f` isn't null (CSV1013) and `$pre.K(f, x)` (CSV1001), then is `call r := $call.K(f, x)`: a
  procedure that may modify everything, ensures `$post.K(f, x, r)`, `r` in its type's range, and every map as it was
  where `$nochange(f)`, and at every object outside `$frame.K(f, x)` otherwise. A method that calls one modifies
  everything (its callers' frames too, unless its `Spec.Modifies` says less); a loop that does keeps what is outside
  the delegate's frame (above).
- **Through a type parameter.** A `Func<T, R>`'s signature has `Box` where its type has a type parameter
  (`Box.Box`), and its `$pre`, `$post`, `$frame` and the rest are functions of boxes. A delegate has one signature of
  its own; `$has.K(f)` says `f` is of signature `K`, which the type of a value says where it is handed to code that
  takes it by another (a call of a generic method). For each signature `K` and each view `G` of it (the same but for
  boxes), axioms say the view is the delegate's own of the values unboxed:
  `$has.K(d) ==> $pre.G(d, bx) == $pre.K(d, $unbox.Int32(bx))`, and so for `$post`, `$preS`, `$postS`, `$readsS`,
  `$frame` and `$total`. A generic method is verified once, of boxes; no axiom is needed inside it.
- **A collection of a type parameter's values** (`List<T>`, `T[]`, a collection's interface or a sequence, `T` a
  method's) is read in generic code as boxes: one map, `$F.$M.Items.Box`, holds a list's items and an array's cells
  (each an object of its own), and a list has one stub for every such list (the list's own, `List<T>.Add`). Behind an
  interface it is read by what the object is, as any is (`IfcRead`), the boxes' row for a list or an array. Where a
  collection whose element type the caller knows is handed to a generic method, its boxes' row is its own, boxed
  (`Items.Box[xs] := (lambda j :: $box.int(Items.Int32[xs][j]))`, stated through an auxiliary map, before the call's
  other arguments are made where it is a variable); after the call its own row is its boxes', unboxed, where the
  method could write it, and so is the row of a collection the method returns. One collection, two views of its
  elements, made the same at the only place both are in use: the call. A signature that nests such a collection in
  another value is refused (`NestsBoxCollection`): no call would hand its view over. Its length is one, for both.
- **One storage where a generic type holds collections.** A generic class's code reads a collection of its own
  type parameter as boxes too, but the collection may be one that code which knows `T` also holds (a field's list,
  an array given to a constructor), with no call between the two to hand a view over. So for the kinds of element
  such a type parameter is given, every list's items and every array's cells are in the boxes' map, for the code
  that knows the type as well, as Dafny keeps every collection: that code reads
  `$unbox.Int32($F.$M.Items.Box[xs][i])` and writes `$box.int(v)`.
  - Which kinds (`SharedItems`, `KernelTypes.SharedKinds`): a type parameter's collections are read as boxes where
    an expression that is one (a collection of it, or a member declared as a collection of its class's: a field
    `T[]` of `G<T>` read as `U[]` through `G<U>`) is used for more than its reference: indexed, enumerated, given
    to a member or to code without sources, made with elements. One that is only assigned, returned, compared,
    asked its length, or given to a method of the program's hands the reference on, and reads no element: a
    record that only carries an `IReadOnlyList<T>` shares nothing. Such a type parameter shares its kinds if it
    is a type's, or is given a type's `T` (a generic method a generic class calls). The kinds are those of the
    type arguments the program constructs the type with, and of the type parameters it is constructed with, in
    turn (`Int32`, `Boolean`, `Ref`, ...). A program with no such type parameter is translated as before.
    `CSVERIFY_TRACE` prints the kinds, and the first expression that reads each type parameter's collections.
  - `$unbox.Int32(b)` is within `int`'s range whatever the box, and is `x` for `$box.int(x)` with `x` in range: what
    is read of an `int[]` is an `int`, whoever wrote the cell. Every unboxing of an integer type's value is its own
    (`$unbox.Byte`, `$unbox.Int64`), a field of `T` read at `Cell<int>` too.
  - A list's stub is still its element type's (`List<int>.Add`); its `Items()` model is the row unboxed,
    `$unrow.Int32(Items.Box[xs])`, with `$unrow.K(r)[i] == $unbox.K(r[i])` and
    `$unrow.K(r[i := b]) == $unrow.K(r)[i := $unbox.K(b)]`. A multiset of an array (`Spec.Multiset`) is of that row.
  - Collections of two kinds are in one map, so they are told apart as objects of two types are. `$ek(o)` is a
    collection's element kind, stated of a reference by its type (a parameter, a local, a field's value, a new
    array). A field declared as a collection of its class's `T` holds one of the kind the object's type argument
    is: `$ek(Items[o]) == 100 + $targ.Bag_T_.0(o)`, and the code that has the object at `Bag<int>` knows
    `$targ.Bag_T_.0(b)`. Two `int[]` may still be one array.
  - A call of a generic method hands nothing over for these kinds. The caller assumes, of the collection it
    passes, that each element is a box of its type's value (`Items.Box[xs][i] == $box.int($unbox.Int32(...))`), which
    the method's equality and order laws read.
  - Sets and dictionaries, as Dafny's (`Set` is of `Box`, `Map#Elements` is `[Box]Box`): a model's map is boxed at
    each type argument that is a type parameter or of a shared kind. `HashSet<int>`'s is
    `$F.$M.Members.Box: [Ref][Box]bool`; a `Dictionary<string, T>`'s entries are `$F.$M.Entries.Ref.Box` where
    references aren't shared and `$F.$M.Entries.Box.Box` where they are. The code that knows the type boxes the key
    at each index and unboxes the value: `Members.Box[s][$box.int(x)]`,
    `$unbox.Int32(Entries.Box.Box[d][$box.Ref(k)])`. A model in a contract (`Members()`, `Domain()`, `Entries()`,
    at `Spec.Old`, with `Update`, compared with `Map.Const`) is the storage's map itself, so what a stub says of
    a set is said of every box: a new `HashSet<int>` has no member, of any kind.
  - A key is its class of equals. Generic code indexes by `$eqk(b)`, what the type parameter's `Equals` compares.
    `$eqk($box.int(x)) == $box.int(x)`, and `$eqk($box.Ref(r)) == $box.Ref($eqc(r))`, with `$eqc` a class's own
    `Equals` (not known). The code that knows the key's type says what the type says: `$refkey(o)` of an object
    compared by reference and `$keyed(s)` of a string are the reference itself and its own class
    (`$eqc(o) == o`), so `$eqk` of its box is the box.
  - A stack, a queue, a set or a dictionary is handed over by no call, so a method's type parameter shares its
    kinds for them as a type's does. Their tags: `$ek` is `sort * 100 + kind` of one element type (List 1,
    Stack 2, Queue 3, HashSet 4) and `(5 * 100 + key's) * 100 + value's` of a dictionary.
  - A variable given by `ref` or `out` through a type parameter is a box at the call: boxed before it (`ref`),
    unboxed into the variable after it.
- **A quantified fact of a delegate** (`Spec.Forall(0, n, i => Spec.Post(f, xs[i], r[i]))`) is triggered by its
  indexed reads (`xs[i]`, `r[i]`), each alone, not by the delegate's term, which nothing has until the fact is used:
  a caller reads `r[0]`, and the fact gives `$post` of it.
- **In a state.** One that reads state has `$preS.K(f, s, x)` and `$postS.K(f, s, x, r)`, of the state `s` (`$st` of
  the maps), and `$readsS.K(f, s, x)`, the objects those depend on; in two states that agree on those objects they are
  the same (the frame axiom). A fact of one state is carried to another by that axiom, which the solver instantiates
  for a term in one state and a state the procedure has named (`$named(s)`: the state at entry, and wherever an
  assertion or an assumption speaks of a delegate in it). So `Spec.Forall(0, i, j => Spec.Post(f, xs[j], ys[j]))`,
  known before a write that touches nothing `f` reads, is known after it.
- A lambda made one is a reference, new or made before (the compiler keeps the delegate of a static method, or of a
  lambda that captures nothing), with, for every argument,
  `$pre` its `Spec.Requires` (or `true`), `$post` (with `$pre`) implying its postconditions and an expression's value,
  and `$nochange` if it writes no field, cell or object and calls only what writes nothing (`Lowering.WritesNothing`: a
  `[Pure]` method, a method of the program's whose code doesn't either, or a library's member handed only values of its own,
  such as `DateTime.CompareTo`); a method group's the same. They count only as far as they
  depend on its parameters, constants, `this`, and variables never written after they're declared (the rest is left
  out); a precondition that depends on more is of the state it's made in where the lambda says what it reads
  (`Spec.Reads`, below), and CSV1029 where it doesn't. Its body is verified on its own.
- `==` of two delegates is true of one object, false where one alone is null, and otherwise not known: it compares the
  methods and objects they call.
- A method whose specifications speak of a parameter's `Spec.Pre`, `Spec.Post` or `Spec.Total` (and not of what it
  reads) takes it to be the same in every state: `$steady(p)` at entry, and each call of it asserts `$steady` of the
  argument (CSV1001). A lambda or method group that reads no state is steady.
- A state is `$st(`*every element and field map*`)`, of the type `St`, with each map given back by its projection
  (`$st.$F.C.f(s)`), all in one axiom whose let names the state once: linear in the maps. Not a datatype, whose
  theory slows the queries that never use it. In a
  state, a delegate accepts `$preS.K(d, s, x)`, gives `$postS.K(d, s, x, r)` and reads `$readsS.K(d, s, x)` (a
  `[Ref]bool`); a steady one's are its `$pre` and `$post` and it reads nothing. Dafny's frame axiom: two states that
  agree on every field and cell of the objects it reads in the first give it the same `$preS`, `$postS` and reads
  (triggered on a pair of its terms). A call asserts `$preS` in the
  state it's made in, and ensures `$postS` of the state before it.
- `Spec.ReadsOf(f, x)` is `$readsS.K(f, now, x)`; `Spec.Reads(f, x => S)` is `forall x :: $readsS.K(f, now, x) ⊆ S`,
  and `Spec.Changes(f, x => S)` is `forall x :: $frame.K(f, x) ⊆ S`: a call keeps every field and cell of an object
  allocated before and not in `$frame.K(f, x)` (said of an object where a map is read of it after the call: each map's
  condition has that read as its trigger, or a failed proof in a program of many fields instantiates them all without
  end), and `$nochange(f)` makes the frame empty. `ObjSet`'s `IsSubsetOf`
  and `IsDisjointFrom` are the set relations.
- A lambda whose precondition reads fields or cells says so with its own `Spec.Reads(R)`: its `$preS` in the state it's
  made in is its precondition, it reads within `R`, and each object its precondition reads must be in `R` (CSV1029).
  Without one, it is reported (CSV1029) and nothing is known of it. Its own `Spec.Modifies(S)` is its `$frame`.
- A method group of a static method gives its contract (precondition and postconditions, as far as they're steady),
  and changes nothing if it's `[Pure]`.
- A delegate type of the program with a contract (`[ContractClassFor]`): its `Invoke` is a procedure of the contract
  alone, as an interface member is, which modifies everything; a call of one is a call of it, and a lambda made one is
  a new reference (proved against the contract on its own).
- A local a lambda (or a local function) writes is forgotten after every call that may run it: any but a `[Pure]`
  function's or a lemma's.

A method group of an instance method (`a.Twice`) evaluates `a` where the delegate is made (CSV1013 if it may be null)
and is the method's contract with `this` that object; as for a static one, a precondition that reads state isn't
translated. A delegate called inside a `try` may throw, to its handlers.

A method group made a delegate type with a contract (`Step s = F`) is compared with it, behavioural subtyping as for an
override: for every argument, the type's precondition implies `F`'s, and where both hold, `F`'s postconditions imply
the type's (CSV1029 where either might not); where either contract depends on state, CSV1029.

`Spec.Total` of a delegate that may read state is that it accepts every argument in this state:
`forall x :: $preS.K(d, now, x)`.

A method group of a static generic method (`Twice<int>`) is its definition's contract with each argument and the
result boxed where the definition's type is a `T`, as a call of it has them.

Under a method's `Spec.Modifies`, a lambda or method group is made as anywhere; a call of a delegate that may change
anything breaks the frame (CSV1017), one known to change nothing (`$nochange`, `Spec.ChangesNothing`), or only what
is in it (`Spec.Changes`), doesn't. A default frame is one.

In a method that holds permissions (views, `Spec.Acc`), a delegate without a contract is given none, so a call of one,
by the method or by a library member it's handed to, must be of one that changes nothing (`Spec.ChangesNothing`, a
lambda that writes nothing, the group of a method that writes nothing), CSV1016 otherwise; a lambda made there may not capture a view, a
share or a package (it would hold their permissions twice), nor a method group be an `[Owned]` object's.

**Data types.** A data record (a closed hierarchy of positional records) is Dafny's
datatype. A value is a reference (null too) made by its case's constructor function `mk.`*C*`(arguments)`: not null, its
tag (`$tag`, tested by `$is.`*C*) the case's, each field (a function `$d.`*R.f*) what the construction gives it, and
its rank (`$rank`, never negative) above its data parts'. A field of the case's own is its parameter's. A base's is
what the base makes of the argument the record header gives it, at each level in turn (`Ind(Fact Prev) :
Fact(Prev.N + 1, ...)`; `C(int X) : B(X + 1)` under `B(int N) : A(N * 2)` has `N == (X + 1) * 2`). An abstract base
may keep its state without a parameter list: its one constructor, where all it does is store its parameters, each in
a get-only auto-property (`private protected Command(DateTime now) => Now = now;`), is a primary constructor
written out, and `sealed record Start(int Amount, DateTime Now) : Command(Now)` a case whose `Now` is its
parameter's. Such a constructor has nothing to verify. A case under a record base may have one too, and its may
check its arguments first: `if (c) throw ...;`, `P = c ? p : throw ...`, `P = p ?? throw ...`, each of its parameters
alone (`public Filled(IReadOnlyList<Fill> fills) => Fills = fills is { Count: > 0 } ? fills : throw ...;`). Its value
is built where no check throws: in code `new Filled(xs)` throws where one does (to the handlers, or the path ends), and
what follows knows they held (`xs.Count > 0`); in a specification it is defined there. One that computes what it
stores leaves the record outside the subset. A value of a case is that case's constructor of its arguments read back (triggered on
`$is.`*C*): each parameter from the field that holds it as given, and one no field holds (`D(int N) : A(N + 1)`)
from a function of its own (`$arg.`*C.p*, some argument the value was built of). So equal fields mean equal values,
and a record's `==` (where its fields compare as values: integers, booleans, enums, `DateTime`s, `TimeSpan`s,
`Guid`s, arrays by reference, such records) is the references' `==`.
  Where they don't (a string's), a record's synthesized `==` is C#'s: the same reference, or neither null, of one case
  (its `EqualityContract`), each field equal as `EqualityComparer<T>.Default` compares it (a string's contents, a
  record's own `==`); two values of cases not known, of an open data type, are `$dataEq`, a relation not known. A
  record's own `Equals(R)`, or a field the kernel doesn't compare (a list's), makes its `==` not known of two
  references; one reference is equal to itself, as the synthesized operator says before it asks `Equals`.
- A field of a data type is one of its cases (said by its tag, `$tag(f) == 3`: a test `$is.`*C*`(f)` would trigger
  the case's constructor of `f`'s fields, whose fields' cases would trigger more without end, a matching loop that a
  failing proof never saturates), and not null where its type says so (each construction checks its arguments,
  CSV1014); an integer one is in its type's range, and one of a non-nullable reference type is not null. A
  parameter, `this` and a result are of their type's cases.
- An array or collection interface of a type parameter (a `params T[]`, an `IReadOnlyList<T>` field) is read in
  generic code as boxes (above: one storage where a generic type holds collections); where the type argument is
  known, it is read as that type's collection. A static method that makes a case (`Grant(params T[] xs) => new Granted(xs)`) tells its
  callers which case it gives only if it is `[Pure]` (its body is then its function) or says so in a postcondition.
  `Array.Empty<T>()` is `$aempty()`, an array of none: the same each time, so its contract is `[Pure]` (a call that
  reaches it runs nothing of `T`'s, and writes no field).
- A case's init property besides its positional ones (`public IReadOnlyList<T> Undone { get; init; } = ...`) is a
  field after them: `new Refused(why)` has its initializer's value, `new Refused(why) { Undone = xs }` has `xs`. A
  `with` expression (`t with { Seen = t.Seen + 1 }`) is the case's constructor of its arguments, each read back from
  the field that holds it, those it sets replaced (of null it throws, CSV1013); a case one of whose fields is no
  parameter as given (a base's, computed) has copies that no construction gives, and its `with` is not translated
  (CSV1902). `P = P with { ... }` of a field or an auto-property reads it, and writes the copy. A deconstruction
  (`var (amount, now) = c`) reads the property of each of the primary constructor's parameters, in their order.
- A data type's plain getter (`public bool IsGranted => this is Granted;`, not virtual) is a method of it; `[Pure]`,
  its callers know its body.
- Type tests (`is`, `switch` statements and expressions) and patterns (declaration, type, constant, relational,
  `var`, discard, `not`, `and`, `or`, positional and property patterns) test tags and fields and bind their variables;
  a specification's `switch` is an `if`-chain. A cast to a case: in code, where it fails it throws; in a proof, CSV1011.
- `Spec.Decreases(d)` of a data value is its rank. A lemma or `[Pure]` function that may throw (a `switch` without
  a case) is CSV1011.
- Instance members of a data record are procedures (and functions) on `this`, a value.
- A record's `[Invariant]`s (of its fields, and of functions of values: static ones whose parameters are data or
  scalars, `Math.Max`, `Min` and `Abs`) hold of its values. Each construction checks them (CSV1015). A value that
  comes in (a parameter, `this`, a call's result, a field read in code, a constructed one, one a pattern binds, the element a loop is at) is
  `$valid.`*T*, which gives its invariants. Where a case is tested, it also gives its parts' validity, and a base
  type's validity is its cases' (`$valid.Ins(d) && $is.Viol(d) ==> $valid.Viol(d)`). The functions an invariant calls
  read no arrays, so its axiom names no memory. An invariant that reads mutable state is reported from its
  declaration by `StaticChecks` (CSV1015). A value's validity then says nothing of it,
  which is sound, and a construction still checks it.
  A case applied to valid parts, whose invariants hold, is valid (an axiom of each case, triggered on `$valid.`*T* of the
  case), which is how a record a specification makes is one of its type's values, where it is (`Q(new R(1))`).
- A function's axioms hold of arguments of its parameters' types (`Checks.Domain`: not null, in range, `$valid`), which is
  what its body assumes of them (`KProcedure.ValidParameters`). What an invariant is made of assumes no validity.
- A record as an `object` is an object of its own: a reference not null, which no other is known to be, even when
  their values are equal (records have no identity CsVerify models).
- A closed base's constructor that does nothing (`private Avl() { }`) is a procedure of no statements.
- `Ghost<T>` is erased: `Ghost.Of(x)` and `g.Value` are the value.

**Generics.** A type parameter's values are boxes (`Box`); `$box.`*T* and `$unbox.`*T* (each the other's inverse)
take an integer, a boolean, a float or a reference to a box and back where generic code meets code of a type argument:
a generic method's arguments and result, a generic data type's fields. A `decimal` and a `DateTime` are boxed as the
integers they are kept as, a struct's or a tuple's value as the reference it is. Only a null reference's box is null
(`x == null` of a `T`). What generic code gives of a `T` that is one of these is taken to be a value of its type (a
`decimal` in range, a struct's parts in theirs). A `[Pure]` generic member is one function for all its type arguments,
so a specification can't call one that asks what `T` is (`KernelTypes.AsksItsType`, CSV1902). A library's takes a
number for each type argument besides its arguments; in generic code that of a `T` is `$openType(k)`, not known. A generic data type is one data type for all its
instantiations (`List<T>.Cons` of a `List<int>`), and a static generic method (of unconstrained type parameters, or
of `notnull`, `IEquatable<T>` and `IComparable<T>`) is one procedure.

A type parameter's equality and order keep to the laws every implementation must: `EqualityComparer<T>.Default.Equals`,
`object.Equals(a, b)` and `a.Equals(b)` are `$eqk(a) == $eqk(b)` (each box's class of equals, so an equivalence; null
equals only null), `GetHashCode` is `$hash($eqk(a))` (equal values hash the same), and `Comparer<T>.Default.Compare`
and `a.CompareTo(b)` are `$cmp(a, b)`, whose sign is that of `$order(a) - $order(b)` (a total order). An integer's and a
bool's class of equals is its value, and its order its value, so `Same(1, 2)` is false where `T` is `int`; a
reference's are not known (a string's or a record's `Equals` is of its contents). A float's class of equals is its value, `NaN`'s
too (`Equals`, unlike `==`), and `0.0` and `-0.0` are of one; its order isn't known. `a.Equals(b)`, `a.GetHashCode()` and
`a.CompareTo(b)` are of a `T` whose values its constraint says are not null (`notnull`, `IEquatable<T>`,
`IComparable<T>`); that is trusted, as the nullable annotations of a type argument aren't checked.

**Async.** An async method's contract is of its task's result (`T` of `Task<T>`, nothing of `Task`), its procedure's
`result`. `await F(...)` of an async method of the program is a call of it; `await Task.Yield()`, `Task.Delay(...)`
and `Task.CompletedTask` give nothing; `ConfigureAwait` is seen through. At every await other code may run: `call
$await(k)` may change every map but at the objects in `k`, the method's confined locals (each starts null, and only ever
holds a new object or array whose construction doesn't let it out, used only by its fields, cells, null tests,
specifications and `return`); and the locals lambdas write are forgotten. Each method awaits through an `$await$`*n* of
its own, which changes every map but the class fields its proof can't tell apart: the fields its code and contract, its
callees' contracts and the functions it calls don't name, whose values it never reads (a method that invokes a
delegate, or names a predicate, has the whole frame). Its callers still see every field changed. Where
exceptions are seen, a library's await may throw (a fork, as a call's). A call of an async method keeps the caller's
confined objects as they were (no code can reach them), and so does code that isn't known: a delegate invoked, a
lambda LINQ calls that may write.
- **Tasks awaited later.** `var t = F(...)` checks `F`'s precondition there; its result is the task's, given by `await
  t`, `await Task.WhenAll(t, ...)` and, once awaited, `t.Result` (before: CSV1026, it blocks). A ghost `aw$`*n* says
  whether it has been awaited: each return asserts it (CSV1026, "might not be awaited on every path"), and while one
  isn't, every statement is followed by `call $awaitIf(running, k)`, which may change what the method doesn't hold.
- **`Task.Run` and threads.** `Task.Run(() => F(...))`, and `new Thread(() => F(...))` with its `Start()` and
  `Join()`, are tasks: of the call, proved where it starts (a callee of permissions, values
  that don't change), else of code verified on its own, whose result isn't known and which may reach anything (no
  object is kept in hand from then on). A thread needn't be joined.
- **Concurrent code** (`[RunsConcurrently]`, or started alongside) must hold what it uses (CSV1027): a field that may
  change and that no lock guards, or an array's cell, is used only on an object a confined local has, or the one its
  constructor is building.

**Tasks started here.** A task of an async method, of `Task.Run`'s code, or a thread runs alongside the method from
its start to its await or join. Until then the method's uses of fields and arrays must be held (CSV1027, as for code
that runs concurrently: a confined local's object, a new object's initializer, a lock), the locals its code writes are
unknown at each statement, and what the two may race on is a warning (see the race warnings). Every task (a
`Task.Run`'s too, but not a thread) is awaited on every path, through a `finally` too (CSV1026); one started in a loop
is awaited before the next round starts another (checked at each way back to the head). A `Task.Run` of code that
returns a non-nullable type, or a delegate's task, gives a value that isn't null.

**Locks.** `lock (_lock) { ... }` of a lock object (a readonly `object` field of this object, or a static one) is its
`Monitor.Enter` and its `finally`'s `Monitor.Exit`. Entering forgets what the lock guards (`[GuardedBy]`, at this
object: others have had it) and gives its `[LockInvariant]`s; leaving proves them (CSV1024), on every way out,
exceptions included; a constructor's end proves its object's, and a static constructor's its type's static ones
(CSV1024). A lock of anything else (`lock (_forks[i])`, a `new object()` being a new reference) guards nothing the
kernel knows of and changes no state; it mustn't be null (CSV1013), and two nested locks of one array's elements are
taken in increasing order of index (CSV1025: the outer index must not change under the
lock). Whether each use of guarded state is under its
lock (CSV1023), and the other checks made from the syntax (lock levels, concurrency marks, flags, atomics, a data
type's invariant's dependence), are `StaticChecks`', which run for every method.
A `SemaphoreSlim` of count 1 that guards state is a lock that can be held across awaits: `await g.WaitAsync()` (or
`g.Wait()`) takes it as entering a lock does, an await inside its `try` keeps what it guards (nobody else can have it),
and `g.Release()` proves its invariants (CSV1024); a static gate's state is kept as an instance's, and a
`[GuardedBy(nameof(g))]` method's awaits keep it too (its caller holds the gate all along). Starting such a method's
task without awaiting it there is CSV1023: it would run alongside its caller. A semaphore that guards nothing (of any
count) changes nothing the kernel knows of. Taking it while it's held is reported by the static checks (CSV1025).
A lock statement inside one of the same lock, on the same object, changes nothing (a monitor is reentrant); a call
under a lock of what may enter it again (code of the program's not `[GuardedBy]` that lock, or a library member that
may run the program's code) needs its invariants at the call (CSV1024), as does a call of such code from a
`[GuardedBy]` method.

**Lock levels.** Locks may be taken one inside another, and code may be called under them: in which order levels
are taken, what a call may take (through every call, override and callback), delegates, waits under a lock, and
`Monitor.Wait`, are `StaticChecks`' (CSV1025), from the lock-level analysis (`LockLevels`). Boogie proves the rest: two locks of one `OrderedBy` field or class, of two objects (a variable's, a parameter's, a readonly field's,
or this), are taken in increasing order of their id, where both are taken (`from.Id < to.Id` before `lock (from.Lock)
lock (to.Lock)`) and at a call that takes the second of an argument (CSV1025). A lock may be another object's lock
field, its guarded fields forgotten at that object, or an object of a class with a level. A call under a lock that
takes the same object's lock again is fine (a monitor is reentrant); where the order of two objects' locks can't be
told (a call of what takes the second of something that isn't a local, a parameter or a field), CSV1025.

`Monitor.Wait(o)` gives `o`'s lock back and takes it again: its invariants are proved at the call (CSV1024), what it
guards is forgotten, and its invariants are assumed again; with a timeout it says whether it was pulsed (unknown).
`Pulse` and `PulseAll` change nothing here. That the lock is held, and nothing else is, are the static checks
(CSV1023, CSV1025).

**Tasks one is given.** A `Task` or `Task<T>` parameter or local not started here is a reference: `await t` lets other
code run (what the method doesn't hold is forgotten) and gives a value nothing is known of; `t.Wait()` is a library
call that changes nothing here, and `t.Result` a value not known.

**Atomic fields.** An `[Atomic(Step = nameof(S))]` field's map is what this thread last saw or wrote there. A read in
code first lets the others take steps (a fresh value, the same or `S(last, now)`), and is then known; a plain write is
proved a step from what it overwrites, which the others may have moved too (CSV1030); `Volatile.Read`/`Write` and
`Interlocked`'s `Read`, `Exchange`, `CompareExchange` (a step where it compares equal), `Increment`, `Decrement` and
`Add` (wrapping, as at run time) are each one step after the others'. A plain read or write of one that isn't
`volatile` is CSV1030. Wherever the field is forgotten (a call, an await, `$havoc`, a delegate's call) it went by
steps (free postconditions, at every object allocated before and at the statics'), and at every loop head it went
by steps since the loop was entered (a snapshot of its maps taken on the way in): each change of it is a step, and steps are transitive (proved by the static checks,
CSV1030). An atomic field needs no lock in concurrent code.

**Try-locks.** An `int` or `bool` flag that guards state is a lock taken by `Interlocked.Exchange(ref f, 1)` (or
`CompareExchange(ref f, 1, 0)`), which gives back what it was (unknown): on the edge of the `if` where it was free,
what it guards is forgotten and its invariants hold, as a lock's on entering; `Volatile.Write(ref f, 0)` (or
`Interlocked.Exchange(ref f, 0)`) gives it back, proving them (CSV1024). Taken again by the thread that holds it, it
isn't free. Whether it's taken and given back in that form (CSV1023) is the static checks'.

**Tasks with permissions.** A started task's postcondition may read only what never changes and what it gives back,
to its left (CSV1016 at the start: by the await, others may have changed the rest); a
task can't be given views or its `[Owned]` receiver (CSV1901). Code that runs alongside other code reads only cells
it holds (CSV1016). A task or thread of a callee whose contract names permissions (`Spec.Acc`) runs in two
phases, as a fork and a join: its start (`Task.Run(() => F(...))`, `new Thread(...).Start()`, a call `Task.WhenAll`
awaits, `var t = F(...)`) checks its preconditions there and gives it the permissions they ask for, and nothing
returns (`Task.WhenAll` starts each of its tasks before it joins any); its join (`await t`, `Task.WhenAll`, `Join()`) calls its twin `F$started`, whose preconditions are free (they
were checked), and takes back what its postconditions give. In between the method holds only what it kept. An await,
and each statement while a task runs, keeps what the method's permissions cover too: the cells it holds (`cells`), the
fields of the objects whose views it holds (`perm`). A task that fails gives nothing back: its await goes to the
handlers with what it read forgotten, and so does a join, of what the postconditions read but don't give back.

**Well-definedness.** A specification is checked well-defined where it's evaluated, as Dafny's are (CSV1012): for the
preconditions, in a procedure of their own (`P$wf`, given the parameters but not the preconditions, which `P` itself
assumes at entry), each under those before it; at each return for the postconditions, at the loop head for an
invariant, where an assertion is. Well-defined means an array read is in bounds and of an array that isn't null, a
divisor isn't zero, and a function's precondition holds where it's called; each under what `&&`, `||` and `?:` make
hold there, and over a quantifier's range. The check is `assert {:subsumption 0}`: not assumed after it, so what an
ill-defined specification says stays unknown. Over a quantifier's range the condition is a quantifier too
(`forall k :: 0 <= k < n ==> 0 <= 4 * k + 1 < len(r)` for a body that reads `r[4 * k + 1]`), and where it is assumed
(a callee's postcondition, promised well-defined; an invariant, in the loop) its trigger is the read it is the
condition of (`{ $E.Char[r][4 * k + 1] }`). It names no other term of `k`, so the solver's own choice would be
the index's arithmetic, which every product by 4 in the proof matches.

**Quantifiers.** `Spec.Forall(lo, hi, k => P)` is `(forall q$k: int :: lo <= q$k && q$k < hi ==> P)`, and
`Spec.Exists` is the `exists` of `lo <= q$k && q$k < hi && P`.

**Functions.** A `[Pure]` or `[GhostFunction]` method whose body is one expression is also a Boogie function, as
Dafny's functions are: on a layer, the memory it reads (as Dafny's take `$Heap`), `this` for an instance one, and its
parameters. The memory is the field maps it (or a function it calls) names, and the element maps; but a function that
reads arrays only through its own array parameters takes those arrays' elements instead (`$E.Int32[a]`), so writing
another array leaves its value as it was. Its definition is an
axiom: where its precondition holds, its value on layer `$LS(ly)` is its body, whose calls are on layer `ly`. Another
axiom makes every layer's value the same. A specification calls it on `$LS($LZ)`, so each use unfolds the definition
once; only a call back into its recursion group is on the layer below (Dafny's rule), any
other has a specification's fuel. A recursive function that reads no memory (or only its own array parameters)
has Dafny's literal axioms too: applied to literals it unfolds on the layer it is on, spending no fuel, and its
parameters are literals in the body, so what it is applied to there is literals again (`e - 1` of a literal `e`):

```boogie
axiom (forall ly: LayerType, b: int, e: int :: { Pow($LS(ly), $lit(b), $lit(e)) }
  $lit(e) >= $lit(0) ==> Pow($LS(ly), b, e) == (if $lit(e) == $lit(0) then $lit(1) else cs#mulU(b, Pow($LS(ly), $lit(b), $lit(e - 1)))));
```

One axiom is of the parameters its `Spec.Decreases` names (`Sum(a, 5)` of any `a`), one of them all; of integers,
which are what `$lit` marks. An application to literals alone is itself a literal (`Fib(Fib(5))`). So
`Pow(2, 10) == 1024` and `Fib(10) == 55` are computed, with no lemma. How far is the solver's: each instance costs
one more than the term it is of, and it stops near twenty steps (Dafny sets the same limit at 44 and gives these
axioms weight 3: about fourteen). Under a quantifier, of its variable, an application's definition is unfolded once
for every value in the quantifier's range (an assumption where the specification is read, and at a call for the
callee's preconditions); that equation applies again to the applications in its
body, so recursion over a range unfolds as far as it needs to. Its postcondition is an axiom of every value where its precondition holds, and a
run-time `[Pure]` function's value is in its type's range. The method stays a procedure, which verifies the body and
says its result is the function's value on `$LS($LZ)` (so a call in code knows its body too). A `[GhostFunction]`, and a lemma, is ghost code: its arithmetic is
mathematical.

**Opaque functions.** An `[Opaque]` function's applications, outside its own recursion group, are not on `$LS($LZ)`
but on a fuel of its own, a constant. The definition and the literal axioms are of applications on `$LS(ly)`, which
the constant isn't known to be, so they say nothing of them; the postconditions and the range are axioms of every
layer, so the contract is known. `Spec.Reveal(F)` assumes a boolean that makes the fuel one layer, from that
statement on. (Dafny's `reveal F();` assumes such a constant too, `reveal_F`; there it is an argument of the
function, and the definition is of applications where it is true. Here the fuel has that argument's part.)

```boogie
const $fuel.f$V: LayerType;
const $reveal.f$V: bool;
axiom $reveal.f$V ==> $fuel.f$V == $LS($LZ);
// an application, anywhere:    f$V($fuel.f$V, c)
// Spec.Reveal(V):              assume $reveal.f$V;
```

The assumption is of constants nothing else constrains, so it adds no fact but the definition's. In another
function's definition the application has the same fuel, so it is as hidden there, and as revealed; and a call in
code says its result is the function's value on that fuel, so it knows no more of the body than a specification does. `[Opaque]` on a
method that isn't a function, and `Spec.Reveal` of other than an opaque function by its name, leave the method not
verified (CSV1902).

**Termination.** Ordinary methods are verified for partial correctness, so only what
`Spec.Decreases` gives is checked:
- a call back into its own recursion group (the methods that call each other), of a method with a measure from one
  with a measure: the callee's at the arguments, in the state at the call, below the caller's at entry (`old`, as
  Dafny's), lexicographically (CSV1008);
- a `[Pure]` method or a lemma that recurses without a measure might not terminate, which would make its definition
  unsound: CSV1011. A call of a member that an override or an implementation may answer leads to each of them
  (`LeadsBack`), a library's member too: `L.Odd()` in `Not.Odd` leads back to `Not.Odd`. So does `base.V()` in a
  `[Pure]` override, as the function `V` of this object is the override's;
- the default measure, where neither states one, is the object (`DownItsFields`): a data value's rank, else
  `$made(o)`, when `o` was built. In an immutable class, what a readonly field of `o` holds was built before `o`:
  `$made(v) < $made(o)`, known where the field is read (`BuiltBefore`). It holds as no such field is written once `this`
  has escaped (CSV1015). Nothing is known of what a list in a field holds, nor of a settable field: those need
  `Spec.Decreases`;
- a loop's `Spec.Decreases`: its value at the head of each iteration, and at each edge back to the head, below it
  (CSV1007).

Below is Dafny's rule: the value before isn't negative, and the one after is less (it may be negative: McCarthy's 91
function's `101 - n`). The measure's check isn't assumed after it (`{:subsumption 0}`), so the loop's invariant is
checked on the same edge whether or not the measure went down.

## The subset

So far: static methods, and instance methods and constructors of [plain classes](#the-translation-construct-by-construct),
over the C# integer types, `char`, `bool`, one-dimensional arrays of them and objects of those classes (parameters,
locals, results, fields), with arithmetic, conversions, comparisons, `if`, loops with invariants and measures, array
reads, writes, lengths and allocation, fields, object creation, calls of each other (recursive too), `Spec.Assert` and
`Spec.Assume`; `[Pure]` and `[GhostFunction]` methods, lemmas, `Spec.Decreases`; and in specifications `Spec.Forall`,
`Spec.Exists`, `Spec.Old`, `Spec.Result` and calls of functions.

Also `ref` and `out` parameters, `[Owned]` classes with their views and invariants, `Spec.Acc` of objects, and
predicates with `Spec.Fold` and `Spec.Unfold`, functions over them, array-cell and single-field permissions.

Also strings and the string members with stub contracts, and quantifiers in code.

Also inheritance: base classes, virtual, abstract and override methods, interfaces, properties with code, and
`Spec.Reads`.

Also exceptions: `throw`, `try`/`catch` by type, rethrow, `finally`, `using`, caught checked overflow, `Spec.EnsuresOnThrow`,
and a `throw` expression (a `switch` arm's `_ => throw ...`).

**Generated code and ill-typed translations.** Generated files are compiled with the program but not verified. A
partial method whose body a source generator writes (`[GeneratedRegex]`'s) is called by its contract, which is none,
and by what the effects analysis says that body may change, as a method `--only` doesn't select is. A method whose
translation Boogie doesn't type check is left out (CSV1902), with its callers, and the rest of the program translated
again; so is one whose function's definition doesn't.

**What code called from here can't change.** A call of code whose contract isn't known (a delegate's, an unknown
sequence's `MoveNext`, a library member that may run the program's code) may change anything such code may. A field
only its object's construction writes isn't one of those: a `readonly` field, or an auto-property without a setter
or with an `init` one, of an object that exists is as it was after such a call, and at the head of a loop that makes
such calls, for the objects there when the loop was entered. Not a member of an entity or an owned type of an EF
model, which EF fills whatever its accessors say. Not across an `await` or an iterator's `yield` either: there the
method's caller runs, which may be a constructor still making its object.

**In its constructor, an object is nobody else's until it is handed over.** Where the class derives from `object`
and the constructor chains to no other and makes no lambda, local function or delegate of its own methods, no code
the constructor calls can reach the object before `this` is used as a value (an argument, a receiver, something
stored). Until then its fields are as the constructor left them after every call, and at the head of a loop that
makes calls. From then on it is an object like any other.

**Records and values.** A positional record's other constructor that only chains to one of its own (`public Mark(int
at) : this(at, 0) { }`) leaves the record a data type: a value it builds is the primary constructor's, of what it
hands on, and what it computes on the way is checked in the constructor's own procedure. `with` on an object of a
sealed record class (a value object) makes a new object of that class, each member the original's, then stores what
the expression sets (not where the class has a copy constructor of its own). A value type's or a data type's own
`ToString` is a method like its others. A tuple may hold a tuple (`(a, (b, c))`, which one of more than seven parts
is too). A switch expression over a tuple tests its parts in turn, a nullable value's as its value's where it has
one. A function's definition is its expression converted to its type, as C# converts it (`int? F(bool b) => b ? 1 :
default;` gives 0, an `int?`, where `b` is false).

**Database queries as values.** A query on a context's set kept in a local written more than once, chosen by `?:` or a
`switch` expression, or returned by a method of the program (Lowering.QueryValues) has an origin: a join, over every
value it may have, of entity, context, tracking and whether filters are ignored, the least fixed point where a value is
made of the local itself (`q = q.Where(...)`). Values of different entities, an operator that doesn't give rows of its
source's table (`Select`, `Join`), a write that isn't an assignment (`ref`, `out`), an override and recursion have none
(CSV1902). Where it is read, it is its table filtered by a predicate not known (a map havocked at the read), the value
evaluated and not null (CSV1013). A context that isn't the same field on every path is some context, not null. What
the database refuses is checked where the query is made: its operators aren't seen again where it is read.

**Queries as values, and sources that branch.** A query of LINQ to Objects that isn't read where it is written
(returned, handed to a method, kept in a local and passed on) is some sequence, not null, which reads its source and
runs its lambdas when it is enumerated: its lambdas are pure and state no precondition, and what it gives isn't
known here. A source that is one of two (`a ?? b`, `c ? a : b`) is whichever it is: the flow graph keeps it in a
capture written on each path, which is a variable, and no name for what one path gave it. `Order()` and
`OrderDescending()` are a stable sort by the elements themselves; `MinBy` and `MaxBy` take a date's or a time's key
too; a typed id (a record struct) is compared by its value in `Distinct` and the like. A `Select`, `Where` or `OrderBy` of LINQ to Objects whose lambda isn't an expression a definition reads (it
calls, or makes an object) gives elements not known; where the effects analysis finds that the lambda changes nothing
that was there (`FieldEffects.ChangesNothing`), nothing is forgotten, and the lambda is checked of an arbitrary element
of its source (`Lowering.AppliedToAny`) but in a `foreach`'s query, whose loop's body runs between its calls (there it
is verified by itself, of any). A collection made of another
(`new Dictionary<K, V>(other)`), where no stub says more, is a new one: of a collection of its own type, what that
one holds; of anything else, what isn't said, and it may throw. `x is var y` names any value. Objects a `Select` makes
(`xs.Select(x => new T { A = x.A })`, of a class whose constructors run nothing) have each member the initializer
leaves out at its type's default; made with a constructor that only stores its parameters, each member is its argument. `Enumerable.Range(start, count)` is
`count` integers from `start` (CSV1001 where `count` may be negative or the last is past `int.MaxValue`: .NET throws),
`Enumerable.Repeat(x, count)` `count` of `x`. An `Aggregate` whose accumulator is no integer or `double` (a string
built up, an object) is a fold nobody defines here: its step is pure and states no precondition, its seed is
evaluated, without a seed the source has an element (CSV1001), and it gives a value of its type, not known. An array of a
non-nullable reference type that a library member without a stub hands back (`Split`'s) holds no null there, as the
library's type says. A property with a
setter of its own, assigned a value that branches (`P = x ?? throw ...`), has its setter called there.

**Static auto-properties** are the static fields they are kept in: one without a setter a static readonly field (a
value of the run's that never changes, not known which), one with a setter a static field.

**A type's initialization** is a unit of its own (`C..cctor`): its static initializers in order, then its static
constructor. All other code takes a static member for set: not null where its type says so, a readonly one of one
value. So before each step of that unit, every static member of the type that the step may read, itself or by what it
calls, must be set (`$set$F`, CSV1039; `StaticInitialization.ReadBy`), and at its end each one not nullable is
(CSV1014). What the initialization changes outside its type happens where the type is used: a call of `C..cctor` before a
static member or a constructor is, unless it changes nothing (`Starts`), and `FieldEffects` counts it among the user's.

**A library's own operator of values** that the kernel has no model of (`TimeSpan * double`, `TimeSpan / TimeSpan`)
reaches none of the program's objects: its operands are evaluated, it changes nothing, what it gives is a value not
known (nor that it gives the same again), and it may throw. A library's call of values and of its own objects (a
`TimeZoneInfo`) in a LINQ lambda is likewise a value of each element as it is read there, in a selector or a
predicate.

**Lambdas and local functions** are units of their own: a procedure each
(`C.nested$<position>$<parameter types>`), which nothing calls; a call of the delegate is of its contract. What one
captures of the methods it's in, parameters and locals, comes in as an input of its own (`p$x$c`, `l$y$<n>$c`; the
cell of one that is written, `l$y$<n>$cell`: Closures, above), so its contract (`Spec.Requires`, `Spec.Ensures`, `Spec.Reads`) can name it. Each is some value of its type, since it
may run at any time: in range, allocated, not null where its type says so; a local with one value all along (a
`foreach`'s, or one assigned only where it's declared) that the compiler's flow analysis has as not null is not
null. A query clause's own parameter (the object its previous clause made, a group) is never null. The lambda
knows what its method requires of what never changes: that a delegate it captures is steady, and `Spec.Pre` and
`Spec.Total` of it. A shared variable is, in its precondition, its value at entry, and in its postconditions its value
at each return, as a field is. An exception in a lambda leaves it: the method's `try` and `finally` around it are not the lambda's. `this` is the
method's, where it has one. A local function is called as a procedure is: its captured inputs passed after its
arguments, as they are where it's called (the method's variables, or what a lambda calling it captures in turn). A
variable passed by `ref` that
the flow graph captured before an argument after it branches (`Add(ref x, c ? 2 : 3)`, `Add(ref x, (x = 10) > 5 ?
...)`) is the variable itself, as it is at the call; an assignment as an expression is written, then its value.

**Library members with stubs.** A library member (not a collection's) whose stub contract the library gives, not
generic, of the subset's types (a static one, a string's, `s.Trim()`, or a library object's method or accessor), is a
procedure of its contract, which its calls call: its preconditions checked, its postconditions assumed. It modifies
what CsVerify's effects analysis says it may: the models of the types its `Spec.Modifies` names, the arrays it is
handed, everything where it may run the program's code; with a frame, at that frame's objects only. A library object's
constructor whose stub says something is a procedure that gives a new object, as a collection's is: it modifies
`$Alloc` and the models its contract names, at no object allocated before, but for its `Spec.Modifies`. A `[Pure]`
one is a function (as before), and so is any static one of the library's with a `[Pure]` stub (`Math.Clamp`,
`Math.Sign`): its precondition checked where it's called. A call in a body's assertion of what isn't `[Pure]` is
unknown there, with a warning (CSV1900), and so is a computed property's that isn't `[Pure]`. Each
stub a proof assumes is listed with the method. In a specification, `a ?? b` is `a`
where it isn't null (a nullable value's value), and `a?.m` null where `a` is, else `m` of it (a value made a
nullable one).

**State functions.** A `[Pure]` stub of an instance member of an object the kernel has no model of (a library class
that is no collection, a library's interface; not one the kernel reads itself, a collection interface's `Count` and
indexer) is a function `lib$T.M(s: St, hidden: [Ref]int, this, args)`, applied to `$st(...)` and `$F.$M.Hidden`: Dafny's
function without a body, of the heap. Its postconditions are its axioms, where its preconditions hold, with the state's
maps read by their projections (`$st.$F.C.f(s)`). `$F.$M.Hidden` stands for the state of such objects, which no map of
the program holds: it is not in `$st` (so a list interface's `$ocount` is not of it), a library call without a contract
writes it at each such object it is handed (as it writes an unmodeled collection's `Version`), and a procedure of a
stub's contract or of a body that isn't translated modifies it (not a lemma's or a ghost method's, which modifies
nothing). No `Spec.Modifies` frame is of it, as none is of what a library call changes. One function and one procedure per construction of
the type (`lib$IReadOnlySet<int>.Contains`), as for a collection's members, since a contract names the type's other
state functions (`TryGetValue`'s, `ContainsKey` and the indexer). Where one modeled collection of the subset implements
the interface at these type arguments (found by matching: `Dictionary<K, V>` for
`IReadOnlyCollection<KeyValuePair<K, V>>`) and its member is a function of its models, an axiom links them:
`$coll(this) ==> lib$I.M(s, hidden, this, args) == lib$C.M(models, this, args)`, Dafny's override axiom. A member
that an implementation in the program gives without `[Pure]` is no function: a call of it is a library call.

**Functions of the state.** A `[Pure]` member of the program that reads a state function, or a collection behind an
interface, in its body or its contract is a function of the state, as Dafny's function that reads the heap takes the
heap: it takes every map of the state (the arrays', each field's, each model's, and `$F.$M.Hidden`), so its axioms can
name the state, `$st(h...)` of its parameters. So is one an override may answer (which reads what any of them might,
and whose dispatch axiom equates it with each override's function, of the same maps), one with no definition whose
declaration names such a collection, and one that calls a function of the state. Its body is its definition, of every
state, and its postconditions are axioms, as any function's:
`f$C.Has(ly, maps, this, x) == lib$IReadOnlySet<int>.Contains($st(maps), hidden, hSeen[this], x)`. An application gives it
the maps as they are (all of them, whatever the application's procedure reads), or a call frame's snapshots of them in
`old(...)`. Its value is the same until something is written. A member taken as a function for its body alone (no
`[Pure]`) that reads through an interface is one of these too: `public bool HasRows => Rows.Count > 0;`.

**Lifted arithmetic.** `+`, `-` and `*` of two nullable values of one integral type (`int? + int?`) are null where
either is, else the operation of their values, checked as code's arithmetic is (the values 0 where either is null,
which can't overflow). `&`, `|` and `^` of two `bool?` are three-valued (C# 12.13.5): `&` is false where either is
false, `|` true where either is true, else null where either is null, else the values'. Static properties' getters
and setters are methods, as instance ones are.

**Compound assignment.** `x op= y` is `x := x op y`, as Dafny's and Boogie's frontends desugar it: one lowering of
a binary operator applied to two operands (`Lowering.Operator`) serves the binary expression and the compound
assignment, so every operator the one has (a `bool`'s `|`, a string's `+`, a lifted one, a decimal's, a
`DateTime`'s, the program's own, a library's) the other has. The assignment's type is the operator's result
converted to the target's (`byte += int` is checked, or wraps, at `byte`); one through a user-defined conversion
isn't translated. As an expression it is assigned to a variable of its own first, which is its value.

`this` that the flow graph captures before a later operand that branches (`M(a ?? b)`, the receiver taken before
the argument) is `this` where it is read, in a constructor and anywhere else.
**Constructors' `this` as a value** (passed, stored, a call's receiver) is handed over: the object must be built
there, its non-nullable fields set and its invariant holding (CSV1015), and is an object like any other after.
**Deconstruction** of a tuple into places, `(a[i], a[j]) = (a[j], a[i])`, evaluates what finds each target, then every
value, then writes each target in order (C# 12.21.2): fields, properties, cells and variables, declared there or
nested (`(x, (y, var z)) = ...`), and of a value that branches (`(State, Note) = b ? (1, null) : (2, note)`). A
user-written `Deconstruct` in one is not translated. In `Spec.Old`, a parameter the body assigns is the parameter as it came in.

**`in` parameters of values** (`in int x`) are by value: the callee can't change them.
An argument must be a local, a parameter or an array's cell (whose callee writes no array: else CSV1901, "the cell
and the parameter would disagree"); anything else is CSV1901 ("not supported"), and a struct's member isn't
translated.

Also the collections (`List`, `Dictionary`, `HashSet`, `Stack`, `Queue`) with their models and stub contracts, `Seq`
and `Map`, `foreach` over arrays, strings and collections, `Spec.Index`, and delegates: `Func` and `Action` values with `Spec.Pre`,
`Spec.Post`, `Spec.Total`, `Spec.ChangesNothing`, `Spec.Reads`, `Spec.ReadsOf`, `Spec.Changes`, calls of them,
lambdas and method groups; delegate types with contracts.

Also data records (Dafny's datatypes, with patterns, ranks, invariants), `Ghost<T>`, generic data types, generic
methods, generic classes and type parameters constrained to references; interfaces as parameters and fields.

Also arrays of objects and strings, and null patterns of references.

Also exception filters, `Spec.Multiset` and `Bag`, collections keyed by strings, a dictionary's `Keys` and `Values`,
and reading collections through their interfaces. A dictionary's `Keys` and `Values` are LINQ sources too (as many
as its count, each key one it has, each value its key's, in some order), and kept as a collection they are a view of
the dictionary, read through its interface. `GetValueOrDefault` is the dictionary's value of the key where it has
it. `IReadOnlyDictionary<K, V>` is a reference to something that maps keys: its members are library calls, which
change nothing and say nothing of what they give. Its `Keys` and `Values` as a LINQ source (`rates.Values.Sum()`) are
a sequence not known, of elements of their type; the dictionary mustn't be null (CSV1013).

Also: delegates handed to library members (each element's precondition where the member calls it with the
elements, Parallel.For's indices, totality otherwise), ref locals, `await foreach` over library streams, library
awaits with and without stubs, tasks started inline in `Task.WhenAll` and in batches, library objects and tasks in
fields, classes with an `Equals` of their own (an override of `Equals(object)`, or `IEquatable<C>.Equals(C)`, which
`EqualityComparer<C>.Default` calls: an unknown equivalence; so for a base class or an interface of one, `object`, and a
library's classes), collections' `[Pure]` members and stubs'
`[Model]`s as functions of the models, `Zip`, `GroupJoin`, `RightJoin`, lazy queries kept in a local, explicit
enumerators, the Spec library's trusted lemmas.

Also classes of the program that derive from a library class (`Collection<T>`, its virtual members overridden: a call
of the library's members on such an object may run them, so it forgets everything but what a spec assembly keeps; the
constructor of a base that isn't the framework's is a call by its contract, translated where its header says that it runs
no code of others) or implement the library's
collection interfaces (read through them, they're unknown at each read).

Explicit interface implementations (`int ICounter.Next()`) are procedures like any other, held to the interface's
contract.

Iterators (`yield`): the body runs at the first `MoveNext`, after the call, so at its start, and after each `yield
return` (its value evaluated, with its checks), the caller's code may have changed anything; `yield break` returns,
and what the call gives isn't null. An iterator's postconditions would be of the enumerable, made before its body
runs: not translated. At a `yield return` in a `try` with a `finally` (a `using`'s and a nested `foreach`'s too) the
caller may stop: a branch of its own runs the finally blocks around it, innermost first, and ends (`OrDisposed`). A
`foreach` over any other `IEnumerable<T>` (an iterator's, a parameter's) evaluates it once,
as the control flow graph has it (`xs ?? Enumerable.Empty<T>()`, which is a sequence of none) (a
null one throws, CSV1013); each `MoveNext` may run the program's code, so may change anything, its answer unknown; each
element is a value of its type; `Spec.Index` counts the edges back to the head. Its `finally`, which every way out runs
(`break`, `return`, an exception), disposes of the enumerator, whose code may change anything as `MoveNext`'s may. So is
a query that writes as it is enumerated, itself or its source (`StaticChecks.WritesAsEnumerated`): any other is read
once, where the loop starts.

Not yet (such a method is not verified, CSV1902, with why): what the sweep's trace lists for a program (`CSVERIFY_TRACE_FILE`).

A filter (`Where`; and `Distinct`, `GroupBy`, `Union`, `Intersect`, `Except`, `DistinctBy` over each first
occurrence) is a count, `c[j + 1] == c[j] + (keep(j) ? 1 : 0)`, and the indices of its matches, `ix`, increasing:
that fact, `ix[i] < ix[i + 1]`, is triggered on the two indices together, as one alone would make the next and so on
without end.

**Fuel.** The count, a `Sum`'s partial sums and a fold's accumulator (`Aggregate`, `Q.Fold`, `Q.Scan`) are running
values, encoded as Dafny encodes a recursive function (`Lowering.Linq`'s `Running`). The value is a function of an
index and a layer together, `c[j, ly]`:

```boogie
assume (forall ly: LayerType :: { c[0, ly] } c[0, ly] == 0);
assume (forall j: int, ly: LayerType :: { c[j, $LS(ly)] } c[j, $LS(ly)] == c[j, ly]);
assume (forall j: int, ly: LayerType :: { c[j, $LS(ly)] }
  1 <= j && j < n + 1 ==> c[j, $LS(ly)] == c[j - 1, ly] + (if keep(j - 1) then 1 else 0));
```

The step is said of a layer `$LS(ly)` by the layer below it, so it unfolds back from an index only as many steps as
the term naming it has layers. The program reads the value at `$LS($LS($LZ))`, as Dafny reads a function where it
is asserted of (`CSVERIFY_FUEL`: another number); what is said of every
index (`0 <= c[j] <= j`, the matches' indices) is said at `$LZ`, which unfolds nothing, and
`c[n, $LS($LS($LZ))] == c[n, $LZ]` names the last value at the read layer wherever the count is spoken of. So a proof
that fails ends: an unprovable `xs.Where(p).Sum(f)` is reported in a second, where the recurrence without layers
(`c[j + 1]` of `c[j]`, which the solver used of each `c[j]` it made) ran until the time was up.
- One map of the two indices, one quantifier of the two variables, as a function of two arguments in Dafny. A
  map of maps (`c[ly][j]`, `c[j][ly]`, or a map for each layer) has rows that are arrays: two layers are equal
  arrays, and two indices' rows are where a step adds nothing, so the solver takes them for one and the bottom
  layer unfolds too.
- A running value read in the step of another (a count in a sum's selector) is read at one layer there, as a
  function called in another's body has fuel 1 in Dafny.
- Over a sequence written out the value is computed, as a function of a sequence display is in Dafny (`Lit`). The
  running value is a function of the index, and it has Dafny's literal axiom: at an index that is a literal the step
  is on the same layer, and the index before is a literal too.

  ```boogie
  assume (forall j: int, ly: LayerType :: { c[j, $LS(ly)], $lit(j) }
    1 <= j && j < n + 1 ==> c[j, $LS(ly)] == c[j - 1, $LS(ly)] + (if keep(j - 1) then 1 else 0) && $lit(j - 1) == j - 1);
  ```

  A sequence is a length and its elements' function here, so what makes it a display is its length being a
  literal: an array's or a collection's initializer (`$lit(8) == 8` is assumed where it is made), a string the
  program writes, and a length a contract gives (`a.Length == 3`, a literal under `==`). A length made from
  literal ones is one, as a function's application to literals is: a filter's count at a literal index, and a
  flattening's offsets (a `SelectMany`'s, a join's pairs) where the outer index and each inner length are. A
  first occurrence's fact (`Distinct`, a group's key: where an element is none, one before it is the same) is used
  at once at a literal index of a sequence of literal length, where otherwise it is used late. A length
  that is arithmetic of others (a concatenation's) is a literal where the program writes that number, as `Fib(n + 1)`
  is in Dafny. It stops near twenty steps, as a function's does (**Functions**): a sum over thirty elements written
  out isn't computed.
- A filter's `ix` is the Skolem function of "there is an i-th match": what is said of `ix[i]` (it is an index
  of the source, the predicate holds there, `i` matches are before it) is used where a proof names `ix[i]`, and
  that the indices increase where it names two neighbours. A proof that at most one element matches names none:
  it refutes "two match" (two rows of one key), and the two are its witnesses. They are named once, where the
  filter is: `c[n] >= 2 ==> ix[0] < ix[1]`. Every such proof downstream has them, whatever it is of: the filter's
  own `Single`, a join of it on keys, the first row of it in a key's order.
- What is left to the solver: a predicate that divides by a variable (`y / x > 1`) is nonlinear, and a failing
  proof over it takes a fraction of a second or the whole time limit, with or without an outer comprehension.

A first occurrence (no element before it the same) is a map of its own: where it is one, none before is
the same; where it isn't, `seen[j]`, one before, is. Not the `exists` itself inside the count's facts: each instance
of that made an element the solver hadn't, whose own instances made more, and a failing group query was undecided.
The group queries' failing assertions are decided whole, in seconds.

## How it's checked

`BoogieEngineTests` checks the diagnostics of every method of a corpus (one of each construct, a bug of each kind),
`samples/Good` and `samples/Buggy` against a snapshot (`tests/CsVerify.Tests/Expected/BoogieEngine.json`, written
with `CSVERIFY_RECORD=1`). The fuzz test checks that what verifies runs correctly.

Boogie verifies the procedures side by side (`/vcsCores`, a solver each; `--cores` sets how many, by default one a
core and one per 4 GB of memory at most). With `--only`, the program holds what the selected methods reach, and only
their procedures are verified (`/proc:`); with `--cache`, a method proved before whose key is unchanged isn't given to
Boogie ([Faster runs](running.md#faster-runs)). Each is first tried whole in a quarter of
the time limit (at least 10 s). One that times out is verified once more an assertion at a time
(`/vcsSplitOnEveryAssert`, for it alone, with the whole limit):
a long one that is hard as a whole is often easy split (a decoder with a dozen returns, each of which proves the
whole postcondition: better written as a method for each part, as the samples' Base64 and Utf8 are). A
method split proves all of is verified. A failure split finds is not yet one: Boogie reports the solver's unknown,
where it gives up, as a failure, and split, without what it learned from the others, it gives up more (a correct loop
invariant over `3 * k`, say). So such a method is verified whole once more, with four times the time: a failure that
finds too is reported, one it proves is proved, and where the time runs out again the method is undecided (CSV1900);
what that whole run finds of its own (a counterexample split didn't get to) is reported too. Only a method the whole
didn't find failing (a correct one, maybe) is checked so: of one it did, split's failures are counterexamples as the
whole's are (the others' assertions assumed), and the whole, which stops looking after a few or at an unknown, may not
find them again. One that split doesn't decide all of is tried whole once more, with the whole limit, and if that
doesn't prove it either it is undecided: not verified (CSV1902), with the failures it did decide. A method is verified
only where Boogie said its procedure was correct.

The solver is given the same input each time the same program is verified: Boogie emits the declarations in the
program's order (`/normalizeDeclarationOrder:0`; its own order of them differs from one process to the next, and the
solver's time with it, tenfold for a query it has to search). So a method that verifies, or fails, does so again.

A procedure's proof has only the declarations it reaches (Boogie's `/prune`, as Dafny runs it): the functions and
constants its body and contracts name, the axioms whose trigger's symbols are among them, and what those name in
turn. An axiom with no trigger of its own (a constant's value, `sub(T#D, T#B)`) is reached from anything it mentions:
the runner marks each `{:include_dep}` in the parsed program, so the text `--boogie-out` writes has no such
attribute, and Boogie run on it with `/prune` would drop them. So a proof doesn't depend on what else the program
declares: a lemma of arithmetic has no type table and no collection's axioms, in whatever program it is.

The time limit is on the solver's work on a query, and is given to the solver only (`SolverFactory`). Boogie's own
`/timeLimit` is also how long it waits for its work before the query, generating the condition and writing it out with
its axioms, and an overrun of that ends the whole run with a `TimeoutException`, whatever the other procedures came to.
That work grows with the program and with how busy the machine is, so it is not limited.

At most two runs go at a time, sharing the cores, each on a thread pool of its own. An error while one procedure is
checked, or a run that does nothing for five time limits (five minutes at least), leaves the outcomes of the others:
only the procedures left without one are checked once more. One left without an outcome again is undecided (CSV1900,
then CSV1902 with the reason and the name of its check). `CSVERIFY_TRACE=2` prints each run and each failure Boogie
reports.

A solver that dies during a run (killed, out of memory) ends the check it was doing: that procedure is skipped, so
undecided, and tried again in the next round; Boogie starts a new solver for the rest. Boogie itself would wait for
ever on a dead solver's answer, and keep the solver's slot, so that once every slot was lost the run hung
(`SolverFactory`: a check, or the reset before it, whose solver's output ends fails with an `IOException`).

A procedure that fails is verified once more split, too. Once Boogie has a counterexample it looks for more, and where
the solver then answers unknown it stops: the assertions it hadn't decided are reported neither failed nor undecided
(and it reports five at most). Split, each is decided on its own: the failures are the whole's and those of split's
the second whole run confirms (where split doesn't decide one, the method is undecided).

A kind of failure is reported once at a place (the first of the program's checks
there), however many checks and paths fail it.

A failure's diagnostic names the library calls it rests on (`Causes`, for `--library-report`): those whose results
the failing check reads, and those of the loops whose inferred facts it uses. A
check that something isn't assumed after a statement (`NotAssumedAfter`) is a side branch that ends there,
except in the leading statements of a loop head's block, where it would cut the loop.

The checks made from the syntax and the declarations alone (`StaticChecks`: locking, lock levels, atomics, flags,
concurrency marks, Entity Framework contexts, a data type's invariant's dependence, and the warnings they give) run
for every method, verified by Boogie or not, and their diagnostics are its. An [Atomic] field's step is proved
transitive in Boogie (CSV1030, an assertion in the step's procedure).

## Next

- Smoke tests (Boogie's `/smoke`), so that a contradiction in what a translation assumes is found as it is made.
