# Testing the verifier

A sound design ([Soundness](soundness.md)) can still have unsound code. This page says what looks for that, and what
isn't looked at.

## What there is

- **Negative tests.** Every feature has `Wrong…` methods, and `samples/Buggy` has programs with a bug each. They must fail.
- **Conformance tests.** Each library definition runs against the real member on random inputs with the edge cases that
  matter (NaN, -0.0, overflow, empty and repeated values): `StubConformanceTests`, `QueryConformanceTests`, and
  `EfConformanceTests` on SQLite and SQL Server.
- **Recorded results.** Each sample's diagnostics are recorded; the corpus and CsLemon runs catch proofs that change.
- **Grids and random programs**, below. Both ask one question: does what is proved agree with what .NET does?
- **Schedules.** What is proved of the concurrent samples is checked as they run, over many schedules, under
  [Coyote](coyote.md).

## Grids: combinations, one by one

`RuntimeGridTests` crosses features with each other: every form of a write, of every kind of place, in every kind of
code that may run it; every way to compare two values, of every kind of type; every way to build an object with an
invariant, met with every place that relies on it; every use that may initialize a type, with everything its
initialization may do; every kind of cleanup, before every kind of filter; every way to come by an array, with every way
to write it.

Each program is run, and then the verifier is asked to prove that what was observed is *not* so. If it can, that is a
false proof. A program that threw must not verify at all. CI runs a sample; `CSVERIFY_GRID=shard/of` runs a part whole.

- `Fuzz/FalseProofs.txt` keeps every program that was once proved wrongly, whatever found it. All of them run every time.
- `Fuzz/StaysProved.txt` keeps their counterparts: programs that hold, which the rules against false proofs must still
  let through.

`CSVERIFY_PROBES=regex` runs only the kept programs whose names match.

## Runs, state by state

The programs above are asked about their results. `ReplayTests` asks about each step: it runs a program, notes what its
variables hold after each statement, and asks the verifier to prove that the program is never in that state. If it can,
some assumption on the way is contradicted by the run, whatever the result. This runs on the grids' programs, on
every method of the samples whose preconditions can be checked as it runs, called with small arguments (the rest run
inside those), and on `Replayed.txt`: programs that use the library and the language widely, each of which must
verify. Of a method no run was seen in, it asks whether `false` can be proved at its end. "Not decided in time" counts as
not proved, and a state that can't be observed (proofs, permissions) isn't asked about.

`CSVERIFY_ASSUMED=file` writes down which assumptions of the verifier's code the methods asked about met. Of the
380 places that make one, 211 were met when this was last measured. Of the others, 43 are Entity Framework's,
whose model `EfConformanceTests` holds against a database, and 16 are of ghost views of memory, which no run has. No run
here meets the remaining 110: mostly LINQ within other queries, calls through interfaces of generic collections,
permissions and predicates, and tasks awaited on some paths only. A wrong assumption there is found only where the
result of some other test depends on it.

## The axioms have a model

A contradiction between axioms would prove anything. `PreludeModel.bpl` gives each type and function of the prelude the
definition it is meant to have, and `PreludeModelTests` has Boogie prove every axiom of those definitions. The model has
strings and arrays of every length, so an axiom that is only true of short ones fails. It covers the axioms every
program gets; those made for a program's own types, functions and contracts are covered by the test above.

## Random programs

`tests/CsVerify.Tests/Fuzz`, after Irfan et al. (Testing Dafny, ISSTA 2022). A generated method is run on many inputs with
every candidate assertion recorded. Then:

- its **true variant** keeps the assertions that held. Where it verifies, it is run again on fresh inputs with its
  specifications as run-time checks: a failed check is a soundness bug;
- its **planted variant** adds one assertion that failed. It must not verify.

What runs is the erased program, so erasure (A4) is tested too. The helpers the methods call have real contracts, and are
verified in every batch. `BitFuzzTests` and `StringFuzzTests` do the same for bitwise operators and strings, whose answers
.NET works out. CI runs three seeds; `CSVERIFY_FUZZ_SEEDS=from..to`, `CSVERIFY_FUZZ_METHODS`, `CSVERIFY_FUZZ_SIZE` and
`CSVERIFY_FUZZ_LOG` run a soak.

| Area | Generated | Not generated |
|---|---|---|
| Integers | overflow, `unchecked`, `checked`, division, shifts, bitwise operators, `Math`, `decimal` | how `decimal` rounds |
| Floats | `double`, `float`: rounding, NaN, infinities, -0.0, casts | |
| Strings | literals, concatenation, interpolation, characters, comparison, the common members | |
| Null | parameters that may be null, `int?`, `DateTime?` | |
| Arrays and memory | bounds, rectangular arrays, spans, `ref` locals, list patterns | covariance (a grid) |
| Control flow | `if`, every loop, `switch`, `goto`, termination measures | |
| Exceptions | `throw`, `catch`, filters, rethrow, `finally`, `EnsuresOnThrow`, failed casts | filters with nested cleanup (a grid) |
| Calls | contracts, frames, local functions, lambdas, async | |
| Objects | aliasing, new objects, structs, properties, constructors, static fields | static initialization (a grid) |
| Data types | record hierarchies, generic ones, patterns, equality, invariants | |
| Inheritance | virtual methods and queries, interfaces, abstract classes, three levels | |
| Ownership and permissions | views, trees, shares, predicates, cells, `Mem`, dynamic frames, linear packages | deeper trees |
| Proofs and ghost state | recursion, induction, sequences, multisets, maps, `Spec.Old` | random lemma bodies |
| Library | LINQ, the collections, `StringBuilder`, streams, disposables | `Stream` reads, `BinaryReader` and `BinaryWriter` |

Not generated at all: threads, locks and atomic fields. Out of scope: `--no-overflow` and check profiles, which assume
rather than check.

## What the bugs found so far teach

- **A fact assumed too early or too widely.** An invariant assumed of a derived class's object that only the base's
  constructor proved; a static field taken for set while its own type's initialization ran. Hence the table in
  [Soundness](soundness.md#what-the-verifier-assumes-and-who-proves-it) asks what can run before a fact is proved.
- **A write one analysis didn't know of.** 16 of the first 67 grid programs were proved wrongly. Hence one definition of
  what code writes, `Writes.cs`.
- **What a callee promises to leave alone.** A constructor's empty frame said that its own object was unchanged; a callee
  given `Spec.Acc` of an object said that the object was. Either made every caller's proof hollow, a sample's among them.
  No result was wrong, so only asking for `false`, state by state, found them.
- **A definition that proves itself.** A function's axioms were given to its own proof, so a wrong postcondition held by
  unfolding; and the axiom of one that reads memory dropped the preconditions that do, so it said `0 <= h` of every `h`.
  Now a function's axioms hold only where it is defined, and its own proof uses it only at a smaller measure.
- **An encoding used outside its condition.** A tuple made in a query's lambda was one constant for all elements, so
  facts about different elements contradicted each other; a data value's field, read in a specification, said which case
  the value was even where the guard was false.
- **A generator finds only what it was taught.** The random programs missed all of the static initialization, filter and
  covariance bugs, and a string model broken on purpose. Those were found by comparing the verifier with the published
  semantics of the CLR rule by rule, and by grids.
