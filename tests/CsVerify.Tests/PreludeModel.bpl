// A model of the prelude (BoogiePrinter.Prelude): what each of its types and functions is meant to be. PreludeModelTests
// proves every axiom of the prelude of these definitions, so the axioms contradict neither each other nor what they
// describe. The definitions are the intended ones, not the simplest that would do: there is a string of every length and
// content (Strings below), an array of every length, objects that compare by reference and objects that don't. An axiom
// that is only true if there are no long strings is true of a simpler model, and proves anything of a program that has some.
//
// A function of the prelude that isn't here is one none of its axioms speaks of; one here without a body, any function.
//
// Lines the test reads:
//   //@ where <text> : <condition>     the axiom that has this text is proved of arguments that meet this condition, which
//                                      every term that triggers it does (the reason is on the line before)
//   //@ proof <text> : <statement>     what the proof of the axiom that has this text starts with
//   //@ choice f : <term>              f chooses a value, $chosen: it exists, found where the term is

// ---------------------------------------------------------------- values

datatype Ref {
  nul(),
  // an object: whether its class has an Equals of its own, and its class of equals there; whether it is a collection, and one in order (a list)
  object(id: int, own: bool, equals: int, collection: bool, ordered: bool),
  array(aid: int, length: int, dims: [int]int),
  // a string: its length and its characters (canonical: 0 outside it, so that one content is one string)
  text(n: int, chars: [int]int),
  guid(number: int),
  entry(context: Ref, entity: Ref),
  property(of: Ref, column: int),
  default(k: int)
}
const null: Ref;
axiom null == nul();

datatype Box {
  ofInt(i: int), ofBool(b: bool), ofRef(r: Ref), ofFloat(f: float24e8), ofDouble(d: float53e11), ofInstant(t: int),
  // (a heap field's value of each type a field has)
  fieldInt(fi: int), fieldBool(fb: bool), fieldRef(fr: Ref), fieldBox(fx: Box), fieldFloat(ff: float24e8), fieldDouble(fd: float53e11)
}

function {:inline} $box.int(x: int): Box { ofInt(x) }
function {:inline} $box.bool(x: bool): Box { ofBool(x) }
function {:inline} $box.Ref(x: Ref): Box { ofRef(x) }
function {:inline} $box.float24e8(x: float24e8): Box { ofFloat(x) }
function {:inline} $box.float53e11(x: float53e11): Box { ofDouble(x) }
function {:inline} $box.instant(x: int): Box { ofInstant(x) }
function {:inline} $unbox.int(b: Box): int { if b is ofInt then b->i else 0 }
function {:inline} $unbox.bool(b: Box): bool { b is ofBool && b->b }
function {:inline} $unbox.Ref(b: Box): Ref { if b is ofRef then b->r else nul() }
function {:inline} $unbox.float24e8(b: Box): float24e8 { if b is ofFloat then b->f else 0x0.0e0f24e8 }
function {:inline} $unbox.float53e11(b: Box): float53e11 { if b is ofDouble then b->d else 0x0.0e0f53e11 }
function {:inline} $unbox.instant(b: Box): int { if b is ofInstant then b->t else 0 }

// the type arguments, numbered: the even ones allow null
function {:inline} $ofarg(t: int, b: Box): bool { t mod 2 == 0 || b != ofRef(nul()) }

// ---------------------------------------------------------------- numbers

function {:inline} $lit(k: int): int { k }
function {:inline} $made(o: Ref): int { 0 }
function {:inline} cs#mulU(a: int, b: int): int { a * b }
function {:inline} cs#divU(a: int, b: int): int { cs#divI(a, b) }
function {:inline} cs#remU(a: int, b: int): int { cs#remI(a, b) }

// a quotient, by hand: what division by a variable is, of the solver's own linear steps
procedure Quotient(a: int, b: int)
  ensures b > 0 ==> a == b * (a div b) + a mod b && 0 <= a mod b && a mod b < b;
  ensures b > 0 && a >= 0 ==> 0 <= a div b && a div b <= a;
  ensures b > 0 && a >= 0 && a < b ==> a div b == 0;
{
}
//@ proof cs#divU(a, b) : call Quotient(a, b); call Quotient(-a, b); call Quotient(a, -b); call Quotient(-a, -b);
//@ proof cs#remU(a, b) : call Quotient(a, b); call Quotient(-a, b); call Quotient(a, -b); call Quotient(-a, -b);

// decimals: rounded to the nearest number of a scale is what decimal arithmetic does; here, to one of the same sign
function {:inline} $dround(u: int): int { if $drep(u) then u else if u > 0 then 1 else -1 }
function {:inline} $dq(n: int, d: int): int { if d != 0 && n mod d == 0 && $drep(n div d) then n div d else 0 }

// ---------------------------------------------------------------- fuel, types, values not known

datatype LayerType { zero(), succ(below: LayerType) }
const $LZ: LayerType;
function {:inline} $LS(ly: LayerType): LayerType { succ(ly) }
function {:inline} $defaultOf(k: int): Ref { default(k) }
function {:inline} $guid.obj(g: int): Ref { guid(g) }
function {:inline} $guid.id(o: Ref): int { if o is guid then o->number else 0 }

// ---------------------------------------------------------------- equality, order

// an object whose class has an Equals of its own is in a class of equals, which one of them stands for
function {:inline} $eqc(o: Ref): Ref { if o is object && o->own then object(o->equals, true, o->equals, false, false) else o }
function {:inline} $refkey(o: Ref): Ref { o }
// ($refkey is applied to a key whose class keeps object's Equals: Lowering's Key says which)
//@ where $refkey(o) == o : !(o is object && o->own)
function {:inline} $eqi(x: int): int { if x mod 2 == 1 then x - 1 else x }
function {:inline} $eqk(b: Box): Box {
  if b is ofRef then ofRef($eqc(b->r))
  else if b is ofInstant then ofInstant($eqi(b->t))
  else if b is ofFloat && (b->f == 0x0.0e0f24e8 || b->f == -0x0.0e0f24e8) then ofFloat(0x0.0e0f24e8)
  else if b is ofDouble && (b->d == 0x0.0e0f53e11 || b->d == -0x0.0e0f53e11) then ofDouble(0x0.0e0f53e11)
  else b
}
function $hashed(b: Box): int;
function {:inline} $hash(b: Box): int { if -2147483648 <= $hashed(b) && $hashed(b) <= 2147483647 then $hashed(b) else 0 }
function $ordered(b: Box): int;
function {:inline} $order(b: Box): int { if b is ofInt then b->i else if b is ofBool then (if b->b then 1 else 0) else $ordered(b) }
function {:inline} $cmp(a: Box, b: Box): int { if $order(a) < $order(b) then -1 else if $order(a) == $order(b) then 0 else 1 }

// ---------------------------------------------------------------- arrays, collections

// (there is a pairing of the integers, Cantor's: the one fact here that is cited, not proved)
function $cell(i: int, j: int): int;
function $crow(c: int): int;
function $ccol(c: int): int;
axiom (forall i: int, j: int :: { $cell(i, j) } $crow($cell(i, j)) == i && $ccol($cell(i, j)) == j);
function {:inline} fits(n: int): bool { 0 <= n && n <= 2147483647 }
function {:inline} $dim(a: Ref, d: int): int { if a is array && fits(a->dims[d]) then a->dims[d] else 0 }
function {:inline} len(a: Ref): int { if a is array && fits(a->length) then a->length else 0 }
function {:inline} $arr(r: Ref): bool { r is array }
function {:inline} $coll(r: Ref): bool { r is object && r->collection }
function {:inline} $seq(r: Ref): bool { $coll(r) && r->ordered }
function {:inline} $aempty(): Ref { array(0, 0, (lambda k: int :: 0)) }
function {:inline} $qempty(): Ref { object(0, false, 0, true, true) }
function {:inline} $held.int(m: [Ref][int]Ref, a: [Ref]bool): bool { (forall o: Ref, j: int :: { m[o][j] } a[o] ==> m[o][j] == null || a[m[o][j]]) }

// multisets: of r[0..n), counted one by one (primitive recursion: there is one such function)
const $bag.empty: [int]int;
axiom (forall v: int :: $bag.empty[v] == 0);
function {:inline} $bunion(a: [int]int, b: [int]int): [int]int { (lambda v: int :: a[v] + b[v]) }
function counted(r: [int]int, n: int): [int]int;
axiom (forall r: [int]int, n: int :: { counted(r, n) } n <= 0 ==> counted(r, n) == $bag.empty);
axiom (forall r: [int]int, n: int :: { counted(r, n) } 0 < n ==> counted(r, n) == $badd(counted(r, n - 1), r[n - 1]));
function {:inline} $bag(ly: LayerType, r: [int]int, n: int): [int]int { counted(r, n) }
procedure Rewritten(r: [int]int, i: int, v: int, n: int)
  ensures 0 <= i && i < n ==> counted(r[i := v], n) == $badd($bremove(counted(r, n), r[i]), v);
  ensures i < 0 || n <= i ==> counted(r[i := v], n) == counted(r, n);
{
  // (by induction on n)
  if (0 < n) { call Rewritten(r, i, v, n - 1); }
}
//@ proof $bag(ly, r[i := v], n) : call Rewritten(r, i, v, n);

// ---------------------------------------------------------------- the heap

type Field;
datatype Heap { heap(cells: [Ref, Field]Box) }
datatype $Row { row(at: [Field]Box) }
function {:inline} $cells(h: Heap): [Ref, Field]Box { h->cells }
function {:inline} update(h: Heap, r: Ref, f: Field, v: Box): Heap { heap(h->cells[r, f := v]) }
function {:inline} $fields(h: Heap, o: Ref): $Row { row((lambda f: Field :: h->cells[o, f])) }
function {:inline} $at(r: $Row, f: Field): Box { r->at[f] }
// (any heap may follow another: what a function's frame axiom asks besides, that its fields are as they were, is what it needs)
function $IsGoodHeap(h: Heap): bool;
function $IsHeapAnchor(h: Heap): bool;
function {:inline} $HeapSucc(a: Heap, b: Heap): bool { true }
function {:inline} $entry(c: Ref, o: Ref): Ref { entry(c, o) }
function {:inline} $ectx(e: Ref): Ref { if e is entry then e->context else nul() }
function {:inline} $eobj(e: Ref): Ref { if e is entry then e->entity else nul() }
function {:inline} $pentry(e: Ref, k: int): Ref { property(e, k) }
function {:inline} $pof(p: Ref): Ref { if p is property then p->of else nul() }

// ---------------------------------------------------------------- strings

function {:inline} unit(c: int): bool { 0 <= c && c <= 65535 }
function {:inline} slen(s: Ref): int { if s is text && fits(s->n) then s->n else 0 }
function {:inline} sat(s: Ref, i: int): int { if s is text && 0 <= i && i < slen(s) && unit(s->chars[i]) then s->chars[i] else 0 }
function {:inline} scat(a: Ref, b: Ref): Ref {
  if sl(a) + sl(b) <= 2147483647
  then text(sl(a) + sl(b), (lambda i: int :: if 0 <= i && i < sl(a) then sat(a, i) else if sl(a) <= i && i < sl(a) + sl(b) then sat(b, i - sl(a)) else 0))
  else text(0, (lambda i: int :: 0))
}
function {:inline} aString(s: Ref): bool { s is text && fits(s->n) && (forall i: int :: { s->chars[i] } s->chars[i] == sat(s, i)) }
// there is a string of every length and content
procedure Strings(n: int, c: [int]int)
  requires fits(n) && (forall i: int :: { c[i] } if 0 <= i && i < n then unit(c[i]) else c[i] == 0);
{
  assert aString(text(n, c)) && slen(text(n, c)) == n && (forall i: int :: 0 <= i && i < n ==> sat(text(n, c), i) == c[i]);
}
// and an array
procedure Arrays(id: int, n: int, dims: [int]int)
  requires fits(n);
{
  assert $arr(array(id, n, dims)) && len(array(id, n, dims)) == n && array(id, n, dims) != array(id + 1, n, dims);
}
//@ choice sdiff : a->chars[$chosen]
function sdiff(a: Ref, b: Ref): int;
function {:inline} $keyed(s: Ref): Ref { s }
function {:inline} $key(s: Ref): bool { s == null || aString(s) }
// ($keyed is applied to a key of type string: Lowering's Key says which)
//@ where $keyed(s) == s && $key(s) : s == null || aString(s)
//@ where $eqc(s) == s : s == null || aString(s)
//@ proof 0 <= sdiff(a, b) : call Differ(a, b);
procedure Differ(a: Ref, b: Ref)
  requires aString(a) && aString(b) && a != b && slen(a) == slen(b);
  ensures (exists i: int :: { a->chars[i] } 0 <= i && i < slen(a) && sat(a, i) != sat(b, i));
{
  if ((forall i: int :: { a->chars[i] } 0 <= i && i < slen(a) ==> sat(a, i) == sat(b, i))) {
    assert (forall i: int :: { a->chars[i] } { b->chars[i] } a->chars[i] == b->chars[i]);
    assert a->chars == b->chars;
  }
}
