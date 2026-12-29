using System;
using System.Collections.Generic;
using System.Linq;
using System.Text;
using CsVerify.Analyzers;
using Microsoft.CodeAnalysis;
using static CsVerify.Verifier.Boogie.KernelTypes;
using static CsVerify.Verifier.Boogie.MOp;

namespace CsVerify.Verifier.Boogie
{
    /// <summary>
    /// Pass 4: the kernel, after Checks and Heap, as Boogie text; each check on a line of its own, which
    /// <see cref="Lines"/> maps back to the CsVerify diagnostic it is.
    /// </summary>
    internal sealed class BoogiePrinter
    {
        /// <summary>Arithmetic of variables (free or bound) and literals alone, as an index is (a heap's parent, (j - 1) / 2).</summary>

        /// <summary>The run's arithmetic is linear (KernelTypes.LinearArithmetic, as it was where this printer was made).</summary>
        private readonly bool LinearArithmetic = KernelTypes.LinearArithmetic;

        /// <summary>The variables of the quantifier block being written (MQuant.Block), before its last one's.</summary>
        private readonly List<string> _block = new List<string>();

        /// <summary>The index types of the maps the procedure being written declares by them (KLocal.Indices).</summary>
        private Dictionary<string, string[]> _mapIndices = new Dictionary<string, string[]>();

        /// <summary>
        /// The types of the indices of its own that a map at bound indices has yet to be given (Lowering.Linq's
        /// LinqMapTerm, "part": the map, then the bound indices): those its declaration has past the bound ones.
        /// </summary>
        private string[] OwnIndices(MOp part) =>
            part.Args[0] is MVar map && _mapIndices.TryGetValue(map.Name, out var all) ? all.Skip(part.Args.Length - 1).ToArray() :
            throw new System.InvalidOperationException("a map at bound indices that the procedure doesn't declare");

        private static bool IndexArithmetic(MExpr e) => e switch
        {
            MVar or MBound or MLit => true,
            MOp { Op: "+" or "-" or "*" or "neg" } o => o.Args.All(IndexArithmetic),
            _ => false,
        };
        /// <summary>Where a case's test is printed as its tag, the cases' tags.</summary>
        private Dictionary<string, int> _tags;
        /// <summary>The data types' cases' tags, once Data has printed them.</summary>
        private Dictionary<string, int> _caseTags;

        private readonly List<string> _lines = new List<string>();
        private int _line = 1;

        /// <summary>
        /// What a procedure's lines name of the state: the maps its contract and its body name as they are (each line's,
        /// with the line), and the procedures it calls. A line that only frames a map (what a procedure may write, what
        /// it keeps of every object, the ranges of what the memory holds) names none.
        /// </summary>
        private sealed class Uses
        {
            public readonly List<(int line, IReadOnlyCollection<string> maps)> Contract = new List<(int, IReadOnlyCollection<string>)>();
            public readonly List<(int line, IReadOnlyCollection<string> maps)> Body = new List<(int, IReadOnlyCollection<string>)>();
            public readonly HashSet<string> Calls = new HashSet<string>(StringComparer.Ordinal);

            /// <summary>Inlined where it is applied: its body is its callers' text.</summary>
            public bool Inlined;
        }

        /// <summary>Each procedure's uses, by its name: what a caller of it reads through its contract.</summary>
        private readonly Dictionary<string, Uses> _usesOf = new Dictionary<string, Uses>(StringComparer.Ordinal);

        /// <summary>The procedure being printed (null outside one), and whether its body is.</summary>
        private Uses _uses;
        private bool _inBody;

        /// <summary>The maps the line being written names, and whether it names the whole state.</summary>
        private readonly HashSet<string> _named = new HashSet<string>(StringComparer.Ordinal);
        private bool _namedState;

        /// <summary>The lines said only where their procedure reads a map (WhereRead), and the lines of the procedures' literals.</summary>
        private readonly List<(int line, Uses of, string key, string text, string[] applied)> _whereRead = new List<(int, Uses, string, string, string[])>();
        private readonly List<(int line, string procedure)> _literalLines = new List<(int, string)>();

        /// <summary>
        /// The numbers the procedure being printed writes (its contract's, then its body's): Dafny's literals, of which
        /// $lit is said where a body starts (LiteralsOf), the number itself staying where it is written, which the solver
        /// simplifies with. Null in an axiom, where each is marked where it stands.
        /// </summary>
        private HashSet<string> _literals;
        /// <summary>The procedures the one being printed calls: their contracts' literals are its proof's too.</summary>
        private HashSet<string> _calls;
        private readonly Dictionary<string, (HashSet<string> contract, HashSet<string> body, HashSet<string> calls)> _literalsOf =
            new Dictionary<string, (HashSet<string>, HashSet<string>, HashSet<string>)>(StringComparer.Ordinal);
        /// <summary>
        /// Among a procedure's literals: something in it asks whether a term is one (AsksForLiterals). Of a procedure
        /// where nothing does, no $lit fact is stated: each would be a term the solver has to tell from every other
        /// integer, and of floats that is a search.
        /// </summary>
        private const string Asked = "";

        /// <summary>Is a check with this id proved (the profile), or assumed?</summary>
        public Func<string, bool> Asserted = _ => true;

        /// <summary>The line the next one printed will be.</summary>
        public int NextLine => _line;

        public readonly Dictionary<int, Check> Lines = new Dictionary<int, Check>();

        /// <summary>
        /// The program. A prelude's optional part (multisets, a collection's kinds behind its interfaces, string keys) is
        /// kept only where the lines written apply one of its functions (Apply notes each): else a blank line (the
        /// lines' numbers, which Lines maps to checks, stay), so a program that doesn't is the same as before them.
        /// </summary>
        public string Text
        {
            get
            {
                // (the last line ends too)
                var lines = _lines.Append("").ToArray();
                // (the functions the lines kept apply)
                var applied = new HashSet<string>(StringComparer.Ordinal);
                foreach (var (line, functions) in _appliedAt)
                {
                    if (!Disabled.Contains(line))
                    {
                        applied.UnionWith(functions);
                    }
                }
                // (a line said where its procedure reads a map)
                var read = new Dictionary<Uses, HashSet<string>>();
                foreach (var (line, of, key, text, functions) in _whereRead)
                {
                    if (!read.TryGetValue(of, out var maps))
                    {
                        read[of] = maps = Read(of);
                    }
                    lines[line - 1] = maps.Contains(key) ? text : "";
                    if (maps.Contains(key) && !Disabled.Contains(line))
                    {
                        applied.UnionWith(functions);
                    }
                }
                // (a procedure's literals: its own and those of the contracts it calls)
                foreach (var (line, procedure) in _literalLines)
                {
                    var (contract, body, calls) = _literalsOf[procedure];
                    var numbers = contract.Concat(body).Concat(calls.Where(_literalsOf.ContainsKey).SelectMany(c => _literalsOf[c].contract))
                        .Distinct().OrderBy(n => n.Length).ThenBy(n => n, StringComparer.Ordinal).ToList();
                    lines[line - 1] = !numbers.Remove(Asked) || numbers.Count == 0 ? "    assume true;" : "    assume " + string.Join(" && ", numbers.Select(n => $"$lit({n}) == {n}")) + ";";
                    if (lines[line - 1].Length > "    assume true;".Length)
                    {
                        applied.Add("$lit");
                    }
                }
                // (the prelude's sections: kept for the functions applied)
                foreach (var (line, functions, text) in _optional)
                {
                    lines[line - 1] = functions.Any(applied.Contains) ? text : "";
                }
                // (a loop's inferred fact that didn't hold: left out, its line kept)
                foreach (var d in Disabled)
                {
                    if (d - 1 < lines.Length)
                    {
                        lines[d - 1] = "    assert true;";
                    }
                }
                // (a check outside the profile: assumed where it stands, the solver isn't asked it; one not assumed after
                // it says nothing)
                foreach (var (line, check) in Lines)
                {
                    const string asserted = "    assert ", unassumed = asserted + "{:subsumption 0} ";
                    if (!Asserted(check.Id) && !Disabled.Contains(line) && lines[line - 1].StartsWith(asserted, StringComparison.Ordinal))
                    {
                        lines[line - 1] = lines[line - 1].StartsWith(unassumed, StringComparison.Ordinal) ? "    assume true;" : "    assume " + lines[line - 1].Substring(asserted.Length);
                    }
                }
                // (each loop's frame of the heap, known once every procedure it calls has its header)
                foreach (var (line, loop, before) in _loopFrames)
                {
                    lines[line - 1] = LoopFrame(loop, before);
                }
                // (the sets of fields the frames name: declared after the program, no line moved)
                lines = lines.Concat(_fieldSetLines).ToArray();
                // (the kinds of generic classes' type arguments the program speaks of: declared after it, no line moved)
                lines = lines.Concat(_typeArguments.OrderBy(x => x, StringComparer.Ordinal).Select(a => $"function {a}(r: Ref): int;")).ToArray();
                lines = lines.Concat(_scaled.OrderBy(x => x, StringComparer.Ordinal).SelectMany(ScaledFacts)).ToArray();
                return Ascii(string.Join("\n", lines));
            }
        }

        /// <summary>The functions of an int scaled by a constant double the program applies (Lowering.Scaled).</summary>
        private readonly HashSet<string> _scaled = new HashSet<string>(StringComparer.Ordinal);

        /// <summary>
        /// An int c divided by a double d, or times it, rounded to the nearest double and truncated, as linear facts. The
        /// quotient x is a rational. An integer n up to 2^52 is a double, and the double before it is nearer than
        /// n * 2^-53, and no nearer than n * 2^-54 twice over; so where x rounds to n or more, x &gt;= n(1 - 2^-53), and
        /// where it rounds below n, x &lt; n(1 - 2^-54). With t the truncated value, x &gt;= 0 rounds to t or more and below
        /// t + 1; below 0, the same of -c and -t. Between them t is one integer, or (seldom) one of two.
        /// </summary>
        private static IEnumerable<string> ScaledFacts(string function)
        {
            yield return $"function {function}(c: int): int;";
            bool quotient = function.StartsWith(Lowering.ScaledQuotient, StringComparison.Ordinal);
            ulong bits = ulong.Parse(function.Substring(function.LastIndexOf('.') + 1));
            // (the double, m * 2^e, as a fraction; and x = c * up / down)
            var m = new System.Numerics.BigInteger(bits & 0xFFFFFFFFFFFFFUL | 1UL << 52);
            int e = (int)(bits >> 52) - 1075;
            var (over, under) = e >= 0 ? (m << e, System.Numerics.BigInteger.One) : (m, System.Numerics.BigInteger.One << -e);
            var (up, down) = quotient ? (under, over) : (over, under);
            var one = System.Numerics.BigInteger.One;
            // (up * c * 2^54 < down * (t + 1) * (2^54 - 1), and up * c * 2^53 >= down * t * (2^53 - 1), in lowest terms)
            string Fact(string c, string t, int power, bool below)
            {
                var (a, b) = (up << power, down * ((one << power) - 1));
                var common = System.Numerics.BigInteger.GreatestCommonDivisor(a, b);
                return $"{a / common} * {c} {(below ? "<" : ">=")} {b / common} * {t}";
            }
            var f = $"{function}(c)";
            yield return $"axiom (forall c: int :: {{ {f} }} -4294967296 <= c && c <= 4294967296 ==> (if 0 <= c " +
                $"then 0 <= {f} && {Fact("c", $"({f} + 1)", 54, true)} && {Fact("c", f, 53, false)} " +
                $"else {f} <= 0 && {Fact("(-c)", $"(1 - {f})", 54, true)} && {Fact("(-c)", $"(-{f})", 53, false)}));";
        }

        /// <summary>
        /// The maps a procedure reads: those its contract and its body name, and those the contracts of the procedures
        /// it calls name (the body too of one inlined at the call). A line left out names none.
        /// </summary>
        private HashSet<string> Read(Uses of)
        {
            var read = new HashSet<string>(StringComparer.Ordinal);
            foreach (var (line, maps) in of.Contract.Concat(of.Body).Concat(of.Calls.Where(_usesOf.ContainsKey).SelectMany(c => _usesOf[c].Inlined ? _usesOf[c].Contract.Concat(_usesOf[c].Body) : _usesOf[c].Contract)))
            {
                if (!Disabled.Contains(line))
                {
                    read.UnionWith(maps);
                }
            }
            return read;
        }

        /// <summary>
        /// The program in ASCII, Boogie's identifiers': a letter of another alphabet (a variable σ's) its code, u03C3, as
        /// KernelTypes.Ident writes it, wherever a name was made of a symbol's (its lines, and so Lines, as they were).
        /// </summary>
        private static string Ascii(string text)
        {
            if (text.All(c => c < 128))
            {
                return text;
            }
            var b = new StringBuilder(text.Length);
            foreach (var c in text)
            {
                if (c < 128)
                {
                    b.Append(c);
                } else if (char.IsLetterOrDigit(c))
                {
                    b.Append('u').Append(((int)c).ToString("X4"));
                } else
                {
                    b.Append('_');
                }
            }
            return b.ToString();
        }

        /// <summary>The lines (1-based) of loop facts left out: they didn't hold on entry or at a back edge.</summary>
        public readonly HashSet<int> Disabled = new HashSet<int>();

        /// <summary>
        /// What a line said only where the procedure speaks of a delegate in a state is said of (WhereRead's key, as a
        /// map's name is): the state's name, what the memory holds. Such a line gives the solver the state's maps as a
        /// function's arguments, and it then tries which of them are equal: each map's facts are used of every other
        /// map's reads. A procedure that only hands a delegate on has no use for it.
        /// </summary>
        private const string Stateful = "$stateful";

        /// <summary>The tuples' element functions used ($tup.i.Kind): declared at the end.</summary>
        private readonly HashSet<string> _tuples = new HashSet<string>();

        private readonly HashSet<string> _tupleMakers = new HashSet<string>();
        /// <summary>The functions of generic classes' type arguments' kinds it names (KernelTypes.TypeArgumentKind).</summary>
        private readonly HashSet<string> _typeArguments = new HashSet<string>();
        /// <summary>The nullable values it names, by their functions' key (int?: Int32), each with one of its functions.</summary>
        private readonly Dictionary<string, TypeFunction> _nullables = new Dictionary<string, TypeFunction>();

        /// <summary>
        /// The static readonly fields' values, once each: never null (made by new, of a non-nullable type); of their
        /// types, within the type's range, each part within its, a data value one of its type's cases.
        /// </summary>
        public void StaticReadonlyFacts()
        {
            foreach (var k in (KernelTypes.StaticReadonlyNonNull ?? new HashSet<int>()).OrderBy(x => x).Where(_staticFacts.Add))
            {
                Line($"axiom {Apply("$sfRef", k.ToString())} != null;");
            }
            foreach (var (k, type) in (KernelTypes.StaticReadonlyTypes ?? new Dictionary<int, ITypeSymbol>()).OrderBy(x => x.Key).Where(x => _staticTyped.Add(x.Key)).Select(x => (x.Key, x.Value)))
            {
                var value = new MOp("$sf" + (TypeOf(type) == "Ref" ? "Ref" : TypeOf(type) == "int" ? "Int" : "Bool"), MLit.Of(k));
                foreach (var fact in Ranges(value, type, InProcedure))
                {
                    Line($"axiom {fact};");
                }
                if (IsData(type) && !type.IsValueType && _caseTags != null && KernelTypes.Data.Cases(DataTypes.Def(type)) is { } cases && cases.All(c => _caseTags.ContainsKey(CaseTest(c))))
                {
                    Line($"axiom {E(value, InProcedure)} == null || {ByTag(MathTypes.IsCase(value, type), InProcedure)};");
                }
            }
        }
        private readonly HashSet<int> _staticFacts = new HashSet<int>();
        private readonly HashSet<int> _staticTyped = new HashSet<int>();

        /// <summary>The classes of equals used (KernelTypes.EqualityClass), each after those its body names.</summary>
        private readonly List<string> _equalityClasses = new List<string>();

        private void AddEqualityClass(string f)
        {
            if (!_equalityClasses.Contains(f))
            {
                // (what its axiom names is then declared too)
                E(MathTerms.Math(FunctionOf(f).Body), InProcedure);
                _named.Add("$eqk");
                if (!_equalityClasses.Contains(f))
                {
                    _equalityClasses.Add(f);
                }
            }
        }

        public void Tuples()
        {

            foreach (var mk in _tupleMakers.OrderBy(x => x, System.StringComparer.Ordinal))
            {
                var types = FunctionOf(mk).Params;
                var ps = string.Join(", ", types.Select((t, i) => $"x{i}: {t}"));
                var app = $"{mk}({string.Join(", ", types.Select((t, i) => "x" + i))})";
                Line($"function {mk}({ps}): Ref;");
                // (one made isn't null: null is an anonymous object's none, an OrDefault's)
                Line(types.Length == 0 ? $"axiom {app} != null;" : $"axiom (forall {ps} :: {{ {app} }} {app} != null);");
                for (int i = 0; i < types.Length; i++)
                {
                    var item = TuplePart(i, types[i]);
                    _tuples.Add(item);
                    Line($"axiom (forall {ps} :: {{ {app} }} {item}({app}) == x{i});");
                }
            }
            // (a value of parts' class of equals: of its parts' classes, and what generic code has for it, $eqc)
            foreach (var f in _equalityClasses)
            {
                var of = FunctionOf(f);
                Line($"function {f}(x: Ref): Ref;");
                Line($"axiom (forall x: Ref :: {{ {f}(x) }} {f}(x) == {E(MathTerms.Math(of.Body), InProcedure)} && $eqc(x) == {f}(x));");
            }
            // (a nullable value: null, or the one reference of its value)
            foreach (var (u, value) in _nullables.OrderBy(x => x.Key, System.StringComparer.Ordinal).Select(x => (x.Key, x.Value)))
            {
                // (its value: a struct's, a reference; any other's, of its type, and within the type's range where it has one)
                var (of, ty) = (value.Of, value.Value);
                string Typed(MExpr v) => of != null && MathTypes.Within(v, of) is MExpr typed ? E(typed, InProcedure) : null;
                Line($"function $nv.{u}(x: Ref): {ty};");
                Line($"function $nmk.{u}(v: {ty}): Ref;");
                Line($"axiom (forall v: {ty} :: {{ $nmk.{u}(v) }} {Typed(new MVar("v")) ?? "true"} ==> $nmk.{u}(v) != null && $nv.{u}($nmk.{u}(v)) == v);");
                Line($"axiom (forall x: Ref :: {{ $nv.{u}(x) }} x != null ==> $nmk.{u}($nv.{u}(x)) == x);");
                if (Typed(new MOp("$nv." + u, new MVar("x"))) is string within)
                {
                    Line($"axiom (forall x: Ref :: {{ $nv.{u}(x) }} {within});");
                }
                if (of != null && (IsOpaqueId(of) || ty != "int"))
                {
                    PartThere("$nv." + u, ty);
                }
            }
            foreach (var f in _tuples.OrderBy(x => x, System.StringComparer.Ordinal))
            {
                Line($"function {f}(t: Ref): {FunctionOf(f).Result};");
                PartThere(f, FunctionOf(f).Result);
            }
        }

        /// <summary>
        /// A prelude line kept only where the program applies one of these functions (a section's lines share them:
        /// the functions it declares, or those whose facts it has); elsewhere a blank line.
        /// </summary>
        private void Optional(ICollection<string> functions, string text)
        {
            _optional.Add((_line, functions, text));
            _applied.Clear();
            Line("");
        }

        private void Optional(string function, string text) => Optional(new[] { function }, text);

        /// <summary>A function applied: written, and noted for the prelude's sections kept for it.</summary>
        private string Apply(string function, params string[] arguments)
        {
            _applied.Add(function);
            return $"{function}({string.Join(", ", arguments)})";
        }

        private readonly List<(int line, ICollection<string> functions, string text)> _optional = new List<(int, ICollection<string>, string)>();

        /// <summary>The functions the line being written applies, and those of each line written (the lines that apply any).</summary>
        private readonly HashSet<string> _applied = new HashSet<string>(StringComparer.Ordinal);
        private readonly List<(int line, string[] functions)> _appliedAt = new List<(int, string[])>();

        /// <summary>The sections kept for any of the functions they declare: floats', manual memory's, sealed values', EF's entity types'.</summary>
        private readonly HashSet<string> _floats = new HashSet<string>(StringComparer.Ordinal), _memory = new HashSet<string>(StringComparer.Ordinal),
            _sealed = new HashSet<string>(StringComparer.Ordinal), _isa = new HashSet<string>(StringComparer.Ordinal);
        private static readonly string[] Bags = { "$bag", "$bag.empty" };
        /// <summary>What speaks of literals: $lit itself, and the functions whose axioms ask whether an operand is one.</summary>
        private static readonly string[] OfLiterals = { "$lit", "cs#divU", "cs#remU", "cs#mulU", "$bag", "$bag.empty" };

        private void Float(string name, string text)
        {
            _floats.Add("$fp." + name);
            Optional(_floats, text);
        }

        private void Memory(string name, string text)
        {
            _memory.Add("$mem." + name);
            Optional(_memory, text);
        }

        private void Line(string text, Check check = null)
        {
            if (check != null)
            {
                Lines[_line] = check;
            }
            if (_uses != null && (_namedState || _named.Count > 0))
            {
                (_inBody ? _uses.Body : _uses.Contract).Add((_line, _namedState ? _named.Concat(_stateMaps.Select(m => m.Name)).Concat(_heapFields).ToArray() : _named.ToArray()));
            }
            _named.Clear();
            _namedState = false;
            if (_applied.Count > 0)
            {
                _appliedAt.Add((_line, _applied.ToArray()));
                _applied.Clear();
            }
            _lines.Add(text);
            _line++;
        }

        /// <summary>
        /// A line that names maps without reading them: a frame (what stays of a map, at the objects a call or a loop
        /// leaves alone), what the memory holds as a whole (its ranges, its references allocated), a state named.
        /// </summary>
        private void Framing(string text)
        {
            NotRead();
            Line(text);
        }

        /// <summary>What was printed since the last line is written in framing lines only: it names nothing the procedure reads.</summary>
        private void NotRead()
        {
            _named.Clear();
            _namedState = false;
        }

        /// <summary>
        /// A line that says what a loop keeps of a state map (and the snapshot it is said of), or what holds of a state
        /// that delegates are given (Stateful): said where the procedure reads the map, itself or in the contract of a
        /// procedure it calls, which is known once the program is printed. A fact of a map the procedure never reads
        /// proves nothing there, and the solver would use it of every object it knows. Elsewhere a blank line.
        /// </summary>
        private void WhereRead(string map, string text)
        {
            _whereRead.Add((_line, _uses, map, text, _applied.ToArray()));
            _applied.Clear();
            Framing("");
        }

        /// <summary>The line being written names this map as it is now: not a snapshot of it, nor it in another state.</summary>
        private void Names(string map)
        {
            if (IsObjectState(map))
            {
                _named.Add(map);
                if (InHeap(map))
                {
                    _named.Add(HeapVar);
                }
            }
        }

        /// <summary>A procedure starts: its lines' uses are its own.</summary>
        private void Starts(string name, bool inlined = false)
        {
            _usesOf[name] = _uses = new Uses { Inlined = inlined };
            _procedure = name;
            _rules.Clear();
            _inBody = false;
            NotRead();
        }

        private void Body()
        {
            Line("{");
            _inBody = true;
        }

        private void Ends()
        {
            _uses = null;
            _procedure = null;
            _inBody = false;
        }

        /// <summary>Where a procedure's body starts: the $lit facts of its literals, known once the program is printed.</summary>
        private void LiteralsOf(string procedure)
        {
            _literalLines.Add((_line, procedure));
            Line("");
        }

        private static string Param(SpecialType t) => "m" + NameOf(t);

        private static string InRangeOfMemory => "$InRange(" + string.Join(", ", IntegerMaps.Select(ElementMap)) + ")";

        /// <summary>The integer element types whose maps the program has.</summary>
        private static IEnumerable<SpecialType> IntegerMaps => Widths.Keys.Where(t => ElementTypes.Contains(t));

        private static string MapParams => string.Join(", ", ElementTypes.Select(t => $"h{ElementMap(t)}: [Ref][int]{ElementValue(t)}"));

        /// <summary>The prelude with every section of it, whatever a program would apply: what PreludeModel.bpl is a model of.</summary>
        internal static string WholePrelude()
        {
            var printer = new BoogiePrinter();
            printer.Prelude();
            var lines = printer._lines.ToArray();
            foreach (var (line, _, text) in printer._optional)
            {
                lines[line - 1] = text;
            }
            return string.Join("\n", lines);
        }

        private static readonly string[] FloatBoxes = { "float24e8", "float53e11" };

        /// <summary>What every program has: C#'s division, fuel, and the heap of arrays (Dafny's encoding).</summary>
        public void Prelude()
        {
            // (a type parameter's values, Dafny's boxes)
            Line("type Box;");
            foreach (var t in new[] { "int", "bool", "Ref" }.Concat(FloatBoxes))
            {
                Line($"function $box.{t}(x: {t}): Box;");
                Line($"function $unbox.{t}(b: Box): {t};");
                Line($"axiom (forall x: {t} :: {{ $box.{t}(x) }} $unbox.{t}($box.{t}(x)) == x);");
            }
            // (a DateTimeOffset's integer: a box of its own, as what its Equals says isn't what the integer is)
            Line("function $box.instant(x: int): Box;");
            Line("function $unbox.instant(b: Box): int;");
            Line("axiom (forall x: int :: { $box.instant(x) } $unbox.instant($box.instant(x)) == x && $unbox.Ref($box.instant(x)) == null && $box.instant(x) != $box.Ref(null));");
            // (a box of an integer or a bool is no object: ObjSet.Of of a type parameter's value is then of none)
            Line("axiom (forall x: int :: { $box.int(x) } $unbox.Ref($box.int(x)) == null);");
            Line("axiom (forall x: bool :: { $box.bool(x) } $unbox.Ref($box.bool(x)) == null);");
            // (nor is it a null reference's: an int is never null)
            Line("axiom (forall x: int :: { $box.int(x) } $box.int(x) != $box.Ref(null));");
            Line("axiom (forall x: bool :: { $box.bool(x) } $box.bool(x) != $box.Ref(null));");
            foreach (var t in FloatBoxes)
            {
                Line($"axiom (forall x: {t} :: {{ $box.{t}(x) }} $unbox.Ref($box.{t}(x)) == null && $box.{t}(x) != $box.Ref(null));");
            }
            // (a type parameter's value is what its type argument says of nulls: MathTypes.OfArgument)
            Optional("$ofarg", "function $ofarg(t: int, b: Box): bool;");
            Optional("$ofarg", "axiom (forall t: int, b: Box :: { $ofarg(t, b) } b != $box.Ref(null) ==> $ofarg(t, b));");
            // (a box read as an integer type's value: within the type's range, and the value itself of a box of one)
            foreach (var (name, lo, hi) in Widths.Keys.Select(t => (NameOf(t), Range(t).lo, Range(t).hi)).Concat(RangedUnboxes))
            {
                Optional(new[] { $"$unbox.{name}", $"$unrow.{name}" }, $"function $unbox.{name}(b: Box): int;");
                Optional(new[] { $"$unbox.{name}", $"$unrow.{name}" }, $"axiom (forall b: Box :: {{ $unbox.{name}(b) }} {lo} <= $unbox.{name}(b) && $unbox.{name}(b) <= {hi});");
                Optional(new[] { $"$unbox.{name}", $"$unrow.{name}" }, $"axiom (forall x: int :: {{ $box.int(x) }} {lo} <= x && x <= {hi} ==> $unbox.{name}($box.int(x)) == x);");
            }
            // (a collection's row of boxes as its element type's values, and a row of those as boxes: at each index)
            foreach (var (name, of, unbox) in Widths.Keys.Select(NameOf).Select(n => (n, "int", "$unbox." + n))
                         .Append(("bool", "bool", "$unbox.bool")).Append(("Ref", "Ref", "$unbox.Ref")).Append(("int", "int", "$unbox.int")).Append(("instant", "int", "$unbox.instant"))
                         .Concat(RangedUnboxes.Select(r => (r.name, "int", "$unbox." + r.name))).Concat(FloatBoxes.Select(f => (f, f, "$unbox." + f))))
            {
                Optional($"$unrow.{name}", $"function $unrow.{name}(r: [int]Box): [int]{of};");
                Optional($"$unrow.{name}", $"axiom (forall r: [int]Box, i: int :: {{ $unrow.{name}(r)[i] }} {{ {unbox}(r[i]) }} $unrow.{name}(r)[i] == {unbox}(r[i]));");
                Optional($"$unrow.{name}", $"axiom (forall r: [int]Box, i: int, b: Box :: {{ $unrow.{name}(r[i := b]) }} $unrow.{name}(r[i := b]) == $unrow.{name}(r)[i := {unbox}(b)]);");
            }
            foreach (var (of, type) in new[] { "int", "bool", "Ref" }.Concat(FloatBoxes).Select(t => (t, t)).Append(("instant", "int")))
            {
                Optional($"$row.{of}", $"function $row.{of}(r: [int]{type}): [int]Box;");
                Optional($"$row.{of}", $"axiom (forall r: [int]{type}, i: int :: {{ $row.{of}(r)[i] }} $row.{of}(r)[i] == $box.{of}(r[i]));");
            }

            Line("// C#'s / and % truncate toward zero; Boogie's div and mod are Euclidean");
            Optional("cs#div", "function cs#div(a: int, b: int): int { if a >= 0 then (if b > 0 then a div b else -(a div (-b))) else (if b > 0 then -((-a) div b) else (-a) div (-b)) }");
            // (what they are, which the solver reasons on, as a key's remainder; but a quotient of index arithmetic, a heap's
            // parent (j - 1) / 2, the function, which keeps the triggers of quantifiers over indices simple)
            Line("function {:inline} cs#divI(a: int, b: int): int { if a >= 0 then (if b > 0 then a div b else -(a div (-b))) else (if b > 0 then -((-a) div b) else (-a) div (-b)) }");
            Line("function {:inline} cs#remI(a: int, b: int): int { a - b * cs#divI(a, b) }");
            // (linear arithmetic, the default, as ATS's constraint solver's is and Dafny's under
            // --disable-nonlinear-arithmetic: a quotient and a remainder by what is no constant aren't defined for the solver. What it has of them is linear: the quotient is no further from
            // zero than the dividend and of the sign C# gives it; the remainder is of the dividend's sign and nearer zero
            // than the divisor. That the two make up the dividend (a == b * (a / b) + a % b) is said where the proof speaks
            // of both: said of every quotient, that product is what made a failing proof run until its time was up)
            Optional(new[] { "cs#divU", "cs#remU" }, "function cs#divU(a: int, b: int): int;");
            Optional(new[] { "cs#divU", "cs#remU" }, "function cs#remU(a: int, b: int): int;");
            Optional(new[] { "cs#divU", "cs#remU" }, "axiom (forall a: int, b: int :: { cs#divU(a, b) } b != 0 ==> (a >= 0 && b > 0 ==> 0 <= cs#divU(a, b) && cs#divU(a, b) <= a) && (a >= 0 && b < 0 ==> -a <= cs#divU(a, b) && cs#divU(a, b) <= 0) && (a <= 0 && b > 0 ==> a <= cs#divU(a, b) && cs#divU(a, b) <= 0) && (a <= 0 && b < 0 ==> 0 <= cs#divU(a, b) && cs#divU(a, b) <= -a));");
            Optional(new[] { "cs#divU", "cs#remU" }, "axiom (forall a: int, b: int :: { cs#remU(a, b) } b != 0 ==> (a >= 0 ==> 0 <= cs#remU(a, b) && cs#remU(a, b) <= a) && (a <= 0 ==> a <= cs#remU(a, b) && cs#remU(a, b) <= 0) && (b > 0 ==> -b < cs#remU(a, b) && cs#remU(a, b) < b) && (b < 0 ==> b < cs#remU(a, b) && cs#remU(a, b) < -b));");
            Optional(new[] { "cs#divU", "cs#remU" }, "axiom (forall a: int, b: int :: { cs#divU(a, b), cs#remU(a, b) } b != 0 ==> a == cs#mulU(b, cs#divU(a, b)) + cs#remU(a, b));");
            // (a dividend nearer zero than the divisor: nothing of it is the quotient's, all of it the remainder's)
            Optional(new[] { "cs#divU", "cs#remU" }, "function {:inline} cs#within(a: int, b: int): bool { (0 <= a && (a < b || a < -b)) || (a <= 0 && (b < a || -b < a)) }");
            Optional(new[] { "cs#divU", "cs#remU" }, "axiom (forall a: int, b: int :: { cs#divU(a, b) } cs#within(a, b) ==> cs#divU(a, b) == 0);");
            Optional(new[] { "cs#divU", "cs#remU" }, "axiom (forall a: int, b: int :: { cs#remU(a, b) } cs#within(a, b) ==> cs#remU(a, b) == a);");
            // (a number the program writes is a literal, Dafny's LitInt: $lit(k) is k (Literal). By a divisor the proof
            // knows to be one, a quotient is what C# computes, which is linear: the divisor's term is then one of a
            // $lit, as a literal argument is Lit's in Dafny, where a function of literals unfolds)
            Optional(Checks.Made, "function $made(o: Ref): int; // when an immutable object was built: after what its readonly fields hold");
            Optional(Checks.Made, "axiom (forall o: Ref :: { $made(o) } $made(o) >= 0);");
            Optional(OfLiterals, "function {:identity} $lit(k: int): int;");
            Optional(OfLiterals, "axiom (forall k: int :: { $lit(k) } $lit(k) == k);");
            // (a product of two that are no constants: a function of the two, whichever comes first; by a factor the
            // proof knows to be a number the method writes, the product, which is linear)
            Optional(new[] { "cs#mulU", "cs#divU", "cs#remU" }, "function cs#mulU(a: int, b: int): int;");
            Optional(new[] { "cs#mulU", "cs#divU", "cs#remU" }, "axiom (forall a: int, b: int :: { cs#mulU(a, b) } cs#mulU(a, b) == cs#mulU(b, a));");
            Optional(new[] { "cs#mulU", "cs#divU", "cs#remU" }, "axiom (forall a: int, b: int :: { cs#mulU(a, b), $lit(b) } cs#mulU(a, b) == a * b);");
            // (what is linear of a product, as of a quotient: its sign is its factors'; and two 32-bit values' product
            // is a 64-bit one, so (long)x * y of two ints overflows nothing. How large it is otherwise is stated: Arith)
            Optional(new[] { "cs#mulU", "cs#divU", "cs#remU" }, "axiom (forall a: int, b: int :: { cs#mulU(a, b) } ((a == 0 || b == 0) ==> cs#mulU(a, b) == 0) && ((a > 0 && b > 0) || (a < 0 && b < 0) ==> cs#mulU(a, b) > 0) && ((a > 0 && b < 0) || (a < 0 && b > 0) ==> cs#mulU(a, b) < 0));");
            Optional(new[] { "cs#mulU", "cs#divU", "cs#remU" }, "axiom (forall a: int, b: int :: { cs#mulU(a, b) } -2147483648 <= a && a <= 2147483648 && -2147483648 <= b && b <= 2147483648 ==> -4611686018427387904 <= cs#mulU(a, b) && cs#mulU(a, b) <= 4611686018427387904);");
            Optional(new[] { "cs#divU", "cs#remU" }, "axiom (forall a: int, b: int :: { cs#divU(a, b), $lit(b) } b != 0 ==> cs#divU(a, b) == cs#divI(a, b));");
            Optional(new[] { "cs#divU", "cs#remU" }, "axiom (forall a: int, b: int :: { cs#remU(a, b), $lit(b) } b != 0 ==> cs#remU(a, b) == cs#remI(a, b));");
            Line("// bitwise operators of two variables, and a shift count's power of two");
            foreach (var w in new[] { 32, 64 })
            {
                foreach (var op in new[] { "and", "or", "xor" })
                {
                    Line($"function $bit.{op}{w}(x: int, y: int): int;");
                }
                var pow = (System.Numerics.BigInteger.One << (w - 1)).ToString();
                for (int i = w - 2; i >= 0; i--)
                {
                    pow = $"(if n == {i} then {System.Numerics.BigInteger.One << i} else {pow})";
                }
                Line($"function $pow{w}(n: int): int {{ {pow} }}");
            }
            Line("// fuel, as Dafny's: a function's definition unfolds once for each $LS");
            Line("type LayerType;");
            Line("const $LZ: LayerType;");
            Line("function $LS(ly: LayerType): LayerType;");
            Optional("$defaultOf", "function $defaultOf(k: int): Ref; // a library struct's default value: one of its own");
            Optional("$defaultOf", "axiom (forall k: int :: { $defaultOf(k) } $defaultOf(k) != null);");
            Optional("$openType", "function $openType(k: int): int; // a type parameter's type argument: not known");
            Optional("$canBeCanceled", "function $canBeCanceled(t: Ref): bool; // a cancellation token's, which never changes");
            Optional(GuidObject, "function $guid.obj(g: int): Ref; // a Guid's id as an object: allocated where there is such a Guid (Guid.NewGuid allocates a new one's)");
            Optional(GuidObject, "function $guid.id(o: Ref): int;");
            Optional(GuidObject, "axiom (forall g: int :: { $guid.obj(g) } $guid.obj(g) != null && $guid.id($guid.obj(g)) == g);");
            Optional(new[] { "$eqc", "$eqk", "$refkey" }, "function $eqc(o: Ref): Ref; // a class's own Equals: its class of equals, not known");
            Optional("$refEq", "function $refEq(a: Ref, b: Ref): bool; // anonymous objects' references compared: not known");
            Optional("$strOf", "function $strOf(o: Ref): Ref; // a string as an object: its contents");
            Optional("$sfRef","function $sfRef(k: int): Ref; // a static readonly field's value, which never changes");
            Optional("$sfInt", "function $sfInt(k: int): int;");
            Optional("$sfBool", "function $sfBool(k: int): bool;");
            Optional(new[] { "$eqc", "$eqk", "$refkey" }, "axiom (forall o: Ref :: { $eqc(o) } o != null ==> $eqc(o) != null);");
            Optional(new[] { "$eqc", "$eqk", "$refkey" }, "axiom $eqc(null) == null;");
            Optional(new[] { "$eqc", "$eqk", "$refkey" }, "axiom (forall o: Ref :: { $eqc($eqc(o)) } $eqc($eqc(o)) == $eqc(o));");
            // (a reference a dictionary or a set compares as it is, which its type says where it is the key: its own class)
            Optional("$refkey", "function $refkey(o: Ref): Ref;");
            Optional("$refkey", "axiom (forall o: Ref :: { $refkey(o) } $refkey(o) == o && $eqc(o) == o);");
            // (a type parameter's Equals, GetHashCode and CompareTo: what every implementation keeps to; an integer's and a
            // bool's are of their values)
            Optional("$eqk", "function $eqk(b: Box): Box; // a type parameter's Equals: its class of equals, not known");
            Optional("$eqk", "axiom (forall b: Box :: { $eqk(b) } $eqk(b) == $eqk($box.Ref(null)) ==> b == $box.Ref(null));");
            Optional("$eqk", "axiom (forall x: int :: { $eqk($box.int(x)) } $eqk($box.int(x)) == $box.int(x));");
            Optional("$eqk", "axiom (forall x: bool :: { $eqk($box.bool(x)) } $eqk($box.bool(x)) == $box.bool(x));");
            // (a reference's class is its box's: what a class's own Equals says of it, a string its own)
            Optional("$eqk", "axiom (forall r: Ref :: { $eqk($box.Ref(r)) } $eqk($box.Ref(r)) == $box.Ref($eqc(r)));");
            // (a float's is its value's, NaN's too, but that 0.0 and -0.0 are one)
            foreach (var t in FloatBoxes)
            {
                var zero = $"0x0.0e0f{t.Substring("float".Length)}";
                Optional("$eqk", $"axiom (forall x: {t} :: {{ $eqk($box.{t}(x)) }} $eqk($box.{t}(x)) == (if x == {zero} || x == -{zero} then $box.{t}({zero}) else $box.{t}(x)));");
            }
            Optional("$eqk", "axiom (forall b: Box :: { $eqk($eqk(b)) } $eqk($eqk(b)) == $eqk(b));");
            Optional("$eqk", "axiom (forall s: Ref :: { $keyed(s) } $eqc(s) == s);");
            // (and only an integer's box is of an integer's class: a reference's class is never one)
            Optional("$eqk", "axiom (forall b: Box :: { $eqk(b) } $eqk(b) == $box.int($unbox.int($eqk(b))) ==> b == $eqk(b));");
            Optional("$eqk", "axiom (forall b: Box :: { $eqk(b) } $eqk(b) == $box.bool($unbox.bool($eqk(b))) ==> b == $eqk(b));");
            // (a DateTimeOffset's Equals compares instants: a class of it not known)
            Optional(new[] { "$eqi", "$eqk" }, "function $eqi(x: int): int;");
            Optional(new[] { "$eqi", "$eqk" }, "axiom (forall x: int :: { $eqi($eqi(x)) } $eqi($eqi(x)) == $eqi(x));");
            Optional("$eqk", "axiom (forall x: int :: { $eqk($box.instant(x)) } $eqk($box.instant(x)) == $box.instant($eqi(x)));");
            Optional("$hash", "function $hash(b: Box): int; // of a class of equals");
            Optional("$hash", "axiom (forall b: Box :: { $hash(b) } -2147483648 <= $hash(b) && $hash(b) <= 2147483647);");
            Optional("$cmp", "function $order(b: Box): int; // a type parameter's CompareTo: its order, not known");
            Optional("$cmp", "axiom (forall x: int :: { $order($box.int(x)) } $order($box.int(x)) == x);");
            Optional("$cmp", "axiom (forall x: bool :: { $order($box.bool(x)) } $order($box.bool(x)) == (if x then 1 else 0));");
            Optional("$cmp", "function $cmp(a: Box, b: Box): int;");
            Optional("$cmp", "axiom (forall a: Box, b: Box :: { $cmp(a, b) } -2147483648 <= $cmp(a, b) && $cmp(a, b) <= 2147483647 && ($cmp(a, b) < 0 <==> $order(a) < $order(b)) && ($cmp(a, b) == 0 <==> $order(a) == $order(b)));");
            Optional("$dataEq", "function $dataEq(a: Ref, b: Ref): bool; // records' ==, of fields that don't compare as values (strings'): not known");
            Optional("$cell", "// a rectangular array's cell: an injective pairing of its indices");
            Optional("$cell", "function $cell(i: int, j: int): int;");
            Optional("$cell", "function $crow(c: int): int;");
            Optional("$cell", "function $ccol(c: int): int;");
            Optional("$cell", "axiom (forall i: int, j: int :: { $cell(i, j) } $crow($cell(i, j)) == i && $ccol($cell(i, j)) == j);");
            Optional("$sbase", "// a span's base array and offset (its length is len)");
            Optional("$sbase", "function $sbase(s: Ref): Ref;");
            Optional("$sbase", "function $soff(s: Ref): int;");
            Optional("$dim", "// a rectangular array's length of a dimension");
            Optional("$dim", "function $dim(a: Ref, d: int): int;");
            Optional("$dim", "axiom (forall a: Ref, d: int :: { $dim(a, d) } 0 <= $dim(a, d) && $dim(a, d) <= 2147483647);");
            Optional(Bags, "// multisets (Bag): maps from value to count. $bag(ly, r, n) is the multiset of");
            Optional(Bags, "// r[0..n), unfolded once per $LS, and whole where n is a literal (Dafny's literal axiom); writing r[i] inside the prefix trades the old element for the new one, outside");
            Optional(Bags, "// it changes nothing. The write axioms are triggered only by the multiset of a written array, so they can't loop.");
            Optional(Bags, "const $bag.empty: [int]int;");
            Optional(Bags, "axiom (forall v: int :: $bag.empty[v] == 0);");
            Optional(Bags, "function $badd(m: [int]int, x: int): [int]int { m[x := m[x] + 1] }");
            Optional(Bags, "function $bremove(m: [int]int, x: int): [int]int { m[x := m[x] - 1] }");
            Optional(Bags, "function $bunion(a: [int]int, b: [int]int): [int]int;");
            Optional(Bags, "axiom (forall a: [int]int, b: [int]int, v: int :: { $bunion(a, b)[v] } $bunion(a, b)[v] == a[v] + b[v]);");
            Optional(Bags, "function $bag(ly: LayerType, r: [int]int, n: int): [int]int;");
            Optional(Bags, "axiom (forall ly: LayerType, r: [int]int, n: int :: { $bag($LS(ly), r, n) } $bag($LS(ly), r, n) == $bag(ly, r, n));");
            Optional(Bags, "axiom (forall ly: LayerType, r: [int]int :: { $bag(ly, r, 0) } $bag(ly, r, 0) == $bag.empty);");
            Optional(Bags, "axiom (forall ly: LayerType, r: [int]int, n: int :: { $bag($LS(ly), r, n) } 0 < n ==> $bag($LS(ly), r, n) == $badd($bag(ly, r, n - 1), r[n - 1]));");
            Optional(Bags, "axiom (forall ly: LayerType, r: [int]int, n: int :: { $bag($LS(ly), r, $lit(n)) } 0 < n ==> $bag($LS(ly), r, n) == $badd($bag($LS(ly), r, $lit(n - 1)), r[n - 1]));");
            Optional(Bags, "axiom (forall ly: LayerType, r: [int]int, i: int, v: int, n: int :: { $bag(ly, r[i := v], n) } 0 <= i && i < n ==> $bag(ly, r[i := v], n) == $badd($bremove($bag(ly, r, n), r[i]), v));");
            Optional(Bags, "axiom (forall ly: LayerType, r: [int]int, i: int, v: int, n: int :: { $bag(ly, r[i := v], n) } (i < 0 || n <= i) ==> $bag(ly, r[i := v], n) == $bag(ly, r, n));");
            Optional(new[] { "$dround", "$dq" }, "// decimals: an int each, its value in units of 10^-28. $drep: representable, m / 10^e with |m| < 2^96, 0 <= e <= 28;");
            Optional(new[] { "$dround", "$dq" }, "// $dround: an exact result rounded as decimal arithmetic rounds it, itself where representable, of its sign (not zero, of one that isn't: a whole number of units under 2^96 is representable); $dq(n, d): n / d so rounded");
            Optional(new[] { "$dround", "$dq" }, "function $drep(u: int): bool { (u mod 10000000000000000000000000000 == 0 && -792281625142643375935439503360000000000000000000000000000 < u && u < 792281625142643375935439503360000000000000000000000000000) || (u mod 1000000000000000000000000000 == 0 && -79228162514264337593543950336000000000000000000000000000 < u && u < 79228162514264337593543950336000000000000000000000000000) || (u mod 100000000000000000000000000 == 0 && -7922816251426433759354395033600000000000000000000000000 < u && u < 7922816251426433759354395033600000000000000000000000000) || (u mod 10000000000000000000000000 == 0 && -792281625142643375935439503360000000000000000000000000 < u && u < 792281625142643375935439503360000000000000000000000000) || (u mod 1000000000000000000000000 == 0 && -79228162514264337593543950336000000000000000000000000 < u && u < 79228162514264337593543950336000000000000000000000000) || (u mod 100000000000000000000000 == 0 && -7922816251426433759354395033600000000000000000000000 < u && u < 7922816251426433759354395033600000000000000000000000) || (u mod 10000000000000000000000 == 0 && -792281625142643375935439503360000000000000000000000 < u && u < 792281625142643375935439503360000000000000000000000) || (u mod 1000000000000000000000 == 0 && -79228162514264337593543950336000000000000000000000 < u && u < 79228162514264337593543950336000000000000000000000) || (u mod 100000000000000000000 == 0 && -7922816251426433759354395033600000000000000000000 < u && u < 7922816251426433759354395033600000000000000000000) || (u mod 10000000000000000000 == 0 && -792281625142643375935439503360000000000000000000 < u && u < 792281625142643375935439503360000000000000000000) || (u mod 1000000000000000000 == 0 && -79228162514264337593543950336000000000000000000 < u && u < 79228162514264337593543950336000000000000000000) || (u mod 100000000000000000 == 0 && -7922816251426433759354395033600000000000000000 < u && u < 7922816251426433759354395033600000000000000000) || (u mod 10000000000000000 == 0 && -792281625142643375935439503360000000000000000 < u && u < 792281625142643375935439503360000000000000000) || (u mod 1000000000000000 == 0 && -79228162514264337593543950336000000000000000 < u && u < 79228162514264337593543950336000000000000000) || (u mod 100000000000000 == 0 && -7922816251426433759354395033600000000000000 < u && u < 7922816251426433759354395033600000000000000) || (u mod 10000000000000 == 0 && -792281625142643375935439503360000000000000 < u && u < 792281625142643375935439503360000000000000) || (u mod 1000000000000 == 0 && -79228162514264337593543950336000000000000 < u && u < 79228162514264337593543950336000000000000) || (u mod 100000000000 == 0 && -7922816251426433759354395033600000000000 < u && u < 7922816251426433759354395033600000000000) || (u mod 10000000000 == 0 && -792281625142643375935439503360000000000 < u && u < 792281625142643375935439503360000000000) || (u mod 1000000000 == 0 && -79228162514264337593543950336000000000 < u && u < 79228162514264337593543950336000000000) || (u mod 100000000 == 0 && -7922816251426433759354395033600000000 < u && u < 7922816251426433759354395033600000000) || (u mod 10000000 == 0 && -792281625142643375935439503360000000 < u && u < 792281625142643375935439503360000000) || (u mod 1000000 == 0 && -79228162514264337593543950336000000 < u && u < 79228162514264337593543950336000000) || (u mod 100000 == 0 && -7922816251426433759354395033600000 < u && u < 7922816251426433759354395033600000) || (u mod 10000 == 0 && -792281625142643375935439503360000 < u && u < 792281625142643375935439503360000) || (u mod 1000 == 0 && -79228162514264337593543950336000 < u && u < 79228162514264337593543950336000) || (u mod 100 == 0 && -7922816251426433759354395033600 < u && u < 7922816251426433759354395033600) || (u mod 10 == 0 && -792281625142643375935439503360 < u && u < 792281625142643375935439503360) || (-79228162514264337593543950336 < u && u < 79228162514264337593543950336) }");
            Optional(new[] { "$dround", "$dq" }, "function $dround(u: int): int;");
            Optional(new[] { "$dround", "$dq" }, "axiom (forall u: int :: { $dround(u) } ($drep(u) ==> $dround(u) == u) && (u > 0 ==> $dround(u) > 0) && (u < 0 ==> $dround(u) < 0));");
            // (within MaxValue where the exact result is, to half a unit of 1: past that the operation throws)
            var (dmax, dbound) = (Lowering.DecimalMax, Lowering.DecimalMax + Lowering.DecimalOne / 2);
            Optional(new[] { "$dround", "$dq" }, $"axiom (forall u: int :: {{ $dround(u) }} (-{dbound}) < u && u < {dbound} ==> (-{dmax}) <= $dround(u) && $dround(u) <= {dmax});");
            Optional(new[] { "$dround", "$dq" }, "function $dq(n: int, d: int): int;");
            Optional(new[] { "$dround", "$dq" }, $"axiom (forall n: int, d: int :: {{ $dq(n, d) }} (d > 0 && (-{dbound}) * d < n && n < {dbound} * d) || (d < 0 && {dbound} * d < n && n < (-{dbound}) * d) ==> (-{dmax}) <= $dq(n, d) && $dq(n, d) <= {dmax});");
            Optional(new[] { "$dround", "$dq" }, "axiom (forall n: int, d: int :: { $dq(n, d) } (d != 0 && n mod d == 0 && $drep(n div d) ==> $dq(n, d) == n div d) && ((n >= 0 && d > 0) || (n <= 0 && d < 0) ==> $dq(n, d) >= 0) && ((n <= 0 && d > 0) || (n >= 0 && d < 0) ==> $dq(n, d) <= 0));");
            Line("// arrays: references, the allocated ones, each one's length, and a map of elements per element type");
            Line("type Ref;");
            Line("const null: Ref;");
            if (KernelTypes.FreshGuids)
            {
                Line($"function {PartsThere}(a: [Ref]bool): bool;");
            }
            Line($"var $Alloc: [Ref]bool{(KernelTypes.FreshGuids ? $" where {PartsThere}($Alloc)" : "")};");
            Line("// the heap, Dafny's: each object's fields to their values, boxed; read and update; a heap that follows another");
            Line("function $Box<T>(T): Box;");
            Line("function $Unbox<T>(Box): T;");
            Line("axiom (forall<T> x: T :: { $Box(x) } $Unbox($Box(x)) == x);");
            Line("type Field;");
            // (Dafny's heap, [ref][Field]Box, as its solver has it: Dafny gives Boogie's maps to the solver as
            // functions with the two axioms of select and store, not as the theory's arrays. A heap is an argument of
            // predicates and functions, and of arrays that are, the theory decides which are equal: for each two
            // heaps an object they differ at, each with its fields to read in every heap)
            // (a heap is a value of its own, as Dafny's is to the solver: no array, so none of the theory's
            // extensionality between the heaps a predicate or a function takes. Its cells are one array of the
            // solver's, which decides select and store however long the chain of stores: by axioms, matched to a
            // depth, what was written sixty writes before is lost. An update is the heap whose cells are the store)
            Line("type Heap;");
            Line($"type {HeapRow};");
            Line("function $cells(h: Heap): [Ref, Field]Box;");
            Line("function {:inline} read(H: Heap, r: Ref, f: Field): Box { $cells(H)[r, f] }");
            Line("function update(H: Heap, r: Ref, f: Field, v: Box): Heap;");
            Line("axiom (forall h: Heap, r: Ref, f: Field, v: Box :: { update(h, r, f, v) } $cells(update(h, r, f, v)) == $cells(h)[r, f := v]);");
            // (an object's fields, all of them: equal in two heaps where each field is)
            Line($"function $fields(h: Heap, o: Ref): {HeapRow};");
            Line($"function $at(r: {HeapRow}, f: Field): Box;");
            Line("axiom (forall h: Heap, o: Ref, f: Field :: { $cells(h)[o, f] } { $at($fields(h, o), f) } $cells(h)[o, f] == $at($fields(h, o), f));");
            Line("function $IsGoodHeap(Heap): bool;");
            Line("function $IsHeapAnchor(Heap): bool;");
            Line("function $HeapSucc(Heap, Heap): bool;");
            Line("axiom (forall h: Heap, r: Ref, f: Field, x: Box :: { update(h, r, f, x) } $IsGoodHeap(update(h, r, f, x)) ==> $HeapSucc(h, update(h, r, f, x)));");
            // (through an anchor: Dafny's frame axiom of a function asks $HeapSucc of an anchor and a later heap only,
            // and of every three of a hundred heaps written one after another the axiom is a million instances)
            Line("axiom (forall a: Heap, b: Heap, c: Heap :: { $IsHeapAnchor(a), $HeapSucc(a, b), $HeapSucc(b, c) } a != c ==> $HeapSucc(a, b) && $HeapSucc(b, c) ==> $HeapSucc(a, c));");
            // (what an allocated object's fields hold is there, a reference allocated and a Guid one there is: of a
            // heap and what is allocated with it, Dafny's good heap of its own alloc field. Each field's axiom says
            // what it holds; a heap forgotten, at a call or a loop's head, is such a heap again)
            Line($"function {HeapThere}(h: Heap, a: [Ref]bool): bool;");
            Line($"var $Heap: Heap where $IsGoodHeap($Heap) && $IsHeapAnchor($Heap) && {HeapThere}($Heap, $Alloc);");
            // (and what an [Owns] field holds is in its container's tree: of a heap, what is allocated and the roots)
            if (KernelTypes.Trees)
            {
                Line($"function {HeapTrees}(h: Heap, a: [Ref]bool, r: [Ref]Ref): bool;");
            }
            Line("function len(a: Ref): int;");
            Optional(new[] { "$entry", "$ectx", "$eobj", "$pentry", "$pof" }, "// EF's entries: an entity's entry of a context, and a property entry of one and a column");
            Optional(new[] { "$entry", "$ectx", "$eobj", "$pentry", "$pof" }, "function $entry(c: Ref, o: Ref): Ref;");
            Optional(new[] { "$entry", "$ectx", "$eobj", "$pentry", "$pof" }, "function $ectx(e: Ref): Ref;");
            Optional(new[] { "$entry", "$ectx", "$eobj", "$pentry", "$pof" }, "function $eobj(e: Ref): Ref;");
            Optional(new[] { "$entry", "$ectx", "$eobj", "$pentry", "$pof" }, "function $pentry(e: Ref, k: int): Ref;");
            Optional(new[] { "$entry", "$ectx", "$eobj", "$pentry", "$pof" }, "function $pof(p: Ref): Ref;");
            Optional(new[] { "$entry", "$ectx", "$eobj", "$pentry", "$pof" }, "axiom (forall c: Ref, o: Ref :: { $entry(c, o) } $entry(c, o) != null && $ectx($entry(c, o)) == c && $eobj($entry(c, o)) == o);");
            Optional(new[] { "$entry", "$ectx", "$eobj", "$pentry", "$pof" }, "axiom (forall e: Ref, k: int :: { $pentry(e, k) } $pentry(e, k) != null && $pof($pentry(e, k)) == e);");
            Optional(new[] { "$arr", "$coll", "$seq", "$aempty" }, "// what a collection behind an interface is: an array, or a modeled collection (List, Dictionary, ...), never both");
            Optional(new[] { "$arr", "$coll", "$seq", "$aempty" }, "function $arr(r: Ref): bool;");
            Optional(new[] { "$arr", "$coll", "$seq", "$aempty" }, "function $coll(r: Ref): bool;");
            Optional("$seq", "// a modeled collection whose items are its elements in the order they are enumerated (a list, a queue; not a stack, a set)");
            Optional("$seq", "function $seq(r: Ref): bool;");
            Optional("$seq", "axiom (forall r: Ref :: { $seq(r) } $seq(r) ==> $coll(r));");
            Optional("$ek", "// the element kind of a collection kept as boxes: collections of two kinds are two objects");
            Optional("$ek", "function $ek(r: Ref): int;");
            Optional(new[] { "$arr", "$coll", "$seq", "$aempty" }, "axiom (forall r: Ref :: { $arr(r) } { $coll(r) } !($arr(r) && $coll(r)));");
            Optional("$aempty", "// Array.Empty<T>(): an array of none");
            Optional("$aempty", "function $aempty(): Ref;");
            Optional("$aempty", "axiom $aempty() != null && $arr($aempty()) && len($aempty()) == 0;");
            Optional("$qempty", "// Enumerable.Empty<T>(): a sequence of none (which object it is, a library's)");
            Optional("$qempty", "function $qempty(): Ref;");
            Optional("$qempty", "axiom $qempty() != null;");
            // (EF's entities: what type an object is, where the change tracker asks; Lowering.EfTracker)
            if (KernelTypes.Ef != null)
            {
                var entities = KernelTypes.Ef.Entities.Select(e => e.Type.OriginalDefinition).Distinct<ITypeSymbol>(SymbolEqualityComparer.Default).ToList();
                foreach (var a in entities)
                {
                    _isa.Add(Lowering.IsaFunction(a));
                    Optional(_isa, $"function {Lowering.IsaFunction(a)}(r: Ref): bool;");
                    Optional(_isa, $"axiom !{Lowering.IsaFunction(a)}(null);");
                }
                foreach (var a in entities)
                {
                    foreach (var b in entities.Where(b => !SymbolEqualityComparer.Default.Equals(a, b)))
                    {
                        if (DerivesFrom(a, b))
                        {
                            Optional(_isa, $"axiom (forall r: Ref :: {{ {Lowering.IsaFunction(a)}(r) }} {Lowering.IsaFunction(a)}(r) ==> {Lowering.IsaFunction(b)}(r));");
                        }
                        else if (!DerivesFrom(b, a) && string.CompareOrdinal(Lowering.IsaFunction(a), Lowering.IsaFunction(b)) < 0)
                        {
                            Optional(_isa, $"axiom (forall r: Ref :: {{ {Lowering.IsaFunction(a)}(r), {Lowering.IsaFunction(b)}(r) }} !({Lowering.IsaFunction(a)}(r) && {Lowering.IsaFunction(b)}(r)));");
                        }
                    }
                }
            }
            // (strings as a database compares them, by its collation: an equivalence, as the same key; equal strings have
            // one: without axioms that make the solver go round)
            Optional("$ckey", "function $ckey(s: Ref): int;");
            Line("axiom (forall a: Ref :: 0 <= len(a) && len(a) <= 2147483647); // (an array's Length is an int)");
            foreach (var t in ElementTypes)
            {
                // (what an allocated array holds is there, as what a collection holds is)
                var held = KernelTypes.FreshGuids && t == SpecialType.System_Object ? $" where (forall o: Ref, j: int :: {{ {ElementMap(t)}[o][j] }} $Alloc[o] ==> {ThereOf("Ref", $"{ElementMap(t)}[o][j]", "$Alloc")})" : "";
                Line($"var {ElementMap(t)}: [Ref][int]{ElementValue(t)}{held};");
            }
            HeldDeclared("int");
            // (float and double as IEEE 754: Z3's floating point, rounding to nearest as .NET does)
            foreach (var (n, t, size, bv) in new[] { ("32", "float24e8", "8 24", "bv32"), ("64", "float53e11", "11 53", "bv64") })
            {
                var x = $"x: {t}";
                var xy = $"x: {t}, y: {t}";
                foreach (var (name, op) in new[] { ("add", "fp.add RNE"), ("sub", "fp.sub RNE"), ("mul", "fp.mul RNE"), ("div", "fp.div RNE") })
                {
                    Float(name + n, FloatBuiltin(name, op, xy, t, n));
                }
                foreach (var (name, op) in new[] { ("eq", "fp.eq"), ("lt", "fp.lt"), ("leq", "fp.leq"), ("gt", "fp.gt"), ("geq", "fp.geq") })
                {
                    Float(name + n, FloatBuiltin(name, op, xy, "bool", n));
                }
                foreach (var (name, op) in new[] { ("neg", "fp.neg"), ("abs", "fp.abs"), ("sqrt", "fp.sqrt RNE"), ("floor", "fp.roundToIntegral RTN"),
                                                    ("ceil", "fp.roundToIntegral RTP"), ("trunc", "fp.roundToIntegral RTZ"), ("round", "fp.roundToIntegral RNE") })
                {
                    Float(name + n, FloatBuiltin(name, op, x, t, n));
                }
                Float("fma" + n, FloatBuiltin("fma", "fp.fma RNE", $"x: {t}, y: {t}, z: {t}", t, n));
                foreach (var (name, op) in new[] { ("isNaN", "fp.isNaN"), ("isInf", "fp.isInfinite"), ("isPos", "fp.isPositive"), ("isNeg", "fp.isNegative"),
                                                    ("isNormal", "fp.isNormal"), ("isSubnormal", "fp.isSubnormal") })
                {
                    Float(name + n, FloatBuiltin(name, op, x, "bool", n));
                }
                Float("rem" + n, FloatBuiltin("rem", "fp.rem", xy, t, n));
                Float("isZero" + n, FloatBuiltin("isZero", "fp.isZero", x, "bool", n));
                // (C's fmod, .NET's %: IEEE's remainder moved by |y| to x's sign, which is exact)
                Float("fmod" + n, $"function {{:inline}} $fp.fmod{n}({xy}): {t} {{ if !$fp.isZero{n}($fp.rem{n}(x, y)) && $fp.isNeg{n}($fp.rem{n}(x, y)) != $fp.isNeg{n}(x) " +
                                 $"then (if $fp.isNeg{n}(x) then $fp.sub{n}($fp.rem{n}(x, y), $fp.abs{n}(y)) else $fp.add{n}($fp.rem{n}(x, y), $fp.abs{n}(y))) else $fp.rem{n}(x, y) }}");
                Float("real" + n, FloatBuiltin("real", "fp.to_real", x, "real", n));
                // (a float as an integer of w bits, truncated: SMT-LIB's conversion to a bit-vector, and its number.
                // Of the float's real value the solver works through rationals, in a time its seed decides)
                foreach (var (w, modulus) in new[] { (8, "256"), (16, "65536"), (32, "4294967296"), (64, "18446744073709551616") })
                {
                    Float($"sbv{w}of{n}", FloatBuiltin($"sbv{w}of", $"(_ fp.to_sbv {w}) RTZ", x, $"bv{w}", n));
                    Float($"ubv{w}of{n}", FloatBuiltin($"ubv{w}of", $"(_ fp.to_ubv {w}) RTZ", x, $"bv{w}", n));
                    Float($"s{w}of{n}", $"function {{:inline}} $fp.s{w}of{n}({x}): int {{ if $fp.bvslt{w}($fp.sbv{w}of{n}(x), 0bv{w}) then $fp.bvnat{w}($fp.sbv{w}of{n}(x)) - {modulus} else $fp.bvnat{w}($fp.sbv{w}of{n}(x)) }}");
                    Float($"u{w}of{n}", $"function {{:inline}} $fp.u{w}of{n}({x}): int {{ $fp.bvnat{w}($fp.ubv{w}of{n}(x)) }}");
                }
                foreach (var w in new[] { 8, 16, 32, 64 })
                {
                    Float($"ofs{w}to{n}", FloatBuiltin($"ofs{w}to", $"(_ to_fp {size}) RNE", $"b: bv{w}", t, n));
                    Float($"ofu{w}to{n}", FloatBuiltin($"ofu{w}to", $"(_ to_fp_unsigned {size}) RNE", $"b: bv{w}", t, n));
                }
                Float("ofReal" + n, FloatBuiltin("ofReal", $"(_ to_fp {size}) RNE", "r: real", t, n));
                Float("bits" + n, FloatBuiltin("bits", $"(_ to_fp {size})", $"b: {bv}", t, n));
            }
            foreach (var w in new[] { 8, 16, 32, 64 })
            {
                Float("natbv" + w, $"function {{:bvbuiltin \"(_ int2bv {w})\"}} $fp.natbv{w}(i: int): bv{w};");
                Float("bvnat" + w, $"function {{:bvbuiltin \"bv2int\"}} $fp.bvnat{w}(x: bv{w}): int;");
                Float("bvslt" + w, $"function {{:bvbuiltin \"bvslt\"}} $fp.bvslt{w}(x: bv{w}, y: bv{w}): bool;");
            }
            Optional("$toreal", "function $toreal(i: int): real { real(i) }");
            Optional("$toint", "function $toint(r: real): int { int(r) }");
            Float("widen", "function {:builtin \"(_ to_fp 11 53) RNE\"} $fp.widen(x: float24e8): float53e11;");
            Float("narrow", "function {:builtin \"(_ to_fp 8 24) RNE\"} $fp.narrow(x: float53e11): float24e8;");
            Optional(_memory, "// manual memory (ATS's): a pointer's, a view's ghost properties, functions of it");
            Memory("Addr", "function $mem.Addr(v: Ref): int;");
            Memory("Length", "function $mem.Length(v: Ref): int;");
            Memory("Index", "function $mem.Index(v: Ref): int;");
            foreach (var t in Widths.Keys.Append(SpecialType.System_Boolean))
            {
                var k = NameOf(t);
                var ty = t == SpecialType.System_Boolean ? "bool" : "int";
                Memory("Value." + k, $"function $mem.Value.{k}(v: Ref): {ty};");
                Memory("Elems." + k, $"function $mem.Elems.{k}(v: Ref): [int]{ty};");
            }
            Optional(_sealed, "// sealed values: what each holds, a function of it");
            foreach (var ty in new[] { "int", "bool", "Ref", "Box" })
            {
                _sealed.Add("$sealed." + ty);
                Optional(_sealed, $"function $sealed.{ty}(s: Ref): {ty};");
            }
            Line("// strings: values, of a length and UTF-16 code units (null counts as empty where it is concatenated)");
            Line("function slen(s: Ref): int;");
            Line("axiom (forall s: Ref :: { slen(s) } 0 <= slen(s) && slen(s) <= 2147483647);");
            Line("function sat(s: Ref, i: int): int;");
            Line("axiom (forall s: Ref, i: int :: { sat(s, i) } 0 <= sat(s, i) && sat(s, i) <= 65535);");
            Line("function sl(s: Ref): int { if s == null then 0 else slen(s) }");
            Line("function scat(a: Ref, b: Ref): Ref;");
            Line("// (a concatenation is as long as both. There is none of two that are too long: code's throws, and a specification's is some string)");
            Line("axiom (forall a: Ref, b: Ref :: { scat(a, b) } scat(a, b) != null && (sl(a) + sl(b) <= 2147483647 ==> slen(scat(a, b)) == sl(a) + sl(b)));");
            Line("axiom (forall a: Ref, b: Ref, i: int :: { sat(scat(a, b), i) } 0 <= i && i < sl(a) + sl(b) && sl(a) + sl(b) <= 2147483647 ==> sat(scat(a, b), i) == (if i < sl(a) then sat(a, i) else sat(b, i - sl(a))));");
            Line("function sdiff(a: Ref, b: Ref): int;");
            Optional("$keyed", "// a collection's string key: the string itself, marked; two marked keys of one content are one key (a string is its characters)");
            Optional(new[] { "$keyed", "$eqk" }, "function $key(s: Ref): bool;");
            Optional(new[] { "$keyed", "$eqk" }, "function $keyed(s: Ref): Ref;");
            Optional("$keyed", "axiom (forall s: Ref :: { $keyed(s) } $keyed(s) == s && $key(s));");
            Optional("$keyed", "axiom (forall a: Ref, b: Ref :: { $key(a), $key(b) } $key(a) && $key(b) && a != null && b != null && a != b && slen(a) == slen(b) ==> 0 <= sdiff(a, b) && sdiff(a, b) < slen(a) && sat(a, sdiff(a, b)) != sat(b, sdiff(a, b)));");
            Line("// what is read from memory is in its type's range");
            Line("function $InRange(" + string.Join(", ", IntegerMaps.Select(t => $"{Param(t)}: [Ref][int]int")) + "): bool { " +
                 string.Join(" && ", IntegerMaps.Select(t =>
                 {
                     var (lo, hi) = Range(t);
                     return $"(forall r: Ref, j: int :: {lo} <= {Param(t)}[r][j] && {Param(t)}[r][j] <= {hi})";
                 })) + " }");
        }

        private string FloatBuiltin(string name, string builtin, string ps, string ret, string n)
        {
            return $"function {{:builtin \"{builtin}\"}} $fp.{name}{n}({ps}): {ret};";
        }

        private bool DerivesFrom(ITypeSymbol a, ITypeSymbol b)
        {
            for (var c = a.BaseType; c != null; c = c.BaseType)
            {
                if (SymbolEqualityComparer.Default.Equals(c.OriginalDefinition, b))
                {
                    return true;
                }
            }
            return false;
        }

        // ------------------------------------------------------------------ expressions

        /// <summary>Where an expression is: in a procedure, or in a function's axiom (its layer, its maps h-named, what stands for its result).</summary>
        /// <summary>
        /// A function that reads arrays only through its own array parameters: each one's elements (its argument,
        /// and the element map it is read from), which it takes in place of the element maps. Null: the maps.
        /// </summary>
        public Func<IMethodSymbol, List<(int arg, string param, string map)>> OwnArrays = _ => null;

        /// <summary>The maps of [Owned] classes' fields: a call changes them only at the objects whose views it gets.</summary>
        public HashSet<string> OwnedMaps = new HashSet<string>();

        /// <summary>Is a call of b from a recursive (each reaches the other)?</summary>
        public Func<IMethodSymbol, IMethodSymbol, bool> Recursive = (a, b) => true;

        private sealed class Context
        {
            /// <summary>The ref parameters, named by their values on entry (p$x$in) where this says so: in requires, and in old().</summary>
            public HashSet<string> Ins = new HashSet<string>();
            public bool AtEntry;
            /// <summary>In a function's axioms: what its memory's parameters are named by (h$E.Int32...).</summary>
            public string Prefix = "h";
            /// <summary>In a function's axioms: is a callee in its recursion group?</summary>
            public Func<IMethodSymbol, bool> Group;
            /// <summary>In such a function: each array parameter's elements.</summary>
            public Dictionary<string, string> Elems;
            public bool InFunction;
            public string Layer = "$LS($LZ)";
            public string Result = "result";
            /// <summary>A map read in another state (a snapshot's: $st.m($sst(s))), in place of the memory's.</summary>
            public Func<string, string> MapAt;
            /// <summary>What is allocated, in a heap's axioms: their variable, in place of the program's.</summary>
            public string AllocAt;
            /// <summary>The heap a term is read in, where that is not the program's now: the one kept before a statement that forgets it.</summary>
            public string HeapIs;

            /// <summary>This context, of another heap.</summary>
            public Context In(string heap)
            {
                var there = (Context)MemberwiseClone();
                there.HeapIs = heap;
                return there;
            }

            /// <summary>This context inside old(): the ref parameters as they were on entry.</summary>
            public Context AsAtEntry() => new Context
            {
                Ins = Ins,
                AtEntry = true,
                Elems = Elems,
                InFunction = InFunction,
                Layer = Layer,
                Result = Result,
                Group = Group,
            };
        }

        private static readonly Context InProcedure = new Context();

        /// <summary>The fields a term took as a map of every object (to find what still does).</summary>
        public readonly HashSet<string> WholeFields = new HashSet<string>(StringComparer.Ordinal);

        /// <summary>Boogie's operators written between their two operands.</summary>
        private static readonly HashSet<string> Infix = new HashSet<string> { "==", "!=", "<", "<=", ">", ">=", "+", "-", "*", "&&", "||", "==>", "<==>", "|", "&" };

        /// <summary>The names of the quantifiers' variables around what is being printed, the innermost last.</summary>
        private readonly List<string> _binders = new List<string>();

        // ------------------------------------------------------------------ the heap

        /// <summary>The fields in the heap, by their constants' names (Fields declares them).</summary>
        private readonly List<string> _heapFields = new List<string>();

        public IReadOnlyList<string> HeapFields => _heapFields;

        /// <summary>The heap where a term reads it: the program's, a function's parameter, another state's.</summary>
        private string HeapAt(Context cx) => Map(HeapVar, cx);

        /// <summary>An object's row of a state map, the map given as it is written (the map itself, a copy, another state's): of the heap, its fields.</summary>
        private static string RowOf(HeapMap m, string map, string o) => m.Kind == MapKind.Heap ? $"$fields({map}, {o})" : $"{map}[{o}]";

        /// <summary>A field's value at an object in a heap, as Dafny writes it: read, a box.</summary>
        private static string Boxed(string heap, string o, string field) => $"read({heap}, {o}, {field})";

        /// <summary>That value unboxed: of the field's type.</summary>
        private static string Unboxed(string heap, string o, string field) => $"($Unbox(read({heap}, {o}, {field})): {MapOf(field).Row})";

        /// <summary>A map's row at an object: a field's read from the heap, any other's from its map; of the copy kept under a prefix, where one is given.</summary>
        private static string RowAt(string map, string o, string prefix = "") => InHeap(map) ? Unboxed(prefix + HeapVar, o, map) : $"{prefix}{map}[{o}]";

        /// <summary>That row as a trigger's term: a field's, the heap's read of it.</summary>
        private static string RowTerm(string map, string o, string prefix = "") => InHeap(map) ? Boxed(prefix + HeapVar, o, map) : $"{prefix}{map}[{o}]";

        /// <summary>A name that reads a field: the field's own (no prefix), or its kept copy's; null of any other name.</summary>
        private static (string prefix, string field)? FieldRead(string name) =>
            InHeap(name) ? ("", name) : CopyOf(name) is { } copy && InHeap(copy.map) ? copy : ((string, string)?)null;

        /// <summary>The sets of fields the frames name, each declared once (after the program: FieldSets).</summary>
        private readonly Dictionary<(int count, long sum), List<(HashSet<string> fields, string name)>> _fieldSets = new Dictionary<(int, long), List<(HashSet<string>, string)>>();
        private readonly List<string> _fieldSetLines = new List<string>();
        private readonly HashSet<string> _inHeap = new HashSet<string>(StringComparer.Ordinal);
        /// <summary>Each field's number, the order it is declared in: a set's key is made of its fields' numbers.</summary>
        private readonly Dictionary<string, int> _fieldNumbers = new Dictionary<string, int>(StringComparer.Ordinal);

        /// <summary>
        /// f is one of these fields: written out for a few; a named set's membership for many, the set defined once;
        /// true of all the heap's fields. A procedure's frame says which fields it may write by one, so its text
        /// doesn't grow with the program's fields.
        /// </summary>
        private string Among(IEnumerable<string> fields, string f = "f", bool exact = false)
        {
            var all = new HashSet<string>(fields.Where(_inHeap.Contains), StringComparer.Ordinal);
            if (fields.Contains(HeapVar))
            {
                return "true";
            }
            if (all.Count == 0)
            {
                return "false";
            }
            // (every field the program has: every field, where no more is said than of those. Exactly those, where
            // what is said is of the others: a Field is not known to be one of the program's)
            if (all.Count == _heapFields.Count && !exact)
            {
                return "true";
            }
            if (all.Count <= 4)
            {
                return "(" + string.Join(" || ", all.OrderBy(x => x, StringComparer.Ordinal).Select(x => $"{f} == {x}")) + ")";
            }
            // (the same set again: found by its size and its fields' numbers' sum, then compared)
            var key = (all.Count, all.Sum(x => (long)_fieldNumbers[x] * (_fieldNumbers[x] + 7919)));
            if (!_fieldSets.TryGetValue(key, out var same))
            {
                _fieldSets[key] = same = new List<(HashSet<string>, string)>();
            }
            var name = same.FirstOrDefault(x => x.fields.SetEquals(all)).name;
            if (name == null)
            {
                name = "$fs." + _fieldSets.Values.Sum(x => x.Count);
                same.Add((all, name));
                _fieldSetLines.Add($"function {name}(f: Field): bool;");
                _fieldSetLines.Add($"axiom (forall f: Field :: {{ {name}(f) }} {name}(f) <==> {string.Join(" || ", all.OrderBy(x => x, StringComparer.Ordinal).Select(x => $"f == {x}"))});");
            }
            return $"{name}({f})";
        }

        /// <summary>
        /// Dafny's frame condition, of the fields among these: each is, at every object that meets the guard (of o),
        /// what it was in the heap before. Null where none of them is in the heap.
        /// </summary>
        private string FieldsKept(IEnumerable<string> fields, string guard, string before, bool complement = false)
        {
            var among = Among(fields, exact: complement);
            if (complement ? among == "true" : among == "false")
            {
                return null;
            }
            if (!complement)
            {
                _rules.Add((new HashSet<string>(fields.Where(_inHeap.Contains), StringComparer.Ordinal), among));
            }
            var conds = new[] { complement ? (among == "false" ? null : "!" + among) : (among == "true" ? null : among), guard }.Where(x => !string.IsNullOrEmpty(x)).ToList();
            return $"(forall o: Ref, f: Field :: {{ read($Heap, o, f) }} {(conds.Count == 0 ? "" : string.Join(" && ", conds) + " ==> ")}read($Heap, o, f) == read({before}, o, f))";
        }

        /// <summary>The frame rules of the header being printed: each one's fields, and how its line says a field is among them.</summary>
        private readonly List<(HashSet<string> fields, string among)> _rules = new List<(HashSet<string>, string)>();

        /// <summary>
        /// Dafny's frame condition, the part every header has: a field is as it was, at every object, unless it is one
        /// the procedure may write. Said with the rules' own sets (a field among none of them, nor among the written
        /// fields no rule is of), so that whether a field is under a rule or under this is decided by the same
        /// predicates: a Field is not known to be one of the program's constants.
        /// </summary>
        private string ElseKept(IEnumerable<string> written, string before = "old($Heap)")
        {
            if (_rules.Any(r => r.among == "true"))
            {
                return null;
            }
            var rest = written.Where(_inHeap.Contains).Where(x => !_rules.Any(r => r.fields.Contains(x))).ToList();
            var among = _rules.Select(r => r.among).Distinct().Concat(rest.Count == 0 ? new string[0] : new[] { Among(rest, exact: true) }).ToList();
            return $"(forall o: Ref, f: Field :: {{ read($Heap, o, f) }} {(among.Count == 0 ? "" : $"!({string.Join(" || ", among)}) ==> ")}read($Heap, o, f) == read({before}, o, f))";
        }

        private string Map(string name, Context cx)
        {
            if (name == HeapVar && cx.HeapIs != null)
            {
                return cx.HeapIs;
            }
            if (name == AllocMap && cx.AllocAt != null)
            {
                return cx.AllocAt;
            }
            if (IsObjectState(name) && (cx.MapAt != null || cx.InFunction))
            {
                return cx.MapAt != null ? cx.MapAt(name) : cx.Prefix + name;
            }
            Names(name);
            return name;
        }

        private string Maps(Context cx) => string.Join(", ", ElementTypes.Select(t => Map(ElementMap(t), cx)));

        /// <summary>
        /// The state where an expression reads it more than once, named once: (var $stNow := $st(maps); e). $st takes
        /// every map of the program, and a contract that reads a collection through an interface names it at each read
        /// and again in what guards each later read, so written out it is most of the program's text. Not in old(...),
        /// whose maps are the entry's, nor in a trigger.
        /// </summary>
        private const string StateNow = "$stNow";

        /// <summary>How deep E is in the expression it prints; how many old(...) and triggers are around; the state's reads so far.</summary>
        private int _depth, _stateElsewhere, _stateReads, _inTrigger;
        /// <summary>The expression reads the state once: it is printed again with the state where it is read, not named.</summary>
        private bool _stateWritten;
        /// <summary>In a function's literal axiom (Function): the parameters that are literals there.</summary>
        private HashSet<string> _literalFormals;
        /// <summary>Inside a term that is marked a literal as a whole: its parts aren't marked again.</summary>
        private int _unmarked;

        /// <summary>
        /// A literal by Dafny's rule: a number the program writes, a parameter a function's literal axiom is of,
        /// arithmetic of literals.
        /// </summary>
        private bool IsLiteral(MExpr e) => e switch
        {
            MLit l => l.Written,
            MVar v => _literalFormals != null && _literalFormals.Contains(v.Name),
            MOp { Op: "+" or "-" or "*" or "div" or "rem" or "ediv" or "emod" } op => op.Args.All(IsLiteral),
            _ => false,
        };

        /// <summary>The variables a kernel term names.</summary>
        private sealed class VariablesOf : KRewriter
        {
            public readonly HashSet<string> Found = new HashSet<string>(StringComparer.Ordinal);

            protected override KExpr VisitVar(KVar v)
            {
                Found.Add(v.Name);
                return v;
            }
        }

        private string Unmarked(MExpr e, Context cx)
        {
            _unmarked++;
            try
            {
                return E(e, cx);
            }
            finally
            {
                _unmarked--;
            }
        }

        private string E(MExpr e, Context cx)
        {
            if (_depth > 0 || e is MOp { Op: "$pattern" })
            {
                _depth++;
                try
                {
                    return Term(e, cx);
                }
                finally
                {
                    _depth--;
                }
            }
            _depth++;
            _stateReads = 0;
            try
            {
                var s = Term(e, cx);
                if (_stateReads == 1)
                {
                    // (read once: written where it is read)
                    _stateWritten = true;
                    try
                    {
                        return Term(e, cx);
                    }
                    finally
                    {
                        _stateWritten = false;
                    }
                }
                return _stateReads == 0 ? s : $"(var {StateNow} := {StateAt(cx)}; {s})";
            }
            finally
            {
                _depth--;
            }
        }

        /// <summary>
        /// The term being printed has an axiom that asks whether a term is a literal, or one that may speak of such a
        /// term: a product or a quotient not by a number, a running value, and what an axiom elsewhere defines (a
        /// function's application, a map made for a comprehension).
        /// </summary>
        private void AsksForLiterals() => _literals?.Add(Asked);

        /// <summary>A literal: in a procedure the number, noted for the facts its body starts with; in an axiom, marked.</summary>
        private string Literal(string number)
        {
            if (_literals == null)
            {
                return Apply("$lit", number);
            }
            _literals.Add(number);
            return number;
        }

        private string Term(MExpr e, Context cx)
        {
            switch (e)
            {
                // (a number the program writes: a literal, as Dafny's LitInt, but in a trigger, which is to match the
                // number however it came about)
                case MLit l: return l.Written && _inTrigger == 0 && _unmarked == 0 ? Literal(l.Text) : l.Text;
                // (a field's value at an object: Dafny's read of the heap, unboxed; a kept copy's, of the heap kept then)
                case MOp { Op: "sel" } read when read.Args[0] is MVar column && FieldRead(column.Name) is { } field:
                {
                    var at = read.Args.Skip(1).Select(x => E(x, cx)).ToArray();
                    if (field.prefix.Length == 0)
                    {
                        Names(field.field);
                        if (cx.InFunction)
                        {
                            ReadsInFunction(new[] { field.field });
                        }
                    }
                    var heap = field.prefix.Length == 0 ? HeapAt(cx) : field.prefix + HeapVar;
                    return Unboxed(heap, at[0], field.field) + string.Concat(at.Skip(1).Select(x => $"[{x}]"));
                }
                // (and its value in a heap the term names: a snapshot's state's)
                case MOp { Op: HeapKept } kept:
                {
                    var fields = kept.Args.Skip(2).Select(a => ((MLit)a).Text).ToList();
                    var among = Among(fields, "f$k");
                    var at = kept.Args[1] is MLit { Text: "true" } ? null : $"{E(kept.Args[1], cx)}[o$k]";
                    var where = new[] { among == "true" ? null : among, at }.Where(x => x != null).ToList();
                    return $"(forall o$k: Ref, f$k: Field :: {{ read({HeapAt(cx)}, o$k, f$k) }} {(where.Count == 0 ? "" : string.Join(" && ", where) + " ==> ")}read({HeapAt(cx)}, o$k, f$k) == read({E(kept.Args[0], cx)}, o$k, f$k))";
                }
                case MOp { Op: ObjectKept } kept:
                {
                    var among = Among(kept.Args.Skip(2).Select(a => ((MLit)a).Text), "f$k");
                    var (now, o) = (HeapAt(cx), E(kept.Args[1], cx));
                    return $"(forall f$k: Field :: {{ read({now}, {o}, f$k) }} {(among == "true" ? "" : among + " ==> ")}read({now}, {o}, f$k) == read({E(kept.Args[0], cx)}, {o}, f$k))";
                }
                case MOp { Op: "sel" } read when read.Args[0] is MOp { Op: FieldIn, Args: [var heap, MLit named] }:
                {
                    var at = read.Args.Skip(1).Select(x => E(x, cx)).ToArray();
                    return Unboxed(E(heap, cx), at[0], named.Text) + string.Concat(at.Skip(1).Select(x => $"[{x}]"));
                }
                case MOp { Op: FieldIn, Args: [var heap, MLit named] }:
                    WholeFields.Add(named.Text);
                    return $"(lambda o$h: Ref :: {Unboxed(E(heap, cx), "o$h", named.Text)})";
                // (a field at every object, as a map: the heap has none, so where a term takes one it is this)
                case MVar column when FieldRead(column.Name) is { } field:
                {
                    if (field.prefix.Length == 0)
                    {
                        Names(field.field);
                        if (cx.InFunction)
                        {
                            ReadsInFunction(new[] { field.field });
                        }
                    }
                    WholeFields.Add(field.field);
                    return $"(lambda o$h: Ref :: {Unboxed(field.prefix.Length == 0 ? HeapAt(cx) : field.prefix + HeapVar, "o$h", field.field)})";
                }
                case MVar v when _unmarked == 0 && _inTrigger == 0 && IsLiteral(v): return Apply("$lit", Map(v.Name, cx));
                case MVar v when cx.AtEntry && cx.Ins.Contains(v.Name): return v.Name + "$in";
                case MVar v: return v.Name == "result" ? cx.Result : Map(v.Name, cx);
                case MOp { Op: "old" } old when cx.Ins.Count > 0 && !cx.AtEntry:
                    _stateElsewhere++;
                    try
                    {
                        return $"old({E(old.Args[0], cx.AsAtEntry())})";
                    }
                    finally
                    {
                        _stateElsewhere--;
                    }
                case MFnApp f when f.Plain:
                    AsksForLiterals();
                    return $"{f.Function}({string.Join(", ", f.Args.Select(a => E(a, cx)))})";
                case MFnApp f when f.Snap != null:
                    AsksForLiterals();
                    return $"{f.Function}({string.Join(", ", new[] { f.Snap }.Concat(f.Args).Select(a => E(a, cx)))})";
                case MFnApp f:
                {
                    AsksForLiterals();
                    var own = OwnArrays(f.Callee);
                    // (in a function's axioms, only a call back into its recursion group is on the layer below: Dafny's rule;
                    // any other has the fuel a specification's call has)
                    // (an [Opaque] function's, from outside its group: its own fuel, which Spec.Reveal makes a layer)
                    var outside = cx.Group == null || !cx.Group(f.Callee);
                    var layer = f.Layer ?? (outside && SpecSymbols.IsOpaque(f.Callee?.OriginalDefinition) ? FuelOf(f.Callee) : cx.Group != null && outside ? OneLayer : cx.Layer);
                    var parts = new List<string> { layer };
                    if (own == null)
                    {
                        parts.Add(f.MapsAt != null ? string.Join(", ", ElementTypes.Select(t => MapAt(ElementMap(t), f, cx))) : Maps(cx));
                    }
                    else
                    {
                        parts.AddRange(own.Select(o => f.MapsAt != null ? $"{MapAt(o.map, f, cx)}[{E(f.Args[o.arg], cx)}]" : Elements(o.map, f.Args[o.arg], cx)));
                    }
                    // (one that reads the boxes' map only at its own arrays takes their rows, above, not the map)
                    parts.AddRange(Variables(FieldsOf(f)).Where(map => map != BoxItems || own == null).Select(map => MapAt(map, f, cx)));
                    if (cx.InFunction && f.MapsAt == null)
                    {
                        ReadsInFunction(FieldsOf(f));
                    }
                    parts.AddRange(f.Args.Select(a => E(a, cx)));
                    var applied = $"{f.Function}({string.Join(", ", parts)})";
                    // (Dafny's: a function's application to literals alone is a literal, so one applied to it unfolds too)
                    bool literal = _inTrigger == 0 && _unmarked == 0 && f.Callee is { IsStatic: true } callee && TypeOf(callee.ReturnType) == "int" &&
                                   f.Args.Any() && f.Args.All(IsLiteral);
                    return literal ? Apply("$lit", applied) : applied;
                }
                case MBound b: return _binders[_binders.Count - 1 - b.Index];
                case MMapLambda l:
                {
                    var name = "bv$" + _binders.Count;
                    _binders.Add(name);
                    try
                    {
                        return $"(lambda {name}: {l.Type} :: {E(l.Body, cx)})";
                    }
                    finally
                    {
                        _binders.RemoveAt(_binders.Count - 1);
                    }
                }
                case MQuant q:
                {
                    // (its variable named by how many quantifiers are around it: no name shadows another)
                    var name = "bv$" + _binders.Count;
                    _binders.Add(name);
                    try
                    {
                        // (a block, MQuant.Block: its variable is written with those of the quantifier that is its body)
                        if (q.Block && q.Body is MQuant { Forall: true })
                        {
                            _block.Add($"{name}: {q.Type}, ");
                            return E(q.Body, cx);
                        }
                        var vars = string.Concat(_block) + $"{name}: {q.Type}";
                        _block.Clear();
                        string trigger;
                        _stateElsewhere++;
                        _inTrigger++;
                        try
                        {
                            trigger = (q.Weight > 0 ? $"{{:weight {q.Weight}}} " : "") +
                                string.Concat((q.Trigger ?? StateFreeTriggers(q)).Select(t => $"{{ {E(t, cx)} }} ").Distinct());
                        }
                        finally
                        {
                            _stateElsewhere--;
                            _inTrigger--;
                        }
                        if (q.Range == null)
                        {
                            return $"({(q.Forall ? "forall" : "exists")} {vars} :: {trigger}{E(q.Body, cx)})";
                        }
                        var range = E(q.Range, cx);
                        var body = E(q.Body, cx);
                        return q.Forall ? $"(forall {vars} :: {trigger}{range} ==> {body})" : $"(exists {vars} :: {trigger}{range} && {body})";
                    }
                    finally
                    {
                        _binders.RemoveAt(_binders.Count - 1);
                    }
                }
                case MOp op:
                {
                    string[] a;
                    // (Dafny's rule for a literal operand: arithmetic, < and > take the number, and arithmetic of literals
                    // alone is a literal; ==, !=, <=, >= and a function's argument keep the mark. A conditional's branches
                    // keep it too, where Dafny's lose it: what is one number or another divides as either does)
                    bool arithmetic = op.Op is "+" or "-" or "*" or "div" or "rem" or "ediv" or "emod" or "wrap";
                    bool bare = arithmetic || op.Op is "<" or ">";
                    _stateElsewhere += op.Op == "old" ? 1 : 0;
                    try
                    {
                        a = op.Args.Select(x => bare && IsLiteral(x) ? Unmarked(x, cx) : E(x, cx)).ToArray();
                    }
                    finally
                    {
                        _stateElsewhere -= op.Op == "old" ? 1 : 0;
                    }
                    if (arithmetic && _inTrigger == 0 && _unmarked == 0 && op.Args.All(IsLiteral))
                    {
                        return Literal(Unmarked(op, cx));
                    }
                    if (_tags != null && op.Args.Length == 1 && _tags.TryGetValue(op.Op, out var tag))
                    {
                        return $"($tag({a[0]}) == {tag})";
                    }
                    switch (op.Op)
                    {
                        case "$pattern": return string.Join(", ", a);
                        case "!": return $"!({a[0]})";
                        case "ite": return $"(if {a[0]} then {a[1]} else {a[2]})";
                        // (linear arithmetic: a product of two that are no constants is a function of the two, of which
                        // nothing is known but what a proof states, CsVerify.Arith's lemmas)
                        case "*" when LinearArithmetic && !(op.Args[0] is MLit) && !(op.Args[1] is MLit):
                            AsksForLiterals();
                            return Apply("cs#mulU", a);
                        // (and a quotient or a remainder by what is no constant, its sign and bounds known)
                        case "div" when LinearArithmetic && !(op.Args[1] is MLit):
                            AsksForLiterals();
                            return Apply("cs#divU", a);
                        case "rem" when LinearArithmetic && !(op.Args[1] is MLit):
                            AsksForLiterals();
                            return Apply("cs#remU", a);
                        case "$LS" or "$lit":
                            AsksForLiterals();
                            return Apply(op.Op, a);
                        case "div": return Apply(IndexArithmetic(op.Args[0]) ? "cs#div" : "cs#divI", a);
                        case "rem": return $"cs#remI({a[0]}, {a[1]})";
                        case "ediv": return $"({a[0]} div {a[1]})";
                        case "emod": return $"({a[0]} mod {a[1]})";
                        case "len": return $"len({a[0]})";
                        case "old": return $"old({a[0]})";
                        case "wrap": return $"((({a[0]}) - ({a[1]})) mod {a[2]} + ({a[1]}))";
                        // (a map made for each element of a comprehension, Lowering.Linq's LinqMapTerm: one map of the bound
                        // indices and of its own, read at them all at once; its own index not given, the map of it)
                        case "sel" or "sel2" when op.Args[0] is MOp { Op: "part" } part:
                        {
                            AsksForLiterals();
                            int own = OwnIndices(part).Length;
                            var at = part.Args.Skip(1).Select(x => E(x, cx)).Concat(a.Skip(1).Take(own)).ToList();
                            return $"{E(part.Args[0], cx)}[{string.Join(", ", at)}]" + string.Concat(a.Skip(1 + own).Select(x => $"[{x}]"));
                        }
                        case "part" when OwnIndices(op) is { Length: > 0 } types:
                        {
                            var own = types.Select((type, k) => (name: $"pr${_binders.Count}${k}", type)).ToList();
                            return $"(lambda {string.Join(", ", own.Select(x => $"{x.name}: {x.type}"))} :: {a[0]}[{string.Join(", ", a.Skip(1).Concat(own.Select(x => x.name)))}])";
                        }
                        case "part":
                            AsksForLiterals();
                            return $"{a[0]}[{string.Join(", ", a.Skip(1))}]";
                        case "sel" when a.Length == 3 && op.Args[1] is MVar arr && cx.Elems != null && cx.Elems.TryGetValue(arr.Name, out var elems):
                            return $"{elems}[{a[2]}]";
                        case "sel": return a.Length == 2 ? $"{a[0]}[{a[1]}]" : $"{a[0]}[{a[1]}][{a[2]}]";
                        // (a map of two indices read at both, Lowering.Linq's running values: a function of the two, no row of it a map)
                        case "sel2": return $"{a[0]}[{a[1]}, {a[2]}]";
                        case "store": return $"{a[0]}[{a[1]} := {a[2]}]";
                        case "seq.drop": return $"(lambda j$: int :: {a[0]}[j$ + {a[1]}])";
                        case "seq.concat": return $"(lambda j$: int :: (if j$ < {a[1]} then {a[0]}[j$] else {a[2]}[j$ - {a[1]}]))";
                        case "seq.const": return $"(lambda j$: int :: {a[0]})";
                        case "set.of": return $"(lambda r$: Ref :: r$ == {a[0]})";
                        case "set.ofbox": return $"(lambda r$: Ref :: r$ != null && r$ == $unbox.Ref({a[0]}))";
                        case "set.all": return $"(lambda r$: Ref :: r$ != null && {a[0]}[r$])";
                        case "set.any": return $"(lambda r$: Ref :: r$ != null && {a[0]}[r$] && sub(dtype(r$), {a[1]}))";
                        case "set.add": return $"{a[0]}[{a[1]} := true]";
                        case "set.freshc": return $"(forall r$: Ref :: {a[0]}[r$] ==> r$ == {a[2]} || !{a[1]}[r$])";
                        case "set.fresh": return $"(forall r$: Ref :: {a[0]}[r$] ==> !{a[1]}[r$])";
                        case "set.union": return $"(lambda r$: Ref :: {a[0]}[r$] || {a[1]}[r$])";
                        case "$tree": return $"(lambda r$: Ref :: $root[r$] == $root[{a[0]}])";
                        case "set.subset": return $"(forall r$: Ref :: {a[0]}[r$] ==> {a[1]}[r$])";
                        case "set.disjoint": return $"(forall r$: Ref :: !({a[0]}[r$] && {a[1]}[r$]))";
                        case "$state":
                            _namedState = true;
                            if (_stateElsewhere > 0 || _stateWritten)
                            {
                                return StateAt(cx);
                            }
                            _stateReads++;
                            return StateNow;
                        case "slen": return $"slen({a[0]})";
                        case "sl": return $"sl({a[0]})";
                        case "sat": return $"sat({a[0]}, {a[1]})";
                        case "scat": return $"scat({a[0]}, {a[1]})";
                        case "sdiff": return $"sdiff({a[0]}, {a[1]})";
                        case "dtype": return $"dtype({a[0]})";
                        case "sub": return $"sub({a[0]}, {a[1]})";
                        case "streq": return $"({a[0]} == {a[1]})";
                        case "$ckey": return Apply("$ckey", a[0]);
                        case "$collate": return $"({Apply("$ckey", a[0])} == {Apply("$ckey", a[1])})";
                        case "inst": return $"{a[0]}({string.Join(", ", a.Skip(1))})";
                        case var f when FunctionOf(f) is TypeFunction made:
                            switch (made.Kind)
                            {
                                case FunctionKind.TuplePart: _tuples.Add(f); break;
                                case FunctionKind.TupleMaker: _tupleMakers.Add(f); break;
                                case FunctionKind.EqualityClass: AddEqualityClass(f); break;
                                case FunctionKind.TypeArgument: _typeArguments.Add(f); break;
                                // (a nullable's two functions are declared together)
                                case FunctionKind.NullableValue or FunctionKind.NullableMaker: _nullables[made.Key] = made; break;
                                case FunctionKind.DelegatePreIn or FunctionKind.DelegatePostIn or FunctionKind.DelegateReadsIn or FunctionKind.DelegateFrame: _named.Add(Stateful); break;
                            }
                            return Apply(f, a);
                        case var infix when Infix.Contains(infix):
                            if (a.Length != 2)
                            {
                                throw new NotTranslated("the kernel's operator " + op.Op);
                            }
                            return $"({a[0]} {op.Op} {a[1]})";
                        // (any other: a function of the program's, by its name)
                        default:
                            if (op.Op.StartsWith("$oitem.", StringComparison.Ordinal))
                            {
                                _named.Add(HeldItems);
                            }
                            if (op.Op.StartsWith(Lowering.ScaledQuotient, StringComparison.Ordinal) || op.Op.StartsWith(Lowering.ScaledProduct, StringComparison.Ordinal))
                            {
                                _scaled.Add(op.Op);
                            }
                            return Apply(op.Op, a);
                    }
                }
                default: throw new NotTranslated("not printable: " + e.GetType().Name);
            }
        }

        // (of a call frame's snapshot of the memory: its maps as they were then)
        private string MapAt(string map, MFnApp f, Context cx) => f.MapsAt != null ? f.MapsAt + map : Map(map, cx);

        // ------------------------------------------------------------------ strings' literals, and library stubs

        /// <summary>Each literal: a value of its own (unique), not null, of its length and characters.</summary>
        public void Literals(IReadOnlyDictionary<string, string> literals)
        {
            foreach (var (text, name) in literals.OrderBy(kv => kv.Value, System.StringComparer.Ordinal))
            {
                Line($"const unique {name}: Ref;");
                var facts = new[] { $"{name} != null", $"slen({name}) == {text.Length}" }.Concat(text.Select((c, i) => $"sat({name}, {i}) == {(int)c}"));
                Line($"axiom {string.Join(" && ", facts)};");
            }
        }

        /// <summary>A library member's stub, as a function: its postconditions, where its preconditions hold, of all its arguments.</summary>
        public void Stub(IMethodSymbol m, Contract contract, List<MExpr> requires, List<MExpr> ensures)
        {
            var name = Checks.StubName(m);
            // (a collection's: of its models first, its parameters of its type here)
            var models = Checks.StubModels(m, contract);
            // (one of the state: the state first, which its contract reads what it reads of)
            bool state = ReadsState(m);
            // (a generic one without a receiver: of its type arguments, first)
            var tags = m.IsStatic ? TypeParametersOf(m).Select((_, k) => (name: "t$" + k, type: "int")) : new (string name, string type)[0];
            var given = tags.Concat(state ? new[] { (name: "s$", type: "St") } : new (string name, string type)[0]).Concat(models.Select((x, k) => (name: "m$" + k, type: x.Type))).ToList();
            // (one of the state: its receiver an object, whatever its interface is of)
            var ps = given.Concat(contract.Stub.Parameters.Select((x, k) => (name: Local(x), type: state && k == 0 ? "Ref" : TypeOf(models.Count == 0 && !state ? x.Type : k == 0 ? m.ContainingType : m.Parameters[k - 1].Type)))).ToList();
            if (state)
            {
                UsesState = true;
                MExpr There(MExpr e) => e.Rewrite(x => x is MOp { Op: "$state" } ? new MVar("s$") : null);
                requires = requires.Select(There).ToList();
                ensures = ensures.Select(There).ToList();
            }
            if (models.Count > 0)
            {
                var at = models.Select((x, k) => (x.Name, k)).ToDictionary(x => x.Name, x => (MExpr)new MVar("m$" + x.k));
                at["this"] = new MVar(Local(contract.Stub.Parameters[0]));
                requires = requires.Select(r => r.Substitute(at)).ToList();
                ensures = ensures.Select(e => e.Substitute(at)).ToList();
            }
            var bound = string.Join(", ", ps.Select(x => $"{x.name}: {x.type}"));
            var app = $"{name}({string.Join(", ", ps.Select(x => x.name))})";
            Line($"function {name}({bound}): {TypeOf(m.ReturnType)};");
            var cx = new Context { Result = app, MapAt = state ? map => $"$st.{map}(s$)" : null };
            // (of arguments of its parameters' types: its receiver, the first, is one)
            var typed = contract.Stub.Parameters.Skip(m.IsStatic ? 0 : 1).SelectMany(x => MathTypes.OfParameter(new MVar(Local(x)), x));
            var pre = string.Join(" && ", typed.Concat(requires).Select(r => E(r, cx)).DefaultIfEmpty("true"));
            foreach (var e in ensures)
            {
                Line(Axiom($"{pre} ==> {E(e, cx)}", ps, bound, app));
            }
            // (trusted for its annotations: a non-nullable result isn't null; one of a type with a range, and each part of it, is within that)
            if (MathTypes.SaysNotNull(m.ReturnType))
            {
                Line(Axiom(E(MathTypes.NoNulls(new MLit(app), m.ReturnType), InProcedure), ps, bound, app));
            }
            foreach (var within in MathTypes.InTypesRange(new MLit(app), m.ReturnType))
            {
                Line(Axiom(E(within, InProcedure), ps, bound, app));
            }
        }

        private string Axiom(string body, List<(string name, string type)> ps, string bound, string app) => ps.Count == 0 ? $"axiom {body};" : $"axiom (forall {bound} :: {{ {app} }} {body});";

        // ------------------------------------------------------------------ data types

        /// <summary>A data case: its constructor's parameters, its tag, and what each field of a value it makes is.</summary>
        public sealed class DataCase
        {
            public INamedTypeSymbol Type;
            /// <summary>Its constructor, and the test of a value's being of it.</summary>
            public string Name, Test;
            public int Tag;
            public List<(string name, string type, bool data, string field)> Params = new List<(string, string, bool, string)>();
            /// <summary>Its fields' values (a guard, where one is computed: it holds where the value is of the field's type).</summary>
            public List<(string function, MExpr value, MExpr guard)> Fields = new List<(string, MExpr, MExpr)>();
            /// <summary>Its parameters of their types: where the constructor's facts hold.</summary>
            public List<MExpr> Guards = new List<MExpr>();

            public void AddField((string function, MExpr value, MExpr guard) field) => Fields.Add(field);

            public void AddGuard(MExpr guard) => Guards.Add(guard);

            public void AddParam((string name, string type, bool data, string field) param) => Params.Add(param);
        }

        /// <summary>
        /// Data types as Dafny's: boxes for generic values; a value's tag ($tag, tested by $is.C) and rank ($rank, never
        /// negative); each field a function, its values of its type; each case's constructor a function whose value,
        /// of arguments of their types, has its tag, its fields, and a rank above its data parts'; and a value of a case
        /// is that case's constructor of its fields. (Unguarded, a constructor's value of an argument outside its type
        /// would have a field outside it: false.)
        /// </summary>
        public void Data(List<DataCase> cases, List<(string function, string type, MExpr fact)> fields)
        {
            Line("function $tag(d: Ref): int;");
            Line("function $rank(d: Ref): int;");
            Line("axiom (forall d: Ref :: { $rank(d) } $rank(d) >= 0);");
            var cx = InProcedure;
            // (a field's case, by its tag: a test of the case ($is.C) would be a term that makes the case's value its
            // constructor of its fields, whose fields' cases would make more, without end)
            _caseTags = cases.ToDictionary(c => c.Test, c => c.Tag);
            _tags = _caseTags;
            foreach (var (function, type, fact) in fields)
            {
                Line($"function {function}(d: Ref): {type};");
                if (fact != null)
                {
                    Line($"axiom (forall d: Ref :: {{ {function}(d) }} {E(fact, cx)});");
                }
            }
            _tags = null;
            _cases = cases;
            foreach (var c in cases)
            {
                Line($"function {c.Test}(d: Ref): bool {{ $tag(d) == {c.Tag} }}");
                var ps = string.Join(", ", c.Params.Select(x => $"{x.name}: {x.type}"));
                var app = $"{c.Name}({string.Join(", ", c.Params.Select(x => x.name))})";
                Line($"function {c.Name}({ps}): Ref;");
                var facts = new List<string> { $"{app} != null", $"$tag({app}) == {c.Tag}" };
                foreach (var (function, value, typed) in c.Fields)
                {
                    var fact = $"{function}({app}) == {E(value, cx)}";
                    facts.Add(typed == null ? fact : $"({ByTag(typed, cx)} ==> {fact})");
                }
                foreach (var x in c.Params.Where(x => x.data))
                {
                    facts.Add($"({x.name} != null ==> $rank({x.name}) < $rank({app}))");
                }
                var guard = string.Join(" && ", c.Guards.Select(g => ByTag(g, cx)));
                var holds = guard.Length == 0 ? string.Join(" && ", facts) : $"{guard} ==> {string.Join(" && ", facts)}";
                Line(c.Params.Count == 0 ? $"axiom {string.Join(" && ", facts)};" : $"axiom (forall {ps} :: {{ {app} }} {holds});");
                // (a value of the case is the case's constructor of its fields)
                var eta = $"{c.Name}({string.Join(", ", c.Params.Select(x => $"{x.field}(d)"))})";
                Line($"axiom (forall d: Ref :: {{ {c.Test}(d) }} d != null && {c.Test}(d) ==> d == {eta});");
            }
        }

        /// <summary>The program's data cases, as Data declared them.</summary>
        private List<DataCase> _cases = new List<DataCase>();

        /// <summary>e with each case's test as its tag (as a field's case is: a test would make the case's value its constructor).</summary>
        private string ByTag(MExpr e, Context cx)
        {
            _tags = _caseTags;
            try
            {
                return E(e, cx);
            }
            finally
            {
                _tags = null;
            }
        }

        /// <summary>
        /// Valid values of data types with invariants: their invariants hold; and, of each case, the parts with
        /// invariants are valid (where the case is tested, so the parts aren't unfolded without end). And a case made of
        /// valid parts, whose invariants hold, is valid (of a constructor's application, whose parts are its arguments:
        /// a specification may make one).
        /// </summary>
        public void Valid(List<(string name, INamedTypeSymbol[] of, MExpr invariant, List<(string isCase, MExpr part)> parts)> types)
        {
            foreach (var (name, _, _, _) in types)
            {
                Line($"function {name}(d: Ref): bool;");
            }
            foreach (var (name, of, invariant, parts) in types)
            {
                Line($"axiom (forall d: Ref :: {{ {name}(d) }} {name}(d) && d != null ==> {E(invariant, InProcedure)});");
                foreach (var (isCase, part) in parts)
                {
                    Line($"axiom (forall d: Ref :: {{ {name}(d), {isCase}(d) }} {name}(d) && {isCase}(d) ==> {E(part, InProcedure)});");
                }
                foreach (var c in _cases.Where(c => of.Any(t => SymbolEqualityComparer.Default.Equals(t, c.Type))))
                {
                    var made = new MLit($"{c.Name}({string.Join(", ", c.Params.Select(x => x.name))})");
                    var holds = string.Join(" && ", c.Guards.Select(g => ByTag(g, InProcedure))
                        .Concat(parts.Where(p => p.isCase == c.Test).Select(p => p.part).Prepend(invariant).Select(x => "(" + E(x.Substitute("d", made), InProcedure) + ")")));
                    Line(c.Params.Count == 0 ? $"axiom {holds} ==> {name}({made.Text});"
                        : $"axiom (forall {string.Join(", ", c.Params.Select(x => $"{x.name}: {x.type}"))} :: {{ {name}({made.Text}) }} {holds} ==> {name}({made.Text}));");
                }
            }
        }

        // ------------------------------------------------------------------ delegates

        /// <summary>
        /// For each Func and Action signature: what one accepts ($pre), gives ($post) and accepts always ($total), the
        /// same in every state; a call of one ($call), which may change anything, unless it changes nothing ($nochange).
        /// </summary>
        public void Delegates(IEnumerable<string> keys, ISet<string> maps)
        {
            var all = keys.Distinct().OrderBy(x => x, System.StringComparer.Ordinal).ToList();
            if (all.Count == 0 && !UsesState)
            {
                return;
            }
            Line("function $nochange(d: Ref): bool;");
            // (a state: the memory, each map of it given back by its projection, in one axiom whose let names the state
            // once, so linear in the maps (#123); not a datatype, whose theory slows queries that never use it; a steady
            // delegate is the same in all of them)
            Line("type St;");
            // (a state the procedure states or needs a delegate's facts in: the frame axioms relate each later term to it)
            Line("function $named(s: St): bool;");
            Line("function $steady(d: Ref): bool;");
            var ms = string.Join(", ", _stateMaps.Select(m => $"{m.Name}: {m.Type}"));
            var mns = string.Join(", ", _stateMaps.Select(m => m.Name));
            Line($"function $st({ms}): St;");
            foreach (var m in _stateMaps)
            {
                Line($"function $st.{m.Name}(s: St): {m.Type};");
            }
            if (_stateMaps.Count > 0)
            {
                var projections = string.Join(" && ", _stateMaps.Select(m => $"$st.{m.Name}($s) == {m.Name}"));
                Line($"axiom (forall {ms} :: {{ $st({mns}) }} (var $s := $st({mns}); {projections}));");
            }
            if (UsesState)
            {
                // (a function over a predicate's snapshot: the state it is of)
                Line("function $sst(s: int): St;");
                // (a collection through its interface, neither an array nor a modeled collection: values of the state)
                Line("function $ocount(r: Ref, s: St): int;");
                if (KernelTypes.FreshGuids)
                {
                    Line($"function {StateThere}(s: St, a: [Ref]bool): bool;");
                }
                Line("axiom (forall r: Ref, s: St :: { $ocount(r, s) } 0 <= $ocount(r, s) && $ocount(r, s) <= 2147483647);");
                foreach (var k in HeldKinds)
                {
                    Line($"function $oitem.{k}(r: Ref, i: int, s: St): {BoogieOf(k)};");
                    if (KernelTypes.FreshGuids && ThereOf(k, $"$oitem.{k}(r, i, s)", "a") is string there)
                    {
                        _applied.Add(GuidObject);
                        Line($"axiom (forall s: St, a: [Ref]bool, r: Ref, i: int :: {{ {StateThere}(s, a), $oitem.{k}(r, i, s) }} {StateThere}(s, a) && a[r] ==> {there});");
                    }
                    if (KindNamed(k).Integer is SpecialType integer)
                    {
                        var (lo, hi) = Range(integer);
                        Line($"axiom (forall r: Ref, i: int, s: St :: {{ $oitem.{k}(r, i, s) }} {(lo < 0 ? $"({lo})" : lo.ToString())} <= $oitem.{k}(r, i, s) && $oitem.{k}(r, i, s) <= {hi});");
                    }
                }
            }
            // (the variables it may write: the heap for the fields; and the fields)
            var written = maps.Where(IsObjectMap).OrderBy(x => x, System.StringComparer.Ordinal).ToList();
            var modifies = Heap.Globals.Where(maps.Contains).Concat(Variables(written)).ToList();
            foreach (var key in all)
            {
                var res = SignatureOf(key).Result;
                var xs = SignatureOf(key).Params.Select((t, k) => (name: $"x{k}", type: BoogieOf(t))).ToList();
                var decl = string.Concat(xs.Select(x => $", {x.name}: {x.type}"));
                var use = string.Concat(xs.Select(x => $", {x.name}"));
                Line($"function $pre.{key}(d: Ref{decl}): bool;");
                Line($"function $post.{key}(d: Ref{decl}{(res == null ? "" : $", r: {BoogieOf(res)}")}): bool;");
                Line($"function $total.{key}(d: Ref): bool;");
                Line(xs.Count == 0
                    ? $"axiom (forall d: Ref :: {{ $total.{key}(d) }} $total.{key}(d) <==> $pre.{key}(d));"
                    : $"axiom (forall d: Ref :: {{ $total.{key}(d) }} $total.{key}(d) <==> (forall {string.Join(", ", xs.Select(x => $"{x.name}: {x.type}"))} :: {{ $pre.{key}(d{use}) }} $pre.{key}(d{use})));");
                var rr = res == null ? "" : $", r: {BoogieOf(res)}";
                var ru = res == null ? "" : ", r";
                // in a state: steady, as in every state; one that reads state, the same where what it reads is
                Line($"function $preS.{key}(d: Ref, s: St{decl}): bool;");
                Line($"function $postS.{key}(d: Ref, s: St{decl}{rr}): bool;");
                Line($"function $readsS.{key}(d: Ref, s: St{decl}): [Ref]bool;");
                Line($"function $frame.{key}(d: Ref{decl}): [Ref]bool;");
                Line($"axiom (forall d: Ref, s: St{decl} :: {{ $preS.{key}(d, s{use}) }} $steady(d) ==> $preS.{key}(d, s{use}) == $pre.{key}(d{use}));");
                Line($"axiom (forall d: Ref, s: St{decl}{rr} :: {{ $postS.{key}(d, s{use}{ru}) }} $steady(d) ==> $postS.{key}(d, s{use}{ru}) == $post.{key}(d{use}{ru}));");
                Line($"axiom (forall d: Ref, s: St{decl}, o: Ref :: {{ $readsS.{key}(d, s{use})[o] }} $steady(d) ==> !$readsS.{key}(d, s{use})[o]);");
                // (what a delegate reads are objects: null is none. One made here reads no static field its precondition
                // could depend on, Lowering's StateRead; so a Spec.Reads of a null argument is of nothing)
                Line($"axiom (forall d: Ref, s: St{decl}, o: Ref :: {{ $readsS.{key}(d, s{use})[o] }} $readsS.{key}(d, s{use})[o] ==> o != null);");
                Line($"axiom (forall d: Ref{decl}, o: Ref :: {{ $frame.{key}(d{use})[o] }} $nochange(d) ==> !$frame.{key}(d{use})[o]);");
                var r1 = $"$readsS.{key}(d, s1{use})";
                Line($"axiom (forall d: Ref, s1: St, s2: St{decl} :: {{ $preS.{key}(d, s1{use}), $preS.{key}(d, s2{use}) }} {{ {r1}, $preS.{key}(d, s2{use}) }} {{ {r1}, $readsS.{key}(d, s2{use}) }} " +
                     $"{{ $named(s1), $preS.{key}(d, s2{use}) }} {{ $named(s1), $readsS.{key}(d, s2{use}) }} " +
                     $"{StatesAgreeOn(r1)} ==> $preS.{key}(d, s1{use}) == $preS.{key}(d, s2{use}) && {r1} == $readsS.{key}(d, s2{use}));");
                Line($"axiom (forall d: Ref, s1: St, s2: St{decl}{rr} :: {{ $postS.{key}(d, s1{use}{ru}), $postS.{key}(d, s2{use}{ru}) }} {{ $named(s1), $postS.{key}(d, s2{use}{ru}) }} " +
                     $"{StatesAgreeOn(r1)} ==> $postS.{key}(d, s1{use}{ru}) == $postS.{key}(d, s2{use}{ru}));");
                Starts("$call." + key);
                Line($"procedure $call.{key}(d: Ref{decl}){(res == null ? "" : $" returns (res: {BoogieOf(res)})")};");
                if (modifies.Count > 0)
                {
                    Line($"  modifies {string.Join(", ", modifies)};");
                }
                HeapWrites("$call." + key, written);
                if (modifies.Contains(HeapVar))
                {
                    Line("  free ensures $HeapSucc(old($Heap), $Heap);");
                }
                StepsKept(written, true);
                if (modifies.Contains("$Alloc"))
                {
                    Line("  free ensures (forall r: Ref :: old($Alloc[r]) ==> $Alloc[r]);");
                }
                Line($"  free ensures {InRangeOfMemory};");
                // (a delegate's code makes no object that exists: a field only its object's construction writes is as it was)
                if (FieldsKept(written.Where(_fixedMaps.Contains), "old($Alloc[o])", "old($Heap)") is string fixedKept)
                {
                    Line($"  free ensures {fixedKept};");
                }
                if (modifies.Contains(HeapVar) && ElseKept(written) is string unwritten)
                {
                    Line($"  free ensures {unwritten};");
                }
                _namedState = true;
                _named.Add(Stateful);
                Line($"  free ensures $postS.{key}(d, old({State}){use}{(res == null ? "" : ", res")});");
                // (only what's in its frame changes, of what was allocated: said of an object where the map is read
                // of it after the call, not of every object known to be allocated, of every map)
                // (a shared variable's cell is no object a frame can name)
                // (nor is one held to what EF's operations write, or to what a library keeps in its objects)
                foreach (var m in _stateMaps.Where(m => modifies.Contains(m.Name) && m.Kind != MapKind.Cell && !Lowering.WrittenByEf(m.Name) && !IsLibraryState(m.Name)))
                {
                    // (of the heap: every field but those)
                    if (m.Name == HeapVar && written.Any(x => InHeap(x) && Lowering.WrittenByEf(x)))
                    {
                        if (FieldsKept(written.Where(x => !Lowering.WrittenByEf(x)), $"old($Alloc[o]) && !$frame.{key}(d{use})[o]", "old($Heap)") is string others)
                        {
                            Line($"  free ensures {others};");
                        }
                        continue;
                    }
                    Line($"  free ensures (forall o: Ref :: {{ {RowOf(m, m.Name, "o")} }} old($Alloc[o]) && !$frame.{key}(d{use})[o] ==> {RowOf(m, m.Name, "o")} == old({RowOf(m, m.Name, "o")}));");
                }
                if (res != null && KindNamed(res).Integer is SpecialType integer)
                {
                    var (lo, hi) = Range(integer);
                    Line($"  free ensures {(lo < 0 ? $"({lo})" : lo.ToString())} <= res && res <= {hi};");
                }
                var same = modifies.Where(x => x != "$Alloc").ToList();
                if (same.Count > 0)
                {
                    Line($"  free ensures $nochange(d) ==> {string.Join(" && ", same.Select(x => $"{x} == old({x})"))};");
                }
                Ends();
            }
            // A delegate has one signature. Seen through a type parameter (a Func<T, R> that is a Func<Row, int>), it is
            // the same delegate of the boxes: what it accepts, gives, reads and may change are its own, of the values
            // unboxed. $has.K(d) says d is of signature K, which the type of a value says where it is handed to code
            // that takes it by the other (a call of a generic method, Lowering's calls).
            foreach (var key in all)
            {
                Line($"function $has.{key}(d: Ref): bool;");
            }
            foreach (var view in all)
            {
                foreach (var key in all.Where(k => Views(view, k)))
                {
                    var (seen, its) = (SignatureOf(view), SignatureOf(key));
                    var xs = seen.Params.Select((t, k) => (name: $"x{k}", type: BoogieOf(t))).ToList();
                    string Own(string value, string viewed, string part) => viewed == part ? value : Apply($"$unbox.{KindNamed(part).Unbox}", value);
                    var decl = string.Concat(xs.Select(x => $", {x.name}: {x.type}"));
                    var use = string.Concat(xs.Select(x => $", {x.name}"));
                    var own = string.Concat(xs.Select((x, k) => ", " + Own(x.name, seen.Params[k], its.Params[k])));
                    bool gives = seen.Result != null;
                    var (rd, ru, ro) = gives ? ($", r: {BoogieOf(seen.Result)}", ", r", ", " + Own("r", seen.Result, its.Result)) : ("", "", "");
                    Line($"axiom (forall d: Ref{decl} :: {{ $pre.{view}(d{use}) }} $has.{key}(d) ==> $pre.{view}(d{use}) == $pre.{key}(d{own}));");
                    Line($"axiom (forall d: Ref{decl}{rd} :: {{ $post.{view}(d{use}{ru}) }} $has.{key}(d) ==> $post.{view}(d{use}{ru}) == $post.{key}(d{own}{ro}));");
                    Line($"axiom (forall d: Ref, s: St{decl} :: {{ $preS.{view}(d, s{use}) }} $has.{key}(d) ==> $preS.{view}(d, s{use}) == $preS.{key}(d, s{own}));");
                    Line($"axiom (forall d: Ref, s: St{decl}{rd} :: {{ $postS.{view}(d, s{use}{ru}) }} $has.{key}(d) ==> $postS.{view}(d, s{use}{ru}) == $postS.{key}(d, s{own}{ro}));");
                    Line($"axiom (forall d: Ref, s: St{decl} :: {{ $readsS.{view}(d, s{use}) }} $has.{key}(d) ==> $readsS.{view}(d, s{use}) == $readsS.{key}(d, s{own}));");
                    Line($"axiom (forall d: Ref{decl} :: {{ $frame.{view}(d{use}) }} $has.{key}(d) ==> $frame.{view}(d{use}) == $frame.{key}(d{own}));");
                    Line($"axiom (forall d: Ref :: {{ $total.{view}(d) }} $has.{key}(d) ==> $total.{view}(d) == $total.{key}(d));");
                    Line($"axiom (forall d: Ref :: {{ $has.{key}(d) }} $has.{key}(d) ==> $has.{view}(d));");
                }
            }
        }

        /// <summary>Is the first signature the second seen through type parameters: the same but where it has a box?</summary>
        private static bool Views(string view, string key)
        {
            var (v, k) = (SignatureOf(view), SignatureOf(key));
            bool Seen(string viewed, string part) => viewed == part || viewed == BoxKindName && part != null;
            return view != key && v.Params.Length == k.Params.Length && v.Params.Zip(k.Params, Seen).All(x => x) && Seen(v.Result, k.Result);
        }

        // (of the heap, field by field, as Dafny's frame axiom compares two heaps: a row's equality is no consequence of its fields')
        private string StatesAgreeOn(string r) => _stateMaps.Count == 0 ? "true" :
            $"(forall o: Ref :: {r}[o] ==> {string.Join(" && ", _stateMaps.Select(m => m.Kind == MapKind.Heap ? $"(forall f: Field :: read($st.{m.Name}(s1), o, f) == read($st.{m.Name}(s2), o, f))" : $"$st.{m.Name}(s1)[o] == $st.{m.Name}(s2)[o]"))})";

        /// <summary>An object is in a delegate's frame ($frame) for no arguments: no call of the delegate changes it.</summary>
        private string OutsideFrame(string called, string key, string o)
        {
            var xs = SignatureOf(key).Params.Select((t, k) => (name: $"x{k}", type: BoogieOf(t))).ToList();
            var use = string.Concat(xs.Select(x => $", {x.name}"));
            var inFrame = $"$frame.{key}({called}{use})[{o}]";
            return xs.Count == 0 ? $"!{inFrame}" : $"(forall {string.Join(", ", xs.Select(x => $"{x.name}: {x.type}"))} :: {{ {inFrame} }} !{inFrame})";
        }

        /// <summary>A call of code whose contract isn't known: anything may change (but what's allocated stays so).</summary>
        public void Havoc(ISet<string> maps)
        {
            var written = maps.Where(IsObjectMap).OrderBy(x => x, System.StringComparer.Ordinal).ToList();
            var modifies = Heap.Globals.Where(maps.Contains).Concat(Variables(written)).ToList();
            foreach (var (name, these) in new[] { ("$havoc", modifies), ("$havocProgram", modifies.Where(x => !IsModelMap(x)).ToList()), ("$havocCallers", modifies) })
            {
                Starts(name);
                Line($"procedure {name}();");
                if (these.Count > 0)
                {
                    Line($"  modifies {string.Join(", ", these)};");
                }
                HeapWrites(name, written);
                if (these.Contains(HeapVar))
                {
                    Line("  free ensures $HeapSucc(old($Heap), $Heap);");
                }
                // (code called from here makes no object that exists: a field only its object's construction writes is as it was)
                if (name != "$havocCallers" && FieldsKept(written.Where(_fixedMaps.Contains), "old($Alloc[o])", "old($Heap)") is string fixedKept)
                {
                    Line($"  free ensures {fixedKept};");
                }
                if (these.Contains(HeapVar) && ElseKept(written) is string unwritten)
                {
                    Line($"  free ensures {unwritten};");
                }
                StepsKept(written, true);
                if (these.Contains("$Alloc"))
                {
                    Line("  free ensures (forall r: Ref :: old($Alloc[r]) ==> $Alloc[r]);");
                }
                Line($"  free ensures {InRangeOfMemory};");
                Ends();
            }
        }

        /// <summary>What the method's permissions cover stays: the cells it holds, the fields of the [Owned] objects whose views it holds.</summary>
        private void HeldKept(ICollection<string> modifies)
        {
            // (the cells it holds: of each element type's map, and of the boxes' where arrays are kept so)
            foreach (var t in ElementTypes.Select(ElementMap).Append(BoxItems).Where(modifies.Contains))
            {
                Line($"  free ensures (forall a: Ref, i: int :: {{ {t}[a][i] }} c[a][i] > 0.0 ==> {t}[a][i] == old({t}[a][i]));");
            }
            if (FieldsKept(modifies.Where(OwnedMaps.Contains), "p[o]", "old($Heap)") is string kept)
            {
                Line($"  free ensures {kept};");
            }
        }

        /// <summary>
        /// An await: other code runs, which may change anything but the objects the method alone has (its confined
        /// locals'); what's allocated stays so.
        /// </summary>
        public void Await(ISet<string> maps, string suffix = "")
        {
            var written = maps.Where(IsObjectMap).OrderBy(x => x, System.StringComparer.Ordinal).ToList();
            var modifies = Heap.Globals.Where(maps.Contains).Concat(Variables(written)).ToList();
            // (each: always, or where a task the method started may be running alongside, changing nothing if none is;
            // and, for a method of permissions, keeping what they cover)
            foreach (var (name, when, held) in new[] { ("$await", false, false), ("$awaitIf", true, false), ("$awaitHeld", false, true), ("$awaitIfHeld", true, true) })
            {
                Starts(name + suffix);
                Line($"procedure {name}{suffix}({(when ? "w: bool, " : "")}k: [Ref]bool{(held ? ", c: [Ref][int]real, p: [Ref]bool" : "")});");
                if (modifies.Count > 0)
                {
                    Line($"  modifies {string.Join(", ", modifies)};");
                }
                HeapWrites(name + suffix, written);
                if (modifies.Contains(HeapVar))
                {
                    Line("  free ensures $HeapSucc(old($Heap), $Heap);");
                }
                StepsKept(written, true);
                if (modifies.Contains("$Alloc"))
                {
                    Line("  free ensures (forall r: Ref :: old($Alloc[r]) ==> $Alloc[r]);");
                }
                Line($"  free ensures {InRangeOfMemory};");
                foreach (var m in _stateMaps.Where(m => modifies.Contains(m.Name)))
                {
                    Line($"  free ensures (forall o: Ref :: {{ {RowOf(m, m.Name, "o")} }} k[o] ==> {RowOf(m, m.Name, "o")} == old({RowOf(m, m.Name, "o")}));");
                }
                if (when)
                {
                    foreach (var m in modifies)
                    {
                        Line($"  free ensures !w ==> {m} == old({m});");
                    }
                }
                if (held)
                {
                    HeldKept(written.Concat(modifies).ToList());
                }
                if (modifies.Contains(HeapVar) && ElseKept(written) is string unwritten)
                {
                    Line($"  free ensures {unwritten};");
                }
                Ends();
            }
        }

        // ------------------------------------------------------------------ exceptions

        private int _forks;

        /// <summary>The side branches of checks not assumed after.</summary>
        private int _sides;
        private readonly Stack<string> _sidesOpen = new Stack<string>();

        /// <summary>
        /// The lambdas checked where a comprehension applies them (KProcedure.AppliedLambdas): each one's procedure is
        /// inlined at those calls, so that what its body must show is shown of the elements it is given, and it isn't
        /// verified on its own.
        /// </summary>
        public Func<IMethodSymbol, bool> CheckedWhereApplied = _ => false;
        private bool _leading;

        /// <summary>The callees started as tasks or threads (their twins, of free preconditions, are declared once the procedures are).</summary>
        public readonly HashSet<IMethodSymbol> Started = new HashSet<IMethodSymbol>(SymbolEqualityComparer.Default);

        /// <summary>The callees called where what their guards throw is expected (their twins, without the guards' preconditions, are declared once the procedures are).</summary>
        public readonly HashSet<IMethodSymbol> Unguarded = new HashSet<IMethodSymbol>(SymbolEqualityComparer.Default);

        /// <summary>The callees a call of throws (their twins are declared once the procedures are).</summary>
        public readonly HashSet<IMethodSymbol> Throwing = new HashSet<IMethodSymbol>(SymbolEqualityComparer.Default);

        /// <summary>
        /// Dynamic types: a constant each of the exception types and the classes and interfaces named, how they derive
        /// (sub, as C# does). Every exception type is an Exception (with no class named, every type is). Classes form a
        /// tree, so unrelated ones have no instance in common, nor have a sealed type and one not above it; a sealed
        /// type's instances are of it exactly.
        /// </summary>
        /// <remarks>
        /// No axiom here has a trigger that the named types alone match in threes, and the table grows with the
        /// derivations the program has, not with the pairs of its types (every class a value is declared of is named).
        /// A type that derives from another says so, and a type below it is below that one (one axiom for each such
        /// pair, not transitivity, which every three of them would instantiate). A named type below a named one is
        /// one of those that derive from it ($tnamed: one axiom a type, which says of every other pair that it
        /// doesn't). Two unrelated classes have no type below both by the class each is under at their nearest
        /// common ancestor ($under, Boogie's own way with its partial orders): one axiom a class, not one a pair.
        /// </remarks>
        public void ExceptionTypes(IEnumerable<ITypeSymbol> types, ITypeSymbol exception, IEnumerable<ITypeSymbol> classes)
        {
            var classList = classes.ToList();
            var all = types.Concat(exception == null ? new ITypeSymbol[0] : new[] { exception }).Concat(classList).Select(t => t.OriginalDefinition)
                .Distinct(SymbolEqualityComparer.Default).Cast<ITypeSymbol>().OrderBy(TypeConst, System.StringComparer.Ordinal).ToList();
            Line("type Ty;");
            Line("function dtype(r: Ref): Ty;");
            Line("function sub(a: Ty, b: Ty): bool;");
            Line("axiom (forall a: Ty :: sub(a, a));");
            foreach (var t in all)
            {
                Line($"const unique {TypeConst(t)}: Ty;");
            }
            if (exception != null && classList.Count == 0)
            {
                Line($"axiom (forall a: Ty :: sub(a, {TypeConst(exception)}));");
            }
            Line("function $tnamed(t: Ty): bool;");
            var below = all.ToDictionary(t => t, _ => new List<ITypeSymbol>(), (IEqualityComparer<ITypeSymbol>)SymbolEqualityComparer.Default);
            foreach (var a in all)
            {
                Line($"axiom $tnamed({TypeConst(a)});");
                // (the named types it derives from: found from its own bases and interfaces, not by asking each type)
                foreach (var b in Supertypes(a).Where(below.ContainsKey).Where(b => !SymbolEqualityComparer.Default.Equals(a, b))
                             .Distinct(SymbolEqualityComparer.Default).Cast<ITypeSymbol>().OrderBy(TypeConst, System.StringComparer.Ordinal).ToList())
                {
                    below[b].Add(a);
                    Line($"axiom sub({TypeConst(a)}, {TypeConst(b)});");
                    Line($"axiom (forall t: Ty :: {{ sub(t, {TypeConst(a)}) }} sub(t, {TypeConst(a)}) ==> sub(t, {TypeConst(b)}));");
                }
            }
            // (a named type below b is b or one that derives from it: no other named type is)
            foreach (var b in all)
            {
                var named = new[] { b }.Concat(below[b]).Select(a => $"t == {TypeConst(a)}");
                Line($"axiom (forall t: Ty :: {{ sub(t, {TypeConst(b)}) }} sub(t, {TypeConst(b)}) && $tnamed(t) ==> {string.Join(" || ", named)});");
            }
            if (classList.Count == 0)
            {
                return;
            }
            // (a type below a sealed one is it: so it is below nothing that one isn't, as the pairs above say)
            foreach (var a in all.Where(a => a.IsSealed))
            {
                Line($"axiom (forall t: Ty :: {{ sub(t, {TypeConst(a)}) }} sub(t, {TypeConst(a)}) ==> t == {TypeConst(a)});");
            }
            // (a type below a class is under it at the nearest class named above it, or at the top: under one class there)
            Line("const unique T$top: Ty;");
            Line("function $under(above: Ty, t: Ty): Ty;");
            foreach (var a in all.Where(a => a.TypeKind == TypeKind.Class))
            {
                ITypeSymbol above = null;
                for (var c = (a as INamedTypeSymbol)?.BaseType; c != null && above == null; c = c.BaseType)
                {
                    above = below.ContainsKey(c.OriginalDefinition) ? c.OriginalDefinition : null;
                }
                Line($"axiom (forall t: Ty :: {{ sub(t, {TypeConst(a)}) }} sub(t, {TypeConst(a)}) ==> $under({(above == null ? "T$top" : TypeConst(above))}, t) == {TypeConst(a)});");
            }
        }

        /// <summary>The definitions of a type's base classes and of all its interfaces.</summary>
        private static IEnumerable<ITypeSymbol> Supertypes(ITypeSymbol a)
        {
            for (var c = (a as INamedTypeSymbol)?.BaseType; c != null; c = c.BaseType)
            {
                yield return c.OriginalDefinition;
            }
            foreach (var i in a.AllInterfaces)
            {
                yield return i.OriginalDefinition;
            }
        }

        /// <summary>
        /// A callee's twin, for the way it throws: its inputs, what it modifies, an exception that isn't null, what its ref
        /// and out parameters (a struct's this) are by then, and only what its EnsuresOnThrow clauses say of it (nothing
        /// of its postconditions).
        /// </summary>
        public void Throws(KProcedure callee, ISet<string> modifies, List<(ITypeSymbol type, MExpr cond)> clauses)
        {
            var m = callee.Method;
            var ins = m.Parameters.Where(x => x.RefKind == RefKind.Ref).Select(Local).ToHashSet();
            if (callee.StructRefThis)
            {
                ins.Add("this");
            }
            var ps = string.Join(", ", (callee.HasThis ? new[] { callee.StructRefThis ? "this$in: Ref" : "this: Ref" } : new string[0])
                .Concat(m.Parameters.Where(x => x.RefKind != RefKind.Out).Select(x => $"{Local(x)}{(x.RefKind == RefKind.Ref ? "$in" : "")}: {TypeOf(x.Type)}")));
            Starts(callee.Name + "$throws");
            Line($"procedure {callee.Name}$throws({ps}) returns ({string.Join(", ", new[] { "ex: Ref" }.Concat(callee.StructRefThis ? new[] { "this: Ref" } : new string[0]).Concat(m.Parameters.Where(x => x.RefKind is RefKind.Ref or RefKind.Out).Select(x => $"{Local(x)}: {TypeOf(x.Type)}")))});");
            if (modifies.Count > 0)
            {
                Line($"  modifies {string.Join(", ", Heap.Globals.Where(modifies.Contains).Concat(Variables(modifies.Where(IsObjectMap).OrderBy(x => x, System.StringComparer.Ordinal))))};");
            }
            HeapWrites(callee.Name + "$throws", modifies);
            if (modifies.Any(InHeap))
            {
                Line("  free ensures $HeapSucc(old($Heap), $Heap);");
                if (ElseKept(modifies) is string unwritten)
                {
                    Line($"  free ensures {unwritten};");
                }
            }
            Line("  free ensures ex != null;");
            // (each write of a ref parameter is checked, as it may be an array's cell)
            foreach (var x in m.Parameters.Where(x => x.RefKind == RefKind.Ref && MathTypes.SaysNotNull(x.Type)))
            {
                Line($"  free ensures {E(MathTypes.NoNulls(new MVar(Local(x)), x.Type), new Context { Ins = ins })};");
            }
            foreach (var (type, cond) in clauses)
            {
                Line($"  free ensures {E(Implies(Checks.Is(new MVar("ex"), type), cond), new Context
                {
                    Ins = ins,
                    AtEntry = false,
                })};");
            }
            Ends();
        }

        // ------------------------------------------------------------------ predicates

        /// <summary>
        /// Predicate instances: a type of their own, each predicate's a constructor of its arguments, injective (as its
        /// inverses say) and of its own kind, none of them i#none (what owns an object no instance does).
        /// </summary>
        public void Instances(IEnumerable<IMethodSymbol> preds)
        {
            Line("type Inst;");
            Line("const i#none: Inst;");
            Line("function i#kind(q: Inst): int;");
            Line("axiom i#kind(i#none) == 0;");
            Line($"function {Checks.SnapshotOf}(s: int, q: Inst): bool;");
            int kind = 0;
            foreach (var p in preds.OrderBy(x => Checks.InstanceName(x), System.StringComparer.Ordinal))
            {
                kind++;
                var name = Checks.InstanceName(p);
                var xs = p.Parameters.Select((x, k) => (name: "x" + k, type: TypeOf(x.Type))).ToList();
                Line($"function {name}({string.Join(", ", xs.Select(x => $"{x.name}: {x.type}"))}): Inst;");
                for (int k = 0; k < xs.Count; k++)
                {
                    Line($"function {name}#{k}(q: Inst): {xs[k].type};");
                }
                var app = $"{name}({string.Join(", ", xs.Select(x => x.name))})";
                var facts = new[] { $"i#kind({app}) == {kind}" }.Concat(xs.Select((x, k) => $"{name}#{k}({app}) == {x.name}"));
                Line(xs.Count == 0 ? $"axiom {string.Join(" && ", facts)};"
                    : $"axiom (forall {string.Join(", ", xs.Select(x => $"{x.name}: {x.type}"))} :: {{ {app} }} {string.Join(" && ", facts)});");
            }
        }

        // ------------------------------------------------------------------ fields

        /// <summary>
        /// Each field's map, object to value (a static field's at null): an integer one's values in its type's range,
        /// which Boogie assumes wherever it forgets the map (after a call that modifies it, at a loop head).
        /// </summary>
        /// <summary>The memory a delegate's state is: the element maps and the field maps (with their types).</summary>
        private readonly List<HeapMap> _stateMaps = new List<HeapMap>();

        /// <summary>Some procedure reads a collection through an interface: the state ($st) is declared, and its functions.</summary>
        public bool UsesState;

        /// <summary>This state, as delegates take it.</summary>
        private string State => $"$st({string.Join(", ", _stateMaps.Select(m => m.Name))})";

        /// <summary>The state where it is read: in a function's axioms, of the maps the function takes, which are all of it.</summary>
        private string StateAt(Context cx) => cx.InFunction ? $"$st({string.Join(", ", _stateMaps.Select(m => Map(m.Name, cx)))})" : State;

        /// <summary>The state's maps a function of it takes, the arrays' aside: every field's and model's, and what the kernel has no model of.</summary>
        public List<string> StateFields =>
            _stateMaps.Select(m => m.Name).Where(x => !IsElementMap(x)).Concat(_modelTypes.ContainsKey(HiddenMap) ? new[] { HiddenMap } : new string[0])
                .OrderBy(x => x, System.StringComparer.Ordinal).ToList();

        /// <summary>The maps a function's application gives it: the state's, of a function of the state (which may have grown since the application was made).</summary>
        private List<string> FieldsOf(MFnApp f) => f.Callee != null && KernelTypes.WholeStateFunction?.Invoke(f.Callee) == true ? StateFields : f.Fields;

        /// <summary>
        /// The collections' models: maps as fields are (a size never negative, what an integer's holds in its range); and
        /// the dictionaries' pairs' Key and Value, functions of them.
        /// </summary>
        /// <summary>The uninterpreted functions procedures name (their declarations, whole).</summary>
        /// <summary>The program's own declarations, and the prelude's functions they apply.</summary>
        public void Declarations(IEnumerable<string> lines, IEnumerable<string> applied)
        {
            _applied.UnionWith(applied);
            foreach (var l in lines)
            {
                Line(l);
            }
        }

        public void Models(List<HeapMap> models, List<(string key, string value)> pairs)
        {
            foreach (var m in models)
            {
                string where = "";
                if (m.Name == SizeMap || m.Name == LengthMap)
                {
                    // (a Count, an int: read through an interface it is this map's value, with no getter's result to bound it)
                    where = $" where (forall o: Ref :: 0 <= {m.Name}[o] && {m.Name}[o] <= 2147483647)";
                }
                else if (m.Range != null && RangeOfKind(m.Range, "x") != null)
                {
                    where = $" where (forall o: Ref, j: {m.Keys[0]} :: {RangeOfKind(m.Range, $"{m.Name}[o][j]")})";
                }
                else if (m.HeldKey is string held)
                {
                    HeldDeclared(held, m.Value == "Box");
                }
                // (what an allocated collection holds is there, where the program makes new Guids: a Guid, a member
                // or a key that is one, and a reference, which a struct's value is)
                if (m.Kind == MapKind.Cell && CellFacts(m) is { Count: > 0 } facts)
                {
                    where = $" where (forall o: Ref :: {{ {m.Name}[o] }} {string.Join(" && ", facts)})";
                }
                if (KernelTypes.FreshGuids && m.Kind == MapKind.Model && m.Keys.Length == 1 && There(m) is string there)
                {
                    _applied.Add(GuidObject);
                    where = $" where (forall o: Ref, j: {m.Keys[0]} :: {{ {m.Name}[o][j] }} $Alloc[o] ==> {there})";
                }
                // (and what a context tracks is allocated)
                if (KernelTypes.FreshGuids && m.Name == TrackerState)
                {
                    where = $" where {GoodTracker}";
                }
                Line($"var {m.Name}: {m.Type}{where};");
                // (what the kernel has no model of is no part of the state the collections behind interfaces are read of)
                if (m.Name != HiddenMap)
                {
                    _stateMaps.Add(m);
                }
                _modelTypes[m.Name] = m.Type;
            }
            foreach (var k in pairs.Select(p => p.key).Distinct().OrderBy(x => x, System.StringComparer.Ordinal))
            {
                Line($"function $kvp.Key.{k}(p: Ref): {BoogieOf(k)};");
                if (RangeOfKind(k, $"$kvp.Key.{k}(p)") is string b)
                {
                    Line($"axiom (forall p: Ref :: {{ $kvp.Key.{k}(p) }} {b});");
                }
            }
            foreach (var v in pairs.Select(p => p.value).Distinct().OrderBy(x => x, System.StringComparer.Ordinal))
            {
                Line($"function $kvp.Value.{v}(p: Ref): {BoogieOf(v)};");
                if (RangeOfKind(v, $"$kvp.Value.{v}(p)") is string b)
                {
                    Line($"axiom (forall p: Ref :: {{ $kvp.Value.{v}(p) }} {b});");
                }
            }
        }

        /// <summary>What a shared variable's cell holds is of its type, as a field's value is: in range, one of its cases, of its kind, allocated.</summary>
        private List<string> CellFacts(HeapMap m)
        {
            var type = Closures.TypeOf(m.Field);
            var at = Sel(m.Name, new MVar("o"));
            var value = $"{m.Name}[o]";
            var facts = IsGhost(type) ? new List<string>() : Ranges(at, type, InProcedure, instance: false).ToList();
            if (IsData(type) && !type.IsValueType && !KernelTypes.Data.IsOpen(DataTypes.Def(type)))
            {
                facts.Add($"({value} == null || {E(MathTypes.IsCase(at, type), InProcedure)})");
            }
            if (Kind(type) is string kind)
            {
                facts.Add($"({value} == null || {Apply(kind, value)})");
            }
            if (IsRef(type) && !IsTypeParameter(type))
            {
                facts.Add($"($Alloc[o] ==> {value} == null || $Alloc[{value}])");
            }
            if (KernelTypes.FreshGuids && !IsTypeParameter(type) && GuidsThere(KOp.Sel(m.Name, new KVar("o")), type).ToList() is { Count: > 0 } there)
            {
                _applied.Add(GuidObject);
                facts.Add($"($Alloc[o] ==> {E(MathTerms.Math(KOp.AndAll(there)), InProcedure)})");
            }
            return facts;
        }

        /// <summary>
        /// The maps of the state whose rows hold references (an array's cells, a collection's items): what an allocated
        /// object's row holds is null or allocated, in every state (a heap is well formed), as its field is (GoodField).
        /// Said where a delegate's frame may ask it: in a procedure that speaks of delegates, at entry, after each call
        /// and at each loop's head. So what a collection or an array held before a call was allocated then, and the
        /// call's frame says what became of it (a delegate that reads an element's state reads what it read).
        /// </summary>
        /// <summary>The program has the tracker's map, and says what it tracks is allocated procedure by procedure (no where clause says it).</summary>
        private bool TrackedThere => !KernelTypes.FreshGuids && _stateMaps.Any(x => x.Name == TrackerState);

        private static string HeldOf(HeapMap m) => $"$held.{m.HeldKey}{(m.Value == "Box" ? ".Box" : "")}";

        private string HeldOfMemory
        {
            get
            {
                var held = _stateMaps.Where(m => m.HeldKey != null).Select(m => $"$held.{m.HeldKey}{(m.Value == "Box" ? ".Box" : "")}").ToList();
                _applied.UnionWith(held);
                return held.Count == 0 ? "true" : string.Join(" && ", _stateMaps.Where(m => m.HeldKey != null).Select(m => $"$held.{m.HeldKey}{(m.Value == "Box" ? ".Box" : "")}({m.Name}, $Alloc)"));
            }
        }

        private readonly HashSet<string> _heldDeclared = new HashSet<string>();

        private void HeldDeclared(string key, bool boxes = false)
        {
            if (_heldDeclared.Add(key + (boxes ? ".Box" : "")))
            {
                var (name, of, held) = boxes ? ($"$held.{key}.Box", "Box", "$unbox.Ref(m[o][j])") : ($"$held.{key}", "Ref", "m[o][j]");
                // (declared where some procedure says it: a program without one has no quantifier over maps for it.
                // Of an allocated object only: one made later has its row assumed where it is made, of what is allocated then)
                Optional(name, $"function {name}(m: [Ref][{key}]{of}, a: [Ref]bool): bool;");
                Optional(name, $"axiom (forall m: [Ref][{key}]{of}, a: [Ref]bool, o: Ref, j: {key} :: {{ {name}(m, a), m[o][j] }} {name}(m, a) && a[o] ==> {held} == null || a[{held}]);");
            }
        }

        /// <summary>
        /// The triggers of a quantifier over an index that speaks of a delegate (Spec.Pre and Spec.Post under
        /// Spec.Forall: a higher-order method's contract, its loop's invariant). The solver's choice would be the
        /// delegate's term, and nothing has one until the fact is used: not a caller, which reads r[i], nor the code after
        /// a write, where the term names another state. Its reads at the bound index instead (xs[i], r[i]), each one a
        /// trigger, as a quantifier that names no function has. None there: the solver's choice.
        /// </summary>
        private static MExpr[] StateFreeTriggers(MQuant q)
        {
            bool Bound(MExpr e) => e.Subterms().Any(x => x is MBound);
            if (!q.Forall || !q.Body.Subterms(x => !(x is MQuant)).Any(x => x is MOp { Op: var op } && FunctionOf(op)?.Kind is FunctionKind.DelegatePre or FunctionKind.DelegatePost or FunctionKind.DelegatePreIn or FunctionKind.DelegatePostIn))
            {
                return new MExpr[0];
            }
            return q.Body.Subterms(x => !(x is MQuant))
                .Where(x => x is MOp { Op: "sel" } s && s.Args[^1] is MBound { Index: 0 } && !s.Args.Take(s.Args.Length - 1).Any(Bound)).ToArray();
        }

        private string RangeOfKind(string kind, string at)
        {
            if (kind == null || !(KindNamed(kind).Integer is SpecialType integer))
            {
                return null;
            }
            var (lo, hi) = Range(integer);
            return $"{(lo < 0 ? $"({lo})" : lo.ToString())} <= {at} && {at} <= {hi}";
        }

        /// <summary>The atomic fields' maps with a step, and their steps (of x$old and x$now).</summary>
        public Dictionary<string, MExpr> AtomicSteps = new Dictionary<string, MExpr>();

        /// <summary>Every atomic field among these maps went by steps since the state "before" (old(...)), at every object there then (and the statics').</summary>
        private void StepsKept(IEnumerable<string> maps, bool free)
        {
            var says = free ? "  free ensures" : "    assume";
            foreach (var map in maps.Where(AtomicSteps.ContainsKey).OrderBy(x => x, System.StringComparer.Ordinal))
            {
                // (in a contract: a frame, what a call leaves of the map)
                var everywhere = $"{says} (forall o: Ref :: {{ {RowTerm(map, "o")} }} old($Alloc[o]) ==> {StepsKeptAt("o", map)});";
                if (free)
                {
                    Framing(everywhere);
                    Framing($"{says} {StepsKeptAt("null", map)};");
                    continue;
                }
                Names(map);
                Line(everywhere);
                var atNull = StepsKeptAt("null", map);
                Names(map);
                Line($"{says} {atNull};");
            }
        }

        private string StepsKeptAt(string o, string map) => E(AtomicSteps[map].Substitute("x$old", new MLit($"old({RowAt(map, o)})")).Substitute("x$now", new MLit(RowAt(map, o))), InProcedure);

        /// <summary>The maps of the fields only their object's construction writes.</summary>
        private HashSet<string> _fixedMaps = new HashSet<string>();

        /// <summary>The memory's maps, with their types (once the fields and models are declared).</summary>
        public IReadOnlyList<HeapMap> StateMaps => _stateMaps;

        public void Fields(IEnumerable<ISymbol> fields)
        {
            _stateMaps.Clear();
            _fixedMaps = fields.Where(KernelTypes.FixedOnceMade).Select(FieldMap).ToHashSet();
            foreach (var t in ElementTypes)
            {
                _stateMaps.Add(MapOf(ElementMap(t)));
            }
            // (the fields: constants, Dafny's, each one's values in the heap; the state's maps have the heap for them all)
            _heapFields.Clear();
            _inHeap.Clear();
            _fieldNumbers.Clear();
            _stateMaps.Add(MapOf(HeapVar));
            var inHeap = new Context
            {
                MapAt = name => name == HeapVar ? "$h" : name,
                AllocAt = "a$",
            };
            foreach (var f in fields.OrderBy(FieldMap, System.StringComparer.Ordinal))
            {
                var map = FieldMap(f);
                var t = FieldType(f);
                _heapFields.Add(map);
                _inHeap.Add(map);
                _fieldNumbers[map] = _heapFields.Count;
                Line($"const unique {map}: Field;");
                var value = Unboxed("$h", "o", map);
                // (a field holds a value of its type: within its range, and each of its parts within its; a data value
                // one of its type's cases, by its tag, or null. Dafny's type axiom of the field: of every good heap)
                var of = IsGhost(t) ? new List<string>() : Ranges(Sel(map, new MVar("o")), t, inHeap, instance: false).ToList();
                if (IsData(t) && !t.IsValueType && !KernelTypes.Data.IsOpen(DataTypes.Def(t)))
                {
                    _tags = KernelTypes.Data.Cases(DataTypes.Def(t)).ToDictionary(c => CaseTest(c), c => KernelTypes.Data.TagOf(c));
                    of.Add($"({value} == null || {E(MathTypes.IsCase(Sel(map, new MVar("o")), t), inHeap)})");
                    _tags = null;
                }
                if (Kind(t) is string kind)
                {
                    of.Add($"({value} == null || {Apply(kind, value)})");
                }
                // (a collection of the class's own type parameter: of the kind the object's type argument is)
                if (MathTypes.OfOwnersKind(Sel(map, new MVar("o")), new MVar("o"), f) is MExpr owners)
                {
                    of.Add(E(owners, inHeap));
                }
                if (of.Count > 0)
                {
                    Line($"axiom (forall $h: Heap, o: Ref :: {{ {Boxed("$h", "o", map)} }} $IsGoodHeap($h) ==> {string.Join(" && ", of)});");
                }
                // (a reference in a field of an allocated object is to an allocated object, a static field's too:
                // Dafny's good heap)
                if (IsField(f) && IsRef(t) && !IsTypeParameter(t))
                {
                    Line(f.IsStatic
                        ? $"axiom (forall $h: Heap, a$: [Ref]bool :: {{ {HeapThere}($h, a$), {Boxed("$h", "null", map)} }} {HeapThere}($h, a$) ==> {Unboxed("$h", "null", map)} == null || a$[{Unboxed("$h", "null", map)}]);"
                        : $"axiom (forall $h: Heap, a$: [Ref]bool, o: Ref :: {{ {HeapThere}($h, a$), {Boxed("$h", "o", map)} }} {HeapThere}($h, a$) && a$[o] && {value} != null ==> a$[{value}]);");
                    // (and what an [Owns] field holds is in its container's tree, and isn't its root: Own.Give and Own.Take keep it so)
                    if (KernelTypes.Trees && SpecSymbols.IsOwnsField(f) && !f.IsStatic)
                    {
                        Line($"axiom (forall $h: Heap, a$: [Ref]bool, r$: [Ref]Ref, o: Ref :: {{ {HeapTrees}($h, a$, r$), {Boxed("$h", "o", map)} }} {HeapTrees}($h, a$, r$) && a$[o] && {value} != null ==> r$[{value}] == r$[o] && r$[{value}] != {value});");
                    }
                }
                // (and the Guids an allocated object's field holds are Guids there are, where the program makes new
                // ones: what the heap holds is there in every state, so wherever the heap is forgotten, a loop's head too)
                if (KernelTypes.FreshGuids && IsField(f) && !IsTypeParameter(t) && GuidsThere(KOp.Sel(map, f.IsStatic ? KLit.Null : new KVar("o")), t).ToList() is { Count: > 0 } there)
                {
                    _applied.Add(GuidObject);
                    Line(f.IsStatic
                        ? $"axiom (forall $h: Heap, a$: [Ref]bool :: {{ {HeapThere}($h, a$), {Boxed("$h", "null", map)} }} {HeapThere}($h, a$) ==> {E(MathTerms.Math(KOp.AndAll(there)), inHeap)});"
                        : $"axiom (forall $h: Heap, a$: [Ref]bool, o: Ref :: {{ {HeapThere}($h, a$), {Boxed("$h", "o", map)} }} {HeapThere}($h, a$) && a$[o] ==> {E(MathTerms.Math(KOp.AndAll(there)), inHeap)});");
                }
            }
            // (each object's ownership tree's root)
            if (KernelTypes.Trees)
            {
                Line("var $root: [Ref]Ref;");
            }
        }

        private string FieldParams(IEnumerable<string> fields, IEnumerable<ISymbol> symbols) =>
            string.Join("", Variables(fields).Select(x => $", h{x}: {MapType(x, symbols)}"));

        /// <summary>A field's map's type, or a collection model's.</summary>
        private string MapType(string map, IEnumerable<ISymbol> symbols) =>
            map == HeapVar ? HeapType : _modelTypes.TryGetValue(map, out var model) ? model : "[Ref]" + TypeOf(FieldType(symbols.First(s => FieldMap(s) == map)));

        private readonly Dictionary<string, string> _modelTypes = new Dictionary<string, string>();

        /// <summary>An array's elements, as an argument: a parameter's own, or read from the map.</summary>
        private string Elements(string map, MExpr array, Context cx) =>
            array is MVar v && cx.Elems != null && cx.Elems.TryGetValue(v.Name, out var elems) ? elems : $"{Map(map, cx)}[{E(array, cx)}]";

        // ------------------------------------------------------------------ functions

        /// <summary>
        /// A function procedure as a Boogie function too: declared on a layer and the heap's maps; defined, where its
        /// precondition holds, by its body on the next layer (so one unfolding per use); its postcondition, and its
        /// range for a run-time one, of every value.
        /// </summary>
        /// <summary>Does it read memory, or a procedure's state (a global, a snapshot, a function of the memory)?</summary>
        private static bool ReadsMemory(MExpr e) =>
            e.Subterms().Any(x => x is MFnApp or MOp { Op: "old" } || x is MVar v && (IsHeapMap(v.Name) || v.Name == "psnap"));


        /// <summary>Does it speak of snapshots (a function over a predicate)?</summary>
        private static bool Snapshots(MExpr e) => e.Subterms().Any(x => x is MFnApp { Snap: not null } or MVar { Name: "psnap" });

        /// <summary>
        /// A function over a predicate: of the instance's snapshot and its arguments, its value what folding and unfolding
        /// the instance say. Its axioms are of the snapshots of an instance, where its precondition holds in the
        /// snapshot's state.
        /// </summary>
        public void FunctionOverPredicate(HProcedure p, IMethodSymbol pred, int[] map)
        {
            var m = p.Source.Method;
            var name = FunctionName(m);
            var ps = string.Join("", m.Parameters.Select(x => $", {Local(x)}: {TypeOf(x.Type)}"));
            Line($"function {name}(s: int{ps}): {TypeOf(m.ReturnType)};");
            Line($"function {name}{Checks.BeingProved}(s: int{ps}): {TypeOf(m.ReturnType)};");
            var app = $"{name}(s{string.Join("", m.Parameters.Select(x => ", " + Local(x)))})";
            foreach (var ranged in p.Source.Ghost ? Enumerable.Empty<MExpr>() : MathTypes.InTypesRange(new MLit(app), m.ReturnType))
            {
                Line($"axiom (forall s: int{ps} :: {{ {app} }} {E(ranged, InProcedure)});");
            }
            // where it is defined: its arguments of its parameters' types, s a snapshot of the instance, its precondition
            // and (one that may throw) its domain, all read in the snapshot's state
            var vars = m.Parameters.Select(Local).ToHashSet();
            var instance = Checks.InstanceOver(pred, map, m.Parameters.Select(x => (MExpr)new MVar(Local(x))).ToArray());
            var own = E(instance, InProcedure);
            MExpr OfItsOwn(MExpr e) => e.Rewrite(x => x is MOp { Op: "sel" } sel && sel.Args[0] is MVar { Name: "psnap" } && E(sel.Args[1], InProcedure) == own ? new MLit("s") : null);
            var guard = p.Domain.Concat(p.Requires.Select(r => r.Expr)).Concat(p.Ensures.Where(e => e.Domain).Select(e => e.Expr)).Select(OfItsOwn).ToList();
            // (one that the snapshot's state doesn't say, of another snapshot: no axioms, then)
            if (!guard.All(g => Closed(g, vars)))
            {
                return;
            }
            UsesState = true;
            var cx = new Context
            {
                Result = app,
                MapAt = x => $"$st.{x}($sst(s))",
            };
            var within = string.Join(" && ", new[] { $"{Checks.SnapshotOf}(s, {own})" }.Concat(guard.Where(g => !g.IsTrue).Select(g => E(g, cx))));
            // its postconditions (conjunct by conjunct: those of them that read no memory)
            foreach (var e in p.Ensures.Where(e => !e.Domain).SelectMany(e => e.Expr.Conjuncts()).Where(e => !e.IsTrue && !ReadsMemory(e)))
            {
                Line($"axiom (forall s: int{ps} :: {{ {app} }} {within} ==> {E(e, cx)});");
            }
            // (its value is its body, read in the snapshot's state: so the functions over one snapshot agree with each
            // other; where its body reads no snapshot of its own)
            if (p.FunctionBody != null && Closed(p.FunctionBody, vars))
            {
                Line($"axiom (forall s: int{ps} :: {{ {app} }} {within} ==> {app} == {E(p.FunctionBody, cx)});");
            }
        }

        /// <summary>An expression of these variables and the memory's maps alone (no snapshot, no local, no old).</summary>
        private bool Closed(MExpr e, HashSet<string> vars) => e switch
        {
            MVar v => vars.Contains(v.Name) || InHeap(v.Name) || _stateMaps.Any(m => m.Name == v.Name),
            MLit or MBound => true,
            MOp { Op: "old" } => false,
            MOp op => op.Args.All(a => Closed(a, vars)),
            MQuant q => Closed(q.Range ?? MLit.True, vars) && Closed(q.Body, vars),
            MMapLambda l => Closed(l.Body, vars),
            MFnApp f => (f.Snap == null || f.Snap is MLit) && f.MapsAt == null && f.Args.All(a => Closed(a, vars)),
            _ => false,
        };

        /// <summary>
        /// The queries of [Owned] classes (no parameters): each reads only its object's tree's fields (CSV1017). After a call,
        /// of an object whose tree the caller keeps, a query is what it was of the fields the call wrote; the arrays it
        /// reads are the memory's now on both sides of that equation, so it holds of a query that reads arrays too.
        /// </summary>
        private readonly List<(IMethodSymbol method, List<string> fields)> _ownedQueries = new List<(IMethodSymbol, List<string>)>();

        public void ClearStarted() => Started.Clear();

        public void ClearThrowing() => Throwing.Clear();

        /// <summary>An override's dispatch: of an object exactly of its class, the base member's function is the override's.</summary>
        public void Dispatch(IMethodSymbol b, List<string> bFields, IMethodSymbol o, List<string> oFields, IEnumerable<ISymbol> symbols)
        {
            // (each reads all the arrays, or none of them)
            if (OwnArrays(b) is { Count: > 0 } || OwnArrays(o) is { Count: > 0 })
            {
                return;
            }
            var all = bFields.Union(oFields).ToList();
            var ps = FieldParams(all, symbols) + ", this: Ref" + string.Join("", o.Parameters.Select(x => $", {Local(x)}: {TypeOf(x.Type)}"));
            Line($"axiom (forall ly: LayerType{Sep(MapParams)}{ps} :: {{ {DispatchApp(b, bFields, o)} }} dtype(this) == {TypeConst(o.ContainingType)} ==> {DispatchApp(b, bFields, o)} == {DispatchApp(o, oFields, o)});");
        }

        private string DispatchApp(IMethodSymbol m, List<string> fs, IMethodSymbol o) => $"{FunctionName(m)}(ly{Sep(MemoryArgs(m))}{string.Join("", Variables(fs).Select(x => ", h" + x))}, this{string.Join("", o.Parameters.Select(x => ", " + Local(x)))})";

        private string MemoryArgs(IMethodSymbol m) => OwnArrays(m) == null ? string.Join(", ", ElementTypes.Select(t => "h" + ElementMap(t))) : "";

        private string Sep(string x) => x.Length == 0 ? "" : ", " + x;

        public void Function(HProcedure p, List<string> fields, IEnumerable<ISymbol> symbols, bool overInstances = false)
        {
            _functionOf = fields.Contains(HeapVar) ? null : new HashSet<string>(fields.Where(InHeap), StringComparer.Ordinal);
            try
            {
                FunctionLines(p, fields, symbols, overInstances);
            }
            finally
            {
                _functionOf = null;
            }
        }

        private void FunctionLines(HProcedure p, List<string> fields, IEnumerable<ISymbol> symbols, bool overInstances)
        {
            var m = p.Source.Method;
            if (KernelTypes.Trees && !m.IsStatic && SpecSymbols.IsOwned(m.ContainingType) && m.Parameters.Length == 0 && p.FunctionBody != null)
            {
                _ownedQueries.Add((m, fields));
            }
            var name = FunctionName(m);
            var self = m.IsStatic ? "" : ", this: Ref";
            var ps = FieldParams(fields, symbols) + self + string.Join("", m.Parameters.Select(x => $", {Local(x)}: {TypeOf(x.Type)}"));
            var args = string.Join("", Variables(fields).Select(x => ", h" + x)) + (m.IsStatic ? "" : ", this") + string.Join("", m.Parameters.Select(x => ", " + Local(x)));
            var own = OwnArrays(m);
            var memory = own == null ? MapParams : string.Join(", ", own.Select(o => $"e{o.param}: [int]{ElementValue(o.map)}"));
            var memoryArgs = own == null ? string.Join(", ", ElementTypes.Select(t => "h" + ElementMap(t))) : string.Join(", ", own.Select(o => "e" + o.param));
            var bound = $"ly: LayerType{Sep(memory)}{ps}";
            Line($"function {name}(ly: LayerType{Sep(memory)}{ps}): {TypeOf(m.ReturnType)};");
            Line($"axiom (forall {bound} :: {{ {FunctionAt("$LS(ly)", name, memoryArgs, args)} }} {FunctionAt("$LS(ly)", name, memoryArgs, args)} == {FunctionAt("ly", name, memoryArgs, args)});");
            // (an [Opaque] one: the fuel its applications are at, which the definition below, of a successor, says nothing
            // of until Spec.Reveal's constant is assumed)
            if (SpecSymbols.IsOpaque(m.OriginalDefinition))
            {
                Line($"const {FuelOf(m)}: LayerType;");
                Line($"const {Revealed(m)}: bool;");
                Line($"axiom {Revealed(m)} ==> {FuelOf(m)} == {OneLayer};");
            }
            var cx = new Context
            {
                InFunction = true,
                Layer = "ly",
                Result = FunctionAt("ly", name, memoryArgs, args),
                Elems = own?.ToDictionary(o => o.param, o => "e" + o.param),
                Group = callee => callee != null && Recursive(m, callee),
            };
            // (where it is defined: its arguments of its parameters' types, and its precondition)
            string Guard(Context at) => string.Join(" && ", p.Domain.Concat(p.Requires.Select(r => r.Expr)).Select(r => E(r, at)).DefaultIfEmpty("true"));
            var guard = Guard(cx);
            // (its Spec.Reads, Dafny's frame axiom: two memories that agree on every object it reads give one value)
            var reads = p.ReadsFrame ?? p.InferredReads;
            if (reads != null && own == null)
            {
                var r = E(reads, new Context
                {
                    InFunction = true,
                    Layer = "ly",
                    Prefix = "a",
                    Group = cx.Group,
                });
                var agree = ElementTypes.Select(t => $"(forall o: Ref, i: int :: {r}[o] ==> a{ElementMap(t)}[o][i] == b{ElementMap(t)}[o][i])")
                    .Concat(fields.Where(x => !InHeap(x) && x != HeapVar && !IsLibraryState(x)).Select(x => $"(forall o: Ref :: {r}[o] ==> a{x}[o] == b{x}[o])"))
                    // (what a library keeps in one object may be in another: all of it as it was, of a function that may read it)
                    .Concat(fields.Where(x => IsLibraryState(x) && ReadsOutsideObjects(m)).Select(x => $"a{x} == b{x}"))
                    .Concat(fields.Any(x => InHeap(x) || x == HeapVar) ? new[] { $"(forall o: Ref, f: Field :: {r}[o] && {Among(fields)} ==> read(a$Heap, o, f) == read(b$Heap, o, f))" } : new string[0]);
                Line($"axiom (forall ly: LayerType, {MemoryParams("a", fields, symbols)}, {MemoryParams("b", fields, symbols)}{self}{string.Join("", m.Parameters.Select(x => $", {Local(x)}: {TypeOf(x.Type)}"))} :: {{ {FunctionApp("a", name, fields, m)}, {FunctionApp("b", name, fields, m)} }} {string.Join(" && ", agree)} ==> {FunctionApp("a", name, fields, m)} == {FunctionApp("b", name, fields, m)});");
            }
            // (Dafny's frame axiom, of the fields it reads: in a heap that follows another and has those fields as they
            // were, at every object, it is what it was. The heap it is given is all of them; it reads these)
            if (fields.Any(x => InHeap(x) || x == HeapVar))
            {
                var later = string.Join("", Variables(fields).Select(x => ", " + (x == HeapVar ? "g" : "h") + x)) + (m.IsStatic ? "" : ", this") + string.Join("", m.Parameters.Select(x => ", " + Local(x)));
                var (was, now) = (FunctionAt("ly", name, memoryArgs, args), FunctionAt("ly", name, memoryArgs, later));
                Line($"axiom (forall {bound}, g$Heap: Heap :: {{ $IsHeapAnchor(h$Heap), $HeapSucc(h$Heap, g$Heap), {now} }} " +
                     "$IsGoodHeap(h$Heap) && $IsGoodHeap(g$Heap) && $IsHeapAnchor(h$Heap) && $HeapSucc(h$Heap, g$Heap) ==> " +
                     $"(forall o: Ref, f: Field :: {Among(fields)} ==> read(h$Heap, o, f) == read(g$Heap, o, f)) ==> {was} == {now});");
            }
            KeptValue(p, name, fields, symbols);
            // (its definition, where it has one: an abstract or virtual one is of its contract alone)
            if (p.FunctionBody != null)
            {
                Line($"axiom (forall {bound} :: {{ {FunctionAt("$LS(ly)", name, memoryArgs, args)} }} {guard} ==> {FunctionAt("$LS(ly)", name, memoryArgs, args)} == {E(p.FunctionBody, cx)});");
            }
            // (Dafny's literal axioms, of a recursive function that reads no memory: applied to literals it unfolds at
            // the layer it is at, spending no fuel, and what it is applied to there is literals again (a literal less
            // one), so it is computed. One axiom of the parameters its measure is of, one of them all; integers, which
            // are what is marked. How far is the solver's: each step costs more than the one before)
            if (p.FunctionBody != null && m.IsStatic && (reads == null || own != null) && p.Source.Decreases != null)
            {
                var integers = m.Parameters.Where(x => TypeOf(x.Type) == "int").Select(x => Local(x)).ToList();
                var named = new VariablesOf();
                p.Source.Decreases.ForEach(d => named.Visit(d));
                var measured = m.Parameters.Select(x => Local(x)).Where(named.Found.Contains).ToList();
                var every = m.Parameters.Select(x => Local(x)).ToList();
                var both = new List<List<string>>();
                if (measured.Count > 0 && measured.Count < every.Count && measured.All(integers.Contains))
                {
                    both.Add(measured);
                }
                if (every.Count > 0 && every.All(integers.Contains))
                {
                    both.Add(every);
                }
                foreach (var literals in both)
                {
                    var marked = string.Join("", Variables(fields).Select(x => ", h" + x)) + string.Join("", m.Parameters.Select(x => ", " + (literals.Contains(Local(x)) ? Apply("$lit", Local(x)) : Local(x))));
                    _literalFormals = new HashSet<string>(literals, StringComparer.Ordinal);
                    try
                    {
                        var at = new Context
                        {
                            InFunction = true,
                            Layer = "$LS(ly)",
                            Result = FunctionAt("$LS(ly)", name, memoryArgs, args),
                            Elems = cx.Elems,
                            Group = cx.Group,
                        };
                        var given = Guard(at);
                        Line($"axiom (forall {bound} :: {{ {FunctionAt("$LS(ly)", name, memoryArgs, marked)} }} {given} ==> {FunctionAt("$LS(ly)", name, memoryArgs, args)} == {E(p.FunctionBody, at)});");
                    }
                    finally
                    {
                        _literalFormals = null;
                    }
                }
            }
            // (one whose precondition holds predicate instances, over several or of other than its parameters: its guard
            // here has no meaning of them, so facts that hold by them (its postconditions, its range) aren't axioms of
            // every memory; its calls give them, where its precondition is checked)
            if (overInstances)
            {
                return;
            }
            // (one that may throw promises them where it doesn't, its domain: where it returns)
            var within = string.Join(" && ", new[] { guard }.Concat(p.Ensures.Where(e => e.Domain).Select(e => E(e.Expr, cx))));
            foreach (var e in p.Ensures.Where(e => !e.Domain))
            {
                Line($"axiom (forall {bound} :: {{ {FunctionAt("ly", name, memoryArgs, args)} }} {within} ==> {E(e.Expr, cx)});");
            }
            // (a value of data type, of arguments of their types, is of its type: as its body is checked to give)
            if (IsData(m.ReturnType))
            {
                var result = ByTag(MathTypes.OfType(new MLit(FunctionAt("ly", name, memoryArgs, args)), m.ReturnType), cx);
                var typed = m.Parameters.Select(x => MathTypes.OfType(new MVar(Local(x)), x.Type)).Where(g => g != null).Select(g => ByTag(g, cx)).ToList();
                Line($"axiom (forall {bound} :: {{ {FunctionAt("ly", name, memoryArgs, args)} }} {(typed.Count == 0 ? "" : string.Join(" && ", typed) + " ==> ")}{result});");
            }
            foreach (var ranged in p.Source.Ghost ? Enumerable.Empty<MExpr>() : MathTypes.InTypesRange(new MLit(FunctionAt("ly", name, memoryArgs, args)), m.ReturnType))
            {
                Line($"axiom (forall {bound} :: {{ {FunctionAt("ly", name, memoryArgs, args)} }} {E(ranged, cx)});");
            }
        }

        // ------------------------------------------------------------------ the state that a call keeps

        /// <summary>
        /// $kept(before, after, there): every object that was there is, in the state after, as it was before. What a
        /// function of the state reads is reached from its arguments, and an object that was there refers only to others
        /// that were, so of such arguments its value is as it was (KeptValue). It takes every map, as those functions do,
        /// but what a library keeps in its objects. That and the static fields are no object's of the program: no frame is
        /// of them, any call may write them, and $kept says nothing of them. A function that may read some
        /// (ReadsOutsideObjects) has the value it had where they are as they were; of any other, they are no matter.
        /// </summary>
        private const string KeptBetween = "$kept";
        /// <summary>Some state of a library's objects: which one, a function that reads none has the same value at.</summary>
        private const string AnyState = "$any";
        private List<string> _keptMaps;
        public Func<IMethodSymbol, bool> ReadsOutsideObjects = _ => true;

        /// <summary>Declares $kept, where some function of the state has the axiom.</summary>
        public void KeptState(IReadOnlyList<HProcedure> functions, IEnumerable<ISymbol> symbols)
        {
            _keptMaps = null;
            // (one that ranges over every object there may be reads those not there yet)
            bool OfAll(MExpr e) => e != null && e.Subterms().Any(x => x is MQuant { Type: "Ref" });
            if (functions.Any(KeepsValue) && !functions.Any(f => OfAll(f.FunctionBody) || f.Requires.Concat(f.Ensures).Any(s => OfAll(s.Expr))))
            {
                _keptMaps = StateFields.Where(x => !IsLibraryState(x)).ToList();
                foreach (var map in Variables(StateFields).Where(IsLibraryState))
                {
                    Line($"const {AnyState}{map}: {MapType(map, symbols)};");
                }
                Line($"function {KeptBetween}({MemoryParams("a", _keptMaps, symbols)}, {MemoryParams("b", _keptMaps, symbols)}, there: [Ref]bool): bool;");
            }
        }

        /// <summary>
        /// A function of the state whose value names no object (two calls of one that gives an object may give two), of
        /// arguments that are objects or name none.
        /// </summary>
        private bool KeepsValue(HProcedure p)
        {
            var m = p.Source.Method;
            static bool Scalar(ITypeSymbol t) => IsIntegral(t) || IsString(t) || t.SpecialType == SpecialType.System_Boolean || t.TypeKind == TypeKind.Enum;
            return KernelTypes.WholeStateFunction?.Invoke(m) == true && OwnArrays(m) == null && Scalar(m.ReturnType) &&
                m.Parameters.All(x => x.RefKind == RefKind.None && (Scalar(x.Type) || HasInstances(x.Type))) && (m.IsStatic || HasInstances(m.ContainingType));
        }

        private void KeptValue(HProcedure p, string name, List<string> fields, IEnumerable<ISymbol> symbols)
        {
            var m = p.Source.Method;
            if (_keptMaps == null || !KeepsValue(p))
            {
                return;
            }
            string Given(string pre) => string.Join(", ", ElementTypes.Select(t => pre + ElementMap(t)).Concat(Variables(_keptMaps).Select(x => pre + x)));
            var kept = $"{KeptBetween}({Given("a")}, {Given("b")}, there)";
            var library = Variables(fields).Where(IsLibraryState).ToList();
            var states = string.Join("", library.Select(x => $", h{x}: {MapType(x, symbols)}"));
            string App(string pre) => FunctionApp(pre, name, fields, m, library: "h");
            // (the static fields are no object's: as they were too, where it may read one)
            var statics = symbols.Where(f => f.IsStatic && (ReadsOutsideObjects(m) || KernelTypes.ReadsStatics(m))).Select(FieldMap).Distinct().Select(x => $"{RowAt(x, "null", "a")} == {RowAt(x, "null", "b")}");
            var there = statics.Concat(m.IsStatic ? new string[0] : new[] { "there[this]" }).Concat(m.Parameters.Where(x => HasInstances(x.Type)).Select(x => $"({Local(x)} == null || there[{Local(x)}])"));
            Line($"axiom (forall ly: LayerType, {MemoryParams("a", _keptMaps, symbols)}, {MemoryParams("b", _keptMaps, symbols)}{states}, there: [Ref]bool{(m.IsStatic ? "" : ", this: Ref")}{string.Join("", m.Parameters.Select(x => $", {Local(x)}: {TypeOf(x.Type)}"))} :: " +
                 $"{{ {kept}, {App("b")} }} {string.Join(" && ", there.Prepend(kept))} ==> {App("a")} == {App("b")});");
            if (library.Count > 0 && !ReadsOutsideObjects(m))
            {
                Line($"axiom (forall ly: LayerType, {MemoryParams("a", _keptMaps, symbols)}{states}{(m.IsStatic ? "" : ", this: Ref")}{string.Join("", m.Parameters.Select(x => $", {Local(x)}: {TypeOf(x.Type)}"))} :: " +
                     $"{{ {App("a")} }} {App("a")} == {FunctionApp("a", name, fields, m, library: AnyState)});");
            }
        }

        /// <summary>A header's: where its frame rules keep every map it writes at every object that was there (but the one a constructor makes).</summary>
        private void KeepsWhatWasThere(HProcedure p, ISet<string> modifies, HashSet<string> kept)
        {
            // (each map by its name in the header: a field by its own, though all are in the heap, which the functions take whole)
            var written = _keptMaps == null ? null : modifies.Where(x => (InHeap(x) || x == HeapVar || IsElementMap(x) || _keptMaps.Contains(x)) && !IsLibraryState(x)).ToList();
            if (written == null || written.Count == 0 || !written.All(x => kept.Contains(x) || StaticField(x)))
            {
                return;
            }
            Framing($"  free ensures {Kept(x => $"old({x})", x => x, $"old($Alloc){(p.Source.IsCtor ? "[this := false]" : "")}")};");
        }

        /// <summary>$kept between two states, each given by its maps.</summary>
        private string Kept(Func<string, string> before, Func<string, string> after, string there)
        {
            var maps = ElementTypes.Select(ElementMap).Concat(Variables(_keptMaps)).ToList();
            return $"{KeptBetween}({string.Join(", ", maps.Select(before).Concat(maps.Select(after)))}, {there})";
        }

        private static bool StaticField(string map) => MapOf(map) is { Kind: MapKind.Field, Field.IsStatic: true };

        private string FunctionApp(string pre, string name, List<string> fields, IMethodSymbol m, string library = null) => $"{name}(ly, {string.Join(", ", ElementTypes.Select(t => pre + ElementMap(t)))}{string.Join("", Variables(fields).Select(x => ", " + (library != null && IsLibraryState(x) ? library : pre) + x))}{(m.IsStatic ? "" : ", this")}{string.Join("", m.Parameters.Select(x => ", " + Local(x)))})";

        private string MemoryParams(string pre, List<string> fields, IEnumerable<ISymbol> symbols) => string.Join(", ", ElementTypes.Select(t => $"{pre}{ElementMap(t)}: [Ref][int]{ElementValue(t)}"))
                                + string.Join("", Variables(fields).Select(x => $", {pre}{x}: {MapType(x, symbols)}"));

        private string FunctionAt(string layer, string name, string memoryArgs, string args) => $"{name}({layer}{Sep(memoryArgs)}{args})";


        // ------------------------------------------------------------------ procedures

        /// <summary>A procedure: its header (what it modifies: <paramref name="modifies"/>, closed over calls), its locals, its blocks.</summary>
        /// <summary>The await of the procedure being printed (BoogieTranslator.AwaitMaps).</summary>
        private string _awaitSuffix = "";

        /// <summary>
        /// What a call of a procedure may change of a map, at the objects allocated before the call, as its header says
        /// (Procedure, below: the same three rules): nothing; this alone (a constructor's own object); the objects of
        /// its Spec.Modifies frame, a set over its parameters. Not known: anything.
        /// </summary>
        public (bool known, MExpr frame, bool self) ChangedBy(HProcedure p, string map, ISet<string> modifies, ISet<string> anyWrites)
        {
            if (!modifies.Contains(map))
            {
                return (true, null, false);
            }
            if (OwnedMaps.Contains(map))
            {
                return (false, null, false);
            }
            if (IsElementMap(map) && WritesNoArray(p))
            {
                return (true, null, false);
            }
            if (IsObjectMap(map) && !anyWrites.Contains(map))
            {
                return (true, null, p.Source.IsCtor);
            }
            // (a frame is of objects a contract can name: it says nothing of the variables its callers' lambdas share)
            if (Closures.IsCell(map))
            {
                return (false, null, false);
            }
            // (what a context outside the frame tracks may change too: an entity in the frame is modified there)
            if (map is TrackerState or TrackerUnsaved)
            {
                return (false, null, false);
            }
            if (UnaskedOf(p, map))
            {
                return (false, null, false);
            }
            return p.Frame != null && IsObjectState(map) ? (true, p.Frame, false) : (false, null, false);
        }

        /// <summary>
        /// A map a frame says nothing of: what an operation of EF's writes (the tracker, the columns the database gives),
        /// which is held to no frame, of a method that may run one: its body does, or isn't seen, as where an override may
        /// answer the call.
        /// </summary>
        private static bool UnaskedOf(HProcedure p, string map) =>
            Lowering.WrittenByEf(map) && (p.Source.FrameIsDefault || !Lowering.OnlyWritesColumns(p.Source.Method));

        /// <summary>
        /// A method that writes only arrays it makes, as CsVerify's effects analysis finds: every other is as it was. One
        /// with a frame says so by its frame; a library member's stub, whose frame names no array, by both (its frame
        /// alone wouldn't tell a library's object from an array).
        /// </summary>
        private static bool WritesNoArray(HProcedure p) =>
            (!p.Source.Abstract || p.Source.Opaque) && (p.Frame == null || p.Source.Abstract && p.Source.Method.DeclaringSyntaxReferences.Length == 0) &&
            KernelTypes.MayWriteHeap != null && !KernelTypes.MayWriteHeap(p.Source.Method);

        /// <summary>The procedure being printed speaks of delegates (HeldOfMemory is said in it).</summary>
        private bool _ofDelegates;

        /// <summary>
        /// What a loop's body writes of the heap: the fields its statements write, and the procedures it calls, each of
        /// which writes what its header says (the heap's fields among what it modifies; all, of one not known). Boogie
        /// forgets a variable a loop assigns at the loop's head, and the heap is one variable: Dafny's loop frame says
        /// there that the fields the body doesn't write are as they were when the loop was entered.
        /// </summary>
        private sealed class LoopWrites
        {
            public int Head;
            public HashSet<int> Blocks;
            public readonly HashSet<string> Fields = new HashSet<string>(StringComparer.Ordinal);
            public readonly HashSet<string> Calls = new HashSet<string>(StringComparer.Ordinal);
            public bool Any;
        }

        private List<LoopWrites> _loops = new List<LoopWrites>(), _openLoops = new List<LoopWrites>();
        /// <summary>The loop frames' lines, written once every procedure's header is (Text).</summary>
        private readonly List<(int line, LoopWrites loop, string before)> _loopFrames = new List<(int, LoopWrites, string)>();
        /// <summary>The heap's fields each procedure may write, by its name (one not here: any).</summary>
        private readonly Dictionary<string, HashSet<string>> _heapWritesOf = new Dictionary<string, HashSet<string>>(StringComparer.Ordinal);

        private void HeapWrites(string procedure, IEnumerable<string> modifies) =>
            _heapWritesOf[procedure] = new HashSet<string>(modifies.Where(InHeap), StringComparer.Ordinal);

        /// <summary>The procedure being printed, and each write of the heap in a body: the field written, or the procedure called.</summary>
        private string _procedure;
        private readonly List<(int line, string procedure, string field, string callee)> _bodyWrites = new List<(int, string, string, string)>();
        /// <summary>The fields in the heap the function being printed is of (null: no function, or one of the whole heap), and what it read of others.</summary>
        private HashSet<string> _functionOf;
        private readonly List<(int line, string message)> _functionReads = new List<(int, string)>();

        /// <summary>
        /// What Boogie checked of a map for each field, and can't of the heap, one variable: that a body writes only
        /// the fields its header says it may (itself, and by what it calls), which the header's frame is said of;
        /// and that a function reads only the fields it is of, which its frame axiom is said of. Each at its line, as
        /// a type error is: the method is left out, not verified.
        /// </summary>
        public List<(int line, string message)> HeapErrors
        {
            get
            {
                var errors = new List<(int, string)>(_functionReads);
                // (a callee's fields against a caller's: once for the two, however many calls)
                var within = new Dictionary<(string, string), bool>();
                foreach (var (line, procedure, written, callee) in _bodyWrites)
                {
                    if (!_heapWritesOf.TryGetValue(procedure, out var own))
                    {
                        continue;
                    }
                    if (written != null && !own.Contains(written))
                    {
                        errors.Add((line, $"{procedure} writes {written}, which its header doesn't say it modifies"));
                    }
                    if (callee == null)
                    {
                        continue;
                    }
                    if (!within.TryGetValue((procedure, callee), out var allowed))
                    {
                        within[(procedure, callee)] = allowed = _heapWritesOf.TryGetValue(callee, out var theirs) ? theirs.IsSubsetOf(own) : own.Count == _heapFields.Count;
                    }
                    if (!allowed)
                    {
                        errors.Add((line, $"{procedure} calls {callee}, which may write fields its header doesn't say it modifies"));
                    }
                }
                return errors;
            }
        }

        /// <summary>The line being written calls this procedure.</summary>
        private void Calls(string callee)
        {
            _uses?.Calls.Add(callee);
            _openLoops.ForEach(l => l.Calls.Add(callee));
            if (_procedure != null)
            {
                _bodyWrites.Add((_line, _procedure, null, callee));
            }
        }

        /// <summary>The line being written, a function's axiom, reads this field of the heap it is given.</summary>
        private void ReadsInFunction(IEnumerable<string> fields)
        {
            if (_functionOf != null && fields.FirstOrDefault(f => f == HeapVar || InHeap(f) && !_functionOf.Contains(f)) is string other)
            {
                _functionReads.Add((_line, $"a function reads {other}, a field it isn't of"));
            }
        }

        /// <summary>The line being written writes this field in the heap (null: the heap, whole).</summary>
        private void Writes(string field)
        {
            if (_procedure != null && field != null)
            {
                _bodyWrites.Add((_line, _procedure, field, null));
            }
            foreach (var l in _openLoops)
            {
                if (field == null)
                {
                    l.Any = true;
                } else
                {
                    l.Fields.Add(field);
                }
            }
        }

        /// <summary>The fields in the heap that a loop's body doesn't write are, at its head, what they were in the heap kept on its entry; and the heap follows that one.</summary>
        private string LoopFrame(LoopWrites loop, string before)
        {
            var succ = $"    assume $HeapSucc({before}, $Heap);";
            if (loop.Any || loop.Calls.Any(c => !_heapWritesOf.ContainsKey(c)))
            {
                return succ;
            }
            var written = loop.Fields.Concat(loop.Calls.SelectMany(c => _heapWritesOf[c]));
            return FieldsKept(written, null, before, complement: true) is string kept ? $"    assume {kept} && $HeapSucc({before}, $Heap);" : succ;
        }

        /// <summary>The variables of the procedure being printed that hold objects: this, its parameters, its locals.</summary>
        private List<string> _references = new List<string>();

        /// <summary>A procedure, its specifications and its body; its header alone, where another has its body.</summary>
        public void Procedure(HProcedure p, ISet<string> modifies, ISet<string> anyWrites, List<string> functionFields, bool header = false)
        {
            var contract = _literals = new HashSet<string>(StringComparer.Ordinal);
            _calls = new HashSet<string>(StringComparer.Ordinal);
            _literalsOf[p.Source.Name] = (contract, new HashSet<string>(StringComparer.Ordinal), _calls);
            try
            {
                Print(p, modifies, anyWrites, functionFields, header);
            }
            finally
            {
                _literals = null;
                _calls = null;
                _loops = new List<LoopWrites>();
                _openLoops = new List<LoopWrites>();
                Ends();
            }
        }

        private void Print(HProcedure p, ISet<string> modifies, ISet<string> anyWrites, List<string> functionFields, bool header)
        {
            // (a field only its object's construction writes: no other code writes it, whatever that code's frame is)
            if (!p.Source.IsCtor && p.Source.Method is not { MethodKind: MethodKind.Constructor } and not { IsInitOnly: true })
            {
                anyWrites = new HashSet<string>(anyWrites.Where(x => !_fixedMaps.Contains(x)), System.StringComparer.Ordinal);
            }
            var m = p.Source.Method;
            _ofDelegates = p.Source.DelegateKeys.Count > 0;
            _references = (m.IsStatic || TypeOf(m.ContainingType) != "Ref" ? new string[0] : new[] { "this" })
                .Concat(m.Parameters.Where(x => x.RefKind == RefKind.None && TypeOf(x.Type) == "Ref").Select(Local))
                .Concat(p.Source.Locals.Where(l => l.Raw == null ? l.Type != null && TypeOf(l.Type) == "Ref" : l.Raw == "Ref").Select(l => l.Name))
                .Distinct().ToList();
            _awaitSuffix = p.Source.AwaitSuffix;
            var ins = m.Parameters.Where(x => x.RefKind == RefKind.Ref).Select(Local).ToHashSet();
            if (p.Source.StructRefThis)
            {
                ins.Add("this");
            }
            var cx = new Context { Ins = ins };
            var atEntry = new Context
            {
                Ins = ins,
                AtEntry = true,
            };
            _typeInputs = p.Source.TypeInputs;
            // (a ref parameter comes in as p$x$in and goes out as p$x; an out one only goes out; a struct's this that its
            // method writes, too)
            var ps = string.Join(", ", (p.Source.HasThis ? new[] { p.Source.StructRefThis ? "this$in: Ref" : "this: Ref" } : new string[0])
                .Concat(m.Parameters.Where(x => x.RefKind != RefKind.Out).Select(x => $"{Local(x)}{(x.RefKind == RefKind.Ref ? "$in" : "")}: {TypeOf(x.Type)}"))
                // (what a lambda or a local function captures: inputs of its own)
                .Concat(p.Source.Captured.Select(c => $"{c.input}: {TypeOf(c.type)}"))
                .Concat(p.Source.TypeInputs.Select(t => $"{Lowering.TypeInput(t)}: Ty")));
            var outs = (p.Source.ListCtor ? new[] { "result: Ref" } : p.Source.StructThis && !p.Source.StructRefThis ? new[] { "this: Ref" } : Returns(m) == null ? new string[0] : new[] { $"result: {TypeOf(Returns(m))}" })
                .Concat(p.Source.StructRefThis ? new[] { "this: Ref" } : new string[0])
                .Concat(m.Parameters.Where(x => x.RefKind is RefKind.Ref or RefKind.Out).Select(x => $"{Local(x)}: {TypeOf(x.Type)}")).ToList();
            var ret = outs.Count == 0 ? "" : $" returns ({string.Join(", ", outs)})";
            // (an abstract member's: a declaration, its specifications after it, no body)
            var inlined = !header && !p.Source.Abstract && CheckedWhereApplied(m) ? "{:inline 1} {:verify false} " : "";
            Starts(p.Source.Name, inlined.Length > 0);
            Line($"procedure {inlined}{p.Source.Name}({ps}){ret}{(header || p.Source.Abstract ? ";" : "")}", Undecided(p));
            if (modifies.Count > 0)
            {
                Line($"  modifies {string.Join(", ", Heap.Globals.Where(modifies.Contains).Concat(Variables(modifies.Where(IsObjectMap).OrderBy(x => x, System.StringComparer.Ordinal))))};");
            }
            HeapWrites(p.Source.Name, modifies);
            // (what stays of a map, at the objects that meet a guard: a field's in the heap, of all such fields at once)
            void Kept(IEnumerable<string> maps, string guard, bool framing = false)
            {
                var all = maps.OrderBy(x => x, System.StringComparer.Ordinal).ToList();
                foreach (var map in all.Where(x => !InHeap(x)))
                {
                    var line = $"  free ensures (forall o: Ref :: {{ {map}[o] }} {guard} ==> {map}[o] == old({map}[o]));";
                    if (framing)
                    {
                        Framing(line);
                    } else
                    {
                        Line(line);
                    }
                }
                if (FieldsKept(all, guard, "old($Heap)") is string kept)
                {
                    if (framing)
                    {
                        Framing($"  free ensures {kept};");
                    } else
                    {
                        Line($"  free ensures {kept};");
                    }
                }
                // (Dafny's object granularity: where that is every field it writes, such an object's fields are all as they were)
                var these = new HashSet<string>(all, System.StringComparer.Ordinal);
                if (modifies.Where(InHeap).All(these.Contains) && modifies.Any(InHeap))
                {
                    var whole = $"  free ensures (forall o: Ref :: {{ $fields($Heap, o) }} {guard} ==> $fields($Heap, o) == $fields(old($Heap), o));";
                    if (framing)
                    {
                        Framing(whole);
                    } else
                    {
                        Line(whole);
                    }
                }
            }
            // (Dafny's: the heap follows the one it was called in; and the fields it writes nowhere are as they were)
            if (modifies.Any(InHeap))
            {
                Framing("  free ensures $HeapSucc(old($Heap), $Heap);");
            }
            if (modifies.Contains("$Alloc"))
            {
                Line("  free ensures (forall r: Ref :: old($Alloc[r]) ==> $Alloc[r]);");
            }
            if (TrackedThere && modifies.Contains(TrackerState))
            {
                WhereRead(TrackerState, $"  free ensures {GoodTracker};");
            }
            // (and what a collection or an array it wrote holds is allocated: a heap is well formed, as a field's is)
            foreach (var held in p.Source.DelegateKeys.Count > 0 ? Enumerable.Empty<HeapMap>() : _stateMaps.Where(x => x.HeldKey != null && modifies.Contains(x.Name)))
            {
                _applied.Add(HeldOf(held));
                WhereRead(held.Name, $"  free ensures {HeldOf(held)}({held.Name}, $Alloc);");
            }
            if (KernelTypes.Trees && RefFieldsOf(p).Any(f => SpecSymbols.IsOwnsField(f) && (modifies.Contains(FieldMap(f)) || modifies.Contains("$root"))))
            {
                Line($"  free ensures {HeapTrees}($Heap, $Alloc, $root);");
            }
            // (the maps some rule below keeps at every object that was there)
            var keptThere = new HashSet<string>(modifies.Where(x => IsObjectMap(x) && !Closures.IsCell(x) && !IsLibraryState(x) && !anyWrites.Contains(x) && !OwnedMaps.Contains(x)), StringComparer.Ordinal);
            // (a method that writes only arrays it makes (the Engine's MayWriteHeap): every other array as it was)
            if (WritesNoArray(p))
            {
                keptThere.UnionWith(modifies.Where(IsElementMap));
                foreach (var map in modifies.Where(IsElementMap).OrderBy(x => x, System.StringComparer.Ordinal))
                {
                    Line($"  free ensures (forall o: Ref :: {{ {map}[o] }} old($Alloc[o]) ==> {map}[o] == old({map}[o]));");
                }
            }
            // (a field written only at this object, in its constructor, or at objects allocated since: the same at every other)
            Kept(modifies.Where(x => IsObjectMap(x) && !anyWrites.Contains(x) && !OwnedMaps.Contains(x)), $"{(p.Source.IsCtor ? "o != this && " : "")}old($Alloc[o])");
            // (an [Owned] object's field: written only where its view is, which the procedure holds only for this, the
            // views it gets, and the objects it makes)
            var views = (p.Source.ThisIsView ? new[] { "this" } : new string[0])
                .Concat(m.Parameters.Where(HoldsView).Select(x => Local(x) + (x.RefKind == RefKind.Ref ? "$in" : "")))
                // (and the views in the packages it gets)
                .Concat(m.Parameters.Where(x => IsPackage(x.Type) && x.RefKind is RefKind.None or RefKind.Ref)
                    .SelectMany(x => PackageViews(x.Type).Select(f => $"{FieldFunction(f)}({Local(x)}{(x.RefKind == RefKind.Ref ? "$in" : "")})"))).ToList();
            // (and those its precondition gives it permission to. Through a predicate, any: its callers know what they kept)
            var given = p.Source.Requires.SelectMany(r => r.Expr.Atoms()).ToList();
            views.AddRange(given.Select(x => x is KAcc a ? a.Obj : x is KFieldAcc f ? f.Obj : null).Where(x => x != null).Select(x => E(Old(MathTerms.Math(x)), cx)).Distinct());
            if (!given.OfType<KInst>().Any())
            {
                Kept(modifies.Where(OwnedMaps.Contains), $"old($Alloc[o]){OutsideViews("o", views, p)}");
                if (OutsideViews("o", views, p).Length == 0)
                {
                    keptThere.UnionWith(modifies.Where(OwnedMaps.Contains));
                }
            }
            if (KernelTypes.Trees && modifies.Contains("$root") && !given.OfType<KInst>().Any())
            {
                Line($"  free ensures (forall o: Ref :: {{ $root[o] }} old($Alloc[o]){OutsideViews("o", views, p)} ==> $root[o] == old($root[o]));");
            }
            // (what contexts track: a method that runs no operation of EF's changes it only by writing entities'
            // columns, so every entry is as it was, or an unchanged entity's (1) is modified (3) now: an entity of its
            // frame, where it has one. And a context's changes to save stay to save)
            bool onlyColumns = modifies.Contains(TrackerState) && !p.Source.Abstract && Lowering.OnlyWritesColumns(m);
            if (onlyColumns)
            {
                if (p.Frame == null)
                {
                    Line($"  free ensures (forall c: Ref, o: Ref :: {{ {TrackerState}[c][o] }} {TrackerState}[c][o] == old({TrackerState}[c][o]) || (old({TrackerState}[c][o]) == 1 && {TrackerState}[c][o] == 3));");
                }
                if (modifies.Contains(TrackerUnsaved))
                {
                    Line($"  free ensures (forall c: Ref :: {{ {TrackerUnsaved}[c] }} old({TrackerUnsaved}[c]) ==> {TrackerUnsaved}[c]);");
                }
            }
            // (Spec.Modifies: every field and cell of an object allocated before, and not in the frame then, is as it was)
            if (p.Frame != null)
            {
                var w = E(Old(p.Frame), cx);
                if (onlyColumns)
                {
                    Framing($"  free ensures (forall c: Ref, o: Ref :: {{ {TrackerState}[c][o] }} {TrackerState}[c][o] == old({TrackerState}[c][o]) || ({w}[o] && old({TrackerState}[c][o]) == 1 && {TrackerState}[c][o] == 3));");
                }
                foreach (var (field, unset) in p.Source.GeneratedColumns.Where(x => modifies.Contains(x.field) && UnaskedOf(p, x.field)))
                {
                    Framing($"  free ensures (forall o$: Ref :: {{ {(InHeap(field) ? $"read($Heap, o$, {field})" : field + "[o$]")} }} old($Alloc[o$]) && !{w}[o$] && !{E(Old(MathTerms.Math(unset)), cx)} ==> {RowAt(field, "o$")} == old({RowAt(field, "o$")}));");
                }
                var framed = new List<string>();
                foreach (var map in modifies.Where(x => IsObjectMap(x) && !OwnedMaps.Contains(x)).OrderBy(x => x, System.StringComparer.Ordinal))
                {
                    // (what a context tracks is the context's, but for the entities whose columns are written: an entity
                    // in the frame that a context outside it had unchanged (1) may be modified (3) now, with changes to save)
                    if (onlyColumns && map is TrackerState or TrackerUnsaved)
                    {
                        continue;
                    }
                    // (no frame is of what a library keeps in its objects)
                    if (Closures.IsCell(map) || IsLibraryState(map) || UnaskedOf(p, map))
                    {
                        continue;
                    }
                    if (map == TrackerState)
                    {
                        Framing($"  free ensures (forall c: Ref, o: Ref :: {{ {map}[c][o] }} old($Alloc[c]) && !{w}[c] ==> {map}[c][o] == old({map}[c][o]) || ({w}[o] && old({map}[c][o]) == 1 && {map}[c][o] == 3));");
                        continue;
                    }
                    if (map == TrackerUnsaved)
                    {
                        Framing($"  free ensures (forall o: Ref :: {{ {map}[o] }} old($Alloc[o]) && !{w}[o] ==> {map}[o] || !old({map}[o]));");
                        continue;
                    }
                    framed.Add(map);
                }
                Kept(framed, $"old($Alloc[o]) && !{w}[o]", framing: true);
                if (p.Frame is MLit { IsNoObjects: true })
                {
                    keptThere.UnionWith(framed.Concat(modifies.Where(IsElementMap)));
                }
                foreach (var map in modifies.Where(IsElementMap).OrderBy(x => x, System.StringComparer.Ordinal))
                {
                    Framing($"  free ensures (forall a: Ref, i: int :: {{ {map}[a][i] }} old($Alloc[a]) && !{w}[a] ==> {map}[a][i] == old({map}[a][i]));");
                }
                // (the frame is written in those lines only)
                NotRead();
            }
            // (and the fields it writes nowhere, or by no rule above, are as they were)
            if (modifies.Any(InHeap) && ElseKept(modifies) is string unwritten)
            {
                Framing($"  free ensures {unwritten};");
            }
            KeepsWhatWasThere(p, modifies, keptThere);
            Line($"  free ensures {InRangeOfMemory};");
            StepsKept(modifies, true);
            Given(p, atEntry);
            if (p.Source.DelegateKeys.Count > 0)
            {
                WhereRead(Stateful, $"  free requires $named({State});");
            }
            // (a primary constructor: what its members read of its parameters)
            foreach (var x in p.Source.IsCtor ? p.Source.PrimaryParameters.OrderBy(x => x.Ordinal) : Enumerable.Empty<IParameterSymbol>())
            {
                Line($"  free ensures {PrimaryFunction(x)}(this) == {Local(x)};");
            }
            if (p.Source.StructRefThis)
            {
                foreach (var fact in ValueFacts("this", m.ContainingType, null, cx))
                {
                    Line($"  free ensures {fact};");
                }
            }
            foreach (var x in m.Parameters.Where(x => x.RefKind is RefKind.Ref or RefKind.Out))
            {
                foreach (var fact in Ranges(new MVar(Local(x)), x.Type, cx))
                {
                    Line($"  free ensures {fact};");
                }
                if (IsRef(x.Type))
                {
                    Line($"  free ensures {Local(x)} == null || $Alloc[{Local(x)}];");
                }
                if (Kind(x.Type) is string kind)
                {
                    Line($"  free ensures {Local(x)} == null || {Apply(kind, Local(x))};");
                }
                // (a data value given back: one of its type's cases, a record's too, or null)
                if (IsData(x.Type))
                {
                    Line($"  free ensures {DataFacts(Local(x), x.Type, cx)};");
                }
                // (a library member's, as its nullability says: [MaybeNullWhen(b)] not null where it returns !b)
                if (m.DeclaringSyntaxReferences.Length == 0 && !IsNullable(x.Type))
                {
                    // (a struct's fields: where the type parameter it is for is said not to be null)
                    if (MathTypes.SaysNotNull(x.Type) && !x.OriginalDefinition.GetAttributes().Any(a => a.AttributeClass?.Name is "MaybeNullAttribute"))
                    {
                        var held = E(MathTypes.NoNulls(new MVar(Local(x)), x.Type), cx);
                        var when = x.OriginalDefinition.GetAttributes().FirstOrDefault(a => a.AttributeClass?.Name == "MaybeNullWhenAttribute")?.ConstructorArguments.FirstOrDefault().Value as bool?;
                        Line($"  free ensures {(when == null ? "" : when == true ? "!result ==> " : "result ==> ")}{held};");
                    }
                }
                else if (m.DeclaringSyntaxReferences.Length == 0)
                {
                    if (StaticChecks.IsNonNullable(x))
                    {
                        Line($"  free ensures {Local(x)} != null;");
                    }
                    else if (StaticChecks.NotNullWhen(x) is bool when && m.ReturnType.SpecialType == SpecialType.System_Boolean)
                    {
                        Line($"  free ensures {(when ? "result" : "!result")} ==> {Local(x)} != null;");
                    }
                }
                else if (MathTypes.SaysNotNull(x.Type))
                {
                    Line($"  free ensures {E(MathTypes.NoNulls(new MVar(Local(x)), x.Type), cx)};");
                }
            }
            // (one that speaks of snapshots of predicate instances, the procedure's own state, is checked and assumed in its body)
            foreach (var r in p.Requires)
            {
                Line($"  {(p.Source.FreeRequires ? "free requires" : "requires")} {(Snapshots(r.Expr) ? "true" : E(r.Expr, atEntry))};", p.Source.FreeRequires ? null : r.Check);
            }
            // (checked at each return, where it is reported: Boogie would report one return path of each)
            // (one of a parameter the body assigns is of its value at return, which callers don't see: they get none)
            foreach (var e in p.Ensures)
            {
                Line($"  free ensures {(Snapshots(e.Expr) || MentionsAny(e.Expr, p.Source.AssignedParams.Keys) ? "true" : E(e.Expr, cx))};");
            }
            if (Returns(m) != null && !p.Source.Ghost && MathTypes.Within(new MVar("result"), Returns(m)) is MExpr within)
            {
                Line($"  free ensures {E(within, cx)};");
            }
            if (Returns(m) != null && !p.Source.Ghost && StaticType(new MVar("result"), Returns(m)) is MExpr instance)
            {
                Line($"  free ensures {E(instance, cx)};");
            }
            // (a struct's or a tuple's parts: each of its type, within its range, a data value one of its cases)
            if (Returns(m) is ITypeSymbol rt && (IsStruct(rt) || IsTuple(rt) || IsNullableStruct(rt)) && !p.Source.Ghost)
            {
                foreach (var (part, pt) in MathTypes.Parts(new MVar("result"), rt).Where(x => IsData(x.type) || MathTypes.Within(x.part, x.type) != null))
                {
                    Line($"  free ensures {ByTag(MathTypes.OfType(part, pt), cx)};");
                }
            }
            if (functionFields != null)
            {
                Line($"  free ensures result == {E(new MFnApp
                {
                    Callee = m,
                    Function = FunctionName(m),
                    Layer = FuelOf(m),
                    Fields = functionFields,
                    Args = (p.Source.HasThis ? new[] { new MVar("this") } : new MExpr[0]).Concat(m.Parameters.Select(x => (MExpr)new MVar(Local(x)))).ToArray(),
                }, cx)};");
            }
            if (Returns(m) != null && IsRef(Returns(m)))
            {
                Line("  free ensures result == null || $Alloc[result];");
            }
            if (Returns(m) != null && KernelTypes.FreshGuids)
            {
                foreach (var there in GuidsThere(new KVar("result"), Returns(m)))
                {
                    Line($"  free ensures {E(MathTerms.Math(there), cx)};");
                }
            }
            if (Returns(m) != null && Kind(Returns(m)) is string made)
            {
                Line($"  free ensures result == null || {Apply(made, "result")};");
            }
            // (a list's constructor: a new list; a library struct's gives a value, which no other needn't be)
            if (p.Source.ListCtor && !m.ContainingType.IsValueType)
            {
                Line("  free ensures result != null && !old($Alloc[result]) && $Alloc[result];");
                if (Kind(m.ContainingType) is string built)
                {
                    Line($"  free ensures {Apply(built, "result")};");
                }
            }
            if (MathTypes.SaysNotNull(Returns(m)))
            {
                Line($"  free ensures {E(MathTypes.NoNulls(new MVar("result"), Returns(m)), cx)};");
            }
            if (Checks.StructBuilt(p.Source))
            {
                Line($"  free ensures {E(MathTypes.NoNulls(new MVar("this"), m.ContainingType), cx)};");
            }
            if (Returns(m) != null && IsData(Returns(m)))
            {
                Line($"  free ensures {DataFacts("result", Returns(m), cx)};");
            }
            // (a constructor has set the fields that may not be null: it asserts so at each return)
            if (p.Source.IsCtor)
            {
                foreach (var f in InstanceFields(m.ContainingType).Where(f => MathTypes.SaysNotNull(FieldType(f)) &&
                                                                         (!Checks.IsRequired(f) || m.GetAttributes().Any(a => a.AttributeClass?.Name == "SetsRequiredMembersAttribute"))))
                {
                    Names(FieldMap(f));
                    Line($"  free ensures {E(MathTypes.NoNulls(Sel(FieldMap(f), new MVar("this")), FieldType(f)), cx)};");
                }
            }
            if (header || p.Source.Abstract)
            {
                return;
            }
            Body();
            _literals = _literalsOf[p.Source.Name].body;
            // (the heap as it was before a statement that writes a field of every object)
            Line("  var $hv: Heap;");
            if (_keptMaps != null && p.Blocks.Any(b => b.Stmts.Any(s => s is HAllocation)))
            {
                Line("  var $heapWas: Heap;");
                Line("  var $allocWas: [Ref]bool;");
            }
            _loops = p.Source.LoopBodies.Select(l => new LoopWrites { Head = l.Key, Blocks = l.Value }).ToList();
            if (p.Source.UsesPerm)
            {
                Line("  var perm: [Ref]bool;");
                Line("  var pk: [Ref]int;");
                Line("  var pkg: [Ref]bool;");
                Line("  var pinst: [Inst]int;");
                Line("  var owner: [Ref]Inst;");
                Line("  var psnap: [Inst]int;");
                Line("  var psnap$entry: [Inst]int;");
                if (p.Source.UsesFields)
                {
                    Line("  var fperm: [Ref][int]bool;");
                    Line("  var fowner: [Ref][int]Inst;");
                }
                if (p.Source.UsesCells)
                {
                    Line("  var cells: [Ref][int]real;");
                    Line("  var cowner: [Ref][int]Inst;");
                }
            }
            // (a variable of a type with a range is always within it, as a struct's parts are within theirs: where Boogie
            // havocs it, at a loop head, too. A variable of
            // the program's of a non-nullable reference type is never null: each write to it is checked, and it's read only
            // once written; one of data type holds a value of its type. Ghost code's are mathematical: what a temporary is
            // assumed to be made of, (n + 1, 0), may be past the range)
            _mapIndices = p.Source.Locals.Where(l => l.Indices != null).ToDictionary(l => l.Name, l => l.Indices);
            foreach (var l in p.Source.Locals)
            {
                // (a set with members of known kinds: stated where it has any, so that a proof with none has no quantifier of it)
                // (of each context, where it is a map of such sets)
                var member = l.Raw == "[Ref][Ref]bool" ? $"{l.Name}[c$w][o$w]" : $"{l.Name}[o$w]";
                var declared = l.Raw != null && l.Among is { Count: > 0 } ? $"  var {l.Name}: {l.Raw} where (forall {(l.Raw == "[Ref][Ref]bool" ? "c$w: Ref, " : "")}o$w: Ref :: {{ {member} }} {member} ==> {string.Join(" || ", l.Among.Select(f => Apply(f, "o$w")))})" :
                     l.Raw != null ? $"  var {l.Name}: {l.Raw}" :
                     l.Type != null && Ranges(new MVar(l.Name), l.Type, cx, instance: false, mathematical: IsGhostCode(p.Source.Method)).Concat(GuidsOf(l, cx)).ToList() is { Count: > 0 } ranges ? $"  var {l.Name}: {TypeOf(l.Type)} where {string.Join(" && ", ranges)}" :
                     l.Symbol is { } and not IParameterSymbol && (IsData(l.Type) || IsGhost(l.Type) && IsData(GhostOf(l.Type))) && _caseTags != null ? $"  var {l.Name}: Ref where {ByTag(MathTypes.OfType(new MVar(l.Name), l.Type), cx)}{(HasInvariants(l.Type) && p.Source.Valid.Contains(DataTypes.Def(l.Type)) ? $" && ({l.Name} == null || {ValidName(l.Type)}({l.Name}))" : "")}" :
                     l.Symbol is { } and not IParameterSymbol && IsNullable(l.Type) && NotNullable(l.Type) && TypeOf(l.Type) == "Ref" ? $"  var {l.Name}: Ref where {l.Name} != null" :
                     $"  var {l.Name}: {TypeOf(l.Type)}";
                // (and an instance of its static type, or null: with whichever of those it has)
                var typed = l.Raw == null && l.Type != null && StaticType(new MVar(l.Name), l.Type) is MExpr ofType ? E(ofType, cx) : null;
                // (and an object there is, or null, as a parameter, a result and what the heap holds are: known at a loop's head too)
                var there = l.Raw == null && l.Symbol is { } and not IParameterSymbol && IsRef(l.Type) ? $"({l.Name} == null || $Alloc[{l.Name}])" : null;
                var facts = string.Join(" && ", new[] { typed, there }.Where(f => f != null));
                Line(declared + (facts.Length == 0 ? "" : (declared.Contains(" where ") ? " && " : " where ") + facts) + ";");
            }
            foreach (var x in ins)
            {
                Line($"    {x} := {x}$in;");
            }
            LiteralsOf(p.Source.Name);
            // (a [Nonlinear] method's proof: a product of two variables and a quotient by one are what they are in it, and
            // the solver reasons about them itself)
            if (LinearArithmetic && SpecSymbols.HasAttribute(m, "NonlinearAttribute"))
            {
                _applied.UnionWith(new[] { "cs#mulU", "cs#divU", "cs#remU" });
                Line("    assume (forall a: int, b: int :: { cs#mulU(a, b) } cs#mulU(a, b) == a * b);");
                Line("    assume (forall a: int, b: int :: { cs#divU(a, b) } b != 0 ==> cs#divU(a, b) == cs#divI(a, b));");
                Line("    assume (forall a: int, b: int :: { cs#remU(a, b) } b != 0 ==> cs#remU(a, b) == cs#remI(a, b));");
            }
            foreach (var b in p.Blocks)
            {
                _openLoops = _loops.Where(l => l.Blocks.Contains(b.Ordinal)).ToList();
                Line($"  {b.Label}:");
                // (a block's leading assertions and assumptions are a loop's invariants where it is a head: kept whole there)
                // (elsewhere a check not assumed after is on a side branch: inline, a failing one would make what follows vacuous)
                int lead = !p.Source.LoopBodies.ContainsKey(b.Ordinal) || !b.Starts ? 0 : b.Stmts.TakeWhile(x => x is MAssert || x is MAssume || x is HLoopFrame || x is MAtomicSteps || x is HConfinedFrame || x is HFixedFrame || x is HOwnFrame).Count();
                for (int k = 0; k < b.Stmts.Count; k++)
                {
                    _leading = k < lead;
                    if (!_leading && Together(b.Stmts, k) is { Count: > 1 } together)
                    {
                        var last = b.Stmts.IndexOf(together[^1], k);
                        foreach (var between in b.Stmts.Skip(k).Take(last - k + 1).Where(x => !together.Contains(x)))
                        {
                            Statement(between, cx);
                        }
                        AssignFields(together, cx);
                        k = last;
                        continue;
                    }
                    Statement(b.Stmts[k], cx);
                }
                _leading = false;
                switch (b.Jump)
                {
                    case KGoto g:
                        Line($"    goto {string.Join(", ", g.Targets)};");
                        break;
                    case KReturn _:
                        Line("    return;");
                        break;
                    default:
                        Line("    assume false;");
                        Line("    return;");
                        break;
                }
            }
            Line("}");
            // the preconditions well-defined: a procedure of their own, which doesn't assume them (as Dafny's
            // well-formedness checks are), each under those before it
            if (p.Entry.Any(s => s is MAssert))
            {
                _literals = new HashSet<string>(StringComparer.Ordinal);
                _literalsOf[p.Source.Name + "$wf"] = (_literals, _literals, _calls = new HashSet<string>(StringComparer.Ordinal));
                Starts(p.Source.Name + "$wf");
                HeapWrites(p.Source.Name + "$wf", new string[0]);
                Line($"procedure {p.Source.Name}$wf({ps})", Undecided(p));
                Given(p, atEntry);
                Body();
                if (p.Source.UsesPerm)
                {
                    Line("  var psnap: [Inst]int;");
                }
                LiteralsOf(p.Source.Name + "$wf");
                foreach (var s in p.Entry)
                {
                    Statement(s, atEntry);
                }
                Line("}");
            }
        }

        /// <summary>Can a method's preconditions hold, those written and its guards'? A procedure that proves they can't, where they can't.</summary>
        public void Contradiction(HProcedure p)
        {
            var name = p.Source.Name + "$guards";
            _typeInputs = p.Source.TypeInputs;
            var m = p.Source.Method;
            var atEntry = new Context
            {
                Ins = m.Parameters.Where(x => x.RefKind == RefKind.Ref).Select(Local).ToHashSet(),
                AtEntry = true,
            };
            _literals = new HashSet<string>(StringComparer.Ordinal);
            _literalsOf[name] = (_literals, _literals, _calls = new HashSet<string>(StringComparer.Ordinal));
            Starts(name);
            HeapWrites(name, new string[0]);
            var ps = (p.Source.HasThis ? new[] { p.Source.StructRefThis ? "this$in: Ref" : "this: Ref" } : new string[0])
                .Concat(m.Parameters.Where(x => x.RefKind != RefKind.Out).Select(x => $"{Local(x)}{(x.RefKind == RefKind.Ref ? "$in" : "")}: {TypeOf(x.Type)}"))
                .Concat(p.Source.Captured.Select(c => $"{c.input}: {TypeOf(c.type)}"))
                .Concat(p.Source.TypeInputs.Select(t => $"{Lowering.TypeInput(t)}: Ty"));
            Line($"procedure {name}({string.Join(", ", ps)})");
            Given(p, atEntry);
            foreach (var r in p.Requires.Where(r => !Snapshots(r.Expr)))
            {
                Line($"  free requires {E(r.Expr, atEntry)};");
            }
            Body();
            LiteralsOf(name);
            Line("  assert false;");
            Line("}");
            _literals = null;
            _calls = null;
            Ends();
        }

        // (with ownership trees: the views' whole trees, and their roots)
        // (a constructor's own object is a tree of its own, its root not set yet)
        private string OutsideViews(string o, List<string> views, HProcedure p) => KernelTypes.Trees
            ? string.Concat(views.Select(v => p.Source.IsCtor && v == "this" ? $" && {o} != this" : $" && old($root[{o}]) != old($root[{v}])"))
            : string.Concat(views.Select(v => $" && {o} != {v}"));

        private static Check Undecided(HProcedure p) => new Check
        {
            Id = BoogieTranslator.Undecided,
            Method = p.Source.Result,
            Message = "Boogie couldn't decide it",
            Span = (p.Source.Method.Locations.FirstOrDefault() ?? Location.None).GetLineSpan(),
        };

        /// <summary>What a procedure is given, free: memory in range, this, a new object's defaults, its parameters' ranges and allocation.</summary>
        private static bool MentionsAny(MExpr e, IEnumerable<string> names) => names.Any() && e switch
        {
            MOp { Op: "old" } => false,
            MLit or MBound => false,
            MVar v => names.Contains(v.Name),
            MOp op => op.Args.Any(a => MentionsAny(a, names)),
            MQuant q => (q.Range != null && MentionsAny(q.Range, names)) || MentionsAny(q.Body, names),
            MMapLambda l => MentionsAny(l.Body, names),
            MFnApp f => f.Args.Any(a => MentionsAny(a, names)),
            _ => throw MathTerms.NotMath(e),
        };

        /// <summary>
        /// What a data value is: one of its type's cases (or null); a struct's (a package's) is never null, and its
        /// non-nullable references aren't either (each construction checked them).
        /// </summary>
        private string DataFacts(string local, ITypeSymbol t, Context cx)
        {
            var name = E(new MVar(local), cx);
            var isCase = E(MathTypes.IsCase(new MVar(local), t), cx);
            if (!t.IsValueType)
            {
                return $"{name} == null || {isCase}";
            }
            var refs = KernelTypes.Data.Fields((INamedTypeSymbol)t).Where(f => IsRef(f.Type) || IsView(f.Type)).ToList();
            var fields = refs.Where(f => NotNullable(f.Type)).Select(f => $" && {FieldFunction(f)}({name}) != null")
                .Concat(refs.Select(f => $" && ({FieldFunction(f)}({name}) == null || $Alloc[{FieldFunction(f)}({name})])"));
            return $"{name} != null && {isCase}{string.Concat(fields)}";
        }

        /// <summary>The reference-valued fields a procedure reads or writes, in order.</summary>
        private static IEnumerable<ISymbol> RefFieldsOf(HProcedure p) =>
            p.Source.Fields.Where(f => IsField(f) && IsRef(FieldType(f)) && !IsTypeParameter(FieldType(f))).OrderBy(FieldMap, System.StringComparer.Ordinal);

        /// <summary>
        /// The Guids a variable holds are Guids there are, wherever it is given a value nothing else is known of (as a
        /// reference is allocated, Dafny's $IsAlloc in a variable's where clause): stated where the program makes new Guids.
        /// </summary>
        private IEnumerable<string> GuidsOf(KLocal l, Context cx) => !KernelTypes.FreshGuids ? Enumerable.Empty<string>() :
            GuidsThere(new KVar(l.Name), l.Type).Select(there => "(" + E(MathTerms.Math(there), cx) + ")");

        /// <summary>The Guids the static readonly fields read so far hold are Guids there are.</summary>
        private IEnumerable<string> StaticReadonlyGuids(Context cx) => !KernelTypes.FreshGuids || KernelTypes.StaticReadonlyTypes == null ? Enumerable.Empty<string>() :
            KernelTypes.StaticReadonlyTypes.OrderBy(x => x.Key).SelectMany(x =>
                GuidsThere(new KOp("$sf" + (TypeOf(x.Value) == "Ref" ? "Ref" : TypeOf(x.Value) == "int" ? "Int" : "Bool"), KLit.Of(x.Key)), x.Value))
                .Select(there => E(MathTerms.Math(there), cx));

        /// <summary>What a collection's model holds at o, j is there: its value (a Guid, a reference), and its key where it is a member's or a key's.</summary>
        private static string There(HeapMap m)
        {
            string at = $"{m.Name}[o][j]";
            string value = m.Value == "bool" ? null : ThereOf(m.Range ?? m.Value, at, "$Alloc");
            string key = m.KeyKind != null && m.Value == "bool" && ThereOf(m.KeyKind, "j", "$Alloc") is string k ? $"({at} ==> {k})" : null;
            return value ?? key;
        }

        /// <summary>
        /// A value of this kind is there, of what is allocated: a Guid is one there is, a reference null or allocated,
        /// a box either of them (a box of a Guid is its id's). Null of a kind that holds neither.
        /// </summary>
        private static string ThereOf(string kind, string v, string allocated) =>
            kind == GuidKind ? $"({v} == 0 || {allocated}[{GuidObject}({v})])"
            : kind == "Ref" ? $"({v} == null || {allocated}[{v}])"
            : kind == BoxKindName ? $"(($unbox.Ref({v}) == null || {allocated}[$unbox.Ref({v})]) && ($unbox.int({v}) == 0 || {allocated}[{GuidObject}($unbox.int({v}))]))"
            : null;

        /// <summary>
        /// What is allocated holds what is there (Dafny's $IsAlloc of a datatype's value, by its parts): the parts of a
        /// struct's or a tuple's value that is allocated, and a nullable's value. A value a collection holds is
        /// allocated, so the Guids in it are ones there are. Said of every state: where $Alloc is declared and after
        /// each write of it.
        /// </summary>
        public const string PartsThere = "$there";

        /// <summary>
        /// What a state holds behind an interface is there, of what is allocated ($oitem's values of allocated
        /// objects): said before each allocation and each call that may allocate, of the state then, so what is made is none of them
        /// (a nonce is fresh where it is not among those used so far). In a procedure that reads one (HeldItems).
        /// Said of a state an item is read in, where that is the state then: the state's term, an application to
        /// every map, is the solver's to consider only where such a read is.
        /// </summary>
        public const string StateThere = "$there.state";
        private const string HeapThere = "$there.heap";
        private const string HeapTrees = "$trees.heap";
        private const string HeldItems = "$oitems";

        /// <summary>The kinds of what a collection behind its interface holds ($oitem.K).</summary>
        private IEnumerable<string> HeldKinds =>
            ElementTypes.Select(t => t == SpecialType.System_Object ? "Ref" : NameOf(t)).Append(DecimalKind).Append(InstantKind)
                .Append(OpaqueKind).Append(GuidKind).Append(BoxKindName);

        /// <summary>Whether a call of a method may allocate ($Alloc among what it modifies); not known, it may.</summary>
        public Func<IMethodSymbol, bool> MayAllocate = _ => true;

        private void StateThereNow(IMethodSymbol callee = null)
        {
            if (KernelTypes.FreshGuids && UsesState && (callee == null || MayAllocate(callee)))
            {
                var read = string.Join(" ", HeldKinds.Where(k => ThereOf(k, "v", "a") != null).Select(k => $"{{ $oitem.{k}(r, i, s) }}"));
                WhereRead(HeldItems, $"    assume (forall s: St, r: Ref, i: int :: {read} s == {State} ==> {StateThere}(s, $Alloc));");
            }
        }

        /// <summary>A part's or a nullable's value is there where what has it is allocated (PartsThere): of a part by its Boogie type, an int one a Guid's id.</summary>
        private void PartThere(string function, string kind)
        {
            if (KernelTypes.FreshGuids && ThereOf(kind == "int" ? GuidKind : kind, $"{function}(t)", "a") is string there)
            {
                _applied.Add(GuidObject);
                Line($"axiom (forall a: [Ref]bool, t: Ref :: {{ {PartsThere}(a), a[t], {function}(t) }} {PartsThere}(a) && a[t] ==> {there});");
                // (and null's, which has no parts: a value read where there is none)
                Line($"axiom (forall a: [Ref]bool :: {{ {PartsThere}(a) }} {PartsThere}(a) ==> {ThereOf(kind == "int" ? GuidKind : kind, $"{function}(null)", "a")});");
            }
        }

        /// <summary>What a context tracks is allocated, in every state.</summary>
        private const string GoodTracker = "(forall c: Ref, o: Ref :: { " + TrackerState + "[c][o] } " + TrackerState + "[c][o] != 0 ==> $Alloc[o])";

        private void Given(HProcedure p, Context cx)
        {
            var m = p.Source.Method;
            Line($"  free requires {InRangeOfMemory};");
            if (p.Source.DelegateKeys.Count > 0)
            {
                WhereRead(Stateful, $"  free requires {HeldOfMemory};");
            }
            // (and in any procedure, of each such map it reads: a call's frame is of the objects allocated before it, so
            // what it leaves of a list's other elements is known only of elements known allocated)
            else
            {
                foreach (var held in _stateMaps.Where(x => x.HeldKey != null))
                {
                    _applied.Add(HeldOf(held));
                    WhereRead(held.Name, $"  free requires {HeldOf(held)}({held.Name}, $Alloc);");
                }
            }
            // (and what a context tracks is allocated, in a procedure that reads the tracker: as a where clause of
            // the map it is in every proof of the program, and a lemma of products is then not decided)
            if (TrackedThere)
            {
                WhereRead(TrackerState, $"  free requires {GoodTracker};");
            }
            if (p.Source.HasThis && p.Source.ThisIsView && KernelTypes.Trees)
            {
                Line("  free requires $root[this] == this;");
            }
            if (p.Source.HasThis && !m.ContainingType.IsValueType)
            {
                Line(IsData(m.ContainingType) ? $"  free requires {E(MathTypes.IsCase(new MVar("this"), m.ContainingType), cx)};" : "  free requires this != null && $Alloc[this];");
                // (of its class: of a sealed one, exactly, so a base's member it overrides is its own)
                if (!IsData(m.ContainingType) && StaticType(new MVar("this"), m.ContainingType) is MExpr itself)
                {
                    Line($"  free requires {E(itself, cx)};");
                }
            }
            if (p.Source.HasThis && m.ContainingType.IsValueType)
            {
                foreach (var fact in ValueFacts("this", m.ContainingType, null, cx))
                {
                    Line($"  free requires {fact};");
                }
            }
            // (a static readonly field's too: a constant of the run's)
            foreach (var there in StaticReadonlyGuids(cx))
            {
                Line($"  free requires {there};");
            }
            if (KernelTypes.Trees && RefFieldsOf(p).Any(SpecSymbols.IsOwnsField))
            {
                Line($"  free requires {HeapTrees}($Heap, $Alloc, $root);");
            }
            // (a new object's fields are their defaults: its caller made them so)
            if (p.Source.IsCtor)
            {
                foreach (var f in InstanceFields(m.ContainingType).Where(f => !IsTypeParameter(FieldType(f))).OrderBy(FieldMap, System.StringComparer.Ordinal))
                {
                    Names(FieldMap(f));
                    Line($"  free requires {RowAt(FieldMap(f), "this")} == {E(MathTypes.Default(FieldType(f)), cx)};");
                }
            }
            foreach (var x in m.Parameters.Where(x => x.RefKind != RefKind.Out))
            {
                foreach (var fact in ValueFacts(Local(x), x.Type, x, cx, Mathematical(m)))
                {
                    Line($"  free requires {fact};");
                }
            }
            // (what a call gives a params array holds no null where its type says so: Lowering.Filled)
            foreach (var x in m.Parameters.Where(x => Lowering.FilledParameter(x) != null))
            {
                var row = KernelTypes.Elements(x.Type);
                Names(row);
                var (array, held) = (new MVar(Local(x)), ((IArrayTypeSymbol)x.Type).ElementType);
                var cell = Sel(row, array, new MVar("i$p"));
                Line($"  free requires (forall i$p: int :: {{ {E(cell, cx)} }} {Local(x)} != null && 0 <= i$p && i$p < len({Local(x)}) ==> {E(MathTypes.Held(MathTypes.FromItem(cell, held), held), cx)});");
            }
            // (a primary constructor's parameter its members read: a value of its type, not null if it's non-nullable)
            foreach (var x in p.Source.IsCtor ? Enumerable.Empty<IParameterSymbol>() : p.Source.PrimaryParameters.OrderBy(x => x.Name, System.StringComparer.Ordinal))
            {
                foreach (var fact in ValueFacts($"{PrimaryFunction(x)}(this)", x.Type, x, cx))
                {
                    Line($"  free requires {fact};");
                }
            }
            // (what a lambda or a local function captures: some value of its type)
            foreach (var (input, type, notNull) in p.Source.Captured)
            {
                foreach (var fact in ValueFacts(input, type, null, cx, Mathematical(m)))
                {
                    Line($"  free requires {fact};");
                }
                if (notNull && !(IsNullable(type) && NotNullable(type)))
                {
                    Line($"  free requires {input} != null;");
                }
            }
        }

        /// <summary>
        /// A value of a type is within the type's range (an integer, a decimal, a DateTime's or a TimeSpan's ticks), and
        /// so is each of its parts (MathTypes.PartsWithin).
        /// </summary>
        /// <summary>What an object of this type is, where a collection interface reads it: an array, a modeled collection (null: neither known).</summary>
        private static string Kind(ITypeSymbol t) => KernelTypes.KindBehind(t);

        /// <remarks>
        /// instance: and it is an instance of its static type. Not said of a field's map: a fact of every object's
        /// field is asked of every field term the solver has, at each entry, call and loop head (two and a half times
        /// the time of a program of a thousand methods); a field's is said where code reads it (Lowering.FieldRead).
        /// </remarks>
        private IEnumerable<string> Ranges(MExpr v, ITypeSymbol type, Context cx, bool instance = true, bool mathematical = false)
        {
            foreach (var part in mathematical ? Enumerable.Empty<MExpr>() : MathTypes.InTypesRange(v, type))
            {
                yield return E(part, cx);
            }
            // (a collection kept as boxes: one of its element kind; a generic class's object: of its type arguments' kinds)
            if (MathTypes.OfElementKind(v, type) is MExpr kind)
            {
                yield return E(kind, cx);
            }
            foreach (var argument in MathTypes.OfTypeArguments(v, type))
            {
                yield return E(argument, cx);
            }
            // (and an instance of its static type, or null)
            if (instance && StaticType(v, type) is MExpr typed)
            {
                yield return E(typed, cx);
            }
        }

        /// <summary>The classes and interfaces a value was said to be an instance of (MathTypes.OfClass): named in the type table.</summary>
        public readonly HashSet<ITypeSymbol> StaticTypes = new HashSet<ITypeSymbol>(SymbolEqualityComparer.Default);

        /// <summary>The types the procedure being printed is given (KProcedure.TypeInputs).</summary>
        private List<ITypeParameterSymbol> _typeInputs = new List<ITypeParameterSymbol>();

        private MExpr StaticType(MExpr v, ITypeSymbol type)
        {
            if (type is ITypeParameterSymbol parameter && _typeInputs.FirstOrDefault(t => SymbolEqualityComparer.Default.Equals(t, parameter)) is { } given && KernelTypes.TypeOf(type) == "Ref")
            {
                return OrElse(IsNull(v), new MOp("sub", new MOp("dtype", v), new MVar(Lowering.TypeInput(given))));
            }
            var instance = MathTypes.OfClass(v, type);
            if (instance != null)
            {
                StaticTypes.Add(type.WithNullableAnnotation(NullableAnnotation.None).OriginalDefinition);
            }
            return instance;
        }

        /// <summary>What a value from elsewhere is, of its type: a parameter's, a variable a lambda captures.</summary>
        private IEnumerable<string> ValueFacts(string local, ITypeSymbol type, IParameterSymbol x, Context cx, bool mathematical = false)
        {
            var name = E(new MVar(local), cx);
            foreach (var range in Ranges(new MVar(local), type, cx, mathematical: mathematical))
            {
                yield return range;
            }
            // (a span from elsewhere: its cells some array's, within its length)
            if (IsSpan(type))
            {
                yield return $"{Apply("$sbase", name)} != null && $Alloc[$sbase({name})] && 0 <= $soff({name}) && 0 <= len({name}) && $soff({name}) + len({name}) <= len($sbase({name}))";
            }
            if (IsRef(type) || IsView(type) || IsShare(type))
            {
                yield return $"{name} == null || $Alloc[{name}]";
            }
            // (a Guid from elsewhere is a Guid there is, where the program makes new ones)
            if (KernelTypes.FreshGuids)
            {
                foreach (var there in GuidsThere(new KVar(local), type))
                {
                    yield return E(MathTerms.Math(there), cx);
                }
            }
            // (an array, a modeled collection: one, as a collection interface over it reads it)
            if (Kind(type) is string kind)
            {
                yield return $"{name} == null || {Apply(kind, name)}";
            }
            // (not null: checked at each call's argument)
            if (IsNullable(type) && (NotNullable(type) || x != null && (NotNullParameter(x) || IsQueryParameter(x) || IsConverterParameter(x))))
            {
                yield return $"{name} != null";
            }
            // (a type parameter's: as its type argument says, checked at each call)
            if (x != null && x.RefKind is RefKind.None or RefKind.In && !mathematical && !MathTypes.SaysNotNull(type) && MathTypes.SaysHeld(type))
            {
                yield return E(MathTypes.Held(new MVar(local), type), cx);
            }
            // (a struct's or a tuple's non-nullable parts: as their types say, checked where a call is given one)
            foreach (var part in MathTypes.NotNullParts(new MVar(local), type.WithNullableAnnotation(NullableAnnotation.None)))
            {
                yield return E(part, cx);
            }
            // (a view's object is its tree's root)
            if (KernelTypes.Trees && x != null && HoldsView(x))
            {
                yield return $"$root[{name}] == {name}";
            }
            if (KernelTypes.Trees && IsPackage(type) && (x == null || x.RefKind is RefKind.None or RefKind.Ref))
            {
                foreach (var f in PackageViews(type))
                {
                    yield return $"$root[{FieldFunction(f)}({name})] == {FieldFunction(f)}({name})";
                }
            }
            // (a data value is one of its type's cases)
            if (IsData(type))
            {
                yield return DataFacts(local, type, cx);
            }
        }

        /// <summary>
        /// The assignments of fields at every object, from this one on, that are one simultaneous assignment: of distinct
        /// fields, none of whose values reads a field given a value before it. Between them only what reads no
        /// field given a value yet (a variable forgotten, a fact of it), and which none of the values before it reads: it can go first. One
        /// step of the heap for all, where a fact of any other field would have to be carried over each (an Add's foreign
        /// keys: one for each relationship of the model).
        /// </summary>
        private List<MAssign> Together(List<IHeapStmt> stmts, int from)
        {
            var together = new List<MAssign>();
            var given = new HashSet<string>(StringComparer.Ordinal);
            // (a field not given a value yet is the same in the heap before)
            bool ReadsGiven(MExpr e) => e.Subterms().Any(x => x is MFnApp || x is MVar v && (v.Name == HeapVar || given.Contains(v.Name)));
            for (int k = from; k < stmts.Count; k++)
            {
                switch (stmts[k])
                {
                    case MAssign a when InHeap(a.Var) && !given.Contains(a.Var) && !a.Value.Mentions(given) && !a.Value.Subterms().Any(x => x is MFnApp):
                        together.Add(a);
                        given.Add(a.Var);
                        continue;
                    case MHavoc h when together.Count > 0 && !InHeap(h.Var) && h.Var != HeapVar && !together.Any(a => a.Value.Mentions(new HashSet<string> { h.Var })):
                    case MAssume u when together.Count > 0 && !ReadsGiven(u.Cond):
                        continue;
                }
                break;
            }
            return together;
        }

        /// <summary>Fields given a value at every object: Dafny's forall statement. A heap that follows this one and differs in
        /// those fields alone, where each is its value, read in the heap before.</summary>
        private void AssignFields(IReadOnlyList<MAssign> assigns, Context cx)
        {
            foreach (var a in assigns)
            {
                Names(a.Var);
                Writes(a.Var);
            }
            Line("    $hv := $Heap;");
            Line("    havoc $Heap;");
            Line($"    assume $HeapSucc($hv, $Heap) && {FieldsKept(assigns.Select(a => a.Var).ToList(), null, "$hv", complement: true)};");
            foreach (var a in assigns)
            {
                Line($"    assume (forall o$w: Ref :: {{ {Boxed("$Heap", "o$w", a.Var)} }} {Unboxed("$Heap", "o$w", a.Var)} == {E(a.Value, cx.In("$hv"))}[o$w]);");
            }
        }

        private void Statement(IHeapStmt s, Context cx)
        {
            switch (s)
            {
                // (a field assigned at every object: the heap with that field of each object replaced)
                case MAssign a when InHeap(a.Var):
                    AssignFields(new[] { a }, cx);
                    return;
                // (a field written at an object: Dafny's update of the heap, which is a good heap after it)
                case MMapUpdate u when InHeap(u.Map):
                {
                    Names(u.Map);
                    Writes(u.Map);
                    var (at, value) = (E(u.Ref, cx), E(u.Value, cx));
                    var row = u.Index == null ? value : $"{Unboxed("$Heap", at, u.Map)}[{E(u.Index, cx)} := {value}]";
                    Line($"    $Heap := update($Heap, {at}, {u.Map}, $Box({row}));");
                    Line("    assume $IsGoodHeap($Heap);");
                    return;
                }
                // (a field forgotten at every object: any heap that differs in that field alone)
                case MHavoc h when InHeap(h.Var):
                    Names(h.Var);
                    Writes(h.Var);
                    Line("    $hv := $Heap;");
                    Line("    havoc $Heap;");
                    Line($"    assume (forall o$w: Ref, f$w: Field :: {{ read($Heap, o$w, f$w) }} f$w != {h.Var} ==> read($Heap, o$w, f$w) == read($hv, o$w, f$w));");
                    Line("    assume $HeapSucc($hv, $Heap);");
                    return;
                case HAllocation made:
                    if (_keptMaps != null)
                    {
                        Framing(made.Done ? $"    assume {Kept(x => x == HeapVar ? "$heapWas" : x, x => x, made.Of == null ? "$allocWas" : $"$allocWas[{E(made.Of, cx)} := false]")};" : "    $heapWas := $Heap; $allocWas := $Alloc;");
                    }
                    return;
                case MAssign a:
                    Names(a.Var);
                    if (a.Var == AllocMap)
                    {
                        StateThereNow();
                    }
                    Line($"    {a.Var} := {E(a.Value, cx)};");
                    if (a.Var == AllocMap && KernelTypes.FreshGuids)
                    {
                        Line($"    assume {PartsThere}($Alloc);");
                    }
                    return;
                case MMapUpdate u:
                    Names(u.Map);
                    if (u.Map == AllocMap)
                    {
                        StateThereNow();
                    }
                    Line($"    {u.Map}[{E(u.Ref, cx)}]{(u.Index == null ? "" : $"[{E(u.Index, cx)}]")} := {E(u.Value, cx)};");
                    if (u.Map == AllocMap && KernelTypes.FreshGuids)
                    {
                        Line($"    assume {PartsThere}($Alloc);");
                    }
                    return;
                // (a check not assumed after: on a branch of its own that ends, so that, reported, it isn't assumed where
                // Boogie looks for the next failure either, which would hide those after it on the same path)
                case MAssert a when a.NotAssumedAfter && _leading:
                    Line($"    assert {{:subsumption 0}} {E(a.Cond, cx)};", a.Check);
                    return;
                case MAssert a when a.NotAssumedAfter:
                {
                    var side = $"nc${_sides++}";
                    Line($"    goto {side}, {side}$go;");
                    Line($"  {side}:");
                    Line($"    assert {E(a.Cond, cx)};", a.Check);
                    Line("    assume false;");
                    Line("    return;");
                    Line($"  {side}$go:");
                    return;
                }
                case MAssert a:
                    Named(a.Cond);
                    Line($"    assert {E(a.Cond, cx)};", a.Check);
                    return;
                case MAssume a:
                    Named(a.Cond);
                    Line($"    assume {E(a.Cond, cx)};", a.Check);
                    return;
                case MHavoc h:
                    Names(h.Var);
                    Line($"    havoc {h.Var};");
                    return;
                case MRoots roots when roots.Join:
                    Line($"    $root := (lambda y: Ref :: (if $root[y] == {E(roots.Child, cx)} then $root[{E(roots.Container, cx)}] else $root[y]));");
                    return;
                case MRoots roots:
                {
                    var c = E(roots.Container, cx);
                    var x = E(roots.Child, cx);
                    Line("    havoc split$;");
                    roots.Siblings.ForEach(Names);
                    Line($"    $root := (lambda y: Ref :: (if y == {x} then {x} else (if $root[y] == $root[{c}] && y != {c}{string.Concat(roots.Siblings.Select(g => $" && y != {RowAt(g, c)}"))} && split$[y] then {x} else $root[y])));");
                    return;
                }
                case MAtomicSteps st when st.Head >= 0:
                    // (since the loop's entry: of its snapshot)
                    foreach (var map in st.Maps.Where(AtomicSteps.ContainsKey).OrderBy(x => x, System.StringComparer.Ordinal))
                    {
                        Names(map);
                        Line($"    assume (forall o: Ref :: {{ {RowTerm(map, "o")} }} as{st.Head}$Alloc[o] ==> {StatementAt("o", map, st)});");
                        Names(map);
                        Line($"    assume {StatementAt("null", map, st)};");
                    }
                    return;
                case MAtomicSteps _:
                    StepsKept(AtomicSteps.Keys, false);
                    return;
                case MHavocAll ha:
                    var havoc = ha.Callers ? "$havocCallers" : ha.ProgramState ? "$havocProgram" : "$havoc";
                    Calls(havoc);
                    Line(ha.Unless == null ? $"    call {havoc}();" : $"    if (!({E(ha.Unless, cx)})) {{ call {havoc}(); }}");
                    return;
                case MKeep keep when !keep.After:
                    foreach (var m in _stateMaps)
                    {
                        Names(m.Name);
                        Line($"    k${keep.Id}{m.Name} := {m.Name};");
                    }
                    return;
                // (of a local that is null still, nothing: null's row is the static fields')
                case MKeep keep:
                    foreach (var m in _stateMaps)
                    {
                        Names(m.Name);
                        Line($"    assume {string.Join(" && ", keep.Keep.Select(x => E(new MVar(x), cx)).Select(o => $"({o} != null ==> {RowOf(m, m.Name, o)} == {RowOf(m, $"k${keep.Id}{m.Name}", o)})"))};");
                    }
                    return;
                case MLoopReads _:
                    return;
                // (a path of its own, which ends where it ends)
                case MSide { End: false }:
                {
                    var side = $"sd${_sides++}";
                    _sidesOpen.Push(side);
                    Line($"    goto {side}, {side}$go;");
                    Line($"  {side}:");
                    return;
                }
                case MSide _:
                    Line("    assume false;");
                    Line("    return;");
                    Line($"  {_sidesOpen.Pop()}$go:");
                    return;
                case MAwait aw:
                {
                    var k = $"(lambda r$: Ref :: {(aw.Keep.Count == 0 ? "false" : "r$ != null && (" + string.Join(" || ", aw.Keep.Select(x => $"r$ == {E(new MVar(x), cx)}")) + ")")})";
                    // (what its permissions cover, kept too: cells it holds, objects whose views it holds)
                    var held = aw.Cells || aw.Perm ? $", {(aw.Cells ? "cells" : "(lambda a: Ref :: (lambda i: int :: 0.0))")}, {(aw.Perm ? "perm" : "(lambda o: Ref :: false)")}" : "";
                    var suffix = held.Length > 0 ? "Held" : "";
                    Calls((aw.When == null ? "$await" : "$awaitIf") + suffix + _awaitSuffix);
                    Line(aw.When == null ? $"    call $await{suffix}{_awaitSuffix}({k}{held});" : $"    call $awaitIf{suffix}{_awaitSuffix}({E(aw.When, cx)}, {k}{held});");
                    return;
                }
                case MInvoke iv:
                    Calls("$call." + iv.Key);
                    StateThereNow();
                    Line($"    call {(iv.Result == null ? "" : iv.Result + " := ")}$call.{iv.Key}({string.Join(", ", new[] { iv.Delegate }.Concat(iv.Args).Select(x => E(x, cx)))});");
                    WhereRead(Stateful, $"    assume {HeldOfMemory};");
                    return;
                case MLambda lam:
                {
                    var pre = StatementApp(DelegateFunction(FunctionKind.DelegatePre, lam.Key), "", lam);
                    Line($"    assume {ForallOver(new string[0], pre, lam.Pre == null ? pre : $"{pre} == ({E(lam.Pre, cx)})", lam)};");
                    var rs = lam.ResultType == null ? new string[0] : new[] { $"r$q: {lam.ResultType}" };
                    var post = StatementApp(DelegateFunction(FunctionKind.DelegatePost, lam.Key), lam.ResultType == null ? "" : ", r$q", lam);
                    foreach (var fact in lam.Posts)
                    {
                        Line($"    assume {ForallOver(rs, post, $"{post} && {pre} ==> ({E(fact, cx)})", lam)};");
                    }
                    if (lam.NoChange)
                    {
                        Line($"    assume $nochange({lam.Var});");
                    }
                    if (lam.Steady)
                    {
                        Line($"    assume $steady({lam.Var});");
                    }
                    string PreIn(string state) => $"{DelegateFunction(FunctionKind.DelegatePreIn, lam.Key)}({lam.Var}, {state}{string.Concat(lam.Params.Select(x => ", " + x.name))})";
                    var (preS, preAt) = (PreIn(State), PreIn("s$"));
                    var readsS = $"{DelegateFunction(FunctionKind.DelegateReadsIn, lam.Key)}({lam.Var}, {State}{string.Concat(lam.Params.Select(x => ", " + x.name))})";
                    if (lam.PreS != null)
                    {
                        _namedState = true;
                        _named.Add(Stateful);
                        Line($"    assume {ForallOver(new string[0], preS, $"{preS} == ({E(lam.PreS, cx)})", lam)};");
                    }
                    if (lam.Reads != null)
                    {
                        _namedState = true;
                        _named.Add(Stateful);
                        Line($"    assume {ForallOver(new[] { "o$: Ref" }, $"{readsS}[o$]", $"{readsS}[o$] ==> ({E(lam.Reads, cx)})[o$]", lam)};");
                    }
                    // (in any state: what it accepts and what it gives are of that state's memory, which its frame says it reads)
                    var atS = new Context { MapAt = map => $"$st.{map}(s$)" };
                    if (lam.PreS != null)
                    {
                        _named.Add(Stateful);
                        Line($"    assume (forall s$: St{string.Concat(lam.Params.Select(x => $", {x.name}: {x.type}"))} :: {{ {preAt} }} {preAt} == ({E(lam.PreS, atS)}));");
                    }
                    if (lam.PostsS.Count > 0)
                    {
                        var postS = $"{DelegateFunction(FunctionKind.DelegatePostIn, lam.Key)}({lam.Var}, s${string.Concat(lam.Params.Select(x => ", " + x.name))}{(lam.ResultType == null ? "" : ", r$q")})";
                        foreach (var fact in lam.PostsS)
                        {
                            _named.Add(Stateful);
                            Line($"    assume (forall s$: St{string.Concat(lam.Params.Select(x => $", {x.name}: {x.type}"))}{(lam.ResultType == null ? "" : $", r$q: {lam.ResultType}")} :: {{ {postS} }} {postS} && {preAt} ==> ({E(fact, atS)}));");
                        }
                    }
                    var frame = $"{DelegateFunction(FunctionKind.DelegateFrame, lam.Key)}({lam.Var}{string.Concat(lam.Params.Select(x => ", " + x.name))})";
                    if (lam.Changes != null)
                    {
                        _named.Add(Stateful);
                        Line($"    assume {ForallOver(new[] { "o$: Ref" }, $"{frame}[o$]", $"{frame}[o$] ==> ({E(lam.Changes, cx)})[o$]", lam)};");
                    }
                    return;
                }
                case MNewExc ne:
                    Line($"    havoc {ne.Var};");
                    Line($"    assume {ne.Var} != null && dtype({ne.Var}) == {TypeConst(ne.Type)};");
                    return;
                case MFork fork:
                {
                    // the way it throws, then the way it doesn't (a block of its own each)
                    var n = _forks++;
                    Line($"    goto f${n}$x, f${n};");
                    Line($"  f${n}$x:");
                    if (fork.Call != null)
                    {
                        var given = fork.Call.Args.Where((a, k) => k >= fork.Call.Callee.Parameters.Length || fork.Call.Callee.Parameters[k].RefKind != RefKind.Out);
                        _calls?.Add(Name(fork.Call.Callee));
                        Calls(Name(fork.Call.Callee) + "$throws");
                        StateThereNow(fork.Call.Callee);
                        Line($"    call {string.Join(", ", fork.Call.RefOuts.OrderBy(x => x.param).Select(x => x.var).Prepend(fork.Call.ThisOut).Prepend("ex$").Where(x => x != null))} := {Name(fork.Call.Callee)}$throws({string.Join(", ", (fork.Call.Receiver == null ? given : new[] { fork.Call.Receiver }.Concat(given)).Select(a => E(a, cx)))});");
                        Throwing.Add(fork.Call.Callee);
                    }
                    else
                    {
                        Line($"    assume !({E(fork.Overflow, cx)});");
                        Line("    havoc ex$;");
                        Line(fork.Exception == null ? "    assume ex$ != null;" : $"    assume ex$ != null && dtype(ex$) == {fork.Exception};");
                    }
                    Line($"    goto {fork.Target};");
                    Line($"  f${n}:");
                    return;
                }
                case MCallFrame { After: false } frame:
                    foreach (var x in new[] { "perm", "pinst", "owner", "psnap", "$Alloc" }.Concat(KernelTypes.Trees ? new[] { "$root" } : new string[0]).Concat(frame.Maps).Concat(frame.Fields ? new[] { "fperm", "fowner" } : new string[0])
                                 .Concat(frame.Cells ? new[] { "cells", "cowner" }.Concat(frame.ElementMaps) : new string[0]).Concat(frame.OldGlobals).Select(x => InHeap(x) ? HeapVar : x).Distinct())
                    {
                        Names(x);
                        Line($"    s{frame.Id}{(IsHeapMap(x) ? "" : "$")}{x} := {x};");
                    }
                    return;
                case MCallFrame frame:
                {
                    // (what the caller still holds, whole or folded into an instance it holds, the call couldn't change)
                    var sn = "s" + frame.Id;
                    var kept = $"{sn}$Alloc[y] && (({sn}$perm[y]{(frame.Receiver == null ? "" : $" && y != {E(frame.Receiver, cx)}")}) || {sn}$pinst[{sn}$owner[y]] >= 1)";
                    Line("    havoc owner;");
                    // (each used where the state after the call is read, as Dafny's frame axiom is: its trigger)
                    Line($"    assume (forall y: Ref :: {{ owner[y] }} {kept} ==> owner[y] == {sn}$owner[y]);");
                    foreach (var map in frame.Maps)
                    {
                        // (a field: also kept where the caller holds that field alone, or has it folded into an instance it holds)
                        var k = frame.FieldIds.TryGetValue(map, out var id) ? id : 0;
                        var field = frame.Fields ? $" || {sn}$fperm[y][{k}] || {sn}$pinst[{sn}$fowner[y][{k}]] >= 1" : "";
                        // (and, in a tree, where the caller holds its root's view: what the root owns goes with it)
                        var tree = KernelTypes.Trees ? $" || ({sn}$perm[{sn}$root[y]] && {sn}$root[y] != y{(frame.Receiver == null ? "" : $" && {sn}$root[y] != {E(frame.Receiver, cx)}")})" : "";
                        var keptHere = $"{sn}$Alloc[y] && (({sn}$perm[y]{(frame.Receiver == null ? "" : $" && y != {E(frame.Receiver, cx)}")}){field}{tree} || {sn}$pinst[{sn}$owner[y]] >= 1)";
                        Names(map);
                        Line($"    assume (forall y: Ref :: {{ {RowTerm(map, "y")} }} {keptHere} ==> {RowAt(map, "y")} == {RowAt(map, "y", sn)});");
                    }
                    // (a query of an [Owned] object reads only its tree: of one the caller keeps, what it was)
                    if (KernelTypes.Trees)
                    {
                        foreach (var (qm, qfields) in _ownedQueries.Where(q => q.fields.Any(frame.Maps.Contains)))
                        {
                            var x = new MVar("x$q");
                            var now = E(new MFnApp
                            {
                                Callee = qm,
                                Function = FunctionName(qm),
                                Layer = FuelOf(qm),
                                Fields = qfields,
                                Args = new MExpr[] { x },
                            }, cx);
                            var maps = OwnArrays(qm) == null ? Maps(cx) : "";
                            var then = $"{FunctionName(qm)}({FuelOf(qm)}{(maps.Length == 0 ? "" : ", " + maps)}{string.Join("", Variables(qfields).Select(f => ", " + (f == HeapVar ? sn + HeapVar : frame.Maps.Contains(f) ? sn + f : Map(f, cx))))}, x$q)";
                            var recv = frame.Receiver == null ? "" : $" && x$q != {E(frame.Receiver, cx)} && {sn}$root[x$q] != {E(frame.Receiver, cx)}";
                            Line($"    assume (forall x$q: Ref :: {{ {now} }} {sn}$Alloc[x$q] && ({sn}$perm[x$q] || {sn}$perm[{sn}$root[x$q]]){recv} ==> {now} == {then});");
                        }
                    }
                    if (frame.Fields)
                    {
                        var keptField = $"{sn}$Alloc[y] && (({sn}$perm[y]{(frame.Receiver == null ? "" : $" && y != {E(frame.Receiver, cx)}")}) || {sn}$fperm[y][k] || {sn}$pinst[{sn}$owner[y]] >= 1 || {sn}$pinst[{sn}$fowner[y][k]] >= 1)";
                        Line("    havoc fowner;");
                        Line($"    assume (forall y: Ref, k: int :: {{ fowner[y][k] }} {keptField} ==> fowner[y][k] == {sn}$fowner[y][k]);");
                    }
                    if (frame.Cells)
                    {
                        // (a call that takes cells changes only those it got, and those folded into the instances it got, but
                        // for those of which a share is still in hand, which nobody else can write; and arrays it allocates)
                        var (xv, iv) = (new MVar("x$"), new MVar("i$"));
                        var parts = frame.Given.Select(g => g.atom switch
                        {
                            MCells c => E(Checks.InCells(g.guard, c, xv, iv), cx),
                            MInst q => $"({E(g.guard, cx)} && {sn}$cowner[x$][i$] == {E(Checks.Instance(q.Pred, q.Args), cx)})",
                            _ => null,
                        }).Where(x => x != null).ToList();
                        var changed = parts.Count == 0 ? "false" : $"(({string.Join(" || ", parts)}) && {sn}$cells[x$][i$] <= 0.0)";
                        var unchanged = $"{sn}$Alloc[x$] && !{changed}";
                        // (the solver's triggers: a cell read before the call is one too, so what is known of an array's
                        // cells, a literal's, is known of them after it where nothing reads them there)
                        foreach (var map in frame.ElementMaps)
                        {
                            Names(map);
                            Line($"    assume (forall x$: Ref, i$: int :: {unchanged} ==> {map}[x$][i$] == {sn}{map}[x$][i$]);");
                        }
                        Line("    havoc cowner;");
                        Line($"    assume (forall x$: Ref, i$: int :: {unchanged} ==> cowner[x$][i$] == {sn}$cowner[x$][i$]);");
                    }
                    return;
                }
                case HSnapshot snap:
                    Line($"    s${snap.Frame.Head}$Alloc := $Alloc;");
                    Line($"    s${snap.Frame.Head}$Heap := $Heap;");
                    foreach (var map in snap.Frame.Keeps.Select(k => k.Map).Where(map => !InHeap(map)))
                    {
                        WhereRead(map, $"    s${snap.Frame.Head}{map} := {map};");
                    }
                    return;
                case HOwnSnapshot os:
                    foreach (var map in os.Frame.Maps)
                    {
                        Names(map);
                        Line($"    ow{os.Frame.Head}{map} := {RowAt(map, "this")};");
                    }
                    return;
                case HOwnFrame of:
                    foreach (var map in of.Maps)
                    {
                        Names(map);
                        Line($"    assume {(of.Escapes ? $"!{Checks.BuiltFlag} ==> " : "")}{RowAt(map, "this")} == ow{of.Head}{map};");
                    }
                    return;
                case HFixedSnapshot fs:
                    foreach (var map in new[] { "$Alloc" }.Concat(Variables(fs.Frame.Maps)))
                    {
                        Names(map);
                        Line($"    fx{fs.Frame.Head}{map} := {map};");
                    }
                    return;
                case HFixedFrame ff:
                    // (what was allocated on entry still is: the loop's havoc forgets it)
                    Line($"    assume (forall o: Ref :: {{ $Alloc[o] }} fx{ff.Head}$Alloc[o] ==> $Alloc[o]);");
                    foreach (var map in ff.Maps)
                    {
                        Names(map);
                        Line($"    assume (forall o: Ref :: {{ {RowTerm(map, "o")} }} fx{ff.Head}$Alloc[o] ==> {RowAt(map, "o")} == {RowAt(map, "o", $"fx{ff.Head}")});");
                    }
                    return;
                case HConfinedSnapshot cs:
                    foreach (var name in _stateMaps.Select(m => m.Name))
                    {
                        Names(name);
                        Line($"    c${cs.Head}{name} := {name};");
                    }
                    return;
                case HConfinedFrame cf:
                    foreach (var (local, written) in cf.Locals.OrderBy(x => x.Key, System.StringComparer.Ordinal))
                    {
                        foreach (var name in _stateMaps.Where(m => m.Kind != MapKind.Heap && !written.Contains(m.Name) && !(written.Contains(AnyModel) && m.Kind == MapKind.Model)).Select(m => m.Name))
                        {
                            Names(name);
                            Line($"    assume {local} != null ==> {name}[{local}] == c${cf.Head}{name}[{local}];");
                        }
                        // (and its fields in the heap, but those written through it)
                        var fields = Among(written);
                        Names(HeapVar);
                        Line(fields == "false" ? $"    assume {local} != null ==> $fields($Heap, {local}) == $fields(c${cf.Head}$Heap, {local});"
                            : $"    assume {local} != null ==> (forall f: Field :: {{ read($Heap, {local}, f) }} !{fields} ==> read($Heap, {local}, f) == read(c${cf.Head}$Heap, {local}, f));");
                    }
                    return;
                case HLoopFrame frame:
                    // (an assume at the head: what Boogie keeps across the loop's havoc, as an invariant)
                    // (of the heap, which is one variable: the fields the body doesn't write, known once the program is printed)
                    if (_loops.FirstOrDefault(l => l.Head == frame.Head) is LoopWrites writes)
                    {
                        _loopFrames.Add((_line, writes, $"s${frame.Head}$Heap"));
                        Framing("");
                    }
                    if (TrackedThere)
                    {
                        WhereRead(TrackerState, $"    assume {GoodTracker};");
                    }
                    // (what was allocated when the loop was entered still is)
                    // (said where the loop may make objects: where it makes none, Boogie doesn't forget what is allocated)
                    // (said of the objects the procedure's variables hold, each an instance of it: said of every object,
                    // the solver carried each one it knew through every loop's head and every call, and every frame
                    // after them to each. What the heap holds is allocated wherever that is said, HeldOfMemory)
                    if (frame.Allocates)
                    {
                        foreach (var held in _references)
                        {
                            Line($"    assume s${frame.Head}$Alloc[{held}] ==> $Alloc[{held}];");
                        }
                        // (and of a Guid's object, asked of the head's $Alloc: a Guid there was is none made in the loop)
                        if (KernelTypes.FreshGuids)
                        {
                            _applied.Add(GuidObject);
                            Line($"    assume (forall g: int :: {{ $Alloc[{GuidObject}(g)] }} s${frame.Head}$Alloc[{GuidObject}(g)] ==> $Alloc[{GuidObject}(g)]);");
                        }
                    }
                    if (_ofDelegates)
                    {
                        WhereRead(Stateful, $"    assume {HeldOfMemory};");
                    }
                    foreach (var k in frame.Keeps)
                    {
                        var others = string.Concat(k.Objects.Where(o => !(o is MLit)).Select(o => $" && r != {E(o, cx)}").Distinct()) +
                                     string.Concat(k.Sets.Select(s => $" && !{E(s, cx)}[r]")) +
                                     string.Concat(k.Delegates.Select(d => " && " + OutsideFrame(E(d.called, cx), d.key, "r")));
                        // (written only by stores at these objects: the map is the entry's but for their rows. No
                        // quantifier, which the solver would have to satisfy to refute an inferred fact that doesn't hold)
                        // (a field in the heap: at every object but those, what it was in the heap kept on entry)
                        if (InHeap(k.Map))
                        {
                            var but = k.Exact ? string.Join(" && ", k.Objects.Where(o => !(o is MLit)).Select(o => $"r != {E(o, cx)}").Distinct()) : $"s${frame.Head}$Alloc[r]{others}";
                            WhereRead(k.Map, $"    assume (forall r: Ref :: {{ read($Heap, r, {k.Map}) }} {(but.Length == 0 ? "" : but + " ==> ")}read($Heap, r, {k.Map}) == read(s${frame.Head}$Heap, r, {k.Map}));");
                            continue;
                        }
                        if (k.Exact)
                        {
                            var updated = $"s${frame.Head}{k.Map}";
                            foreach (var o in k.Objects.Where(o => !(o is MLit)).Select(o => E(o, cx)).Distinct())
                            {
                                updated = $"{updated}[{o} := {k.Map}[{o}]]";
                            }
                            WhereRead(k.Map, $"    assume {k.Map} == {updated};");
                            continue;
                        }
                        WhereRead(k.Map, $"    assume (forall r: Ref :: {{ {RowOf(MapOf(k.Map), k.Map, "r")} }} s${frame.Head}$Alloc[r]{others} ==> {RowOf(MapOf(k.Map), k.Map, "r")} == {RowOf(MapOf(k.Map), $"s${frame.Head}{k.Map}", "r")});");
                    }
                    return;
                case MCall c:
                {
                    var targets = (c.Result == null ? new string[0] : new[] { c.Result }).Concat(c.ThisOut == null ? new string[0] : new[] { c.ThisOut })
                        .Concat(c.RefOuts.OrderBy(x => x.param).Select(x => x.var)).ToList();
                    var given = c.Args.Where((a, k) => k >= c.Callee.Parameters.Length || c.Callee.Parameters[k].RefKind != RefKind.Out);
                    if (c.Phase == 2)
                    {
                        Started.Add(c.Callee);
                    }
                    else if (c.Unguarded)
                    {
                        Unguarded.Add(c.Callee);
                    }
                    var twin = c.Phase == 2 ? "$started" : c.Unguarded ? "$unguarded" : "";
                    _calls?.Add(Name(c.Callee));
                    Calls(Name(c.Callee) + twin);
                    StateThereNow(c.Callee);
                    Line($"    call {(targets.Count == 0 ? "" : string.Join(", ", targets) + " := ")}{Name(c.Callee)}{twin}({string.Join(", ", (c.Receiver == null ? given : new[] { c.Receiver }.Concat(given)).Select(a => E(a, cx)))});", c.Check);
                    if (_ofDelegates)
                    {
                        WhereRead(Stateful, $"    assume {HeldOfMemory};");
                    }
                    return;
                }
                default: throw new NotTranslated("not printable: " + s.GetType().Name);
            }
        }

        /// <summary>
        /// Names the state where a statement speaks of a delegate in it ($named: the frame axioms' anchor). Of a
        /// delegate only: the state is named by other things too (a collection read through its interface), which no
        /// frame axiom of a delegate's is about, and the state's term is as long as the program's maps are many.
        /// </summary>
        private void Named(MExpr said)
        {
            if (_ofDelegates && said.Subterms().Any(x => x is MOp { Op: var op } && FunctionOf(op)?.Kind is FunctionKind.DelegatePreIn or FunctionKind.DelegatePostIn or FunctionKind.DelegateReadsIn))
            {
                Line($"    assume $named({State});");
            }
        }

        private string ForallOver(IEnumerable<string> more, string trigger, string body, MLambda lam) =>
            lam.Params.Count == 0 && !more.Any() ? body : $"(forall {Binders(more, lam)} :: {{ {trigger} }} {body})";

        private string StatementApp(string fn, string more, MLambda lam) => $"{fn}({lam.Var}{string.Concat(lam.Params.Select(x => ", " + x.name))}{more})";

        private string Binders(IEnumerable<string> more, MLambda lam) => string.Join(", ", lam.Params.Select(x => $"{x.name}: {x.type}").Concat(more));

        private string StatementAt(string o, string map, MAtomicSteps st) => E(AtomicSteps[map].Substitute("x$old", new MLit(RowAt(map, o, $"as{st.Head}"))).Substitute("x$now", new MLit(RowAt(map, o))), InProcedure);
    }
}
