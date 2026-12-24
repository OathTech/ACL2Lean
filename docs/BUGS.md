# Fidelity bug backlog — canonical index

This is the SINGLE canonical list of known fidelity bugs: places where the Lean
interpreter / trusted core diverges from real ACL2. Total faithfulness to ACL2
is the goal, so every mismatch is definitionally a bug and belongs here.

Terminology per `docs/LEXICON.md` (canonical): *replayed statement* /
*waypoint* / *mirror* are three distinct things — entries below use them
in that sense.

**Robustness contract (enforced by `scripts/check-bugs.sh`, run in `just ci`):**
every `open` bug that is `Pinned-by: differential` MUST have at least one live
`;@ known-bug bug:BUG-NNN …` entry in the differential corpus, and every
`bug:BUG-NNN` tag in the corpus MUST reference an `open` bug here. This keeps
the prose index and the self-enforcing differential ratchet in sync — a bug
cannot be silently fixed-and-forgotten (the ratchet FAILs when behavior
changes) nor silently dropped from the index (the cross-check FAILs). Bugs that
CANNOT yet be pinned in the differential (e.g. a builtin not wired into
`callBuiltin`) are `Pinned-by: none (<reason>)` and listed all the same.

Entry format (keep machine-parseable — the checker reads the `BUG-NNN`,
`Status:`, and `Pinned-by:` fields):

```
## BUG-NNN — one-line summary
Status: open | fixed
Pinned-by: differential | none (<reason>)
<prose: what diverges, ACL2's behavior, root cause, fix notes>
```

---

## BUG-001 — no character type: `#\a` is modeled as a symbol
Status: fixed
Pinned-by: none (fixed 2026-07-08 — corpus entries reclassified to `match`)
ACL2 has a character type (code points 0–255). Our `Atom` had no character
variant, so `#\a` parsed as a symbol named `#\a`. Consequences: `(equal #\a #\b)`
= t (distinct ACL2 characters collapse) and `(symbolp #\a)` = t (a char is not a
symbol). FIXED 2026-07-08: added `Atom.char (UInt8)` + faithful `#\` parser
(single char + the 6 named chars, error otherwise) + ACL2-faithful printer +
`characterp`/`char-code`/`code-char` (with completion corners). The
differential ratchet flipped the two known-bug entries and five now-modeled
char ops in characters.lisp; all reclassified to `match`. See
docs/notes/2026-07-08_acl2-character-semantics.md. (Residual: `char-upcase`/
`char-downcase`/`char<=`/`coerce` char ops remain `unsupported`.)

## BUG-002 — symbol case: parser lowercases bare symbols
Status: fixed
Pinned-by: none (fixed 2026-07-08 — corpus entries reclassified to `match`)
ACL2's reader UPCASES bare symbols and PRESERVES the case of `|bar|`-escaped
symbols; our parser used to LOWERCASE bare symbols, so the case at which two
spellings collapse differed from ACL2. FIXED 2026-07-08 by adopting ACL2's
readtable-case :upcase exactly (docs/notes/2026-07-08_symbol-case-semantics.md):
the parser now upcases bare symbols AND bare keywords and reads `|bar|` (incl.
`:|bar|`) verbatim; `|NIL|`/`|T|` map to the nil/t constructors (they ARE those
symbols). Symbol NAMES are stored uppercase everywhere on the identity path
(`SExpr.t`, `isNamed` literals, `callBuiltin` keys, world/theorem/rune names);
internal DISPATCH TAGS that happen to arrive as symbols/keywords (rune TYPE,
equiv, processor, origin, clausify outcome/verdict/how/kind, extraField keys)
are lowercased at the ProofLog parse boundary — they are not symbol identities.
The differential ratchet flipped all 12 BUG-002 known-bug entries (across
symbol-identity/symbols-keywords/printing.lisp) to `match`, and surfaced a
latent gap the fix also closed: `:|bar|` keywords were not read verbatim
(`:|ABC|` now equals `:abc`, `:|abc|` stays distinct).

## BUG-003 — printer does not abbreviate `(quote x)` as `'x`
Status: fixed
Pinned-by: none (fixed 2026-07-08 — corpus entries reclassified to `match`)
ACL2's printer renders a 2-element list whose car is the symbol `QUOTE` as
`'x`, recursively at any nesting depth; the exact 2-element form only (`(quote)`,
`(quote a b)`, improper `(1 quote a)` print literally). FIXED 2026-07-08 in
`SExpr.toString` (Syntax.lean) with a case matching `.cons (QUOTE) (.cons x nil)`
→ `"'" ++ toString x`; the recursive call re-enters the case so nesting is free.
Regression guards in printing.lisp (all now `match`).

## BUG-004 — the '.'-token reader path (floats + trailing-dot integers)
Status: fixed
Pinned-by: none (fixed 2026-07-08 — corpus entries reclassified to match/refuse)
Grounded in the ACL2 source: `*acl2-readtable* = (copy-readtable nil)` is the
standard Common Lisp reader, and ACL2 binds `*read-base* = 10` always
(axioms.lisp:21116). So a `.`-bearing token follows CL base-10 number syntax.
FIXED 2026-07-08 in Parser.lean (`numericTokenIsFloat` / `trailingDotInteger?`):
(A) FLOATS refused — a fractional digit after the dot (`5.0`/`1.5`/`.5`) or an
    exponent marker (`5e3`/`1d0`; markers E/S/F/D/L) is a FLOAT; ACL2 has no
    float type and its reader refuses, so we fail-closed (`<refused>`).
(B) TRAILING-DOT INTEGERS read as integers — `[sign] digits+ .` with no
    fractional digit is a DECIMAL INTEGER (`1.`=1, `10.`=10, `-5.`=-5,
    `(integerp '10.)`=T).
Dot-free numbers (`100`/`2/3`) and dotted non-numbers (`foo.bar`) are unchanged.
Regression guards in boundary.lisp (floats `refuse`, trailing-dot `match`).

## BUG-005 — radix integer literals rejected (ACL2 accepts them)
Status: fixed
Pinned-by: none (fixed 2026-07-08 — corpus entries reclassified to `match`)
ACL2 accepts Common-Lisp radix literals: `#xFF`=255, `#b101`=5, `#o17`=15,
`#Nr…`=radix N. FIXED 2026-07-08 in Parser.lean (`readRadixInt`/`digitInBase`
+ `#`-dispatch cases for `#x/#X`, `#b/#B`, `#o/#O`, `#Nr/#NR`): case-insensitive
prefix+digits, signed, value is the integer, radix 2–36. Regression guards in
boundary.lisp (all now `match`).

## BUG-006 — lexorder atomKind: keyword has its own order class
Status: fixed
Pinned-by: differential (Tests/differential/corpus/target-ordering.lisp)
ACL2 `alphorder` (axioms.lisp:26995): keywords ARE symbols and sort within the
symbol class by `symbol<`. FIXED 2026-07-08 in the `lexorder`/`atomKind`
FUNCTION (keyword folded into the symbol kind); lexorder was then WIRED into
callBuiltin (Task #7, 2026-07-08) and is now differentially pinned vs real ACL2.
NOTE: the order-property PROOFS (refl/antisym/trans/total) are DONE
(2026-07-12, LexorderOrder.lean — kernel-checked against the corrected
lexorder, enabled by the BUG-012/013/014 canonicity fixes).

## BUG-007 — lexorder atomKind: no character class
Status: fixed
Pinned-by: differential (Tests/differential/corpus/target-ordering.lisp)
`alphorder` orders characters between rationals and strings (by `char-code`).
FIXED 2026-07-08 in the function (character kind added between number and
string, compared by char-code), alongside BUG-001's character type; wired +
differentially pinned 2026-07-08. Proofs commented out pending re-proof.

## BUG-008 — lexorder symbol comparison is not `symbol<`
Status: fixed
Pinned-by: differential (Tests/differential/corpus/target-ordering.lisp)
`Lexorder.lean` compared symbols by `name` then `package`; ACL2's `symbol<`
compares symbol-name via `string<`, tie-break by package-name via `string<`.
FIXED 2026-07-08 with a faithful `symbolLe` (name via `String.<`, tie-break
package) covering both symbols and keywords; wired + differentially pinned
2026-07-08 (`:abc` vs `'abc`, `acl2::foo` vs `common-lisp::foo` confirmed).
Proofs commented out pending re-proof. Residual fidelity question: Lean
`String.<` vs ACL2 `string<` char-ordering — validate when lexorder is wired +
differentially
tested.

## BUG-009 — no complex-rational class (numbers/lexorder)
Status: fixed
Pinned-by: differential (Tests/differential/corpus/complex-arith.lisp,
complex-reader.lisp, complex-and-packages.lisp)
`alphorder` places complex/complex-rationals between rationals and characters.
The model omitted complex numbers entirely.

**Fixed 2026-12-10 (branch `mdd/model-complex`).** The fix was written on
the paused NS1 branch (`mdd/ns1-bvchop`, commit `276f4b8`, 2026-09-06, its
"C1" stage) and carried onto the v4.35 line without the rest of that
branch. `Number` has a third constructor `complex (real imag : Rat)` with
`imag ≠ 0` in the type, so a complex with zero imaginary part IS the
rational (`Number.fromParts`). `Logic.plus/minus/times/div/neg/reciprocal/
expt/lt/le/ge/gt`, `rationalp`, `complexRationalp`, `realpart`, `imagpart`
and the new builtin `complex` compute on components; `numberLe`
(`Lexorder.lean`) orders every rational before every complex, then by real
and imaginary part; the reader accepts `#C(r i)` with rational components;
the printer writes `#C(r i)`. In the replay layer the three domain
restrictions recorded below are gone: `COMPLEX-RATIONALP` branches are
walked, the admission measure is ACL2's exact `acl2-count`
(`ValueCount.lean`), and type-set bit 6 is inhabited (`tsAcl2MaskOk`
deleted). `Tests/ComplexReplay.lean` replays the three theorems of the
`cov-complex` / `cov-complex-defun` pattern books and pins their statements.
In `Soundness/` the Kestrel axioms `square-of-i` and `imagpart-complex`,
previously refuted, are proved, and the four other `COMPLEX` axioms are
proved of `Logic.complex` (see `Soundness/README.md`). `#2C(…)` dispatch
arguments remain a refused reader syntax, classified `unsupported`. Gate and
differential results are in the commit that closes this entry.

**New-book reproduction (2026-09-05):** a fresh capture of
`acl2/books/kestrel/bv/bvchop.lisp` at fork `e8d78e513d6867d04002f0df644da1723cc96e89`
succeeds, but `acl2lean-replay --dump` rejects it with
`Parse error: unrecognized reader macro: #C`. The included arithmetic theorem
`EQUAL-OF-+-OF-*-OF-I` and its stored rule contain `#C(0 1)`: even this
integer-oriented book reaches the limitation through its dependencies.
Commands and scope are recorded in the
[post-sorting assessment](notes/2026-09-05_next-north-star-assessment.md).

**Pre-fix dependency record:** the dated notes below describe the former
implementation and the sites the fix had to change.

Dependency note (2026-07-20, STRINGP-lift audit): `Logic.rationalp` coincides
with `Logic.acl2Numberp` ON THE MODEL (both true exactly on `.atom (.number _)`)
precisely because of this bug — and the DP-lift registry now consumes
`RATIONALP` through that coincidence. If complex numbers are ever modeled,
`Logic.rationalp` must diverge from `acl2Numberp` (nil on complex) and the
DP-lift discharge of RATIONALP leaves must be revisited alongside.

**Dependency note (2026-07-29, sorting arc):** `Logic.complexRationalp`
is now a trusted-core builtin defined CONSTANTLY nil (with
`realpart`/`imagpart` on the complex-free space), differentially pinned
(numerator-denominator.lisp), and LOAD-BEARING in two vacuous-branch
discharges: the totality walk (`Totality.lean`, the definitionally-nil
truthy branch — ACL2-COUNT's complex admission case) and the induction
walk (`Waterfall/Induction.lean`, same pattern). Both close ACL2's
complex case by absurdity — a DOMAIN RESTRICTION of the model (SExpr
admits no complex values), not a statement weakening, and fail-closed
under a future fix here (the `isDefEq _ nil` guards stop matching and
those proofs stop elaborating, loudly).

**Dependency note (2026-08-15, T1+2 sprint P4b) — THIRD SITE, the
TYPE-SET comparison.** `ACL2Lean/Replay/Driver/TsFacts.lean`'s
`tsAcl2MaskOk`, consumed by `recogVerdictFromTs`
(`Replay/Driver/NodeCore/TypeSetWalk.lean`). ACL2 encodes basic type
INDEX 6 as `*ts-complex-rational*`; `tsIndex`
(`Replay/Lemmas/TsAlgebra.lean`) never returns 6, so `InTs m v` and
`InTs (m ∪ {6}) v` are the SAME proposition on this model and a derived
mask can never carry that bit. ACL2's `<` DOES order complex rationals,
so `(< N '0)` true is emitted with `:TYPESET 112` where the model
derives `48` — 112 = 48 ∪ {bit 6} exactly. The cross-check "ACL2's
emitted mask must be inside the one we derived" therefore demanded the
impossible and refused a strictly-STRONGER derivation (`CD2-BOUND`'s
`Subgoal 1`, recorded as charter J-P4a-g). The comparison now discounts
index 6 AND NOTHING ELSE — any other bit ACL2 has and we do not still
fails, closed. The verdict is unchanged (still ACL2's) and the proof
still runs on OUR mask and OUR `InTs` fact; this is the same domain
restriction as the two sites above, applied at one more place. Fail
direction under a future fix: index 6 becomes inhabited and the discount
becomes unsound to keep, so `tsAcl2MaskOk` must be DELETED (reverting to
`tsSubsumedM`) alongside any fix here — its docstring says so at the
site.

## BUG-010 — mixed/partial escaping within a symbol token not implemented
Status: open
Pinned-by: differential
(2026-12-11: the refusal now covers BARE KEYWORD tokens as well. `:a|b|`
read as the keyword named `A|B|` and `:\a` as the one named `\A`, where
ACL2 reads `:|Ab|` and `:|a|`; both are refused and pinned in
reader-refusals.lisp.)
ACL2's reader applies readtable-case :upcase to the UNESCAPED runs of a token
and keeps `|…|`/`\`-escaped runs VERBATIM, WITHIN a single token — so `a|B|c`
reads as the symbol named `ABC`, `foo\Bar` as `FOOBAR`, `|ABC|xyz` as `ABCXYZ`.
Our parser only recognizes `|bar|` when it spans the WHOLE token and never
treats `\` as an escape. Found in the BUG-002 audit (2026-07-08). The fix (this
commit) makes the parser FAIL CLOSED — a loud parse error (`<refused>`) — on any
symbol/keyword token with an interior/leading escaped run or a backslash, rather
than silently upcasing wholesale (which had returned a WRONG symbol name, e.g.
`(equal 'a|B|c 'ABC)`=NIL vs ACL2 T) or fuel-looping on trailing chars. Latent
on the current corpus (no such tokens in acl2_samples/ or the corpus). Proper
per-run escaping in the tokenizer is the real fix (deferred); until then the
refusal is faithful-at-the-frontier (never a wrong value). Pinned as
`known-bug bug:BUG-010 lean <refused>` in symbol-identity.lisp.

## BUG-013 — package-IMPORT symbol identity not modeled (nil/t/car duplicates)
Status: open
Pinned-by: differential
(2026-12-11: the open row is now a REFUSAL, not a wrong value. The reader
refuses every package prefix other than `acl2::` (BUG-035), so
`(equal 'car 'common-lisp::car)` no longer reads a second `CAR`; it is
pinned `known-bug bug:BUG-013 lean <refused>` in reader-refusals.lisp. The
`common-lisp::nil`/`t` rows, which the minimal fix made agree with ACL2, are
refused too and pinned under BUG-035. Still open: ACL2 accepts the spelling.)
(MINIMAL fix landed 2026-07-11; the full import table remains — hence open.)
ACL2's ACL2 package IMPORTS ~977 symbols from COMMON-LISP
(`*common-lisp-symbols-from-main-lisp-package*`): `COMMON-LISP::NIL` IS
`nil`, `ACL2::NIL` resolves to it by import, and `'car` IS
`COMMON-LISP::CAR` (`symbol-package-name 'car` = "COMMON-LISP"). The parser
originally stored the literal source-text (package, name) pair UNRESOLVED,
so these were DISTINCT symbols — live wrong VALUES (the dangerous class):
`(equal 'common-lisp::nil nil)` = NIL vs ACL2 T; `(if 'common-lisp::nil
'truthy 'falsy)` = TRUTHY vs ACL2 FALSY; `(equal 'acl2::nil nil)` = NIL vs
T; `(equal 'car 'common-lisp::car)` = NIL vs T. Found during the lexorder
order-proof work: the nil/t duplicates are ALSO a second instance of the
BUG-012 pattern — two SExpr representations of one ACL2 value that
`lexorder`'s view collapses but `equal` distinguishes — falsifying
lexorder antisymmetry/transitivity over SExpr.
MINIMAL FIX LANDED 2026-07-11 (MDD-ratified option (i)): the parser maps
the import-resolved NIL/T spellings to the canonical `SExpr.nil`/`SExpr.t`,
and the COMMON-LISP::NIL/T identities are UNREPRESENTABLE as `Symbol`s
(`canonSym`, Syntax.lean) — restoring equal/if faithfulness for nil/t and
the view-injectivity the order proofs rest on (LexorderOrder.lean).
Regression guards + the still-open `car` row in complex-and-packages.lisp
(verified vs running ACL2 2026-07-11).
STILL OPEN — full import-table modeling (the fixed ~977 list; changes
builtin identities' packages and printing — e.g. `(equal 'car
'common-lisp::car)` and `symbol-package-name 'car`); options (ii)/(iii) in
the design doc §D5 addendum #2. Related frontier noted at BUG-002 §4 and
the lexorder note's representation section.

## BUG-014 — KEYWORD-package symbols duplicate keywords
Status: fixed
Pinned-by: none (fixed 2026-07-12; since 2026-12-11 the reader refuses the
`keyword::` prefix with every other prefix that is not `acl2::`, and the
former regression guards are `known-bug bug:BUG-035 lean <refused>` rows in
reader-refusals.lisp)
`keyword::foo` IS `:foo` in ACL2 — KEYWORD is the keywords' HOME package
(not an import; verified vs running ACL2 2026-07-12: `(equal :foo
'keyword::foo)` = T, `(symbol-package-name 'keyword::foo)` = "KEYWORD").
Our parser built `Symbol {package := "KEYWORD", name := "FOO"}` for it — a
SECOND representation of the keyword `.keyword "FOO"` (the BUG-012/013
duplication pattern, third instance): a live wrong value (`(equal :foo
'keyword::foo)` = NIL vs T) and a falsifier of lexorder ANTISYMMETRY (both
representations have the same lexorder view `(name . "KEYWORD")`, so
lexorder held both ways between distinct values). Found during the
lexorder order-proof work — exactly where the memory of the pattern said
to look (the remaining duplicate-representation class after numbers and
nil/t). FIXED 2026-07-12: `canonSym` (Syntax.lean) additionally forbids
package "KEYWORD" (the `.keyword` constructor is the unique
representation), and the parser maps KEYWORD-package tokens to it
(Parser.lean). This completed `lexView?` injectivity, on which the order
proofs (LexorderOrder.lean) rest.

## BUG-015 — single-colon package markers not fully modeled
Status: open
Pinned-by: differential
(Interim fail-closed fix landed 2026-07-12; full external-set modeling
remains — hence still open.)
The CL reader (ACL2's reader) treats `pkg:name` (ONE colon) as
EXTERNAL-symbol access: `keyword:foo` IS `:foo` (the KEYWORD package
exports everything), `common-lisp:car` IS `common-lisp::car` (the standard
symbols are external), and `acl2:car` is a READER ERROR ("The symbol CAR
is not external in the ACL2 package" — the ACL2 package exports nothing).
All verified vs running ACL2 2026-07-12 (found while fidelity-checking the
BUG-014 fix). Our tokenizer originally split package markers on `::` ONLY,
so a single-colon token silently parsed as an ordinary ACL2-package symbol
with the colon IN ITS NAME (`'keyword:foo` → symbol "KEYWORD:FOO") — silent
wrong values (the dangerous class): `(equal :foo 'keyword:foo)` = NIL vs T,
`(equal 'common-lisp:car 'common-lisp::car)` = NIL vs T.
INTERIM FIX LANDED 2026-07-12 (Parser.lean): an unescaped colon is ALWAYS a
package marker (leading-colon keywords and `|…|`-escaped tokens are handled
earlier), so a colon-bearing token is intercepted up front and ONLY the
double-colon `pkg::name` form is accepted; single-colon `pkg:name` and every
other colon shape (`a:::b`, `a::b::c`, `foo::`, `pkg::name.x`) FAIL CLOSED
(parse error). Over-strict where ACL2 accepts external access, but never a
silent wrong value. Pinned in boundary.lisp (isolate path — a parse error
aborts the batched Lean stream, so these live with the other `<refused>`
boundary forms; 2 `known-bug lean <refused>` + control-guards
(`acl2::foo`/`keyword::foo`/`foo.bar` `match`, `|a:b|` under BUG-016) so
the fix cannot over-reject double-colon/dotted/escaped forms). The
`acl2:car` error case is not corpus-pinnable — the raw-Lisp abort emits no
value line. STILL OPEN — the faithful resolution needs external-ness per
package: trivial for KEYWORD (all external → map to `.keyword` like
BUG-014) and ACL2 (none → reader error), but COMMON-LISP's external set is
exactly the standard-symbol list — the BUG-013 import-table surface. Fold
into the BUG-013 full fix.

## BUG-016 — printer does not escape non-standard symbol names with `|…|`
Status: open
Pinned-by: differential
ACL2's printer wraps a symbol NAME in `|…|` bars whenever the name is not a
plain readtable-`:upcase` token — i.e. when it contains a colon, whitespace,
lowercase, or other special chars — so the printed form reads back as the
same symbol: `|a:b|` prints `|a:b|`, `|a b|` prints `|a b|`, `|abc|` (name
"abc", lowercase) prints `|abc|`, while `|FOO|` (name "FOO") prints bare
`FOO` (all verified vs running ACL2 2026-07-12). Our `Repr Symbol`
(Syntax.lean:79-81) renders the name VERBATIM (`a:b`, `a b`, `abc`), so the
printed form is not read-faithful for such names. Distinct from the
reader-side BUG-014/015 — parsing is CORRECT (`(equal '|a:b| '|a:b|)` = T,
`(symbol-name '|a:b|)` = "a:b"); only OUTPUT diverges. Surfaced 2026-07-12
by the BUG-015 control-guard round-trip. Pinned `known-bug bug:BUG-016 lean
a:b` on `'|a:b|` in boundary.lisp. Fix: teach the printer ACL2's
`needs-slashes`/`may-need-slashes` logic (axioms.lisp print path) — escape a
name that is not a bare uppercase token. Keyword printing (`:foo`) and the
plain-uppercase common case are already faithful; this is the escaped-name
tail.

## BUG-021 — four unwired `Logic.lean` primitives diverge from ACL2, were documented as faithful
Status: fixed
Pinned-by: differential (`evenp-expt-string.lisp`, 21 match entries incl.
the corner oracles `(expt 0 -1)`=0, `(expt 5 'b)`=1, `(evenp nil)`=T —
fixed to guard-off semantics AND wired into `callBuiltin`/`builtinNames`
2026-07-26, pin-first per H3; two LogicTest #guards that had pinned the
divergent behavior updated to the oracle values)
`Logic.evenp`/`Logic.oddp` match only `.atom (.number (.int n))` and give
nil otherwise; real guard-off ACL2 gives `(evenp nil)`=T, `(evenp 'abc)`=T,
`(oddp 3/2)`=T. `Logic.expt` funnels both args through `toInt`, truncating
rational bases (`(expt 1/2 2)`=1/4 in ACL2). `Logic.string_append` returns
`""` unless both args are strings (`(string-append "ab" 'c)`="ab" in
ACL2). All four oracle values verified against `acl2/saved_acl2` by the
2026-07-26 full-pipeline audit (F6). Latent — but `builtinNames` makes
wiring a one-line change, and the definitions claimed faithfulness. The
tier-1 paperwork commit first marked the definition sites ⚠
NOT-YET-FAITHFUL; the fix then replaced the marks with the guard-off
definitions, whose docstrings cite this entry.

## BUG-023 — the congruence-license lookup was a shape inference; :DEFTHM emits no rule-classes
Status: Lean-side consumption FIXED (2026-07-30, the perm-lane pre-merge
audit's convergent finding — the (fn, pos, R) registry match is now
ANCHORED to the step-cited `(:CONGRUENCE <name>)` rune in the processor's
:RUNES; a collapse whose matched spec is not step-cited hard-fails);
fork-side emission refinements OPEN
Pinned-by: none (proof-log consumption/emission, not interpreter
behavior; the Lean-side guard is the citation anchoring itself, which
fail-closes any uncited license)

Found by the perm-lane pre-merge audit (both reviewers independently,
2026-07-30). G2 rung 2's congruence registry (`congSpecOfFormula?` +
`replayCongCollapse`) shape-parses every strictly-earlier single-literal
local theorem and selected the license by (fn, arg-position, relation)
alone. Two defects in that:
1. INFERENCE where ACL2 emits the answer: the enclosing `:STEP`'s
   `:RUNES` names the licensing rule (`(:CONGRUENCE
   PERM-IMPLIES-EQUAL-ALL-REL-2)` at qsort *1/3.2) and
   `geneqv-refinementp` returns the exact `cr-rune` at the fork's push
   site (acl2/induct.lisp:102-114) — neither was consumed. FIXED
   Lean-side: the registry match must be step-cited.
2. The registry could not distinguish a theorem STORED as :congruence
   from a congruence-SHAPED :rewrite theorem, because the emitted
   `:DEFTHM` event carried only :FORMULA and :SOURCE — no rule-classes.
   With the citation anchoring this can no longer select a wrong
   license (the cited name gates it).
   **HALF LANDED (verified 2026-08-13):** the rule-classes ARE now
   emitted — `:DEFTHM` events carry a `:CLASSES` field (e.g.
   `acl2_samples/sorting/qsort.proof-log:39`:
   `(:DEFTHM PERM-IS-AN-EQUIVALENCE … :CLASSES (:EQUIVALENCE) …)`; also
   `:CLASSES (:REWRITE)`, `:CLASSES :TYPE-PRESCRIPTION`, `:CLASSES NIL`).
   STILL OPEN (fork): emit `:cong-rune` on abbreviation-expansion steps
   (one line at acl2/induct.lisp:158-177) — the per-step congruence
   rune is the remaining emission gap.
   **RT2 LANDING (2026-08-15, T1+2 sprint fork round-trip 2; acl2 @
   `e8d78e513d`).** Ask 3 SHIPPED the OTHER half of defect 1's
   emission: `:CR-RUNE` at the solidify site — the licensing rune the
   fork's `geneqv-refinementp` returns is now emitted, 361 records
   corpus-wide, and PERM-TLFIX's G1 replay reads the exact predicted
   rune. Two things this did NOT do, stated so no reader infers them:
   (a) the `acl2/induct.lisp` abbreviation-expansion site above is a
   DIFFERENT site and remains open — the Status line stands; (b) it did
   NOT fix class D's anchor (`cov-cong-consume`) — that step is a
   STORED-RULE rewrite, not a solidify site, so the push `:CR-RUNE`
   rides on never runs there, and its step-level `:RUNES` still carry
   only `((:DEFINITION SYNP))`.
Related (same audit, tracked in the design note, not bugs): the
:EQUIVALENCE-rule implicit self-congruences and :REFINEMENT rules are
licensing mechanisms with no emitted defthm shape at all — rung-3 work.

## BUG-024 — proof-log emission const-folded instantiated fields (`:UNREWRITTEN-TEST`, `:hyp`, induction `:MEASURE`)
Status: fixed
Pinned-by: none (proof-log emission, not interpreter behavior — no value
stream to diff; verified by the fold-back audit's corpus detector:
529 folded records before the fix, 0 after)

Found by the path-emission fold-back audit (reviewer A + default-refute
verifier, 2026-07-31, V1/A-F1). Seven emission sites instantiated recorded
terms with `sublis-var`, which builds through `cons-term` and CONST-FOLDS
ground primitive calls (even with an empty substitution, via
`cons-term1-mv2`) — the same mechanism as the 2026-07-26 F3 class, whose
fix moved `:LHS`/`:RHS` to `structured-sublis-var-plain` but missed these:
the three `:UNREWRITTEN-TEST` sites (`if-finish/if-test`,
`if-finish/begin-if`, `rewrite-if/constant-if-test` — all 529 corpus hits
came from the last), the three `:hyp-relief` sites
(`relieve-hyp/type-alist`, `/ground-unit`, `/ground-unit-search`), and the
induction `:MEASURE` instantiation (induct.lisp). Witness class: a
recognizer step `(CONSP 'NIL) → 'NIL` followed by `:IF-TEST-FALSE
:UNREWRITTEN-TEST 'NIL` — the field re-performed the collapse instead of
recording the term. FIXED (acl2 9f12ded573): all seven sites use
`structured-sublis-var-plain`, now loop-visible (program-mode
mutual-recursion) so the loop-mode induct.lisp site can call it. Blast
radius at fix time was zero (the parser stored, and the tree builder
dropped, all three `ifTest*` events; nothing read `:hyp`/`:MEASURE`
foldings on the gated corpus) — fixed at the source per "emission is dumb
logging".

## BUG-025 — `IF-FINISH/COMBINED` `:LHS` spliced rule-formal branches (uninstantiated + folded); guard emitted spurious no-op steps
Status: fixed
Pinned-by: none (proof-log emission — the Lean guard is the combined
recipe's running-term ground truth + the final `== rhs` gate, which
fail-close on any misuse; verified by the fold-back audit's detector:
547 hard formal leaks before the fix, 0 after; record count 729 → 138)

Found by the path-emission fold-back audit (reviewer C + verifier,
2026-07-31, V2/C-F1) — BUG-022's "related latency" gone live: the combined
step's `:lhs (mcons-term* 'if test left right)` used the UNREWRITTEN
formal-level branches under a non-nil rewrite alist, leaking rule formals
(`X`, `J`, `I`, `E`, …) into 547 of 729 corpus records — an `:LHS` that
was not a subterm of any running term (witness: FIX's body emitted
`:LHS (IF (ACL2-NUMBERP A) X '0)` for a step ACL2 never took). It also
silently disabled `bridgeIfNegTestSwap`'s target case (`swapped == lhs`
can never match a formal-leaking record) — fail-closed but a coverage
suppressor. FIXED (acl2 9f12ded573): `:lhs` is the ACTUAL input to
`rewrite-if1` — `(list 'if test rewritten-left rewritten-right)`, raw
cons — i.e. exactly the running subterm after the branch windows apply,
and the emit guard compares against the same shape, so a combined step is
emitted exactly when `rewrite-if1` changed the term (this dropped ~591
spurious no-op records the old folded guard let through).

## BUG-026 — the rewrite-if branch swap was UNRECORDED (`:SWAPPED-P`)
Status: fixed
Pinned-by: none (proof-log emission; verified by the fold-back audit's
exact detector — 19 swap occurrences across 7 corpus books, 0 `:SWAPPED-P`
keys before the fix, emitted after)

Found by the path-emission fold-back audit (reviewers A/C + verifier,
2026-07-31, V3). `rewrite-if` normalizes a rewritten test of the negation
shape `(if x nil t)` by stripping it and EXCHANGING the branches
(`rewrite.lisp` mv-let, scoping over all six if-window sites and both
`rewrite-if-finish` calls; `rewrite-if-avoid-swap` is attached to
`constant-nil-function-arity-0`, so `if-call` never un-swaps). The swap
was silent: window KINDs and if-record orientations were post-swap with
nothing marking it, so the replay worked only because two UNRECORDED
normalizations cancelled (the driver's kind↦branch binding vs its
`normalizeSwapsToward`/`bridgeIfNegTestSwap` re-derivation inventory,
~190 lines). FIXED (acl2 9f12ded573): `:swapped-p` is emitted on the six
if-left/if-right window begins, both if-test events, the combined record,
and the constant-test record. Consumed (2026-07-31): the tree carries
`swapped`/`innerSwapped`; the if-finish partition hard-checks window flags
against the combined record's; the inline-window anchoring uses the flag
for pre-swap branch naming. REMAINING (parent-arc epicycle item): the
`if1/if11` record family still lacks the field, so the shape-directed
swap-bridge inventory is validated-but-not-yet-retired — retiring it
(record-directed swap replay) is tracked in TODO.md.

## BUG-027 — truthy-equal edges widened the J6 solidify equation closure without ratification
Status: open — DECISION RECORDED (MDD 2026-08-02): NARROW via emission.
Emit the type-alist equation-edge justifications from the fork (ACL2
consulted those facts and has them) and gate the truthy-equal edges on
the emitted provenance. Open until that emission lands.
Pinned-by: none (replay-side derivation scope, not a differential-visible
divergence — no value stream to diff)

Raised by the fold-back audit (reviewer B, B-F7, 2026-07-31). The
solidify/type-alist recipe's clause-context equation closure
(`inScopeEquations`/`eqChain?`/`composeEqChain`) gained TRUTHY-EQUAL edges
(a TRUE `(equal a b)` branch fact decodes to `a = b` via
`Logic.eq_of_equal_ne_nil`) during the sorting-completion-2 arc. This
widens what the J6 verdict-class carve-out (ratified 2026-06-09) lets the
replay re-derive for a verdict-only type-alist step: the closure now
composes equalities ACL2 justified by its type-alist machinery from MORE
in-scope sources. Each edge is kernel-checked and fail-closed (the
composition must reach the node's emitted `:EQUIV-TERM` target), so this
is a carve-out SCOPE question, not a soundness hole: either ratify the
widened closure as part of the J6 verdict class (it re-derives only from
clause-context facts ACL2 itself consulted) or narrow it behind emitted
justifications. Decide at the parent-arc merge review.

## BUG-022 — the proof-log `:EQUIV` mislabel class: iff-only steps emitted `:EQUIV EQUAL`
Status: fixed (emission sites); one emission-GAP sibling documented open
Pinned-by: none (proof-log emission, not interpreter behavior — no value
stream to diff; the guard is the Lean replay's R-typed chain barrier,
which fail-closes on any mislabeled step it meets: an iff-only fact
consumed as an eval-equality cannot elaborate)

Found by the equiv-lane pre-merge audit (outside reviewer, 2026-07-30).
Four sites in the fork share ACL2's or-shape collapse guard
`(and unrewritten-test (geneqv-refinementp 'iff geneqv wrld)
(equal unrewritten-test left))` or an explicit `*geneqv-iff*` guard, under
which the step is IFF-only (the produced 'T agrees with the value only in
truthiness); the emissions labeled them `:equiv 'equal`:

1. `rewrite.lisp` rewrite-if-finish combined step — FIXED (acl2
   2265010346, equiv-lane inc-2a): `:equiv` recomputes the guard.
2. `rewrite.lisp` rewrite-if quotep-test arm — FIXED (this entry's
   commit): when the truthy-constant test's collapse guard fires, ACL2
   returns `*t*`, not the rewrite of `left` — the record's `:rhs` ALSO
   diverged (said `(subst left)`); now `:rhs *t*` + `:equiv 'iff` under
   the recomputed guard.
3. `rewrite.lisp` rewrite-if11 type-alist-disjoint arm — FIXED (this
   entry's commit): explicitly `*geneqv-iff*`-guarded, `term => 'T`
   IFF-only; was `:equiv 'equal`, now `'iff`. No corpus occurrence yet.
4. `rewrite.lisp` rewrite-if-finish must-be-true arm — OPEN (an emission
   GAP, not a mislabel): the collapse returns `*t*` with NO rewrite-step
   emitted at all. A consumer meeting it fails closed on the chain
   mismatch (the recorded next step's lhs will not occur). Emit when a
   record demands it.

Related latency (same audit): the site-1 combined step's `:lhs`
`(mcons-term* 'if test left right)` splices the REWRITTEN test with
UNSUBSTITUTED left/right — only well-formed when the rewrite alist is
nil; no corpus record exercises a non-nil alist there yet. Fix by
substituting left/right when a record demands it. [This latency went
LIVE and is fixed — see BUG-025.]

## BUG-020 — reader ignores CL's terminating macro characters (fail-OPEN)
Status: fixed
Pinned-by: differential (`reader-terminators.lisp`, 4 match entries —
fixed 2026-07-26 by giving `isAtomChar` the same terminator set as
`isCharTokChar` / `*acl2-read-character-terminators*`; `;` cannot be
pinned in the corpus format and backquote/comma are unmodeled forms —
they now TERMINATE tokens, and a backquote form fails parse loudly)
`Parser.lean`'s `isAtomChar` USED TO end tokens on only
`( ) space \n \r \t` — CL's terminating macro characters
`"` `'` `` ` `` `,` `;` did NOT end a token, while `isCharTokChar` (the
`#\` path) already carried ACL2's real terminator list: an internal
inconsistency. Verified head-to-head (audit F5): ACL2 reads
`(A B;C D)` as `(A B D)`, `(A'B)` as `(A 'B)`, `(A"b")` as `(A "b")`;
the old reader took `B;C`, `A'B`, `A"B"` as single tokens — SILENTLY.
Unlike BUG-010/BUG-015, which hard-fail, this WAS the reader's one
fail-open gap, and it WOULD HAVE BECOME a live soundness hole the
moment gen-world output was wired into the certified pipeline (TODO's
frontend-replacement item) — which is why it was closed as a
prerequisite for that wiring rather than left open.
Fix (2026-07-26): `isAtomChar` was given the same terminator set as
`isCharTokChar` (`*acl2-read-character-terminators*`), and the family
was differential-pinned (the `Pinned-by` line above records what could
and could not be pinned in the corpus format).

## BUG-019 — `local` witnesses entered the World: replayed statements stated about the witness
Status: fixed
Pinned-by: none (pattern-corpus pin: cov-encapsulate's log carries
`:SOURCE :LOCAL-WITNESS` — sig-gated by check-pattern-map; a
differential form cannot express a replay-layer statement bug).
Fix EVOLUTION (2026-08-04, Phase 4's witness scoping — the ratified
tag+scope resolution): the interim fail-closed PARSE REFUSAL is
replaced by structural exclusion — a `:LOCAL-WITNESS` defun is
recorded as a SCOPED `witnessDefun` event (hard-fail outside any
encapsulate bracket) and `Development.toWorld` excludes it BY
CONSTRUCTION, so the certified world never contains a witness body
and the false-green statement substitution is unreachable
(cov-encapsulate now reconstructs and replays honestly red — the
constrained fn is opaque; equisort reconstructs end-to-end).
Every `.defun` event entered the World unconditionally
(ClauseTree.lean), and the fork emitted an encapsulate/defstub/
defevaluator LOCAL witness's admission as a plain `(:DEFUN …)` — so the
World bound the constrained function to its DISCARDED witness body, and
every replayed statement (and every `total:`/`tp:` hypothesis) was about
the witness instead of the constrained function. cov-encapsulate
reported 2/2 REPLAYED, unconditional and axiom-clean, about `λx. 0` —
while the same world validated `(EQUAL (CF X) '0)`, which real ACL2
refuses as a theorem (surfaced by the 2026-07-26 full-pipeline audit,
F1/CONFIRMED; the mechanism was known as a design note since
2026-07-20 — what the audit established is that it failed GREEN).
Nothing false was kernel-certified (each replayed statement is a true statement
about the witness world); the defect is STATEMENT SUBSTITUTION.
Fix (2026-07-26): the fork emits explicit provenance on every
world-entering `:DEFUN` (`:ADMITTED` / `:INCLUDE-BOOK` /
`:GROUND-ZERO` / `:LOCAL-WITNESS` — detected via `in-local-flg`, the
`local` macro's own binding), and the parser HARD-FAILS on
`:LOCAL-WITNESS` (and on missing/unknown provenance) with the named
frontier. Encapsulate SUPPORT (stating replayed statements over the exported
:CONSTRAINT list) remains an unbuilt frontier; the four S2b probe
books were rewritten from defstubs to disabled real defuns (their
green rows had been witness-substituted too). Known ADJACENT surface,
out of this fix's scope: local defTHMs' rules (ordered-perms) are
recorded in `(:RULES …)` without locality provenance — rule-provenance
is the same invariant one layer up.

## BUG-018 — duplicate `let`/lambda bindings: ACL2 refuses, we bind (inconsistently)
Status: fixed
Pinned-by: none (fixed 2026-12-11 — corpus entries reclassified to `refuse`
in lambda.lisp; unit guards in `Tests/EvalOptTest.lean`)
**Fixed** 2026-12-11 (owner ruling of that date, `docs/DECISIONS.md`): the
evaluator returns nothing for a lambda with a repeated formal
(`lamFormals?`) and for a surface `let` with a repeated variable
(`letBindersOk`); `let*` may still rebind, as in ACL2, where it is nested
`let`s. The same two checks refuse a binder named `T` or `NIL`, which ACL2
also rejects ("attempts to bind T, which has the syntax of a constant") and
which was accepted here: `(let ((t '5)) t)` evaluated to 5. Extended the
same day (second batch): `binderOk` also refuses a name with the syntax of a
constant (`*c*`) or of a lambda keyword (`&rest`), and a defun's formals are
checked where a world is built (`formalsRefusal?`, in log parsing and
`World.step`). Reworked 2026-12-12 (owner ruling of that date): the separate
binder test (`binderOk`) is gone; every binding site and the evaluator's
variable lookup share one predicate, `legalVariable`, ACL2's
`legal-variablep`, which also covers the Common Lisp specials (BUG-038,
fixed). Lookup had no such notion before: the bare-symbol arm asked the
environment first for every symbol, so an environment built directly with
an entry for `T` changed what `T` evaluates to, and `*c*`, `&rest` and `pi`
were read as unbound variables (`NIL`). Now `T` is the constant and the
environment is not consulted for it; a legal variable is looked up; any
other bare symbol has no value. Pins: `Tests/EvalOptTest.lean` ("One notion
of legal variable") and `Tests/differential/corpus/legal-variable.lisp`.
Real ACL2's translate REJECTS a duplicate bound variable — `(let ((x '1)
(x '2)) x)` and its translated form `((lambda (x x) x) '1 '2)` both give
"improper let expression because it attempts to bind X, which occurs more
than once in the list" (verified against `acl2/saved_acl2`, 2026-07-25).
Our interpreter evaluates both, and — worse — the two spellings of what
ACL2 regards as ONE construct disagree with each other: the surface `LET`
arm's binding fold is last-binding-wins (`(let ((x '1) (x '2)) x)` ⇒ `2`),
while the LAMBDA arm's `bindArgsOver` is first-formal-wins
(`((lambda (x x) x) '1 '2)` ⇒ `1`). Surfaced by the S2 scoping audit
(2026-07-25; the LET side is pre-S2, the lambda side widened it). Fix
direction: refuse duplicate bound variables in both arms (`none`), matching
translate — a well-formedness check, not a semantics choice.
Since 2026-12-12 there is one arm: the evaluator has no surface `LET` /
`LET*` arm, and the entry points translate a binding form to a lambda
application (`EntryTerm.translate`), after the static pass has refused a
duplicate binder.

## BUG-017 — builtin dispatch keys on symbol NAME only, dropping the package
Status: fixed
Pinned-by: none (fixed 2026-12-11 — unit guards in `Tests/EvalOptTest.lean`
on terms built directly; the reader can no longer produce a foreign-package
symbol, BUG-035, so the differential pin `(acl2-pc::car '(1 2))` in
reader-refusals.lisp is refused at the reader)
**Fixed** 2026-12-11 (owner ruling of that date, `docs/DECISIONS.md`). The
divergence was live, not latent: the reader accepted any `pkg::` prefix, so
`(acl2-pc::car '(1 2))` evaluated to 1 where ACL2's translate rejects the
call. Now `Symbol.isNamed` compares the package as well as the name, so the
special forms (`QUOTE`, `IF`, `LET`, `LET*`, `LAMBDA`) and the constant `T`
are recognised only as ACL2-package symbols, and builtins are dispatched
through `callBuiltinSym`, which returns nothing for a symbol of another
package. Every builtin and special form is an ACL2-package symbol or one
the ACL2 package imports from COMMON-LISP, and both have package field
`"ACL2"` in the model. A foreign-package head with a WORLD definition is
still called (that is ACL2's behaviour for a user function of that name).
The original entry follows.
`evalOpt` resolves an application head world-first, then falls to
`callBuiltin s.name` (EvalOpt.lean) — the builtin table is keyed by the
symbol's NAME with the package DROPPED. In real ACL2, `MYPKG::CONSP` (a
fresh symbol in a package that does NOT import `COMMON-LISP::CONSP`) is an
undefined function, not the builtin; our interpreter would silently give it
builtin semantics — the dangerous silent-wrong-value class. Not triggered
by the current corpus (single-package; the BUG-015 interim parser refuses
most multi-package forms fail-closed). Surfaced by the 2026-07-18 pre-merge
audit of the induction-generality arc (inherited, not introduced, by it).
SCOPE WIDENED by S2 (audit 2026-07-25): the same name-only `isNamed`
dispatch now also selects the SPECIAL FORMS — `QUOTE`/`IF`/`LET`/`LET*` and
the new `LAMBDA` application head — so a foreign-package `MYPKG::LAMBDA`
gets binder semantics the same way `MYPKG::CONSP` gets builtin semantics.
Same fix (full symbol identity), one more surface.
Fix direction: key the builtin table by full symbol identity (the canonical
COMMON-LISP/ACL2 homes), which is the same import-table surface as the
BUG-013 full fix — fold into it.

## BUG-012 — SExpr admits non-canonical numbers outside ACL2's value space
Status: fixed
Pinned-by: none (fixed 2026-07-11; the junk values were UNREACHABLE from
the ACL2-visible surface, so no differential form could exhibit them — the
divergence lived in the ∀-env quantification of replayed statements, and the
fix makes them UNREPRESENTABLE)
`Number` formerly admitted `.rational 2 4`, `.rational 1 1`, `.decimal …` —
multiple representations of one rational value — while ACL2's value space
has exactly one (reduced ratio, or integer). Recognizers accepted the junk,
arithmetic normalized it (`(* 1 x)` canonicalizes), and `equal`/`==` are
structural — so VALUE-equal junk representations were distinguishable.
Consequences (found by the external-knowledge WP3 spike, 2026-07-11,
countermodel EXECUTED):
(a) `lexorder` transitivity was FALSE over all SExpr — x=((2/4) . 5),
    y=((1/2) . nil), z=((2/4) . 3) gave lexorder x y = T, y z = T,
    x z = NIL (the cons branch's structural `==` vs value-compare on cars);
(b) replayed statements of canonicity-sensitive ACL2 theorems were FALSE as ∀-env
    statements — verified `(equal (* 1 q) q)` = NIL for q = `.rational 2 4`,
    so e.g. `(implies (rationalp x) (equal (* 1 x) x))` (a true ACL2
    theorem) had a false replayed statement.
NOT a proof-of-false-statement unsoundness (a false hypothesis can never be
discharged — fail-closed), but a statement-meaning divergence of the
trust-note class, blocking the external-knowledge D5/WP3 order proofs.
FIXED 2026-07-11 (MDD-ratified Option A — mirror ACL2's value-space
restriction at the type level; docs/notes/2026-07-11_canonical-number-
design.md): `Number.rational` carries a decidable canonicity invariant
(`canonRat`: denominator ≥ 2, reduced), the unreachable `.decimal`
constructor is DELETED, and `Logic.mkNumber` is the proving smart
constructor (the sole construction route). Junk is unrepresentable; the
lexorder order proofs (LexorderOrder.lean) rest on the injectivity this
buys. Gates green with behavior byte-identical (the values were already
canonicalized dynamically).

## BUG-011 — ACL2's own numeric reader macros `#f` / `#d` / `#u`
Status: open
Pinned-by: differential
`*acl2-readtable*` redefines several `#` dispatch chars via
`modify-acl2-readtable` (acl2.lisp) → `define-sharp-f`/`-d`/`-u`; the source is
acl2-fns.lisp (`sharp-f-read`:1469, `sharp-d-read`:1531, `sharp-u-read`:1416,
`read-digits`:1444). These read into EXACT ACL2 numbers, not host floats.
`#f` and `#u` FIXED 2026-07-09 (Parser.lean `readSharpF` + the `#u` case):
`#f<float>` rationalizes decimal/hex float syntax to an exact rational (verified
vs real ACL2: `#f1.5`=3/2, `#f2.0`=2, `#f-1.5`=-3/2, `#fx1.8`=3/2, `#fx1p4`=16,
`#f1e3`=1000, `#f1.5e-2`=3/200); `#u<num>` discards `_` separators, with a
B/O/X prefix taken as radix (`#u1_000`=1000, `#ux1F`=31, `#ub1_0_1`=5).
REMAINING (still open): `#d` (double-float / the `df` feature) — no double-float
type is modeled, so it stays fail-closed (`<refused>`), pinned
`known-bug bug:BUG-011 lean <refused>` in sharp-numeric.lisp; needs the df type
first (a modeling decision, deferred). Distinct from BUG-004 (bare `.`-token
floats, no `#`) and BUG-005 (radix `#x/#b/#o/#Nr`, the standard CL reader).

## BUG-028 — strings were Unicode `String`s: non-byte characters, and `coerce` truncated them
Status: fixed
Pinned-by: none (fixed 2026-12-10 — the junk values are now UNREPRESENTABLE;
the reachable part is pinned as `match` entries in
`Tests/differential/corpus/byte-strings.lisp`, and the reader's refusals in
`byte-tokens.lisp`)
An ACL2 string is a sequence of ACL2 characters, i.e. of codes 0–255
(`coerce-inverse-2`: `(implies (stringp x) (equal (coerce (coerce x 'list)
'string) x))`). Our `Atom.string` carried a Lean `String` (Unicode scalar
values), so the value universe contained strings that are not ACL2 objects at
all — any string with a code point ≥ 256 — while `Atom.char` is a byte.
`Logic.coerce x 'list` mapped each code point through `UInt8.ofNat c.toNat`
(truncation mod 256), so on such a string the `'list`/`'string` round trip
was not the identity and `coerce-inverse-2` was FALSE in the model (proved,
then, as `not_ax_CoerceInverse2`). It was reachable from source text: the
reader kept a non-ASCII character in a string literal as ONE code point
(`"€"` read as a one-character string whose `(coerce … 'list)` was the single
character with code 172). Same pattern as BUG-012 (junk outside ACL2's value
space), in the string space.
FIXED 2026-12-10 (the BUG-012 route — mirror ACL2's value space at the type
level): `Atom.string` carries `List UInt8`, the string's character codes.
Every value is an ACL2 string and every ACL2 string is one value; there is
no invariant to carry, and `coerce` is a `map` in one direction and
`make-character-list` in the other. `coerce-inverse-2` is PROVED
(`ax_CoerceInverse2`, `Soundness/Axioms.lean`). Bytes rather than a
well-formedness proof on a Lean `String`: it is the Kestrel library's own
representation (`Term.string (codes : List UInt8)`), it needs no proof term
on reflected literals, and kernel equality on byte lists was measured 3–40×
cheaper than on `String` literals under Lean v4.35 (4 characters: 0.4 ms vs
1.2 ms; 43: 1.8 ms vs 22 ms; 215: 5.9 ms vs 210 ms).
What real ACL2 does with non-ASCII source text was established by running
`acl2/saved_acl2` (SBCL host) on UTF-8 input, 2026-12-10 — it reads and
prints ONE CHARACTER PER BYTE:
`(coerce "€" 'list)` is three characters with codes 226 130 172 and
`(length "€")` = 3; `"€"` prints as the same three bytes; the round trip
`(equal (coerce (coerce "€" 'list) 'string) "€")` = T; `(code-char 233)`
prints as `#\` and the single byte E9; a string prints raw between double
quotes with a backslash before `"` and `\` only; `(lexorder "é" "z")` = NIL
and `(lexorder "é" "€")` = T (order by code); `#\é` is a reader error
(two bytes are not a character name) that halts the session.
The model now matches all of that: the reader works on source BYTES
(`Parse.byteStream`; books and `acl2lean eval`'s stdin are read as bytes,
so input that is not UTF-8 reads as ACL2 reads it — observed: a lone byte
E9 in a string literal is one character, and `#\` plus that byte has code
233 — and Lean text goes through `Parse.sourceStream`, its UTF-8 bytes), a
code above 255 in a string or `#\` literal handed to the reader directly is
refused (it was truncated), the printer renders strings ACL2's way
(`reprString`; it was Lean's `repr`, which escapes control characters), and
`acl2lean eval` writes one byte per character. Proof logs are still read as
text (`IO.FS.readFile`): a log that is not valid UTF-8 is refused there, a
valid one is parsed by bytes. The non-UTF-8 cases are unit-tested
(`Tests/ParserTest.lean`), not in the differential corpus, whose manager
is text-based. Symbol, keyword and package NAMES are still Lean
`String`s: see BUG-033.

## BUG-029 — `SYMBOL-NAME` (and the other symbol/package primitives) are not builtins
Status: open
Pinned-by: none (found by proof, 2026-12-10: `memberSymbolName_diverges` in
`Soundness/Agree.lean`; not yet pinned in the differential corpus)
`SYMBOL-NAME` is an ACL2 primitive: it has no defun, so it can only be
evaluated by a builtin. `callBuiltin` (`ACL2Lean/EvalOpt.lean`) has no entry
for it, nor for `SYMBOL-PACKAGE-NAME`, `INTERN-IN-PACKAGE-OF-SYMBOL`,
`PKG-WITNESS` or `PKG-IMPORTS`. The evaluator therefore returns `none` at
every fuel on any call that reaches one. Proved for a real ACL2 definition:
in a world holding ACL2's ground-zero body of `MEMBER-SYMBOL-NAME`,
evaluation on a cons argument never converges
(`memberSymbolName_diverges`), while it agrees with ACL2's value on a
non-cons (`memberSymbolName_atom`). The failure is closed (no wrong value
is produced), so this is a coverage divergence, not a wrong-answer one.
Consequence for the Kestrel soundness result: `MEMBER-SYMBOL-NAME` is the
one defined function whose agreement with `evalOpt` is not established
(`Soundness/README.md`). Adding the primitives is a trusted-core change and
depends on the symbol/package model (BUG-013, BUG-014, BUG-017), since
their values must respect package imports.

## BUG-030 — reader accepts a rational literal with denominator zero
Status: fixed
Pinned-by: differential (Tests/differential/corpus/complex-reader.lisp)

The pre-NS1 `Parser.lean` rational-token branch passed any parsed natural denominator
to `Logic.mkNumber`. That smart constructor's zero-denominator completion
returns integer zero, so `(quote 1/0)` evaluates to `0` in ACL2Lean.
The pinned ACL2 reader rejects the token with `READER-ERROR`, caused by
`DIVISION-BY-ZERO`. Reader acceptance must not inherit arithmetic completion.

Reproduced 2026-09-05 at ACL2Lean `b452b70` and fork
`e8d78e513d6867d04002f0df644da1723cc96e89`: the built Lean CLI's
`eval "(quote 1/0)"` prints `0`; the freshly built ACL2 image reading
`(value-triple '1/0)` emits the reader error. Transcripts are in the NS1
worktree's `.tmp/ns1/zero-denominator-{lean,acl2}.out`.
The new complex reader would inherit this divergence if it accepted
components through the current rational parser. Reject zero denominators
at the reader boundary and cover ordinary and complex-component literals
with isolated differential tests. See the
[NS1 numeric design](notes/2026-09-05_ns1-numeric-design.md).

**Fixed** on the NS1 branch 2026-09-06 and carried to the v4.35 line
2026-12-10 with BUG-009 (numbered BUG-028 on that branch): the reader
rejects zero denominators before numeric construction. One case, `0/0`,
turned out to be accepted by the image built here: BUG-032.

## BUG-031 — rational term-order weight drops the recursive call limit
Status: fixed
Pinned-by: none (internal term-weight API; source/ACL2 boundary probes and
Tests/TermOrderTest.lean guards pin the repaired rational and complex paths)

The pre-NS1 `TermOrder.fnCountEvgAtom` expanded a rational's numerator and denominator
with direct `fnCountEvgInt` calls, omitting the recursive call-count checks
of ACL2's `fn-count-evg-rec` (`linear-a.lisp:1492` onward). Near the limit,
this computes a small weight where ACL2 saturates at 200000 and can change
term-order tie-breaking.

Reproduced 2026-09-05 on the unchanged model: `fnCountEvgRec` of `1/2`,
accumulator 0 and calls 997, 998, 999 gives `[6, 6, 6]`; the same three
calls to the freshly built ACL2 image give `(6 200000 200000)`.
Complex constants recurse through the same component path: ACL2 gives
`(9 200000 200000)` for `#C(1/2 1)` at calls 995, 996, 997.
Inputs and outputs are in `.tmp/ns1/term-weight-{lean,acl2}.*` in the NS1
worktree. Preserve both accumulator saturation and call-count saturation
when adding complex weights, and repair the existing rational path with
source-based boundary checks. See the
[NS1 numeric design](notes/2026-09-05_ns1-numeric-design.md).

**Fixed** on the NS1 branch 2026-09-06 and carried to the v4.35 line
2026-12-10 with BUG-009 (numbered BUG-029 on that branch): every
rational/complex component visit checks both source limits, preserving the
component order and call increments. The focused guards
(`Tests/TermOrderTest.lean`) include a public 499-cons input.

## BUG-032 — reader refuses `0/0`, which the reference image reads as `0`
Status: open
Pinned-by: differential
`known-bug bug:BUG-032 lean <refused>` in complex-reader.lisp.

Found 2026-12-10 while carrying the BUG-030 reader fix onto the v4.35 line.
The fix rejects every rational token with denominator zero. The ACL2 image
built here (fork commit pinned by the submodule, host SBCL 2.6.0.debian)
rejects `1/0`, `5/0`, `#C(1/0 2)` and `#C(1 2/0)` with `READER-ERROR …
failed to build ratio`, but reads `0/0` (and `-0/0`) as the integer `0`:
`(equal '0/0 0)` prints `T`. The NS1 branch recorded `'0/0` as refused by
the image it was built against (2026-09-05), so the behaviour follows the
host Lisp's reader, not ACL2 source.

The Lean reader stays fail-closed (it refuses; it never produces a value
ACL2 does not). Before BUG-030's fix it read `0/0` as `0`, agreeing with
this image, but also read `1/0` as `0`, which no image does. Open question
for the owner: whether the reference is "the image as built on this host"
(then accept a zero numerator over a zero denominator as `0`) or the
stricter reading (then this entry is a host quirk to keep pinned).
Reproduce: `printf "'0/0\n" | ACL2_CUSTOMIZATION=NONE acl2/saved_acl2 --no-sysinit`.

## BUG-033 — non-ASCII bytes in symbol/keyword tokens are refused; symbol names are still Lean `String`s
Status: open
Pinned-by: differential
ACL2 accepts non-ASCII bytes in a symbol or keyword token, one character
per byte, and its host Lisp (SBCL) upcases the Latin-1 letters of an
UNESCAPED token. Observed in `acl2/saved_acl2`, 2026-12-10, on UTF-8 input:
`(coerce (symbol-name 'é) 'list)` has codes 195 169 (both bytes already
upper-case or caseless); `(coerce (symbol-name '€) 'list)` has codes
194 130 172 (the lead byte 226, `â`, upcased to 194) while
`(coerce (symbol-name '|€|) 'list)` has 226 130 172, and
`(equal '€ '|€|)` = NIL. Our reader REFUSES any byte above 127 in a
symbol, keyword or package token, bar-escaped or not (`asciiToken`,
`ACL2Lean/Parser.lean`): it does not model the host's Latin-1 case folding
(which leaves Latin-1 for some characters), so it fails closed —
over-strict where ACL2 accepts, never a wrong value. Pinned
`known-bug bug:BUG-033 lean <refused>` in `byte-tokens.lisp`. No file in the
current corpus has such a token.
What stays unmodelled behind the refusal: `Symbol.name`, `Symbol.package`
and `Keyword` are Lean `String`s, not ACL2 strings (BUG-028 changed string
VALUES only). The value universe therefore still contains symbols and
keywords whose names hold code points above 255 — not ACL2 objects, and
not producible by the reader, but quantified over by every ∀-environment
statement. No modelled primitive turns a name into a string value
(`SYMBOL-NAME` and the other symbol/package primitives are not builtins,
BUG-029), so names are observed only through `equal` and through
`lexorder`'s `symbol<` (code-point order, which is ACL2's byte order on the
names the reader can produce); no replayed statement about strings is
affected. It becomes load-bearing when BUG-029 is fixed: a faithful
`SYMBOL-NAME` must return an ACL2 string for every symbol value and
`INTERN-IN-PACKAGE-OF-SYMBOL` must invert it on EVERY string
(`symbol-name-intern-in-package-of-symbol`), which needs names to be
exactly the ACL2 strings — the byte representation, or a carried invariant.
That is a change to symbol identity (BUG-013/017); fold it into that work.
In `Soundness/` (2026-12-11) the mismatch is bridged, not fixed: the
exhibited interpretation `symFull` reads a name as an ACL2 string through a
bijection that is exact on ASCII and unspecified on names with non-ASCII
characters (`Soundness/SymNames.lean`). The model itself is unchanged.

## BUG-034 — backquote is refused; ACL2 expands it at read time
Status: open
Pinned-by: differential
ACL2's reader expands a backquote form when it reads it: `` `(a b) `` is
`(A B)`, `` `(a ,(car '(1 2))) `` is `(A 1)`, and a quoted backquote is the
expansion's source, so `` (car '`(a)) `` is `QUOTE`. A comma outside a
backquote is a reader error ("Illegal comma"). Observed in `acl2/saved_acl2`,
2026-12-11. Until that date our reader read `` `x ``, `,x` and `,@x` as the
lists `(QUASIQUOTE X)`, `(UNQUOTE X)` and `(UNQUOTE-SPLICING X)`, headed by
symbols that are not what ACL2 reads: `` (car '`(a)) `` was `QUASIQUOTE`,
`'(a ,b)` was a value where ACL2 has none, and a backquoted term did not
evaluate (`<stuck>`). By the owner's ruling of 2026-12-11
(`docs/DECISIONS.md`) both characters are now parse errors (`parseSExpr`,
`ACL2Lean/Parser.lean`): over-strict where ACL2 accepts a backquote form,
never a made-up value. Pinned `known-bug bug:BUG-034 lean <refused>` (the
backquote rows) and `refuse` (the bare-comma rows) in reader-refusals.lisp.
No proof log and no book in `acl2_samples/` has either character outside a
comment or a string. `dequasiquote` (`ACL2Lean/Syntax.lean`), which
recovered events from a backquoted `make-event` skeleton, was removed the
same day: the reader no longer produces those three symbols, and ACL2
rejects a form that spells them out (`(make-event (quasiquote (defun zz (x)
x)))`: "QUASIQUOTE … has neither a function nor macro definition"), where
the peeling defined `ZZ`. Faithful fix: implement ACL2's backquote expansion
in the reader.
Reproduce: `` printf "(car '\`(a))\n" | ACL2_CUSTOMIZATION=NONE acl2/saved_acl2 --no-sysinit ``.

## BUG-035 — every package prefix other than `acl2::` is refused
Status: open
Pinned-by: differential
ACL2 reads `pkg::name` for any package that exists: `acl2-pc::car` and
`acl2-user::x` are symbols of those packages, `keyword::foo` is `:FOO`,
`common-lisp::nil` is `NIL`, and `common-lisp::car` is `CAR` (the ACL2
package imports it). A package that does not exist is a reader error
(`'foo::bar`: "Package FOO does not exist"). Observed in `acl2/saved_acl2`,
2026-12-11. Until that date our reader carried ANY prefix into the symbol
unchecked: it read `foo::bar` as a symbol (ACL2 has none), and
`common-lisp::car` as a second `CAR` distinct from `car` (BUG-013's open
row; the spelling the soundness result of `Soundness/SymTarget.lean` needs
the reader never to produce). By the owner's ruling of 2026-12-11
(`docs/DECISIONS.md`) the reader now accepts the one prefix `acl2::`, which
names the package a bare token is already read in, and refuses every other
(`ACL2Lean/Parser.lean`, the package-qualified branch of `parseSExpr`). It
has no package table and no import table, so it cannot tell the prefixes
ACL2 rejects from those it accepts; it is over-strict on the latter, never
a wrong value. That includes spellings it used to read as ACL2 does
(`keyword::foo`, `common-lisp::nil`, `common-lisp::t`, `acl2-pc::x`).
Pinned `known-bug bug:BUG-035 lean <refused>` in reader-refusals.lisp; the
non-existent-package rows there are `refuse`. Single-colon `pkg:name` stays
BUG-015. No proof log and no book in `acl2_samples/` has a package prefix.
Values of other packages can still be BUILT (`Symbol.package` is a free
field); the evaluator gives them no builtin or special-form meaning
(BUG-017). Faithful fix: the package and import tables (BUG-013's surface).

## BUG-036 — a form feed between tokens is refused; ACL2 reads it as whitespace
Status: open
Pinned-by: differential
The form feed (Page, code 12) is whitespace to ACL2's reader: `(car^L'(7 8))`
is 7 and `'(1^L2)` is `(1 2)` (observed in `acl2/saved_acl2`, 2026-12-11).
Our reader ends a token at a form feed (BUG-020) but `skipWS` did not skip
it, so the next token was empty and the stream never advanced: the reader
LOOPED FOREVER on any form feed outside a string or comment. By the owner's
ruling of 2026-12-11 (`docs/DECISIONS.md`) it is now a parse error
(`parseSExpr`, `ACL2Lean/Parser.lean`), with a second guard that any empty
token is an error. Over-strict where ACL2 accepts. Pinned
`known-bug bug:BUG-036 lean <refused>` in reader-refusals.lisp. Agreeing
with ACL2 instead would be one more whitespace character in `skipWS`.

## BUG-037 — `::foo` is refused; the reference image reads it as `:FOO`
Status: open
Pinned-by: differential
The ACL2 image built here (host SBCL 2.6.0.debian) reads a token with two
leading colons as the keyword: `(equal '::foo :foo)` is `T` (observed
2026-12-11). It rejects the other malformed keyword tokens: a lone `:`
("illegal terminating character after a colon") and a further colon as in
`:a:b` or `:a::b` ("too many colons"). Until 2026-12-11 our reader took
whatever followed the first colon as the keyword's name, so `:` was the
keyword named "", `:a:b` the one named `A:B`, and `::foo` the one named
`:FOO`, which is not `:FOO`. By the owner's ruling of 2026-12-11
(`docs/DECISIONS.md`) the bare-keyword branch of `parseSExpr` now refuses an
empty name and any further colon. The `::foo` case is the one where ACL2
has a value; like BUG-032 it follows the host Lisp's reader, not ACL2
source. Pinned `known-bug bug:BUG-037 lean <refused>` in
reader-refusals.lisp; the rows ACL2 rejects are `refuse` there.

## BUG-038 — binding a Common Lisp special or constant (`PI`, `+`, …) was accepted
Status: fixed
Pinned-by: none (fixed 2026-12-12 — corpus entries reclassified to `refuse`
in lambda.lisp; every name of the list is a `refuse` entry in
legal-variable.lisp; unit guards in `Tests/EvalOptTest.lean`)
**Fixed** 2026-12-12 (owner ruling of that date, `docs/DECISIONS.md`):
`legalVariable` (`ACL2Lean/EvalOpt.lean`), the evaluator's one notion of
variable, is ACL2's `legal-variablep` and holds the list
(`specialNameChars`, 122 names, pinned against the image's
`*common-lisp-specials-and-constants*`). It is keyed on the package as well
as the name, which the 2026-12-11 package ruling made possible without an
import table: every name in the list is imported by the ACL2 package, and
the model stores an imported symbol with package field `"ACL2"`, so an
`"ACL2"`-package symbol with such a name IS the main-Lisp symbol, while
`ACL2-PC::PI` (a package that does not import `PI`) is a different symbol
and a legal variable, as in ACL2. Not covered: a package that does import
the name. `ACL2-USER::PI` is `COMMON-LISP::PI` in ACL2, so
`(legal-variablep 'acl2-user::pi)` is `NIL` (observed 2026-12-12), while
`legalVariable` accepts a `Symbol` with package field `"ACL2-USER"` and
name `"PI"`; that is the missing import table (BUG-013), and no such
symbol comes from the reader (BUG-035). A
symbol whose package field is `"COMMON-LISP"` is not a legal variable here
(the reader produces none, BUG-035; ACL2 allows the ones its ACL2 package
imports and that are not in the list, which the model spells with package
`"ACL2"`).
ACL2 will not bind a symbol of its list `*common-lisp-specials-and-constants*`
(axioms.lisp): `(let ((pi '1)) pi)`, `((lambda (pi) pi) '1)` and
`(defun f (pi) pi)` are rejected ("attempts to bind PI, which belongs to the
list *common-lisp-specials-and-constants* of symbols from the main Lisp
package"; observed in `acl2/saved_acl2`, 2026-12-11). The list holds
names of the main Lisp package, among them `PI`, `+`, `-`, `/`, `*`,
`MOST-POSITIVE-FIXNUM`, `REPLACE`, `FILL`, `CHARACTER`, `=`, `BREAK`,
`PRIN1`; `legal-variable-or-constant-namep` (basis-a.lisp) also rejects any
main-Lisp-package symbol the ACL2 package does not import. Until 2026-12-12
the binder test refused `T`, `NIL`, names with the syntax of a constant
(`*c*`) and lambda keywords (`&rest`) only, so both forms above evaluated
to 1.

## BUG-039 — a `.lisp` book may redefine its own function; ACL2 rejects it
Status: open
Pinned-by: none (a book's events are not forms of the differential stream,
which evaluates expressions against a world already built; a book that
fails to load has no value stream to compare)
ACL2 rejects a second `defun` of a name whose formals or body differ from
the first ("The name MY-LEN is in use as a function … the proposed body …
differs from the existing body"; observed 2026-12-11), and accepts an
identical one as redundant. `World.step` (`ACL2Lean/EvalOpt.lean`, the
`eval-in` path) inserts each defun over any earlier one, so the last
definition wins and earlier callers silently change meaning. Since
2026-12-11 it refuses a defun named as an evaluator builtin or special form
and one whose formals ACL2 rejects (`World.defunRefusal?`); this case is
not refused, because the same code flattens `local`, `encapsulate` and
`mutual-recursion`, and a book may legitimately define a name locally and
again non-locally. The log path is not affected: its worlds come from
ACL2's own record of admitted events (`Development.toWorld`). Faithful fix:
model `local` scope, then refuse a differing redefinition.

## BUG-040 — `make-event` in a `.lisp` book: a literal event is installed, anything else is skipped
Status: open
Pinned-by: none (as BUG-039: book events are not forms of the differential
stream; unit guards in `Tests/SyntaxTest.lean` pin the `quasiquote` case)
ACL2 EVALUATES the argument of `make-event` and installs the event the
value denotes. `(make-event (defun zz (x) x))` is rejected: the argument is
evaluated as a term, which defines `ZZ` as a side effect of a failed event
("The form ZZ is not an embedded event form"; observed 2026-12-11).
`Event.generatedEvents` (`ACL2Lean/Syntax.lean`) does not evaluate: if the
argument (after peeling `value` / `value-triple` wrappers) classifies as an
event it is installed, so that book defines `ZZ` and `(zz '5)` is 5 under
`eval-in`; any other `make-event` (`(make-event '(defun zz (x) x))`, which
ACL2 accepts) is skipped without a word by `World.step`. Until 2026-12-11
it also peeled spelled-out `quasiquote` / `unquote` lists (removed with
BUG-034's refusal). The log path is not affected (`gen-world` refuses an
unexpanded `make-event`; replay reads the events ACL2 recorded). Direction
under the 2026-12-11 ruling: `World.step` should refuse every `make-event`.

## BUG-041 — a `.lisp` defun whose body is a lone string, or several forms, gets a made-up body
Status: open
Pinned-by: none (as BUG-039: book events are not forms of the differential
stream)
In ACL2 the LAST form of a defun is its body, whatever it is:
`(defun f () "doc")` defines a function returning the string, so `(f)` is
`"doc"`; and forms before the body must be a documentation string or
`declare` forms, so `(defun h (x) (car x) (cdr x))` is rejected ("An
expression has occurred where we expect a form whose car is DECLARE").
Observed in `acl2/saved_acl2`, 2026-12-11. `Event.parseDefunBody`
(`ACL2Lean/Syntax.lean`) peels every leading string as documentation, so
the first function's body is the empty list and `(f)` is `NIL` under
`eval-in`; and it turns several remaining forms into the LIST of them,
`((CAR X) (CDR X))`, which is installed as the body (the call then has no
value). Found 2026-12-11, not fixed. The log path is not affected: it reads
the `:BODY` ACL2 recorded. Direction: the last form is the body; anything
before it that is neither a string nor a `declare` is a classify error.
Since 2026-12-12 the several-forms case no longer loads: `World.step`
checks the body, and the list `((CAR X) (CDR X))` is not a term (BUG-043's
pass), so the book is refused, as in ACL2 though for another reason. The
lone-string case stands, and the same peeling gives a `defun` with NO body
form the body `NIL`: `(defun f ())` and `(defun f (x) (declare (ignore
x)))` load and `(f)` / `(f '1)` are `NIL`, where ACL2 rejects both ("A
definition must be given three or more arguments"; "It is illegal to use
DECLARE as a function symbol"; observed 2026-12-12, found by an
independent review).

## BUG-042 — a form with a free variable was evaluated at the `eval` entry points (the variable read as `NIL`); ACL2 rejects it
Status: fixed
Pinned-by: none (fixed 2026-12-12 — the seven corpus entries reclassified to
`refuse` in legal-variable.lisp, the top-level-`if` rows kept as `match`,
more of both in entry-wellformed.lisp; unit guards in
`Tests/EntryTermTest.lean`)
**Fixed** 2026-12-12 (owner ruling of that date, `docs/DECISIONS.md`): the
entry points (`eval`, `eval-in`; `Main.lean`) evaluate a form through
`EntryTerm.evalForm` (`ACL2Lean/EntryTerm.lean`), which refuses it unless it
is a closed term, before `evalOpt` sees it. `evalOpt` is unchanged: an
unbound legal variable still reads as `NIL` there (an `Env` denotes a total
valuation, the reading the `∀ env` form of every replayed statement relies
on).
At ACL2's prompt a form with a free variable is rejected ("Global
variables, such as X, are not allowed"; observed in `acl2/saved_acl2`,
2026-12-12, for `x`, `(cons x '1)`, `((lambda (x) x) y)` and
`(let ((x '1)) (cons x y))`). The check is STATIC: `trans-eval1`
(`acl2/translate.lisp`) takes `(all-vars term)` of the whole translated
term and refuses before evaluating, so a free variable in a branch that
would not be taken is rejected as well: `(cons '1 (if 'nil zz '2))`,
`(let ((y '1)) (if 'nil x y))`, `((lambda (y) (if 'nil zz y)) '1)` and
`(cons '1 (if (consp '1) zz '3))` all give the error. The one exception is
a TOP-LEVEL 4-element `if`: `trans-eval0` evaluates its test and continues
with the chosen branch only, recursively ("lazy evaluation, in order to
avoid translating the unnecessary branch"), so `(if 'nil zz '2)` is 2,
`(if (consp '1) zz '3)` is 3 and `(if 't (if 'nil zz '3) zz)` is 3; and it
macroexpands the form first, so `(let* () (if 'nil zz '2))` is 2 as well.
`evalForm` has both. Until the fix `x` printed `NIL`, `(cons x '1)` printed
`(NIL . 1)` and `(cons '1 (if 'nil zz '2))` printed `(1 . 2)`.
(An earlier version of this entry, in commit `21b5a2c`, said the refusal
was dynamic and that a static check would over-refuse. That was wrong: it
generalised from the two top-level-`if` forms. Corrected after an
independent review, 2026-12-12.)

## BUG-043 — a non-term in a branch that is not evaluated was accepted; ACL2's translate rejects the whole form
Status: fixed
Pinned-by: none (fixed 2026-12-12 — the four corpus entries reclassified to
`refuse` in legal-variable.lisp; one row or more per class of check in
entry-wellformed.lisp; unit guards in `Tests/EntryTermTest.lean`, which
also hold the `defun`-body cases, a book having no differential stream)
**Fixed** 2026-12-12 (owner ruling of that date): one static pass,
`EntryTerm.vars` (`ACL2Lean/EntryTerm.lean`), reads the whole form before
it is evaluated and refuses what ACL2's translate (`translate11`,
`acl2/translate.lisp`) refuses on the forms the evaluator accepts. It runs
at `eval` / `eval-in` (through `EntryTerm.evalForm`) and on every `defun`
body a `.lisp` book loads (`World.step`, through
`EntryTerm.defunBodyRefusal?`). The classes, each observed as an error in
`acl2/saved_acl2` on 2026-12-12 with the fault in a branch that is not
taken, and each with a value here (`(1 . 2)` for most) until the fix:
a bare symbol that is neither a legal variable nor a constant (`pi`, `*zz*`,
`&rest`); `(quote)` and `(quote 1 2)`; an `if` without three arguments; a
`let` / `let*` whose bindings are not a list of `(variable value)` pairs of
legal variables (distinct, in a `let`) or that has no body or two; a lambda
application whose formals are not distinct legal variables, whose actuals
do not match them in number, or whose lambda is not `(lambda formals
body)`; a call of an undefined function, a call with the wrong number of
arguments, a call that does not end in `NIL`, and a call whose head is
neither a symbol nor a lambda; and a variable that a `let`, `let*` or
lambda binds and does not use ("The variable X is not used in the body of
the LET expression that binds X"), which ACL2 rejects taken or not, so
`(let ((x '1)) '2)` and `((lambda (x) '2) '1)` evaluated to 2 here at top
level too. For a `defun` body ACL2 has no lazy top-level `if`, knows the
function being defined and the other members of its `mutual-recursion`
(with their arities), rejects a forward reference, a free variable that is
not a formal, and a formal that is neither used nor declared `IGNORE`d or
`IGNORABLE`; `World.step` now does the same.
As with BUG-042 a top-level 4-element `if` is ACL2's own exception
(`trans-eval0` never translates the branch it does not take), which is why
`(if 'nil pi '2)` is 2 and `(if 't '1 (1 2 3))` is 1 on both sides.
The replay is not affected: the terms in a proof log have been through
ACL2's translate, and the pass does not run on them. Found by an
independent review, 2026-12-12. What the pass refuses and ACL2 accepts is
BUG-044.

## BUG-044 — the entry points refuse a form that MENTIONS something the evaluator does not model, even where it is not evaluated; ACL2 evaluates it
Status: open
Pinned-by: differential
The static pass that closed BUG-042 and BUG-043 accepts the evaluator's own
language and nothing else: a call must be of a function the world defines
or an evaluator builtin, at its number of arguments, and a bare symbol must
be a legal variable or `T`. ACL2's translate also accepts what the
evaluator does not model: macros (`and`, `or`, `cond`, `case`, n-ary `+`,
…), functions with no builtin (`binary-append`, `nth`, …), defined
constants (`*standard-co*`), declarations in a `let` or a lambda, the stobj
`state`. Where such a thing is EVALUATED there was no value here before the
pass either (the `unsupported` rows of the corpus). Where it sits in a
branch that is not taken the evaluator never looked at it, so
`(cons '1 (if 'nil (and '1 '2) '3))` was `(1 . 3)`, as in ACL2 (observed
2026-12-12), and is now refused; likewise `(cons '1 (if 'nil
*standard-co* '2))` and `(cons '1 (if 'nil (binary-append '(1) '(2)) '3))`.
Pinned `known-bug bug:BUG-044 lean <refused>` in entry-wellformed.lisp.
The same holds for a book: `World.step` refuses a `defun` whose body uses
`and`, where it used to install the body (and any call of the function
that reached the macro had no value); `Tests/EntryTermTest.lean` pins that.
A refusal, never a different value. It goes away as the evaluator's
language grows (a macro layer at the entry points, more builtins); the
alternative, accepting unknown heads the evaluator would not reach, would
bring BUG-043 back for undefined functions, which ACL2 rejects.
Stobjs are in the same class: a variable that names one (`state`; at the
prompt, a stobj a loaded book declares) is refused wherever it occurs.
ACL2 rejects most such forms itself (`(cons state '1)`,
`(let ((state '1)) state)`, `(defun f (state) state)`), but `state` alone
prints `<state>` (pinned `unsupported`).
Also over-refused, not pinned: the pass applies ACL2's DEFAULT for unused
bound variables and formals (`:ignore-ok nil`); a book that changes it
(`set-ignore-ok`, which `Event.classify` does not recognise at all, or a
`table acl2-defaults-table` event, which `World.step` stores unread) is
read as if it had not. (After `(set-ignore-ok t)`, `(let ((x '1)) '2)` is 2
in ACL2; observed 2026-12-12.)

## BUG-045 — a `.lisp` book's `defun` is installed without ACL2's admission checks; `defthm` bodies are not translated
Status: open
Pinned-by: none (as BUG-039: book events are not forms of the differential
stream)
Since 2026-12-12 `World.step` refuses a `defun` whose body is not a term
over its formals (BUG-043). ACL2 rejects more, observed in
`acl2/saved_acl2` on 2026-12-12 and all still installed here:
`(defun f (x) (f x))` ("Translate failed to determine the output signature
of F"), so a call of it has no value here (`<stuck>`) where ACL2 has no
such function;
`(defun let (x) x)` ("Symbols in the main Lisp package, such as LET, may
not be defined or constrained"), refused here for `LET` and `LET*` since
2026-12-12 (`translatedMacroNames`), as the builtin and special-form
names already were;
`(defun f (x y) (if (consp x) (f (cdr x) y) '0))` ("The second formal of F,
Y, is irrelevant but not declared to be irrelevant"); and a differing
redefinition (BUG-039). A `defthm` is stored unread, where ACL2 translates
its body: `(defthm bad (equal (foo x) x))` is rejected ("The symbol FOO …
has neither a function nor macro definition"). The guard and measure
terms of a `defun`'s `xargs` declaration are not read either:
`(declare (xargs :guard (foo x)))` is accepted, where ACL2 rejects the
undefined `FOO`. Each of these accepts a book ACL2 rejects; none of them
gives a value ACL2 does not give for a book ACL2 accepts (BUG-047 and
BUG-048, on the same path, do). The log path is not affected (its worlds
hold what ACL2 admitted). Found 2026-12-12 while establishing what the
pass should check, the `xargs` case by an independent review; not fixed
(admission is outside translation).

## BUG-046 — a keyword at the top of the input is not a keyword command; `:k` printed `:K`
Status: open
Pinned-by: none (the remaining divergence is one of alignment: ACL2 reads
the forms after a keyword command as its arguments, so the two streams
have different numbers of lines and no corpus row can hold it; the
refusal of a lone keyword is a `refuse` row in entry-wellformed.lisp and
a unit guard in `Tests/EntryTermTest.lean`)
ACL2's read-eval-print loop (`ld`) does not evaluate a keyword that stands
as a form: it reads it as a keyword COMMAND. `:k` is an error
("Unrecognized keyword command :K"); `:cons 1 2` reads the next two forms
as arguments and prints `(1 . 2)`, and `:car (7 8)` prints 7 (observed in
`acl2/saved_acl2`, 2026-12-12). Inside a form, and in the branch a
top-level `if` chooses, a keyword is the constant: `(if 't :k '2)` is
`:K`. Until 2026-12-12 the `eval` entry points evaluated a top-level
keyword as the constant, so `:k` printed `:K`. Since then
`EntryTerm.evalForm` refuses a keyword that stands as a form (keyword
commands are not modelled), which agrees with ACL2 for a keyword that is
not a command and is a refusal where ACL2 runs one; the forms ACL2 would
have read as the command's arguments are still evaluated here as forms of
their own. Found by an independent review, 2026-12-12.

## BUG-047 — a `.lisp` book may define a name ACL2 already defines; the call then has the book's meaning
Status: open
Pinned-by: none (as BUG-039: book events are not forms of the differential
stream)
`World.defunRefusal?` (`ACL2Lean/EntryTerm.lean`) refuses a `defun` named
as an evaluator builtin or special form. ACL2 refuses far more: every name
its ground-zero world defines ("The name NTH is in use as a function";
likewise `binary-append`) and every symbol of the main Lisp package
("Symbols in the main Lisp package, such as AND, may not be defined";
likewise `pi`). Here `(defun nth (n l) (cons n l))` loads and
`(nth '0 '(5 6))` is `(0 5 6)` under `eval-in`, where ACL2, which rejects
the book, has 5; `(defun binary-append (x y) (cons x y))` gives
`((1) 2)` for `(binary-append '(1) '(2))` against `(1 2)`; `(defun and
(x y) (cons x y))` gives `(1 . 2)` for `(and '1 '2)` against 2 (observed
2026-12-12). A different VALUE, for a book ACL2 rejects. It predates the
entry-point pass, which takes the world's definitions as the functions a
form may call. The log path is not affected (ACL2 admitted what a log
records). Faithful fix: the list of names ACL2's ground-zero world
defines, which the model does not have (the main-Lisp-package half is
`Logic.commonLispSymbolNames`). Found by an independent review,
2026-12-12; not fixed.

## BUG-048 — a `.lisp` book's `local` definitions stay in the world
Status: open
Pinned-by: none (as BUG-039: book events are not forms of the differential
stream)
`World.step` installs the event inside a `local` and the events of an
`encapsulate` as if they stood at top level. In ACL2 a `local` definition
inside an `encapsulate` is gone when the `encapsulate` ends, and a function
the `encapsulate` constrains has no executable definition. Observed in
`acl2/saved_acl2`, 2026-12-12, for books ACL2 ACCEPTS:
`(encapsulate ((g (x) t)) (local (defun g (x) x)))` then `(g '1)` is an
error ("ACL2 cannot ev the call of non-executable function"), and here it
is 1 (the witness); `(encapsulate () (local (defun h (x) x)) (defun k (x)
(cons x x)))` then `(h '1)` is an error ("The symbol H … has neither a
function nor macro definition"), and here it is 1. So the entry-point pass
checks calls against a world that holds names ACL2's world does not, and a
later `defun` that calls such a name loads here and is rejected by ACL2.
The same flattening is why a differing redefinition cannot simply be
refused (BUG-039). For proof logs this was BUG-019, fixed there (a
witness is scoped); this is the `.lisp` path. Found by an independent
review, 2026-12-12; not fixed. Faithful fix: model `local` and
`encapsulate` scope in `World.step`.

## BUG-049 — with proof output inhibited, the fork logged the theorem but not its proof; the next proof's first step carried its rewrites
Status: fixed
Pinned-by: none (fixed 2026-12-12 in the fork, `174884c6e8`; an emission bug,
not an evaluator divergence. Pins: `acl2_samples/pattern-tests/cov-output-inhibited`
4/4 and the `cov-defun-sk` frontier in `Tests/PatternPins.lean`; three captures
made with the unfixed fork, `Tests/fixtures/bug-049/*.2eb34cfbbf.log`, in
`Tests/LogRefusalTests.lean` and `Tests/PatternPins.lean`)
Cause: the structured records of a proof (`:STEP`, `(:QED)`, the pool,
forcing-round and induction events) are written inside `(io? prove ...)`,
ACL2's gate for output of type PROVE. A book that inhibits that output
skipped the records; the rewrite steps had already been pushed on the
accumulator (`*structured-rewrite-log*`), which only a `:STEP` drains, so
they came out at the head of the next proof's first `:STEP`.
What triggered it, observed on the image at `2eb34cfbbf`, 2026-12-12:
`(with-output :off prove …)` and `:off :all` around a `defthm`, `defun` or
`verify-guards` (that event's proof only); `(set-inhibit-output-lst …)` with
`prove` in the list (every later proof of the book; a list that leaves
`summary` out also prints summary prose into the log). Gag-mode
(`set-gag-mode`, `with-output :gag-mode`) lost no record and added prose
lines (`Subgoal 2`, `])`). `with-output :on summary` and
`(set-inhibit-output-lst nil)` lose nothing and add prose.
What the logs looked like: (a) inhibited `defthm`, then a `defthm`: the
first has `(:DEFTHM …)` and `(:RULES …)` and no step or `(:QED)`; the
second's `Goal` step begins with the first's rewrite steps. (b) inhibited
`defthm`, then a `defun` whose admission is proved in the waterfall: the
admission's steps and `(:QED)` follow the `(:DEFTHM …)` and close its block.
(c) inhibited admission, then a `defthm`: the `(:DEFUN …)` has no proof
before it, nothing in the log says one ran, and the theorem's `Goal` step
begins with the admission's rewrite steps. With more than one subgoal the
log also has bare clause-id lines (`Subgoal 2`).
Corpus: one book was affected, and the record that none was is wrong.
`defun-sk` proves its `-SUFF` theorem under `with-output`, so
`pattern-tests/cov-defun-sk` at `2eb34cfbbf` had `(:DEFTHM
EXISTS-DOUBLE-SUFF … :SOURCE :LOCAL)` with no proof, and the step of
`FOUR-HAS-DOUBLE` carried two `:USE-HINT` payloads, the first of them
`-SUFF`'s. The pattern map recorded this as defun-sk admitting the rule
"without the standard proof-log shape". No other log of the corpus changed
at the recapture apart from the `:use` fields. In the wild corpus the
setting is common: 421 books under `acl2/books` call `with-output`
directly (77 with `:off` and `prove` or `:all` on one line, e.g.
`centaur/vl/loader/parser/properties.lisp:498`), 20 call
`set-inhibit-output-lst`, 37 `set-gag-mode`, and macros such as `defun-sk`
do it for their callers.
Fix (fork): in `:structured` mode output of type PROVE is never inhibited
(`io?`, `output-ignored-p`, `splitter-output`, and the inhibited-output
`Q.E.D.` branch of the `(:QED)` emitter), `(gag-mode)` reads as off, and the
bare clause-id line is suppressed. Checked on the fixed image: five corpus
books and `cov-defun-sk`, each captured unchanged and with `(set-gag-mode
t)`, `(set-gag-mode :goals)`, `(set-inhibit-output-lst
*valid-output-names*)` and both together inserted after `in-package`, give
byte-identical logs from `(:BEGIN-PROOF-LOG)` on.
Lean side, on captures made with the unfixed fork: (a) is refused when the
development is built (a local theorem with no `(:QED)`); (b) is refused by
the root-clause check (the block's root is not the theorem); (c) builds,
since such a log holds nothing to refuse it by, and the theorem carrying
the stale steps does not replay (it stops at the first of them).
Left open: a book that turns ON an output type that `:structured` mode
inhibits (`summary`, `event`, `error`, `warning`, `observation`,
`proof-tree`) still gets that prose in its log. The proof records are all
there; the parser refuses the log at the first prose line. Found by an
independent review, 2026-12-12.

## BUG-062 — ambiguous proof records could select the first field or binding
Status: fixed
Pinned-by: none (proof-log reader, covered by `Tests/LogRefusalTests.lean`)

The reader looked up each field independently. An extra `:TFORMULA`,
`:REWRITES` or `:LMI-TRANSLATED` after the intended value went unnoticed,
as did a key without a value at the end of a record. A substitution could
also bind the same name twice or bind a constant. ACL2 rejects those
substitutions in `translate-substitution` and
`translate-functional-substitution` in `acl2/history-management.lisp`.

The reader now checks the entire property list before lookup. It checks
the fields of theorem and hint records against the fork's emitters and
checks the positional pairing of translated instances with hypotheses.
The parser and replay share the binding checks. The negative tests edit
real captures, including the functional instances in `sorts-equivalent`.
This concerns which record replay reads. It gives no independent assurance
that ACL2 emitted the right theorem.

## BUG-063 — the reader discarded the forced-assumption count on a proof close
Status: fixed
Pinned-by: none (proof-log reader, covered by `Tests/LogRefusalTests.lean`)

In `acl2/prove.lisp`, `process-assumptions` emits `(:QED :FORCED n)`
before it extracts the obligations. The reader treated this as `(:QED)`.
The prefix of `cov-force-round` ending with `(:QED :FORCED 1)` built a
tree for `G2-APP2` even though the following round was absent. This
demonstrates a tree construction error. No kernel proof follows from that
observation. The reader now stops at a conditional close. Discharging
forced assumptions remains open under G4 in `TODO.md`.
