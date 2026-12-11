# Soundness — this project's ACL2 model versus the Kestrel ACL2 logic

The `Soundness` library of the root Lake project. It relates this project's
model of ACL2 (`ACL2Lean/Syntax.lean`, `Logic.lean`, `EvalOpt.lean`) to the
Kestrel Institute's Lean formalisation of the ACL2 logic (`acl2-in-lean`, a
pinned dependency in the root `lakefile.toml`). It is a default build target,
so `just ci` builds it and `lake check` replays it through the kernel.

The Kestrel library is a proof system (terms, formulas, 33 formula axioms, 87
term axioms, 11 rules) with no semantics. This library adds a Tarski
semantics for its syntax (`Soundness/Semantics.lean`), reads this project's
value universe `SExpr` and primitives as a structure for it (`ourStruct sym`,
`Soundness/Interp.lean`), and asks: is every provable formula valid there?

**Result (2026-12-11): the model is a model of the FULL Kestrel logic**, for
an exhibited reading `symFull` of the six function symbols the model does
not implement (the five symbol/package primitives and `BAD-ATOM<=`). No
Kestrel axiom is refuted, none is excluded and none is assumed. The headline
statements are in `Soundness/SymTarget.lean`; the statements that hold for
every reading meeting stated assumptions are in `Soundness/Target.lean`.
Read "What this does and does not establish" before quoting it: `symFull` is
a reading chosen to make the symbol/package axioms true, not something the
evaluator implements.

## What is proved

Build: `lake build Soundness` from the repo root.
There is no `sorry`, `axiom` or `native_decide` in `Soundness/`.
`Soundness/Audit.lean` prints `#print axioms` for the theorems below and for
every per-axiom obligation (216 lines); each should read
`[propext, Classical.choice, Quot.sound]`.

1. **THE HEADLINE: `soundness_symFull`, `soundness_exists`**
   (`Soundness/SymTarget.lean`) — soundness for the full Kestrel logic:

       theorem soundness_symFull {Φ : Finset KFormula}
           (hΦ : ∀ ψ ∈ Φ, Valid (ourStruct symFull) ψ) {φ : KFormula}
           (h : Provable Φ φ) : Valid (ourStruct symFull) φ

       theorem soundness_exists :
           ∃ sym : SymPrims, ∀ (Φ : Finset KFormula) (φ : KFormula),
             Provable Φ φ → (∀ ψ ∈ Φ, Valid (ourStruct sym) ψ) → Valid (ourStruct sym) φ

   `Provable` is the Kestrel library's own provability relation: all 11
   rules, all 33 formula axioms, all 87 term axioms. Non-refutation, its
   contrapositive, is **`full_holds_not_refutable`** /
   **`full_valid_not_refutable`**: a formula that holds in `ourStruct
   symFull` at even one valuation has no Kestrel proof of its negation
   (`¬ Provable ∅ (.not φ)`); **`provable_consistent`**: the Kestrel logic
   proves no formula together with its negation. (The converse of
   soundness, "true in the model implies provable", is not proved and cannot
   hold for all formulas; for ground evaluation facts it is open.)
2. **`soundness_full`** (`Soundness/Target.lean`) — the same for EVERY `sym`
   satisfying three assumptions (`SymLayer`, `BadAtomLeqInterp`,
   `SymPkgAxioms`; see "What is assumed"). **`symPkg_satisfiable`**: `symFull`
   satisfies all three.
3. **`soundness_fragment`**, **`soundness_fragment_exists`**,
   **`holds_not_refutable`**, **`valid_not_refutable`** — for the Kestrel
   logic without the 20 symbol/package axioms (`provedTermAxioms`: 67 of the
   87 term axioms), for every `sym` with `SymLayer` and `BadAtomLeqInterp`
   only (for instance `symWitness`, which reads the symbol/package
   primitives as junk). Weaker logic, weaker demand on `sym`.
4. **`soundness_fails_without_list`** — for every `sym` under which the term
   `'LIST` does not denote the model's `LIST` symbol, soundness fails
   (witness: the definitional axiom of `LENGTH`). So `SymLayer.list` cannot
   be dropped. This replaces `full_soundness_false`, which said soundness
   fails for EVERY `sym`: that was a theorem while an axiom was refuted, and
   is now false (item 1).
5. **`bridge`** (`Soundness/Bridge.lean`) and its corollaries
   **`provable_evalOpt`** (no hypothesis on any interpretation),
   **`full_provable_evalOpt`**, **`fragment_provable_evalOpt`** — the link
   to the project's evaluator: if the logic proves `t ≠ NIL` and `t` is
   `Evaluable`, then `evalOpt` converges on `t` to a non-`NIL` value in the
   empty world, in every environment binding `t`'s variables.
6. **The 15 agreement theorems** (`Soundness/Agree.lean`: `agree_<fn>`,
   `evalOpt_<fn>`, together `defined_agree`) — for 15 of the 16 functions the
   Kestrel logic DEFINES and the evaluator has no builtin for, `evalOpt`
   running ACL2's own definition converges, on every argument, to the value
   of the Lean function `ourStruct` interprets the symbol by. See "Defined
   functions" below.
7. **`bridge_defs`** (`Soundness/BridgeDefs.lean`) and its corollaries
   **`provable_evalOpt_defs`** / **`provable_evalOpt_kestrelWorld`**,
   **`full_provable_evalOpt_defs`**, **`fragment_provable_evalOpt_defs`** /
   **`fragment_provable_evalOpt_kestrelWorld`** — item 5 lifted to any world
   holding those definitions and to terms that may call the 15 functions:
   `evalOpt` runs the definitions.
8. **`memberSymbolName_diverges`** — a finding: for the 16th function,
   `MEMBER-SYMBOL-NAME`, the agreement statement is FALSE (docs/BUGS.md
   BUG-029).
9. **`ordLt_wf`** (`Soundness/Ordinal.lean`) — `O<` restricted to `O-P` is
   well-founded on `SExpr` (needed by the induction rule), by an order
   embedding into Mathlib's `ONote`.

Obligation count (11 rules + 33 formula axioms + 87 term axioms + `ordLt_wf`
+ `bridge` + 16 agreement statements + `bridge_defs` = 150):

| status | count | what |
| --- | --- | --- |
| proved for every `sym` (with `SymLayer`, and `BadAtomLeqInterp` for one axiom) | 129 | 11 rules, 33 formula axioms, 67 term axioms, `ordLt_wf`, `bridge`, 15 agreement theorems, `bridge_defs` |
| proved for the exhibited interpretation `symFull` | 20 | the symbol/package term axioms (`symPkgAxioms_interp`) |
| refuted | 1 | agreement for `MEMBER-SYMBOL-NAME` (a statement about the evaluator, not a Kestrel axiom) |
| assumed | 0 | |
| open (`sorry`) | 0 | |

So all 131 obligations of the Kestrel proof system (11 + 33 + 87) are
discharged: 111 for every `sym` as above, 20 for `symFull`.

Of the 67 term axioms proved for every `sym`, 1 (`booleanp-bad-atom<=`) is
proved for a concrete interpretation of a missing primitive chosen in this
work (`BadAtomLeqInterp`, below). The complex-number axioms are proved of
the model's own numbers: `square-of-i` and `imagpart-complex`, refuted until
docs/BUGS.md BUG-009 was fixed (2026-12-10), are `ax_SquareOfI` and
`ax_ImagpartComplex`, and `complex-definition`, `realpart-imagpart-elim`,
`realpart-complex` and `completion-of-complex` are about `Logic.complex`,
the evaluator's `COMPLEX` builtin. `coerce-inverse-2`, refuted until BUG-028
was fixed (2026-12-10: a string value is its list of character codes), is
`ax_CoerceInverse2`. The 20 symbol/package axioms hold for `symFull`, an
interpretation of five primitives the model does not have.

## Defined functions: `evalOpt` on ACL2's definitions

The Kestrel logic introduces 16 functions by definitional axioms that
`callBuiltin` does not carry. `ourStruct` interprets them by Lean functions
(`Ext.*`, table `defFn`, `Soundness/Interp.lean`), which are proved to satisfy
the Kestrel defining axioms (`ax_<X>Def`). In the pipeline these functions are
`World` entries: ACL2's own defuns, run by `evalOpt`.

**The definitions.** `Soundness/defs/ground-zero-defuns.txt` holds the 16
`(:DEFUN … :SOURCE :GROUND-ZERO)` records the instrumented ACL2 (`acl2/`, commit
in `ground-zero-defuns.meta`) emits for the capture book
`Soundness/defs/kestrel-defined.lisp`; `Soundness/defs/capture.sh` regenerates
the file, `capture.sh --check` compares it with a fresh capture (needs the ACL2
image; the Lean build does not). 12 of the 16 records are byte-identical to
records already in `acl2_samples/**/*.proof-log`; `BAD-ATOM`,
`MAKE-CHARACTER-LIST`, `MEMBER-SYMBOL-NAME` and `NO-DUPLICATESP-EQUAL` occur
in no corpus log. `Soundness/Defs.lean` has the same definitions as Lean data
(`kdef`, world `kestrelWorld`); `Soundness/DefsProvenance.lean` runs the
pipeline's own `ProofLog.parse`, `buildDevelopment` and `Development.toWorld`
on the records file at build time and checks (`#guard`) that the world they
produce has exactly `kestrelWorld`'s 16 entries.

The bodies are ACL2's NORMALIZED bodies (`(body fn t wrld)`), which is what
the pipeline evaluates: macros expanded (`cond`, `and`, `or`, `caar`, `+`),
constants quoted, `IF` tests re-oriented, guards absent. None uses `let`,
`lambda` or `mbe`.

**The theorems.** `HasKestrelDefs w` says a world holds these definitions and
defines nothing under a name `callBuiltin` answers for (the pipeline's
invariant: `Development.toWorld` drops snapshot defuns named in
`builtinNames`). `kestrelWorld` is an instance. For every such `w`:

    agree_<fn> : ∀ vs v, defFn sym "<FN>" vs = some v → ApplyConv w "<FN>" vs v
    evalOpt_O_P (a env) :
      ∃ N, ∀ n ≥ N, evalOpt n w env (Tm.call "O-P" [.quote a]).toSExpr = some (Ext.oP a)

where `ApplyConv w f vs v` is `∃ N, ∀ n ≥ N, applyFn n w f vs = some v` and
`applyFn` is literally what `evalOptStep` does with a function symbol once its
arguments are values (world definition first: formals bound, body evaluated;
else `callBuiltin`). The recursive ones (`ACL2-COUNT`, `O<`, `O-P`,
`MEMBER-EQUAL`, `NO-DUPLICATESP-EQUAL`, `CHARACTER-LISTP`, `SYMBOL-LISTP`,
`MAKE-CHARACTER-LIST`) are by strong induction on a size of the measured
argument (`agree_schema`).

| function | Kestrel axiom vs ACL2's body as captured | agreement |
| --- | --- | --- |
| `ACL2-COUNT` | same shape; both have the complex branch, and so does `Ext.acl2Count` (it spells the recursion on `realpart`/`imagpart` with `Ext.ratCount`, the rational branch, to stay structural; `acl2Count_rational` relates the two). The induction measure is `szc`, under which a complex number is larger than its parts | proved |
| `BAD-ATOM` | axiom `(not (or …))`; body an `IF` nest ending `'NIL … 'T` | proved |
| `CHARACTER-LISTP` | same test `(consp l)`; `and` expanded | proved |
| `INTEGER-ABS` | same | proved |
| `LENGTH` | axiom names the symbol `LIST` by a term (`symList`, read through `SymLayer`); body has the constant `'LIST` | proved |
| `MAKE-CHARACTER-LIST` | axiom tests `(atom x)` and calls `(code-char 0)`; body tests `(consp x)`, branches swapped, the character constant folded in | proved |
| `MEMBER-EQUAL` | axiom tests `(atom lst)`; body `(consp lst)`, branches swapped | proved |
| `MEMBER-SYMBOL-NAME` | axiom tests `(not (consp l))`; body `(consp l)`, branches swapped; both call `SYMBOL-NAME` | **false** (below) |
| `NO-DUPLICATESP-EQUAL` | axiom tests `(atom l)` and returns the term `symT`; body `(consp l)`, swapped, constant `'T` | proved |
| `O-FINP` | axiom `(atom x)`; body `(IF (CONSP X) 'NIL 'T)` | proved |
| `O-FIRST-COEFF`, `O-FIRST-EXPT` | same (`cdar`/`caar` expanded) | proved |
| `O<` | axiom `(or (not (o-finp y)) (< x y))` and `(not (equal …))` tests; body `(IF (O-FINP Y) (< X Y) 'T)` and the `not`s removed by swapping branches (source `=` is `EQUAL` in the body) | proved |
| `O-P` | axiom one `and` with `(not (equal 0 …))`; body nested `IF`s with `(IF (EQUAL '0 …) 'NIL …)` (source `eql` is `EQUAL` in the body) | proved |
| `O-RST` | same | proved |
| `SYMBOL-LISTP` | axiom tests `(atom lst)`; body `(consp lst)`, swapped (source `eq` is `EQUAL` in the body) | proved |

No difference in VALUE between a Kestrel axiom and ACL2's body was found for
the 15: each `Ext` function satisfies the axiom and is what `evalOpt` computes
from the body.

**`MEMBER-SYMBOL-NAME` (finding).** Its body calls the ACL2 primitive
`SYMBOL-NAME`, which has no defun (so no world entry) and is not in
`callBuiltin`. `memberSymbolName_diverges`: in a world that holds the
definition and does not define `SYMBOL-NAME`, `evalOpt` returns `none` at
EVERY fuel on a cons list argument. On a non-cons it converges to the `Ext`
value `NIL` (`memberSymbolName_atom`). The fault is the evaluator's primitive
table, not `Ext` (which satisfies the Kestrel axiom for any `sym`) and not the
captured definition. So for this function the soundness result remains about
the Lean stand-in `Ext.memberSymbolName sym` only, and terms calling it are
outside `bridge_defs`.

**Lifted bridge.** `EvaluableDefs t`: every call in `t` is a 3-argument `IF`, a
`callBuiltin` entry at that arity, or one of the 15 functions at its arity
(`definedSig`). `bridge_defs`: for such `t` and any `HasKestrelDefs` world,
`evalOpt` converges to the Tarski value. `provable_evalOpt_defs`: if
the Kestrel logic proves `t ≠ NIL`, then `evalOpt`
converges on `t` to a non-`NIL` value in that world. `Evaluable t →
EvaluableDefs t`, so builtin-only terms are covered in these worlds too; the
empty-world theorems of item 5 are unchanged.

Dispatch order matters to the statement and is handled, not assumed away:
`evalOptStep` tries the special forms `QUOTE`/`IF`/`LET`/`LET*`, then the world
definition, then `callBuiltin`, all by NAME; `ourFn` tries `IF`, then
`callBuiltin`, then `defFn`. They agree on `EvaluableDefs` terms because the
world shadows no builtin (`HasKestrelDefs.noShadow`) and none of the 15 names
is a builtin or a special form (`defined_agree`).

## What is refuted (findings about the model)

No Kestrel axiom is refuted. `square-of-i` and `imagpart-complex` were,
until the value universe gained complex rationals (docs/BUGS.md BUG-009);
`coerce-inverse-2` was, while strings were Unicode `String`s (docs/BUGS.md
BUG-028). All three are proved (`ax_SquareOfI`, `ax_ImagpartComplex`,
`ax_CoerceInverse2`); the `not_ax_*` theorems, `refutedTermAxioms` and
`coreTermAxioms` no longer exist.

About the evaluator rather than `ourStruct` (`Soundness/Agree.lean`):

- `memberSymbolName_diverges` — `evalOpt` cannot run ACL2's
  `MEMBER-SYMBOL-NAME` on a cons: no `SYMBOL-NAME` primitive (docs/BUGS.md
  BUG-029).

About interpretations (`Soundness/Target.lean`):

- `soundness_fails_without_list` — an interpretation that does not read the
  term `'LIST` as the model's `LIST` symbol is not a model of the logic.

## What is assumed

Nothing, in the headline. `ourStruct sym` takes a parameter `sym`
interpreting every function symbol the model has nothing to say about; the
theorems of `Soundness/Target.lean` are stated for every `sym` in three
classes, and `symFull` is in all three (`symPkg_satisfiable`):

- `SymLayer sym` (4 facts): the terms the Kestrel axioms use for the symbols
  `T`, `NIL`, `LIST`, `STRING` denote the model's values for them.
- `BadAtomLeqInterp sym` (1 fact): `(BAD-ATOM<= x y)` is `T` or `NIL`. This
  is the content of `booleanp-bad-atom<=`, the only axiom that uses it, and
  not part of the model. The three `BAD-ATOM<=` order axioms hold for every
  `sym` because the universe has no bad atoms. `symFull` reads it as `T`. (Until 2026-12-11 the
  class was `ComplexBadAtomInterp` and also fixed `COMPLEX`, which is now the
  evaluator's builtin.)
- `SymPkgAxioms sym` (20 fields): the Kestrel axioms about `SYMBOL-NAME`,
  `SYMBOL-PACKAGE-NAME`, `INTERN-IN-PACKAGE-OF-SYMBOL`, `PKG-WITNESS`,
  `PKG-IMPORTS` are valid.

`symWitness` satisfies the first two. What stands in for an assumption is
the CHOICE of `symFull`: the headline is about a structure whose
symbol/package primitives and `BAD-ATOM<=` are `symFull`'s, not the
model's (the model has none).

## The symbol/package layer: solved by refusal, not by remodelling

Files: `Soundness/Symbols.lean` (what every interpretation is forced to do),
`SymInterp.lean` (the reading), `SymAxioms.lean` (19 axioms, any import
list), `SymNames.lean` (names as ACL2 strings), `SymImports.lean` (the
Kestrel import list), `SymTarget.lean` (the 20th axiom and the statements).

**The question.** The model has no `SYMBOL-NAME`, `SYMBOL-PACKAGE-NAME`,
`INTERN-IN-PACKAGE-OF-SYMBOL`, `PKG-WITNESS`, `PKG-IMPORTS`; `evalOpt`
returns `none` on them (docs/BUGS.md BUG-029). Its value universe holds each
imported symbol twice (BUG-013). Can the Kestrel symbol/package axioms be
accommodated without changing the model?

**What every interpretation is forced to do** (`Symbols.lean`, and
`nil_package_forced` / `no_empty_package` in `SymTarget.lean`; proved for
every `sym` satisfying the named axioms):

- `symbol_unique`: (symbol name, package name) identifies a symbol value;
- `list_symbol_forced`, `literal_reading_refuted`: the model's `LIST` value
  (package field `"ACL2"`) has package name `"COMMON-LISP"`, so the `package`
  field cannot be read as `SYMBOL-PACKAGE-NAME`;
- `commonLisp_LIST_relabelled`: the value `COMMON-LISP::LIST` cannot be the
  symbol `COMMON-LISP::LIST`;
- `no_empty_package`: no symbol has package name `""`, so a value with
  package field `""` cannot be read literally either.

**The reading** (`SymInterp.lean`). Every symbol value gets a
(package name, name) label; the name is always the value's own name, and
`intern-in-package-of-symbol` returns the value with a given label
(`mk_spec`, `mk_label`: labels and values correspond one to one).

**Names as ACL2 strings** (`SymNames.lean`). Labels are pairs of Lean
`String`s, as the fields of a symbol value are; an ACL2 string is a byte
list (BUG-028), and there are Lean `String`s that are not one (BUG-033).
`SYMBOL-NAME` must return an ACL2 string for every symbol value and
`INTERN-IN-PACKAGE-OF-SYMBOL` must invert it on every ACL2 string, so the
primitives pass between the two by a bijection `nameBytes` / `nameStr`: one
byte per character on ASCII names (`nameBytes_ascii`, `nameStr_ascii`), and
SOME bijection between the non-ASCII Lean strings and the non-ASCII byte
lists, obtained by `Classical.choice` from both being countably infinite.
The code-point reading cannot be kept on all Latin-1 names: it already maps
them onto all the byte lists, leaving no ACL2 string for a name with a code
point above 255. So a symbol value whose name has a non-ASCII character has
an unspecified non-ASCII `SYMBOL-NAME` under `symFull`, and the constant
with a non-ASCII name denotes an unspecified value. The reader refuses
non-ASCII symbol tokens (BUG-033), so no reader-produced value is affected.

| value | package name | |
| --- | --- | --- |
| `NIL` | `COMMON-LISP` | natural |
| a keyword | `KEYWORD` | natural |
| package field `ACL2`, name imported, not `NIL` | `COMMON-LISP` | natural |
| package field `ACL2`, name not imported | `ACL2` | natural |
| package field `COMMON-LISP`, name not imported | `COMMON-LISP` | natural |
| any other package field that is not a string of `j`s | that field | natural |
| package field `ACL2`, name `NIL` (a second `NIL`) | `j` | relabelled |
| package field `COMMON-LISP`, name imported (a second `CAR`) | `j` | relabelled |
| package field `""` or `j…j` | one more `j` (two more if the name is that of a value in the two rows above) | relabelled |

The relabelled rows are a Hilbert-hotel shift along the package names `j`,
`jj`, …, which no ACL2 package can have (`defpkg` rejects `""` and lower
case) and the project's reader cannot produce (it upcases package prefixes
and rejects an empty one; `upcased_not_chain`). `labelPkg_natural` states
the natural rows. `PKG-IMPORTS` is the listed `COMMON-LISP` symbols for
`"ACL2"` and `NIL` for every other argument; `PKG-WITNESS` of a non-empty
string `p` is the value labelled `(p, "ACL2-PKG-WITNESS")`.

**What is proved.**

- `symPkgAxioms_interp`, `symLayer_interp`, `badAtomLeq_interp`: under
  this reading all 20 axioms hold, and `T`/`NIL`/`LIST`/`STRING` denote the
  model's values; any interpretation `base` of the remaining symbols can be
  kept.
- `soundness_symFull`, `full_holds_not_refutable`: soundness and
  non-refutation for the full Kestrel logic (the headline).
- `symFree_not_refutable` (conservativity): a formula that calls none of
  the five primitives nor `MEMBER-SYMBOL-NAME` (`FSymFree`) has the same truth
  value under every interpretation of them (`holds_interp_symFree`); if it
  holds in the model at some valuation, its negation is not provable, the 20
  symbol/package axioms included. `symFree_subst_not_refutable` is the same
  for such a formula with terms (e.g. quoted symbol constants) substituted
  for variables, the variables being valued at what those terms denote.
- `symbol_const_reader` (natural on reader-produced values): the quoted
  constant with package bytes `P` and name bytes `N` (a Kestrel term built
  from `intern-in-package-of-symbol` and `pkg-witness`) denotes the value the
  project's reader produces for `p::n`, where `p = nameStr P` and
  `n = nameStr N` (for ASCII `P`, `N`: their own spelling), unless `p` is a string of `j`s, or
  `p` is `COMMON-LISP` and `n` is an imported name other than `NIL`/`T`.
  `symbol_const_reader_ascii`: the same with `dec` (the code-point reading)
  for ASCII `P`, `N`, the statement as it stood before BUG-028 was fixed.
  `symbol_const_reader_upcased`: for every package prefix the reader can
  produce, only the second exception remains. `symbol_const_acl2`: for a bare
  or `ACL2::`-prefixed symbol there is no exception, for every name and
  every import list.
- `symbol_const_cl_imported` (where it fails): the constant
  `COMMON-LISP::CAR` denotes the model's `CAR`, which is not the value the
  reader produces for the spelling `common-lisp::car`.

**What has to be refused.** For the guarantee to cover everything the
pipeline can produce:

1. calls of the five primitives and of `MEMBER-SYMBOL-NAME` in accepted
   terms. The evaluator already refuses the five (returns `none`), and
   `MEMBER-SYMBOL-NAME` fails on them (`memberSymbolName_diverges`);
2. in the reader, a `COMMON-LISP::` prefix on an imported name other than
   `NIL`/`T` (it yielded a second, distinct `CAR`: BUG-013's open row).
   **Implemented 2026-12-11**, more broadly than needed: the reader refuses
   every package prefix other than `acl2::` (docs/BUGS.md BUG-035), so it
   needs no import list, and it produces no `COMMON-LISP::` spelling of any
   name. The refusal is in the reader, a `partial def`: it is checked by
   `#guard`s on samples (`Soundness/SymTarget.lean`, `Tests/ParserTest.lean`)
   and the differential corpus, not by a theorem. Values with other package
   fields can still be built directly; the reader no longer yields them.

**The import list.** The construction is parametric in the list; it needs
`ImportOK` (no repeated name, `NIL` and `T` imported, `ACL2-PKG-WITNESS` not
imported) and, for `SymLayer`, that `LIST` and `STRING` are imported
(`SymImports.lean`, checked by kernel evaluation of the Kestrel list, so the
proof follows a corrected list). The Kestrel list has 973 names and matches
ACL2 master after 2026-10-19; the ACL2 this project's image is built from
(the 8.7 release plus instrumentation) still imports 978, the extra five
being `ABS`, `CODE-CHAR`, `COERCE`, `EXPT` and `SIGNUM`. So the result is
about the later logic, in which those five are `ACL2`-package symbols with
their own definitions, while the image, proof logs and differential tests
treat them as `COMMON-LISP` symbols. Nothing in the construction depends on
the five, and the model cannot observe the difference: the evaluator
refuses the package primitives and the reader accepts no `COMMON-LISP::`
spelling. Not checked: that the later definitions of the five compute the
values the builtins were tested against. The gap closes when the fork is
merged with a post-October-2026 ACL2 (`TODO.md`).

**What this is not.** A soundness result obtained by choosing an
interpretation. It is not a claim that the
model implements the symbol/package primitives (it implements none of them),
nor that `symFull` is ACL2's reading: on the relabelled values it is not, and
its `PKG-IMPORTS` and `PKG-WITNESS` answer for every string as if it named a
package with no imports. `readerSym` is a transcription of the reader's
package-prefix branch as it stood before 2026-12-11 (the reader is a
`partial def`); the reader now yields `readerSym p n` only for `p = "ACL2"`
and refuses every other prefix, which `#guard`s check on samples, not a
theorem. The bridge theorems
(`Evaluable`, `EvaluableDefs`) still do not cover terms containing quoted
symbol constants: those are calls of `intern-in-package-of-symbol`.

Symbol and package NAMES are still Lean `String` fields, not ACL2 strings
(docs/BUGS.md BUG-033): the universe has symbol values whose names hold code
points above 255. `symFull` reads them through `nameBytes` (above).
`LiteralSymbols` (`Symbols.lean`) reads the fields through `strLit` (exact
on ASCII names); `literal_reading_refuted` does not depend on that choice
beyond the names `"LIST"`, `"ACL2"` and `"COMMON-LISP"`.

## What this does and does not establish about ACL2Lean

It establishes that the project's VALUE UNIVERSE and PRIMITIVES (`SExpr`,
`Logic.if_`, the `callBuiltin` table, and the Lean functions `Ext.*` for the
16 Kestrel-defined functions), together with `symFull`'s reading of the five
symbol/package primitives and of `BAD-ATOM<=`, are a model of the Kestrel
ACL2 logic: every formula that logic proves is valid there, and no formula
valid there can be refuted by it. It establishes that `evalOpt` running
ACL2's definitions of 15 defined functions computes the functions that
reading uses; and that for `EvaluableDefs` terms the evaluator, in a world
holding those definitions, agrees with that reading — so a Kestrel-provable
`t ≠ NIL` over such a term evaluates to non-`NIL` (`provable_evalOpt_defs`).

It does not establish:

- that the model implements the symbol/package primitives or `BAD-ATOM<=`.
  It implements none of them: the evaluator returns `none` on the five
  (BUG-029), and `symFull` is a reading exhibited in this library, natural on
  the values the reader produces except for one spelling (the section
  above) and arbitrary on names with non-ASCII characters;
- anything about terms outside `Evaluable` / `EvaluableDefs` in the
  evaluator: in particular a quoted symbol constant is a call of
  `intern-in-package-of-symbol`, so the evaluator-form theorems do not cover
  terms containing one;
- anything about `evalOpt` on `MEMBER-SYMBOL-NAME` beyond the divergence
  above, or on any world function other than the 15: user defuns, `let`,
  `lambda` and the other special forms are outside `EvaluableDefs`;
- that a world the pipeline builds from a full proof log satisfies
  `HasKestrelDefs`. The instance is proved for `kestrelWorld`, and
  `kestrelWorld` is checked (by `#guard`, not by a theorem) to be what
  `Development.toWorld` builds from the 16 captured records. For a larger
  world the two fields are lookups, decidable per world; `noShadow` also
  relies on `builtinNames` listing every `callBuiltin` arm, which the main
  project checks by script (`scripts/check-no-shadow.sh`), not in Lean;
- that the captured bodies are ACL2's definitions, beyond the capture itself:
  the records come from the instrumented fork's emission
  (`emit-ground-zero-defuns`, `acl2/ld.lisp`), which is our code;
- anything about the replay pipeline, proof logs, or the faithfulness of the
  Kestrel formalisation to ACL2 itself;
- anything about package-qualified dispatch: `ourStruct` interprets a function
  symbol by its NAME, ignoring the package. The evaluator did the same until
  2026-12-11 (BUG-017); it now gives a builtin or special-form meaning only
  to an ACL2-package symbol. The two agree on the terms the bridge covers,
  whose function symbols `toSym` places in the ACL2 package.

## Layout

`Semantics.lean` (Tarski semantics) → `Rules.lean` (`soundness_from`: the 11
rules, any structure) → `Interp.lean` (`ourStruct`) → `Eval.lean`, `Prims.lean`,
`Arith.lean` (numbers as pairs over `ℚ`), `Strings.lean` → `Axioms.lean` (one obligation
per Kestrel axiom) → `Symbols.lean`, `Ordinal.lean`, `Bridge.lean`;
`Symbols.lean` → `SymInterp.lean`, `SymNames.lean` → `SymAxioms.lean` →
`SymImports.lean`;
`Conv.lean` (oracle evaluation of first-order terms) → `Defs.lean` (ACL2's
definitions, `kestrelWorld`) → `DefsProvenance.lean` (checks against the
capture in `defs/`) and `Agree.lean` (agreement) → `BridgeDefs.lean` →
`Target.lean` (statements for every interpretation) → `SymTarget.lean` (the
exhibited interpretation and the headline) → `Audit.lean`.

## Known warnings

The build prints "imports … from package `mathlib`, which is designed for use
with the module system" once per direct Mathlib import in a non-`module` file
(ours and the Kestrel library's). They cannot be removed here: a `module` file
may only import modules, and these files import the project's core, which is
not one.
