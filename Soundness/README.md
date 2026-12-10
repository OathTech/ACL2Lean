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

**This is a partial result.** The statements are in `Soundness/Target.lean`.

## What is proved

Build: `lake build Soundness` from the repo root.
There is no `sorry`, `axiom` or `native_decide` in `Soundness/`.
`Soundness/Audit.lean` prints `#print axioms` for the theorems below and for
every per-axiom obligation; each line should read
`[propext, Classical.choice, Quot.sound]`.

1. **`full_soundness_false`** — soundness for the FULL Kestrel logic fails
   for every interpretation of the primitives the model lacks under which
   the term `'LIST` does not denote the model's `LIST` symbol (witness: the
   definitional axiom of `LENGTH`). It used to be stated for every
   interpretation; the axioms that witnessed that are now proved.
2. **`soundness_fragment`**, **`soundness_fragment_exists`** — unconditional.
   For the Kestrel logic with all 11 rules, all 33 formula axioms and 67 of
   the 87 term axioms (`provedTermAxioms`: all but the 20
   symbol/package axioms), every formula provable from valid assumptions is
   valid in `ourStruct symWitness`.
   Its contrapositive is stated separately as **`holds_not_refutable`** /
   **`valid_not_refutable`**: a formula that holds in the model cannot have
   its negation proved in the fragment. (The converse of soundness, "true in
   the model implies provable", is not proved and cannot hold for all
   formulas; for ground evaluation facts it is open.)
3. **`soundness_core`** — conditional. For the full logic
   (`coreTermAxioms`, all 87 term axioms), the same holds in `ourStruct
   sym` for any `sym` satisfying three assumptions, one of which
   (`SymPkgAxioms sym`: the 20 symbol/package axioms hold) nobody has shown
   to be satisfiable.
4. **`bridge`** (`Soundness/Bridge.lean`) and its corollaries
   **`fragment_provable_evalOpt`** / **`core_provable_evalOpt`** — the link to
   the project's evaluator: if the logic proves `t ≠ NIL` and `t` is
   `Evaluable`, then `evalOpt` converges on `t` to a non-`NIL` value in the
   empty world, in every environment binding `t`'s variables.
5. **The 15 agreement theorems** (`Soundness/Agree.lean`: `agree_<fn>`,
   `evalOpt_<fn>`, together `defined_agree`) — for 15 of the 16 functions the
   Kestrel logic DEFINES and the evaluator has no builtin for, `evalOpt`
   running ACL2's own definition converges, on every argument, to the value
   of the Lean function `ourStruct` interprets the symbol by. See "Defined
   functions" below.
6. **`bridge_defs`** (`Soundness/BridgeDefs.lean`) and its corollaries
   **`fragment_provable_evalOpt_defs`** / **`core_provable_evalOpt_defs`** —
   item 4 lifted to any world holding those definitions and to terms that may
   call the 15 functions: `evalOpt` runs the definitions.
7. **`memberSymbolName_diverges`** — a finding: for the 16th function,
   `MEMBER-SYMBOL-NAME`, the agreement statement is FALSE.
8. **`ordLt_wf`** (`Soundness/Ordinal.lean`) — `O<` restricted to `O-P` is
   well-founded on `SExpr` (needed by the induction rule), by an order
   embedding into Mathlib's `ONote`.

Obligation count (11 rules + 33 formula axioms + 87 term axioms + `ordLt_wf`
+ `bridge` + 16 agreement statements + `bridge_defs` = 150):

| status | count | what |
| --- | --- | --- |
| proved | 129 | 11 rules, 33 formula axioms, 67 term axioms, `ordLt_wf`, `bridge`, 15 agreement theorems, `bridge_defs` |
| refuted | 1 | agreement for `MEMBER-SYMBOL-NAME` |
| assumed | 20 | the symbol/package term axioms (`SymPkgAxioms`) |
| open (`sorry`) | 0 | |

Of the 67 proved term axioms, 1 (`booleanp-bad-atom<=`) is proved for a
concrete interpretation of a missing primitive chosen in this work
(`ComplexBadAtomInterp`, below). The complex-number axioms are proved of the
model's own numbers: `square-of-i` and `imagpart-complex`, refuted until
docs/BUGS.md BUG-009 was fixed (2026-12-10), are `ax_SquareOfI` and
`ax_ImagpartComplex`, and `complex-definition`, `realpart-imagpart-elim`,
`realpart-complex` and `completion-of-complex` are about `Logic.complex`,
the evaluator's `COMPLEX` builtin, where they used to be about a placeholder.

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
`evalOpt` converges to the Tarski value. `fragment_provable_evalOpt_defs`: if
the logic (minus the 20 excluded axioms) proves `t ≠ NIL`, then `evalOpt`
converges on `t` to a non-`NIL` value in that world. `Evaluable t →
EvaluableDefs t`, so builtin-only terms are covered in these worlds too; the
empty-world theorems of item 4 are unchanged.

Dispatch order matters to the statement and is handled, not assumed away:
`evalOptStep` tries the special forms `QUOTE`/`IF`/`LET`/`LET*`, then the world
definition, then `callBuiltin`, all by NAME; `ourFn` tries `IF`, then
`callBuiltin`, then `defFn`. They agree on `EvaluableDefs` terms because the
world shadows no builtin (`HasKestrelDefs.noShadow`) and none of the 15 names
is a builtin or a special form (`defined_agree`).

## What is refuted (findings about the model)

False in `ourStruct sym` for every `sym` satisfying `SymLayer`, and proved so
in `Soundness/Axioms.lean`:

No Kestrel axiom is refuted. `square-of-i` and `imagpart-complex` were,
until the value universe gained complex rationals (docs/BUGS.md BUG-009);
`coerce-inverse-2` was, while strings were Unicode `String`s (docs/BUGS.md
BUG-028). A string value is now its list of character codes. All three are
proved (`ax_SquareOfI`, `ax_ImagpartComplex`, `ax_CoerceInverse2`).

And, about the evaluator rather than `ourStruct` (`Soundness/Agree.lean`):

- `memberSymbolName_diverges` — `evalOpt` cannot run ACL2's
  `MEMBER-SYMBOL-NAME` on a cons: no `SYMBOL-NAME` primitive. Not yet in
  docs/BUGS.md.

## What is assumed

`ourStruct sym` takes a parameter `sym` interpreting every function symbol
the model has nothing to say about. The theorems constrain it by three
classes:

- `SymLayer sym` (4 facts): the terms the Kestrel axioms use for the symbols
  `T`, `NIL`, `LIST`, `STRING` denote the model's values for them.
- `ComplexBadAtomInterp sym` (1 equation): `(BAD-ATOM<= x y) = T`. An
  interpretation chosen here, not part of the model; only
  `booleanp-bad-atom<=` uses it. The three `BAD-ATOM<=` order axioms hold for
  every `sym` because the universe has no bad atoms. The class keeps its
  name, but `COMPLEX` is no longer in it: `COMPLEX` is interpreted by the
  evaluator's builtin.
- `SymPkgAxioms sym` (20 fields): the Kestrel axioms about `SYMBOL-NAME`,
  `SYMBOL-PACKAGE-NAME`, `INTERN-IN-PACKAGE-OF-SYMBOL`, `PKG-WITNESS`,
  `PKG-IMPORTS` are valid. **Assumed, and not known to be satisfiable**
  together with `SymLayer`.

`symWitness` satisfies the first two, so results that need only those
(`soundness_fragment`) are unconditional.

## Evidence on the symbol/package question (`Soundness/Symbols.lean`)

Proved for every `sym` satisfying the named axioms:

- `symbol_unique`: (symbol name, package name) identifies a symbol value.
- `two_spellings_not_one_symbol`, `acl2_CAR_and_commonLisp_CAR`: the two
  distinct values the universe has for an imported COMMON-LISP symbol
  (package field `"ACL2"` and package field `"COMMON-LISP"`, BUG-013) cannot
  both be read as the same symbol.
- `list_symbol_forced`, `literal_reading_refuted`: the model's `LIST` value
  (package field `"ACL2"`) must have package name `"COMMON-LISP"`, so reading
  the `package` field as `SYMBOL-PACKAGE-NAME` is impossible.
- `commonLisp_LIST_relabelled`: the value `COMMON-LISP::LIST` must be given a
  (name, package name) other than `("LIST", "COMMON-LISP")`.

So an interpretation satisfying `SymPkgAxioms` and `SymLayer`, if one exists,
has to relabel values. Whether one exists is not proved either way here.

Symbol and package NAMES are still Lean `String` fields, not ACL2 strings
(docs/BUGS.md BUG-033): the universe has symbol values whose names hold code
points above 255. `LiteralSymbols` reads the fields through `strLit` (exact
on ASCII names); the theorems above do not depend on that choice beyond the
names `"LIST"`, `"ACL2"` and `"COMMON-LISP"`.

## What this does and does not establish about ACL2Lean

It establishes that the project's VALUE UNIVERSE and PRIMITIVES (`SExpr`,
`Logic.if_`, the `callBuiltin` table) satisfy the stated part of the Kestrel
logic; that `evalOpt` running ACL2's definitions of 15 defined functions
computes the functions that reading uses; and that for `EvaluableDefs` terms
the evaluator, in a world holding those definitions, agrees with that reading.

It does not establish:

- unconditionally, anything about the 20 symbol/package axioms (no
  interpretation satisfying them is exhibited here);
  logic) or, unconditionally, about the 20 symbol/package axioms;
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
  symbol by its NAME, ignoring the package, as the evaluator does (BUG-017).

## Layout

`Semantics.lean` (Tarski semantics) → `Rules.lean` (`soundness_from`: the 11
rules, any structure) → `Interp.lean` (`ourStruct`) → `Eval.lean`, `Prims.lean`,
`Arith.lean` (numbers as pairs over `ℚ`), `Strings.lean` → `Axioms.lean` (one obligation
per Kestrel axiom) → `Symbols.lean`, `Ordinal.lean`, `Bridge.lean`;
`Conv.lean` (oracle evaluation of first-order terms) → `Defs.lean` (ACL2's
definitions, `kestrelWorld`) → `DefsProvenance.lean` (checks against the
capture in `defs/`) and `Agree.lean` (agreement) → `BridgeDefs.lean` →
`Target.lean` (statements) → `Audit.lean`.

## Known warnings

The build prints "imports … from package `mathlib`, which is designed for use
with the module system" once per direct Mathlib import in a non-`module` file
(ours and the Kestrel library's). They cannot be removed here: a `module` file
may only import modules, and these files import the project's core, which is
not one.
