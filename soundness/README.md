# soundness/ — this project's ACL2 model versus the Kestrel ACL2 logic

A separate Lake workspace (Lean v4.35.0 + Mathlib) relating this project's
model of ACL2 (`ACL2Lean/Syntax.lean`, `Logic.lean`, `EvalOpt.lean`, compiled
from the parent directory, unmodified) to the Kestrel Institute's Lean
formalisation of the ACL2 logic (`acl2-in-lean`, pinned in `lakefile.toml`).

The Kestrel library is a proof system (terms, formulas, 33 formula axioms, 87
term axioms, 11 rules) with no semantics. This workspace adds a Tarski
semantics for its syntax (`Soundness/Semantics.lean`), reads this project's
value universe `SExpr` and primitives as a structure for it (`ourStruct sym`,
`Soundness/Interp.lean`), and asks: is every provable formula valid there?

**This is a partial result.** The statements are in `Soundness/Target.lean`.

## What is proved

Build: `cd soundness && lake build` (on the devbox: `capped lake build`).
There is no `sorry`, `axiom` or `native_decide` in `Soundness/`.
`Soundness/Audit.lean` prints `#print axioms` for the theorems below and for
every per-axiom obligation; each line should read
`[propext, Classical.choice, Quot.sound]`.

1. **`full_soundness_false`** — soundness for the FULL Kestrel logic is false
   for the model, for every interpretation of the primitives the model lacks.
2. **`soundness_fragment`**, **`soundness_fragment_exists`** — unconditional.
   For the Kestrel logic with all 11 rules, all 33 formula axioms and 64 of
   the 87 term axioms (`provedTermAxioms`: all but the 3 refuted and the 20
   symbol/package axioms), every formula provable from valid assumptions is
   valid in `ourStruct symWitness`.
3. **`soundness_core`** — conditional. For the logic minus only the 3 refuted
   axioms (`coreTermAxioms`, 84 term axioms), the same holds in `ourStruct
   sym` for any `sym` satisfying three assumptions, one of which
   (`SymPkgAxioms sym`: the 20 symbol/package axioms hold) nobody has shown
   to be satisfiable.
4. **`bridge`** (`Soundness/Bridge.lean`) and its corollaries
   **`fragment_provable_evalOpt`** / **`core_provable_evalOpt`** — the link to
   the project's evaluator: if the logic proves `t ≠ NIL` and `t` is
   `Evaluable`, then `evalOpt` converges on `t` to a non-`NIL` value in the
   empty world, in every environment binding `t`'s variables.
5. **`ordLt_wf`** (`Soundness/Ordinal.lean`) — `O<` restricted to `O-P` is
   well-founded on `SExpr` (needed by the induction rule), by an order
   embedding into Mathlib's `ONote`.

Obligation count (11 rules + 33 formula axioms + 87 term axioms + `ordLt_wf`
+ `bridge` = 133):

| status | count | what |
| --- | --- | --- |
| proved | 110 | 11 rules, 33 formula axioms, 64 term axioms, `ordLt_wf`, `bridge` |
| refuted | 3 | `square-of-i`, `imagpart-complex`, `coerce-inverse-2` |
| assumed | 20 | the symbol/package term axioms (`SymPkgAxioms`) |
| open (`sorry`) | 0 | |

Of the 64 proved term axioms, 5 are proved for a concrete interpretation of
two missing primitives chosen in this work (`ComplexBadAtomInterp`, below).

## What is refuted (findings about the model)

Each is false in `ourStruct sym` for every `sym` and proved so in
`Soundness/Axioms.lean`:

- `not_ax_SquareOfI`, `not_ax_ImagpartComplex` — the value universe has no
  complex numbers (docs/BUGS.md BUG-009).
- `not_ax_CoerceInverse2` — strings are Unicode `String`s and `coerce`
  truncates code points to bytes (docs/BUGS.md BUG-028). Needs `SymLayer sym`.

## What is assumed

`ourStruct sym` takes a parameter `sym` interpreting every function symbol
the model has nothing to say about. The theorems constrain it by three
classes:

- `SymLayer sym` (4 facts): the terms the Kestrel axioms use for the symbols
  `T`, `NIL`, `LIST`, `STRING` denote the model's values for them.
- `ComplexBadAtomInterp sym` (2 equations): `(COMPLEX x y) = (fix x)` and
  `(BAD-ATOM<= x y) = T`. An interpretation chosen here, not part of the
  model. `COMPLEX` cannot be faithful without complex numbers; this choice
  satisfies the 4 `COMPLEX` axioms that are not refuted. The three
  `BAD-ATOM<=` order axioms hold for every `sym` because the universe has no
  bad atoms.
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

## What this does and does not establish about ACL2Lean

It establishes that the project's VALUE UNIVERSE and PRIMITIVES (`SExpr`,
`Logic.if_`, the `callBuiltin` table) satisfy the stated part of the Kestrel
logic, and that for `Evaluable` terms the evaluator agrees with that reading.

It does not establish:

- anything about the 3 refuted axioms (the model is NOT a model of the full
  logic) or, unconditionally, about the 20 symbol/package axioms;
- anything about functions defined in a `World`. `bridge` is for the empty
  world and for terms built from `IF` and `callBuiltin` primitives only. The
  16 functions the Kestrel logic introduces by definitional axioms and
  `callBuiltin` lacks (`O-P`, `O<`, `ACL2-COUNT`, `MEMBER-EQUAL`, …) are
  interpreted by Lean functions written here (`Ext`, `Soundness/Interp.lean`);
  their agreement with `evalOpt` running the corresponding defuns is not
  proved;
- anything about the replay pipeline, proof logs, or the faithfulness of the
  Kestrel formalisation to ACL2 itself;
- anything about package-qualified dispatch: `ourStruct` interprets a function
  symbol by its NAME, ignoring the package, as the evaluator does (BUG-017).

## Layout

`Semantics.lean` (Tarski semantics) → `Rules.lean` (`soundness_from`: the 11
rules, any structure) → `Interp.lean` (`ourStruct`) → `Eval.lean`, `Prims.lean`,
`Arith.lean` (numbers as `ℚ`), `Strings.lean` → `Axioms.lean` (one obligation
per Kestrel axiom) → `Symbols.lean`, `Ordinal.lean`, `Bridge.lean` →
`Target.lean` (statements) → `Audit.lean`.

## Known warnings

The build prints "imports … from package `mathlib`, which is designed for use
with the module system" once per direct Mathlib import in a non-`module` file
(ours and the Kestrel library's). They cannot be removed here: a `module` file
may only import modules, and these files import the project's core, which is
not one.
