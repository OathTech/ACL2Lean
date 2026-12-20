# Independent validation of the 21 mirror products

An independent re-check that the project's 21 mirror products (the theorems
in `ACL2Lean/MirrorProofs/`: 6 Basics, 15 Sorting) prove the statements they
claim from the three standard axioms. It uses `lake comparator`, which is
built into Lake since v4.35 and never runs the project's tactics or macros
when judging: it compares and replays exported proof terms.

    just validate-products                           # the real run
    just validate-products --inadvisably-no-sandbox  # diagnosis inside another sandbox

Both run, from the repository root,
`lake comparator --config validation/comparator-config.json`. The comparator
starts its own `bwrap` sandbox, which cannot start inside another sandbox, so
a result is claimed only from the first form run outside any other sandbox.

## Status (Lean v4.35.0, 2026-12-20)

- Passes under the comparator's own sandbox: run by the owner outside the
  development sandbox on 2026-12-20 at `8faf9b3` (`Your solution is okay!`:
  statement match, axiom check, nanoda and the Lean kernel accept all 21).
  It also passes with `--inadvisably-no-sandbox`. The previous layout (a separate Lake workspace in this directory
  that reached the project's build through symlinks) could not pass it: the
  sandbox sees only the workspace it is run in, so the links dangled.
- Known hazard: the pass depends on an accident of ordering. The toolchain's
  `leanchecker --from-export` can replay a declaration before `String.ofList`
  and `Char.ofNat` are in the environment, and then rejects a valid proof that
  needs a string literal expanded, which every `Symbol` literal's canonicity
  proof does. Whether that happens is fixed by the hashes of the constant
  names in the export, so it can change with any change to the products'
  proofs; it was red on 2026-12-10 on an earlier tree. The defect can only
  reject, never accept. The signature is nanoda accepting and then
  `Lean default kernel rejected the solution`. Repro, cause, how to tell it
  from a real rejection, and a draft upstream report:
  `docs/notes/2026-12-12_leanchecker-replay-order.md`.

## The files

- `Challenge.lean`: the statement side. It imports the project's two mirror
  spec modules, `ACL2Lean.Mirrors.Basics` and `ACL2Lean.Mirrors.Sorting`, and
  states the 21 products in namespace `Validation` as `theorem … := sorry`
  (14 sorting at `Int`, `permWitness_complete` at `Option Int`, 6 basics at
  `Int`). It also restates the one `TotalOrder Int` instance the sorting
  statements bind, copied from `ACL2Lean/MirrorProofs/OrderBridge.lean`,
  because importing that module would bring the proof side into the statement.
- `Solution.lean`: imports `ACL2Lean.MirrorProofs.Basics` and
  `ACL2Lean.MirrorProofs.Sorting` and restates the 21 under the `Validation`
  names, each proof an alias of the project product.
- `comparator-config.json`: the two modules, the 21 theorem names,
  `permitted_axioms = ["propext", "Quot.sound", "Classical.choice"]`,
  `enable_nanoda = true`.

`Challenge` and `Solution` are libraries of the root Lake workspace
(`lakefile.toml`, `srcDir = "validation"`). Neither is a default target and no
module imports either, so `lake build`, `just ci` and `lake check` (which
build and export default targets only) never build `Challenge` and never see
its `sorry`s. Only `lake comparator` builds them. Building `Challenge` needs
the two spec modules and the core prelude and nothing else (5 jobs, no
Mathlib, no replay pipeline); building `Solution` needs what the two
MirrorProofs modules need.

## What is checked

1. Both modules are built and exported (`leanexport`) for the 21 theorems, the
   permitted axioms and the kernel's primitive constants.
2. Statement match: every constant reachable from the 21 challenge statements
   is identical in the two exports.
3. Axioms: the 21 proofs use only `propext`, `Quot.sound`,
   `Classical.choice` (so no `sorryAx`, no `Lean.ofReduceBool`).
4. Kernel replay of the solution's export from an empty environment, by
   nanoda (`nanoda_bin`, bundled with the toolchain) and by Lean's kernel
   (`leanchecker --from-export`).

In the comparator's sandbox the build and export see the workspace and the
toolchain and none of the user's other files; everything the two libraries
need (sources, `.lake/packages`, the proof logs) is inside the workspace.

## What the statement comparison rests on

The trusted statement is `Challenge.lean` together with the two spec modules
it imports. Those are the project's own files, and the same compiled modules
are in the solution's import closure. So step 2 establishes that each
`Solution` theorem has exactly the type `Challenge.lean` writes down over the
project's spec, and that the restated `TotalOrder Int` instance is the
project's. It does not compare the spec against an independent copy of
itself.

Until 2026-12-12 the challenge was built from byte-identical copies of the two
spec files in a separate workspace. A copy identical to the original adds no
second reading of the definitions; what it gave, and what is given up:

- A change to a spec file made the comparison fail until the copy was
  updated, a tripwire on spec edits. Spec edits are now visible only in git
  history and review.
- The challenge could be built with no project checkout around it. It still
  needs nothing but the two spec files, but is built as part of this
  workspace.

What is kept: the reader of the challenge reads zero-import Lean
(`just check-mirrors-pure` enforces that for the spec modules), and the
comparison, the theorem list, the permitted axioms and both kernels are
unchanged.

## Trust boundaries

Established, independently of the project's own elaboration: the 21 named
theorems, as stated in `Challenge.lean` over the mirror specs, have proofs
accepted by two independent kernels from exactly
`{propext, Quot.sound, Classical.choice}`.

Not established: that each product is the named ACL2 theorem, or that its
proof retraces ACL2's recorded reasoning. Those are not kernel properties;
they rest on provenance, pins, seam and axiom gates and review.

The sandbox defends a judge against a hostile submission. Here the project
validates its own artifacts, and the properties consumed (steps 2 to 4) are
established from the exports. Do not harden it.

## Negative control

On this layout (2026-12-12, unsandboxed), with `app_assoc_int` in
`Challenge.lean` restated at `Nat` while the solution proves it at `Int`, the
recipe exits 1 with
`Challenge and solution theorem statement do not match: 'Validation.app_assoc_int'`.
The file was restored afterwards.

## History

- 2026-08-19: harness landed with the standalone `leanprover/comparator`,
  `lean4export`, `nanoda_lib` and `landrun` at Lean v4.33.0, in its own Lake
  workspace; clean runs on 2026-08-19 and 2026-12-09.
- 2026-12-10: Lean v4.35.0; the recipe moved to Lake's built-in
  `lake comparator`; red.
- 2026-12-12: cause of the red identified (the replay-order defect above);
  harness moved into the root workspace.
