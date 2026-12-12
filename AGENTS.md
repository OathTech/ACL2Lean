# ACL2Lean

ACL2-to-Lean 4 bridge: ACL2 theorems are imported as kernel-checked Lean proofs.
Lean's kernel is the only trust anchor; ACL2 is an untrusted proof-search oracle.
Fidelity is the product: a proof the kernel accepts but that does not retrace
ACL2's recorded reasoning does not count.

These rules add to the global instructions. Each was set by the owner; changing
one is a proposal to the owner, not an edit. When and by whom each was decided
is recorded in `docs/DECISIONS.md`; add new decisions there, not here.

## Where things are

- `docs/OVERVIEW.md`: pipeline, trust model, setup, commands, limitations.
- `docs/LEXICON.md`: canonical vocabulary; wins over any dated doc.
- `docs/plans/2026-09-05_master-plan.md`: the governing plan. Arc charters are
  in `docs/plans/`.
- `docs/notes/2026-07-22_pattern-map.md`: coverage source of truth. Consult it
  before building support for a new ACL2 situation;
  `docs/notes/2026-07-23_mapping-plan-impact.md` has the sequencing that follows
  from it.
- `docs/plans/2026-06-10_generality-design.md`: architecture reference (only its
  invariants bind; see below).
- `Soundness/`: the core model proved a model of the Kestrel ACL2 logic,
  under a stated reading of six functions it does not implement;
  `Soundness/README.md` says what is and is not covered.
- `docs/BUGS.md`: the single index of fidelity bugs. `TODO.md`: the live backlog.
- A doc with a date in its name is a record of that date, not current state.
- Read live counts off the artifacts (`Tests/driver-coverage.golden`,
  `ACL2Lean/Imported/Waypoints/Catalog.lean`, `ACL2Lean/MirrorProofs/` and the
  seam gate's build report), never off prose.

Code map: instrumented ACL2 fork `acl2/` (submodule) → `ACL2Lean/ProofLog.lean`
(parser) → `ACL2Lean/ClauseTree.lean`, `ACL2Lean/ProofTree.lean` (proof tree) →
`ACL2Lean/Replay/` (driver; the statement is built in
`Replay/Driver/Harness.lean` from the log's root clause, and the `gen-world`
translator is not wired in) → `ACL2Lean/Imported/` (waypoints) →
`ACL2Lean/Mirrors/` and `ACL2Lean/MirrorProofs/` (products).
`ACL2Lean/EvalOpt.lean` and `ACL2Lean/Logic.lean` are the interpreter that
defines what a replayed statement means.

## Vocabulary and the canon

- A *replayed statement* is the deep-embedded theorem over `evalOpt`. A
  *waypoint* is its ACL2-like Lean restatement. Both are the metric. A waypoint
  is never a result and must not be presented as a top-level theorem.
- A *mirror* is the product and nothing else: an idiomatic Lean theorem with no
  ACL2 notions, mirroring a property an ACL2 book proves, proved via replay.
  `ACL2Lean/Mirrors/` may import only Std/Batteries, not Mathlib
  (`just check-mirrors-pure`).
- The canon:
  1. No Lean-side theorems specific to an example (generic lifting excepted).
  2. All mirrors proved completely.
  3. Mirrors are idiomatic Lean with zero ACL2 taint.
  4. The proofs are accomplished by replaying the ACL2 theorems.
- Naming, so library content cannot pass for replayed content:
  - Waypoint readings (`derive_exec%` isos, `Imported/`) are own-definitions.
  - In a mirror spec, anything mirroring a book function is an own-definition;
    pure-Lean idiom is fully qualified (`List.length`) or an own device;
    operator notation (`++`, `∈`) is fine.
  - A mirror-spec name must not collide with a core/Std/Batteries/Mathlib name,
    at the root or reachable by dot notation on a type the spec uses
    (`Tests/MirrorNameCheck.lean` enforces this at build time).

## Trust and reporting

- A mirror's truth is kernel-certified whatever bugs the pipeline has. A
  replayed statement or waypoint with no mirror bridge is certified only as
  stated: the kernel does not check that it restates the ACL2 theorem or that
  `evalOpt` matches ACL2.
- The kernel never certifies that a product is the named ACL2 theorem, or that
  its proof retraces ACL2's reasoning. Provenance hashes, statement pins, seam
  gates and review are engineering evidence. Never report them as a kernel
  guarantee.
- When something looks off, suspect every stage (instrumentation, parsing, tree
  shape, statement derivation, interpreter, replay). Only ACL2's proof search is
  taken as given.
- Never claim a build, proof or axiom check passed without running it and
  seeing the output. Report mechanically: say "faithful" or "complete" only when
  the real theorem builds with no `sorry` on its path and you can name the tree
  node each step replays; otherwise give counts ("nodes 1–4 of 11 replay").
- "Done" means the real theorem builds and `#print axioms` shows only
  `propext`, `Classical.choice`, `Quot.sound`. A lemma that is green in
  isolation is not progress.
- If a task cannot be done honestly, say so and explain why.

## Fidelity rules

- ACL2's verdict may select which lemma applies; it may never stand in for a
  proof. Trusting ACL2 is forbidden without exception.
- No `sorry`, `admit`, `axiom` or `native_decide` in anything claimed done.
  In work in progress, `sorry` is allowed as an explicit, called-out
  placeholder, and an assumed fact may exist as registered, visible `sorryAx`
  debt; never silently, and never in something presented as finished. The win
  state is zero.
- Mirror the tree. The replay reproduces ACL2's node chain (definition,
  recognizer, if-simplification, rewrite, equal-self, IH use, …). Proving the
  goal by a route the tree does not take (computing both sides and closing with
  `omega`/`decide`, or collapsing a node's children into one evaluator step) is
  a shortcut and does not count.
- The checker does no inference: no heuristics, no search. If the tree lacks the
  information to replay a step, emit more from the fork; do not reconstruct it
  in Lean. Hard-fail at frontiers. Prefer fork emission plus recorded-step
  replay, and retire Lean-side bridges rather than adding them.
- Decision-procedure leaves are the one exception. Where ACL2 closes a clause by
  a verdict-only procedure with no internal proof record (tau, type-set or
  forward-chaining contradiction, linear arithmetic), the replay discharges that
  leaf with a kernel-checked Lean decision procedure (`omega`; `lean-smt` where
  needed) on exactly the emitted clause, lifted to the Logic primitives, with
  ACL2-emitted type facts as hypotheses.
  - It covers only such leaves. Every step ACL2 records is still mirrored.
  - A leaf with no emitted discharge node is an emission gap: hard-fail.
  - It also covers a defun's admission decrease obligations: the emitted
    per-call-site `(o< (acl2-count …) (acl2-count …))` clauses under their
    ruling tests, discharged by the Count library and in-scope branch facts.
    Never discharge an obligation ACL2 did not emit; a call site with no
    covering clause hard-fails. Where ACL2 ran a real waterfall for an
    admission, that proof should be logged and replayed instead.
  - Record: `docs/plans/2026-06-09_direct-proof-emission.md`.
- Type facts come from ACL2's emitted `:TYPE-PRESCRIPTION` / type-set data. If
  they are insufficient, add instrumentation; do not re-derive types in Lean.
- The replayed statement is the real ACL2 theorem: no vacuous or contradictory
  premises, no generalizing away the interesting case.
- Parsers and processors hard-fail on unexpected input: no catch-all default
  cases, no `| _ => none`, no skipping unknown forms.
- Never specialize the translator on particular examples.
- Don't hand-edit generated artifacts (worlds, statements, proof objects,
  goldens). Fix the source or the proof.
- Fix, don't disable: never comment out, delete or skip a failing proof, test or
  warning to get green, and never disable a linter.
- The interpreter should be indistinguishable from real ACL2 as a black box, so
  any divergence of the interpreter or trusted core from ACL2 is a bug. Log it
  in `docs/BUGS.md` as `BUG-NNN` and, where possible, pin it with a `known-bug`
  entry tagged `bug:BUG-NNN` in `Tests/differential/` (`just check-bugs`
  cross-checks the two).
- Before adding a trusted-core primitive, pin its behaviour in the differential
  corpus (`just diff-test`).

## Design invariants (generality plan §7)

- L1: the open interface is the judgment layer. Consolidations are
  fragment-local (own datatype, own soundness lemma) behind judgment `Prop`s. No
  monolithic `Derivation` inductive with a single soundness theorem.
- L2: the rewrite judgment is parameterized by an abstract value-level
  equivalence relation, never an enum. Congruence lemmas are indexed by
  (fn, position, R-in, R-out); user equivalences land additively as
  congruence-rune recipes.
- L3: every lemma and fragment is stated over an arbitrary `w : World`. No
  concrete-world constants inside fragments.

## Working practice

- Work from the real artifact. ACL2's output is a recursive clause tree, not a
  flat list: run `lake exe acl2lean dump-proof-tree <file>` before reasoning
  about shapes. Never validate against hand-built nodes, fabricated logs or the
  flat `:REWRITE-STEP` log.
- Authored ACL2 books are welcome if they go through real ACL2 and the capture
  pipeline. Anchor each family at an occurrence in the wild corpus and take its
  axes from what the ACL2 source branches on.
- The real theorem is the unit of work. Prove a lemma only when it closes a goal
  in the actual target proof, with its statement read off that goal. Do not
  build infrastructure to wire in later; the wiring is the work.
- Any goal you propose must include an early-exit condition you can declare
  yourself (for example: stop and report if all remaining work waits on an owner
  decision, a ratified design boundary, or a fork round-trip). If the owner
  gives a goal without one, flag that before starting.
- Resource limits: the default heartbeat and recursion budgets are the tripwire.
  A raise is a defect to be fixed by decomposition, and none may exist where the
  default suffices. If one is unavoidable for now, scope it to the declaration,
  comment it with the measured cost, and list it in the `TODO.md` triage item,
  where it stays until decomposed or until the owner rules it unsolvable. Do
  not tune budgets up or down to fit.
- New `.lean` modules stay under about 1500 lines, and a new lemma family gets
  its own module (`just check-file-weight`; grandfathered files may only
  shrink).
- When you notice the same helper in two or three places, extract it, now or as
  the last increment of the arc. Extractions preserve behaviour (golden
  byte-identical) and are verified one at a time. No speculative generalization.
- `TODO.md` is a backlog, not a journal. Update it when a milestone lands or a
  gap is found; put in-flight entries in its IN-FLIGHT zone; delete finished
  items. Narrative goes in the arc's charter or a dated note.

## Integration and gates

- Work on a branch (`mdd/<topic>`), never on `main`.
- A merge into `main` needs the owner's sign-off given at that moment for that
  merge; a green branch or an earlier approval is not sign-off. Docs-only
  merges are exempt. Prefer fast-forward merges. Every push needs approval.
- Two gate tiers:
  - Full: `just claim-gate`, with `TRUE_EXIT=0` recorded in the commit message.
    Required at arc or phase exits, merge candidates, golden re-pins, and any
    commit claiming green or complete.
  - Fast: static checks (`just lint-sh` and the `check-*` recipes), a build of
    the affected targets, and `just replay` of the books the diff touches.
    Allowed for intermediate commits and docs-only merges; the commit message
    must say `fast-gate` and never `TRUE_EXIT=0`. End each fix round with one
    full gate.
- A merge to local `main` gates on local `just ci`, not remote CI; remote CI is
  checked at the next networked push.
- Before a push (done outside the sandbox), push the `acl2` fork first, then run
  `just check-push-ready`.

## Audits

- Adversarial, refute-by-default review is for semantics (interpreter vs ACL2),
  claims (statements, axiom receipts, goldens, anything reported done) and
  records (proof logs, provenance).
- Gates and lints are reviewed only for: does it catch the honest mistake, is it
  simple enough not to be wrong, could it be deleted. Do not harden a gate
  against deliberate evasion. Delete fragile gates (count floors, name
  predicates, enumerated censuses) rather than adding another.
- Audit before claiming a milestone. Establish ground truth first (real build,
  `#print axioms`), give reviewers primary sources and not your conclusions,
  require `file:line` evidence, and check the findings that matter yourself
  before acting on them.

## The ACL2 fork (`acl2/`, branch `acl2-lean-output`)

Every region the fork inserts carries exactly one tag in a comment directly
above it: `; TRACE-LOG[<ns>/<label>]: <purpose>`.

- `emit/` writes to the proof log. For rewrite-step pushes the label must equal
  the emitted `:origin`; top-level events use the lower-cased keyword
  (`emit/defthm`).
- `suppress/` silences ACL2 output in `:structured` mode.
- `infra/` is plumbing that emits nothing.

Run `just check-acl2-tags` after changing instrumentation. Convention and
survey: `docs/notes/2026-06-09_acl2-tagging-survey.md`. After any fork change,
commit the fork, rebuild the image (`just build-acl2`), then run
`just recapture-all`; a partial or pre-commit recapture fails the provenance
gate.

## Build and setup

A fresh checkout does not build: the proof logs (`acl2_samples/**/*.proof-log`)
are gitignored build inputs. Bootstrap (details in `docs/OVERVIEW.md`, "Getting
started"):

    git submodule update --init
    just build-acl2        # SBCL build of the instrumented ACL2
    just recapture-all     # regenerate every proof log
    lake exe cache get     # prebuilt Mathlib; needs network
    lake build

Fetching the submodule, packages or the Mathlib cache needs network; everything
after that works offline. Run heavy builds under the machine's memory cap where
one is provided.

    just test                        # unit tests (lake build Tests)
    just replay <log> [thm]          # focused replay of one book: the dev loop
    just replay-book <name> [thm]    # same, with cross-book deps supplied
    just driver-coverage             # replay the whole corpus against the golden
    just ci                          # static checks + build + tests + coverage
    just claim-gate                  # recorded full gate
    just diff-test                   # interpreter vs real ACL2
    just validate-products           # independent re-check of the mirrors
    lake exe acl2lean dump-proof-tree <log>

The toolchain is pinned in `lean-toolchain` (v4.35.0). `lake check` replays
the whole build through the kernel and rejects non-standard axioms; run it
outside any other sandbox when a result is claimed. `just validate-products`
(`lake comparator`: statement match plus nanoda) passes at v4.35.0 run
unsandboxed; its own sandboxed run is not yet confirmed, and a toolchain
replay-order defect can reject it falsely; see `validation/README.md`. Other
checkouts kept for reference go in the gitignored `deps/`.
