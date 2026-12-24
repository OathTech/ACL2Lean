# ACL2Lean — project TODO

**This file is the LIVE BACKLOG: what is open, across every track.** It is not
a work journal. Per-arc narrative — findings, measurements, ruling records,
wave-by-wave state — belongs in that arc's charter under `docs/plans/` or a
dated note under `docs/notes/`; everything the file had accumulated up to
2026-08-19 is preserved verbatim in
[`docs/archive/todo-history-2026.md`](docs/archive/todo-history-2026.md).

New to the project? Start with [`README.md`](README.md), then
[`docs/OVERVIEW.md`](docs/OVERVIEW.md) (pipeline, trust model, how to build)
and [`docs/LEXICON.md`](docs/LEXICON.md) (the three words that matter). The
working rules are [`CLAUDE.md`](CLAUDE.md). Live *status* is never read off
this file — read it off the artifacts, as `docs/OVERVIEW.md` § *Where live
status lives* explains.

**Conventions.** An item is a checkbox plus enough context to pick it up cold,
and a pointer to its record document where one exists. Items are grouped, not
ranked: **the grouping carries no priority order** — priorities are Mike's
call, and the current ones are set in
[`docs/plans/2026-09-05_master-plan.md`](docs/plans/2026-09-05_master-plan.md),
the governing plan. When an item is done, delete it here and let the arc's
charter or the archive carry the record.

<!-- IN-FLIGHT ZONE -------------------------------------------------------
     Arcs in progress prepend their entries directly below this comment and
     above the "## LIVE BACKLOG" heading, newest first. Keep an entry to a
     few lines plus a pointer to the arc charter. At arc exit, fold what
     survives into LIVE BACKLOG and move the narrative to the charter or to
     docs/archive/todo-history-2026.md.

     This zone is deliberately the only place that churns, so two arcs
     landing at once merge cleanly here instead of colliding in the backlog.
     -------------------------------------------------------------------- -->

## In flight

- [ ] **Found on `mdd/fork-emission` (2026-12-12), not fixed.**
      (1) `:use` frontiers, pinned by `cov-defun-sk` in
      `Tests/PatternPins.lean`: an instance whose substitution makes a
      subterm ground is emitted already evaluated (`sublis-var`; the
      evaluation is not recorded, an emission gap), and a `:use` of a
      function's definitional axiom has no replayed statement to offer.
      Nested `:instance`, `:theorem` and rune lemma instances are emitted
      translated and stop at the existing frontier.
      (2) BUG-049's remainder: a book that turns on an output type that
      `:structured` mode inhibits gets prose in its log (refused at parse).
      (3) Seen while reproducing, not looked into: a book whose only
      content is `(defthm … (equal (car (cons x y)) x))` (abbreviation
      rewrite at `Goal`, world with no book defun) fails in the kernel
      with an application type mismatch at `evalOpt_congr_binary_left`
      (`just replay` on such a capture); with a book `defun` in the world
      the same statement shape replays (`cov-output-inhibited`).
      (4) `scripts/lib-log-provenance.sh` accepts a local `:DEFTHM` with
      no step and no `(:QED)`; its one known instance was BUG-049.

- [ ] **Kestrel soundness and the model changes behind it (`Soundness/`,
      branch `mdd/model-integrated`, 2026-12-11).** Result, zero `sorry`:
      sound for the FULL Kestrel logic (33 formula axioms, 87 term axioms,
      11 rules; `soundness_symFull`) in the model with an exhibited reading
      `symFull` of the symbol/package primitives and `BAD-ATOM<=`; no axiom
      refuted or assumed. Behind it: complex rationals (BUG-009 fixed),
      byte strings (BUG-028 fixed), and the reading itself (no core change).
      Evaluator bridge over worlds holding ACL2's own definitions for 15 of
      16 defined functions. Awaiting: owner review and merge. Open:
      (a) the model still does not IMPLEMENT the symbol/package primitives
      (BUG-029; BUG-013/035) — `symFull` is a reading, and
      `MEMBER-SYMBOL-NAME` is outside the bridge; (b) symbol names are Lean
      `String`s (BUG-033), bridged in `symFull` by a bijection that is
      unspecified on non-ASCII names — follow-up ruled 2026-12-11: make
      symbol, keyword and package names byte lists in the core, then delete
      `Soundness/SymNames.lean`; (c) the reader/evaluator refusal batch
      (approved 2026-12-11, `docs/DECISIONS.md`) is on `mdd/refusal-batch`
      with the package-prefix refusal the result relies on (BUG-034..037);
      of its two deferred parts, the first is built on
      `mdd/entry-wellformed` (2026-12-12): one static well-formedness pass
      at the entry points (`ACL2Lean/EntryTerm.lean`; `eval`, `eval-in` and
      the `defun` bodies a `.lisp` book loads), which closes BUG-042 and
      BUG-043 and opens BUG-044 (what the evaluator does not model is
      refused even where it is not evaluated), BUG-045 (admission checks
      a book's `defun` does not get), BUG-046 (keyword commands) and, on
      the `.lisp` book path and older than the pass, BUG-047 (a book may
      define a name ACL2 already defines) and BUG-048 (`local` definitions
      stay in the world). The second is built on `mdd/translated-terms`
      (2026-12-12, owner ruling of that date): theorem statements are read
      from ACL2's translated formula only, the evaluator has no `LET` /
      `LET*` arm, and the entry points translate a binding form to a closed
      lambda application as ACL2 does (`EntryTerm.translate`). `gen-world`
      (not wired in) renders a `.lisp` body untranslated and now refuses
      one with `let`. Found by the review and
      closed on `mdd/fork-emission` (2026-12-12, fork `174884c6e8`): a
      `:use` hint's lemma instances are emitted as ACL2 translated them
      (`:LMI-TRANSLATED`; the typed form is `:LMI-TYPED-DISPLAY`, not
      read), and BUG-049 (proof output inhibited). A second batch
      is on `mdd/refusal-batch-2`
      (defun names and formals refused where a world is built, `*c*`/`&rest`
      binders, strict clause-id numerals, world-transport failures thrown,
      one-form `eval`). On `mdd/env-binds-t` (2026-12-12): one notion of
      legal variable for binding and lookup (`legalVariable`, ACL2's
      `legal-variablep`; BUG-038 fixed), `T` no longer read from the
      environment, the soundness bridges restricted to terms whose
      variables are legal (`LegalVars`), `defconst` refused by
      `World.step`. Left open: BUG-039..041, BUG-044..048; (d) quoted symbol
      constants are outside `Evaluable` and `translate`. Settled: `0/0` stays refused
      (BUG-032); `BAD-ATOM<=` is assumed only boolean-valued.
      Details: `Soundness/README.md`.
- [ ] **Soundness with book-defined functions (`Soundness/World*.lean`,
      `Translate.lean`, branch `mdd/soundness-defs`, 2026-12-11).** Result,
      zero `sorry`: for a world meeting `WorldOK` and functions total in
      it, the definitional axioms are valid in `worldStruct w symFull`, so
      whatever Kestrel's logic proves from them is valid
      (`soundness_world`), with non-refutation and the evaluator form.
      Instance on the real book `02-rev`: `app-assoc` cannot be refuted
      from the book's 11 computed axioms (`RevBook.app_assoc_not_refutable`),
      totality taken from the replay driver (`world_total%`). Awaiting:
      owner review and merge. Open: (a) `translate` refuses quoted symbols
      other than `T`/`NIL`, rationals, and lambdas with an unused formal;
      (b) constrained functions (`encapsulate`, `defchoose`) and non-total
      definitions are outside; (c) `WorldOK` is checked per world, not
      proved of `Development.toWorld` in general; (d) `conv_lambda` and
      `bindArgs_get` follow the current binder handling in `EvalOpt.lean`
      and need a look when `mdd/model-integrated`'s binder change lands;
      (e) `valid_of_evTrue` takes the replayed statement's "every
      environment" form, which leans on unbound variables reading as
      `NIL` (kept by the 2026-12-12 ruling: an `Env` is a total
      valuation);
      (f) quoted symbols being refused keeps `QSORT`/`REL` (sorting books)
      out.
      Details: `Soundness/README.md`, "Book-defined functions".
- [ ] **ACL2 fork: merge with master (after the soundness merge).** The
      fork is at the 8.7 release (`mdd/acl2-8.7`, nothing moved). Kestrel's
      model follows master after 2026-10-19, where `ABS`, `CODE-CHAR`,
      `COERCE`, `EXPT`, `SIGNUM` are no longer imported from `COMMON-LISP`.
      Trial merge with `edc3acd`: conflicts in `defuns.lisp`, `induct.lisp`,
      `other-events.lisp`, `rewrite.lisp` (five regions); upstream also
      changed prover behaviour, so logs and the golden may move. Stop and
      report if a book then needs new driver capability. Needs the owner
      for: target commit, any golden re-pin, pushing the fork.
- [ ] **Lean v4.35 move (merged to `main` 2026-12-10).** Toolchain and
      Mathlib at v4.35.0; deprecation renames applied; DP-leaf axiom scan is
      an allowlist with a real `native_decide` tamper fixture. Open:
      (a) module-system migration — `lakefile.toml` opts both libraries out
      of Lake's non-module warning with `allowNonModules`, a suppression to
      retire by migrating; (b) **independent validation passes, but by an accident of
      ordering.** `just validate-products` (`lake comparator`, run from the
      root workspace since 2026-12-12) passes under its own sandbox (owner's
      run, 2026-12-20). The toolchain's
      `leanchecker --from-export` can replay a declaration before
      `String.ofList` / `Char.ofNat` and then rejects a valid proof that
      needs a string literal expanded (every `Symbol` canonicity proof), so
      the check can go red again with any change to the products' proofs, as
      it was on 2026-12-10. Draft upstream report, to be filed by the owner,
      and how to recognise the false rejection:
      `docs/notes/2026-12-12_leanchecker-replay-order.md`. Close when a toolchain with the fix is adopted.
      Done: sandboxed `lake check` at `045d88f` (2026-12-10) —
      kernel accepts; axioms `propext, Quot.sound, Classical.choice`.
- [ ] **Driver scaling (merged to `main` 2026-12-10).**
      Landed on the branch: ground facts are kernel-checked once each as
      private lemmas (`groundLemma`), the world is a constant, world lookups
      go through a code table (`Replay/Lemmas/WorldCodes`), `tryReplay` makes
      one kernel pass. Open, in the order measurement suggests:
  - [ ] the `deps [...]` cross-book transfer re-replays the dependency's
        theorems at every consumer world (~200k heartbeats per consumer
        module; the reason Bsort/Isort/Msort/OrderedPerms/Qsort's first
        `deps` site still needs a raise) — replay once world-parametrically
        and instantiate, or persist the transferred constants;
  - [ ] the driver runs INTERPRETED inside `driver_replayed%`; the same
        replay is several times cheaper in the compiled CLI — decide whether
        the driver library should be precompiled;
  - [ ] per-theorem telescope declares one totality hypothesis per world
        defun, and a failed cross-book replay is retried by every consumer;
  - [ ] remaining elaborator checks: `Meta.check` at
        `ParametricInstantiate.lean` (three sites) and `Decrease.lean`;
        `checkDpProofClean` / `collectProofAxioms` re-walk the constant
        closure on every call.
  - [ ] seven `set_option maxHeartbeats` raises on `driver_replayed%` sites
        remain needed (Qsort ×3, OrderedPerms, Bsort, Isort, Msort) plus
        EquisortParametric ×2; their bounds are now far above the measured
        cost.

## Live backlog

### Release

- [ ] **Cut `v0.1.0`** per `docs/notes/2026-08-19_versioning-policy.md`
      (ratified 2026-08-19) once the toolchain-bump arc AND the docs
      polish are both on `main` and the gate is green — annotated tag on
      a commit with a recorded full `just claim-gate` (`TRUE_EXIT=0`);
      GitHub Release wraps the tag at the next networked push.

- [ ] **Backlog triage pass with Mike — scheduled AFTER `v0.1.0`.** The
      2026-08-19 restructure preserved all 51 open items verbatim by design
      (reorganization, not triage), so the list still carries June-era
      entries whose frontier may have moved or closed. Walk it once with
      Mike: close what is done, drop what is superseded, re-rank what is
      left. Priorities are his call, not the file's.

### Capability and coverage — the named broadenings

- [ ] **NS1 — three BVCHOP mirrors.** Execute the
      [first-goal charter](docs/plans/2026-09-05_bvchop-foundation-charter.md):
      bounds, idempotence, identity, and their complete replayed dependency
      closure, preserving existing products. Its complex-rational migration
      (the paused `mdd/ns1-bvchop` branch's C1 stage) was carried onto the
      v4.35 line on `mdd/model-complex`, 2026-12-10 (BUG-009); the rest of
      that branch (C2 onward, the NS1 replay mechanisms) is not on this line.
- [ ] **NS2–NS4 — word-library breadth, reusable imports, usable release.**
      Follow the [master plan](docs/plans/2026-09-05_master-plan.md): six selected
      mirrors, a held-out book without per-theorem proof glue, and a separate
      Lean consumer/fresh-checkout reproduction.
- [ ] **NS5–NS8 — GL and native state to x86 program proofs.** The
      [master plan](docs/plans/2026-09-05_master-plan.md) scopes the checked GL
      pilot, real x86 state laws, popcount correctness, and second-program reuse.

- [ ] **G4 — Forcing-round emission + composition.** Handle
      `(:QED :FORCED n)` (currently refused, BUG-063) together with the
      resulting obligations. Emit per-assumption
      `(type-alist, term, assumnotes)` + the round-(k+1) clause list at
      extract-and-clausify-assumptions (single hook); replay rounds locally
      and discharge force-site hypotheses with the round proofs (the
      conditional-proof shape).

- [ ] **G5 — Induction generality.** 3-subgoal/merged schemes, multi-variable
      measures, mutual-recursion flag schemes — scaffold extensions,
      corpus-driven (true-listp-flatten, len-interleave, len-zip2/3 name the
      frontiers).

- [ ] **G6 (REVISED 2026-06-12, MDD) — the sorting corpus as DRIVING TARGET.**
      Replace the grep-sweep with one real development:
      `acl2/books/sorting/` (sorts-equivalent), validated (provenance
      byte-identical to upstream, logs recaptured fresh, capture
      deterministic) and roadmapped R0–R7 in
      docs/plans/2026-06-12_sorting-corpus-roadmap.md. G5 lands incrementally
      inside R1/R3/R4 (real schemes), G4 inside R5 (qsort is where forcing
      actually appears). The frequency sweep is demoted to a validation
      checkpoint before any CORE-tier completeness claim.
      PROGRESS (2026-06-12, branch mdd/sorting-r0 → merged main): R0 DONE
      (perm on the scoreboard, corpus 37→45; EquivSource reconstruction
      extension; translator fail-closed; include-aware capture warnings).
      R1 IN PROGRESS: the G5-v2 multi-case induction scaffold landed
      (docs/plans/2026-06-12_multicase-induction.md) — the scheme wall
      fell, all 17 prior REPLAYED rows byte-identical.
      PROGRESS (2026-06-14, branch mdd/perm-exec-counterpart, post-Fable
      buffer-against-mistakes mode): executable-counterpart steps + closer
      DONE (commit 7fe4d38; faithful ground re-execution, orthogonal/kept).
      comm-rm then revealed a SECOND wall — `sublis-var` display-folding of
      if-simp branches (logging-only, not a missing-reasoning gap) — now
      DEFERRED (A/B/C judgment call, can't measure until earlier walls fall;
      docs/notes/2026-06-14_exec-counterpart-and-folding-wall.md). comm-rm
      stands 1-of-2 done.
      PROGRESS (2026-06-16): clausify-on-multi-literal DONE (new
      evalOpt_congr_if_then/if_else lemmas, axiom-clean; applyStep arity-3
      then/else; replayClause chains disjoinTerm cn.inputClause). perm-cons
      and perm-transitive both cleared that wall and now stop at deeper real
      frontiers (notFlg closer; symbolic (consp y) if-test) — neither REPLAYED
      yet (still 17/45). perm-is-an-equivalence now hard-fails cleanly at the
      conditional-congruence frontier (R1 wall d). Two-reviewer adversarial
      audit (opus, read-only) of the exec-counterpart + clausify-multi-literal
      work: NO soundness/fidelity bug; one MINOR (wall-d catch swallowed the
      underlying error) fixed (commit 392b208). The exec-counterpart +
      clausify-multi-literal work (incl. the wall-d fix) is now MERGED to
      main (through commit 5fea3c7); the mdd/perm-exec-counterpart branch
      is retired. Verified 2026-06-19: main builds clean, `just ci` green,
      golden coverage byte-identical (REPLAYED 17/45, DP ✓9 ◌9 ✗0 of 18),
      ACL2 tags conform. No perm theorem replays yet — all 8 fail-close at
      real R1 frontiers.
      PROGRESS (2026-07-03, branch mdd/perm-r1-frontiers, UNMERGED — 4
      commits, ci green, 17/45 + golden held at every step): the perm-cons
      NODE-LEVEL walls fell, each validated by frontier movement in the
      real tree (never green-in-isolation): notFlg closing literals
      (implicit (not 'c) fold, both directions) + clause-context-resolution
      verify-then-drop (12038b0; also fixed a latent spine defect — the
      disjunction must walk the CLAUSE's literals, ACL2 short-circuits
      scanning at the closer); destructor elimination (replayElim: consp
      split, child at env[v1↦car,v2↦cdr], substN bridge, diffCollapse) +
      if-finish/combined (display-folded lhs → navigate the running term;
      conditional branch congruence evalOpt_congr_if_branches_cond = the
      equal-R wall-d machinery; branchFacts ctx channel) + solidify
      .branchTest + type-alist + if1/boolean + mid-chain equal-self +
      car/cdr-cons child chaining (7de8af5). perm-cons now stops at the
      BRANCH-SPLIT SPINE at *1/2'' (the last structural wall of its *1/2
      subtree). Design + ratified resolution in
      docs/notes/2026-07-03_branch-split-spine.md: clausify is
      TYPE-ALIST-FREE (if-interp's closed syntactic rule set), and the
      adopted PARTIAL LOGGING is LANDED (5043396; submodule 69d4993801):
      the ACL2 fork emits the literal-clausify DECISION TRACE
      (emit/if-interp/test|leaf + Satriani/subsumption fired-markers,
      scoped by infra/clausify-trace; raw-code fns registered in
      *initial-program-fns-with-raw-code* — required or the build fails),
      parsed into LiteralProof.splitTrace/.splitReshaped; regenerated
      corpus is behavior-neutral (golden byte-identical). The Satriani
      marker fires inside perm-cons's own literal-3 split (replacement
      resolution, visible in the leaf trace).
      MILESTONE (2026-07-03/04): the byCases COMPOSER LANDED and
      **perm-cons REPLAYS — 18/45** (commit 77cb6cf; composeSplit +
      collapseEval + parseTraceTree; branch selection by derivable
      segment-falsity with uniqueness — provably transparent to the
      Satriani replacement and the subsumption loop; residual branches
      peel the pushed sibling clause; remove-trivial-equivalences via
      byCases + diffCollapse transport). Adversarial AUDIT passed
      (claim holds; type independently verified as the verbatim mirror;
      axioms clean). Audit F1 fixed (6866121): perm-cons's mirror is
      TYPE-PINNED + axiom-gated in DriverTests (the coverage harness
      alone only Meta.checks). Audit F2 RATIFIED (MDD 2026-07-04):
      deterministic fail-closed record-directed reconstruction is in
      scope; the banned antipattern is introducing SEARCH (recorded in
      the design note). Totality prover: measured-SECOND formals
      (8096e13, totality_2_rec_snd) — rm/memb auto-discharge; perm-cons
      conditions now [total:perm, tp:memb].
      NATIVE BRIDGE DONE (eef8d77, catalog entry 9): perm-cons lifted
      end-to-end to `a ∈ xs → (xs ~ a :: ys ↔ xs.erase a ~ ys)`
      (List.Perm, axiom-clean) via Imported/Perm.lean — memb/rm/perm
      simulate List.contains/erase/isPerm; total:perm and tp:memb
      discharged by world-parametric HAND lemmas = the ratified
      INDUSTRIALIZATION DEMOS for the two named prover extensions:
      (i) totality over user-fn if-tests (conv_if_split shape),
      (ii) a TP prover (boolean body induction + arg strictness).
      MILESTONE (2026-07-05, branch mdd/perm-display-folding):
      **perm-transitive REPLAYS — 19/45** (9ed5dc1) via the RATIFIED
      theorem-dependency design
      (docs/plans/2026-07-05_theorem-dependency-hypotheses.md):
      cond[total:perm, tp:perm, rule:perm-symmetric, rule:perm-memb,
      rule:perm-rm] — rule:<thm> hypotheses (the third telescope
      species) state the STORED rules emitted at create-rewrite-rule
      ((:RULES …) events, fork a58670946d..); the with-lemma recipe
      instantiates strictly by the emitted :SUBST with
      recompute-and-check joints; hyp relief from the recorded
      :KIND HYP chain (HYP path boundary frames), the emitted
      relieve-hyp/* silent-relief markers + spine hoist of
      later-literal case splits, or the clause context. Also landed:
      emit/fncall/expand-permission (induction-machine unfolds were an
      orphaned-EXPANSION-block emission gap), the trivial-path pushed-
      sibling residual, if1/boolean two-valuedness from emitted TPs,
      if-same-branches (re_if_same), and the capture-script pipefail
      fix. AUDITED (2026-07-06, 4 Opus reviewers + verifier): ZERO
      soundness defects; all findings fidelity/generality, addressed same
      day (8098579): relief RECORDS now required per rule hyp (finding A;
      exposed + closed the free-variable relief emission family),
      non-equal rules not offered (finding E), perm-transitive
      TYPE-PINNED + axiom-gated in DriverTests, scoreboard splits
      conditional/unconditional. OPEN audit residue (all fail-safe):
      hyp relief under add-linear-lemma gets no HYP path frame (finding
      B — replay hard-fails if hit; instrument when a tree shows it);
      a book's LAST theorem's rule never flushes (finding C — matters
      for R2 include-book import, not single-log replay); forced hyps
      emit no marker (the G4 forcing seam). Rule-hyp lazy discharge from
      replayed dependency mirrors is the tracked follow-up (v1 step 5).
      MILESTONE (2026-07-06, branch mdd/multi-literal-induction, tip
      9b485d8): **6 of 8 perm-book theorems REPLAY — 23/47 (13
      unconditional + 10 conditional)** — ALL FOUR of perm-transitive's
      rule dependencies (perm-symmetric, memb-rm, perm-memb, perm-rm)
      plus perm-cons and perm-transitive. Walls felled, each
      golden-gated: multi-literal pushed clauses (induction P =
      disjunction, IH cross-product + ACL2's tautology clean-up
      mirrored, IH σ-disjunction value-walk); spine regroup;
      RHS-continuation chains; context demands generalized (type-alist
      nodes + rule markers drive the later-literal hoist);
      generalize-clause; eliminate-irrelevance (subset-clause walk);
      dead-branch display folds (folding-wall option A, data-ratified);
      collapseEval assumption resolution; CONTEXT-SUBST equality
      transport; POOL-PROCESSING emission (emit/pool-consider,
      emit/pool-subsumed, :POOLNAME on pushes — pop-clause's
      subsumption-reordered pool order was invisible, mis-linking
      nested-induction pool roots) + pool-subsumption replay
      (recomputed VALIDATED witness σ, general subtree at the instance
      env, substN bridge, instance walk); duplicate-literal skip
      (add-literal dedup after branch-substitution). AUDIT #2 PASSED
      2026-07-06 (4 Opus reviewers, findings verified inline): ZERO
      soundness defects; induction generalization sound-by-validation
      (non-circular — :SCHEME emit = ACL2's genuine post-cleanup
      clauses); fixes landed same day (03ab23b): fail-closed pool
      guards, root-statement type pin in replayProofConditional,
      coverage ✓ now = AXIOM-CLEAN (collectProofAxioms). Open audit
      residue (fail-safe): forcing-round on pool events when G4 lands;
      subsumed-by-parent unemitted; subsumer subtree DUPLICATED in
      reconstruction (replay proves *1.1.1 twice — revisit if proof
      size matters).
      MILESTONE (2026-07-06, branch mdd/perm-closure): comm-rm REPLAYS
      UNCONDITIONALLY (clause-level equal-self closer + spine routing,
      32dd5d1) and **v1 STEP 5 LANDED (52cc205): every used rule:<thm>
      hypothesis discharges from its dependency's replayed mirror**
      (dischargeRuleHyp — dependency replayed inside the consumer's own
      telescope so conditions compose transitively; mirror→rule decode =
      recompute-and-check of create-rewrite-rule's normalization between
      the two emitted artifacts; reverse-creation-order substitution;
      D6 on failure). THE PERM CHAIN COMPOSES: 7 of 8 theorems replay
      at 24/47 (14 + 10) and the book's whole obligation log is three
      base facts (total:perm + tp:memb + tp:perm — the named prover
      industrialization frontiers). perm-transitive's pin updated to the
      COMPOSED type and axiom-gated.
      **R1 COMPLETE (2026-07-06, 1836aca): ALL EIGHT perm-book theorems
      REPLAY — 26/47 (14 + 12).** The finish: wall d was an elaboration
      artifact (evrel_if_test_siff_collapse's thn/els implicits, supplied
      explicitly); booleanp added to the trusted core (Kestrel-polish
      primitive pattern; also flipped evenlen-booleanp's DP leaf to
      proved); and the MULTI-CLAUSE clausify bridge landed
      (clausifyAllFalse_sound — the conjunction lemma by the same
      11-case induct as clausifyPure_sound; bridgeClausifyMulti with
      every joint recompute-and-checked; post-clausify discharge nodes
      close dropped singleton clauses via the DP carve-out).
      perm-is-an-equivalence replays as cond[total:perm, tp:memb,
      tp:perm] — the WHOLE BOOK's obligation log is exactly the three
      base facts (the two named prover-industrialization frontiers).
      AUDIT #3 PASSED (2026-07-06, 4 Opus reviewers — bridge, discharge,
      trusted-core, outside — findings verified inline): ZERO soundness
      defects across all four. The outside reviewer independently
      reproduced the scoreboard + golden, decoded all 8 mirror
      conclusions against perm.lisp (incl. the defequiv 4-conjunct
      obligation = ACL2's own :INPUTCLAUSE verbatim), verified the
      step-5 inlining is real (rule hyps gone at HEAD with the
      dependencies' own conditions surfacing; proof terms grow
      monotonically with dependency depth), and confirmed none of the
      3 residual base facts is vacuous (all true, all emitted).
      booleanp differentially verified against real ACL2. Fixes landed
      same day: the discharge-pass catch re-throws non-frontier errors
      (dischargeRuleHyp frontier class tagged; dependency-replay walls
      re-tagged into it); booleanp probes added to scripts/diff_eval.sh;
      decode-coverage honesty note in the design doc (and-split/iff/
      not/lambda/builtin-boolean/force shapes FAIL CLOSED, not
      discharged — extend per-shape on a real tree); the equal-self
      closer rejects trailing spine items; the ClausifyBridge
      unused-simp-arg warning fixed. Known scale note (non-fidelity):
      proof terms balloon along the dependency chain (perm-equiv
      ≈557M Expr nodes — inlining + the subsumer-duplication residue;
      revisit if elaboration time bites).
      RATIFIED SEQUENCING (MDD): after perm replays, a LIFTER
      INDUSTRIALIZATION sprint (#63 + the NativeMirrors catalog
      discipline) with the perm book as driving example; replay→lift
      becomes the per-book cadence from isort onward.

Kestrel-readiness polish (2026-06-12, branch mdd/kestrel-polish): README
getting-started/bootstrap + Status & limitations sections; mirror-statement
text corrected to truthiness (post-G2); `.gitmodules` ssh→https. Primitives
`symbolp`/`nfix`/`len` added to the lift (`Logic` defs + `callBuiltin`
routing + `callBuiltin_*` rfl-lemmas + `dpUnary`/`dpLiftHeads`); cheap because
G3's `dpLiftF_sound` is generic over `dpLiftHeads`. Coverage unchanged
(17/37, ✓9 ◌9 ✗0) — the six affected theorems advanced PAST the
missing-primitive walls to their real next frontiers (mostly G5 induction).
NOTE: `len` was misfiled as a "user defun, refute" candidate — it is a
primitive (`Logic.len`), just unregistered; the build investigation caught
the error.

Alongside the G-steps: **the NATIVE MIRROR CATALOG** (task #62, MDD-ratified) —
`ACL2Lean/Imported/WaypointCatalog.lean`, one section per corpus theorem: the
native Lean statement proved THROUGH the driver's mirror (mirror → hypothesis
discharge → enc/`corr_*` simulation → native, axiom-gated), else an explicit
PENDING(blocking frontier) marker; the header table is the native-layer
scoreboard and proved entries are build-enforced regressions. The growing
`enc`/`corr_*` pattern library is the seed of a future STANDARD LIFTING
LIBRARY.

- [ ] **Preprocess-chain replay** — PART A LANDED (`replayPreprocessChain`):
      clause-level eval/abbreviation chains (formula → 't) replay with
      deterministic unique-occurrence positioning (no `:PATH` at preprocess
      sites; ambiguity hard-fails) and `executable-counterpart` nodes re-checked
      by KERNEL REDUCTION of `evalOpt` (enabled by the Env assoc-list change —
      see Layer-1 note below). Coverage 9/38 (ground-arith, sq-of-3,
      cdr-cons-refl, idf-rewrites). PART B LANDED: verdict-only discharge nodes
      compose as ordinary preprocess-node recipes (keyed by ORIGIN) —
      `replayDischargeNode` instantiates the DP machinery from the ambient
      ReplayCtx PINS + TP hypotheses (DischargeLeaf.lean folded into Driver.lean,
      all MetaM; the standalone quantified-telescope harness kept for coverage).
      Coverage 12/38 (equal-symm, equal-trans unconditional; len2-nonneg
      cond[total:len2, tp:len2]). REMAINING: (C) clausify splits — APPROVED
      DESIGN: emit clausify-input CHECKPOINTS from ACL2 (clausify-input1 is a
      pure 6-case if-recursion in acl2 induct.lisp:754, but its expand-and-or
      fallback consults the ens — recompute-in-Lean cannot be faithful;
      emission is the durable route); condition THREADING for ◌-class
      (assumed-fact) discharge composition; `definition:implies`-style
      ground-zero rune recipes (implies is an evalOpt BUILTIN — must not enter
      `groundZeroDefs`, it would shadow `callBuiltin`/no-shadow facts;
      linear-chain blocked on this).

- [ ] **Gate the clausify-checkpoint emission on preprocess HIT** (today a
      'miss pass's events flush into the NEXT step's :REWRITES — handled by
      validated no-op drops in the driver, but gating at the source is cleaner).

- [ ] **Mirror-statement boolean-validity check.** The mirror form
      `eval formula = some t` is STRONGER than ACL2's `formula ≠ nil` — equal
      only for boolean-valued formulas (all of the current corpus). The
      statement builder should hard-fail on a formula not provably
      boolean-valued (or the mirror moves to a `≠ nil` form) — surfaced by the
      clausify-bridge design, where clausify-input1's invariant is iff.

- [ ] **Solidify / IH bridge in the driver** (`equivSource` → `ReplayCtx.caseHyps`;
      the hand proofs' `evalOpt_substTerm_subst1` + `eval_equal_t_implies_eq`
      machinery, mechanized). (task #36)

- [ ] **recognizer + if-simplification nodes** — `re_if_true/false` + recognizer
      reading the CASE HYPOTHESIS (`consp x = nil/t`); lands WITH the scaffold.

- [ ] **def-unfold for REAL def shapes** — multi-arg unfold + if-body whose
      recognizer/if children do the simplification (real `my-app`/`my-len`).
      (task #34)

- [ ] **Totality from admission** — produce per-function totality from the
      termination proof (`WorldEvent.defun.termination` + the emitted measure),
      discharging the DP leaves' `total:…` hypotheses; TP corollaries are
      already consumed as hypotheses. (task #37)

- [ ] **Discharge-leaf composition** — attach `replayDischargeLeaf` proofs as
      clause children inside `replayClause` (today they are validated standalone
      per leaf in the harness).

- [ ] **convergence analyzer (G1), general** — defined-fn totality threading
      opaque witnesses for recursive calls (subsumes the c2 `hConv` hypotheses).

- [ ] **`.boundary` path frames** — child-node congruence inside an unfold /
      rule-RHS (currently hard-fail; aligns with tree child-nesting).

- [ ] **`Expr` blowup** — `let`-bind shared convergence subproofs.

- [ ] Retire/generalize the over-specialized `re_unfold*_var`.

- [ ] **DP-leaf debt:** 11/\*1/4+\*1/5' tactic residue (simp leaves a non-omega
      goal in one case — likely closable); ground-zero type facts (`len`) —
      emission decision; 03/linear-chain rationals → lean-smt (task #50).

- [ ] **Reconstruction coverage** — work through `docs/notes/2026-06-07_silent-drop-inventory.md`
      and the recon-tests findings; ensure no silent drops.

- [ ] **STRINGP DP-lift primitive**: unblocks all 16 qsort +
      sorts-equivalent rows (verified genuine — TO-BE-FOUND's disjunctive
      TP corollary, not a recon artifact).

- [ ] **Positive type-set-verdict marker (the proper J6b).** The
      `typeSetDerived` tag is classification by ELIMINATION (no positive
      marker in the log — a linker bug and a genuine type-set verdict are
      indistinguishable; fails closed at replay). Emit a marker from the
      fork, consume it in the linker, and build the value-level discharge
      recipe.

### ACL2 instrumentation (the `acl2/` fork)

- [ ] **Emission backlog** (each is a known, documented gap):
    - **Ground-zero type facts** — `len` etc. have no emitted `:TYPE-PRESCRIPTION`
      (their facts live in ACL2's bootstrap world); decide emit-at-use vs curated
      ground-zero defuns. Blocks 5 assumed DP leaves (12/16).
    - **Non-default well-founded relation / `include-book`** — lexicographic `l<`
      measures need the ordinals book; `include-book` is untested in capture.
      (See the measure plan's deferred section.)
    - **Termination-proof emission** — the admission's measure-conjecture clause
      tree (`WorldEvent.defun.termination` is parsed but ACL2 doesn't yet emit
      the per-case decrease proofs structured) — needed for c3's
      totality-from-admission.

- [ ] **Rebase the `acl2/` fork on upstream (2026-06-12).** The submodule's
      `acl2-lean-output` branch is based on an aging upstream `master`; rebase
      (or merge upstream forward) at some point. The TRACE-LOG tagging
      convention exists for exactly this — `grep -rn "TRACE-LOG\[" acl2/*.lisp`
      enumerates every inserted region, and `just check-acl2-tags` validates
      the result. After rebasing: rebuild the image, recapture the corpus
      (capture is deterministic — byte-diff the logs to detect upstream
      behavior drift), and rerun the differential harness + `just ci`.

- [ ] **Capture-harness max-line-length assertion** (audit finding 3):
      the fmt margin widen is a threshold, not a guarantee — the sorting
      corpus actively wraps at ~10k cols (qsort max line 9999) and the
      hyphen-split hazard is live. Assert headroom at capture; consider
      `write-for-read`.

- [ ] (carried) **Careful capture/emission infra revision** — see the item below;
      includes `emit/proof-failed` (positive failure signal),
      `recon-test-dump.sh`'s `|| true` (now swallows the non-zero dump exit),
      capture-heuristic re-audit, and differential-testing the EMISSION itself.

- [ ] **Careful revision of the capture / emission infra (2026-06-09).** Repeated issues
      have surfaced here (the `:DEFTHM`-count heuristic was fooled by a FAILED proof —
      a non-theorem rendered a full tree and exited 0; `let`/`let*` semantics diverged;
      untagged ACL2 insertions; measure-instantiation bug). Do a deliberate end-to-end
      pass over stages 2–4 infra, not piecemeal patches. Known sub-items:
    - **Explicit `emit/proof-failed` (the proper positive failure signal).** ACL2 knows
      when a proof fails; emit a structured `(:PROOF-FAILED :NAME …)` (or `:RESULT :FAILED`
      on the `:DEFTHM`-close) at the single event-summary choke point — there are many
      failure paths in `prove.lisp` (≈L202/610/4537/5177/7758), so find the common one.
      Then parse it (`ProofEvent`) and hard-fail reconstruction on it. **Backstop already
      in place** (2026-06-09): `buildDevelopment` hard-fails on any `:DEFTHM` block lacking
      its `:QED`; the CLI exits non-zero; `capture-proof-log.sh` warns on `qed < defthm`
      and on the "proof attempt has failed" prose. The explicit emit upgrades inference→positive.
    - Re-audit the capture script's other heuristics (source `(defthm` count vs logged,
      `:STOP-LD` suppression under `:structured`) and the `recon-test-dump.sh` `|| true`
      (which swallows the new non-zero dump exit — decide if that should surface).
    - Differential-test the emission itself, not just `evalOpt` (does the log faithfully
      reflect the proof? a failed/odd proof should be detectable from the log alone).
    - [x] ~~`abbreviation-expansion` placeholder RHS~~ — FIXED 2026-06-09: the emit now
      carries the instantiated rule RHS (`sublis-var unify-subst rhs`); 08's `cdr-cons`
      step shows `(cdr (cons x y)) ⇒ y`.

- [ ] Smaller: dotted STEP-rune corpus witness (constructed sample);
      covering-clause guard↔ruling-test correspondence; differential check
      of gz-termination-clauses recomputation vs original admissions;
      pool-shaped (clause-list) induction motive.

### Type-set / decision-procedure emission (Track B)

- [ ] **Type-set derivation facts** — e.g. `true-listp x ∧ consp x → true-listp
      (cdr x)` (a recursive-definition type-set fact; closes 01/02's 4 leaves).
      Emit the type-alist entries / rules the forward-chain contradiction used;
      consume as DP-fact hypotheses — NEVER re-derive type-set in Lean.

- [ ] **ts-bits lifting** — `:BASICTS`/`:LEAVES` bitmask facts (04's booleanp
      leaf) as DP hypotheses.

- [ ] **Linear arithmetic over rationals** — 03/linear-chain (`<`-transitivity,
      nonlinear after `toRat` cross-multiplication): beyond `omega`; the concrete
      **lean-smt** target (task #50, gated: toolchain pinning, cvc5, axiom
      hygiene).

- [ ] Tau detail (`tau-clause1p` signature/bounder rules) if the above ever
      proves insufficient — Option 1 of the direct-proof plan, deliberately
      deferred.

### Product and waypoint layers

- [ ] **Future work — polymorphic native statements.** The catalog states
      list-family results over `List SExpr` (what the current encoding
      proves). The idiomatic polymorphic forms (`∀ α, (xs ys : List α), …`)
      follow via `Rep` TRANSFORMERS (`Rep α → Rep (List α)`) — `Rep`
      composes, so this layer drops in without rework; deferred until a
      target theorem needs it.

- [ ] **Lifter industrialization (#63 — SEQUENCED 2026-06-12, MDD: after
      perm replays, with the perm book as the driving example).** The
      end-state test of the pipeline is theorems LIFTED into Lean; this
      sprint makes the mirror library a discipline, not an artifact:
      (a) the NativeMirrors catalog becomes a COVERAGE GATE — every
      driver-replayed theorem gets a native entry or an explicit
      PENDING(frontier) marker, so "replayed but never lifted" cannot
      silently accumulate; (b) Rep transformers — polymorphic
      `Rep (List α)` from `Rep α` (replacing the monomorphic
      `listRep : Rep (List SExpr)`); (c) `lift_decode` automation — the
      per-theorem formula-spine walk (composing `Implements` facts up the
      formula tree) is still manual; a small elab recursing the formula
      (as the driver's `proveConv` does) could emit it; (d) a GUARDED
      `Implements` variant (recognizer hypotheses on inputs) for
      partial/conditional ACL2 functions, fed by the emitted TP facts.
      perm's payoff statement: `perm-is-an-equivalence` as a
      kernel-checked equivalence over a native perm predicate — the seed
      of the mirror library; replay→lift becomes the per-book cadence
      from isort onward.

- [ ] **Native-theorem bridge — generalize.** Currently hand-built for `my-len-my-app`
      (List.length_append) and `app-assoc` (List.append_assoc). Systematize the
      type-morphism + simulation recipe (`docs/comms/2026-03-22_acl2-lean-bridge.md`),
      ideally driver-assisted.

### Automation convenience (explicitly NOT trust surfaces)

- [ ] **Mirror-statement builder / `gen-world`** (`WorldGen.lean`) — completeness &
      correctness for new theorems the driver targets.
      **RE-TAGGED CONVENIENCE (Mike, 2026-08-19):** this is NOT the second
      trust-note circle-breaker and not a 1.0 prerequisite. On the product
      path the user authors the idiomatic Lean `Prop` and the kernel covers
      it, so statement derivation is automation convenience; attribution
      stays review-checked and the caveat keeps its force only on the
      un-mirrored METRIC layer. Rationale + the withdrawn 1.0 bar:
      `docs/notes/2026-08-19_versioning-policy.md`.

- [ ] Replace the hardcoded frontend with **`gen-world`** output; drop hand-built
      test trees once the real tree replays.

- [ ] The **`acl2_replay` tactic** frontend (read the Lean goal, emit the proof,
      close it).

### Interpreter fidelity

- [ ] **`evalOpt` faithfulness to ACL2** — expand the differential harness
      (`scripts/diff_eval.sh`, 51/51) corpus; it is one of the two trust-note
      circle-breakers.

### Audit and correctness debt (revisit — do not drop)

- [ ] **Carve-out drift test (MDD 2026-08-02, standing revisit).**
      The widened DP-leaf premise/verdict machinery is ratified FOR NOW
      under this test: if we find ourselves writing CUSTOM PROOFS OR
      CHECKERS PER CASE, we are no longer mirroring ACL2 — we are
      building custom search to replace it. Revisit at each arc review:
      count the per-case (non-general) discharge code added since the
      last review; a growing count fails the test.

- [ ] **Vacuity-guard audit (2026-07-19, MDD-raised).** Do we have
      SUFFICIENT guards against vacuously-true results across the pipeline?
      Surfaces to assess systematically: (a) CONDITIONAL replays — a
      `cond[total:…, tp:…, rule:…]` hypothesis that is unsatisfiable makes
      the conditional theorem vacuous while displaying ✓-conditional; the
      totality/TP/rule obligations are stated precisely, but nothing yet
      demonstrates their SATISFIABILITY (e.g. discharge-on-real-instances
      spot checks, or the obligation log's eventual full discharge);
      (b) the MIRROR STATEMENT itself — contradictory/vacuous premises are
      banned by doctrine ("don't weaken the statement") but not machine-
      checked; consider a witness-evaluation smoke test per imported
      theorem (evaluate the theorem formula on concrete instances via
      `evalOpt` — a false-on-instances mirror can't be vacuously proved);
      (c) native-lift obligations (the lifter's anti-vacuity notes at the
      #63 close-out — obligation stated against the real mirror, not a
      strawman); (d) TamperTests cover statement-tamper detection — extend
      toward premise-satisfiability tamper (make a cond hypothesis false,
      expect the SCOREBOARD to show it, not a silent conditional ✓).
      Inventory existing guards first (TamperTests, native-axiom gate,
      differential corpus), then close the gaps.
      SCOPE EXTENSION (MDD): fold this into a GENERAL hardening audit
      against NON-MALICIOUS errors of all kinds — not just vacuity.
      Candidate surfaces: silent-success modes (a recipe that "succeeds"
      by proving something weaker than intended — the proveNotSpecial
      lowercase bug was exactly this class, caught only by audit);
      recompute-and-check joints that check one side but not the other;
      display/scoreboard honesty (does every ✓ mean what a reader thinks
      it means); parser leniency drift (fields tolerated-if-absent that
      should be hard-required); golden-review blind spots (error-message
      churn masking a status flip); stale-cache/partial-build hazards in
      the dev loop (the conspT lesson — sweeps passing on stale oleans);
      env/config drift between capture and replay (image version, book
      set). Method: enumerate the check-joints per pipeline stage,
      classify each as hard-fail/checked/UNCHECKED, and burn down the
      UNCHECKED list.
      SPRINT 1 LANDED (2026-07-20, branch mdd/hardening-sprint —
      `docs/notes/2026-07-20_hardening-inventory.md` is the inventory):
      G1 build-acl2 success-marker + fresh-image gate; G2 capture
      provenance sidecars + `check-log-provenance` in ci (stale/partial
      recaptures fail loudly); G3 `just golden-review` structural
      golden diff (status flips vs message churn); G4 `just
      recapture-all` whole-surface recapture; G5 proveNotSpecial
      uppercase-Prop SYNTACTIC pin + special-form rejection tests
      (DriverTests). REMAINING (design-flavored): vacuity/premise-
      satisfiability smoke tests, TamperTests premise-tamper,
      translator/WorldGen joint enumeration.

- [ ] **Exercised-infra audit (MDD, 2026-07-21): find driver/lemma code no
      corpus proof reaches.** As the buildout accumulates recipes, arms, and
      lemmas, some paths are exercised by NO replayed row — inevitable while
      frontier-chasing, but unexercised infra carries the risk that we built
      the WRONG structure and won't find out until something depends on it
      (the S4-lemma-arm precedent: kept fail-closed precisely because it had
      no consumer). Method: (a) instrument or grep-trace which driver arms /
      EvalLemmas lemmas / helper paths fire during a full `driver-coverage`
      sweep (a per-arm hit counter behind a flag, or a coverage-style dump);
      (b) classify every cold path: EXERCISED-elsewhere (tests/#guards),
      FAIL-CLOSED-guard (fine cold), SPECULATIVE (candidate for removal or a
      forcing test row); (c) for load-bearing cold paths, either add a
      corpus/test row that exercises them or remove them (no-unwired-infra
      rule). Periodic, like the de-dup review; first pass after the current
      emission arc.

- [ ] **De-dup / abstraction review of the Lean replay infra (MDD, 2026-07-21).**
      A LIGHT review pass over the driver looking for emerged patterns worth
      consolidating — we have built a lot of code arc-by-arc and duplication
      is accumulating. Known candidates from the qsort-frontiers arc alone:
      the falsity-fact derivation helpers (`deriveFalsity` exists in ~3
      variants across Compose.lean/Core.lean — segment vs residual vs vacuous
      arms); the litFact/segFact TRANSPORT-across-substitution loop
      (duplicated between the two branch-substitution justification arms in
      Core.lean); the residual "peel + ex falso" composition (spine vacuous
      arm vs composeSplit vacuous arm); the `re_if_true`/`re_if_false`
      constant-test collapse construction (identity arm, folded-collapse arm,
      collapseEval — 3 sites); `conv_if_true`-based closer plumbing (2-3
      sites in Core.lean); the `(match … with | some/none)` chainOpt
      threading idiom (`fuel_chain_eq`/`evtrue_of_fuel_eq` compositions).
      Method: enumerate the clones (grep + read), rank by risk-reduction
      (a fix applied to one clone silently missing its twin is the incident
      class), extract shared helpers WITHOUT changing behavior, golden must
      stay byte-identical.
      POLICY (MDD 2026-07-21): KNOWN clones get de-duplicated as an ONGOING
      practice — at latest as an end-of-arc increment on the branch that
      created them (the qsort-frontiers arc will carry one); this backlog
      item is the standing habit + the periodic broader sweep.

- [ ] **Heartbeat/recursion-limit raises — SWEEP DONE 2026-08-19 (release-hygiene
      round, branch `mdd/release-hygiene`); the item now carries TWO open halves:
      the unmeasurable RECURSION-DEPTH bounds, and the SCALING/DECOMPOSITION
      triage of every surviving heartbeat raise.**

      **WHAT THE ORIGINAL ITEM WAS ACTUALLY ABOUT (Mike, 2026-08-19 — the sweep
      answered a different question first).** Verbatim: *"there's often a brute
      force way of solving a proof, by just letting Lean grind, and a clever way
      with decomposition. So the heartbeat hacking is not a trust issue, it's a
      sign that we maybe did the stupidest thing rather than the 'right' thing."*
      And on the tight ones: *"if we want to scale, we obviously can't tolerate a
      1.8 heartbeat overhead. That'll blow up the moment we do an even slightly
      larger proof."* So the ledger below is a COST MAP, and each surviving raise
      is a DIAGNOSIS SITE, not a settled exception.

      **THE TRUST QUESTION — ANSWERED, CLOSED.** All 71 heartbeat sites were
      enumerated and MEASURED (`lake env lean -D trace.profiler=true -D
      trace.profiler.useHeartbeats=true -D trace.profiler.threshold=<raw>`; USER
      units = 1000 heartbeats; Lean default 200 000). The verdict is structural,
      not 71 judgement calls: every bounded region is a DETERMINISTIC replay of a
      recorded ACL2 tree — no proof SEARCH lives under any of these bounds — so a
      raise cannot make a theorem replay that would otherwise have taken another
      route; there is no other route. The bounds are ALARMS. What protects the run
      is the internal per-unit guards (`Runner.tryReplay` 3M/theorem, 10M
      admission-class; `tryDischarge` 1M/DP-leaf; `Harness.dischargeBudget`
      3M/window; `Discharge.dpOnlyProverGuard` 1M), each with its own measured
      margin at its docstring.

      **THE RULED BOUND POLICY (Mike, applied at the sweep; recorded at
      `driver_replayed%`).** (1) No raise unless the default is insufficient — 54
      raises whose measured cost was under 200 000 units were DELETED outright,
      no tombstones. (2) A needed raise stands UNMODIFIED — not snugged, not
      inflated. (3) Every surviving raise is a diagnosis site; the fix for an
      expensive one is DECOMPOSITION, never budget engineering in either
      direction. 28 raises survive.

      **OPEN HALF 1 — THE SCALING TRIAGE (input queue for the next perf/design
      round).** Per-theorem sites first: these are single grinds, and the ones
      that matter.

      | measured | site | shape burning |
      |---|---|---|
      | 14.32M | SortsEquivalent MSORT-IS-ISORT | usefi functional-instance discharge: a parametric replay nested inside a row replay, over the 215-defun SE world, plus the recorded-admission pre-pass |
      | 8.67M | SortingPins (module total, 3 pins) | aggregate |
      | 8.17M | PatternPins sortingArc (module total) | aggregate |
      | 3.73M | SortingPins (module total, 2nd pin group) | aggregate |
      | 3.06M | Qsort HOW-MANY-QSORT (`with_termination deps [convertPerm]`) | recorded-admission pre-pass (qsort's admission is the 4.7M-unit one at the internal guard) + cross-book dep tree offers |
      | 1.90M | SortsEquivalent QSORT-IS-ISORT | same usefi shape as MSORT |
      | 1.72M | SortsEquivalent BSORT-IS-ISORT | same usefi shape as MSORT |
      | 1.35M | EquisortParametric STRONG-SSORTFN1-IS-SSORTFN2 | `instantiate_parametric%`'s THREE-ROUND offer loop: each round re-attempts every still-undischarged rule/equivrefl under a 3M budget — a brute-force fixpoint by construction |
      | 1.34M | EquisortParametric WEAK-SORTFN1-IS-SORTFN2 | same |
      | 876k | Qsort HOW-MANY-APPEND (`deps [convertPerm]`) | **shape undiagnosed — needs profiling round.** It costs more than PERM-QSORT while being a far smaller theorem; the only distinctive machinery is the cross-book dep-tree offer |
      | 701k | Qsort PERM-QSORT (`with_termination`) | admission pre-pass, no deps |
      | 628k | OrderedPerms ORDERED-PERMS (`deps [permDev]`) | book capstone + cross-book offers |
      | 430k | OrderedPerms ORDEREDP-MEMB | shape undiagnosed — needs profiling round |
      | 358k | Msort HOW-MANY-MERGE2 (`deps [convertPerm]`) | the HOW-MANY family, below |
      | 354k | Isort HOW-MANY-ISORT (`deps [convertPerm]`) | the HOW-MANY family, below |
      | 351k | Bsort HOW-MANY-BNEXT (`deps [convertPerm]`) | the HOW-MANY family, below |
      | 287k | Qsort PERM-IMPLIES-EQUAL-ALL-REL-2 | unconditional defcong replay; the R-lane congruence collapse (G1) is the only distinctive machinery — otherwise undiagnosed |
      | 212k | Qsort ORDEREDP-APPEND | smallest over-default site; shape undiagnosed |

      ONE MECHANISM EXPLAINS THREE CLUSTERS, which is what makes this a
      decomposition queue rather than a list of unrelated slow spots:
      - the **usefi composition** (14.32M / 1.90M / 1.72M) — and note the 8x
        spread across three structurally identical capstones, itself a lead. This
        is the same mechanism as the `withRealMaxRecDepth 131072` sites and as the
        (now removed) `--tstack` flag: a native frame per telescope binder.
      - the **HOW-MANY-\* family with `deps [convertPermDev]`** (876k / 358k /
        354k / 351k) — four sites, same signature, 350k–880k. The dep offer looks
        re-derived and re-consumed per row.
      - the **parametric three-round offer loop** (1.35M / 1.34M) — the one shape
        that is a brute-force fixpoint by construction rather than by accident.

      TWO SITES ARE NEAR THEIR BOUND and stay unmodified per the ruling: Qsort
      HOW-MANY-APPEND 876k against 1.6M (1.8x) and HOW-MANY-QSORT 3.06M against
      4M (1.3x). At ISA-book scale (the 1.0 bar) these shapes are walls; a bound
      change would only move the wall.

      Book/module TOTALS (sums over many replays and leaves — the corpus-cost
      headline, not targets in themselves): sorts-equivalent 12.43M, qsort 5.28M,
      bsort 1.81M, ordered-perms 1.66M, msort 1.42M, equisort 510k,
      convert-perm-to-how-many 467k, 11-custom-measure 343k, isort 204k,
      03-linear 201k.

      **OPEN HALF 2 — THE RECURSION-DEPTH BOUNDS.** Heartbeats can be measured
      directly; depth cannot, so these four are still unprofiled:
      - `withRealMaxRecDepth 8192` (Runner x3) — the ONE measured depth claim in
        the tree: the lazy `buildTotalEnv` site records the totality sweep running
        "within ~1 frame of the default 512", i.e. ~16x. One observation at one
        site, not a profile of the other two.
      - `withRealMaxRecDepth 131072` (Waypoints/Macro + its twin in
        Tests/Coverage/Harness) — the `prepareUseFi` pre-pass, landed with the
        D2-a shallow-stack architecture (de629e9). 256x the default with no
        measurement behind it. THE INTERESTING ONE: same phenomenon as `--tstack`
        and as the usefi cluster above — profile all three together.
      - `set_option maxRecDepth 100000` (Waypoints/SortsEquivalent, file level) —
        justified in kind (215-defun `by decide` world facts), not in magnitude.
        The three per-capstone `maxRecDepth 1000000` raises stacked on top of it
        were DELETED 2026-08-19 (probed: the module elaborates clean without
        them) — pure over-provision, the one outright fix the sweep produced.
      Wanted: an actual depth measurement (a `withRealMaxRecDepth`-wrapping probe
      reporting `currRecDepth` at its deepest, or a bisect harness), then
      justify-or-shrink each of the four.

      **ONE MEASUREMENT DID NOT RECONCILE — recorded, not smoothed over.**
      Waypoints/OrderedPerms carried a bump-era `maxHeartbeats 400000` added for a
      trip of the 200 000 default; the command it guarded MEASURES 19k units, and
      the module elaborates clean under `lake env lean` with the raise deleted. So
      the trip reproduces only under the full `lake build` — an ACCOUNTING effect
      (async elaboration / compilation-phase heartbeats), not a cost. The raise was
      deleted under the ruled policy (19k < default) and the full build is green,
      so the effect did not recur; if a sub-default site ever trips again in-build,
      THIS is the explanation to chase, not the site's cost.
- [ ] **Committed golden coverage-table snapshot.** Persist the DriverCoverage
      table as a checked artifact so refactor claims of unchanged coverage
      diff against a saved baseline instead of re-asserted numbers (from the
      #37 full-audit finding).

- [ ] **Systematic log↔dump fidelity checker.** The 2026-06-09 dump audit found no
      reconstruction defects, BUT the clause-tree/waterfall layer was verified
      mainly by SELF-consistency (re-dump matches `.dump`), not against the raw
      log — one reviewer over-claimed "byte-identical to expected." Two reviewers
      independently recommended a mechanical checker that re-derives every dump
      claim (steps, ids, results, runes, LHS/RHS) from the raw `.proof-log`.
      Build it; run in ci.
- [ ] **Audit residue: relativizeFrames prefix frames are contextual, unvalidated.**
      Frames ABOVE the d-th boundary (the parent-context navigation) are dropped
      without cross-checking them against the actual nesting position; a
      log↔replay fidelity checker (see the fidelity-checker item) should
      cross-validate them. Also: strip×boundary composition (a consumed branch
      frame interleaved between residual boundary frames) is unsupported —
      fails loudly today; revisit when a real tree exercises it.

- [ ] **Verify the conditional-proof obligations are REAL statements.** The
      ◌-assumed DP facts are bound hypotheses whose statements were machine-built
      (`dpFactStmt`); spot-audit a sample against the source clauses (a malformed
      lift could state a vacuous obligation and "complete" later against the
      wrong fact).

### Build and iteration performance

- [ ] **Build-gate parallelization (2026-08-01, MDD-raised).** The dev
      machine has many cores/memory; iteration speed is gated by two
      SERIAL artifacts, distinct from what users need:
      (a) OUR GATE: `Tests/DriverCoverage.lean` is ONE module elaborating
      the whole corpus in corpus order (~13 min). The priorTrees/priorRules
      accumulation makes it LOOK serial, but the real dependency structure
      is a sparse DAG (isort needs how-many/orderedp; qsort needs perm;
      most books are pairwise independent) — splitting into per-book
      modules with explicit dep imports would let Lake parallelize the
      independent books across cores, with the golden re-assembled from
      per-book fragments. Similarly `Imported/WaypointCatalog.lean` is one
      giant module (every mirror re-elaborates on any harness change,
      ~15 min); per-book mirror modules would confine rebuilds and
      parallelize. Both are refactors of test/mirror ORGANIZATION only —
      no replay-semantics change — but the golden format and the
      accumulation-order semantics (same-book precedence, corpus order)
      must be preserved byte-compatibly or re-pinned deliberately.
      (b) USERS: care about single-theorem end-to-end replay latency, a
      different axis — intra-replay parallelism (e.g. independent DP
      leaves / independent subgoal replays within one waterfall are
      MetaM-sequential today) and is architecture-dependent (MetaM state
      sharing); assess separately, no commitment implied by (a).
      Lake already parallelizes module-level builds — the win is making
      module granularity match the actual dependency DAG.

- [ ] **Design-level perf round #2** (sequel to #65, ci 25 min → 190 s).
      New corpus scale changed the profile: 206-defun worlds make
      per-theorem telescope construction + world reflection the likely
      hotspot (rebuilt per theorem per book — cacheable per book?); DP-leaf
      discharge and the 8192-depth lifts on big clause terms are the other
      suspects. Profile FIRST (the heartbeat-hacking sweep above shares
      this: know WHAT is deep/slow), then optimize; keep the #65 two-tier
      budget policy (no corpus-tuned gates).

- [ ] **Performance, residuals (stage 2 / opportunistic).** See the note's
      as-built section. Optimization model unchanged: LIBRARY build time
      (EvalLemmas, Lifting, the lemma stack) matters little — it is built
      once and cached. What must be MINIMIZED is the pipeline latency for a
      FRESH OR UPDATED ACL2 proof: capture → parse → reconstruct → replay →
      kernel check. That is the core OODA loop for using the tool. Known
      candidates: the per-theorem lazy-totality prefix still rebuilds decide
      facts per theorem (memoize get?-fact proofs per world); reflected
      worlds are inlined as literals in harness proofs (constants would
      shrink terms and kernel time — the catalog's derive_world pattern);
      mkDecideProof over big worlds is O(world) kernel evaluation per fact;
      proof-term sharing across a development's theorems (totality proofs
      re-proved per theorem — hoist per development behind a cache); profile
      before optimizing (lean_profile_proof / coverage wall-times per file).

Parallel tracks unchanged below (emission infra revision, audit debt, gated
lean-smt).

---

## Where the record lives

- **Completed work** — in the arc's charter (`docs/plans/`) or its dated note
  (`docs/notes/`); the pre-2026-08-19 completed items and the whole arc
  journal are in
  [`docs/archive/todo-history-2026.md`](docs/archive/todo-history-2026.md),
  which also carries an arc → charter pointer table.
- **Known fidelity bugs** — [`docs/BUGS.md`](docs/BUGS.md), the single
  canonical index, cross-checked against the differential corpus by
  `scripts/check-bugs.sh`.
- **Coverage frontiers** — [`docs/notes/2026-07-22_pattern-map.md`](docs/notes/2026-07-22_pattern-map.md),
  the coverage source of truth (ci-gated by `just check-pattern-map`).
  Consult it before building new support.
- **Audits** — `docs/audits/`, by date. The most recent top-level review is
  [`docs/audits/2026-08-19_top-level-claims-audit.md`](docs/audits/2026-08-19_top-level-claims-audit.md).
- **Releases and versioning** —
  [`docs/notes/2026-08-19_versioning-policy.md`](docs/notes/2026-08-19_versioning-policy.md).
