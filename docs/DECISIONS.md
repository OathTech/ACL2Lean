# Decisions

The record of rulings that shape how this project is worked on. One line per
decision: the date it was made, who made it ([USER] = Mike Dodds, [AGENT] = the
coding agent), and what was decided. `AGENTS.md` states the rules that result;
this file says when and by whom they were set. Add a line when a decision is
made; do not rewrite old lines (supersede them with a new one).

Rationale and incident history for the older entries are in the dated plans,
notes and audits under `docs/`, and in the history of `CLAUDE.md` before the
2026-12-09 trim (`git log -- CLAUDE.md`).

## 2026-12

- 2026-12-24 [AGENT] Check proof-log property lists before selecting any
  field and share the translated substitution checks between parsing and
  replay (BUG-062). Refuse a conditional `:QED` at the close itself, since
  a log can end before the forcing round (BUG-063).
- 2026-12-20 [USER] Ran `just validate-products` under the comparator's own
  sandbox at `8faf9b3`: nanoda and the Lean kernel accept all 21 products.
  This confirms the root-workspace layout; earlier entries recording the
  check as passing rested on unsandboxed runs only.
- 2026-12-12 [AGENT] The validation harness moves into the root Lake
  workspace (`mdd/validation-red`), applying the owner's 2026-12-10 ruling
  for `Soundness/` to the same problem: a separate workspace that reaches the
  project through paths outside itself cannot pass the tool's sandbox.
  `Challenge` and `Solution` are root libraries with `srcDir = "validation"`,
  not default targets, so the challenge's `sorry`s stay out of `lake build`,
  `just ci` and `lake check`. The challenge imports the project's real
  `ACL2Lean.Mirrors.*` spec modules; the byte-identical copies, the symlink
  script and the separate lakefile, manifest and toolchain file are deleted.
  Given up: a spec edit no longer fails the comparison until a copy is
  updated (`validation/README.md`). Comparison, theorem list, permitted axioms
  and nanoda are unchanged. Recorded as passing unsandboxed only; the
  sandboxed run is the owner's.
- 2026-12-12 [AGENT] `just validate-products` (`mdd/validation-red`): no
  workaround is adopted for the toolchain's replay-order defect
  (`docs/notes/2026-12-12_leanchecker-replay-order.md`). The recipe keeps
  running stock `lake comparator` on the same 21 products; it is recorded as
  passing at `2d41c5e` with the hazard stated, not as fixed. Rejected: naming
  declarations for their hash order, replaying a whole-module export of the
  import closure, and changing `Symbol` in the trusted core. The recipe now
  passes extra flags through to `lake comparator`, so
  `--inadvisably-no-sandbox` can be given for diagnosis inside a sandbox.
- 2026-12-12 [AGENT] BUG-049 (`mdd/fork-emission`, fork `174884c6e8`): of
  the two directions the record offered, the log is made independent of
  the book's output settings; the capture is not made to refuse. In
  `:structured` mode output of type PROVE is never inhibited and gag-mode
  reads as off, at the readers (`io?`, `output-ignored-p`, `gag-mode`),
  because the writers of `inhibit-output-lst` are many and include book
  code. Not done: forcing the other output types off when a book turns
  them on; that prose is refused at parse. No Lean check was added for a
  log whose admission proof is missing: a log from the unfixed fork holds
  nothing to detect it by, and the fixed fork cannot write one. The three
  shapes are pinned on captures made with the unfixed fork, kept as
  fixtures (`Tests/fixtures/bug-049/`) since the fixed image cannot
  reproduce them.
- 2026-12-12 [AGENT] `:use` lemma instances (`mdd/fork-emission`): the
  record is `:LMI-TRANSLATED`, built where ACL2 translates
  (`translate-lmi`, `translate-lmi/instance`,
  `translate-lmi/functional-instance`): each instance in the typed
  layout, with the substitution ACL2 applied (after
  `translate-substitution` and the variable fix, or
  `translate-functional-substitution`) as doublets and `(:theorem term)`
  translated. The typed list is kept as `:LMI-TYPED-DISPLAY`; `:LMI-LST`
  is gone and the parser refuses a payload that has it or lacks the
  translated field. A `:termination-theorem` with a functional
  substitution is emitted wrapped in `:untranslated-lmi`, so typed text
  cannot pass for the record. The instantiated formula itself was
  already emitted (`:HYPS`). The driver gained nothing but the field: the
  substitution recompute against `:HYPS` stays, and no Lean-side
  reconstruction existed to retire (the typed form was never translated
  in Lean; it was used where it happened to equal the translation).

- 2026-12-12 [AGENT] Step B of the ruling below (`mdd/translated-terms`):
  the evaluator's surface `LET` / `LET*` arms are removed. (a) Entry
  points (`ACL2Lean/EntryTerm.lean`): after the static pass has checked
  the surface form, `EntryTerm.translate` turns `let`, `let*` and lambda
  applications into closed lambda applications as ACL2's `translate11-let`
  / `make-lambda-term` do: the lambda's formals are the binders followed
  by the body's other variables in `all-vars1` order, passed through as
  actuals; `let*` is nested single-binding lets and `(let* () b)` is `b`.
  `eval` / `eval-in` evaluate the translation and `World.step` stores a
  `defun` body translated. Pinned against the image's translation of 27
  forms (`Tests/EntryTermTest.lean`) and by values
  (`Tests/differential/corpus/let-translation.lisp`, with a world book of
  `let` bodies). (b) `evalOptStep` has no `LET` arm; `specialFormNames` is
  `QUOTE`, `IF`, `LAMBDA`; a `LET`-headed term is a call like any other,
  so it has no value unless a world defines `LET`, and both world builders
  refuse such a definition (`translatedMacroNames`; ACL2 refuses
  `(defun let …)` too). (c) The `LET` / `LET*` side conditions are gone
  from the lemma library, the driver and `Soundness/` (108 lines in 15
  files, and every `hlet` hypothesis); `WellScoped` no longer rejects a
  `LET` head, so `WellScoped_sym_parts` concludes one conjunct fewer.
  Lemma signatures changed; no replayed statement did (the golden is
  byte-identical to step A's). (d) Choices of mine: `gen-world` (not wired
  in) refuses a body or statement with a `LET` / `LET*` head, since it
  renders terms as written and would otherwise generate a world in which
  the function has no value; the dead `special` test in
  `Soundness/Translate.lean` `transCall` is removed (a `LET`-headed call
  translates like any other call there, consistently with the evaluator).
- 2026-12-12 [AGENT] Step A of the ruling below (`mdd/translated-terms`),
  with the facts first, each checked on the 91 corpus logs and the code:
  (a) the fork emits one `(:DEFTHM name :FORMULA :SOURCE :CLASSES
  :TFORMULA)` per theorem event (`acl2/defthm.lisp`, `emit/defthm`), local
  or include-book: `:TFORMULA` is ACL2's translated term (`tterm0`) and
  `:FORMULA` is `(untranslate tterm0 t wrld)`, ACL2's display form of the
  same term, not what the user typed. All 1468 `:DEFTHM` events (240
  local, 1228 include-book) carry `:TFORMULA`; the two fields differ in
  1205. No fork change was needed; the pin stays `2eb34cfbbf`. (b) The
  stage 2 entry below was WRONG to conclude that for the three theorems
  with `LET` in `:FORMULA` the replayed statement's meaning came from the
  evaluator's reading of surface syntax. The replayed statement is built
  from the proof's root Goal clause (`Replay/Driver/Harness.lean`), which
  is translated; for every local theorem with a proof (239) that clause is
  exactly `[:TFORMULA]`. `LET` / `LET*` occur in the logs only in those
  three `:FORMULA` fields: in no body, rule, clause, hint instance or
  proof-tree node of any log. (c) What `:FORMULA` did feed, besides
  display (`dump-proof-tree`, `parse-proof-log`): the `equivRefls` channel
  (`Runner.bookChannels`, `ParametricInstantiate`), whose selector
  shape-parsed the untranslated `(AND (BOOLEANP (R x y)) (R x x) …)` to
  offer or discharge an `equivrefl:<thm>` hypothesis, i.e. a consumer whose
  result enters replayed statements. (d) Done: the parser reads the
  statement from `:TFORMULA` and refuses an event without one;
  `ClauseProof` and `includedTheorem` carry `tformula`, and the
  untranslated form survives only as a local theorem's `displayFormula`
  (display; an included theorem keeps none);
  `buildDevelopment` refuses a theorem whose root clause is not
  `[tformula]`; the selector is `equivReflSpecOfTFormula?`, on the
  translated `(IF (BOOLEANP (R x y)) (IF (R x x) … 'NIL) 'NIL)`. On the
  corpus the old and new selectors accept the same 13 events with the same
  relation and variable (5 local, 8 include-book `PERM-IS-AN-EQUIVALENCE`).
  The selector is not gated on the event's declared rule class, and was
  not before. One behaviour differs by construction: `ParametricInstantiate` fed the
  local trees' (translated) Goal clauses to the untranslated-shape
  selector, which could never match them; they now match. (e) The golden
  and the statement pins are compared, not re-pinned, by the gate; what
  the gate showed is in the commit that records it.
- 2026-12-12 [USER] Surface `LET` / `LET*`: full removal (option 1 of the
  stage 2 entry below), in two steps. First, replayed statements, waypoints
  and soundness instances are to come from ACL2's translated formula, with
  the untranslated one kept only for display or provenance under a name
  that cannot be mistaken for the statement; a missing translated term is
  an emission gap to close in the fork. Second, the evaluator's two arms
  go, together with the driver's side conditions and the proofs that case
  on them, leaving no dead conditions; the entry points translate `let` /
  `let*` to closed lambda applications as ACL2's translate does. A
  trusted-core change authorised for this purpose. A golden or pin change
  in the first step goes through the project's own mechanism with the
  evidence recorded, for approval at merge; the second step may change no
  replayed statement, and stops if it would. (The ruling reached the agent
  through the coordinating session.)
- 2026-12-12 [AGENT] After an independent review of `be0b332` (same day;
  each finding re-run against the image before acting on it). Fixed in the
  pass: (a) a variable that names a stobj (`state`; at the prompt, a stobj
  a loaded book declares) is refused wherever it occurs:
  `(let ((state '1)) state)` was 1 here and is an error in ACL2, the
  stobj branch of `translate11-let`, which the entry below wrongly left
  out of "the cases `translate11` branches on"; (b) a name declared
  `IGNORE`d or `IGNORABLE` in a `defun` must be a formal; (c) a keyword
  standing as a form is refused (to ACL2's `ld` it is a keyword command;
  BUG-046). Logged, not fixed, all older than the pass and all on the
  `.lisp` path: BUG-047 (a book may define a name ACL2 already defines,
  and the call then has the book's value), BUG-048 (`local` definitions
  stay in the world), and additions to BUG-041 (a `defun` with no body
  form gets the body `NIL`) and BUG-045 (`xargs` terms unread).
  Corrected records: the count in the stage 2 entry below is of lines
  matching `isNamed "LET*" = false` under `ACL2Lean/` (108 in 15 files);
  every mention of `isNamed "LET*"` there outside the evaluator and the
  new module is 140 lines in 17 files. `Outcome.stuck` no longer says
  fuel is the only cause (a redefinition with another arity, BUG-039,
  leaves a stored body the evaluator refuses).
  Stage 1 as committed in `be0b332` had the full gate on its own:
  `just claim-gate` TRUE_EXIT=0 (`.gate-runs/be0b332-20261212T053014Z.log`,
  coverage 116/116, golden unchanged) and `just diff-test` 653 match, 141
  unsupported, 37 known-bug, 271 refuse, 0 FAIL.
- 2026-12-12 [AGENT] Stage 2 of the entry-point ruling below (removing the
  evaluator's surface `LET` / `LET*` arms) is STOPPED before any change,
  under the ruling's own stop condition: it needs more than contained
  proof repair. Facts (`mdd/entry-wellformed`): (a) no logged defun body
  has a `LET` or `LET*` (1814 bodies, the 87 of 91 corpus logs that parse
  and build; checked through `ProofLog.parse` / `buildDevelopment`), and
  no proof-tree node of the three logs whose text has one; but the
  untranslated `:FORMULA` of three logged theorems does (`PROBE-HIDE`,
  `SITE2-PROBE-A`, `PROBE-IFFPRE2`, in `pattern-tests/p2-beta-*`), and the
  parser reads `:FORMULA`, not `:TFORMULA`, into the development's
  theorem goal (`ACL2Lean/ProofLog.lean`, the `DEFTHM` arm). (b) The arms
  are named in the evaluator's two monotonicity proofs, in three proofs of
  `Replay/Lemmas/Core.lean`, in `Steps.lean` (`WellScoped`), `FnAlias.lean`
  and `FnAliasLift.lean`, and in `Soundness/` (`Conv.special`,
  `Evaluable`, `Bridge`, `Agree`). (c) What blocks a removal: the side
  condition "the head is not `QUOTE`, `IF`, `LET` or `LET*`" is written
  out 108 times in 15 files of `ACL2Lean/` (the replay lemma library and
  `Imported/`), as a hypothesis of a lemma statement or as a fact proved
  to discharge one; its proof term is built by the
  driver (`proveNotSpecial` in `Replay/Driver/Reflect.lean`, four sites in
  `Replay/ParametricInstantiate.lean`, `Replay/DpLift.lean`), and its exact
  shape is pinned by `Tests/DriverTests.lean`. Options for the owner:
  (1) remove the arms and the two conjuncts everywhere, driver included (a
  refactor of the lemma library's statements and of proof-term
  construction, with the golden as the check); (2) remove the arms and
  leave the conjuncts as dead hypotheses (every proof that rewrites with
  them still has to be touched, and the lemmas keep saying `LET` is
  special); (3) keep the arms and translate `let` / `let*` to lambda
  applications at the entry points only, so that no entry point reaches
  them. None was started. Also to settle with any of them: whether theorem
  goals should come from `:TFORMULA`.
- 2026-12-12 [AGENT] Carrying out stage 1 of the entry-point ruling below
  (`mdd/entry-wellformed`): (a) one function, `EntryTerm.vars`
  (`ACL2Lean/EntryTerm.lean`), checks a form and returns its free
  variables; the cases are those `translate11` branches on for the forms
  `evalOptStep` accepts, each observed in the image. It asks
  `legalVariable`, `lamFormals?`, `letBindersOk`, the world and
  `callBuiltinSym`; a builtin's arity is asked of `callBuiltinSym` on
  placeholder arguments (there is no second table). (b) It includes ACL2's
  rule that a variable bound by a `let`, `let*` or lambda must be used
  (default `:ignore-ok nil`): ACL2 rejects such a form taken or not, and
  the evaluator gave it a value. (c) What the evaluator does not model is
  refused wherever it stands, which over-refuses forms ACL2 evaluates
  (BUG-044), rather than letting unknown heads through where they are not
  reached. (d) `EntryTerm.evalForm` is the entry points' evaluation, with
  `trans-eval0`'s lazy top-level `if` and its macroexpansion of a
  top-level `(let* () body)`. A refused form prints `<refused>` (reason on
  stderr); stream mode reads on, so lines stay aligned, and exits non-zero
  at the end. (e) `World.step` / `replay` / `extend` and
  `World.defunRefusal?` move from `ACL2Lean/EvalOpt.lean` to the new module
  (superseding where (b) of the 2026-12-11 entry put them) and check each
  `defun` body against its formals; a body may call the function itself,
  the members of its `mutual-recursion` and earlier definitions, not later
  ones, and an unused formal must be declared `IGNORE`d or `IGNORABLE`, as
  in ACL2. `evalOpt` is not changed. (f) The pass does NOT run on proof
  logs. Tried on every logged defun body under a translated-term reading
  (no `LET`, closed lambdas, quoted constants, unused formals allowed): 36
  bodies in 11 logs fail, all on calls of functions the evaluator does not
  model (`SYMBOL-PACKAGE-NAME`, `SYMBOL-NAME` and `BAD-ATOM<=` in the
  ground-zero bodies of `SYMBOL<` and `ALPHORDER`; `MFC-RW-FN` and
  `MFC-AP-FN` in seven arithmetic-book metafunctions); with those five
  names supplied all 1814 pass. A check that real logs fail is not wired
  in, and the reading was not kept. (g) Found and left open: BUG-045
  (admission checks a book's `defun` does not get; `defthm` bodies unread).
- 2026-12-12 [USER] The entry points get ONE static well-formedness pass
  that mirrors what ACL2's translate checks, closing BUG-042 and BUG-043;
  and the evaluator's surface `LET` / `LET*` is to be settled in the same
  piece of work, so that the entry points have a defined input language.
  Target for the second part: the entry points translate `let` / `let*` to
  lambda applications as ACL2 does and the evaluator's two arms are
  removed (a trusted-core change authorised for this purpose), provided no
  replayed statement and not the golden changes and `Soundness/` needs no
  more than contained repair; otherwise stop and report, without removing
  half. A loud refusal is preferred to a made-up meaning, and designs are
  fixed properly, not patched piecemeal. (The ruling reached the agent
  through the coordinating session.)
- 2026-12-12 [AGENT] Corrections after an independent review of `21b5a2c`
  (same day; no defect found in the code, three in the records; each
  re-checked against the image and `acl2/translate.lisp` before being
  written down). (a) Item (h) of the entry below is WRONG where it calls
  ACL2's refusal of an unbound variable dynamic: `trans-eval1` checks the
  free variables of the whole translated term before evaluating, and only
  a top-level 4-element `if` escapes, because `trans-eval0` translates the
  chosen branch alone. So a static free-variable check at the entry
  points, with that recursion, is ACL2's behaviour and not an
  over-refusal; BUG-042 is rewritten, still open, still for the owner.
  (b) New BUG-043: a non-term (a non-variable symbol, an illegal binder)
  in a branch that is not evaluated has a value here; ACL2's translate
  rejects the whole form. (c) The claim that a like-named symbol of
  another package is a legal variable "as in ACL2" holds for a package
  that does not import the name; for one that does (`ACL2-USER::PI`) the
  model is wrong, by the missing import table (BUG-013). (d) The commit
  message of `21b5a2c` (now `e0da5ae`) and the header of `Lemmas/Steps.lean`
  said the moved layers were unchanged; `evalOpt_var` and
  `evalOpt_var_unbound` changed hypotheses and two lemmas were added
  there in that commit. (e) The evaluator's docstring said every
  environment entry is for a legal variable; the call arm binds a world
  definition's formals unchecked, legality being enforced where a world
  is built. No behaviour changed in this round.
- 2026-12-12 [USER] The evaluator is to have ONE notion of legal variable,
  shared by every place a variable is bound and by variable lookup,
  modelled on ACL2's `legal-variablep`; the piecemeal binder checks of
  2026-12-11 are folded into it. Constants are never read from the
  environment: `T` is the constant `T`, a legal variable is looked up, any
  other bare symbol is refused, so no environment is ill-formed and no
  well-formedness premise on environments appears anywhere. An unbound
  legal variable keeps its value `NIL` in `evalOpt` (an `Env` denotes a
  total valuation); the `eval` entry points should refuse an open form if
  that can be done cleanly without touching that case. The soundness
  bridges gain the premise that the term's variables are legal variables,
  the concrete-syntax restriction Kestrel defers; statements about `Valid`
  / `Provable` alone do not change. A `defconst` the world cannot honour
  is not to be accepted silently. (This supersedes an earlier ruling of
  the same day, "refuse when the environment binds `T`", which was not
  built. The ruling reached the agent through the coordinating session.)
- 2026-12-12 [AGENT] Carrying out the legal-variable ruling
  (`mdd/env-binds-t`): (a) `legalVariable` (`ACL2Lean/EvalOpt.lean`) follows
  `legal-variable-or-constant-namep` case by case and holds ACL2's list
  `*common-lisp-specials-and-constants*` (122 names, as the image prints
  it), which closes BUG-038. The list is spelled as character lists, not
  strings: membership then costs the replay's `decide` proofs about a tenth
  as much; a unit guard ties it to the names as strings and the
  differential corpus checks every name against the image. (b) Packages: an
  `"ACL2"`-package symbol is special exactly when its name is in the list
  (every listed name is imported); a `"COMMON-LISP"`-package symbol is not
  a legal variable in the model (the reader produces none); any other
  package's symbol is one unless its name has constant or `&` syntax.
  (c) `binderOk` is deleted; `constantNameSyntax` and `lambdaKeywordSyntax`
  remain only as two clauses of `legalVariable`; `lamFormals?`,
  `letBindersOk` and `formalsRefusal?` remain as the binding-site checks
  (they also check shape and repeats) and call `legalVariable`. (d) A
  symbol atom named `NIL` is refused, not read as `NIL`: the reader turns
  every spelling of `nil` into `SExpr.nil` and ACL2 has no second such
  object, so the atom is not a term of the logic. (e) Replay side: the
  variable lemmas take `legalVariable s = true` where they took
  `s.isNamed "T" = false`; `substTerm` substitutes at legal variables only
  (so its lemmas keep their statements); `simpleArg` accepts a bare symbol
  only if it is a legal variable or `T`. No replayed statement changed.
  (f) Soundness: `LegalVars t` (`Soundness/Bridge.lean`) is a premise of
  the three bridges and their `provable_evalOpt` corollaries; `Denotes` is
  unchanged, and `translate` refuses any bare symbol that is not a legal
  variable, so the statements about translated terms, including
  `replayed_not_refutable`, are unchanged. Bare `T` could be translated as
  the constant and is still refused. (g) `World.step` throws on `defconst`
  (it stored the event in a field nothing reads). (h) NOT done: refusing
  open forms at the `eval` entry points. ACL2's refusal there is dynamic
  (an unbound variable in an untaken branch is not an error), so a static
  free-variable check over-refuses and an exact one needs a second
  evaluation mode; logged as BUG-042 with the options, raised with the
  owner.
- 2026-12-11 [AGENT] Carrying out the second refusal batch
  (`mdd/refusal-batch-2`): (a) a defun's formals and name are checked where
  a world is BUILT (log parsing and `World.step`, through
  `formalsRefusal?` / `World.defunRefusal?`), not in the evaluator's call
  path: a check there would add a hypothesis to every replay lemma about a
  function call. A `World` value built by hand is not checked.
  (b) `World.step` / `replay` / `extend` return `Except` and live in
  `ACL2Lean/EvalOpt.lean`, beside the names and binders they must respect.
  (c) `bindArgs` is unchanged: the evaluator already refuses an arity
  mismatch before calling it, and no caller reaches it with lists of
  unequal length; the item is closed by pins, not by a change of type.
  (d) The constant (`*c*`) and lambda-keyword (`&rest`) binder tests are on
  the symbol's name in every package, as in ACL2; the Common Lisp specials
  ACL2 also refuses are left as BUG-038. (e) World transport:
  `buildPairTransport` throws on every failure, since the callers have
  already checked world inclusion and nothing else is a legitimate cause;
  `tryTransportDepConst` keeps a reported fallback for a conditional or
  missing dep constant and throws on anything else. (f) NOT done: making
  `T` un-overridable by the environment. `Soundness.bridge` states that a
  variable named `T` takes the environment's value, so the change makes
  that theorem false; raised with the owner. (g) Found and left open:
  BUG-039 (a book redefining its own function), BUG-040 (`make-event`),
  BUG-041 (a `.lisp` defun body that is a lone string or several forms).
- 2026-12-11 [AGENT] Soundness with book-defined functions
  (`mdd/soundness-defs`): (a) the structure is `ourStruct (worldSym w sym)`,
  `worldSym` overriding `sym` only where the world defines the name AND the
  function is total at that arity; a partial function keeps `sym`'s reading
  and gets no axiom. (b) The condition on worlds about the 16
  Kestrel-defined names is semantic (`WorldOK.agree`), with a decidable
  sufficient lookup condition (`KestrelCompat`: absent or ACL2's own
  definition), because a log-built world holds only some of the 16 and
  `HasKestrelDefs` asks for all. (c) Lambda applications are translated by
  substitution, and only when the body uses exactly its formals; a lambda
  with an unused formal is refused, not approximated. (d) Quoted symbols
  other than `T`/`NIL`, keywords and non-integer numbers are refused by the
  translation. (e) Function symbols get the package of the Kestrel import
  list (`ksym`). (f) Evaluator builtins the Kestrel logic does not
  axiomatise are accepted in translated terms as symbols the logic knows
  nothing about. (g) Totality for the instance comes from the replay
  driver's `buildTotalEnv` through a new elaborator in `Soundness/`
  (`world_total%`), calling the driver's public functions; the driver is
  unchanged. (h) The `Soundness` library now imports the replay pipeline in
  three files (`DriverTotal`, `RevBook`, `BetaBook`); the general theorems
  still import only the core model. (i) The instance book is
  `recon-tests/02-rev` (statement `app-assoc`); `p2-beta-preprocess` is a
  second world, used to check the lambda arm on a logged body.
- 2026-12-11 [AGENT] Carrying out the first refusal batch
  (`mdd/refusal-batch`): (a) `Symbol.isNamed` compares the package as well
  as the name everywhere, not only in the evaluator, so special forms, `T`
  and event/hint heads are recognised only as ACL2-package symbols; builtins
  go through `callBuiltinSym`, and the replay lemmas about builtin calls are
  restated over it. A foreign-package head that the world defines is still
  called. (b) Checks that were deliberately name-based stay so, written
  with `.name ==` (`dpOpqKeyOk`, `dumbNegateLit`). (c) `let*` may still
  rebind a variable (ACL2 allows it); only `let` and lambda refuse a repeat.
  (d) A ground-zero snapshot defun named as a builtin is still accepted by
  log parsing (it is ACL2's own definition, kept out of the world); every
  other builtin-named defun, and any defun named as a special form,
  hard-fails. (e) Where ACL2 accepts and the reader now refuses: BUG-034
  (backquote), BUG-035 (package prefixes), BUG-036 (form feed), BUG-037
  (`::foo`); BUG-017 and BUG-018 are closed.
- 2026-12-11 [USER] Move the ACL2 fork to the 8.7 release now (merge of tag
  `8.7` into `acl2-lean-output`, not a rebase, so earlier pins stay
  reachable). A further merge with ACL2 master follows the soundness merge:
  only a post-October-2026 ACL2 has the 973-name import list the Kestrel
  model uses. The target commit is to be the one Kestrel's model was
  written against, if they can say.
- 2026-12-11 [AGENT] The fork keeps `*acl2-release-p*` at `nil` after the
  8.7 merge: the image is a modified snapshot, and the provenance gate reads
  the commit hash that only a non-release banner prints. For owner review.
- 2026-12-11 [AGENT] The 973-versus-978 import-list difference is a version
  gap on this project's side, not a defect in the Kestrel model; the earlier
  record of it as five names missing from their list was wrong.
- 2026-12-11 [USER] A noisy refusal is preferred to a made-up or placeholder
  meaning anywhere the model, reader or evaluator defines meaning; existing
  tricks of that kind are to be collapsed to refusals. First batch approved:
  strict numerals; backquote/comma are parse errors; keyword tokens checked;
  only `acl2::name` package prefixes accepted; unterminated block comment,
  lone dot and form feed fail closed; the evaluator refuses builtin and
  special-form names in other packages; a logged defun named as a builtin or
  special form hard-fails; binding `T` and duplicate binders are refused.
  Deferred: refusing unbound variables, removing surface `LET`.
- 2026-12-11 [USER] Symbol, keyword and package names become byte lists, as
  a follow-up to the soundness merge; the name/byte-string bijection in
  `Soundness/SymNames.lean` stands until then.
- 2026-12-11 [USER] The reader keeps refusing `0/0` (BUG-032 stays a
  recorded divergence).
- 2026-12-11 [AGENT] The soundness result assumes of `BAD-ATOM<=` only that
  it returns `T` or `NIL` (what `booleanp-bad-atom<=` says), replacing the
  fixed reading "always `T`"; `symFull` still witnesses it with `T`.
- 2026-12-11 [USER] The symbol/package primitives stay refused by the
  evaluator (BUG-029); implementing them is left open for when a book needs
  them.
- 2026-12-11 [AGENT] Integrating the complex, byte-string and symbol-layer
  branches (`mdd/model-integrated`): the strings branch's BUG-030 (non-ASCII
  symbol names) is renumbered BUG-033, the complex branch keeping BUG-030,
  031 and 032.
- 2026-12-11 [AGENT] With no Kestrel axiom refuted, the soundness headline
  is stated for the full Kestrel logic (Kestrel's own `Provable`) in
  `ourStruct symFull` (`soundness_symFull`, `Soundness/SymTarget.lean`).
  `full_soundness_false` (soundness fails for every interpretation) is no
  longer true and is replaced by `soundness_fails_without_list` (it fails
  when `'LIST` does not denote the model's `LIST`). `refutedTermAxioms` and
  `coreTermAxioms` are removed; `ComplexBadAtomInterp` is renamed
  `BadAtomLeqInterp`; `soundness_core*` / `core_*` become `soundness_full` /
  `full_*`.
- 2026-12-11 [AGENT] In the exhibited symbol/package interpretation, symbol
  names (Lean `String`s, BUG-033) are matched to ACL2 strings (byte lists,
  BUG-028) by a bijection that is one byte per character on ASCII and an
  unspecified bijection (`Classical.choice`) on the rest
  (`Soundness/SymNames.lean`), rather than by changing the symbol
  representation. It leaves `SYMBOL-NAME` unspecified on values whose names
  have non-ASCII characters, which the reader cannot produce.
- 2026-12-10 [USER] Complex rationals are modelled in the trusted core
  (BUG-009) before the soundness work merges: carry the complex-rational
  migration from the paused `mdd/ns1-bvchop` branch, and nothing else from
  it, onto the v4.35 line.
- 2026-12-10 [AGENT] While that question is open for the owner, the reader
  keeps refusing `0/0`, which the ACL2 image built here reads as `0`
  (BUG-032, pinned `known-bug`): refusing can never yield a wrong value.
- 2026-12-10 [USER] BUG-028 (strings that are not ACL2 strings) is fixed in
  the model before the soundness work merges; the trusted-core change is
  authorised for that purpose.
- 2026-12-10 [AGENT] A string value is its list of character codes
  (`Atom.string (value : List UInt8)`), not a Lean `String` with a
  well-formedness proof: it is the Kestrel library's representation, carries
  no invariant, and kernel equality on it measured 3–40× cheaper than on
  `String` literals at v4.35 (docs/BUGS.md BUG-028).
- 2026-12-10 [AGENT] Symbol, keyword and package names stay Lean `String`s
  (changing them is a symbol-identity change, out of scope); the reader
  refuses non-ASCII bytes in those tokens rather than model the host Lisp's
  Latin-1 case folding (docs/BUGS.md BUG-033).
- 2026-12-10 [USER] The no-warnings rule covers this project's own code;
  warnings emitted by a dependency's files are outside it.
- 2026-12-10 [USER] The Kestrel soundness development lives in the root
  project as the `Soundness` library, with `acl2-in-lean` as a pinned
  dependency, so `just ci` and `lake check` cover it. (A separate workspace
  reading the core sources from the parent directory cannot pass the
  sandboxed `lake check`.)
- 2026-12-10 [USER] First soundness target: the Kestrel logic minus the
  axioms the model refutes, as a partial result.
- 2026-12-10 [USER] Move to Lean v4.35.0 / Mathlib v4.35.0 together with the
  driver-scaling redesign, landing with `just validate-products` recorded as
  red (selected-declaration export and nanoda fail at v4.35.0; `lake check`
  is clean).
- 2026-12-10 [USER] The `Tests.SpikeTauOmega` axiom receipt is re-pinned to
  the three standard axioms at v4.35.0.
- 2026-12-10 [AGENT] `lakefile.toml` sets `allowNonModules` on both
  libraries; migrating to the module system is tracked in `TODO.md`.
- 2026-12-09 [USER] The DP-leaf axiom scan is an allowlist of the three
  standard axioms, kept as a speedbump.
- 2026-12-10 [USER] Confirmed: a docs-only merge to `main` uses the fast gate
  (the 2026-12-09 [AGENT] proposal below).
- 2026-12-10 [USER] `AGENTS.md` is the canonical working-rules file;
  `CLAUDE.md` is a symlink to it. Dated docs that cite `CLAUDE.md` still
  resolve through the link.
- 2026-12-09 [USER] Trim `CLAUDE.md` to its standing rules; move the decision
  record here and leave pipeline description to `docs/OVERVIEW.md`.
- 2026-12-09 [USER] Keep the allowance for `sorry` / registered `sorryAx` debt
  in work in progress: a whole proof cannot be expected to land in one step.
  The zero-debt requirement for anything claimed done is unchanged.
- 2026-12-09 [USER] Drop the "small increments, surface them, don't run long"
  rule: agents manage their own increments.
- 2026-12-09 [USER] Drop the "write the skeleton first, one `sorry` per tree
  node" rule.
- 2026-12-09 [USER] Drop the requirement to get sign-off on an audit plan before
  launching any audit subagent.
- 2026-12-09 [USER] Merge sign-off applies to merges into `main` only, and not
  to docs-only merges. (Pushes still need approval each time, per the global
  instructions.)
- 2026-12-09 [AGENT] A docs-only merge to `main` uses the fast gate (static
  checks) instead of the full claim gate. Proposed with the trim; awaiting the
  user's confirmation.
- 2026-12-09 [USER] Keep only a light version of the audit procedure in
  `CLAUDE.md`; the five-step pattern is retired as too heavy.
- 2026-12-09 [USER] Remote branch cleanup: delete the 11 branches already
  contained in `main`, plus `mdd/soundness-experiment` (a subset of the
  proof-producer archive) and `mdd/boolean-properties` (stale, unused lemmas);
  keep `mdd/proof-producer` and `archive/demo-2026-08` as tags
  (`archive/proof-producer`, `archive/demo-2026-08`), never to be landed.
- 2026-12-09 [USER] Uncommitted NS1-R work left on the previous machine is not
  being recovered from backup (judged low value; the fork emitter work and the
  Lean consumers are pushed).
- 2026-12-09 [USER] The next main task is to investigate proving this project's
  model of the ACL2 logic sound with respect to the Kestrel Institute model
  (`acl2-in-lean`); this motivates the bump to Lean v4.35.0.

## Carried over from `CLAUDE.md` (dates as recorded there)

- 2026-06-09 [USER] Decision-procedure leaves are the sole carve-out from
  "mirror every step": a clause ACL2 closes by a verdict-only procedure is
  discharged by a kernel-checked Lean decision procedure on the emitted clause.
- 2026-06-10 [USER] Design invariants L1–L3 (generality plan §7) bind.
- 2026-06-11 [USER] The carve-out extends to a defun's emitted admission
  decrease obligations.
- 2026-07-22 [USER] Authored ACL2 books are allowed when run through real ACL2
  and the capture pipeline; hand-built artifacts stay banned. The pattern map
  is the coverage source of truth.
- 2026-07-28 [USER] Merges to local `main` gate on local `just ci`, not remote
  CI; remote CI is checked at the next networked push.
- 2026-08-05 [USER] Every goal needs an early-exit condition the agent can
  declare; a user goal without one is flagged before work starts.
- 2026-08-07 [USER] Two-tier gating: full `just claim-gate` at claim points,
  fast gate for intermediate commits, labelled so the tiers cannot be confused.
- 2026-08-07 [USER] Module-size norm: new modules under about 1500 lines,
  enforced by the file-weight ratchet.
- 2026-08-11 [USER] The two-standard rule: adversarial review for semantics,
  claims and records; gates and lints are reviewed to the deterrent standard
  and are not hardened against evasion.
- 2026-08-12 [USER] "Mirror" means only the product (idiomatic Lean, zero ACL2
  notions); the ACL2-like restatement layer is "waypoint". Mathlib is excluded
  from the mirror layer's allowed imports.
- 2026-08-13 [USER] The win state is zero `sorryAx` anywhere; an ACL2 verdict
  may gate admissibility but never substitute for proof.
- 2026-08-13 [USER] Vocabulary practice: own-definitions for waypoint readings
  and mirrored book functions; mirror-spec names must not collide with
  core/Std/Batteries/Mathlib names.
- 2026-08-14 [USER] The four-line canon.
- 2026-08-19 [USER] Heartbeat and recursion-limit raises are defects; fix by
  decomposition, no budget tuning in either direction.
- 2026-08-19 [USER] Wiring `gen-world` into statement derivation is automation
  convenience, not a trust prerequisite: the user writes the mirror `Prop` and
  the kernel covers it end to end.
- 2026-08-19 [USER] `TODO.md` is a backlog, not a journal.
