/-
  LOG-PARSE refusals of 2026-12-11 (owner ruling: refuse, never a made-up
  meaning): a proof log cannot define a function under a name the evaluator
  already gives a meaning to.

  `evalOptStep` looks a call up in the world FIRST, so a logged defun named
  as a builtin would replace the builtin, and one named as a special form
  would never be called while the name kept the special form's meaning. ACL2
  admits no such event, so no captured log has one; each test below takes
  the REAL `simple.proof-log` and renames ONE of its defuns, and asserts the
  parse fails at that defun with the expected message. A tamper that parses
  FAILS the build.

  The one builtin-named defun a real log does hold is a GROUND-ZERO snapshot
  (ACL2's own definition of `NOT`, `LEN`, …); it still parses, and
  `Development.toWorld` keeps it out of the world.
-/
import ACL2Lean.ProofLog
import ACL2Lean.ClauseTree

open ACL2

namespace ACL2.Tests.LogRefusals

private def simpleLog : String := include_str "../acl2_samples/simple.proof-log"

/-- Does `log` fail to parse, with `needle` in the error? -/
private def parseFailsWith (log needle : String) : Bool :=
  match ProofLog.parse log with
  | .error e => (e.splitOn needle).length > 1
  | .ok _ => false

/-- Replace exactly one occurrence in a real capture. A test must fail if
    its target is missing or ambiguous. -/
private def replaceOnce (log old new : String) : Option String :=
  match log.splitOn old with
  | [pre, post] => some (pre ++ new ++ post)
  | _ => none

private def tamper := replaceOnce simpleLog

private def refusesEdit (log old new needle : String) : Bool :=
  (replaceOnce log old new).any fun edited => parseFailsWith edited needle

private def tamperFailsWith (old new needle : String) : Bool :=
  refusesEdit simpleLog old new needle

/-- Both placements must give the same refusal. A first-match reader
    could otherwise silently consume the original and ignore the edit. -/
private def refusesBothOrders (log original extra needle : String) : Bool :=
  refusesEdit log original (original ++ " " ++ extra) needle &&
  refusesEdit log original (extra ++ " " ++ original) needle

-- the untampered log parses, ground-zero snapshots of builtins included
#guard (ProofLog.parse simpleLog).toOption.isSome
#guard (simpleLog.splitOn "(:DEFUN NOT :FORMALS (P) :BODY (IF P 'NIL 'T) :SOURCE :GROUND-ZERO)").length = 2

-- A duplicate can also be inside a defun or a rewrite in a STEP.
#guard tamperFailsWith "(:DEFUN MY-LEN :FORMALS" "(:DEFUN MY-LEN :FORMALS (Y) :FORMALS"
  "DEFUN MY-LEN: duplicate :FORMALS"
#guard tamperFailsWith "(:REWRITE-STEP :PATH ((2 . EQUAL) (1 . MY-LEN) (1 . MY-APP))"
  "(:REWRITE-STEP :PATH NIL :PATH ((2 . EQUAL) (1 . MY-LEN) (1 . MY-APP))"
  "REWRITE-STEP: duplicate :PATH"
#guard tamperFailsWith "(:STEP :CLAUSEID \"Goal\" :PROCESSOR SETTLED-DOWN-CLAUSE"
  "(:STEP :|rewrites| NIL :CLAUSEID \"Goal\" :PROCESSOR SETTLED-DOWN-CLAUSE"
  "STEP: noncanonical field :rewrites"

-- The fork closes an ordinary proof with (:QED). Stop at the actual
-- conditional close of cov-force-round, before the later prose that the
-- S-expression reader refuses on this fork. Losing the rest of the log
-- must never turn the conditional close into an ordinary one.
private def forceLog : String :=
  include_str "../acl2_samples/pattern-tests/cov-force-round.proof-log"

#guard match forceLog.splitOn "(:FORCING-ROUND " with
  | [beforeRound, _] =>
    beforeRound.trimAsciiEnd.endsWith "(:QED :FORCED 1)" &&
    parseFailsWith beforeRound "QED: :FORCED 1"
  | _ => false
#guard tamperFailsWith "(:QED)" "(:QED :FORCED 1 :FORCED 0)" "QED: duplicate :FORCED"
#guard tamperFailsWith "(:QED)" "(:QED :OTHER)" "QED: missing value for :OTHER"
#guard refusesEdit (include_str "../acl2_samples/pattern-tests/cov-encapsulate.proof-log")
  "(:ENCAPSULATE-END)" "(:ENCAPSULATE-END :SIGS NIL)" "ENCAPSULATE-END: unexpected :SIGS"

-- an ADMITTED defun renamed to a builtin
#guard tamperFailsWith "(:DEFUN MY-LEN :FORMALS" "(:DEFUN CAR :FORMALS"
  "DEFUN CAR: the name is an evaluator builtin"
#guard tamperFailsWith "(:DEFUN MY-LEN :FORMALS" "(:DEFUN BINARY-+ :FORMALS"
  "DEFUN BINARY-+: the name is an evaluator builtin"
#guard tamperFailsWith "(:DEFUN MY-APP :FORMALS" "(:DEFUN LEN :FORMALS"
  "DEFUN LEN: the name is an evaluator builtin"
-- … and to a special form
#guard tamperFailsWith "(:DEFUN MY-LEN :FORMALS" "(:DEFUN IF :FORMALS"
  "DEFUN IF: the name is a special form"
#guard tamperFailsWith "(:DEFUN MY-APP :FORMALS" "(:DEFUN QUOTE :FORMALS"
  "DEFUN QUOTE: the name is a special form"
#guard tamperFailsWith "(:DEFUN MY-APP :FORMALS" "(:DEFUN LAMBDA :FORMALS"
  "DEFUN LAMBDA: the name is a special form"
-- … and to `LET` / `LET*`: not special forms of the evaluator since
-- 2026-12-12, and still names ACL2 admits no function under
#guard tamperFailsWith "(:DEFUN MY-APP :FORMALS" "(:DEFUN LET* :FORMALS"
  "DEFUN LET*: the name is an ACL2 macro"
#guard tamperFailsWith "(:DEFUN MY-LEN :FORMALS" "(:DEFUN LET :FORMALS"
  "DEFUN LET: the name is an ACL2 macro"
-- a ground-zero snapshot of a builtin, with its provenance changed to an
-- admitted event
#guard tamperFailsWith
  "(:DEFUN NOT :FORMALS (P) :BODY (IF P 'NIL 'T) :SOURCE :GROUND-ZERO)"
  "(:DEFUN NOT :FORMALS (P) :BODY (IF P 'NIL 'T) :SOURCE :ADMITTED)"
  "DEFUN NOT: the name is an evaluator builtin"
#guard tamperFailsWith
  "(:DEFUN NOT :FORMALS (P) :BODY (IF P 'NIL 'T) :SOURCE :GROUND-ZERO)"
  "(:DEFUN NOT :FORMALS (P) :BODY (IF P 'NIL 'T) :SOURCE :INCLUDE-BOOK)"
  "DEFUN NOT: the name is an evaluator builtin"
-- a ground-zero snapshot renamed to a special form: no provenance excuses it
#guard tamperFailsWith
  "(:DEFUN NOT :FORMALS (P) :BODY (IF P 'NIL 'T) :SOURCE :GROUND-ZERO)"
  "(:DEFUN IF :FORMALS (P) :BODY (IF P 'NIL 'T) :SOURCE :GROUND-ZERO)"
  "DEFUN IF: the name is a special form"
-- control: renaming to a name that is neither still parses
#guard (tamper "(:DEFUN NOT :FORMALS (P) :BODY (IF P 'NIL 'T) :SOURCE :GROUND-ZERO)"
    "(:DEFUN NOT-RENAMED :FORMALS (P) :BODY (IF P 'NIL 'T) :SOURCE :GROUND-ZERO)").any
  fun log => (ProofLog.parse log).toOption.isSome

-- FORMALS (second batch, 2026-12-11). ACL2 rejects a defun whose argument
-- list is not "a true list of distinct, legal variable names", so no
-- captured log has one; a log holding one was parsed, and the evaluator's
-- call path would bind such formals (`(X X)`: the first actual wins).
#guard tamperFailsWith "(:DEFUN MY-APP :FORMALS (X Y)" "(:DEFUN MY-APP :FORMALS (X X)"
  "DEFUN MY-APP: a formal occurs more than once"
#guard tamperFailsWith "(:DEFUN MY-LEN :FORMALS (X)" "(:DEFUN MY-LEN :FORMALS (T)"
  "DEFUN MY-LEN: the formal T is not a legal variable name"
#guard tamperFailsWith "(:DEFUN MY-APP :FORMALS (X Y)" "(:DEFUN MY-APP :FORMALS (X T)"
  "DEFUN MY-APP: the formal T is not a legal variable name"
#guard tamperFailsWith "(:DEFUN MY-LEN :FORMALS (X)" "(:DEFUN MY-LEN :FORMALS (*C*)"
  "DEFUN MY-LEN: the formal *C* is not a legal variable name"
#guard tamperFailsWith "(:DEFUN MY-APP :FORMALS (X Y)" "(:DEFUN MY-APP :FORMALS (X &REST)"
  "DEFUN MY-APP: the formal &REST is not a legal variable name"
-- a NIL formal is not a symbol to the reader: refused before, and still
#guard tamperFailsWith "(:DEFUN MY-LEN :FORMALS (X)" "(:DEFUN MY-LEN :FORMALS (NIL)"
  "DEFUN MY-LEN: non-symbol formal"
-- control: other formal names still parse
#guard (tamper "(:DEFUN MY-APP :FORMALS (X Y)" "(:DEFUN MY-APP :FORMALS (X* *Y)").any
  fun log => (ProofLog.parse log).toOption.isSome
-- every defun of the untampered log, ground-zero snapshots included, has
-- formals `formalsRefusal?` accepts (the check refuses no real event here)
#guard match (ProofLog.parse simpleLog).bind ClauseTree.buildDevelopment with
  | .ok dev =>
      dev.toWorld.defs.entries.all (fun kv => (formalsRefusal? kv.2.1).isNone)
      && dev.groundZeroSnapshotDefs.all (fun d => (formalsRefusal? d.2.1).isNone)
  | .error _ => false

-- no builtin-named ground-zero snapshot reaches the world
#guard match (ProofLog.parse simpleLog).bind ClauseTree.buildDevelopment with
  | .ok dev => builtinNames.all fun n => (dev.toWorld.defs.get? { name := n }).isNone
  | .error _ => false

-- THE STATEMENT IS ACL2's TRANSLATED TERM (2026-12-12). A `:DEFTHM` event
-- carries `:TFORMULA`, ACL2's translation, and `:FORMULA`, its `untranslate`
-- for display. The parser reads the statement from `:TFORMULA` and refuses
-- an event without one; `buildDevelopment` refuses a theorem whose root
-- clause is not `[:TFORMULA]`, so the replayed statement (built from the
-- root clause) is the event's translated theorem.
private def theoremsOf : Development → List ClauseProof
  | .bind (.theorem cp) rest => cp :: theoremsOf rest
  | .bind _ rest => theoremsOf rest
  | .done => []

private def buildFailsWith (log needle : String) : Bool :=
  match (ProofLog.parse log).bind ClauseTree.buildDevelopment with
  | .error e => (e.splitOn needle).length > 1
  | .ok _ => false

-- the statement the development holds is the translated one, and the
-- untranslated one is kept apart from it
#guard match (ProofLog.parse simpleLog).bind ClauseTree.buildDevelopment with
  | .ok dev =>
      ((theoremsOf dev).map fun cp => (toString cp.tformula, toString cp.displayFormula)) ==
        [("(EQUAL (MY-LEN (MY-APP X Y)) (BINARY-+ (MY-LEN X) (MY-LEN Y)))",
          "(EQUAL (MY-LEN (MY-APP X Y)) (+ (MY-LEN X) (MY-LEN Y)))")]
  | .error _ => false
-- no `:TFORMULA`: refused at parse
#guard tamperFailsWith
  " :TFORMULA (EQUAL (MY-LEN (MY-APP X Y)) (BINARY-+ (MY-LEN X) (MY-LEN Y))))" ")"
  "DEFTHM MY-LEN-MY-APP: missing :TFORMULA"
#guard refusesBothOrders simpleLog
  ":TFORMULA (EQUAL (MY-LEN (MY-APP X Y)) (BINARY-+ (MY-LEN X) (MY-LEN Y)))"
  ":TFORMULA NIL" "DEFTHM MY-LEN-MY-APP: duplicate :TFORMULA"
#guard refusesBothOrders simpleLog ":SOURCE :LOCAL" ":SOURCE :INCLUDE-BOOK"
  "DEFTHM MY-LEN-MY-APP: duplicate :SOURCE"
#guard tamperFailsWith ":DEFTHM MY-LEN-MY-APP :FORMULA" ":DEFTHM MY-LEN-MY-APP :OTHER NIL :FORMULA"
  "DEFTHM MY-LEN-MY-APP: unexpected :OTHER"
-- a `:TFORMULA` that is not the proof's Goal clause: refused when the tree
-- is built (here the untranslated form stands where the translated should)
#guard (tamper
    ":TFORMULA (EQUAL (MY-LEN (MY-APP X Y)) (BINARY-+ (MY-LEN X) (MY-LEN Y))))"
    ":TFORMULA (EQUAL (MY-LEN (MY-APP X Y)) (+ (MY-LEN X) (MY-LEN Y))))").any fun log =>
  buildFailsWith log "the root clause of theorem 'MY-LEN-MY-APP' is not its translated statement"
-- the display form is not read for meaning: changing it changes nothing
-- but the display field
#guard (tamper
    ":FORMULA (EQUAL (MY-LEN (MY-APP X Y)) (+ (MY-LEN X) (MY-LEN Y)))"
    ":FORMULA (LET ((Z 1)) Z)").any fun log =>
  match (ProofLog.parse log).bind ClauseTree.buildDevelopment with
  | .ok dev =>
      ((theoremsOf dev).map fun cp => toString cp.tformula) ==
        ["(EQUAL (MY-LEN (MY-APP X Y)) (BINARY-+ (MY-LEN X) (MY-LEN Y)))"]
  | .error _ => false

-- BUG-049 (2026-12-12): REAL captures made with the fork at 2eb34cfbbf,
-- before the fix, of the books beside them in `Tests/fixtures/bug-049/`
-- (`ACL2_CUSTOMIZATION=NONE saved_acl2 --no-sysinit` on the capture
-- script's five forms; the text from `(:BEGIN-PROOF-LOG)` on). In each a
-- proof ran with PROVE output inhibited, so the log has no record of it and
-- the next proof's first step holds its rewrite steps. The fixed fork cannot
-- write such a log; these pin that the Lean side does not take one for a
-- proof.
private def inhibitedTheoremLog : String :=
  include_str "fixtures/bug-049/inhibited-theorem.2eb34cfbbf.log"
private def inhibitedTheoremThenAdmissionLog : String :=
  include_str "fixtures/bug-049/inhibited-theorem-then-admission.2eb34cfbbf.log"

-- the captures are what the record describes: the inhibited theorem has no
-- step of its own, and the one `Goal` step in the log is the next proof's
-- and opens with a rewrite of the inhibited proof's redex
#guard (inhibitedTheoremLog.splitOn "(:STEP ").length = 2
#guard (inhibitedTheoremLog.splitOn "(:QED)").length = 2
#guard (inhibitedTheoremLog.splitOn
  ":INPUTCLAUSE ((EQUAL (CDR (CONS X Y)) Y)) :REWRITES ((:REWRITE-STEP :RUNE (:REWRITE CAR-CONS) :ORIGIN ABBREVIATION-EXPANSION :EQUIV EQUAL :LHS (CAR (CONS X Y)) :RHS X").length = 2
-- an inhibited theorem followed by a theorem: the theorem with no proof is
-- refused
#guard buildFailsWith inhibitedTheoremLog
  "theorem 'INH' has no closing (:QED) before the next (:DEFTHM)"
-- an inhibited theorem followed by an admission proved in the waterfall:
-- the admission's steps and (:QED) close the theorem's block, and the
-- block is refused because its root clause is not the theorem
#guard buildFailsWith inhibitedTheoremThenAdmissionLog
  "the root clause of theorem 'INH' is not its translated statement"

-- `:use` lemma instances (2026-12-12): the payload's record is
-- `:LMI-TRANSLATED`, the instances as ACL2 translated them. On the REAL
-- `05-hints` log: it parses; a payload carrying the old `:LMI-LST` (the
-- typed instances) is refused, and so is one with no translated field.
private def hintsLog : String :=
  include_str "../acl2_samples/recon-tests/05-hints.proof-log"

private def tamperHints := replaceOnce hintsLog

#guard (ProofLog.parse hintsLog).toOption.isSome
#guard (hintsLog.splitOn
  ":LMI-TRANSLATED ((:INSTANCE LEN2-APP-HELPER (X (CONS A B)))) :LMI-TYPED-DISPLAY ((:INSTANCE LEN2-APP-HELPER (X (CONS A B))))").length = 2
#guard (tamperHints " :LMI-TRANSLATED (" " :LMI-LST (").any fun log =>
  parseFailsWith log "USE-HINT: :LMI-LST (lemma instances as typed)"
#guard (tamperHints " :LMI-TRANSLATED (" " :LMI-OTHER (").any fun log =>
  parseFailsWith log "USE-HINT: missing :LMI-TRANSLATED"
-- the display field is not read: changing it changes nothing
#guard (tamperHints
    ":LMI-TYPED-DISPLAY ((:INSTANCE LEN2-APP-HELPER (X (CONS A B))))"
    ":LMI-TYPED-DISPLAY ((:INSTANCE SOMETHING-ELSE (Y (LIST 1 2))))").any fun log =>
  match ProofLog.parse log, ProofLog.parse hintsLog with
  | .ok a, .ok b => toString (repr a) == toString (repr b)
  | _, _ => false

-- A real :INSTANCE where the substitution ACL2 applied differs from the
-- typed one. Only the translated bindings are subject to these checks.
private def useLog : String :=
  include_str "../acl2_samples/pattern-tests/cov-use-translated.proof-log"

private def translated :=
  ":LMI-TRANSLATED ((:INSTANCE APP-ASSOC (A (CONS '1 (CONS '2 'NIL))) (B (BINARY-APPEND U V))))"

#guard (ProofLog.parse useLog).toOption.isSome
#guard refusesBothOrders useLog translated ":LMI-TRANSLATED NIL"
  "USE-HINT: duplicate :LMI-TRANSLATED"
#guard refusesEdit useLog translated (translated ++ " " ++ translated)
  "USE-HINT: duplicate :LMI-TRANSLATED"
#guard refusesBothOrders useLog ":CONSTRAINT-CL ('T)" ":CONSTRAINT-CL NIL"
  "USE-HINT: duplicate :CONSTRAINT-CL"
#guard refusesEdit useLog translated (":HYPS NIL " ++ translated)
  "USE-HINT: duplicate :HYPS"
#guard refusesEdit useLog translated (translated ++ " :LMI-LST NIL")
  "USE-HINT: :LMI-LST (lemma instances as typed)"
#guard refusesEdit useLog ":APPLICATION-CLAUSES NIL)" ":APPLICATION-CLAUSES NIL :LMI-LST)"
  "USE-HINT: missing value for :LMI-LST"
#guard refusesEdit useLog translated ("NIL " ++ translated)
  "USE-HINT: expected a keyword"
#guard refusesEdit useLog translated (translated ++ " :OTHER NIL")
  "USE-HINT: unexpected :OTHER"
#guard refusesEdit useLog translated ":LMI-TRANSLATED NIL"
  "USE-HINT: 0 :LMI-TRANSLATED entries for 1 :HYPS"
#guard refusesEdit useLog ":APPLICATION-CLAUSES NIL)" ")"
  "USE-HINT: missing :APPLICATION-CLAUSES"
#guard refusesEdit useLog ":APPLICATION-CLAUSES NIL)" ":APPLICATION-CLAUSES (X))"
  "USE-HINT: application clause not a list"
#guard refusesEdit useLog ":ORIGIN USE-HINT/PAYLOAD" ":ORIGIN OTHER"
  "USE-HINT: expected :ORIGIN USE-HINT/PAYLOAD"
#guard refusesEdit useLog ":ORIGIN USE-HINT/PAYLOAD :EQUIV EQUAL" ":ORIGIN USE-HINT/PAYLOAD :EQUIV IFF"
  "USE-HINT: expected :EQUIV EQUAL"
-- The STEP surrounding a hint must not be able to hide another trace.
#guard refusesEdit useLog ":REWRITES ((:COMPLEMENT-CLOSE"
  ":REWRITES NIL :REWRITES ((:COMPLEMENT-CLOSE" "STEP: duplicate :REWRITES"

#guard refusesBothOrders useLog "(A (CONS '1 (CONS '2 'NIL)))" "(A '7)"
  "USE-HINT: :INSTANCE binds A twice"
#guard refusesEdit useLog "(B (BINARY-APPEND U V))" "(B (BINARY-APPEND U V)) (T '7)"
  "USE-HINT: :INSTANCE cannot bind T"
#guard refusesEdit useLog "(B (BINARY-APPEND U V))" "(B (BINARY-APPEND U V)) (*C* '7)"
  "USE-HINT: :INSTANCE cannot bind *C*"
#guard refusesEdit useLog "(B (BINARY-APPEND U V))" "(B (BINARY-APPEND U V)) (&REST '7)"
  "USE-HINT: :INSTANCE cannot bind &REST"
#guard refusesEdit useLog "(B (BINARY-APPEND U V))" "(B (BINARY-APPEND U V)) (NIL '7)"
  "USE-HINT: malformed :INSTANCE binding"
#guard refusesEdit useLog "(B (BINARY-APPEND U V))" "(B (BINARY-APPEND U V) '7)"
  "USE-HINT: malformed :INSTANCE binding"

-- The display is still inert even if it mentions an illegal binding.
#guard (replaceOnce useLog "(A (LIST 1 2))" "(T '7)").any fun edited =>
  match ProofLog.parse useLog, ProofLog.parse edited with
  | .ok a, .ok b => toString (repr a) == toString (repr b)
  | _, _ => false

-- The same distinctness check applies to function names. A translated
-- lambda also has a list of distinct, legal formals.
private def sortsLog : String :=
  include_str "../acl2_samples/sorting/sorts-equivalent.proof-log"
private def fiHead := ":LMI-TRANSLATED ((:FUNCTIONAL-INSTANCE STRONG-SSORTFN1-IS-SSORTFN2 "
private def fiFirst := fiHead ++ "(SSORTFN1 (LAMBDA (X) (MSORT X)))"

#guard refusesEdit sortsLog fiFirst (fiFirst ++ " (SSORTFN1 (LAMBDA (Y) (ISORT Y)))")
  "USE-HINT: :FUNCTIONAL-INSTANCE binds SSORTFN1 twice"
#guard refusesEdit sortsLog fiFirst (fiHead ++ "(SSORTFN1 (LAMBDA (X X) (MSORT X)))")
  "USE-HINT: invalid :FUNCTIONAL-INSTANCE lambda formals"

end ACL2.Tests.LogRefusals
