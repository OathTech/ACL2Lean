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

/-- `simpleLog` with its one occurrence of `old` replaced by `new`; `none`
    if `old` does not occur exactly once (so a test cannot pass by tampering
    nothing). -/
private def tamper (old new : String) : Option String :=
  match simpleLog.splitOn old with
  | [pre, post] => some (pre ++ new ++ post)
  | _ => none

private def tamperFailsWith (old new needle : String) : Bool :=
  match tamper old new with
  | some log => parseFailsWith log needle
  | none => false

-- the untampered log parses, ground-zero snapshots of builtins included
#guard (ProofLog.parse simpleLog).toOption.isSome
#guard (simpleLog.splitOn "(:DEFUN NOT :FORMALS (P) :BODY (IF P 'NIL 'T) :SOURCE :GROUND-ZERO)").length = 2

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

end ACL2.Tests.LogRefusals
