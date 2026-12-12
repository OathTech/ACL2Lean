import ACL2Lean.Imported.Perm
import ACL2Lean.Imported.SortingReadings
import ACL2Lean.Imported.ExecGen

/-! # Imported: the sorting books — world-parametric support beyond perm

World-parametric (invariant L3) support for the SORTING WAYPOINT PROGRAM
(the sorting-completion-2 amended criteria): the LEXORDER Bool kit, the
ORDEREDP simulation (an instance of the `corr_chain2_enc` schematic —
ORDEREDP is EXACTLY `chain2Body "LEXORDER" "ORDEREDP"` in every sorting
book), and the assembly lemmas for the ordered-perms book's native
entries. The `memb`/`rm`/`perm` simulations are REUSED from
`Imported/Perm.lean` — the sorting books carry those defuns verbatim
(same formals, same bodies; the `by decide` world facts at each
log-derived world enforce this at build time). -/

open ACL2 ACL2.Replay ACL2.Lifting ACL2.Worlds.Perm ACL2.ExecGen

namespace ACL2.Worlds.Sorting

/-! ## The LEXORDER Bool kit

`lexorder` (the trusted-core primitive, Lexorder.lean) is two-valued;
`lexorderB` is its Bool reading, and the bridge lets the chain2
schematic consume LEXORDER as its comparison. -/

theorem lexorder_t_or_nil (x y : SExpr) :
    lexorder x y = SExpr.t ∨ lexorder x y = SExpr.nil := by
  fun_induction lexorder x y <;> first | assumption | simp

/-- The Bool reading of the two-valued `lexorder`. -/
def lexorderB (x y : SExpr) : Bool := lexorder x y == SExpr.t

/-- The chain2 fold IS Mathlib's `List.IsChain` — the fully idiomatic
    reading of the ORDEREDP-shaped recognizers. -/
theorem chain2Rec_iff_isChain (p : SExpr → SExpr → Bool) :
    ∀ xs : List SExpr,
      chain2Rec p xs = true ↔ xs.IsChain (fun a b => p a b = true)
  | [] => by simp [chain2Rec]
  | [_] => by simp [chain2Rec]
  | a :: b :: t => by
    rw [show chain2Rec p (a :: b :: t)
          = (p a b && chain2Rec p (b :: t)) from rfl,
        Bool.and_eq_true, chain2Rec_iff_isChain p (b :: t),
        List.isChain_cons_cons]

theorem lexorder_eq_boolEnc (x y : SExpr) :
    lexorder x y = boolEnc (lexorderB x y) := by
  unfold lexorderB
  rcases lexorder_t_or_nil x y with h | h <;> rw [h] <;> decide

/-- LEXORDER as a `corr_chain2_enc`-shaped comparison: the builtin call
    computes `boolEnc (lexorderB a b)`. -/
theorem callBuiltin_lexorder_boolEnc (a b : SExpr) :
    callBuiltinSym { name := "LEXORDER" } [a, b] = some (boolEnc (lexorderB a b)) := by
  show some (lexorder a b) = some (boolEnc (lexorderB a b))
  rw [lexorder_eq_boolEnc]

/-! ## ORDEREDP: the chain2 instance -/

/-- `(orderedp x)`. -/
abbrev orderedpT (x : SExpr) : SExpr := app1 "ORDEREDP" x

/-- The native reading of ORDEREDP: every adjacent pair is
    lexorder-related. -/
abbrev orderedpRec (xs : List SExpr) : Bool := chain2Rec lexorderB xs

/-- `orderedp` over an encoded argument computes `orderedpRec` — the
    chain2 schematic at `cmp = LEXORDER`. The h_fn body IS the sorting
    books' ORDEREDP verbatim (`chain2Body "LEXORDER" "ORDEREDP"`). -/
theorem corr_orderedp_enc (w : World)
    (h_fn : w.defs.get? { package := "ACL2", name := "ORDEREDP" }
      = some ([{ package := "ACL2", name := "X" }],
              chain2Body "LEXORDER" "ORDEREDP"))
    (h_no_consp : w.defs.get? ({ name := "CONSP" } : Symbol) = none)
    (h_no_cdr : w.defs.get? ({ name := "CDR" } : Symbol) = none)
    (h_no_car : w.defs.get? ({ name := "CAR" } : Symbol) = none)
    (h_no_lexorder : w.defs.get? ({ name := "LEXORDER" } : Symbol) = none) :
    ∀ (xs : List SExpr) (e' : Env) (a : SExpr),
    (∃ N, ∀ f ≥ N, evalOpt f w e' a = some (enc xs)) →
    ∃ N, ∀ f ≥ N, evalOpt f w e' (orderedpT a)
      = some (boolEnc (orderedpRec xs)) :=
  corr_chain2_enc w "LEXORDER" "ORDEREDP" lexorderB (by decide) (by decide)
    h_fn h_no_consp h_no_cdr h_no_car h_no_lexorder
    callBuiltin_lexorder_boolEnc

/-! ## The ordered-perms assemblies -/

def aS : Symbol := { package := "ACL2", name := "A" }
def eS : Symbol := { package := "ACL2", name := "E" }
def aT : SExpr := .atom (.symbol { name := "A" })
def eT : SExpr := .atom (.symbol { name := "E" })

/-- The ORDEREDP-RM replayed-statement formula — the root Goal clause,
    exactly as the log emits it:
    `(IMPLIES (ORDEREDP A) (ORDEREDP (RM E A)))`. -/
def orderedp_rmFormula : SExpr :=
  impliesT (orderedpT aT) (orderedpT (rmT eT aT))

/-- ORDEREDP-RM, natively: erasing an element preserves adjacent-pair
    lexorder-sortedness. -/
theorem orderedp_rm_native_of_replayed (w : World)
    (h_orderedp : w.defs.get? { package := "ACL2", name := "ORDEREDP" }
      = some ([{ package := "ACL2", name := "X" }],
              chain2Body "LEXORDER" "ORDEREDP"))
    (h_rm : w.defs.get? { package := "ACL2", name := "RM" }
      = some ([{ package := "ACL2", name := "E" },
               { package := "ACL2", name := "X" }], rmBody))
    (h_no_consp : w.defs.get? ({ name := "CONSP" } : Symbol) = none)
    (h_no_equal : w.defs.get? ({ name := "EQUAL" } : Symbol) = none)
    (h_no_car : w.defs.get? ({ name := "CAR" } : Symbol) = none)
    (h_no_cdr : w.defs.get? ({ name := "CDR" } : Symbol) = none)
    (h_no_cons : w.defs.get? ({ name := "CONS" } : Symbol) = none)
    (h_no_lexorder : w.defs.get? ({ name := "LEXORDER" } : Symbol) = none)
    (h_no_implies : w.defs.get? ({ name := "IMPLIES" } : Symbol) = none)
    (hreplayed : ∀ env : Env, ∃ N, ∀ f, f ≥ N → ∃ v,
      evalOpt f w env orderedp_rmFormula = some v ∧ v ≠ SExpr.nil)
    (ev : SExpr) (xs : List SExpr)
    (h : orderedpRec xs = true) :
    orderedpRec (xs.erase ev) = true := by
  let e : Env := (({} : Env).insert aS (enc xs)).insert eS ev
  have he : ∃ N, ∀ f ≥ N, evalOpt f w e eT = some ev :=
    re_val_var_get w e { name := "E" } ev (by
      show e.get? eS = some ev
      rw [show e = (({} : Env).insert aS (enc xs)).insert eS ev from rfl,
          Env.get?_insert, ite_eq_left (by decide)])
  have ha : ∃ N, ∀ f ≥ N, evalOpt f w e aT = some (enc xs) :=
    re_val_var_get w e { name := "A" } (enc xs) (by
      show e.get? aS = some (enc xs)
      rw [show e = (({} : Env).insert aS (enc xs)).insert eS ev from rfl,
          Env.get?_insert, ite_eq_right (by decide), Env.get?_insert,
          ite_eq_left (by decide)])
  have hP := corr_orderedp_enc w h_orderedp h_no_consp h_no_cdr h_no_car
    h_no_lexorder xs e aT ha
  have hrm := corr_rm_enc w h_rm h_no_consp h_no_equal h_no_car h_no_cdr
    h_no_cons xs e eT aT ev he ha
  have hC := corr_orderedp_enc w h_orderedp h_no_consp h_no_cdr h_no_car
    h_no_lexorder (xs.erase ev) e (rmT eT aT) hrm
  have hImp := conv_builtin2 w e { name := "IMPLIES" } _ _ _ _ _ (by decide)
    h_no_implies hP hC (callBuiltin_implies _ _)
  have hIt := implies_t_of_ne_nil (replayed_pins_ne_nil (hreplayed e) hImp)
  have hp : Logic.toBool (boolEnc (orderedpRec xs)) = true := by
    rw [h]; rfl
  exact bool_true_of_cond_truthy (truthy_of_implies_t hIt hp)

/-! ## CAR-RM -/

private abbrev ifT (c t e : SExpr) : SExpr :=
  .cons (.atom (.symbol { name := "IF" })) (.cons c (.cons t (.cons e .nil)))
private def qNil : SExpr :=
  .cons (.atom (.symbol { name := "QUOTE" })) (.cons SExpr.nil .nil)

/-- `car` of an encoded list is `headD nil` — the native reading of CAR on
    the list fragment. -/
theorem car_enc (l : List SExpr) : Logic.car (enc l) = l.headD SExpr.nil := by
  cases l <;> rfl

/-- The CAR-RM replayed-statement formula — the root Goal clause, exactly
    as the log emits it (the AND already if-expanded by clausification):
    `(EQUAL (CAR (RM E A))
            (IF (CONSP A) (IF (EQUAL E (CAR A)) (CAR (CDR A)) (CAR A))
                'NIL))`. -/
def car_rmFormula : SExpr :=
  equalT (carT (rmT eT aT))
    (ifT (conspT aT)
      (ifT (equalT eT (carT aT)) (carT (cdrT aT)) (carT aT))
      qNil)

/-- CAR-RM's native right-hand side: the head of the erased list, by
    cases on whether the erased element was the head. -/
def carRmSpec (ev : SExpr) (xs : List SExpr) : SExpr :=
  match xs with
  | [] => SExpr.nil
  | a :: t => bif ev == a then t.headD SExpr.nil else a

/-- CAR-RM, natively: the head of `xs.erase ev` — nil on the empty list,
    else the tail's head if the head was erased, else the head. -/
theorem car_rm_native_of_replayed (w : World)
    (h_rm : w.defs.get? { package := "ACL2", name := "RM" }
      = some ([{ package := "ACL2", name := "E" },
               { package := "ACL2", name := "X" }], rmBody))
    (h_no_consp : w.defs.get? ({ name := "CONSP" } : Symbol) = none)
    (h_no_equal : w.defs.get? ({ name := "EQUAL" } : Symbol) = none)
    (h_no_car : w.defs.get? ({ name := "CAR" } : Symbol) = none)
    (h_no_cdr : w.defs.get? ({ name := "CDR" } : Symbol) = none)
    (h_no_cons : w.defs.get? ({ name := "CONS" } : Symbol) = none)
    (hreplayed : ∀ env : Env, ∃ N, ∀ f, f ≥ N → ∃ v,
      evalOpt f w env car_rmFormula = some v ∧ v ≠ SExpr.nil)
    (ev : SExpr) (xs : List SExpr) :
    (xs.erase ev).headD SExpr.nil = carRmSpec ev xs := by
  let e : Env := (({} : Env).insert aS (enc xs)).insert eS ev
  have he : ∃ N, ∀ f ≥ N, evalOpt f w e eT = some ev :=
    re_val_var_get w e { name := "E" } ev (by
      show e.get? eS = some ev
      rw [show e = (({} : Env).insert aS (enc xs)).insert eS ev from rfl,
          Env.get?_insert, ite_eq_left (by decide)])
  have ha : ∃ N, ∀ f ≥ N, evalOpt f w e aT = some (enc xs) :=
    re_val_var_get w e { name := "A" } (enc xs) (by
      show e.get? aS = some (enc xs)
      rw [show e = (({} : Env).insert aS (enc xs)).insert eS ev from rfl,
          Env.get?_insert, ite_eq_right (by decide), Env.get?_insert,
          ite_eq_left (by decide)])
  -- LHS: (car (rm e a)) computes the erased list's car
  have hrm := corr_rm_enc w h_rm h_no_consp h_no_equal h_no_car h_no_cdr
    h_no_cons xs e eT aT ev he ha
  have hL : ∃ N, ∀ f ≥ N, evalOpt f w e (carT (rmT eT aT))
      = some (Logic.car (enc (xs.erase ev))) :=
    conv_builtin1 w e { name := "CAR" } _ _ _ (by decide) h_no_car hrm
      (callBuiltin_car _)
  -- RHS: the if-tree, by cases on xs
  have hconsp : ∃ N, ∀ f ≥ N, evalOpt f w e (conspT aT)
      = some (Logic.consp (enc xs)) :=
    conv_builtin1 w e { name := "CONSP" } _ _ _ (by decide) h_no_consp ha
      (callBuiltin_consp _)
  have hR : ∃ N, ∀ f ≥ N, evalOpt f w e
      (ifT (conspT aT)
        (ifT (equalT eT (carT aT)) (carT (cdrT aT)) (carT aT)) qNil)
      = some (carRmSpec ev xs) := by
    match xs with
    | [] =>
      exact conv_if_false' w e _ _ _ _ hconsp (re_val_quote w e SExpr.nil)
    | a :: t =>
      have hcarA : ∃ N, ∀ f ≥ N, evalOpt f w e (carT aT) = some a := by
        have h0 := conv_builtin1 w e { name := "CAR" } aT _ _ (by decide)
          h_no_car ha (callBuiltin_car _)
        simpa [enc, Logic.car, app1, app2] using h0  -- v4.33 #13636 (cf. Lifting.lean)
      have hcdrA : ∃ N, ∀ f ≥ N, evalOpt f w e (cdrT aT) = some (enc t) := by
        have h0 := conv_builtin1 w e { name := "CDR" } aT _ _ (by decide)
          h_no_cdr ha (callBuiltin_cdr _)
        simpa [enc, Logic.cdr, app1, app2] using h0
      have heq : ∃ N, ∀ f ≥ N, evalOpt f w e (equalT eT (carT aT))
          = some (Logic.equal ev a) :=
        conv_equalT w e eT (carT aT) ev a h_no_equal he hcarA
      have hinner : ∃ N, ∀ f ≥ N, evalOpt f w e
          (ifT (equalT eT (carT aT)) (carT (cdrT aT)) (carT aT))
          = some (carRmSpec ev (a :: t)) := by
        cases hcase : ev == a with
        | true =>
          have hcarcdr : ∃ N, ∀ f ≥ N, evalOpt f w e (carT (cdrT aT))
              = some (Logic.car (enc t)) :=
            conv_builtin1 w e { name := "CAR" } _ _ _ (by decide) h_no_car
              hcdrA (callBuiltin_car _)
          have := conv_if_true w e (equalT eT (carT aT)) (carT (cdrT aT))
            (carT aT) (Logic.equal ev a) (Logic.car (enc t)) heq
            (by simp [Logic.equal, hcase, SExpr.t]) hcarcdr
          rw [car_enc] at this
          simpa only [carRmSpec, hcase, Bool.cond_true] using this
        | false =>
          have heqn : ∃ N, ∀ f ≥ N, evalOpt f w e (equalT eT (carT aT))
              = some SExpr.nil := by
            simpa [Logic.equal, hcase] using heq
          have := conv_if_false' w e (equalT eT (carT aT)) (carT (cdrT aT))
            (carT aT) a heqn hcarA
          simpa only [carRmSpec, hcase, Bool.cond_false] using this
      have := conv_if_true w e (conspT aT) _ qNil (Logic.consp (enc (a :: t)))
        (carRmSpec ev (a :: t)) hconsp (by simp [enc, Logic.consp]) hinner
      exact this
  -- the equational ender, then read both values natively
  have hnat := native_of_replayed_equal w e idRep (carT (rmT eT aT)) _
    (Logic.car (enc (xs.erase ev))) (carRmSpec ev xs) h_no_equal hL hR
    (hreplayed e)
  rw [← car_enc]
  exact hnat

/-! ## The isort book: `insert` / `isort` exec kit

The two-stage lift (docs/plans/2026-07-06_two-stage-lift.md) for the
isort book's defuns, plus the `tp:INSERT` discharger (`(CONSP (INSERT E
X))` — every branch of the body is a `cons`). -/

def xS : Symbol := { package := "ACL2", name := "X" }
def xT : SExpr := .atom (.symbol { name := "X" })

abbrev insertT (e x : SExpr) : SExpr := app2 "INSERT" e x
abbrev isortT (x : SExpr) : SExpr := app1 "ISORT" x
private abbrev lexT (a b : SExpr) : SExpr := app2 "LEXORDER" a b

/-- `(defun insert (e x) …)`, macroexpanded — exactly as the sorting
    books' logs carry it. -/
def insertBody : SExpr :=
  ifT (conspT xT)
    (ifT (lexT eT (carT xT))
      (consT eT xT)
      (consT (carT xT) (insertT eT (cdrT xT))))
    (consT eT xT)

/-- `(defun isort (x) …)`, macroexpanded. -/
def isortBody : SExpr :=
  ifT (conspT xT) (insertT (carT xT) (isortT (cdrT xT))) qNil

private def insert_sym : Symbol := { package := "ACL2", name := "INSERT" }
private def isort_sym : Symbol := { package := "ACL2", name := "ISORT" }

private theorem callBuiltin_lexorder (a b : SExpr) :
    callBuiltinSym { name := "LEXORDER" } [a, b] = some (lexorder a b) := rfl

/-- `insert`'s body as a total Lean function (shape-exact, D2) —
    GENERATED (1b retirement: the hand def this replaces is reproduced
    by the generator's body walk; every downstream consumer, starting
    with the hand `insert_exec_corr`, re-elaborates against it). -/
derive_exec% insertExec corr insert_exec_corr for insert_sym
  formals [eS, xS] body insertBody measured 1

/-- `insert`'s native reading: ordered insertion by `lexorderB`. -/
def insertL (e : SExpr) : List SExpr → List SExpr
  | [] => [e]
  | a :: t => bif lexorderB e a then e :: a :: t else a :: insertL e t

private theorem toBool_lexorder (e a : SExpr) :
    Logic.toBool (lexorder e a) = lexorderB e a := by
  rw [lexorder_eq_boolEnc]; cases lexorderB e a <;> rfl

/-- Stage 2: `insertExec` on an encoded list computes `insertL` —
    GENERATED (`derive_sim%`, charter item 2): the iso is proved by the
    fixed template off `insertL`'s own recursion. -/
derive_sim% insertExec_enc for "INSERT"
  vars (e : raw) (xs : list)
  exec [e, xs]
  native (enc (insertL e xs))
  simp [insertL, lexorder_eq_boolEnc]
  induct functional (insertL e xs)

/-- `isort`'s body as a total Lean function — GENERATED (the INSERT call
    resolves through the kit registry). -/
derive_exec% isortExec corr isort_exec_corr for isort_sym
  formals [xS] body isortBody measured 0

/-- `isort`'s native reading: insertion sort by `lexorderB`. -/
def isortL : List SExpr → List SExpr
  | [] => []
  | a :: t => insertL a (isortL t)

/-- Stage 2: `isortExec` on an encoded list computes `isortL` —
    GENERATED; the INSERT callee iso resolves through the kit registry. -/
derive_sim% isortExec_enc for "ISORT"
  vars (xs : list)
  exec [xs]
  native (enc (isortL xs))
  simp [isortL]
  induct functional (isortL xs)

/-- `isort` over an encoded argument computes `isortL` under `enc`. -/
theorem corr_isort_enc (w : World)
    (h_insert : w.defs.get? insert_sym = some ([eS, xS], insertBody))
    (h_isort : w.defs.get? isort_sym = some ([xS], isortBody))
    (h_no_consp : w.defs.get? ({ name := "CONSP" } : Symbol) = none)
    (h_no_car : w.defs.get? ({ name := "CAR" } : Symbol) = none)
    (h_no_cdr : w.defs.get? ({ name := "CDR" } : Symbol) = none)
    (h_no_cons : w.defs.get? ({ name := "CONS" } : Symbol) = none)
    (h_no_lexorder : w.defs.get? ({ name := "LEXORDER" } : Symbol) = none) :
    ∀ (xs : List SExpr) (e' : Env) (x : SExpr),
    (∃ N, ∀ f ≥ N, evalOpt f w e' x = some (enc xs)) →
    ∃ N, ∀ f ≥ N, evalOpt f w e' (isortT x) = some (enc (isortL xs)) := by
  intro xs e' x hx
  have h := isort_exec_corr w h_insert h_isort h_no_consp h_no_car h_no_cdr
    h_no_cons h_no_lexorder e' x (enc xs) hx
  rwa [isortExec_enc] at h

/-! ## The `tp:INSERT` discharger — RETIRED (TP-replay arc increment 2,
2026-08-13). `dis_insert_tp` is GONE: `(CONSP (INSERT E X))` now arrives
from the driver's TP prover, off INSERT's own emitted
`:TYPE-PRESCRIPTION` corollary + `:LEAVES` (every emitted return-path
leaf is a `CONS` with ACL2's verdict `3072` = `*ts-cons*`). -/

/-! ## The ORDEREDP-ISORT assembly -/

/-- The ORDEREDP-ISORT replayed-statement formula: `(ORDEREDP (ISORT X))`. -/
def orderedp_isortFormula : SExpr := orderedpT (isortT xT)

/-- ORDEREDP-ISORT, natively: INSERTION SORT ALWAYS SORTS — the output of
    `isortL` is adjacent-pair lexorder-sorted, for every input list. -/
theorem orderedp_isort_native_of_replayed (w : World)
    (h_insert : w.defs.get? insert_sym = some ([eS, xS], insertBody))
    (h_isort : w.defs.get? isort_sym = some ([xS], isortBody))
    (h_orderedp : w.defs.get? { package := "ACL2", name := "ORDEREDP" }
      = some ([{ package := "ACL2", name := "X" }],
              chain2Body "LEXORDER" "ORDEREDP"))
    (h_no_consp : w.defs.get? ({ name := "CONSP" } : Symbol) = none)
    (h_no_car : w.defs.get? ({ name := "CAR" } : Symbol) = none)
    (h_no_cdr : w.defs.get? ({ name := "CDR" } : Symbol) = none)
    (h_no_cons : w.defs.get? ({ name := "CONS" } : Symbol) = none)
    (h_no_lexorder : w.defs.get? ({ name := "LEXORDER" } : Symbol) = none)
    (hreplayed : ∀ env : Env, ∃ N, ∀ f, f ≥ N → ∃ v,
      evalOpt f w env orderedp_isortFormula = some v ∧ v ≠ SExpr.nil)
    (xs : List SExpr) :
    orderedpRec (isortL xs) = true := by
  let e : Env := ({} : Env).insert xS (enc xs)
  have hx : ∃ N, ∀ f ≥ N, evalOpt f w e xT = some (enc xs) :=
    re_val_var_get w e { name := "X" } (enc xs) (by
      show e.get? xS = some (enc xs)
      rw [show e = ({} : Env).insert xS (enc xs) from rfl,
          Env.get?_insert, ite_eq_left (by decide)])
  have hisort := corr_isort_enc w h_insert h_isort h_no_consp h_no_car
    h_no_cdr h_no_cons h_no_lexorder xs e xT hx
  have hord := corr_orderedp_enc w h_orderedp h_no_consp h_no_cdr h_no_car
    h_no_lexorder (isortL xs) e (isortT xT) hisort
  exact bool_true_of_cond_truthy (toBool_true_of_ne_nil
    (replayed_pins_ne_nil (hreplayed e) hord))

/-! ## Ground-zero rule dischargers

The stored ground-zero rewrite rules (`(:GROUND-ZERO-RULES …)`) cited as
`rule:` conditions by the sorting rows, as world-parametric value-level
facts. Each type matches `mkRuleHypType` of the emitted spec exactly:
`∀ env', EvTrue hyp → … → ∃N ∀f≥N, eval lhs = eval rhs`. -/

private abbrev notT (a : SExpr) : SExpr := app1 "NOT" a

/-! ## EQUAL-CONS -/

def bS : Symbol := { package := "ACL2", name := "B" }
def bT : SExpr := .atom (.symbol { name := "B" })

/-- The EQUAL-CONS replayed-statement formula — the root Goal clause:
    `(EQUAL (EQUAL (CONS A B) X)
            (IF (CONSP X) (IF (EQUAL A (CAR X)) (EQUAL B (CDR X)) 'NIL)
                'NIL))`. -/
def equal_consFormula : SExpr :=
  equalT (equalT (consT aT bT) xT)
    (ifT (conspT xT)
      (ifT (equalT aT (carT xT)) (equalT bT (cdrT xT)) qNil)
      qNil)

/-- EQUAL-CONS's native right-hand side: componentwise equality against a
    cons, false against a non-cons. -/
def equalConsSpec (av bv xv : SExpr) : Bool :=
  match xv with
  | .cons c d => av == c && bv == d
  | _ => false

/-- EQUAL-CONS, natively: equality with a cons decomposes componentwise
    (ACL2's cons-equation decode, as a Bool fact over `==`). -/
theorem equal_cons_native_of_replayed (w : World)
    (h_no_consp : w.defs.get? ({ name := "CONSP" } : Symbol) = none)
    (h_no_equal : w.defs.get? ({ name := "EQUAL" } : Symbol) = none)
    (h_no_car : w.defs.get? ({ name := "CAR" } : Symbol) = none)
    (h_no_cdr : w.defs.get? ({ name := "CDR" } : Symbol) = none)
    (h_no_cons : w.defs.get? ({ name := "CONS" } : Symbol) = none)
    (hreplayed : ∀ env : Env, ∃ N, ∀ f, f ≥ N → ∃ v,
      evalOpt f w env equal_consFormula = some v ∧ v ≠ SExpr.nil)
    (av bv xv : SExpr) :
    (SExpr.cons av bv == xv) = equalConsSpec av bv xv := by
  let e : Env := ((({} : Env).insert xS xv).insert bS bv).insert aS av
  have ha : ∃ N, ∀ f ≥ N, evalOpt f w e aT = some av :=
    re_val_var_get w e { name := "A" } av (by
      show e.get? aS = some av
      rw [show e = ((({} : Env).insert xS xv).insert bS bv).insert aS av
            from rfl,
          Env.get?_insert, ite_eq_left (by decide)])
  have hb : ∃ N, ∀ f ≥ N, evalOpt f w e bT = some bv :=
    re_val_var_get w e { name := "B" } bv (by
      show e.get? bS = some bv
      rw [show e = ((({} : Env).insert xS xv).insert bS bv).insert aS av
            from rfl,
          Env.get?_insert, ite_eq_right (by decide), Env.get?_insert,
          ite_eq_left (by decide)])
  have hx : ∃ N, ∀ f ≥ N, evalOpt f w e xT = some xv :=
    re_val_var_get w e { name := "X" } xv (by
      show e.get? xS = some xv
      rw [show e = ((({} : Env).insert xS xv).insert bS bv).insert aS av
            from rfl,
          Env.get?_insert, ite_eq_right (by decide), Env.get?_insert,
          ite_eq_right (by decide), Env.get?_insert, ite_eq_left (by decide)])
  -- LHS: (equal (cons a b) x) computes Logic.equal (cons av bv) xv
  have hcons := conv_builtin2 w e { name := "CONS" } aT bT av bv
    (Logic.cons av bv) (by decide) h_no_cons ha hb rfl
  have hL := conv_builtin2 w e { name := "EQUAL" } (consT aT bT) xT
    (Logic.cons av bv) xv (Logic.equal (Logic.cons av bv) xv) (by decide)
    h_no_equal hcons hx (callBuiltin_equal _ _)
  -- RHS: the if-tree, by cases on xv
  have hconsp := conv_builtin1 w e { name := "CONSP" } xT xv
    (Logic.consp xv) (by decide) h_no_consp hx (callBuiltin_consp _)
  have hR : ∃ N, ∀ f ≥ N, evalOpt f w e
      (ifT (conspT xT)
        (ifT (equalT aT (carT xT)) (equalT bT (cdrT xT)) qNil)
        qNil)
      = some (boolEnc (equalConsSpec av bv xv)) := by
    match xv with
    | .cons c d =>
      have hcar : ∃ N, ∀ f ≥ N, evalOpt f w e (carT xT) = some c := by
        have h0 := conv_builtin1 w e { name := "CAR" } xT (.cons c d)
          (Logic.car (.cons c d)) (by decide) h_no_car hx (callBuiltin_car _)
        simpa [Logic.car, app1, app2] using h0
      have hcdr : ∃ N, ∀ f ≥ N, evalOpt f w e (cdrT xT) = some d := by
        have h0 := conv_builtin1 w e { name := "CDR" } xT (.cons c d)
          (Logic.cdr (.cons c d)) (by decide) h_no_cdr hx (callBuiltin_cdr _)
        simpa [Logic.cdr, app1, app2] using h0
      have heqA := conv_builtin2 w e { name := "EQUAL" } aT (carT xT) av c
        (Logic.equal av c) (by decide) h_no_equal ha hcar
        (callBuiltin_equal _ _)
      have heqB := conv_builtin2 w e { name := "EQUAL" } bT (cdrT xT) bv d
        (Logic.equal bv d) (by decide) h_no_equal hb hcdr
        (callBuiltin_equal _ _)
      have hinner : ∃ N, ∀ f ≥ N, evalOpt f w e
          (ifT (equalT aT (carT xT)) (equalT bT (cdrT xT)) qNil)
          = some (boolEnc (equalConsSpec av bv (.cons c d))) := by
        cases hac : av == c with
        | true =>
          have := conv_if_true w e (equalT aT (carT xT))
            (equalT bT (cdrT xT)) qNil (Logic.equal av c) (Logic.equal bv d)
            heqA (by simp [Logic.equal, hac, SExpr.t]) heqB
          have hval : Logic.equal bv d
              = boolEnc (equalConsSpec av bv (.cons c d)) := by
            simp only [equalConsSpec, hac, Bool.true_and, Logic.equal,
              boolEnc]
            cases hbd : bv == d <;> simp
          rwa [hval] at this
        | false =>
          have heqAn : ∃ N, ∀ f ≥ N,
              evalOpt f w e (equalT aT (carT xT)) = some SExpr.nil := by
            simpa [Logic.equal, hac, app1, app2] using heqA
          have := conv_if_false' w e (equalT aT (carT xT))
            (equalT bT (cdrT xT)) qNil SExpr.nil heqAn
            (re_val_quote w e SExpr.nil)
          have hval : SExpr.nil
              = boolEnc (equalConsSpec av bv (.cons c d)) := by
            simp [equalConsSpec, hac, boolEnc]
          rwa [hval] at this
      have := conv_if_true w e (conspT xT) _ qNil
        (Logic.consp (.cons c d))
        (boolEnc (equalConsSpec av bv (.cons c d))) hconsp rfl hinner
      exact this
    | .nil =>
      have := conv_if_false' w e (conspT xT)
        (ifT (equalT aT (carT xT)) (equalT bT (cdrT xT)) qNil) qNil
        SExpr.nil hconsp (re_val_quote w e SExpr.nil)
      simpa [equalConsSpec, boolEnc] using this
    | .atom a =>
      have := conv_if_false' w e (conspT xT)
        (ifT (equalT aT (carT xT)) (equalT bT (cdrT xT)) qNil) qNil
        SExpr.nil hconsp (re_val_quote w e SExpr.nil)
      simpa [equalConsSpec, boolEnc] using this
  -- the equational ender, then read the Logic.equal as ==
  have hnat := native_of_replayed_equal w e idRep _ _
    (Logic.equal (Logic.cons av bv) xv) (boolEnc (equalConsSpec av bv xv))
    h_no_equal hL hR (hreplayed e)
  have hcond : ∀ b : Bool,
      (if b = true then SExpr.t else SExpr.nil) = boolEnc b :=
    fun b => by cases b <;> rfl
  have : Logic.equal (Logic.cons av bv) xv
      = boolEnc (SExpr.cons av bv == xv) := by
    simp only [Logic.cons, Logic.equal]
    exact hcond _
  rw [this] at hnat
  exact bool_of_cond_eq hnat

/-! ## ORDERED-PERMS — the book's capstone: for lexorder-sorted lists,
    equality IS permutation-equivalence -/

private def permT' (x y : SExpr) : SExpr :=
  .cons (.atom (.symbol { name := "PERM" })) (.cons x (.cons y .nil))
private def trueListpT (x : SExpr) : SExpr :=
  .cons (.atom (.symbol { name := "TRUE-LISTP" })) (.cons x .nil)

/-- The ORDERED-PERMS replayed-statement formula — the root Goal clause,
    exactly as the log emits it:
    `(IMPLIES (IF (TRUE-LISTP A) (IF (TRUE-LISTP B)
                 (IF (ORDEREDP A) (ORDEREDP B) 'NIL) 'NIL) 'NIL)
              (EQUAL (EQUAL A B) (PERM A B)))`. -/
def ordered_permsFormula : SExpr :=
  impliesT
    (ifT (trueListpT aT)
      (ifT (trueListpT bT)
        (ifT (orderedpT aT) (orderedpT bT) qNil) qNil) qNil)
    (equalT (equalT aT bT) (permT' aT bT))

/-- Encodings are BEq exactly when the lists are (`enc` is injective and
    `SExpr`'s BEq is lawful decidable equality). -/
private theorem enc_beq (xs ys : List SExpr) :
    (enc xs == enc ys) = (xs == ys) := by
  by_cases h : xs = ys
  · subst h; simp
  · have hne : enc xs ≠ enc ys := fun hE => h (enc_inj hE)
    simp [h, hne]

/-- ORDERED-PERMS, natively: for lexorder-sorted lists, list equality IS
    permutation-equivalence (the Bool identity `(xs == ys) = xs.isPerm ys`).
    The replayed statement is consumed at exactly one seam. -/
theorem ordered_perms_native_of_replayed (w : World)
    (h_orderedp : w.defs.get? { package := "ACL2", name := "ORDEREDP" }
      = some ([{ package := "ACL2", name := "X" }],
              chain2Body "LEXORDER" "ORDEREDP"))
    (h_perm : w.defs.get? { package := "ACL2", name := "PERM" }
      = some ([{ package := "ACL2", name := "X" },
               { package := "ACL2", name := "Y" }], permBody))
    (h_memb : w.defs.get? { package := "ACL2", name := "MEMB" }
      = some ([{ package := "ACL2", name := "A" },
               { package := "ACL2", name := "X" }], membBody))
    (h_rm : w.defs.get? { package := "ACL2", name := "RM" }
      = some ([{ package := "ACL2", name := "E" },
               { package := "ACL2", name := "X" }], rmBody))
    (h_no_consp : w.defs.get? ({ name := "CONSP" } : Symbol) = none)
    (h_no_equal : w.defs.get? ({ name := "EQUAL" } : Symbol) = none)
    (h_no_car : w.defs.get? ({ name := "CAR" } : Symbol) = none)
    (h_no_cdr : w.defs.get? ({ name := "CDR" } : Symbol) = none)
    (h_no_cons : w.defs.get? ({ name := "CONS" } : Symbol) = none)
    (h_no_lexorder : w.defs.get? ({ name := "LEXORDER" } : Symbol) = none)
    (h_no_implies : w.defs.get? ({ name := "IMPLIES" } : Symbol) = none)
    (h_no_truelistp : w.defs.get? ({ name := "TRUE-LISTP" } : Symbol) = none)
    (hreplayed : ∀ env : Env, ∃ N, ∀ f, f ≥ N → ∃ v,
      evalOpt f w env ordered_permsFormula = some v ∧ v ≠ SExpr.nil)
    (xs ys : List SExpr)
    (hx : orderedpRec xs = true) (hy : orderedpRec ys = true) :
    (xs == ys) = xs.isPerm ys := by
  let e : Env := (({} : Env).insert bS (enc ys)).insert aS (enc xs)
  have ha : ∃ N, ∀ f ≥ N, evalOpt f w e aT = some (enc xs) :=
    re_val_var_get w e { name := "A" } (enc xs) (by
      show e.get? aS = some (enc xs)
      rw [show e = (({} : Env).insert bS (enc ys)).insert aS (enc xs)
            from rfl,
          Env.get?_insert, ite_eq_left (by decide)])
  have hb : ∃ N, ∀ f ≥ N, evalOpt f w e bT = some (enc ys) :=
    re_val_var_get w e { name := "B" } (enc ys) (by
      show e.get? bS = some (enc ys)
      rw [show e = (({} : Env).insert bS (enc ys)).insert aS (enc xs)
            from rfl,
          Env.get?_insert, ite_eq_right (by decide), Env.get?_insert,
          ite_eq_left (by decide)])
  -- the four antecedent conjuncts, all truthy
  have htlA : ∃ N, ∀ f ≥ N,
      evalOpt f w e (trueListpT aT) = some SExpr.t := by
    have := conv_builtin1 w e { name := "TRUE-LISTP" } aT (enc xs)
      (Logic.trueListp (enc xs)) (by decide) h_no_truelistp ha rfl
    rwa [trueListp_enc] at this
  have htlB : ∃ N, ∀ f ≥ N,
      evalOpt f w e (trueListpT bT) = some SExpr.t := by
    have := conv_builtin1 w e { name := "TRUE-LISTP" } bT (enc ys)
      (Logic.trueListp (enc ys)) (by decide) h_no_truelistp hb rfl
    rwa [trueListp_enc] at this
  have hoA := corr_orderedp_enc w h_orderedp h_no_consp h_no_cdr h_no_car
    h_no_lexorder xs e aT ha
  have hoB := corr_orderedp_enc w h_orderedp h_no_consp h_no_cdr h_no_car
    h_no_lexorder ys e bT hb
  -- the antecedent IF-nest evaluates through its all-true spine to the
  -- innermost conjunct's value, `boolEnc (orderedpRec ys)` = t
  have hAnt : ∃ N, ∀ f ≥ N,
      evalOpt f w e (ifT (trueListpT aT)
        (ifT (trueListpT bT)
          (ifT (orderedpT aT) (orderedpT bT) qNil) qNil) qNil)
        = some (boolEnc (orderedpRec ys)) := by
    have h3 := conv_if_true w e (orderedpT aT) (orderedpT bT) qNil
      (boolEnc (orderedpRec xs)) (boolEnc (orderedpRec ys)) hoA
      (by rw [hx]; rfl) hoB
    have h2 := conv_if_true w e (trueListpT bT)
      (ifT (orderedpT aT) (orderedpT bT) qNil) qNil SExpr.t
      (boolEnc (orderedpRec ys)) htlB rfl h3
    exact conv_if_true w e (trueListpT aT)
      (ifT (trueListpT bT)
        (ifT (orderedpT aT) (orderedpT bT) qNil) qNil) qNil SExpr.t
      (boolEnc (orderedpRec ys)) htlA rfl h2
  -- the conclusion's value: Logic.equal of the two boolean sides
  have hEqAB := conv_builtin2 w e { name := "EQUAL" } aT bT (enc xs)
    (enc ys) (Logic.equal (enc xs) (enc ys)) (by decide) h_no_equal
    ha hb (callBuiltin_equal _ _)
  have hPerm := corr_perm_enc w h_perm h_memb h_rm h_no_consp h_no_equal
    h_no_car h_no_cdr h_no_cons xs ys e aT bT ha hb
  have hConcl := conv_builtin2 w e { name := "EQUAL" } (equalT aT bT)
    (permT' aT bT) (Logic.equal (enc xs) (enc ys))
    (boolEnc (xs.isPerm ys))
    (Logic.equal (Logic.equal (enc xs) (enc ys)) (boolEnc (xs.isPerm ys)))
    (by decide) h_no_equal hEqAB hPerm (callBuiltin_equal _ _)
  -- the whole formula's value, pinned truthy by the replayed statement
  have hImp := conv_builtin2 w e { name := "IMPLIES" }
    (ifT (trueListpT aT)
      (ifT (trueListpT bT)
        (ifT (orderedpT aT) (orderedpT bT) qNil) qNil) qNil)
    (equalT (equalT aT bT) (permT' aT bT))
    (boolEnc (orderedpRec ys))
    (Logic.equal (Logic.equal (enc xs) (enc ys)) (boolEnc (xs.isPerm ys)))
    (Logic.implies (boolEnc (orderedpRec ys))
      (Logic.equal (Logic.equal (enc xs) (enc ys))
        (boolEnc (xs.isPerm ys))))
    (by decide) h_no_implies hAnt hConcl (callBuiltin_implies _ _)
  have hIt := implies_t_of_ne_nil (replayed_pins_ne_nil (hreplayed e) hImp)
  have htq := truthy_of_implies_t hIt (by rw [hy]; rfl)
  have hEq : Logic.equal (enc xs) (enc ys) = boolEnc (xs.isPerm ys) :=
    eq_of_equal_truthy htq
  have hL : Logic.equal (enc xs) (enc ys)
      = boolEnc (enc xs == enc ys) := by
    cases h : enc xs == enc ys <;> simp [Logic.equal, boolEnc, h]
  rw [← enc_beq]
  exact bool_of_cond_eq (hL.symm.trans hEq)

/-! ## ORDEREDP-MEMB -/

/-- The ORDEREDP-MEMB replayed-statement formula — the root Goal clause
    (the AND if-expanded):
    `(IMPLIES (IF (ORDEREDP A)
                  (IF (NOT (EQUAL E (CAR A))) (LEXORDER E (CAR A)) 'NIL)
                  'NIL)
              (NOT (MEMB E A)))`. -/
def orderedp_membFormula : SExpr :=
  impliesT
    (ifT (orderedpT aT)
      (ifT (notT (equalT eT (carT aT))) (lexT eT (carT aT)) qNil)
      qNil)
    (notT (membT eT aT))

/-- ORDEREDP-MEMB, natively: an element strictly below the head of a
    lexorder-sorted list is not in the list. (Stated at the cons
    instance, where the ACL2 hypotheses have their content.) -/
theorem orderedp_memb_native_of_replayed (w : World)
    (h_orderedp : w.defs.get? { package := "ACL2", name := "ORDEREDP" }
      = some ([{ package := "ACL2", name := "X" }],
              chain2Body "LEXORDER" "ORDEREDP"))
    (h_memb : w.defs.get? { package := "ACL2", name := "MEMB" }
      = some ([{ package := "ACL2", name := "A" },
               { package := "ACL2", name := "X" }], membBody))
    (h_no_consp : w.defs.get? ({ name := "CONSP" } : Symbol) = none)
    (h_no_equal : w.defs.get? ({ name := "EQUAL" } : Symbol) = none)
    (h_no_car : w.defs.get? ({ name := "CAR" } : Symbol) = none)
    (h_no_cdr : w.defs.get? ({ name := "CDR" } : Symbol) = none)
    (h_no_not : w.defs.get? ({ name := "NOT" } : Symbol) = none)
    (h_no_lexorder : w.defs.get? ({ name := "LEXORDER" } : Symbol) = none)
    (h_no_implies : w.defs.get? ({ name := "IMPLIES" } : Symbol) = none)
    (hreplayed : ∀ env : Env, ∃ N, ∀ f, f ≥ N → ∃ v,
      evalOpt f w env orderedp_membFormula = some v ∧ v ≠ SExpr.nil)
    (ev a : SExpr) (t : List SExpr)
    (hord : orderedpRec (a :: t) = true)
    (hne : (ev == a) = false)
    (hlex : lexorderB ev a = true) :
    (a :: t).contains ev = false := by
  let e : Env := (({} : Env).insert aS (enc (a :: t))).insert eS ev
  have he : ∃ N, ∀ f ≥ N, evalOpt f w e eT = some ev :=
    re_val_var_get w e { name := "E" } ev (by
      show e.get? eS = some ev
      rw [show e = (({} : Env).insert aS (enc (a :: t))).insert eS ev
            from rfl,
          Env.get?_insert, ite_eq_left (by decide)])
  have ha : ∃ N, ∀ f ≥ N, evalOpt f w e aT = some (enc (a :: t)) :=
    re_val_var_get w e { name := "A" } (enc (a :: t)) (by
      show e.get? aS = some (enc (a :: t))
      rw [show e = (({} : Env).insert aS (enc (a :: t))).insert eS ev
            from rfl,
          Env.get?_insert, ite_eq_right (by decide), Env.get?_insert,
          ite_eq_left (by decide)])
  -- the antecedent's pieces
  have hOrd := corr_orderedp_enc w h_orderedp h_no_consp h_no_cdr h_no_car
    h_no_lexorder (a :: t) e aT ha
  have hcarA : ∃ N, ∀ f ≥ N, evalOpt f w e (carT aT) = some a := by
    have h0 := conv_builtin1 w e { name := "CAR" } aT (enc (a :: t))
      (Logic.car (enc (a :: t))) (by decide) h_no_car ha (callBuiltin_car _)
    simpa [enc, Logic.car, app1, app2] using h0
  have hEq : ∃ N, ∀ f ≥ N, evalOpt f w e (equalT eT (carT aT))
      = some SExpr.nil := by
    have h0 := conv_builtin2 w e { name := "EQUAL" } eT (carT aT) ev a
      (Logic.equal ev a) (by decide) h_no_equal he hcarA
      (callBuiltin_equal _ _)
    simpa [Logic.equal, hne, app1, app2] using h0
  have hNot : ∃ N, ∀ f ≥ N,
      evalOpt f w e (notT (equalT eT (carT aT))) = some SExpr.t := by
    have h0 := conv_builtin1 w e { name := "NOT" } (equalT eT (carT aT))
      SExpr.nil (Logic.not SExpr.nil) (by decide) h_no_not hEq
      (callBuiltin_not _)
    simpa [Logic.not, app1, app2] using h0
  have hLex : ∃ N, ∀ f ≥ N, evalOpt f w e (lexT eT (carT aT))
      = some SExpr.t := by
    have h0 := conv_builtin2 w e { name := "LEXORDER" } eT (carT aT) ev a
      (lexorder ev a) (by decide) h_no_lexorder he hcarA
      (callBuiltin_lexorder _ _)
    rw [lexorder_eq_boolEnc, hlex] at h0
    exact h0
  have hInner : ∃ N, ∀ f ≥ N, evalOpt f w e
      (ifT (notT (equalT eT (carT aT))) (lexT eT (carT aT)) qNil)
      = some SExpr.t :=
    conv_if_true w e _ _ qNil SExpr.t SExpr.t hNot rfl hLex
  have hAnte : ∃ N, ∀ f ≥ N, evalOpt f w e
      (ifT (orderedpT aT)
        (ifT (notT (equalT eT (carT aT))) (lexT eT (carT aT)) qNil)
        qNil)
      = some SExpr.t := by
    refine conv_if_true w e _ _ qNil (boolEnc (orderedpRec (a :: t)))
      SExpr.t hOrd ?_ hInner
    rw [hord]; rfl
  -- the consequent
  have hMemb := corr_memb_enc w h_memb h_no_consp h_no_equal h_no_car
    h_no_cdr (a :: t) e eT aT ev he ha
  have hC := conv_builtin1 w e { name := "NOT" } (membT eT aT)
    (bif (a :: t).contains ev then SExpr.t else SExpr.nil)
    (Logic.not (bif (a :: t).contains ev then SExpr.t else SExpr.nil))
    (by decide) h_no_not hMemb (callBuiltin_not _)
  -- pin + project
  have hImp := conv_builtin2 w e { name := "IMPLIES" } _ _ _ _ _ (by decide)
    h_no_implies hAnte hC (callBuiltin_implies _ _)
  have hIt := implies_t_of_ne_nil (replayed_pins_ne_nil (hreplayed e) hImp)
  have hconc := truthy_of_implies_t hIt rfl
  cases hcont : (a :: t).contains ev with
  | true => rw [hcont] at hconc; exact absurd hconc (by decide)
  | false => rfl

/-! ## Arithmetic rule dischargers

The arithmetic-3 commutativity/associativity family and the two
if-lifting rules the HOW-MANY rows cite — all unconditional value-level
facts over `Logic.plus` (the SYNP `syntaxp` hypotheses of
FOLD-CONSTS-IN-+ are premises we never need). Variables per the stored
specs: X/Y/Z, and A/B/C in the if-lifting rules. -/

def yS : Symbol := { package := "ACL2", name := "Y" }
def yT : SExpr := .atom (.symbol { name := "Y" })
private def zS : Symbol := { package := "ACL2", name := "Z" }
private def zT : SExpr := .atom (.symbol { name := "Z" })
private def cS : Symbol := { package := "ACL2", name := "C" }
private def cT : SExpr := .atom (.symbol { name := "C" })

/-- Any variable converges in any env (unbound reads nil; each rule
    variable is a legal variable). -/
private theorem conv_var (w : World) (env' : Env) (s : Symbol)
    (h : legalVariable s = true) :
    ∃ v, ∃ N, ∀ f ≥ N, evalOpt f w env' (.atom (.symbol s)) = some v :=
  ⟨_, re_val_var w env' s h⟩

private theorem conv_plusT (w : World) (env' : Env) (a b av bv : SExpr)
    (h_no_plus : w.defs.get? ({ name := "BINARY-+" } : Symbol) = none)
    (ha : ∃ N, ∀ f ≥ N, evalOpt f w env' a = some av)
    (hb : ∃ N, ∀ f ≥ N, evalOpt f w env' b = some bv) :
    ∃ N, ∀ f ≥ N, evalOpt f w env' (plusT a b)
      = some (Logic.plus av bv) :=
  conv_builtin2 w env' { name := "BINARY-+" } a b av bv _ (by decide)
    h_no_plus ha hb (callBuiltin_plus _ _)

/-! ## The `how-many` exec kit -/

abbrev howManyT (e x : SExpr) : SExpr := app2 "HOW-MANY" e x

private def q1 : SExpr :=
  .cons (.atom (.symbol { name := "QUOTE" }))
    (.cons (.atom (.number (.int 1))) .nil)
private def q0 : SExpr :=
  .cons (.atom (.symbol { name := "QUOTE" }))
    (.cons (.atom (.number (.int 0))) .nil)
private def int1 : SExpr := .atom (.number (.int 1))

/-- `(defun how-many (e x) …)`, macroexpanded. -/
def howManyBody : SExpr :=
  ifT (conspT xT)
    (ifT (equalT eT (carT xT))
      (plusT q1 (howManyT eT (cdrT xT)))
      (howManyT eT (cdrT xT)))
    q0

def how_many_sym : Symbol := { package := "ACL2", name := "HOW-MANY" }

/-- `how-many`'s body as a total Lean function. -/
derive_exec% howManyExec corr how_many_exec_corr for how_many_sym
  formals [eS, xS] body howManyBody measured 1

/-- Stage 2: `howManyExec` on an encoded list computes the OWN-DEF
    reading `howManyL` — GENERATED; result reading `intRep`. -/
derive_sim% howManyExec_enc for "HOW-MANY"
  vars (e : raw) (xs : list)
  exec [e, xs]
  native (SExpr.atom (.number (.int (howManyL e xs))))
  simp [Logic.plus, Logic.toRat, Logic.mkNumber, howManyL]
  induct structural xs

/-! ## HOW-MANY-ISORT -/

/-- The HOW-MANY-ISORT replayed-statement formula:
    `(EQUAL (HOW-MANY E (ISORT X)) (HOW-MANY E X))`. -/
def how_many_isortFormula : SExpr :=
  equalT (howManyT eT (isortT xT)) (howManyT eT xT)

/-- HOW-MANY-ISORT, natively: INSERTION SORT PRESERVES MULTIPLICITY —
    every element's `howManyL` is unchanged by `isortL`. -/
theorem how_many_isort_native_of_replayed (w : World)
    (h_hm : w.defs.get? how_many_sym = some ([eS, xS], howManyBody))
    (h_insert : w.defs.get? insert_sym = some ([eS, xS], insertBody))
    (h_isort : w.defs.get? isort_sym = some ([xS], isortBody))
    (h_no_consp : w.defs.get? ({ name := "CONSP" } : Symbol) = none)
    (h_no_equal : w.defs.get? ({ name := "EQUAL" } : Symbol) = none)
    (h_no_car : w.defs.get? ({ name := "CAR" } : Symbol) = none)
    (h_no_cdr : w.defs.get? ({ name := "CDR" } : Symbol) = none)
    (h_no_cons : w.defs.get? ({ name := "CONS" } : Symbol) = none)
    (h_no_lexorder : w.defs.get? ({ name := "LEXORDER" } : Symbol) = none)
    (h_no_plus : w.defs.get? ({ name := "BINARY-+" } : Symbol) = none)
    (hreplayed : ∀ env : Env, ∃ N, ∀ f, f ≥ N → ∃ v,
      evalOpt f w env how_many_isortFormula = some v ∧ v ≠ SExpr.nil)
    (ev : SExpr) (xs : List SExpr) :
    howManyL ev (isortL xs) = howManyL ev xs := by
  let e : Env := (({} : Env).insert xS (enc xs)).insert eS ev
  have he : ∃ N, ∀ f ≥ N, evalOpt f w e eT = some ev :=
    re_val_var_get w e { name := "E" } ev (by
      show e.get? eS = some ev
      rw [show e = (({} : Env).insert xS (enc xs)).insert eS ev from rfl,
          Env.get?_insert, ite_eq_left (by decide)])
  have hx : ∃ N, ∀ f ≥ N, evalOpt f w e xT = some (enc xs) :=
    re_val_var_get w e { name := "X" } (enc xs) (by
      show e.get? xS = some (enc xs)
      rw [show e = (({} : Env).insert xS (enc xs)).insert eS ev from rfl,
          Env.get?_insert, ite_eq_right (by decide), Env.get?_insert,
          ite_eq_left (by decide)])
  have hisort := corr_isort_enc w h_insert h_isort h_no_consp h_no_car
    h_no_cdr h_no_cons h_no_lexorder xs e xT hx
  have hL := how_many_exec_corr w h_hm h_no_consp h_no_equal h_no_car
    h_no_cdr h_no_plus e eT (isortT xT) ev (enc (isortL xs)) he hisort
  rw [howManyExec_enc] at hL
  have hR := how_many_exec_corr w h_hm h_no_consp h_no_equal h_no_car
    h_no_cdr h_no_plus e eT xT ev (enc xs) he hx
  rw [howManyExec_enc] at hR
  have hnat := native_of_replayed_equal w e intRep _ _
    (howManyL ev (isortL xs)) (howManyL ev xs) h_no_equal hL hR (hreplayed e)
  omega

/-! ## The convert-perm book: NOT-MEMB-IMPLIES-HOW-MANY-IS-0 -/

/-- The NOT-MEMB-IMPLIES-HOW-MANY-IS-0 replayed-statement formula:
    `(IMPLIES (NOT (MEMB A X)) (EQUAL (HOW-MANY A X) '0))`. -/
def not_memb_how_many_0Formula : SExpr :=
  impliesT (notT (membT aT xT)) (equalT (howManyT aT xT) q0)

/-- NOT-MEMB-IMPLIES-HOW-MANY-IS-0, natively: an absent element has
    `howManyL` multiplicity zero. -/
theorem not_memb_how_many_0_native_of_replayed (w : World)
    (h_memb : w.defs.get? { package := "ACL2", name := "MEMB" }
      = some ([{ package := "ACL2", name := "A" },
               { package := "ACL2", name := "X" }], membBody))
    (h_hm : w.defs.get? how_many_sym = some ([eS, xS], howManyBody))
    (h_no_consp : w.defs.get? ({ name := "CONSP" } : Symbol) = none)
    (h_no_equal : w.defs.get? ({ name := "EQUAL" } : Symbol) = none)
    (h_no_car : w.defs.get? ({ name := "CAR" } : Symbol) = none)
    (h_no_cdr : w.defs.get? ({ name := "CDR" } : Symbol) = none)
    (h_no_plus : w.defs.get? ({ name := "BINARY-+" } : Symbol) = none)
    (h_no_not : w.defs.get? ({ name := "NOT" } : Symbol) = none)
    (h_no_implies : w.defs.get? ({ name := "IMPLIES" } : Symbol) = none)
    (hreplayed : ∀ env : Env, ∃ N, ∀ f, f ≥ N → ∃ v,
      evalOpt f w env not_memb_how_many_0Formula = some v ∧ v ≠ SExpr.nil)
    (av : SExpr) (xs : List SExpr) (hmem : xs.contains av = false) :
    howManyL av xs = 0 := by
  let e : Env := (({} : Env).insert xS (enc xs)).insert aS av
  have ha : ∃ N, ∀ f ≥ N, evalOpt f w e aT = some av :=
    re_val_var_get w e { name := "A" } av (by
      show e.get? aS = some av
      rw [show e = (({} : Env).insert xS (enc xs)).insert aS av from rfl,
          Env.get?_insert, ite_eq_left (by decide)])
  have hx : ∃ N, ∀ f ≥ N, evalOpt f w e xT = some (enc xs) :=
    re_val_var_get w e { name := "X" } (enc xs) (by
      show e.get? xS = some (enc xs)
      rw [show e = (({} : Env).insert xS (enc xs)).insert aS av from rfl,
          Env.get?_insert, ite_eq_right (by decide), Env.get?_insert,
          ite_eq_left (by decide)])
  -- the antecedent: (memb a x) computes nil (absent), so (not …) is truthy
  have hMemb := corr_memb_enc w h_memb h_no_consp h_no_equal h_no_car
    h_no_cdr xs e aT xT av ha hx
  have hNot := conv_builtin1 w e { name := "NOT" } (membT aT xT)
    (bif xs.contains av then SExpr.t else SExpr.nil)
    (Logic.not (bif xs.contains av then SExpr.t else SExpr.nil))
    (by decide) h_no_not hMemb (callBuiltin_not _)
  -- the count side: (how-many a x) computes the int count; '0 is int 0
  have hHM : ∃ N, ∀ f ≥ N, evalOpt f w e (howManyT aT xT)
      = some (.atom (.number (.int (howManyL av xs)))) := by
    have h := how_many_exec_corr w h_hm h_no_consp h_no_equal h_no_car
      h_no_cdr h_no_plus e aT xT av (enc xs) ha hx
    rw [howManyExec_enc] at h
    exact h
  have h0 : ∃ N, ∀ f ≥ N, evalOpt f w e q0
      = some (.atom (.number (.int 0))) := re_val_quote w e _
  have hEq := conv_builtin2 w e { name := "EQUAL" } _ _ _ _ _ (by decide)
    h_no_equal hHM h0 (callBuiltin_equal _ _)
  have hImp := conv_builtin2 w e { name := "IMPLIES" } _ _ _ _ _ (by decide)
    h_no_implies hNot hEq (callBuiltin_implies _ _)
  have hIt := implies_t_of_ne_nil (replayed_pins_ne_nil (hreplayed e) hImp)
  have hconc := truthy_of_implies_t hIt (by rw [hmem]; rfl)
  have hEqv : SExpr.atom (.number (.int (howManyL av xs)))
      = SExpr.atom (.number (.int 0)) := by
    refine Logic.eq_of_equal_ne_nil (fun hnil => ?_)
    rw [hnil] at hconc
    exact absurd hconc (by decide)
  have : (howManyL av xs : Int) = 0 := by
    injection hEqv with h1; injection h1 with h2; injection h2
  omega

/-- The NOT-MEMB-IMPLIES-RM-IS-NO-OP replayed-statement formula (the
    source AND translated to an IF):
    `(IMPLIES (IF (NOT (MEMB A X)) (TRUE-LISTP X) 'NIL)
              (EQUAL (RM A X) X))`. -/
def not_memb_rm_noopFormula : SExpr :=
  impliesT
    (ifT (notT (membT aT xT)) (trueListpT xT) qNil)
    (equalT (rmT aT xT) xT)

/-- NOT-MEMB-IMPLIES-RM-IS-NO-OP, natively: erasing an absent element is
    the identity (`List.erase_of_not_mem` class; the source's true-listp
    hypothesis is intrinsic to the encoding — `trueListp_enc`). -/
theorem not_memb_rm_noop_native_of_replayed (w : World)
    (h_memb : w.defs.get? { package := "ACL2", name := "MEMB" }
      = some ([{ package := "ACL2", name := "A" },
               { package := "ACL2", name := "X" }], membBody))
    (h_rm : w.defs.get? { package := "ACL2", name := "RM" }
      = some ([{ package := "ACL2", name := "E" },
               { package := "ACL2", name := "X" }], rmBody))
    (h_no_consp : w.defs.get? ({ name := "CONSP" } : Symbol) = none)
    (h_no_equal : w.defs.get? ({ name := "EQUAL" } : Symbol) = none)
    (h_no_car : w.defs.get? ({ name := "CAR" } : Symbol) = none)
    (h_no_cdr : w.defs.get? ({ name := "CDR" } : Symbol) = none)
    (h_no_cons : w.defs.get? ({ name := "CONS" } : Symbol) = none)
    (h_no_not : w.defs.get? ({ name := "NOT" } : Symbol) = none)
    (h_no_truelistp : w.defs.get? ({ name := "TRUE-LISTP" } : Symbol) = none)
    (h_no_implies : w.defs.get? ({ name := "IMPLIES" } : Symbol) = none)
    (hreplayed : ∀ env : Env, ∃ N, ∀ f, f ≥ N → ∃ v,
      evalOpt f w env not_memb_rm_noopFormula = some v ∧ v ≠ SExpr.nil)
    (av : SExpr) (xs : List SExpr) (hmem : xs.contains av = false) :
    xs.erase av = xs := by
  let e : Env := (({} : Env).insert xS (enc xs)).insert aS av
  have ha : ∃ N, ∀ f ≥ N, evalOpt f w e aT = some av :=
    re_val_var_get w e { name := "A" } av (by
      show e.get? aS = some av
      rw [show e = (({} : Env).insert xS (enc xs)).insert aS av from rfl,
          Env.get?_insert, ite_eq_left (by decide)])
  have hx : ∃ N, ∀ f ≥ N, evalOpt f w e xT = some (enc xs) :=
    re_val_var_get w e { name := "X" } (enc xs) (by
      show e.get? xS = some (enc xs)
      rw [show e = (({} : Env).insert xS (enc xs)).insert aS av from rfl,
          Env.get?_insert, ite_eq_right (by decide), Env.get?_insert,
          ite_eq_left (by decide)])
  -- the antecedent: (not (memb a x)) is truthy (absent) and
  -- (true-listp x) computes t on any encoded list
  have hMemb := corr_memb_enc w h_memb h_no_consp h_no_equal h_no_car
    h_no_cdr xs e aT xT av ha hx
  have hMembNil : ∃ N, ∀ f ≥ N,
      evalOpt f w e (membT aT xT) = some SExpr.nil := by
    simpa only [hmem, Bool.cond_false] using hMemb
  have hNot := conv_builtin1 w e { name := "NOT" } (membT aT xT)
    SExpr.nil (Logic.not SExpr.nil) (by decide) h_no_not hMembNil
    (callBuiltin_not _)
  have hTl : ∃ N, ∀ f ≥ N,
      evalOpt f w e (trueListpT xT) = some SExpr.t := by
    have h := conv_builtin1 w e { name := "TRUE-LISTP" } xT (enc xs)
      (Logic.trueListp (enc xs)) (by decide) h_no_truelistp hx rfl
    rwa [trueListp_enc] at h
  have hAnte : ∃ N, ∀ f ≥ N, evalOpt f w e
      (ifT (notT (membT aT xT)) (trueListpT xT) qNil) = some SExpr.t := by
    have h := conv_if_lift w e (notT (membT aT xT)) (trueListpT xT) qNil
      (Logic.not SExpr.nil) SExpr.t SExpr.nil hNot
      (fun _ => hTl) (fun hb => absurd hb (by decide))
    simpa [Logic.not, Logic.toBool] using h
  -- the consequent sides: (rm a x) computes the erase; x itself
  have hRm : ∃ N, ∀ f ≥ N,
      evalOpt f w e (rmT aT xT) = some (enc (xs.erase av)) :=
    corr_rm_enc w h_rm h_no_consp h_no_equal h_no_car h_no_cdr h_no_cons
      xs e aT xT av ha hx
  have hEq := conv_builtin2 w e { name := "EQUAL" } _ _ _ _ _ (by decide)
    h_no_equal hRm hx (callBuiltin_equal _ _)
  have hImp := conv_builtin2 w e { name := "IMPLIES" } _ _ _ _ _ (by decide)
    h_no_implies hAnte hEq (callBuiltin_implies _ _)
  have hIt := implies_t_of_ne_nil (replayed_pins_ne_nil (hreplayed e) hImp)
  have hconc := truthy_of_implies_t hIt rfl
  have hEqv : enc (xs.erase av) = enc xs := by
    refine Logic.eq_of_equal_ne_nil (fun hnil => ?_)
    rw [hnil] at hconc
    exact absurd hconc (by decide)
  exact enc_inj hEqv

/-- The HOW-MANY-RM replayed-statement formula:
    `(IMPLIES (NOT (EQUAL A B)) (EQUAL (HOW-MANY A (RM B X)) (HOW-MANY A X)))`. -/
def how_many_rmFormula : SExpr :=
  impliesT (notT (equalT aT bT))
    (equalT (howManyT aT (rmT bT xT)) (howManyT aT xT))

/-- HOW-MANY-RM, natively: erasing a DIFFERENT element preserves the
    count (the count-of-erase class). -/
theorem how_many_rm_native_of_replayed (w : World)
    (h_rm : w.defs.get? { package := "ACL2", name := "RM" }
      = some ([{ package := "ACL2", name := "E" },
               { package := "ACL2", name := "X" }], rmBody))
    (h_hm : w.defs.get? how_many_sym = some ([eS, xS], howManyBody))
    (h_no_consp : w.defs.get? ({ name := "CONSP" } : Symbol) = none)
    (h_no_equal : w.defs.get? ({ name := "EQUAL" } : Symbol) = none)
    (h_no_car : w.defs.get? ({ name := "CAR" } : Symbol) = none)
    (h_no_cdr : w.defs.get? ({ name := "CDR" } : Symbol) = none)
    (h_no_cons : w.defs.get? ({ name := "CONS" } : Symbol) = none)
    (h_no_plus : w.defs.get? ({ name := "BINARY-+" } : Symbol) = none)
    (h_no_not : w.defs.get? ({ name := "NOT" } : Symbol) = none)
    (h_no_implies : w.defs.get? ({ name := "IMPLIES" } : Symbol) = none)
    (hreplayed : ∀ env : Env, ∃ N, ∀ f, f ≥ N → ∃ v,
      evalOpt f w env how_many_rmFormula = some v ∧ v ≠ SExpr.nil)
    (av bv : SExpr) (xs : List SExpr) (h : (av == bv) = false) :
    howManyL av (xs.erase bv) = howManyL av xs := by
  let e : Env := ((({} : Env).insert xS (enc xs)).insert bS bv).insert aS av
  have ha : ∃ N, ∀ f ≥ N, evalOpt f w e aT = some av :=
    re_val_var_get w e { name := "A" } av (by
      show e.get? aS = some av
      rw [show e = ((({} : Env).insert xS (enc xs)).insert bS bv).insert aS av
            from rfl,
          Env.get?_insert, ite_eq_left (by decide)])
  have hb : ∃ N, ∀ f ≥ N, evalOpt f w e bT = some bv :=
    re_val_var_get w e { name := "B" } bv (by
      show e.get? bS = some bv
      rw [show e = ((({} : Env).insert xS (enc xs)).insert bS bv).insert aS av
            from rfl,
          Env.get?_insert, ite_eq_right (by decide), Env.get?_insert,
          ite_eq_left (by decide)])
  have hx : ∃ N, ∀ f ≥ N, evalOpt f w e xT = some (enc xs) :=
    re_val_var_get w e { name := "X" } (enc xs) (by
      show e.get? xS = some (enc xs)
      rw [show e = ((({} : Env).insert xS (enc xs)).insert bS bv).insert aS av
            from rfl,
          Env.get?_insert, ite_eq_right (by decide), Env.get?_insert,
          ite_eq_right (by decide), Env.get?_insert, ite_eq_left (by decide)])
  -- the antecedent: (not (equal a b)) is truthy on distinct values
  have hEqAB := conv_equalT w e aT bT av bv h_no_equal ha hb
  have hNe : Logic.equal av bv = SExpr.nil := by simp [Logic.equal, h]
  have hNot := conv_builtin1 w e { name := "NOT" } (equalT aT bT)
    (Logic.equal av bv) (Logic.not (Logic.equal av bv)) (by decide)
    h_no_not hEqAB (callBuiltin_not _)
  -- the two count sides
  have hRm : ∃ N, ∀ f ≥ N,
      evalOpt f w e (rmT bT xT) = some (enc (xs.erase bv)) :=
    corr_rm_enc w h_rm h_no_consp h_no_equal h_no_car h_no_cdr h_no_cons
      xs e bT xT bv hb hx
  have hL : ∃ N, ∀ f ≥ N, evalOpt f w e (howManyT aT (rmT bT xT))
      = some (.atom (.number (.int (howManyL av (xs.erase bv))))) := by
    have hcorr := how_many_exec_corr w h_hm h_no_consp h_no_equal h_no_car
      h_no_cdr h_no_plus e aT (rmT bT xT) av (enc (xs.erase bv)) ha hRm
    rw [howManyExec_enc] at hcorr
    exact hcorr
  have hR : ∃ N, ∀ f ≥ N, evalOpt f w e (howManyT aT xT)
      = some (.atom (.number (.int (howManyL av xs)))) := by
    have hcorr := how_many_exec_corr w h_hm h_no_consp h_no_equal h_no_car
      h_no_cdr h_no_plus e aT xT av (enc xs) ha hx
    rw [howManyExec_enc] at hcorr
    exact hcorr
  have hEq := conv_builtin2 w e { name := "EQUAL" } _ _ _ _ _ (by decide)
    h_no_equal hL hR (callBuiltin_equal _ _)
  have hImp := conv_builtin2 w e { name := "IMPLIES" } _ _ _ _ _ (by decide)
    h_no_implies hNot hEq (callBuiltin_implies _ _)
  have hIt := implies_t_of_ne_nil (replayed_pins_ne_nil (hreplayed e) hImp)
  have hconc := truthy_of_implies_t hIt (by rw [hNe]; rfl)
  have hEqv : SExpr.atom (.number (.int (howManyL av (xs.erase bv))))
      = SExpr.atom (.number (.int (howManyL av xs))) := by
    refine Logic.eq_of_equal_ne_nil (fun hnil => ?_)
    rw [hnil] at hconc
    exact absurd hconc (by decide)
  have : (howManyL av (xs.erase bv) : Int) = (howManyL av xs : Int) := by
    injection hEqv with h1; injection h1 with h2; injection h2
  omega

/-! ## The qsort book: HOW-MANY-APPEND / CAR-APPEND -/

abbrev appendT (a b : SExpr) : SExpr := app2 "BINARY-APPEND" a b

private theorem logic_plus_int (m n : Int) :
    Logic.plus (.atom (.number (.int m))) (.atom (.number (.int n)))
      = .atom (.number (.int (m + n))) := by
  simp [Logic.plus, Logic.toRat, Logic.mkNumber]

/-- The HOW-MANY-APPEND replayed-statement formula:
    `(EQUAL (HOW-MANY E (BINARY-APPEND X Y))
            (BINARY-+ (HOW-MANY E X) (HOW-MANY E Y)))`. -/
def how_many_appendFormula : SExpr :=
  equalT (howManyT eT (appendT xT yT))
    (plusT (howManyT eT xT) (howManyT eT yT))

/-- HOW-MANY-APPEND, natively: `howManyL` distributes over `++`. -/
theorem how_many_append_native_of_replayed (w : World)
    (h_hm : w.defs.get? how_many_sym = some ([eS, xS], howManyBody))
    (h_app : w.defs.get? { package := "ACL2", name := "BINARY-APPEND" }
      = some ([{ package := "ACL2", name := "X" },
               { package := "ACL2", name := "Y" }],
              appendBody "BINARY-APPEND"))
    (h_no_consp : w.defs.get? ({ name := "CONSP" } : Symbol) = none)
    (h_no_equal : w.defs.get? ({ name := "EQUAL" } : Symbol) = none)
    (h_no_car : w.defs.get? ({ name := "CAR" } : Symbol) = none)
    (h_no_cdr : w.defs.get? ({ name := "CDR" } : Symbol) = none)
    (h_no_cons : w.defs.get? ({ name := "CONS" } : Symbol) = none)
    (h_no_plus : w.defs.get? ({ name := "BINARY-+" } : Symbol) = none)
    (hreplayed : ∀ env : Env, ∃ N, ∀ f, f ≥ N → ∃ v,
      evalOpt f w env how_many_appendFormula = some v ∧ v ≠ SExpr.nil)
    (ev : SExpr) (xs ys : List SExpr) :
    howManyL ev (xs ++ ys) = howManyL ev xs + howManyL ev ys := by
  let e : Env := ((({} : Env).insert yS (enc ys)).insert xS (enc xs)).insert
    eS ev
  have he : ∃ N, ∀ f ≥ N, evalOpt f w e eT = some ev :=
    re_val_var_get w e { name := "E" } ev (by
      show e.get? eS = some ev
      rw [show e = ((({} : Env).insert yS (enc ys)).insert xS
            (enc xs)).insert eS ev from rfl,
          Env.get?_insert, ite_eq_left (by decide)])
  have hx : ∃ N, ∀ f ≥ N, evalOpt f w e xT = some (enc xs) :=
    re_val_var_get w e { name := "X" } (enc xs) (by
      show e.get? xS = some (enc xs)
      rw [show e = ((({} : Env).insert yS (enc ys)).insert xS
            (enc xs)).insert eS ev from rfl,
          Env.get?_insert, ite_eq_right (by decide), Env.get?_insert,
          ite_eq_left (by decide)])
  have hy : ∃ N, ∀ f ≥ N, evalOpt f w e yT = some (enc ys) :=
    re_val_var_get w e { name := "Y" } (enc ys) (by
      show e.get? yS = some (enc ys)
      rw [show e = ((({} : Env).insert yS (enc ys)).insert xS
            (enc xs)).insert eS ev from rfl,
          Env.get?_insert, ite_eq_right (by decide), Env.get?_insert,
          ite_eq_right (by decide), Env.get?_insert, ite_eq_left (by decide)])
  have happ := corr_append_enc w "BINARY-APPEND" (by decide) h_app
    h_no_consp h_no_cdr h_no_car h_no_cons xs e xT yT ys hx hy
  have hL := how_many_exec_corr w h_hm h_no_consp h_no_equal h_no_car
    h_no_cdr h_no_plus e eT (appendT xT yT) ev (enc (xs ++ ys)) he happ
  rw [howManyExec_enc] at hL
  have hcx := how_many_exec_corr w h_hm h_no_consp h_no_equal h_no_car
    h_no_cdr h_no_plus e eT xT ev (enc xs) he hx
  rw [howManyExec_enc] at hcx
  have hcy := how_many_exec_corr w h_hm h_no_consp h_no_equal h_no_car
    h_no_cdr h_no_plus e eT yT ev (enc ys) he hy
  rw [howManyExec_enc] at hcy
  have hR := conv_plusT w e (howManyT eT xT) (howManyT eT yT) _ _ h_no_plus
    hcx hcy
  rw [logic_plus_int] at hR
  have hnat := native_of_replayed_equal w e intRep _ _
    (howManyL ev (xs ++ ys) : Int) ((howManyL ev xs : Int) + (howManyL ev ys : Int))
    h_no_equal hL hR (hreplayed e)
  omega

/-- The CAR-APPEND replayed-statement formula:
    `(EQUAL (CAR (BINARY-APPEND A B)) (IF (CONSP A) (CAR A) (CAR B)))`. -/
def car_appendFormula : SExpr :=
  equalT (carT (appendT aT bT))
    (ifT (conspT aT) (carT aT) (carT bT))

/-- CAR-APPEND's native right-hand side. -/
def carAppendSpec (xs ys : List SExpr) : SExpr :=
  match xs with
  | [] => ys.headD SExpr.nil
  | a :: _ => a

/-- CAR-APPEND, natively: the head of an append — the left head when the
    left is a cons, else the right head. -/
theorem car_append_native_of_replayed (w : World)
    (h_app : w.defs.get? { package := "ACL2", name := "BINARY-APPEND" }
      = some ([{ package := "ACL2", name := "X" },
               { package := "ACL2", name := "Y" }],
              appendBody "BINARY-APPEND"))
    (h_no_consp : w.defs.get? ({ name := "CONSP" } : Symbol) = none)
    (h_no_equal : w.defs.get? ({ name := "EQUAL" } : Symbol) = none)
    (h_no_car : w.defs.get? ({ name := "CAR" } : Symbol) = none)
    (h_no_cdr : w.defs.get? ({ name := "CDR" } : Symbol) = none)
    (h_no_cons : w.defs.get? ({ name := "CONS" } : Symbol) = none)
    (hreplayed : ∀ env : Env, ∃ N, ∀ f, f ≥ N → ∃ v,
      evalOpt f w env car_appendFormula = some v ∧ v ≠ SExpr.nil)
    (xs ys : List SExpr) :
    (xs ++ ys).headD SExpr.nil = carAppendSpec xs ys := by
  let e : Env := (({} : Env).insert bS (enc ys)).insert aS (enc xs)
  have ha : ∃ N, ∀ f ≥ N, evalOpt f w e aT = some (enc xs) :=
    re_val_var_get w e { name := "A" } (enc xs) (by
      show e.get? aS = some (enc xs)
      rw [show e = (({} : Env).insert bS (enc ys)).insert aS (enc xs)
            from rfl,
          Env.get?_insert, ite_eq_left (by decide)])
  have hb : ∃ N, ∀ f ≥ N, evalOpt f w e bT = some (enc ys) :=
    re_val_var_get w e { name := "B" } (enc ys) (by
      show e.get? bS = some (enc ys)
      rw [show e = (({} : Env).insert bS (enc ys)).insert aS (enc xs)
            from rfl,
          Env.get?_insert, ite_eq_right (by decide), Env.get?_insert,
          ite_eq_left (by decide)])
  have happ := corr_append_enc w "BINARY-APPEND" (by decide) h_app
    h_no_consp h_no_cdr h_no_car h_no_cons xs e aT bT ys ha hb
  have hL := conv_builtin1 w e { name := "CAR" } (appendT aT bT)
    (enc (xs ++ ys)) (Logic.car (enc (xs ++ ys))) (by decide) h_no_car
    happ (callBuiltin_car _)
  have hconsp := conv_builtin1 w e { name := "CONSP" } aT (enc xs)
    (Logic.consp (enc xs)) (by decide) h_no_consp ha (callBuiltin_consp _)
  have hcarB : ∃ N, ∀ f ≥ N, evalOpt f w e (carT bT)
      = some (Logic.car (enc ys)) :=
    conv_builtin1 w e { name := "CAR" } bT (enc ys) (Logic.car (enc ys))
      (by decide) h_no_car hb (callBuiltin_car _)
  have hR : ∃ N, ∀ f ≥ N, evalOpt f w e
      (ifT (conspT aT) (carT aT) (carT bT))
      = some (carAppendSpec xs ys) := by
    match xs with
    | [] =>
      have := conv_if_false' w e (conspT aT) (carT aT) (carT bT)
        (Logic.car (enc ys)) hconsp hcarB
      rw [car_enc] at this
      exact this
    | a :: t =>
      have hcarA : ∃ N, ∀ f ≥ N, evalOpt f w e (carT aT) = some a := by
        have h0 := conv_builtin1 w e { name := "CAR" } aT (enc (a :: t))
          (Logic.car (enc (a :: t))) (by decide) h_no_car ha
          (callBuiltin_car _)
        simpa [enc, Logic.car, app1, app2] using h0
      exact conv_if_true w e (conspT aT) (carT aT) (carT bT)
        (Logic.consp (enc (a :: t))) a hconsp rfl hcarA
  have hnat := native_of_replayed_equal w e idRep _ _
    (Logic.car (enc (xs ++ ys))) (carAppendSpec xs ys) h_no_equal hL hR
    (hreplayed e)
  rw [← car_enc]
  exact hnat

/-! ## The REL / ALL-REL kit (qsort's comparison dispatch) -/

private def fnS : Symbol := { package := "ACL2", name := "FN" }
private def fnT : SExpr := .atom (.symbol { name := "FN" })
private def iS : Symbol := { package := "ACL2", name := "I" }
private def iT : SExpr := .atom (.symbol { name := "I" })
private def jS : Symbol := { package := "ACL2", name := "J" }
private def jT : SExpr := .atom (.symbol { name := "J" })
private def dS : Symbol := { package := "ACL2", name := "D" }
private def dT : SExpr := .atom (.symbol { name := "D" })
private def xEquivS : Symbol := { package := "ACL2", name := "X-EQUIV" }
private def xEquivT : SExpr := .atom (.symbol { name := "X-EQUIV" })

private def symV (s : String) : SExpr := .atom (.symbol { name := s })
private def qSym (s : String) : SExpr :=
  .cons (.atom (.symbol { name := "QUOTE" })) (.cons (symV s) .nil)
private def qT' : SExpr :=
  .cons (.atom (.symbol { name := "QUOTE" })) (.cons SExpr.t .nil)

abbrev relT (f i j : SExpr) : SExpr :=
  .cons (.atom (.symbol { name := "REL" }))
    (.cons f (.cons i (.cons j .nil)))
abbrev allRelT (f x e : SExpr) : SExpr :=
  .cons (.atom (.symbol { name := "ALL-REL" }))
    (.cons f (.cons x (.cons e .nil)))

/-- `(defun rel (fn i j) …)` — the 4-way comparison dispatch,
    macroexpanded. -/
def relBody : SExpr :=
  ifT (equalT fnT (qSym "LT"))
    (ifT (lexT iT jT) (ifT (equalT iT jT) qNil qT') qNil)
    (ifT (equalT fnT (qSym "LTE"))
      (lexT iT jT)
      (ifT (equalT fnT (qSym "GT"))
        (ifT (lexT jT iT) (ifT (equalT iT jT) qNil qT') qNil)
        (lexT jT iT)))

/-- `(defun all-rel (fn x e) …)`, macroexpanded. -/
def allRelBody : SExpr :=
  ifT (conspT xT)
    (ifT (relT fnT (carT xT) eT) (allRelT fnT (cdrT xT) eT) qNil)
    qT'

private def rel_sym : Symbol := { package := "ACL2", name := "REL" }
private def all_rel_sym : Symbol := { package := "ACL2", name := "ALL-REL" }

/-- `rel`'s body as a total Lean function (non-recursive dispatch). -/
derive_exec% relExec corr rel_exec_corr for rel_sym
  formals [fnS, iS, jS] body relBody

-- (`relExec_t_or_nil` DELETED: audit-driven DEAD-CODE DELETION (A4 #8,
-- ruled 2026-08-16) — declaration-only across the whole branch history
-- (no consumer at a65a0c6~1 either); it survived only as a shape-gate
-- REGISTERED SUPPORT entry, and that gate was itself demoted to a census
-- in the 2026-08-11 gate-cruft review. NOT industrialization.)

/-- `all-rel`'s body as a total Lean function. -/
derive_exec% allRelExec corr all_rel_exec_corr for all_rel_sym
  formals [fnS, xS, eS] body allRelBody measured 1

/-- The NATIVE reading of one REL verdict — an ordinary Lean match on the
    four comparison modes, in `lexorderB`/`==` vocabulary only (the waypoint
    criterion: no exec function in a waypoint statement). -/
def relL (fv a e : SExpr) : Bool :=
  if fv == symV "LT" then lexorderB a e && !(a == e)
  else if fv == symV "LTE" then lexorderB a e
  else if fv == symV "GT" then lexorderB e a && !(a == e)
  else lexorderB e a

private theorem toBool_strict (x y a e : SExpr) :
    Logic.toBool
      (if Logic.toBool (lexorder x y) = true then
        (if Logic.toBool (Logic.equal a e) = true then SExpr.nil
         else SExpr.t)
       else SExpr.nil)
      = (lexorderB x y && !(a == e)) := by
  rw [toBool_lexorder, toBool_equal]
  cases hl : lexorderB x y <;> cases he : a == e <;>
    simp [Logic.toBool, SExpr.t]

/-- The exec dispatch computes exactly the native `relL` verdict. -/
theorem toBool_relExec (fv a e : SExpr) :
    Logic.toBool (relExec fv a e) = relL fv a e := by
  unfold relExec relL
  by_cases hLT : (fv == symV "LT") = true
  · rw [ite_eq_left (by rw [toBool_equal]; exact hLT), ite_eq_left hLT]
    exact toBool_strict a e a e
  · rw [ite_eq_right (by rw [toBool_equal]; exact hLT), ite_eq_right hLT]
    by_cases hLTE : (fv == symV "LTE") = true
    · rw [ite_eq_left (by rw [toBool_equal]; exact hLTE), ite_eq_left hLTE]
      exact toBool_lexorder a e
    · rw [ite_eq_right (by rw [toBool_equal]; exact hLTE), ite_eq_right hLTE]
      by_cases hGT : (fv == symV "GT") = true
      · rw [ite_eq_left (by rw [toBool_equal]; exact hGT), ite_eq_left hGT]
        exact toBool_strict e a a e
      · rw [ite_eq_right (by rw [toBool_equal]; exact hGT), ite_eq_right hGT]
        exact toBool_lexorder e a

/-- The native reading of ALL-REL: every element is `relL`-related to
    `ev`. -/
def allRelL (fv ev : SExpr) (xs : List SExpr) : Bool :=
  xs.all (fun a => relL fv a ev)

/-- Stage 2: `allRelExec` on an encoded list computes `allRelL` —
    GENERATED; the REL dispatch has no iso of its own, so its `toBool`
    bridge is declared. -/
derive_sim% allRelExec_enc for "ALL-REL"
  vars (fv : raw) (ev : raw) (xs : list)
  exec [fv, xs, ev]
  native (boolEnc (allRelL fv ev xs))
  simp [allRelL, toBool_relExec]
  induct structural xs

-- (`allRelExec_t_or_nil` DELETED: audit-driven DEAD-CODE DELETION
-- (A4 #8, ruled 2026-08-16) — its last two consumers were the `dis_`
-- dischargers removed by the 2026-08-11 THIN-LEAN PURGE (a65a0c6) and
-- `dis_rule_orderedp_append`, removed by P5a (1becbc5, 2026-08-16).
-- Two-valuedness for ALL-REL now arrives from ACL2's own emitted
-- `:TYPE-PRESCRIPTION` corollary by replay. NOT industrialization.)

-- (`dis_all_rel_tp` — the emitted BOOLEAN corollary of the 3-ary
-- ALL-REL — RETIRED by the replay route, TP-replay arc increment 4,
-- 2026-08-13: the TP prover's arity-3 assembly proves it from ACL2's
-- own corollary, the `'T`/`'NIL` leaves and the admission-licensed IH.)

/-! ## PERM-IMPLIES-EQUAL-ALL-REL-2 -/

/-- The replayed-statement formula:
    `(IMPLIES (PERM X X-EQUIV)
              (EQUAL (ALL-REL FN X E) (ALL-REL FN X-EQUIV E)))`. -/
def perm_implies_equal_all_rel_2Formula : SExpr :=
  impliesT (permT xT xEquivT)
    (equalT (allRelT fnT xT eT) (allRelT fnT xEquivT eT))

/-- PERM-IMPLIES-EQUAL-ALL-REL-2, natively: `allRelL` is invariant under
    permutation (ACL2's defcong, over `isPerm`). -/
theorem perm_implies_equal_all_rel_2_native_of_replayed (w : World)
    (h_perm : w.defs.get? { package := "ACL2", name := "PERM" }
      = some ([{ package := "ACL2", name := "X" },
               { package := "ACL2", name := "Y" }], permBody))
    (h_memb : w.defs.get? { package := "ACL2", name := "MEMB" }
      = some ([{ package := "ACL2", name := "A" },
               { package := "ACL2", name := "X" }], membBody))
    (h_rm : w.defs.get? { package := "ACL2", name := "RM" }
      = some ([{ package := "ACL2", name := "E" },
               { package := "ACL2", name := "X" }], rmBody))
    (h_rel : w.defs.get? rel_sym = some ([fnS, iS, jS], relBody))
    (h_ar : w.defs.get? all_rel_sym = some ([fnS, xS, eS], allRelBody))
    (h_no_consp : w.defs.get? ({ name := "CONSP" } : Symbol) = none)
    (h_no_equal : w.defs.get? ({ name := "EQUAL" } : Symbol) = none)
    (h_no_car : w.defs.get? ({ name := "CAR" } : Symbol) = none)
    (h_no_cdr : w.defs.get? ({ name := "CDR" } : Symbol) = none)
    (h_no_cons : w.defs.get? ({ name := "CONS" } : Symbol) = none)
    (h_no_lexorder : w.defs.get? ({ name := "LEXORDER" } : Symbol) = none)
    (h_no_implies : w.defs.get? ({ name := "IMPLIES" } : Symbol) = none)
    (hreplayed : ∀ env : Env, ∃ N, ∀ f, f ≥ N → ∃ v,
      evalOpt f w env perm_implies_equal_all_rel_2Formula = some v ∧
      v ≠ SExpr.nil)
    (fv ev : SExpr) (xs ys : List SExpr)
    (hp : xs.isPerm ys = true) :
    allRelL fv ev xs = allRelL fv ev ys := by
  let e : Env := (((({} : Env).insert eS ev).insert fnS fv).insert
    xEquivS (enc ys)).insert xS (enc xs)
  have hx : ∃ N, ∀ f ≥ N, evalOpt f w e xT = some (enc xs) :=
    re_val_var_get w e { name := "X" } (enc xs) (by
      show e.get? xS = some (enc xs)
      rw [show e = (((({} : Env).insert eS ev).insert fnS fv).insert
            xEquivS (enc ys)).insert xS (enc xs) from rfl,
          Env.get?_insert, ite_eq_left (by decide)])
  have hxe : ∃ N, ∀ f ≥ N, evalOpt f w e xEquivT = some (enc ys) :=
    re_val_var_get w e { name := "X-EQUIV" } (enc ys) (by
      show e.get? xEquivS = some (enc ys)
      rw [show e = (((({} : Env).insert eS ev).insert fnS fv).insert
            xEquivS (enc ys)).insert xS (enc xs) from rfl,
          Env.get?_insert, ite_eq_right (by decide), Env.get?_insert,
          ite_eq_left (by decide)])
  have hfn : ∃ N, ∀ f ≥ N, evalOpt f w e fnT = some fv :=
    re_val_var_get w e { name := "FN" } fv (by
      show e.get? fnS = some fv
      rw [show e = (((({} : Env).insert eS ev).insert fnS fv).insert
            xEquivS (enc ys)).insert xS (enc xs) from rfl,
          Env.get?_insert, ite_eq_right (by decide), Env.get?_insert,
          ite_eq_right (by decide), Env.get?_insert, ite_eq_left (by decide)])
  have hev : ∃ N, ∀ f ≥ N, evalOpt f w e eT = some ev :=
    re_val_var_get w e { name := "E" } ev (by
      show e.get? eS = some ev
      rw [show e = (((({} : Env).insert eS ev).insert fnS fv).insert
            xEquivS (enc ys)).insert xS (enc xs) from rfl,
          Env.get?_insert, ite_eq_right (by decide), Env.get?_insert,
          ite_eq_right (by decide), Env.get?_insert, ite_eq_right (by decide),
          Env.get?_insert, ite_eq_left (by decide)])
  -- antecedent: (perm x x-equiv) computes isPerm = t
  have hP : ∃ N, ∀ f ≥ N, evalOpt f w e (permT xT xEquivT)
      = some SExpr.t := by
    have h := corr_perm_enc w h_perm h_memb h_rm h_no_consp h_no_equal
      h_no_car h_no_cdr h_no_cons xs ys e xT xEquivT hx hxe
    simpa only [hp, Bool.cond_true] using h
  -- consequent: equal of the two all-rel values
  have hL := all_rel_exec_corr w h_rel h_ar h_no_consp h_no_equal h_no_car
    h_no_cdr h_no_lexorder e fnT xT eT fv (enc xs) ev hfn hx hev
  rw [allRelExec_enc] at hL
  have hR := all_rel_exec_corr w h_rel h_ar h_no_consp h_no_equal h_no_car
    h_no_cdr h_no_lexorder e fnT xEquivT eT fv (enc ys) ev hfn hxe hev
  rw [allRelExec_enc] at hR
  have hEq := conv_builtin2 w e { name := "EQUAL" } _ _ _ _ _ (by decide)
    h_no_equal hL hR (callBuiltin_equal _ _)
  have hImp := conv_builtin2 w e { name := "IMPLIES" } _ _ _ _ _ (by decide)
    h_no_implies hP hEq (callBuiltin_implies _ _)
  have hIt := implies_t_of_ne_nil (replayed_pins_ne_nil (hreplayed e) hImp)
  have hconc := truthy_of_implies_t hIt rfl
  exact bool_of_cond_eq (eq_of_equal_truthy hconc)

/-! ## ALL-REL-RM-1 / ALL-REL-RM-2 -/

/-- `(IMPLIES (ALL-REL FN X E) (ALL-REL FN (RM D X) E))`. -/
def all_rel_rm_1Formula : SExpr :=
  impliesT (allRelT fnT xT eT) (allRelT fnT (rmT dT xT) eT)

/-- `(IMPLIES (IF (ALL-REL FN (RM D X) E) (REL FN D E) 'NIL)
              (ALL-REL FN X E))` — the AND if-expanded. -/
def all_rel_rm_2Formula : SExpr :=
  impliesT
    (ifT (allRelT fnT (rmT dT xT) eT) (relT fnT dT eT) qNil)
    (allRelT fnT xT eT)

/-- The shared env for the two RM rows: FN/X/E/D. -/
private def rmRowEnv (fv ev dv : SExpr) (xs : List SExpr) : Env :=
  (((({} : Env).insert dS dv).insert eS ev).insert fnS fv).insert
    xS (enc xs)

private theorem rmRow_hx (w : World) (fv ev dv : SExpr) (xs : List SExpr) :
    ∃ N, ∀ f ≥ N, evalOpt f w (rmRowEnv fv ev dv xs) xT
      = some (enc xs) :=
  re_val_var_get w _ { name := "X" } (enc xs) (by
    show (rmRowEnv fv ev dv xs).get? xS = some (enc xs)
    rw [rmRowEnv, Env.get?_insert, ite_eq_left (by decide)])

private theorem rmRow_hfn (w : World) (fv ev dv : SExpr) (xs : List SExpr) :
    ∃ N, ∀ f ≥ N, evalOpt f w (rmRowEnv fv ev dv xs) fnT = some fv :=
  re_val_var_get w _ { name := "FN" } fv (by
    show (rmRowEnv fv ev dv xs).get? fnS = some fv
    rw [rmRowEnv, Env.get?_insert, ite_eq_right (by decide), Env.get?_insert,
        ite_eq_left (by decide)])

private theorem rmRow_he (w : World) (fv ev dv : SExpr) (xs : List SExpr) :
    ∃ N, ∀ f ≥ N, evalOpt f w (rmRowEnv fv ev dv xs) eT = some ev :=
  re_val_var_get w _ { name := "E" } ev (by
    show (rmRowEnv fv ev dv xs).get? eS = some ev
    rw [rmRowEnv, Env.get?_insert, ite_eq_right (by decide), Env.get?_insert,
        ite_eq_right (by decide), Env.get?_insert, ite_eq_left (by decide)])

private theorem rmRow_hd (w : World) (fv ev dv : SExpr) (xs : List SExpr) :
    ∃ N, ∀ f ≥ N, evalOpt f w (rmRowEnv fv ev dv xs) dT = some dv :=
  re_val_var_get w _ { name := "D" } dv (by
    show (rmRowEnv fv ev dv xs).get? dS = some dv
    rw [rmRowEnv, Env.get?_insert, ite_eq_right (by decide), Env.get?_insert,
        ite_eq_right (by decide), Env.get?_insert, ite_eq_right (by decide),
        Env.get?_insert, ite_eq_left (by decide)])

/-- ALL-REL-RM-1, natively: a universally `relL`-related list stays so
    after erasing an element. -/
theorem all_rel_rm_1_native_of_replayed (w : World)
    (h_rel : w.defs.get? rel_sym = some ([fnS, iS, jS], relBody))
    (h_ar : w.defs.get? all_rel_sym = some ([fnS, xS, eS], allRelBody))
    (h_rm : w.defs.get? { package := "ACL2", name := "RM" }
      = some ([{ package := "ACL2", name := "E" },
               { package := "ACL2", name := "X" }], rmBody))
    (h_no_consp : w.defs.get? ({ name := "CONSP" } : Symbol) = none)
    (h_no_equal : w.defs.get? ({ name := "EQUAL" } : Symbol) = none)
    (h_no_car : w.defs.get? ({ name := "CAR" } : Symbol) = none)
    (h_no_cdr : w.defs.get? ({ name := "CDR" } : Symbol) = none)
    (h_no_cons : w.defs.get? ({ name := "CONS" } : Symbol) = none)
    (h_no_lexorder : w.defs.get? ({ name := "LEXORDER" } : Symbol) = none)
    (h_no_implies : w.defs.get? ({ name := "IMPLIES" } : Symbol) = none)
    (hreplayed : ∀ env : Env, ∃ N, ∀ f, f ≥ N → ∃ v,
      evalOpt f w env all_rel_rm_1Formula = some v ∧ v ≠ SExpr.nil)
    (fv ev dv : SExpr) (xs : List SExpr)
    (h : allRelL fv ev xs = true) :
    allRelL fv ev (xs.erase dv) = true := by
  let e := rmRowEnv fv ev dv xs
  have hP := all_rel_exec_corr w h_rel h_ar h_no_consp h_no_equal h_no_car
    h_no_cdr h_no_lexorder e fnT xT eT fv (enc xs) ev
    (rmRow_hfn w fv ev dv xs) (rmRow_hx w fv ev dv xs)
    (rmRow_he w fv ev dv xs)
  rw [allRelExec_enc] at hP
  have hrm := corr_rm_enc w h_rm h_no_consp h_no_equal h_no_car h_no_cdr
    h_no_cons xs e dT xT dv (rmRow_hd w fv ev dv xs)
    (rmRow_hx w fv ev dv xs)
  have hC := all_rel_exec_corr w h_rel h_ar h_no_consp h_no_equal h_no_car
    h_no_cdr h_no_lexorder e fnT (rmT dT xT) eT fv (enc (xs.erase dv)) ev
    (rmRow_hfn w fv ev dv xs) hrm (rmRow_he w fv ev dv xs)
  rw [allRelExec_enc] at hC
  have hImp := conv_builtin2 w e { name := "IMPLIES" } _ _ _ _ _ (by decide)
    h_no_implies hP hC (callBuiltin_implies _ _)
  have hIt := implies_t_of_ne_nil (replayed_pins_ne_nil (hreplayed e) hImp)
  have hp : Logic.toBool (boolEnc (allRelL fv ev xs)) = true := by
    rw [h]; rfl
  exact bool_true_of_cond_truthy (truthy_of_implies_t hIt hp)

/-- ALL-REL-RM-2, natively: restoring an erased `relL`-related element
    keeps the list universally related. -/
theorem all_rel_rm_2_native_of_replayed (w : World)
    (h_rel : w.defs.get? rel_sym = some ([fnS, iS, jS], relBody))
    (h_ar : w.defs.get? all_rel_sym = some ([fnS, xS, eS], allRelBody))
    (h_rm : w.defs.get? { package := "ACL2", name := "RM" }
      = some ([{ package := "ACL2", name := "E" },
               { package := "ACL2", name := "X" }], rmBody))
    (h_no_consp : w.defs.get? ({ name := "CONSP" } : Symbol) = none)
    (h_no_equal : w.defs.get? ({ name := "EQUAL" } : Symbol) = none)
    (h_no_car : w.defs.get? ({ name := "CAR" } : Symbol) = none)
    (h_no_cdr : w.defs.get? ({ name := "CDR" } : Symbol) = none)
    (h_no_cons : w.defs.get? ({ name := "CONS" } : Symbol) = none)
    (h_no_lexorder : w.defs.get? ({ name := "LEXORDER" } : Symbol) = none)
    (h_no_implies : w.defs.get? ({ name := "IMPLIES" } : Symbol) = none)
    (hreplayed : ∀ env : Env, ∃ N, ∀ f, f ≥ N → ∃ v,
      evalOpt f w env all_rel_rm_2Formula = some v ∧ v ≠ SExpr.nil)
    (fv ev dv : SExpr) (xs : List SExpr)
    (h1 : allRelL fv ev (xs.erase dv) = true)
    (h2 : relL fv dv ev = true) :
    allRelL fv ev xs = true := by
  let e := rmRowEnv fv ev dv xs
  have hrm := corr_rm_enc w h_rm h_no_consp h_no_equal h_no_car h_no_cdr
    h_no_cons xs e dT xT dv (rmRow_hd w fv ev dv xs)
    (rmRow_hx w fv ev dv xs)
  have hAr := all_rel_exec_corr w h_rel h_ar h_no_consp h_no_equal h_no_car
    h_no_cdr h_no_lexorder e fnT (rmT dT xT) eT fv (enc (xs.erase dv)) ev
    (rmRow_hfn w fv ev dv xs) hrm (rmRow_he w fv ev dv xs)
  rw [allRelExec_enc] at hAr
  have hRel := rel_exec_corr w h_rel h_no_equal h_no_lexorder e
    fnT dT eT fv dv ev (rmRow_hfn w fv ev dv xs) (rmRow_hd w fv ev dv xs)
    (rmRow_he w fv ev dv xs)
  have hAnte : ∃ N, ∀ f ≥ N, evalOpt f w e
      (ifT (allRelT fnT (rmT dT xT) eT) (relT fnT dT eT) qNil)
      = some (relExec fv dv ev) := by
    refine conv_if_true w e _ _ qNil (boolEnc (allRelL fv ev (xs.erase dv)))
      (relExec fv dv ev) hAr ?_ hRel
    rw [h1]; rfl
  have hC := all_rel_exec_corr w h_rel h_ar h_no_consp h_no_equal h_no_car
    h_no_cdr h_no_lexorder e fnT xT eT fv (enc xs) ev
    (rmRow_hfn w fv ev dv xs) (rmRow_hx w fv ev dv xs)
    (rmRow_he w fv ev dv xs)
  rw [allRelExec_enc] at hC
  have hImp := conv_builtin2 w e { name := "IMPLIES" } _ _ _ _ _ (by decide)
    h_no_implies hAnte hC (callBuiltin_implies _ _)
  have hIt := implies_t_of_ne_nil (replayed_pins_ne_nil (hreplayed e) hImp)
  have hp : Logic.toBool (relExec fv dv ev) = true := by
    rw [toBool_relExec, h2]
  exact bool_true_of_cond_truthy (truthy_of_implies_t hIt hp)

/-! ## The FILTER kit -/

abbrev filterT (f x e : SExpr) : SExpr :=
  .cons (.atom (.symbol { name := "FILTER" }))
    (.cons f (.cons x (.cons e .nil)))

/-- `(defun filter (fn x e) …)`, macroexpanded. -/
def filterBody : SExpr :=
  ifT (conspT xT)
    (ifT (relT fnT (carT xT) eT)
      (consT (carT xT) (filterT fnT (cdrT xT) eT))
      (filterT fnT (cdrT xT) eT))
    qNil

private def filter_sym : Symbol := { package := "ACL2", name := "FILTER" }

/-- `filter`'s body as a total Lean function. -/
derive_exec% filterExec corr filter_exec_corr for filter_sym
  formals [fnS, xS, eS] body filterBody measured 1

/-- The native reading of FILTER: `List.filter` by the `relL` verdict. -/
def filterL (fv ev : SExpr) (xs : List SExpr) : List SExpr :=
  xs.filter (fun a => relL fv a ev)

/-- Stage 2: `filterExec` on an encoded list computes `filterL` —
    GENERATED. -/
derive_sim% filterExec_enc for "FILTER"
  vars (fv : raw) (ev : raw) (xs : list)
  exec [fv, xs, ev]
  native (enc (filterL fv ev xs))
  simp [filterL, toBool_relExec]
  induct structural xs

/-! ## The concrete comparison modes (native vocabulary for the FILTER
rows: the quoted mode symbols specialize `relL` to plain `lexorderB`
combinations). -/

/-- Strict lexorder: `≤` and not equal. -/
def lexLtB (a e : SExpr) : Bool := lexorderB a e && !(a == e)

theorem relL_LT (a e : SExpr) : relL (symV "LT") a e = lexLtB a e := by
  rw [relL, ite_eq_left (by decide)]; rfl
theorem relL_LTE (a e : SExpr) : relL (symV "LTE") a e = lexorderB a e := by
  rw [relL, ite_eq_right (by decide), ite_eq_left (by decide)]
theorem relL_GTE (a e : SExpr) : relL (symV "GTE") a e = lexorderB e a := by
  rw [relL, ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide)]

/-! ## ALL-REL-FILTER-1 / ALL-REL-FILTER-2 / HOW-MANY-FILTER-1 -/

/-- `(ALL-REL 'LTE (FILTER 'LT X E) E)`. -/
def all_rel_filter_1Formula : SExpr :=
  allRelT (qSym "LTE") (filterT (qSym "LT") xT eT) eT

/-- `(ALL-REL 'GTE (FILTER 'GTE X E) E)`. -/
def all_rel_filter_2Formula : SExpr :=
  allRelT (qSym "GTE") (filterT (qSym "GTE") xT eT) eT

private def xeEnv (ev : SExpr) (xs : List SExpr) : Env :=
  (({} : Env).insert eS ev).insert xS (enc xs)

private theorem xeEnv_hx (w : World) (ev : SExpr) (xs : List SExpr) :
    ∃ N, ∀ f ≥ N, evalOpt f w (xeEnv ev xs) xT = some (enc xs) :=
  re_val_var_get w _ { name := "X" } (enc xs) (by
    show (xeEnv ev xs).get? xS = some (enc xs)
    rw [xeEnv, Env.get?_insert, ite_eq_left (by decide)])

private theorem xeEnv_he (w : World) (ev : SExpr) (xs : List SExpr) :
    ∃ N, ∀ f ≥ N, evalOpt f w (xeEnv ev xs) eT = some ev :=
  re_val_var_get w _ { name := "E" } ev (by
    show (xeEnv ev xs).get? eS = some ev
    rw [xeEnv, Env.get?_insert, ite_eq_right (by decide), Env.get?_insert,
        ite_eq_left (by decide)])

/-- ALL-REL-FILTER-1, natively: everything the strict-lexorder filter
    keeps is lexorder-below the pivot. -/
theorem all_rel_filter_1_native_of_replayed (w : World)
    (h_rel : w.defs.get? rel_sym = some ([fnS, iS, jS], relBody))
    (h_ar : w.defs.get? all_rel_sym = some ([fnS, xS, eS], allRelBody))
    (h_filter : w.defs.get? filter_sym = some ([fnS, xS, eS], filterBody))
    (h_no_consp : w.defs.get? ({ name := "CONSP" } : Symbol) = none)
    (h_no_equal : w.defs.get? ({ name := "EQUAL" } : Symbol) = none)
    (h_no_car : w.defs.get? ({ name := "CAR" } : Symbol) = none)
    (h_no_cdr : w.defs.get? ({ name := "CDR" } : Symbol) = none)
    (h_no_cons : w.defs.get? ({ name := "CONS" } : Symbol) = none)
    (h_no_lexorder : w.defs.get? ({ name := "LEXORDER" } : Symbol) = none)
    (hreplayed : ∀ env : Env, ∃ N, ∀ f, f ≥ N → ∃ v,
      evalOpt f w env all_rel_filter_1Formula = some v ∧ v ≠ SExpr.nil)
    (ev : SExpr) (xs : List SExpr) :
    (xs.filter (fun a => lexLtB a ev)).all (fun a => lexorderB a ev)
      = true := by
  let e := xeEnv ev xs
  have hfil := filter_exec_corr w h_rel h_filter h_no_consp h_no_equal
    h_no_car h_no_cdr h_no_cons h_no_lexorder e (qSym "LT") xT eT
    (symV "LT") (enc xs) ev (re_val_quote w e (symV "LT"))
    (xeEnv_hx w ev xs) (xeEnv_he w ev xs)
  rw [filterExec_enc] at hfil
  have hAr := all_rel_exec_corr w h_rel h_ar h_no_consp h_no_equal
    h_no_car h_no_cdr h_no_lexorder e (qSym "LTE")
    (filterT (qSym "LT") xT eT) eT (symV "LTE")
    (enc (filterL (symV "LT") ev xs)) ev (re_val_quote w e (symV "LTE"))
    hfil (xeEnv_he w ev xs)
  rw [allRelExec_enc] at hAr
  have h := bool_true_of_cond_truthy (toBool_true_of_ne_nil
    (replayed_pins_ne_nil (hreplayed e) hAr))
  simpa only [allRelL, filterL, relL_LTE, relL_LT] using h

/-- ALL-REL-FILTER-2, natively: everything the reverse-lexorder filter
    keeps is lexorder-above the pivot. -/
theorem all_rel_filter_2_native_of_replayed (w : World)
    (h_rel : w.defs.get? rel_sym = some ([fnS, iS, jS], relBody))
    (h_ar : w.defs.get? all_rel_sym = some ([fnS, xS, eS], allRelBody))
    (h_filter : w.defs.get? filter_sym = some ([fnS, xS, eS], filterBody))
    (h_no_consp : w.defs.get? ({ name := "CONSP" } : Symbol) = none)
    (h_no_equal : w.defs.get? ({ name := "EQUAL" } : Symbol) = none)
    (h_no_car : w.defs.get? ({ name := "CAR" } : Symbol) = none)
    (h_no_cdr : w.defs.get? ({ name := "CDR" } : Symbol) = none)
    (h_no_cons : w.defs.get? ({ name := "CONS" } : Symbol) = none)
    (h_no_lexorder : w.defs.get? ({ name := "LEXORDER" } : Symbol) = none)
    (hreplayed : ∀ env : Env, ∃ N, ∀ f, f ≥ N → ∃ v,
      evalOpt f w env all_rel_filter_2Formula = some v ∧ v ≠ SExpr.nil)
    (ev : SExpr) (xs : List SExpr) :
    (xs.filter (fun a => lexorderB ev a)).all (fun a => lexorderB ev a)
      = true := by
  let e := xeEnv ev xs
  have hfil := filter_exec_corr w h_rel h_filter h_no_consp h_no_equal
    h_no_car h_no_cdr h_no_cons h_no_lexorder e (qSym "GTE") xT eT
    (symV "GTE") (enc xs) ev (re_val_quote w e (symV "GTE"))
    (xeEnv_hx w ev xs) (xeEnv_he w ev xs)
  rw [filterExec_enc] at hfil
  have hAr := all_rel_exec_corr w h_rel h_ar h_no_consp h_no_equal
    h_no_car h_no_cdr h_no_lexorder e (qSym "GTE")
    (filterT (qSym "GTE") xT eT) eT (symV "GTE")
    (enc (filterL (symV "GTE") ev xs)) ev (re_val_quote w e (symV "GTE"))
    hfil (xeEnv_he w ev xs)
  rw [allRelExec_enc] at hAr
  have h := bool_true_of_cond_truthy (toBool_true_of_ne_nil
    (replayed_pins_ne_nil (hreplayed e) hAr))
  simpa only [allRelL, filterL, relL_GTE] using h

/-- `(EQUAL (BINARY-+ (HOW-MANY E (FILTER 'LT X D))
                      (HOW-MANY E (FILTER 'GTE X D)))
            (HOW-MANY E X))`. -/
def how_many_filter_1Formula : SExpr :=
  equalT
    (plusT (howManyT eT (filterT (qSym "LT") xT dT))
           (howManyT eT (filterT (qSym "GTE") xT dT)))
    (howManyT eT xT)

/-- HOW-MANY-FILTER-1, natively: the LT/GTE filters PARTITION every
    element's multiplicity — the count below the pivot plus the count
    at-or-above it is the whole count. -/
theorem how_many_filter_1_native_of_replayed (w : World)
    (h_hm : w.defs.get? how_many_sym = some ([eS, xS], howManyBody))
    (h_rel : w.defs.get? rel_sym = some ([fnS, iS, jS], relBody))
    (h_filter : w.defs.get? filter_sym = some ([fnS, xS, eS], filterBody))
    (h_no_consp : w.defs.get? ({ name := "CONSP" } : Symbol) = none)
    (h_no_equal : w.defs.get? ({ name := "EQUAL" } : Symbol) = none)
    (h_no_car : w.defs.get? ({ name := "CAR" } : Symbol) = none)
    (h_no_cdr : w.defs.get? ({ name := "CDR" } : Symbol) = none)
    (h_no_cons : w.defs.get? ({ name := "CONS" } : Symbol) = none)
    (h_no_lexorder : w.defs.get? ({ name := "LEXORDER" } : Symbol) = none)
    (h_no_plus : w.defs.get? ({ name := "BINARY-+" } : Symbol) = none)
    (hreplayed : ∀ env : Env, ∃ N, ∀ f, f ≥ N → ∃ v,
      evalOpt f w env how_many_filter_1Formula = some v ∧ v ≠ SExpr.nil)
    (ev dv : SExpr) (xs : List SExpr) :
    howManyL ev (xs.filter (fun a => lexLtB a dv))
      + howManyL ev (xs.filter (fun a => lexorderB dv a))
      = howManyL ev xs := by
  let e' : Env := ((({} : Env).insert dS dv).insert eS ev).insert
    xS (enc xs)
  have hx : ∃ N, ∀ f ≥ N, evalOpt f w e' xT = some (enc xs) :=
    re_val_var_get w e' { name := "X" } (enc xs) (by
      show e'.get? xS = some (enc xs)
      rw [show e' = ((({} : Env).insert dS dv).insert eS ev).insert
            xS (enc xs) from rfl,
          Env.get?_insert, ite_eq_left (by decide)])
  have he : ∃ N, ∀ f ≥ N, evalOpt f w e' eT = some ev :=
    re_val_var_get w e' { name := "E" } ev (by
      show e'.get? eS = some ev
      rw [show e' = ((({} : Env).insert dS dv).insert eS ev).insert
            xS (enc xs) from rfl,
          Env.get?_insert, ite_eq_right (by decide), Env.get?_insert,
          ite_eq_left (by decide)])
  have hd : ∃ N, ∀ f ≥ N, evalOpt f w e' dT = some dv :=
    re_val_var_get w e' { name := "D" } dv (by
      show e'.get? dS = some dv
      rw [show e' = ((({} : Env).insert dS dv).insert eS ev).insert
            xS (enc xs) from rfl,
          Env.get?_insert, ite_eq_right (by decide), Env.get?_insert,
          ite_eq_right (by decide), Env.get?_insert, ite_eq_left (by decide)])
  have hfilLT := filter_exec_corr w h_rel h_filter h_no_consp h_no_equal
    h_no_car h_no_cdr h_no_cons h_no_lexorder e' (qSym "LT") xT dT
    (symV "LT") (enc xs) dv (re_val_quote w e' (symV "LT")) hx hd
  rw [filterExec_enc] at hfilLT
  have hfilGTE := filter_exec_corr w h_rel h_filter h_no_consp h_no_equal
    h_no_car h_no_cdr h_no_cons h_no_lexorder e' (qSym "GTE") xT dT
    (symV "GTE") (enc xs) dv (re_val_quote w e' (symV "GTE")) hx hd
  rw [filterExec_enc] at hfilGTE
  have hcLT := how_many_exec_corr w h_hm h_no_consp h_no_equal h_no_car
    h_no_cdr h_no_plus e' eT (filterT (qSym "LT") xT dT) ev
    (enc (filterL (symV "LT") dv xs)) he hfilLT
  rw [howManyExec_enc] at hcLT
  have hcGTE := how_many_exec_corr w h_hm h_no_consp h_no_equal h_no_car
    h_no_cdr h_no_plus e' eT (filterT (qSym "GTE") xT dT) ev
    (enc (filterL (symV "GTE") dv xs)) he hfilGTE
  rw [howManyExec_enc] at hcGTE
  have hL := conv_plusT w e' _ _ _ _ h_no_plus hcLT hcGTE
  rw [logic_plus_int] at hL
  have hR := how_many_exec_corr w h_hm h_no_consp h_no_equal h_no_car
    h_no_cdr h_no_plus e' eT xT ev (enc xs) he hx
  rw [howManyExec_enc] at hR
  have hnat := native_of_replayed_equal w e' intRep _ _
    ((howManyL ev (filterL (symV "LT") dv xs) : Int)
      + (howManyL ev (filterL (symV "GTE") dv xs) : Int))
    ((howManyL ev xs : Int)) h_no_equal hL hR (hreplayed e')
  have hLT : filterL (symV "LT") dv xs
      = xs.filter (fun a => lexLtB a dv) := by
    simp only [filterL, relL_LT]
  have hGTE : filterL (symV "GTE") dv xs
      = xs.filter (fun a => lexorderB dv a) := by
    simp only [filterL, relL_GTE]
  rw [hLT, hGTE] at hnat
  omega

/-! ## ORDEREDP-APPEND -/

private def append_sym : Symbol := { package := "ACL2", name := "BINARY-APPEND" }

private theorem append_ns :
    (append_sym.isNamed "QUOTE" = false ∧ append_sym.isNamed "IF" = false ∧
     append_sym.isNamed "LET" = false ∧
     append_sym.isNamed "LET*" = false) := by decide

private theorem bindArgs_xy_x' (vx vy : SExpr) :
    (bindArgs [xS, yS] [vx, vy]).get? xS = some vx := by
  show ((({} : Env).insert yS vy).insert xS vx).get? xS = some vx
  rw [Env.get?_insert, ite_eq_left (by decide)]
private theorem bindArgs_xy_y' (vx vy : SExpr) :
    (bindArgs [xS, yS] [vx, vy]).get? yS = some vy := by
  show ((({} : Env).insert yS vy).insert xS vx).get? yS = some vy
  rw [Env.get?_insert, ite_eq_right (by decide), Env.get?_insert,
      ite_eq_left (by decide)]

/-- `binary-append`'s body as a total Lean function (over ARBITRARY
    values — the enc-only `corr_append_enc` cannot serve the args-valued
    TP hypothesis). -/
def appendExec (x y : SExpr) : SExpr :=
  if Logic.toBool (Logic.consp x) = true then
    Logic.cons (Logic.car x) (appendExec (Logic.cdr x) y)
  else y
termination_by x.consCount
decreasing_by exact consCount_cdr_lt_of_consp (by assumption)

register_exec_kit% "BINARY-APPEND" => appendExec arity 2

/-- Stage 1: a `binary-append` call converges to `appendExec`. -/
theorem append_exec_corr (w : World)
    (h_app : w.defs.get? append_sym
      = some ([{ package := "ACL2", name := "X" },
               { package := "ACL2", name := "Y" }],
              appendBody "BINARY-APPEND"))
    (h_no_consp : w.defs.get? ({ name := "CONSP" } : Symbol) = none)
    (h_no_car : w.defs.get? ({ name := "CAR" } : Symbol) = none)
    (h_no_cdr : w.defs.get? ({ name := "CDR" } : Symbol) = none)
    (h_no_cons : w.defs.get? ({ name := "CONS" } : Symbol) = none) :
    ∀ (env : Env) (a b av bv : SExpr),
      ConvTo w env a av → ConvTo w env b bv →
      ConvTo w env (appendT a b) (appendExec av bv) := by
  have hbody : ∀ xv yv : SExpr,
      ConvTo w (bindArgs [xS, yS] [xv, yv]) (appendBody "BINARY-APPEND")
        (appendExec xv yv) := by
    refine consCount_strong_induction
      (fun xv => ∀ yv, ConvTo w (bindArgs [xS, yS] [xv, yv])
        (appendBody "BINARY-APPEND") (appendExec xv yv)) ?_
    intro xv ih yv
    have hxv := re_val_var_get w (bindArgs [xS, yS] [xv, yv])
      { name := "X" } xv (bindArgs_xy_x' xv yv)
    have hyv := re_val_var_get w (bindArgs [xS, yS] [xv, yv])
      { name := "Y" } yv (bindArgs_xy_y' xv yv)
    have hconsp := conv_builtin1 w _ { name := "CONSP" } xT xv
      (Logic.consp xv) (by decide) h_no_consp hxv (callBuiltin_consp _)
    have hcar := conv_builtin1 w _ { name := "CAR" } xT xv
      (Logic.car xv) (by decide) h_no_car hxv (callBuiltin_car _)
    have hcdr := conv_builtin1 w _ { name := "CDR" } xT xv
      (Logic.cdr xv) (by decide) h_no_cdr hxv (callBuiltin_cdr _)
    have houter := conv_if_lift w (bindArgs [xS, yS] [xv, yv]) (conspT xT)
      (consT (carT xT) (appendT (cdrT xT) yT)) yT (Logic.consp xv)
      (Logic.cons (Logic.car xv) (appendExec (Logic.cdr xv) yv)) yv hconsp
      (fun hb =>
        conv_builtin2 w _ { name := "CONS" } (carT xT)
          (appendT (cdrT xT) yT) (Logic.car xv)
          (appendExec (Logic.cdr xv) yv) _ (by decide) h_no_cons hcar
          (conv_defn_2 w _ append_sym (cdrT xT) yT (Logic.cdr xv) yv
            xS yS (appendBody "BINARY-APPEND") _ append_ns h_app hcdr hyv
            (ih (Logic.cdr xv) (consCount_cdr_lt_of_consp hb) yv))
          rfl)
      (fun _ => hyv)
    rw [appendExec.eq_def]
    exact houter
  intro env a b av bv ha hb
  exact conv_defn_2 w env append_sym a b av bv xS yS
    (appendBody "BINARY-APPEND") _ append_ns h_app ha hb (hbody av bv)

-- (`dis_append_tp` — the ARGS-VALUED corollary
-- `(IF (CONSP (BINARY-APPEND X Y)) 'T (EQUAL (BINARY-APPEND X Y) Y))`
-- — RETIRED by the replay route, TP-replay arc increment 5, 2026-08-13:
-- the TP prover's args-valued mode proves it from that emitted
-- corollary, its `CONS` leaf (verdict 3072) and its residue-argument
-- leaf `Y`.)

abbrev iffT (a b : SExpr) : SExpr := app2 "IFF" a b

/-- The ORDEREDP-APPEND replayed-statement formula — the root Goal
    clause (the AND if-expanded, APPEND macroexpanded):
    `(IMPLIES (ORDEREDP A)
       (IFF (ORDEREDP (BINARY-APPEND A (CONS E B)))
            (IF (ORDEREDP B)
                (IF (ALL-REL 'LTE A E) (ALL-REL 'GTE B E) 'NIL)
                'NIL)))`. -/
def orderedp_appendFormula : SExpr :=
  impliesT (orderedpT aT)
    (iffT (orderedpT (appendT aT (consT eT bT)))
      (ifT (orderedpT bT)
        (ifT (allRelT (qSym "LTE") aT eT) (allRelT (qSym "GTE") bT eT)
          qNil)
        qNil))

/-- ORDEREDP-APPEND, natively: for sorted `as`, the append
    `as ++ ev :: bs` is sorted EXACTLY when `bs` is sorted, everything
    in `as` is lexorder-below `ev`, and everything in `bs` is
    lexorder-above it — quicksort's assembly step. -/
theorem orderedp_append_native_of_replayed (w : World)
    (h_orderedp : w.defs.get? { package := "ACL2", name := "ORDEREDP" }
      = some ([{ package := "ACL2", name := "X" }],
              chain2Body "LEXORDER" "ORDEREDP"))
    (h_rel : w.defs.get? rel_sym = some ([fnS, iS, jS], relBody))
    (h_ar : w.defs.get? all_rel_sym = some ([fnS, xS, eS], allRelBody))
    (h_app : w.defs.get? append_sym
      = some ([{ package := "ACL2", name := "X" },
               { package := "ACL2", name := "Y" }],
              appendBody "BINARY-APPEND"))
    (h_no_consp : w.defs.get? ({ name := "CONSP" } : Symbol) = none)
    (h_no_equal : w.defs.get? ({ name := "EQUAL" } : Symbol) = none)
    (h_no_car : w.defs.get? ({ name := "CAR" } : Symbol) = none)
    (h_no_cdr : w.defs.get? ({ name := "CDR" } : Symbol) = none)
    (h_no_cons : w.defs.get? ({ name := "CONS" } : Symbol) = none)
    (h_no_lexorder : w.defs.get? ({ name := "LEXORDER" } : Symbol) = none)
    (h_no_implies : w.defs.get? ({ name := "IMPLIES" } : Symbol) = none)
    (h_no_iff : w.defs.get? ({ name := "IFF" } : Symbol) = none)
    (hreplayed : ∀ env : Env, ∃ N, ∀ f, f ≥ N → ∃ v,
      evalOpt f w env orderedp_appendFormula = some v ∧ v ≠ SExpr.nil)
    (ev : SExpr) (as bs : List SExpr)
    (hord : orderedpRec as = true) :
    orderedpRec (as ++ ev :: bs)
      = (orderedpRec bs
          && ((as.all fun a => lexorderB a ev)
              && (bs.all fun b => lexorderB ev b))) := by
  let e : Env := ((({} : Env).insert bS (enc bs)).insert eS ev).insert
    aS (enc as)
  have ha : ∃ N, ∀ f ≥ N, evalOpt f w e aT = some (enc as) :=
    re_val_var_get w e { name := "A" } (enc as) (by
      show e.get? aS = some (enc as)
      rw [show e = ((({} : Env).insert bS (enc bs)).insert eS ev).insert
            aS (enc as) from rfl,
          Env.get?_insert, ite_eq_left (by decide)])
  have hev : ∃ N, ∀ f ≥ N, evalOpt f w e eT = some ev :=
    re_val_var_get w e { name := "E" } ev (by
      show e.get? eS = some ev
      rw [show e = ((({} : Env).insert bS (enc bs)).insert eS ev).insert
            aS (enc as) from rfl,
          Env.get?_insert, ite_eq_right (by decide), Env.get?_insert,
          ite_eq_left (by decide)])
  have hb : ∃ N, ∀ f ≥ N, evalOpt f w e bT = some (enc bs) :=
    re_val_var_get w e { name := "B" } (enc bs) (by
      show e.get? bS = some (enc bs)
      rw [show e = ((({} : Env).insert bS (enc bs)).insert eS ev).insert
            aS (enc as) from rfl,
          Env.get?_insert, ite_eq_right (by decide), Env.get?_insert,
          ite_eq_right (by decide), Env.get?_insert, ite_eq_left (by decide)])
  -- the antecedent
  have hAnte := corr_orderedp_enc w h_orderedp h_no_consp h_no_cdr h_no_car
    h_no_lexorder as e aT ha
  -- iff LHS: orderedp of the append
  have hcons : ∃ N, ∀ f ≥ N, evalOpt f w e (consT eT bT)
      = some (enc (ev :: bs)) :=
    conv_builtin2 w e { name := "CONS" } eT bT ev (enc bs)
      (enc (ev :: bs)) (by decide) h_no_cons hev hb rfl
  have happ := corr_append_enc w "BINARY-APPEND" (by decide) h_app
    h_no_consp h_no_cdr h_no_car h_no_cons as e aT (consT eT bT)
    (ev :: bs) ha hcons
  have hL := corr_orderedp_enc w h_orderedp h_no_consp h_no_cdr h_no_car
    h_no_lexorder (as ++ ev :: bs) e (appendT aT (consT eT bT)) happ
  -- iff RHS: the three-guard nest
  have h1 := corr_orderedp_enc w h_orderedp h_no_consp h_no_cdr h_no_car
    h_no_lexorder bs e bT hb
  have h2 := all_rel_exec_corr w h_rel h_ar h_no_consp h_no_equal h_no_car
    h_no_cdr h_no_lexorder e (qSym "LTE") aT eT (symV "LTE") (enc as) ev
    (re_val_quote w e (symV "LTE")) ha hev
  rw [allRelExec_enc] at h2
  have h3 := all_rel_exec_corr w h_rel h_ar h_no_consp h_no_equal h_no_car
    h_no_cdr h_no_lexorder e (qSym "GTE") bT eT (symV "GTE") (enc bs) ev
    (re_val_quote w e (symV "GTE")) hb hev
  rw [allRelExec_enc] at h3
  have hR := conv_if3 w e _ _ _ (orderedpRec bs)
    (allRelL (symV "LTE") ev as) (allRelL (symV "GTE") ev bs) h1 h2 h3
  -- compose, pin, project
  have hIff := conv_builtin2 w e { name := "IFF" } _ _ _ _ _ (by decide)
    h_no_iff hL hR (callBuiltin_iff _ _)
  have hImp := conv_builtin2 w e { name := "IMPLIES" } _ _ _ _ _ (by decide)
    h_no_implies hAnte hIff (callBuiltin_implies _ _)
  have hIt := implies_t_of_ne_nil (replayed_pins_ne_nil (hreplayed e) hImp)
  have hp : Logic.toBool (boolEnc (orderedpRec as)) = true := by
    rw [hord]; rfl
  have hiff := bool_of_iff_truthy (truthy_of_implies_t hIt hp)
  simpa only [allRelL, relL_LTE, relL_GTE] using hiff

/-! ## The msort book: `merge2` / `evens` / `odds` / `msort` exec kit -/

abbrev merge2T (x y : SExpr) : SExpr := app2 "MERGE2" x y
abbrev evensT (x : SExpr) : SExpr := app1 "EVENS" x
abbrev oddsT (x : SExpr) : SExpr := app1 "ODDS" x
abbrev msortT (x : SExpr) : SExpr := app1 "MSORT" x

private def lS : Symbol := { package := "ACL2", name := "L" }
private def lT : SExpr := .atom (.symbol { name := "L" })

/-- `(defun merge2 (x y) …)`, macroexpanded. -/
def merge2Body : SExpr :=
  ifT (conspT xT)
    (ifT (conspT yT)
      (ifT (lexT (carT xT) (carT yT))
        (consT (carT xT) (merge2T (cdrT xT) yT))
        (consT (carT yT) (merge2T xT (cdrT yT))))
      xT)
    yT

/-- `(defun evens (l) …)`, macroexpanded. -/
def evensBody : SExpr :=
  ifT (conspT lT) (consT (carT lT) (evensT (cdrT (cdrT lT)))) qNil

/-- `(defun odds (l) …)` — `(EVENS (CDR L))`. -/
def oddsBody : SExpr := evensT (cdrT lT)

/-- `(defun msort (x) …)`, macroexpanded. -/
def msortBody : SExpr :=
  ifT (conspT xT)
    (ifT (conspT (cdrT xT))
      (merge2T (msortT (evensT xT)) (msortT (oddsT xT)))
      (consT (carT xT) qNil))
    qNil

private def merge2_sym : Symbol := { package := "ACL2", name := "MERGE2" }
private def evens_sym : Symbol := { package := "ACL2", name := "EVENS" }
private def odds_sym : Symbol := { package := "ACL2", name := "ODDS" }
private def msort_sym : Symbol := { package := "ACL2", name := "MSORT" }

private theorem odds_ns :
    (odds_sym.isNamed "QUOTE" = false ∧ odds_sym.isNamed "IF" = false ∧
     odds_sym.isNamed "LET" = false ∧
     odds_sym.isNamed "LET*" = false) := by decide
private theorem msort_ns :
    (msort_sym.isNamed "QUOTE" = false ∧ msort_sym.isNamed "IF" = false ∧
     msort_sym.isNamed "LET" = false ∧
     msort_sym.isNamed "LET*" = false) := by decide

private theorem bindArgs_l_l (v : SExpr) :
    (bindArgs [lS] [v]).get? lS = some v :=
  bindArgs_single_get_self lS v

/-- `merge2`'s body as a total Lean function — GENERATED (M2: the emitted
    pair-sum measure `(+ (ACL2-COUNT X) (ACL2-COUNT Y))`; per-site
    single-CDR one-side decreases; corr by Nat strong induction over the
    sum). -/
derive_exec% merge2Exec corr merge2_exec_corr for merge2_sym
  formals [xS, yS] body merge2Body measured 0 1

/-- The native merge: Lean's ordinary two-list merge by `lexorderB`. -/
def merge2L : List SExpr → List SExpr → List SExpr
  | [], ys => ys
  | x :: xs, [] => x :: xs
  | a :: xs, b :: ys =>
    bif lexorderB a b then a :: merge2L xs (b :: ys)
    else b :: merge2L (a :: xs) ys
termination_by xs ys => xs.length + ys.length

/-- Stage 2: `merge2Exec` on encoded lists computes `merge2L` —
    GENERATED (a two-list reading; the native's own `length`-measure
    recursion drives the induction while the exec recurses on the
    `consCount` pair-sum). -/
derive_sim% merge2Exec_enc for "MERGE2"
  vars (xs : list) (ys : list)
  exec [xs, ys]
  native (enc (merge2L xs ys))
  simp [merge2L, lexorder_eq_boolEnc]
  induct functional (merge2L xs ys)

/-- `evens`'s body as a total Lean function. -/
derive_exec% evensExec corr evens_exec_corr for evens_sym
  formals [lS] body evensBody measured 0

/-- The native evens: every other element, starting at the head. -/
def evensL : List SExpr → List SExpr
  | [] => []
  | a :: t => a :: evensL t.tail
termination_by l => l.length
decreasing_by
  cases t with
  | nil => simp
  | cons b t' => simp

/-- Stage 2: `evensExec` on an encoded list computes `evensL` —
    GENERATED (the T2 measure-change shape: the native recurses on
    `List.length`, the exec on `consCount`). -/
derive_sim% evensExec_enc for "EVENS"
  vars (xs : list)
  exec [xs]
  native (enc (evensL xs))
  simp [evensL]
  induct functional (evensL xs)

/-- `evensExec` never increases the count. -/
theorem evensExec_consCount_le (l : SExpr) :
    (evensExec l).consCount ≤ l.consCount := by
  fun_induction evensExec l with
  | case1 l hb ih =>
    cases l with
    | nil => simp [Logic.consp, Logic.toBool] at hb
    | atom _ => simp [Logic.consp, Logic.toBool] at hb
    | cons a d =>
      have hle : (Logic.cdr (Logic.cdr (SExpr.cons a d))).consCount
          ≤ d.consCount := by
        calc (Logic.cdr (Logic.cdr (SExpr.cons a d))).consCount
            = (Logic.cdr d).consCount := rfl
          _ ≤ d.consCount := consCount_cdr_le _
      simp only [Logic.cons, Logic.car, consCount_cons]
      omega
  | case2 l _ => simp

/-- `evensExec` strictly decreases the count on a two-or-more list. -/
theorem evensExec_consCount_lt {l : SExpr}
    (h1 : Logic.toBool (Logic.consp l) = true)
    (h2 : Logic.toBool (Logic.consp (Logic.cdr l)) = true) :
    (evensExec l).consCount < l.consCount := by
  cases l with
  | nil => simp [Logic.consp, Logic.toBool] at h1
  | atom _ => simp [Logic.consp, Logic.toBool] at h1
  | cons a d =>
    cases d with
    | nil => simp [Logic.cdr, Logic.consp, Logic.toBool] at h2
    | atom _ => simp [Logic.cdr, Logic.consp, Logic.toBool] at h2
    | cons b d' =>
      rw [evensExec.eq_def, ite_eq_left h1,
          show Logic.cdr (Logic.cdr (SExpr.cons a (SExpr.cons b d'))) = d'
            from rfl,
          show Logic.car (SExpr.cons a (SExpr.cons b d')) = a from rfl]
      have hle := evensExec_consCount_le d'
      simp only [Logic.cons, consCount_cons]
      omega

/-- `msort`'s body as a total Lean function. -/
def msortExec (x : SExpr) : SExpr :=
  if _h1 : Logic.toBool (Logic.consp x) = true then
    if _h2 : Logic.toBool (Logic.consp (Logic.cdr x)) = true then
      merge2Exec (msortExec (evensExec x))
        (msortExec (evensExec (Logic.cdr x)))
    else Logic.cons (Logic.car x) SExpr.nil
  else SExpr.nil
termination_by x.consCount
decreasing_by
  · exact evensExec_consCount_lt _h1 _h2
  · calc (evensExec (Logic.cdr x)).consCount
        ≤ (Logic.cdr x).consCount := evensExec_consCount_le _
      _ < x.consCount := consCount_cdr_lt_of_consp _h1

register_exec_kit% "MSORT" => msortExec arity 1

/-- Stage 1: an `msort` call converges to `msortExec`. -/
theorem msort_exec_corr (w : World)
    (h_m2 : w.defs.get? merge2_sym = some ([xS, yS], merge2Body))
    (h_evens : w.defs.get? evens_sym = some ([lS], evensBody))
    (h_odds : w.defs.get? odds_sym = some ([lS], oddsBody))
    (h_msort : w.defs.get? msort_sym = some ([xS], msortBody))
    (h_no_consp : w.defs.get? ({ name := "CONSP" } : Symbol) = none)
    (h_no_car : w.defs.get? ({ name := "CAR" } : Symbol) = none)
    (h_no_cdr : w.defs.get? ({ name := "CDR" } : Symbol) = none)
    (h_no_cons : w.defs.get? ({ name := "CONS" } : Symbol) = none)
    (h_no_lexorder : w.defs.get? ({ name := "LEXORDER" } : Symbol) = none) :
    ∀ (env : Env) (x xv : SExpr),
      ConvTo w env x xv → ConvTo w env (msortT x) (msortExec xv) := by
  have hbody : ∀ xv : SExpr,
      ConvTo w (bindArgs [xS] [xv]) msortBody (msortExec xv) := by
    refine consCount_strong_induction
      (fun xv => ConvTo w (bindArgs [xS] [xv]) msortBody (msortExec xv)) ?_
    intro xv ih
    have hxv := re_val_var_get w (bindArgs [xS] [xv]) { name := "X" } xv
      (bindArgs_single_get_self xS xv)
    have hconsp := conv_builtin1 w _ { name := "CONSP" } xT xv
      (Logic.consp xv) (by decide) h_no_consp hxv (callBuiltin_consp _)
    have hcar := conv_builtin1 w _ { name := "CAR" } xT xv
      (Logic.car xv) (by decide) h_no_car hxv (callBuiltin_car _)
    have hcdr := conv_builtin1 w _ { name := "CDR" } xT xv
      (Logic.cdr xv) (by decide) h_no_cdr hxv (callBuiltin_cdr _)
    have hconsp2 := conv_builtin1 w _ { name := "CONSP" } (cdrT xT)
      (Logic.cdr xv) (Logic.consp (Logic.cdr xv)) (by decide) h_no_consp
      hcdr (callBuiltin_consp _)
    -- the two-element-plus branch, conditional on BOTH consp verdicts
    have hbig : Logic.toBool (Logic.consp xv) = true →
        Logic.toBool (Logic.consp (Logic.cdr xv)) = true →
        ConvTo w (bindArgs [xS] [xv])
          (merge2T (msortT (evensT xT)) (msortT (oddsT xT)))
          (merge2Exec (msortExec (evensExec xv))
            (msortExec (evensExec (Logic.cdr xv)))) := by
      intro hb1 hb2
      have hevens := evens_exec_corr w h_evens h_no_consp h_no_car
        h_no_cdr h_no_cons _ xT xv hxv
      have hodds : ConvTo w (bindArgs [xS] [xv]) (oddsT xT)
          (evensExec (Logic.cdr xv)) := by
        refine conv_defn_1 w _ odds_sym xT xv lS oddsBody _
          odds_ns h_odds hxv ?_
        -- odds' body walk: (EVENS (CDR L)) at l ↦ xv
        have hl := re_val_var_get w (bindArgs [lS] [xv]) { name := "L" }
          xv (bindArgs_l_l xv)
        have hcdrl := conv_builtin1 w _ { name := "CDR" } lT xv
          (Logic.cdr xv) (by decide) h_no_cdr hl (callBuiltin_cdr _)
        exact evens_exec_corr w h_evens h_no_consp h_no_car h_no_cdr
          h_no_cons _ (cdrT lT) (Logic.cdr xv) hcdrl
      have hmsE := conv_defn_1 w _ msort_sym (evensT xT) (evensExec xv)
        xS msortBody _ msort_ns h_msort hevens
        (ih (evensExec xv) (evensExec_consCount_lt hb1 hb2))
      have hmsO := conv_defn_1 w _ msort_sym (oddsT xT)
        (evensExec (Logic.cdr xv)) xS msortBody _ msort_ns h_msort hodds
        (ih (evensExec (Logic.cdr xv))
          (lt_of_le_of_lt (evensExec_consCount_le _)
            (consCount_cdr_lt_of_consp hb1)))
      exact merge2_exec_corr w h_m2 h_no_consp h_no_car h_no_cdr h_no_cons
        h_no_lexorder _ (msortT (evensT xT)) (msortT (oddsT xT))
        (msortExec (evensExec xv)) (msortExec (evensExec (Logic.cdr xv)))
        hmsE hmsO
    have houter := conv_if_lift w (bindArgs [xS] [xv]) (conspT xT)
      (ifT (conspT (cdrT xT))
        (merge2T (msortT (evensT xT)) (msortT (oddsT xT)))
        (consT (carT xT) qNil))
      qNil (Logic.consp xv)
      (if Logic.toBool (Logic.consp (Logic.cdr xv)) = true then
        merge2Exec (msortExec (evensExec xv))
          (msortExec (evensExec (Logic.cdr xv)))
       else Logic.cons (Logic.car xv) SExpr.nil)
      SExpr.nil hconsp
      (fun hb1 =>
        conv_if_lift w _ (conspT (cdrT xT))
          (merge2T (msortT (evensT xT)) (msortT (oddsT xT)))
          (consT (carT xT) qNil) (Logic.consp (Logic.cdr xv))
          (merge2Exec (msortExec (evensExec xv))
            (msortExec (evensExec (Logic.cdr xv))))
          (Logic.cons (Logic.car xv) SExpr.nil) hconsp2
          (fun hb2 => hbig hb1 hb2)
          (fun _ =>
            conv_builtin2 w _ { name := "CONS" } (carT xT) qNil
              (Logic.car xv) SExpr.nil _ (by decide) h_no_cons hcar
              (re_val_quote w _ SExpr.nil) rfl))
      (fun _ => re_val_quote w _ SExpr.nil)
    rw [msortExec.eq_def]
    -- the exec's dite matches the walk's ite branch values
    simp only [dite_eq_ite] at *
    exact houter
  intro env x xv hx
  exact conv_defn_1 w env msort_sym x xv xS msortBody _
    msort_ns h_msort hx (hbody xv)

/-- The evens split halves the length (rounding up). -/
theorem evensL_length : ∀ l : List SExpr,
    (evensL l).length = (l.length + 1) / 2
  | [] => by simp [evensL]
  | [_] => by simp [evensL]
  | _ :: _ :: t => by
    have := evensL_length t
    simp only [evensL, List.tail_cons, List.length_cons, this]
    omega
termination_by l => l.length

/-- The native merge sort. -/
def msortL (xs : List SExpr) : List SExpr :=
  match xs with
  | [] => []
  | [a] => [a]
  | a :: b :: t =>
    merge2L (msortL (evensL (a :: b :: t))) (msortL (evensL (b :: t)))
termination_by xs.length
decreasing_by
  · rw [evensL_length]; simp; omega
  · rw [evensL_length]; simp; omega

/-- Stage 2: `msortExec` on an encoded list computes `msortL` —
    GENERATED (the exec is hand-written, an M3 measure beyond
    `derive_exec%`, but its ISO is on the template: the EVENS/MERGE2
    callee isos resolve through the kit registry). -/
derive_sim% msortExec_enc for "MSORT"
  vars (xs : list)
  exec [xs]
  native (enc (msortL xs))
  simp [msortL]
  induct functional (msortL xs)

/-! ## The msort dischargers -/

/- `dis_merge2_total` and `dis_msort_total` — DELETED 2026-08-14 (T1+2
   sprint phase 2, the R3 unified measure/arity table). They carried
   `total:MERGE2` / `total:MSORT` as FORBIDDEN-DEBT because
   `proveTotality`'s admission gate accepted exactly ONE measure shape,
   `(ACL2-COUNT <single measured formal>)` — the overspecialization
   audit's F6 — while MERGE2's emitted justification is
   `:MEASURE (BINARY-+ (ACL2-COUNT X) (ACL2-COUNT Y)) :MEASURED (Y X)`
   (two measured formals) and MSORT's decrease runs through EVENS/ODDS,
   whose applications the gate's liftability check rejected before the
   walk that already understood them could run. With the unified table
   (`Replay/MeasureTable.lean`) the sum ROW is assemblable
   (`totality_2_rec_sum_mu`, `Replay/Lemmas/TotalityArity.lean`) and the
   opaque measured actual is bound by ∃-elimination over its own
   convergence walk, so BOTH totalities arrive BY REPLAY of the emitted
   admission data (the emitted decrease clauses + the branch facts —
   the ratified carve-out extension, nothing ACL2 did not emit).
   Retired by DELETION + consumer rewiring, never by a Lean re-proof
   (the thin-Lean rule); every consumer simply drops the argument. -/

/-! The `tp:EVENS` discharger is RETIRED (TP-replay arc increment 2,
2026-08-13). `dis_evens_tp` is GONE: `(TRUE-LISTP (EVENS L))` now
arrives from the driver's TP prover, off EVENS's own emitted
`:TYPE-PRESCRIPTION` corollary + `:LEAVES` (the `CONS` leaf verdicted
`1024` and the `'NIL` leaf verdicted `128` — both inside
`*ts-true-list*` = `1152`). -/

/-! ## The msort row assemblies -/

/-- `(EQUAL (HOW-MANY E (MERGE2 X Y))
            (BINARY-+ (HOW-MANY E X) (HOW-MANY E Y)))`. -/
def how_many_merge2Formula : SExpr :=
  equalT (howManyT eT (merge2T xT yT))
    (plusT (howManyT eT xT) (howManyT eT yT))

/-- HOW-MANY-MERGE2, natively: merging adds multiplicities. -/
theorem how_many_merge2_native_of_replayed (w : World)
    (h_hm : w.defs.get? how_many_sym = some ([eS, xS], howManyBody))
    (h_m2 : w.defs.get? merge2_sym = some ([xS, yS], merge2Body))
    (h_no_consp : w.defs.get? ({ name := "CONSP" } : Symbol) = none)
    (h_no_equal : w.defs.get? ({ name := "EQUAL" } : Symbol) = none)
    (h_no_car : w.defs.get? ({ name := "CAR" } : Symbol) = none)
    (h_no_cdr : w.defs.get? ({ name := "CDR" } : Symbol) = none)
    (h_no_cons : w.defs.get? ({ name := "CONS" } : Symbol) = none)
    (h_no_lexorder : w.defs.get? ({ name := "LEXORDER" } : Symbol) = none)
    (h_no_plus : w.defs.get? ({ name := "BINARY-+" } : Symbol) = none)
    (hreplayed : ∀ env : Env, ∃ N, ∀ f, f ≥ N → ∃ v,
      evalOpt f w env how_many_merge2Formula = some v ∧ v ≠ SExpr.nil)
    (ev : SExpr) (xs ys : List SExpr) :
    howManyL ev (merge2L xs ys) = howManyL ev xs + howManyL ev ys := by
  let e : Env := ((({} : Env).insert yS (enc ys)).insert xS
    (enc xs)).insert eS ev
  have he : ∃ N, ∀ f ≥ N, evalOpt f w e eT = some ev :=
    re_val_var_get w e { name := "E" } ev (by
      show e.get? eS = some ev
      rw [show e = ((({} : Env).insert yS (enc ys)).insert xS
            (enc xs)).insert eS ev from rfl,
          Env.get?_insert, ite_eq_left (by decide)])
  have hx : ∃ N, ∀ f ≥ N, evalOpt f w e xT = some (enc xs) :=
    re_val_var_get w e { name := "X" } (enc xs) (by
      show e.get? xS = some (enc xs)
      rw [show e = ((({} : Env).insert yS (enc ys)).insert xS
            (enc xs)).insert eS ev from rfl,
          Env.get?_insert, ite_eq_right (by decide), Env.get?_insert,
          ite_eq_left (by decide)])
  have hy : ∃ N, ∀ f ≥ N, evalOpt f w e yT = some (enc ys) :=
    re_val_var_get w e { name := "Y" } (enc ys) (by
      show e.get? yS = some (enc ys)
      rw [show e = ((({} : Env).insert yS (enc ys)).insert xS
            (enc xs)).insert eS ev from rfl,
          Env.get?_insert, ite_eq_right (by decide), Env.get?_insert,
          ite_eq_right (by decide), Env.get?_insert, ite_eq_left (by decide)])
  have hm2 := merge2_exec_corr w h_m2 h_no_consp h_no_car h_no_cdr
    h_no_cons h_no_lexorder e xT yT (enc xs) (enc ys) hx hy
  rw [merge2Exec_enc] at hm2
  have hL := how_many_exec_corr w h_hm h_no_consp h_no_equal h_no_car
    h_no_cdr h_no_plus e eT (merge2T xT yT) ev (enc (merge2L xs ys)) he hm2
  rw [howManyExec_enc] at hL
  have hcx := how_many_exec_corr w h_hm h_no_consp h_no_equal h_no_car
    h_no_cdr h_no_plus e eT xT ev (enc xs) he hx
  rw [howManyExec_enc] at hcx
  have hcy := how_many_exec_corr w h_hm h_no_consp h_no_equal h_no_car
    h_no_cdr h_no_plus e eT yT ev (enc ys) he hy
  rw [howManyExec_enc] at hcy
  have hR := conv_plusT w e _ _ _ _ h_no_plus hcx hcy
  rw [logic_plus_int] at hR
  have hnat := native_of_replayed_equal w e intRep _ _
    (howManyL ev (merge2L xs ys) : Int)
    ((howManyL ev xs : Int) + (howManyL ev ys : Int)) h_no_equal hL hR
    (hreplayed e)
  omega

/-- `(IMPLIES (CONSP X)
       (EQUAL (BINARY-+ (HOW-MANY E (EVENS X)) (HOW-MANY E (EVENS (CDR X))))
              (HOW-MANY E X)))`. -/
def how_many_evens_and_oddsFormula : SExpr :=
  impliesT (conspT xT)
    (equalT
      (plusT (howManyT eT (evensT xT)) (howManyT eT (evensT (cdrT xT))))
      (howManyT eT xT))

/-- HOW-MANY-EVENS-AND-ODDS, natively (at the cons instance, where the
    hypothesis has content): the evens/odds split partitions every
    element's multiplicity. -/
theorem how_many_evens_and_odds_native_of_replayed (w : World)
    (h_hm : w.defs.get? how_many_sym = some ([eS, xS], howManyBody))
    (h_evens : w.defs.get? evens_sym = some ([lS], evensBody))
    (h_no_consp : w.defs.get? ({ name := "CONSP" } : Symbol) = none)
    (h_no_equal : w.defs.get? ({ name := "EQUAL" } : Symbol) = none)
    (h_no_car : w.defs.get? ({ name := "CAR" } : Symbol) = none)
    (h_no_cdr : w.defs.get? ({ name := "CDR" } : Symbol) = none)
    (h_no_cons : w.defs.get? ({ name := "CONS" } : Symbol) = none)
    (h_no_plus : w.defs.get? ({ name := "BINARY-+" } : Symbol) = none)
    (h_no_implies : w.defs.get? ({ name := "IMPLIES" } : Symbol) = none)
    (hreplayed : ∀ env : Env, ∃ N, ∀ f, f ≥ N → ∃ v,
      evalOpt f w env how_many_evens_and_oddsFormula = some v ∧
      v ≠ SExpr.nil)
    (ev a : SExpr) (t : List SExpr) :
    howManyL ev (evensL (a :: t)) + howManyL ev (evensL t)
      = howManyL ev (a :: t) := by
  let e : Env := (({} : Env).insert eS ev).insert xS (enc (a :: t))
  have hx : ∃ N, ∀ f ≥ N, evalOpt f w e xT = some (enc (a :: t)) :=
    re_val_var_get w e { name := "X" } (enc (a :: t)) (by
      show e.get? xS = some (enc (a :: t))
      rw [show e = (({} : Env).insert eS ev).insert xS (enc (a :: t))
            from rfl,
          Env.get?_insert, ite_eq_left (by decide)])
  have he : ∃ N, ∀ f ≥ N, evalOpt f w e eT = some ev :=
    re_val_var_get w e { name := "E" } ev (by
      show e.get? eS = some ev
      rw [show e = (({} : Env).insert eS ev).insert xS (enc (a :: t))
            from rfl,
          Env.get?_insert, ite_eq_right (by decide), Env.get?_insert,
          ite_eq_left (by decide)])
  have hconsp : ∃ N, ∀ f ≥ N, evalOpt f w e (conspT xT) = some SExpr.t := by
    have h0 := conv_builtin1 w e { name := "CONSP" } xT (enc (a :: t))
      (Logic.consp (enc (a :: t))) (by decide) h_no_consp hx
      (callBuiltin_consp _)
    simpa [enc, Logic.consp, app1, app2] using h0
  have hcdr : ∃ N, ∀ f ≥ N, evalOpt f w e (cdrT xT) = some (enc t) := by
    have h0 := conv_builtin1 w e { name := "CDR" } xT (enc (a :: t))
      (Logic.cdr (enc (a :: t))) (by decide) h_no_cdr hx (callBuiltin_cdr _)
    simpa [enc, Logic.cdr, app1, app2] using h0
  have hev1 := evens_exec_corr w h_evens h_no_consp h_no_car h_no_cdr
    h_no_cons e xT (enc (a :: t)) hx
  rw [evensExec_enc] at hev1
  have hev2 := evens_exec_corr w h_evens h_no_consp h_no_car h_no_cdr
    h_no_cons e (cdrT xT) (enc t) hcdr
  rw [evensExec_enc] at hev2
  have hc1 := how_many_exec_corr w h_hm h_no_consp h_no_equal h_no_car
    h_no_cdr h_no_plus e eT (evensT xT) ev (enc (evensL (a :: t))) he hev1
  rw [howManyExec_enc] at hc1
  have hc2 := how_many_exec_corr w h_hm h_no_consp h_no_equal h_no_car
    h_no_cdr h_no_plus e eT (evensT (cdrT xT)) ev (enc (evensL t)) he hev2
  rw [howManyExec_enc] at hc2
  have hplus := conv_plusT w e _ _ _ _ h_no_plus hc1 hc2
  rw [logic_plus_int] at hplus
  have hcx := how_many_exec_corr w h_hm h_no_consp h_no_equal h_no_car
    h_no_cdr h_no_plus e eT xT ev (enc (a :: t)) he hx
  rw [howManyExec_enc] at hcx
  have hEq := conv_builtin2 w e { name := "EQUAL" } _ _ _ _ _ (by decide)
    h_no_equal hplus hcx (callBuiltin_equal _ _)
  have hImp := conv_builtin2 w e { name := "IMPLIES" } _ _ _ _ _ (by decide)
    h_no_implies hconsp hEq (callBuiltin_implies _ _)
  have hIt := implies_t_of_ne_nil (replayed_pins_ne_nil (hreplayed e) hImp)
  have hconc := eq_of_equal_truthy (truthy_of_implies_t hIt rfl)
  have := int_atom_inj hconc
  omega

/-- `(ORDEREDP (MSORT X))`. -/
def orderedp_msortFormula : SExpr := orderedpT (msortT xT)

/-- ORDEREDP-MSORT, natively: MERGE SORT ALWAYS SORTS. -/
theorem orderedp_msort_native_of_replayed (w : World)
    (h_orderedp : w.defs.get? { package := "ACL2", name := "ORDEREDP" }
      = some ([{ package := "ACL2", name := "X" }],
              chain2Body "LEXORDER" "ORDEREDP"))
    (h_m2 : w.defs.get? merge2_sym = some ([xS, yS], merge2Body))
    (h_evens : w.defs.get? evens_sym = some ([lS], evensBody))
    (h_odds : w.defs.get? odds_sym = some ([lS], oddsBody))
    (h_msort : w.defs.get? msort_sym = some ([xS], msortBody))
    (h_no_consp : w.defs.get? ({ name := "CONSP" } : Symbol) = none)
    (h_no_car : w.defs.get? ({ name := "CAR" } : Symbol) = none)
    (h_no_cdr : w.defs.get? ({ name := "CDR" } : Symbol) = none)
    (h_no_cons : w.defs.get? ({ name := "CONS" } : Symbol) = none)
    (h_no_lexorder : w.defs.get? ({ name := "LEXORDER" } : Symbol) = none)
    (hreplayed : ∀ env : Env, ∃ N, ∀ f, f ≥ N → ∃ v,
      evalOpt f w env orderedp_msortFormula = some v ∧ v ≠ SExpr.nil)
    (xs : List SExpr) :
    orderedpRec (msortL xs) = true := by
  let e : Env := ({} : Env).insert xS (enc xs)
  have hx : ∃ N, ∀ f ≥ N, evalOpt f w e xT = some (enc xs) :=
    re_val_var_get w e { name := "X" } (enc xs) (by
      show e.get? xS = some (enc xs)
      rw [show e = ({} : Env).insert xS (enc xs) from rfl,
          Env.get?_insert, ite_eq_left (by decide)])
  have hms := msort_exec_corr w h_m2 h_evens h_odds h_msort h_no_consp
    h_no_car h_no_cdr h_no_cons h_no_lexorder e xT (enc xs) hx
  rw [msortExec_enc] at hms
  have hord := corr_orderedp_enc w h_orderedp h_no_consp h_no_cdr h_no_car
    h_no_lexorder (msortL xs) e (msortT xT) hms
  exact bool_true_of_cond_truthy (toBool_true_of_ne_nil
    (replayed_pins_ne_nil (hreplayed e) hord))

/-- `(EQUAL (HOW-MANY E (MSORT X)) (HOW-MANY E X))`. -/
def how_many_msortFormula : SExpr :=
  equalT (howManyT eT (msortT xT)) (howManyT eT xT)

/-- HOW-MANY-MSORT, natively: MERGE SORT PRESERVES MULTIPLICITY. -/
theorem how_many_msort_native_of_replayed (w : World)
    (h_hm : w.defs.get? how_many_sym = some ([eS, xS], howManyBody))
    (h_m2 : w.defs.get? merge2_sym = some ([xS, yS], merge2Body))
    (h_evens : w.defs.get? evens_sym = some ([lS], evensBody))
    (h_odds : w.defs.get? odds_sym = some ([lS], oddsBody))
    (h_msort : w.defs.get? msort_sym = some ([xS], msortBody))
    (h_no_consp : w.defs.get? ({ name := "CONSP" } : Symbol) = none)
    (h_no_equal : w.defs.get? ({ name := "EQUAL" } : Symbol) = none)
    (h_no_car : w.defs.get? ({ name := "CAR" } : Symbol) = none)
    (h_no_cdr : w.defs.get? ({ name := "CDR" } : Symbol) = none)
    (h_no_cons : w.defs.get? ({ name := "CONS" } : Symbol) = none)
    (h_no_lexorder : w.defs.get? ({ name := "LEXORDER" } : Symbol) = none)
    (h_no_plus : w.defs.get? ({ name := "BINARY-+" } : Symbol) = none)
    (hreplayed : ∀ env : Env, ∃ N, ∀ f, f ≥ N → ∃ v,
      evalOpt f w env how_many_msortFormula = some v ∧ v ≠ SExpr.nil)
    (ev : SExpr) (xs : List SExpr) :
    howManyL ev (msortL xs) = howManyL ev xs := by
  let e : Env := (({} : Env).insert xS (enc xs)).insert eS ev
  have he : ∃ N, ∀ f ≥ N, evalOpt f w e eT = some ev :=
    re_val_var_get w e { name := "E" } ev (by
      show e.get? eS = some ev
      rw [show e = (({} : Env).insert xS (enc xs)).insert eS ev from rfl,
          Env.get?_insert, ite_eq_left (by decide)])
  have hx : ∃ N, ∀ f ≥ N, evalOpt f w e xT = some (enc xs) :=
    re_val_var_get w e { name := "X" } (enc xs) (by
      show e.get? xS = some (enc xs)
      rw [show e = (({} : Env).insert xS (enc xs)).insert eS ev from rfl,
          Env.get?_insert, ite_eq_right (by decide), Env.get?_insert,
          ite_eq_left (by decide)])
  have hms := msort_exec_corr w h_m2 h_evens h_odds h_msort h_no_consp
    h_no_car h_no_cdr h_no_cons h_no_lexorder e xT (enc xs) hx
  rw [msortExec_enc] at hms
  have hL := how_many_exec_corr w h_hm h_no_consp h_no_equal h_no_car
    h_no_cdr h_no_plus e eT (msortT xT) ev (enc (msortL xs)) he hms
  rw [howManyExec_enc] at hL
  have hR := how_many_exec_corr w h_hm h_no_consp h_no_equal h_no_car
    h_no_cdr h_no_plus e eT xT ev (enc xs) he hx
  rw [howManyExec_enc] at hR
  have hnat := native_of_replayed_equal w e intRep _ _
    (howManyL ev (msortL xs) : Int) ((howManyL ev xs : Int)) h_no_equal hL hR
    (hreplayed e)
  omega

/-! ## The ordinal kit (`total:O<`) — DELETED.

(`oFinpT`/`oFirstExptT`/`oFirstCoeffT`/`oRstT`/`oLtT`, their bodies and
syms, `oFinpExec`/`oFirstExptExec`/`oFirstCoeffExec`/`oLtExec`, and
`o_finp_exec_corr` / `o_fe_exec_corr` / `o_fc_exec_corr` /
`o_lt_exec_corr` — DELETED: audit-driven DEAD-CODE DELETION (A4 #8,
ruled 2026-08-16) — orphaned by P3b, which retired `total:O<` /
`total:O-P` to the driver's admission prover over ACL2's own emitted
ground-zero `:TERMINATION-CLAUSES` (the ordinal registry row in
`Replay/OrdinalSim`) and deleted `dis_o_lt_total` — see its own record
immediately below — leaving the kit with zero use sites. NOT
industrialization: these were waypoint-layer HAND proofs, so the
waypoint-metrics hand-line count moves here as a DELETION.) -/

-- (`dis_o_lt_total` DELETED — T1+2 sprint P3b, 2026-08-15: `total:O<`
-- and `total:O-P` are now PROVED by the driver's admission prover from
-- ACL2's own emitted ground-zero `:TERMINATION-CLAUSES` (the ordinal
-- registry row in `Replay/OrdinalSim`, the `O-FINP` recognizer duality,
-- and the world-read EQUAL-alias normalization of the recomputed
-- rulers), so the hypotheses left every consumer telescope and the
-- named premise has no use site. Deletion+rewiring precedent:
-- `dis_pce_total`, 2026-08-13.)

/-! ## The `acl2-count` kit — DELETED.

(`integerAbsT`/`lengthT`/`acl2CountT`, their bodies and syms,
`integerAbsExec`/`lengthExec`/`acl2CountExec`, and
`integer_abs_exec_corr` / `length_exec_corr` / `acl2_count_exec_corr`
— DELETED: audit-driven DEAD-CODE DELETION (A4 #8, ruled 2026-08-16)
— orphaned by phase 1 of the T1+2 sprint (the D-A ts-algebra consumer,
2026-08-14), which retired `dis_acl2_count_tp` — see its own record
immediately below — leaving the kit with zero use sites. NOT
industrialization: these were waypoint-layer HAND proofs, so the
waypoint-metrics hand-line count moves here as a DELETION.) -/

/- `dis_acl2_count_tp` — DELETED 2026-08-14 (T1+2 sprint phase 1, the
   D-A consumer). It carried `tp:ACL2-COUNT` as FORBIDDEN-DEBT because
   the TP walk could not cross ACL2-COUNT's non-world return-path
   primitives (`(UNARY-- X)` inside INTEGER-ABS, `(DENOMINATOR X)`, and
   `LEN` inside LENGTH), for which ACL2 stores no type-prescription rule
   at all. With the R2 fork batch's context-refined `:LEAVES` (each
   leaf's governing tests + ACL2's derived TYPE-ALIST) and its per-leaf
   SUBTERM VERDICTS, ACL2's own type-set derivation is emitted, and the
   ts-algebra (`Replay/Lemmas/TsAlgebra.lean`) supplies the proved
   model-side implications — so the corollary arrives BY REPLAY of the
   emitted data. Retired by DELETION + consumer rewiring, never by a
   Lean re-proof (the thin-Lean rule); every consumer simply drops the
   argument. -/

/-! ## The `qsort` exec kit -/

abbrev qsortT (x : SExpr) : SExpr := app1 "QSORT" x

/-- `(defun qsort (x) …)`, macroexpanded. -/
def qsortBody : SExpr :=
  ifT (conspT xT)
    (ifT (conspT (cdrT xT))
      (appendT
        (qsortT (filterT (qSym "LT") (cdrT xT) (carT xT)))
        (consT (carT xT)
          (qsortT (filterT (qSym "GTE") (cdrT xT) (carT xT)))))
      (consT (carT xT) qNil))
    qNil

private def qsort_sym : Symbol := { package := "ACL2", name := "QSORT" }

private theorem qsort_ns :
    (qsort_sym.isNamed "QUOTE" = false ∧ qsort_sym.isNamed "IF" = false ∧
     qsort_sym.isNamed "LET" = false ∧
     qsort_sym.isNamed "LET*" = false) := by decide

/-- `filterExec` never increases the count. -/
theorem filterExec_consCount_le (fv x ev : SExpr) :
    (filterExec fv x ev).consCount ≤ x.consCount := by
  fun_induction filterExec fv x ev with
  | case1 x hc _ ih =>
    cases x with
    | nil => simp [Logic.consp, Logic.toBool] at hc
    | atom _ => simp [Logic.consp, Logic.toBool] at hc
    | cons a d =>
      rw [show Logic.cdr (SExpr.cons a d) = d from rfl] at ih
      simp only [Logic.cons, Logic.car, Logic.cdr, consCount_cons]
      omega
  | case2 x hc _ ih =>
    exact le_trans ih (consCount_cdr_le _)
  | case3 x _ => simp

def qsortExec (x : SExpr) : SExpr :=
  if _h1 : Logic.toBool (Logic.consp x) = true then
    if Logic.toBool (Logic.consp (Logic.cdr x)) = true then
      appendExec
        (qsortExec (filterExec (symV "LT") (Logic.cdr x) (Logic.car x)))
        (Logic.cons (Logic.car x)
          (qsortExec (filterExec (symV "GTE") (Logic.cdr x) (Logic.car x))))
    else Logic.cons (Logic.car x) SExpr.nil
  else SExpr.nil
termination_by x.consCount
decreasing_by
  · exact lt_of_le_of_lt (filterExec_consCount_le _ _ _)
      (consCount_cdr_lt_of_consp _h1)
  · exact lt_of_le_of_lt (filterExec_consCount_le _ _ _)
      (consCount_cdr_lt_of_consp _h1)

register_exec_kit% "QSORT" => qsortExec arity 1

/-- Stage 1: a `qsort` call converges to `qsortExec`. -/
theorem qsort_exec_corr (w : World)
    (h_qs : w.defs.get? qsort_sym = some ([xS], qsortBody))
    (h_rel : w.defs.get? rel_sym = some ([fnS, iS, jS], relBody))
    (h_filter : w.defs.get? filter_sym = some ([fnS, xS, eS], filterBody))
    (h_app : w.defs.get? append_sym
      = some ([{ package := "ACL2", name := "X" },
               { package := "ACL2", name := "Y" }],
              appendBody "BINARY-APPEND"))
    (h_no_consp : w.defs.get? ({ name := "CONSP" } : Symbol) = none)
    (h_no_equal : w.defs.get? ({ name := "EQUAL" } : Symbol) = none)
    (h_no_car : w.defs.get? ({ name := "CAR" } : Symbol) = none)
    (h_no_cdr : w.defs.get? ({ name := "CDR" } : Symbol) = none)
    (h_no_cons : w.defs.get? ({ name := "CONS" } : Symbol) = none)
    (h_no_lexorder : w.defs.get? ({ name := "LEXORDER" } : Symbol) = none) :
    ∀ (env : Env) (x xv : SExpr),
      ConvTo w env x xv → ConvTo w env (qsortT x) (qsortExec xv) := by
  have hbody : ∀ xv : SExpr,
      ConvTo w (bindArgs [xS] [xv]) qsortBody (qsortExec xv) := by
    refine consCount_strong_induction
      (fun xv => ConvTo w (bindArgs [xS] [xv]) qsortBody (qsortExec xv)) ?_
    intro xv ih
    have hxv := re_val_var_get w (bindArgs [xS] [xv]) { name := "X" } xv
      (bindArgs_single_get_self xS xv)
    have hconsp := conv_builtin1 w _ { name := "CONSP" } xT xv
      (Logic.consp xv) (by decide) h_no_consp hxv (callBuiltin_consp _)
    have hcar := conv_builtin1 w _ { name := "CAR" } xT xv
      (Logic.car xv) (by decide) h_no_car hxv (callBuiltin_car _)
    have hcdr := conv_builtin1 w _ { name := "CDR" } xT xv
      (Logic.cdr xv) (by decide) h_no_cdr hxv (callBuiltin_cdr _)
    have hconsp2 := conv_builtin1 w _ { name := "CONSP" } (cdrT xT)
      (Logic.cdr xv) (Logic.consp (Logic.cdr xv)) (by decide) h_no_consp
      hcdr (callBuiltin_consp _)
    have hfilLT := filter_exec_corr w h_rel h_filter h_no_consp h_no_equal
      h_no_car h_no_cdr h_no_cons h_no_lexorder _ (qSym "LT") (cdrT xT)
      (carT xT) (symV "LT") (Logic.cdr xv) (Logic.car xv)
      (re_val_quote w _ (symV "LT")) hcdr hcar
    have hfilGTE := filter_exec_corr w h_rel h_filter h_no_consp h_no_equal
      h_no_car h_no_cdr h_no_cons h_no_lexorder _ (qSym "GTE") (cdrT xT)
      (carT xT) (symV "GTE") (Logic.cdr xv) (Logic.car xv)
      (re_val_quote w _ (symV "GTE")) hcdr hcar
    have hbig : Logic.toBool (Logic.consp xv) = true →
        ConvTo w (bindArgs [xS] [xv])
          (appendT
            (qsortT (filterT (qSym "LT") (cdrT xT) (carT xT)))
            (consT (carT xT)
              (qsortT (filterT (qSym "GTE") (cdrT xT) (carT xT)))))
          (appendExec
            (qsortExec (filterExec (symV "LT") (Logic.cdr xv)
              (Logic.car xv)))
            (Logic.cons (Logic.car xv)
              (qsortExec (filterExec (symV "GTE") (Logic.cdr xv)
                (Logic.car xv))))) := by
      intro hb1
      have hlt : (filterExec (symV "LT") (Logic.cdr xv)
          (Logic.car xv)).consCount < xv.consCount :=
        lt_of_le_of_lt (filterExec_consCount_le _ _ _)
          (consCount_cdr_lt_of_consp hb1)
      have hgte : (filterExec (symV "GTE") (Logic.cdr xv)
          (Logic.car xv)).consCount < xv.consCount :=
        lt_of_le_of_lt (filterExec_consCount_le _ _ _)
          (consCount_cdr_lt_of_consp hb1)
      have hqsLT := conv_defn_1 w _ qsort_sym
        (filterT (qSym "LT") (cdrT xT) (carT xT))
        (filterExec (symV "LT") (Logic.cdr xv) (Logic.car xv))
        xS qsortBody _ qsort_ns h_qs hfilLT
        (ih _ hlt)
      have hqsGTE := conv_defn_1 w _ qsort_sym
        (filterT (qSym "GTE") (cdrT xT) (carT xT))
        (filterExec (symV "GTE") (Logic.cdr xv) (Logic.car xv))
        xS qsortBody _ qsort_ns h_qs hfilGTE
        (ih _ hgte)
      have hcons2 := conv_builtin2 w _ { name := "CONS" } (carT xT)
        (qsortT (filterT (qSym "GTE") (cdrT xT) (carT xT)))
        (Logic.car xv) _ _ (by decide) h_no_cons hcar hqsGTE rfl
      exact append_exec_corr w h_app h_no_consp h_no_car h_no_cdr
        h_no_cons _ _ _ _ _ hqsLT hcons2
    have houter := conv_if_lift w (bindArgs [xS] [xv]) (conspT xT)
      (ifT (conspT (cdrT xT))
        (appendT
          (qsortT (filterT (qSym "LT") (cdrT xT) (carT xT)))
          (consT (carT xT)
            (qsortT (filterT (qSym "GTE") (cdrT xT) (carT xT)))))
        (consT (carT xT) qNil))
      qNil (Logic.consp xv)
      (if Logic.toBool (Logic.consp (Logic.cdr xv)) = true then
        appendExec
          (qsortExec (filterExec (symV "LT") (Logic.cdr xv) (Logic.car xv)))
          (Logic.cons (Logic.car xv)
            (qsortExec (filterExec (symV "GTE") (Logic.cdr xv)
              (Logic.car xv))))
       else Logic.cons (Logic.car xv) SExpr.nil)
      SExpr.nil hconsp
      (fun hb1 =>
        conv_if_lift w _ (conspT (cdrT xT)) _ (consT (carT xT) qNil)
          (Logic.consp (Logic.cdr xv))
          (appendExec
            (qsortExec (filterExec (symV "LT") (Logic.cdr xv)
              (Logic.car xv)))
            (Logic.cons (Logic.car xv)
              (qsortExec (filterExec (symV "GTE") (Logic.cdr xv)
                (Logic.car xv)))))
          (Logic.cons (Logic.car xv) SExpr.nil) hconsp2
          (fun _ => hbig hb1)
          (fun _ =>
            conv_builtin2 w _ { name := "CONS" } (carT xT) qNil
              (Logic.car xv) SExpr.nil _ (by decide) h_no_cons hcar
              (re_val_quote w _ SExpr.nil) rfl))
      (fun _ => re_val_quote w _ SExpr.nil)
    rw [qsortExec.eq_def]
    simp only [dite_eq_ite]
    exact houter
  intro env x xv hx
  exact conv_defn_1 w env qsort_sym x xv xS qsortBody _
    qsort_ns h_qs hx (hbody xv)

/-- Pure append on encodings (the world-free twin of `corr_append_enc`)
    — GENERATED. -/
derive_sim% appendExec_enc for "BINARY-APPEND"
  vars (xs : list) (ys : list)
  exec [xs, ys]
  native (enc (xs ++ ys))
  simp []
  induct structural xs

/-- The native quicksort. -/
def qsortL (xs : List SExpr) : List SExpr :=
  match xs with
  | [] => []
  | [a] => [a]
  | a :: b :: t =>
    qsortL ((b :: t).filter (fun c => relL (symV "LT") c a))
      ++ a :: qsortL ((b :: t).filter (fun c => relL (symV "GTE") c a))
termination_by xs.length
decreasing_by
  · exact Nat.lt_succ_of_le (List.length_filter_le _ _)
  · exact Nat.lt_succ_of_le (List.length_filter_le _ _)

/-- Stage 2: `qsortExec` on an encoded list computes `qsortL` —
    GENERATED (hand exec, M3 measure; the FILTER/BINARY-APPEND callee
    isos resolve through the kit registry). -/
derive_sim% qsortExec_enc for "QSORT"
  vars (xs : list)
  exec [xs]
  native (enc (qsortL xs))
  simp [qsortL, filterL]
  induct functional (qsortL xs)

/-! ## HOW-MANY-QSORT -/

/-- `(EQUAL (HOW-MANY E (QSORT X)) (HOW-MANY E X))`. -/
def how_many_qsortFormula : SExpr :=
  equalT (howManyT eT (qsortT xT)) (howManyT eT xT)

/-- HOW-MANY-QSORT, natively: QUICKSORT PRESERVES MULTIPLICITY. -/
theorem how_many_qsort_native_of_replayed (w : World)
    (h_hm : w.defs.get? how_many_sym = some ([eS, xS], howManyBody))
    (h_qs : w.defs.get? qsort_sym = some ([xS], qsortBody))
    (h_rel : w.defs.get? rel_sym = some ([fnS, iS, jS], relBody))
    (h_filter : w.defs.get? filter_sym = some ([fnS, xS, eS], filterBody))
    (h_app : w.defs.get? append_sym
      = some ([{ package := "ACL2", name := "X" },
               { package := "ACL2", name := "Y" }],
              appendBody "BINARY-APPEND"))
    (h_no_consp : w.defs.get? ({ name := "CONSP" } : Symbol) = none)
    (h_no_equal : w.defs.get? ({ name := "EQUAL" } : Symbol) = none)
    (h_no_car : w.defs.get? ({ name := "CAR" } : Symbol) = none)
    (h_no_cdr : w.defs.get? ({ name := "CDR" } : Symbol) = none)
    (h_no_cons : w.defs.get? ({ name := "CONS" } : Symbol) = none)
    (h_no_lexorder : w.defs.get? ({ name := "LEXORDER" } : Symbol) = none)
    (h_no_plus : w.defs.get? ({ name := "BINARY-+" } : Symbol) = none)
    (hreplayed : ∀ env : Env, ∃ N, ∀ f, f ≥ N → ∃ v,
      evalOpt f w env how_many_qsortFormula = some v ∧ v ≠ SExpr.nil)
    (ev : SExpr) (xs : List SExpr) :
    howManyL ev (qsortL xs) = howManyL ev xs := by
  let e : Env := (({} : Env).insert xS (enc xs)).insert eS ev
  have he : ∃ N, ∀ f ≥ N, evalOpt f w e eT = some ev :=
    re_val_var_get w e { name := "E" } ev (by
      show e.get? eS = some ev
      rw [show e = (({} : Env).insert xS (enc xs)).insert eS ev from rfl,
          Env.get?_insert, ite_eq_left (by decide)])
  have hx : ∃ N, ∀ f ≥ N, evalOpt f w e xT = some (enc xs) :=
    re_val_var_get w e { name := "X" } (enc xs) (by
      show e.get? xS = some (enc xs)
      rw [show e = (({} : Env).insert xS (enc xs)).insert eS ev from rfl,
          Env.get?_insert, ite_eq_right (by decide), Env.get?_insert,
          ite_eq_left (by decide)])
  have hqs := qsort_exec_corr w h_qs h_rel h_filter h_app h_no_consp
    h_no_equal h_no_car h_no_cdr h_no_cons h_no_lexorder e xT (enc xs) hx
  rw [qsortExec_enc] at hqs
  have hL := how_many_exec_corr w h_hm h_no_consp h_no_equal h_no_car
    h_no_cdr h_no_plus e eT (qsortT xT) ev (enc (qsortL xs)) he hqs
  rw [howManyExec_enc] at hL
  have hR := how_many_exec_corr w h_hm h_no_consp h_no_equal h_no_car
    h_no_cdr h_no_plus e eT xT ev (enc xs) he hx
  rw [howManyExec_enc] at hR
  have hnat := native_of_replayed_equal w e intRep _ _
    (howManyL ev (qsortL xs) : Int) ((howManyL ev xs : Int)) h_no_equal hL hR
    (hreplayed e)
  omega

/-! ## The PERM-COUNTER-EXAMPLE kit + the CONVERT-PERM-TO-HOW-MANY
discharger (the perm-lane content of the qsort flagship: the counting
characterization of permutation, proved at the exec level over ALL
values — the included convert-perm-to-how-many book's main theorem,
transcribed as the rule discharger). -/

abbrev pceT (x y : SExpr) : SExpr := app2 "PERM-COUNTER-EXAMPLE" x y

/-- `(defun perm-counter-example (x y) …)`, macroexpanded. -/
def pceBody : SExpr :=
  ifT (conspT xT)
    (ifT (membT (carT xT) yT)
      (pceT (cdrT xT) (rmT (carT xT) yT))
      (carT xT))
    (carT yT)

def pce_sym : Symbol :=
  { package := "ACL2", name := "PERM-COUNTER-EXAMPLE" }

private theorem pce_ns :
    (pce_sym.isNamed "QUOTE" = false ∧ pce_sym.isNamed "IF" = false ∧
     pce_sym.isNamed "LET" = false ∧ pce_sym.isNamed "LET*" = false) := by
  decide

/-- `perm-counter-example`'s body as a total Lean function. -/
def pceExec (x y : SExpr) : SExpr :=
  if Logic.toBool (Logic.consp x) = true then
    if Logic.toBool (membExec (Logic.car x) y) = true then
      pceExec (Logic.cdr x) (rmExec (Logic.car x) y)
    else Logic.car x
  else Logic.car y
termination_by x.consCount
decreasing_by exact consCount_cdr_lt_of_consp (by assumption)

/-- Stage 1: a `perm-counter-example` call converges to `pceExec`. -/
theorem pce_exec_corr (w : World)
    (h_pce : w.defs.get? pce_sym = some ([xS, yS], pceBody))
    (h_memb : w.defs.get? { package := "ACL2", name := "MEMB" }
      = some ([{ package := "ACL2", name := "A" },
               { package := "ACL2", name := "X" }], membBody))
    (h_rm : w.defs.get? { package := "ACL2", name := "RM" }
      = some ([{ package := "ACL2", name := "E" },
               { package := "ACL2", name := "X" }], rmBody))
    (h_no_consp : w.defs.get? ({ name := "CONSP" } : Symbol) = none)
    (h_no_equal : w.defs.get? ({ name := "EQUAL" } : Symbol) = none)
    (h_no_car : w.defs.get? ({ name := "CAR" } : Symbol) = none)
    (h_no_cdr : w.defs.get? ({ name := "CDR" } : Symbol) = none)
    (h_no_cons : w.defs.get? ({ name := "CONS" } : Symbol) = none) :
    ∀ (env : Env) (a b av bv : SExpr),
      ConvTo w env a av → ConvTo w env b bv →
      ConvTo w env (pceT a b) (pceExec av bv) := by
  have hbody : ∀ xv yv : SExpr,
      ConvTo w (bindArgs [xS, yS] [xv, yv]) pceBody (pceExec xv yv) := by
    refine consCount_strong_induction
      (fun xv => ∀ yv, ConvTo w (bindArgs [xS, yS] [xv, yv]) pceBody
        (pceExec xv yv)) ?_
    intro xv ih yv
    have hxv := re_val_var_get w (bindArgs [xS, yS] [xv, yv])
      { name := "X" } xv (bindArgs_xy_x' xv yv)
    have hyv := re_val_var_get w (bindArgs [xS, yS] [xv, yv])
      { name := "Y" } yv (bindArgs_xy_y' xv yv)
    have hconsp := conv_builtin1 w _ { name := "CONSP" } xT xv
      (Logic.consp xv) (by decide) h_no_consp hxv (callBuiltin_consp _)
    have hcarx := conv_builtin1 w _ { name := "CAR" } xT xv
      (Logic.car xv) (by decide) h_no_car hxv (callBuiltin_car _)
    have hcary := conv_builtin1 w _ { name := "CAR" } yT yv
      (Logic.car yv) (by decide) h_no_car hyv (callBuiltin_car _)
    have hcdrx := conv_builtin1 w _ { name := "CDR" } xT xv
      (Logic.cdr xv) (by decide) h_no_cdr hxv (callBuiltin_cdr _)
    have hmemb := memb_exec_corr w h_memb h_no_consp h_no_equal h_no_car
      h_no_cdr _ (carT xT) yT (Logic.car xv) yv hcarx hyv
    have hrm := rm_exec_corr w h_rm h_no_consp h_no_equal h_no_car
      h_no_cdr h_no_cons _ (carT xT) yT (Logic.car xv) yv hcarx hyv
    have houter := conv_if_lift w (bindArgs [xS, yS] [xv, yv]) (conspT xT)
      (ifT (membT (carT xT) yT)
        (pceT (cdrT xT) (rmT (carT xT) yT))
        (carT xT))
      (carT yT) (Logic.consp xv)
      (if Logic.toBool (membExec (Logic.car xv) yv) = true then
        pceExec (Logic.cdr xv) (rmExec (Logic.car xv) yv)
       else Logic.car xv)
      (Logic.car yv) hconsp
      (fun hb =>
        conv_if_lift w _ (membT (carT xT) yT)
          (pceT (cdrT xT) (rmT (carT xT) yT)) (carT xT)
          (membExec (Logic.car xv) yv)
          (pceExec (Logic.cdr xv) (rmExec (Logic.car xv) yv))
          (Logic.car xv) hmemb
          (fun _ =>
            conv_defn_2 w _ pce_sym (cdrT xT) (rmT (carT xT) yT)
              (Logic.cdr xv) (rmExec (Logic.car xv) yv) xS yS pceBody _
              pce_ns h_pce hcdrx hrm
              (ih (Logic.cdr xv) (consCount_cdr_lt_of_consp hb)
                (rmExec (Logic.car xv) yv)))
          (fun _ => hcarx))
      (fun _ => hcary)
    rw [pceExec.eq_def]
    exact houter
  intro env a b av bv ha hb
  exact conv_defn_2 w env pce_sym a b av bv xS yS pceBody _
    pce_ns h_pce ha hb (hbody av bv)

/- `dis_pce_total` — DELETED 2026-08-13 (TP-replay arc, the ATOM-leg
   increment). It carried `total:PERM-COUNTER-EXAMPLE` as FORBIDDEN-DEBT
   because the driver could not discharge PCE's admission: its EMITTED
   termination clause rules on `(ATOM X)`
   (`((ATOM X) (NOT (MEMB (CAR X) Y)) (O< (ACL2-COUNT (CDR X))
   (ACL2-COUNT X)))`, convert-perm-to-how-many.proof-log), and the
   branch-fact coverage rule knew only `CONSP`/`ENDP`. With the ATOM leg
   (`Replay/Driver/BranchFacts.lean` — `atom` IS `(not (consp …))` by
   ACL2's own axiom) the decrease obligation is covered on the branch and
   the totality arrives BY REPLAY of the emitted admission data. Retired
   by DELETION + consumer rewiring, never by a Lean re-proof (the
   thin-Lean rule); every consumer simply drops the argument. -/

/- `dis_convert_perm` — DELETED 2026-08-15 (T1+2 sprint P3c, the
   CROSS-BOOK D1 TRANSFER / WP5). It carried
   `rule:CONVERT-PERM-TO-HOW-MANY` as FORBIDDEN-DEBT because the rule's
   dependency theorem lives in ANOTHER book: the D1 replayed registry was
   per-book, so the cross-book discharge fell through to re-replaying
   convert-perm-to-how-many's tree inside the qsort telescope, which
   walled. With the transfer (`Runner.crossBookRegistry`) the dependency
   book's recorded tree is replayed ONCE at the qsort world — in its OWN
   book's channels, world-inclusion gated — and the discharge APPLIES
   that constant. Retired by DELETION + consumer rewiring, never by a
   Lean re-proof (the thin-Lean rule); the qsort waypoint rows simply
   drop the argument and widen their `deps` to the sweep's set. -/

/-! ## PERM-QSORT -/

/-- `(PERM (QSORT X) X)`. -/
def perm_qsortFormula : SExpr := permT (qsortT xT) xT

/-- PERM-QSORT, natively: QUICKSORT PERMUTES — `qsortL xs` is a
    permutation of `xs`. -/
theorem perm_qsort_native_of_replayed (w : World)
    (h_perm : w.defs.get? { package := "ACL2", name := "PERM" }
      = some ([{ package := "ACL2", name := "X" },
               { package := "ACL2", name := "Y" }], permBody))
    (h_memb : w.defs.get? { package := "ACL2", name := "MEMB" }
      = some ([{ package := "ACL2", name := "A" },
               { package := "ACL2", name := "X" }], membBody))
    (h_rm : w.defs.get? { package := "ACL2", name := "RM" }
      = some ([{ package := "ACL2", name := "E" },
               { package := "ACL2", name := "X" }], rmBody))
    (h_qs : w.defs.get? qsort_sym = some ([xS], qsortBody))
    (h_rel : w.defs.get? rel_sym = some ([fnS, iS, jS], relBody))
    (h_filter : w.defs.get? filter_sym = some ([fnS, xS, eS], filterBody))
    (h_app : w.defs.get? append_sym
      = some ([{ package := "ACL2", name := "X" },
               { package := "ACL2", name := "Y" }],
              appendBody "BINARY-APPEND"))
    (h_no_consp : w.defs.get? ({ name := "CONSP" } : Symbol) = none)
    (h_no_equal : w.defs.get? ({ name := "EQUAL" } : Symbol) = none)
    (h_no_car : w.defs.get? ({ name := "CAR" } : Symbol) = none)
    (h_no_cdr : w.defs.get? ({ name := "CDR" } : Symbol) = none)
    (h_no_cons : w.defs.get? ({ name := "CONS" } : Symbol) = none)
    (h_no_lexorder : w.defs.get? ({ name := "LEXORDER" } : Symbol) = none)
    (hreplayed : ∀ env : Env, ∃ N, ∀ f, f ≥ N → ∃ v,
      evalOpt f w env perm_qsortFormula = some v ∧ v ≠ SExpr.nil)
    (xs : List SExpr) :
    (qsortL xs).isPerm xs = true := by
  let e : Env := ({} : Env).insert xS (enc xs)
  have hx : ∃ N, ∀ f ≥ N, evalOpt f w e xT = some (enc xs) :=
    re_val_var_get w e { name := "X" } (enc xs) (by
      show e.get? xS = some (enc xs)
      rw [show e = ({} : Env).insert xS (enc xs) from rfl,
          Env.get?_insert, ite_eq_left (by decide)])
  have hqs := qsort_exec_corr w h_qs h_rel h_filter h_app h_no_consp
    h_no_equal h_no_car h_no_cdr h_no_cons h_no_lexorder e xT (enc xs) hx
  rw [qsortExec_enc] at hqs
  have hP := corr_perm_enc w h_perm h_memb h_rm h_no_consp h_no_equal
    h_no_car h_no_cdr h_no_cons (qsortL xs) xs e (qsortT xT) xT hqs hx
  exact bool_true_of_cond_truthy (toBool_true_of_ne_nil
    (replayed_pins_ne_nil (hreplayed e) hP))

-- (`orderedpExec`, `orderedpExec_t_or_nil`, `orderedp_ns` and
-- `orderedp_exec_corr` — the generic ORDEREDP exec closure — DELETED:
-- audit-driven DEAD-CODE DELETION (A4 #8, ruled 2026-08-16) — orphaned
-- by P5a (1becbc5, 2026-08-16), whose `routeIff` REGISTERED decode class
-- retired `dis_rule_orderedp_append`, the closure's only consumer. NOT
-- industrialization: no book landed for these — they were waypoint-layer
-- HAND proofs left with zero use sites, so the waypoint-metrics
-- hand-line count moves here as a DELETION, not as coverage.
-- `orderedp_sym` is KEPT deliberately: it is LIVE, read by
-- `orderedp_qsort_native_of_replayed`'s world hypothesis below.)

private def orderedp_sym : Symbol := { package := "ACL2", name := "ORDEREDP" }

-- (`dis_rule_orderedp_append` DELETED, T1+2 sprint P5a 2026-08-16 —
-- the deletion+rewiring flow. It was the waypoint layer's registered
-- DECODE EXCEPTION: ACL2 stores this defthm's `(IFF lhs rhs)`
-- conclusion as an `:EQUIV EQUAL` rewrite rule, which
-- `dischargeRuleHyp`'s decode could not recompute, so the transport
-- was done by hand here. The driver now carries that normalization as
-- a REGISTERED decode class (`routeIff`, taking the two-valuedness of
-- both sides from the EMITTED :TYPE-PRESCRIPTION corollaries), so
-- `rule:ORDEREDP-APPEND` never reaches a telescope and this theorem
-- has no consumer.)

/-! ## ORDEREDP-QSORT -/

/-- `(ORDEREDP (QSORT X))`. -/
def orderedp_qsortFormula : SExpr := orderedpT (qsortT xT)

/-- ORDEREDP-QSORT, natively: QUICKSORT SORTS. -/
theorem orderedp_qsort_native_of_replayed (w : World)
    (h_ord : w.defs.get? orderedp_sym
      = some ([{ package := "ACL2", name := "X" }],
              chain2Body "LEXORDER" "ORDEREDP"))
    (h_qs : w.defs.get? qsort_sym = some ([xS], qsortBody))
    (h_rel : w.defs.get? rel_sym = some ([fnS, iS, jS], relBody))
    (h_filter : w.defs.get? filter_sym = some ([fnS, xS, eS], filterBody))
    (h_app : w.defs.get? append_sym
      = some ([{ package := "ACL2", name := "X" },
               { package := "ACL2", name := "Y" }],
              appendBody "BINARY-APPEND"))
    (h_no_consp : w.defs.get? ({ name := "CONSP" } : Symbol) = none)
    (h_no_equal : w.defs.get? ({ name := "EQUAL" } : Symbol) = none)
    (h_no_car : w.defs.get? ({ name := "CAR" } : Symbol) = none)
    (h_no_cdr : w.defs.get? ({ name := "CDR" } : Symbol) = none)
    (h_no_cons : w.defs.get? ({ name := "CONS" } : Symbol) = none)
    (h_no_lexorder : w.defs.get? ({ name := "LEXORDER" } : Symbol) = none)
    (hreplayed : ∀ env : Env, ∃ N, ∀ f, f ≥ N → ∃ v,
      evalOpt f w env orderedp_qsortFormula = some v ∧ v ≠ SExpr.nil)
    (xs : List SExpr) :
    orderedpRec (qsortL xs) = true := by
  let e : Env := ({} : Env).insert xS (enc xs)
  have hx : ∃ N, ∀ f ≥ N, evalOpt f w e xT = some (enc xs) :=
    re_val_var_get w e { name := "X" } (enc xs) (by
      show e.get? xS = some (enc xs)
      rw [show e = ({} : Env).insert xS (enc xs) from rfl,
          Env.get?_insert, ite_eq_left (by decide)])
  have hqs := qsort_exec_corr w h_qs h_rel h_filter h_app h_no_consp
    h_no_equal h_no_car h_no_cdr h_no_cons h_no_lexorder e xT (enc xs) hx
  rw [qsortExec_enc] at hqs
  have hord := corr_orderedp_enc w h_ord h_no_consp h_no_cdr h_no_car
    h_no_lexorder (qsortL xs) e (qsortT xT) hqs
  exact bool_true_of_cond_truthy (toBool_true_of_ne_nil
    (replayed_pins_ne_nil (hreplayed e) hord))

/-! ## The bsort book: BNEXT (the bubble pass) — HOW-MANY-BNEXT

The P3 close-gap build: `bnext`'s recursion carries a CONS-argument call
site (`(BNEXT (CONS (CAR X) (CDR (CDR X))))`), beyond `derive_exec%`'s
reach — the hand route (the `msortExec` precedent). -/

/-- `(defun bnext (x) …)`, macroexpanded — the bubble pass: adjacent
    in-order heads keep, out-of-order heads swap; recursion continues past
    the (possibly swapped) head. -/
def bnextBody : SExpr :=
  ifT (conspT xT)
    (ifT (conspT (cdrT xT))
      (ifT (lexT (carT xT) (carT (cdrT xT)))
        (consT (carT xT) (app1 "BNEXT" (cdrT xT)))
        (consT (carT (cdrT xT))
          (app1 "BNEXT" (consT (carT xT) (cdrT (cdrT xT))))))
      xT)
    xT

def bnext_sym : Symbol := { package := "ACL2", name := "BNEXT" }

theorem bnext_ns :
    (bnext_sym.isNamed "QUOTE" = false ∧ bnext_sym.isNamed "IF" = false ∧
     bnext_sym.isNamed "LET" = false ∧
     bnext_sym.isNamed "LET*" = false) := by decide

/-- The swap-site decrease: replacing the two-element head prefix by the
    (single) first element strictly drops `consCount`. -/
theorem consCount_bnext_swap_lt {x : SExpr}
    (h1 : Logic.toBool (Logic.consp x) = true)
    (h2 : Logic.toBool (Logic.consp (Logic.cdr x)) = true) :
    (Logic.cons (Logic.car x) (Logic.cdr (Logic.cdr x))).consCount
      < x.consCount := by
  match x with
  | .cons a d =>
    match d with
    | .cons b d' =>
      simp only [Logic.car, Logic.cdr, Logic.cons, consCount_cons]
      omega
    | .atom _ => simp [Logic.cdr, Logic.consp, Logic.toBool] at h2
    | .nil => simp [Logic.cdr, Logic.consp, Logic.toBool] at h2
  | .atom _ => simp [Logic.consp, Logic.toBool] at h1
  | .nil => simp [Logic.consp, Logic.toBool] at h1

/-- `bnext`'s body as a total Lean function. -/
def bnextExec (x : SExpr) : SExpr :=
  if _h1 : Logic.toBool (Logic.consp x) = true then
    if _h2 : Logic.toBool (Logic.consp (Logic.cdr x)) = true then
      if Logic.toBool (lexorder (Logic.car x) (Logic.car (Logic.cdr x)))
          = true then
        Logic.cons (Logic.car x) (bnextExec (Logic.cdr x))
      else
        Logic.cons (Logic.car (Logic.cdr x))
          (bnextExec (Logic.cons (Logic.car x) (Logic.cdr (Logic.cdr x))))
    else x
  else x
termination_by x.consCount
decreasing_by
  all_goals first
    | exact consCount_cdr_lt_of_consp _h1
    | exact consCount_bnext_swap_lt _h1 _h2

register_exec_kit% "BNEXT" => bnextExec arity 1

/-- The NATIVE bubble pass over Lean lists — self-contained (waypoint
    criterion: `lexorderB` only, no evaluator vocabulary). -/
def bnextL : List SExpr → List SExpr
  | [] => []
  | [x] => [x]
  | x1 :: x2 :: rest =>
    bif lexorderB x1 x2 then x1 :: bnextL (x2 :: rest)
    else x2 :: bnextL (x1 :: rest)
termination_by l => l.length

/-- Stage 2: `bnextExec` on an encoded list computes the native bubble
    pass — GENERATED (hand exec: the CONS-argument recursion site is
    beyond `derive_exec%`, but the ISO is on the template). -/
derive_sim% bnextExec_enc for "BNEXT"
  vars (xs : list)
  exec [xs]
  native (enc (bnextL xs))
  simp [bnextL, lexorder_eq_boolEnc]
  induct functional (bnextL xs)

/-- Stage 1: a `bnext` call converges to `bnextExec`. -/
theorem bnext_exec_corr (w : World)
    (h_bnext : w.defs.get? bnext_sym = some ([xS], bnextBody))
    (h_no_consp : w.defs.get? ({ name := "CONSP" } : Symbol) = none)
    (h_no_car : w.defs.get? ({ name := "CAR" } : Symbol) = none)
    (h_no_cdr : w.defs.get? ({ name := "CDR" } : Symbol) = none)
    (h_no_cons : w.defs.get? ({ name := "CONS" } : Symbol) = none)
    (h_no_lexorder : w.defs.get? ({ name := "LEXORDER" } : Symbol) = none) :
    ∀ (env : Env) (x xv : SExpr),
      ConvTo w env x xv → ConvTo w env (app1 "BNEXT" x) (bnextExec xv) := by
  have hbody : ∀ xv : SExpr,
      ConvTo w (bindArgs [xS] [xv]) bnextBody (bnextExec xv) := by
    refine consCount_strong_induction
      (fun xv => ConvTo w (bindArgs [xS] [xv]) bnextBody (bnextExec xv)) ?_
    intro xv ih
    have hxv := re_val_var_get w (bindArgs [xS] [xv]) { name := "X" } xv
      (bindArgs_single_get_self xS xv)
    have hconsp := conv_builtin1 w _ { name := "CONSP" } xT xv
      (Logic.consp xv) (by decide) h_no_consp hxv (callBuiltin_consp _)
    have hcar := conv_builtin1 w _ { name := "CAR" } xT xv
      (Logic.car xv) (by decide) h_no_car hxv (callBuiltin_car _)
    have hcdr := conv_builtin1 w _ { name := "CDR" } xT xv
      (Logic.cdr xv) (by decide) h_no_cdr hxv (callBuiltin_cdr _)
    have hconsp2 := conv_builtin1 w _ { name := "CONSP" } (cdrT xT)
      (Logic.cdr xv) (Logic.consp (Logic.cdr xv)) (by decide) h_no_consp
      hcdr (callBuiltin_consp _)
    have hcar2 := conv_builtin1 w _ { name := "CAR" } (cdrT xT)
      (Logic.cdr xv) (Logic.car (Logic.cdr xv)) (by decide) h_no_car
      hcdr (callBuiltin_car _)
    have hcddr := conv_builtin1 w _ { name := "CDR" } (cdrT xT)
      (Logic.cdr xv) (Logic.cdr (Logic.cdr xv)) (by decide) h_no_cdr
      hcdr (callBuiltin_cdr _)
    have hlex := conv_builtin2 w _ { name := "LEXORDER" } (carT xT)
      (carT (cdrT xT)) (Logic.car xv) (Logic.car (Logic.cdr xv)) _
      (by decide) h_no_lexorder hcar hcar2 (callBuiltin_lexorder _ _)
    have hkeep : Logic.toBool (Logic.consp xv) = true →
        ConvTo w (bindArgs [xS] [xv])
          (consT (carT xT) (app1 "BNEXT" (cdrT xT)))
          (Logic.cons (Logic.car xv) (bnextExec (Logic.cdr xv))) := by
      intro hb1
      exact conv_builtin2 w _ { name := "CONS" } (carT xT)
        (app1 "BNEXT" (cdrT xT)) (Logic.car xv)
        (bnextExec (Logic.cdr xv)) _ (by decide) h_no_cons hcar
        (conv_defn_1 w _ bnext_sym (cdrT xT) (Logic.cdr xv) xS bnextBody _
          bnext_ns h_bnext hcdr
          (ih (Logic.cdr xv) (consCount_cdr_lt_of_consp hb1))) rfl
    have hswap : Logic.toBool (Logic.consp xv) = true →
        Logic.toBool (Logic.consp (Logic.cdr xv)) = true →
        ConvTo w (bindArgs [xS] [xv])
          (consT (carT (cdrT xT))
            (app1 "BNEXT" (consT (carT xT) (cdrT (cdrT xT)))))
          (Logic.cons (Logic.car (Logic.cdr xv))
            (bnextExec (Logic.cons (Logic.car xv)
              (Logic.cdr (Logic.cdr xv))))) := by
      intro hb1 hb2
      have hArg := conv_builtin2 w _ { name := "CONS" } (carT xT)
        (cdrT (cdrT xT)) (Logic.car xv) (Logic.cdr (Logic.cdr xv)) _
        (by decide) h_no_cons hcar hcddr rfl
      exact conv_builtin2 w _ { name := "CONS" } (carT (cdrT xT))
        (app1 "BNEXT" (consT (carT xT) (cdrT (cdrT xT))))
        (Logic.car (Logic.cdr xv))
        (bnextExec (Logic.cons (Logic.car xv) (Logic.cdr (Logic.cdr xv))))
        _ (by decide) h_no_cons hcar2
        (conv_defn_1 w _ bnext_sym (consT (carT xT) (cdrT (cdrT xT)))
          (Logic.cons (Logic.car xv) (Logic.cdr (Logic.cdr xv))) xS
          bnextBody _ bnext_ns h_bnext hArg
          (ih (Logic.cons (Logic.car xv) (Logic.cdr (Logic.cdr xv)))
            (consCount_bnext_swap_lt hb1 hb2))) rfl
    have houter := conv_if_lift w (bindArgs [xS] [xv]) (conspT xT)
      (ifT (conspT (cdrT xT))
        (ifT (lexT (carT xT) (carT (cdrT xT)))
          (consT (carT xT) (app1 "BNEXT" (cdrT xT)))
          (consT (carT (cdrT xT))
            (app1 "BNEXT" (consT (carT xT) (cdrT (cdrT xT))))))
        xT)
      xT (Logic.consp xv)
      (if Logic.toBool (Logic.consp (Logic.cdr xv)) = true then
        (if Logic.toBool (lexorder (Logic.car xv)
            (Logic.car (Logic.cdr xv))) = true then
          Logic.cons (Logic.car xv) (bnextExec (Logic.cdr xv))
        else
          Logic.cons (Logic.car (Logic.cdr xv))
            (bnextExec (Logic.cons (Logic.car xv)
              (Logic.cdr (Logic.cdr xv)))))
       else xv)
      xv hconsp
      (fun hb1 =>
        conv_if_lift w _ (conspT (cdrT xT))
          (ifT (lexT (carT xT) (carT (cdrT xT)))
            (consT (carT xT) (app1 "BNEXT" (cdrT xT)))
            (consT (carT (cdrT xT))
              (app1 "BNEXT" (consT (carT xT) (cdrT (cdrT xT))))))
          xT (Logic.consp (Logic.cdr xv))
          (if Logic.toBool (lexorder (Logic.car xv)
              (Logic.car (Logic.cdr xv))) = true then
            Logic.cons (Logic.car xv) (bnextExec (Logic.cdr xv))
          else
            Logic.cons (Logic.car (Logic.cdr xv))
              (bnextExec (Logic.cons (Logic.car xv)
                (Logic.cdr (Logic.cdr xv)))))
          xv hconsp2
          (fun hb2 =>
            conv_if_lift w _ (lexT (carT xT) (carT (cdrT xT)))
              (consT (carT xT) (app1 "BNEXT" (cdrT xT)))
              (consT (carT (cdrT xT))
                (app1 "BNEXT" (consT (carT xT) (cdrT (cdrT xT)))))
              (lexorder (Logic.car xv) (Logic.car (Logic.cdr xv)))
              (Logic.cons (Logic.car xv) (bnextExec (Logic.cdr xv)))
              (Logic.cons (Logic.car (Logic.cdr xv))
                (bnextExec (Logic.cons (Logic.car xv)
                  (Logic.cdr (Logic.cdr xv)))))
              hlex
              (fun _ => hkeep hb1) (fun _ => hswap hb1 hb2))
          (fun _ => hxv))
      (fun _ => hxv)
    rw [bnextExec.eq_def]
    simp only [dite_eq_ite] at *
    exact houter
  intro env x xv hx
  exact conv_defn_1 w env bnext_sym x xv xS bnextBody _
    bnext_ns h_bnext hx (hbody xv)

/- `dis_bnext_total` — DELETED 2026-08-14 (T1+2 sprint phase 2, the R3
   unified measure/arity table). It carried `total:BNEXT` as
   FORBIDDEN-DEBT because `proveTotality`'s admission gate accepted only
   `(ACL2-COUNT <measured formal>)` while BNEXT's emitted justification is
   `:MEASURE (LEN X)` — a row the μ-registry (`lenNat`) and the decrease
   walk (`chainLtLen`, including the `(CONS (CAR X) (CDR (CDR X)))` swap
   site) had ALREADY carried since P3; the gate was the only fragment that
   had not been told (overspecialization audit F6). With the unified table
   the LEN row is assemblable (`totality_1_rec_mu` at μ := `lenNat`) and
   BNEXT's totality arrives BY REPLAY of its emitted decrease clauses.
   Retired by DELETION + consumer rewiring, never by a Lean re-proof (the
   thin-Lean rule); every consumer simply drops the argument. -/

/-- The HOW-MANY-BNEXT replayed-statement formula:
    `(EQUAL (HOW-MANY E (BNEXT X)) (HOW-MANY E X))`. -/
def how_many_bnextFormula : SExpr :=
  equalT (howManyT eT (app1 "BNEXT" xT)) (howManyT eT xT)

/-- HOW-MANY-BNEXT, natively: the bubble pass preserves `howManyL`. -/
theorem how_many_bnext_native_of_replayed (w : World)
    (h_bnext : w.defs.get? bnext_sym = some ([xS], bnextBody))
    (h_hm : w.defs.get? how_many_sym = some ([eS, xS], howManyBody))
    (h_no_consp : w.defs.get? ({ name := "CONSP" } : Symbol) = none)
    (h_no_equal : w.defs.get? ({ name := "EQUAL" } : Symbol) = none)
    (h_no_car : w.defs.get? ({ name := "CAR" } : Symbol) = none)
    (h_no_cdr : w.defs.get? ({ name := "CDR" } : Symbol) = none)
    (h_no_cons : w.defs.get? ({ name := "CONS" } : Symbol) = none)
    (h_no_plus : w.defs.get? ({ name := "BINARY-+" } : Symbol) = none)
    (h_no_lexorder : w.defs.get? ({ name := "LEXORDER" } : Symbol) = none)
    (hreplayed : ∀ env : Env, ∃ N, ∀ f, f ≥ N → ∃ v,
      evalOpt f w env how_many_bnextFormula = some v ∧ v ≠ SExpr.nil)
    (ev : SExpr) (xs : List SExpr) :
    howManyL ev (bnextL xs) = howManyL ev xs := by
  let e : Env := (({} : Env).insert xS (enc xs)).insert eS ev
  have he : ∃ N, ∀ f ≥ N, evalOpt f w e eT = some ev :=
    re_val_var_get w e { name := "E" } ev (by
      show e.get? eS = some ev
      rw [show e = (({} : Env).insert xS (enc xs)).insert eS ev from rfl,
          Env.get?_insert, ite_eq_left (by decide)])
  have hx : ∃ N, ∀ f ≥ N, evalOpt f w e xT = some (enc xs) :=
    re_val_var_get w e { name := "X" } (enc xs) (by
      show e.get? xS = some (enc xs)
      rw [show e = (({} : Env).insert xS (enc xs)).insert eS ev from rfl,
          Env.get?_insert, ite_eq_right (by decide), Env.get?_insert,
          ite_eq_left (by decide)])
  have hbn : ConvTo w e (app1 "BNEXT" xT) (bnextExec (enc xs)) :=
    bnext_exec_corr w h_bnext h_no_consp h_no_car h_no_cdr h_no_cons
      h_no_lexorder e xT (enc xs) hx
  rw [bnextExec_enc] at hbn
  have hL := how_many_exec_corr w h_hm h_no_consp h_no_equal h_no_car
    h_no_cdr h_no_plus e eT (app1 "BNEXT" xT) ev (enc (bnextL xs)) he hbn
  rw [howManyExec_enc] at hL
  have hR := how_many_exec_corr w h_hm h_no_consp h_no_equal h_no_car
    h_no_cdr h_no_plus e eT xT ev (enc xs) he hx
  rw [howManyExec_enc] at hR
  have hnat := native_of_replayed_equal w e intRep _ _
    (howManyL ev (bnextL xs)) (howManyL ev xs) h_no_equal hL hR (hreplayed e)
  omega

end ACL2.Worlds.Sorting
