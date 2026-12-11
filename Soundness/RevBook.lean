import ACL2Lean.Imported.Waypoints.Basics
import Soundness.WorldTarget
import Soundness.DriverTotal

/-!
# The world-function soundness result on a real book

The book is `acl2_samples/recon-tests/02-rev.lisp` (`app`, `rev`, and the
theorem `app-assoc`); its proof log is the only input. The world, the
replayed statement and the totality proofs are what the pipeline builds
from that log:

* `revWorldD` (`ACL2Lean/Imported/Waypoints/Basics.lean`): the `World`
  `derive_world` produces from the parsed log. It holds `APP`, `REV`, and
  the ground-zero snapshot defuns the log carries (`=`, `INTEGER-ABS`,
  `LENGTH`, `ACL2-COUNT`, `O-FINP`, `O-FIRST-EXPT`, `O-FIRST-COEFF`,
  `O-RST`, `O<`, `O-P`).
* `appAssocReplayedCond`: the driver's replayed statement of `app-assoc`.
* Totality of the 12 functions: the proofs the replay driver builds from
  the log's admission data (`buildTotalEnv`), taken as they are by the
  elaborator `world_total%` (`Soundness/DriverTotal.lean`). No totality is
  proved by hand here.

Three things are written by hand and then checked by the kernel against
the pipeline's output: the function list `revTot` (`revTot_all`), the
Kestrel term `appAssocTerm` (`appAssoc_translate`), and the statement term
`Worlds.AppAssoc.app_assocFormula` (a literal in
`ACL2Lean/Imported/AppAssoc.lean`, which must unfold to the term of
`appAssocReplayedCond` for `appAssoc_valid` to typecheck).

The definitional axioms are computed from `revWorldD` (`defAxioms`), not
written out. 11 of the 12 functions have one; `LENGTH` has none, because
its body quotes the symbol `LIST`, which `translate` refuses. (`LENGTH` is
one of the functions the Kestrel logic defines itself, so its defining
axiom is in the logic regardless.)

`app_assoc_not_refutable`: the Kestrel logic, from those axioms, cannot
refute `app-assoc`.
-/

namespace ACL2.Soundness.RevBook

open ACL2 ACL2.Imported.Waypoints
open ACL2.Logic (Provable constNil)

/-! ## Totality, from the replay -/

replayed_theorem app_total_driver := world_total% revDev revWorldD "APP"
replayed_theorem rev_total_driver := world_total% revDev revWorldD "REV"
replayed_theorem eq_total_driver := world_total% revDev revWorldD "="
replayed_theorem integerAbs_total_driver := world_total% revDev revWorldD "INTEGER-ABS"
replayed_theorem length_total_driver := world_total% revDev revWorldD "LENGTH"
replayed_theorem acl2Count_total_driver := world_total% revDev revWorldD "ACL2-COUNT"
replayed_theorem oFinp_total_driver := world_total% revDev revWorldD "O-FINP"
replayed_theorem oFirstExpt_total_driver := world_total% revDev revWorldD "O-FIRST-EXPT"
replayed_theorem oFirstCoeff_total_driver := world_total% revDev revWorldD "O-FIRST-COEFF"
replayed_theorem oRst_total_driver := world_total% revDev revWorldD "O-RST"
replayed_theorem oLt_total_driver := world_total% revDev revWorldD "O<"
replayed_theorem oP_total_driver := world_total% revDev revWorldD "O-P"

/-- The functions of `revWorldD` (all 12, in the world's order), with their
    arities. -/
def revTot : List (String × Nat) :=
  [("APP", 2), ("REV", 1), ("INTEGER-ABS", 1), ("LENGTH", 1), ("ACL2-COUNT", 1), ("=", 2),
   ("O-FINP", 1), ("O-FIRST-EXPT", 1), ("O-FIRST-COEFF", 1), ("O-RST", 1), ("O<", 2), ("O-P", 1)]

/-- `revTot` lists every definition of the world. -/
theorem revTot_all :
    revWorldD.defs.entries.map (fun e => (e.1, e.2.1.length)) =
      revTot.map (fun p => (mkSym p.1, p.2)) := by
  decide +kernel

/-- Every function of the world is total in it: the driver's proofs, read
    at argument values (`total_of_driver1`, `total_of_driver2`). -/
theorem revWorld_total : ∀ p ∈ revTot, Total revWorldD p.1 p.2 := by
  intro p hp
  simp only [revTot, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact total_of_driver2 rfl app_total_driver
  · exact total_of_driver1 rfl rev_total_driver
  · exact total_of_driver1 rfl integerAbs_total_driver
  · exact total_of_driver1 rfl length_total_driver
  · exact total_of_driver1 rfl acl2Count_total_driver
  · exact total_of_driver2 rfl eq_total_driver
  · exact total_of_driver1 rfl oFinp_total_driver
  · exact total_of_driver1 rfl oFirstExpt_total_driver
  · exact total_of_driver1 rfl oFirstCoeff_total_driver
  · exact total_of_driver1 rfl oRst_total_driver
  · exact total_of_driver2 rfl oLt_total_driver
  · exact total_of_driver1 rfl oP_total_driver

/-! ## The world's hypotheses -/

/-- `revWorldD` defines nothing under a builtin or reserved name, and its
    definitions of Kestrel-defined functions are ACL2's (`WorldCheck`, by
    evaluation). -/
theorem revWorld_ok : WorldOK revWorldD := WorldOK.of_check (by decide)

/-! ## The definitional axioms -/

/-- The definitional axioms of the book's world: computed from `revWorldD`. -/
def revAxioms : Finset KFormula := defAxioms revWorldD revTot

/-- 11 of the 12 functions have a definitional axiom (all but `LENGTH`). -/
theorem revAxioms_card : revAxioms.card = 11 := by decide +kernel

theorem length_no_axiom : defAxiom? revWorldD revTot "LENGTH" = none := by decide +kernel

/-- The axiom for `APP`, written out: `(app x y) = (if (consp x) (cons (car
    x) (app (cdr x) y)) y)`. -/
def appAxiom : KFormula :=
  .eq (.call (ksym "APP") [.var (ksym "X"), .var (ksym "Y")])
    (.call (ksym "IF")
      [.call (ksym "CONSP") [.var (ksym "X")],
       .call (ksym "CONS")
         [.call (ksym "CAR") [.var (ksym "X")],
          .call (ksym "APP") [.call (ksym "CDR") [.var (ksym "X")], .var (ksym "Y")]],
       .var (ksym "Y")])

/-- The axiom for `REV`: `(rev x) = (if (consp x) (app (rev (cdr x)) (cons
    (car x) nil)) nil)`. -/
def revAxiom : KFormula :=
  .eq (.call (ksym "REV") [.var (ksym "X")])
    (.call (ksym "IF")
      [.call (ksym "CONSP") [.var (ksym "X")],
       .call (ksym "APP")
         [.call (ksym "REV") [.call (ksym "CDR") [.var (ksym "X")]],
          .call (ksym "CONS") [.call (ksym "CAR") [.var (ksym "X")], constNil]],
       constNil])

theorem appAxiom_mem : appAxiom ∈ revAxioms := by decide +kernel
theorem revAxiom_mem : revAxiom ∈ revAxioms := by decide +kernel

/-- Soundness for this book: whatever the Kestrel logic proves from the
    book's definitional axioms is valid in the model with the book's
    functions. -/
theorem rev_soundness {φ : KFormula} (h : Provable revAxioms φ) :
    Valid (worldStruct revWorldD symFull) φ :=
  soundness_world_defAxioms revWorld_ok revWorld_total h

/-- So the book's axioms are consistent with the Kestrel logic: no formula
    is provable from them together with its negation. -/
theorem rev_consistent (φ : KFormula) :
    ¬ (Provable revAxioms φ ∧ Provable revAxioms (.not φ)) :=
  fun ⟨h1, h2⟩ => rev_soundness h2 (fun _ => SExpr.nil) (rev_soundness h1 _)

/-! ## The replayed statement -/

/-- `app-assoc` as a Kestrel term:
    `(equal (app (app a b) c) (app a (app b c)))`. -/
def appAssocTerm : KTerm :=
  .call (ksym "EQUAL")
    [.call (ksym "APP")
       [.call (ksym "APP") [.var (ksym "A"), .var (ksym "B")], .var (ksym "C")],
     .call (ksym "APP")
       [.var (ksym "A"), .call (ksym "APP") [.var (ksym "B"), .var (ksym "C")]]]

/-- It is the translation of the replayed statement's term. -/
theorem appAssoc_translate :
    translate revWorldD revTot Worlds.AppAssoc.app_assocFormula = some appAssocTerm := by
  decide +kernel

/-- `app-assoc` is valid in the model: from the driver's replayed statement
    `appAssocReplayedCond` (an `evalOpt` fact in every environment). -/
theorem appAssoc_valid : Valid (worldStruct revWorldD symFull) (.neq appAssocTerm constNil) :=
  have := symLayer_worldSym_symFull revWorld_ok
  valid_of_evTrue rfl (translate_denotes revWorld_ok symFull revWorld_total appAssoc_translate)
    (by decide +kernel) (fun env => appAssocReplayedCond env)

/-- THE INSTANCE. The replayed statement `app-assoc` of the book
    `02-rev` cannot be refuted in the Kestrel logic from the book's
    definitional axioms: the logic proves neither that the statement's term
    is `NIL` nor the negation of "it is not `NIL`". Both halves are
    consequences of `appAssoc_valid` and `rev_soundness`, which carry the
    content. -/
theorem app_assoc_not_refutable :
    ¬ Provable revAxioms (.eq appAssocTerm constNil) ∧
      ¬ Provable revAxioms (.not (.neq appAssocTerm constNil)) :=
  replayed_not_refutable revWorld_ok revWorld_total appAssoc_translate (by decide +kernel)
    (fun env => appAssocReplayedCond env)

end ACL2.Soundness.RevBook
