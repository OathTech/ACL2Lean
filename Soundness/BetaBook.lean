import ACL2Lean.DevLoad
import Soundness.WorldTarget
import Soundness.DriverTotal

/-!
# A logged body with a lambda

The book `acl2_samples/pattern-tests/p2-beta-preprocess.lisp` defines

    (defun g (n) (let ((y (+ n 1))) (* y y)))

whose logged body is the lambda application
`((LAMBDA (Y) (BINARY-* Y Y)) (BINARY-+ N '1))`. This file runs the
world-function result on the world the pipeline builds from that book's
proof log, as a check on the lambda arm of `translate` against a real
artifact: the definitional axiom computed for `G` is
`(g n) = (binary-* (binary-+ n 1) (binary-+ n 1))`, and it is a member of a
set of axioms the model validates.
-/

namespace ACL2.Soundness.BetaBook

open ACL2 ACL2.Replay.Driver
open ACL2.Logic (Provable)

private def betaLog : String :=
  include_str "../acl2_samples/pattern-tests/p2-beta-preprocess.proof-log"

/-- The parsed development: the only input is the log. -/
def betaDev : Development :=
  load_development% betaLog

derive_world betaWorldD from betaDev

replayed_theorem g_total_driver := world_total% betaDev betaWorldD "G"
replayed_theorem h_total_driver := world_total% betaDev betaWorldD "H"

/-- The book's own functions. (The world also holds ground-zero snapshot
    defuns; they are not listed, so they get no axiom here.) -/
def betaTot : List (String × Nat) := [("H", 1), ("G", 1)]

theorem betaWorld_total : ∀ p ∈ betaTot, Total betaWorldD p.1 p.2 := by
  intro p hp
  simp only [betaTot, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · exact total_of_driver1 rfl h_total_driver
  · exact total_of_driver1 rfl g_total_driver

theorem betaWorld_ok : WorldOK betaWorldD := WorldOK.of_check (by decide)

private def sy (n : String) : SExpr := .atom (.symbol (mkSym n))

/-- The world's body of `G` is the lambda application
    `((LAMBDA (Y) (BINARY-* Y Y)) (BINARY-+ N '1))`. -/
theorem g_body :
    betaWorldD.defs.get? (mkSym "G") =
      some ([mkSym "N"],
        SExpr.ofList
          [SExpr.ofList [sy "LAMBDA", SExpr.ofList [sy "Y"],
             SExpr.ofList [sy "BINARY-*", sy "Y", sy "Y"]],
           SExpr.ofList [sy "BINARY-+", sy "N", SExpr.ofList [sy "QUOTE", intVal 1]]]) := by
  decide +kernel

/-- Its definitional axiom, with the lambda substituted away. -/
theorem g_axiom :
    defAxiom? betaWorldD betaTot "G" =
      some (.eq (.call (ksym "G") [.var (ksym "N")])
        (.call (ksym "BINARY-*")
          [.call (ksym "BINARY-+") [.var (ksym "N"), ACL2.Logic.Term.int 1],
           .call (ksym "BINARY-+") [.var (ksym "N"), ACL2.Logic.Term.int 1]])) := by
  decide +kernel

theorem betaAxioms_card : (defAxioms betaWorldD betaTot).card = 2 := by decide +kernel

/-- Soundness for this book's two definitional axioms. -/
theorem beta_soundness {φ : KFormula} (h : Provable (defAxioms betaWorldD betaTot) φ) :
    Valid (worldStruct betaWorldD symFull) φ :=
  soundness_world_defAxioms betaWorld_ok betaWorld_total h

end ACL2.Soundness.BetaBook
