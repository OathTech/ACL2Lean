import Soundness.Semantics

/-!
# Soundness of the Kestrel inference rules in an arbitrary structure

`soundness_of_models`: in ANY structure that validates the built-in axioms,
interprets `IF`/`IMPLIES`/`NOT`/`T` propositionally, and whose `O<` is
well-founded on `O-P`, every Kestrel-provable formula is valid (given valid
assumptions `Φ`). This is the model-independent half of the soundness
argument: it discharges the 11 inference rules once and for all, leaving
"our model is such a structure" as the model-specific half
(`Soundness/Interp.lean`, `Soundness/Axioms.lean`).

`ProvableFrom FA TA` is the Kestrel `Provable` with the two built-in axiom
sets made parameters (their `Provable` hard-codes `formulaAxioms` and
`termAxioms`); `provableFrom_of_provable` shows theirs is the instance at
their sets, so results about `ProvableFrom` transfer. The parameter exists so
that a soundness statement for a SUB-logic (e.g. without the complex-number
axioms) can be stated at all.
-/

namespace ACL2.Soundness

open ACL2.Logic (Provable formulaAxioms termAxioms
  axiomSchemaEqualityForFunctions inductionBase inductionStep inductionSteps
  inductionOrdinal inductionMeasure inductionMeasures
  callIf callImplies callNot callOP callOLessThan constNil symT lispSym acl2Sym)

variable {D : Type}

/-- The Kestrel `Provable`, with the built-in axiom sets as parameters. Rule
    for rule identical to `ACL2.Logic.Provable` (Provability.lean). -/
inductive ProvableFrom (FA : Set KFormula) (TA : Set KTerm) (Φ : Finset KFormula) :
    KFormula → Prop where
  | assumption (φ : KFormula) : φ ∈ Φ → ProvableFrom FA TA Φ φ
  | propositional (φ : KFormula) : ProvableFrom FA TA Φ (.or (.not φ) φ)
  | expansion (φ1 φ2 : KFormula) :
    ProvableFrom FA TA Φ φ2 → ProvableFrom FA TA Φ (.or φ1 φ2)
  | contraction (φ : KFormula) :
    ProvableFrom FA TA Φ (.or φ φ) → ProvableFrom FA TA Φ φ
  | associativity (φ1 φ2 φ3 : KFormula) :
    ProvableFrom FA TA Φ (.or φ1 (.or φ2 φ3)) →
    ProvableFrom FA TA Φ (.or (.or φ1 φ2) φ3)
  | cut (φ1 φ2 φ3 : KFormula) :
    ProvableFrom FA TA Φ (.or φ1 φ2) →
    ProvableFrom FA TA Φ (.or (.not φ1) φ3) →
    ProvableFrom FA TA Φ (.or φ2 φ3)
  | instantiation (φ : KFormula) (σ : KSubst) :
    ProvableFrom FA TA Φ φ → ProvableFrom FA TA Φ (φ.subst σ)
  | equalityFunc (f : KSymbol) (n : Nat) :
    ProvableFrom FA TA Φ (axiomSchemaEqualityForFunctions f n)
  | axiomFormula (φ : KFormula) : φ ∈ FA → ProvableFrom FA TA Φ φ
  | axiomTerm (t : KTerm) : t ∈ TA → ProvableFrom FA TA Φ (.neq t constNil)
  | induction (p : KTerm) (qs : List KTerm) (σss : List (List KSubst)) (m : KTerm)
      (lenProof : qs.length = σss.length) :
    ProvableFrom FA TA Φ (inductionBase p qs) →
    (∀ φ ∈ inductionSteps p qs σss lenProof, ProvableFrom FA TA Φ φ) →
    ProvableFrom FA TA Φ (inductionOrdinal m) →
    (∀ φ ∈ inductionMeasures m qs σss lenProof, ProvableFrom FA TA Φ φ) →
    ProvableFrom FA TA Φ (.neq p constNil)

/-- The Kestrel provability relation is `ProvableFrom` at the Kestrel axiom
    sets. -/
theorem provableFrom_of_provable {Φ : Finset KFormula} {φ : KFormula}
    (h : Provable Φ φ) :
    ProvableFrom (↑formulaAxioms) (↑termAxioms) Φ φ := by
  induction h with
  | assumption φ h => exact .assumption φ h
  | propositional φ => exact .propositional φ
  | expansion φ1 φ2 _ ih => exact .expansion φ1 φ2 ih
  | contraction φ _ ih => exact .contraction φ ih
  | associativity φ1 φ2 φ3 _ ih => exact .associativity φ1 φ2 φ3 ih
  | cut φ1 φ2 φ3 _ _ ih1 ih2 => exact .cut φ1 φ2 φ3 ih1 ih2
  | instantiation φ σ _ ih => exact .instantiation φ σ ih
  | equalityFunc f n => exact .equalityFunc f n
  | axiomFormula φ h => exact .axiomFormula φ (by simpa using h)
  | axiomTerm t h => exact .axiomTerm t (by simpa using h)
  | induction p qs σss m len _ _ _ _ ih1 ih2 ih3 ih4 =>
    exact .induction p qs σss m len ih1 ih2 ih3 ih4

/-- Monotonicity in the axiom sets. -/
theorem ProvableFrom.mono {FA FA' : Set KFormula} {TA TA' : Set KTerm}
    (hF : FA ⊆ FA') (hT : TA ⊆ TA') {Φ : Finset KFormula} {φ : KFormula}
    (h : ProvableFrom FA TA Φ φ) : ProvableFrom FA' TA' Φ φ := by
  induction h with
  | assumption φ h => exact .assumption φ h
  | propositional φ => exact .propositional φ
  | expansion φ1 φ2 _ ih => exact .expansion φ1 φ2 ih
  | contraction φ _ ih => exact .contraction φ ih
  | associativity φ1 φ2 φ3 _ ih => exact .associativity φ1 φ2 φ3 ih
  | cut φ1 φ2 φ3 _ _ ih1 ih2 => exact .cut φ1 φ2 φ3 ih1 ih2
  | instantiation φ σ _ ih => exact .instantiation φ σ ih
  | equalityFunc f n => exact .equalityFunc f n
  | axiomFormula φ h => exact .axiomFormula φ (hF h)
  | axiomTerm t h => exact .axiomTerm t (hT h)
  | induction p qs σss m len _ _ _ _ ih1 ih2 ih3 ih4 =>
    exact .induction p qs σss m len ih1 ih2 ih3 ih4

/-- What the induction rule needs of the structure beyond the axioms: the
    propositional reading of `IF`, `IMPLIES`, `NOT` and `T` (the rule's
    premises are built from them). Each field follows from one or two of the
    Kestrel formula axioms being valid (`propCore_of_axioms`). -/
structure PropCore (S : KStruct D) : Prop where
  if_nil : ∀ c a b, c = S.const .nil → S.fn (lispSym "IF") [c, a, b] = b
  if_non_nil : ∀ c a b, c ≠ S.const .nil → S.fn (lispSym "IF") [c, a, b] = a
  implies_iff : ∀ p q, S.fn (acl2Sym "IMPLIES") [p, q] ≠ S.const .nil ↔
    (p ≠ S.const .nil → q ≠ S.const .nil)
  not_iff : ∀ p, S.fn (lispSym "NOT") [p] ≠ S.const .nil ↔ p = S.const .nil
  t_non_nil : ∀ ρ, evalTerm S ρ symT ≠ S.const .nil

/-- The measure order of the induction rule, read in the structure:
    `a` is `O<`-below `b` and both are `O-P` ordinals. -/
def OrdLt (S : KStruct D) (a b : D) : Prop :=
  S.fn (acl2Sym "O-P") [a] ≠ S.const .nil ∧
  S.fn (acl2Sym "O-P") [b] ≠ S.const .nil ∧
  S.fn (acl2Sym "O<") [a, b] ≠ S.const .nil

theorem evalTerm_and_non_nil (S : KStruct D) (hS : PropCore S) (ρ : Valuation D) :
    ∀ ts : List KTerm, evalTerm S ρ (ACL2.Logic.Term.and ts) ≠ S.const .nil ↔
      ∀ t ∈ ts, evalTerm S ρ t ≠ S.const .nil
  | [] => by simpa [ACL2.Logic.Term.and] using hS.t_non_nil ρ
  | [t] => by simp [ACL2.Logic.Term.and]
  | t :: u :: ts => by
    have ih := evalTerm_and_non_nil S hS ρ (u :: ts)
    have hdef : ACL2.Logic.Term.and (t :: u :: ts) =
        callIf t (ACL2.Logic.Term.and (u :: ts)) constNil := by
      simp [ACL2.Logic.Term.and]
    rw [hdef]
    simp only [callIf, evalTerm_call, List.map_cons, List.map_nil, evalTerm_const]
    by_cases ht : evalTerm S ρ t = S.const .nil
    · rw [hS.if_nil _ _ _ ht]
      simp [ht]
    · rw [hS.if_non_nil _ _ _ ht, ih]
      simp [ht]

private theorem mem_zip_of_mem_left {α β : Type} :
    ∀ (l : List α) (l' : List β), l.length = l'.length →
      ∀ a ∈ l, ∃ b, (a, b) ∈ l.zip l'
  | [], _, _, a, h => by simp at h
  | _ :: _, [], hlen, _, _ => by simp at hlen
  | x :: xs, y :: ys, hlen, a, h => by
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨y, by simp⟩
    · obtain ⟨b, hb⟩ := mem_zip_of_mem_left xs ys (by simpa using hlen) a h
      exact ⟨b, by simp [hb]⟩

private theorem mem_zipWith_of_mem_zip {α β γ : Type} (f : α → β → γ) :
    ∀ (l : List α) (l' : List β) (a : α) (b : β), (a, b) ∈ l.zip l' →
      f a b ∈ List.zipWith f l l'
  | [], _, _, _, h => by simp at h
  | _ :: _, [], _, _, h => by simp at h
  | x :: xs, y :: ys, a, b, h => by
    simp only [List.zip_cons_cons, List.mem_cons, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩ | h
    · simp
    · simp [mem_zipWith_of_mem_zip f xs ys a b h]

/-- Soundness of the Kestrel rules in a structure `S`, for any axiom sets
    that `S` validates. -/
theorem soundness_from (S : KStruct D) {FA : Set KFormula} {TA : Set KTerm}
    (hFA : ∀ φ ∈ FA, Valid S φ) (hTA : ∀ t ∈ TA, TermValid S t)
    (hcore : PropCore S) (hwf : WellFounded (OrdLt S))
    {Φ : Finset KFormula} (hΦ : ∀ ψ ∈ Φ, Valid S ψ)
    {φ : KFormula} (h : ProvableFrom FA TA Φ φ) : Valid S φ := by
  induction h with
  | assumption φ h => exact hΦ φ h
  | propositional φ => intro ρ; simpa using (Classical.em (Holds S ρ φ)).symm
  | expansion φ1 φ2 _ ih => intro ρ; exact Or.inr (ih ρ)
  | contraction φ _ ih => intro ρ; exact (ih ρ).elim id id
  | associativity φ1 φ2 φ3 _ ih =>
    intro ρ
    rcases ih ρ with h | h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)
    · exact Or.inr h
  | cut φ1 φ2 φ3 _ _ ih1 ih2 =>
    intro ρ
    rcases ih1 ρ with h | h
    · rcases ih2 ρ with h' | h'
      · exact absurd h h'
      · exact Or.inr h'
    · exact Or.inl h
  | instantiation φ σ _ ih => intro ρ; exact (holds_subst S ρ σ φ).mpr (ih _)
  | equalityFunc f n =>
    intro ρ
    simp only [axiomSchemaEqualityForFunctions]
    rw [holds_impList]
    intro hyp
    simp only [holds_eq, evalTerm_call, List.map_map]
    congr 1
    apply List.map_congr_left
    intro i hi
    exact hyp _ (List.mem_map.mpr ⟨i, hi, rfl⟩)
  | axiomFormula φ h => exact hFA φ h
  | axiomTerm t h => intro ρ; simpa using hTA t h ρ
  | induction p qs σss m len _ _ _ _ ihBase ihSteps ihOrd ihMeas =>
    -- read the four premise families semantically
    have hBase : ∀ ρ, (∀ q ∈ qs, evalTerm S ρ q = S.const .nil) →
        evalTerm S ρ p ≠ S.const .nil := by
      intro ρ hq
      have := ihBase ρ
      simp only [inductionBase, holds_neq, callImplies, evalTerm_call, List.map_cons,
        List.map_nil, evalTerm_const] at this
      refine (hcore.implies_iff _ _).mp this ?_
      rw [evalTerm_and_non_nil S hcore]
      intro t ht
      obtain ⟨q, hqm, rfl⟩ := List.mem_map.mp ht
      simp only [callNot, evalTerm_call, List.map_cons, List.map_nil]
      exact (hcore.not_iff _).mpr (hq q hqm)
    have hStep : ∀ q σs, (q, σs) ∈ qs.zip σss → ∀ ρ,
        evalTerm S ρ q ≠ S.const .nil →
        (∀ σ ∈ σs, evalTerm S (substVal S ρ σ) p ≠ S.const .nil) →
        evalTerm S ρ p ≠ S.const .nil := by
      intro q σs hmem ρ hq hσ
      have hin : inductionStep p q σs ∈ inductionSteps p qs σss len :=
        mem_zipWith_of_mem_zip (fun q σs => inductionStep p q σs) qs σss q σs hmem
      have := ihSteps _ hin ρ
      simp only [inductionStep, holds_neq, callImplies, evalTerm_call, List.map_cons,
        List.map_nil, evalTerm_const] at this
      refine (hcore.implies_iff _ _).mp this ?_
      rw [evalTerm_and_non_nil S hcore]
      intro t ht
      rcases List.mem_cons.mp ht with rfl | ht
      · exact hq
      · obtain ⟨σ, hσm, rfl⟩ := List.mem_map.mp ht
        rw [evalTerm_subst]
        exact hσ σ hσm
    have hOrd : ∀ ρ, S.fn (acl2Sym "O-P") [evalTerm S ρ m] ≠ S.const .nil := by
      intro ρ
      simpa [inductionOrdinal, callOP] using ihOrd ρ
    have hMeas : ∀ q σs, (q, σs) ∈ qs.zip σss → ∀ σ ∈ σs, ∀ ρ,
        evalTerm S ρ q ≠ S.const .nil →
        OrdLt S (evalTerm S (substVal S ρ σ) m) (evalTerm S ρ m) := by
      intro q σs hmem σ hσ ρ hq
      have hin : inductionMeasure m q σ ∈ inductionMeasures m qs σss len := by
        simp only [inductionMeasures, List.mem_flatten]
        exact ⟨σs.map (inductionMeasure m q),
          mem_zipWith_of_mem_zip (fun q σs => σs.map (inductionMeasure m q)) qs σss q σs hmem,
          List.mem_map.mpr ⟨σ, hσ, rfl⟩⟩
      have := ihMeas _ hin ρ
      simp only [inductionMeasure, holds_neq, callImplies, callOLessThan, evalTerm_call,
        List.map_cons, List.map_nil, evalTerm_const, evalTerm_subst] at this
      exact ⟨hOrd _, hOrd _, (hcore.implies_iff _ _).mp this hq⟩
    -- well-founded induction on the measure's value
    intro ρ
    simp only [holds_neq, evalTerm_const]
    have key : ∀ d : D, ∀ ρ, evalTerm S ρ m = d → evalTerm S ρ p ≠ S.const .nil := by
      intro d
      induction d using hwf.induction with
      | _ d ih =>
        intro ρ hd
        by_cases hex : ∃ q ∈ qs, evalTerm S ρ q ≠ S.const .nil
        · obtain ⟨q, hqm, hq⟩ := hex
          obtain ⟨σs, hz⟩ := mem_zip_of_mem_left qs σss len q hqm
          refine hStep q σs hz ρ hq ?_
          intro σ hσ
          exact ih _ (hd ▸ hMeas q σs hz σ hσ ρ hq) _ rfl
        · refine hBase ρ ?_
          intro q hqm
          by_contra hne
          exact hex ⟨q, hqm, hne⟩
    exact key _ ρ rfl

/-- Soundness of Kestrel `Provable` (their full axiom sets). -/
theorem soundness_of_models (S : KStruct D)
    (hFA : ∀ φ ∈ formulaAxioms, Valid S φ) (hTA : ∀ t ∈ termAxioms, TermValid S t)
    (hcore : PropCore S) (hwf : WellFounded (OrdLt S))
    {Φ : Finset KFormula} (hΦ : ∀ ψ ∈ Φ, Valid S ψ)
    {φ : KFormula} (h : Provable Φ φ) : Valid S φ :=
  soundness_from S (FA := ↑formulaAxioms) (TA := ↑termAxioms)
    (fun φ h => hFA φ (by simpa using h)) (fun t h => hTA t (by simpa using h))
    hcore hwf hΦ (provableFrom_of_provable h)

end ACL2.Soundness
