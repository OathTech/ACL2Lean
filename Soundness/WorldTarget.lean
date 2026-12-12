import Soundness.Translate
import Soundness.WorldCompat

/-!
# Target statements for a world with book-defined functions

The Kestrel logic has no definitional principle: a defun's defining
equation can only be a member of the hypothesis set `Φ` of `Provable Φ φ`.
The statements here take `Φ` to be definitional axioms of a world `w` and
conclude validity in `worldStruct w symFull`, the model of
`Soundness/SymTarget.lean` with the world's total functions interpreted by
the values `evalOpt` converges to.

In order:

1. `soundness_world_of`, `soundness_world_interp`: for every interpretation
   meeting the three assumptions after the override, and for every reading
   `interp kestrelImports base`.
2. `soundness_world`, `soundness_world_defAxioms`: at `symFull`, for any
   set of definitional axioms (`IsDefAxiom`) and for the computed set
   `defAxioms w tot`.
3. `world_holds_not_refutable`, `world_defAxioms_not_refutable`:
   non-refutation.
4. `provable_evalOpt_world`, `provable_evalOpt_translate`: the evaluator
   form, generalising `provable_evalOpt_defs`.
5. `valid_of_evTrue`, `replayed_not_refutable`: from a replayed statement
   (an `evalOpt` convergence fact in every environment) to validity of its
   translation, and so to non-refutation.

Hypotheses throughout: `WorldOK w` (`Soundness/WorldStruct.lean`; decidable
sufficient condition `WorldCheck`, `Soundness/WorldCompat.lean`) and
totality in `w` of every function whose defining equation is used. Nothing
is claimed for a function that is not total in `w`, nor for constrained
functions (`encapsulate`, `defchoose`), which have no world entry.
-/

namespace ACL2.Soundness

open ACL2.Logic (Provable constNil)
open SymInterp

variable {w : World}

/-! ## 1. Soundness, for every suitable interpretation -/

/-- Soundness in `worldStruct w sym` for every `sym` whose override by the
    world still meets the three assumptions of `soundness_full`: every
    formula the Kestrel logic proves from definitional axioms of `w` is
    valid. -/
theorem soundness_world_of (hw : WorldOK w) (sym : SymPrims) [SymLayer (worldSym w sym)]
    [BadAtomLeqInterp (worldSym w sym)] [SymPkgAxioms (worldSym w sym)]
    {Φ : Finset KFormula} (hΦ : ∀ ψ ∈ Φ, IsDefAxiom w (worldStruct w sym) ψ) {φ : KFormula}
    (h : Provable Φ φ) : Valid (worldStruct w sym) φ :=
  soundness_full (worldSym w sym) (fun ψ hψ => defAxiom_valid hw sym (hΦ ψ hψ)) h

/-- The same for every reading `interp kestrelImports base` of the
    symbol/package primitives over a `base` that reads `BAD-ATOM<=` as a
    Boolean: the override keeps the three assumptions. -/
theorem soundness_world_interp (hw : WorldOK w) (base : SymPrims) [BadAtomLeqInterp base]
    {Φ : Finset KFormula}
    (hΦ : ∀ ψ ∈ Φ, IsDefAxiom w (worldStruct w (interp kestrelImports base)) ψ) {φ : KFormula}
    (h : Provable Φ φ) : Valid (worldStruct w (interp kestrelImports base)) φ :=
  have := symLayer_worldSym hw base
  have := badAtomLeq_worldSym_interp hw base
  have := symPkgAxioms_worldSym hw base
  soundness_world_of hw _ hΦ h

/-! ## 2. The headline -/

theorem symLayer_worldSym_symFull (hw : WorldOK w) : SymLayer (worldSym w symFull) :=
  symLayer_worldSym hw symWitness

/-- SOUNDNESS WITH BOOK-DEFINED FUNCTIONS. For a world `w` satisfying
    `WorldOK` and a set `Φ` of definitional axioms of `w` (`IsDefAxiom`:
    `f(xs) = B` for a function total in `w` whose body `B` denotes), every
    formula the Kestrel logic proves from `Φ` is valid in
    `worldStruct w symFull`: the project's value universe and primitives,
    `symFull`'s reading of the symbol/package primitives, and the world's
    total functions as `evalOpt` computes them. -/
theorem soundness_world (hw : WorldOK w) {Φ : Finset KFormula}
    (hΦ : ∀ ψ ∈ Φ, IsDefAxiom w (worldStruct w symFull) ψ) {φ : KFormula}
    (h : Provable Φ φ) : Valid (worldStruct w symFull) φ :=
  soundness_world_interp hw symWitness hΦ h

/-- The headline with `Φ` computed from the world: `defAxioms w tot`, the
    translated defining equations of the functions listed in `tot`, each of
    which must be total in `w`. -/
theorem soundness_world_defAxioms (hw : WorldOK w) {tot : List (String × Nat)}
    (htot : ∀ p ∈ tot, Total w p.1 p.2) {φ : KFormula}
    (h : Provable (defAxioms w tot) φ) : Valid (worldStruct w symFull) φ :=
  have := symLayer_worldSym_symFull hw
  soundness_world hw (fun _ hψ => defAxioms_isDefAxiom hw symFull htot hψ) h

/-! ## 3. Non-refutation -/

/-- A formula that holds in `worldStruct w symFull` at even one valuation
    has no refutation from definitional axioms of `w`. -/
theorem world_holds_not_refutable (hw : WorldOK w) {Φ : Finset KFormula}
    (hΦ : ∀ ψ ∈ Φ, IsDefAxiom w (worldStruct w symFull) ψ) {φ : KFormula}
    {ρ : Valuation SExpr} (hφ : Holds (worldStruct w symFull) ρ φ) : ¬ Provable Φ (.not φ) :=
  fun h => soundness_world hw hΦ h ρ hφ

/-- The same from the computed axiom set. -/
theorem world_defAxioms_not_refutable (hw : WorldOK w) {tot : List (String × Nat)}
    (htot : ∀ p ∈ tot, Total w p.1 p.2) {φ : KFormula} {ρ : Valuation SExpr}
    (hφ : Holds (worldStruct w symFull) ρ φ) : ¬ Provable (defAxioms w tot) (.not φ) :=
  fun h => soundness_world_defAxioms hw htot h ρ hφ

/-! ## 4. The evaluator form -/

/-- If the Kestrel logic proves `t ≠ NIL` from definitional axioms of `w`,
    and every call in `t` is a 3-argument `IF`, an evaluator builtin, or a
    function `w` defines that is total in `w` (`EvaluableIn w t`), then
    `evalOpt` converges on `t` in `w` to a non-`NIL` value, in every
    environment that binds `t`'s variables, which must be legal variables
    (`LegalVars t`). This is `provable_evalOpt_defs`
    with book functions: `EvaluableDefs t → EvaluableIn w t` in a world
    holding ACL2's definitions (`EvaluableDefs.toIn`). -/
theorem provable_evalOpt_world (hw : WorldOK w) {Φ : Finset KFormula}
    (hΦ : ∀ ψ ∈ Φ, IsDefAxiom w (worldStruct w symFull) ψ) {t : KTerm} (ht : EvaluableIn w t)
    (hlv : LegalVars t) (h : Provable Φ (.neq t constNil))
    (env : Env) (henv : ∀ x ∈ termVars t, ∃ v, env.get? (toSym x) = some v) :
    ∃ N, ∀ f ≥ N, ∃ v, evalOpt f w env (toSExpr t) = some v ∧ v ≠ SExpr.nil := by
  let ρ : Valuation SExpr := fun x => (env.get? (toSym x)).getD SExpr.nil
  have hρ : ∀ x ∈ termVars t, env.get? (toSym x) = some (ρ x) := by
    intro x hx
    obtain ⟨v, hv⟩ := henv x hx
    simp [ρ, hv]
  obtain ⟨N, hN⟩ := bridge_world hw symFull t ht hlv ρ env hρ
  have hv := soundness_world hw hΦ h ρ
  simp only [holds_neq, evalTerm_const] at hv
  exact ⟨N, fun f hf => ⟨_, hN f hf, hv⟩⟩

/-- The same for a logged term `b` and its translation `B`: if the Kestrel
    logic proves `B ≠ NIL` from `defAxioms w tot`, then `evalOpt` converges
    on `b` itself to a non-`NIL` value. -/
theorem provable_evalOpt_translate (hw : WorldOK w) {tot : List (String × Nat)}
    (htot : ∀ p ∈ tot, Total w p.1 p.2) {b : SExpr} {B : KTerm}
    (hB : translate w tot b = some B) (h : Provable (defAxioms w tot) (.neq B constNil))
    (env : Env) (henv : ∀ x ∈ termVars B, ∃ v, env.get? (toSym x) = some v) :
    ∃ N, ∀ f ≥ N, ∃ v, evalOpt f w env b = some v ∧ v ≠ SExpr.nil := by
  have := symLayer_worldSym_symFull hw
  let ρ : Valuation SExpr := fun x => (env.get? (toSym x)).getD SExpr.nil
  have hρ : ∀ x ∈ termVars B, env.get? (toSym x) = some (ρ x) := by
    intro x hx
    obtain ⟨v, hv⟩ := henv x hx
    simp [ρ, hv]
  obtain ⟨N, hN⟩ := translate_denotes hw symFull htot hB ρ env hρ
  have hv := soundness_world_defAxioms hw htot h ρ
  simp only [holds_neq, evalTerm_const] at hv
  exact ⟨N, fun f hf => ⟨_, hN f hf, hv⟩⟩

/-! ## 5. From a replayed statement to non-refutation -/

/-- An environment binding the listed variables as `ρ` values them, when no
    two of them are the same evaluator symbol. -/
theorem lookup_valuation (ρ : Valuation SExpr) (x : KSymbol) : ∀ l : List KSymbol,
    (∀ y ∈ l, toSym x = toSym y → x = y) → x ∈ l →
      (l.map fun y => (toSym y, ρ y)).lookup (toSym x) = some (ρ x)
  | [], _, hx => by cases hx
  | y :: l, hinj, hx => by
    by_cases hxy : toSym x = toSym y
    · have := hinj y List.mem_cons_self hxy
      subst this
      simp
    · have hb : (toSym x == toSym y) = false := by simpa using hxy
      have hx' : x ∈ l := by
        rcases List.mem_cons.mp hx with rfl | h
        · exact absurd rfl hxy
        · exact h
      simp only [List.map_cons, List.lookup, hb]
      exact lookup_valuation ρ x l (fun z hz => hinj z (List.mem_cons_of_mem _ hz)) hx'

/-- If `evalOpt` converges on `b` to a non-`NIL` value in EVERY environment
    (the form of a replayed statement), and `B` denotes `b`, then `B ≠ NIL`
    is valid. `hinj`: no two variables of `B` are the same evaluator symbol
    (the structure's valuations tell symbols apart by package, an
    environment does not). It is decidable for a given `B` and is checked
    per instance; that it holds of every term `translate` returns (whose
    variables are all `ksym` of a name) is expected and not proved.

    `hev` quantifies over EVERY environment, as the replayed statements do;
    that is satisfiable because `evalOptStep` reads an unbound variable as
    `NIL`. If the evaluator comes to refuse unbound variables, this
    hypothesis and the replayed statements have to change together. -/
theorem valid_of_evTrue {S : KStruct SExpr} (hnil : S.const .nil = SExpr.nil) {b : SExpr}
    {B : KTerm} (hD : Denotes w S b B)
    (hinj : ∀ x ∈ termVars B, ∀ y ∈ termVars B, toSym x = toSym y → x = y)
    (hev : ∀ env : Env, ∃ N, ∀ f ≥ N, ∃ v, evalOpt f w env b = some v ∧ v ≠ SExpr.nil) :
    Valid S (.neq B constNil) := by
  intro ρ
  let env : Env := ⟨(termVars B).map fun y => (toSym y, ρ y)⟩
  obtain ⟨N1, h1⟩ := hD ρ env (fun x hx => lookup_valuation ρ x _ (fun y hy => hinj x hx y hy) hx)
  obtain ⟨N2, h2⟩ := hev env
  obtain ⟨v, hv, hne⟩ := h2 (max N1 N2) (by omega)
  rw [h1 (max N1 N2) (by omega)] at hv
  obtain rfl := Option.some.inj hv
  simpa only [holds_neq, evalTerm_const, hnil] using hne

/-- A REPLAYED STATEMENT CANNOT BE REFUTED. Let `b` be a statement that
    `evalOpt` evaluates to non-`NIL` in every environment of `w` (what the
    replay proves), and `B` its translation. Then the Kestrel logic, from
    the definitional axioms `defAxioms w tot`, proves neither `B = NIL` nor
    the negation of `B ≠ NIL`. -/
theorem replayed_not_refutable (hw : WorldOK w) {tot : List (String × Nat)}
    (htot : ∀ p ∈ tot, Total w p.1 p.2) {b : SExpr} {B : KTerm}
    (hB : translate w tot b = some B)
    (hinj : ∀ x ∈ termVars B, ∀ y ∈ termVars B, toSym x = toSym y → x = y)
    (hev : ∀ env : Env, ∃ N, ∀ f ≥ N, ∃ v, evalOpt f w env b = some v ∧ v ≠ SExpr.nil) :
    ¬ Provable (defAxioms w tot) (.eq B constNil) ∧
      ¬ Provable (defAxioms w tot) (.not (.neq B constNil)) := by
  have := symLayer_worldSym_symFull hw
  have hvalid : Valid (worldStruct w symFull) (.neq B constNil) :=
    valid_of_evTrue rfl (translate_denotes hw symFull htot hB) hinj hev
  refine ⟨fun h => ?_, fun h => ?_⟩
  · exact hvalid (fun _ => SExpr.nil) (soundness_world_defAxioms hw htot h _)
  · exact soundness_world_defAxioms hw htot h (fun _ => SExpr.nil) (hvalid _)

end ACL2.Soundness
