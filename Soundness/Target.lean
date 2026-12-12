import Soundness.Symbols
import Soundness.Ordinal
import Soundness.Bridge
import Soundness.BridgeDefs

/-!
# Target statements: this project's model versus the Kestrel ACL2 logic

The statements that hold for EVERY interpretation `sym` of the function
symbols the model has nothing to say about, under stated assumptions on
`sym`. The unconditional headline (soundness for the full Kestrel logic, in
the structure `ourStruct symFull`) is in `Soundness/SymTarget.lean`, which
exhibits an interpretation meeting all the assumptions. In order:

1. `soundness_fails_without_list`: soundness for the Kestrel logic FAILS in
   `ourStruct sym` whenever the term `'LIST` does not denote the model's
   `LIST` symbol. (Until 2026-12-11 this file had `full_soundness_false`,
   "soundness fails for every `sym`"; that statement is now FALSE, by
   `soundness_symFull`, and is gone. See the theorem's comment.)
2. `soundness_fragment` / `soundness_fragment_exists`: soundness for the
   Kestrel logic minus the 20 symbol/package axioms (`provedTermAxioms`: 67
   of the 87 term axioms, with all 33 formula axioms and all 11 rules), for
   every `sym` with `SymLayer` and `BadAtomLeqInterp`. No Kestrel axiom is
   refuted: there is no third class.
3. `soundness_full`: soundness for the FULL Kestrel logic (Kestrel's own
   `Provable`: all 33 formula axioms, all 87 term axioms, all 11 rules), for
   every `sym` that in addition satisfies the 20 symbol/package axioms
   (`SymPkgAxioms`). `symFull` in `Soundness/SymTarget.lean` is one.
4. `fragment_provable_evalOpt` / `full_provable_evalOpt`: the same two
   results read back in the project's evaluator `evalOpt`, through `bridge`
   (`Soundness/Bridge.lean`): empty world, terms over `IF` and the builtins.
5. `fragment_provable_evalOpt_defs` / `full_provable_evalOpt_defs`: the same
   again, through `bridge_defs` (`Soundness/BridgeDefs.lean`), in any world
   holding ACL2's own definitions of the Kestrel-defined functions and for
   terms that may call 15 of those 16 — `evalOpt` runs the definitions. The
   agreement theorems behind it are in `Soundness/Agree.lean`;
   `MEMBER-SYMBOL-NAME` is excluded because the evaluator does not converge
   on it (`memberSymbolName_diverges`).
-/

namespace ACL2.Soundness

open ACL2.Logic (Provable formulaAxioms termAxioms lispSym acl2Sym)
open ACL2.Logic

/-! ## The assumptions on `sym` other than `SymPkgAxioms` are satisfiable -/

/-- A minimal interpretation of the missing primitives that satisfies
    `SymLayer` and `BadAtomLeqInterp`: `INTERN-IN-PACKAGE-OF-SYMBOL` maps
    the four names the Kestrel axioms spell out to our values for those
    symbols, `BAD-ATOM<=` is `T`; everything else is `NIL`. It does NOT satisfy `SymPkgAxioms`. -/
def symWitness : SymPrims := fun f args =>
  if kname f = "INTERN-IN-PACKAGE-OF-SYMBOL" then
    match args with
    | [.atom (.string s), _] =>
      if s = "T".toList.map Char.toUInt8 then SExpr.t
      else if s = "NIL".toList.map Char.toUInt8 then SExpr.nil
      else if s = "LIST".toList.map Char.toUInt8 then symListVal
      else if s = "STRING".toList.map Char.toUInt8 then symStringVal
      else SExpr.nil
    | _ => SExpr.nil
  else if kname f = "BAD-ATOM<=" then SExpr.t
  else SExpr.nil

instance : SymLayer symWitness where
  t := by intro ρ; simp only [symT, Term.symbol, ksimp, evalTerm_string]; decide
  nil := by intro ρ; simp only [symNil, Term.symbol, ksimp, evalTerm_string]; decide
  list := by intro ρ; simp only [symList, Term.symbol, ksimp, evalTerm_string]; decide
  string := by intro ρ; simp only [symString, Term.symbol, ksimp, evalTerm_string]; decide

instance : BadAtomLeqInterp symWitness where
  badAtomLeq := by
    intro a b
    have h3 : kname (acl2Sym "BAD-ATOM<=") = "BAD-ATOM<=" := by decide
    simp [symWitness, h3]

/-! ## The propositional core -/

theorem ourPropCore (sym : SymPrims) [SymLayer sym] : PropCore (ourStruct sym) where
  if_nil := by intro c a b h; simp only [ksimp] at h ⊢; simp [h]
  if_non_nil := by intro c a b h; simp only [ksimp] at h ⊢; cases c <;> simp_all
  implies_iff := by intro p q; simp only [ksimp]; cases p <;> cases q <;> simp
  not_iff := by intro p; simp only [ksimp]; cases p <;> simp
  t_non_nil := by intro ρ; simp only [ksimp]; simp

/-! ## 1. Where soundness fails: `'LIST` must denote the model's `LIST` -/

/-- The term `'LIST` is closed: its value does not depend on the valuation. -/
theorem symList_closed (sym : SymPrims) (ρ ρ' : Valuation SExpr) :
    evalTerm (ourStruct sym) ρ symList = evalTerm (ourStruct sym) ρ' symList := by
  simp only [symList, Term.symbol, ksimp, evalTerm_string]

/-- WHERE SOUNDNESS FAILS. For every interpretation `sym` of the symbols our
    model lacks under which the term `'LIST` does NOT denote the model's
    `LIST` symbol, the Kestrel logic proves (from no assumptions) a formula
    that is not valid in `ourStruct sym`: the definitional axiom of
    `LENGTH`, false at `"a"` (the model's `LENGTH` coerces with its own
    `LIST`). So the `SymLayer.list` assumption of the soundness theorems
    cannot be dropped.

    History. This was `full_soundness_false`, stated for EVERY `sym`
    (`¬ ∀ φ, Provable ∅ φ → Valid (ourStruct sym) φ` with no hypothesis),
    and proved from a refuted axiom: `square-of-i` until complex numbers
    were modelled (BUG-009), then `coerce-inverse-2` until strings became
    byte lists (BUG-028). With both fixed that statement is false:
    `soundness_symFull` (`Soundness/SymTarget.lean`) proves soundness for
    `symFull`. The hypothesis `hl` is what remains true of it. -/
theorem soundness_fails_without_list (sym : SymPrims)
    (hl : evalTerm (ourStruct sym) (fun _ => SExpr.nil) symList ≠ symListVal) :
    ¬ ∀ φ : KFormula, Provable ∅ φ → Valid (ourStruct sym) φ := by
  intro h
  have hp : Provable ∅ axiomLengthDef := Provable.axiomFormula _ (by simp [formulaAxioms])
  have := h _ hp (fun _ => strLit "a")
  simp only [axiomLengthDef, ksimp] at this
  rw [symList_closed sym _ (fun _ => SExpr.nil)] at this
  generalize evalTerm (ourStruct sym) (fun _ => SExpr.nil) symList = v at hl this
  have hb : (v == symListVal) = false := by simpa using hl
  have e1 : Ext.length (strLit "a") = intVal 1 := by decide
  rw [e1] at this
  simp [Logic.coerce, hb, Logic.len] at this

/-! ## 2. The axiom sets -/

/-- The 20 Kestrel term axioms about the symbol/package layer — exactly the
    fields of `SymPkgAxioms`. -/
def symPkgTermAxioms : Finset KTerm :=
  {axiomSymbolPackageNamePkgWitnessName,
   axiomSymbolNamePkgWitness,
   axiomStringpSymbolNameAndPackageName,
   axiomSymbolpInternInPackageOfSymbol,
   axiomInternInPackageOfSymbolSymbolName,
   axiomSymbolNameInternInPackageOfSymbol,
   axiomLispPackage,
   axiomKeywordPackage,
   axiomAcl2Package,
   axiomAcl2InputChannelPackage,
   axiomAcl2OutputChannelPackage,
   axiomSymbolPackageNameInternInPackageOfSymbol,
   axiomInternInPackageOfSymbolIsIdentity,
   axiomCompletionOfInternInPackageOfSymbol,
   axiomCompletionOfSymbolName,
   axiomCompletionOfSymbolPackageName,
   axiomCompletionOfPkgImports,
   axiomSymbolListpPkgImports,
   axiomNoDuplicatespEqPkgImports,
   axiomSymbolpPkgWitness}

/-- The Kestrel term axioms minus the 20 symbol/package axioms (67 axioms):
    the ones valid in our model whatever the symbol/package primitives are
    read as. (No Kestrel term axiom is refuted, so there is no further
    exclusion; `refutedTermAxioms` and `coreTermAxioms` are gone.) -/
def provedTermAxioms : Set KTerm := ↑termAxioms \ ↑symPkgTermAxioms

/-- All 33 Kestrel formula axioms are valid in our model. Assembly only: one
    case per axiom, each closed by its `ax_X` (`Soundness/Axioms.lean`). -/
theorem formulaAxioms_valid (sym : SymPrims) [SymLayer sym] :
    ∀ φ ∈ formulaAxioms, Valid (ourStruct sym) φ := by
  intro φ h
  simp only [formulaAxioms, Finset.mem_insert, Finset.mem_singleton] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ax_EqualityForEqual sym
  · exact ax_Reflexivity sym
  · exact ax_TIsNotNil sym
  · exact ax_EqualDefT sym
  · exact ax_EqualDefNil sym
  · exact ax_IfDefNil sym
  · exact ax_IfDefNotNil sym
  · exact ax_NotDef sym
  · exact ax_ImpliesDef sym
  · exact ax_IffDef sym
  · exact ax_BooleanpDef sym
  · exact ax_Acl2NumberpDef sym
  · exact ax_FixDef sym
  · exact ax_CharacterListpDef sym
  · exact ax_MemberSymbolNameDef sym
  · exact ax_AtomDef sym
  · exact ax_MakeCharacterListDef sym
  · exact ax_NatpDef sym
  · exact ax_PospDef sym
  · exact ax_OFinpDef sym
  · exact ax_OFirstExptDef sym
  · exact ax_OFirstCoeffDef sym
  · exact ax_ORstDef sym
  · exact ax_OLessThanDef sym
  · exact ax_OPDef sym
  · exact ax_LenDef sym
  · exact ax_LengthDef sym
  · exact ax_IntegerAbsDef sym
  · exact ax_Acl2CountDef sym
  · exact ax_SymbolListpDef sym
  · exact ax_MemberEqualDef sym
  · exact ax_NoDuplicatespEqualDef sym
  · exact ax_BadAtomDef sym

/-- The 67 term axioms of `provedTermAxioms` are valid in our model, for any
    `sym` that denotes `T`/`NIL`/`LIST`/`STRING` as the model does and
    interprets `BAD-ATOM<=` as `BadAtomLeqInterp` says. One
    case per Kestrel term axiom, in their order. -/
theorem provedTermAxioms_valid (sym : SymPrims) [SymLayer sym] [BadAtomLeqInterp sym] :
    ∀ t ∈ provedTermAxioms, TermValid (ourStruct sym) t := by
  intro t ht
  obtain ⟨h, hsym⟩ := ht
  simp only [termAxioms, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
    Set.mem_singleton_iff] at h
  simp only [Finset.mem_coe] at h hsym
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ax_BooleanValuedFunctions sym
  · exact ax_DisjointComplexRationalpAndRationalp sym
  · exact ax_IntegerImpliesRational sym
  · exact ax_Disjointness sym
  · exact ax_Closure sym
  · exact ax_AssociativityOfPlus sym
  · exact ax_CommutativityOfPlus sym
  · exact ax_UnicityOf0 sym
  · exact ax_InverseOfPlus sym
  · exact ax_AssociativityOfTimes sym
  · exact ax_CommutativityOfTimes sym
  · exact ax_UnicityOf1 sym
  · exact ax_InverseOfTimes sym
  · exact ax_Distributivity sym
  · exact ax_LessThanOnOthers sym
  · exact ax_Zero sym
  · exact ax_Trichotomy sym
  · exact ax_Positive sym
  · exact ax_RationalImplies1 sym
  · exact ax_RationalImplies2 sym
  · exact ax_ComplexImplies1 sym
  · exact ax_ComplexDefinition sym
  · exact ax_SquareOfI sym
  · exact ax_NonzeroImagpart sym
  · exact ax_RealpartImagpartElim sym
  · exact ax_RealpartComplex sym
  · exact ax_ImagpartComplex sym
  · exact ax_NonnegativeProduct sym
  · exact ax_Integer0 sym
  · exact ax_Integer1 sym
  · exact ax_0LessThan1 sym
  · exact ax_IntegerStep sym
  · exact ax_LowestTerms sym
  · exact ax_ConspCons sym
  · exact ax_CarCdrElim sym
  · exact ax_CarCons sym
  · exact ax_CdrCons sym
  · exact ax_CharCodeType sym
  · exact ax_CodeCharType sym
  · exact ax_CodeCharCharCodeIsIdentity sym
  · exact ax_CharCodeCodeCharIsIdentity sym
  · exact ax_CoerceInverse1 sym
  · exact ax_CoerceInverse2 sym
  · exact ax_StringpCoerce sym
  · exact ax_CharacterListpCoerce sym
  · exact absurd (by simp [symPkgTermAxioms]) hsym
  · exact absurd (by simp [symPkgTermAxioms]) hsym
  · exact ax_NilSymbol sym
  · exact ax_StringSymbol sym
  · exact absurd (by simp [symPkgTermAxioms]) hsym
  · exact absurd (by simp [symPkgTermAxioms]) hsym
  · exact absurd (by simp [symPkgTermAxioms]) hsym
  · exact absurd (by simp [symPkgTermAxioms]) hsym
  · exact absurd (by simp [symPkgTermAxioms]) hsym
  · exact absurd (by simp [symPkgTermAxioms]) hsym
  · exact absurd (by simp [symPkgTermAxioms]) hsym
  · exact absurd (by simp [symPkgTermAxioms]) hsym
  · exact absurd (by simp [symPkgTermAxioms]) hsym
  · exact absurd (by simp [symPkgTermAxioms]) hsym
  · exact absurd (by simp [symPkgTermAxioms]) hsym
  · exact ax_CompletionOfPlus sym
  · exact ax_CompletionOfTimes sym
  · exact ax_CompletionOfUnaryMinus sym
  · exact ax_CompletionOfUnarySlash sym
  · exact ax_CompletionOfLessThan sym
  · exact ax_CompletionOfCar sym
  · exact ax_CompletionOfCdr sym
  · exact ax_CompletionOfCharCode sym
  · exact ax_CompletionOfCodeChar sym
  · exact ax_CompletionOfComplex sym
  · exact ax_CompletionOfCoerce sym
  · exact ax_CompletionOfDenominator sym
  · exact ax_CompletionOfImagpart sym
  · exact absurd (by simp [symPkgTermAxioms]) hsym
  · exact ax_CompletionOfNumerator sym
  · exact ax_CompletionOfRealpart sym
  · exact absurd (by simp [symPkgTermAxioms]) hsym
  · exact absurd (by simp [symPkgTermAxioms]) hsym
  · exact ax_Acl2CountType sym
  · exact absurd (by simp [symPkgTermAxioms]) hsym
  · exact absurd (by simp [symPkgTermAxioms]) hsym
  · exact absurd (by simp [symPkgTermAxioms]) hsym
  · exact absurd (by simp [symPkgTermAxioms]) hsym
  · exact ax_BooleanpBadAtomLeq sym
  · exact ax_BadAtomLeqAntisymmetric sym
  · exact ax_BadAtomLeqTransitive sym
  · exact ax_BadAtomLeqTotal sym

/-- The 20 symbol/package axioms are valid under the assumption
    `SymPkgAxioms` (which says exactly that). -/
theorem symPkgTermAxioms_valid (sym : SymPrims) [SymPkgAxioms sym] :
    ∀ t ∈ symPkgTermAxioms, TermValid (ourStruct sym) t := by
  intro t h
  simp only [symPkgTermAxioms, Finset.mem_insert, Finset.mem_singleton] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact SymPkgAxioms.ax_SymbolPackageNamePkgWitnessName
  · exact SymPkgAxioms.ax_SymbolNamePkgWitness
  · exact SymPkgAxioms.ax_StringpSymbolNameAndPackageName
  · exact SymPkgAxioms.ax_SymbolpInternInPackageOfSymbol
  · exact SymPkgAxioms.ax_InternInPackageOfSymbolSymbolName
  · exact SymPkgAxioms.ax_SymbolNameInternInPackageOfSymbol
  · exact SymPkgAxioms.ax_LispPackage
  · exact SymPkgAxioms.ax_KeywordPackage
  · exact SymPkgAxioms.ax_Acl2Package
  · exact SymPkgAxioms.ax_Acl2InputChannelPackage
  · exact SymPkgAxioms.ax_Acl2OutputChannelPackage
  · exact SymPkgAxioms.ax_SymbolPackageNameInternInPackageOfSymbol
  · exact SymPkgAxioms.ax_InternInPackageOfSymbolIsIdentity
  · exact SymPkgAxioms.ax_CompletionOfInternInPackageOfSymbol
  · exact SymPkgAxioms.ax_CompletionOfSymbolName
  · exact SymPkgAxioms.ax_CompletionOfSymbolPackageName
  · exact SymPkgAxioms.ax_CompletionOfPkgImports
  · exact SymPkgAxioms.ax_SymbolListpPkgImports
  · exact SymPkgAxioms.ax_NoDuplicatespEqPkgImports
  · exact SymPkgAxioms.ax_SymbolpPkgWitness

/-- The 87 Kestrel term axioms are valid in our model, given an
    interpretation of the symbol/package primitives satisfying `SymPkgAxioms`. -/
theorem termAxioms_valid (sym : SymPrims) [SymLayer sym] [BadAtomLeqInterp sym]
    [SymPkgAxioms sym] : ∀ t ∈ termAxioms, TermValid (ourStruct sym) t := by
  intro t ht
  by_cases hs : t ∈ symPkgTermAxioms
  · exact symPkgTermAxioms_valid sym t hs
  · exact provedTermAxioms_valid sym t ⟨by simpa using ht, by simpa using hs⟩

/-! ## 3. Soundness -/

/-- UNCONDITIONAL on the symbol/package question. Soundness of the Kestrel
    logic minus the 20 symbol/package axioms, in
    `ourStruct sym`, for every `sym` that denotes `T`/`NIL`/`LIST`/`STRING`
    as the model does and interprets `BAD-ATOM<=` as
    `BadAtomLeqInterp` says: every formula provable in that logic from
    valid assumptions is valid over this project's value universe and
    primitives. -/
theorem soundness_fragment (sym : SymPrims) [SymLayer sym] [BadAtomLeqInterp sym]
    {Φ : Finset KFormula} (hΦ : ∀ ψ ∈ Φ, Valid (ourStruct sym) ψ) {φ : KFormula}
    (h : ProvableFrom (↑formulaAxioms) provedTermAxioms Φ φ) : Valid (ourStruct sym) φ :=
  soundness_from (ourStruct sym)
    (fun φ hφ => formulaAxioms_valid sym φ (by simpa using hφ))
    (provedTermAxioms_valid sym) (ourPropCore sym) (ordLt_wf sym) hΦ h

/-- `soundness_fragment` with no hypotheses at all: `symWitness` is such an
    interpretation. -/
theorem soundness_fragment_exists :
    ∃ sym : SymPrims, ∀ (Φ : Finset KFormula) (φ : KFormula),
      ProvableFrom (↑formulaAxioms) provedTermAxioms Φ φ →
      (∀ ψ ∈ Φ, Valid (ourStruct sym) ψ) → Valid (ourStruct sym) φ :=
  ⟨symWitness, fun _ _ h hΦ => soundness_fragment symWitness hΦ h⟩

/-- NON-REFUTATION. A formula that holds in this project's model at even one
    valuation cannot be refuted by the fragment: the logic never proves the
    negation of something the model makes true. This is the contrapositive
    of `soundness_fragment`, stated in the direction the replay relies on. -/
theorem holds_not_refutable (sym : SymPrims) [SymLayer sym] [BadAtomLeqInterp sym]
    {φ : KFormula} {ρ : Valuation SExpr} (hφ : Holds (ourStruct sym) ρ φ) :
    ¬ ProvableFrom (↑formulaAxioms) provedTermAxioms ∅ (.not φ) :=
  fun h => soundness_fragment sym (Φ := ∅) (by simp) h ρ hφ

/-- `holds_not_refutable` for a formula valid in the model. -/
theorem valid_not_refutable (sym : SymPrims) [SymLayer sym] [BadAtomLeqInterp sym]
    {φ : KFormula} (hφ : Valid (ourStruct sym) φ) :
    ¬ ProvableFrom (↑formulaAxioms) provedTermAxioms ∅ (.not φ) :=
  holds_not_refutable sym (ρ := fun _ => SExpr.nil) (hφ _)

/-- SOUNDNESS FOR THE FULL KESTREL LOGIC, for every interpretation `sym` of
    the primitives the model lacks that (a) satisfies the 20 symbol/package
    axioms (`SymPkgAxioms`), (b) denotes `T`/`NIL`/`LIST`/`STRING` as the
    model does (`SymLayer`) and (c) reads `BAD-ATOM<=` as `BadAtomLeqInterp`
    says: every formula the Kestrel logic proves (`Provable`: all 33 formula
    axioms, all 87 term axioms, all 11 rules) from valid assumptions is
    valid over this project's value universe and primitives.
    `symFull` (`Soundness/SymTarget.lean`) is such a `sym`; the statement
    with no hypothesis is `soundness_symFull` there. -/
theorem soundness_full (sym : SymPrims) [SymLayer sym] [BadAtomLeqInterp sym]
    [SymPkgAxioms sym]
    {Φ : Finset KFormula} (hΦ : ∀ ψ ∈ Φ, Valid (ourStruct sym) ψ) {φ : KFormula}
    (h : Provable Φ φ) : Valid (ourStruct sym) φ :=
  soundness_from (ourStruct sym)
    (fun φ hφ => formulaAxioms_valid sym φ (by simpa using hφ))
    (fun t ht => termAxioms_valid sym t (by simpa using ht))
    (ourPropCore sym) (ordLt_wf sym) hΦ (provableFrom_of_provable h)

/-! ## 4. Back to the evaluator -/

/-- If the Kestrel logic minus the 20 symbol/package axioms proves `t ≠ NIL` (from
    no assumptions) and `t` is `Evaluable`, then the project's evaluator
    `evalOpt` converges on `t` to a non-`NIL` value, in the empty world, in
    every environment that binds `t`'s variables — the shape of the project's
    replayed statements (`EvTrue World.empty env ⟦t⟧`). No hypothesis on any
    interpretation `sym` remains. -/
theorem fragment_provable_evalOpt {t : KTerm} (ht : Evaluable t) (hlv : LegalVars t)
    (h : ProvableFrom (↑formulaAxioms) provedTermAxioms ∅ (.neq t constNil))
    (env : Env) (henv : ∀ x ∈ termVars t, ∃ v, env.get? (toSym x) = some v) :
    ∃ N, ∀ f ≥ N, ∃ v, evalOpt f World.empty env (toSExpr t) = some v ∧ v ≠ SExpr.nil := by
  let ρ : Valuation SExpr := fun x => (env.get? (toSym x)).getD SExpr.nil
  have hρ : ∀ x ∈ termVars t, env.get? (toSym x) = some (ρ x) := by
    intro x hx
    obtain ⟨v, hv⟩ := henv x hx
    simp [ρ, hv]
  obtain ⟨N, hN⟩ := bridge symWitness t ht hlv ρ env hρ
  have hv := soundness_fragment symWitness (Φ := ∅) (by simp) h ρ
  exact ⟨N, fun f hf => ⟨_, hN f hf, by simpa only [ksimp] using hv⟩⟩

/-- The same for the full Kestrel logic (`Provable`), for any `sym` meeting
    `soundness_full`'s assumptions. `sym` does not occur in the conclusion;
    `provable_evalOpt` (`Soundness/SymTarget.lean`) is this at `symFull`,
    with no hypothesis on any interpretation. -/
theorem full_provable_evalOpt (sym : SymPrims) [SymLayer sym] [BadAtomLeqInterp sym]
    [SymPkgAxioms sym] {t : KTerm} (ht : Evaluable t) (hlv : LegalVars t)
    (h : Provable ∅ (.neq t constNil))
    (env : Env) (henv : ∀ x ∈ termVars t, ∃ v, env.get? (toSym x) = some v) :
    ∃ N, ∀ f ≥ N, ∃ v, evalOpt f World.empty env (toSExpr t) = some v ∧ v ≠ SExpr.nil := by
  let ρ : Valuation SExpr := fun x => (env.get? (toSym x)).getD SExpr.nil
  have hρ : ∀ x ∈ termVars t, env.get? (toSym x) = some (ρ x) := by
    intro x hx
    obtain ⟨v, hv⟩ := henv x hx
    simp [ρ, hv]
  obtain ⟨N, hN⟩ := bridge sym t ht hlv ρ env hρ
  have hv := soundness_full sym (Φ := ∅) (by simp) h ρ
  exact ⟨N, fun f hf => ⟨_, hN f hf, by simpa only [ksimp] using hv⟩⟩

/-! ## 5. Back to the evaluator, running ACL2's definitions -/

/-- `fragment_provable_evalOpt` with defined functions. If the Kestrel logic
    minus the 20 symbol/package axioms proves `t ≠ NIL` (from no assumptions) and
    every call in `t` is a 3-argument `IF`, an evaluator builtin, or one of
    the 15 functions of `definedSig` (`EvaluableDefs t`), then in ANY world
    `w` that holds ACL2's definitions of the Kestrel-defined functions and
    shadows no builtin (`HasKestrelDefs w`), `evalOpt` converges on `t` to a
    non-`NIL` value, in every environment that binds `t`'s variables. For
    the 15 functions `evalOpt` is running the world's definitions (ACL2's
    normalized defun bodies, `Soundness/Defs.lean`), not the `Ext` stand-ins:
    the two are related by the agreement theorems of `Soundness/Agree.lean`.
    No hypothesis on any interpretation `sym` remains. -/
theorem fragment_provable_evalOpt_defs (w : World) [HasKestrelDefs w] {t : KTerm}
    (ht : EvaluableDefs t) (hlv : LegalVars t)
    (h : ProvableFrom (↑formulaAxioms) provedTermAxioms ∅ (.neq t constNil))
    (env : Env) (henv : ∀ x ∈ termVars t, ∃ v, env.get? (toSym x) = some v) :
    ∃ N, ∀ f ≥ N, ∃ v, evalOpt f w env (toSExpr t) = some v ∧ v ≠ SExpr.nil := by
  let ρ : Valuation SExpr := fun x => (env.get? (toSym x)).getD SExpr.nil
  have hρ : ∀ x ∈ termVars t, env.get? (toSym x) = some (ρ x) := by
    intro x hx
    obtain ⟨v, hv⟩ := henv x hx
    simp [ρ, hv]
  obtain ⟨N, hN⟩ := bridge_defs w symWitness t ht hlv ρ env hρ
  have hv := soundness_fragment symWitness (Φ := ∅) (by simp) h ρ
  exact ⟨N, fun f hf => ⟨_, hN f hf, by simpa only [ksimp] using hv⟩⟩

/-- `fragment_provable_evalOpt_defs` at the world that holds exactly the 16
    captured definitions. -/
theorem fragment_provable_evalOpt_kestrelWorld {t : KTerm} (ht : EvaluableDefs t)
    (hlv : LegalVars t)
    (h : ProvableFrom (↑formulaAxioms) provedTermAxioms ∅ (.neq t constNil))
    (env : Env) (henv : ∀ x ∈ termVars t, ∃ v, env.get? (toSym x) = some v) :
    ∃ N, ∀ f ≥ N, ∃ v, evalOpt f kestrelWorld env (toSExpr t) = some v ∧ v ≠ SExpr.nil :=
  fragment_provable_evalOpt_defs kestrelWorld ht hlv h env henv

/-- `full_provable_evalOpt` with defined functions: the full Kestrel logic,
    for any `sym` meeting `soundness_full`'s assumptions
    (`provable_evalOpt_defs` in `Soundness/SymTarget.lean` is this at
    `symFull`). -/
theorem full_provable_evalOpt_defs (w : World) [HasKestrelDefs w] (sym : SymPrims)
    [SymLayer sym] [BadAtomLeqInterp sym] [SymPkgAxioms sym] {t : KTerm}
    (ht : EvaluableDefs t) (hlv : LegalVars t)
    (h : Provable ∅ (.neq t constNil))
    (env : Env) (henv : ∀ x ∈ termVars t, ∃ v, env.get? (toSym x) = some v) :
    ∃ N, ∀ f ≥ N, ∃ v, evalOpt f w env (toSExpr t) = some v ∧ v ≠ SExpr.nil := by
  let ρ : Valuation SExpr := fun x => (env.get? (toSym x)).getD SExpr.nil
  have hρ : ∀ x ∈ termVars t, env.get? (toSym x) = some (ρ x) := by
    intro x hx
    obtain ⟨v, hv⟩ := henv x hx
    simp [ρ, hv]
  obtain ⟨N, hN⟩ := bridge_defs w sym t ht hlv ρ env hρ
  have hv := soundness_full sym (Φ := ∅) (by simp) h ρ
  exact ⟨N, fun f hf => ⟨_, hN f hf, by simpa only [ksimp] using hv⟩⟩

/-- `kestrelWorld` does not define `SYMBOL-NAME` (nor does any world built
    from ACL2 defuns: it is a primitive), so `memberSymbolName_diverges`
    applies to it. -/
theorem memberSymbolName_diverges_kestrelWorld (s a b : SExpr) (n : Nat) :
    applyFn n kestrelWorld "MEMBER-SYMBOL-NAME" [s, .cons a b] = none :=
  memberSymbolName_diverges kestrelWorld (by rw [kestrelWorld_get]; rfl) s a b n

end ACL2.Soundness
