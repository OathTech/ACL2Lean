import Soundness.Axioms

/-!
# Target statements: this project's model versus the Kestrel ACL2 logic

Read this file for the state of the work. In order:

1. `full_soundness_false` (PROVED): against the FULL Kestrel logic the
   soundness statement is false for the model on `main`, for every way of
   interpreting the symbols the model lacks.
2. `soundness_core` — the recommended first target: soundness for the
   Kestrel logic minus the three refuted term axioms. Its proof is complete
   as a skeleton; what it rests on is listed at its docstring.
3. `bridge` (OPEN): the link from the Tarski semantics used here back to the
   project's actual evaluator `evalOpt`.
-/

namespace ACL2.Soundness

open ACL2.Logic (Provable formulaAxioms termAxioms lispSym acl2Sym)
open ACL2.Logic

/-! ## The symbol-layer assumption is satisfiable -/

/-- A minimal interpretation of the missing primitives that satisfies
    `SymLayer`: `INTERN-IN-PACKAGE-OF-SYMBOL` maps the four names the Kestrel
    axioms spell out to our values for those symbols. It exists ONLY to show
    `SymLayer` is not a vacuous assumption; it does not satisfy `PrimAxioms`. -/
def symWitness : SymPrims := fun f args =>
  if kname f = "INTERN-IN-PACKAGE-OF-SYMBOL" then
    match args with
    | [.atom (.string s), _] =>
      if s = "T" then SExpr.t
      else if s = "NIL" then SExpr.nil
      else if s = "LIST" then symListVal
      else if s = "STRING" then symStringVal
      else SExpr.nil
    | _ => SExpr.nil
  else SExpr.nil

instance : SymLayer symWitness where
  t := by intro ρ; simp only [symT, Term.symbol, ksimp, evalTerm_string]; decide
  nil := by intro ρ; simp only [symNil, Term.symbol, ksimp, evalTerm_string]; decide
  list := by intro ρ; simp only [symList, Term.symbol, ksimp, evalTerm_string]; decide
  string := by intro ρ; simp only [symString, Term.symbol, ksimp, evalTerm_string]; decide

/-! ## The propositional core -/

theorem ourPropCore (sym : SymPrims) [SymLayer sym] : PropCore (ourStruct sym) where
  if_nil := by intro c a b h; simp only [ksimp] at h ⊢; simp [h]
  if_non_nil := by intro c a b h; simp only [ksimp] at h ⊢; cases c <;> simp_all
  implies_iff := by intro p q; simp only [ksimp]; cases p <;> cases q <;> simp
  not_iff := by intro p; simp only [ksimp]; cases p <;> simp
  t_non_nil := by intro ρ; simp only [ksimp]; simp

/-! ## 1. Soundness for the full Kestrel logic is false for this model -/

/-- PROVED. For every interpretation `sym` of the symbols our model lacks,
    the Kestrel logic proves (from no assumptions) a formula that is not
    valid in our model: `(* #c(0 1) #c(0 1)) ≠ NIL`-wrapped `axiomSquareOfI`.
    So "every Kestrel-provable formula holds in our model" cannot be proved
    for the model on `main` — complex numbers (BUG-009) are in the way. -/
theorem full_soundness_false (sym : SymPrims) :
    ¬ ∀ φ : KFormula, Provable ∅ φ → Valid (ourStruct sym) φ := by
  intro h
  have hp : Provable ∅ (.neq axiomSquareOfI constNil) :=
    Provable.axiomTerm _ (by simp [termAxioms])
  apply not_ax_SquareOfI sym
  intro ρ
  simpa using h _ hp ρ

/-! ## 2. The recommended first target: the logic minus the refuted axioms -/

/-- The three Kestrel term axioms that are false in the model on `main`
    (`not_ax_SquareOfI`, `not_ax_ImagpartComplex`, `not_ax_CoerceInverse2`). -/
def refutedTermAxioms : Finset KTerm :=
  {axiomSquareOfI, axiomImagpartComplex, axiomCoerceInverse2}

/-- The Kestrel term axioms minus the refuted three. -/
def coreTermAxioms : Set KTerm := ↑termAxioms \ ↑refutedTermAxioms

/-- All 33 Kestrel formula axioms are valid in our model. Assembly only: one
    case per axiom, each closed by its `ax_X` (some of which are still OPEN —
    see `Soundness/Axioms.lean`). -/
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

/-- The 84 non-refuted Kestrel term axioms are valid in our model, given an
    interpretation of the missing primitives satisfying `PrimAxioms`. -/
theorem coreTermAxioms_valid (sym : SymPrims) [SymLayer sym] [PrimAxioms sym] :
    ∀ t ∈ coreTermAxioms, TermValid (ourStruct sym) t := by
  intro t ht
  obtain ⟨h, hnot⟩ := ht
  simp only [termAxioms, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
    Set.mem_singleton_iff] at h
  simp only [Finset.mem_coe] at hnot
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
  · exact PrimAxioms.ax_ComplexDefinition
  · exact absurd (by simp [refutedTermAxioms]) hnot
  · exact ax_NonzeroImagpart sym
  · exact PrimAxioms.ax_RealpartImagpartElim
  · exact PrimAxioms.ax_RealpartComplex
  · exact absurd (by simp [refutedTermAxioms]) hnot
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
  · exact absurd (by simp [refutedTermAxioms]) hnot
  · exact ax_StringpCoerce sym
  · exact ax_CharacterListpCoerce sym
  · exact PrimAxioms.ax_SymbolPackageNamePkgWitnessName
  · exact PrimAxioms.ax_SymbolNamePkgWitness
  · exact ax_NilSymbol sym
  · exact ax_StringSymbol sym
  · exact PrimAxioms.ax_StringpSymbolNameAndPackageName
  · exact PrimAxioms.ax_SymbolpInternInPackageOfSymbol
  · exact PrimAxioms.ax_InternInPackageOfSymbolSymbolName
  · exact PrimAxioms.ax_SymbolNameInternInPackageOfSymbol
  · exact PrimAxioms.ax_LispPackage
  · exact PrimAxioms.ax_KeywordPackage
  · exact PrimAxioms.ax_Acl2Package
  · exact PrimAxioms.ax_Acl2InputChannelPackage
  · exact PrimAxioms.ax_Acl2OutputChannelPackage
  · exact PrimAxioms.ax_SymbolPackageNameInternInPackageOfSymbol
  · exact PrimAxioms.ax_InternInPackageOfSymbolIsIdentity
  · exact ax_CompletionOfPlus sym
  · exact ax_CompletionOfTimes sym
  · exact ax_CompletionOfUnaryMinus sym
  · exact ax_CompletionOfUnarySlash sym
  · exact ax_CompletionOfLessThan sym
  · exact ax_CompletionOfCar sym
  · exact ax_CompletionOfCdr sym
  · exact ax_CompletionOfCharCode sym
  · exact ax_CompletionOfCodeChar sym
  · exact PrimAxioms.ax_CompletionOfComplex
  · exact ax_CompletionOfCoerce sym
  · exact ax_CompletionOfDenominator sym
  · exact ax_CompletionOfImagpart sym
  · exact PrimAxioms.ax_CompletionOfInternInPackageOfSymbol
  · exact ax_CompletionOfNumerator sym
  · exact ax_CompletionOfRealpart sym
  · exact PrimAxioms.ax_CompletionOfSymbolName
  · exact PrimAxioms.ax_CompletionOfSymbolPackageName
  · exact ax_Acl2CountType sym
  · exact PrimAxioms.ax_CompletionOfPkgImports
  · exact PrimAxioms.ax_SymbolListpPkgImports
  · exact PrimAxioms.ax_NoDuplicatespEqPkgImports
  · exact PrimAxioms.ax_SymbolpPkgWitness
  · exact PrimAxioms.ax_BooleanpBadAtomLeq
  · exact PrimAxioms.ax_BadAtomLeqAntisymmetric
  · exact PrimAxioms.ax_BadAtomLeqTransitive
  · exact PrimAxioms.ax_BadAtomLeqTotal

/-- OPEN, hard (the one non-routine obligation): the induction rule's measure
    order — `O<` restricted to `O-P` ordinals, as computed by `Ext.oLt` /
    `Ext.oP` over `SExpr` — is well-founded. True of ACL2's ordinals (they
    are the ordinals below ε₀); the expected route is an order embedding of
    `O-P` values into Mathlib's `ONote`/`NONote` and its well-foundedness. -/
theorem ordLt_wf (sym : SymPrims) : WellFounded (OrdLt (ourStruct sym)) := by
  sorry

/-- OPEN, blocked on a design decision (28 obligations: the fields of
    `PrimAxioms`): some interpretation of the seven primitives our model
    lacks satisfies the Kestrel axioms about them. For `COMPLEX` and
    `BAD-ATOM<=` this is easy (`COMPLEX x y := (fix x)`, `BAD-ATOM<= := T`).
    For the symbol/package layer it is NOT a matter of writing the obvious
    definitions: our value universe has two distinct values for each imported
    COMMON-LISP symbol (docs/BUGS.md BUG-013), and the Kestrel `intern`
    axioms force (name, package) to identify a symbol uniquely, so an
    interpretation must relabel the duplicates or the universe must lose
    them. See the report for the options. -/
theorem exists_primAxioms : ∃ sym : SymPrims, SymLayer sym ∧ PrimAxioms sym := by
  sorry

/-- Soundness of the Kestrel logic minus the refuted axioms, for a given
    interpretation of the missing primitives. -/
theorem soundness_core_of (sym : SymPrims) [SymLayer sym] [PrimAxioms sym]
    {Φ : Finset KFormula} (hΦ : ∀ ψ ∈ Φ, Valid (ourStruct sym) ψ) {φ : KFormula}
    (h : ProvableFrom (↑formulaAxioms) coreTermAxioms Φ φ) : Valid (ourStruct sym) φ :=
  soundness_from (ourStruct sym)
    (fun φ hφ => formulaAxioms_valid sym φ (by simpa using hφ))
    (coreTermAxioms_valid sym) (ourPropCore sym) (ordLt_wf sym) hΦ h

/-- THE RECOMMENDED FIRST TARGET. Our primitives extend to a model of the
    Kestrel ACL2 logic without the three refuted axioms: there is an
    interpretation of the primitives our model lacks under which every
    formula provable in that logic (from valid assumptions) is valid over
    this project's value universe and `Logic` primitives.

    Status: the statement elaborates and the proof is complete AS A SKELETON.
    It rests on `sorry` in: 23 `ax_X` obligations (`Soundness/Axioms.lean`,
    all routine), `ordLt_wf` (hard), and `exists_primAxioms` (28 obligations,
    blocked on the symbol/package decision). The 11 inference rules and 66
    axioms are proved. -/
theorem soundness_core :
    ∃ sym : SymPrims, ∀ (Φ : Finset KFormula) (φ : KFormula),
      ProvableFrom (↑formulaAxioms) coreTermAxioms Φ φ →
      (∀ ψ ∈ Φ, Valid (ourStruct sym) ψ) → Valid (ourStruct sym) φ := by
  obtain ⟨sym, h1, h2⟩ := exists_primAxioms
  exact ⟨sym, fun Φ φ h hΦ => soundness_core_of sym hΦ h⟩

/-! ## 3. Back to the evaluator

Everything above is about `ourStruct`, a Tarski structure built from
`callBuiltin` and `Logic.if_`. The project's statements are about `evalOpt`
(`EvTrue w env t := ∃ N, ∀ f ≥ N, ∃ v, evalOpt f w env t = some v ∧ v ≠ nil`).
`bridge` is the obligation that connects them, for terms built from the
evaluator's own primitives. -/

/-- Our variable/function symbol for a Kestrel symbol: same name, package
    dropped (our evaluator dispatches on the name alone). -/
def toSym (x : KSymbol) : Symbol := { name := kname x }

mutual
  /-- A Kestrel term as a term of our evaluator. -/
  def toSExpr : KTerm → SExpr
    | .var x => .atom (.symbol (toSym x))
    | .const .zero => intVal 0
    | .const .one => intVal 1
    | .const .nil => .nil
    | .const .string => .cons (.atom (.symbol { name := "QUOTE" })) (.cons symStringVal .nil)
    | .call f args => .cons (.atom (.symbol (toSym f))) (toSExprs args)
  def toSExprs : List KTerm → SExpr
    | [] => .nil
    | t :: ts => .cons (toSExpr t) (toSExprs ts)
end

mutual
  /-- The variables of a Kestrel term. -/
  def termVars : KTerm → List KSymbol
    | .var x => [x]
    | .const _ => []
    | .call _ args => termsVars args
  def termsVars : List KTerm → List KSymbol
    | [] => []
    | t :: ts => termVars t ++ termsVars ts
end

mutual
  /-- Terms our evaluator computes with its own primitives alone: every call
      is a 3-argument `IF` or a `callBuiltin` entry at that arity (and is not
      one of the evaluator's other special forms). -/
  def Evaluable : KTerm → Prop
    | .var _ => True
    | .const _ => True
    | .call f args =>
      EvaluableAll args ∧
      ((kname f = "IF" ∧ args.length = 3) ∨
       (kname f ∉ ["IF", "QUOTE", "LET", "LET*"] ∧
        ∀ vs : List SExpr, vs.length = args.length → (callBuiltin (kname f) vs).isSome))
  def EvaluableAll : List KTerm → Prop
    | [] => True
    | t :: ts => Evaluable t ∧ EvaluableAll ts
end

/-- OPEN, routine-to-moderate (induction on the term, taking the maximum
    fuel): on an `Evaluable` term, the project's evaluator converges to the
    value the Tarski semantics assigns, in the empty world, for any
    environment that binds the term's variables as `ρ` does. With it, a
    Kestrel-provable `t ≠ NIL` (t evaluable) yields `EvTrue World.empty env
    ⟦t⟧` — the form of the project's replayed statements. -/
theorem bridge (sym : SymPrims) (t : KTerm) (ht : Evaluable t)
    (ρ : Valuation SExpr) (env : Env)
    (henv : ∀ x ∈ termVars t, env.get? (toSym x) = some (ρ x)) :
    ∃ N, ∀ f ≥ N, evalOpt f World.empty env (toSExpr t) =
      some (evalTerm (ourStruct sym) ρ t) := by
  sorry

end ACL2.Soundness
