import Soundness.Prims

/-!
# The Kestrel built-in axioms, one obligation each, in this project's model

One declaration per Kestrel axiom
(33 formula axioms, 87 term axioms — `ACL2LogicalSemantics/Logic/Axioms.lean`),
in the Kestrel file's order.

* `theorem ax_X` — axiom `X` is valid in `ourStruct sym`, for EVERY
  interpretation `sym` of the symbols our model lacks (assuming `SymLayer sym`
  only where the axiom mentions the symbols `T`/`NIL`/`LIST`/`STRING`).
  A `sorry` body is an OPEN obligation; its docstring says how it looks.
* `theorem not_ax_X` — axiom `X` is REFUTED: false in `ourStruct sym` for
  every `sym`. These are findings about the model, not gaps in the proof.
* a field of `class PrimAxioms` — axiom `X` is about one of the seven
  primitives our model has no counterpart for, so its truth depends on `sym`
  and it can only be an assumption on `sym` here. Whether any `sym` satisfies
  them all is the open obligation `Target.exists_primAxioms`.
-/

namespace ACL2.Soundness

open ACL2.Logic

theorem ax_EqualityForEqual (sym : SymPrims) :
    Valid (ourStruct sym) axiomEqualityForEqual := by
  intro ρ; simp only [axiomEqualityForEqual, ksimp]
  simp only [Formula.impList, List.foldr_cons, List.foldr_nil, ksimp]
  intro h1 h2 h3
  rw [← h1, ← h2]; exact h3

theorem ax_Reflexivity (sym : SymPrims) :
    Valid (ourStruct sym) axiomReflexivity := by
  intro ρ; simp only [axiomReflexivity, ksimp]

theorem ax_TIsNotNil (sym : SymPrims) [SymLayer sym] :
    Valid (ourStruct sym) axiomTIsNotNil := by
  intro ρ; simp only [axiomTIsNotNil, ksimp]
  simp

theorem ax_EqualDefT (sym : SymPrims) [SymLayer sym] :
    Valid (ourStruct sym) axiomEqualDefT := by
  intro ρ; simp only [axiomEqualDefT, ksimp]
  intro h; simp [h]

theorem ax_EqualDefNil (sym : SymPrims) :
    Valid (ourStruct sym) axiomEqualDefNil := by
  intro ρ; simp only [axiomEqualDefNil, ksimp]
  intro h; simp [h]

theorem ax_IfDefNil (sym : SymPrims) :
    Valid (ourStruct sym) axiomIfDefNil := by
  intro ρ; simp only [axiomIfDefNil, ksimp]
  intro h; simp [h]

theorem ax_IfDefNotNil (sym : SymPrims) :
    Valid (ourStruct sym) axiomIfDefNotNil := by
  intro ρ; simp only [axiomIfDefNotNil, ksimp]
  generalize ρ (acl2Sym "X") = x
  intro h; cases x <;> simp_all

theorem ax_NotDef (sym : SymPrims) [SymLayer sym] :
    Valid (ourStruct sym) axiomNotDef := by
  intro ρ; simp only [axiomNotDef, ksimp]
  generalize ρ _ = p
  cases p <;> simp

theorem ax_ImpliesDef (sym : SymPrims) [SymLayer sym] :
    Valid (ourStruct sym) axiomImpliesDef := by
  intro ρ; simp only [axiomImpliesDef, ksimp]
  generalize ρ (acl2Sym "P") = p
  generalize ρ (acl2Sym "Q") = q
  cases p <;> cases q <;> simp

theorem ax_IffDef (sym : SymPrims) :
    Valid (ourStruct sym) axiomIffDef := by
  intro ρ; simp only [axiomIffDef, ksimp]
  generalize ρ (acl2Sym "P") = p
  generalize ρ (acl2Sym "Q") = q
  cases p <;> cases q <;> simp

theorem ax_BooleanpDef (sym : SymPrims) [SymLayer sym] :
    Valid (ourStruct sym) axiomBooleanpDef := by
  intro ρ; simp only [axiomBooleanpDef, ksimp]
  generalize ρ _ = x
  by_cases h1 : x = SExpr.t <;> by_cases h2 : x = SExpr.nil <;> simp [h1, h2]

theorem ax_Acl2NumberpDef (sym : SymPrims) :
    Valid (ourStruct sym) axiomAcl2NumberpDef := by
  intro ρ; simp only [axiomAcl2NumberpDef, ksimp]
  generalize ρ _ = x
  scases x <;> simp

theorem ax_FixDef (sym : SymPrims) :
    Valid (ourStruct sym) axiomFixDef := by
  intro ρ; simp only [axiomFixDef, ksimp]
  generalize ρ _ = x
  scases x <;> simp

theorem ax_CharacterListpDef (sym : SymPrims) :
    Valid (ourStruct sym) axiomCharacterListpDef := by
  intro ρ; simp only [axiomCharacterListpDef, ksimp]
  generalize ρ _ = x
  scases x
  all_goals simp [Ext.characterListp]
  rename_i a b; scases a <;> simp

theorem ax_MemberSymbolNameDef (sym : SymPrims) :
    Valid (ourStruct sym) axiomMemberSymbolNameDef := by
  intro ρ; simp only [axiomMemberSymbolNameDef, ksimp]
  generalize ρ (acl2Sym "L") = l
  scases l <;> simp [Ext.memberSymbolName]

theorem ax_AtomDef (sym : SymPrims) :
    Valid (ourStruct sym) axiomAtomDef := by
  intro ρ; simp only [axiomAtomDef, ksimp]
  generalize ρ _ = x
  scases x <;> simp

theorem ax_MakeCharacterListDef (sym : SymPrims) :
    Valid (ourStruct sym) axiomMakeCharacterListDef := by
  intro ρ; simp only [axiomMakeCharacterListDef, ksimp]
  generalize ρ _ = x
  scases x <;> simp [Ext.makeCharacterList]

theorem ax_NatpDef (sym : SymPrims) :
    Valid (ourStruct sym) axiomNatpDef := by
  intro ρ; simp only [axiomNatpDef, ksimp]
  generalize ρ _ = x
  scases x <;> simp [Logic.toRat]
  rename_i n; by_cases h : n < 0 <;> simp [h]

theorem ax_PospDef (sym : SymPrims) :
    Valid (ourStruct sym) axiomPospDef := by
  intro ρ; simp only [axiomPospDef, ksimp]
  generalize ρ _ = x
  scases x <;> simp [Logic.toRat]

theorem ax_OFinpDef (sym : SymPrims) :
    Valid (ourStruct sym) axiomOFinpDef := by
  intro ρ; simp only [axiomOFinpDef, ksimp]

theorem ax_OFirstExptDef (sym : SymPrims) :
    Valid (ourStruct sym) axiomOFirstExptDef := by
  intro ρ; simp only [axiomOFirstExptDef, ksimp]
  simp [Ext.oFirstExpt]

theorem ax_OFirstCoeffDef (sym : SymPrims) :
    Valid (ourStruct sym) axiomOFirstCoeffDef := by
  intro ρ; simp only [axiomOFirstCoeffDef, ksimp]
  simp [Ext.oFirstCoeff]

theorem ax_ORstDef (sym : SymPrims) :
    Valid (ourStruct sym) axiomORstDef := by
  intro ρ; simp only [axiomORstDef, ksimp]

/-- OPEN, routine: `Ext.oLt` unfolds to the axiom's right-hand side by cases on the shape of `x` (a first `simp` attempt left goals). -/
theorem ax_OLessThanDef (sym : SymPrims) [SymLayer sym] :
    Valid (ourStruct sym) axiomOLessThanDef := by
  sorry

/-- OPEN, routine: `Ext.oP` unfolds to the axiom's right-hand side by cases on the shape of `x` (a first `simp` attempt left goals). -/
theorem ax_OPDef (sym : SymPrims) [SymLayer sym] :
    Valid (ourStruct sym) axiomOPDef := by
  sorry

theorem ax_LenDef (sym : SymPrims) :
    Valid (ourStruct sym) axiomLenDef := by
  intro ρ; simp only [axiomLenDef, ksimp]
  generalize ρ _ = x
  scases x <;> simp [Logic.len]
  rename_i a b
  obtain ⟨n, hn⟩ := len_int b
  simp [hn, Logic.plus_int, Int.add_comm]

theorem ax_LengthDef (sym : SymPrims) [SymLayer sym] :
    Valid (ourStruct sym) axiomLengthDef := by
  intro ρ; simp only [axiomLengthDef, ksimp]
  simp [Ext.length]

theorem ax_IntegerAbsDef (sym : SymPrims) :
    Valid (ourStruct sym) axiomIntegerAbsDef := by
  intro ρ; simp only [axiomIntegerAbsDef, ksimp]
  simp [Ext.integerAbs]

theorem ax_Acl2CountDef (sym : SymPrims) :
    Valid (ourStruct sym) axiomAcl2CountDef := by
  intro ρ; simp only [axiomAcl2CountDef, ksimp]
  generalize ρ _ = x
  scases x <;> simp [Ext.acl2Count]

theorem ax_SymbolListpDef (sym : SymPrims) :
    Valid (ourStruct sym) axiomSymbolListpDef := by
  intro ρ; simp only [axiomSymbolListpDef, ksimp]
  generalize ρ _ = x
  scases x
  all_goals simp [Ext.symbolListp]
  rename_i a b; scases a <;> simp

theorem ax_MemberEqualDef (sym : SymPrims) :
    Valid (ourStruct sym) axiomMemberEqualDef := by
  intro ρ; simp only [axiomMemberEqualDef, ksimp]
  generalize ρ (acl2Sym "LST") = l
  scases l <;> simp [Ext.memberEqual]

theorem ax_NoDuplicatespEqualDef (sym : SymPrims) [SymLayer sym] :
    Valid (ourStruct sym) axiomNoDuplicatespEqualDef := by
  intro ρ; simp only [axiomNoDuplicatespEqualDef, ksimp]
  generalize ρ _ = x
  scases x
  all_goals simp [Ext.noDuplicatespEqual]
  congr

theorem ax_BadAtomDef (sym : SymPrims) :
    Valid (ourStruct sym) axiomBadAtomDef := by
  intro ρ; simp only [axiomBadAtomDef, ksimp]
  generalize ρ _ = x
  scases x <;> simp [Ext.badAtom]

theorem ax_BooleanValuedFunctions (sym : SymPrims) :
    TermValid (ourStruct sym) axiomBooleanValuedFunctions := by
  intro ρ; simp only [axiomBooleanValuedFunctions, ksimp]
  simp [booleanp_equal, booleanp_lt, booleanp_rationalp, booleanp_integerp, booleanp_consp,
    booleanp_symbolp, booleanp_stringp, booleanp_characterp, -Logic.booleanp, -Logic.equal, -Logic.lt,
    -Logic.rationalp, -Logic.integerp, -Logic.consp, -Logic.symbolp, -Logic.stringp, -Logic.characterp]
  simp

theorem ax_DisjointComplexRationalpAndRationalp (sym : SymPrims) :
    TermValid (ourStruct sym) axiomDisjointComplexRationalpAndRationalp := by
  intro ρ; simp only [axiomDisjointComplexRationalpAndRationalp, ksimp]
  generalize ρ _ = x
  scases x <;> simp

theorem ax_IntegerImpliesRational (sym : SymPrims) :
    TermValid (ourStruct sym) axiomIntegerImpliesRational := by
  intro ρ; simp only [axiomIntegerImpliesRational, ksimp]
  generalize ρ _ = x
  scases x <;> simp

theorem ax_Disjointness (sym : SymPrims) :
    TermValid (ourStruct sym) axiomDisjointness := by
  intro ρ; simp only [axiomDisjointness, ksimp]
  generalize ρ _ = x
  scases x <;> simp

theorem ax_Closure (sym : SymPrims) :
    TermValid (ourStruct sym) axiomClosure := by
  intro ρ; simp only [axiomClosure, ksimp]
  simp [acl2Numberp_plus, acl2Numberp_times, acl2Numberp_neg, acl2Numberp_unarySlash, -Logic.acl2Numberp]

/-- OPEN, routine: rational-arithmetic identity over `mkNumber`'s gcd normal form; wants one bridge from `Logic.toRat`/`mkNumber` to Mathlib `ℚ` (not yet built), after which it is a field/order fact. -/
theorem ax_AssociativityOfPlus (sym : SymPrims) [SymLayer sym] :
    TermValid (ourStruct sym) axiomAssociativityOfPlus := by
  sorry

theorem ax_CommutativityOfPlus (sym : SymPrims) :
    TermValid (ourStruct sym) axiomCommutativityOfPlus := by
  intro ρ; simp only [axiomCommutativityOfPlus, ksimp]
  generalize ρ (acl2Sym "X") = x
  generalize ρ (acl2Sym "Y") = y
  rw [plus_comm x y]; simp

theorem ax_UnicityOf0 (sym : SymPrims) :
    TermValid (ourStruct sym) axiomUnicityOf0 := by
  intro ρ; simp only [axiomUnicityOf0, ksimp]
  simp [plus_zero_left, -Logic.fix]

/-- OPEN, routine: rational-arithmetic identity over `mkNumber`'s gcd normal form; wants one bridge from `Logic.toRat`/`mkNumber` to Mathlib `ℚ` (not yet built), after which it is a field/order fact. -/
theorem ax_InverseOfPlus (sym : SymPrims) [SymLayer sym] :
    TermValid (ourStruct sym) axiomInverseOfPlus := by
  sorry

/-- OPEN, routine: rational-arithmetic identity over `mkNumber`'s gcd normal form; wants one bridge from `Logic.toRat`/`mkNumber` to Mathlib `ℚ` (not yet built), after which it is a field/order fact. -/
theorem ax_AssociativityOfTimes (sym : SymPrims) [SymLayer sym] :
    TermValid (ourStruct sym) axiomAssociativityOfTimes := by
  sorry

theorem ax_CommutativityOfTimes (sym : SymPrims) :
    TermValid (ourStruct sym) axiomCommutativityOfTimes := by
  intro ρ; simp only [axiomCommutativityOfTimes, ksimp]
  generalize ρ (acl2Sym "X") = x
  generalize ρ (acl2Sym "Y") = y
  rw [times_comm x y]; simp

theorem ax_UnicityOf1 (sym : SymPrims) :
    TermValid (ourStruct sym) axiomUnicityOf1 := by
  intro ρ; simp only [axiomUnicityOf1, ksimp]
  simp [times_one_left, -Logic.fix]

/-- OPEN, routine: rational-arithmetic identity over `mkNumber`'s gcd normal form; wants one bridge from `Logic.toRat`/`mkNumber` to Mathlib `ℚ` (not yet built), after which it is a field/order fact. -/
theorem ax_InverseOfTimes (sym : SymPrims) [SymLayer sym] :
    TermValid (ourStruct sym) axiomInverseOfTimes := by
  sorry

/-- OPEN, routine: rational-arithmetic identity over `mkNumber`'s gcd normal form; wants one bridge from `Logic.toRat`/`mkNumber` to Mathlib `ℚ` (not yet built), after which it is a field/order fact. -/
theorem ax_Distributivity (sym : SymPrims) [SymLayer sym] :
    TermValid (ourStruct sym) axiomDistributivity := by
  sorry

/-- OPEN, routine: rational-arithmetic identity over `mkNumber`'s gcd normal form; wants one bridge from `Logic.toRat`/`mkNumber` to Mathlib `ℚ` (not yet built), after which it is a field/order fact. -/
theorem ax_LessThanOnOthers (sym : SymPrims) [SymLayer sym] :
    TermValid (ourStruct sym) axiomLessThanOnOthers := by
  sorry

theorem ax_Zero (sym : SymPrims) :
    TermValid (ourStruct sym) axiomZero := by
  intro ρ; simp only [axiomZero, ksimp]
  simp [Logic.toRat]

/-- OPEN, routine: rational-arithmetic identity over `mkNumber`'s gcd normal form; wants one bridge from `Logic.toRat`/`mkNumber` to Mathlib `ℚ` (not yet built), after which it is a field/order fact. -/
theorem ax_Trichotomy (sym : SymPrims) [SymLayer sym] :
    TermValid (ourStruct sym) axiomTrichotomy := by
  sorry

/-- OPEN, routine: rational-arithmetic identity over `mkNumber`'s gcd normal form; wants one bridge from `Logic.toRat`/`mkNumber` to Mathlib `ℚ` (not yet built), after which it is a field/order fact. -/
theorem ax_Positive (sym : SymPrims) [SymLayer sym] :
    TermValid (ourStruct sym) axiomPositive := by
  sorry

theorem ax_RationalImplies1 (sym : SymPrims) :
    TermValid (ourStruct sym) axiomRationalImplies1 := by
  intro ρ; simp only [axiomRationalImplies1, ksimp]
  generalize ρ _ = x
  scases x <;> simp [Logic.toRat]
  rename_i n d hc
  have hd : 0 < d := by
    simp only [canonRat, Bool.and_eq_true, decide_eq_true_eq] at hc; omega
  simp [hd]

/-- OPEN, routine: rational-arithmetic identity over `mkNumber`'s gcd normal form; wants one bridge from `Logic.toRat`/`mkNumber` to Mathlib `ℚ` (not yet built), after which it is a field/order fact. -/
theorem ax_RationalImplies2 (sym : SymPrims) [SymLayer sym] :
    TermValid (ourStruct sym) axiomRationalImplies2 := by
  sorry

theorem ax_ComplexImplies1 (sym : SymPrims) :
    TermValid (ourStruct sym) axiomComplexImplies1 := by
  intro ρ; simp only [axiomComplexImplies1, ksimp]
  generalize ρ _ = x
  scases x <;> simp

theorem ax_NonzeroImagpart (sym : SymPrims) :
    TermValid (ourStruct sym) axiomNonzeroImagpart := by
  intro ρ; simp only [axiomNonzeroImagpart, ksimp]
  simp

/-- OPEN, routine: rational-arithmetic identity over `mkNumber`'s gcd normal form; wants one bridge from `Logic.toRat`/`mkNumber` to Mathlib `ℚ` (not yet built), after which it is a field/order fact. -/
theorem ax_NonnegativeProduct (sym : SymPrims) [SymLayer sym] :
    TermValid (ourStruct sym) axiomNonnegativeProduct := by
  sorry

theorem ax_Integer0 (sym : SymPrims) :
    TermValid (ourStruct sym) axiomInteger0 := by
  intro ρ; simp only [axiomInteger0, ksimp]
  simp

theorem ax_Integer1 (sym : SymPrims) :
    TermValid (ourStruct sym) axiomInteger1 := by
  intro ρ; simp only [axiomInteger1, ksimp]
  simp

theorem ax_0LessThan1 (sym : SymPrims) :
    TermValid (ourStruct sym) axiom0LessThan1 := by
  intro ρ; simp only [axiom0LessThan1, ksimp]
  simp [Logic.toRat]

theorem ax_IntegerStep (sym : SymPrims) :
    TermValid (ourStruct sym) axiomIntegerStep := by
  intro ρ; simp only [axiomIntegerStep, ksimp]
  simp only [term_int_neg1, ksimp]
  generalize ρ _ = x
  scases x <;> simp [Logic.plus_int]

/-- OPEN, routine-to-moderate: number theory on the canonical (coprime) representation. -/
theorem ax_LowestTerms (sym : SymPrims) [SymLayer sym] :
    TermValid (ourStruct sym) axiomLowestTerms := by
  sorry

theorem ax_ConspCons (sym : SymPrims) :
    TermValid (ourStruct sym) axiomConspCons := by
  intro ρ; simp only [axiomConspCons, ksimp]
  simp

theorem ax_CarCdrElim (sym : SymPrims) :
    TermValid (ourStruct sym) axiomCarCdrElim := by
  intro ρ; simp only [axiomCarCdrElim, ksimp]
  generalize ρ _ = x
  scases x <;> simp

theorem ax_CarCons (sym : SymPrims) :
    TermValid (ourStruct sym) axiomCarCons := by
  intro ρ; simp only [axiomCarCons, ksimp]
  simp

theorem ax_CdrCons (sym : SymPrims) :
    TermValid (ourStruct sym) axiomCdrCons := by
  intro ρ; simp only [axiomCdrCons, ksimp]
  simp

theorem ax_CharCodeType (sym : SymPrims) :
    TermValid (ourStruct sym) axiomCharCodeType := by
  intro ρ; simp only [axiomCharCodeType, ksimp]
  generalize ρ _ = x
  scases x <;> simp [Logic.toRat]
  rename_i c
  have h : ¬ ((c.toNat : Int) < 0) := by omega
  simp [h]; exact c.toNat_lt

theorem ax_CodeCharType (sym : SymPrims) :
    TermValid (ourStruct sym) axiomCodeCharType := by
  intro ρ; simp only [axiomCodeCharType, ksimp]
  generalize ρ _ = x
  scases x <;> simp
  rename_i n; by_cases h : 0 ≤ n ∧ n < 256 <;> simp [h]

theorem ax_CodeCharCharCodeIsIdentity (sym : SymPrims) :
    TermValid (ourStruct sym) axiomCodeCharCharCodeIsIdentity := by
  intro ρ; simp only [axiomCodeCharCharCodeIsIdentity, ksimp]
  generalize ρ _ = x
  scases x <;> simp
  rename_i c
  have h := c.toNat_lt
  have : ¬ 256 ≤ c.toNat := by omega
  simp [this]

/-- OPEN, routine: case split on the argument plus integer range arithmetic. -/
theorem ax_CharCodeCodeCharIsIdentity (sym : SymPrims) [SymLayer sym] :
    TermValid (ourStruct sym) axiomCharCodeCodeCharIsIdentity := by
  sorry

/-- OPEN, routine: induction on the list, through `Ext.characterListp` and `Logic.makeCharacterList`. -/
theorem ax_CoerceInverse1 (sym : SymPrims) [SymLayer sym] :
    TermValid (ourStruct sym) axiomCoerceInverse1 := by
  sorry

theorem ax_StringpCoerce (sym : SymPrims) :
    TermValid (ourStruct sym) axiomStringpCoerce := by
  intro ρ; simp only [axiomStringpCoerce, ksimp]
  simp [coerce_string_route]

/-- OPEN, routine: induction on the string's character list. -/
theorem ax_CharacterListpCoerce (sym : SymPrims) [SymLayer sym] :
    TermValid (ourStruct sym) axiomCharacterListpCoerce := by
  sorry

theorem ax_NilSymbol (sym : SymPrims) [SymLayer sym] :
    TermValid (ourStruct sym) axiomNilSymbol := by
  intro ρ; simp only [axiomNilSymbol, ksimp]
  simp

theorem ax_StringSymbol (sym : SymPrims) [SymLayer sym] :
    TermValid (ourStruct sym) axiomStringSymbol := by
  intro ρ; simp only [axiomStringSymbol, ksimp]
  simp

/-- OPEN, routine: four cases on `acl2-numberp` of each argument, by `plus_nonnum_right` and `plus_comm`. -/
theorem ax_CompletionOfPlus (sym : SymPrims) [SymLayer sym] :
    TermValid (ourStruct sym) axiomCompletionOfPlus := by
  sorry

/-- OPEN, routine: four cases on `acl2-numberp` of each argument, by `times_nonnum_right` and `times_comm`. -/
theorem ax_CompletionOfTimes (sym : SymPrims) [SymLayer sym] :
    TermValid (ourStruct sym) axiomCompletionOfTimes := by
  sorry

theorem ax_CompletionOfUnaryMinus (sym : SymPrims) :
    TermValid (ourStruct sym) axiomCompletionOfUnaryMinus := by
  intro ρ; simp only [axiomCompletionOfUnaryMinus, ksimp]
  generalize ρ _ = x
  scases x <;> simp [Logic.neg, Logic.toRat, Logic.mkNumber]

/-- OPEN, routine: case split on the argument plus integer range arithmetic. -/
theorem ax_CompletionOfUnarySlash (sym : SymPrims) [SymLayer sym] :
    TermValid (ourStruct sym) axiomCompletionOfUnarySlash := by
  sorry

/-- OPEN, routine: needs the evaluation lemma for the Kestrel `Term.let` (a `Finmap` substitution), then a case split; no complex case arises in the model. -/
theorem ax_CompletionOfLessThan (sym : SymPrims) [SymLayer sym] :
    TermValid (ourStruct sym) axiomCompletionOfLessThan := by
  sorry

theorem ax_CompletionOfCar (sym : SymPrims) :
    TermValid (ourStruct sym) axiomCompletionOfCar := by
  intro ρ; simp only [axiomCompletionOfCar, ksimp]
  generalize ρ _ = x
  scases x <;> simp

theorem ax_CompletionOfCdr (sym : SymPrims) :
    TermValid (ourStruct sym) axiomCompletionOfCdr := by
  intro ρ; simp only [axiomCompletionOfCdr, ksimp]
  generalize ρ _ = x
  scases x <;> simp

theorem ax_CompletionOfCharCode (sym : SymPrims) :
    TermValid (ourStruct sym) axiomCompletionOfCharCode := by
  intro ρ; simp only [axiomCompletionOfCharCode, ksimp]
  generalize ρ _ = x
  scases x <;> simp

/-- OPEN, routine: case split on the argument plus integer range arithmetic. -/
theorem ax_CompletionOfCodeChar (sym : SymPrims) [SymLayer sym] :
    TermValid (ourStruct sym) axiomCompletionOfCodeChar := by
  sorry

/-- OPEN, routine: relate `Ext.makeCharacterList` (values) to `Logic.makeCharacterList` (bytes). -/
theorem ax_CompletionOfCoerce (sym : SymPrims) [SymLayer sym] :
    TermValid (ourStruct sym) axiomCompletionOfCoerce := by
  sorry

theorem ax_CompletionOfDenominator (sym : SymPrims) :
    TermValid (ourStruct sym) axiomCompletionOfDenominator := by
  intro ρ; simp only [axiomCompletionOfDenominator, ksimp]
  generalize ρ _ = x
  scases x <;> simp

theorem ax_CompletionOfImagpart (sym : SymPrims) :
    TermValid (ourStruct sym) axiomCompletionOfImagpart := by
  intro ρ; simp only [axiomCompletionOfImagpart, ksimp]
  generalize ρ _ = x
  scases x <;> simp

theorem ax_CompletionOfNumerator (sym : SymPrims) :
    TermValid (ourStruct sym) axiomCompletionOfNumerator := by
  intro ρ; simp only [axiomCompletionOfNumerator, ksimp]
  generalize ρ _ = x
  scases x <;> simp

theorem ax_CompletionOfRealpart (sym : SymPrims) :
    TermValid (ourStruct sym) axiomCompletionOfRealpart := by
  intro ρ; simp only [axiomCompletionOfRealpart, ksimp]
  generalize ρ _ = x
  scases x <;> simp

/-- OPEN, routine: induction on the value; `Ext.acl2Count` is a non-negative integer. -/
theorem ax_Acl2CountType (sym : SymPrims) [SymLayer sym] :
    TermValid (ourStruct sym) axiomAcl2CountType := by
  sorry

/-! ## Refuted axioms -/

/-- REFUTED, for every `sym`: `(* #c(0 1) #c(0 1)) = -1`. Whatever value
    `COMPLEX` is given, it is an `SExpr`, our `BINARY-*` treats it as a
    rational, and no rational squares to `-1`. This is docs/BUGS.md BUG-009
    (no complex numbers) as a theorem. -/
theorem not_ax_SquareOfI (sym : SymPrims) : ¬ TermValid (ourStruct sym) axiomSquareOfI := by
  intro h
  have := h (fun _ => .nil)
  simp only [axiomSquareOfI, term_i, term_int_neg1, ksimp] at this
  exact this (by simp [times_self_ne_neg1])

/-- REFUTED, for every `sym`: `(imagpart (complex x y)) = y` for rational
    `x`, `y`. Our `IMAGPART` is constantly `0` (BUG-009 again); `y = 1`. -/
theorem not_ax_ImagpartComplex (sym : SymPrims) :
    ¬ TermValid (ourStruct sym) axiomImagpartComplex := by
  intro h
  have := h (fun s => if s = acl2Sym "Y" then intVal 1 else intVal 0)
  simp only [axiomImagpartComplex, ksimp] at this
  have hx : acl2Sym "X" ≠ acl2Sym "Y" := by decide
  simp [hx] at this

/-- REFUTED (given that the term `'LIST` denotes our `LIST` symbol):
    `(stringp x) → (coerce (coerce x 'list) 'string) = x`. Counterexample:
    the one-character string with code point 256 (`wideString`), which our
    value universe contains and ACL2's does not. NOT a complex-number issue
    and not in docs/BUGS.md. -/
theorem not_ax_CoerceInverse2 (sym : SymPrims) [SymLayer sym] :
    ¬ TermValid (ourStruct sym) axiomCoerceInverse2 := by
  intro h
  have := h (fun _ => wideString)
  simp only [axiomCoerceInverse2, ksimp] at this
  have h1 : Logic.stringp wideString = SExpr.t := rfl
  rw [h1] at this
  simp [coerce_wide] at this

/-! ## Axioms about primitives our model does not have -/

/-- The Kestrel axioms whose truth turns on the interpretation `sym` of a
    primitive our model has no counterpart for: the symbol/package layer
    (`SYMBOL-NAME`, `SYMBOL-PACKAGE-NAME`, `INTERN-IN-PACKAGE-OF-SYMBOL`,
    `PKG-WITNESS`, `PKG-IMPORTS`), `BAD-ATOM<=`, and `COMPLEX` (the four
    `COMPLEX` axioms that are not already refuted). One field per axiom. -/
class PrimAxioms (sym : SymPrims) : Prop where
  ax_ComplexDefinition : TermValid (ourStruct sym) axiomComplexDefinition
  ax_RealpartImagpartElim : TermValid (ourStruct sym) axiomRealpartImagpartElim
  ax_RealpartComplex : TermValid (ourStruct sym) axiomRealpartComplex
  ax_SymbolPackageNamePkgWitnessName : TermValid (ourStruct sym) axiomSymbolPackageNamePkgWitnessName
  ax_SymbolNamePkgWitness : TermValid (ourStruct sym) axiomSymbolNamePkgWitness
  ax_StringpSymbolNameAndPackageName : TermValid (ourStruct sym) axiomStringpSymbolNameAndPackageName
  ax_SymbolpInternInPackageOfSymbol : TermValid (ourStruct sym) axiomSymbolpInternInPackageOfSymbol
  ax_InternInPackageOfSymbolSymbolName : TermValid (ourStruct sym) axiomInternInPackageOfSymbolSymbolName
  ax_SymbolNameInternInPackageOfSymbol : TermValid (ourStruct sym) axiomSymbolNameInternInPackageOfSymbol
  ax_LispPackage : TermValid (ourStruct sym) axiomLispPackage
  ax_KeywordPackage : TermValid (ourStruct sym) axiomKeywordPackage
  ax_Acl2Package : TermValid (ourStruct sym) axiomAcl2Package
  ax_Acl2InputChannelPackage : TermValid (ourStruct sym) axiomAcl2InputChannelPackage
  ax_Acl2OutputChannelPackage : TermValid (ourStruct sym) axiomAcl2OutputChannelPackage
  ax_SymbolPackageNameInternInPackageOfSymbol : TermValid (ourStruct sym) axiomSymbolPackageNameInternInPackageOfSymbol
  ax_InternInPackageOfSymbolIsIdentity : TermValid (ourStruct sym) axiomInternInPackageOfSymbolIsIdentity
  ax_CompletionOfComplex : TermValid (ourStruct sym) axiomCompletionOfComplex
  ax_CompletionOfInternInPackageOfSymbol : TermValid (ourStruct sym) axiomCompletionOfInternInPackageOfSymbol
  ax_CompletionOfSymbolName : TermValid (ourStruct sym) axiomCompletionOfSymbolName
  ax_CompletionOfSymbolPackageName : TermValid (ourStruct sym) axiomCompletionOfSymbolPackageName
  ax_CompletionOfPkgImports : TermValid (ourStruct sym) axiomCompletionOfPkgImports
  ax_SymbolListpPkgImports : TermValid (ourStruct sym) axiomSymbolListpPkgImports
  ax_NoDuplicatespEqPkgImports : TermValid (ourStruct sym) axiomNoDuplicatespEqPkgImports
  ax_SymbolpPkgWitness : TermValid (ourStruct sym) axiomSymbolpPkgWitness
  ax_BooleanpBadAtomLeq : TermValid (ourStruct sym) axiomBooleanpBadAtomLeq
  ax_BadAtomLeqAntisymmetric : TermValid (ourStruct sym) axiomBadAtomLeqAntisymmetric
  ax_BadAtomLeqTransitive : TermValid (ourStruct sym) axiomBadAtomLeqTransitive
  ax_BadAtomLeqTotal : TermValid (ourStruct sym) axiomBadAtomLeqTotal

end ACL2.Soundness
