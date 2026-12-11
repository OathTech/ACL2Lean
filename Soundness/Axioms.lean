import Soundness.Strings

/-!
# The Kestrel built-in axioms, one obligation each, in this project's model

One declaration per Kestrel axiom
(33 formula axioms, 87 term axioms — `ACL2LogicalSemantics/Logic/Axioms.lean`),
in the Kestrel file's order.

* `theorem ax_X` — axiom `X` is valid in `ourStruct sym`, for EVERY
  interpretation `sym` of the symbols our model lacks, assuming `SymLayer sym`
  only where the axiom mentions the symbols `T`/`NIL`/`LIST`/`STRING`, and
  `BadAtomLeqInterp sym` for `BOOLEANP-BAD-ATOM<=` (a concrete
  interpretation of that primitive).
* No axiom is refuted (`not_ax_X` declarations existed until BUG-009 and
  BUG-028 were fixed).
* a field of `class SymPkgAxioms` — axiom `X` is about the symbol/package
  layer, which our model has no counterpart for; its truth depends on `sym`.
  It is a hypothesis of `soundness_full` (`Soundness/Target.lean`) and is
  PROVED for the exhibited interpretation `symFull`
  (`symPkgAxioms_interp`, `Soundness/SymTarget.lean`).

Count: 33 formula axioms proved; of the 87 term axioms, 67 proved for every
`sym` (1 of them under `BadAtomLeqInterp`), 20 proved for `symFull`, 0
refuted.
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

theorem ax_OLessThanDef (sym : SymPrims) :
    Valid (ourStruct sym) axiomOLessThanDef := by
  intro ρ; simp only [axiomOLessThanDef, ksimp]
  generalize ρ (acl2Sym "X") = x
  generalize ρ (acl2Sym "Y") = y
  rcases x with _ | _ | ⟨a, r⟩
  · rfl
  · rfl
  · rcases a with _ | _ | ⟨e, c⟩
    · rfl
    · rfl
    · rfl

theorem ax_OPDef (sym : SymPrims) :
    Valid (ourStruct sym) axiomOPDef := by
  intro ρ; simp only [axiomOPDef, ksimp]
  generalize ρ (acl2Sym "X") = x
  rcases x with _ | _ | ⟨a, r⟩
  · rfl
  · rfl
  · rcases a with _ | _ | ⟨e, c⟩
    · rfl
    · rfl
    · rfl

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
  rcases x with _ | (_ | _ | _ | (n | ⟨n, d, hc⟩ | ⟨r, i, hi⟩) | _) | _
  case atom.number.complex =>
    rw [acl2Count_realpart_complex, acl2Count_imagpart_complex]; rfl
  all_goals simp [Ext.acl2Count, Ext.ratCount]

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
    booleanp_symbolp, booleanp_stringp, booleanp_characterp, booleanp_complexRationalp,
    -Logic.booleanp, -Logic.equal, -Logic.lt, -Logic.complexRationalp,
    -Logic.rationalp, -Logic.integerp, -Logic.consp, -Logic.symbolp, -Logic.stringp, -Logic.characterp]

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
  simp [acl2Numberp_plus, acl2Numberp_times, acl2Numberp_neg, acl2Numberp_reciprocal, -Logic.acl2Numberp]

theorem ax_AssociativityOfPlus (sym : SymPrims) :
    TermValid (ourStruct sym) axiomAssociativityOfPlus := by
  intro ρ; simp only [axiomAssociativityOfPlus, ksimp]
  apply equal_ne_nil
  simp only [plus_eq, re_ofC, im_ofC, add_assoc]

theorem ax_CommutativityOfPlus (sym : SymPrims) :
    TermValid (ourStruct sym) axiomCommutativityOfPlus := by
  intro ρ; simp only [axiomCommutativityOfPlus, ksimp]
  generalize ρ (acl2Sym "X") = x
  generalize ρ (acl2Sym "Y") = y
  rw [Logic.plus_comm x y]; simp

theorem ax_UnicityOf0 (sym : SymPrims) :
    TermValid (ourStruct sym) axiomUnicityOf0 := by
  intro ρ; simp only [axiomUnicityOf0, ksimp]
  simp [plus_zero_left, -Logic.fix]

theorem ax_InverseOfPlus (sym : SymPrims) :
    TermValid (ourStruct sym) axiomInverseOfPlus := by
  intro ρ; simp only [axiomInverseOfPlus, ksimp]
  apply equal_ne_nil
  simp [plus_eq, neg_eq, intVal_zero_eq]

theorem ax_AssociativityOfTimes (sym : SymPrims) :
    TermValid (ourStruct sym) axiomAssociativityOfTimes := by
  intro ρ; simp only [axiomAssociativityOfTimes, ksimp]
  apply equal_ne_nil
  simp only [times_eq, re_ofC, im_ofC, ofC_eq_iff]
  constructor <;> ring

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

theorem ax_InverseOfTimes (sym : SymPrims) :
    TermValid (ourStruct sym) axiomInverseOfTimes := by
  intro ρ; simp only [axiomInverseOfTimes, ksimp]
  generalize ρ _ = x
  qsimp
  have key : x = ofC (re x) (im x) → ¬ x = ofC 0 0 →
      re x * (re x / (re x * re x + im x * im x)) -
          im x * (-im x / (re x * re x + im x * im x)) = 1 ∧
        re x * (-im x / (re x * re x + im x * im x)) +
          im x * (re x / (re x * re x + im x * im x)) = 0 := by
    intro h1 h3
    have hn : re x * re x + im x * im x ≠ 0 := by
      intro h0
      have hr : re x = 0 := by nlinarith [mul_self_nonneg (re x), mul_self_nonneg (im x)]
      have hi : im x = 0 := by nlinarith [mul_self_nonneg (re x), mul_self_nonneg (im x)]
      apply h3; rw [h1, hr, hi]
    constructor
    · rw [mul_div_assoc', mul_div_assoc', ← sub_div, div_eq_one_iff_eq hn]; ring
    · rw [mul_div_assoc', mul_div_assoc', ← add_div, div_eq_zero_iff]; left; ring
  tauto

theorem ax_Distributivity (sym : SymPrims) :
    TermValid (ourStruct sym) axiomDistributivity := by
  intro ρ; simp only [axiomDistributivity, ksimp]
  qsimp
  rw [not_not]
  constructor <;> ring

theorem ax_LessThanOnOthers (sym : SymPrims) :
    TermValid (ourStruct sym) axiomLessThanOnOthers := by
  intro ρ; simp only [axiomLessThanOnOthers, ksimp]
  generalize ρ (acl2Sym "X") = x
  generalize ρ (acl2Sym "Y") = y
  apply equal_ne_nil
  simp only [lt_eq, plus_eq, neg_eq, re_ofC, im_ofC, re_intVal, im_intVal, Int.cast_zero]
  have h1 : re x < re y ↔ re x + -re y < 0 := by constructor <;> intro h <;> linarith
  have h2 : re x = re y ↔ re x + -re y = 0 := by constructor <;> intro h <;> linarith
  have h3 : im x < im y ↔ im x + -im y < 0 := by constructor <;> intro h <;> linarith
  simp only [h1, h2, h3]

theorem ax_Zero (sym : SymPrims) :
    TermValid (ourStruct sym) axiomZero := by
  intro ρ; simp only [axiomZero, ksimp]
  simp [Logic.toRat]

theorem ax_Trichotomy (sym : SymPrims) [SymLayer sym] :
    TermValid (ourStruct sym) axiomTrichotomy := by
  intro ρ; simp only [axiomTrichotomy, ksimp]
  generalize ρ _ = x
  qsimp
  have key : x = ofC (re x) (im x) →
      ¬ (0 < re x ∨ 0 = re x ∧ 0 < im x) → ¬ (0 < -re x ∨ 0 = -re x ∧ 0 < -im x) →
      x = ofC 0 0 := by
    intro h1 h2 h3
    have hr : re x = 0 := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with h | h
      · exact h3 (Or.inl (by linarith))
      · exact h2 (Or.inl h)
    have hi : im x = 0 := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with h | h
      · exact h3 (Or.inr ⟨by linarith, by linarith⟩)
      · exact h2 (Or.inr ⟨by linarith, h⟩)
    rw [h1, hr, hi]
  have k2 : ¬ ((0 < re x ∨ 0 = re x ∧ 0 < im x) ∧ (0 < -re x ∨ 0 = -re x ∧ 0 < -im x)) := by
    rintro ⟨a | ⟨a, a'⟩, b | ⟨b, b'⟩⟩ <;> linarith
  tauto

theorem ax_Positive (sym : SymPrims) [SymLayer sym] :
    TermValid (ourStruct sym) axiomPositive := by
  intro ρ; simp only [axiomPositive, ksimp]
  generalize ρ (acl2Sym "X") = x
  generalize ρ (acl2Sym "Y") = y
  qsimp
  have k1 : (0 < re x ∨ 0 = re x ∧ 0 < im x) → (0 < re y ∨ 0 = re y ∧ 0 < im y) →
      (0 < re x + re y ∨ 0 = re x + re y ∧ 0 < im x + im y) := by
    rintro (a | ⟨a, a'⟩) (b | ⟨b, b'⟩)
    · exact Or.inl (by linarith)
    · exact Or.inl (by linarith)
    · exact Or.inl (by linarith)
    · exact Or.inr ⟨by linarith, by linarith⟩
  have k2 : im x = 0 → im y = 0 → (0 < re x ∨ 0 = re x ∧ 0 < im x) →
      (0 < re y ∨ 0 = re y ∧ 0 < im y) →
      (0 < re x * re y - im x * im y ∨
        0 = re x * re y - im x * im y ∧ 0 < re x * im y + im x * re y) := by
    intro hx hy a b
    rw [hx] at a; rw [hy] at b
    simp only [lt_self_iff_false, and_false, or_false] at a b
    left; rw [hx, hy]; simpa using mul_pos a b
  have k2' : (x = ofC (re x) (im x) ∧ im x = 0) → (y = ofC (re y) (im y) ∧ im y = 0) →
      (0 < re x ∨ 0 = re x ∧ 0 < im x) → (0 < re y ∨ 0 = re y ∧ 0 < im y) →
      (0 < re x * re y - im x * im y ∨
        0 = re x * re y - im x * im y ∧ 0 < re x * im y + im x * re y) :=
    fun hx hy => k2 hx.2 hy.2
  clear k2
  generalize (0 < re x ∨ 0 = re x ∧ 0 < im x) = PX at *
  generalize (0 < re y ∨ 0 = re y ∧ 0 < im y) = PY at *
  generalize (0 < re x + re y ∨ 0 = re x + re y ∧ 0 < im x + im y) = S at *
  generalize (0 < re x * re y - im x * im y ∨
    0 = re x * re y - im x * im y ∧ 0 < re x * im y + im x * re y) = M at *
  generalize (x = ofC (re x) (im x) ∧ im x = 0) = RX at *
  generalize (y = ofC (re y) (im y) ∧ im y = 0) = RY at *
  tauto

theorem ax_RationalImplies1 (sym : SymPrims) :
    TermValid (ourStruct sym) axiomRationalImplies1 := by
  intro ρ; simp only [axiomRationalImplies1, ksimp]
  generalize ρ _ = x
  scases x <;> simp [Logic.toRat]
  rename_i n d hc
  have hd : 0 < d := by
    simp only [canonRat, Bool.and_eq_true, decide_eq_true_eq] at hc; omega
  simp [hd]

theorem ax_RationalImplies2 (sym : SymPrims) :
    TermValid (ourStruct sym) axiomRationalImplies2 := by
  intro ρ; simp only [axiomRationalImplies2, ksimp]
  generalize ρ _ = x
  simp only [ne_eq, implies_eq_nil, equal_eq_nil]
  rintro ⟨h1, h2⟩
  apply h2
  rcases x with _ | (_ | _ | _ | (n | ⟨n, d, hc⟩ | _) | _) | _ <;> try (simp at h1; done)
  · simp only [Logic.numerator, Logic.denominator]
    refine Eq.trans ?_ (ofC_re_im_of_num (v := intVal n) (by simp))
    rw [times_eq, reciprocal_eq, ofC_eq_iff]
    simp
  · have hd : d ≠ 0 := by
      simp only [canonRat, Bool.and_eq_true, decide_eq_true_eq] at hc; omega
    have hre : re (SExpr.atom (.number (.rational n d hc))) = (n : ℚ) / (d : ℚ) :=
      (re_of_not_complex rfl).1
    have him : im (SExpr.atom (.number (.rational n d hc))) = 0 := rfl
    simp only [Logic.numerator, Logic.denominator]
    refine Eq.trans ?_ (ofC_re_im_of_num (v := SExpr.atom (.number (.rational n d hc))) (by simp))
    rw [times_eq, reciprocal_eq, ofC_eq_iff, hre, him]
    have hd' : (d : ℚ) ≠ 0 := by exact_mod_cast hd
    simp only [re_ofC, im_ofC, re_intVal, im_intVal]
    constructor
    · push_cast; field_simp; ring
    · simp

theorem ax_ComplexImplies1 (sym : SymPrims) :
    TermValid (ourStruct sym) axiomComplexImplies1 := by
  intro ρ; simp only [axiomComplexImplies1, ksimp]
  generalize ρ _ = x
  scases x
  case atom.number.complex => simp [rationalp_fromRat, -Logic.rationalp]
  all_goals simp

theorem ax_NonzeroImagpart (sym : SymPrims) :
    TermValid (ourStruct sym) axiomNonzeroImagpart := by
  intro ρ; simp only [axiomNonzeroImagpart, ksimp]
  generalize ρ _ = x
  simp only [imagpart_eq, ne_eq, implies_eq_nil, not_eq_nil, equal_eq_nil,
    complexRationalp_eq_nil, intVal_zero_eq, ofC_eq_iff]
  rintro ⟨h1, h2⟩
  exact h1 (not_not.mp h2).1.symm

theorem ax_NonnegativeProduct (sym : SymPrims) :
    TermValid (ourStruct sym) axiomNonnegativeProduct := by
  intro ρ; simp only [axiomNonnegativeProduct, ksimp]
  generalize ρ _ = x
  qsimp
  rintro ⟨h1, h⟩
  rw [not_not] at h1 h
  rw [h1.2] at h
  have := mul_self_nonneg (re x)
  rcases h with h | ⟨h, h'⟩
  · linarith
  · simp at h'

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

theorem ax_LowestTerms (sym : SymPrims) :
    TermValid (ourStruct sym) axiomLowestTerms := by
  intro ρ; simp only [axiomLowestTerms, ksimp]
  generalize ρ (acl2Sym "X") = x
  generalize ρ (acl2Sym "N") = n
  generalize ρ (acl2Sym "R") = r
  generalize ρ (acl2Sym "Q") = q
  scases n <;> try (simp; done)
  scases r <;> try (simp; done)
  scases q <;> try (simp; done)
  rename_i a b c
  scases x <;> try (simp; done)
  · rename_i m
    simp only [Logic.integerp, Logic.rationalp, Logic.numerator, Logic.denominator]
    isimp
    have key : 0 < a → 1 = a * c → a = 1 := fun ha h1 =>
      Int.eq_one_of_mul_eq_one_right (by omega) h1.symm
    tauto
  · rename_i m d hc
    simp only [Logic.integerp, Logic.rationalp, Logic.numerator, Logic.denominator]
    isimp
    have key : 0 < a → m = a * b → (d : Int) = a * c → a = 1 := by
      intro ha hm hd
      simp only [canonRat, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
      have h1 : a.natAbs ∣ m.natAbs := by rw [hm, Int.natAbs_mul]; exact Nat.dvd_mul_right _ _
      have h2 : a.natAbs ∣ d := by
        have : d = a.natAbs * c.natAbs := by
          have := congrArg Int.natAbs hd
          simpa [Int.natAbs_mul] using this
        rw [this]; exact Nat.dvd_mul_right _ _
      have h3 := Nat.dvd_gcd h1 h2
      rw [hc.2] at h3
      have := Nat.dvd_one.mp h3
      omega
    tauto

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

theorem ax_CharCodeCodeCharIsIdentity (sym : SymPrims) :
    TermValid (ourStruct sym) axiomCharCodeCodeCharIsIdentity := by
  intro ρ; simp only [axiomCharCodeCodeCharIsIdentity, ksimp]
  generalize ρ _ = x
  scases x <;> try (simp; done)
  rename_i n
  simp only [Logic.integerp]
  isimp
  have key : ¬ n < 0 → n < 256 →
      Logic.charCode (Logic.codeChar (intVal n)) = intVal n := by
    intro h1 h2
    have h3 : 0 ≤ n := by omega
    simp [h3, h2]
    omega
  have e : ((256 : Nat) : Int) = 256 := rfl
  rw [e]
  tauto

theorem ax_CoerceInverse1 (sym : SymPrims) [SymLayer sym] :
    TermValid (ourStruct sym) axiomCoerceInverse1 := by
  intro ρ; simp only [axiomCoerceInverse1, ksimp]
  generalize ρ _ = x
  simp only [ne_eq, implies_eq_nil, equal_eq_nil]
  rintro ⟨h1, h2⟩
  apply h2
  rw [coerce_string_route, coerce_list_route]
  exact (characterListp_eq h1).symm

/-- `(stringp x) → (coerce (coerce x 'list) 'string) = x`: a string IS its
    list of character codes (BUG-028, fixed), so exploding it and collecting
    the codes again is the identity. -/
theorem ax_CoerceInverse2 (sym : SymPrims) [SymLayer sym] :
    TermValid (ourStruct sym) axiomCoerceInverse2 := by
  intro ρ; simp only [axiomCoerceInverse2, ksimp]
  generalize ρ _ = x
  simp only [ne_eq, implies_eq_nil, equal_eq_nil]
  rintro ⟨h1, h2⟩
  apply h2
  rw [coerce_string_route, coerce_list_route]
  scases x <;> simp at h1
  simp [makeCharacterList_chars]

theorem ax_StringpCoerce (sym : SymPrims) :
    TermValid (ourStruct sym) axiomStringpCoerce := by
  intro ρ; simp only [axiomStringpCoerce, ksimp]
  simp [coerce_string_route]

theorem ax_CharacterListpCoerce (sym : SymPrims) [SymLayer sym] :
    TermValid (ourStruct sym) axiomCharacterListpCoerce := by
  intro ρ; simp only [axiomCharacterListpCoerce, ksimp]
  generalize ρ _ = x
  rw [coerce_list_route]
  split
  · rename_i s
    simp [characterListp_ofList_chars s]
  · simp [Ext.characterListp]

/-- A character list is the list of its bytes. -/

theorem ax_NilSymbol (sym : SymPrims) [SymLayer sym] :
    TermValid (ourStruct sym) axiomNilSymbol := by
  intro ρ; simp only [axiomNilSymbol, ksimp]
  simp

theorem ax_StringSymbol (sym : SymPrims) [SymLayer sym] :
    TermValid (ourStruct sym) axiomStringSymbol := by
  intro ρ; simp only [axiomStringSymbol, ksimp]
  simp

theorem ax_CompletionOfPlus (sym : SymPrims) :
    TermValid (ourStruct sym) axiomCompletionOfPlus := by
  intro ρ; simp only [axiomCompletionOfPlus, ksimp]
  generalize ρ (acl2Sym "X") = x
  generalize ρ (acl2Sym "Y") = y
  apply equal_ne_nil
  by_cases hx : Logic.acl2Numberp x = SExpr.nil <;> by_cases hy : Logic.acl2Numberp y = SExpr.nil
  · rw [plus_nonnum_right x hy]; scases x <;> scases y <;> simp_all
  · rw [plus_comm, plus_nonnum_right y hx]; scases x <;> scases y <;> simp_all
  · rw [plus_nonnum_right x hy]; scases x <;> scases y <;> simp_all
  · scases x <;> scases y <;> simp_all

theorem ax_CompletionOfTimes (sym : SymPrims) :
    TermValid (ourStruct sym) axiomCompletionOfTimes := by
  intro ρ; simp only [axiomCompletionOfTimes, ksimp]
  generalize ρ (acl2Sym "X") = x
  generalize ρ (acl2Sym "Y") = y
  apply equal_ne_nil
  by_cases hx : Logic.acl2Numberp x = SExpr.nil <;> by_cases hy : Logic.acl2Numberp y = SExpr.nil
  · rw [times_nonnum_right x hy]; scases x <;> scases y <;> simp_all
  · rw [times_comm, times_nonnum_right y hx]; scases x <;> scases y <;> simp_all
  · rw [times_nonnum_right x hy]; scases x <;> scases y <;> simp_all
  · scases x <;> scases y <;> simp_all

theorem ax_CompletionOfUnaryMinus (sym : SymPrims) :
    TermValid (ourStruct sym) axiomCompletionOfUnaryMinus := by
  intro ρ; simp only [axiomCompletionOfUnaryMinus, ksimp]
  generalize ρ _ = x
  apply equal_ne_nil
  by_cases hx : Logic.acl2Numberp x = SExpr.nil
  · obtain ⟨h1, h2⟩ := parts_nonnum hx
    rw [neg_eq, h1, h2]; scases x <;> simp_all [intVal_zero_eq]
  · scases x <;> simp_all

theorem ax_CompletionOfUnarySlash (sym : SymPrims) :
    TermValid (ourStruct sym) axiomCompletionOfUnarySlash := by
  intro ρ; simp only [axiomCompletionOfUnarySlash, ksimp]
  generalize ρ _ = x
  apply equal_ne_nil
  by_cases hx : Logic.acl2Numberp x = SExpr.nil
  · obtain ⟨h1, h2⟩ := parts_nonnum hx
    have : Logic.reciprocal x = intVal 0 := by
      rw [reciprocal_eq, h1, h2, intVal_zero_eq]; simp
    rw [this]; scases x <;> simp_all
  · by_cases h0 : x = intVal 0
    · subst h0
      have : Logic.reciprocal (intVal 0) = intVal 0 := by
        rw [reciprocal_eq, intVal_zero_eq]; simp
      simp [this]
    · scases x <;> simp_all

theorem ax_CompletionOfLessThan (sym : SymPrims) :
    TermValid (ourStruct sym) axiomCompletionOfLessThan := by
  intro ρ; simp only [axiomCompletionOfLessThan, ksimp]
  generalize hx : ρ (acl2Sym "X") = x
  generalize hy : ρ (acl2Sym "Y") = y
  rw [Term.let, evalTerm_subst]
  have hne : acl2Sym "Y1" ≠ acl2Sym "X1" := by decide
  have h1 : substVal (ourStruct sym) ρ
      ([(acl2Sym "X1", callIf (callAcl2Numberp varX) varX constZero),
        (acl2Sym "Y1", callIf (callAcl2Numberp varY) varY constZero)].map Prod.toSigma).toFinmap
      (acl2Sym "X1") = Logic.fix x := by
    simp only [substVal, List.map_cons, List.map_nil, Finmap.dlookup_list_toFinmap, Prod.toSigma,
      List.dlookup_cons_eq, ksimp, hx, if_numberp_fix]
  have h2 : substVal (ourStruct sym) ρ
      ([(acl2Sym "X1", callIf (callAcl2Numberp varX) varX constZero),
        (acl2Sym "Y1", callIf (callAcl2Numberp varY) varY constZero)].map Prod.toSigma).toFinmap
      (acl2Sym "Y1") = Logic.fix y := by
    simp only [substVal, List.map_cons, List.map_nil, Finmap.dlookup_list_toFinmap, Prod.toSigma]
    rw [List.dlookup_cons_ne _ _ hne]
    simp only [List.dlookup_cons_eq, ksimp, hy, if_numberp_fix]
  simp only [ksimp] at h1 h2
  simp only [ksimp, h1, h2]
  apply equal_ne_nil
  have hre := realpart_eq
  have him := imagpart_eq
  have hfr : ∀ v, re (Logic.fix v) = re v := by intro v; rw [← ofC_re_im]; simp
  have hfi : ∀ v, im (Logic.fix v) = im v := by intro v; rw [← ofC_re_im]; simp
  simp only [hre, him, hfr, hfi]
  by_cases hrat : Logic.rationalp x ≠ SExpr.nil ∧ Logic.rationalp y ≠ SExpr.nil
  · have hc : Logic.if_ (Logic.rationalp x) (Logic.rationalp y) SExpr.nil ≠ SExpr.nil := by
      obtain ⟨h1, h2⟩ := hrat
      cases hrx : Logic.rationalp x <;> simp_all
    cases hc' : Logic.if_ (Logic.rationalp x) (Logic.rationalp y) SExpr.nil <;> simp_all
  · have hc : Logic.if_ (Logic.rationalp x) (Logic.rationalp y) SExpr.nil = SExpr.nil := by
      rw [if_eq_nil]; by_cases h : Logic.rationalp x = SExpr.nil <;> simp_all
    rw [hc, lt_eq x y]
    have hlt : ∀ p q : ℚ, Logic.lt (ofC p 0) (ofC q 0) = if p < q then SExpr.t else SExpr.nil := by
      intro p q; rw [lt_eq]; simp
    have heq : ∀ p q : ℚ, Logic.equal (ofC p 0) (ofC q 0) = if p = q then SExpr.t else SExpr.nil := by
      intro p q
      by_cases h : p = q
      · subst h; simp
      · have : ofC p 0 ≠ ofC q 0 := fun e => h (ofC_eq_iff.mp e).1
        simp [h, this]
    rw [hlt, hlt, heq]
    by_cases h1 : re x < re y
    · simp [h1]
    · by_cases h2 : re x = re y
      · by_cases h3 : im x < im y <;> simp [h2, h3]
      · simp [h1, h2]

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

theorem ax_CompletionOfCodeChar (sym : SymPrims) :
    TermValid (ourStruct sym) axiomCompletionOfCodeChar := by
  intro ρ; simp only [axiomCompletionOfCodeChar, ksimp]
  generalize ρ _ = x
  apply equal_ne_nil
  scases x <;> try (simp; done)
  rename_i n
  by_cases h1 : n < 0
  · have h3 : ¬ 0 ≤ n := by omega
    simp [h1, h3, Logic.toRat]
  · have h3 : 0 ≤ n := by omega
    by_cases h2 : n < 256 <;> simp [h1, h2, h3, Logic.toRat]

theorem ax_CompletionOfCoerce (sym : SymPrims) [SymLayer sym] :
    TermValid (ourStruct sym) axiomCompletionOfCoerce := by
  intro ρ; simp only [axiomCompletionOfCoerce, ksimp]
  generalize ρ (acl2Sym "X") = x
  generalize ρ (acl2Sym "Y") = y
  apply equal_ne_nil
  by_cases hy : y = symListVal
  · subst hy
    rw [coerce_list_route]
    scases x <;> simp
  · have h : (y == symListVal) = false := by simpa using hy
    rw [coerce_string_route, makeCharacterList_ext]
    simp [Logic.coerce, h]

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

theorem ax_Acl2CountType (sym : SymPrims) :
    TermValid (ourStruct sym) axiomAcl2CountType := by
  intro ρ; simp only [axiomAcl2CountType, ksimp]
  obtain ⟨n, hn, h⟩ := acl2Count_nonneg (ρ (acl2Sym "X"))
  rw [h]
  have : ¬ n < 0 := by omega
  simp [Logic.toRat, this]

/-! ## Refuted axioms

(none: `coerce-inverse-2` is proved since BUG-028 was fixed, `square-of-i`
and `imagpart-complex` since BUG-009 was; see `ax_CoerceInverse2`,
`ax_SquareOfI`, `ax_ImagpartComplex`) -/

/-! ## Axioms about primitives our model does not have

`BAD-ATOM<=` first (independent of the symbol/package layer), then the
complex-number axioms (about the model's own `COMPLEX` since BUG-009 was
fixed), then the symbol/package axioms, which stay assumptions. -/

theorem badAtom_nil (x : SExpr) : Ext.badAtom x = SExpr.nil := by
  scases x <;> simp [Ext.badAtom]

theorem ax_BadAtomLeqAntisymmetric (sym : SymPrims) :
    TermValid (ourStruct sym) axiomBadAtomLeqAntisymmetric := by
  intro ρ; simp only [axiomBadAtomLeqAntisymmetric, ksimp, badAtom_nil]
  simp

theorem ax_BadAtomLeqTransitive (sym : SymPrims) :
    TermValid (ourStruct sym) axiomBadAtomLeqTransitive := by
  intro ρ; simp only [axiomBadAtomLeqTransitive, ksimp, badAtom_nil]
  simp only [ne_eq, implies_eq_nil, if_eq_nil]
  tauto

theorem ax_BadAtomLeqTotal (sym : SymPrims) :
    TermValid (ourStruct sym) axiomBadAtomLeqTotal := by
  intro ρ; simp only [axiomBadAtomLeqTotal, ksimp, badAtom_nil]
  simp

/-- What the soundness result asks of an interpretation of `BAD-ATOM<=`,
    the one axiomatised primitive the model lacks outside the symbol/package
    layer: that it returns a boolean. This is exactly the content of
    `BOOLEANP-BAD-ATOM<=`; the other three `BAD-ATOM<=` axioms constrain it
    only on bad atoms, of which the universe has none (`badAtom_nil`), and so
    hold for every interpretation. It is NOT part of the project's model:
    the evaluator refuses `BAD-ATOM<=`. -/
class BadAtomLeqInterp (sym : SymPrims) : Prop where
  badAtomLeq : ∀ a b, sym (acl2Sym "BAD-ATOM<=") [a, b] = SExpr.t ∨
    sym (acl2Sym "BAD-ATOM<=") [a, b] = SExpr.nil

theorem ax_BooleanpBadAtomLeq (sym : SymPrims) [SymLayer sym] [BadAtomLeqInterp sym] :
    TermValid (ourStruct sym) axiomBooleanpBadAtomLeq := by
  intro ρ; simp only [axiomBooleanpBadAtomLeq, ksimp]
  rcases BadAtomLeqInterp.badAtomLeq (sym := sym) (ρ (acl2Sym "X")) (ρ (acl2Sym "Y")) with h | h <;>
    simp [h]

/-! ## The complex-number axioms, of the model's own `COMPLEX` -/

/-- `#c(0 1)`, as the Kestrel term for it evaluates. -/
theorem complex_zero_one :
    Logic.complex (intVal ((0 : ℕ) : ℤ)) (intVal ((1 : ℕ) : ℤ)) = ofC 0 1 := by
  rw [complex_eq]; simp

theorem ax_ComplexDefinition (sym : SymPrims) :
    TermValid (ourStruct sym) axiomComplexDefinition := by
  intro ρ; simp only [axiomComplexDefinition, term_i, ksimp, complex_zero_one]
  generalize ρ (acl2Sym "X") = x
  generalize ρ (acl2Sym "Y") = y
  simp only [ne_eq, implies_eq_nil, equal_eq_nil, and_eq_nil]
  rintro ⟨hxy, h⟩
  have hx : ¬ Logic.rationalp x = SExpr.nil := fun e => hxy (Or.inl e)
  have hy : ¬ Logic.rationalp y = SExpr.nil := fun e => hxy (Or.inr e)
  rw [rationalp_eq_nil, not_not] at hx hy
  apply h
  rw [complex_eq, plus_eq, times_eq, ofC_eq_iff]
  simp [hx.2, hy.2]

/-- `(* #c(0 1) #c(0 1)) = -1`. -/
theorem ax_SquareOfI (sym : SymPrims) : TermValid (ourStruct sym) axiomSquareOfI := by
  intro ρ; simp only [axiomSquareOfI, term_i, term_int_neg1, ksimp, complex_zero_one]
  apply equal_ne_nil
  refine Eq.trans ?_ (ofC_re_im_of_num (v := intVal (-((1 : ℕ) : ℤ))) (by simp))
  rw [times_eq, ofC_eq_iff]
  simp

theorem ax_RealpartImagpartElim (sym : SymPrims) :
    TermValid (ourStruct sym) axiomRealpartImagpartElim := by
  intro ρ; simp only [axiomRealpartImagpartElim, ksimp]
  generalize ρ _ = x
  simp only [ne_eq, implies_eq_nil, equal_eq_nil]
  rintro ⟨h1, h⟩
  apply h
  rw [complex_eq, realpart_eq, imagpart_eq]
  simp only [re_ofC, im_ofC, ↓reduceIte]
  exact ofC_re_im_of_num h1

theorem ax_RealpartComplex (sym : SymPrims) :
    TermValid (ourStruct sym) axiomRealpartComplex := by
  intro ρ; simp only [axiomRealpartComplex, ksimp]
  generalize ρ (acl2Sym "X") = x
  generalize ρ (acl2Sym "Y") = y
  simp only [ne_eq, implies_eq_nil, equal_eq_nil, and_eq_nil]
  rintro ⟨hxy, h⟩
  have hx : ¬ Logic.rationalp x = SExpr.nil := fun e => hxy (Or.inl e)
  rw [rationalp_eq_nil, not_not] at hx
  apply h
  rw [realpart_eq, complex_eq]
  simp only [re_ofC, hx.2, ↓reduceIte]
  have := hx.1; rw [hx.2] at this; exact this.symm

/-- `(imagpart (complex x y)) = y` for rational `x`, `y`. -/
theorem ax_ImagpartComplex (sym : SymPrims) :
    TermValid (ourStruct sym) axiomImagpartComplex := by
  intro ρ; simp only [axiomImagpartComplex, ksimp]
  generalize ρ (acl2Sym "X") = x
  generalize ρ (acl2Sym "Y") = y
  simp only [ne_eq, implies_eq_nil, equal_eq_nil, and_eq_nil]
  rintro ⟨hxy, h⟩
  have hy : ¬ Logic.rationalp y = SExpr.nil := fun e => hxy (Or.inr e)
  rw [rationalp_eq_nil, not_not] at hy
  apply h
  rw [imagpart_eq, complex_eq]
  simp only [im_ofC, hy.2, ↓reduceIte]
  have := hy.1; rw [hy.2] at this; exact this.symm

theorem ax_CompletionOfComplex (sym : SymPrims) :
    TermValid (ourStruct sym) axiomCompletionOfComplex := by
  intro ρ; simp only [axiomCompletionOfComplex, ksimp]
  generalize ρ (acl2Sym "X") = x
  generalize ρ (acl2Sym "Y") = y
  apply equal_ne_nil
  have key : ∀ v : SExpr, (if im (Logic.if_ (Logic.rationalp v) v (intVal 0)) = 0
      then re (Logic.if_ (Logic.rationalp v) v (intVal 0)) else 0) = if im v = 0 then re v else 0 := by
    intro v
    rcases v with _ | (_ | _ | _ | (n | ⟨n, d, hc⟩ | ⟨r, i, hi⟩) | _) | _
    case atom.number.complex =>
      have : i ≠ 0 := fun h => hi (by simp [h])
      have him : im (.atom (.number (.complex r i hi))) = i := rfl
      simp [him, this]
    all_goals simp [im, re, Logic.numberParts, Logic.rationalValue]
  rw [complex_eq, complex_eq, key, key]

/-- The 20 Kestrel axioms about the symbol/package layer
    (`SYMBOL-NAME`, `SYMBOL-PACKAGE-NAME`, `INTERN-IN-PACKAGE-OF-SYMBOL`,
    `PKG-WITNESS`, `PKG-IMPORTS`), which our model has no counterpart for:
    their truth turns on the interpretation `sym`, so here they are an
    ASSUMPTION on `sym`, one field per axiom. `Soundness/SymTarget.lean`
    exhibits a `sym` that satisfies them (`symPkgAxioms_interp`);
    `Soundness/Symbols.lean` proves what every such `sym` must do. -/
class SymPkgAxioms (sym : SymPrims) : Prop where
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
  ax_CompletionOfInternInPackageOfSymbol : TermValid (ourStruct sym) axiomCompletionOfInternInPackageOfSymbol
  ax_CompletionOfSymbolName : TermValid (ourStruct sym) axiomCompletionOfSymbolName
  ax_CompletionOfSymbolPackageName : TermValid (ourStruct sym) axiomCompletionOfSymbolPackageName
  ax_CompletionOfPkgImports : TermValid (ourStruct sym) axiomCompletionOfPkgImports
  ax_SymbolListpPkgImports : TermValid (ourStruct sym) axiomSymbolListpPkgImports
  ax_NoDuplicatespEqPkgImports : TermValid (ourStruct sym) axiomNoDuplicatespEqPkgImports
  ax_SymbolpPkgWitness : TermValid (ourStruct sym) axiomSymbolpPkgWitness

end ACL2.Soundness
