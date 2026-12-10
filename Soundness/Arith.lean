import Soundness.Prims
import Mathlib.Tactic.Ring
import ACL2Lean.NumericLemmas
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.Order.Field.Basic

/-!
# The model's numbers are the complex rationals

`re`/`im`/`ofC` relate this project's number values (`Logic.numberParts`,
`Logic.mkParts`: a canonical rational, or a pair of rationals with nonzero
imaginary part) to pairs over Mathlib's `ℚ`, so that the Kestrel field and
order axioms become polynomial facts about `ℚ`, one per component.
Statements about the trusted core's arithmetic only.
-/

namespace ACL2.Soundness

open ACL2.Logic

/-- The real part of the number a value denotes (non-numbers denote `0`, as
    ACL2's arithmetic completes them). -/
def re (v : SExpr) : ℚ := (Logic.numberParts v).1
/-- The imaginary part of the number a value denotes. -/
def im (v : SExpr) : ℚ := (Logic.numberParts v).2

/-- The model's value for the complex rational `r + i·#c(0 1)`. -/
def ofC (r i : ℚ) : SExpr := Logic.mkParts r i

/-- The model's value for a rational. -/
def ofQ (q : ℚ) : SExpr := ofC q 0

@[simp] theorem re_ofC (r i : ℚ) : re (ofC r i) = r := by
  simp [re, ofC, Logic.numberParts_mkParts]
@[simp] theorem im_ofC (r i : ℚ) : im (ofC r i) = i := by
  simp [im, ofC, Logic.numberParts_mkParts]

theorem ofC_eq_iff {r i r' i' : ℚ} : ofC r i = ofC r' i' ↔ r = r' ∧ i = i' := by
  constructor
  · intro h
    exact ⟨by simpa using congrArg re h, by simpa using congrArg im h⟩
  · rintro ⟨rfl, rfl⟩; rfl

/-- Numbers are stored canonically: a value's parts rebuild it. -/
theorem ofC_re_im (v : SExpr) : ofC (re v) (im v) = Logic.fix v := by
  rcases v with _ | (_ | _ | _ | (n | ⟨n, d, hc⟩ | ⟨r, i, hi⟩) | _) | _
  case atom.number.int =>
    show SExpr.atom (.number (Number.fromParts (Rat.ofInt n) 0)) = _
    simp [Number.fromParts, Number.fromRat, Rat.ofInt]
  case atom.number.rational =>
    have hc' := hc
    simp only [canonRat, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc'
    show SExpr.atom (.number (Number.fromParts ⟨n, d, _, _⟩ 0)) = _
    have h1 : d ≠ 1 := by omega
    simp [Number.fromParts, Number.fromRat, h1]
  case atom.number.complex =>
    show SExpr.atom (.number (Number.fromParts r i)) = _
    simp [Number.fromParts, hi]
  all_goals rfl

theorem ofC_re_im_of_num {v : SExpr} (h : Logic.acl2Numberp v ≠ SExpr.nil) :
    ofC (re v) (im v) = v := by
  rw [ofC_re_im]
  rcases v with _ | (_ | _ | _ | _ | _) | _ <;> simp_all

@[simp] theorem re_intVal (n : Int) : re (intVal n) = n := by
  show Rat.ofInt n = _; rfl
@[simp] theorem im_intVal (n : Int) : im (intVal n) = 0 := rfl

theorem ofQ_int (n : Int) : ofQ (n : ℚ) = intVal n := by
  have := ofC_re_im (intVal n); simpa [ofQ] using this

theorem toRat_den_ne_zero (v : SExpr) : (Logic.toRat v).2 ≠ 0 := by
  rcases v with _ | (_ | _ | _ | (_ | ⟨n, d, hc⟩ | _) | _) | _ <;> try (simp [Logic.toRat]; done)
  simp only [canonRat, Bool.and_eq_true, decide_eq_true_eq] at hc
  simp only [Logic.toRat]; omega

/-- A non-complex value's real part, from the numerator/denominator pair the
    rational branches of the arithmetic primitives compute with. -/
theorem re_of_not_complex {v : SExpr} (h : Logic.isComplex v = false) :
    re v = ((Logic.toRat v).1 : ℚ) / ((Logic.toRat v).2 : ℚ) ∧ im v = 0 := by
  have hp := Logic.numberParts_of_not_complex v h
  obtain ⟨hn, hd⟩ := Logic.rationalValue_num_den v
  refine ⟨?_, by simp [im, hp]⟩
  simp only [re, hp, ← hn, ← hd]
  exact (Rat.num_div_den _).symm

theorem mkNumber_eq (n : Int) (d : Nat) :
    Logic.mkNumber n d = ofQ ((n : ℚ) / (d : ℚ)) := by
  rw [Logic.mkNumber_eq_fromRat, ← Rat.mkRat_eq_div]; rfl

theorem isComplex_or_false {a b : SExpr} (h : ¬ (Logic.isComplex a || Logic.isComplex b) = true) :
    Logic.isComplex a = false ∧ Logic.isComplex b = false := by
  simpa using h

theorem plus_eq (a b : SExpr) : Logic.plus a b = ofC (re a + re b) (im a + im b) :=
  Logic.plus_parts a b

theorem times_eq (a b : SExpr) :
    Logic.times a b = ofC (re a * re b - im a * im b) (re a * im b + im a * re b) := by
  by_cases h : (Logic.isComplex a || Logic.isComplex b) = true
  · simp only [Logic.times, h, ↓reduceIte]; rfl
  · obtain ⟨ha, hb⟩ := isComplex_or_false h
    obtain ⟨ra, ia⟩ := re_of_not_complex ha
    obtain ⟨rb, ib⟩ := re_of_not_complex hb
    have e : Logic.times a b = Logic.mkNumber
        ((Logic.toRat a).1 * (Logic.toRat b).1)
        ((Logic.toRat a).2 * (Logic.toRat b).2) := by
      simp only [Logic.times, ha, hb, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
    rw [e, mkNumber_eq, ofQ, ofC_eq_iff, ia, ib, ra, rb]
    have ha' : ((Logic.toRat a).2 : ℚ) ≠ 0 := by exact_mod_cast toRat_den_ne_zero a
    have hb' : ((Logic.toRat b).2 : ℚ) ≠ 0 := by exact_mod_cast toRat_den_ne_zero b
    constructor
    · push_cast; field_simp; ring
    · ring

theorem neg_eq (a : SExpr) : Logic.neg a = ofC (- re a) (- im a) := by
  by_cases h : Logic.isComplex a = true
  · simp only [Logic.neg, h, ↓reduceIte]; rfl
  · have ha : Logic.isComplex a = false := by simpa using h
    obtain ⟨ra, ia⟩ := re_of_not_complex ha
    have e : Logic.neg a = Logic.mkNumber (-(Logic.toRat a).1) (Logic.toRat a).2 := by
      simp only [Logic.neg, ha, Bool.false_eq_true, ↓reduceIte]
    rw [e, mkNumber_eq, ofQ, ofC_eq_iff, ia, ra]
    constructor
    · push_cast; ring
    · ring

theorem lt_eq (a b : SExpr) :
    Logic.lt a b = if re a < re b ∨ (re a = re b ∧ im a < im b) then SExpr.t else SExpr.nil := by
  by_cases h : (Logic.isComplex a || Logic.isComplex b) = true
  · simp only [Logic.lt, h, ↓reduceIte]; rfl
  · obtain ⟨ha, hb⟩ := isComplex_or_false h
    obtain ⟨ra, ia⟩ := re_of_not_complex ha
    obtain ⟨rb, ib⟩ := re_of_not_complex hb
    have ha' : (0 : ℚ) < ((Logic.toRat a).2 : ℚ) := by
      exact_mod_cast Nat.pos_of_ne_zero (toRat_den_ne_zero a)
    have hb' : (0 : ℚ) < ((Logic.toRat b).2 : ℚ) := by
      exact_mod_cast Nat.pos_of_ne_zero (toRat_den_ne_zero b)
    have key : (re a < re b ∨ (re a = re b ∧ im a < im b)) ↔
        (Logic.toRat a).1 * ((Logic.toRat b).2 : Int) < (Logic.toRat b).1 * ((Logic.toRat a).2 : Int) := by
      rw [ia, ib, ra, rb]
      simp only [lt_self_iff_false, and_false, or_false]
      rw [div_lt_div_iff₀ ha' hb']
      exact_mod_cast Iff.rfl
    have e : Logic.lt a b = if (Logic.toRat a).1 * ((Logic.toRat b).2 : Int) <
        (Logic.toRat b).1 * ((Logic.toRat a).2 : Int) then SExpr.t else SExpr.nil := by
      simp only [Logic.lt, ha, hb, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
    rw [e]; simp only [key]

/-- The reciprocal: `conj x / |x|²`, and `0` at `0` (ℚ's `x / 0 = 0`). -/
theorem reciprocal_eq (a : SExpr) :
    Logic.reciprocal a =
      ofC (re a / (re a * re a + im a * im a)) (- im a / (re a * re a + im a * im a)) := by
  by_cases h : Logic.isComplex a = true
  · have e : Logic.reciprocal a =
        ofC ((1 * re a + 0 * im a) / (re a * re a + im a * im a))
          ((0 * re a - 1 * im a) / (re a * re a + im a * im a)) := by
      simp only [Logic.reciprocal, Logic.div, h, Bool.or_true, ↓reduceIte]; rfl
    rw [e]; simp
  · have ha : Logic.isComplex a = false := by simpa using h
    obtain ⟨ra, ia⟩ := re_of_not_complex ha
    have hd := toRat_den_ne_zero a
    have hd' : ((Logic.toRat a).2 : ℚ) ≠ 0 := by exact_mod_cast hd
    have e : Logic.reciprocal a =
        if (Logic.toRat a).1 == 0 then intVal 0
        else Logic.mkNumber
          (if (Logic.toRat a).1 < 0 then -(1 * ((Logic.toRat a).2 : Int)) else 1 * ((Logic.toRat a).2 : Int))
          (1 * (Logic.toRat a).1.natAbs) := by
      have hc : (Logic.isComplex (intVal 1) || Logic.isComplex a) = false := by rw [ha]; rfl
      simp only [Logic.reciprocal, Logic.div, hc, Bool.false_eq_true, ↓reduceIte]
      rfl
    rw [e, ia, ra]
    generalize Logic.toRat a = p at *
    obtain ⟨n, d⟩ := p
    dsimp only at *
    by_cases h0 : n = 0
    · subst h0; simp [← ofQ_int, ofQ]
    · have hn' : (n : ℚ) ≠ 0 := by exact_mod_cast h0
      simp only [beq_iff_eq, h0, ↓reduceIte, mkNumber_eq, ofQ, ofC_eq_iff]
      refine ⟨?_, by simp⟩
      by_cases hneg : n < 0
      · have h1 : ((n.natAbs : ℕ) : Int) = -n := by omega
        have h2 : ((n.natAbs : ℕ) : ℚ) = -(n : ℚ) := by
          rw [← Int.cast_natCast, h1]; simp
        simp only [hneg, ↓reduceIte, mul_zero, add_zero]
        push_cast
        rw [h2]; field_simp
      · have h1 : ((n.natAbs : ℕ) : Int) = n := by omega
        have h2 : ((n.natAbs : ℕ) : ℚ) = (n : ℚ) := by
          rw [← Int.cast_natCast, h1]
        simp only [hneg, ↓reduceIte, mul_zero, add_zero]
        push_cast
        rw [h2]; field_simp

theorem complex_eq (a b : SExpr) :
    Logic.complex a b = ofC (if im a = 0 then re a else 0) (if im b = 0 then re b else 0) := by
  have key : ∀ v : SExpr, Logic.rationalValue v = if im v = 0 then re v else 0 := by
    intro v
    rcases v with _ | (_ | _ | _ | (n | ⟨n, d, hc⟩ | ⟨r, i, hi⟩) | _) | _
    case atom.number.complex =>
      have : i ≠ 0 := fun h => hi (by simp [h])
      simp [im, Logic.numberParts, Logic.rationalValue, this]
    all_goals simp [im, re, Logic.numberParts]
  simp only [Logic.complex, key]; rfl

theorem realpart_eq (v : SExpr) : Logic.realpart v = ofC (re v) 0 := by
  rcases v with _ | (_ | _ | _ | (n | ⟨n, d, hc⟩ | ⟨r, i, hi⟩) | _) | _
  case atom.number.complex => rfl
  case atom.number.int => exact (ofC_re_im (intVal n)).symm
  case atom.number.rational => exact (ofC_re_im (.atom (.number (.rational n d hc)))).symm
  all_goals exact (ofC_re_im (intVal 0)).symm

theorem imagpart_eq (v : SExpr) : Logic.imagpart v = ofC (im v) 0 := by
  rcases v with _ | (_ | _ | _ | (n | ⟨n, d, hc⟩ | ⟨r, i, hi⟩) | _) | _
  case atom.number.complex => rfl
  all_goals exact (ofC_re_im (intVal 0)).symm

theorem acl2Numberp_plus (a b : SExpr) : Logic.acl2Numberp (Logic.plus a b) = SExpr.t := by
  rw [plus_eq]; rfl
theorem acl2Numberp_times (a b : SExpr) : Logic.acl2Numberp (Logic.times a b) = SExpr.t := by
  rw [times_eq]; rfl
theorem acl2Numberp_neg (a : SExpr) : Logic.acl2Numberp (Logic.neg a) = SExpr.t := by
  rw [neg_eq]; rfl
theorem acl2Numberp_reciprocal (a : SExpr) : Logic.acl2Numberp (Logic.reciprocal a) = SExpr.t := by
  rw [reciprocal_eq]; rfl

theorem times_comm (a b : SExpr) : Logic.times a b = Logic.times b a := by
  rw [times_eq, times_eq, ofC_eq_iff]; constructor <;> ring

theorem parts_nonnum {y : SExpr} (h : Logic.acl2Numberp y = SExpr.nil) : re y = 0 ∧ im y = 0 := by
  rcases y with _ | (_ | _ | _ | _ | _) | _ <;> simp_all [re, im, Logic.numberParts, Logic.rationalValue]

theorem plus_zero_left (x : SExpr) : Logic.plus (intVal 0) x = Logic.fix x := by
  rw [plus_eq, ← ofC_re_im]; simp

theorem times_one_left (x : SExpr) : Logic.times (intVal 1) x = Logic.fix x := by
  rw [times_eq, ← ofC_re_im]; simp

theorem plus_nonnum_right (x : SExpr) {y : SExpr} (h : Logic.acl2Numberp y = SExpr.nil) :
    Logic.plus x y = Logic.fix x := by
  obtain ⟨h1, h2⟩ := parts_nonnum h
  rw [plus_eq, ← ofC_re_im, h1, h2]; simp

theorem times_nonnum_right (x : SExpr) {y : SExpr} (h : Logic.acl2Numberp y = SExpr.nil) :
    Logic.times x y = intVal 0 := by
  obtain ⟨h1, h2⟩ := parts_nonnum h
  rw [times_eq, h1, h2, ← ofQ_int 0]; simp [ofQ]

theorem equal_ne_nil {a b : SExpr} (h : a = b) : Logic.equal a b ≠ SExpr.nil := by
  subst h; simp

theorem implies_eq_nil (p q : SExpr) : Logic.implies p q = SExpr.nil ↔ p ≠ SExpr.nil ∧ q = SExpr.nil := by
  cases p <;> cases q <;> simp
theorem if_eq_nil (c a b : SExpr) :
    Logic.if_ c a b = SExpr.nil ↔ (c ≠ SExpr.nil ∧ a = SExpr.nil) ∨ (c = SExpr.nil ∧ b = SExpr.nil) := by
  cases c <;> simp
/-- `Term.and [a, b]` is `(if a b nil)`. -/
theorem and_eq_nil (a b : SExpr) :
    Logic.if_ a b SExpr.nil = SExpr.nil ↔ a = SExpr.nil ∨ b = SExpr.nil := by
  cases a <;> simp
theorem not_eq_nil (a : SExpr) : Logic.not a = SExpr.nil ↔ a ≠ SExpr.nil := by
  cases a <;> simp
theorem equal_eq_nil (a b : SExpr) : Logic.equal a b = SExpr.nil ↔ a ≠ b := by
  by_cases h : a = b <;> simp [h]
theorem lt_eq_nil (a b : SExpr) :
    Logic.lt a b = SExpr.nil ↔ ¬ (re a < re b ∨ (re a = re b ∧ im a < im b)) := by
  rw [lt_eq]; split <;> simp_all
theorem acl2Numberp_eq_nil (x : SExpr) :
    Logic.acl2Numberp x = SExpr.nil ↔ x ≠ ofC (re x) (im x) := by
  rw [ofC_re_im]; rcases x with _ | (_ | _ | _ | _ | _) | _ <;> simp
theorem complexRationalp_eq_nil (x : SExpr) :
    Logic.complexRationalp x = SExpr.nil ↔ im x = 0 := by
  rcases x with _ | (_ | _ | _ | (n | ⟨n, d, hc⟩ | ⟨r, i, hi⟩) | _) | _
  case atom.number.complex =>
    have : i ≠ 0 := fun h => hi (by simp [h])
    simp [im, Logic.numberParts, this]
  all_goals simp [im, Logic.numberParts]
theorem rationalp_eq_nil (x : SExpr) :
    Logic.rationalp x = SExpr.nil ↔ ¬ (x = ofC (re x) (im x) ∧ im x = 0) := by
  rw [← complexRationalp_eq_nil]
  have h1 := acl2Numberp_eq_nil x
  constructor
  · rintro hr ⟨hx, hc⟩
    have hn : Logic.acl2Numberp x ≠ SExpr.nil := fun h => (h1.mp h) hx
    revert hr hn hc
    rcases x with _ | (_ | _ | _ | (_ | _ | _) | _) | _ <;> simp
  · intro h
    by_contra hr
    apply h
    refine ⟨?_, ?_⟩
    · by_contra hx
      have hn := h1.mpr hx
      revert hr hn
      rcases x with _ | (_ | _ | _ | (_ | _ | _) | _) | _ <;> simp
    · revert hr
      rcases x with _ | (_ | _ | _ | (_ | _ | _) | _) | _ <;> simp
theorem integerp_eq_nil (x : SExpr) : Logic.integerp x = SExpr.nil ↔ ¬ ∃ n : Int, x = intVal n := by
  rcases x with _ | (_ | _ | _ | (_ | _ | _) | _) | _ <;> simp

theorem ofQ_zero : ofQ 0 = intVal 0 := by simpa using ofQ_int 0
theorem ofQ_one : ofQ 1 = intVal 1 := by simpa using ofQ_int 1
theorem intVal_zero_eq : intVal 0 = ofC 0 0 := ofQ_zero.symm
theorem intVal_one_eq : intVal 1 = ofC 1 0 := ofQ_one.symm

/-- Simp set turning a term-validity goal into a statement about the real
    and imaginary parts, in `ℚ`. -/
macro "qsimp" : tactic =>
  `(tactic| simp only [ne_eq, implies_eq_nil, if_eq_nil, not_eq_nil, equal_eq_nil, lt_eq_nil,
      acl2Numberp_eq_nil, rationalp_eq_nil, complexRationalp_eq_nil, plus_eq, times_eq, neg_eq,
      reciprocal_eq, complex_eq, re_ofC, im_ofC, re_intVal, im_intVal, intVal_zero_eq,
      intVal_one_eq, ofC_eq_iff, Int.cast_zero, Int.cast_one])

theorem if_numberp_fix (x : SExpr) :
    Logic.if_ (Logic.acl2Numberp x) x (intVal 0) = Logic.fix x := by
  rcases x with _ | (_ | _ | _ | _ | _) | _ <;> simp

theorem lt_int_eq_nil (a b : Int) : Logic.lt (intVal a) (intVal b) = SExpr.nil ↔ ¬ a < b := by
  rw [Logic.lt_int]; split <;> simp_all

/-- Simp set turning a goal about integer-valued primitives into one about `Int`. -/
macro "isimp" : tactic =>
  `(tactic| simp only [ne_eq, implies_eq_nil, if_eq_nil, not_eq_nil, equal_eq_nil, lt_int_eq_nil,
      Logic.times_int, Logic.plus_int, SExpr.atom.injEq, Atom.number.injEq, Number.int.injEq,
      not_not, and_true, true_and, not_true_eq_false, not_false_eq_true, and_false, false_and,
      or_false, false_or, reduceCtorEq])

end ACL2.Soundness
