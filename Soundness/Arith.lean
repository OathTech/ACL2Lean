import Soundness.Prims
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.Order.Field.Basic

/-!
# The model's numbers are the rationals

`toQ`/`ofQ` relate this project's number values (`Logic.toRat`,
`Logic.mkNumber`: canonical numerator/denominator pairs) to Mathlib's `ℚ`,
so that the Kestrel field and order axioms become facts about `ℚ`.
Statements about the trusted core's arithmetic only.
-/

namespace ACL2.Soundness

open ACL2.Logic

/-- The rational a value denotes (non-numbers denote `0`, as ACL2's
    arithmetic completes them). -/
def toQ (v : SExpr) : ℚ := ((Logic.toRat v).1 : ℚ) / ((Logic.toRat v).2 : ℚ)

theorem canonRat_rat (q : ℚ) (h : q.den ≠ 1) : canonRat q.num q.den = true := by
  have h0 := q.den_nz
  have hr : q.num.natAbs.gcd q.den = 1 := q.reduced
  simp only [canonRat, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
  exact ⟨by omega, hr⟩

/-- The model's value for a rational. -/
def ofQ (q : ℚ) : SExpr :=
  if h : q.den = 1 then intVal q.num
  else .atom (.number (.rational q.num q.den (canonRat_rat q h)))

theorem toRat_den_ne_zero (v : SExpr) : (Logic.toRat v).2 ≠ 0 := by
  scases v <;> try (simp [Logic.toRat]; done)
  rename_i n d hc
  simp only [canonRat, Bool.and_eq_true, decide_eq_true_eq] at hc
  simp only [Logic.toRat]; omega

theorem toRat_ofQ (q : ℚ) : Logic.toRat (ofQ q) = (q.num, q.den) := by
  unfold ofQ
  split
  · rename_i h; simp [Logic.toRat, h]
  · simp [Logic.toRat]

@[simp] theorem toQ_ofQ (q : ℚ) : toQ (ofQ q) = q := by
  simp [toQ, toRat_ofQ, Rat.num_div_den]

theorem ofQ_injective {p q : ℚ} (h : ofQ p = ofQ q) : p = q := by
  have := congrArg toQ h
  simpa using this

theorem mkNumber_eq (n : Int) {d : Nat} (hd : d ≠ 0) :
    Logic.mkNumber n d = ofQ ((n : ℚ) / (d : ℚ)) := by
  rw [← Rat.mkRat_eq_div]
  have hn : (mkRat n d).num = n / Int.ofNat (n.natAbs.gcd d) := by
    simp [Rat.mkRat_def, hd, Rat.normalize_eq]
  have hden : (mkRat n d).den = d / n.natAbs.gcd d := by
    simp [Rat.mkRat_def, hd, Rat.normalize_eq]
  unfold Logic.mkNumber ofQ
  simp only [hd, dite_false, hn, hden]

theorem ofQ_toQ (v : SExpr) : ofQ (toQ v) = Logic.fix v := by
  rw [toQ, ← mkNumber_eq _ (toRat_den_ne_zero v), mkNumber_toRat]

theorem ofQ_toQ_of_num {v : SExpr} (h : Logic.acl2Numberp v ≠ SExpr.nil) : ofQ (toQ v) = v := by
  rw [ofQ_toQ]; scases v <;> simp_all

@[simp] theorem toQ_intVal (n : Int) : toQ (intVal n) = n := by simp [toQ, Logic.toRat]

theorem ofQ_int (n : Int) : ofQ (n : ℚ) = intVal n := by
  have := ofQ_toQ (intVal n); simpa using this

theorem plus_eq (a b : SExpr) : Logic.plus a b = ofQ (toQ a + toQ b) := by
  have ha := toRat_den_ne_zero a
  have hb := toRat_den_ne_zero b
  have e : Logic.plus a b = Logic.mkNumber
      ((Logic.toRat a).1 * ((Logic.toRat b).2 : Int) + (Logic.toRat b).1 * ((Logic.toRat a).2 : Int))
      ((Logic.toRat a).2 * (Logic.toRat b).2) := rfl
  rw [e, mkNumber_eq _ (Nat.mul_ne_zero ha hb), toQ, toQ]
  congr 1
  have ha' : ((Logic.toRat a).2 : ℚ) ≠ 0 := by exact_mod_cast ha
  have hb' : ((Logic.toRat b).2 : ℚ) ≠ 0 := by exact_mod_cast hb
  push_cast
  field_simp

theorem times_eq (a b : SExpr) : Logic.times a b = ofQ (toQ a * toQ b) := by
  have ha := toRat_den_ne_zero a
  have hb := toRat_den_ne_zero b
  have e : Logic.times a b = Logic.mkNumber
      ((Logic.toRat a).1 * (Logic.toRat b).1)
      ((Logic.toRat a).2 * (Logic.toRat b).2) := rfl
  rw [e, mkNumber_eq _ (Nat.mul_ne_zero ha hb), toQ, toQ]
  congr 1
  have ha' : ((Logic.toRat a).2 : ℚ) ≠ 0 := by exact_mod_cast ha
  have hb' : ((Logic.toRat b).2 : ℚ) ≠ 0 := by exact_mod_cast hb
  push_cast
  field_simp

theorem neg_eq (a : SExpr) : Logic.neg a = ofQ (- toQ a) := by
  have ha := toRat_den_ne_zero a
  have e : Logic.neg a = Logic.mkNumber (-(Logic.toRat a).1) (Logic.toRat a).2 := rfl
  rw [e, mkNumber_eq _ ha, toQ]
  congr 1
  push_cast
  ring

theorem lt_eq (a b : SExpr) : Logic.lt a b = if toQ a < toQ b then SExpr.t else SExpr.nil := by
  have ha : (0 : ℚ) < ((Logic.toRat a).2 : ℚ) := by
    exact_mod_cast Nat.pos_of_ne_zero (toRat_den_ne_zero a)
  have hb : (0 : ℚ) < ((Logic.toRat b).2 : ℚ) := by
    exact_mod_cast Nat.pos_of_ne_zero (toRat_den_ne_zero b)
  have key : (toQ a < toQ b) ↔
      (Logic.toRat a).1 * ((Logic.toRat b).2 : Int) < (Logic.toRat b).1 * ((Logic.toRat a).2 : Int) := by
    unfold toQ
    rw [div_lt_div_iff₀ ha hb]
    exact_mod_cast Iff.rfl
  have e : Logic.lt a b = if (Logic.toRat a).1 * ((Logic.toRat b).2 : Int) <
      (Logic.toRat b).1 * ((Logic.toRat a).2 : Int) then SExpr.t else SExpr.nil := rfl
  rw [e]; simp only [key]

theorem unarySlash_eq (a : SExpr) : unarySlash a = ofQ (toQ a)⁻¹ := by
  have ha := toRat_den_ne_zero a
  unfold unarySlash toQ
  generalize Logic.toRat a = p at *
  obtain ⟨n, d⟩ := p
  dsimp only at *
  have hd' : (d : ℚ) ≠ 0 := by exact_mod_cast ha
  by_cases h0 : n = 0
  · subst h0; simp [← ofQ_int]
  · have hn' : (n : ℚ) ≠ 0 := by exact_mod_cast h0
    have hna : n.natAbs ≠ 0 := by omega
    simp only [beq_iff_eq, h0, ite_false]
    split
    · rename_i hpos
      rw [mkNumber_eq _ hna]
      congr 1
      have h1 : ((n.natAbs : ℕ) : Int) = n := by omega
      have : ((n.natAbs : ℕ) : ℚ) = (n : ℚ) := by
        rw [← Int.cast_natCast, h1]
      rw [this]; simp
    · rename_i hpos
      rw [mkNumber_eq _ hna]
      congr 1
      have h1 : ((n.natAbs : ℕ) : Int) = -n := by omega
      have : ((n.natAbs : ℕ) : ℚ) = -(n : ℚ) := by
        rw [← Int.cast_natCast, h1]; simp
      rw [this]; simp [neg_div_neg_eq]

theorem equal_ne_nil {a b : SExpr} (h : a = b) : Logic.equal a b ≠ SExpr.nil := by
  subst h; simp

theorem implies_eq_nil (p q : SExpr) : Logic.implies p q = SExpr.nil ↔ p ≠ SExpr.nil ∧ q = SExpr.nil := by
  cases p <;> cases q <;> simp
theorem if_eq_nil (c a b : SExpr) :
    Logic.if_ c a b = SExpr.nil ↔ (c ≠ SExpr.nil ∧ a = SExpr.nil) ∨ (c = SExpr.nil ∧ b = SExpr.nil) := by
  cases c <;> simp
theorem not_eq_nil (a : SExpr) : Logic.not a = SExpr.nil ↔ a ≠ SExpr.nil := by
  cases a <;> simp
theorem equal_eq_nil (a b : SExpr) : Logic.equal a b = SExpr.nil ↔ a ≠ b := by
  by_cases h : a = b <;> simp [h]
theorem lt_eq_nil (a b : SExpr) : Logic.lt a b = SExpr.nil ↔ ¬ toQ a < toQ b := by
  rw [lt_eq]; split <;> simp_all
theorem acl2Numberp_eq_nil (x : SExpr) : Logic.acl2Numberp x = SExpr.nil ↔ x ≠ ofQ (toQ x) := by
  rw [ofQ_toQ]; scases x <;> simp
theorem rationalp_eq_nil (x : SExpr) : Logic.rationalp x = SExpr.nil ↔ x ≠ ofQ (toQ x) :=
  acl2Numberp_eq_nil x
theorem integerp_eq_nil (x : SExpr) : Logic.integerp x = SExpr.nil ↔ ¬ ∃ n : Int, x = intVal n := by
  scases x <;> simp

theorem ofQ_zero : ofQ 0 = intVal 0 := by simpa using ofQ_int 0
theorem ofQ_one : ofQ 1 = intVal 1 := by simpa using ofQ_int 1
theorem ofQ_eq_iff {p q : ℚ} : ofQ p = ofQ q ↔ p = q := ⟨ofQ_injective, fun h => h ▸ rfl⟩

/-- Simp set turning a term-validity goal into a statement about `ℚ`. -/
macro "qsimp" : tactic =>
  `(tactic| simp only [ne_eq, implies_eq_nil, if_eq_nil, not_eq_nil, equal_eq_nil, lt_eq_nil,
      acl2Numberp_eq_nil, rationalp_eq_nil, plus_eq, times_eq, neg_eq, unarySlash_eq, toQ_ofQ,
      toQ_intVal, ← ofQ_zero, ← ofQ_one, ofQ_eq_iff, Int.cast_zero, Int.cast_one])


theorem toRat_fix (x : SExpr) : Logic.toRat (Logic.fix x) = Logic.toRat x := by
  scases x <;> simp [Logic.toRat]

theorem lt_fix (x y : SExpr) : Logic.lt (Logic.fix x) (Logic.fix y) = Logic.lt x y := by
  have e : ∀ a b : SExpr, Logic.lt a b = if (Logic.toRat a).1 * ((Logic.toRat b).2 : Int) <
      (Logic.toRat b).1 * ((Logic.toRat a).2 : Int) then SExpr.t else SExpr.nil := fun _ _ => rfl
  rw [e, e, toRat_fix, toRat_fix]

theorem if_numberp_fix (x : SExpr) :
    Logic.if_ (Logic.acl2Numberp x) x (intVal 0) = Logic.fix x := by
  scases x <;> simp

theorem lt_int_eq_nil (a b : Int) : Logic.lt (intVal a) (intVal b) = SExpr.nil ↔ ¬ a < b := by
  rw [Logic.lt_int]; split <;> simp_all

/-- Simp set turning a goal about integer-valued primitives into one about `Int`. -/
macro "isimp" : tactic =>
  `(tactic| simp only [ne_eq, implies_eq_nil, if_eq_nil, not_eq_nil, equal_eq_nil, lt_int_eq_nil,
      Logic.times_int, Logic.plus_int, SExpr.atom.injEq, Atom.number.injEq, Number.int.injEq,
      not_not, and_true, true_and, not_true_eq_false, not_false_eq_true, and_false, false_and,
      or_false, false_or, reduceCtorEq])

end ACL2.Soundness
