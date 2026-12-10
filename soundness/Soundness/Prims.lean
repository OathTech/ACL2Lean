import Soundness.Eval
import Mathlib.Tactic.Ring

/-!
# Facts about this project's primitives used to validate Kestrel axioms

Statements about `Logic.*` (the trusted core) only; nothing here mentions the
Kestrel syntax. Each lemma exists because a specific axiom obligation in
`Soundness/Axioms.lean` uses it.
-/

namespace ACL2.Soundness

open ACL2.Logic

/-- Case analysis on an `SExpr` down to the atom class and number shape. -/
macro "scases " x:ident : tactic =>
  `(tactic| rcases $x:ident with _ | (_ | _ | _ | (_ | _) | _) | _)

@[ksimp] theorem neg_intVal (n : Int) : Logic.neg (intVal n) = intVal (-n) := by
  simp [Logic.neg, Logic.toRat, Logic.mkNumber]

theorem term_int_neg1 : Term.int (-1) = callUnaryMinus (Term.nat 1) := by decide

theorem term_i : Term.complex 0 1 = callComplex (Term.nat 0) (Term.nat 1) := by decide

theorem mkNumber_number (n : Int) (d : Nat) : ∃ v, Logic.mkNumber n d = .atom (.number v) := by
  unfold Logic.mkNumber
  split
  · exact ⟨_, rfl⟩
  · dsimp only
    split <;> exact ⟨_, rfl⟩

theorem acl2Numberp_mkNumber (n : Int) (d : Nat) :
    Logic.acl2Numberp (Logic.mkNumber n d) = SExpr.t := by
  obtain ⟨v, hv⟩ := mkNumber_number n d
  rw [hv]; rfl

theorem mkNumber_zero (d : Nat) : Logic.mkNumber 0 d = intVal 0 := by
  unfold Logic.mkNumber
  split
  · rfl
  · rename_i hd
    have : d / d = 1 := Nat.div_self (Nat.pos_of_ne_zero hd)
    simp [this]

/-- `mkNumber` is the identity on the (numerator, denominator) of a value
    already in the model: numbers are stored canonically. -/
theorem mkNumber_toRat (v : SExpr) :
    Logic.mkNumber (Logic.toRat v).1 (Logic.toRat v).2 = Logic.fix v := by
  scases v <;> try (simp [Logic.toRat, Logic.mkNumber]; done)
  rename_i n d hc
  have hc' := hc
  simp only [canonRat, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc'
  obtain ⟨h2, hg⟩ := hc'
  have hd0 : d ≠ 0 := by omega
  have hd1 : d ≠ 1 := by omega
  simp [Logic.toRat, Logic.mkNumber, hd0, hd1, hg]

theorem plus_comm (a b : SExpr) : Logic.plus a b = Logic.plus b a := by
  show Logic.mkNumber _ _ = Logic.mkNumber _ _
  congr 1
  · ring
  · ring

theorem times_comm (a b : SExpr) : Logic.times a b = Logic.times b a := by
  show Logic.mkNumber _ _ = Logic.mkNumber _ _
  congr 1
  · ring
  · ring

theorem len_int : ∀ x : SExpr, ∃ n : Int, Logic.len x = intVal n
  | .cons _ _ => ⟨_, rfl⟩
  | .nil => ⟨0, rfl⟩
  | .atom _ => ⟨0, rfl⟩

/-! Recognizers and comparisons return `T` or `NIL`. -/

theorem booleanp_equal (x y : SExpr) : Logic.booleanp (Logic.equal x y) = SExpr.t := by
  by_cases h : x = y <;> simp [h]

theorem booleanp_lt (x y : SExpr) : Logic.booleanp (Logic.lt x y) = SExpr.t := by
  simp only [Logic.lt]
  split <;> simp

theorem booleanp_complexRationalp (x : SExpr) :
    Logic.booleanp (Logic.complexRationalp x) = SExpr.t := by simp
theorem booleanp_rationalp (x : SExpr) : Logic.booleanp (Logic.rationalp x) = SExpr.t := by
  scases x <;> simp
theorem booleanp_integerp (x : SExpr) : Logic.booleanp (Logic.integerp x) = SExpr.t := by
  scases x <;> simp
theorem booleanp_consp (x : SExpr) : Logic.booleanp (Logic.consp x) = SExpr.t := by
  scases x <;> simp
theorem booleanp_symbolp (x : SExpr) : Logic.booleanp (Logic.symbolp x) = SExpr.t := by
  scases x <;> simp
theorem booleanp_stringp (x : SExpr) : Logic.booleanp (Logic.stringp x) = SExpr.t := by
  scases x <;> simp
theorem booleanp_characterp (x : SExpr) : Logic.booleanp (Logic.characterp x) = SExpr.t := by
  scases x <;> simp

theorem acl2Numberp_plus (a b : SExpr) : Logic.acl2Numberp (Logic.plus a b) = SExpr.t :=
  acl2Numberp_mkNumber _ _
theorem acl2Numberp_times (a b : SExpr) : Logic.acl2Numberp (Logic.times a b) = SExpr.t :=
  acl2Numberp_mkNumber _ _
theorem acl2Numberp_neg (a : SExpr) : Logic.acl2Numberp (Logic.neg a) = SExpr.t :=
  acl2Numberp_mkNumber _ _
theorem acl2Numberp_unarySlash (a : SExpr) : Logic.acl2Numberp (unarySlash a) = SExpr.t := by
  unfold unarySlash
  generalize Logic.toRat a = p
  obtain ⟨n, d⟩ := p
  dsimp only
  split
  · rfl
  · split <;> exact acl2Numberp_mkNumber _ _

/-- `coerce` to anything but the symbol `LIST` takes the string route. -/
theorem coerce_string_route (x : SExpr) :
    Logic.coerce x symStringVal =
      strVal (String.ofList ((Logic.makeCharacterList x).map fun c => Char.ofNat c.toNat)) := by
  have hne : (symStringVal == symListVal) = false := by decide
  simp [Logic.coerce, hne]

theorem toRat_nonnum {y : SExpr} (h : Logic.acl2Numberp y = SExpr.nil) : Logic.toRat y = (0, 1) := by
  scases y <;> simp_all [Logic.toRat]

theorem plus_zero_left (x : SExpr) : Logic.plus (intVal 0) x = Logic.fix x := by
  show Logic.mkNumber _ _ = _
  rw [← mkNumber_toRat x]
  congr 1 <;> simp [Logic.toRat]

theorem times_one_left (x : SExpr) : Logic.times (intVal 1) x = Logic.fix x := by
  show Logic.mkNumber _ _ = _
  rw [← mkNumber_toRat x]
  congr 1 <;> simp [Logic.toRat]

theorem plus_nonnum_right (x : SExpr) {y : SExpr} (h : Logic.acl2Numberp y = SExpr.nil) :
    Logic.plus x y = Logic.fix x := by
  unfold Logic.plus
  rw [toRat_nonnum h]
  show Logic.mkNumber _ _ = _
  rw [← mkNumber_toRat x]
  congr 1 <;> first | (simp; done) | (simp; rfl)

theorem times_nonnum_right (x : SExpr) {y : SExpr} (h : Logic.acl2Numberp y = SExpr.nil) :
    Logic.times x y = intVal 0 := by
  unfold Logic.times
  rw [toRat_nonnum h]
  show Logic.mkNumber _ _ = _
  simp [mkNumber_zero]

theorem mkNumber_ne_neg1 {n : Int} (hn : 0 ≤ n) (d : Nat) : Logic.mkNumber n d ≠ intVal (-1) := by
  unfold Logic.mkNumber
  split
  · simp
  · dsimp only
    split
    · intro h
      have h' : n / Int.ofNat (n.natAbs.gcd d) = -1 := by simpa using h
      have : 0 ≤ n / Int.ofNat (n.natAbs.gcd d) := Int.ediv_nonneg hn (by simp)
      omega
    · simp

theorem Int.mul_self_nonneg' (n : Int) : 0 ≤ n * n := by
  rcases Int.le_total 0 n with h | h
  · exact Int.mul_nonneg h h
  · exact Int.mul_nonneg_of_nonpos_of_nonpos h h

theorem times_self_ne_neg1 (v : SExpr) : Logic.times v v ≠ intVal (-1) :=
  mkNumber_ne_neg1 (Int.mul_self_nonneg' _) _

/-- A string our value universe contains and ACL2's does not: one character
    with code 256 (an ACL2 string is a sequence of characters with codes
    0–255; ours is a Lean `String`, i.e. Unicode). -/
def wideString : SExpr := strVal (String.singleton (Char.ofNat 256))

/-- On that string our `coerce` is not a round trip: the `LIST` route
    truncates each code point to a byte. -/
theorem coerce_wide :
    Logic.coerce (Logic.coerce wideString symListVal) symStringVal ≠ wideString := by
  decide

end ACL2.Soundness
