import Soundness.Eval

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
  `(tactic| rcases $x:ident with _ | (_ | _ | _ | (_ | _ | _) | _) | _)

@[ksimp] theorem neg_intVal (n : Int) : Logic.neg (intVal n) = intVal (-n) := by
  simp [Logic.neg, Logic.toRat, Logic.mkNumber]

theorem term_int_neg1 : Term.int (-1) = callUnaryMinus (Term.nat 1) := by decide

theorem term_i : Term.complex 0 1 = callComplex (Term.nat 0) (Term.nat 1) := by decide

theorem len_int : ∀ x : SExpr, ∃ n : Int, Logic.len x = intVal n
  | .cons _ _ => ⟨_, rfl⟩
  | .nil => ⟨0, rfl⟩
  | .atom _ => ⟨0, rfl⟩

/-! Recognizers and comparisons return `T` or `NIL`. -/

theorem booleanp_equal (x y : SExpr) : Logic.booleanp (Logic.equal x y) = SExpr.t := by
  by_cases h : x = y <;> simp [h]

theorem booleanp_lt (x y : SExpr) : Logic.booleanp (Logic.lt x y) = SExpr.t := by
  simp only [Logic.lt]
  repeat' split
  all_goals simp

theorem booleanp_complexRationalp (x : SExpr) :
    Logic.booleanp (Logic.complexRationalp x) = SExpr.t := by scases x <;> simp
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

/-- `coerce` to anything but the symbol `LIST` takes the string route. -/
theorem coerce_string_route (x : SExpr) :
    Logic.coerce x symStringVal =
      strVal (String.ofList ((Logic.makeCharacterList x).map fun c => Char.ofNat c.toNat)) := by
  have hne : (symStringVal == symListVal) = false := by decide
  simp [Logic.coerce, hne]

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
