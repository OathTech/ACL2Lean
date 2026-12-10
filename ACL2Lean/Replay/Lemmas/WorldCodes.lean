/-
  Replay/Lemmas/WorldCodes — world lookups through a CODE TABLE.

  `DefMap.get?` is an association-list scan keyed on `Symbol`, and a `Symbol`
  comparison is two `String` comparisons. Deciding `w.defs.get? s = …` by
  evaluation therefore costs one string comparison PER WORLD ENTRY scanned,
  per symbol looked up — and string comparison is the expensive primitive for
  both the elaborator and the kernel (each literal is expanded to its bytes).

  The code table removes the string work from the scan. `symCode` maps a
  symbol to a pair of naturals (the bytes of its package and name); for one
  world the list of its keys' codes is established ONCE (`n` code
  evaluations). A lookup fact for `s` then needs `symCode s` (one
  evaluation, independent of the world) and a comparison of NATURALS against
  the table, which the kernel does with its built-in arithmetic:

  * `get?_eq_none_of_codes` — `s`'s code is not in the table;
  * `get?_eq_some_of_codes` — entry `i` is `(s, v)` and `s`'s code is not
    among the first `i` codes.

  Only the forward direction "equal symbols have equal codes" is used, so
  nothing rests on `symCode` being injective: a collision makes a fact
  unprovable here (the driver then hard-fails), never wrong.

  World-parametric (L3): stated over an arbitrary `DefMap`.
-/
import ACL2Lean.Syntax

namespace ACL2.Replay

open ACL2

/-- A string's UTF-8 bytes as one natural number (base 256, leading 1). A
    structural fold over the byte list, so it evaluates in the kernel. -/
def strCode (s : String) : Nat :=
  s.toByteArray.data.toList.foldl (fun acc b => acc * 256 + b.toNat) 1

/-- A symbol's code: the codes of its package and name. -/
def symCode (s : Symbol) : Nat × Nat := (strCode s.package, strCode s.name)

/-- The codes of a definition map's keys, in entry order. -/
def defCodes (m : DefMap) : List (Nat × Nat) := m.entries.map fun kv => symCode kv.1

private theorem beq_false_of_code_ne {k s : Symbol} (h : symCode k ≠ symCode s) :
    (k == s) = false := by
  apply Bool.eq_false_iff.mpr
  intro hks
  exact h (by rw [eq_of_beq hks])

private theorem go_none_of_codes (s : Symbol) :
    ∀ l : List (Symbol × (List Symbol × SExpr)),
      (l.map fun kv => symCode kv.1).contains (symCode s) = false →
      DefMap.get?.go s l = none := by
  intro l
  induction l with
  | nil => intro _; rfl
  | cons kv rest ih =>
    intro h
    obtain ⟨k, v⟩ := kv
    simp only [List.map_cons, List.contains_cons, Bool.or_eq_false_iff] at h
    have hne : (k == s) = false :=
      beq_false_of_code_ne (fun hc => by simp [hc] at h)
    simp only [DefMap.get?.go, hne]
    exact ih h.2

private theorem go_some_of_codes (s : Symbol) (v : List Symbol × SExpr) :
    ∀ (i : Nat) (l : List (Symbol × (List Symbol × SExpr))),
      l[i]? = some (s, v) →
      ((l.map fun kv => symCode kv.1).take i).contains (symCode s) = false →
      DefMap.get?.go s l = some v := by
  intro i
  induction i with
  | zero =>
    intro l hi _
    match l, hi with
    | (k, w) :: rest, hi =>
      simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hi
      obtain ⟨rfl, rfl⟩ := hi
      simp [DefMap.get?.go]
  | succ i ih =>
    intro l hi hpre
    match l, hi, hpre with
    | (k, w) :: rest, hi, hpre =>
      simp only [List.getElem?_cons_succ] at hi
      simp only [List.map_cons, List.take_succ_cons, List.contains_cons,
        Bool.or_eq_false_iff] at hpre
      have hne : (k == s) = false :=
        beq_false_of_code_ne (fun hc => by simp [hc] at hpre)
      simp only [DefMap.get?.go, hne]
      exact ih rest hi hpre.2

/-- A symbol whose code is not in the table is not defined. -/
theorem get?_eq_none_of_codes (m : DefMap) (s : Symbol) (cs : List (Nat × Nat))
    (c : Nat × Nat) (htab : defCodes m = cs) (hc : symCode s = c)
    (hni : cs.contains c = false) : m.get? s = none := by
  subst htab; subst hc
  exact go_none_of_codes s m.entries hni

/-- Entry `i` is `(s, v)` and no earlier key has `s`'s code: the lookup hits it. -/
theorem get?_eq_some_of_codes (m : DefMap) (s : Symbol) (v : List Symbol × SExpr)
    (cs : List (Nat × Nat)) (c : Nat × Nat) (i : Nat)
    (htab : defCodes m = cs) (hc : symCode s = c)
    (hi : m.entries[i]? = some (s, v))
    (hpre : (cs.take i).contains c = false) : m.get? s = some v := by
  subst htab; subst hc
  exact go_some_of_codes s v i m.entries hi hpre

end ACL2.Replay
