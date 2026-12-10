import Soundness.Arith
import Batteries.Data.Char.Basic

/-!
# Facts about `coerce`, character lists and `acl2-count`

Lemmas relating the trusted core's byte-level `Logic.makeCharacterList` /
`Logic.coerce` to the value-level counterparts in `Ext`, used by the string
and `ACL2-COUNT` axiom obligations in `Soundness/Axioms.lean`.
-/

namespace ACL2.Soundness

open ACL2.Logic

theorem coerce_list_route (x : SExpr) :
    Logic.coerce x symListVal =
      match x with
      | .atom (.string s) =>
        SExpr.ofList (s.toList.map fun c => SExpr.atom (.char (UInt8.ofNat c.toNat)))
      | _ => SExpr.nil := by
  have h : (symListVal == symListVal) = true := by decide
  have e : ∀ l : List SExpr, l.foldr SExpr.cons SExpr.nil = SExpr.ofList l := by
    intro l; induction l <;> simp_all
  unfold Logic.coerce
  simp only [h, ↓reduceIte]
  split <;> simp [e]

theorem characterListp_ofList_chars (l : List UInt8) :
    Ext.characterListp (SExpr.ofList (l.map fun c => SExpr.atom (.char c))) = SExpr.t := by
  induction l with
  | nil => simp [Ext.characterListp]
  | cons c l ih => simp [Ext.characterListp, ih]

theorem characterListp_eq {x : SExpr} (h : Ext.characterListp x ≠ SExpr.nil) :
    x = SExpr.ofList ((Logic.makeCharacterList x).map fun c => SExpr.atom (.char c)) := by
  induction x with
  | nil => simp [Logic.makeCharacterList]
  | atom a => simp [Ext.characterListp] at h
  | cons a b _ ihb =>
    scases a <;> simp [Ext.characterListp] at h
    simp only [Logic.makeCharacterList, List.map_cons, SExpr.ofList]
    rw [← ihb h]

theorem byte_roundtrip (c : UInt8) : UInt8.ofNat (Char.ofNat c.toNat).toNat = c := by
  have h := c.toNat_lt
  have : (Char.ofNat c.toNat).toNat = c.toNat := by
    have hv : c.toNat.isValidChar := Or.inl (by omega)
    rw [Char.toNat_ofNat]; simp [hv]
  rw [this]; simp

theorem makeCharacterList_ext (x : SExpr) :
    Logic.makeCharacterList (Ext.makeCharacterList x) = Logic.makeCharacterList x := by
  induction x with
  | nil => simp [Ext.makeCharacterList]
  | atom a => simp [Ext.makeCharacterList, Logic.makeCharacterList]
  | cons a b _ ihb =>
    scases a <;> simp [Ext.makeCharacterList, Logic.makeCharacterList, ihb]

theorem len_nonneg : ∀ x : SExpr, ∃ n : Int, 0 ≤ n ∧ Logic.len x = intVal n
  | .cons _ b => by
    obtain ⟨n, hn, h⟩ := len_nonneg b
    exact ⟨n + 1, by omega, by simp [Logic.len, h]⟩
  | .nil => ⟨0, by omega, rfl⟩
  | .atom _ => ⟨0, by omega, rfl⟩

theorem acl2Count_nonneg (x : SExpr) : ∃ n : Int, 0 ≤ n ∧ Ext.acl2Count x = intVal n := by
  induction x with
  | nil => exact ⟨0, by omega, by simp [Ext.acl2Count]⟩
  | cons a b iha ihb =>
    obtain ⟨n, hn, h1⟩ := iha
    obtain ⟨m, hm, h2⟩ := ihb
    exact ⟨1 + (n + m), by omega, by simp [Ext.acl2Count, h1, h2]⟩
  | atom a =>
    rcases a with _ | _ | s | (n | ⟨n, d, hc⟩) | _
    · exact ⟨0, by omega, by simp [Ext.acl2Count]⟩
    · exact ⟨0, by omega, by simp [Ext.acl2Count]⟩
    · obtain ⟨n, hn, h⟩ := len_nonneg (Logic.coerce (strVal s) symListVal)
      exact ⟨n, hn, by simp [Ext.acl2Count, Ext.length, h]⟩
    · by_cases h : n < 0
      · exact ⟨-n, by omega, by simp [Ext.acl2Count, Ext.integerAbs, Logic.toRat, h, neg_intVal]⟩
      · exact ⟨n, by omega, by simp [Ext.acl2Count, Ext.integerAbs, Logic.toRat, h]⟩
    · by_cases h : n < 0
      · exact ⟨-n + d, by omega, by simp [Ext.acl2Count, Ext.integerAbs, Logic.toRat, h, neg_intVal]⟩
      · exact ⟨n + d, by omega, by simp [Ext.acl2Count, Ext.integerAbs, Logic.toRat, h]⟩
    · exact ⟨0, by omega, by simp [Ext.acl2Count]⟩

end ACL2.Soundness
