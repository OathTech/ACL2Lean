import Soundness.Arith
import Mathlib.SetTheory.Ordinal.Notation

/-!
# `O<` is well-founded on `O-P`

The induction rule of the Kestrel logic needs the measure order — `O<`
restricted to `O-P` ordinals, here `Ext.oLt` / `Ext.oP` over `SExpr` — to be
well-founded. `toONote` maps an ACL2 ordinal to Mathlib's ordinal notation
below ε₀ (`ONote`); on `O-P` values it lands in Cantor normal form and is
strictly monotone for `O<` (`oP_key`), so well-foundedness transfers from
`ONote`'s.
-/

namespace ACL2.Soundness

open ACL2.Logic
open Ordinal

/-- An ACL2 ordinal as a Mathlib ordinal notation: `((e . c) . r)` is
    `ω^e · c + r`, an atom is the natural number it holds. (Junk values map
    to junk; only `O-P` values matter.) -/
def toONote : SExpr → ONote
  | .cons (.cons e c) r =>
    ONote.oadd (toONote e) (Nat.succPNat ((Logic.toInt c).toNat - 1)) (toONote r)
  | .cons _ _ => 0
  | x => ONote.ofNat (Logic.toInt x).toNat

/-- Number of conses: the induction measure for `oP_key`. -/
def consCount : SExpr → Nat
  | .cons a b => consCount a + consCount b + 1
  | _ => 0

theorem natp_ne_nil {x : SExpr} (h : Logic.natp x ≠ SExpr.nil) : ∃ n : Int, 0 ≤ n ∧ x = intVal n := by
  scases x <;> simp at h
  rename_i n
  exact ⟨n, h, rfl⟩

theorem posp_ne_nil {x : SExpr} (h : Logic.posp x ≠ SExpr.nil) : ∃ n : Int, 0 < n ∧ x = intVal n := by
  scases x <;> simp at h
  rename_i n
  exact ⟨n, h, rfl⟩

theorem oP_cons_cons (e c r : SExpr) :
    Ext.oP (.cons (.cons e c) r) ≠ SExpr.nil ↔
      Ext.oP e ≠ SExpr.nil ∧ e ≠ intVal 0 ∧ Logic.posp c ≠ SExpr.nil ∧ Ext.oP r ≠ SExpr.nil ∧
        Ext.oLt (Ext.oFirstExpt r) e ≠ SExpr.nil := by
  have e1 : Ext.oP (.cons (.cons e c) r) =
      Logic.if_ (Ext.oP e)
        (Logic.if_ (Logic.not (Logic.equal (intVal 0) e))
          (Logic.if_ (Logic.posp c)
            (Logic.if_ (Ext.oP r) (Ext.oLt (Ext.oFirstExpt r) e) .nil) .nil) .nil) .nil := rfl
  rw [e1]
  simp only [ne_eq, if_eq_nil, not_eq_nil, equal_eq_nil]
  have : intVal 0 = e ↔ e = intVal 0 := eq_comm
  tauto

theorem oLt_cons_cons (e c r e2 c2 r2 : SExpr) :
    Ext.oLt (.cons (.cons e c) r) (.cons (.cons e2 c2) r2) =
      Logic.if_ (Logic.not (Logic.equal e e2)) (Ext.oLt e e2)
        (Logic.if_ (Logic.not (Logic.equal c c2)) (Logic.lt c c2) (Ext.oLt r r2)) := rfl

theorem nat_lt_opow (k : ℕ) {b : Ordinal} (hb : 0 < b) : (k : Ordinal) < ω ^ b := by
  exact lt_of_lt_of_le (natCast_lt_omega0 k) (left_le_opow ω hb)

/-- A non-zero `O-P` exponent denotes a positive ordinal. -/
theorem toONote_pos {e : SExpr} (h1 : Ext.oP e ≠ SExpr.nil) (h2 : e ≠ intVal 0) :
    0 < (toONote e).repr := by
  rcases e with _ | a | ⟨a, r⟩
  · simp [Ext.oP] at h1
  · obtain ⟨n, hn, hxn⟩ := natp_ne_nil (x := .atom a) h1
    rw [hxn] at h2 ⊢
    have : n ≠ 0 := fun h => h2 (by rw [h])
    obtain ⟨k, hk⟩ : ∃ k, n.toNat = k + 1 := ⟨n.toNat - 1, by omega⟩
    have ht : toONote (intVal n) = ONote.ofNat n.toNat := rfl
    rw [ht, ONote.repr_ofNat, hk]
    exact_mod_cast Nat.succ_pos k
  · rcases a with _ | _ | ⟨e, c⟩
    · simp [Ext.oP] at h1
    · simp [Ext.oP] at h1
    · exact ONote.oadd_pos _ _ _

theorem oP_key : ∀ (n : Nat) (x : SExpr), consCount x ≤ n → Ext.oP x ≠ SExpr.nil →
    ONote.NF (toONote x) ∧
      ∀ y, Ext.oP y ≠ SExpr.nil → Ext.oLt x y ≠ SExpr.nil → toONote x < toONote y := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro x hsz hx
  rcases x with _ | a | ⟨a, r⟩
  · simp [Ext.oP] at hx
  · -- a natural number
    obtain ⟨k, hk, hxk⟩ := natp_ne_nil (x := .atom a) hx
    rw [hxk]
    have ht : toONote (intVal k) = ONote.ofNat k.toNat := rfl
    rw [ht]
    refine ⟨inferInstance, fun y hy hlt => ?_⟩
    rcases y with _ | b | ⟨b, r2⟩
    · simp [Ext.oP] at hy
    · obtain ⟨m, hm, hym⟩ := natp_ne_nil (x := .atom b) hy
      rw [hym] at hlt ⊢
      have ht2 : toONote (intVal m) = ONote.ofNat m.toNat := rfl
      have hkm : k < m := by
        have e : Ext.oLt (intVal k) (intVal m) = Logic.lt (intVal k) (intVal m) := rfl
        rw [e] at hlt
        by_contra hc
        exact hlt ((lt_int_eq_nil k m).mpr hc)
      rw [ht2, ONote.lt_def, ONote.repr_ofNat, ONote.repr_ofNat]
      exact_mod_cast (by omega : k.toNat < m.toNat)
    · rcases b with _ | _ | ⟨e2, c2⟩
      · simp [Ext.oP] at hy
      · simp [Ext.oP] at hy
      · obtain ⟨he2, hne2, -, -, -⟩ := (oP_cons_cons e2 c2 r2).mp hy
        have ht2 : toONote (.cons (.cons e2 c2) r2) =
            ONote.oadd (toONote e2) (Nat.succPNat ((Logic.toInt c2).toNat - 1)) (toONote r2) := rfl
        rw [ht2, ONote.lt_def, ONote.repr_ofNat]
        exact lt_of_lt_of_le (nat_lt_opow _ (toONote_pos he2 hne2)) (ONote.omega0_le_oadd _ _ _)
  · rcases a with _ | _ | ⟨e, c⟩
    · simp [Ext.oP] at hx
    · simp [Ext.oP] at hx
    · obtain ⟨he, hne, hc, hr, hfe⟩ := (oP_cons_cons e c r).mp hx
      have hsz' : consCount e + consCount c + 1 + consCount r + 1 ≤ n := hsz
      have ihe := ih (consCount e) (by omega) e (le_refl _) he
      have ihr := ih (consCount r) (by omega) r (le_refl _) hr
      have ht : toONote (.cons (.cons e c) r) =
          ONote.oadd (toONote e) (Nat.succPNat ((Logic.toInt c).toNat - 1)) (toONote r) := rfl
      have hbelow : ONote.NFBelow (toONote r) (toONote e).repr := by
        rcases r with _ | b | ⟨b, r'⟩
        · simp [Ext.oP] at hr
        · obtain ⟨k, hk, hrk⟩ := natp_ne_nil (x := .atom b) hr
          rw [hrk]
          have ht2 : toONote (intVal k) = ONote.ofNat k.toNat := rfl
          rw [ht2]
          refine ONote.NF.below_of_lt' ?_ inferInstance
          rw [ONote.repr_ofNat]
          exact nat_lt_opow _ (toONote_pos he hne)
        · rcases b with _ | _ | ⟨e', c'⟩
          · simp [Ext.oP] at hr
          · simp [Ext.oP] at hr
          · obtain ⟨he', -, -, -, -⟩ := (oP_cons_cons e' c' r').mp hr
            have hsz2 : consCount e + consCount c + 1 +
                (consCount e' + consCount c' + 1 + consCount r' + 1) + 1 ≤ n := hsz
            have ihe' := ih (consCount e') (by omega) e' (le_refl _) he'
            have hlt : toONote e' < toONote e := ihe'.2 e he hfe
            exact ONote.NF.below_of_lt hlt ihr.1
      have hNF : ONote.NF (toONote (.cons (.cons e c) r)) := by
        rw [ht]; exact ONote.NF.oadd ihe.1 _ hbelow
      refine ⟨hNF, fun y hy hlt => ?_⟩
      rcases y with _ | b | ⟨b, r2⟩
      · exact absurd rfl hlt
      · exact absurd rfl hlt
      · rcases b with _ | _ | ⟨e2, c2⟩
        · simp [Ext.oP] at hy
        · simp [Ext.oP] at hy
        · obtain ⟨he2, -, hc2, hr2, -⟩ := (oP_cons_cons e2 c2 r2).mp hy
          have ht2 : toONote (.cons (.cons e2 c2) r2) =
              ONote.oadd (toONote e2) (Nat.succPNat ((Logic.toInt c2).toNat - 1)) (toONote r2) := rfl
          rw [oLt_cons_cons] at hlt
          rw [ht] at hNF ⊢
          rw [ht2]
          by_cases hee : e = e2
          · subst hee
            by_cases hcc : c = c2
            · subst hcc
              have hlt' : Ext.oLt r r2 ≠ SExpr.nil := by simpa using hlt
              exact ONote.oadd_lt_oadd_3 (ihr.2 r2 hr2 hlt')
            · have hlt' : Logic.lt c c2 ≠ SExpr.nil := by simpa [hcc] using hlt
              obtain ⟨p, hp, rfl⟩ := posp_ne_nil hc
              obtain ⟨p2, hp2, rfl⟩ := posp_ne_nil hc2
              have hpp : p < p2 := by
                by_contra hcon
                exact hlt' ((lt_int_eq_nil p p2).mpr hcon)
              refine ONote.oadd_lt_oadd_2 hNF ?_
              simp only [Logic.toInt, Nat.succPNat_coe, Nat.succ_eq_add_one]
              omega
          · have hlt' : Ext.oLt e e2 ≠ SExpr.nil := by simpa [hee] using hlt
            exact ONote.oadd_lt_oadd_1 hNF (ihe.2 e2 he2 hlt')

/-- `O<` on `O-P` values is a sub-relation of `<` on ordinal notations. -/
theorem oLt_toONote {a b : SExpr} (ha : Ext.oP a ≠ SExpr.nil) (hb : Ext.oP b ≠ SExpr.nil)
    (h : Ext.oLt a b ≠ SExpr.nil) : toONote a < toONote b :=
  (oP_key _ a (le_refl _) ha).2 b hb h

/-- The measure order of the induction rule is well-founded in our model. -/
theorem ordLt_wf (sym : SymPrims) : WellFounded (OrdLt (ourStruct sym)) := by
  have hwf : WellFounded (fun a b : SExpr => toONote a < toONote b) :=
    InvImage.wf toONote (InvImage.wf ONote.repr Ordinal.lt_wf)
  refine Subrelation.wf ?_ hwf
  intro a b h
  obtain ⟨ha, hb, hlt⟩ := h
  simp only [ksimp] at ha hb hlt
  exact oLt_toONote ha hb hlt

end ACL2.Soundness
