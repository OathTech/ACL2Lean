import ACL2Lean.Mirrors.Basics
import ACL2Lean.Mirrors.Sorting

/-! # The challenge: independent validation of the 21 mirror products

The statement side of `just validate-products` (`lake comparator`; see
`validation/README.md`). It states the project's 21 mirror products (6 Basics
+ 15 Sorting) with `sorry`; `Solution.lean` must prove each one with the SAME
statement (compared constant by constant over the exports of the two
environments), using only `propext`, `Quot.sound` and `Classical.choice`, and
the solution's export is replayed through nanoda and the Lean kernel.

What a reader has to trust to know what is being validated is this file and
the two spec modules it imports, `ACL2Lean/Mirrors/Basics.lean` and
`ACL2Lean/Mirrors/Sorting.lean`. Those are the project's own mirror specs:
they import nothing beyond the core prelude (`just check-mirrors-pure`), so
this module's import closure contains no ACL2 notion, no replay machinery and
no Mathlib.

The one thing restated here is the `TotalOrder Int` instance the sorting
statements bind, copied from `ACL2Lean/MirrorProofs/OrderBridge.lean` under
the same name, because importing that module would pull the proof side into
the statement. The comparator checks that the copy and the original are the
same constant.

This library is not a default target and nothing imports it: its `sorry`s are
never part of `lake build`, `just ci` or `lake check`.

The 21 target theorems are at the bottom of the file, namespace `Validation`. -/

/- ═══════════════════════════════════════════════════════════════════
   COPY: the `TotalOrder Int` instance the sorting
   statements bind, from ACL2Lean/MirrorProofs/OrderBridge.lean
   ═══════════════════════════════════════════════════════════════════ -/

namespace ACL2Lean.MirrorProofs

/-- `Int` under its own `≤` — the order interface at the element type
    the `intEmbed` witness needs. All four laws are core `Int` facts;
    nothing here is about ACL2. -/
instance instTotalOrderInt : ACL2Lean.Sorting.TotalOrder Int where
  toLE := inferInstanceAs (LE Int)
  le_refl := Int.le_refl
  le_trans h1 h2 := Int.le_trans h1 h2
  le_antisymm h1 h2 := Int.le_antisymm h1 h2
  le_total := Int.le_total
  decLE := inferInstanceAs (DecidableRel (α := Int) (· ≤ ·))

end ACL2Lean.MirrorProofs

/- ═══════════════════════════════════════════════════════════════════
   THE 21 PRODUCT STATEMENTS — the challenge.
   Each is a project mirror product, stated at the same type and
   instances. `sorry` here; the Solution must supply real proofs.
   ═══════════════════════════════════════════════════════════════════ -/

namespace Validation

/-! ## Basics (6) -/

/-- MY-LEN-MY-APP (`simple.lisp`). -/
theorem len_app_int : ACL2Lean.Basics.len_app Int := sorry

/-- APP-ASSOC (the 02-rev book). -/
theorem app_assoc_int : ACL2Lean.Basics.app_assoc Int := sorry

/-- APP-NIL (the 01/02 books). -/
theorem app_nil_int : ACL2Lean.Basics.app_nil Int := sorry

/-- REV-APP (the 02-rev book). -/
theorem rev_app_int : ACL2Lean.Basics.rev_app Int := sorry

/-- REV-REV (the 02-rev book). -/
theorem rev_rev_int : ACL2Lean.Basics.rev_rev Int := sorry

/-- LEN-REV-ACC (the 14-accumulator book). -/
theorem len_revAcc_int : ACL2Lean.Basics.len_revAcc Int := sorry

/-! ## Sorting (15) -/

/-- ORDEREDP-ISORT. -/
theorem isort_ordered_int : ACL2Lean.Sorting.isort_ordered Int := sorry

/-- HOW-MANY-ISORT. -/
theorem isort_howMany_int : ACL2Lean.Sorting.isort_howMany Int := sorry

/-- ORDEREDP-MSORT. -/
theorem msort_ordered_int : ACL2Lean.Sorting.msort_ordered Int := sorry

/-- HOW-MANY-MSORT. -/
theorem msort_howMany_int : ACL2Lean.Sorting.msort_howMany Int := sorry

/-- ORDEREDP-QSORT. -/
theorem qsort_ordered_int : ACL2Lean.Sorting.qsort_ordered Int := sorry

/-- HOW-MANY-QSORT. -/
theorem qsort_howMany_int : ACL2Lean.Sorting.qsort_howMany Int := sorry

/-- PERM-QSORT. -/
theorem qsort_perm_int : ACL2Lean.Sorting.qsort_perm Int := sorry

/-- ORDEREDP-BSORT. -/
theorem bsort_ordered_int : ACL2Lean.Sorting.bsort_ordered Int := sorry

/-- HOW-MANY-BSORT. -/
theorem bsort_howMany_int : ACL2Lean.Sorting.bsort_howMany Int := sorry

/-- ORDERED-PERMS. -/
theorem ordered_perm_unique_int : ACL2Lean.Sorting.ordered_perm_unique Int := sorry

/-- PERM-IS-AN-EQUIVALENCE (+ the book's PERM-SYMMETRIC, PERM-TRANSITIVE). -/
theorem permuted_equivalence_int : ACL2Lean.Sorting.permuted_equivalence Int := sorry

/-- CONVERT-PERM-TO-HOW-MANY, at the value-or-nil element type. -/
theorem permWitness_complete_optint :
    ACL2Lean.Sorting.permWitness_complete (Option Int) := sorry

/-- MSORT-IS-ISORT. -/
theorem msort_is_isort_int : ACL2Lean.Sorting.msort_is_isort Int := sorry

/-- QSORT-IS-ISORT. -/
theorem qsort_is_isort_int : ACL2Lean.Sorting.qsort_is_isort Int := sorry

/-- BSORT-IS-ISORT. -/
theorem bsort_is_isort_int : ACL2Lean.Sorting.bsort_is_isort Int := sorry

end Validation
