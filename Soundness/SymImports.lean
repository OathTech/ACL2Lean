import Soundness.SymAxioms

/-!
# The Kestrel import list satisfies `ImportOK`

The facts about the 973-name list `commonLispSymbolNames` that the
construction of `Soundness/SymInterp.lean` needs: no repeated name; `NIL` and
`T` are imports; `ACL2-PKG-WITNESS` is not. They are checked by kernel
evaluation (`decide +kernel`), so they re-check themselves if the Kestrel
list changes. Nothing else in the construction depends on which names the
list holds, except that `SymLayer` also needs `LIST` and `STRING` to be
imports (`names_list`, `names_string`).
-/

namespace ACL2.Soundness

open ACL2.Logic
open SymInterp

/-- The names the Kestrel axiom `ACL2-PACKAGE` lists as imported, as Lean
    strings: read off `commonLispSymbolsFromMainLispPackage`, the list the
    axiom is built from. -/
def kestrelImports : List String :=
  commonLispSymbolsFromMainLispPackage.map fun s => dec s.name

/-- Every Kestrel import name is ASCII (the Kestrel file checks this with a
    `#guard`; here it is proved). -/
theorem names_ascii :
    commonLispSymbolNames.all (fun s => s.toList.all (fun c => decide (c.toNat < 128))) = true := by
  decide +kernel

/-- So the import names, decoded, are the Kestrel name list itself. -/
theorem kestrelImports_eq : kestrelImports = commonLispSymbolNames := by
  unfold kestrelImports commonLispSymbolsFromMainLispPackage
  rw [List.map_map]
  conv_rhs => rw [← List.map_id commonLispSymbolNames]
  apply List.map_congr_left
  intro s hs
  exact dec_bytes (List.all_eq_true.1 names_ascii s hs)

/-- An injective-enough key for the duplicate check: comparing `Nat`s is
    much cheaper in the kernel than comparing strings. -/
def nameKey (s : String) : Nat := s.toList.foldl (fun a c => a * 256 + c.toNat) 1

/-- Building a set and checking its size avoids the quadratic pairwise check
    in the kernel. Its elements form a duplicate-free sublist up to permutation.
    If the length is unchanged, this is a permutation of the entire input. -/
private theorem nodup_of_treeSet_size_eq_length (ks : List Nat)
    (h : (Std.TreeSet.ofList ks).size = ks.length) : ks.Nodup := by
  let keys := Std.TreeSet.ofList ks
  have hn : keys.toList.Nodup := by
    simpa only [List.Nodup, Std.compare_eq_iff_eq] using keys.distinct_toList
  have hs : keys.toList ⊆ ks := by
    intro k hk
    simpa [keys] using hk
  have perm := (List.subperm_of_subset hn hs).perm_of_length_le (by simp [keys, h])
  exact perm.nodup_iff.mp hn

theorem nameKeys_nodup : (commonLispSymbolNames.map nameKey).Nodup :=
  nodup_of_treeSet_size_eq_length _ (by decide +kernel)

/-- The Kestrel import list has no repeated name. -/
theorem names_nodup : commonLispSymbolNames.Nodup := List.Nodup.of_map _ nameKeys_nodup

theorem names_nil : "NIL" ∈ commonLispSymbolNames := by decide +kernel
theorem names_t : "T" ∈ commonLispSymbolNames := by decide +kernel
theorem names_list : "LIST" ∈ commonLispSymbolNames := by decide +kernel
theorem names_string : "STRING" ∈ commonLispSymbolNames := by decide +kernel
theorem names_witness : "ACL2-PKG-WITNESS" ∉ commonLispSymbolNames := by decide +kernel

/-- The four facts the construction needs hold of the Kestrel import list. -/
theorem kestrelImportOK : ImportOK kestrelImports := by
  rw [kestrelImports_eq]
  exact ⟨names_nodup, names_nil, names_t, names_witness⟩

end ACL2.Soundness
