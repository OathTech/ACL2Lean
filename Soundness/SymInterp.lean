import Soundness.Symbols

/-!
# An interpretation of the symbol/package primitives over the existing universe

The project's model has no `SYMBOL-NAME`, `SYMBOL-PACKAGE-NAME`,
`INTERN-IN-PACKAGE-OF-SYMBOL`, `PKG-WITNESS` or `PKG-IMPORTS` (its evaluator
returns `none` on them, docs/BUGS.md BUG-029). This file does NOT add them to
the model. It exhibits ONE way of reading them over the model's unchanged
value universe `SExpr` under which the Kestrel symbol/package axioms hold
(`Soundness/SymAxioms.lean`), so that the hypothesis `SymPkgAxioms sym` of
`soundness_core` is known to be satisfiable.

Everything here is parametric in the list `imp` of names the `ACL2` package
imports from `COMMON-LISP`, under the four facts of `ImportOK`.

## The reading

Every symbol value is given a (package name, name) LABEL. The name is always
the value's own name. The package name (`pkgOf`) is:

| value | package name |
| --- | --- |
| `SExpr.nil` | `"COMMON-LISP"` |
| `.keyword k` | `"KEYWORD"` |
| `{ACL2, n}`, `n` imported, `n ≠ "NIL"` | `"COMMON-LISP"` |
| `{ACL2, n}`, `n` not imported | `"ACL2"` |
| `{COMMON-LISP, n}`, `n` not imported | `"COMMON-LISP"` |
| `{p, n}`, `p` any other package that is not a string of `j`s | `p` |
| `{ACL2, "NIL"}` (a second `NIL`) | `"j"` — RELABELLED |
| `{COMMON-LISP, n}`, `n` imported (a second `CAR`) | `"j"` — RELABELLED |
| `{"", n}` (no symbol can have package name `""`) | `"j"`, or `"jj"` if `n` is the name of a value in the two rows above — RELABELLED |
| `{"j…j", n}` (k ≥ 1 `j`s) | one more `j`, or two more if `n` is such a name — RELABELLED |

The first six rows are the NATURAL reading (`Natural`). The last four rows
are a Hilbert-hotel shift that makes room for the values the natural reading
has no label for; it only touches values whose package field is `"ACL2"` with
name `"NIL"`, `"COMMON-LISP"` with an imported name, or a (possibly empty)
string of lower-case `j`s. ACL2's `defpkg` rejects `""` and any name with a
lower-case character, so no ACL2 package is a string of `j`s.

Labels here are pairs of Lean `String`s, as the fields of a symbol value
are. An ACL2 string is a byte list (docs/BUGS.md BUG-028), so
`Soundness/SymAxioms.lean` passes between a label and the ACL2 strings
`SYMBOL-NAME` / `SYMBOL-PACKAGE-NAME` return through the bijection
`nameBytes` / `nameStr` of `Soundness/SymNames.lean`: the identity on ASCII,
arbitrary on names with a non-ASCII character (which the reader cannot
produce, BUG-033). On such a value "its own name" means `nameBytes` of its
name field.

`mk imp P N` is the inverse: the value labelled `(P, N)` (for `P = "ACL2"`
and `N` imported: the `COMMON-LISP` symbol named `N`, which is what interning
`N` in the `ACL2` package gives).
-/

namespace ACL2.Soundness
namespace SymInterp

/-- What the construction needs of the import-name list. -/
structure ImportOK (imp : List String) : Prop where
  nodup : imp.Nodup
  nil_mem : "NIL" ∈ imp
  t_mem : "T" ∈ imp
  /-- `(pkg-witness "ACL2")` is an ACL2-package symbol named
      `ACL2-PKG-WITNESS`; an import of that name would contradict the axioms. -/
  witness_not_mem : "ACL2-PKG-WITNESS" ∉ imp

/-! ## The chain of unused package names: `"j"`, `"jj"`, … -/

/-- The character the relabelling chain is built from. Lower case: ACL2's
    `defpkg` rejects package names containing lower-case characters, and the
    project's reader upcases package prefixes. -/
def junkChar : Char := 'j'

/-- `p` is a (possibly empty) string of `junkChar`s. -/
def isChain (p : String) : Bool := p.toList.all (· == junkChar)

/-- One more `junkChar`. -/
def up (p : String) : String := String.ofList (junkChar :: p.toList)

/-- One fewer. -/
def down (p : String) : String := String.ofList p.toList.tail

@[simp] theorem toList_up (p : String) : (up p).toList = junkChar :: p.toList := by
  simp [up]

@[simp] theorem down_up (p : String) : down (up p) = p := by
  simp [down]

@[simp] theorem isChain_up (p : String) : isChain (up p) = isChain p := by
  simp [isChain]

theorem up_ne_empty (p : String) : up p ≠ "" := by
  intro h
  have := congrArg String.toList h
  simp at this

theorem isChain_down {p : String} (h : isChain p = true) : isChain (down p) = true := by
  simp only [isChain, down, String.toList_ofList, List.all_eq_true] at h ⊢
  intro c hc
  exact h c (List.mem_of_mem_tail hc)

theorem up_down {p : String} (h : isChain p = true) (hne : p ≠ "") : up (down p) = p := by
  have hl : p.toList ≠ [] := by
    intro hl
    apply hne
    rw [← String.ofList_toList (s := p), hl]
  obtain ⟨c, cs, hcs⟩ := List.exists_cons_of_ne_nil hl
  have hc : c = junkChar := by
    have := h
    simp only [isChain, hcs, List.all_cons, Bool.and_eq_true, beq_iff_eq] at this
    exact this.1
  rw [← String.ofList_toList (s := p)]
  simp [up, down, hcs, hc]

theorem isChain_empty : isChain "" = true := by decide
theorem not_isChain_acl2 : isChain "ACL2" = false := by decide
theorem not_isChain_cl : isChain "COMMON-LISP" = false := by decide
theorem not_isChain_keyword : isChain "KEYWORD" = false := by decide

theorem chain_ne_acl2 {p : String} (h : isChain p = true) : p ≠ "ACL2" := by
  rintro rfl; rw [not_isChain_acl2] at h; cases h
theorem chain_ne_cl {p : String} (h : isChain p = true) : p ≠ "COMMON-LISP" := by
  rintro rfl; rw [not_isChain_cl] at h; cases h
theorem chain_ne_keyword {p : String} (h : isChain p = true) : p ≠ "KEYWORD" := by
  rintro rfl; rw [not_isChain_keyword] at h; cases h

/-! ## Labels -/

theorem canonSym_iff (p n : String) :
    canonSym p n = true ↔ ¬ (p = "COMMON-LISP" ∧ (n = "NIL" ∨ n = "T")) ∧ p ≠ "KEYWORD" := by
  simp [canonSym]
  tauto

variable (imp : List String)

/-- The names of the values that the natural reading has no label for
    (`{ACL2, "NIL"}` and `{COMMON-LISP, n}` for imported `n`; `T` is not one
    because `{COMMON-LISP, "T"}` is not a value). -/
def junkName (n : String) : Bool := decide (n ∈ imp) && n != "T"

/-- The package name of a symbol value built with the `symbol` constructor. -/
def labelPkg (s : Symbol) : String :=
  if s.package = "ACL2" then
    if s.name = "NIL" then up ""
    else if s.name ∈ imp then "COMMON-LISP" else "ACL2"
  else if s.package = "COMMON-LISP" then
    if s.name ∈ imp then up "" else "COMMON-LISP"
  else if isChain s.package then
    if junkName imp s.name then up (up s.package) else up s.package
  else s.package

/-- `SYMBOL-PACKAGE-NAME` as a Lean string (`""` off the symbols). -/
def pkgOf : SExpr → String
  | .nil => "COMMON-LISP"
  | .atom (.keyword _) => "KEYWORD"
  | .atom (.symbol s) => labelPkg imp s
  | _ => ""

/-- `SYMBOL-NAME` as a Lean string (`""` off the symbols): the value's own
    name, for every symbol value. -/
def nameOf : SExpr → String
  | .nil => "NIL"
  | .atom (.keyword k) => k
  | .atom (.symbol s) => s.name
  | _ => ""

/-- `symbolp`, as a `Bool`. -/
def isSym : SExpr → Bool
  | .nil => true
  | .atom (.keyword _) => true
  | .atom (.symbol _) => true
  | _ => false

theorem isSym_iff (v : SExpr) : isSym v = true ↔ Logic.symbolp v ≠ SExpr.nil := by
  scases v <;> simp [isSym]

/-- The symbol value with these fields, when there is one. -/
def symOr (p n : String) : SExpr :=
  if h : canonSym p n = true then .atom (.symbol ⟨p, n, h⟩) else .nil

theorem symOr_eq {p n : String} (h : canonSym p n = true) :
    symOr p n = .atom (.symbol ⟨p, n, h⟩) := by
  simp [symOr, h]

/-- The `COMMON-LISP` symbol named `n`. -/
def clVal (n : String) : SExpr :=
  if n = "NIL" then .nil
  else if n ∈ imp then symOr "ACL2" n else symOr "COMMON-LISP" n

/-- The value with junk name `n` that the natural reading has no label for. -/
def junkVal (n : String) : SExpr :=
  if n = "NIL" then symOr "ACL2" "NIL" else symOr "COMMON-LISP" n

/-- The value labelled `(P, N)`; for `P = "ACL2"` and `N` imported, the
    `COMMON-LISP` symbol named `N`. Meaningful for `P ≠ ""`. -/
def mk (P N : String) : SExpr :=
  if P = "KEYWORD" then .atom (.keyword N)
  else if P = "COMMON-LISP" ∨ (P = "ACL2" ∧ N ∈ imp) then clVal imp N
  else if P = "ACL2" then symOr "ACL2" N
  else if isChain P then
    if junkName imp N then
      if down P = "" then junkVal N else symOr (down (down P)) N
    else symOr (down P) N
  else symOr P N

/-- The package name `mk imp P N` ends up with. -/
def landing (P N : String) : String :=
  if P = "ACL2" ∧ N ∈ imp then "COMMON-LISP" else P

variable {imp}

theorem canon_acl2 (n : String) : canonSym "ACL2" n = true := by
  rw [canonSym_iff]; exact ⟨fun h => absurd h.1 (by decide), by decide⟩

theorem canon_cl {n : String} (h1 : n ≠ "NIL") (h2 : n ≠ "T") :
    canonSym "COMMON-LISP" n = true := by
  rw [canonSym_iff]; exact ⟨fun h => h.2.elim h1 h2, by decide⟩

theorem canon_other {p : String} (n : String) (h1 : p ≠ "COMMON-LISP") (h2 : p ≠ "KEYWORD") :
    canonSym p n = true := by
  rw [canonSym_iff]; exact ⟨fun h => h1 h.1, h2⟩

theorem canon_chain {p : String} (n : String) (h : isChain p = true) : canonSym p n = true :=
  canon_other n (chain_ne_cl h) (chain_ne_keyword h)

theorem junkName_iff (n : String) : junkName imp n = true ↔ n ∈ imp ∧ n ≠ "T" := by
  simp [junkName]

/-- A symbol's package name is never empty. -/
theorem labelPkg_ne_empty (s : Symbol) : labelPkg imp s ≠ "" := by
  unfold labelPkg
  split_ifs with h1 h2 h3 h4 h5 h6 h7
  · exact up_ne_empty _
  · decide
  · decide
  · exact up_ne_empty _
  · decide
  · exact up_ne_empty _
  · exact up_ne_empty _
  · intro h
    rw [h] at h6
    exact h6 isChain_empty

theorem pkgOf_ne_empty {v : SExpr} (h : isSym v = true) : pkgOf imp v ≠ "" := by
  scases v <;> simp [isSym] at h
  · simp [pkgOf]
  · exact labelPkg_ne_empty _
  · simp [pkgOf]

theorem pkgOf_of_not_sym {v : SExpr} (h : isSym v = false) : pkgOf imp v = "" := by
  scases v <;> simp [isSym] at h <;> rfl

theorem nameOf_of_not_sym {v : SExpr} (h : isSym v = false) : nameOf v = "" := by
  scases v <;> simp [isSym] at h <;> rfl

/-! ### The natural reading, and where the labels depart from it -/

variable (imp) in
/-- The symbol values the labels do NOT read naturally: the second `NIL`,
    the second spelling of an imported symbol, and every value whose package
    field is a (possibly empty) string of `junkChar`s. -/
def Relabelled (s : Symbol) : Prop :=
  (s.package = "ACL2" ∧ s.name = "NIL") ∨ (s.package = "COMMON-LISP" ∧ s.name ∈ imp) ∨
    isChain s.package = true

/-- Every other symbol value has its package field as package name, except
    that an `ACL2`-field value with an imported name is a `COMMON-LISP`
    symbol. (Its name is its name field: `nameOf`, for every value.) -/
theorem labelPkg_natural (s : Symbol) (h : ¬ Relabelled imp s) :
    labelPkg imp s = if s.package = "ACL2" ∧ s.name ∈ imp then "COMMON-LISP" else s.package := by
  simp only [Relabelled, not_or, not_and] at h
  obtain ⟨h1, h2, h3⟩ := h
  unfold labelPkg
  by_cases hp : s.package = "ACL2"
  · have hn := h1 hp
    by_cases hm : s.name ∈ imp <;> simp [hp, hn, hm]
  · by_cases hc : s.package = "COMMON-LISP"
    · have hm := h2 hc
      simp [hc, hm]
    · simp [hp, hc, h3]

/-! ### `mk` then label -/

theorem clVal_spec (ok : ImportOK imp) (N : String) :
    isSym (clVal imp N) = true ∧ nameOf (clVal imp N) = N ∧
      pkgOf imp (clVal imp N) = "COMMON-LISP" := by
  unfold clVal
  split_ifs with h1 h2
  · subst h1; exact ⟨rfl, rfl, rfl⟩
  · rw [symOr_eq (canon_acl2 N)]
    refine ⟨rfl, rfl, ?_⟩
    simp [pkgOf, labelPkg, h1, h2]
  · have hT : N ≠ "T" := fun h => h2 (h ▸ ok.t_mem)
    rw [symOr_eq (canon_cl h1 hT)]
    refine ⟨rfl, rfl, ?_⟩
    have : ("COMMON-LISP" : String) ≠ "ACL2" := by decide
    simp [pkgOf, labelPkg, this, h2]

theorem junkVal_spec {N : String} (hj : junkName imp N = true) :
    isSym (junkVal N) = true ∧ nameOf (junkVal N) = N ∧ pkgOf imp (junkVal N) = up "" := by
  obtain ⟨hm, hT⟩ := (junkName_iff N).1 hj
  unfold junkVal
  split_ifs with h1
  · subst h1
    rw [symOr_eq (canon_acl2 "NIL")]
    refine ⟨rfl, rfl, ?_⟩
    simp [pkgOf, labelPkg]
  · rw [symOr_eq (canon_cl h1 hT)]
    refine ⟨rfl, rfl, ?_⟩
    have : ("COMMON-LISP" : String) ≠ "ACL2" := by decide
    simp [pkgOf, labelPkg, this, hm]

/-- `mk imp P N` is a symbol named `N` with package name `landing imp P N`. -/
theorem mk_spec (ok : ImportOK imp) {P : String} (hP : P ≠ "") (N : String) :
    isSym (mk imp P N) = true ∧ nameOf (mk imp P N) = N ∧
      pkgOf imp (mk imp P N) = landing imp P N := by
  have hka : ("KEYWORD" : String) ≠ "ACL2" := by decide
  have hca : ("COMMON-LISP" : String) ≠ "ACL2" := by decide
  by_cases h1 : P = "KEYWORD"
  · subst h1
    exact ⟨rfl, rfl, by simp [mk, pkgOf, landing, hka]⟩
  by_cases h2 : P = "COMMON-LISP" ∨ (P = "ACL2" ∧ N ∈ imp)
  · have e : mk imp P N = clVal imp N := by simp [mk, h1, h2]
    have l : landing imp P N = "COMMON-LISP" := by
      rcases h2 with h | h
      · simp [landing, h, hca]
      · simp [landing, h]
    rw [e, l]
    exact clVal_spec ok N
  have l : landing imp P N = P := by
    simp only [landing, ite_eq_right_iff]
    intro h
    exact absurd (Or.inr h) h2
  have hcl : P ≠ "COMMON-LISP" := fun h => h2 (Or.inl h)
  rw [l]
  by_cases h4 : P = "ACL2"
  · -- `ACL2`, not imported
    subst h4
    have hN : N ∉ imp := fun h => h2 (Or.inr ⟨rfl, h⟩)
    have hnil : N ≠ "NIL" := fun h => hN (h ▸ ok.nil_mem)
    have e : mk imp "ACL2" N = symOr "ACL2" N := by simp [mk, h1, hN, hca.symm]
    rw [e, symOr_eq (canon_acl2 N)]
    exact ⟨rfl, rfl, by simp [pkgOf, labelPkg, hnil, hN]⟩
  by_cases h5 : isChain P = true
  · have hd : isChain (down P) = true := isChain_down h5
    by_cases h6 : junkName imp N = true
    · by_cases h7 : down P = ""
      · -- chain, junk name, bottom of the chain
        have e : mk imp P N = junkVal N := by simp [mk, h1, hcl, h4, h5, h6, h7]
        obtain ⟨a, b, c⟩ := junkVal_spec h6
        rw [e]
        refine ⟨a, b, c.trans ?_⟩
        rw [← h7, up_down h5 hP]
      · -- chain, junk name, above the bottom
        have hdd : isChain (down (down P)) = true := isChain_down hd
        have e : mk imp P N = symOr (down (down P)) N := by simp [mk, h1, hcl, h4, h5, h6, h7]
        rw [e, symOr_eq (canon_chain N hdd)]
        refine ⟨rfl, rfl, ?_⟩
        simp only [pkgOf, labelPkg, chain_ne_acl2 hdd, chain_ne_cl hdd, hdd, h6, ite_true, ite_false]
        rw [up_down hd h7, up_down h5 hP]
    · -- chain, other name
      have h6 : junkName imp N = false := by simpa using h6
      have e : mk imp P N = symOr (down P) N := by simp [mk, h1, hcl, h4, h5, h6]
      rw [e, symOr_eq (canon_chain N hd)]
      refine ⟨rfl, rfl, ?_⟩
      simp only [pkgOf, labelPkg, chain_ne_acl2 hd, chain_ne_cl hd, hd, h6, ite_true, ite_false,
        Bool.false_eq_true]
      rw [up_down h5 hP]
  · -- any other package
    have e : mk imp P N = symOr P N := by simp [mk, h1, hcl, h4, h5]
    rw [e, symOr_eq (canon_other N hcl h1)]
    refine ⟨rfl, rfl, ?_⟩
    simp [pkgOf, labelPkg, h4, hcl, h5]

/-! ### label then `mk` -/

/-- A symbol value is the value its own label names: labels identify values. -/
theorem mk_label (ok : ImportOK imp) {v : SExpr} (h : isSym v = true) :
    mk imp (pkgOf imp v) (nameOf v) = v := by
  have hck : ("COMMON-LISP" : String) ≠ "KEYWORD" := by decide
  have hak : ("ACL2" : String) ≠ "KEYWORD" := by decide
  have hca : ("COMMON-LISP" : String) ≠ "ACL2" := by decide
  have hu : ∀ p, up p ≠ "KEYWORD" ∧ up p ≠ "COMMON-LISP" ∧ up p ≠ "ACL2" ∧ isChain (up p) = isChain p :=
    fun p => by
      refine ⟨?_, ?_, ?_, isChain_up p⟩ <;>
      · intro e
        have := congrArg String.toList e
        simp [junkChar] at this
  scases v <;> simp [isSym] at h
  · simp [pkgOf, nameOf, mk, clVal, hck]
  · rename_i s
    obtain ⟨p, n, hc⟩ := s
    obtain ⟨hc1, hc2⟩ := (canonSym_iff p n).1 hc
    simp only [pkgOf, nameOf, labelPkg]
    by_cases hp : p = "ACL2"
    · subst hp
      by_cases hn : n = "NIL"
      · subst hn
        have hj : junkName imp "NIL" = true := (junkName_iff _).2 ⟨ok.nil_mem, by decide⟩
        simp [mk, hu, isChain_empty, hj, junkVal, symOr_eq hc]
      · by_cases hm : n ∈ imp
        · simp [hn, hm, mk, clVal, hck, symOr_eq hc]
        · simp [hn, hm, mk, hak, symOr_eq hc]
    · by_cases hp2 : p = "COMMON-LISP"
      · subst hp2
        have hn1 : n ≠ "NIL" := fun e => hc1 ⟨rfl, Or.inl e⟩
        have hn2 : n ≠ "T" := fun e => hc1 ⟨rfl, Or.inr e⟩
        by_cases hm : n ∈ imp
        · have hj : junkName imp n = true := (junkName_iff _).2 ⟨hm, hn2⟩
          simp [hca, hm, mk, hu, isChain_empty, hj, junkVal, hn1, symOr_eq hc]
        · simp [hca, hm, mk, hck, clVal, hn1, symOr_eq hc]
      · by_cases hch : isChain p = true
        · by_cases hj : junkName imp n = true
          · simp [hp, hp2, hch, hj, mk, hu, up_ne_empty, symOr_eq hc]
          · simp [hp, hp2, hch, hj, mk, hu, symOr_eq hc]
        · simp [hp, hp2, hch, mk, hc2, symOr_eq hc]
  · simp [pkgOf, nameOf, mk]

end SymInterp
end ACL2.Soundness
