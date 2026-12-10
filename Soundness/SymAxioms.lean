import Soundness.SymInterp
import Soundness.SymNames

/-!
# The Kestrel symbol/package axioms hold under the reading of `SymInterp`

`interp imp base` interprets the five symbol/package primitives by the
labels of `Soundness/SymInterp.lean` and leaves every other symbol to `base`.
This file proves, for every import list satisfying `ImportOK`, 19 of the 20
Kestrel symbol/package axioms (`ax_*` below); the 20th, `ACL2-PACKAGE`, names
the Kestrel import list itself and is proved for that list in
`Soundness/SymTarget.lean`.

ACL2 strings are byte lists and the model's symbol names are Lean `String`s
(docs/BUGS.md BUG-033), so the primitives pass between the two by the
bijection `nameBytes` / `nameStr` of `Soundness/SymNames.lean`, which is the
identity on ASCII and arbitrary elsewhere.

Nothing here changes the project's model: `interp` is an interpretation used
to show the hypothesis `SymPkgAxioms` can be met, not an implementation the
evaluator runs.
-/

namespace ACL2.Soundness
namespace SymInterp

open ACL2.Logic

variable (imp : List String)

/-! ## The five primitives -/

/-- `SYMBOL-NAME`. -/
noncomputable def symNameV (v : SExpr) : SExpr := strVal (nameBytes (nameOf v))

/-- `SYMBOL-PACKAGE-NAME`. -/
noncomputable def symPkgV (v : SExpr) : SExpr := strVal (nameBytes (pkgOf imp v))

/-- The package `PKG-WITNESS` answers for: its argument if a non-empty
    string, else `"ACL2"`. -/
noncomputable def witPkg : SExpr → String
  | .atom (.string s) => if s = [] then "ACL2" else nameStr s
  | _ => "ACL2"

/-- `PKG-WITNESS`. -/
noncomputable def pkgWitV (x : SExpr) : SExpr := mk imp (witPkg x) "ACL2-PKG-WITNESS"

/-- The imports of the `ACL2` package: the `COMMON-LISP` symbols named in
    `imp`, in order. -/
def importList : SExpr := SExpr.ofList (imp.map (clVal imp))

/-- `PKG-IMPORTS`: `importList` for `"ACL2"`, `NIL` for everything else. -/
def importsV : SExpr → SExpr
  | .atom (.string s) => if s = bytes "ACL2" then importList imp else .nil
  | _ => .nil

/-- `INTERN-IN-PACKAGE-OF-SYMBOL`: the value labelled (package of `y`, `n`). -/
noncomputable def internV : SExpr → SExpr → SExpr
  | .atom (.string n), y => if isSym y then mk imp (pkgOf imp y) (nameStr n) else .nil
  | _, _ => .nil

/-- The interpretation: the five symbol/package primitives by the functions
    above, every other symbol by `base`. -/
noncomputable def interp (base : SymPrims) : SymPrims := fun f args =>
  if kname f = "SYMBOL-NAME" then
    match args with
    | [x] => symNameV x
    | _ => base f args
  else if kname f = "SYMBOL-PACKAGE-NAME" then
    match args with
    | [x] => symPkgV imp x
    | _ => base f args
  else if kname f = "INTERN-IN-PACKAGE-OF-SYMBOL" then
    match args with
    | [x, y] => internV imp x y
    | _ => base f args
  else if kname f = "PKG-WITNESS" then
    match args with
    | [x] => pkgWitV imp x
    | _ => base f args
  else if kname f = "PKG-IMPORTS" then
    match args with
    | [x] => importsV imp x
    | _ => base f args
  else base f args

variable (base : SymPrims)

theorem interp_name (x : SExpr) :
    interp imp base (lispSym "SYMBOL-NAME") [x] = symNameV x := by
  have h : kname (lispSym "SYMBOL-NAME") = "SYMBOL-NAME" := by decide
  simp [interp, h]

theorem interp_pkg (x : SExpr) :
    interp imp base (acl2Sym "SYMBOL-PACKAGE-NAME") [x] = symPkgV imp x := by
  have h : kname (acl2Sym "SYMBOL-PACKAGE-NAME") = "SYMBOL-PACKAGE-NAME" := by decide
  simp [interp, h]

theorem interp_intern (x y : SExpr) :
    interp imp base (acl2Sym "INTERN-IN-PACKAGE-OF-SYMBOL") [x, y] = internV imp x y := by
  have h : kname (acl2Sym "INTERN-IN-PACKAGE-OF-SYMBOL") = "INTERN-IN-PACKAGE-OF-SYMBOL" := by
    decide
  simp [interp, h]

theorem interp_wit (x : SExpr) :
    interp imp base (acl2Sym "PKG-WITNESS") [x] = pkgWitV imp x := by
  have h : kname (acl2Sym "PKG-WITNESS") = "PKG-WITNESS" := by decide
  simp [interp, h]

theorem interp_imports (x : SExpr) :
    interp imp base (acl2Sym "PKG-IMPORTS") [x] = importsV imp x := by
  have h : kname (acl2Sym "PKG-IMPORTS") = "PKG-IMPORTS" := by decide
  simp [interp, h]

/-- `interp` leaves every symbol not named as one of the five primitives to
    `base`. -/
theorem interp_other (f : KSymbol) (args : List SExpr)
    (h1 : kname f ≠ "SYMBOL-NAME") (h2 : kname f ≠ "SYMBOL-PACKAGE-NAME")
    (h3 : kname f ≠ "INTERN-IN-PACKAGE-OF-SYMBOL") (h4 : kname f ≠ "PKG-WITNESS")
    (h5 : kname f ≠ "PKG-IMPORTS") : interp imp base f args = base f args := by
  simp [interp, h1, h2, h3, h4, h5]

/-! ## Quoted strings -/

/-- A quoted ASCII string literal denotes the string value of its bytes. -/
theorem evalTerm_stringAscii (sym : SymPrims) (ρ : Valuation SExpr) (s : String)
    (h : s.all Char.isAscii) :
    evalTerm (ourStruct sym) ρ (Term.stringAscii s h) = strVal (bytes s) := by
  simp only [Term.stringAscii, evalTerm_string]; rfl

theorem bytes_empty : bytes "" = [] := by decide +kernel
theorem nameBytes_acl2 : nameBytes "ACL2" = bytes "ACL2" := nameBytes_lit _
theorem nameBytes_witness : nameBytes "ACL2-PKG-WITNESS" = bytes "ACL2-PKG-WITNESS" :=
  nameBytes_lit _
theorem nameStr_acl2 : nameStr (bytes "ACL2") = "ACL2" := nameStr_lit _
theorem nameStr_cl : nameStr (bytes "COMMON-LISP") = "COMMON-LISP" := nameStr_lit _
theorem bytes_cl_ne : bytes "COMMON-LISP" ≠ bytes "ACL2" := by decide +kernel
theorem bytes_keyword_ne : bytes "KEYWORD" ≠ bytes "ACL2" := by decide +kernel
theorem bytes_in_ne : bytes "ACL2-INPUT-CHANNEL" ≠ bytes "ACL2" := by decide +kernel
theorem bytes_out_ne : bytes "ACL2-OUTPUT-CHANNEL" ≠ bytes "ACL2" := by decide +kernel

/-- A package name is `"ACL2"` exactly when its ACL2 string is. -/
theorem nameBytes_eq_acl2 {p : String} : nameBytes p = bytes "ACL2" ↔ p = "ACL2" := by
  rw [← nameBytes_acl2, nameBytes_eq_iff]

/-! ## What the five functions satisfy -/

variable {imp}

theorem stringp_iff (x : SExpr) : Logic.stringp x ≠ SExpr.nil ↔ ∃ s, x = strVal s := by
  scases x <;> simp

theorem symbolp_iff (x : SExpr) : Logic.symbolp x ≠ SExpr.nil ↔ isSym x = true :=
  (isSym_iff x).symm

theorem witPkg_ne_empty (x : SExpr) : witPkg x ≠ "" := by
  unfold witPkg
  split
  · split_ifs with h
    · decide
    · exact fun e => h (nameStr_eq_empty.1 e)
  · decide

theorem pkgWitV_spec (ok : ImportOK imp) (x : SExpr) :
    isSym (pkgWitV imp x) = true ∧ nameOf (pkgWitV imp x) = "ACL2-PKG-WITNESS" ∧
      pkgOf imp (pkgWitV imp x) = witPkg x := by
  obtain ⟨a, b, c⟩ := mk_spec ok (witPkg_ne_empty x) "ACL2-PKG-WITNESS"
  refine ⟨a, b, c.trans ?_⟩
  simp [landing, ok.witness_not_mem]

theorem internV_string (n : List UInt8) {y : SExpr} (hy : isSym y = true) :
    internV imp (strVal n) y = mk imp (pkgOf imp y) (nameStr n) := by
  simp [internV, hy]

theorem internV_spec (ok : ImportOK imp) (n : List UInt8) {y : SExpr} (hy : isSym y = true) :
    isSym (internV imp (strVal n) y) = true ∧ nameOf (internV imp (strVal n) y) = nameStr n ∧
      pkgOf imp (internV imp (strVal n) y) = landing imp (pkgOf imp y) (nameStr n) := by
  rw [internV_string n hy]
  exact mk_spec ok (pkgOf_ne_empty hy) (nameStr n)

theorem isSym_internV (ok : ImportOK imp) (x y : SExpr) : isSym (internV imp x y) = true := by
  unfold internV
  split
  · split_ifs with h
    · exact (mk_spec ok (pkgOf_ne_empty h) _).1
    · rfl
  · rfl

theorem clVal_inj (ok : ImportOK imp) {a b : String} (h : clVal imp a = clVal imp b) : a = b := by
  rw [← (clVal_spec ok a).2.1, h, (clVal_spec ok b).2.1]

/-- `MEMBER-SYMBOL-NAME` of a name not in the list. -/
theorem msn_not_mem (ok : ImportOK imp) (n : String) : ∀ l : List String, n ∉ l →
    Ext.memberSymbolName (interp imp base) (strVal (nameBytes n))
      (SExpr.ofList (l.map (clVal imp))) = SExpr.nil
  | [], _ => by simp [Ext.memberSymbolName]
  | a :: l, h => by
    have ha : n ≠ a := fun e => h (e ▸ List.mem_cons_self)
    have hl : n ∉ l := fun e => h (List.mem_cons_of_mem _ e)
    have ih := msn_not_mem ok n l hl
    simp only [List.map_cons, SExpr.ofList, Ext.memberSymbolName, interp_name, symNameV]
    rw [ih]
    simp [(clVal_spec ok a).2.1, ha]

/-- `MEMBER-SYMBOL-NAME` of a name in the list: a tail starting at the
    `COMMON-LISP` symbol of that name. -/
theorem msn_mem (ok : ImportOK imp) (n : String) : ∀ l : List String, n ∈ l →
    ∃ tl, Ext.memberSymbolName (interp imp base) (strVal (nameBytes n))
      (SExpr.ofList (l.map (clVal imp))) = SExpr.cons (clVal imp n) tl
  | a :: l, h => by
    simp only [List.map_cons, SExpr.ofList, Ext.memberSymbolName, interp_name, symNameV]
    by_cases ha : n = a
    · subst ha
      exact ⟨SExpr.ofList (l.map (clVal imp)), by simp [(clVal_spec ok n).2.1]⟩
    · have hl : n ∈ l := by
        rcases List.mem_cons.1 h with e | e
        · exact absurd e ha
        · exact e
      obtain ⟨tl, ih⟩ := msn_mem ok n l hl
      exact ⟨tl, by rw [ih]; simp [(clVal_spec ok a).2.1, ha]⟩

theorem msn_importsV_nil (ok : ImportOK imp) (n : String) (x : SExpr)
    (h : ¬ (x = strVal (bytes "ACL2") ∧ n ∈ imp)) :
    Ext.memberSymbolName (interp imp base) (strVal (nameBytes n)) (importsV imp x) =
      SExpr.nil := by
  unfold importsV
  split
  · rename_i s
    split_ifs with hs
    · exact msn_not_mem base ok n imp (fun hm => h ⟨by rw [hs], hm⟩)
    · rfl
  · rfl

theorem symbolListp_imports (ok : ImportOK imp) : ∀ l : List String,
    Ext.symbolListp (SExpr.ofList (l.map (clVal imp))) = SExpr.t
  | [] => by simp [Ext.symbolListp]
  | a :: l => by
    have h := (isSym_iff _).1 (clVal_spec ok a).1
    simp only [List.map_cons, SExpr.ofList, Ext.symbolListp, symbolListp_imports ok l]
    revert h
    generalize clVal imp a = v
    intro h
    scases v <;> simp_all

theorem memberEqual_imports (ok : ImportOK imp) (a : String) : ∀ l : List String, a ∉ l →
    Ext.memberEqual (clVal imp a) (SExpr.ofList (l.map (clVal imp))) = SExpr.nil
  | [], _ => by simp [Ext.memberEqual]
  | b :: l, h => by
    have hb : clVal imp a ≠ clVal imp b :=
      fun e => h (clVal_inj ok e ▸ List.mem_cons_self)
    have hl : a ∉ l := fun e => h (List.mem_cons_of_mem _ e)
    simp [Ext.memberEqual, memberEqual_imports ok a l hl, hb]

theorem noDuplicates_imports (ok : ImportOK imp) : ∀ l : List String, l.Nodup →
    Ext.noDuplicatespEqual (SExpr.ofList (l.map (clVal imp))) = SExpr.t
  | [], _ => by simp [Ext.noDuplicatespEqual]
  | a :: l, h => by
    obtain ⟨h1, h2⟩ := List.nodup_cons.1 h
    simp [Ext.noDuplicatespEqual, memberEqual_imports ok a l h1, noDuplicates_imports ok l h2]

/-! ## The axioms

One theorem per Kestrel symbol/package axiom except `ACL2-PACKAGE`, for
every import list with `ImportOK` and every `base`. -/

section Axioms

variable (ok : ImportOK imp)
include ok

theorem ax_SymbolPackageNamePkgWitnessName :
    TermValid (ourStruct (interp imp base)) axiomSymbolPackageNamePkgWitnessName := by
  intro ρ
  simp only [axiomSymbolPackageNamePkgWitnessName, ksimp, evalTerm_stringAscii,
    interp_pkg, interp_wit, bytes_empty]
  generalize ρ _ = x
  simp only [symPkgV, (pkgWitV_spec ok x).2.2]
  scases x <;> simp [witPkg, nameBytes_acl2]
  rename_i s
  by_cases h : s = [] <;> simp [h, nameBytes_acl2, nameBytes_nameStr]

theorem ax_SymbolNamePkgWitness :
    TermValid (ourStruct (interp imp base)) axiomSymbolNamePkgWitness := by
  intro ρ
  simp only [axiomSymbolNamePkgWitness, ksimp, evalTerm_stringAscii,
    interp_name, interp_wit]
  simp [symNameV, (pkgWitV_spec ok _).2.1, nameBytes_witness]

omit ok in
theorem ax_StringpSymbolNameAndPackageName :
    TermValid (ourStruct (interp imp base)) axiomStringpSymbolNameAndPackageName := by
  intro ρ
  simp only [axiomStringpSymbolNameAndPackageName, ksimp, interp_name, interp_pkg]
  simp [symNameV, symPkgV]

theorem ax_SymbolpInternInPackageOfSymbol :
    TermValid (ourStruct (interp imp base)) axiomSymbolpInternInPackageOfSymbol := by
  intro ρ
  simp only [axiomSymbolpInternInPackageOfSymbol, ksimp, interp_intern]
  exact (isSym_iff _).1 (isSym_internV ok _ _)

theorem ax_InternInPackageOfSymbolSymbolName :
    TermValid (ourStruct (interp imp base)) axiomInternInPackageOfSymbolSymbolName := by
  intro ρ
  simp only [axiomInternInPackageOfSymbolSymbolName, ksimp, interp_intern, interp_name,
    interp_pkg]
  generalize ρ (acl2Sym "X") = x
  generalize ρ (acl2Sym "Y") = y
  simp only [ne_eq, implies_eq_nil, if_eq_nil, equal_eq_nil]
  rintro ⟨hh, hne⟩
  apply hne
  have hx : isSym x = true := (symbolp_iff x).1 (by tauto)
  have hp : pkgOf imp x = pkgOf imp y := by
    have : symPkgV imp x = symPkgV imp y := by tauto
    simpa [symPkgV] using this
  have hy : isSym y = true := by
    by_contra hy
    have hy' : isSym y = false := by simpa using hy
    exact pkgOf_ne_empty hx (hp.trans (pkgOf_of_not_sym hy'))
  rw [symNameV, internV_string _ hy, ← hp, nameStr_nameBytes]
  exact mk_label ok hx

theorem ax_SymbolNameInternInPackageOfSymbol :
    TermValid (ourStruct (interp imp base)) axiomSymbolNameInternInPackageOfSymbol := by
  intro ρ
  simp only [axiomSymbolNameInternInPackageOfSymbol, ksimp, interp_intern, interp_name]
  generalize ρ (acl2Sym "X") = x
  generalize ρ (acl2Sym "Y") = y
  simp only [ne_eq, implies_eq_nil, if_eq_nil, equal_eq_nil]
  rintro ⟨hh, hne⟩
  apply hne
  have hs : Logic.stringp x ≠ SExpr.nil := by tauto
  have hy : Logic.symbolp y ≠ SExpr.nil := by tauto
  obtain ⟨s, rfl⟩ := (stringp_iff x).1 hs
  rw [symNameV, (internV_spec ok s ((symbolp_iff y).1 hy)).2.1, nameBytes_nameStr]

omit ok in
theorem ax_LispPackage : TermValid (ourStruct (interp imp base)) axiomLispPackage := by
  intro ρ
  simp only [axiomLispPackage, ksimp, evalTerm_stringAscii, interp_imports]
  simp [importsV, bytes_cl_ne]

omit ok in
theorem ax_KeywordPackage : TermValid (ourStruct (interp imp base)) axiomKeywordPackage := by
  intro ρ
  simp only [axiomKeywordPackage, ksimp, evalTerm_stringAscii, interp_imports]
  simp [importsV, bytes_keyword_ne]

omit ok in
theorem ax_Acl2InputChannelPackage :
    TermValid (ourStruct (interp imp base)) axiomAcl2InputChannelPackage := by
  intro ρ
  simp only [axiomAcl2InputChannelPackage, ksimp, evalTerm_stringAscii, interp_imports]
  simp [importsV, bytes_in_ne]

omit ok in
theorem ax_Acl2OutputChannelPackage :
    TermValid (ourStruct (interp imp base)) axiomAcl2OutputChannelPackage := by
  intro ρ
  simp only [axiomAcl2OutputChannelPackage, ksimp, evalTerm_stringAscii, interp_imports]
  simp [importsV, bytes_out_ne]

theorem ax_SymbolPackageNameInternInPackageOfSymbol :
    TermValid (ourStruct (interp imp base)) axiomSymbolPackageNameInternInPackageOfSymbol := by
  intro ρ
  simp only [axiomSymbolPackageNameInternInPackageOfSymbol, ksimp, interp_intern, interp_pkg,
    interp_imports]
  generalize ρ (acl2Sym "X") = x
  generalize ρ (acl2Sym "Y") = y
  simp only [ne_eq, implies_eq_nil, if_eq_nil, equal_eq_nil, not_eq_nil]
  rintro ⟨hh, hne⟩
  apply hne
  have hs : Logic.stringp x ≠ SExpr.nil := by tauto
  have hy : Logic.symbolp y ≠ SExpr.nil := by tauto
  have hm : Ext.memberSymbolName (interp imp base) x (importsV imp (symPkgV imp y)) =
      SExpr.nil := by tauto
  obtain ⟨s, rfl⟩ := (stringp_iff x).1 hs
  have hy' := (symbolp_iff y).1 hy
  have hl : landing imp (pkgOf imp y) (nameStr s) = pkgOf imp y := by
    simp only [landing, ite_eq_right_iff]
    rintro ⟨hp, hmem⟩
    obtain ⟨tl, e⟩ := msn_mem base ok (nameStr s) imp hmem
    rw [nameBytes_nameStr] at e
    rw [symPkgV, hp] at hm
    simp [importsV, importList, nameBytes_acl2, e] at hm
  rw [symPkgV, symPkgV, (internV_spec ok s hy').2.2, hl]

theorem ax_InternInPackageOfSymbolIsIdentity :
    TermValid (ourStruct (interp imp base)) axiomInternInPackageOfSymbolIsIdentity := by
  intro ρ
  simp only [axiomInternInPackageOfSymbolIsIdentity, ksimp, interp_intern, interp_pkg,
    interp_imports]
  generalize ρ (acl2Sym "X") = x
  generalize ρ (acl2Sym "Y") = y
  simp only [ne_eq, implies_eq_nil, if_eq_nil, equal_eq_nil]
  rintro ⟨hh, hne⟩
  apply hne
  have hs : Logic.stringp x ≠ SExpr.nil := by tauto
  have hy : Logic.symbolp y ≠ SExpr.nil := by tauto
  have hm : Ext.memberSymbolName (interp imp base) x (importsV imp (symPkgV imp y)) ≠
      SExpr.nil := by tauto
  obtain ⟨s, rfl⟩ := (stringp_iff x).1 hs
  have hy' := (symbolp_iff y).1 hy
  have hin : symPkgV imp y = strVal (bytes "ACL2") ∧ nameStr s ∈ imp := by
    by_contra hc
    have hnil := msn_importsV_nil base ok (nameStr s) _ hc
    rw [nameBytes_nameStr] at hnil
    exact hm hnil
  obtain ⟨tl, e⟩ := msn_mem base ok (nameStr s) imp hin.2
  rw [nameBytes_nameStr] at e
  have hp : pkgOf imp y = "ACL2" := nameBytes_eq_acl2.1 (by simpa [symPkgV] using hin.1)
  have hi : importsV imp (symPkgV imp y) = SExpr.ofList (imp.map (clVal imp)) := by
    rw [hin.1]; simp [importsV, importList]
  rw [hi, e, internV_string s hy', hp]
  simp [mk, hin.2]

omit ok in
theorem ax_CompletionOfInternInPackageOfSymbol :
    TermValid (ourStruct (interp imp base)) axiomCompletionOfInternInPackageOfSymbol := by
  intro ρ
  simp only [axiomCompletionOfInternInPackageOfSymbol, ksimp, interp_intern]
  generalize ρ (acl2Sym "X") = x
  generalize ρ (acl2Sym "Y") = y
  have hx : ∀ y, Logic.stringp x = SExpr.nil → internV imp x y = SExpr.nil := by
    intro y h
    scases x <;> simp_all [internV]
  have hy : Logic.symbolp y = SExpr.nil → internV imp x y = SExpr.nil := by
    intro h
    have : isSym y = false := by
      have := (isSym_iff y).not.2 (by simpa using h)
      simpa using this
    unfold internV
    split <;> simp [this]
  by_cases h1 : Logic.stringp x = SExpr.nil
  · simp [hx y h1]
  · by_cases h2 : Logic.symbolp y = SExpr.nil
    · have : Logic.stringp x ≠ SExpr.nil := h1
      scases x <;> simp_all
    · have : Logic.stringp x ≠ SExpr.nil := h1
      scases x <;> scases y <;> simp_all

omit ok in
theorem ax_CompletionOfSymbolName :
    TermValid (ourStruct (interp imp base)) axiomCompletionOfSymbolName := by
  intro ρ
  simp only [axiomCompletionOfSymbolName, ksimp, evalTerm_stringAscii, interp_name,
    bytes_empty]
  generalize ρ _ = x
  scases x <;> simp [symNameV, nameOf, nameBytes_empty]

omit ok in
theorem ax_CompletionOfSymbolPackageName :
    TermValid (ourStruct (interp imp base)) axiomCompletionOfSymbolPackageName := by
  intro ρ
  simp only [axiomCompletionOfSymbolPackageName, ksimp, evalTerm_stringAscii, interp_pkg,
    bytes_empty]
  generalize ρ _ = x
  scases x <;> simp [symPkgV, pkgOf, nameBytes_empty]

omit ok in
theorem ax_CompletionOfPkgImports :
    TermValid (ourStruct (interp imp base)) axiomCompletionOfPkgImports := by
  intro ρ
  simp only [axiomCompletionOfPkgImports, ksimp, interp_imports]
  generalize ρ _ = x
  scases x <;> simp [importsV]

theorem ax_SymbolListpPkgImports :
    TermValid (ourStruct (interp imp base)) axiomSymbolListpPkgImports := by
  intro ρ
  simp only [axiomSymbolListpPkgImports, ksimp, interp_imports]
  generalize ρ _ = x
  unfold importsV
  split
  · split_ifs
    · rw [importList, symbolListp_imports ok]; simp
    · simp [Ext.symbolListp]
  · simp [Ext.symbolListp]

theorem ax_NoDuplicatespEqPkgImports :
    TermValid (ourStruct (interp imp base)) axiomNoDuplicatespEqPkgImports := by
  intro ρ
  simp only [axiomNoDuplicatespEqPkgImports, ksimp, interp_imports]
  generalize ρ _ = x
  unfold importsV
  split
  · split_ifs
    · rw [importList, noDuplicates_imports ok imp ok.nodup]; simp
    · simp [Ext.noDuplicatespEqual]
  · simp [Ext.noDuplicatespEqual]

theorem ax_SymbolpPkgWitness :
    TermValid (ourStruct (interp imp base)) axiomSymbolpPkgWitness := by
  intro ρ
  simp only [axiomSymbolpPkgWitness, ksimp, interp_wit]
  exact (isSym_iff _).1 (pkgWitV_spec ok _).1

end Axioms

end SymInterp
end ACL2.Soundness
