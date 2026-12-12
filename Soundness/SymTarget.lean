import Soundness.SymImports
import Soundness.Target
import ACL2Lean.Parser

/-!
# Headline: soundness for the full Kestrel logic, and the symbol/package layer

`Soundness/Target.lean` proves soundness for the full Kestrel logic
(`soundness_full`) for every interpretation `sym` of the symbols the model
lacks that satisfies three assumptions, one of them `SymPkgAxioms sym` (the
20 symbol/package axioms). This file exhibits an interpretation meeting all
three (`symFull`), WITHOUT changing the project's model, and states what
follows with no hypothesis left:

1. `kestrelImportOK`, `symPkgAxioms_interp`: the reading of
   `Soundness/SymInterp.lean`, at the Kestrel import list, satisfies all 20
   symbol/package axioms; with `symLayer_interp` and `badAtomLeq_interp` the
   three hypotheses of `soundness_full` are met together
   (`symPkg_satisfiable`).
2. THE HEADLINE. `soundness_symFull`, `soundness_exists`: every formula the
   Kestrel logic proves (Kestrel's own `Provable`: 33 formula axioms, 87
   term axioms, 11 rules) from valid assumptions is valid in
   `ourStruct symFull`. No axiom is excluded and no hypothesis remains.
3. `full_holds_not_refutable`, `full_valid_not_refutable`,
   `provable_consistent`: non-refutation for Kestrel's `Provable`.
4. `provable_evalOpt`, `provable_evalOpt_defs`,
   `provable_evalOpt_kestrelWorld`: the headline read back in the
   project's evaluator `evalOpt`, through `bridge` / `bridge_defs`.
5. `symFree_not_refutable`: the conservativity reading. A formula that calls
   none of the five primitives (nor `MEMBER-SYMBOL-NAME`) has the same truth
   value whatever interpretation they are given (`holds_interp_symFree`); if
   it holds in the model it cannot be refuted.
6. `symbol_const_reader` and its neighbours: which model value each quoted
   symbol constant denotes under `symFull`, against the value the project's
   reader produces for the same spelling.
7. `nil_package_forced`, `no_empty_package`: what every interpretation
   satisfying the axioms is forced to do.

Names. A Kestrel symbol constant carries its package and name as ACL2
strings (byte lists); the model's symbol values carry Lean `String`s. The
two are matched by `nameStr` / `nameBytes` (`Soundness/SymNames.lean`), a
bijection that is the code-point reading (`dec`) on ASCII (`nameStr_ascii`)
and arbitrary on the rest. So the statements of section 6 are about
`nameStr ks.pack` and `nameStr ks.name`; for ASCII constants, which are all
the project's reader can spell (docs/BUGS.md BUG-033), these are the
constant's own spelling.

What the headline is and is not. It says the model's value universe and
primitives, with the five symbol/package primitives and `BAD-ATOM<=` read
as `symFull` reads them, are a model of the Kestrel logic. It is
not a claim that the model implements the symbol/package primitives: it
does not, and `symFull` reads some values in a way no ACL2 does (see
`Soundness/SymInterp.lean`).
-/

namespace ACL2.Soundness

open ACL2.Logic (Provable formulaAxioms termAxioms lispSym acl2Sym)
open ACL2.Logic
open SymInterp

/-! ## 2. Symbol constants, and the last axiom -/

section Const

variable {imp : List String} (base : SymPrims) (ok : ImportOK imp)
include ok

/-- A quoted symbol constant denotes the value labelled by its package and
    name (package `""` read as `"ACL2"`, as `PKG-WITNESS` does). -/
theorem evalTerm_symbol (ρ : Valuation SExpr) (ks : KSymbol) :
    evalTerm (ourStruct (interp imp base)) ρ (Term.symbol ks) =
      mk imp (witPkg (strVal ks.pack)) (nameStr ks.name) := by
  simp only [Term.symbol, ksimp, evalTerm_string, interp_intern, interp_wit]
  rw [internV_string _ (pkgWitV_spec ok _).1, (pkgWitV_spec ok _).2.2]

/-- A `COMMON-LISP` symbol constant denotes `clVal`. -/
theorem evalTerm_symbol_cl (ρ : Valuation SExpr) (ks : KSymbol)
    (h : ks.pack = bytes "COMMON-LISP") :
    evalTerm (ourStruct (interp imp base)) ρ (Term.symbol ks) =
      clVal imp (nameStr ks.name) := by
  have hck : ("COMMON-LISP" : String) ≠ "KEYWORD" := by decide
  have hne : bytes "COMMON-LISP" ≠ [] := by decide +kernel
  rw [evalTerm_symbol base ok, h]
  simp [witPkg, hne, nameStr_cl, mk, hck]

/-- The value of a list of `COMMON-LISP` symbol constants. -/
theorem evalTerm_symbols_cl (ρ : Valuation SExpr) : ∀ syms : List KSymbol,
    (∀ ks ∈ syms, ks.pack = bytes "COMMON-LISP") →
    syms.map (evalTerm (ourStruct (interp imp base)) ρ ∘ Term.symbol) =
      (syms.map fun s => nameStr s.name).map (clVal imp)
  | [], _ => rfl
  | ks :: syms, h => by
    simp only [List.map_cons, Function.comp]
    rw [evalTerm_symbol_cl base ok ρ ks (h ks List.mem_cons_self)]
    congr 1
    exact evalTerm_symbols_cl ρ syms (fun k hk => h k (List.mem_cons_of_mem _ hk))

end Const

theorem equal_self_ne_nil (v : SExpr) : Logic.equal v v ≠ SExpr.nil := by simp

theorem kestrel_packs : ∀ ks ∈ commonLispSymbolsFromMainLispPackage,
    ks.pack = bytes "COMMON-LISP" := by
  intro ks hks
  simp only [commonLispSymbolsFromMainLispPackage, List.mem_map] at hks
  obtain ⟨n, _, rfl⟩ := hks
  rfl

/-- The Kestrel import names are ASCII as byte strings, so `nameStr` reads
    them as `dec` does. -/
theorem kestrel_names_ascii : ∀ ks ∈ commonLispSymbolsFromMainLispPackage, AsciiB ks.name := by
  intro ks hks
  simp only [commonLispSymbolsFromMainLispPackage, List.mem_map] at hks
  obtain ⟨n, hn, rfl⟩ := hks
  exact asciiB_bytes (List.all_eq_true.1 names_ascii n hn)

theorem importsV_acl2 (imp : List String) :
    importsV imp (strVal (bytes "ACL2")) = importList imp := by
  simp only [importsV, ↓reduceIte]

/-- The value of a term of the shape of `ACL2-PACKAGE`, for ANY list of
    symbols (stated for a variable list so that nothing unfolds the 973-name
    constant). -/
theorem evalTerm_acl2Package_shape {imp : List String} (base : SymPrims) (ok : ImportOK imp)
    (ρ : Valuation SExpr) (syms : List KSymbol)
    (h : ∀ ks ∈ syms, ks.pack = bytes "COMMON-LISP") (ha : ∀ ks ∈ syms, AsciiB ks.name) :
    evalTerm (ourStruct (interp imp base)) ρ
        (callEqual (callPkgImports (.stringAscii "ACL2")) (.list (syms.map .symbol))) =
      Logic.equal (importList imp)
        (SExpr.ofList ((syms.map fun s => dec s.name).map (clVal imp))) := by
  simp only [ksimp, evalTerm_stringAscii, interp_imports, evalTerm_list]
  have e : (syms.map fun s => nameStr s.name) = syms.map fun s => dec s.name :=
    List.map_congr_left fun ks hks => nameStr_ascii (ha ks hks)
  rw [List.map_map, evalTerm_symbols_cl base ok ρ syms h, importsV_acl2, e]

/-- `ACL2-PACKAGE`: the imports of `"ACL2"` are the listed symbols. -/
theorem ax_Acl2Package (base : SymPrims) :
    TermValid (ourStruct (interp kestrelImports base)) axiomAcl2Package := by
  intro ρ
  unfold axiomAcl2Package
  rw [evalTerm_acl2Package_shape base kestrelImportOK ρ _ kestrel_packs kestrel_names_ascii]
  exact equal_self_ne_nil (importList kestrelImports)

/-- All 20 Kestrel symbol/package axioms hold under the reading, whatever
    `base` interprets the other symbols by. -/
theorem symPkgAxioms_interp (base : SymPrims) : SymPkgAxioms (interp kestrelImports base) where
  ax_SymbolPackageNamePkgWitnessName := SymInterp.ax_SymbolPackageNamePkgWitnessName base kestrelImportOK
  ax_SymbolNamePkgWitness := SymInterp.ax_SymbolNamePkgWitness base kestrelImportOK
  ax_StringpSymbolNameAndPackageName := SymInterp.ax_StringpSymbolNameAndPackageName base
  ax_SymbolpInternInPackageOfSymbol := SymInterp.ax_SymbolpInternInPackageOfSymbol base kestrelImportOK
  ax_InternInPackageOfSymbolSymbolName := SymInterp.ax_InternInPackageOfSymbolSymbolName base kestrelImportOK
  ax_SymbolNameInternInPackageOfSymbol := SymInterp.ax_SymbolNameInternInPackageOfSymbol base kestrelImportOK
  ax_LispPackage := SymInterp.ax_LispPackage base
  ax_KeywordPackage := SymInterp.ax_KeywordPackage base
  ax_Acl2Package := ax_Acl2Package base
  ax_Acl2InputChannelPackage := SymInterp.ax_Acl2InputChannelPackage base
  ax_Acl2OutputChannelPackage := SymInterp.ax_Acl2OutputChannelPackage base
  ax_SymbolPackageNameInternInPackageOfSymbol :=
    SymInterp.ax_SymbolPackageNameInternInPackageOfSymbol base kestrelImportOK
  ax_InternInPackageOfSymbolIsIdentity := SymInterp.ax_InternInPackageOfSymbolIsIdentity base kestrelImportOK
  ax_CompletionOfInternInPackageOfSymbol := SymInterp.ax_CompletionOfInternInPackageOfSymbol base
  ax_CompletionOfSymbolName := SymInterp.ax_CompletionOfSymbolName base
  ax_CompletionOfSymbolPackageName := SymInterp.ax_CompletionOfSymbolPackageName base
  ax_CompletionOfPkgImports := SymInterp.ax_CompletionOfPkgImports base
  ax_SymbolListpPkgImports := SymInterp.ax_SymbolListpPkgImports base kestrelImportOK
  ax_NoDuplicatespEqPkgImports := SymInterp.ax_NoDuplicatespEqPkgImports base kestrelImportOK
  ax_SymbolpPkgWitness := SymInterp.ax_SymbolpPkgWitness base kestrelImportOK

/-- The four symbols the Kestrel axioms spell out denote the model's values
    for them. `LIST` and `STRING` need those two names to be imports. -/
theorem symLayer_interp (base : SymPrims) : SymLayer (interp kestrelImports base) where
  t := by
    intro ρ
    rw [symT, evalTerm_symbol_cl base kestrelImportOK ρ _ rfl]
    have e : nameStr (lispSym "T").name = "T" := nameStr_lit "T"
    have m : "T" ∈ kestrelImports := kestrelImportOK.t_mem
    have n : ("T" : String) ≠ "NIL" := by decide
    simp [e, clVal, m, n, symOr_eq (canon_acl2 "T")]
  nil := by
    intro ρ
    rw [symNil, evalTerm_symbol_cl base kestrelImportOK ρ _ rfl]
    have e : nameStr (lispSym "NIL").name = "NIL" := nameStr_lit "NIL"
    simp [e, clVal]
  list := by
    intro ρ
    rw [symList, evalTerm_symbol_cl base kestrelImportOK ρ _ rfl]
    have e : nameStr (lispSym "LIST").name = "LIST" := nameStr_lit "LIST"
    have m : "LIST" ∈ kestrelImports := kestrelImports_eq ▸ names_list
    have n : ("LIST" : String) ≠ "NIL" := by decide
    simp [e, clVal, m, n, symOr_eq (canon_acl2 "LIST")]
  string := by
    intro ρ
    rw [symString, evalTerm_symbol_cl base kestrelImportOK ρ _ rfl]
    have e : nameStr (lispSym "STRING").name = "STRING" := nameStr_lit "STRING"
    have m : "STRING" ∈ kestrelImports := kestrelImports_eq ▸ names_string
    have n : ("STRING" : String) ≠ "NIL" := by decide
    simp [e, clVal, m, n, symOr_eq (canon_acl2 "STRING")]

/-- The reading leaves `BAD-ATOM<=` to `base`. -/
theorem badAtomLeq_interp (imp : List String) (base : SymPrims) [BadAtomLeqInterp base] :
    BadAtomLeqInterp (interp imp base) where
  badAtomLeq := by
    intro a b
    rw [interp_other imp base _ _ (by decide) (by decide) (by decide) (by decide) (by decide)]
    exact BadAtomLeqInterp.badAtomLeq a b

instance (base : SymPrims) : SymPkgAxioms (interp kestrelImports base) := symPkgAxioms_interp base
instance (base : SymPrims) : SymLayer (interp kestrelImports base) := symLayer_interp base
instance (imp : List String) (base : SymPrims) [BadAtomLeqInterp base] :
    BadAtomLeqInterp (interp imp base) := badAtomLeq_interp imp base

/-- The exhibited interpretation: the symbol/package reading over
    `symWitness` (which supplies `BAD-ATOM<=`). -/
noncomputable def symFull : SymPrims := interp kestrelImports symWitness

instance : SymPkgAxioms symFull := symPkgAxioms_interp symWitness
instance : SymLayer symFull := symLayer_interp symWitness
instance : BadAtomLeqInterp symFull := badAtomLeq_interp kestrelImports symWitness

/-- The three hypotheses of `soundness_full` are satisfiable together, over
    the project's unchanged value universe. -/
theorem symPkg_satisfiable :
    ∃ sym : SymPrims, SymLayer sym ∧ BadAtomLeqInterp sym ∧ SymPkgAxioms sym :=
  ⟨symFull, inferInstance, inferInstance, inferInstance⟩

/-! ## 3. The headline: soundness and non-refutation for the full Kestrel logic -/

/-- SOUNDNESS FOR THE FULL KESTREL LOGIC. Every formula the Kestrel logic
    proves — Kestrel's own `Provable`: all 33 formula axioms, all 87 term
    axioms, all 11 rules — from assumptions valid in `ourStruct symFull` is
    valid in `ourStruct symFull`: this project's value universe `SExpr` and
    primitives, with the five symbol/package primitives and `BAD-ATOM<=`
    read as `symFull` reads them. No hypothesis on the interpretation
    remains and no axiom is excluded. -/
theorem soundness_symFull {Φ : Finset KFormula}
    (hΦ : ∀ ψ ∈ Φ, Valid (ourStruct symFull) ψ) {φ : KFormula}
    (h : Provable Φ φ) : Valid (ourStruct symFull) φ :=
  soundness_full symFull hΦ h

/-- The same as an existence statement: there is an interpretation of the
    symbols the model lacks under which the model is a model of the Kestrel
    logic. -/
theorem soundness_exists :
    ∃ sym : SymPrims, ∀ (Φ : Finset KFormula) (φ : KFormula),
      Provable Φ φ → (∀ ψ ∈ Φ, Valid (ourStruct sym) ψ) → Valid (ourStruct sym) φ :=
  ⟨symFull, fun _ _ h hΦ => soundness_full symFull hΦ h⟩

/-- NON-REFUTATION for the full Kestrel logic: a formula that holds in
    `ourStruct symFull` at even one valuation cannot have its negation
    proved by the Kestrel logic. -/
theorem full_holds_not_refutable {φ : KFormula} {ρ : Valuation SExpr}
    (hφ : Holds (ourStruct symFull) ρ φ) : ¬ Provable ∅ (.not φ) :=
  fun h => soundness_full symFull (Φ := ∅) (by simp) h ρ hφ

/-- `full_holds_not_refutable` for a formula valid in `ourStruct symFull`. -/
theorem full_valid_not_refutable {φ : KFormula} (hφ : Valid (ourStruct symFull) φ) :
    ¬ Provable ∅ (.not φ) :=
  full_holds_not_refutable (ρ := fun _ => SExpr.nil) (hφ _)

/-- So the Kestrel logic, as formalised, proves no formula together with its
    negation. -/
theorem provable_consistent (φ : KFormula) : ¬ (Provable ∅ φ ∧ Provable ∅ (.not φ)) :=
  fun ⟨h1, h2⟩ =>
    full_valid_not_refutable (soundness_full symFull (Φ := ∅) (by simp) h1) h2

/-! ### The headline in the evaluator -/

/-- If the Kestrel logic proves `t ≠ NIL` (from no assumptions) and `t` is
    `Evaluable` (calls only 3-argument `IF` and evaluator builtins), then the
    project's evaluator `evalOpt` converges on `t` to a non-`NIL` value, in
    the empty world, in every environment that binds `t`'s variables. No
    interpretation occurs in the statement. -/
theorem provable_evalOpt {t : KTerm} (ht : Evaluable t) (hlv : LegalVars t)
    (h : Provable ∅ (.neq t constNil))
    (env : Env) (henv : ∀ x ∈ termVars t, ∃ v, env.get? (toSym x) = some v) :
    ∃ N, ∀ f ≥ N, ∃ v, evalOpt f World.empty env (toSExpr t) = some v ∧ v ≠ SExpr.nil :=
  full_provable_evalOpt symFull ht hlv h env henv

/-- The same in any world holding ACL2's definitions of the Kestrel-defined
    functions (`HasKestrelDefs w`), for terms that may also call the 15
    functions of `definedSig` (`EvaluableDefs t`): `evalOpt` runs the
    definitions. -/
theorem provable_evalOpt_defs (w : World) [HasKestrelDefs w] {t : KTerm}
    (ht : EvaluableDefs t) (hlv : LegalVars t) (h : Provable ∅ (.neq t constNil))
    (env : Env) (henv : ∀ x ∈ termVars t, ∃ v, env.get? (toSym x) = some v) :
    ∃ N, ∀ f ≥ N, ∃ v, evalOpt f w env (toSExpr t) = some v ∧ v ≠ SExpr.nil :=
  full_provable_evalOpt_defs w symFull ht hlv h env henv

/-- `provable_evalOpt_defs` at the world that holds exactly the 16 captured
    definitions. -/
theorem provable_evalOpt_kestrelWorld {t : KTerm} (ht : EvaluableDefs t) (hlv : LegalVars t)
    (h : Provable ∅ (.neq t constNil))
    (env : Env) (henv : ∀ x ∈ termVars t, ∃ v, env.get? (toSym x) = some v) :
    ∃ N, ∀ f ≥ N, ∃ v, evalOpt f kestrelWorld env (toSExpr t) = some v ∧ v ≠ SExpr.nil :=
  provable_evalOpt_defs kestrelWorld ht hlv h env henv

/-! ## 5. Conservativity: formulas that do not call the primitives -/

/-- The function names whose interpretation involves the symbol/package
    reading: the five primitives, and `MEMBER-SYMBOL-NAME`, which is defined
    from `SYMBOL-NAME`. -/
def symPrimNames : List String :=
  ["SYMBOL-NAME", "SYMBOL-PACKAGE-NAME", "INTERN-IN-PACKAGE-OF-SYMBOL", "PKG-WITNESS",
   "PKG-IMPORTS", "MEMBER-SYMBOL-NAME"]

mutual
  /-- No call in the term is to a function named in `symPrimNames`. Note
      that a quoted symbol constant (`Term.symbol`) IS such a call. -/
  def SymFree : KTerm → Prop
    | .var _ => True
    | .const _ => True
    | .call f args => kname f ∉ symPrimNames ∧ SymFreeAll args
  def SymFreeAll : List KTerm → Prop
    | [] => True
    | t :: ts => SymFree t ∧ SymFreeAll ts
end

/-- `SymFree` for formulas. -/
def FSymFree : KFormula → Prop
  | .eq l r => SymFree l ∧ SymFree r
  | .not φ => FSymFree φ
  | .or φ ψ => FSymFree φ ∧ FSymFree ψ

theorem defFn_congr (s1 s2 : SymPrims) (name : String) (args : List SExpr)
    (h : name ≠ "MEMBER-SYMBOL-NAME") : defFn s1 name args = defFn s2 name args := by
  unfold defFn
  split <;> first | rfl | (exfalso; exact h rfl)

/-- Off the six names, the structure does not see the reading. -/
theorem ourFn_interp (imp : List String) (base : SymPrims) (f : KSymbol) (args : List SExpr)
    (h : kname f ∉ symPrimNames) : ourFn (interp imp base) f args = ourFn base f args := by
  simp only [symPrimNames, List.mem_cons, List.not_mem_nil, or_false, not_or] at h
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  have e : interp imp base f args = base f args := interp_other imp base f args h1 h2 h3 h4 h5
  unfold ourFn
  rw [defFn_congr (interp imp base) base _ _ h6, e]

mutual
  theorem evalTerm_symFree (imp : List String) (base : SymPrims) (ρ : Valuation SExpr) :
      ∀ t : KTerm, SymFree t →
        evalTerm (ourStruct (interp imp base)) ρ t = evalTerm (ourStruct base) ρ t
    | .var _, _ => by simp only [evalTerm]
    | .const _, _ => by simp only [evalTerm]; rfl
    | .call f args, h => by
      simp only [SymFree] at h
      simp only [evalTerm]
      rw [evalTerms_symFree imp base ρ args h.2]
      exact ourFn_interp imp base f _ h.1
  theorem evalTerms_symFree (imp : List String) (base : SymPrims) (ρ : Valuation SExpr) :
      ∀ ts : List KTerm, SymFreeAll ts →
        evalTerms (ourStruct (interp imp base)) ρ ts = evalTerms (ourStruct base) ρ ts
    | [], _ => by simp only [evalTerms]
    | t :: ts, h => by
      simp only [SymFreeAll] at h
      simp only [evalTerms]
      rw [evalTerm_symFree imp base ρ t h.1, evalTerms_symFree imp base ρ ts h.2]
end

/-- The truth of a formula that calls none of the six does not depend on
    the symbol/package reading. -/
theorem holds_interp_symFree (imp : List String) (base : SymPrims) (ρ : Valuation SExpr) :
    ∀ φ : KFormula, FSymFree φ →
      (Holds (ourStruct (interp imp base)) ρ φ ↔ Holds (ourStruct base) ρ φ)
  | .eq l r, h => by
    simp only [FSymFree] at h
    simp only [Holds, evalTerm_symFree imp base ρ l h.1, evalTerm_symFree imp base ρ r h.2]
  | .not φ, h => by
    simp only [FSymFree] at h
    simp only [Holds, holds_interp_symFree imp base ρ φ h]
  | .or φ ψ, h => by
    simp only [FSymFree] at h
    simp only [Holds, holds_interp_symFree imp base ρ φ h.1, holds_interp_symFree imp base ρ ψ h.2]

/-- CONSERVATIVITY. A formula that calls none of the six, and holds in the
    model at even one valuation — under ANY interpretation `base` of the
    symbols the model lacks that reads `BAD-ATOM<=` as
    `BadAtomLeqInterp` says — cannot be refuted in the Kestrel logic: the
    20 symbol/package axioms add no refutation of it. -/
theorem symFree_not_refutable (base : SymPrims) [BadAtomLeqInterp base] {φ : KFormula}
    (hf : FSymFree φ) {ρ : Valuation SExpr} (hφ : Holds (ourStruct base) ρ φ) :
    ¬ Provable ∅ (.not φ) :=
  fun h => soundness_full (interp kestrelImports base) (Φ := ∅) (by simp) h ρ
    ((holds_interp_symFree kestrelImports base ρ φ hf).2 hφ)

/-- The same for a formula with quoted constants: `ψ.subst σ`, where `ψ`
    calls none of the six and `σ` puts terms (for instance `Term.symbol`
    constants) for some of its variables. It is enough that `ψ` holds in the
    model with those variables valued at what the terms denote under the
    reading; `symbol_const_reader` below says what a symbol constant denotes. -/
theorem symFree_subst_not_refutable (base : SymPrims) [BadAtomLeqInterp base]
    {ψ : KFormula} (hf : FSymFree ψ) (σ : KSubst) {ρ : Valuation SExpr}
    (hψ : Holds (ourStruct base) (substVal (ourStruct (interp kestrelImports base)) ρ σ) ψ) :
    ¬ Provable ∅ (.not (ψ.subst σ)) := by
  intro h
  have hn := soundness_full (interp kestrelImports base) (Φ := ∅) (by simp) h ρ
  apply hn
  rw [holds_subst]
  exact (holds_interp_symFree kestrelImports base _ ψ hf).2 hψ

/-! ## 6. Which value a quoted symbol constant denotes -/

/-- The value the project's reader produced, until 2026-12-11, for the
    package-qualified token `p::n`, `p` and `n` already upcased and
    non-empty: a transcription of the package-qualified branch of
    `ACL2Lean/Parser.lean` as it then stood (the reader is a `partial def`,
    so it cannot be reasoned about directly).

    Since 2026-12-11 the reader accepts only the prefix `acl2::` and refuses
    every other one (docs/BUGS.md BUG-035), so it produces `readerSym p n`
    only for `p = "ACL2"`: a bare token `n` and `acl2::n` both read as
    `readerSym "ACL2" n`. For any other `p`, `readerSym p n` is a value that
    can be built directly but that the reader no longer yields. The
    `#guard`s below compare the two on samples. -/
def readerSym (p n : String) : SExpr :=
  if (p = "COMMON-LISP" ∨ p = "ACL2") ∧ n = "NIL" then .nil
  else if (p = "COMMON-LISP" ∨ p = "ACL2") ∧ n = "T" then SExpr.t
  else if p = "KEYWORD" then .atom (.keyword n)
  else symOr p n

/-- Does the reader, on `src`, produce exactly the one value `v`? -/
def readsAs (src : String) (v : SExpr) : Bool :=
  match ACL2.Parse.parseAll src with
  | .ok [x] => x == v
  | _ => false

#guard readsAs "car" (readerSym "ACL2" "CAR")
#guard readsAs "acl2::car" (readerSym "ACL2" "CAR")
#guard readsAs "nil" (readerSym "ACL2" "NIL")
#guard readsAs "acl2::nil" (readerSym "ACL2" "NIL")
#guard readsAs "t" (readerSym "ACL2" "T")
#guard readsAs "acl2::t" (readerSym "ACL2" "T")
#guard readsAs ":foo" (readerSym "KEYWORD" "FOO")
#guard readsAs "foo" (readerSym "ACL2" "FOO")

/-- Does the reader reject `src`? -/
def readFails (src : String) : Bool :=
  match ACL2.Parse.parseAll src with
  | .error _ => true
  | .ok _ => false

-- every package prefix other than `acl2::` is rejected, not read; in
-- particular the reader yields no `COMMON-LISP::` spelling of any name,
-- imported (`car`) or not (`foo`)
#guard readFails "common-lisp::car"
#guard readFails "common-lisp::foo"
#guard readFails "common-lisp::nil"
#guard readFails "common-lisp::t"
#guard readFails "common-lisp:car"
#guard readFails "keyword::foo"
#guard readFails "my-pkg::foo"
#guard readFails "j::foo"
#guard readFails "::foo"
-- so is an escaped package prefix
#guard readFails "|j|::foo"
#guard readFails "j|j|::foo"
#guard readFails "|COMMON-LISP|::car"

/-- Upcasing never yields `junkChar`. -/
theorem toUpper_ne_junk (c : Char) : c.toUpper ≠ junkChar := by
  unfold Char.toUpper junkChar
  split
  · rename_i h
    intro e
    have hv := congrArg (fun c : Char => c.val.toNat) e
    simp only [UInt32.toNat_add] at hv
    have h1 := UInt32.le_iff_toNat_le.1 h.1
    have h2 := UInt32.le_iff_toNat_le.1 h.2
    have k : ('A'.val - 'a'.val).toNat = 4294967264 := by decide
    have ka : 'a'.val.toNat = 97 := by decide
    have kz : 'z'.val.toNat = 122 := by decide
    have kj : 'j'.val.toNat = 106 := by decide
    rw [k, kj] at hv
    omega
  · rename_i h
    rintro rfl
    exact h (by decide)

/-- An upcased string is never a non-empty string of `junkChar`s: the reader,
    which upcases package prefixes, cannot produce a chain package. -/
theorem upcased_not_chain (p : String) (h : p.map Char.toUpper ≠ "") :
    isChain (p.map Char.toUpper) = false := by
  by_contra hc
  have hc : isChain (p.map Char.toUpper) = true := by simpa using hc
  have hl : (p.map Char.toUpper).toList ≠ [] := by
    intro hl
    apply h
    rw [← String.ofList_toList (s := p.map Char.toUpper), hl]
  rw [String.toList_map] at hl
  obtain ⟨c, cs, hcs⟩ := List.exists_cons_of_ne_nil (fun e => hl (by rw [e]; rfl) : p.toList ≠ [])
  rw [isChain, String.toList_map, hcs] at hc
  simp only [List.map_cons, List.all_cons, Bool.and_eq_true, beq_iff_eq] at hc
  exact toUpper_ne_junk c hc.1

section Reader

variable {imp : List String} (ok : ImportOK imp)
include ok

/-- Off the two exceptions — the chain packages and a `COMMON-LISP` prefix
    on an imported name — the value labelled `(p, n)` is the value the
    reader produces for `p::n`. -/
theorem mk_eq_readerSym {p n : String} (h1 : p ≠ "") (h2 : isChain p = false)
    (h3 : ¬ (p = "COMMON-LISP" ∧ n ∈ imp ∧ n ≠ "NIL" ∧ n ≠ "T")) :
    mk imp p n = readerSym p n := by
  have hck : ("COMMON-LISP" : String) ≠ "KEYWORD" := by decide
  have hak : ("ACL2" : String) ≠ "KEYWORD" := by decide
  have hca : ("COMMON-LISP" : String) ≠ "ACL2" := by decide
  have hTN : ("T" : String) ≠ "NIL" := by decide
  by_cases hk : p = "KEYWORD"
  · subst hk
    simp [mk, readerSym, hck.symm, hak.symm]
  by_cases hc : p = "COMMON-LISP"
  · subst hc
    by_cases hn : n = "NIL"
    · subst hn; simp [mk, readerSym, hck, clVal]
    by_cases ht : n = "T"
    · subst ht; simp [mk, readerSym, hck, clVal, hTN, ok.t_mem, symOr_eq (canon_acl2 "T")]
    have hm : n ∉ imp := fun hm => h3 ⟨rfl, hm, hn, ht⟩
    simp [mk, readerSym, hck, clVal, hn, ht, hm]
  by_cases ha : p = "ACL2"
  · subst ha
    by_cases hn : n = "NIL"
    · subst hn; simp [mk, readerSym, hak, clVal, ok.nil_mem]
    by_cases ht : n = "T"
    · subst ht; simp [mk, readerSym, hak, clVal, hTN, ok.t_mem, symOr_eq (canon_acl2 "T")]
    by_cases hm : n ∈ imp
    · simp [mk, readerSym, hak, clVal, hn, ht, hm]
    · simp [mk, readerSym, hak, hca.symm, hn, ht, hm]
  simp [mk, readerSym, hk, hc, ha, h2]

/-- So the reader's value for `p::n` has name `n` and package name `p` —
    or `"COMMON-LISP"` when `p` is `"ACL2"` and `n` is imported. -/
theorem readerSym_label {p n : String} (h1 : p ≠ "") (h2 : isChain p = false)
    (h3 : ¬ (p = "COMMON-LISP" ∧ n ∈ imp ∧ n ≠ "NIL" ∧ n ≠ "T")) :
    isSym (readerSym p n) = true ∧ nameOf (readerSym p n) = n ∧
      pkgOf imp (readerSym p n) = if p = "ACL2" ∧ n ∈ imp then "COMMON-LISP" else p := by
  rw [← mk_eq_readerSym ok h1 h2 h3]
  exact mk_spec ok h1 n

/-- NATURAL ON READER-PRODUCED VALUES. The quoted constant for the symbol
    with package `p` and name `n` denotes the value the reader produces for
    `p::n`, except when `p` is a string of `j`s or `p` is `"COMMON-LISP"`
    and `n` is an imported name other than `NIL`/`T`. -/
theorem symbol_const_reader (base : SymPrims) (ρ : Valuation SExpr) (ks : KSymbol)
    (h1 : nameStr ks.pack ≠ "") (h2 : isChain (nameStr ks.pack) = false)
    (h3 : ¬ (nameStr ks.pack = "COMMON-LISP" ∧ nameStr ks.name ∈ imp ∧ nameStr ks.name ≠ "NIL" ∧
      nameStr ks.name ≠ "T")) :
    evalTerm (ourStruct (interp imp base)) ρ (Term.symbol ks) =
      readerSym (nameStr ks.pack) (nameStr ks.name) := by
  have h0 : ks.pack ≠ [] := fun e => h1 (nameStr_eq_empty.2 e)
  rw [evalTerm_symbol base ok, ← mk_eq_readerSym ok h1 h2 h3]
  simp [witPkg, h0]

/-- `symbol_const_reader` as it was stated before string values became byte
    lists, for a constant whose package and name are ASCII: there `nameStr`
    is the code-point reading `dec`. -/
theorem symbol_const_reader_ascii (base : SymPrims) (ρ : Valuation SExpr) (ks : KSymbol)
    (ap : AsciiB ks.pack) (an : AsciiB ks.name)
    (h1 : dec ks.pack ≠ "") (h2 : isChain (dec ks.pack) = false)
    (h3 : ¬ (dec ks.pack = "COMMON-LISP" ∧ dec ks.name ∈ imp ∧ dec ks.name ≠ "NIL" ∧
      dec ks.name ≠ "T")) :
    evalTerm (ourStruct (interp imp base)) ρ (Term.symbol ks) =
      readerSym (dec ks.pack) (dec ks.name) := by
  have h := symbol_const_reader ok base ρ ks
  rw [nameStr_ascii ap, nameStr_ascii an] at h
  exact h h1 h2 h3

/-- The same for every spelling the reader can produce: a package prefix is
    upcased and non-empty, so it is not a chain package, and the ONLY
    exception left is a `COMMON-LISP` prefix on an imported name. -/
theorem symbol_const_reader_upcased (base : SymPrims) (ρ : Valuation SExpr) (ks : KSymbol)
    (pkg : String) (hp : nameStr ks.pack = pkg.map Char.toUpper) (h1 : pkg.map Char.toUpper ≠ "")
    (h3 : ¬ (nameStr ks.pack = "COMMON-LISP" ∧ nameStr ks.name ∈ imp ∧ nameStr ks.name ≠ "NIL" ∧
      nameStr ks.name ≠ "T")) :
    evalTerm (ourStruct (interp imp base)) ρ (Term.symbol ks) =
      readerSym (nameStr ks.pack) (nameStr ks.name) :=
  symbol_const_reader ok base ρ ks (hp ▸ h1) (hp ▸ upcased_not_chain pkg h1) h3

/-- For an `ACL2`-package constant — what a bare token is — this holds for
    EVERY name and every import list: it does not depend on which names are
    imports. -/
theorem symbol_const_acl2 (base : SymPrims) (ρ : Valuation SExpr) (ks : KSymbol)
    (h : nameStr ks.pack = "ACL2") :
    evalTerm (ourStruct (interp imp base)) ρ (Term.symbol ks) =
      readerSym "ACL2" (nameStr ks.name) := by
  have := symbol_const_reader ok base ρ ks (by rw [h]; decide) (by rw [h]; decide)
    (by rw [h]; rintro ⟨e, _⟩; exact absurd e (by decide))
  rwa [h] at this

omit ok in
/-- The reader's value for a bare token other than `NIL`: the `ACL2`-field
    symbol of that name. -/
theorem readerSym_acl2 {n : String} (h : n ≠ "NIL") :
    readerSym "ACL2" n = .atom (.symbol { name := n }) := by
  by_cases ht : n = "T"
  · subst ht; rfl
  · simp [readerSym, h, ht, symOr_eq (canon_acl2 n)]

/-- WHERE IT FAILS. The constant `COMMON-LISP::n`, `n` imported and not
    `NIL`/`T`, denotes the `ACL2`-field value (what the reader produces for
    bare `n`), which is NOT what the reader produces for the explicit
    spelling `common-lisp::n`. -/
theorem symbol_const_cl_imported (base : SymPrims) (ρ : Valuation SExpr) (ks : KSymbol)
    (hp : nameStr ks.pack = "COMMON-LISP") (hm : nameStr ks.name ∈ imp) (hn : nameStr ks.name ≠ "NIL")
    (ht : nameStr ks.name ≠ "T") :
    evalTerm (ourStruct (interp imp base)) ρ (Term.symbol ks) =
        .atom (.symbol { name := nameStr ks.name }) ∧
      evalTerm (ourStruct (interp imp base)) ρ (Term.symbol ks) ≠
        readerSym "COMMON-LISP" (nameStr ks.name) := by
  have hck : ("COMMON-LISP" : String) ≠ "KEYWORD" := by decide
  have hce : ("COMMON-LISP" : String) ≠ "" := by decide
  have e : evalTerm (ourStruct (interp imp base)) ρ (Term.symbol ks) =
      .atom (.symbol { name := nameStr ks.name }) := by
    have h0 : ks.pack ≠ [] := fun e => hce (hp ▸ nameStr_eq_empty.2 e)
    rw [evalTerm_symbol base ok]
    simp [witPkg, h0, hp, mk, hck, clVal, hn, hm, symOr_eq (canon_acl2 _)]
  refine ⟨e, ?_⟩
  rw [e]
  simp only [readerSym, hn, ht, hck, and_false, ite_false, symOr_eq (canon_cl hn ht)]
  intro h
  have hpk : ("ACL2" : String) = "COMMON-LISP" :=
    congrArg Symbol.package (SExpr.atom.inj h |> Atom.symbol.inj)
  exact absurd hpk (by decide)

end Reader

/-- The `symFull` instance of `symbol_const_reader`, at the Kestrel import
    list. -/
theorem symFull_symbol_const (ρ : Valuation SExpr) (ks : KSymbol)
    (h1 : nameStr ks.pack ≠ "") (h2 : isChain (nameStr ks.pack) = false)
    (h3 : ¬ (nameStr ks.pack = "COMMON-LISP" ∧ nameStr ks.name ∈ commonLispSymbolNames ∧
      nameStr ks.name ≠ "NIL" ∧ nameStr ks.name ≠ "T")) :
    evalTerm (ourStruct symFull) ρ (Term.symbol ks) = readerSym (nameStr ks.pack) (nameStr ks.name) :=
  symbol_const_reader kestrelImportOK symWitness ρ ks h1 h2 (kestrelImports_eq ▸ h3)

/-! ## 7. Why some values must be relabelled, under every interpretation -/

theorem sem_completionSymbolPackageName
    (sym : SymPrims) (h : TermValid (ourStruct sym) axiomCompletionOfSymbolPackageName)
    (x : SExpr) (hx : Logic.symbolp x = SExpr.nil) : symPkg sym x = strVal [] := by
  have a := h (fun _ => x)
  simp only [axiomCompletionOfSymbolPackageName, ksimp, evalTerm_stringAscii, bytes_empty,
    hx] at a
  simpa using a

theorem sem_completionIntern
    (sym : SymPrims) (h : TermValid (ourStruct sym) axiomCompletionOfInternInPackageOfSymbol)
    (x y : SExpr) (hy : Logic.symbolp y = SExpr.nil) : internIn sym x y = SExpr.nil := by
  have a := h (val2 x y)
  simp only [axiomCompletionOfInternInPackageOfSymbol, ksimp, val2_X, val2_Y, hy] at a
  generalize Logic.stringp x = s at a
  scases s <;> simpa using a

/-- In every interpretation satisfying the axioms, `NIL` has package name
    `"COMMON-LISP"`. -/
theorem nil_package_forced (sym : SymPrims) [SymLayer sym] [SymPkgAxioms sym] :
    symPkg sym SExpr.nil = strLit "COMMON-LISP" := by
  have l := SymLayer.nil (sym := sym) (fun _ => SExpr.nil)
  rw [symNil, Term.symbol] at l
  simp only [ksimp, evalTerm_string] at l
  have e1 : (lispSym "NIL").name = "NIL".toList.map Char.toUInt8 := rfl
  have e2 : (lispSym "NIL").pack = "COMMON-LISP".toList.map Char.toUInt8 := rfl
  rw [e1, e2] at l
  have hw := sem_symbolpPkgWitness sym SymPkgAxioms.ax_SymbolpPkgWitness (strLit "COMMON-LISP")
  have hpw := sem_pkgWitnessCommonLisp sym SymPkgAxioms.ax_SymbolPackageNamePkgWitnessName
  have := sem_symbolPackageNameIntern sym
    SymPkgAxioms.ax_SymbolPackageNameInternInPackageOfSymbol (strLit "NIL") _ (by simp) hw
    (by rw [hpw, sem_lispPackage sym SymPkgAxioms.ax_LispPackage]; rfl)
  rw [show internIn sym (strLit "NIL") (pkgWitness sym (strLit "COMMON-LISP")) = SExpr.nil
    from l, hpw] at this
  exact this

/-- In every interpretation satisfying the axioms, NO symbol has package
    name `""`. So the values whose package field is `""` cannot be read
    literally by any interpretation: like the second spelling of an imported
    symbol (`commonLisp_LIST_relabelled`) they have to be relabelled, or
    never produced. -/
theorem no_empty_package (sym : SymPrims) [SymLayer sym] [SymPkgAxioms sym] (x : SExpr)
    (hx : Logic.symbolp x ≠ SExpr.nil) : symPkg sym x ≠ strVal [] := by
  intro hp
  have h0 : Logic.symbolp (intVal 0) = SExpr.nil := rfl
  have hy := sem_completionSymbolPackageName sym SymPkgAxioms.ax_CompletionOfSymbolPackageName
    (intVal 0) h0
  have h1 := sem_internSymbolName sym SymPkgAxioms.ax_InternInPackageOfSymbolSymbolName x
    (intVal 0) hx (hp.trans hy.symm)
  rw [sem_completionIntern sym SymPkgAxioms.ax_CompletionOfInternInPackageOfSymbol _ _ h0] at h1
  rw [← h1, nil_package_forced sym] at hp
  exact absurd hp (by decide)

end ACL2.Soundness
