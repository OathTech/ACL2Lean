import Soundness.Axioms

/-!
# What the Kestrel symbol/package axioms force on an interpretation

Our model has no `SYMBOL-NAME`, `SYMBOL-PACKAGE-NAME`,
`INTERN-IN-PACKAGE-OF-SYMBOL`, `PKG-WITNESS` or `PKG-IMPORTS`; in
`ourStruct sym` they are whatever `sym` says. This file does NOT choose an
interpretation. It proves what every interpretation satisfying the relevant
Kestrel axioms must look like on this project's value universe, as evidence
for the decision about the symbol/package model:

* `symbol_unique` — (name, package name) identifies a symbol value;
* `two_spellings_not_one_symbol` — hence the two distinct values our
  universe has for an imported COMMON-LISP symbol (`ACL2::CAR` and
  `COMMON-LISP::CAR`, docs/BUGS.md BUG-013) cannot both be read as the same
  ACL2 symbol;
* `list_symbol_forced` — the value the model uses for the symbol `LIST`
  (package field `"ACL2"`) must have package name `"COMMON-LISP"`;
* `literal_reading_refuted` — so reading a symbol value's `package` field as
  its `SYMBOL-PACKAGE-NAME` is impossible;
* `commonLisp_LIST_relabelled` — and the value `COMMON-LISP::LIST`, which the
  universe also contains, must be given some OTHER (name, package name) than
  `("LIST", "COMMON-LISP")`: an interpretation has to relabel it.

Each theorem lists exactly the axioms it uses as hypotheses.
-/

namespace ACL2.Soundness

open ACL2.Logic

variable (sym : SymPrims)

/-- `SYMBOL-NAME` as `sym` interprets it. -/
abbrev symName (x : SExpr) : SExpr := sym (lispSym "SYMBOL-NAME") [x]
/-- `SYMBOL-PACKAGE-NAME` as `sym` interprets it. -/
abbrev symPkg (x : SExpr) : SExpr := sym (acl2Sym "SYMBOL-PACKAGE-NAME") [x]
/-- `INTERN-IN-PACKAGE-OF-SYMBOL` as `sym` interprets it. -/
abbrev internIn (x y : SExpr) : SExpr := sym (acl2Sym "INTERN-IN-PACKAGE-OF-SYMBOL") [x, y]
/-- `PKG-WITNESS` as `sym` interprets it. -/
abbrev pkgWitness (x : SExpr) : SExpr := sym (acl2Sym "PKG-WITNESS") [x]
/-- `PKG-IMPORTS` as `sym` interprets it. -/
abbrev pkgImports (x : SExpr) : SExpr := sym (acl2Sym "PKG-IMPORTS") [x]

/-- The valuation sending `X` to `x` and every other variable to `y`. -/
def val2 (x y : SExpr) : Valuation SExpr := fun s => if s = acl2Sym "X" then x else y

theorem val2_X (x y : SExpr) : val2 x y (acl2Sym "X") = x := by simp [val2]
theorem val2_Y (x y : SExpr) : val2 x y (acl2Sym "Y") = y := by
  have h : acl2Sym "Y" ≠ acl2Sym "X" := by decide
  simp [val2, h]

/-! ## The axioms, read in the structure -/

theorem sem_internSymbolName
    (h : TermValid (ourStruct sym) axiomInternInPackageOfSymbolSymbolName) (x y : SExpr)
    (hx : Logic.symbolp x ≠ SExpr.nil) (hp : symPkg sym x = symPkg sym y) :
    internIn sym (symName sym x) y = x := by
  have a := h (val2 x y)
  simp only [axiomInternInPackageOfSymbolSymbolName, ksimp, val2_X, val2_Y] at a
  simp only [ne_eq, implies_eq_nil, if_eq_nil, equal_eq_nil] at a
  by_contra hc
  exact a ⟨by tauto, hc⟩

theorem sem_symbolNameIntern
    (h : TermValid (ourStruct sym) axiomSymbolNameInternInPackageOfSymbol) (x y : SExpr)
    (hx : Logic.stringp x ≠ SExpr.nil) (hy : Logic.symbolp y ≠ SExpr.nil) :
    symName sym (internIn sym x y) = x := by
  have a := h (val2 x y)
  simp only [axiomSymbolNameInternInPackageOfSymbol, ksimp, val2_X, val2_Y] at a
  simp only [ne_eq, implies_eq_nil, if_eq_nil, equal_eq_nil] at a
  by_contra hc
  exact a ⟨by tauto, hc⟩

theorem sem_symbolPackageNameIntern
    (h : TermValid (ourStruct sym) axiomSymbolPackageNameInternInPackageOfSymbol) (x y : SExpr)
    (hx : Logic.stringp x ≠ SExpr.nil) (hy : Logic.symbolp y ≠ SExpr.nil)
    (hm : Ext.memberSymbolName sym x (pkgImports sym (symPkg sym y)) = SExpr.nil) :
    symPkg sym (internIn sym x y) = symPkg sym y := by
  have a := h (val2 x y)
  simp only [axiomSymbolPackageNameInternInPackageOfSymbol, ksimp, val2_X, val2_Y] at a
  simp only [ne_eq, implies_eq_nil, if_eq_nil, equal_eq_nil, not_eq_nil] at a
  by_contra hc
  exact a ⟨by tauto, hc⟩

theorem sem_symbolpPkgWitness (h : TermValid (ourStruct sym) axiomSymbolpPkgWitness)
    (x : SExpr) : Logic.symbolp (pkgWitness sym x) ≠ SExpr.nil := by
  have a := h (fun _ => x)
  simpa only [axiomSymbolpPkgWitness, ksimp] using a

theorem str_commonLisp :
    String.ofList (("COMMON-LISP".toList.map Char.toUInt8).map fun c => Char.ofNat c.toNat) =
      "COMMON-LISP" := by decide

theorem sem_lispPackage (h : TermValid (ourStruct sym) axiomLispPackage) :
    pkgImports sym (strVal "COMMON-LISP") = SExpr.nil := by
  have a := h (fun _ => SExpr.nil)
  simp only [axiomLispPackage, ksimp, Term.stringAscii, evalTerm_string, str_commonLisp] at a
  simp only [ne_eq, equal_eq_nil, not_not] at a
  exact a

theorem sem_pkgWitnessCommonLisp
    (h : TermValid (ourStruct sym) axiomSymbolPackageNamePkgWitnessName) :
    symPkg sym (pkgWitness sym (strVal "COMMON-LISP")) = strVal "COMMON-LISP" := by
  have a := h (fun _ => strVal "COMMON-LISP")
  simp only [axiomSymbolPackageNamePkgWitnessName, ksimp, Term.stringAscii, evalTerm_string] at a
  have e : String.ofList ((("".toList.map Char.toUInt8)).map fun c => Char.ofNat c.toNat) = "" := by
    decide
  have hne : strVal "COMMON-LISP" ≠ strVal "" := by decide
  simp only [e, ne_eq, equal_eq_nil, not_not] at a
  refine a.trans ?_
  simp [hne]

/-! ## Consequences -/

/-- (name, package name) identifies a symbol value, in any interpretation
    satisfying `INTERN-IN-PACKAGE-OF-SYMBOL-SYMBOL-NAME`. -/
theorem symbol_unique
    (h : TermValid (ourStruct sym) axiomInternInPackageOfSymbolSymbolName) {x x' : SExpr}
    (hx : Logic.symbolp x ≠ SExpr.nil) (hx' : Logic.symbolp x' ≠ SExpr.nil)
    (hn : symName sym x = symName sym x') (hp : symPkg sym x = symPkg sym x') : x = x' := by
  have h1 := sem_internSymbolName sym h x x' hx hp
  have h2 := sem_internSymbolName sym h x' x' hx' rfl
  rw [hn] at h1
  exact h1.symm.trans h2

/-- Our universe has two distinct values spelling a COMMON-LISP symbol with
    name `n`: package field `"ACL2"` (what the reader produces, e.g. for
    `CAR`) and package field `"COMMON-LISP"`. No interpretation satisfying
    the axiom reads both as the same (name, package name). -/
theorem two_spellings_not_one_symbol
    (h : TermValid (ourStruct sym) axiomInternInPackageOfSymbolSymbolName)
    (n : String) (hn : canonSym "COMMON-LISP" n = true) :
    ¬ (symName sym (.atom (.symbol { name := n })) =
          symName sym (.atom (.symbol { package := "COMMON-LISP", name := n, canon := hn })) ∧
        symPkg sym (.atom (.symbol { name := n })) =
          symPkg sym (.atom (.symbol { package := "COMMON-LISP", name := n, canon := hn }))) := by
  rintro ⟨h1, h2⟩
  have := symbol_unique sym h (x := .atom (.symbol { name := n }))
    (x' := .atom (.symbol { package := "COMMON-LISP", name := n, canon := hn }))
    (by simp) (by simp) h1 h2
  have hp : ("ACL2" : String) = "COMMON-LISP" := by
    injection this with this; injection this with this; injection this
  exact absurd hp (by decide)

/-- The instance at `CAR`, the example in docs/BUGS.md BUG-013. -/
theorem acl2_CAR_and_commonLisp_CAR
    (h : TermValid (ourStruct sym) axiomInternInPackageOfSymbolSymbolName) :
    ¬ (symName sym (.atom (.symbol { name := "CAR" })) =
          symName sym (.atom (.symbol { package := "COMMON-LISP", name := "CAR" })) ∧
        symPkg sym (.atom (.symbol { name := "CAR" })) =
          symPkg sym (.atom (.symbol { package := "COMMON-LISP", name := "CAR" }))) :=
  two_spellings_not_one_symbol sym h "CAR" (by decide)

/-- The value the model uses for the symbol `LIST` (`symListVal`, package
    field `"ACL2"`; `coerce` tests for exactly this value) is forced to have
    name `"LIST"` and package name `"COMMON-LISP"`. -/
theorem list_symbol_forced [SymLayer sym]
    (h1 : TermValid (ourStruct sym) axiomSymbolPackageNamePkgWitnessName)
    (h2 : TermValid (ourStruct sym) axiomSymbolpPkgWitness)
    (h3 : TermValid (ourStruct sym) axiomLispPackage)
    (h4 : TermValid (ourStruct sym) axiomSymbolPackageNameInternInPackageOfSymbol)
    (h6 : TermValid (ourStruct sym) axiomSymbolNameInternInPackageOfSymbol) :
    symName sym symListVal = strVal "LIST" ∧ symPkg sym symListVal = strVal "COMMON-LISP" := by
  have l := SymLayer.list (sym := sym) (fun _ => SExpr.nil)
  simp only [symList, Term.symbol, ksimp, evalTerm_string] at l
  have e1 : String.ofList ((lispSym "LIST").name.map fun c => Char.ofNat c.toNat) = "LIST" := by
    decide
  have e2 : String.ofList ((lispSym "LIST").pack.map fun c => Char.ofNat c.toNat) =
      "COMMON-LISP" := by decide
  rw [e1, e2] at l
  have hw := sem_symbolpPkgWitness sym h2 (strVal "COMMON-LISP")
  have hpw := sem_pkgWitnessCommonLisp sym h1
  have hs : Logic.stringp (strVal "LIST") ≠ SExpr.nil := by simp
  constructor
  · have := sem_symbolNameIntern sym h6 (strVal "LIST") _ hs hw
    rwa [show internIn sym (strVal "LIST") (pkgWitness sym (strVal "COMMON-LISP")) = symListVal
      from l] at this
  · have := sem_symbolPackageNameIntern sym h4 (strVal "LIST") _ hs hw
      (by rw [hpw, sem_lispPackage sym h3]; rfl)
    rw [show internIn sym (strVal "LIST") (pkgWitness sym (strVal "COMMON-LISP")) = symListVal
      from l, hpw] at this
    exact this

/-- The literal reading of a symbol value: its `name` field is its
    `SYMBOL-NAME` and its `package` field is its `SYMBOL-PACKAGE-NAME`. -/
def LiteralSymbols : Prop :=
  ∀ s : Symbol, symName sym (.atom (.symbol s)) = strVal s.name ∧
    symPkg sym (.atom (.symbol s)) = strVal s.package

/-- No interpretation satisfying these five axioms reads symbol values
    literally: the model's `LIST` has package field `"ACL2"` but must have
    package name `"COMMON-LISP"`. -/
theorem literal_reading_refuted [SymLayer sym]
    (h1 : TermValid (ourStruct sym) axiomSymbolPackageNamePkgWitnessName)
    (h2 : TermValid (ourStruct sym) axiomSymbolpPkgWitness)
    (h3 : TermValid (ourStruct sym) axiomLispPackage)
    (h4 : TermValid (ourStruct sym) axiomSymbolPackageNameInternInPackageOfSymbol)
    (h6 : TermValid (ourStruct sym) axiomSymbolNameInternInPackageOfSymbol) :
    ¬ LiteralSymbols sym := by
  intro hlit
  have hf := (list_symbol_forced sym h1 h2 h3 h4 h6).2
  have hl := (hlit { name := "LIST" }).2
  rw [hf] at hl
  exact absurd hl (by decide)

/-- The value `COMMON-LISP::LIST`, which our universe contains alongside the
    model's `LIST`, cannot be the ACL2 symbol `COMMON-LISP::LIST` in any
    interpretation satisfying these six axioms: it has to be relabelled. -/
theorem commonLisp_LIST_relabelled [SymLayer sym]
    (h1 : TermValid (ourStruct sym) axiomSymbolPackageNamePkgWitnessName)
    (h2 : TermValid (ourStruct sym) axiomSymbolpPkgWitness)
    (h3 : TermValid (ourStruct sym) axiomLispPackage)
    (h4 : TermValid (ourStruct sym) axiomSymbolPackageNameInternInPackageOfSymbol)
    (h5 : TermValid (ourStruct sym) axiomInternInPackageOfSymbolSymbolName)
    (h6 : TermValid (ourStruct sym) axiomSymbolNameInternInPackageOfSymbol) :
    ¬ (symName sym (.atom (.symbol { package := "COMMON-LISP", name := "LIST" })) = strVal "LIST" ∧
        symPkg sym (.atom (.symbol { package := "COMMON-LISP", name := "LIST" })) =
          strVal "COMMON-LISP") := by
  rintro ⟨hn, hp⟩
  obtain ⟨fn, fp⟩ := list_symbol_forced sym h1 h2 h3 h4 h6
  have := symbol_unique sym h5 (x := symListVal)
    (x' := .atom (.symbol { package := "COMMON-LISP", name := "LIST" }))
    (by simp) (by simp) (fn.trans hn.symm) (fp.trans hp.symm)
  exact absurd this (by decide)

/-- The same three facts for any `sym` meeting the headline theorem's
    assumptions. -/
theorem symPkgAxioms_force [SymLayer sym] [SymPkgAxioms sym] :
    (∀ x x', Logic.symbolp x ≠ SExpr.nil → Logic.symbolp x' ≠ SExpr.nil →
        symName sym x = symName sym x' → symPkg sym x = symPkg sym x' → x = x') ∧
      ¬ LiteralSymbols sym ∧
      ¬ (symName sym (.atom (.symbol { package := "COMMON-LISP", name := "LIST" })) =
            strVal "LIST" ∧
          symPkg sym (.atom (.symbol { package := "COMMON-LISP", name := "LIST" })) =
            strVal "COMMON-LISP") :=
  ⟨fun _ _ hx hx' hn hp =>
      symbol_unique sym SymPkgAxioms.ax_InternInPackageOfSymbolSymbolName hx hx' hn hp,
    literal_reading_refuted sym SymPkgAxioms.ax_SymbolPackageNamePkgWitnessName
      SymPkgAxioms.ax_SymbolpPkgWitness SymPkgAxioms.ax_LispPackage
      SymPkgAxioms.ax_SymbolPackageNameInternInPackageOfSymbol
      SymPkgAxioms.ax_SymbolNameInternInPackageOfSymbol,
    commonLisp_LIST_relabelled sym SymPkgAxioms.ax_SymbolPackageNamePkgWitnessName
      SymPkgAxioms.ax_SymbolpPkgWitness SymPkgAxioms.ax_LispPackage
      SymPkgAxioms.ax_SymbolPackageNameInternInPackageOfSymbol
      SymPkgAxioms.ax_InternInPackageOfSymbolSymbolName
      SymPkgAxioms.ax_SymbolNameInternInPackageOfSymbol⟩

end ACL2.Soundness
