import ACL2LogicalSemantics

/-!
# A Tarski semantics for the Kestrel ACL2 logic syntax

The Kestrel library (`ACL2LogicalSemantics`) defines the ACL2 logic as a
PROOF SYSTEM: terms, formulas, a finite set of built-in axioms and an
inductive `Provable` relation. It has no semantics. To say that a model of
ACL2 (ours: `SExpr` + the `Logic` primitives) is sound with respect to it we
first need the notion "formula `φ` holds in structure `S`" — that is what
this file supplies, generically in the carrier.

Nothing here mentions this project's model; `Soundness/Interp.lean`
instantiates the structure with it.
-/

namespace ACL2.Soundness

/-- The Kestrel library's symbols (package name + name, as bytes). This
    project's own `ACL2.Symbol` is a different type; inside `namespace ACL2`
    a bare `Symbol` means OURS, so the Kestrel one always goes by this name. -/
abbrev KSymbol := ACL2.Logic.Symbol
abbrev KTerm := ACL2.Logic.Term
abbrev KFormula := ACL2.Logic.Formula
abbrev KConst := ACL2.Logic.Const
abbrev KSubst := ACL2.Logic.Subst

/-- A first-order structure for the Kestrel syntax over carrier `D`: values
    for the four logical constants and a TOTAL function for every
    (symbol, argument list) — the Kestrel syntax has no arities, so a symbol
    is interpreted at every arity, exactly as their `Syntax.lean` describes
    ("all function symbols are overloaded"). -/
structure KStruct (D : Type) where
  const : KConst → D
  fn : KSymbol → List D → D

variable {D : Type}

/-- A valuation: a value for every variable symbol. -/
abbrev Valuation (D : Type) := KSymbol → D

mutual
  /-- The value of a term in a structure under a valuation. -/
  def evalTerm (S : KStruct D) (ρ : Valuation D) : KTerm → D
    | .var x => ρ x
    | .const c => S.const c
    | .call f args => S.fn f (evalTerms S ρ args)
  /-- The values of a list of terms. -/
  def evalTerms (S : KStruct D) (ρ : Valuation D) : List KTerm → List D
    | [] => []
    | t :: ts => evalTerm S ρ t :: evalTerms S ρ ts
end

theorem evalTerms_eq_map (S : KStruct D) (ρ : Valuation D) (ts : List KTerm) :
    evalTerms S ρ ts = ts.map (evalTerm S ρ) := by
  induction ts with
  | nil => rfl
  | cons t ts ih => simp [evalTerms, ih]

@[simp] theorem evalTerm_var (S : KStruct D) (ρ : Valuation D) (x : KSymbol) :
    evalTerm S ρ (.var x) = ρ x := by simp [evalTerm]

@[simp] theorem evalTerm_const (S : KStruct D) (ρ : Valuation D) (c : KConst) :
    evalTerm S ρ (.const c) = S.const c := by simp [evalTerm]

@[simp] theorem evalTerm_call (S : KStruct D) (ρ : Valuation D) (f : KSymbol)
    (args : List KTerm) :
    evalTerm S ρ (.call f args) = S.fn f (args.map (evalTerm S ρ)) := by
  simp [evalTerm, evalTerms_eq_map]

/-- Truth of a formula in a structure under a valuation. -/
def Holds (S : KStruct D) (ρ : Valuation D) : KFormula → Prop
  | .eq l r => evalTerm S ρ l = evalTerm S ρ r
  | .not φ => ¬ Holds S ρ φ
  | .or φ ψ => Holds S ρ φ ∨ Holds S ρ ψ

/-- Validity: truth under every valuation (free variables are implicitly
    universally quantified, as in the ACL2 logic). -/
def Valid (S : KStruct D) (φ : KFormula) : Prop := ∀ ρ, Holds S ρ φ

/-- A term "is a theorem" when it is non-`NIL` under every valuation: the
    Kestrel `axiomTerm` rule turns a term axiom `t` into the formula
    `t ≠ NIL`. -/
def TermValid (S : KStruct D) (t : KTerm) : Prop :=
  ∀ ρ, evalTerm S ρ t ≠ S.const .nil

@[simp] theorem holds_eq (S : KStruct D) (ρ : Valuation D) (l r : KTerm) :
    Holds S ρ (.eq l r) ↔ evalTerm S ρ l = evalTerm S ρ r := Iff.rfl

@[simp] theorem holds_not (S : KStruct D) (ρ : Valuation D) (φ : KFormula) :
    Holds S ρ (.not φ) ↔ ¬ Holds S ρ φ := Iff.rfl

@[simp] theorem holds_or (S : KStruct D) (ρ : Valuation D) (φ ψ : KFormula) :
    Holds S ρ (.or φ ψ) ↔ (Holds S ρ φ ∨ Holds S ρ ψ) := Iff.rfl

@[simp] theorem holds_neq (S : KStruct D) (ρ : Valuation D) (l r : KTerm) :
    Holds S ρ (.neq l r) ↔ evalTerm S ρ l ≠ evalTerm S ρ r := Iff.rfl

@[simp] theorem holds_imp (S : KStruct D) (ρ : Valuation D) (φ ψ : KFormula) :
    Holds S ρ (.imp φ ψ) ↔ (Holds S ρ φ → Holds S ρ ψ) := by
  simp only [ACL2.Logic.Formula.imp, holds_or, holds_not]
  constructor
  · rintro (h | h) hφ
    · exact absurd hφ h
    · exact h
  · intro h
    by_cases hφ : Holds S ρ φ
    · exact Or.inr (h hφ)
    · exact Or.inl hφ

theorem holds_impList (S : KStruct D) (ρ : Valuation D) (φs : List KFormula)
    (ψ : KFormula) :
    Holds S ρ (ACL2.Logic.Formula.impList φs ψ) ↔
      ((∀ φ ∈ φs, Holds S ρ φ) → Holds S ρ ψ) := by
  induction φs with
  | nil => simp [ACL2.Logic.Formula.impList]
  | cons φ φs ih =>
    have : ACL2.Logic.Formula.impList (φ :: φs) ψ =
        .imp φ (ACL2.Logic.Formula.impList φs ψ) := rfl
    rw [this, holds_imp, ih]
    simp

/-! ## Substitution lemma -/

/-- The valuation obtained by pushing a substitution through `ρ`. -/
def substVal (S : KStruct D) (ρ : Valuation D) (σ : KSubst) : Valuation D :=
  fun x => match σ.lookup x with
    | some t => evalTerm S ρ t
    | none => ρ x

mutual
  theorem evalTerm_subst (S : KStruct D) (ρ : Valuation D) (σ : KSubst) :
      ∀ t : KTerm, evalTerm S ρ (t.subst σ) = evalTerm S (substVal S ρ σ) t
    | .var x => by
      simp only [ACL2.Logic.Term.subst, evalTerm_var, substVal]
      cases σ.lookup x <;> simp
    | .const c => by simp [ACL2.Logic.Term.subst]
    | .call f args => by
      simp only [ACL2.Logic.Term.subst, evalTerm_call, List.map_map]
      rw [evalTerms_subst S ρ σ args]
  theorem evalTerms_subst (S : KStruct D) (ρ : Valuation D) (σ : KSubst) :
      ∀ ts : List KTerm,
        ts.map (evalTerm S ρ ∘ fun t => t.subst σ) =
          ts.map (evalTerm S (substVal S ρ σ))
    | [] => rfl
    | t :: ts => by
      simp only [List.map_cons, Function.comp]
      rw [evalTerm_subst S ρ σ t]
      rw [evalTerms_subst S ρ σ ts]
end

theorem holds_subst (S : KStruct D) (ρ : Valuation D) (σ : KSubst) (φ : KFormula) :
    Holds S ρ (φ.subst σ) ↔ Holds S (substVal S ρ σ) φ := by
  induction φ with
  | eq l r => simp [ACL2.Logic.Formula.subst, evalTerm_subst]
  | not φ ih => simp [ACL2.Logic.Formula.subst, ih]
  | or φ ψ ih1 ih2 => simp [ACL2.Logic.Formula.subst, ih1, ih2]

end ACL2.Soundness
