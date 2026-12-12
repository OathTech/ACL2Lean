import Soundness.SymTarget

/-!
# A world's functions as part of the structure

`ourStruct sym` (`Soundness/Interp.lean`) reads a function symbol as `IF`,
an evaluator builtin, one of the 16 Kestrel-defined functions, or else as
the parameter `sym` says. A `World` built from a book's proof log holds
further functions: the book's defuns, run by `evalOpt`. This file puts them
into the structure.

* `Total w f n`: `f` applied to any `n` values converges in `w`.
* `worldSym w sym`: `sym`, overridden at every (symbol, argument list) whose
  name `w` defines and that is `Total` in `w` at that arity, by the value
  `evalOpt` converges to. `worldStruct w sym := ourStruct (worldSym w sym)`.
  A function the world defines that is not total at an arity is left to
  `sym` there: its defining equation is not claimed.
* `WorldOK w`: what the world must satisfy for `worldStruct` to interpret
  its total functions by their evaluator values and still be a model.
* `worldStruct_fn`: under `WorldOK`, a total world function is interpreted
  by the value `evalOpt` converges to.
* `Denotes`, `IsDefAxiom`, `defAxiom_valid`: a definitional axiom
  `f(xs) = B`, where the Kestrel term `B` denotes the world's body of `f`,
  is valid in `worldStruct w sym`.
* `worldSym_interp` and the instances after it: the override keeps
  `SymLayer`, `BadAtomLeqInterp` and `SymPkgAxioms` for every reading of the
  form `interp kestrelImports base` (`symFull` is one), so the model
  theorems of `Soundness/Target.lean` apply to `worldStruct w symFull`.

Everything here is stated over an arbitrary `w : World`. Constrained
functions (`encapsulate`, `defchoose`) have no world entry and are outside;
so is every world function that is not total.
-/

namespace ACL2.Soundness

open ACL2.Logic (lispSym acl2Sym)
open SymInterp

/-- `f` applied to any `n` argument values converges in `w`. -/
def Total (w : World) (f : String) (n : Nat) : Prop :=
  ∀ vs : List SExpr, vs.length = n → ∃ v, ApplyConv w f vs v

open Classical in
/-- `sym`, overridden on the world's total functions: where `w` defines the
    symbol's name and the function is total in `w` at the arity of `args`,
    the value is the one `evalOpt` converges to. -/
noncomputable def worldSym (w : World) (sym : SymPrims) : SymPrims := fun f args =>
  if h : (w.defs.get? (mkSym (kname f))).isSome = true ∧ Total w (kname f) args.length then
    Classical.choose (h.2 args rfl)
  else sym f args

/-- The model with the world's total functions interpreted by `evalOpt`'s
    values, and everything else as `ourStruct sym` has it. -/
noncomputable def worldStruct (w : World) (sym : SymPrims) : KStruct SExpr :=
  ourStruct (worldSym w sym)

variable {w : World}

/-- A name the world does not define is left to `sym`. -/
theorem worldSym_undefined (sym : SymPrims) {f : KSymbol}
    (h : w.defs.get? (mkSym (kname f)) = none) (args : List SExpr) :
    worldSym w sym f args = sym f args := by
  simp [worldSym, h]

/-- A function the world defines and that is total there is read as the
    value it converges to. -/
theorem worldSym_total (sym : SymPrims) {f : KSymbol} {args : List SExpr} {v : SExpr}
    (hdef : (w.defs.get? (mkSym (kname f))).isSome = true)
    (htot : Total w (kname f) args.length) (hv : ApplyConv w (kname f) args v) :
    worldSym w sym f args = v := by
  have h : (w.defs.get? (mkSym (kname f))).isSome = true ∧ Total w (kname f) args.length :=
    ⟨hdef, htot⟩
  simp only [worldSym, h, and_self, ↓reduceDIte]
  exact (Classical.choose_spec (h.2 args rfl)).unique hv

/-! ## What the world must satisfy -/

/-- Names a world must not define: `IF` (the structure reads a 3-argument
    `IF` as `Logic.if_` before anything else), the five symbol/package
    primitives (read by `interp`) and `BAD-ATOM<=` (`BadAtomLeqInterp`). -/
def reservedNames : List String :=
  ["IF", "SYMBOL-NAME", "SYMBOL-PACKAGE-NAME", "INTERN-IN-PACKAGE-OF-SYMBOL", "PKG-WITNESS",
   "PKG-IMPORTS", "BAD-ATOM<="]

/-- What `worldStruct` needs of a world.

    * `noShadow`: no definition under a name the evaluator has a builtin
      for. `evalOptStep` looks in the world first and `ourFn` in
      `callBuiltin` first; the two agree only if no name is in both.
    * `reserved`: no definition under a name in `reservedNames`.
    * `agree`: where the world defines one of the 16 names the Kestrel
      logic itself defines (`defFn`), every value its definition converges
      to is the value of the Lean function `ourStruct` uses for that name.
      `ourFn` consults `defFn` before `sym`, so without this the structure
      would not interpret such a function by the world's definition.
      `WorldOK.of_compat` (`Soundness/WorldCompat.lean`) derives it from a
      decidable condition: each such definition is ACL2's own
      (`KestrelCompat`).

    The other special forms (`QUOTE`, `LAMBDA`) need not be excluded here:
    a definition under one of them gets a meaning in the structure, and
    calls of them are outside the terms the evaluator theorems cover
    (`special`). `LET` and `LET*` are not special forms (2026-12-12): a
    function of that name is a function like any other. The log parser
    refuses all four names (`defunNameRefusal?`). -/
structure WorldOK (w : World) : Prop where
  noShadow : ∀ f vs v, callBuiltin f vs = some v → w.defs.get? (mkSym f) = none
  reserved : ∀ f ∈ reservedNames, w.defs.get? (mkSym f) = none
  agree : ∀ (sym : SymPrims) (f : String) (vs : List SExpr) (u v : SExpr),
    defFn sym f vs = some u → ApplyConv w f vs v → v = u

/-- A builtin converges to its `callBuiltin` value in a world that does not
    shadow it. -/
theorem WorldOK.applyConv_builtin (hw : WorldOK w) {g : String} {vs : List SExpr} {v : SExpr}
    (h : callBuiltin g vs = some v) : ApplyConv w g vs v :=
  ⟨0, fun n _ => by simp [applyFn, hw.noShadow g vs v h, h]⟩

/-- Under `WorldOK`, a function the world defines and that is total there
    is interpreted by the value `evalOpt` converges to. -/
theorem worldStruct_fn (hw : WorldOK w) (sym : SymPrims) {f : KSymbol} {vs : List SExpr}
    {v : SExpr} (hdef : (w.defs.get? (mkSym (kname f))).isSome = true)
    (htot : Total w (kname f) vs.length) (hv : ApplyConv w (kname f) vs v) :
    (worldStruct w sym).fn f vs = v := by
  have hif : kname f ≠ "IF" := by
    intro e
    rw [e, hw.reserved "IF" (by simp [reservedNames])] at hdef
    cases hdef
  show ourFn (worldSym w sym) f vs = v
  simp only [ourFn, hif, ↓reduceIte]
  cases hb : callBuiltin (kname f) vs with
  | some x =>
    rw [hw.noShadow _ _ _ hb] at hdef
    cases hdef
  | none =>
    cases hd : defFn (worldSym w sym) (kname f) vs with
    | some u => exact (hw.agree _ _ _ _ _ hd hv).symm
    | none => exact worldSym_total sym hdef htot hv

/-- A builtin keeps its `callBuiltin` value in `worldStruct`. -/
theorem worldStruct_fn_builtin (sym : SymPrims) {f : KSymbol} {vs : List SExpr} {v : SExpr}
    (hif : kname f ≠ "IF") (hb : callBuiltin (kname f) vs = some v) :
    (worldStruct w sym).fn f vs = v := by
  show ourFn (worldSym w sym) f vs = v
  simp only [ourFn, hif, ↓reduceIte, hb]

/-- A 3-argument `IF` is `Logic.if_` in `worldStruct`. -/
theorem worldStruct_fn_if (sym : SymPrims) {f : KSymbol} (hif : kname f = "IF")
    (c a b : SExpr) : (worldStruct w sym).fn f [c, a, b] = Logic.if_ c a b := by
  show ourFn (worldSym w sym) f _ = _
  simp only [ourFn, hif, ↓reduceIte]

/-! ## Definitional axioms -/

/-- The Kestrel term `B` denotes the evaluator term `b` in world `w` and
    structure `S`: under any valuation `ρ` and any environment that binds
    `B`'s variables as `ρ` values them, `evalOpt` converges on `b` to the
    value of `B`. -/
def Denotes (w : World) (S : KStruct SExpr) (b : SExpr) (B : KTerm) : Prop :=
  ∀ (ρ : Valuation SExpr) (env : Env),
    (∀ x ∈ termVars B, env.get? (toSym x) = some (ρ x)) → Conv w env b (evalTerm S ρ B)

/-- The environment `evalOptStep` builds for a call binds each formal to its
    argument, when no two formals are the same evaluator symbol. -/
theorem bindArgs_get (ρ : Valuation SExpr) : ∀ xs : List KSymbol, (xs.map toSym).Nodup →
    ∀ x ∈ xs, (bindArgs (xs.map toSym) (xs.map ρ)).get? (toSym x) = some (ρ x)
  | [], _, x, hx => by cases hx
  | y :: ys, hnd, x, hx => by
    rw [List.map_cons, List.nodup_cons] at hnd
    simp only [List.map_cons, bindArgs, Env.get?_insert]
    rcases List.mem_cons.mp hx with rfl | hx
    · simp
    · have hne : toSym x ≠ toSym y := fun e => hnd.1 (e ▸ List.mem_map_of_mem hx)
      simp only [beq_iff_eq, hne, ↓reduceIte]
      exact bindArgs_get ρ ys hnd.2 x hx

/-- `ψ` is a definitional axiom of `w`, read in structure `S`: the formula
    `f(xs) = B` for a function `f` the world defines with formals `xs` (no
    formal repeated) and a body that `B` denotes, total in `w`, with no
    variable in `B` other than the formals. -/
def IsDefAxiom (w : World) (S : KStruct SExpr) (ψ : KFormula) : Prop :=
  ∃ (f : KSymbol) (xs : List KSymbol) (body : SExpr) (B : KTerm),
    ψ = .eq (.call f (xs.map .var)) B ∧
    w.defs.get? (mkSym (kname f)) = some (xs.map toSym, body) ∧
    (xs.map toSym).Nodup ∧ Total w (kname f) xs.length ∧ Denotes w S body B ∧
    ∀ x ∈ termVars B, x ∈ xs

/-- DEFINITIONAL AXIOMS ARE VALID. For a function `f` that `w` defines with
    formals `xs` and body `body`, total in `w`, and any Kestrel term `B`
    that denotes `body`, the formula `f(xs) = B` is valid in
    `worldStruct w sym`. -/
theorem defAxiom_valid (hw : WorldOK w) (sym : SymPrims) {ψ : KFormula}
    (h : IsDefAxiom w (worldStruct w sym) ψ) : Valid (worldStruct w sym) ψ := by
  obtain ⟨f, xs, body, B, rfl, hdef, hnd, htot, hB, hvars⟩ := h
  intro ρ
  have hlen : (xs.map toSym).length = (xs.map ρ).length := by simp
  have hbody : Conv w (bindArgs (xs.map toSym) (xs.map ρ)) body
      (evalTerm (worldStruct w sym) ρ B) :=
    hB ρ _ (fun x hx => bindArgs_get ρ xs hnd x (hvars x hx))
  have hconv : ApplyConv w (kname f) (xs.map ρ) (evalTerm (worldStruct w sym) ρ B) :=
    applyConv_of_body hdef hlen hbody
  have hargs : (xs.map ACL2.Logic.Term.var).map (evalTerm (worldStruct w sym) ρ) = xs.map ρ := by
    simp [List.map_map, Function.comp_def]
  rw [holds_eq, evalTerm_call, hargs]
  exact worldStruct_fn hw sym (by simp [hdef]) (by simpa using htot) hconv

/-! ## The override keeps the three assumptions on the interpretation -/

/-- Overriding commutes with the symbol/package reading: `interp` answers
    for the five primitives, which the world does not define, and passes
    every other symbol through. -/
theorem worldSym_interp (hw : WorldOK w) (imp : List String) (base : SymPrims) :
    worldSym w (interp imp base) = interp imp (worldSym w base) := by
  funext f args
  by_cases hd : (w.defs.get? (mkSym (kname f))).isSome = true ∧ Total w (kname f) args.length
  · have hne : ∀ g ∈ reservedNames, kname f ≠ g := by
      intro g hg e
      have := hd.1
      rw [e, hw.reserved g hg] at this
      cases this
    rw [interp_other imp _ f args (hne _ (by simp [reservedNames]))
      (hne _ (by simp [reservedNames])) (hne _ (by simp [reservedNames]))
      (hne _ (by simp [reservedNames])) (hne _ (by simp [reservedNames]))]
    simp only [worldSym, hd, and_self, ↓reduceDIte]
  · have h1 : worldSym w (interp imp base) f args = interp imp base f args := by
      simp only [worldSym, hd, ↓reduceDIte]
    have h2 : worldSym w base f args = base f args := by
      simp only [worldSym, hd, ↓reduceDIte]
    rw [h1]
    simp only [interp, h2]

/-- The override leaves `BAD-ATOM<=` alone. -/
theorem badAtomLeq_worldSym (hw : WorldOK w) (base : SymPrims) [BadAtomLeqInterp base] :
    BadAtomLeqInterp (worldSym w base) where
  badAtomLeq := by
    intro a b
    have hk : kname (acl2Sym "BAD-ATOM<=") = "BAD-ATOM<=" := by decide
    rw [worldSym_undefined base (by rw [hk]; exact hw.reserved _ (by simp [reservedNames]))]
    exact BadAtomLeqInterp.badAtomLeq a b

theorem symLayer_worldSym (hw : WorldOK w) (base : SymPrims) :
    SymLayer (worldSym w (interp kestrelImports base)) := by
  rw [worldSym_interp hw]; infer_instance

theorem symPkgAxioms_worldSym (hw : WorldOK w) (base : SymPrims) :
    SymPkgAxioms (worldSym w (interp kestrelImports base)) := by
  rw [worldSym_interp hw]; infer_instance

theorem badAtomLeq_worldSym_interp (hw : WorldOK w) (base : SymPrims) [BadAtomLeqInterp base] :
    BadAtomLeqInterp (worldSym w (interp kestrelImports base)) := by
  rw [worldSym_interp hw]
  have := badAtomLeq_worldSym hw base
  infer_instance

end ACL2.Soundness
