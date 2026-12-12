import Soundness.WorldStruct

/-!
# Back to the evaluator, in a world with book functions

`bridge_defs` (`Soundness/BridgeDefs.lean`) relates `evalOpt` to the Tarski
value for terms over `IF`, the builtins and 15 Kestrel-defined functions.
This file does the same for `worldStruct w sym` and terms that may also
call any function the world defines and that is total there.

The first half is about `evalOpt` alone: one convergence lemma per arm of
`evalOptStep` that a translated ACL2 term uses (variable, self-evaluating
atom, `QUOTE`, `IF`, function call, lambda application). They are the only
places in the world-function theorems that unfold the evaluator; the lambda
lemma and `bindArgsOver_get_zip` are the two that depend on how a lambda's
formals are bound.

The second half builds `Denotes` facts (`Soundness/WorldStruct.lean`) from
them, and proves `bridge_world`: for a term in `EvaluableIn w`, `evalOpt`
converges on `toSExpr t` to `evalTerm (worldStruct w sym) ρ t`.
-/

namespace ACL2.Soundness

open ACL2.Logic (lispSym acl2Sym)

variable {w : World}

/-! ## Convergence, arm by arm -/

theorem conv_of_step {env : Env} {t v : SExpr}
    (h : ∀ m, evalOpt (m + 1) w env t = some v) : Conv w env t v :=
  ⟨1, fun n hn => by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    exact h m⟩

/-- A bound legal variable evaluates to its binding. -/
theorem conv_var {env : Env} {s : Symbol} {v : SExpr} (h : env.get? s = some v)
    (hlv : legalVariable s = true) : Conv w env (.atom (.symbol s)) v :=
  conv_of_step fun m => by simp [evalOpt, evalOptStep, h, hlv]

theorem conv_nil (env : Env) : Conv w env .nil .nil :=
  conv_of_step fun m => by simp [evalOpt, evalOptStep]

theorem conv_number (env : Env) (n : Number) :
    Conv w env (.atom (.number n)) (.atom (.number n)) :=
  conv_of_step fun m => by simp [evalOpt, evalOptStep]

theorem conv_string (env : Env) (s : List UInt8) :
    Conv w env (.atom (.string s)) (.atom (.string s)) :=
  conv_of_step fun m => by simp [evalOpt, evalOptStep]

theorem conv_char (env : Env) (c : UInt8) : Conv w env (.atom (.char c)) (.atom (.char c)) :=
  conv_of_step fun m => by simp [evalOpt, evalOptStep]

/-- `(QUOTE v)` evaluates to `v`. -/
theorem conv_quote (env : Env) (v : SExpr) :
    Conv w env (.cons (.atom (.symbol (mkSym "QUOTE"))) (.cons v .nil)) v :=
  conv_of_step fun m => by simp [evalOpt, Symbol.isNamed]

/-- `(IF c t e)` evaluates to the branch its test selects. -/
theorem conv_if {env : Env} {argsE c t e cv v : SExpr} (hl : argsE.toList? = some [c, t, e])
    (hc : Conv w env c cv) (hb : Conv w env (if Logic.toBool cv then t else e) v) :
    Conv w env (.cons (.atom (.symbol (mkSym "IF"))) argsE) v := by
  obtain ⟨Nc, hNc⟩ := hc
  obtain ⟨Nb, hNb⟩ := hb
  have hq : (mkSym "IF").isNamed "QUOTE" = false := by decide
  have hi : (mkSym "IF").isNamed "IF" = true := by decide
  refine ⟨max Nc Nb + 1, fun n hn => ?_⟩
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have h1 := hNc m (by omega)
  have h2 := hNb m (by omega)
  by_cases hbool : Logic.toBool cv = true
  · simp only [hbool, ↓reduceIte] at h2
    simp [evalOpt, hq, hi, hl, h1, hbool, h2, -Logic.toBool]
  · simp only [hbool, Bool.false_eq_true, ↓reduceIte] at h2
    simp [evalOpt, hq, hi, hl, h1, hbool, h2, -Logic.toBool]

/-- Argument lists: termwise convergence gives convergence of the `mapM`
    `evalOptStep` runs. -/
theorem mapM_conv {env : Env} : ∀ {bs vs : List SExpr}, List.Forall₂ (Conv w env) bs vs →
    ∃ N, ∀ n ≥ N, bs.mapM (evalOpt n w env) = some vs
  | [], [], _ => ⟨0, fun n _ => by simp⟩
  | b :: bs, v :: vs, h => by
    obtain ⟨hb, hbs⟩ := List.forall₂_cons.mp h
    obtain ⟨N1, h1⟩ := hb
    obtain ⟨N2, h2⟩ := mapM_conv hbs
    refine ⟨max N1 N2, fun n hn => ?_⟩
    simp [List.mapM_cons, h1 n (by omega), h2 n (by omega)]

/-- The environment a lambda application builds binds each formal to its
    actual, when no formal is repeated. -/
theorem bindArgsOver_get_zip (env : Env) : ∀ (fs : List Symbol) (vs : List SExpr), fs.Nodup →
    ∀ p ∈ fs.zip vs, (bindArgsOver env fs vs).get? p.1 = some p.2
  | [], _, _, p, hp => by simp at hp
  | _ :: _, [], _, p, hp => by simp at hp
  | f :: fs, v :: vs, hnd, p, hp => by
    rw [List.nodup_cons] at hnd
    simp only [bindArgsOver, Env.get?_insert]
    rcases List.mem_cons.mp (by simpa using hp) with rfl | hp'
    · simp
    · have hne : p.1 ≠ f := fun e => hnd.1 (e ▸ (List.of_mem_zip hp').1)
      simp only [beq_iff_eq, hne, ↓reduceIte]
      exact bindArgsOver_get_zip env fs vs hnd.2 p hp'

/-- `((LAMBDA formals body) actuals)` evaluates to its body in the
    environment extended by the formals bound to the actuals' values. -/
theorem conv_lambda {env : Env} {formalsE body argsE : SExpr} {formals : List Symbol}
    {args vs : List SExpr} {v : SExpr} (hf : lamFormals? formalsE = some formals)
    (hl : argsE.toList? = some args)
    (hargs : ∃ N, ∀ n ≥ N, args.mapM (evalOpt n w env) = some vs)
    (hlen : formals.length = vs.length)
    (hb : Conv w (bindArgsOver env formals vs) body v) :
    Conv w env
      (.cons (.cons (.atom (.symbol (mkSym "LAMBDA"))) (.cons formalsE (.cons body .nil))) argsE)
      v := by
  obtain ⟨Na, hNa⟩ := hargs
  obtain ⟨Nb, hNb⟩ := hb
  have hlam : (mkSym "LAMBDA").isNamed "LAMBDA" = true := by decide
  refine ⟨max Na Nb + 1, fun n hn => ?_⟩
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  simp only [evalOpt, evalOptStep_cons_lam, hlam, ↓reduceIte, hf, hl]
  have h1 := hNa m (by omega)
  have h2 := hNb m (by omega)
  simp [h1, hlen, h2]

/-! ## Building `Denotes` facts -/

theorem mem_termsVars {x : KSymbol} : ∀ {ts : List KTerm} {t : KTerm}, t ∈ ts →
    x ∈ termVars t → x ∈ termsVars ts
  | u :: us, t, ht, hx => by
    rcases List.mem_cons.mp ht with rfl | ht
    · simp [termsVars, hx]
    · simp [termsVars, mem_termsVars ht hx]

/-- Argument lists: if each term denotes, the list converges to the list of
    values. -/
theorem denotes_args {S : KStruct SExpr} {ρ : Valuation SExpr} {env : Env} :
    ∀ {bs : List SExpr} {Bs : List KTerm}, List.Forall₂ (Denotes w S) bs Bs →
      (∀ x ∈ termsVars Bs, env.get? (toSym x) = some (ρ x)) →
      List.Forall₂ (Conv w env) bs (Bs.map (evalTerm S ρ))
  | [], [], _, _ => by simp
  | b :: bs, B :: Bs, h, henv => by
    obtain ⟨hb, hbs⟩ := List.forall₂_cons.mp h
    rw [List.map_cons]
    exact List.Forall₂.cons (hb ρ env (fun x hx => henv x (by simp [termsVars, hx])))
      (denotes_args hbs (fun x hx => henv x (by simp [termsVars, hx])))

/-- A variable denotes the evaluator symbol it is mapped to, when that
    symbol is a legal variable (the evaluator reads no other symbol from the
    environment). -/
theorem denotes_var (S : KStruct SExpr) (k : KSymbol) (hlv : legalVariable (toSym k) = true) :
    Denotes w S (.atom (.symbol (toSym k))) (.var k) := by
  intro ρ env henv
  rw [evalTerm_var]
  exact conv_var (henv k (by simp [termVars])) hlv

/-- A function call denotes, when its arguments do and the function
    converges, on every argument list of that length, to the structure's
    value. -/
theorem denotes_call {S : KStruct SExpr} {F : KSymbol} {argsE : SExpr} {bs : List SExpr}
    {Bs : List KTerm} (hsp : special (kname F) = false) (hl : argsE.toList? = some bs)
    (hargs : List.Forall₂ (Denotes w S) bs Bs)
    (hfn : ∀ vs : List SExpr, vs.length = Bs.length → ApplyConv w (kname F) vs (S.fn F vs)) :
    Denotes w S (.cons (.atom (.symbol (mkSym (kname F)))) argsE) (.call F Bs) := by
  intro ρ env henv
  rw [evalTerm_call]
  exact conv_call hsp hl (mapM_conv (denotes_args hargs (by simpa [termVars] using henv)))
    (hfn _ (by simp))

/-- A 3-argument `IF` denotes in `worldStruct`. -/
theorem denotes_if (sym : SymPrims) {F : KSymbol} (hF : kname F = "IF") {argsE c t e : SExpr}
    {C T E : KTerm} (hl : argsE.toList? = some [c, t, e])
    (hc : Denotes w (worldStruct w sym) c C) (ht : Denotes w (worldStruct w sym) t T)
    (he : Denotes w (worldStruct w sym) e E) :
    Denotes w (worldStruct w sym) (.cons (.atom (.symbol (mkSym "IF"))) argsE)
      (.call F [C, T, E]) := by
  intro ρ env henv
  have hv : ∀ x, x ∈ termVars C ∨ x ∈ termVars T ∨ x ∈ termVars E →
      env.get? (toSym x) = some (ρ x) := by
    intro x hx
    exact henv x (by simpa [termVars, termsVars] using hx)
  rw [evalTerm_call]
  simp only [List.map_cons, List.map_nil, worldStruct_fn_if sym hF]
  refine conv_if hl (hc ρ env fun x hx => hv x (Or.inl hx)) ?_
  by_cases hb : Logic.toBool (evalTerm (worldStruct w sym) ρ C) = true
  · simp only [Logic.if_, hb, ↓reduceIte]
    exact ht ρ env fun x hx => hv x (Or.inr (Or.inl hx))
  · simp only [Logic.if_, hb, Bool.false_eq_true, ↓reduceIte]
    exact he ρ env fun x hx => hv x (Or.inr (Or.inr hx))

/-- A builtin, at an arity it answers for, converges to the structure's
    value. -/
theorem callOK_builtin (hw : WorldOK w) (sym : SymPrims) {F : KSymbol} {n : Nat}
    (hif : kname F ≠ "IF")
    (hb : ∀ vs : List SExpr, vs.length = n → (callBuiltin (kname F) vs).isSome)
    (vs : List SExpr) (hlen : vs.length = n) :
    ApplyConv w (kname F) vs ((worldStruct w sym).fn F vs) := by
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (hb vs hlen)
  rw [worldStruct_fn_builtin sym hif hv]
  exact hw.applyConv_builtin hv

/-- A function the world defines and that is total there converges to the
    structure's value. -/
theorem callOK_total (hw : WorldOK w) (sym : SymPrims) {F : KSymbol} {n : Nat}
    (hdef : (w.defs.get? (mkSym (kname F))).isSome = true) (htot : Total w (kname F) n)
    (vs : List SExpr) (hlen : vs.length = n) :
    ApplyConv w (kname F) vs ((worldStruct w sym).fn F vs) := by
  obtain ⟨v, hv⟩ := htot vs hlen
  rw [worldStruct_fn hw sym hdef (hlen ▸ htot) hv]
  exact hv

/-! ## Terms the evaluator computes in `w` -/

mutual
  /-- Terms the evaluator computes in world `w`: every call is a 3-argument
      `IF`, a `callBuiltin` entry at that arity, or a function `w` defines
      (not under a special-form name) that is total in `w` at that arity. -/
  def EvaluableIn (w : World) : KTerm → Prop
    | .var _ => True
    | .const _ => True
    | .call f args =>
      EvaluableInAll w args ∧
      ((kname f = "IF" ∧ args.length = 3) ∨
       (kname f ∉ ["IF", "QUOTE", "LET", "LET*"] ∧
        ∀ vs : List SExpr, vs.length = args.length → (callBuiltin (kname f) vs).isSome) ∨
       (special (kname f) = false ∧ (w.defs.get? (mkSym (kname f))).isSome = true ∧
        Total w (kname f) args.length))
  def EvaluableInAll (w : World) : List KTerm → Prop
    | [] => True
    | t :: ts => EvaluableIn w t ∧ EvaluableInAll w ts
end

mutual
  /-- Every `Evaluable` term is `EvaluableIn` any world. -/
  theorem Evaluable.toIn (w : World) : ∀ t : KTerm, Evaluable t → EvaluableIn w t
    | .var _, _ => trivial
    | .const _, _ => trivial
    | .call f args, h => by
      simp only [Evaluable] at h
      simp only [EvaluableIn]
      exact ⟨EvaluableAll.toIn w args h.1, h.2.elim Or.inl (fun h' => Or.inr (Or.inl h'))⟩
  theorem EvaluableAll.toIn (w : World) : ∀ ts : List KTerm, EvaluableAll ts →
      EvaluableInAll w ts
    | [], _ => trivial
    | t :: ts, h => by
      simp only [EvaluableAll] at h
      simp only [EvaluableInAll]
      exact ⟨Evaluable.toIn w t h.1, EvaluableAll.toIn w ts h.2⟩
end

/-- In a world holding ACL2's definitions of the Kestrel-defined functions,
    the 15 functions of `definedSig` are defined and total. -/
theorem definedSig_total [HasKestrelDefs w] {f : String} {n : Nat} (hf : (f, n) ∈ definedSig) :
    special f = false ∧ (w.defs.get? (mkSym f)).isSome = true ∧ Total w f n := by
  have hsp := (defined_agree w (fun _ _ => SExpr.nil) hf (List.replicate n SExpr.nil)
    (by simp)).choose_spec.2.2.2
  refine ⟨hsp, ?_, fun vs hlen => ?_⟩
  · have hk : f ∈ kNames := by
      simp only [definedSig, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hf
      rcases hf with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
        | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
        | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> decide
    cases hd : kdef f with
    | none =>
      simp only [kNames, List.mem_cons, List.not_mem_nil, or_false] at hk
      rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        | rfl | rfl | rfl | rfl <;> simp [kdef] at hd
    | some d => rw [HasKestrelDefs.defs f d hd]; rfl
  · obtain ⟨v, _, hv, _, _⟩ := defined_agree w (fun _ _ => SExpr.nil) hf vs hlen
    exact ⟨v, hv⟩

mutual
  /-- Every `EvaluableDefs` term is `EvaluableIn` a world holding ACL2's
      definitions of the Kestrel-defined functions. -/
  theorem EvaluableDefs.toIn [HasKestrelDefs w] : ∀ t : KTerm, EvaluableDefs t →
      EvaluableIn w t
    | .var _, _ => trivial
    | .const _, _ => trivial
    | .call f args, h => by
      simp only [EvaluableDefs] at h
      simp only [EvaluableIn]
      refine ⟨EvaluableDefsAll.toIn args h.1, ?_⟩
      rcases h.2 with h' | h' | h'
      · exact Or.inl h'
      · exact Or.inr (Or.inl h')
      · exact Or.inr (Or.inr (definedSig_total h'))
  theorem EvaluableDefsAll.toIn [HasKestrelDefs w] : ∀ ts : List KTerm,
      EvaluableDefsAll ts → EvaluableInAll w ts
    | [], _ => trivial
    | t :: ts, h => by
      simp only [EvaluableDefsAll] at h
      simp only [EvaluableInAll]
      exact ⟨EvaluableDefs.toIn t h.1, EvaluableDefsAll.toIn ts h.2⟩
end

mutual
  theorem bridge_world_term (hw : WorldOK w) (sym : SymPrims) : ∀ t : KTerm,
      EvaluableIn w t → LegalVars t → Denotes w (worldStruct w sym) (toSExpr t) t
    | .var x, _, hlv => denotes_var _ x (hlv x (by simp [termVars]))
    | .const c, _, _ => by
      intro ρ env _
      cases c
      · exact conv_number env _
      · exact conv_number env _
      · exact conv_nil env
      · exact conv_quote env _
    | .call fn args, hev, hlv => by
      simp only [EvaluableIn] at hev
      obtain ⟨hall, hshape⟩ := hev
      have hargs := bridge_world_terms hw sym args hall
        (by simpa [LegalVars, termVars] using hlv)
      have hl := toList?_toSExprs args
      rcases hshape with ⟨hif, hlen⟩ | ⟨hnot, hbuiltin⟩ | ⟨hsp, hdef, htot⟩
      · obtain ⟨c, a, b, rfl⟩ : ∃ c a b, args = [c, a, b] := by
          match args, hlen with
          | [c, a, b], _ => exact ⟨c, a, b, rfl⟩
        have h3 := List.forall₂_cons.mp hargs
        have h2 := List.forall₂_cons.mp h3.2
        have h1 := List.forall₂_cons.mp h2.2
        have := denotes_if sym hif hl h3.1 h2.1 h1.1
        rwa [← hif] at this
      · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hnot
        obtain ⟨h1, h2, h3, h4⟩ := hnot
        exact denotes_call (by simp [special, h1, h2, h3, h4]) hl hargs
          (callOK_builtin hw sym h1 hbuiltin)
      · exact denotes_call hsp hl hargs (callOK_total hw sym hdef htot)
  theorem bridge_world_terms (hw : WorldOK w) (sym : SymPrims) : ∀ ts : List KTerm,
      EvaluableInAll w ts → (∀ x ∈ termsVars ts, legalVariable (toSym x) = true) →
      List.Forall₂ (Denotes w (worldStruct w sym)) (ts.map toSExpr) ts
    | [], _, _ => List.Forall₂.nil
    | t :: ts, hev, hlv => by
      simp only [EvaluableInAll] at hev
      exact List.Forall₂.cons
        (bridge_world_term hw sym t hev.1 (fun x hx => hlv x (by simp [termsVars, hx])))
        (bridge_world_terms hw sym ts hev.2 (fun x hx => hlv x (by simp [termsVars, hx])))
end

/-- On an `EvaluableIn w` term whose variables are legal variables
    (`LegalVars`), the project's evaluator converges in `w` to the value the
    Tarski semantics of `worldStruct w sym` assigns, for any environment
    that binds the term's variables as `ρ` does. The world's own functions
    are run by `evalOpt` from the world's definitions. -/
theorem bridge_world (hw : WorldOK w) (sym : SymPrims) (t : KTerm) (ht : EvaluableIn w t)
    (hlv : LegalVars t) (ρ : Valuation SExpr) (env : Env)
    (henv : ∀ x ∈ termVars t, env.get? (toSym x) = some (ρ x)) :
    ∃ N, ∀ f ≥ N, evalOpt f w env (toSExpr t) = some (evalTerm (worldStruct w sym) ρ t) :=
  bridge_world_term hw sym t ht hlv ρ env henv

end ACL2.Soundness
