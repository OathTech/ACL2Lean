/-
  Proof rules for ACL2 proof replay: the evaluator-step layers.

  Split out of `Lemmas/Core.lean` on 2026-12-12 (module-size cap): fuel
  infrastructure, `evalOpt`'s atomic steps, arity-specific congruence,
  free-variable congruence (`freeVars`, `WellScoped`), the
  lambda-application shape lemmas and the convergence combinators.
  `Lemmas/Core.lean` imports this file and holds the term-substitution
  layer and everything built on it; its header states the discipline both
  files follow.

  The split itself moved text without editing it, but it was made in the
  same commit as the legal-variable change, so this file differs from the
  old first half of `Core.lean` in four places: `evalOpt_var` and
  `evalOpt_var_unbound` take `legalVariable s = true` (the latter in place
  of `s.isNamed "T" = false`), and `evalOpt_symbol_not_var` and
  `evalOpt_symbol_of_bind` are new.
-/
import ACL2Lean.EvalOpt
import ACL2Lean.Count
import ACL2Lean.LexorderOrder
import Mathlib.Tactic

namespace ACL2.Replay

open ACL2

/-! ## Layer 0: Pure infrastructure (no evalOpt) -/

/-- T9: Compose two fuel-existential properties. -/
theorem fuel_join {P Q : Nat → Prop}
    (h1 : ∃ N, ∀ f ≥ N, P f) (h2 : ∃ N, ∀ f ≥ N, Q f) :
    ∃ N, ∀ f ≥ N, P f ∧ Q f := by
  obtain ⟨n1, h1⟩ := h1
  obtain ⟨n2, h2⟩ := h2
  exact ⟨max n1 n2, fun f hf => ⟨h1 f (by omega), h2 f (by omega)⟩⟩

/-- T16: Chain two fuel-existential equalities by transitivity. -/
theorem fuel_chain_eq {α : Type} {a b c : Nat → α}
    (h1 : ∃ N, ∀ f ≥ N, a f = b f) (h2 : ∃ N, ∀ f ≥ N, b f = c f) :
    ∃ N, ∀ f ≥ N, a f = c f := by
  obtain ⟨n1, h1⟩ := h1
  obtain ⟨n2, h2⟩ := h2
  exact ⟨max n1 n2, fun f hf => (h1 f (by omega)).trans (h2 f (by omega))⟩

/-- Symmetry of a fuel-existential equality (for orienting `fuel_chain_eq`
    links, e.g. the rule-application recipe's rhs bridge). -/
theorem fuel_eq_symm {α : Type} {a b : Nat → α}
    (h : ∃ N, ∀ f ≥ N, a f = b f) : ∃ N, ∀ f ≥ N, b f = a f := by
  obtain ⟨n, h⟩ := h
  exact ⟨n, fun f hf => (h f hf).symm⟩

/-- T13: CONSP of a cons cell is T. -/
theorem consp_cons (a b : SExpr) : Logic.consp (.cons a b) = SExpr.t := by
  simp [Logic.consp]

/-- T17: acl2-numberp elimination — if the value is a number per ACL2's test,
    then it's structurally .atom (.number n). -/
theorem acl2_numberp_elim (v : SExpr)
    (h : (match v with | .atom (.number _) => SExpr.t | _ => SExpr.nil) = SExpr.t) :
    ∃ n : Number, v = .atom (.number n) := by
  match v with
  | .atom (.number n) => exact ⟨n, rfl⟩
  | .nil => simp [SExpr.t] at h
  | .atom (.symbol _) => simp [SExpr.t] at h
  | .atom (.string _) => simp [SExpr.t] at h
  | .atom (.keyword _) => simp [SExpr.t] at h
  | .atom (.char _) => simp [SExpr.t] at h
  | .cons _ _ => simp [SExpr.t] at h

/-! ## Layer 1: evalOpt atomic steps -/

/-- T7a: Quote evaluates to the quoted value. -/
theorem evalOpt_quote (f : Nat) (w : World) (env : Env) (v : SExpr) :
    evalOpt (f + 1) w env
      (.cons (.atom (.symbol { name := "QUOTE" })) (.cons v .nil))
    = some v := by
  simp [evalOpt, evalOptStep, Symbol.isNamed]

/-- T7b: Variable lookup (bound): a legal variable evaluates to its
    binding. The legal-variable side condition is decided where the symbol
    is a literal (the default); a caller with a symbol variable passes it. -/
theorem evalOpt_var (f : Nat) (w : World) (env : Env) (s : Symbol) (v : SExpr)
    (h : env.get? s = some v) (hlv : legalVariable s = true := by decide) :
    evalOpt (f + 1) w env (.atom (.symbol s)) = some v := by
  simp [evalOpt, evalOptStep, h, hlv]

/-- T18: Variable lookup (unbound): a legal variable with no entry
    evaluates to `nil`, the default of the total valuation an `Env`
    denotes. -/
theorem evalOpt_var_unbound (f : Nat) (w : World) (env : Env) (s : Symbol)
    (h : env.get? s = none) (hlv : legalVariable s = true) :
    evalOpt (f + 1) w env (.atom (.symbol s)) = some .nil := by
  simp [evalOpt, evalOptStep, h, hlv]

/-- T5a: IF with truthy test takes the then-branch. -/
theorem evalOpt_if_true (f : Nat) (w : World) (env : Env)
    (c t e : SExpr) (cv : SExpr)
    (hc : evalOpt f w env c = some cv)
    (ht : Logic.toBool cv = true) :
    evalOpt (f + 1) w env
      (.cons (.atom (.symbol { name := "IF" })) (.cons c (.cons t (.cons e .nil))))
    = evalOpt f w env t := by
  show evalOptStep (evalOpt f) w env _ = _
  unfold evalOptStep
  simp only [Symbol.isNamed, SExpr.toList?]
  show (evalOpt f w env c).bind (fun cv => if Logic.toBool cv then
    evalOpt f w env t else evalOpt f w env e) = evalOpt f w env t
  rw [hc]; simp only [Option.bind]; rw [ite_eq_left ht]

/-- T5b: IF with nil test takes the else-branch. -/
theorem evalOpt_if_false (f : Nat) (w : World) (env : Env)
    (c t e : SExpr)
    (hc : evalOpt f w env c = some .nil) :
    evalOpt (f + 1) w env
      (.cons (.atom (.symbol { name := "IF" })) (.cons c (.cons t (.cons e .nil))))
    = evalOpt f w env e := by
  show evalOptStep (evalOpt f) w env _ = _
  unfold evalOptStep
  simp only [Symbol.isNamed, SExpr.toList?]
  show (evalOpt f w env c).bind (fun cv => if Logic.toBool cv then
    evalOpt f w env t else evalOpt f w env e) = evalOpt f w env e
  rw [hc]; simp only [Option.bind, Logic.toBool]; rfl

/-- T6: Builtin function call (function not in world.defs). -/
theorem evalOpt_builtin_1 (f : Nat) (w : World) (env : Env)
    (s : Symbol) (arg : SExpr) (av : SExpr)
    (h_not_special : s.isNamed "QUOTE" = false ∧ s.isNamed "IF" = false ∧
                     s.isNamed "LET" = false ∧ s.isNamed "LET*" = false)
    (h_not_def : w.defs.get? s = none)
    (h_arg : evalOpt f w env arg = some av) :
    evalOpt (f + 1) w env (.cons (.atom (.symbol s)) (.cons arg .nil))
    = callBuiltinSym s [av] := by
  show evalOptStep (evalOpt f) w env _ = _
  unfold evalOptStep
  simp only [Symbol.isNamed, SExpr.toList?]
  obtain ⟨hq, hi, hl, hls⟩ := h_not_special
  simp only [Symbol.isNamed] at hq hi hl hls
  simp only [hq, hi, hl, hls, Bool.or_eq_true, Bool.false_eq_true, or_self, ↓reduceIte]
  -- Now in the function call branch
  show (do
    let argVals ← [arg].mapM (evalOpt f w env ·)
    match w.defs.get? s with
    | some (formals, body) =>
      if formals.length = argVals.length then evalOpt f w (bindArgs formals argVals) body
      else none
    | none => callBuiltinSym s argVals) = _
  simp only [List.mapM, List.mapM.loop, h_arg, List.reverse, List.reverseAux,
             Option.pure_def, h_not_def]
  rfl

/-- T6b: Builtin 2-arg function call (for EQUAL, BINARY-+, etc.). -/
theorem evalOpt_builtin_2 (f : Nat) (w : World) (env : Env)
    (s : Symbol) (arg1 arg2 : SExpr) (av1 av2 : SExpr)
    (h_not_special : s.isNamed "QUOTE" = false ∧ s.isNamed "IF" = false ∧
                     s.isNamed "LET" = false ∧ s.isNamed "LET*" = false)
    (h_not_def : w.defs.get? s = none)
    (h_arg1 : evalOpt f w env arg1 = some av1)
    (h_arg2 : evalOpt f w env arg2 = some av2) :
    evalOpt (f + 1) w env (.cons (.atom (.symbol s)) (.cons arg1 (.cons arg2 .nil)))
    = callBuiltinSym s [av1, av2] := by
  show evalOptStep (evalOpt f) w env _ = _
  unfold evalOptStep
  simp only [Symbol.isNamed, SExpr.toList?]
  obtain ⟨hq, hi, hl, hls⟩ := h_not_special
  simp only [Symbol.isNamed] at hq hi hl hls
  simp only [hq, hi, hl, hls, Bool.or_eq_true, Bool.false_eq_true, or_self, ↓reduceIte]
  show (do
    let argVals ← [arg1, arg2].mapM (evalOpt f w env ·)
    match w.defs.get? s with
    | some (formals, body) =>
      if formals.length = argVals.length then evalOpt f w (bindArgs formals argVals) body
      else none
    | none => callBuiltinSym s argVals) = _
  simp only [List.mapM, List.mapM.loop, h_arg1, h_arg2, List.reverse, List.reverseAux,
             Option.pure_def, h_not_def]
  rfl

/-- T6c: ARGUMENT STRICTNESS (1-arg application, INVERSION): a non-special
    1-arg application that converges at fuel `f+1` evaluated its argument at
    fuel `f` (call-by-value — the argument is forced before the defn/builtin
    dispatch). Consumed by the type-prescription hypothesis adapters: the
    driver's `htp` antecedent asserts only that `(fn a0)` converges, and the
    hand dischargers need `a0`'s convergence. -/
theorem evalOpt_app1_arg (f : Nat) (w : World) (env : Env)
    (s : Symbol) (arg v : SExpr)
    (h_not_special : s.isNamed "QUOTE" = false ∧ s.isNamed "IF" = false ∧
                     s.isNamed "LET" = false ∧ s.isNamed "LET*" = false)
    (h : evalOpt (f + 1) w env (.cons (.atom (.symbol s)) (.cons arg .nil)) = some v) :
    ∃ u, evalOpt f w env arg = some u := by
  cases hu : evalOpt f w env arg with
  | some u => exact ⟨u, rfl⟩
  | none =>
    exfalso
    rw [show evalOpt (f + 1) w env (.cons (.atom (.symbol s)) (.cons arg .nil))
          = evalOptStep (evalOpt f) w env (.cons (.atom (.symbol s)) (.cons arg .nil)) from rfl] at h
    unfold evalOptStep at h
    simp only [Symbol.isNamed, SExpr.toList?] at h
    obtain ⟨hq, hi, hl, hls⟩ := h_not_special
    simp only [Symbol.isNamed] at hq hi hl hls
    simp only [hq, hi, hl, hls, Bool.or_eq_true, Bool.false_eq_true, or_self,
               ↓reduceIte] at h
    simp [List.mapM, List.mapM.loop, hu] at h

/-- `evalOpt_app1_arg`, lifted to eventual convergence: if the application
    converges (to a fixed value), the argument converges at every sufficiently
    large fuel (value possibly per-fuel — `conv_fix`/`dis_*` re-fix it). -/
theorem conv_arg1_of_conv_app (w : World) (env : Env) (s : Symbol) (arg v : SExpr)
    (h_not_special : s.isNamed "QUOTE" = false ∧ s.isNamed "IF" = false ∧
                     s.isNamed "LET" = false ∧ s.isNamed "LET*" = false)
    (h : ∃ N, ∀ f ≥ N, evalOpt f w env (.cons (.atom (.symbol s)) (.cons arg .nil)) = some v) :
    ∃ N, ∀ f ≥ N, ∃ u, evalOpt f w env arg = some u := by
  obtain ⟨N, hN⟩ := h
  exact ⟨N, fun f hf => evalOpt_app1_arg f w env s arg v h_not_special
    (hN (f + 1) (by omega))⟩

/-- T7c: Number literal evaluates to itself. -/
theorem evalOpt_number (f : Nat) (w : World) (env : Env) (n : Number) :
    evalOpt (f + 1) w env (.atom (.number n)) = some (.atom (.number n)) := by
  simp [evalOpt, evalOptStep]

/-- T7d: Nil evaluates to nil. -/
theorem evalOpt_nil (f : Nat) (w : World) (env : Env) :
    evalOpt (f + 1) w env .nil = some .nil := by
  simp [evalOpt, evalOptStep]

/-- T4a: Definition expansion for a 1-arg user-defined function. -/
theorem evalOpt_defn_1 (f : Nat) (w : World) (env : Env)
    (s : Symbol) (arg : SExpr) (av : SExpr)
    (formal : Symbol) (body : SExpr)
    (h_not_special : s.isNamed "QUOTE" = false ∧ s.isNamed "IF" = false ∧
                     s.isNamed "LET" = false ∧ s.isNamed "LET*" = false)
    (h_def : w.defs.get? s = some ([formal], body))
    (h_arg : evalOpt f w env arg = some av) :
    evalOpt (f + 1) w env (.cons (.atom (.symbol s)) (.cons arg .nil))
    = evalOpt f w (bindArgs [formal] [av]) body := by
  show evalOptStep (evalOpt f) w env _ = _
  unfold evalOptStep
  simp only [Symbol.isNamed, SExpr.toList?]
  obtain ⟨hq, hi, hl, hls⟩ := h_not_special
  simp only [Symbol.isNamed] at hq hi hl hls
  simp only [hq, hi, hl, hls, Bool.or_eq_true, Bool.false_eq_true, or_self, ↓reduceIte]
  show (do
    let argVals ← [arg].mapM (evalOpt f w env ·)
    match w.defs.get? s with
    | some (formals, body) =>
      if formals.length = argVals.length then evalOpt f w (bindArgs formals argVals) body
      else none
    | none => callBuiltinSym s argVals) = _
  simp only [List.mapM, List.mapM.loop, h_arg, List.reverse, List.reverseAux,
             Option.pure_def, h_def]
  rfl

/-- T4b: Definition expansion for a 2-arg user-defined function. -/
theorem evalOpt_defn_2 (f : Nat) (w : World) (env : Env)
    (s : Symbol) (arg1 arg2 : SExpr) (av1 av2 : SExpr)
    (formal1 formal2 : Symbol) (body : SExpr)
    (h_not_special : s.isNamed "QUOTE" = false ∧ s.isNamed "IF" = false ∧
                     s.isNamed "LET" = false ∧ s.isNamed "LET*" = false)
    (h_def : w.defs.get? s = some ([formal1, formal2], body))
    (h_arg1 : evalOpt f w env arg1 = some av1)
    (h_arg2 : evalOpt f w env arg2 = some av2) :
    evalOpt (f + 1) w env (.cons (.atom (.symbol s)) (.cons arg1 (.cons arg2 .nil)))
    = evalOpt f w (bindArgs [formal1, formal2] [av1, av2]) body := by
  show evalOptStep (evalOpt f) w env _ = _
  unfold evalOptStep
  simp only [Symbol.isNamed, SExpr.toList?]
  obtain ⟨hq, hi, hl, hls⟩ := h_not_special
  simp only [Symbol.isNamed] at hq hi hl hls
  simp only [hq, hi, hl, hls, Bool.or_eq_true, Bool.false_eq_true, or_self, ↓reduceIte]
  show (do
    let argVals ← [arg1, arg2].mapM (evalOpt f w env ·)
    match w.defs.get? s with
    | some (formals, body) =>
      if formals.length = argVals.length then evalOpt f w (bindArgs formals argVals) body
      else none
    | none => callBuiltinSym s argVals) = _
  simp only [List.mapM, List.mapM.loop, h_arg1, h_arg2, List.reverse, List.reverseAux,
             Option.pure_def, h_def]
  rfl

/-- T4c: Definition expansion for a 3-arg user-defined function. -/
theorem evalOpt_defn_3 (f : Nat) (w : World) (env : Env)
    (s : Symbol) (arg1 arg2 arg3 : SExpr) (av1 av2 av3 : SExpr)
    (formal1 formal2 formal3 : Symbol) (body : SExpr)
    (h_not_special : s.isNamed "QUOTE" = false ∧ s.isNamed "IF" = false ∧
                     s.isNamed "LET" = false ∧ s.isNamed "LET*" = false)
    (h_def : w.defs.get? s = some ([formal1, formal2, formal3], body))
    (h_arg1 : evalOpt f w env arg1 = some av1)
    (h_arg2 : evalOpt f w env arg2 = some av2)
    (h_arg3 : evalOpt f w env arg3 = some av3) :
    evalOpt (f + 1) w env
      (.cons (.atom (.symbol s)) (.cons arg1 (.cons arg2 (.cons arg3 .nil))))
    = evalOpt f w (bindArgs [formal1, formal2, formal3] [av1, av2, av3]) body := by
  show evalOptStep (evalOpt f) w env _ = _
  unfold evalOptStep
  simp only [Symbol.isNamed, SExpr.toList?]
  obtain ⟨hq, hi, hl, hls⟩ := h_not_special
  simp only [Symbol.isNamed] at hq hi hl hls
  simp only [hq, hi, hl, hls, Bool.or_eq_true, Bool.false_eq_true, or_self, ↓reduceIte]
  show (do
    let argVals ← [arg1, arg2, arg3].mapM (evalOpt f w env ·)
    match w.defs.get? s with
    | some (formals, body) =>
      if formals.length = argVals.length then evalOpt f w (bindArgs formals argVals) body
      else none
    | none => callBuiltinSym s argVals) = _
  simp only [List.mapM, List.mapM.loop, h_arg1, h_arg2, h_arg3, List.reverse,
             List.reverseAux, Option.pure_def, h_def]
  rfl

/-! ## Layer 1b: Arity-specific congruence (faithful T1 replacement)

  ACL2's rewriting lifts a subterm rewrite through the surrounding term by
  *congruence*: if a sub-expression `a` rewrites to `a'`, then `(fn … a …)`
  rewrites to `(fn … a' …)`. We replay this with one congruence lemma per
  application shape (unary / binary-left / binary-right). Each is provable
  directly from `evalOptStep`: a non-special application's value depends on
  its argument expression only through that argument's evaluation, so equal
  argument-evaluations give equal application-evaluations — UNCONDITIONALLY
  (no convergence side-condition). This is the deterministic, sorry-free
  congruence the driver uses to lift a rule's value-equality through the
  surrounding term (replacing the deleted generic-context machinery). -/

/-- One-step unary congruence: `(fn a)` and `(fn a')` agree at `f+1`
    whenever `a` and `a'` agree at `f`. -/
theorem evalOpt_congr_unary_step (f : Nat) (w : World) (env : Env)
    (fn : Symbol) (a a' : SExpr)
    (h_ns : fn.isNamed "QUOTE" = false ∧ fn.isNamed "IF" = false ∧
            fn.isNamed "LET" = false ∧ fn.isNamed "LET*" = false)
    (h : evalOpt f w env a = evalOpt f w env a') :
    evalOpt (f + 1) w env (.cons (.atom (.symbol fn)) (.cons a .nil))
    = evalOpt (f + 1) w env (.cons (.atom (.symbol fn)) (.cons a' .nil)) := by
  show evalOptStep (evalOpt f) w env _ = evalOptStep (evalOpt f) w env _
  unfold evalOptStep
  simp only [Symbol.isNamed, SExpr.toList?]
  obtain ⟨hq, hi, hl, hls⟩ := h_ns
  simp only [Symbol.isNamed] at hq hi hl hls
  simp only [hq, hi, hl, hls, Bool.or_eq_true, Bool.false_eq_true, or_self, ↓reduceIte]
  show (do
    let argVals ← [a].mapM (evalOpt f w env ·)
    match w.defs.get? fn with
    | some (formals, body) =>
      if formals.length = argVals.length then evalOpt f w (bindArgs formals argVals) body
      else none
    | none => callBuiltinSym fn argVals) = (do
    let argVals ← [a'].mapM (evalOpt f w env ·)
    match w.defs.get? fn with
    | some (formals, body) =>
      if formals.length = argVals.length then evalOpt f w (bindArgs formals argVals) body
      else none
    | none => callBuiltinSym fn argVals)
  simp only [List.mapM_cons, List.mapM_nil, bind_assoc, pure_bind, h]

/-- One-step binary left-congruence: `(fn a b)` and `(fn a' b)` agree at `f+1`
    whenever `a` and `a'` agree at `f`. -/
theorem evalOpt_congr_binary_left_step (f : Nat) (w : World) (env : Env)
    (fn : Symbol) (a a' b : SExpr)
    (h_ns : fn.isNamed "QUOTE" = false ∧ fn.isNamed "IF" = false ∧
            fn.isNamed "LET" = false ∧ fn.isNamed "LET*" = false)
    (h : evalOpt f w env a = evalOpt f w env a') :
    evalOpt (f + 1) w env (.cons (.atom (.symbol fn)) (.cons a (.cons b .nil)))
    = evalOpt (f + 1) w env (.cons (.atom (.symbol fn)) (.cons a' (.cons b .nil))) := by
  show evalOptStep (evalOpt f) w env _ = evalOptStep (evalOpt f) w env _
  unfold evalOptStep
  simp only [Symbol.isNamed, SExpr.toList?]
  obtain ⟨hq, hi, hl, hls⟩ := h_ns
  simp only [Symbol.isNamed] at hq hi hl hls
  simp only [hq, hi, hl, hls, Bool.or_eq_true, Bool.false_eq_true, or_self, ↓reduceIte]
  show (do
    let argVals ← [a, b].mapM (evalOpt f w env ·)
    match w.defs.get? fn with
    | some (formals, body) =>
      if formals.length = argVals.length then evalOpt f w (bindArgs formals argVals) body
      else none
    | none => callBuiltinSym fn argVals) = (do
    let argVals ← [a', b].mapM (evalOpt f w env ·)
    match w.defs.get? fn with
    | some (formals, body) =>
      if formals.length = argVals.length then evalOpt f w (bindArgs formals argVals) body
      else none
    | none => callBuiltinSym fn argVals)
  simp only [List.mapM_cons, List.mapM_nil, bind_assoc, pure_bind, h]

/-- One-step binary right-congruence: `(fn a b)` and `(fn a b')` agree at `f+1`
    whenever `b` and `b'` agree at `f`. -/
theorem evalOpt_congr_binary_right_step (f : Nat) (w : World) (env : Env)
    (fn : Symbol) (a b b' : SExpr)
    (h_ns : fn.isNamed "QUOTE" = false ∧ fn.isNamed "IF" = false ∧
            fn.isNamed "LET" = false ∧ fn.isNamed "LET*" = false)
    (h : evalOpt f w env b = evalOpt f w env b') :
    evalOpt (f + 1) w env (.cons (.atom (.symbol fn)) (.cons a (.cons b .nil)))
    = evalOpt (f + 1) w env (.cons (.atom (.symbol fn)) (.cons a (.cons b' .nil))) := by
  show evalOptStep (evalOpt f) w env _ = evalOptStep (evalOpt f) w env _
  unfold evalOptStep
  simp only [Symbol.isNamed, SExpr.toList?]
  obtain ⟨hq, hi, hl, hls⟩ := h_ns
  simp only [Symbol.isNamed] at hq hi hl hls
  simp only [hq, hi, hl, hls, Bool.or_eq_true, Bool.false_eq_true, or_self, ↓reduceIte]
  show (do
    let argVals ← [a, b].mapM (evalOpt f w env ·)
    match w.defs.get? fn with
    | some (formals, body) =>
      if formals.length = argVals.length then evalOpt f w (bindArgs formals argVals) body
      else none
    | none => callBuiltinSym fn argVals) = (do
    let argVals ← [a, b'].mapM (evalOpt f w env ·)
    match w.defs.get? fn with
    | some (formals, body) =>
      if formals.length = argVals.length then evalOpt f w (bindArgs formals argVals) body
      else none
    | none => callBuiltinSym fn argVals)
  simp only [List.mapM_cons, List.mapM_nil, bind_assoc, pure_bind, h]

/-- Fuel-existential unary congruence (for chaining with `fuel_chain_eq`). -/
theorem evalOpt_congr_unary (w : World) (env : Env)
    (fn : Symbol) (a a' : SExpr)
    (h_ns : fn.isNamed "QUOTE" = false ∧ fn.isNamed "IF" = false ∧
            fn.isNamed "LET" = false ∧ fn.isNamed "LET*" = false)
    (h : ∃ N, ∀ f ≥ N, evalOpt f w env a = evalOpt f w env a') :
    ∃ N, ∀ f ≥ N,
      evalOpt f w env (.cons (.atom (.symbol fn)) (.cons a .nil))
      = evalOpt f w env (.cons (.atom (.symbol fn)) (.cons a' .nil)) := by
  obtain ⟨N, hN⟩ := h
  refine ⟨N + 1, fun f hf => ?_⟩
  match f with
  | f + 1 => exact evalOpt_congr_unary_step f w env fn a a' h_ns (hN f (by omega))

/-- Fuel-existential binary left-congruence. -/
theorem evalOpt_congr_binary_left (w : World) (env : Env)
    (fn : Symbol) (a a' b : SExpr)
    (h_ns : fn.isNamed "QUOTE" = false ∧ fn.isNamed "IF" = false ∧
            fn.isNamed "LET" = false ∧ fn.isNamed "LET*" = false)
    (h : ∃ N, ∀ f ≥ N, evalOpt f w env a = evalOpt f w env a') :
    ∃ N, ∀ f ≥ N,
      evalOpt f w env (.cons (.atom (.symbol fn)) (.cons a (.cons b .nil)))
      = evalOpt f w env (.cons (.atom (.symbol fn)) (.cons a' (.cons b .nil))) := by
  obtain ⟨N, hN⟩ := h
  refine ⟨N + 1, fun f hf => ?_⟩
  match f with
  | f + 1 => exact evalOpt_congr_binary_left_step f w env fn a a' b h_ns (hN f (by omega))

/-- Fuel-existential binary right-congruence. -/
theorem evalOpt_congr_binary_right (w : World) (env : Env)
    (fn : Symbol) (a b b' : SExpr)
    (h_ns : fn.isNamed "QUOTE" = false ∧ fn.isNamed "IF" = false ∧
            fn.isNamed "LET" = false ∧ fn.isNamed "LET*" = false)
    (h : ∃ N, ∀ f ≥ N, evalOpt f w env b = evalOpt f w env b') :
    ∃ N, ∀ f ≥ N,
      evalOpt f w env (.cons (.atom (.symbol fn)) (.cons a (.cons b .nil)))
      = evalOpt f w env (.cons (.atom (.symbol fn)) (.cons a (.cons b' .nil))) := by
  obtain ⟨N, hN⟩ := h
  refine ⟨N + 1, fun f hf => ?_⟩
  match f with
  | f + 1 => exact evalOpt_congr_binary_right_step f w env fn a b b' h_ns (hN f (by omega))

/-- One-step STRICT ternary congruence, arg 1. `h_ns` excludes `IF` (the lazy
    arity-3 special form), so the strict argument-evaluation path applies. -/
theorem evalOpt_congr_ternary1_step (f : Nat) (w : World) (env : Env)
    (fn : Symbol) (a a' b c : SExpr)
    (h_ns : fn.isNamed "QUOTE" = false ∧ fn.isNamed "IF" = false ∧
            fn.isNamed "LET" = false ∧ fn.isNamed "LET*" = false)
    (h : evalOpt f w env a = evalOpt f w env a') :
    evalOpt (f + 1) w env (.cons (.atom (.symbol fn)) (.cons a (.cons b (.cons c .nil))))
    = evalOpt (f + 1) w env (.cons (.atom (.symbol fn)) (.cons a' (.cons b (.cons c .nil)))) := by
  show evalOptStep (evalOpt f) w env _ = evalOptStep (evalOpt f) w env _
  unfold evalOptStep
  simp only [Symbol.isNamed, SExpr.toList?]
  obtain ⟨hq, hi, hl, hls⟩ := h_ns
  simp only [Symbol.isNamed] at hq hi hl hls
  simp only [hq, hi, hl, hls, Bool.or_eq_true, Bool.false_eq_true, or_self, ↓reduceIte]
  show (do
    let argVals ← [a, b, c].mapM (evalOpt f w env ·)
    match w.defs.get? fn with
    | some (formals, body) =>
      if formals.length = argVals.length then evalOpt f w (bindArgs formals argVals) body
      else none
    | none => callBuiltinSym fn argVals) = (do
    let argVals ← [a', b, c].mapM (evalOpt f w env ·)
    match w.defs.get? fn with
    | some (formals, body) =>
      if formals.length = argVals.length then evalOpt f w (bindArgs formals argVals) body
      else none
    | none => callBuiltinSym fn argVals)
  simp only [List.mapM_cons, List.mapM_nil, bind_assoc, pure_bind, h]

/-- One-step STRICT ternary congruence, arg 2. -/
theorem evalOpt_congr_ternary2_step (f : Nat) (w : World) (env : Env)
    (fn : Symbol) (a b b' c : SExpr)
    (h_ns : fn.isNamed "QUOTE" = false ∧ fn.isNamed "IF" = false ∧
            fn.isNamed "LET" = false ∧ fn.isNamed "LET*" = false)
    (h : evalOpt f w env b = evalOpt f w env b') :
    evalOpt (f + 1) w env (.cons (.atom (.symbol fn)) (.cons a (.cons b (.cons c .nil))))
    = evalOpt (f + 1) w env (.cons (.atom (.symbol fn)) (.cons a (.cons b' (.cons c .nil)))) := by
  show evalOptStep (evalOpt f) w env _ = evalOptStep (evalOpt f) w env _
  unfold evalOptStep
  simp only [Symbol.isNamed, SExpr.toList?]
  obtain ⟨hq, hi, hl, hls⟩ := h_ns
  simp only [Symbol.isNamed] at hq hi hl hls
  simp only [hq, hi, hl, hls, Bool.or_eq_true, Bool.false_eq_true, or_self, ↓reduceIte]
  show (do
    let argVals ← [a, b, c].mapM (evalOpt f w env ·)
    match w.defs.get? fn with
    | some (formals, body) =>
      if formals.length = argVals.length then evalOpt f w (bindArgs formals argVals) body
      else none
    | none => callBuiltinSym fn argVals) = (do
    let argVals ← [a, b', c].mapM (evalOpt f w env ·)
    match w.defs.get? fn with
    | some (formals, body) =>
      if formals.length = argVals.length then evalOpt f w (bindArgs formals argVals) body
      else none
    | none => callBuiltinSym fn argVals)
  simp only [List.mapM_cons, List.mapM_nil, bind_assoc, pure_bind, h]

/-- One-step STRICT ternary congruence, arg 3. -/
theorem evalOpt_congr_ternary3_step (f : Nat) (w : World) (env : Env)
    (fn : Symbol) (a b c c' : SExpr)
    (h_ns : fn.isNamed "QUOTE" = false ∧ fn.isNamed "IF" = false ∧
            fn.isNamed "LET" = false ∧ fn.isNamed "LET*" = false)
    (h : evalOpt f w env c = evalOpt f w env c') :
    evalOpt (f + 1) w env (.cons (.atom (.symbol fn)) (.cons a (.cons b (.cons c .nil))))
    = evalOpt (f + 1) w env (.cons (.atom (.symbol fn)) (.cons a (.cons b (.cons c' .nil)))) := by
  show evalOptStep (evalOpt f) w env _ = evalOptStep (evalOpt f) w env _
  unfold evalOptStep
  simp only [Symbol.isNamed, SExpr.toList?]
  obtain ⟨hq, hi, hl, hls⟩ := h_ns
  simp only [Symbol.isNamed] at hq hi hl hls
  simp only [hq, hi, hl, hls, Bool.or_eq_true, Bool.false_eq_true, or_self, ↓reduceIte]
  show (do
    let argVals ← [a, b, c].mapM (evalOpt f w env ·)
    match w.defs.get? fn with
    | some (formals, body) =>
      if formals.length = argVals.length then evalOpt f w (bindArgs formals argVals) body
      else none
    | none => callBuiltinSym fn argVals) = (do
    let argVals ← [a, b, c'].mapM (evalOpt f w env ·)
    match w.defs.get? fn with
    | some (formals, body) =>
      if formals.length = argVals.length then evalOpt f w (bindArgs formals argVals) body
      else none
    | none => callBuiltinSym fn argVals)
  simp only [List.mapM_cons, List.mapM_nil, bind_assoc, pure_bind, h]

/-- Fuel-existential strict ternary congruence, arg 1 (non-IF arity-3 heads). -/
theorem evalOpt_congr_ternary1 (w : World) (env : Env)
    (fn : Symbol) (a a' b c : SExpr)
    (h_ns : fn.isNamed "QUOTE" = false ∧ fn.isNamed "IF" = false ∧
            fn.isNamed "LET" = false ∧ fn.isNamed "LET*" = false)
    (h : ∃ N, ∀ f ≥ N, evalOpt f w env a = evalOpt f w env a') :
    ∃ N, ∀ f ≥ N,
      evalOpt f w env (.cons (.atom (.symbol fn)) (.cons a (.cons b (.cons c .nil))))
      = evalOpt f w env (.cons (.atom (.symbol fn)) (.cons a' (.cons b (.cons c .nil)))) := by
  obtain ⟨N, hN⟩ := h
  refine ⟨N + 1, fun f hf => ?_⟩
  match f with
  | f + 1 => exact evalOpt_congr_ternary1_step f w env fn a a' b c h_ns (hN f (by omega))

/-- Fuel-existential strict ternary congruence, arg 2. -/
theorem evalOpt_congr_ternary2 (w : World) (env : Env)
    (fn : Symbol) (a b b' c : SExpr)
    (h_ns : fn.isNamed "QUOTE" = false ∧ fn.isNamed "IF" = false ∧
            fn.isNamed "LET" = false ∧ fn.isNamed "LET*" = false)
    (h : ∃ N, ∀ f ≥ N, evalOpt f w env b = evalOpt f w env b') :
    ∃ N, ∀ f ≥ N,
      evalOpt f w env (.cons (.atom (.symbol fn)) (.cons a (.cons b (.cons c .nil))))
      = evalOpt f w env (.cons (.atom (.symbol fn)) (.cons a (.cons b' (.cons c .nil)))) := by
  obtain ⟨N, hN⟩ := h
  refine ⟨N + 1, fun f hf => ?_⟩
  match f with
  | f + 1 => exact evalOpt_congr_ternary2_step f w env fn a b b' c h_ns (hN f (by omega))

/-- Fuel-existential strict ternary congruence, arg 3. -/
theorem evalOpt_congr_ternary3 (w : World) (env : Env)
    (fn : Symbol) (a b c c' : SExpr)
    (h_ns : fn.isNamed "QUOTE" = false ∧ fn.isNamed "IF" = false ∧
            fn.isNamed "LET" = false ∧ fn.isNamed "LET*" = false)
    (h : ∃ N, ∀ f ≥ N, evalOpt f w env c = evalOpt f w env c') :
    ∃ N, ∀ f ≥ N,
      evalOpt f w env (.cons (.atom (.symbol fn)) (.cons a (.cons b (.cons c .nil))))
      = evalOpt f w env (.cons (.atom (.symbol fn)) (.cons a (.cons b (.cons c' .nil)))) := by
  obtain ⟨N, hN⟩ := h
  refine ⟨N + 1, fun f hf => ?_⟩
  match f with
  | f + 1 => exact evalOpt_congr_ternary3_step f w env fn a b c c' h_ns (hN f (by omega))

/-! ## Free-variable congruence (relate a function body's `bindArgs` env to the
    caller env on the term's free variables)

  Ported from the prior hand-proof branch (sorry-free there); the call-case
  `show` is adapted to the current `callBuiltin : … → Option SExpr` shape. Used by
  the step case to relate `evalOpt … (bindArgs …) body` (after a definition
  unfold) back to `evalOpt … e body` — both read the env only at the body's free
  variables, which agree. -/

/-! Free variables of a term that `evalOpt` may read. Head symbols and `quote`
    bodies are not reads. (Over-approximates inside LET; combined with `WellScoped`.)

    INVARIANT (unconditional — S2 audit F1, 2026-07-25): `freeVars` OVER-
    approximates the ambient-env reads of EVERY term, `WellScoped` or not. Several
    driver gates (`replayExecGround`'s closedness check, the TP `liftable`
    filter, the DP variable collection) read `freeVars` standalone, with no
    `WellScoped` companion — an under-approximation there mis-states facts. So the
    lambda arm keeps the body's residual (formal-filtered) free variables:
    on a `WellScoped`-certified application the residual is `[]` and the arm
    degenerates to the actuals (see `freeVars_lam_closed`). -/
mutual
def freeVars : SExpr → List Symbol
  | .atom (.symbol s) => [s]
  | .cons (.atom (.symbol q)) rest => if q.isNamed "QUOTE" then [] else freeVarsSpine rest
  -- LAMBDA application (the translated `let`, S2 2026-07-24): the ACTUALS
  -- are read from the ambient env, plus any body variable NOT bound by the
  -- binder's formals (none, when `WellScoped` holds; a malformed formals list
  -- filters nothing — over-approximation is the safe direction). This arm
  -- also matches a cons head that is not a LAMBDA; there `evalOpt` is
  -- `none` in every env, so any over-approximation is sound.
  | .cons (.cons (.atom (.symbol _)) (.cons formalsE (.cons lamBody .nil))) argsExpr =>
      (match lamFormals? formalsE with
       | some fs => (freeVars lamBody).filter (fun s => !fs.contains s)
       | none => freeVars lamBody) ++ freeVarsSpine argsExpr
  | _ => []
def freeVarsSpine : SExpr → List Symbol
  | .cons a rest => freeVars a ++ freeVarsSpine rest
  | _ => []
end

/-! A term whose evaluation reads the ambient env only at `freeVars`, and in
    which `substTerm` may therefore substitute without capture: no surface
    LET/LET*, no bare LAMBDA in term position, and every LAMBDA application
    well-formed with a body closed under its own formals. (Renamed from the
    pre-S2 `NoLet` once the predicate began ADMITTING a binding form —
    end-of-arc cleanup, 2026-07-25.) -/
mutual
def WellScoped : SExpr → Bool
  | .cons (.atom (.symbol q)) rest =>
      -- a BARE `(LAMBDA formals body)` in term position is rejected too
      -- (S2 audit F2, 2026-07-25): it is not an evaluable term, and blessing
      -- it would let `substTerm` rewrite into its FORMALS list. Only the
      -- APPLIED form (the cons-headed arm below) is a translated `let`.
      if q.isNamed "LET" || q.isNamed "LET*" || q.isNamed "LAMBDA" then false
      else if q.isNamed "QUOTE" then true else WellScopedSpine rest
  -- a LAMBDA application IS a translated `let` (S2 2026-07-24). Admitted
  -- exactly when ACL2's own translate invariant holds — well-formed formals
  -- and a body whose free variables are all formals — which is what makes
  -- the binder invisible to the two lemmas below: `substTerm` rewrites only
  -- the actuals, and the free-variable congruence needs the body to read
  -- nothing but the formals (bound identically under either env).
  | .cons (.cons (.atom (.symbol lam)) (.cons formalsE (.cons lamBody .nil))) argsExpr =>
      lam.isNamed "LAMBDA"
        && (match lamFormals? formalsE with
            | some formals => (freeVars lamBody).all (fun s => formals.contains s)
            | none => false)
        && WellScoped lamBody && WellScopedSpine argsExpr
  -- any other cons head is not an application `evalOpt` can run
  | .cons (.cons _ _) _ => false
  | _ => true
def WellScopedSpine : SExpr → Bool
  | .cons a rest => WellScoped a && WellScopedSpine rest
  | _ => true
end

/-- `mapM` agrees when the functions agree on every list element. -/
theorem mapM_congr_mem {g1 g2 : SExpr → Option SExpr} :
    ∀ {l : List SExpr}, (∀ a ∈ l, g1 a = g2 a) → l.mapM g1 = l.mapM g2
  | [], _ => rfl
  | x :: xs, h => by
    simp only [List.mapM_cons, h x (List.mem_cons_self ..),
      mapM_congr_mem (fun a ha => h a (List.mem_cons_of_mem _ ha))]

/-- The spine's free vars are the union of its elements' free vars. -/
theorem freeVarsSpine_eq : ∀ {argsExpr : SExpr} {args : List SExpr},
    argsExpr.toList? = some args → freeVarsSpine argsExpr = args.flatMap freeVars
  | .nil, _, h => by simp_all [SExpr.toList?, freeVarsSpine]
  | .atom _, _, h => by simp_all [SExpr.toList?]
  | .cons hd tl, args, h => by
      simp only [SExpr.toList?] at h
      match htl : tl.toList? with
      | some rest =>
        simp only [htl, bind, Option.bind, Option.some.injEq] at h
        subst_vars
        simp [freeVarsSpine, List.flatMap_cons, freeVarsSpine_eq htl]
      | none => simp [htl, bind, Option.bind] at h

/-- An element of an argument spine's `toList?` has its free vars within the
    spine's free vars. -/
theorem freeVars_subset_spine {a : SExpr} {s : Symbol} {argsExpr : SExpr} {args : List SExpr}
    (h : argsExpr.toList? = some args) (ha : a ∈ args) (hs : s ∈ freeVars a) :
    s ∈ freeVarsSpine argsExpr := by
  rw [freeVarsSpine_eq h]; exact List.mem_flatMap.mpr ⟨a, ha, hs⟩

/-- If a spine is LET-free, so is each of its `toList?` elements. -/
theorem WellScoped_of_mem_spine : ∀ {argsExpr : SExpr} {args : List SExpr},
    argsExpr.toList? = some args → WellScopedSpine argsExpr = true → ∀ a ∈ args, WellScoped a = true
  | .nil, _, h, _ => by simp_all [SExpr.toList?]
  | .atom _, _, h, _ => by simp_all [SExpr.toList?]
  | .cons hd tl, args, h, hnl => by
      simp only [SExpr.toList?] at h
      match htl : tl.toList? with
      | some rest =>
        simp only [htl, bind, Option.bind, Option.some.injEq] at h
        subst_vars
        simp only [WellScopedSpine, Bool.and_eq_true] at hnl
        intro a ha
        rcases List.mem_cons.mp ha with rfl | ha'
        · exact hnl.1
        · exact WellScoped_of_mem_spine htl hnl.2 a ha'
      | none => simp [htl, bind, Option.bind] at h

/-! ### Lambda-application (translated `let`) shape lemmas

  The four induction lemmas below all reach the cons-headed case; `WellScoped`
  admits exactly one shape there (a well-formed LAMBDA whose body is closed
  under its formals), so the case analysis is factored out once. -/

/-- `WellScoped` admits a cons head only in the translated-lambda shape. -/
theorem WellScoped_cons_cons : ∀ {a b argsExpr : SExpr},
    WellScoped (.cons (.cons a b) argsExpr) = true →
    ∃ (lam : Symbol) (formalsE lamBody : SExpr),
      a = .atom (.symbol lam) ∧ b = .cons formalsE (.cons lamBody .nil)
  | .nil, _, _, h => absurd h (by simp [WellScoped])
  | .atom (.number _), _, _, h => absurd h (by simp [WellScoped])
  | .atom (.string _), _, _, h => absurd h (by simp [WellScoped])
  | .atom (.keyword _), _, _, h => absurd h (by simp [WellScoped])
  | .atom (.char _), _, _, h => absurd h (by simp [WellScoped])
  | .cons _ _, _, _, h => absurd h (by simp [WellScoped])
  | .atom (.symbol _), .nil, _, h => absurd h (by simp [WellScoped])
  | .atom (.symbol _), .atom _, _, h => absurd h (by simp [WellScoped])
  | .atom (.symbol _), .cons _ .nil, _, h => absurd h (by simp [WellScoped])
  | .atom (.symbol _), .cons _ (.atom _), _, h => absurd h (by simp [WellScoped])
  | .atom (.symbol _), .cons _ (.cons _ (.atom _)), _, h => absurd h (by simp [WellScoped])
  | .atom (.symbol _), .cons _ (.cons _ (.cons _ _)), _, h => absurd h (by simp [WellScoped])
  | .atom (.symbol _), .cons _ (.cons _ .nil), _, _ => ⟨_, _, _, rfl, rfl⟩

/-- The four facts `WellScoped` certifies about a translated-lambda application:
    the head really is `LAMBDA`, its formals are well-formed, the body reads
    only those formals and is itself regular, and the actuals are regular. -/
theorem WellScoped_lam_parts {lam : Symbol} {formalsE lamBody argsExpr : SExpr}
    (h : WellScoped (.cons (.cons (.atom (.symbol lam))
          (.cons formalsE (.cons lamBody .nil))) argsExpr) = true) :
    lam.isNamed "LAMBDA" = true ∧
    (∃ formals, lamFormals? formalsE = some formals ∧ ∀ s ∈ freeVars lamBody, s ∈ formals) ∧
    WellScoped lamBody = true ∧ WellScopedSpine argsExpr = true := by
  rw [WellScoped] at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  refine ⟨h1, ?_, h3, h4⟩
  cases hf : lamFormals? formalsE with
  | none => rw [hf] at h2; exact absurd h2 (by simp)
  | some formals =>
    rw [hf] at h2
    exact ⟨formals, rfl, fun s hs => by
      have := (List.all_eq_true.mp h2) s hs
      simpa using this⟩

/-- Split a symbol-headed `WellScoped` fact (non-QUOTE head): the head is none of
    the rejected binder names, and the argument spine is regular. -/
theorem WellScoped_sym_parts {q : Symbol} {rest : SExpr}
    (h : WellScoped (.cons (.atom (.symbol q)) rest) = true)
    (hq : q.isNamed "QUOTE" = false) :
    (q.isNamed "LET" || q.isNamed "LET*") = false ∧ q.isNamed "LAMBDA" = false ∧
    WellScopedSpine rest = true := by
  rw [WellScoped] at h
  by_cases hb : (q.isNamed "LET" || q.isNamed "LET*" || q.isNamed "LAMBDA") = true
  · rw [ite_eq_left hb] at h; exact absurd h (by simp)
  · have hb' : (q.isNamed "LET" = false ∧ q.isNamed "LET*" = false) ∧
        q.isNamed "LAMBDA" = false := by
      simpa [Bool.or_eq_true, not_or] using hb
    rw [ite_eq_right hb, ite_eq_right (by simp [hq])] at h
    exact ⟨by simp [hb'.1.1, hb'.1.2], hb'.2, h⟩

/-- `freeVars` of a CLOSED lambda application (the shape `WellScoped` certifies):
    the body's residual free variables filter to nothing, leaving the ACTUALS. -/
theorem freeVars_lam_closed {lam : Symbol} {formalsE lamBody argsExpr : SExpr}
    {formals : List Symbol}
    (hform : lamFormals? formalsE = some formals)
    (hclosed : ∀ s ∈ freeVars lamBody, s ∈ formals) :
    freeVars (.cons (.cons (.atom (.symbol lam))
      (.cons formalsE (.cons lamBody .nil))) argsExpr) = freeVarsSpine argsExpr := by
  show (match lamFormals? formalsE with
        | some fs => (freeVars lamBody).filter (fun s => !fs.contains s)
        | none => freeVars lamBody) ++ freeVarsSpine argsExpr = freeVarsSpine argsExpr
  rw [hform]
  have hnil : (freeVars lamBody).filter (fun s => !formals.contains s) = [] := by
    rw [List.filter_eq_nil_iff]
    intro s hs
    simpa using hclosed s hs
  simp only [hnil, List.nil_append]

/-- Two envs that agree at `s` evaluate the variable `s` identically. -/
theorem evalOpt_symbol_of_get (f : Nat) (w : World) (e1 e2 : Env) (s : Symbol)
    (h : e1.get? s = e2.get? s) :
    evalOpt (f + 1) w e1 (.atom (.symbol s)) = evalOpt (f + 1) w e2 (.atom (.symbol s)) := by
  simp only [evalOpt, evalOptStep, h]

/-- A bare symbol that is not a legal variable evaluates identically in any
    two envs: the environment is not consulted for it. -/
theorem evalOpt_symbol_not_var (f : Nat) (w : World) (e1 e2 : Env) (s : Symbol)
    (h : legalVariable s = false) :
    evalOpt (f + 1) w e1 (.atom (.symbol s)) = evalOpt (f + 1) w e2 (.atom (.symbol s)) := by
  simp [evalOpt, evalOptStep, h]

/-- A bare symbol that evaluates to `v` in `e1` evaluates identically in an
    `e2` that binds it to `v`: a legal variable by its binding, any other
    symbol because the environment is not consulted. (No legal-variable
    hypothesis: the two cases cover every symbol.) -/
theorem evalOpt_symbol_of_bind (w : World) (e1 e2 : Env) (s : Symbol) (v : SExpr)
    (hbind : evalOpt 1 w e1 (.atom (.symbol s)) = some v) (hget : e2.get? s = some v) :
    evalOpt 1 w e1 (.atom (.symbol s)) = evalOpt 1 w e2 (.atom (.symbol s)) := by
  cases hlv : legalVariable s with
  | true => exact hbind.trans (evalOpt_var 0 w e2 s v hget hlv).symm
  | false => exact evalOpt_symbol_not_var 0 w e1 e2 s hlv

/-- Two envs extended by the SAME formals↦values agree at every formal,
    whatever their bases — the scoping fact that makes a closed lambda body
    base-env-independent. -/
theorem bindArgsOver_get_of_mem (s : Symbol) :
    ∀ (formals : List Symbol) (vals : List SExpr), formals.length = vals.length →
      s ∈ formals → ∀ (e1 e2 : Env),
        (bindArgsOver e1 formals vals).get? s = (bindArgsOver e2 formals vals).get? s
  | [], _, _, hs, _, _ => absurd hs (by simp)
  | _ :: _, [], hlen, _, _, _ => by simp at hlen
  | f :: fs, v :: vs, hlen, hs, e1, e2 => by
      show ((bindArgsOver e1 fs vs).insert f v).get? s
         = ((bindArgsOver e2 fs vs).insert f v).get? s
      rw [Env.get?_insert, Env.get?_insert]
      by_cases h : s = f
      · simp [h]
      · have hne : (s == f) = false := by simpa using h
        simp only [hne, Bool.false_eq_true, ite_false]
        exact bindArgsOver_get_of_mem s fs vs (by simpa using hlen)
          (by rcases List.mem_cons.mp hs with rfl | h' <;> [exact absurd rfl h; exact h']) e1 e2

/-- FREE-VARIABLE CONGRUENCE: `evalOpt` reads the env only at a term's free
    variables, so two envs agreeing there evaluate the (LET-free) term equally. -/
theorem evalOpt_freevar_congr (w : World) :
    ∀ (n : Nat) (e1 e2 : Env) (term : SExpr), WellScoped term = true →
      (∀ s ∈ freeVars term,
        evalOpt 1 w e1 (.atom (.symbol s)) = evalOpt 1 w e2 (.atom (.symbol s))) →
      evalOpt n w e1 term = evalOpt n w e2 term := by
  intro n
  induction n with
  | zero => intro _ _ _ _ _; rfl
  | succ n ih =>
    intro e1 e2 term hnl hfv
    match term with
    | .nil => rfl
    | .atom (.number _) => rfl
    | .atom (.string _) => rfl
    | .atom (.keyword _) => rfl
    | .atom (.char _) => rfl
    | .atom (.symbol s) => exact hfv s (by simp [freeVars])
    | .cons (.atom (.number _)) _ => rfl
    | .cons (.atom (.string _)) _ => rfl
    | .cons (.atom (.keyword _)) _ => rfl
    | .cons (.atom (.char _)) _ => rfl
    | .cons .nil _ => rfl
    | .cons (.cons _ _) argsExpr =>
      -- the translated `let`: the ACTUALS are read from the ambient envs (IH),
      -- the body only from the formals both extensions bind identically
      obtain ⟨lam, formalsE, lamBody, rfl, rfl⟩ := WellScoped_cons_cons hnl
      obtain ⟨hlam, ⟨lformals, hform, hclosed⟩, hbnl, hspine⟩ := WellScoped_lam_parts hnl
      show evalOptStep (evalOpt n) w e1 _ = evalOptStep (evalOpt n) w e2 _
      simp only [evalOptStep_cons_lam, hlam, ite_true, hform]
      cases hae : argsExpr.toList? with
      | none => rfl
      | some args =>
        dsimp only
        have hkey : ∀ a ∈ args, evalOpt n w e1 a = evalOpt n w e2 a := fun a ha =>
          ih e1 e2 a (WellScoped_of_mem_spine hae hspine a ha)
            (fun s' hs' => hfv s' (by
              rw [freeVars_lam_closed hform hclosed]
              exact freeVars_subset_spine hae ha hs'))
        rw [mapM_congr_mem hkey]
        cases hav : args.mapM (fun a => evalOpt n w e2 a) with
        | none => rfl
        | some argVals =>
          show (if lformals.length = argVals.length
                  then evalOpt n w (bindArgsOver e1 lformals argVals) lamBody else none)
             = (if lformals.length = argVals.length
                  then evalOpt n w (bindArgsOver e2 lformals argVals) lamBody else none)
          by_cases hlen : lformals.length = argVals.length
          · simp only [hlen, ite_true]
            exact ih _ _ lamBody hbnl (fun s hs =>
              evalOpt_symbol_of_get 0 w _ _ s
                (bindArgsOver_get_of_mem s lformals argVals hlen (hclosed s hs) _ _))
          · simp only [ite_eq_right hlen]
    | .cons (.atom (.symbol s)) argsExpr =>
      show evalOptStep (evalOpt n) w e1 (.cons (.atom (.symbol s)) argsExpr)
         = evalOptStep (evalOpt n) w e2 (.cons (.atom (.symbol s)) argsExpr)
      simp only [evalOptStep_cons_symbol]
      cases hq : s.isNamed "QUOTE" with
      | true => simp only [↓reduceIte]
      | false =>
        have hkey : ∀ args, argsExpr.toList? = some args →
            ∀ a ∈ args, evalOpt n w e1 a = evalOpt n w e2 a := by
          intro args htl a ha
          have hnls : WellScopedSpine argsExpr = true := (WellScoped_sym_parts hnl hq).2.2
          exact ih e1 e2 a (WellScoped_of_mem_spine htl hnls a ha)
            (fun s' hs' => hfv s' (by simp only [freeVars, hq]; exact freeVars_subset_spine htl ha hs'))
        cases hif : s.isNamed "IF" with
        | true =>
          simp only [↓reduceIte]
          match htl : argsExpr.toList? with
          | some [c, t, e] =>
            show (evalOpt n w e1 c).bind
                   (fun cv => if Logic.toBool cv = true then evalOpt n w e1 t else evalOpt n w e1 e)
               = (evalOpt n w e2 c).bind
                   (fun cv => if Logic.toBool cv = true then evalOpt n w e2 t else evalOpt n w e2 e)
            rw [hkey _ htl c (by simp)]
            cases hc : evalOpt n w e2 c with
            | none => rfl
            | some cv =>
              show (if Logic.toBool cv = true then evalOpt n w e1 t else evalOpt n w e1 e)
                 = (if Logic.toBool cv = true then evalOpt n w e2 t else evalOpt n w e2 e)
              by_cases hb : Logic.toBool cv = true
              · rw [ite_eq_left hb, ite_eq_left hb]; exact hkey _ htl t (by simp)
              · rw [ite_eq_right hb, ite_eq_right hb]; exact hkey _ htl e (by simp)
          | none => rfl
          | some [] => rfl
          | some [_] => rfl
          | some [_, _] => rfl
          | some (_ :: _ :: _ :: _ :: _) => rfl
        | false =>
          cases hlet : (s.isNamed "LET" || s.isNamed "LET*") with
          | true => exact absurd (WellScoped_sym_parts hnl hq).1 (by simp [hlet])
          | false =>
            simp only [Bool.false_eq_true, ite_false]
            match htl : argsExpr.toList? with
            | some args =>
              show (args.mapM (fun a => evalOpt n w e1 a)).bind
                     (fun argVals => match w.defs.get? s with
                       | some (formals, body) =>
                         if formals.length = argVals.length then
                           evalOpt n w (bindArgs formals argVals) body else none
                       | none => callBuiltinSym s argVals)
                 = (args.mapM (fun a => evalOpt n w e2 a)).bind
                     (fun argVals => match w.defs.get? s with
                       | some (formals, body) =>
                         if formals.length = argVals.length then
                           evalOpt n w (bindArgs formals argVals) body else none
                       | none => callBuiltinSym s argVals)
              rw [mapM_congr_mem (hkey args htl)]
            | none => rfl

/-! ## Convergence combinators (build "term converges to value v" facts)

  In the value-evaluation model, a rewrite node's fact `evalOpt … A = evalOpt … B`
  is discharged by showing A and B converge to equal values. These combinators
  build the convergence facts compositionally from the atomic step lemmas. -/

/-- Two terms that converge to equal values are fuel-eventually equal. -/
theorem fuel_eq_of_conv {a b : Nat → Option SExpr} {u v : SExpr}
    (ha : ∃ N, ∀ f ≥ N, a f = some u) (hb : ∃ N, ∀ f ≥ N, b f = some v)
    (huv : u = v) : ∃ N, ∀ f ≥ N, a f = b f := by
  obtain ⟨na, ha⟩ := ha; obtain ⟨nb, hb⟩ := hb
  exact ⟨max na nb, fun f hf => by rw [ha f (by omega), hb f (by omega), huv]⟩

/-- A 1-arg builtin application converges to `callBuiltin`'s result on the
    converged argument. -/
theorem conv_builtin1 (w : World) (env : Env) (s : Symbol) (a : SExpr) (av rv : SExpr)
    (h_ns : s.isNamed "QUOTE" = false ∧ s.isNamed "IF" = false ∧
            s.isNamed "LET" = false ∧ s.isNamed "LET*" = false)
    (h_not_def : w.defs.get? s = none)
    (ha : ∃ N, ∀ f ≥ N, evalOpt f w env a = some av)
    (hr : callBuiltinSym s [av] = some rv) :
    ∃ N, ∀ f ≥ N, evalOpt f w env (.cons (.atom (.symbol s)) (.cons a .nil)) = some rv := by
  obtain ⟨na, ha⟩ := ha
  refine ⟨na + 1, fun f hf => ?_⟩
  obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
  rw [evalOpt_builtin_1 g w env s a av h_ns h_not_def (ha g (by omega)), hr]

/-- A 2-arg builtin application converges to `callBuiltin`'s result on the
    converged arguments. -/
theorem conv_builtin2 (w : World) (env : Env) (s : Symbol) (a b : SExpr) (av bv rv : SExpr)
    (h_ns : s.isNamed "QUOTE" = false ∧ s.isNamed "IF" = false ∧
            s.isNamed "LET" = false ∧ s.isNamed "LET*" = false)
    (h_not_def : w.defs.get? s = none)
    (ha : ∃ N, ∀ f ≥ N, evalOpt f w env a = some av)
    (hb : ∃ N, ∀ f ≥ N, evalOpt f w env b = some bv)
    (hr : callBuiltinSym s [av, bv] = some rv) :
    ∃ N, ∀ f ≥ N,
      evalOpt f w env (.cons (.atom (.symbol s)) (.cons a (.cons b .nil))) = some rv := by
  obtain ⟨na, ha⟩ := ha; obtain ⟨nb, hb⟩ := hb
  refine ⟨max na nb + 1, fun f hf => ?_⟩
  obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
  rw [evalOpt_builtin_2 g w env s a b av bv h_ns h_not_def (ha g (by omega)) (hb g (by omega)), hr]

/-- IF with a converging truthy test converges to the then-branch's value. -/
theorem conv_if_true (w : World) (env : Env) (c t el cv v : SExpr)
    (htest : ∃ N, ∀ f ≥ N, evalOpt f w env c = some cv) (hcv : Logic.toBool cv = true)
    (hthen : ∃ N, ∀ f ≥ N, evalOpt f w env t = some v) :
    ∃ N, ∀ f ≥ N, evalOpt f w env
      (.cons (.atom (.symbol { name := "IF" })) (.cons c (.cons t (.cons el .nil)))) = some v := by
  obtain ⟨Nc, hc⟩ := htest; obtain ⟨Nt, ht⟩ := hthen
  refine ⟨max Nc Nt + 1, fun f hf => ?_⟩
  obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
  rw [evalOpt_if_true g w env c t el cv (hc g (by omega)) hcv]
  exact ht g (by omega)

/-- A 1-arg user-defined call converges to the body's value (in `bindArgs`). -/
theorem conv_defn_1 (w : World) (env : Env) (s : Symbol) (arg av : SExpr)
    (formal : Symbol) (body v : SExpr)
    (h_ns : s.isNamed "QUOTE" = false ∧ s.isNamed "IF" = false ∧
            s.isNamed "LET" = false ∧ s.isNamed "LET*" = false)
    (h_def : w.defs.get? s = some ([formal], body))
    (harg : ∃ N, ∀ f ≥ N, evalOpt f w env arg = some av)
    (hbody : ∃ N, ∀ f ≥ N, evalOpt f w (bindArgs [formal] [av]) body = some v) :
    ∃ N, ∀ f ≥ N, evalOpt f w env (.cons (.atom (.symbol s)) (.cons arg .nil)) = some v := by
  obtain ⟨Na, ha⟩ := harg; obtain ⟨Nb, hb⟩ := hbody
  refine ⟨max Na Nb + 1, fun f hf => ?_⟩
  obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
  rw [evalOpt_defn_1 g w env s arg av formal body h_ns h_def (ha g (by omega))]
  exact hb g (by omega)

/-- A 2-arg user-defined call converges to the body's value (in `bindArgs`). -/
theorem conv_defn_2 (w : World) (env : Env) (s : Symbol)
    (arg1 arg2 av1 av2 : SExpr) (formal1 formal2 : Symbol) (body v : SExpr)
    (h_ns : s.isNamed "QUOTE" = false ∧ s.isNamed "IF" = false ∧
            s.isNamed "LET" = false ∧ s.isNamed "LET*" = false)
    (h_def : w.defs.get? s = some ([formal1, formal2], body))
    (h1 : ∃ N, ∀ f ≥ N, evalOpt f w env arg1 = some av1)
    (h2 : ∃ N, ∀ f ≥ N, evalOpt f w env arg2 = some av2)
    (hbody : ∃ N, ∀ f ≥ N, evalOpt f w (bindArgs [formal1, formal2] [av1, av2]) body = some v) :
    ∃ N, ∀ f ≥ N,
      evalOpt f w env (.cons (.atom (.symbol s)) (.cons arg1 (.cons arg2 .nil))) = some v := by
  obtain ⟨N1, hN1⟩ := h1; obtain ⟨N2, hN2⟩ := h2; obtain ⟨Nb, hb⟩ := hbody
  refine ⟨max (max N1 N2) Nb + 1, fun f hf => ?_⟩
  obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
  rw [evalOpt_defn_2 g w env s arg1 arg2 av1 av2 formal1 formal2 body h_ns h_def
        (hN1 g (by omega)) (hN2 g (by omega))]
  exact hb g (by omega)

/-- A 3-arg user-defined call converges to the body's value (in `bindArgs`). -/
theorem conv_defn_3 (w : World) (env : Env) (s : Symbol)
    (arg1 arg2 arg3 av1 av2 av3 : SExpr) (formal1 formal2 formal3 : Symbol) (body v : SExpr)
    (h_ns : s.isNamed "QUOTE" = false ∧ s.isNamed "IF" = false ∧
            s.isNamed "LET" = false ∧ s.isNamed "LET*" = false)
    (h_def : w.defs.get? s = some ([formal1, formal2, formal3], body))
    (h1 : ∃ N, ∀ f ≥ N, evalOpt f w env arg1 = some av1)
    (h2 : ∃ N, ∀ f ≥ N, evalOpt f w env arg2 = some av2)
    (h3 : ∃ N, ∀ f ≥ N, evalOpt f w env arg3 = some av3)
    (hbody : ∃ N, ∀ f ≥ N,
      evalOpt f w (bindArgs [formal1, formal2, formal3] [av1, av2, av3]) body = some v) :
    ∃ N, ∀ f ≥ N,
      evalOpt f w env
        (.cons (.atom (.symbol s)) (.cons arg1 (.cons arg2 (.cons arg3 .nil)))) = some v := by
  obtain ⟨N1, hN1⟩ := h1; obtain ⟨N2, hN2⟩ := h2; obtain ⟨N3, hN3⟩ := h3
  obtain ⟨Nb, hb⟩ := hbody
  refine ⟨max (max (max N1 N2) N3) Nb + 1, fun f hf => ?_⟩
  obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
  rw [evalOpt_defn_3 g w env s arg1 arg2 arg3 av1 av2 av3 formal1 formal2 formal3 body
        h_ns h_def (hN1 g (by omega)) (hN2 g (by omega)) (hN3 g (by omega))]
  exact hb g (by omega)

end ACL2.Replay
