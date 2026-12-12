import ACL2Lean.EvalOpt

/-!
# Convergence of `evalOpt` on first-order terms, relative to an oracle

The agreement theorems (`Soundness/Agree.lean`) say that `evalOpt`, running
an ACL2 definition held in a `World`, converges to a given value. This file
is the generic part of those proofs.

`Tm` is the first-order fragment of the evaluator's term language that
ACL2's translated definition bodies use here: variables, quoted constants,
`IF`, and calls. `Tm.toSExpr` is the term `evalOpt` runs. `evT I env t` is a
fuel-free evaluator for `Tm` that mirrors `evalOptStep` arm by arm (lazy `IF`,
arguments left to right) and answers every call from an ORACLE `I`. If the
oracle only gives answers that `evalOpt` itself converges to (`ApplyConv`),
then whatever `evT` computes, `evalOpt` converges to (`evT_sound`).

A recursive definition is handled by an oracle that answers the recursive
call only on arguments below the current one in a measure, which is where the
termination argument lives.
-/

namespace ACL2.Soundness

/-- A symbol in the default package, as the proof-log parser and
    `Development.toWorld` build them. -/
abbrev mkSym (s : String) : Symbol := { name := s }

/-- First-order terms: variables, quoted constants, `IF`, calls. -/
inductive Tm where
  | var (x : String)
  | quote (v : SExpr)
  | ite (c t e : Tm)
  | call (f : String) (args : List Tm)

mutual
  /-- The term of the evaluator that a `Tm` stands for. -/
  def Tm.toSExpr : Tm → SExpr
    | .var x => .atom (.symbol (mkSym x))
    | .quote v => .cons (.atom (.symbol (mkSym "QUOTE"))) (.cons v .nil)
    | .ite c t e =>
      .cons (.atom (.symbol (mkSym "IF")))
        (.cons c.toSExpr (.cons t.toSExpr (.cons e.toSExpr .nil)))
    | .call f args => .cons (.atom (.symbol (mkSym f))) (Tm.toSExprs args)
  def Tm.toSExprs : List Tm → SExpr
    | [] => .nil
    | t :: ts => .cons t.toSExpr (Tm.toSExprs ts)
end

/-- Answers for function calls: `I f vs = some v` reads "`f` applied to the
    values `vs` is `v`"; `none` is "no answer". -/
abbrev Oracle := String → List SExpr → Option SExpr

/-- The names `evalOptStep` treats as special forms before it looks for a
    function. -/
def special (f : String) : Bool := f == "QUOTE" || f == "IF" || f == "LET" || f == "LET*"

mutual
  /-- Fuel-free evaluation of a `Tm`, calls answered by the oracle. Unbound
      variables, variables that are not legal variables (`legalVariable`:
      `evalOpt` does not read those from the environment) and special-form
      names used as functions give `none`. -/
  def evT (I : Oracle) (env : Env) : Tm → Option SExpr
    | .var x => if legalVariable (mkSym x) then env.get? (mkSym x) else none
    | .quote v => some v
    | .ite c t e =>
      match evT I env c with
      | none => none
      | some cv => if Logic.toBool cv then evT I env t else evT I env e
    | .call f args =>
      if special f then none
      else
        match evTs I env args with
        | none => none
        | some vs => I f vs
  def evTs (I : Oracle) (env : Env) : List Tm → Option (List SExpr)
    | [] => some []
    | t :: ts =>
      match evT I env t with
      | none => none
      | some v =>
        match evTs I env ts with
        | none => none
        | some vs => some (v :: vs)
end

/-- What `evalOptStep` does with a function symbol once its arguments are
    values: the world's definition first (formals bound to the values, body
    evaluated with fuel `n`), otherwise the builtin table. -/
def applyFn (n : Nat) (w : World) (f : String) (vs : List SExpr) : Option SExpr :=
  match w.defs.get? (mkSym f) with
  | some (formals, body) =>
    if formals.length = vs.length then evalOpt n w (bindArgs formals vs) body else none
  | none => callBuiltin f vs

/-- `f` applied to `vs` converges to `v` in world `w`. -/
def ApplyConv (w : World) (f : String) (vs : List SExpr) (v : SExpr) : Prop :=
  ∃ N, ∀ n ≥ N, applyFn n w f vs = some v

/-- `evalOpt` converges on term `t` to `v`. -/
def Conv (w : World) (env : Env) (t : SExpr) (v : SExpr) : Prop :=
  ∃ N, ∀ n ≥ N, evalOpt n w env t = some v

theorem toList?_toSExprs_tm : ∀ ts : List Tm,
    (Tm.toSExprs ts).toList? = some (ts.map Tm.toSExpr)
  | [] => by simp [Tm.toSExprs, SExpr.toList?]
  | t :: ts => by simp [Tm.toSExprs, SExpr.toList?, toList?_toSExprs_tm ts]

/-- One evaluator step on a call whose arguments have been evaluated. -/
theorem evalOpt_call (n : Nat) (w : World) (env : Env) (f : String) (args : List SExpr)
    (argsE : SExpr) (vs : List SExpr) (hsp : special f = false)
    (hlist : argsE.toList? = some args)
    (hargs : args.mapM (evalOpt n w env) = some vs) :
    evalOpt (n + 1) w env (.cons (.atom (.symbol (mkSym f))) argsE) = applyFn n w f vs := by
  simp only [special, Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq] at hsp
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hsp
  have hq : (mkSym f).isNamed "QUOTE" = false := by simp [Symbol.isNamed, h1]
  have hi : (mkSym f).isNamed "IF" = false := by simp [Symbol.isNamed, h2]
  have hl : ((mkSym f).isNamed "LET" || (mkSym f).isNamed "LET*") = false := by
    simp [Symbol.isNamed, h3, h4]
  simp only [evalOpt, evalOptStep_cons_symbol, hq, hi, hl, hlist]
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [hargs]
  simp only [applyFn, Option.bind_eq_bind, Option.bind_some]
  rfl

variable {w : World} {I : Oracle}

mutual
  /-- If every oracle answer is one `evalOpt` converges to, then `evalOpt`
      converges to whatever `evT` computes. -/
  theorem evT_sound (hI : ∀ f vs v, I f vs = some v → ApplyConv w f vs v) (env : Env) :
      ∀ (t : Tm) (v : SExpr), evT I env t = some v → Conv w env t.toSExpr v
    | .var x, v, h => by
      refine ⟨1, fun n hn => ?_⟩
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      simp only [evT] at h
      split at h
      · rename_i hlv
        simp [evalOpt, evalOptStep, Tm.toSExpr, h, hlv]
      · cases h
    | .quote u, v, h => by
      refine ⟨1, fun n hn => ?_⟩
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      simp only [evT, Option.some.injEq] at h
      simp [evalOpt, Tm.toSExpr, Symbol.isNamed, h]
    | .ite c t e, v, h => by
      simp only [evT] at h
      cases hc : evT I env c with
      | none => simp [hc] at h
      | some cv =>
        simp only [hc] at h
        obtain ⟨Nc, hNc⟩ := evT_sound hI env c cv hc
        have hq : (mkSym "IF").isNamed "QUOTE" = false := by decide
        have hi : (mkSym "IF").isNamed "IF" = true := by decide
        by_cases hb : Logic.toBool cv = true
        · simp only [hb, ↓reduceIte] at h
          obtain ⟨Nt, hNt⟩ := evT_sound hI env t v h
          refine ⟨max Nc Nt + 1, fun n hn => ?_⟩
          obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
          simp [Tm.toSExpr, evalOpt, hq, hi, SExpr.toList?, hNc m (by omega), hb,
            hNt m (by omega), -Logic.toBool]
        · simp only [hb, Bool.false_eq_true, ↓reduceIte] at h
          obtain ⟨Ne, hNe⟩ := evT_sound hI env e v h
          refine ⟨max Nc Ne + 1, fun n hn => ?_⟩
          obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
          simp [Tm.toSExpr, evalOpt, hq, hi, SExpr.toList?, hNc m (by omega), hb,
            hNe m (by omega), -Logic.toBool]
    | .call f args, v, h => by
      simp only [evT] at h
      cases hsp : special f with
      | true => simp [hsp] at h
      | false =>
        simp only [hsp, Bool.false_eq_true, ↓reduceIte] at h
        cases hvs : evTs I env args with
        | none => simp [hvs] at h
        | some vs =>
          simp only [hvs] at h
          obtain ⟨Na, hNa⟩ := evTs_sound hI env args vs hvs
          obtain ⟨Nf, hNf⟩ := hI f vs v h
          refine ⟨max Na Nf + 1, fun n hn => ?_⟩
          obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
          rw [Tm.toSExpr, evalOpt_call m w env f _ _ vs hsp (toList?_toSExprs_tm args)
            (hNa m (by omega))]
          exact hNf m (by omega)
  theorem evTs_sound (hI : ∀ f vs v, I f vs = some v → ApplyConv w f vs v) (env : Env) :
      ∀ (ts : List Tm) (vs : List SExpr), evTs I env ts = some vs →
        ∃ N, ∀ n ≥ N, (ts.map Tm.toSExpr).mapM (evalOpt n w env) = some vs
    | [], vs, h => by
      simp only [evTs, Option.some.injEq] at h
      subst h
      exact ⟨0, fun n _ => by simp⟩
    | t :: ts, vs, h => by
      simp only [evTs] at h
      cases ht : evT I env t with
      | none => simp [ht] at h
      | some v =>
        simp only [ht] at h
        cases hts : evTs I env ts with
        | none => simp [hts] at h
        | some us =>
          simp only [hts, Option.some.injEq] at h
          obtain ⟨N1, h1⟩ := evT_sound hI env t v ht
          obtain ⟨N2, h2⟩ := evTs_sound hI env ts us hts
          refine ⟨max N1 N2, fun n hn => ?_⟩
          simp [List.mapM_cons, h1 n (by omega), h2 n (by omega), h]
end

/-- A world definition converges on `vs` as soon as its body does, in the
    environment binding the formals to `vs`. -/
theorem applyConv_of_body {f : String} {formals : List Symbol} {body : SExpr}
    {vs : List SExpr} {v : SExpr}
    (hdef : w.defs.get? (mkSym f) = some (formals, body))
    (hlen : formals.length = vs.length)
    (h : Conv w (bindArgs formals vs) body v) : ApplyConv w f vs v := by
  obtain ⟨N, hN⟩ := h
  exact ⟨N, fun n hn => by simp [applyFn, hdef, hlen, hN n hn]⟩

/-- A call converges when its argument terms converge and the function does
    on their values. -/
theorem conv_call {env : Env} {f : String} {args : List SExpr} {argsE : SExpr}
    {vs : List SExpr} {v : SExpr} (hsp : special f = false)
    (hlist : argsE.toList? = some args)
    (hargs : ∃ N, ∀ n ≥ N, args.mapM (evalOpt n w env) = some vs)
    (h : ApplyConv w f vs v) :
    Conv w env (.cons (.atom (.symbol (mkSym f))) argsE) v := by
  obtain ⟨Na, hNa⟩ := hargs
  obtain ⟨Nf, hNf⟩ := h
  refine ⟨max Na Nf + 1, fun n hn => ?_⟩
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [evalOpt_call m w env f _ _ vs hsp hlist (hNa m (by omega))]
  exact hNf m (by omega)

/-- Convergence determines the value. -/
theorem ApplyConv.unique {f : String} {vs : List SExpr} {u v : SExpr}
    (h1 : ApplyConv w f vs u) (h2 : ApplyConv w f vs v) : u = v := by
  obtain ⟨N1, h1⟩ := h1
  obtain ⟨N2, h2⟩ := h2
  have a := h1 (max N1 N2) (by omega)
  have b := h2 (max N1 N2) (by omega)
  rw [a] at b
  exact Option.some.inj b

end ACL2.Soundness
