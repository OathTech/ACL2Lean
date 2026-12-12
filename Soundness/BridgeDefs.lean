import Soundness.Bridge
import Soundness.Agree

/-!
# Back to the evaluator, with ACL2's definitions in the world

`bridge` (`Soundness/Bridge.lean`) is for the empty world and terms built
from `IF` and the evaluator's builtins. `bridge_defs` is the same statement
for any world holding ACL2's definitions of the Kestrel-defined functions
(`HasKestrelDefs`, e.g. `kestrelWorld`) and for terms that may also call the
15 of them that have an agreement theorem (`definedSig`): on such a term
`evalOpt`, RUNNING THOSE DEFINITIONS, converges to the value the Tarski
semantics assigns.

Dispatch. `evalOptStep` resolves a function symbol by name: the world's
definition if there is one, else `callBuiltin`. `ourFn` resolves by name too:
`callBuiltin` if it answers, else `defFn`. The two orders agree here because
`HasKestrelDefs.noShadow` rules out a world definition under a builtin name,
and none of the 15 names is a builtin. The special forms `QUOTE`, `IF`, `LET`,
`LET*` are tested before either; of these only `IF` (3 arguments) is allowed
in an `EvaluableDefs` term, and it means `Logic.if_` on both sides.
-/

namespace ACL2.Soundness

open ACL2.Logic (lispSym acl2Sym)

mutual
  /-- Terms the evaluator computes with its builtins and ACL2's definitions
      of the 15 functions in `definedSig`: every call is a 3-argument `IF`, a
      `callBuiltin` entry at that arity, or one of the 15 at its arity. -/
  def EvaluableDefs : KTerm → Prop
    | .var _ => True
    | .const _ => True
    | .call f args =>
      EvaluableDefsAll args ∧
      ((kname f = "IF" ∧ args.length = 3) ∨
       (kname f ∉ ["IF", "QUOTE", "LET", "LET*"] ∧
        ∀ vs : List SExpr, vs.length = args.length → (callBuiltin (kname f) vs).isSome) ∨
       (kname f, args.length) ∈ definedSig)
  def EvaluableDefsAll : List KTerm → Prop
    | [] => True
    | t :: ts => EvaluableDefs t ∧ EvaluableDefsAll ts
end

mutual
  /-- Every `Evaluable` term is `EvaluableDefs`. -/
  theorem Evaluable.toDefs : ∀ t : KTerm, Evaluable t → EvaluableDefs t
    | .var _, _ => trivial
    | .const _, _ => trivial
    | .call f args, h => by
      simp only [Evaluable] at h
      simp only [EvaluableDefs]
      exact ⟨EvaluableAll.toDefs args h.1, h.2.elim Or.inl (fun h' => Or.inr (Or.inl h'))⟩
  theorem EvaluableAll.toDefs : ∀ ts : List KTerm, EvaluableAll ts → EvaluableDefsAll ts
    | [], _ => trivial
    | t :: ts, h => by
      simp only [EvaluableAll] at h
      simp only [EvaluableDefsAll]
      exact ⟨Evaluable.toDefs t h.1, EvaluableAll.toDefs ts h.2⟩
end

variable (w : World) (sym : SymPrims) (ρ : Valuation SExpr) (env : Env)

mutual
  theorem bridge_defs_term [HasKestrelDefs w] : ∀ t : KTerm, EvaluableDefs t → LegalVars t →
      (∀ x ∈ termVars t, env.get? (toSym x) = some (ρ x)) →
      ∃ N, ∀ f ≥ N, evalOpt f w env (toSExpr t) = some (evalTerm (ourStruct sym) ρ t)
    | .var x, _, hlv, henv => by
      refine ⟨1, fun f hf => ?_⟩
      obtain ⟨n, rfl⟩ : ∃ n, f = n + 1 := ⟨f - 1, by omega⟩
      have h := henv x (by simp [termVars])
      have hl := hlv x (by simp [termVars])
      simp [evalOpt, evalOptStep, toSExpr, h, hl]
    | .const c, _, _, _ => by
      refine ⟨1, fun f hf => ?_⟩
      obtain ⟨n, rfl⟩ : ∃ n, f = n + 1 := ⟨f - 1, by omega⟩
      cases c <;> simp [evalOpt, evalOptStep, toSExpr, ourStruct, ourConst, Symbol.isNamed]
    | .call fn args, hev, hlv, henv => by
      simp only [EvaluableDefs] at hev
      obtain ⟨hall, hshape⟩ := hev
      obtain ⟨N, hN⟩ := bridge_defs_terms args hall
        (by simpa [LegalVars, termVars] using hlv) (by simpa [termVars] using henv)
      have hname : (toSym fn).name = kname fn := rfl
      have hpkg : (toSym fn).package = "ACL2" := rfl
      rcases hshape with ⟨hif, hlen⟩ | ⟨hnot, hbuiltin⟩ | hdef
      · -- the special form IF
        refine ⟨N + 1, fun f hf => ?_⟩
        obtain ⟨n, rfl⟩ : ∃ n, f = n + 1 := ⟨f - 1, by omega⟩
        have hn := hN n (by omega)
        obtain ⟨c, a, b, rfl⟩ : ∃ c a b, args = [c, a, b] := by
          match args, hlen with
          | [c, a, b], _ => exact ⟨c, a, b, rfl⟩
        have hc := hn c (by simp)
        have ha := hn a (by simp)
        have hb := hn b (by simp)
        have hq : (toSym fn).isNamed "QUOTE" = false := by
          simp [Symbol.isNamed, hname, hpkg, hif]
        have hi : (toSym fn).isNamed "IF" = true := by
          simp [Symbol.isNamed, hname, hpkg, hif]
        have hfn : (ourStruct sym).fn fn
            [evalTerm (ourStruct sym) ρ c, evalTerm (ourStruct sym) ρ a,
              evalTerm (ourStruct sym) ρ b] =
            Logic.if_ (evalTerm (ourStruct sym) ρ c) (evalTerm (ourStruct sym) ρ a)
              (evalTerm (ourStruct sym) ρ b) := by
          show ourFn sym fn _ = _
          simp only [ourFn, hif, ↓reduceIte]
        rw [evalTerm_call]
        simp only [List.map_cons, List.map_nil, hfn]
        simp only [toSExpr, evalOpt, evalOptStep_cons_symbol, hq, hi, toList?_toSExprs,
          List.map_cons, List.map_nil, hc, ha, hb]
        cases evalTerm (ourStruct sym) ρ c <;> simp
      · -- a `callBuiltin` primitive: the world does not define it
        refine ⟨N + 1, fun f hf => ?_⟩
        obtain ⟨n, rfl⟩ : ∃ n, f = n + 1 := ⟨f - 1, by omega⟩
        have hn := hN n (by omega)
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hnot
        obtain ⟨h1, h2, h3, h4⟩ := hnot
        have hsp : special (kname fn) = false := by simp [special, h1, h2, h3, h4]
        have hmap := mapM_of_forall (g := evalOpt n w env)
          (h := evalTerm (ourStruct sym) ρ) args hn
        have hsome := hbuiltin (args.map (evalTerm (ourStruct sym) ρ)) (by simp)
        obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hsome
        have hfn : (ourStruct sym).fn fn (args.map (evalTerm (ourStruct sym) ρ)) = v := by
          show ourFn sym fn _ = _
          simp only [ourFn, h1, ↓reduceIte, hv]
        rw [evalTerm_call, hfn]
        show evalOpt (n + 1) w env (.cons (.atom (.symbol (mkSym (kname fn)))) (toSExprs args))
          = some v
        rw [evalOpt_call n w env (kname fn) _ _ _ hsp (toList?_toSExprs args) hmap]
        simp [applyFn, HasKestrelDefs.noShadow (kname fn) _ v hv, hv]
      · -- one of the 15 defined functions: the world's definition runs
        obtain ⟨v, hv, ⟨Nf, hNf⟩, hcb, hsp⟩ :=
          defined_agree w sym hdef (args.map (evalTerm (ourStruct sym) ρ)) (by simp)
        have hif : kname fn ≠ "IF" := by
          intro h; rw [h] at hsp; exact absurd hsp (by decide)
        have hfn : (ourStruct sym).fn fn (args.map (evalTerm (ourStruct sym) ρ)) = v := by
          show ourFn sym fn _ = _
          simp only [ourFn, hif, ↓reduceIte, hcb, hv]
        refine ⟨max N Nf + 1, fun f hf => ?_⟩
        obtain ⟨n, rfl⟩ : ∃ n, f = n + 1 := ⟨f - 1, by omega⟩
        have hmap := mapM_of_forall (g := evalOpt n w env)
          (h := evalTerm (ourStruct sym) ρ) args (hN n (by omega))
        rw [evalTerm_call, hfn]
        show evalOpt (n + 1) w env (.cons (.atom (.symbol (mkSym (kname fn)))) (toSExprs args))
          = some v
        rw [evalOpt_call n w env (kname fn) _ _ _ hsp (toList?_toSExprs args) hmap]
        exact hNf n (by omega)
  theorem bridge_defs_terms [HasKestrelDefs w] : ∀ ts : List KTerm, EvaluableDefsAll ts →
      (∀ x ∈ termsVars ts, legalVariable (toSym x) = true) →
      (∀ x ∈ termsVars ts, env.get? (toSym x) = some (ρ x)) →
      ∃ N, ∀ f ≥ N, ∀ t ∈ ts, evalOpt f w env (toSExpr t) =
        some (evalTerm (ourStruct sym) ρ t)
    | [], _, _, _ => ⟨0, by simp⟩
    | t :: ts, hev, hlv, henv => by
      simp only [EvaluableDefsAll] at hev
      obtain ⟨N1, h1⟩ := bridge_defs_term t hev.1 (fun x hx => hlv x (by simp [termsVars, hx]))
        (fun x hx => henv x (by simp [termsVars, hx]))
      obtain ⟨N2, h2⟩ := bridge_defs_terms ts hev.2
        (fun x hx => hlv x (by simp [termsVars, hx]))
        (fun x hx => henv x (by simp [termsVars, hx]))
      refine ⟨max N1 N2, fun f hf u hu => ?_⟩
      rcases List.mem_cons.mp hu with rfl | hu
      · exact h1 f (by omega)
      · exact h2 f (by omega) u hu
end

/-- On an `EvaluableDefs` term, in any world holding ACL2's definitions of
    the Kestrel-defined functions, the project's evaluator (running those
    definitions for the 15 functions of `definedSig`) converges to the value
    the Tarski semantics assigns, for any environment that binds the term's
    variables as `ρ` does. The term's variables must be legal variables
    (`LegalVars`), as in `bridge`. -/
theorem bridge_defs (w : World) [HasKestrelDefs w] (sym : SymPrims) (t : KTerm)
    (ht : EvaluableDefs t) (hlv : LegalVars t) (ρ : Valuation SExpr) (env : Env)
    (henv : ∀ x ∈ termVars t, env.get? (toSym x) = some (ρ x)) :
    ∃ N, ∀ f ≥ N, evalOpt f w env (toSExpr t) = some (evalTerm (ourStruct sym) ρ t) :=
  bridge_defs_term w sym ρ env t ht hlv henv

end ACL2.Soundness
