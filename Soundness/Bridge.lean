import Soundness.Eval

/-!
# Back to the evaluator

`ourStruct` is a Tarski structure built from `callBuiltin` and `Logic.if_`.
The project's statements are about `evalOpt`
(`EvTrue w env t := ∃ N, ∀ f ≥ N, ∃ v, evalOpt f w env t = some v ∧ v ≠ nil`).
`bridge` connects the two for terms built from the evaluator's own
primitives: on such a term, in the empty world, `evalOpt` converges to the
value the Tarski semantics assigns.
-/

namespace ACL2.Soundness

open ACL2.Logic (lispSym acl2Sym)

/-- Our variable/function symbol for a Kestrel symbol: same name, package
    dropped (our evaluator dispatches on the name alone). -/
def toSym (x : KSymbol) : Symbol := { name := kname x }

mutual
  /-- A Kestrel term as a term of our evaluator. -/
  def toSExpr : KTerm → SExpr
    | .var x => .atom (.symbol (toSym x))
    | .const .zero => intVal 0
    | .const .one => intVal 1
    | .const .nil => .nil
    | .const .string => .cons (.atom (.symbol { name := "QUOTE" })) (.cons symStringVal .nil)
    | .call f args => .cons (.atom (.symbol (toSym f))) (toSExprs args)
  def toSExprs : List KTerm → SExpr
    | [] => .nil
    | t :: ts => .cons (toSExpr t) (toSExprs ts)
end

mutual
  /-- The variables of a Kestrel term. -/
  def termVars : KTerm → List KSymbol
    | .var x => [x]
    | .const _ => []
    | .call _ args => termsVars args
  def termsVars : List KTerm → List KSymbol
    | [] => []
    | t :: ts => termVars t ++ termsVars ts
end

/-- The variables of `t` are LEGAL VARIABLES of the evaluator
    (`ACL2.legalVariable`, ACL2's `legal-variablep`): none is `T`, `NIL`, a
    `*c*` or `&` name, or a Common Lisp special or constant. The Kestrel
    syntax puts no restriction on variable symbols; it leaves that to the
    concrete syntax (`ACL2LogicalSemantics/Logic/Syntax.lean`, header). This
    is that restriction, stated on our side: the evaluator reads only a legal
    variable from the environment, so only for such a term does "the
    environment binds `t`'s variables as `ρ` values them" determine what
    `evalOpt` computes. -/
def LegalVars (t : KTerm) : Prop :=
  ∀ x ∈ termVars t, legalVariable (toSym x) = true

mutual
  /-- Terms our evaluator computes with its own primitives alone: every call
      is a 3-argument `IF` or a `callBuiltin` entry at that arity (and is not
      one of the evaluator's other special forms). -/
  def Evaluable : KTerm → Prop
    | .var _ => True
    | .const _ => True
    | .call f args =>
      EvaluableAll args ∧
      ((kname f = "IF" ∧ args.length = 3) ∨
       (kname f ∉ ["IF", "QUOTE", "LET", "LET*"] ∧
        ∀ vs : List SExpr, vs.length = args.length → (callBuiltin (kname f) vs).isSome))
  def EvaluableAll : List KTerm → Prop
    | [] => True
    | t :: ts => Evaluable t ∧ EvaluableAll ts
end

theorem toList?_toSExprs : ∀ ts : List KTerm,
    (toSExprs ts).toList? = some (ts.map toSExpr)
  | [] => by simp [toSExprs, SExpr.toList?]
  | t :: ts => by simp [toSExprs, SExpr.toList?, toList?_toSExprs ts]

theorem mapM_of_forall {g : SExpr → Option SExpr} {h : KTerm → SExpr} :
    ∀ ts : List KTerm, (∀ t ∈ ts, g (toSExpr t) = some (h t)) →
      (ts.map toSExpr).mapM g = some (ts.map h)
  | [], _ => by simp
  | t :: ts, hyp => by
    have h1 := hyp t (by simp)
    have h2 := mapM_of_forall ts (fun u hu => hyp u (by simp [hu]))
    simp [List.mapM_cons, h1, h2]

variable (sym : SymPrims) (ρ : Valuation SExpr) (env : Env)

mutual
  theorem bridge_term : ∀ t : KTerm, Evaluable t → LegalVars t →
      (∀ x ∈ termVars t, env.get? (toSym x) = some (ρ x)) →
      ∃ N, ∀ f ≥ N, evalOpt f World.empty env (toSExpr t) =
        some (evalTerm (ourStruct sym) ρ t)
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
      simp only [Evaluable] at hev
      obtain ⟨hall, hshape⟩ := hev
      obtain ⟨N, hN⟩ := bridge_terms args hall (by simpa [LegalVars, termVars] using hlv)
        (by simpa [termVars] using henv)
      refine ⟨N + 1, fun f hf => ?_⟩
      obtain ⟨n, rfl⟩ : ∃ n, f = n + 1 := ⟨f - 1, by omega⟩
      have hn := hN n (by omega)
      have hname : (toSym fn).name = kname fn := rfl
      have hpkg : (toSym fn).package = "ACL2" := rfl
      rcases hshape with ⟨hif, hlen⟩ | ⟨hnot, hbuiltin⟩
      · -- the special form IF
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
      · -- a `callBuiltin` primitive
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hnot
        obtain ⟨h1, h2, h3, h4⟩ := hnot
        have hq : (toSym fn).isNamed "QUOTE" = false := by
          simp [Symbol.isNamed, hname, hpkg, h2]
        have hi : (toSym fn).isNamed "IF" = false := by
          simp [Symbol.isNamed, hname, hpkg, h1]
        have hl : ((toSym fn).isNamed "LET" || (toSym fn).isNamed "LET*") = false := by
          simp [Symbol.isNamed, hname, hpkg, h3, h4]
        have hmap := mapM_of_forall (g := evalOpt n World.empty env)
          (h := evalTerm (ourStruct sym) ρ) args hn
        have hsome := hbuiltin (args.map (evalTerm (ourStruct sym) ρ)) (by simp)
        obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hsome
        have hfn : (ourStruct sym).fn fn (args.map (evalTerm (ourStruct sym) ρ)) = v := by
          show ourFn sym fn _ = _
          simp only [ourFn, h1, ↓reduceIte, hv]
        have hdefs : World.empty.defs.get? (toSym fn) = none := rfl
        rw [evalTerm_call, hfn]
        simp only [toSExpr, evalOpt, evalOptStep_cons_symbol, hq, hi, hl, toList?_toSExprs]
        simp [hmap, hdefs, callBuiltinSym_of_acl2 hpkg, hname, hv]
  theorem bridge_terms : ∀ ts : List KTerm, EvaluableAll ts →
      (∀ x ∈ termsVars ts, legalVariable (toSym x) = true) →
      (∀ x ∈ termsVars ts, env.get? (toSym x) = some (ρ x)) →
      ∃ N, ∀ f ≥ N, ∀ t ∈ ts, evalOpt f World.empty env (toSExpr t) =
        some (evalTerm (ourStruct sym) ρ t)
    | [], _, _, _ => ⟨0, by simp⟩
    | t :: ts, hev, hlv, henv => by
      simp only [EvaluableAll] at hev
      obtain ⟨N1, h1⟩ := bridge_term t hev.1 (fun x hx => hlv x (by simp [termsVars, hx]))
        (fun x hx => henv x (by simp [termsVars, hx]))
      obtain ⟨N2, h2⟩ := bridge_terms ts hev.2 (fun x hx => hlv x (by simp [termsVars, hx]))
        (fun x hx => henv x (by simp [termsVars, hx]))
      refine ⟨max N1 N2, fun f hf u hu => ?_⟩
      rcases List.mem_cons.mp hu with rfl | hu
      · exact h1 f (by omega)
      · exact h2 f (by omega) u hu
end

/-- On an `Evaluable` term whose variables are legal variables
    (`LegalVars`), the project's evaluator converges to the value the Tarski
    semantics assigns, in the empty world, for any environment that binds
    the term's variables as `ρ` does. -/
theorem bridge (sym : SymPrims) (t : KTerm) (ht : Evaluable t) (hlv : LegalVars t)
    (ρ : Valuation SExpr) (env : Env)
    (henv : ∀ x ∈ termVars t, env.get? (toSym x) = some (ρ x)) :
    ∃ N, ∀ f ≥ N, evalOpt f World.empty env (toSExpr t) =
      some (evalTerm (ourStruct sym) ρ t) :=
  bridge_term sym ρ env t ht hlv henv

end ACL2.Soundness
