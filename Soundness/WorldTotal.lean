import Soundness.WorldStruct

/-!
# Totality, from the replay's totality facts

The replay driver proves, for a function `fn` of a world, a totality fact
of this shape (`mkTotalityHypType`, `ACL2Lean/Replay/Driver/Waterfall.lean`):

    ∀ env' a₀ … aₙ₋₁, (∃ N v, ∀ f ≥ N, evalOpt f w env' aᵢ = some v) → … →
      ∃ N v, ∀ f ≥ N, evalOpt f w env' (fn a₀ … aₙ₋₁) = some v

where the `aᵢ` are argument TERMS. `Total w fn n` (`Soundness/WorldStruct.lean`)
is about argument VALUES. Instantiating the terms with quoted values gives
one from the other: `total_of_quoted` for any arity, and the wrappers
`total_of_driver1` … `total_of_driver3` for the driver's curried statement
at arities 1 to 3.
-/

namespace ACL2.Soundness

variable {w : World} {f : String}

/-- If every call of `f` on `n` quoted values converges, `f` is total at
    arity `n`. -/
theorem total_of_quoted {n : Nat} (hsp : special f = false)
    (h : ∀ vs : List SExpr, vs.length = n →
      ∃ N v, ∀ k ≥ N, evalOpt k w {} (Tm.call f (vs.map Tm.quote)).toSExpr = some v) :
    Total w f n := by
  intro vs hlen
  obtain ⟨N, v, hN⟩ := h vs hlen
  refine ⟨v, max N 1, fun k hk => ?_⟩
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  have := hN (m + 1 + 1) (by omega)
  rwa [Tm.toSExpr, evalOpt_call (m + 1) w {} f _ _ vs hsp (toList?_toSExprs_tm _)
    (mapM_quoted w m {} vs)] at this

theorem conv_quote_ex (env : Env) (v : SExpr) :
    ∃ N u, ∀ k ≥ N, evalOpt k w env (Tm.quote v).toSExpr = some u :=
  ⟨1, v, fun k hk => by
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    simp [evalOpt, Tm.toSExpr, Symbol.isNamed]⟩

/-- The driver's totality fact for a 1-argument function gives `Total`. -/
theorem total_of_driver1 (hsp : special f = false)
    (h : ∀ (env' : Env) (a0 : SExpr), (∃ N v, ∀ k ≥ N, evalOpt k w env' a0 = some v) →
      ∃ N v, ∀ k ≥ N,
        evalOpt k w env' (.cons (.atom (.symbol (mkSym f))) (.cons a0 .nil)) = some v) :
    Total w f 1 :=
  total_of_quoted hsp fun vs hlen => by
    obtain ⟨a, rfl⟩ := List.length_eq_one_iff.mp hlen
    exact h {} _ (conv_quote_ex {} a)

/-- The driver's totality fact for a 2-argument function gives `Total`. -/
theorem total_of_driver2 (hsp : special f = false)
    (h : ∀ (env' : Env) (a0 a1 : SExpr), (∃ N v, ∀ k ≥ N, evalOpt k w env' a0 = some v) →
      (∃ N v, ∀ k ≥ N, evalOpt k w env' a1 = some v) →
      ∃ N v, ∀ k ≥ N,
        evalOpt k w env' (.cons (.atom (.symbol (mkSym f))) (.cons a0 (.cons a1 .nil)))
          = some v) :
    Total w f 2 :=
  total_of_quoted hsp fun vs hlen => by
    obtain ⟨a, b, rfl⟩ := List.length_eq_two.mp hlen
    exact h {} _ _ (conv_quote_ex {} a) (conv_quote_ex {} b)

/-- The driver's totality fact for a 3-argument function gives `Total`. -/
theorem total_of_driver3 (hsp : special f = false)
    (h : ∀ (env' : Env) (a0 a1 a2 : SExpr), (∃ N v, ∀ k ≥ N, evalOpt k w env' a0 = some v) →
      (∃ N v, ∀ k ≥ N, evalOpt k w env' a1 = some v) →
      (∃ N v, ∀ k ≥ N, evalOpt k w env' a2 = some v) →
      ∃ N v, ∀ k ≥ N,
        evalOpt k w env'
          (.cons (.atom (.symbol (mkSym f))) (.cons a0 (.cons a1 (.cons a2 .nil)))) = some v) :
    Total w f 3 :=
  total_of_quoted hsp fun vs hlen => by
    obtain ⟨a, b, c, rfl⟩ := List.length_eq_three.mp hlen
    exact h {} _ _ _ (conv_quote_ex {} a) (conv_quote_ex {} b) (conv_quote_ex {} c)

end ACL2.Soundness
