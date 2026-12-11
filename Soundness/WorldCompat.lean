import Soundness.WorldStruct

/-!
# A decidable condition for `WorldOK`

`WorldOK.agree` (`Soundness/WorldStruct.lean`) is a statement about what the
world's definitions of the Kestrel-defined functions compute. This file
derives it from a lookup condition, `KestrelCompat w`: under each of the 16
names, the world has no definition or has ACL2's own (`kdef`,
`Soundness/Defs.lean`). A world built from a book's proof log holds the
ground-zero snapshot of SOME of the 16 (those the book's proofs touch), so
`HasKestrelDefs`, which asks for all 16, does not apply to it.

The proof extends the world by the missing definitions (`withKestrel`),
where the agreement theorems of `Soundness/Agree.lean` hold, and carries
convergence from the world to its extension by `evalOpt_world_mono`.

`WorldCheck w` packages the three lookup conditions; it is decidable, so
for a concrete world `WorldOK` is one kernel evaluation
(`WorldOK.of_check`).
-/

namespace ACL2.Soundness

/-- Under each of the 16 Kestrel-defined names, the world has no definition
    or ACL2's own. -/
def KestrelCompat (w : World) : Prop :=
  ∀ f ∈ kNames, w.defs.get? (mkSym f) = none ∨
    w.defs.get? (mkSym f) = (kdef f).map fun d => (kEntry f d).2

instance (w : World) : Decidable (KestrelCompat w) := by
  unfold KestrelCompat; infer_instance

/-- The world extended by ACL2's definitions of the 16 functions (they come
    first, so they win a lookup). -/
def withKestrel (w : World) : World :=
  { w with defs := ⟨kestrelWorld.defs.entries ++ w.defs.entries⟩ }

theorem go_append (s : Symbol) : ∀ a b : List (Symbol × (List Symbol × SExpr)),
    DefMap.get?.go s (a ++ b) = (DefMap.get?.go s a).or (DefMap.get?.go s b)
  | [], b => by simp [DefMap.get?.go]
  | (k, v) :: a, b => by
    by_cases h : k == s
    · simp [DefMap.get?.go, h]
    · simp [DefMap.get?.go, h, go_append s a b]

theorem withKestrel_get (w : World) (s : Symbol) :
    (withKestrel w).defs.get? s = (kestrelWorld.defs.get? s).or (w.defs.get? s) :=
  go_append s _ _

/-- A key of the definitions list is `mkSym` of one of the names. -/
theorem go_filterMap_key (s : Symbol) (d : List Symbol × SExpr) : ∀ names : List String,
    DefMap.get?.go s (names.filterMap fun g => (kdef g).map (kEntry g)) = some d →
      ∃ g ∈ names, s = mkSym g
  | [], h => by simp [DefMap.get?.go] at h
  | n :: ns, h => by
    cases hk : kdef n with
    | none =>
      simp only [List.filterMap_cons, hk, Option.map_none] at h
      obtain ⟨g, hg, e⟩ := go_filterMap_key s d ns h
      exact ⟨g, List.mem_cons_of_mem _ hg, e⟩
    | some dn =>
      simp only [List.filterMap_cons, hk, Option.map_some, DefMap.get?.go, kEntry] at h
      by_cases hs : mkSym n == s
      · exact ⟨n, List.mem_cons_self, (beq_iff_eq.mp hs).symm⟩
      · simp only [hs, Bool.false_eq_true, ↓reduceIte] at h
        obtain ⟨g, hg, e⟩ := go_filterMap_key s d ns h
        exact ⟨g, List.mem_cons_of_mem _ hg, e⟩

/-- `kestrelWorld` defines only `mkSym` of the 16 names. -/
theorem kestrelWorld_get_some {s : Symbol} {d : List Symbol × SExpr}
    (h : kestrelWorld.defs.get? s = some d) : ∃ g ∈ kNames, s = mkSym g :=
  go_filterMap_key s d kNames h

variable {w : World}

/-- The extension holds all 16 definitions and shadows no builtin, if the
    world shadows none. -/
theorem hasKestrelDefs_withKestrel
    (hns : ∀ f vs v, callBuiltin f vs = some v → w.defs.get? (mkSym f) = none) :
    HasKestrelDefs (withKestrel w) where
  defs := by
    intro f d h
    rw [withKestrel_get, kestrelWorld_get, h]; rfl
  noShadow := by
    intro f vs v hcb
    rw [withKestrel_get, HasKestrelDefs.noShadow (w := kestrelWorld) f vs v hcb,
      hns f vs v hcb]; rfl

/-- Every definition of a compatible world is a definition of its extension. -/
theorem withKestrel_ext (hc : KestrelCompat w) (s : Symbol) (d : List Symbol × SExpr)
    (h : w.defs.get? s = some d) : (withKestrel w).defs.get? s = some d := by
  rw [withKestrel_get]
  cases hk : kestrelWorld.defs.get? s with
  | none => simpa using h
  | some d' =>
    obtain ⟨g, hg, rfl⟩ := kestrelWorld_get_some hk
    rcases hc g hg with hn | he
    · rw [hn] at h; cases h
    · rw [kestrelWorld_get] at hk
      rw [he, hk] at h
      simpa using h

/-- A name the extension adds is not a builtin. -/
theorem withKestrel_new (s : Symbol) (_h : w.defs.get? s = none) :
    (withKestrel w).defs.get? s = none ∨ ∀ args, callBuiltinSym s args = none := by
  cases hk : kestrelWorld.defs.get? s with
  | none => left; rw [withKestrel_get, hk, _h]; rfl
  | some d' =>
    obtain ⟨g, hg, rfl⟩ := kestrelWorld_get_some hk
    right
    intro args
    rw [callBuiltinSym_of_acl2 rfl]
    exact callBuiltin_kNames hg args

/-- Convergence in a compatible world carries to its extension. -/
theorem applyConv_withKestrel (hc : KestrelCompat w) {f : String} {vs : List SExpr} {v : SExpr}
    (h : ApplyConv w f vs v) : ApplyConv (withKestrel w) f vs v := by
  obtain ⟨N, hN⟩ := h
  refine ⟨N, fun n hn => ?_⟩
  have hv := hN n hn
  unfold applyFn at hv ⊢
  cases hd : w.defs.get? (mkSym f) with
  | some d =>
    obtain ⟨formals, body⟩ := d
    rw [hd] at hv
    rw [withKestrel_ext hc _ _ hd]
    by_cases hlen : formals.length = vs.length
    · simp only [hlen, ↓reduceIte] at hv ⊢
      exact evalOpt_world_mono (withKestrel_ext hc) withKestrel_new n _ _ _ hv
    · simp [hlen] at hv
  | none =>
    rw [hd] at hv
    simp only at hv
    rcases withKestrel_new (mkSym f) hd with h2 | h2
    · rw [h2]; exact hv
    · have := h2 vs
      rw [callBuiltinSym_of_acl2 rfl] at this
      rw [show (mkSym f).name = f from rfl, hv] at this
      cases this

/-- `defFn` answers only for `MEMBER-SYMBOL-NAME` and the 15 functions of
    `definedSig`, at their arities. -/
theorem defFn_some_sig {sym : SymPrims} {f : String} {vs : List SExpr} {u : SExpr}
    (h : defFn sym f vs = some u) :
    (∃ a b, f = "MEMBER-SYMBOL-NAME" ∧ vs = [a, b] ∧ u = Ext.memberSymbolName sym a b) ∨
      (f, vs.length) ∈ definedSig := by
  unfold defFn at h
  split at h <;> first
    | (right; simp [definedSig]; done)
    | (left; exact ⟨_, _, rfl, rfl, (Option.some.inj h).symm⟩)
    | cases h

/-- In a compatible world that shadows no builtin and does not define
    `SYMBOL-NAME`, whatever a definition under a Kestrel-defined name
    converges to is the value of the Lean function `ourStruct` uses. -/
theorem agree_of_compat
    (hns : ∀ f vs v, callBuiltin f vs = some v → w.defs.get? (mkSym f) = none)
    (hSN : w.defs.get? (mkSym "SYMBOL-NAME") = none) (hc : KestrelCompat w)
    (sym : SymPrims) (f : String) (vs : List SExpr) (u v : SExpr)
    (hd : defFn sym f vs = some u) (hv : ApplyConv w f vs v) : v = u := by
  have : HasKestrelDefs (withKestrel w) := hasKestrelDefs_withKestrel hns
  have hv' := applyConv_withKestrel hc hv
  have hSN' : (withKestrel w).defs.get? (mkSym "SYMBOL-NAME") = none := by
    rw [withKestrel_get, kestrelWorld_get, hSN]; rfl
  rcases defFn_some_sig hd with ⟨a, b, rfl, rfl, rfl⟩ | hsig
  · rcases b with _ | at' | ⟨x, y⟩
    · exact hv'.unique (memberSymbolName_atom (withKestrel w) sym a _ rfl)
    · exact hv'.unique (memberSymbolName_atom (withKestrel w) sym a _ rfl)
    · obtain ⟨N, hN⟩ := hv'
      have := hN N (le_refl _)
      rw [memberSymbolName_diverges (withKestrel w) hSN' a x y N] at this
      cases this
  · obtain ⟨u', hu', hconv, _, _⟩ := defined_agree (withKestrel w) sym hsig vs rfl
    rw [hd] at hu'
    obtain rfl := Option.some.inj hu'
    exact hv'.unique hconv

open Lean Elab Tactic Meta in
/-- Replace every `match` in the goal by its compiled decision tree (the
    matcher's definition). -/
local elab "unfold_matchers" : tactic => liftMetaTactic1 fun g => do
  let env ← getEnv
  let t ← instantiateMVars (← g.getType)
  let t' ← Meta.deltaExpand t (fun n => Lean.Meta.isMatcherCore env n)
  some <$> g.replaceTargetDefEq (← Core.betaReduce t')

/-- `callBuiltin` answers only for the names in `builtinNames`. (The name
    dispatch of `callBuiltin` compiles to a chain of string tests;
    `unfold_matchers` exposes it and the tests are decided from `f` being
    none of the names. `split` and the equation lemmas run out of
    heartbeats on its 57 arms.) -/
theorem callBuiltin_mem {f : String} {vs : List SExpr} {v : SExpr}
    (h : callBuiltin f vs = some v) : f ∈ builtinNames := by
  refine Classical.byContradiction fun hf => ?_
  simp only [builtinNames, List.mem_cons, List.not_mem_nil, or_false, not_or] at hf
  have hn : callBuiltin f vs = none := by
    unfold callBuiltin
    unfold_matchers
    simp only [hf, ↓reduceDIte]
  rw [hn] at h
  cases h

/-- The lookup conditions that give `WorldOK`: no definition under a builtin
    or reserved name, and `KestrelCompat`. Decidable. -/
def WorldCheck (w : World) : Prop :=
  (∀ f ∈ builtinNames ++ reservedNames, w.defs.get? (mkSym f) = none) ∧ KestrelCompat w

instance (w : World) : Decidable (WorldCheck w) := by
  unfold WorldCheck; infer_instance

/-- `WorldOK` from the lookup conditions. -/
theorem WorldOK.of_check (h : WorldCheck w) : WorldOK w := by
  have hns : ∀ f vs v, callBuiltin f vs = some v → w.defs.get? (mkSym f) = none :=
    fun f vs v hb => h.1 f (List.mem_append_left _ (callBuiltin_mem hb))
  have hres : ∀ f ∈ reservedNames, w.defs.get? (mkSym f) = none :=
    fun f hf => h.1 f (List.mem_append_right _ hf)
  exact ⟨hns, hres, agree_of_compat hns (hres _ (by simp [reservedNames])) h.2⟩

/-- `MEMBER-SYMBOL-NAME` is not total in any world passing `WorldCheck`: on
    a cons list its definition calls `SYMBOL-NAME`, which the evaluator
    refuses (docs/BUGS.md BUG-029), and a world without the definition has
    nothing to run. So no such world contributes a definitional axiom for
    it, and `worldStruct` reads it as `Ext.memberSymbolName`. -/
theorem memberSymbolName_not_total (h : WorldCheck w) :
    ¬ Total w "MEMBER-SYMBOL-NAME" 2 := by
  intro htot
  have hns : ∀ f vs v, callBuiltin f vs = some v → w.defs.get? (mkSym f) = none :=
    fun f vs v hb => h.1 f (List.mem_append_left _ (callBuiltin_mem hb))
  have hSN : w.defs.get? (mkSym "SYMBOL-NAME") = none :=
    h.1 _ (List.mem_append_right _ (by simp [reservedNames]))
  have : HasKestrelDefs (withKestrel w) := hasKestrelDefs_withKestrel hns
  have hSN' : (withKestrel w).defs.get? (mkSym "SYMBOL-NAME") = none := by
    rw [withKestrel_get, kestrelWorld_get, hSN]; rfl
  obtain ⟨v, hv⟩ := htot [SExpr.nil, .cons .nil .nil] rfl
  obtain ⟨N, hN⟩ := applyConv_withKestrel h.2 hv
  have := hN N (le_refl _)
  rw [memberSymbolName_diverges (withKestrel w) hSN' _ _ _ N] at this
  cases this

/-- The empty world passes. -/
theorem worldOK_empty : WorldOK World.empty := WorldOK.of_check (by decide)

/-- So does the world holding exactly the 16 captured definitions. -/
theorem worldOK_kestrelWorld : WorldOK kestrelWorld := WorldOK.of_check (by decide)

end ACL2.Soundness
