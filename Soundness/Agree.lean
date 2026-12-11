import Soundness.Defs
import Soundness.Strings

/-!
# Agreement: `evalOpt` on ACL2's definitions computes the `Ext` functions

For each of the 16 functions the Kestrel logic defines and `callBuiltin`
lacks, `ourStruct` interprets the symbol by a Lean function (`Ext.*`, through
the table `defFn`, `Soundness/Interp.lean`). This file relates those to the
evaluator: in any world holding ACL2's definitions (`HasKestrelDefs`),
`evalOpt` running the definition on argument values `vs` converges to the
value `defFn` gives (`ApplyConv`), for 15 of the 16. The exception is
`MEMBER-SYMBOL-NAME`, whose body calls the primitive `SYMBOL-NAME`: the
evaluator has no such builtin, and `evalOpt` does not converge on it
(`memberSymbolName_diverges`).

Every proof has the same three steps (`agree_schema`): the definition is in
the world; its body is evaluated by `evT` (`Soundness/Conv.lean`) to the
`Ext` value, by `simp` and case analysis on the argument; and every call the
body made was answered by a builtin, by a function already proved, or by a
recursive call on a smaller argument.
-/

namespace ACL2.Soundness

open ACL2.Logic (lispSym acl2Sym)

/-! ## The world `kestrelWorld` holds the definitions -/

theorem kdef_none {f : String} (h : f ∉ kNames) : kdef f = none := by
  simp only [kNames, List.mem_cons, List.not_mem_nil, or_false, not_or] at h
  simp [kdef, h]

theorem mkSym_beq (n f : String) : (mkSym n == mkSym f) = decide (n = f) := by
  by_cases h : n = f
  · subst h; simp
  · have : mkSym n ≠ mkSym f := fun hc => h (by injection hc)
    simp [h, this]

@[simp] theorem mkSym_inj (n f : String) : (mkSym n = mkSym f) ↔ n = f :=
  ⟨fun h => by injection h, fun h => h ▸ rfl⟩

theorem go_filterMap (f : String) : ∀ names : List String,
    DefMap.get?.go (mkSym f) (names.filterMap fun g => (kdef g).map (kEntry g)) =
      if f ∈ names then (kdef f).map (fun d => (kEntry f d).2) else none
  | [] => by simp [DefMap.get?.go]
  | n :: ns => by
    have ih := go_filterMap f ns
    by_cases hfn : n = f
    · subst hfn
      cases hk : kdef n with
      | none => simp [hk, ih]
      | some d => simp [hk, DefMap.get?.go, kEntry]
    · have hfn' : ¬ f = n := fun h => hfn h.symm
      cases hk : kdef n with
      | none => simp [hk, ih, hfn']
      | some d => simp [hk, DefMap.get?.go, kEntry, mkSym_beq, hfn, hfn', ih]

/-- `kestrelWorld` defines exactly the 16 functions, as `kdef` gives them. -/
theorem kestrelWorld_get (f : String) :
    kestrelWorld.defs.get? (mkSym f) = (kdef f).map fun d => (kEntry f d).2 := by
  have h := go_filterMap f kNames
  by_cases hf : f ∈ kNames
  · simp only [hf, ↓reduceIte] at h; exact h
  · simp only [hf, ↓reduceIte] at h; rw [kdef_none hf]; exact h

/-- None of the 16 names is a `callBuiltin` entry, at any arity. -/
theorem callBuiltin_kNames {f : String} (h : f ∈ kNames) (vs : List SExpr) :
    callBuiltin f vs = none := by
  simp only [kNames, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    | rfl | rfl | rfl <;> rcases vs with _ | ⟨a, _ | ⟨b, _ | ⟨c, r⟩⟩⟩ <;> rfl

instance : HasKestrelDefs kestrelWorld where
  defs := by
    intro f d h
    rw [kestrelWorld_get, h]; rfl
  noShadow := by
    intro f vs v hcb
    rw [kestrelWorld_get]
    by_cases hf : f ∈ kNames
    · rw [callBuiltin_kNames hf] at hcb; cases hcb
    · rw [kdef_none hf]; rfl

/-! ## Oracles -/

/-- A size on values under which `car` and `cdr` of a cons are smaller. -/
def sz : SExpr → Nat
  | .cons a b => 1 + sz a + sz b
  | _ => 0

/-- `sz` for `ACL2-COUNT`, whose recursion also descends from a complex
    number to its real and imaginary parts (rationals, of size `0`). -/
def szc : SExpr → Nat
  | .cons a b => 1 + szc a + szc b
  | .atom (.number (.complex ..)) => 1
  | _ => 0

/-- The oracle used to evaluate a definition body: `rec` first (the
    recursive calls the induction hypothesis covers), then `defFn` for the
    names in `lower` (functions whose agreement is already proved), then the
    evaluator's builtins. -/
def orc (sym : SymPrims) (lower : List String) (rec : Oracle) : Oracle := fun g vs =>
  match rec g vs with
  | some v => some v
  | none => if g ∈ lower then defFn sym g vs else callBuiltin g vs

variable (w : World) [HasKestrelDefs w] (sym : SymPrims)

theorem applyConv_builtin {g : String} {vs : List SExpr} {v : SExpr}
    (h : callBuiltin g vs = some v) : ApplyConv w g vs v :=
  ⟨0, fun n _ => by simp [applyFn, HasKestrelDefs.noShadow g vs v h, h]⟩

theorem orc_ok {lower : List String} {rec : Oracle}
    (hrec : ∀ g vs v, rec g vs = some v → ApplyConv w g vs v)
    (hlow : ∀ g ∈ lower, ∀ vs v, defFn sym g vs = some v → ApplyConv w g vs v) :
    ∀ g vs v, orc sym lower rec g vs = some v → ApplyConv w g vs v := by
  intro g vs v h
  unfold orc at h
  cases hr : rec g vs with
  | some u =>
    rw [hr] at h
    obtain rfl := Option.some.inj h
    exact hrec g vs u hr
  | none =>
    rw [hr] at h
    by_cases hg : g ∈ lower
    · simp only [hg, ↓reduceIte] at h; exact hlow g hg vs v h
    · simp only [hg, ↓reduceIte] at h; exact applyConv_builtin w h

/-- The route every agreement proof takes: the definition is in the world,
    and its body evaluates (by `evT`, against a sound oracle) to `v`. -/
theorem applyConv_of_evT {f : String} {formals : List String} {B : Tm}
    (hk : kdef f = some (formals, B)) {I : Oracle}
    (hI : ∀ g vs v, I g vs = some v → ApplyConv w g vs v)
    {vs : List SExpr} {v : SExpr} (hlen : formals.length = vs.length)
    (hev : evT I (bindArgs (formals.map mkSym) vs) B = some v) : ApplyConv w f vs v :=
  applyConv_of_body (HasKestrelDefs.defs f _ hk) (by simpa [kEntry] using hlen)
    (evT_sound hI _ B v hev)

/-- The agreement schema. To show that `evalOpt` running ACL2's definition
    of `f` converges to `defFn`'s value on every argument list, it is enough
    to evaluate the body with `evT`, on each argument list `vs`, against the
    oracle that answers: recursive calls of `f` on argument lists SMALLER
    than `vs` in the measure `m` (this is the termination argument), the
    already-proved functions `lower`, and builtins. -/
theorem agree_schema {f : String} {formals : List String} {B : Tm}
    (hk : kdef f = some (formals, B)) (m : List SExpr → Nat) (lower : List String)
    (hlow : ∀ g ∈ lower, ∀ vs v, defFn sym g vs = some v → ApplyConv w g vs v)
    (hbody : ∀ vs v, defFn sym f vs = some v →
      formals.length = vs.length ∧
      evT (orc sym lower fun g us => if g = f ∧ m us < m vs then defFn sym f us else none)
        (bindArgs (formals.map mkSym) vs) B = some v) :
    ∀ vs v, defFn sym f vs = some v → ApplyConv w f vs v := by
  intro vs
  generalize hn : m vs = n
  induction n using Nat.strong_induction_on generalizing vs with
  | _ n ih =>
    intro v h
    obtain ⟨hlen, hev⟩ := hbody vs v h
    refine applyConv_of_evT w hk (orc_ok w sym ?_ hlow) hlen hev
    intro g us u hu
    by_cases hc : g = f ∧ m us < m vs
    · simp only [hc, and_self, ↓reduceIte] at hu
      obtain ⟨rfl, hlt⟩ := hc
      exact ih (m us) (hn ▸ hlt) us rfl u hu
    · simp only [hc, ↓reduceIte] at hu
      cases hu

/-! ## Evaluating bodies: the simp set -/

@[simp] theorem cb_CONSP (a : SExpr) : callBuiltin "CONSP" [a] = some (Logic.consp a) := rfl
@[simp] theorem cb_CAR (a : SExpr) : callBuiltin "CAR" [a] = some (Logic.car a) := rfl
@[simp] theorem cb_CDR (a : SExpr) : callBuiltin "CDR" [a] = some (Logic.cdr a) := rfl
@[simp] theorem cb_CONS (a b : SExpr) : callBuiltin "CONS" [a, b] = some (.cons a b) := rfl
@[simp] theorem cb_EQUAL (a b : SExpr) : callBuiltin "EQUAL" [a, b] = some (Logic.equal a b) := rfl
@[simp] theorem cb_Lt (a b : SExpr) : callBuiltin "<" [a, b] = some (Logic.lt a b) := rfl
@[simp] theorem cb_NATP (a : SExpr) : callBuiltin "NATP" [a] = some (Logic.natp a) := rfl
@[simp] theorem cb_POSP (a : SExpr) : callBuiltin "POSP" [a] = some (Logic.posp a) := rfl
@[simp] theorem cb_PLUS (a b : SExpr) :
    callBuiltin "BINARY-+" [a, b] = some (Logic.plus a b) := rfl
@[simp] theorem cb_NEG (a : SExpr) : callBuiltin "UNARY--" [a] = some (Logic.neg a) := rfl
@[simp] theorem cb_RATIONALP (a : SExpr) :
    callBuiltin "RATIONALP" [a] = some (Logic.rationalp a) := rfl
@[simp] theorem cb_INTEGERP (a : SExpr) :
    callBuiltin "INTEGERP" [a] = some (Logic.integerp a) := rfl
@[simp] theorem cb_ACL2_NUMBERP (a : SExpr) :
    callBuiltin "ACL2-NUMBERP" [a] = some (Logic.acl2Numberp a) := rfl
@[simp] theorem cb_NUMERATOR (a : SExpr) :
    callBuiltin "NUMERATOR" [a] = some (Logic.numerator a) := rfl
@[simp] theorem cb_DENOMINATOR (a : SExpr) :
    callBuiltin "DENOMINATOR" [a] = some (Logic.denominator a) := rfl
@[simp] theorem cb_COMPLEX_RATIONALP (a : SExpr) :
    callBuiltin "COMPLEX-RATIONALP" [a] = some (Logic.complexRationalp a) := rfl
@[simp] theorem cb_REALPART (a : SExpr) :
    callBuiltin "REALPART" [a] = some (Logic.realpart a) := rfl
@[simp] theorem cb_IMAGPART (a : SExpr) :
    callBuiltin "IMAGPART" [a] = some (Logic.imagpart a) := rfl
@[simp] theorem cb_STRINGP (a : SExpr) : callBuiltin "STRINGP" [a] = some (Logic.stringp a) := rfl
@[simp] theorem cb_SYMBOLP (a : SExpr) : callBuiltin "SYMBOLP" [a] = some (Logic.symbolp a) := rfl
@[simp] theorem cb_CHARACTERP (a : SExpr) :
    callBuiltin "CHARACTERP" [a] = some (Logic.characterp a) := rfl
@[simp] theorem cb_LEN (a : SExpr) : callBuiltin "LEN" [a] = some (Logic.len a) := rfl
@[simp] theorem cb_COERCE (a b : SExpr) :
    callBuiltin "COERCE" [a, b] = some (Logic.coerce a b) := rfl

@[simp] theorem df_O_FINP (a : SExpr) : defFn sym "O-FINP" [a] = some (Logic.atom a) := rfl
@[simp] theorem df_O_FIRST_EXPT (a : SExpr) :
    defFn sym "O-FIRST-EXPT" [a] = some (Ext.oFirstExpt a) := rfl
@[simp] theorem df_O_FIRST_COEFF (a : SExpr) :
    defFn sym "O-FIRST-COEFF" [a] = some (Ext.oFirstCoeff a) := rfl
@[simp] theorem df_O_RST (a : SExpr) : defFn sym "O-RST" [a] = some (Logic.cdr a) := rfl
@[simp] theorem df_OLt (a b : SExpr) : defFn sym "O<" [a, b] = some (Ext.oLt a b) := rfl
@[simp] theorem df_O_P (a : SExpr) : defFn sym "O-P" [a] = some (Ext.oP a) := rfl
@[simp] theorem df_INTEGER_ABS (a : SExpr) :
    defFn sym "INTEGER-ABS" [a] = some (Ext.integerAbs a) := rfl
@[simp] theorem df_LENGTH (a : SExpr) : defFn sym "LENGTH" [a] = some (Ext.length a) := rfl
@[simp] theorem df_ACL2_COUNT (a : SExpr) :
    defFn sym "ACL2-COUNT" [a] = some (Ext.acl2Count a) := rfl
@[simp] theorem df_MEMBER_EQUAL (a b : SExpr) :
    defFn sym "MEMBER-EQUAL" [a, b] = some (Ext.memberEqual a b) := rfl
@[simp] theorem df_CHARACTER_LISTP (a : SExpr) :
    defFn sym "CHARACTER-LISTP" [a] = some (Ext.characterListp a) := rfl
@[simp] theorem df_SYMBOL_LISTP (a : SExpr) :
    defFn sym "SYMBOL-LISTP" [a] = some (Ext.symbolListp a) := rfl
@[simp] theorem df_NO_DUPLICATESP_EQUAL (a : SExpr) :
    defFn sym "NO-DUPLICATESP-EQUAL" [a] = some (Ext.noDuplicatespEqual a) := rfl
@[simp] theorem df_MAKE_CHARACTER_LIST (a : SExpr) :
    defFn sym "MAKE-CHARACTER-LIST" [a] = some (Ext.makeCharacterList a) := rfl
@[simp] theorem df_BAD_ATOM (a : SExpr) : defFn sym "BAD-ATOM" [a] = some (Ext.badAtom a) := rfl

@[simp] theorem szc_car_lt (x y : SExpr) : szc x < szc (.cons x y) := by
  simp only [szc]; omega
@[simp] theorem szc_cdr_lt (x y : SExpr) : szc y < szc (.cons x y) := by
  simp only [szc]; omega
@[simp] theorem szc_fromRat_lt (q r i : ℚ) (hi : i.num ≠ 0) :
    szc (.atom (.number (Number.fromRat q))) < szc (.atom (.number (.complex r i hi))) := by
  unfold Number.fromRat; split <;> simp [szc]

@[simp] theorem sz_nil : sz .nil = 0 := rfl
@[simp] theorem sz_atom (a : Atom) : sz (.atom a) = 0 := rfl
@[simp] theorem sz_car_lt (x y : SExpr) : sz x < sz (.cons x y) := by
  simp only [sz]; omega
@[simp] theorem sz_cdr_lt (x y : SExpr) : sz y < sz (.cons x y) := by
  simp only [sz]; omega
@[simp] theorem sz_caar_lt (e c r : SExpr) : sz e < sz (.cons (.cons e c) r) := by
  simp only [sz]; omega
@[simp] theorem sz_pos_cons (x y : SExpr) : 0 < sz (.cons x y) := by
  simp only [sz]; omega

/-- Closes what is left after a body has been evaluated: the two sides are
    the same nest of `if`s over the same conditions. -/
macro "close_ifs" : tactic => `(tactic| all_goals ((repeat' split) <;> simp_all))

/-! ## The 15 agreement theorems

Each has the form `∀ vs v, defFn sym f vs = some v → ApplyConv w f vs v`:
whenever the table `ourStruct` uses gives `f` a value on `vs` (that is, at
`f`'s arity), `evalOpt` running ACL2's definition of `f` on `vs` converges
to that value. -/

theorem agree_O_FINP : ∀ vs v, defFn sym "O-FINP" vs = some v → ApplyConv w "O-FINP" vs v := by
  refine agree_schema w sym (hk := rfl) (fun _ => 0) [] (by simp) ?_
  intro vs v h
  match vs, h with
  | [], h | _ :: _ :: _, h => exact absurd (show none = some v from h) (by simp)
  | [a], h =>
    obtain rfl := Option.some.inj h
    refine ⟨rfl, ?_⟩
    simp [Body.oFinp, evT, evTs, special, orc, bindArgs]
    rcases a with _ | _ | ⟨_, _⟩ <;> simp

theorem agree_O_FIRST_EXPT :
    ∀ vs v, defFn sym "O-FIRST-EXPT" vs = some v → ApplyConv w "O-FIRST-EXPT" vs v := by
  refine agree_schema w sym (hk := rfl) (fun _ => 0) ["O-FINP"]
    (by intro g hg; obtain rfl := List.mem_singleton.mp hg; exact agree_O_FINP w sym) ?_
  intro vs v h
  match vs, h with
  | [], h | _ :: _ :: _, h => exact absurd (show none = some v from h) (by simp)
  | [a], h =>
    obtain rfl := Option.some.inj h
    refine ⟨rfl, ?_⟩
    simp [Body.oFirstExpt, evT, evTs, special, orc, bindArgs, Ext.oFirstExpt]
    rcases a with _ | _ | ⟨_, _⟩ <;> simp

theorem agree_O_FIRST_COEFF :
    ∀ vs v, defFn sym "O-FIRST-COEFF" vs = some v → ApplyConv w "O-FIRST-COEFF" vs v := by
  refine agree_schema w sym (hk := rfl) (fun _ => 0) ["O-FINP"]
    (by intro g hg; obtain rfl := List.mem_singleton.mp hg; exact agree_O_FINP w sym) ?_
  intro vs v h
  match vs, h with
  | [], h | _ :: _ :: _, h => exact absurd (show none = some v from h) (by simp)
  | [a], h =>
    obtain rfl := Option.some.inj h
    refine ⟨rfl, ?_⟩
    simp [Body.oFirstCoeff, evT, evTs, special, orc, bindArgs, Ext.oFirstCoeff]
    rcases a with _ | _ | ⟨_, _⟩ <;> simp

theorem agree_O_RST : ∀ vs v, defFn sym "O-RST" vs = some v → ApplyConv w "O-RST" vs v := by
  refine agree_schema w sym (hk := rfl) (fun _ => 0) [] (by simp) ?_
  intro vs v h
  match vs, h with
  | [], h | _ :: _ :: _, h => exact absurd (show none = some v from h) (by simp)
  | [a], h =>
    obtain rfl := Option.some.inj h
    refine ⟨rfl, ?_⟩
    simp [Body.oRst, evT, evTs, special, orc, bindArgs]

theorem agree_INTEGER_ABS :
    ∀ vs v, defFn sym "INTEGER-ABS" vs = some v → ApplyConv w "INTEGER-ABS" vs v := by
  refine agree_schema w sym (hk := rfl) (fun _ => 0) [] (by simp) ?_
  intro vs v h
  match vs, h with
  | [], h | _ :: _ :: _, h => exact absurd (show none = some v from h) (by simp)
  | [a], h =>
    obtain rfl := Option.some.inj h
    refine ⟨rfl, ?_⟩
    simp [Body.integerAbs, evT, evTs, special, orc, bindArgs, Ext.integerAbs]
    scases a <;> simp [Logic.toRat]
    close_ifs

theorem agree_LENGTH : ∀ vs v, defFn sym "LENGTH" vs = some v → ApplyConv w "LENGTH" vs v := by
  refine agree_schema w sym (hk := rfl) (fun _ => 0) [] (by simp) ?_
  intro vs v h
  match vs, h with
  | [], h | _ :: _ :: _, h => exact absurd (show none = some v from h) (by simp)
  | [a], h =>
    obtain rfl := Option.some.inj h
    refine ⟨rfl, ?_⟩
    simp [Body.length, evT, evTs, special, orc, bindArgs, Ext.length]
    scases a <;> simp

theorem agree_BAD_ATOM :
    ∀ vs v, defFn sym "BAD-ATOM" vs = some v → ApplyConv w "BAD-ATOM" vs v := by
  refine agree_schema w sym (hk := rfl) (fun _ => 0) [] (by simp) ?_
  intro vs v h
  match vs, h with
  | [], h | _ :: _ :: _, h => exact absurd (show none = some v from h) (by simp)
  | [a], h =>
    obtain rfl := Option.some.inj h
    refine ⟨rfl, ?_⟩
    simp [Body.badAtom, evT, evTs, special, orc, bindArgs, Ext.badAtom]
    scases a <;> simp

theorem agree_CHARACTER_LISTP :
    ∀ vs v, defFn sym "CHARACTER-LISTP" vs = some v → ApplyConv w "CHARACTER-LISTP" vs v := by
  refine agree_schema w sym (hk := rfl) (fun vs => sz (vs.headD .nil)) [] (by simp) ?_
  intro vs v h
  match vs, h with
  | [], h | _ :: _ :: _, h => exact absurd (show none = some v from h) (by simp)
  | [a], h =>
    obtain rfl := Option.some.inj h
    refine ⟨rfl, ?_⟩
    rcases a with _ | _ | ⟨x, y⟩ <;>
      simp [Body.characterListp, evT, evTs, special, orc, bindArgs, Ext.characterListp]
    close_ifs

theorem agree_SYMBOL_LISTP :
    ∀ vs v, defFn sym "SYMBOL-LISTP" vs = some v → ApplyConv w "SYMBOL-LISTP" vs v := by
  refine agree_schema w sym (hk := rfl) (fun vs => sz (vs.headD .nil)) [] (by simp) ?_
  intro vs v h
  match vs, h with
  | [], h | _ :: _ :: _, h => exact absurd (show none = some v from h) (by simp)
  | [a], h =>
    obtain rfl := Option.some.inj h
    refine ⟨rfl, ?_⟩
    rcases a with _ | _ | ⟨x, y⟩ <;>
      simp [Body.symbolListp, evT, evTs, special, orc, bindArgs, Ext.symbolListp]
    close_ifs

theorem agree_MAKE_CHARACTER_LIST :
    ∀ vs v, defFn sym "MAKE-CHARACTER-LIST" vs = some v →
      ApplyConv w "MAKE-CHARACTER-LIST" vs v := by
  refine agree_schema w sym (hk := rfl) (fun vs => sz (vs.headD .nil)) [] (by simp) ?_
  intro vs v h
  match vs, h with
  | [], h | _ :: _ :: _, h => exact absurd (show none = some v from h) (by simp)
  | [a], h =>
    obtain rfl := Option.some.inj h
    refine ⟨rfl, ?_⟩
    rcases a with _ | _ | ⟨x, y⟩ <;>
      simp [Body.makeCharacterList, evT, evTs, special, orc, bindArgs, Ext.makeCharacterList]
    close_ifs

theorem agree_MEMBER_EQUAL :
    ∀ vs v, defFn sym "MEMBER-EQUAL" vs = some v → ApplyConv w "MEMBER-EQUAL" vs v := by
  refine agree_schema w sym (hk := rfl) (fun vs => sz (vs.getD 1 .nil)) [] (by simp) ?_
  intro vs v h
  match vs, h with
  | [], h | [_], h | _ :: _ :: _ :: _, h => exact absurd (show none = some v from h) (by simp)
  | [x, l], h =>
    obtain rfl := Option.some.inj h
    refine ⟨rfl, ?_⟩
    rcases l with _ | _ | ⟨a, b⟩ <;>
      simp [Body.memberEqual, evT, evTs, special, orc, bindArgs, Ext.memberEqual]
    close_ifs

theorem agree_NO_DUPLICATESP_EQUAL :
    ∀ vs v, defFn sym "NO-DUPLICATESP-EQUAL" vs = some v →
      ApplyConv w "NO-DUPLICATESP-EQUAL" vs v := by
  refine agree_schema w sym (hk := rfl) (fun vs => sz (vs.headD .nil)) ["MEMBER-EQUAL"]
    (by intro g hg; obtain rfl := List.mem_singleton.mp hg; exact agree_MEMBER_EQUAL w sym) ?_
  intro vs v h
  match vs, h with
  | [], h | _ :: _ :: _, h => exact absurd (show none = some v from h) (by simp)
  | [a], h =>
    obtain rfl := Option.some.inj h
    refine ⟨rfl, ?_⟩
    rcases a with _ | _ | ⟨x, y⟩ <;>
      simp [Body.noDuplicatespEqual, evT, evTs, special, orc, bindArgs, Ext.noDuplicatespEqual]
    close_ifs

theorem agree_ACL2_COUNT :
    ∀ vs v, defFn sym "ACL2-COUNT" vs = some v → ApplyConv w "ACL2-COUNT" vs v := by
  refine agree_schema w sym (hk := rfl) (fun vs => szc (vs.headD .nil)) ["INTEGER-ABS", "LENGTH"]
    (by
      intro g hg
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl
      · exact agree_INTEGER_ABS w sym
      · exact agree_LENGTH w sym) ?_
  intro vs v h
  match vs, h with
  | [], h | _ :: _ :: _, h => exact absurd (show none = some v from h) (by simp)
  | [a], h =>
    obtain rfl := Option.some.inj h
    refine ⟨rfl, ?_⟩
    rcases a with _ | (_ | _ | _ | (n | ⟨n, d, hc⟩ | ⟨r, i, hi⟩) | _) | _
    case atom.number.complex =>
      have hr := acl2Count_realpart_complex r i hi
      have hi' := acl2Count_imagpart_complex r i hi
      simp only [Logic.realpart, Logic.imagpart] at hr hi'
      have hL : Ext.acl2Count (.atom (.number (.complex r i hi))) =
          Logic.plus (intVal 1)
            (Logic.plus (Ext.ratCount (.atom (.number (Number.fromRat r))))
              (Ext.ratCount (.atom (.number (Number.fromRat i))))) := rfl
      simp [Body.acl2Count, evT, evTs, special, orc, bindArgs, hL, hr, hi']
    all_goals simp [Body.acl2Count, evT, evTs, special, orc, bindArgs, Ext.acl2Count, Ext.ratCount]

/-! For the two ordinal functions `Logic.toBool` is kept folded and driven by
these lemmas (unfolding it, as the proofs above do, leaves conditions that
are matches on `if`s). -/

theorem toBool_t : Logic.toBool SExpr.t = true := rfl
theorem toBool_nil : Logic.toBool SExpr.nil = false := rfl
theorem toBool_cons (a b : SExpr) : Logic.toBool (.cons a b) = true := rfl
theorem toBool_atom (a : Atom) : Logic.toBool (.atom a) = true := rfl
theorem toBool_ite {p : Prop} [Decidable p] (a b : SExpr) :
    Logic.toBool (if p then a else b) = if p then Logic.toBool a else Logic.toBool b := by
  split <;> rfl

/-- The four non-recursive ordinal accessors, as `lower` functions. -/
theorem agree_ordinal_accessors :
    ∀ g ∈ ["O-FINP", "O-FIRST-EXPT", "O-FIRST-COEFF", "O-RST"],
      ∀ vs v, defFn sym g vs = some v → ApplyConv w g vs v := by
  intro g hg
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl
  · exact agree_O_FINP w sym
  · exact agree_O_FIRST_EXPT w sym
  · exact agree_O_FIRST_COEFF w sym
  · exact agree_O_RST w sym

theorem agree_OLt : ∀ vs v, defFn sym "O<" vs = some v → ApplyConv w "O<" vs v := by
  refine agree_schema w sym (hk := rfl) (fun vs => sz (vs.headD .nil))
    ["O-FINP", "O-FIRST-EXPT", "O-FIRST-COEFF", "O-RST"] (agree_ordinal_accessors w sym) ?_
  intro vs v h
  match vs, h with
  | [], h | [_], h | _ :: _ :: _ :: _, h => exact absurd (show none = some v from h) (by simp)
  | [x, y], h =>
    obtain rfl := Option.some.inj h
    refine ⟨rfl, ?_⟩
    rcases x with _ | _ | ⟨(_ | _ | ⟨e, c⟩), r⟩ <;> rcases y with _ | _ | ⟨(_ | _ | ⟨e', c'⟩), s⟩ <;>
      simp [Body.oLt, evT, evTs, special, orc, bindArgs, Ext.oLt, Ext.oLtFin, Ext.oFirstExpt,
        Ext.oFirstCoeff, -Logic.toBool, toBool_atom, toBool_ite]
    close_ifs

theorem agree_O_P : ∀ vs v, defFn sym "O-P" vs = some v → ApplyConv w "O-P" vs v := by
  refine agree_schema w sym (hk := rfl) (fun vs => sz (vs.headD .nil))
    ["O-FINP", "O-FIRST-EXPT", "O-FIRST-COEFF", "O-RST", "O<"]
    (by
      intro g hg
      rcases List.mem_cons.mp hg with rfl | hg
      · exact agree_O_FINP w sym
      rcases List.mem_cons.mp hg with rfl | hg
      · exact agree_O_FIRST_EXPT w sym
      rcases List.mem_cons.mp hg with rfl | hg
      · exact agree_O_FIRST_COEFF w sym
      rcases List.mem_cons.mp hg with rfl | hg
      · exact agree_O_RST w sym
      obtain rfl := List.mem_singleton.mp hg
      exact agree_OLt w sym) ?_
  intro vs v h
  match vs, h with
  | [], h | _ :: _ :: _, h => exact absurd (show none = some v from h) (by simp)
  | [x], h =>
    obtain rfl := Option.some.inj h
    refine ⟨rfl, ?_⟩
    rcases x with _ | _ | ⟨(_ | _ | ⟨e, c⟩), r⟩ <;>
      simp [Body.oP, evT, evTs, special, orc, bindArgs, Ext.oP, Ext.oFirstExpt,
        Ext.oFirstCoeff, -Logic.toBool, toBool_atom, toBool_ite]
    close_ifs

/-! ## The 15 together -/

/-- The 15 functions with an agreement theorem, each with its arity. -/
def definedSig : List (String × Nat) :=
  [("ACL2-COUNT", 1), ("BAD-ATOM", 1), ("CHARACTER-LISTP", 1), ("INTEGER-ABS", 1),
   ("LENGTH", 1), ("MAKE-CHARACTER-LIST", 1), ("MEMBER-EQUAL", 2),
   ("NO-DUPLICATESP-EQUAL", 1), ("O-FINP", 1), ("O-FIRST-COEFF", 1), ("O-FIRST-EXPT", 1),
   ("O<", 2), ("O-P", 1), ("O-RST", 1), ("SYMBOL-LISTP", 1)]

/-- For each of the 15 functions, at its arity: `defFn` (hence `ourStruct`)
    gives a value, `evalOpt` running ACL2's definition converges to that
    value, the name is not a builtin (so `ourFn` does reach `defFn`), and it
    is not a special form. -/
theorem defined_agree {f : String} {n : Nat} (hf : (f, n) ∈ definedSig) (vs : List SExpr)
    (hlen : vs.length = n) :
    ∃ v, defFn sym f vs = some v ∧ ApplyConv w f vs v ∧ callBuiltin f vs = none ∧
      special f = false := by
  simp only [definedSig, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hf
  have one : ∀ {us : List SExpr}, us.length = 1 → ∃ a, us = [a] := fun h =>
    List.length_eq_one_iff.mp h
  have two : ∀ {us : List SExpr}, us.length = 2 → ∃ a b, us = [a, b] := fun h =>
    List.length_eq_two.mp h
  rcases hf with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · obtain ⟨a, rfl⟩ := one hlen
    exact ⟨_, rfl, agree_ACL2_COUNT w sym _ _ rfl, rfl, rfl⟩
  · obtain ⟨a, rfl⟩ := one hlen
    exact ⟨_, rfl, agree_BAD_ATOM w sym _ _ rfl, rfl, rfl⟩
  · obtain ⟨a, rfl⟩ := one hlen
    exact ⟨_, rfl, agree_CHARACTER_LISTP w sym _ _ rfl, rfl, rfl⟩
  · obtain ⟨a, rfl⟩ := one hlen
    exact ⟨_, rfl, agree_INTEGER_ABS w sym _ _ rfl, rfl, rfl⟩
  · obtain ⟨a, rfl⟩ := one hlen
    exact ⟨_, rfl, agree_LENGTH w sym _ _ rfl, rfl, rfl⟩
  · obtain ⟨a, rfl⟩ := one hlen
    exact ⟨_, rfl, agree_MAKE_CHARACTER_LIST w sym _ _ rfl, rfl, rfl⟩
  · obtain ⟨a, b, rfl⟩ := two hlen
    exact ⟨_, rfl, agree_MEMBER_EQUAL w sym _ _ rfl, rfl, rfl⟩
  · obtain ⟨a, rfl⟩ := one hlen
    exact ⟨_, rfl, agree_NO_DUPLICATESP_EQUAL w sym _ _ rfl, rfl, rfl⟩
  · obtain ⟨a, rfl⟩ := one hlen
    exact ⟨_, rfl, agree_O_FINP w sym _ _ rfl, rfl, rfl⟩
  · obtain ⟨a, rfl⟩ := one hlen
    exact ⟨_, rfl, agree_O_FIRST_COEFF w sym _ _ rfl, rfl, rfl⟩
  · obtain ⟨a, rfl⟩ := one hlen
    exact ⟨_, rfl, agree_O_FIRST_EXPT w sym _ _ rfl, rfl, rfl⟩
  · obtain ⟨a, b, rfl⟩ := two hlen
    exact ⟨_, rfl, agree_OLt w sym _ _ rfl, rfl, rfl⟩
  · obtain ⟨a, rfl⟩ := one hlen
    exact ⟨_, rfl, agree_O_P w sym _ _ rfl, rfl, rfl⟩
  · obtain ⟨a, rfl⟩ := one hlen
    exact ⟨_, rfl, agree_O_RST w sym _ _ rfl, rfl, rfl⟩
  · obtain ⟨a, rfl⟩ := one hlen
    exact ⟨_, rfl, agree_SYMBOL_LISTP w sym _ _ rfl, rfl, rfl⟩

/-! ### The same, written as calls

`(f 'a)` evaluated by `evalOpt` in the empty environment: for every argument
value, there is a fuel bound beyond which `evalOpt` returns the `Ext` value. -/

omit [HasKestrelDefs w] in
theorem mapM_quoted (m : Nat) (env : Env) : ∀ vs : List SExpr,
    ((vs.map Tm.quote).map Tm.toSExpr).mapM (evalOpt (m + 1) w env) = some vs
  | [] => by simp
  | a :: as => by
    have ha : evalOpt (m + 1) w env (Tm.quote a).toSExpr = some a := by
      simp [evalOpt, Tm.toSExpr, Symbol.isNamed]
    simp only [List.map_cons, List.mapM_cons, ha, mapM_quoted m env as]
    rfl

omit [HasKestrelDefs w] in
/-- A call of a function on quoted values converges when the function does
    on those values. -/
theorem conv_quoted_call {f : String} {vs : List SExpr} {v : SExpr} (hsp : special f = false)
    (h : ApplyConv w f vs v) (env : Env) :
    Conv w env (Tm.call f (vs.map Tm.quote)).toSExpr v := by
  refine conv_call hsp (toList?_toSExprs_tm _) ⟨1, fun n hn => ?_⟩ h
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  exact mapM_quoted w m env vs

theorem evalOpt_ACL2_COUNT (a : SExpr) (env : Env) :
    ∃ N, ∀ n ≥ N, evalOpt n w env (Tm.call "ACL2-COUNT" [.quote a]).toSExpr = some (Ext.acl2Count a) :=
  conv_quoted_call w (vs := [a]) rfl (agree_ACL2_COUNT w (fun _ _ => .nil) [a] _ rfl) env

theorem evalOpt_BAD_ATOM (a : SExpr) (env : Env) :
    ∃ N, ∀ n ≥ N, evalOpt n w env (Tm.call "BAD-ATOM" [.quote a]).toSExpr = some (Ext.badAtom a) :=
  conv_quoted_call w (vs := [a]) rfl (agree_BAD_ATOM w (fun _ _ => .nil) [a] _ rfl) env

theorem evalOpt_CHARACTER_LISTP (a : SExpr) (env : Env) :
    ∃ N, ∀ n ≥ N, evalOpt n w env (Tm.call "CHARACTER-LISTP" [.quote a]).toSExpr = some (Ext.characterListp a) :=
  conv_quoted_call w (vs := [a]) rfl (agree_CHARACTER_LISTP w (fun _ _ => .nil) [a] _ rfl) env

theorem evalOpt_INTEGER_ABS (a : SExpr) (env : Env) :
    ∃ N, ∀ n ≥ N, evalOpt n w env (Tm.call "INTEGER-ABS" [.quote a]).toSExpr = some (Ext.integerAbs a) :=
  conv_quoted_call w (vs := [a]) rfl (agree_INTEGER_ABS w (fun _ _ => .nil) [a] _ rfl) env

theorem evalOpt_LENGTH (a : SExpr) (env : Env) :
    ∃ N, ∀ n ≥ N, evalOpt n w env (Tm.call "LENGTH" [.quote a]).toSExpr = some (Ext.length a) :=
  conv_quoted_call w (vs := [a]) rfl (agree_LENGTH w (fun _ _ => .nil) [a] _ rfl) env

theorem evalOpt_MAKE_CHARACTER_LIST (a : SExpr) (env : Env) :
    ∃ N, ∀ n ≥ N, evalOpt n w env (Tm.call "MAKE-CHARACTER-LIST" [.quote a]).toSExpr = some (Ext.makeCharacterList a) :=
  conv_quoted_call w (vs := [a]) rfl (agree_MAKE_CHARACTER_LIST w (fun _ _ => .nil) [a] _ rfl) env

theorem evalOpt_MEMBER_EQUAL (a b : SExpr) (env : Env) :
    ∃ N, ∀ n ≥ N,
      evalOpt n w env (Tm.call "MEMBER-EQUAL" [.quote a, .quote b]).toSExpr = some (Ext.memberEqual a b) :=
  conv_quoted_call w (vs := [a, b]) rfl (agree_MEMBER_EQUAL w (fun _ _ => .nil) [a, b] _ rfl) env

theorem evalOpt_NO_DUPLICATESP_EQUAL (a : SExpr) (env : Env) :
    ∃ N, ∀ n ≥ N, evalOpt n w env (Tm.call "NO-DUPLICATESP-EQUAL" [.quote a]).toSExpr = some (Ext.noDuplicatespEqual a) :=
  conv_quoted_call w (vs := [a]) rfl (agree_NO_DUPLICATESP_EQUAL w (fun _ _ => .nil) [a] _ rfl) env

theorem evalOpt_O_FINP (a : SExpr) (env : Env) :
    ∃ N, ∀ n ≥ N, evalOpt n w env (Tm.call "O-FINP" [.quote a]).toSExpr = some (Logic.atom a) :=
  conv_quoted_call w (vs := [a]) rfl (agree_O_FINP w (fun _ _ => .nil) [a] _ rfl) env

theorem evalOpt_O_FIRST_COEFF (a : SExpr) (env : Env) :
    ∃ N, ∀ n ≥ N, evalOpt n w env (Tm.call "O-FIRST-COEFF" [.quote a]).toSExpr = some (Ext.oFirstCoeff a) :=
  conv_quoted_call w (vs := [a]) rfl (agree_O_FIRST_COEFF w (fun _ _ => .nil) [a] _ rfl) env

theorem evalOpt_O_FIRST_EXPT (a : SExpr) (env : Env) :
    ∃ N, ∀ n ≥ N, evalOpt n w env (Tm.call "O-FIRST-EXPT" [.quote a]).toSExpr = some (Ext.oFirstExpt a) :=
  conv_quoted_call w (vs := [a]) rfl (agree_O_FIRST_EXPT w (fun _ _ => .nil) [a] _ rfl) env

theorem evalOpt_OLt (a b : SExpr) (env : Env) :
    ∃ N, ∀ n ≥ N,
      evalOpt n w env (Tm.call "O<" [.quote a, .quote b]).toSExpr = some (Ext.oLt a b) :=
  conv_quoted_call w (vs := [a, b]) rfl (agree_OLt w (fun _ _ => .nil) [a, b] _ rfl) env

theorem evalOpt_O_P (a : SExpr) (env : Env) :
    ∃ N, ∀ n ≥ N, evalOpt n w env (Tm.call "O-P" [.quote a]).toSExpr = some (Ext.oP a) :=
  conv_quoted_call w (vs := [a]) rfl (agree_O_P w (fun _ _ => .nil) [a] _ rfl) env

theorem evalOpt_O_RST (a : SExpr) (env : Env) :
    ∃ N, ∀ n ≥ N, evalOpt n w env (Tm.call "O-RST" [.quote a]).toSExpr = some (Logic.cdr a) :=
  conv_quoted_call w (vs := [a]) rfl (agree_O_RST w (fun _ _ => .nil) [a] _ rfl) env

theorem evalOpt_SYMBOL_LISTP (a : SExpr) (env : Env) :
    ∃ N, ∀ n ≥ N, evalOpt n w env (Tm.call "SYMBOL-LISTP" [.quote a]).toSExpr = some (Ext.symbolListp a) :=
  conv_quoted_call w (vs := [a]) rfl (agree_SYMBOL_LISTP w (fun _ _ => .nil) [a] _ rfl) env

/-! ## `MEMBER-SYMBOL-NAME`: the definition does not run

ACL2's body is `(IF (CONSP L) (IF (EQUAL STR (SYMBOL-NAME (CAR L))) L …) 'NIL)`.
`SYMBOL-NAME` is an ACL2 primitive (no defun, so no world entry) and is not in
`callBuiltin`. On a non-cons `L` the evaluator returns `NIL`, which is the
`Ext` value; on a cons it reaches `(SYMBOL-NAME (CAR L))` and returns `none`
at every fuel. -/

theorem callBuiltin_SYMBOL_NAME (vs : List SExpr) : callBuiltin "SYMBOL-NAME" vs = none := by
  rcases vs with _ | ⟨a, _ | ⟨b, _ | ⟨c, r⟩⟩⟩ <;> rfl

/-- On a non-cons list argument, `evalOpt` running ACL2's
    `MEMBER-SYMBOL-NAME` converges to the `Ext` value (`NIL`). -/
theorem memberSymbolName_atom (s l : SExpr) (hl : Logic.consp l = SExpr.nil) :
    ApplyConv w "MEMBER-SYMBOL-NAME" [s, l] (Ext.memberSymbolName sym s l) := by
  refine applyConv_of_evT w (hk := rfl)
    (orc_ok w sym (lower := []) (rec := fun _ _ => none) (by simp) (by simp)) rfl ?_
  rcases l with _ | _ | ⟨a, b⟩
  · simp [Body.memberSymbolName, evT, evTs, special, orc, bindArgs, Ext.memberSymbolName]
  · simp [Body.memberSymbolName, evT, evTs, special, orc, bindArgs, Ext.memberSymbolName]
  · simp at hl

omit [HasKestrelDefs w] in
/-- A call of `SYMBOL-NAME` never evaluates, in a world that does not define
    it. -/
theorem symbolName_call_none (hSN : w.defs.get? (mkSym "SYMBOL-NAME") = none) (n : Nat)
    (env : Env) (args : List Tm) :
    evalOpt n w env (Tm.call "SYMBOL-NAME" args).toSExpr = none := by
  cases n with
  | zero => rfl
  | succ m =>
    have hq : (mkSym "SYMBOL-NAME").isNamed "QUOTE" = false := by decide
    have hi : (mkSym "SYMBOL-NAME").isNamed "IF" = false := by decide
    have hl : ((mkSym "SYMBOL-NAME").isNamed "LET" || (mkSym "SYMBOL-NAME").isNamed "LET*")
        = false := by decide
    simp only [Tm.toSExpr, evalOpt, evalOptStep_cons_symbol, hq, hi, hl, toList?_toSExprs_tm]
    cases (args.map Tm.toSExpr).mapM (evalOpt m w env) <;>
      simp [hSN, callBuiltinSym_of_acl2 (s := mkSym "SYMBOL-NAME") rfl, callBuiltin_SYMBOL_NAME]

/-- FINDING. On a cons list argument, `evalOpt` running ACL2's definition of
    `MEMBER-SYMBOL-NAME` returns `none` at every fuel: the agreement
    statement is false for this function, whatever `Ext` says. The fault is
    the evaluator's primitive table (no `SYMBOL-NAME`), not `Ext` and not the
    captured definition. -/
theorem memberSymbolName_diverges (hSN : w.defs.get? (mkSym "SYMBOL-NAME") = none)
    (s a b : SExpr) (n : Nat) :
    applyFn n w "MEMBER-SYMBOL-NAME" [s, .cons a b] = none := by
  have hdef := HasKestrelDefs.defs (w := w) "MEMBER-SYMBOL-NAME" _ (rfl : kdef _ = some _)
  simp only [applyFn, hdef, kEntry, List.map_cons, List.map_nil, List.length_cons,
    List.length_nil, ↓reduceIte]
  generalize henv : bindArgs [mkSym "STR", mkSym "L"] [s, .cons a b] = env
  -- the test `(CONSP L)` can only evaluate to `T`
  have htest : ∀ m cv, evalOpt m w env (Tm.call "CONSP" [Tm.var "L"]).toSExpr = some cv →
      Logic.toBool cv = true := by
    intro m cv hm
    obtain ⟨N, hN⟩ := evT_sound (w := w)
      (orc_ok w (fun _ _ => SExpr.nil) (lower := []) (rec := fun _ _ => none) (by simp)
        (by simp)) env
      (Tm.call "CONSP" [Tm.var "L"]) SExpr.t
      (by subst henv; simp [evT, evTs, special, orc, bindArgs])
    have h1 := evalOpt_ge_fuel m (max m N) w env _ cv hm (by omega)
    rw [hN (max m N) (by omega)] at h1
    obtain rfl := Option.some.inj h1
    rfl
  -- the inner test `(EQUAL STR (SYMBOL-NAME (CAR L)))` never evaluates
  have hEQ : ∀ k, evalOpt k w env (Tm.call "EQUAL" [Tm.var "STR",
      Tm.call "SYMBOL-NAME" [Tm.call "CAR" [Tm.var "L"]]]).toSExpr = none := by
    intro k
    cases k with
    | zero => rfl
    | succ j =>
      have hsn := symbolName_call_none w hSN j env [Tm.call "CAR" [Tm.var "L"]]
      have hq : (mkSym "EQUAL").isNamed "QUOTE" = false := by decide
      have hi : (mkSym "EQUAL").isNamed "IF" = false := by decide
      have hl : ((mkSym "EQUAL").isNamed "LET" || (mkSym "EQUAL").isNamed "LET*")
          = false := by decide
      rw [Tm.toSExpr]
      simp only [evalOpt, evalOptStep_cons_symbol, hq, hi, hl, toList?_toSExprs_tm,
        List.map_cons, List.map_nil, List.mapM_cons]
      rw [hsn]
      cases evalOpt j w env (Tm.var "STR").toSExpr <;> simp
  have hIn : ∀ k, evalOpt k w env (Tm.ite (Tm.call "EQUAL" [Tm.var "STR",
      Tm.call "SYMBOL-NAME" [Tm.call "CAR" [Tm.var "L"]]]) (Tm.var "L")
      (Tm.call "MEMBER-SYMBOL-NAME" [Tm.var "STR", Tm.call "CDR" [Tm.var "L"]])).toSExpr
        = none := by
    intro k
    cases k with
    | zero => rfl
    | succ j =>
      have hq : (mkSym "IF").isNamed "QUOTE" = false := by decide
      have hi : (mkSym "IF").isNamed "IF" = true := by decide
      rw [Tm.toSExpr]
      simp only [evalOpt, evalOptStep_cons_symbol, hq, hi, SExpr.toList?]
      simp [hEQ j]
  cases n with
  | zero => rfl
  | succ m =>
    have hq : (mkSym "IF").isNamed "QUOTE" = false := by decide
    have hi : (mkSym "IF").isNamed "IF" = true := by decide
    show evalOpt (m + 1) w env (Tm.ite (Tm.call "CONSP" [Tm.var "L"])
      (Tm.ite (Tm.call "EQUAL" [Tm.var "STR",
        Tm.call "SYMBOL-NAME" [Tm.call "CAR" [Tm.var "L"]]]) (Tm.var "L")
        (Tm.call "MEMBER-SYMBOL-NAME" [Tm.var "STR", Tm.call "CDR" [Tm.var "L"]]))
      (Tm.quote SExpr.nil)).toSExpr = none
    rw [Tm.toSExpr]
    simp only [evalOpt, evalOptStep_cons_symbol, hq, hi, SExpr.toList?]
    cases hc : evalOpt m w env (Tm.call "CONSP" [Tm.var "L"]).toSExpr with
    | none => simp [hc]
    | some cv => simp [hc, htest m cv hc, hIn m, -Logic.toBool]

end ACL2.Soundness
