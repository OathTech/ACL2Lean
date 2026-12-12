import Soundness.WorldBridge

/-!
# From translated ACL2 terms to Kestrel terms

`translate w tot b` turns an evaluator term `b` (a defun body or a theorem
statement as ACL2 logs it: translated, macros expanded, constants quoted)
into a Kestrel term, or refuses. `translate_denotes`: what it returns
denotes `b` in `worldStruct w sym` (`Denotes`, `Soundness/WorldStruct.lean`),
given `WorldOK w` and that the functions listed in `tot` are total in `w`.

Covered:

* variables: legal variables of the evaluator (`legalVariable`) that are
  ACL2-package symbols with ASCII names;
* `NIL`, integers, strings and characters, bare or quoted; quoted `T`;
  quoted conses of these;
* `(IF c a b)`;
* calls of an evaluator builtin at a fixed arity (`builtin1`, `builtin2`);
* calls of a function `w` defines that is listed in `tot` at that arity;
* lambda applications `((LAMBDA (x…) body) a…)` whose body mentions exactly
  the formals: translated by substituting the actuals (the Kestrel syntax
  has no binder).

Refused (the result is `none`, never a stand-in term):

* quoted symbols other than `T` and `NIL`, and keywords: their Kestrel
  terms are calls of `INTERN-IN-PACKAGE-OF-SYMBOL`, whose value depends on
  the reading of the symbol/package primitives;
* a bare symbol that is not a legal variable: `T` (the evaluator gives it
  the value `T`, and it could be translated as the constant; it does not
  occur bare in a logged term, which has `'T`), and the symbols the
  evaluator itself refuses (`*c*`, `&rest`, `pi`, …);
* rational and complex constants;
* `LET`/`LET*` (surface forms; logged bodies have lambdas), the variadic
  builtin `LIST`, and symbols outside the ACL2 package or with a non-ASCII
  name;
* a lambda with a formal its body does not use, or a body with a variable
  that is not a formal (ACL2's translated lambdas are closed);
* calls of anything else: a function not in `tot`, a builtin at a wrong
  arity, a name the world does not define.

A function symbol is given the package the Kestrel axioms use for it:
`COMMON-LISP` for the names the `ACL2` package imports, else `ACL2`
(`ksym`). The structure ignores the package; the choice matters only to
what the Kestrel logic can prove about the symbol.

`defAxioms w tot` is the finite set of definitional axioms `f(xs) = B` for
the functions listed in `tot` whose body translates; `defAxioms_isDefAxiom`
says each is a definitional axiom in the sense of `IsDefAxiom`.
-/

namespace ACL2.Soundness

open ACL2.Logic (lispSym acl2Sym constNil symT callCons commonLispSymbolNames)
open SymInterp (AsciiS bytes dec dec_bytes)

/-! ## Symbols -/

/-- The Kestrel symbol for an evaluator name: in `COMMON-LISP` when the
    `ACL2` package imports the name, else in `ACL2`. -/
def ksym (n : String) : KSymbol :=
  ⟨bytes (if n ∈ commonLispSymbolNames then "COMMON-LISP" else "ACL2"), bytes n⟩

theorem kname_ksym {n : String} (h : AsciiS n) : kname (ksym n) = n := dec_bytes h

/-- `ksym` gives the symbols the Kestrel axioms are written with (a spot
    check on names from both packages, not a statement about all of them). -/
theorem ksym_spot :
    ksym "IF" = lispSym "IF" ∧ ksym "EQUAL" = lispSym "EQUAL" ∧ ksym "CONS" = lispSym "CONS" ∧
      ksym "CONSP" = lispSym "CONSP" ∧ ksym "CAR" = lispSym "CAR" ∧ ksym "CDR" = lispSym "CDR" ∧
      ksym "BINARY-+" = acl2Sym "BINARY-+" ∧ ksym "BINARY-*" = acl2Sym "BINARY-*" ∧
      ksym "O-P" = acl2Sym "O-P" ∧ ksym "ACL2-COUNT" = acl2Sym "ACL2-COUNT" := by
  decide +kernel

/-- The Kestrel symbol for an evaluator symbol, if it is an ACL2-package
    symbol with an ASCII name. -/
def ksymOf? (s : Symbol) : Option KSymbol :=
  if s.package = "ACL2" ∧ AsciiS s.name then some (ksym s.name) else none

theorem toSym_ksymOf {s : Symbol} {k : KSymbol} (h : ksymOf? s = some k) : toSym k = s := by
  unfold ksymOf? at h
  split at h
  · rename_i hc
    obtain rfl := Option.some.inj h
    obtain ⟨p, n, c⟩ := s
    obtain ⟨rfl, hn⟩ := hc
    simp only [toSym, kname_ksym hn]
  · cases h

theorem forall₂_of_mapM {α β : Type} {f : α → Option β} : ∀ {l : List α} {l' : List β},
    l.mapM f = some l' → List.Forall₂ (fun a b => f a = some b) l l'
  | [], l', h => by
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at h
    subst h; exact List.Forall₂.nil
  | a :: l, l', h => by
    rw [List.mapM_cons] at h
    cases ha : f a with
    | none => simp [ha] at h
    | some b =>
      cases hl : l.mapM f with
      | none => simp [ha, hl] at h
      | some bs =>
        simp only [ha, hl, Option.bind_eq_bind, Option.bind_some, Option.pure_def,
          Option.some.injEq] at h
        subst h
        exact List.Forall₂.cons ha (forall₂_of_mapM hl)

theorem map_toSym_of_mapM : ∀ {ss : List Symbol} {ks : List KSymbol},
    List.Forall₂ (fun s k => ksymOf? s = some k) ss ks → ks.map toSym = ss
  | [], [], _ => rfl
  | s :: ss, k :: ks, h => by
    obtain ⟨h1, h2⟩ := List.forall₂_cons.mp h
    rw [List.map_cons, toSym_ksymOf h1, map_toSym_of_mapM h2]

/-! ## Constants -/

/-- The Kestrel term for a quoted constant: `NIL`, an integer, a string, a
    character, `T`, or a cons of these. -/
def transQ : SExpr → Option KTerm
  | .nil => some constNil
  | .atom (.number (.int i)) => some (ACL2.Logic.Term.int i)
  | .atom (.string cs) => some (ACL2.Logic.Term.string cs)
  | .atom (.char c) => some (ACL2.Logic.Term.char c)
  | .atom (.symbol s) => if s = { name := "T" } then some symT else none
  | .atom _ => none
  | .cons a b => (transQ a).bind fun A => (transQ b).bind fun B => some (callCons A B)

theorem evalTerm_int (sym : SymPrims) (ρ : Valuation SExpr) (i : Int) :
    evalTerm (ourStruct sym) ρ (ACL2.Logic.Term.int i) = intVal i := by
  unfold ACL2.Logic.Term.int
  split
  · rename_i h
    rw [evalTerm_nat]; congr 3; omega
  · rename_i h
    simp only [ACL2.Logic.Term.neg]
    rw [evalTerm_int_neg]; congr 3; omega

/-- A translated constant evaluates to the constant, under any valuation. -/
theorem transQ_eval (sym : SymPrims) [SymLayer sym] (ρ : Valuation SExpr) :
    ∀ (v : SExpr) (Q : KTerm), transQ v = some Q → evalTerm (ourStruct sym) ρ Q = v
  | .nil, Q, h => by
    obtain rfl := Option.some.inj h
    simp [ksimp]
  | .atom (.number (.int i)), Q, h => by
    obtain rfl := Option.some.inj h
    exact evalTerm_int sym ρ i
  | .atom (.number (.rational _ _ _)), Q, h => by simp [transQ] at h
  | .atom (.number (.complex _ _ _)), Q, h => by simp [transQ] at h
  | .atom (.string cs), Q, h => by
    obtain rfl := Option.some.inj h
    exact evalTerm_string sym ρ cs
  | .atom (.char c), Q, h => by
    obtain rfl := Option.some.inj h
    exact evalTerm_char sym ρ c
  | .atom (.symbol s), Q, h => by
    simp only [transQ] at h
    split at h
    · rename_i hs
      obtain rfl := Option.some.inj h
      rw [hs]; exact SymLayer.t ρ
    · cases h
  | .atom (.keyword _), Q, h => by simp [transQ] at h
  | .cons a b, Q, h => by
    simp only [transQ] at h
    cases ha : transQ a with
    | none => simp [ha] at h
    | some A =>
      cases hb : transQ b with
      | none => simp [ha, hb] at h
      | some B =>
        simp only [ha, hb, Option.bind_some, Option.some.injEq] at h
        subst h
        simp only [callCons, ksimp, transQ_eval sym ρ a A ha, transQ_eval sym ρ b B hb]

/-! ## Builtins at fixed arities -/

/-- The evaluator's one-argument builtins. -/
def builtin1 : List String :=
  ["CAR", "CDR", "CONSP", "ATOM", "ENDP", "NOT", "UNARY--", "UNARY-/", "-", "1+", "1-",
   "INTEGERP", "NATP", "POSP", "RATIONALP", "ACL2-NUMBERP", "ZP", "SYMBOLP", "BOOLEANP",
   "STRINGP", "CHARACTERP", "CHAR-CODE", "CODE-CHAR", "FIX", "NFIX", "IFIX", "TRUE-LISTP",
   "LEN", "EVENP", "ODDP", "NUMERATOR", "DENOMINATOR", "REALPART", "IMAGPART",
   "COMPLEX-RATIONALP", "FORCE", "DOUBLE-REWRITE", "HIDE"]

/-- The evaluator's two-argument builtins. -/
def builtin2 : List String :=
  ["CONS", "EQUAL", "EQL", "BINARY-+", "BINARY-*", "+", "-", "*", "<", "IMPLIES", "IFF",
   "LEXORDER", "EXPT", "STRING-APPEND", "COMPLEX", "COERCE"]

theorem builtin1_isSome {f : String} (h : f ∈ builtin1) (a : SExpr) :
    (callBuiltin f [a]).isSome = true := by
  simp only [builtin1, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem builtin2_isSome {f : String} (h : f ∈ builtin2) (a b : SExpr) :
    (callBuiltin f [a, b]).isSome = true := by
  simp only [builtin2, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl <;> rfl

/-- `f` is an evaluator builtin of fixed arity `n`. -/
def BuiltinAt (f : String) (n : Nat) : Prop :=
  (n = 1 ∧ f ∈ builtin1) ∨ (n = 2 ∧ f ∈ builtin2)

instance (f : String) (n : Nat) : Decidable (BuiltinAt f n) := by
  unfold BuiltinAt; infer_instance

theorem BuiltinAt.isSome {f : String} {n : Nat} (h : BuiltinAt f n) (vs : List SExpr)
    (hlen : vs.length = n) : (callBuiltin f vs).isSome = true := by
  rcases h with ⟨rfl, hf⟩ | ⟨rfl, hf⟩
  · obtain ⟨a, rfl⟩ := List.length_eq_one_iff.mp hlen
    exact builtin1_isSome hf a
  · obtain ⟨a, b, rfl⟩ := List.length_eq_two.mp hlen
    exact builtin2_isSome hf a b

/-! ## Substitution by an association list

The Kestrel `Term.subst` takes a `Finmap`; this is the same operation on a
list of pairs, which evaluates by reduction. -/

mutual
  def substL (σ : List (KSymbol × KTerm)) : KTerm → KTerm
    | .var x => (σ.lookup x).getD (.var x)
    | .const c => .const c
    | .call f args => .call f (substLs σ args)
  def substLs (σ : List (KSymbol × KTerm)) : List KTerm → List KTerm
    | [] => []
    | t :: ts => substL σ t :: substLs σ ts
end

/-- The valuation a substitution induces. -/
def substValL (S : KStruct SExpr) (ρ : Valuation SExpr) (σ : List (KSymbol × KTerm)) :
    Valuation SExpr :=
  fun x => match σ.lookup x with
    | some t => evalTerm S ρ t
    | none => ρ x

mutual
  theorem evalTerm_substL (S : KStruct SExpr) (ρ : Valuation SExpr)
      (σ : List (KSymbol × KTerm)) :
      ∀ t : KTerm, evalTerm S ρ (substL σ t) = evalTerm S (substValL S ρ σ) t
    | .var x => by
      simp only [substL, evalTerm_var, substValL]
      cases σ.lookup x <;> simp
    | .const c => by simp [substL]
    | .call f args => by
      simp only [substL, evalTerm_call]
      rw [evalTerms_substL S ρ σ args]
  theorem evalTerms_substL (S : KStruct SExpr) (ρ : Valuation SExpr)
      (σ : List (KSymbol × KTerm)) :
      ∀ ts : List KTerm,
        (substLs σ ts).map (evalTerm S ρ) = ts.map (evalTerm S (substValL S ρ σ))
    | [] => rfl
    | t :: ts => by
      simp only [substLs, List.map_cons]
      rw [evalTerm_substL S ρ σ t, evalTerms_substL S ρ σ ts]
end

mutual
  /-- The variables of what is substituted for an occurring variable occur
      in the result. -/
  theorem vars_substL (σ : List (KSymbol × KTerm)) {x : KSymbol} {A : KTerm}
      (hσ : σ.lookup x = some A) :
      ∀ t : KTerm, x ∈ termVars t → ∀ y ∈ termVars A, y ∈ termVars (substL σ t)
    | .var z, hx, y, hy => by
      simp only [termVars, List.mem_singleton] at hx
      subst hx
      simpa [substL, hσ] using hy
    | .const _, hx, _, _ => by simp [termVars] at hx
    | .call f args, hx, y, hy => by
      simp only [termVars, substL] at hx ⊢
      exact vars_substLs σ hσ args hx y hy
  theorem vars_substLs (σ : List (KSymbol × KTerm)) {x : KSymbol} {A : KTerm}
      (hσ : σ.lookup x = some A) :
      ∀ ts : List KTerm, x ∈ termsVars ts → ∀ y ∈ termVars A, y ∈ termsVars (substLs σ ts)
    | [], hx, _, _ => by simp [termsVars] at hx
    | t :: ts, hx, y, hy => by
      simp only [termsVars, substLs, List.mem_append] at hx ⊢
      rcases hx with hx | hx
      · exact Or.inl (vars_substL σ hσ t hx y hy)
      · exact Or.inr (vars_substLs σ hσ ts hx y hy)
end

theorem lookup_zip {α β : Type} [DecidableEq α] : ∀ (ks : List α) (vs : List β), ks.Nodup →
    ∀ p ∈ ks.zip vs, (ks.zip vs).lookup p.1 = some p.2
  | [], _, _, p, hp => by simp at hp
  | _ :: _, [], _, p, hp => by simp at hp
  | k :: ks, v :: vs, hnd, p, hp => by
    rw [List.nodup_cons] at hnd
    rcases List.mem_cons.mp (by simpa using hp) with rfl | hp'
    · simp
    · have hne : p.1 ≠ k := fun e => hnd.1 (e ▸ (List.of_mem_zip hp').1)
      have hb : (p.1 == k) = false := by simpa using hne
      simp only [List.zip_cons_cons, List.lookup, hb]
      exact lookup_zip ks vs hnd.2 p hp'

theorem exists_zip_right {α β : Type} : ∀ {ks : List α} {vs : List β}, ks.length = vs.length →
    ∀ k ∈ ks, ∃ v, (k, v) ∈ ks.zip vs
  | [], _, _, k, hk => by cases hk
  | _ :: _, [], h, _, _ => by simp at h
  | k0 :: ks, v0 :: vs, h, k, hk => by
    rcases List.mem_cons.mp hk with rfl | hk
    · exact ⟨v0, by simp⟩
    · obtain ⟨v, hv⟩ := exists_zip_right (by simpa using h) k hk
      exact ⟨v, by simp [hv]⟩

theorem exists_zip_left {α β : Type} : ∀ {ks : List α} {vs : List β}, ks.length = vs.length →
    ∀ v ∈ vs, ∃ k, (k, v) ∈ ks.zip vs
  | _, [], _, v, hv => by cases hv
  | [], _ :: _, h, _, _ => by simp at h
  | k0 :: ks, v0 :: vs, h, v, hv => by
    rcases List.mem_cons.mp hv with rfl | hv
    · exact ⟨k0, by simp⟩
    · obtain ⟨k, hk⟩ := exists_zip_left (by simpa using h) v hv
      exact ⟨k, by simp [hk]⟩

theorem exists_mem_termsVars {x : KSymbol} : ∀ {ts : List KTerm}, x ∈ termsVars ts →
    ∃ t ∈ ts, x ∈ termVars t
  | [], h => by simp [termsVars] at h
  | t :: ts, h => by
    simp only [termsVars, List.mem_append] at h
    rcases h with h | h
    · exact ⟨t, List.mem_cons_self, h⟩
    · obtain ⟨u, hu, hx⟩ := exists_mem_termsVars h
      exact ⟨u, List.mem_cons_of_mem _ hu, hx⟩

/-! ## The translation -/

/-- A call `(s . argsE)` with a symbol head. -/
def transCall (w : World) (tot : List (String × Nat)) (rec : SExpr → Option KTerm)
    (s : Symbol) (argsE : SExpr) : Option KTerm :=
  if s.package = "ACL2" ∧ AsciiS s.name then
    if s.name = "QUOTE" then
      match argsE with
      | .cons v .nil => transQ v
      | _ => none
    else if s.name = "IF" then
      match argsE.toList? with
      | some [c, t, e] =>
        (rec c).bind fun C => (rec t).bind fun T => (rec e).bind fun E =>
          some (.call (ksym "IF") [C, T, E])
      | _ => none
    else if special s.name = true then none
    else
      match argsE.toList? with
      | some args =>
        (args.mapM rec).bind fun As =>
          if BuiltinAt s.name args.length ∨
              ((s.name, args.length) ∈ tot ∧ (w.defs.get? (mkSym s.name)).isSome = true) then
            some (.call (ksym s.name) As)
          else none
      | none => none
  else none

/-- A lambda application `((LAMBDA formalsE body) . argsE)`. -/
def transLam (rec : SExpr → Option KTerm) (formalsE body argsE : SExpr) : Option KTerm :=
  match lamFormals? formalsE, argsE.toList? with
  | some formals, some args =>
    (args.mapM rec).bind fun As => (formals.mapM ksymOf?).bind fun ks =>
      (rec body).bind fun Bd =>
        if formals.Nodup ∧ formals.length = args.length ∧ (∀ x ∈ termVars Bd, x ∈ ks) ∧
            (∀ k ∈ ks, k ∈ termVars Bd) then
          some (substL (ks.zip As) Bd)
        else none
  | _, _ => none

/-- One layer of the translation, subterms by `rec`. -/
def transStep (w : World) (tot : List (String × Nat)) (rec : SExpr → Option KTerm) :
    SExpr → Option KTerm
  | .nil => some constNil
  | .atom (.symbol s) => if legalVariable s = true then (ksymOf? s).map .var else none
  | .atom (.number n) => transQ (.atom (.number n))
  | .atom (.string s) => transQ (.atom (.string s))
  | .atom (.char c) => transQ (.atom (.char c))
  | .atom (.keyword _) => none
  | .cons (.atom (.symbol s)) argsE => transCall w tot rec s argsE
  | .cons (.cons (.atom (.symbol lam)) (.cons formalsE (.cons body .nil))) argsE =>
    if lam = mkSym "LAMBDA" then transLam rec formalsE body argsE else none
  | _ => none

/-- The translation with a recursion budget. -/
def trans (w : World) (tot : List (String × Nat)) : Nat → SExpr → Option KTerm
  | 0, _ => none
  | n + 1, t => transStep w tot (trans w tot n) t

/-- A budget that covers the term: its number of nodes. -/
def sexprFuel : SExpr → Nat
  | .nil => 1
  | .atom _ => 1
  | .cons a b => sexprFuel a + sexprFuel b + 1

/-- The Kestrel term for a translated ACL2 term, if it is in the covered
    class (see the file comment). `tot` lists the world functions, with
    arities, that may be called. -/
def translate (w : World) (tot : List (String × Nat)) (b : SExpr) : Option KTerm :=
  trans w tot (sexprFuel b) b

/-! ## Correctness -/

section Correct

variable {w : World} (hw : WorldOK w) (sym : SymPrims) [SymLayer (worldSym w sym)]
  {tot : List (String × Nat)} (htot : ∀ p ∈ tot, Total w p.1 p.2)
  {rec : SExpr → Option KTerm}
  (hrec : ∀ b B, rec b = some B → Denotes w (worldStruct w sym) b B)

include hw htot hrec in
theorem transCall_denotes (s : Symbol) (argsE : SExpr) (B : KTerm)
    (h : transCall w tot rec s argsE = some B) :
    Denotes w (worldStruct w sym) (.cons (.atom (.symbol s)) argsE) B := by
  unfold transCall at h
  split at h
  swap
  · cases h
  rename_i hc
  obtain ⟨p, n, c⟩ := s
  obtain ⟨rfl, hn⟩ := hc
  simp only at h hn
  split at h
  · -- QUOTE
    rename_i hq
    subst hq
    split at h
    · intro ρ env _
      rw [show evalTerm (worldStruct w sym) ρ B = _ from transQ_eval (worldSym w sym) ρ _ _ h]
      exact conv_quote env _
    · cases h
  rename_i hq
  split at h
  · -- IF
    rename_i hi
    subst hi
    split at h
    swap
    · cases h
    rename_i c t e hl
    cases hC : rec c with
    | none => simp [hC] at h
    | some C =>
      cases hT : rec t with
      | none => simp [hC, hT] at h
      | some T =>
        cases hE : rec e with
        | none => simp [hC, hT, hE] at h
        | some E =>
          simp only [hC, hT, hE, Option.bind_some, Option.some.injEq] at h
          subst h
          exact denotes_if sym (kname_ksym (by decide)) hl (hrec _ _ hC) (hrec _ _ hT)
            (hrec _ _ hE)
  rename_i hi
  split at h
  · cases h
  rename_i hsp
  split at h
  swap
  · cases h
  rename_i args hl
  cases hAs : args.mapM rec with
  | none => simp [hAs] at h
  | some As =>
    simp only [hAs, Option.bind_some] at h
    split at h
    swap
    · cases h
    rename_i hcall
    obtain rfl := Option.some.inj h
    have hargs : List.Forall₂ (Denotes w (worldStruct w sym)) args As :=
      (forall₂_of_mapM hAs).imp fun _ _ hab => hrec _ _ hab
    have hlen : As.length = args.length := hargs.length_eq.symm
    have hk := kname_ksym hn
    have hsp' : special (kname (ksym n)) = false := by rw [hk]; simpa using hsp
    have key := denotes_call (S := worldStruct w sym) (F := ksym n) hsp' hl hargs (by
      rcases hcall with hb | ⟨hm, hdef⟩
      · exact callOK_builtin hw sym (by rw [hk]; exact hi) (by
          rw [hk, hlen]; exact fun vs hv => hb.isSome vs hv)
      · exact callOK_total hw sym (by rw [hk]; exact hdef) (by
          rw [hk, hlen]; exact htot _ hm))
    rw [hk] at key
    exact key

omit [SymLayer (worldSym w sym)] in
include hrec in
theorem transLam_denotes (formalsE body argsE : SExpr) (B : KTerm)
    (h : transLam rec formalsE body argsE = some B) :
    Denotes w (worldStruct w sym)
      (.cons (.cons (.atom (.symbol (mkSym "LAMBDA"))) (.cons formalsE (.cons body .nil))) argsE)
      B := by
  unfold transLam at h
  split at h
  swap
  · cases h
  rename_i formals args hf hl
  cases hAs : args.mapM rec with
  | none => simp [hAs] at h
  | some As =>
    cases hks : formals.mapM ksymOf? with
    | none => simp [hAs, hks] at h
    | some ks =>
      cases hBd : rec body with
      | none => simp [hAs, hks, hBd] at h
      | some Bd =>
        simp only [hAs, hks, hBd, Option.bind_some] at h
        split at h
        swap
        · cases h
        rename_i hcond
        obtain ⟨hnd, hlen, hclosed, hused⟩ := hcond
        obtain rfl := Option.some.inj h
        have hargs : List.Forall₂ (Denotes w (worldStruct w sym)) args As :=
          (forall₂_of_mapM hAs).imp fun _ _ hab => hrec _ _ hab
        have hfs : ks.map toSym = formals := map_toSym_of_mapM (forall₂_of_mapM hks)
        have hkl : ks.length = As.length := by
          rw [← hargs.length_eq, ← hlen, ← hfs, List.length_map]
        have hknd : ks.Nodup := List.Nodup.of_map toSym (hfs ▸ hnd)
        intro ρ env henv
        rw [evalTerm_substL]
        have hlook : ∀ p ∈ ks.zip As, (ks.zip As).lookup p.1 = some p.2 :=
          lookup_zip ks As hknd
        -- the actuals converge: each actual's variables occur in the result
        have hconv : List.Forall₂ (Conv w env) args
            (As.map (evalTerm (worldStruct w sym) ρ)) := by
          refine denotes_args hargs fun x hx => ?_
          obtain ⟨A, hA, hxA⟩ := exists_mem_termsVars hx
          obtain ⟨k, hkA⟩ := exists_zip_left hkl A hA
          exact henv x (vars_substL _ (hlook _ hkA) Bd (hused k (List.of_mem_zip hkA).1) x hxA)
        -- the body, in the extended environment
        have hbody := hrec _ _ hBd (substValL (worldStruct w sym) ρ (ks.zip As))
          (bindArgsOver env formals (As.map (evalTerm (worldStruct w sym) ρ))) (by
            intro x hx
            obtain ⟨A, hkA⟩ := exists_zip_right hkl x (hclosed x hx)
            have hmem : (toSym x, evalTerm (worldStruct w sym) ρ A) ∈
                formals.zip (As.map (evalTerm (worldStruct w sym) ρ)) := by
              rw [← hfs, List.zip_map]
              exact List.mem_map.mpr ⟨(x, A), hkA, rfl⟩
            rw [bindArgsOver_get_zip env formals _ hnd _ hmem]
            simp only [substValL, hlook _ hkA])
        exact conv_lambda hf hl (mapM_conv hconv) (by rw [List.length_map, ← hargs.length_eq, hlen])
          hbody

include hw htot hrec in
theorem transStep_denotes (b : SExpr) (B : KTerm) (h : transStep w tot rec b = some B) :
    Denotes w (worldStruct w sym) b B := by
  unfold transStep at h
  split at h
  · obtain rfl := Option.some.inj h
    intro ρ env _
    exact conv_nil env
  · split at h
    swap
    · cases h
    rename_i s hlv
    cases hk : ksymOf? s with
    | none => simp [hk] at h
    | some k =>
      simp only [hk, Option.map_some, Option.some.injEq] at h
      subst h
      have := denotes_var (w := w) (worldStruct w sym) k (by rw [toSym_ksymOf hk]; exact hlv)
      rwa [toSym_ksymOf hk] at this
  · intro ρ env _
    rw [show evalTerm (worldStruct w sym) ρ B = _ from transQ_eval (worldSym w sym) ρ _ _ h]
    exact conv_number env _
  · intro ρ env _
    rw [show evalTerm (worldStruct w sym) ρ B = _ from transQ_eval (worldSym w sym) ρ _ _ h]
    exact conv_string env _
  · intro ρ env _
    rw [show evalTerm (worldStruct w sym) ρ B = _ from transQ_eval (worldSym w sym) ρ _ _ h]
    exact conv_char env _
  · cases h
  · exact transCall_denotes hw sym htot hrec _ _ _ h
  · split at h
    · rename_i hlam
      subst hlam
      exact transLam_denotes sym hrec _ _ _ _ h
    · cases h
  · cases h

include hw htot in
theorem trans_denotes : ∀ (n : Nat) (b : SExpr) (B : KTerm), trans w tot n b = some B →
    Denotes w (worldStruct w sym) b B
  | 0, _, _, h => by cases h
  | n + 1, b, B, h =>
    transStep_denotes hw sym htot (fun b' B' h' => trans_denotes n b' B' h') b B h

include hw htot in
/-- THE TRANSLATION IS CORRECT. If `translate w tot b = some B`, the world
    is `WorldOK` and the functions listed in `tot` are total in `w`, then
    `B` denotes `b`: under any valuation, in any environment binding `B`'s
    variables accordingly, `evalOpt` converges on `b` in `w` to the value of
    `B` in `worldStruct w sym`. -/
theorem translate_denotes {b : SExpr} {B : KTerm} (h : translate w tot b = some B) :
    Denotes w (worldStruct w sym) b B :=
  trans_denotes hw sym htot _ b B h

end Correct

/-! ## The definitional axioms of a world -/

/-- The definitional axiom of the world function named `f`: `f(xs) = B`,
    with `B` the translation of its body. `none` if `w` does not define
    `f`, `f` is not listed in `tot` at its arity, a formal is repeated or
    is not an ASCII ACL2-package symbol, the body is outside the translated
    class, or the body has a variable that is not a formal. -/
def defAxiom? (w : World) (tot : List (String × Nat)) (f : String) : Option KFormula :=
  match w.defs.get? (mkSym f) with
  | some (formals, body) =>
    (formals.mapM ksymOf?).bind fun xs => (translate w tot body).bind fun B =>
      if AsciiS f ∧ formals.Nodup ∧ (f, formals.length) ∈ tot ∧ (∀ x ∈ termVars B, x ∈ xs) then
        some (.eq (.call (ksym f) (xs.map .var)) B)
      else none
  | none => none

/-- The definitional axioms of `w` for the functions listed in `tot`, as a
    finite set of Kestrel formulas. A listed function with no axiom
    (`defAxiom?` is `none`) contributes nothing. -/
def defAxioms (w : World) (tot : List (String × Nat)) : Finset KFormula :=
  ((tot.map Prod.fst).filterMap (defAxiom? w tot)).toFinset

/-- Each member of `defAxioms w tot` is a definitional axiom of `w` in the
    sense of `IsDefAxiom`, when the functions listed in `tot` are total. -/
theorem defAxioms_isDefAxiom {w : World} (hw : WorldOK w) (sym : SymPrims)
    [SymLayer (worldSym w sym)] {tot : List (String × Nat)}
    (htot : ∀ p ∈ tot, Total w p.1 p.2) {ψ : KFormula} (hψ : ψ ∈ defAxioms w tot) :
    IsDefAxiom w (worldStruct w sym) ψ := by
  simp only [defAxioms, List.mem_toFinset, List.mem_filterMap] at hψ
  obtain ⟨f, _, h⟩ := hψ
  unfold defAxiom? at h
  split at h
  swap
  · cases h
  rename_i formals body hdef
  cases hxs : formals.mapM ksymOf? with
  | none => simp [hxs] at h
  | some xs =>
    cases hB : translate w tot body with
    | none => simp [hxs, hB] at h
    | some B =>
      simp only [hxs, hB, Option.bind_some] at h
      split at h
      swap
      · cases h
      rename_i hcond
      obtain ⟨hf, hnd, hmem, hvars⟩ := hcond
      obtain rfl := Option.some.inj h
      have hfs : xs.map toSym = formals := map_toSym_of_mapM (forall₂_of_mapM hxs)
      have hk := kname_ksym hf
      refine ⟨ksym f, xs, body, B, rfl, ?_, hfs ▸ hnd, ?_, translate_denotes hw sym htot hB,
        hvars⟩
      · rw [hk, hfs]; exact hdef
      · have := htot _ hmem
        rw [hk]
        rwa [← hfs, List.length_map] at this

end ACL2.Soundness
