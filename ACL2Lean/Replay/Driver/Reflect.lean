/-
  Driver/Reflect — split from the monolithic Driver.lean (WP2 Stage 1,
  2026-07-17; see docs/plans/2026-07-18_driver-modular-refactor.md).

  Reflection kit, goal-type builders, and the G2 congruence-path emitter.
-/
import ACL2Lean.Replay.EvalLemmas
import ACL2Lean.Replay.Lemmas.WorldCodes
import ACL2Lean.Replay.DpLift
import ACL2Lean.Replay.ClausifyBridge
import ACL2Lean.Replay.GzRules
import ACL2Lean.ProofTree
import ACL2Lean.ClauseTree
import Lean

namespace ACL2.Replay.Driver

open ACL2 ACL2.Replay Lean Lean.Meta

/-! ## Reflection: SExpr → Lean Expr (framing-neutral; kept from the old producer) -/

def reflectInt : Int → Expr
  | .ofNat n => mkApp (mkConst ``Int.ofNat) (mkNatLit n)
  | .negSucc n => mkApp (mkConst ``Int.negSucc) (mkNatLit n)

def reflectSymbol (s : Symbol) : Expr :=
  -- canonical Symbol (BUG-013): the runtime value carries its canonicity,
  -- and the reflected literal re-proves it by kernel computation (defeq
  -- `rfl : true = true` against `canonSym pkg name = true`).
  mkApp3 (mkConst ``Symbol.mk) (mkStrLit s.package) (mkStrLit s.name)
    (mkApp2 (mkConst ``rfl [Level.one]) (mkConst ``Bool) (mkConst ``Bool.true))

def reflectNumber : Number → Expr
  | .int v => mkApp (mkConst ``Number.int) (reflectInt v)
  | .rational num den _ =>
    -- canonical Number (BUG-012): the runtime value carries its canonicity,
    -- and the reflected literal re-proves it by kernel computation —
    -- `canonRat <num> <den>` whnf-reduces to `true`, so a defeq-cast `rfl`
    -- (of type `true = true`) checks against `canonRat num den = true`.
    mkApp3 (mkConst ``Number.rational) (reflectInt num) (mkNatLit den)
      (mkApp2 (mkConst ``rfl [Level.one]) (mkConst ``Bool) (mkConst ``Bool.true))
  | .complex r i _ =>
    -- Explicit smart constructors keep reflection kernel-reducible without
    -- depending on Rat's default ToExpr division/irreducible inverse route.
    let ratExpr := fun (q : Rat) =>
      mkApp2 (mkConst ``mkRat) (reflectInt q.num) (mkNatLit q.den)
    mkApp2 (mkConst ``Number.fromParts) (ratExpr r) (ratExpr i)

def reflectAtom : Atom → Expr
  | .symbol s => mkApp (mkConst ``Atom.symbol) (reflectSymbol s)
  | .keyword k => mkApp (mkConst ``Atom.keyword) (mkStrLit k)
  | .string s =>
    -- an ACL2 string is its list of character codes (BUG-028): one
    -- `UInt8.ofNat <lit>` per character, as for `.char` below
    let u8 := mkConst ``UInt8
    mkApp (mkConst ``Atom.string) <| s.foldr (fun b acc =>
      mkApp3 (mkConst ``List.cons [Level.zero]) u8
        (mkApp (mkConst ``UInt8.ofNat) (mkNatLit b.toNat)) acc)
      (mkApp (mkConst ``List.nil [Level.zero]) u8)
  | .number n => mkApp (mkConst ``Atom.number) (reflectNumber n)
  | .char c => mkApp (mkConst ``Atom.char)
      (mkApp (mkConst ``UInt8.ofNat) (mkNatLit c.toNat))

def reflectSExpr : SExpr → Expr
  | .nil => mkConst ``SExpr.nil
  | .atom a => mkApp (mkConst ``SExpr.atom) (reflectAtom a)
  | .cons car cdr =>
    mkApp2 (mkConst ``SExpr.cons) (reflectSExpr car) (reflectSExpr cdr)

/-- Reflect a concrete `DefMap` value to an `Expr` (`DefMap.mk [(s, (formals, body)), …]`).
    `mkAppM`/`mkListLit` infer the implicit type args. Used to emit a CONCRETE world def
    (fast-reducing under `decide`) projected from a parsed `Development` — see
    `Development.toWorld` / `reflectWorld`. -/
def reflectDefMap (m : DefMap) : MetaM Expr := do
  let symTy := mkConst ``Symbol
  let entryTy ← mkAppM ``Prod #[symTy, ← mkAppM ``Prod #[← mkAppM ``List #[symTy], mkConst ``SExpr]]
  let entries ← m.entries.mapM fun (s, formals, body) => do
    let formalsE ← mkListLit symTy (formals.map reflectSymbol)
    mkAppM ``Prod.mk #[reflectSymbol s, ← mkAppM ``Prod.mk #[formalsE, reflectSExpr body]]
  mkAppM ``ACL2.DefMap.mk #[← mkListLit entryTy entries]

/-- Reflect a concrete `World` to an `Expr` as `World.ofDefs <reflected defs>` — only `defs`
    matters to `evalOpt`. -/
def reflectWorld (w : World) : MetaM Expr := do
  mkAppM ``ACL2.World.ofDefs #[← reflectDefMap w.defs]

/-- Tag marking a DELIBERATE frontier-class failure (fail-closed audit N1):
    "this is a genuine replay frontier — keep the hypothesis visible (D6)".
    Catch sites that demote failures to kept hypotheses classify by THIS tag,
    never by message-string prefix (a prefix is a shared namespace a real
    defect's message could accidentally inhabit — a masked bug would hide
    behind a `cond[…]` label on the scoreboard). -/
def frontierTag : Name := `ACL2Lean.replayFrontier

/-- Throw a TAGGED frontier-class error (see `frontierTag`). Use only where
    the failure is a known, named frontier whose fail-safe handling is the
    kept hypothesis; internal invariant violations stay `throwError` so they
    SURFACE. -/
def throwFrontier (msg : MessageData) : MetaM α := do
  throw <| Exception.error (← getRef) (.tagged frontierTag (← addMessageContext msg))

/-- Is this exception a deliberate frontier throw (tagged `frontierTag`)? -/
def isFrontierErr : Exception → Bool
  | .error _ md => md.hasTag (· == frontierTag)
  | _ => false

/-- `a ≡ b` decided by the KERNEL's reducer, in the current local context.
    Used only for a ground obligation that mentions local hypotheses and so
    cannot be stated as a closed lemma (`groundLemma`'s inline route). Both
    sides must be type-correct and metavariable-free. -/
def kernelDefEq (a b : Expr) : MetaM Bool := do
  Lean.ofExceptKernelException <|
    Lean.Kernel.isDefEq (← getEnv) (← getLCtx) (← instantiateMVars a) (← instantiateMVars b)

/-! ## Ground facts: ONE checked route

A GROUND FACT is a closed proposition settled by evaluation alone: a world
lookup (`w.defs.get? s = some …` / `= none`), a symbol test, a syntactic
side-condition (`WellScoped t = true`), a substitution instance
(`substTerm σ t = t'`), an executable-counterpart run
(`evalOpt F w env t = some v`). The driver reads the answer natively; the
obligation is that Lean's KERNEL agrees.

Each distinct ground fact is checked EXACTLY ONCE: it is added to the
environment as a private theorem (the kernel evaluates it then, synchronously)
and every later use — in this theorem or any later one in the module — is the
constant. Consequences, which are the point of the design:

* the ELABORATOR never evaluates: no `whnf`/`isDefEq`/`decide` over a concrete
  world or over symbol names runs at Meta level, so the cost of a replay does
  not ride the elaborator's heartbeat or recursion budgets;
* the KERNEL evaluates a fact once per module, not once per use and not again
  inside every consumer's proof term (a consumer mentions the constant, whose
  type is syntactically the fact);
* the unit of cost is the fact, so a world of n defuns costs O(n) per symbol
  LOOKED UP in the module — never O(n) per proof step.

`ACL2Lean.groundFact_<i>` names are private to the module being elaborated,
so two modules stating the same fact do not collide when both are imported. -/

/-- Ground facts proved so far in this process: statement ↦ proof. A proof is
    the lemma constant (closed statement) or an inline term (statement over
    local hypotheses, keyed with its fvars). A constant hit is re-validated
    against the environment, which the elaborator may have rolled back. -/
initialize groundFactCache : IO.Ref (Std.HashMap Expr Expr) ← IO.mkRef {}

/-- Source of fresh `groundFact_<i>` indices. -/
initialize groundFactCounter : IO.Ref Nat ← IO.mkRef 0

/-- Prove the ground fact `stmt` by the proof term `mkValue` builds, checked by
    the kernel now. `mkValue` must produce a term whose type the KERNEL accepts
    as `stmt` by evaluation (`of_decide_eq_true … (Eq.refl true)`, `Eq.refl`, …);
    it is run only on a cache miss.

    Closed `stmt` (no free variables, no metavariables): declared as a private
    theorem with the asynchronous check disabled, so a fact the kernel rejects
    hard-fails HERE; returns the constant.
    `stmt` over local hypotheses (a parametric world, a bound value): no lemma
    can state it, so `inlineCheck` decides it in the local context and the
    proof term is returned inline — the kernel re-checks it where it lands. -/
def groundLemma (stmt : Expr) (label : String) (mkValue : MetaM Expr)
    (inlineCheck : MetaM Bool) : MetaM Expr := do
  let stmt ← instantiateMVars stmt
  if let some prf := (← groundFactCache.get)[stmt]? then
    match prf with
    | .const n _ => if (← getEnv).contains n then return prf
    | _ => return prf
  let value ← instantiateMVars (← mkValue)
  let closed := !(stmt.hasFVar || stmt.hasMVar || value.hasFVar || value.hasMVar)
  let prf ←
    if closed then
      let env ← getEnv
      let mut name := Name.anonymous
      repeat
        let i ← groundFactCounter.modifyGet fun i => (i, i + 1)
        name := mkPrivateName env (Name.mkStr2 "ACL2Lean" s!"groundFact_{i}")
        unless env.contains name do break
      try
        withOptions (Elab.async.set · false) <|
          addDecl (.thmDecl { name, levelParams := [], type := stmt, value })
      catch e =>
        throwError "ground fact ({label}): the kernel rejected{indentExpr stmt}\n\
          {e.toMessageData}"
      pure (mkConst name)
    else
      unless ← inlineCheck do
        throwError "ground fact ({label}): {← ppExpr stmt} does not hold by evaluation"
      pure value
  groundFactCache.modify (·.insert stmt prf)
  return prf

/-- The ground equation `lhs = rhs` (at type `α : Type`), closed by `Eq.refl rhs`:
    the kernel evaluates `lhs` to the literal `rhs`. -/
def groundEq (α lhs rhs : Expr) (label : String) : MetaM Expr :=
  groundLemma (mkApp3 (mkConst ``Eq [1]) α lhs rhs) label
    (pure (mkApp2 (mkConst ``Eq.refl [1]) α rhs)) (kernelDefEq lhs rhs)

/-- Restate a proof whose statement mentions `substTerm formals args t`
    unreduced (the substN bridges `evalOpt_substTerm_substN …`, the definition
    unfolds `evalOpt_unfold*_conv` / `re_unfold*_conv`) over the LITERAL
    substituted term, which is what every consumer states its facts over.
    The step is explicit: the ground equation `substTerm formals args t = lit`
    (one lemma per distinct instance) rewrites the statement by `Eq.mp ∘
    congrArg` — nothing is left for a later unification to evaluate.
    Hard-fails if the expected unreduced subterm is not in the statement. -/
def restateAtSubstLiteral (raw : Expr) (formals : List Symbol) (args : List SExpr)
    (t : SExpr) : MetaM Expr := do
  let sexprTy := mkConst ``SExpr
  let unred := mkApp3 (mkConst ``ACL2.Replay.substTerm)
    (← mkListLit (mkConst ``Symbol) (formals.map reflectSymbol))
    (← mkListLit sexprTy (args.map reflectSExpr)) (reflectSExpr t)
  let lit := reflectSExpr (ACL2.Replay.substTerm formals args t)
  let ty ← instantiateMVars (← inferType raw)
  unless (ty.find? (· == unred)).isSome do
    throwError "restateAtSubstLiteral: the statement does not mention the \
      expected `substTerm` application (internal): {ty}"
  let hEq ← groundEq sexprTy unred lit "substTerm instance"
  let motive ← withLocalDeclD `x sexprTy fun x => do
    mkLambdaFVars #[x] (ty.replace fun e => if e == unred then some x else none)
  let tyLit := ty.replace fun e => if e == unred then some lit else none
  -- congrArg motive hEq : motive unred = motive lit, i.e. `ty = tyLit` up to β
  let hTy := mkApp6 (mkConst ``congrArg [1, 1]) sexprTy (mkSort .zero) unred lit motive hEq
  return mkApp4 (mkConst ``Eq.mp [0]) ty tyLit hTy raw

/-- World literals already declared in this process: literal ↦ constant. -/
initialize worldConstCache : IO.Ref (Std.HashMap Expr Name) ← IO.mkRef {}

/-- The `World` value behind each world constant the driver replays at. -/
initialize worldConstVals : IO.Ref (Std.HashMap Name World) ← IO.mkRef {}

/-- Each world constant's code table as a literal (`defCodes` of its defs),
    built on first use. -/
initialize worldCodeTables : IO.Ref (Std.HashMap Name Expr) ← IO.mkRef {}

/-- Tell the driver that the world expression `wExpr`, when it is a constant
    (a `derive_world` output, `worldConstant`), denotes `w`. This only lets
    `proveWorldLookup?` READ the entries natively to assemble a lookup proof;
    the kernel checks every fact of that proof against the constant itself,
    so a wrong pairing fails loudly and proves nothing. -/
def registerWorldConst (wExpr : Expr) (w : World) : MetaM Unit := do
  let .const n _ := wExpr | return
  worldConstVals.modify (·.insert n w)
  worldCodeTables.modify (·.erase n)

/-- The reflected `World` as a CONSTANT (`reflectWorld`'s literal, declared
    once per module as a private reducible definition) — the form every
    replay states its facts over. A literal world inlined in a statement is
    re-type-checked by the kernel in EVERY declaration that mentions it (each
    symbol's canonicity proof is a string computation), so per-declaration
    cost would ride the world's size; a constant is checked once. Equal world
    values share one constant. -/
def worldConstant (w : World) : MetaM Expr := do
  let lit ← reflectWorld w
  if let some n := (← worldConstCache.get)[lit]? then
    if (← getEnv).contains n then
      unless (← worldConstVals.get).contains n do registerWorldConst (mkConst n) w
      return mkConst n
  let env ← getEnv
  let mut name := Name.anonymous
  repeat
    let i ← groundFactCounter.modifyGet fun i => (i, i + 1)
    name := mkPrivateName env (Name.mkStr2 "ACL2Lean" s!"replayWorld_{i}")
    unless env.contains name do break
  withOptions (Elab.async.set · false) <|
    addDecl <| .defnDecl
      { name, levelParams := [], type := mkConst ``ACL2.World,
        value := lit, hints := .abbrev, safety := .safe }
  Lean.enableRealizationsForConst name
  worldConstCache.modify (·.insert lit name)
  registerWorldConst (mkConst name) w
  return mkConst name

/-- A string literal's value. -/
private def strLit? : Expr → Option String
  | .lit (.strVal s) => some s
  | _ => none

/-- `(a, b) : Nat × Nat` as a literal. -/
private def reflectCode (c : Nat × Nat) : Expr :=
  mkApp4 (mkConst ``Prod.mk [0, 0]) (mkConst ``Nat) (mkConst ``Nat) (mkNatLit c.1) (mkNatLit c.2)

/-- The hypotheses of a `WorldCodes` lemma applied to its explicit arguments:
    the lemma's own statement of each, so the ground facts proved for them are
    exactly what it consumes. -/
private def lemmaHyps (lem : Name) (args : Array Expr) (n : Nat) : MetaM (Array Expr × Expr) := do
  let mut ty ← instantiateForall (← getConstInfo lem).type args
  let mut hyps := #[]
  for _ in [0:n] do
    let .forallE _ d b _ := ty
      | throwError "world lookup: `{lem}` has fewer hypotheses than expected (internal)"
    if b.hasLooseBVars then
      throwError "world lookup: `{lem}` has a dependent hypothesis (internal)"
    hyps := hyps.push d
    ty := b
  return (hyps, ty)

/-- A world lookup `(World.defs W).get? s = none` / `= some v` over a world
    CONSTANT `W` (`worldConstant`) and a literal symbol, proved through the
    world's CODE TABLE (`Replay/Lemmas/WorldCodes`) instead of by scanning the
    association list with string comparisons: the table is one ground fact per
    world, the symbol's code one per symbol, and the scan compares naturals.
    Returns `none` when `p` is not such a lookup (parametric world, non-literal
    symbol) — the caller then decides `p` generically. A lookup the table
    cannot confirm is an error here, exactly as a failed decision would be. -/
def proveWorldLookup? (p : Expr) (label : String) : MetaM (Option Expr) := do
  let some (_, lhs, rhs) := p.eq? | return none
  unless lhs.isAppOfArity ``ACL2.DefMap.get? 2 do return none
  let m := lhs.appFn!.appArg!
  let s := lhs.appArg!
  unless m.isAppOfArity ``ACL2.World.defs 1 do return none
  let .const wName _ := m.appArg! | return none
  let some w := (← worldConstVals.get)[wName]? | return none
  unless (← getEnv).contains wName do return none
  unless s.isAppOfArity ``ACL2.Symbol.mk 3 do return none
  let some pkg := strLit? (s.getArg! 0) | return none
  let some name := strLit? (s.getArg! 1) | return none
  let hit := w.defs.entries.findIdx? fun kv => kv.1.package == pkg && kv.1.name == name
  let isNone := rhs.isAppOfArity ``Option.none 1
  let isSome := rhs.isAppOfArity ``Option.some 2
  unless (hit.isNone && isNone) || (hit.isSome && isSome) do
    throwError "world lookup ({label}): {← ppExpr p} disagrees with the world's entries"
  -- the lookup itself is a ground fact: assembled once, then a constant
  let prf ← groundLemma p label (inlineCheck := pure true) do
    let codeTy := mkApp2 (mkConst ``Prod [0, 0]) (mkConst ``Nat) (mkConst ``Nat)
    let listTy := mkApp (mkConst ``List [0]) codeTy
    let boolTy := mkConst ``Bool
    let csE ← match (← worldCodeTables.get)[wName]? with
      | some t => pure t
      | none => do
        let t ← mkListLit codeTy ((ACL2.Replay.defCodes w.defs).map reflectCode)
        worldCodeTables.modify (·.insert wName t)
        pure t
    let cE := reflectCode (ACL2.Replay.strCode pkg, ACL2.Replay.strCode name)
    let close (lem : Name) (args : Array Expr) (tys : Array (Option Expr)) : MetaM Expr := do
      let (hyps, concl) ← lemmaHyps lem args tys.size
      unless concl == p do
        throwError "world lookup ({label}): `{lem}` concludes{indentExpr concl}\nnot{indentExpr p}"
      let mut prfs := #[]
      for h in hyps, ty? in tys do
        let some (ty, l, r) := h.eq?
          | throwError "world lookup: unexpected hypothesis shape (internal): {h}"
        prfs := prfs.push (← groundEq (ty?.getD ty) l r label)
      return mkAppN (mkConst lem) (args ++ prfs)
    match hit with
    | none =>
      close ``ACL2.Replay.get?_eq_none_of_codes #[m, s, csE, cE]
        #[some listTy, some codeTy, some boolTy]
    | some i =>
      close ``ACL2.Replay.get?_eq_some_of_codes #[m, s, rhs.appArg!, csE, cE, mkNatLit i]
        #[some listTy, some codeTy, none, some boolTy]
  return some prf

/-- Prove a decidable proposition `p` by **kernel decision** — deterministic ground
    computation (the kernel evaluates the `Decidable` instance; `of_decide_eq_true`).
    NOT heuristic: no simp set, no search. The single side-condition discharger the
    driver uses for all ground facts (non-special symbols, world non-shadowing, …),
    on the `groundLemma` route: checked once, then a constant. A lookup in a
    world constant goes through the world's code table (`proveWorldLookup?`).
    Hard-fails if `p` does not reduce to `true`. -/
def proveByDecide (p : Expr) (label : String) : MetaM Expr := do
  let p ← instantiateMVars p
  if let some prf ← proveWorldLookup? p label then return prf
  let instRef ← IO.mkRef (none : Option Expr)
  let getInst : MetaM Expr := do
    if let some i ← instRef.get then return i
    let i ← synthInstance (mkApp (mkConst ``Decidable) p)
    instRef.set (some i)
    return i
  groundLemma p label
    (do
      let inst ← getInst
      return mkApp3 (mkConst ``of_decide_eq_true) p inst
        (mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``Bool.true)))
    (do kernelDefEq (mkApp2 (mkConst ``decide) p (← getInst)) (mkConst ``Bool.true))

/-- Type-check a proof term with the KERNEL, in the current local context —
    the same checker the declared constant must satisfy. The driver ASSEMBLES
    and the kernel CHECKS: an elaborator-side `Meta.check` of an assembled
    proof would re-run at Meta level every evaluation the kernel performs. -/
def kernelCheck (e : Expr) : MetaM Unit := do
  discard <| Lean.ofExceptKernelException <|
    Lean.Kernel.check (← getEnv) (← getLCtx) (← instantiateMVars e)

/-- Last `fvarsOf` result (a discharge pass asks about the SAME proof term
    once per hypothesis). -/
initialize fvarsOfMemo : IO.Ref (Option (Expr × FVarIdSet)) ← IO.mkRef none

/-- The free variables of `e` (metavariables instantiated), collected in one
    pass that visits each SHARED subterm once. `Expr.containsFVar` walks its
    argument as a tree, so asking it once per hypothesis re-walked every
    shared subproof once per path to it. -/
def fvarsOf (e : Expr) : MetaM FVarIdSet := do
  let e ← instantiateMVars e
  if let some (e', s) ← fvarsOfMemo.get then
    if e' == e then return s
  let s := (collectFVars {} e).fvarSet
  fvarsOfMemo.set (some (e, s))
  return s

/-- Prove `fn.isNamed "QUOTE" = false ∧ "if" = false ∧ "let" = false ∧ "let*" = false`
    — the `…_not_special` side-condition every congruence wants. -/
def proveNotSpecial (s : Symbol) : MetaM Expr := do
  let sExpr := reflectSymbol s
  let boolType := mkConst ``Bool
  let falseExpr := mkConst ``Bool.false
  let mkEqFalse (name : String) : Expr :=
    mkApp3 (mkConst ``Eq [1]) boolType
      (mkApp2 (mkConst ``Symbol.isNamed) sExpr (mkStrLit name)) falseExpr
  let mkAnd (a b : Expr) : Expr := mkApp2 (mkConst ``And) a b
  -- UPPERCASE literals: symbol NAMES are uppercase on the identity path
  -- (BUG-002 invariant) and the congruence lemmas' h_ns states them so; a
  -- lowercase literal here "proves" a different Prop that only coincides
  -- by defeq when both sides are false (audit 2026-07-19 N1)
  proveByDecide (mkAnd (mkEqFalse "QUOTE")
    (mkAnd (mkEqFalse "IF") (mkAnd (mkEqFalse "LET") (mkEqFalse "LET*")))) "not-special"

/-! ## Goal-type builders -/

/-- The fuel-robust eval-equality Prop `∃ N, ∀ f ≥ N, evalOpt f w e a = evalOpt f w e b`. -/
def mkEvalEqExist (w e : Expr) (a b : SExpr) : MetaM Expr := do
  let aE := reflectSExpr a; let bE := reflectSExpr b
  withLocalDeclD `N (mkConst ``Nat) fun nVar => do
    let body ← withLocalDeclD `f (mkConst ``Nat) fun fVar => do
      let ge ← mkAppM ``GE.ge #[fVar, nVar]
      let lhs := mkAppN (mkConst ``evalOpt) #[fVar, w, e, aE]
      let rhs := mkAppN (mkConst ``evalOpt) #[fVar, w, e, bE]
      mkForallFVars #[fVar] (← mkArrow ge (← mkEq lhs rhs))
    mkAppM ``Exists #[← mkLambdaFVars #[nVar] body]

/-- The fuel-robust convergence Prop `∃ N, ∀ f ≥ N, evalOpt f w e a = some v`
    where `v` is supplied as an `Expr` (e.g. `mkConst ``SExpr.t`). -/
def mkEvalSomeExist (w e : Expr) (a : SExpr) (v : Expr) : MetaM Expr := do
  let aE := reflectSExpr a
  withLocalDeclD `N (mkConst ``Nat) fun nVar => do
    let body ← withLocalDeclD `f (mkConst ``Nat) fun fVar => do
      let ge ← mkAppM ``GE.ge #[fVar, nVar]
      let lhs := mkAppN (mkConst ``evalOpt) #[fVar, w, e, aE]
      let rhs := mkApp2 (mkConst ``Option.some [0]) (mkConst ``SExpr) v
      mkForallFVars #[fVar] (← mkArrow ge (← mkEq lhs rhs))
    mkAppM ``Exists #[← mkLambdaFVars #[nVar] body]

/-! ## G2: the congruence-path emitter

A literal term is `(fn arg₀ … argₖ)`; a node rewrites a subterm `lhs ⇒ rhs` at the
position ACL2 recorded in the node's `:PATH`. We NAVIGATE the literal along that path
(no search) and wrap the node's eval-equality in the arity-specific congruences,
discharging each head's `…_not_special` by `decide`. Position comes from ACL2; the
sibling subterms come from the literal as we descend. -/

/-- One step on the path from a term down to the redex: the head symbol, its arity,
    the argument index we descend into, and the sibling args (unchanged). -/
structure PathStep where
  fn : Symbol
  arity : Nat
  argIdx : Nat
  siblings : List SExpr   -- the OTHER args, in order, excluding `argIdx`
  /-- Set when the step's head is a translated `let` (S2 2026-07-24): the whole
      `(LAMBDA formals body)` term standing where a function symbol would.
      `rebuild`/`applyStep` DISPATCH on this field; `fn` then carries only the
      binder's `LAMBDA` symbol and is not used to name a function. -/
  lamHead : Option SExpr := none
  deriving Inhabited, BEq

/-- View an SExpr as `(fn arg₀ … argₖ)`: head must be a symbol. -/
def asApp (t : SExpr) : Option (Symbol × List SExpr) :=
  match t.toList? with
  | some (.atom (.symbol fn) :: args) => some (fn, args)
  | _ => none

/-- View an SExpr as a translated `let` `((LAMBDA formals body) actual₀ …)`:
    the head term, the binder's symbol, and the actuals. -/
def asLamApp (t : SExpr) : Option (SExpr × Symbol × List SExpr) :=
  match t with
  | .cons (.cons (.atom (.symbol lam)) (.cons formalsE (.cons lamBody .nil))) argsE =>
    -- reject a non-LAMBDA cons head (S2 audit, 2026-07-25): callers treat a
    -- `some` as a translated `let`; anything else must fall through to their
    -- non-application hard-fail
    if lam.isNamed "LAMBDA" then
      match argsE.toList? with
      | some args => some (.cons (.atom (.symbol lam)) (.cons formalsE (.cons lamBody .nil)), lam, args)
      | none => none
    else none
  | _ => none

/-- Destructure a `(LAMBDA formals body)` head term. -/
def asLamHead (t : SExpr) : Option (Symbol × SExpr × SExpr) :=
  match t with
  | .cons (.atom (.symbol lam)) (.cons formalsE (.cons lamBody .nil)) => some (lam, formalsE, lamBody)
  | _ => none

/-- Relativize a node's `:PATH` (path-emission Phase 1 — WINDOW-LOCAL
    paths): every path begins with exactly ONE descriptor frame — the
    literal-root frame for a top-level chain node, or the enclosing
    window's ENTRY frame for a windowed node (`(BODY . IF)`, `(2 . fn)`
    for an if-left branch, …) — regardless of nesting depth, because the
    fork emits frames only down to the INNERMOST window boundary. Drop it;
    the remainder navigates within the chain's start term.
    `pathStepsFromFrames`' final redex check is the fail-closed backstop
    for any residual misalignment. -/
def relativizeFrames (frames : List PathFrame) : List PathFrame :=
  frames.drop 1

/-- Navigate `descentFrames` (already relativized/stripped) from `term`,
    returning the path steps and the subterm reached — the redex-check-free
    core of `pathStepsFromFrames` (the if-finish recipe navigates to the
    node's position to learn the REAL redex, since the recorded lhs is
    display-folded). -/
def navigateFrames (term : SExpr) (descentFrames : List PathFrame)
    : Except String (List PathStep × SExpr) := do
  let mut cur := term
  let mut steps : List PathStep := []
  for fr in descentFrames do
    -- both descent frames say the same thing — "go to argument `idx`"; the
    -- `.argLam` variant additionally records that the TARGET is a translated
    -- `let`, which matters only for the NEXT frame (handled by `asLamApp`)
    let idx ← match fr with
      | .boundary k _ =>
        throw s!"pathStepsFromFrames: unexpected residual boundary frame {k.name} \
                (nesting deeper than the chain's depth)"
      | .arg idx _ => pure idx
      | .argLam idx _ => pure idx
    -- the head we descend FROM: a function symbol, or a lambda application
    let (lamHead?, fn, args) ←
      match asApp cur, asLamApp cur with
      | some (fn, args), _ => pure ((none : Option SExpr), fn, args)
      | none, some (head, lam, args) => pure (some head, lam, args)
      | none, none =>
        throw s!"pathStepsFromFrames: path descends into non-application {repr cur}"
    -- arity 3 is either the lazy `if` (branch congruences in `applyStep`,
    -- sound for the UNCONDITIONAL eval-equalities the chain carries) or a
    -- STRICT ternary user fn (generic argument congruence)
    if args.length > 3 then
      throw s!"pathStepsFromFrames: arity {args.length} application unsupported: {repr cur}"
    if idx < 1 || idx > args.length then
      throw s!"pathStepsFromFrames: arg index {idx} out of range for {repr cur}"
    let siblings := (args.zipIdx).filterMap (fun (a, i) => if i + 1 == idx then none else some a)
    steps := steps ++ [{ fn, arity := args.length, argIdx := idx - 1, siblings,
                         lamHead := lamHead? }]
    cur := args[idx - 1]!
  return (steps, cur)

def pathStepsFromFrames (term : SExpr) (descentFrames : List PathFrame) (lhs : SExpr)
    : Except String (List PathStep) := do
  let (steps, cur) ← navigateFrames term descentFrames
  unless cur == lhs do
    throw s!"pathStepsFromFrames: navigated to {repr cur}, expected redex {repr lhs} \
             (frames {repr descentFrames})"
  return steps

/-- Reconstruct the parent term placing `sub` at `argIdx`, siblings elsewhere.
    The head is the step's function symbol, or its LAMBDA term for a
    translated `let`. -/
def rebuild (st : PathStep) (sub : SExpr) : SExpr :=
  let args : List SExpr :=
    match st.arity, st.argIdx, st.siblings with
    | 1, 0, _ => [sub]
    | 2, 0, [s] => [sub, s]
    | 2, 1, [s] => [s, sub]
    | 3, 0, [t, e] => [sub, t, e]   -- if-test position
    | 3, 1, [c, e] => [c, sub, e]   -- if-then position (iff congruence path)
    | 3, 2, [c, t] => [c, t, sub]   -- if-else position (iff congruence path)
    | _, _, _ => panic! "rebuild: bad arity/argIdx"
  let head := match st.lamHead with
    | some h => h
    | none => .atom (.symbol st.fn)
  -- build (head args...) as a proper s-expression list
  .cons head (args.foldr SExpr.cons .nil)

/-- Apply one congruence step. `inner : ∃N∀f≥N, eval (sub) = eval (sub')`; returns
    `∃N∀f≥N, eval (fn … sub …) = eval (fn … sub' …)`. -/
def applyStep (w e : Expr) (st : PathStep) (sub sub' : SExpr) (inner : Expr) : MetaM Expr := do
  let fnE := reflectSymbol st.fn
  -- a translated `let`: congruence in the lambda application's ACTUALS
  if let some head := st.lamHead then
    let some (lam, formalsE, lamBody) := asLamHead head
      | throwError "applyStep: malformed LAMBDA head {repr head}"
    let lamE := reflectSymbol lam
    let fE := reflectSExpr formalsE
    let bE := reflectSExpr lamBody
    match st.arity, st.argIdx, st.siblings with
    | 1, 0, _ =>
      return mkAppN (mkConst ``evalOpt_congr_lam1)
        #[w, e, lamE, fE, bE, reflectSExpr sub, reflectSExpr sub', inner]
    | 2, 0, [b] =>
      return mkAppN (mkConst ``evalOpt_congr_lam2_left)
        #[w, e, lamE, fE, bE, reflectSExpr sub, reflectSExpr sub', reflectSExpr b, inner]
    | 2, 1, [a] =>
      return mkAppN (mkConst ``evalOpt_congr_lam2_right)
        #[w, e, lamE, fE, bE, reflectSExpr a, reflectSExpr sub, reflectSExpr sub', inner]
    | _, _, _ =>
      throwError "applyStep: LAMBDA binder of arity {st.arity} (arg {st.argIdx}) is a \
                  frontier — only 1- and 2-actual translated lets are emitted"
  match st.arity, st.argIdx, st.siblings with
  | 1, 0, _ =>
    let ns ← proveNotSpecial st.fn
    return mkAppN (mkConst ``evalOpt_congr_unary)
      #[w, e, fnE, reflectSExpr sub, reflectSExpr sub', ns, inner]
  | 2, 0, [b] =>
    let ns ← proveNotSpecial st.fn
    return mkAppN (mkConst ``evalOpt_congr_binary_left)
      #[w, e, fnE, reflectSExpr sub, reflectSExpr sub', reflectSExpr b, ns, inner]
  | 2, 1, [a] =>
    let ns ← proveNotSpecial st.fn
    return mkAppN (mkConst ``evalOpt_congr_binary_right)
      #[w, e, fnE, reflectSExpr a, reflectSExpr sub, reflectSExpr sub', ns, inner]
  | 3, 0, [t, el] =>
    -- the lazy if's TEST position; a non-IF ternary head takes the STRICT
    -- arg-1 congruence
    if st.fn.name == "IF" then
      return mkAppN (mkConst ``evalOpt_congr_if_test)
        #[w, e, reflectSExpr sub, reflectSExpr sub', reflectSExpr t, reflectSExpr el, inner]
    let ns ← proveNotSpecial st.fn
    return mkAppN (mkConst ``evalOpt_congr_ternary1)
      #[w, e, fnE, reflectSExpr sub, reflectSExpr sub', reflectSExpr t,
        reflectSExpr el, ns, inner]
  | 3, 1, [c, el] =>
    -- the if's THEN branch — sound under the UNCONDITIONAL eval-equality `inner`
    -- carries (if the test is false the branch is irrelevant; else t = t');
    -- a non-IF ternary head takes the STRICT arg-2 congruence
    if st.fn.name == "IF" then
      return mkAppN (mkConst ``evalOpt_congr_if_then)
        #[w, e, reflectSExpr c, reflectSExpr sub, reflectSExpr sub', reflectSExpr el, inner]
    let ns ← proveNotSpecial st.fn
    return mkAppN (mkConst ``evalOpt_congr_ternary2)
      #[w, e, fnE, reflectSExpr c, reflectSExpr sub, reflectSExpr sub',
        reflectSExpr el, ns, inner]
  | 3, 2, [c, t] =>
    -- the if's ELSE branch (the clause-disjunction TAIL) — sound under the
    -- unconditional eval-equality `inner`; a non-IF ternary head takes the
    -- STRICT arg-3 congruence
    if st.fn.name == "IF" then
      return mkAppN (mkConst ``evalOpt_congr_if_else)
        #[w, e, reflectSExpr c, reflectSExpr t, reflectSExpr sub, reflectSExpr sub', inner]
    let ns ← proveNotSpecial st.fn
    return mkAppN (mkConst ``evalOpt_congr_ternary3)
      #[w, e, fnE, reflectSExpr c, reflectSExpr t, reflectSExpr sub,
        reflectSExpr sub', ns, inner]
  | _, _, _ => throwError "applyStep: unsupported arity/argIdx {st.arity}/{st.argIdx}"

def emitCongruence (w e : Expr) (term : SExpr) (frames : List PathFrame)
    (lhs rhs : SExpr) (nodeProof : Expr)
    : MetaM (Expr × SExpr) := do
  let path ← ofExcept (pathStepsFromFrames term (relativizeFrames frames) lhs)
  -- Fold from the innermost path step outward.
  let mut inner := nodeProof
  let mut curL := lhs
  let mut curR := rhs
  for st in path.reverse do
    inner ← applyStep w e st curL curR inner
    curL := rebuild st curL
    curR := rebuild st curR
  unless curL == term do
    throwError "emitCongruence: reconstructed outer term {repr curL} ≠ input {repr term}"
  return (inner, curR)

/-- Chain a non-empty list of fuel-robust equalities `[a=b, b=c, …]` with `fuel_chain_eq`. -/
def chainEqs (proofs : List Expr) : MetaM Expr := do
  match proofs with
  | [] => throwError "chainEqs: empty"
  | p :: ps => ps.foldlM (fun acc q => mkAppM ``fuel_chain_eq #[acc, q]) p

/-- Structural diff-collapse (the destructor-elimination bridge's last leg):
    a fuel-robust eval-equality `eval cur = eval target` where `cur` and
    `target` differ EXACTLY at occurrences of `vT` (in `cur`) vs `uT` (in
    `target`), each occurrence discharged by `nodeEq : eval vT ≡ eval uT`
    lifted through positional congruence (`applyStep`, innermost-out; sibling
    positions taken from the RUNNING term so multiple diffs in one spine
    compose left-to-right). Any structural difference that is not exactly
    `vT` vs `uT` hard-fails. Returns `none` when the terms are identical. -/
partial def diffCollapse (w e : Expr) (vT uT : SExpr) (nodeEq : Expr) :
    (cur target : SExpr) → MetaM (Option Expr)
  | cur, target => do
    if cur == target then return none
    if cur == vT && target == uT then return some nodeEq
    let some (f, args) := asApp cur
      | throwError "diffCollapse: diff at non-application {repr cur} vs \
                    {repr target} is not the eliminated variable (frontier)"
    let some (g, brgs) := asApp target
      | throwError "diffCollapse: target diff {repr target} is not an \
                    application (frontier)"
    unless f == g && args.length == brgs.length do
      throwError "diffCollapse: head/arity mismatch {repr cur} vs {repr target} \
                  (frontier)"
    let mut curArgs := args.toArray
    let mut acc : Option Expr := none
    for i in [0:args.length] do
      let a := curArgs[i]!
      let b := brgs[i]!
      if a != b then
        let some inner ← diffCollapse w e vT uT nodeEq a b
          | throwError "diffCollapse: internal — unequal args produced no chain"
        let siblings := (curArgs.toList.zipIdx.filterMap fun (x, j) =>
          if j == i then none else some x)
        let st : PathStep := { fn := f, arity := args.length, argIdx := i, siblings }
        let lifted ← applyStep w e st a b inner
        acc ← match acc with
          | none => pure (some lifted)
          | some c => pure (some (← mkAppM ``fuel_chain_eq #[c, lifted]))
        curArgs := curArgs.set! i b
    return acc

/-! ## Expr-level statement builders (moved here from NodeCore/Ctx, T1+2
    sprint P5b — pure `SExpr`/`evalOpt` shape builders with no
    `ReplayConfig`/`ReplayCtx` dependency; see the note at their old site). -/

/-- Expr-level SExpr application `(fn a₁ … aₙ)` from argument `Expr`s. -/
def mkAppListExpr (fn : Symbol) (args : Array Expr) : Expr :=
  let spine := args.foldr (fun a acc => mkApp2 (mkConst ``SExpr.cons) a acc)
    (mkConst ``SExpr.nil)
  mkApp2 (mkConst ``SExpr.cons)
    (mkApp (mkConst ``SExpr.atom) (mkApp (mkConst ``Atom.symbol) (reflectSymbol fn)))
    spine

/-- `∃ N, ∃ v, ∀ f ≥ N, evalOpt f w e t = some v` with the term as an `Expr`. -/
def mkConvPropEx (w e tE : Expr) : MetaM Expr := do
  withLocalDeclD `N (mkConst ``Nat) fun nV => do
    let inner ← withLocalDeclD `v (mkConst ``SExpr) fun vV => do
      let body ← withLocalDeclD `f (mkConst ``Nat) fun fV => do
        let ge ← mkAppM ``GE.ge #[fV, nV]
        let lhs := mkAppN (mkConst ``evalOpt) #[fV, w, e, tE]
        let rhs := mkApp2 (mkConst ``Option.some [0]) (mkConst ``SExpr) vV
        mkForallFVars #[fV] (← mkArrow ge (← mkEq lhs rhs))
      mkAppM ``Exists #[← mkLambdaFVars #[vV] body]
    mkAppM ``Exists #[← mkLambdaFVars #[nV] inner]

/-- `∃ N, ∀ f ≥ N, evalOpt f w e t = some v` with term and value as `Expr`s. -/
def mkValConvPropEx (w e tE vE : Expr) : MetaM Expr := do
  withLocalDeclD `N (mkConst ``Nat) fun nV => do
    let body ← withLocalDeclD `f (mkConst ``Nat) fun fV => do
      let ge ← mkAppM ``GE.ge #[fV, nV]
      let lhs := mkAppN (mkConst ``evalOpt) #[fV, w, e, tE]
      let rhs := mkApp2 (mkConst ``Option.some [0]) (mkConst ``SExpr) vE
      mkForallFVars #[fV] (← mkArrow ge (← mkEq lhs rhs))
    mkAppM ``Exists #[← mkLambdaFVars #[nV] body]

/-- `∃ N, ∀ f ≥ N, evalOpt f w e a = evalOpt f w e b` (the chain Prop) with
    both terms as `Expr`s. -/
def mkEvalEqPropEx (w e aE bE : Expr) : MetaM Expr := do
  withLocalDeclD `N (mkConst ``Nat) fun nV => do
    let body ← withLocalDeclD `f (mkConst ``Nat) fun fV => do
      let ge ← mkAppM ``GE.ge #[fV, nV]
      let lhs := mkAppN (mkConst ``evalOpt) #[fV, w, e, aE]
      let rhs := mkAppN (mkConst ``evalOpt) #[fV, w, e, bE]
      mkForallFVars #[fV] (← mkArrow ge (← mkEq lhs rhs))
    mkAppM ``Exists #[← mkLambdaFVars #[nV] body]

end ACL2.Replay.Driver
