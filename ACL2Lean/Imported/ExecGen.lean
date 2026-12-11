/-
  THE EXEC-KIT GENERATOR (sorting-absolute arc 1b — the dominant
  industrialization item, docs/notes/2026-07-31_mirror-industrialization.md §1).

  `derive_exec%` mechanically emits, for one world defun, the two
  hand-written artifacts every waypoint-consumed defun needs:

  - `<fn>Exec` — the shape-exact total Lean function: a pure syntax walk
    over the body (`IF` → `ite` on `Logic.toBool`, builtin call → the
    `Logic.*` twin, self call → recursion, defn call → the callee's
    registered exec), termination from the measure class (M1: `consCount`
    of the measured formal, destructor chains under a ruling CONSP test)
    with decreases discharged by the Count library.
  - `<fn>_exec_corr` (the optional `corr` clause) — the stage-1 walk: a
    `ConvTo` fold over the SAME body syntax. One `re_val_var_get` per
    formal (env-get facts from the generic `bindArgs_get_head/tail` pair —
    the env-binding boilerplate item §3, retired), `conv_builtin1/2` per
    builtin node with its `callBuiltin` bridge lemma, `conv_if_lift` per
    IF, `conv_defn_N` per defn call, and the `consCount_strong_induction`
    IH at self-call sites (decrease re-derived from the site's destructor
    chain against the ruling CONSP guard binder).

  HYPOTHESIS TELESCOPE (canonical, matches every hand kit): defn hyps in
  callee-first-occurrence order then self; builtin no-def hyps in the twin
  table's order filtered to those used (own body ∪ callees' telescopes).

  The generator's input body is the in-scope body CONSTANT (the same one
  the kit hypotheses mention); fidelity to the emitted `:DEFUN` is enforced
  exactly as for the hand kits — the `by decide` world facts at every
  consumer pin the constant to the log-derived world at build time.
  (Log-side extraction of the body constants is the v2 companion, with the
  ACL2 quotation macro — note §5.)

  `<fn>Exec_enc` (the NATIVE reading) is deliberately NOT generated: the
  choice of native counterpart is the waypoint criterion's human fidelity
  judgment.

  VALIDATION PROTOCOL (the arc charter's 1b clause): the generator is
  validated by RETIREMENT — each hand kit's def/theorem is replaced by a
  generator invocation emitting the SAME NAME and SAME STATEMENT, so every
  existing consumer (assemblies, dischargers, `_enc` lemmas, golden
  waypoints) re-elaborates against the generated artifact. The build is the
  gate. No kit is generated "for later".

  THE `userFn` MEASURE ROW (R4 wave 2g — generic, witnessed by BSORT).
  A defun measured by a WORLD FUNCTION (`BSORT`'s `(BNEXT-SIZE X)`) is
  the measure table's `userFn` row (`Replay/MeasureTable.lean`), and its
  exec is generated from the clause
  `measured i via "<MEASURE-FN>" decreasing <thm>`:

  - the MEASURE is `Logic.toNat (<measure-fn's registered exec> <formal
    i>)` — the trusted core's own totalization of the emitted measure,
    so the exec is TOTAL on arbitrary `SExpr` like every other one;
  - the DECREASE is the named theorem and is never derived here. It is
    the book's own admission lemma (`HOW-MANY-BAD-PAIRS-BNEXT` for
    BSORT), reaching Lean BY REPLAY. Note what makes this possible and
    what earlier waves recorded as the blocker: a replayed statement
    quantifies over EVERY environment, hence over every `SExpr` — it is
    only the LIST-shaped native READING of it that is `enc`-image
    restricted. The exec-level decrease is therefore available at
    arbitrary `SExpr`, which is exactly what a total Lean definition
    needs;
  - the CORR takes `Nat` strong induction over that same measure (M2's
    scaffold), and applies the decrease at the site's own IF-branch
    guard.

  The row's declared SHAPE CLASS is: one measured formal, a measure
  function with a registered exec kit, and ONE self-call site governed by
  an IF branch. Anything else — several sites, an ungoverned site, a site
  that recurses on the measured formal itself, an unregistered measure
  kit — is a hard error naming the frontier.

  Fail-closed throughout: an unknown head symbol, a free variable, a
  recursion site whose measured argument is not a destructor chain over the
  measured formal (M1/M2), a self-call outside the measured CONSP guard, or a
  measure shape outside the table's rows (M3: decrease through a defined
  function — msort's EVENS, qsort's FILTER) is a HARD elaboration error
  naming the frontier; those kits stay hand-written.
-/
import ACL2Lean.Replay.EvalLemmas
import ACL2Lean.Imported.Lifting

namespace ACL2.ExecGen

open ACL2 ACL2.Replay Lean Lean.Meta Lean.Elab Lean.Elab.Command
  Lean.Parser.Term

/-! ## Generic support lemmas (the env-binding boilerplate, retired) -/

/-- `bindArgs` head lookup: the first formal binds the first value
    (`bindArgs` inserts the head LAST, i.e. outermost). -/
theorem bindArgs_get_head {f : Symbol} {fs : List Symbol} {v : SExpr}
    {vs : List SExpr} : (bindArgs (f :: fs) (v :: vs)).get? f = some v := by
  show ((bindArgs fs vs).insert f v).get? f = some v
  rw [Env.get?_insert, ite_eq_left (by simp)]

/-- `bindArgs` tail lookup: a different symbol falls through the head
    binding. -/
theorem bindArgs_get_tail {g f : Symbol} {fs : List Symbol} {v : SExpr}
    {vs : List SExpr} (h : (g == f) = false) :
    (bindArgs (f :: fs) (v :: vs)).get? g = (bindArgs fs vs).get? g := by
  show ((bindArgs fs vs).insert f v).get? g = _
  rw [Env.get?_insert, ite_eq_right (by simp_all)]

/-- `callBuiltin` bridge for LEXORDER (the trusted-core comparison). -/
theorem callBuiltin_lexorder_gen (a b : SExpr) :
    callBuiltinSym { name := "LEXORDER" } [a, b] = some (lexorder a b) := rfl

/-- `callBuiltin` bridge for CONS. -/
theorem callBuiltin_cons_gen (a b : SExpr) :
    callBuiltinSym { name := "CONS" } [a, b] = some (Logic.cons a b) := rfl

/-! ### THE `userFn` MEASURE ROW's generic support (R4 wave 2g)

A defun measured by a WORLD FUNCTION (`BSORT`'s `(BNEXT-SIZE X)` — the
`userFn` row of `Replay/MeasureTable.lean`) recurses on a value the
measure function scores, not on a destructor chain, so its exec cannot
take the M1/M2 `consCount` route. Two things are needed and BOTH are
generic:

* THE MEASURE TOTALIZATION. The measure exec returns an `SExpr`; Lean's
  `termination_by` needs a `Nat`. `Logic.toNat` is the trusted core's own
  projection (junk ↦ `0`) and is what the emitted measure is read
  through — nothing new is defined here.
* THE ORDER BRIDGE. What a replayed decrease gives is ACL2's `<` on the
  two measure VALUES (`Logic.lt` truthy); what `termination_by` needs is
  `Logic.toNat a < Logic.toNat b`. The two agree exactly when both values
  are NON-NEGATIVE INTEGERS — which is ACL2's own `(O-P <measure>)`
  admission obligation, and is why that obligation exists. `NatValued`
  states it and `toNat_lt_of_lt_truthy` is the bridge.

`NatValued` for a particular measure exec is a fact about OUR OWN
generated function; `natValued_plus` covers the `BINARY-+` measure shape
the corpus uses, so a measure kit's proof is a `fun_induction` over the
exec plus these three lemmas. What may NEVER come from here is the
DECREASE itself: that is the book's theorem and arrives by REPLAY. -/

/-- The measure exec's values are NON-NEGATIVE INTEGER atoms — ACL2's
    `(O-P <measure>)` admission obligation in the exec's vocabulary. -/
def NatValued (v : SExpr) : Prop :=
  ∃ n : Nat, v = .atom (.number (.int (n : Int)))

theorem natValued_zero : NatValued (.atom (.number (.int 0))) := ⟨0, rfl⟩

theorem natValued_one : NatValued (.atom (.number (.int 1))) := ⟨1, rfl⟩

/-- `BINARY-+` closes the class (every corpus measure is a sum of
    counts). -/
theorem natValued_plus {a b : SExpr} (ha : NatValued a) (hb : NatValued b) :
    NatValued (Logic.plus a b) := by
  obtain ⟨m, rfl⟩ := ha
  obtain ⟨n, rfl⟩ := hb
  refine ⟨m + n, ?_⟩
  simp [Logic.plus, Logic.toRat, Logic.mkNumber]

/-- THE ORDER BRIDGE: ACL2's `<` on two non-negative integer measure
    values IS `Logic.toNat`'s `<`. Both `NatValued` hypotheses are
    load-bearing — without them the rationals `-2 < -1` map to `0 < 0`. -/
theorem toNat_lt_of_lt_truthy {a b : SExpr} (ha : NatValued a)
    (hb : NatValued b) (h : Logic.toBool (Logic.lt a b) = true) :
    Logic.toNat a < Logic.toNat b := by
  obtain ⟨m, rfl⟩ := ha
  obtain ⟨n, rfl⟩ := hb
  simp only [Logic.lt, Logic.toRat, Logic.toNat, Logic.toInt] at h ⊢
  -- v4.33 (4.29 #12244): `split at h` can no longer match the ite (simp
  -- leaves its `Decidable` instance argument unrewritten); case on the
  -- condition directly.
  by_cases hlt : m < n
  · omega
  · simp [hlt, Logic.toBool] at h

/-- The ELSE-branch guard, in the two spellings the two consumers see:
    `decreasing_by` meets Lean's `¬(… = true)` from the `if`, while the
    corr walk meets `conv_if_lift`'s `… = false`. -/
theorem guard_false_of_not_true {b : Bool} (h : ¬ b = true) : b = false := by
  cases b <;> simp_all

/-! ## The kit registry -/

/-- Registered kit metadata: what a CALLER's generated def and corr proof
    need to know about a callee's kit. Populated by `derive_exec%`;
    `register_exec_kit%` registers hand-written kits (M3 measures) for
    exec-side callee use (corr-side callee use additionally needs the corr
    fields — extend the registration when a generated corr first needs a
    hand callee). -/
structure KitInfo where
  /-- the ACL2 function name, e.g. "INSERT" -/
  aclName : String
  /-- the exec def's name -/
  execName : Name
  /-- arity (formal count) -/
  arity : Nat
  /-- the stage-1 corr theorem (`.anonymous` = none registered) -/
  corrName : Name := .anonymous
  /-- the Symbol constant naming the fn -/
  symC : Name := .anonymous
  /-- the formal Symbol constants, in order -/
  formalCs : List Name := []
  /-- the body constant -/
  bodyC : Name := .anonymous
  /-- the corr's defn-hypothesis ACL2 names, telescope order -/
  defnHyps : List String := []
  /-- the corr's builtin no-def hypothesis names, telescope order -/
  builtinHyps : List String := []
  /-- the stage-2 iso theorem `<fn>Exec_enc` (`.anonymous` = none
      registered). Attached by `derive_sim%` (Imported/SimGen.lean); a
      CALLER's generated iso resolves its callees' `_enc` rewrites through
      this field exactly as its exec resolves callee execs. -/
  encName : Name := .anonymous
  deriving Inhabited, Repr

initialize execKitExt :
    SimplePersistentEnvExtension KitInfo (List KitInfo) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := fun s e => e :: s
    -- NEWEST-FIRST, matching `addEntryFn`'s prepend (audit F1). Lean
    -- exports each module's entries oldest-first and hands them over in
    -- import order, so the plain flatten is oldest-first: `findKit`'s
    -- first match would return the STALE copy of a superseded kit
    -- (a `registerKitEnc` update made in another module), silently
    -- losing every callee `_enc` across a module boundary. The reverse
    -- restores the local semantics globally.
    addImportedFn := fun ess => ((ess.map (·.toList)).toList.flatten).reverse
  }

def findKit (env : Environment) (aclName : String) : Option KitInfo :=
  (execKitExt.getState env).find? (·.aclName == aclName)

/-- Register a kit, hard-failing on a duplicate ACL2 name (audit F2: with
    first-match lookup, a re-registration would silently redirect every
    later caller's callee resolution). -/
def registerKit (info : KitInfo) : CommandElabM Unit := do
  if let some prior := findKit (← getEnv) info.aclName then
    throwError "derive_exec%: {info.aclName} is already registered \
        (exec {prior.execName}) — duplicate registration would silently \
        redirect callee resolution (fail-closed); scope the registry \
        before generating same-named kits from another book"
  modifyEnv fun env => execKitExt.addEntry env info

/-- Attach a kit's stage-2 iso (`derive_sim%`, Imported/SimGen.lean).
    Entries are prepended and lookup is first-match, so the updated copy
    supersedes the original (which stays inert); re-attaching is refused
    so an iso cannot be silently redirected. The supersede-invariant holds
    ACROSS MODULES too — `addImportedFn` reverses the imported entries so
    the imported order is newest-first like the local one (audit F1; it
    used to be oldest-first, which silently handed every downstream
    `findKit` the pre-iso copy). -/
def registerKitEnc (aclName : String) (encName : Name) :
    CommandElabM Unit := do
  let some kit := findKit (← getEnv) aclName
    | throwError "registerKitEnc: no registered exec kit for {aclName} \
        (register the exec first)"
  unless kit.encName == .anonymous do
    throwError "registerKitEnc: {aclName} already has iso {kit.encName} \
        — re-registration would silently redirect callee resolution \
        (fail-closed)"
  modifyEnv fun env =>
    execKitExt.addEntry env { kit with encName := encName }

/-- The builtin twin table: ACL2 builtin name → the `Logic`-level Lean
    function of the same semantics + the `callBuiltin` bridge lemma the
    corr side cites. TABLE ORDER IS THE CANONICAL TELESCOPE ORDER for
    `h_no_*` hypotheses (matches every hand kit). Extending to a new
    builtin is one row (+ a bridge lemma if none exists). Fail-closed: a
    head symbol not here, not IF/QUOTE, not the self/registered-callee
    set, is a hard error. -/
def builtinTwins : List (String × Name × Nat × Name) :=
  [ ("CONSP",    ``Logic.consp, 1, ``callBuiltin_consp),
    ("EQUAL",    ``Logic.equal, 2, ``callBuiltin_equal),
    ("CAR",      ``Logic.car, 1, ``callBuiltin_car),
    ("CDR",      ``Logic.cdr, 1, ``callBuiltin_cdr),
    ("CONS",     ``Logic.cons, 2, ``callBuiltin_cons_gen),
    ("LEXORDER", ``lexorder, 2, ``callBuiltin_lexorder_gen),
    ("BINARY-+", ``Logic.plus, 2, ``callBuiltin_plus) ]

/-! ## Body analysis -/

/-- SExpr list view of a cons chain (the argument list of an application). -/
partial def argList : SExpr → Option (List SExpr)
  | .nil => some []
  | .cons a rest => (argList rest).map (a :: ·)
  | _ => none

/-- Reflect an SExpr VALUE (a quoted constant) as term syntax. -/
partial def valueToStx (v : SExpr) : CommandElabM Term := do
  match v with
  | .nil => `($(mkCIdent ``SExpr.nil))
  | .atom (.symbol s) =>
    let pkg := Syntax.mkStrLit s.package
    let nm := Syntax.mkStrLit s.name
    `($(mkCIdent ``SExpr.atom) ($(mkCIdent ``Atom.symbol)
        { package := $pkg, name := $nm }))
  | .atom (.number (.int n)) =>
    let lit := Syntax.mkNumLit (toString n.natAbs)
    if n ≥ 0 then
      `($(mkCIdent ``SExpr.atom) ($(mkCIdent ``Atom.number)
          ($(mkCIdent ``ACL2.Number.int) $lit)))
    else
      `($(mkCIdent ``SExpr.atom) ($(mkCIdent ``Atom.number)
          ($(mkCIdent ``ACL2.Number.int) (-$lit))))
  | .cons a b => `($(mkCIdent ``SExpr.cons) $(← valueToStx a) $(← valueToStx b))
  | _ => throwError "derive_exec%: quoted value {repr v} beyond the v1 \
      reflector (frontier)"

/-- A destructor chain over a formal: `(CDR (CDR X))` ⇒ `some ([CDR, CDR], "X")`
    (outermost first). `none` when the term is not a pure CAR/CDR chain over a
    variable. -/
partial def destructorChain : SExpr → Option (List String × String)
  | .atom (.symbol s) => some ([], s.name)
  | .cons (.atom (.symbol d)) (.cons u .nil) =>
    if d.name == "CAR" || d.name == "CDR" then
      (destructorChain u).map fun (ds, v) => (d.name :: ds, v)
    else none
  | _ => none

/-- The recursion sites of a body: for each self-call, its argument list. -/
partial def selfCallSites (selfName : String) : SExpr → List (List SExpr)
  | .cons (.atom (.symbol hd)) args =>
    let here := if hd.name == selfName then
      match argList args with
      | some as => [as]
      | none => []
    else []
    let inner := match argList args with
      | some as =>
        if hd.name == "QUOTE" then []
        else as.flatMap (selfCallSites selfName)
      | none => []
    here ++ inner
  | _ => []

/-- Head symbols of a body that are neither IF/QUOTE, builtins, nor the fn
    itself — the CALLEES, in first-occurrence (pre-order) order. -/
partial def calleeNames (selfName : String) : SExpr → List String
  | .cons (.atom (.symbol hd)) args =>
    (match argList args with
     | some as =>
       let here :=
         if hd.name == "QUOTE" || hd.name == "IF" || hd.name == selfName ||
            (builtinTwins.find? (·.1 == hd.name)).isSome then []
         else [hd.name]
       if hd.name == "QUOTE" then here
       else here ++ as.flatMap (calleeNames selfName)
     | none => [])
  | _ => []

/-- Builtin head symbols used by a body (as a set; order comes from the
    twin table). -/
partial def usedBuiltins (selfName : String) : SExpr → List String
  | .cons (.atom (.symbol hd)) args =>
    (match argList args with
     | some as =>
       let here := if (builtinTwins.find? (·.1 == hd.name)).isSome
         then [hd.name] else []
       if hd.name == "QUOTE" then []
       else (here ++ as.flatMap (usedBuiltins selfName)).eraseDups
     | none => [])
  | _ => []

/-- Lean binder name for an ACL2 formal ("E" ⇒ `e`, "ACC-X" ⇒ `acc_x`). -/
def formalBinderName (aclVar : String) : Name :=
  Name.mkSimple <| aclVar.toLower.map fun c => if c == '-' then '_' else c

/-- Sanitized hypothesis-binder suffix for an ACL2 name. -/
def hypSuffix (acl : String) : String :=
  acl.toLower.map fun c => if c.isAlphanum then c else '_'

/-- Hard-fail on sanitization collisions (audit F1/F3: `A-B`/`A_B` formals
    both sanitize to `a_b` and would silently generate the WRONG function;
    `BINARY-+`/`BINARY-*` hyp binders collide the same way). -/
def ensureDistinct (what : String) (ids : Array Ident) :
    CommandElabM Unit := do
  let names := ids.map (·.getId)
  if names.toList.eraseDups.length != names.size then
    throwError "derive_exec%: sanitized {what} names collide ({names}) — \
        the generated artifact would silently mis-bind (fail-closed)"

/-! ## Exec-def generation -/

/-- The exec-def body walk: emitted `:BODY` syntax → the total Lean
    function's term syntax. Also the VALUE-PROJECTION walk for the corr
    side (formals mapped to value idents). Fail-closed on every
    unrecognized shape. -/
partial def execTerm (selfName : String) (selfId : Ident)
    (formals : List (String × Ident)) : SExpr → CommandElabM Term
  | .atom (.symbol s) =>
    match formals.lookup s.name with
    | some id => pure id
    | none => throwError "derive_exec%: free variable {s.name} (not a \
        formal of {selfName})"
  | .cons (.atom (.symbol hd)) args => do
    let some as := argList args
      | throwError "derive_exec%: improper argument list under {hd.name}"
    if hd.name == "QUOTE" then
      match as with
      | [v] => valueToStx v
      | _ => throwError "derive_exec%: malformed QUOTE"
    else if hd.name == "IF" then
      match as with
      | [c, t, e] => do
        let cS ← execTerm selfName selfId formals c
        let tS ← execTerm selfName selfId formals t
        let eS ← execTerm selfName selfId formals e
        `(if $(mkCIdent ``Logic.toBool) $cS = true then $tS else $eS)
      | _ => throwError "derive_exec%: IF with {as.length} arguments"
    else if hd.name == selfName then do
      let asS ← as.mapM (execTerm selfName selfId formals)
      `($selfId $(asS.toArray)*)
    else
      match builtinTwins.find? (·.1 == hd.name) with
      | some (_, twin, ar, _) => do
        unless as.length == ar do
          throwError "derive_exec%: {hd.name} arity {as.length} ≠ twin \
              arity {ar}"
        let asS ← as.mapM (execTerm selfName selfId formals)
        `($(mkCIdent twin) $(asS.toArray)*)
      | none => do
        match findKit (← getEnv) hd.name with
        | some kit => do
          unless as.length == kit.arity do
            throwError "derive_exec%: callee {hd.name} arity mismatch"
          let asS ← as.mapM (execTerm selfName selfId formals)
          `($(mkCIdent kit.execName) $(asS.toArray)*)
        | none =>
          throwError "derive_exec%: head symbol {hd.name} is not IF/QUOTE, \
              a v1 builtin twin, the function itself, or a registered exec \
              kit (frontier — extend the table or hand-write the kit)"
  | t => throwError "derive_exec%: unsupported body shape {repr t}"

/-- The M1 decrease TERM for one recursion site, against an explicit CONSP
    guard hypothesis: chain `[d₁, …, dₖ]` (outermost first) becomes
    `lt_of_le_of_lt (consCount_d₁_le _) (… (consCount_dₖ_lt_of_consp
    hguard))`. -/
def decreaseTerm (chain : List String) (guard : Term) :
    CommandElabM Term := do
  let lastLemma (d : String) : Name :=
    if d == "CDR" then ``consCount_cdr_lt_of_consp
    else ``consCount_car_lt_of_consp
  let leLemma (d : String) : Name :=
    if d == "CDR" then ``consCount_cdr_le else ``consCount_car_le
  match chain.reverse with
  | [] => throwError "derive_exec%: recursion site with an EMPTY destructor \
      chain (the measured argument is the formal itself — no decrease)"
  | dInner :: dsOuterRev => do
    let base ← `($(mkCIdent (lastLemma dInner)) $guard)
    dsOuterRev.foldlM (init := base) fun acc d =>
      `(lt_of_le_of_lt ($(mkCIdent (leLemma d)) _) $acc)

/-- The M1 decrease SCRIPT (for `decreasing_by`, guard via `assumption`). -/
def decreaseScript (chain : List String) :
    CommandElabM (TSyntax ``Lean.Parser.Tactic.tacticSeq) := do
  let proof ← decreaseTerm chain (← `((by assumption)))
  `(Lean.Parser.Tactic.tacticSeq| exact $proof)

/-! ## Corr-proof generation -/

/-- The measure classes: M1 = one measured formal (`(ACL2-COUNT formalᵢ)`,
    `(LEN formalᵢ)`, …) with destructor-chain recursion; M2 = two measured
    formals (`(+ (ACL2-COUNT formalᵢ) (ACL2-COUNT formalⱼ))`, merge2's
    shape) with single-CDR one-side decreases; `mUser` = the measure
    table's `userFn` row — one measured formal scored by a WORLD FUNCTION,
    whose decrease arrives by replay (see the header).

    R3 (T1+2 sprint phase 2, 2026-08-14): this IS the shared measure
    table's positional view (`ACL2.Replay.MeasurePos`,
    `Replay/MeasureTable.lean`) — the audit's F13 found `derive_exec%`
    carrying its own M1/M2 classification while `proveTotality` carried a
    different one, so "same measure, two tables, opposite answers". One
    datatype now; a new arity row is added to the table and every layer
    sees it. (`derive_exec%` still TRANSCRIBES the emitted `:MEASURE` as
    its `measured i (j)?` clause rather than parsing it — a fidelity claim
    checked at the kit's consumers, per this module's header.) -/
abbrev MeasureSpec := ACL2.Replay.MeasurePos

/-- Context of the corr body walk. -/
structure CorrCtx where
  wId : Ident
  selfAcl : String
  measure : MeasureSpec
  /-- ACL2 formal names, in order (index ↔ name) -/
  formalAcls : Array String
  /-- formal name → the `re_val_var_get` have -/
  hvMap : List (String × Ident)
  /-- formal name → value ident (for exec value projection) -/
  valMap : List (String × Ident)
  defnHypMap : List (String × Ident)
  builtinHypMap : List (String × Ident)
  execId : Ident
  ihId : Ident
  /-- M2/mUser only: the `measure = n` hypothesis for the ▸-transport -/
  hnId : Ident
  /-- in-scope CONSP guards, per formal name -/
  guards : List (String × Ident) := []
  /-- `mUser` only: the measure function's registered exec. -/
  measureExecId : Ident := mkIdent `unusedMeasureExec
  /-- `mUser` only: the REPLAYED decrease theorem named by the clause. -/
  decreaseId : Ident := mkIdent `unusedDecrease
  /-- `mUser` only: the INNERMOST governing IF-branch guard binder (the
      hypothesis the decrease theorem is applied to). `none` at a site
      that no IF governs. -/
  branchGuard : Option Ident := none

private def holes (n : Nat) : CommandElabM (Array Term) :=
  (Array.range n).mapM fun _ => `(_)

/-- `conv_defn_N` application: N=1/2/3 with 7/10/13 value holes (after
    `w`), then `(by decide)` (the ns conjunction), the defn hypothesis,
    the arg proofs, the body continuation. -/
def mkConvDefn (wId : Ident) (n : Nat) (ps : List Term) (hDef : Ident)
    (cont : Term) : CommandElabM Term := do
  let (lem, holeN) ←
    match n with
    | 1 => pure (``conv_defn_1, 7)
    | 2 => pure (``conv_defn_2, 10)
    | 3 => pure (``conv_defn_3, 13)
    | _ => throwError "derive_exec% corr: defn arity {n} beyond \
        conv_defn_3 (frontier)"
  let hs ← holes holeN
  let nsP ← `((by decide))
  pure <| Syntax.mkApp (mkCIdent lem)
    (#[(wId : Term)] ++ hs ++ #[nsP, (hDef : Term)]
      ++ ps.toArray ++ #[cont])

/-- If this term is `(CONSP <formal>)`, the formal's name. -/
def conspTestFormal (formalAcls : Array String) : SExpr → Option String
  | .cons (.atom (.symbol c)) (.cons (.atom (.symbol v)) .nil) =>
    if c.name == "CONSP" && formalAcls.contains v.name then some v.name
    else none
  | _ => none

/-- The corr walk: body syntax → the `ConvTo` proof TERM (goal-driven —
    value-side arguments are holes filled by unification against the
    unfolded exec goal). `path` names the IF guard binders
    deterministically. -/
partial def corrTerm (ctx : CorrCtx) (path : String := "") :
    SExpr → CommandElabM Term
  | .atom (.symbol s) => do
    match ctx.hvMap.lookup s.name with
    | some hv => pure hv
    | none => throwError "derive_exec% corr: free variable {s.name}"
  | .cons (.atom (.symbol hd)) args => do
    let some as := argList args
      | throwError "derive_exec% corr: improper args under {hd.name}"
    if hd.name == "QUOTE" then
      match as with
      | [v] => do
        `($(mkCIdent ``re_val_quote) $(ctx.wId) _ $(← valueToStx v))
      | _ => throwError "derive_exec% corr: malformed QUOTE"
    else if hd.name == "IF" then
      match as with
      | [c, t, e] => do
        let pc ← corrTerm ctx (path ++ "c") c
        let hb := mkIdent (Name.mkSimple s!"hb{path}")
        let he := mkIdent (Name.mkSimple s!"he{path}")
        -- the `userFn` row's decrease is applied to the site's own
        -- BRANCH guard, so both branches bind theirs; every other row
        -- consumes only the CONSP guard of the THEN side, and its else
        -- binder stays anonymous so its proof term is unchanged.
        let isUser := match ctx.measure with | .mUser _ => true | _ => false
        let ctxT := match conspTestFormal ctx.formalAcls c with
          | some f => { ctx with guards := (f, hb) :: ctx.guards }
          | none => ctx
        let ctxT := if isUser then { ctxT with branchGuard := some hb } else ctxT
        let ctxE := if isUser then { ctx with branchGuard := some he } else ctx
        let pt ← corrTerm ctxT (path ++ "t") t
        let pe ← corrTerm ctxE (path ++ "e") e
        let hs ← holes 7
        if isUser then
          `($(mkCIdent ``conv_if_lift) $(ctx.wId) $hs*
              $pc (fun $hb => $pt) (fun $he => $pe))
        else
          `($(mkCIdent ``conv_if_lift) $(ctx.wId) $hs*
              $pc (fun $hb => $pt) (fun _ => $pe))
      | _ => throwError "derive_exec% corr: IF with {as.length} arguments"
    else if hd.name == ctx.selfAcl then do
      let ps ← as.mapM (corrTerm ctx (path ++ "s"))
      let proj := execTerm ctx.selfAcl ctx.execId ctx.valMap
      let ihApp ← match ctx.measure with
        | .m1 mIdx => do
          let mArg := as[mIdx]!
          let some (chain, root) := destructorChain mArg
            | throwError "derive_exec% corr: measured argument shape \
                (validated earlier — internal)"
          let some guard := ctx.guards.lookup root
            | throwError "derive_exec% corr: self-call outside a CONSP \
                guard on {root} (M1 frontier — hand-write this kit)"
          let decP ← decreaseTerm chain guard
          let mVal ← proj mArg
          let otherVals ← (as.zipIdx.filter (·.2 != mIdx)).mapM
            fun (a, _) => proj a
          pure <| Syntax.mkApp ctx.ihId
            (#[mVal, decP] ++ otherVals.toArray)
        | .m2 i j => do
          -- one side descends by a single CDR, the other is unchanged
          let ci := destructorChain as[i]!
          let cj := destructorChain as[j]!
          let (descFormal, sumLemma) ←
            match ci, cj with
            | some (["CDR"], fi), some ([], fj) => do
              unless fi == ctx.formalAcls[i]! && fj == ctx.formalAcls[j]! do
                throwError "derive_exec% corr: the M2 site descends \
                    ({fi}, {fj}) but the measured formals are \
                    ({ctx.formalAcls[i]!}, {ctx.formalAcls[j]!}) — the \
                    site's decrease is not the measured one (fail-closed)"
              pure (fi, ``consCount_cdr_sum_lt_left_consp)
            | some ([], fi), some (["CDR"], fj) => do
              unless fi == ctx.formalAcls[i]! && fj == ctx.formalAcls[j]! do
                throwError "derive_exec% corr: the M2 site descends \
                    ({fi}, {fj}) but the measured formals are \
                    ({ctx.formalAcls[i]!}, {ctx.formalAcls[j]!}) — the \
                    site's decrease is not the measured one (fail-closed)"
              pure (fj, ``consCount_cdr_sum_lt_right_consp)
            | _, _ =>
              throwError "derive_exec% corr: M2 site is not a single-CDR \
                  one-side decrease (frontier — hand-write this kit)"
          let some guard := ctx.guards.lookup descFormal
            | throwError "derive_exec% corr: M2 self-call outside a CONSP \
                guard on {descFormal} (frontier)"
          let sumT ← do
            let pi ← proj as[i]!
            let pj ← proj as[j]!
            `($(mkCIdent ``SExpr.consCount) $pi
                + $(mkCIdent ``SExpr.consCount) $pj)
          let decP ← `($(ctx.hnId) ▸ $(mkCIdent sumLemma) $guard)
          let argVals ← as.mapM proj
          let rflP ← `(rfl)
          pure <| Syntax.mkApp ctx.ihId
            (#[sumT, decP] ++ argVals.toArray ++ #[rflP])
        | .mUser mIdx => do
          -- the `userFn` row: the IH is at the measure's `Logic.toNat`
          -- value of the SITE's measured argument, and the `<` is the
          -- REPLAYED decrease applied to this site's own branch guard.
          let some guard := ctx.branchGuard
            | throwError "derive_exec% corr: the userFn row's self-call \
                is not governed by an IF branch, so there is no guard to \
                hand the decrease theorem (frontier — the row's shape \
                class is a guarded fixpoint recursion)"
          let mVal ← proj as[mIdx]!
          let measT ← `($(mkCIdent ``Logic.toNat) ($(ctx.measureExecId) $mVal))
          let decP ← `($(ctx.hnId) ▸ $(ctx.decreaseId) $(ctx.valMap[mIdx]!.2)
              $guard)
          let argVals ← as.mapM proj
          let rflP ← `(rfl)
          pure <| Syntax.mkApp ctx.ihId
            (#[measT, decP] ++ argVals.toArray ++ #[rflP])
      let some hSelf := ctx.defnHypMap.lookup ctx.selfAcl
        | throwError "derive_exec% corr: no self defn hyp (internal)"
      mkConvDefn ctx.wId as.length ps hSelf ihApp
    else
      match builtinTwins.find? (·.1 == hd.name) with
      | some (_, _, ar, bridge) => do
        unless as.length == ar do
          throwError "derive_exec% corr: {hd.name} arity mismatch"
        let ps ← as.mapM (corrTerm ctx (path ++ "b"))
        let some hNo := ctx.builtinHypMap.lookup hd.name
          | throwError "derive_exec% corr: no h_no hyp for {hd.name} \
              (internal — telescope derivation missed it)"
        let bridgeApp := Syntax.mkApp (mkCIdent bridge)
          (← holes ar)
        if ar == 1 then do
          let hs ← holes 5
          `($(mkCIdent ``conv_builtin1) $(ctx.wId) $hs* (by decide) $hNo
              $(ps[0]!) $bridgeApp)
        else do
          let hs ← holes 7
          `($(mkCIdent ``conv_builtin2) $(ctx.wId) $hs* (by decide) $hNo
              $(ps[0]!) $(ps[1]!) $bridgeApp)
      | none => do
        match findKit (← getEnv) hd.name with
        | some kit => do
          if kit.corrName == .anonymous then
            throwError "derive_exec% corr: callee {hd.name} has no \
                registered corr theorem (register or generate it first)"
          let ps ← as.mapM (corrTerm ctx (path ++ "k"))
          let hypIds ← (kit.defnHyps ++ kit.builtinHyps).mapM fun h => do
            let m := ctx.defnHypMap.lookup h <|> ctx.builtinHypMap.lookup h
            let some hId := m
              | throwError "derive_exec% corr: callee {hd.name} needs \
                  hypothesis {h}, absent from the caller telescope \
                  (internal — telescope derivation missed it)"
            pure (hId : Term)
          let envAndArgs ← holes (1 + 2 * kit.arity)
          pure <| Syntax.mkApp (mkCIdent kit.corrName)
            (#[(ctx.wId : Term)] ++ hypIds.toArray ++ envAndArgs
              ++ ps.toArray)
        | none =>
          throwError "derive_exec% corr: unregistered head {hd.name}"
  | t => throwError "derive_exec% corr: unsupported body shape {repr t}"

/-! ## Argument strictness + TP/totality discharger support (1c)

Moved (publicized) from `Imported/Sorting.lean`'s private copies so the
generated dischargers can cite them; `conv_args2_of_conv_app` stays in
EvalLemmas, and the 3-ary pair (`evalOpt_app3_args` /
`conv_args3_of_conv_app`) moved UP to `Replay/Lemmas/TpClosure.lean` when
the TP prover's arity-3 assembly needed it (TP-replay arc increment 4,
2026-08-13) — same statements, `ACL2.Replay` namespace, no copy left
behind. -/

theorem evalOpt_app1_args (f : Nat) (w : World) (env : Env)
    (s : Symbol) (a1 v : SExpr)
    (h_ns : s.isNamed "QUOTE" = false ∧ s.isNamed "IF" = false ∧
            s.isNamed "LET" = false ∧ s.isNamed "LET*" = false)
    (h : evalOpt (f + 1) w env
      (.cons (.atom (.symbol s)) (.cons a1 .nil)) = some v) :
    ∃ u, evalOpt f w env a1 = some u := by
  rw [show evalOpt (f + 1) w env
        (.cons (.atom (.symbol s)) (.cons a1 .nil))
        = evalOptStep (evalOpt f) w env
            (.cons (.atom (.symbol s)) (.cons a1 .nil)) from rfl] at h
  unfold evalOptStep at h
  simp only [Symbol.isNamed, SExpr.toList?] at h
  obtain ⟨hq, hi, hl, hls⟩ := h_ns
  simp only [Symbol.isNamed] at hq hi hl hls
  simp only [hq, hi, hl, hls, Bool.or_eq_true, Bool.false_eq_true, or_self,
             ↓reduceIte] at h
  cases hu1 : evalOpt f w env a1 with
  | none => simp [List.mapM, List.mapM.loop, hu1] at h
  | some u1 => exact ⟨u1, rfl⟩

theorem conv_args1_of_conv_app (w : World) (env : Env) (s : Symbol)
    (a1 v : SExpr)
    (h_ns : s.isNamed "QUOTE" = false ∧ s.isNamed "IF" = false ∧
            s.isNamed "LET" = false ∧ s.isNamed "LET*" = false)
    (h : ∃ N, ∀ f ≥ N, evalOpt f w env
      (.cons (.atom (.symbol s)) (.cons a1 .nil)) = some v) :
    ∃ N, ∃ u, ∀ f ≥ N, evalOpt f w env a1 = some u := by
  obtain ⟨N, hN⟩ := h
  exact ACL2.Replay.conv_fix ⟨N, fun f hf =>
    evalOpt_app1_args f w env s a1 v h_ns (hN (f + 1) (by omega))⟩

/-! ## The commands -/


/-- Everything `derive_exec%` computes once per kit. -/
structure KitInput where
  execId : Ident
  symName : Name
  bodyName : Name
  formalNames : Array Name
  sym : Symbol
  body : SExpr
  formalSyms : Array Symbol
  measure : MeasureSpec
  recursive : Bool
  /-- `mUser` only: the measure function's registered exec. -/
  measureExecId : Ident := mkIdent `unusedMeasureExec
  /-- `mUser` only: the REPLAYED decrease theorem named by the clause. -/
  decreaseId : Ident := mkIdent `unusedDecrease

/-- Generate the corr theorem for a kit; returns the telescope metadata
    (defn-hyp ACL2 names, builtin-hyp names) to register. -/
def canonicalTelescope (selfAcl : String) (body : SExpr) :
    CommandElabM (List String × List String) := do
  let env ← getEnv
  let calleeKits ← (calleeNames selfAcl body).mapM fun c => do
    let some k := findKit env c
      | throwError "derive_exec% corr: unregistered callee {c}"
    if k.corrName == .anonymous || k.symC == .anonymous then
      throwError "derive_exec% corr: callee {c}'s kit has no corr/statement \
          metadata (generate its corr first, or extend its registration)"
    pure k
  let defnAcls := (calleeKits.flatMap (·.defnHyps) ++ [selfAcl]).eraseDups
  let own := usedBuiltins selfAcl body
  let builtinAcls := (builtinTwins.map (·.1)).filter fun b =>
    own.contains b || calleeKits.any (·.builtinHyps.contains b)
  return (defnAcls, builtinAcls)

def genCorr (inp : KitInput) (corrId : Ident) :
    CommandElabM (List String × List String) := do
  let env ← getEnv
  let selfAcl := inp.sym.name
  -- canonical telescopes
  let (defnAcls, builtinAcls) ← canonicalTelescope selfAcl inp.body
  -- statement pieces per defn hyp: (symC, formalCs, bodyC)
  let defnMeta ← defnAcls.mapM fun a => do
    if a == selfAcl then
      pure (inp.symName, inp.formalNames.toList, inp.bodyName)
    else
      let some k := findKit env a
        | throwError "derive_exec% corr: internal — {a} unregistered"
      pure (k.symC, k.formalCs, k.bodyC)
  let wId := mkIdent `w
  let defnHypIds := defnAcls.map fun a =>
    mkIdent (Name.mkSimple s!"h_{hypSuffix a}")
  let builtinHypIds := builtinAcls.map fun b =>
    mkIdent (Name.mkSimple s!"h_no_{hypSuffix b}")
  ensureDistinct "hypothesis binder"
    (defnHypIds.toArray ++ builtinHypIds.toArray)
  let sexprTy : Term := mkCIdent ``ACL2.SExpr
  let symTy : Term := mkCIdent ``ACL2.Symbol
  -- hypothesis binders
  let defnBinders ← (defnHypIds.zip defnMeta).mapM
    fun (hId, sC, fCs, bC) => do
      let fIds := (fCs.map mkCIdent).toArray
      `(bracketedBinderF| ($hId:ident :
          ($wId).defs.get? $(mkCIdent sC)
            = some ([$[$fIds],*], $(mkCIdent bC))))
  let builtinBinders ← (builtinAcls.zip builtinHypIds).mapM
    fun (b, hId) => do
      let bLit := Syntax.mkStrLit b
      `(bracketedBinderF| ($hId:ident :
          ($wId).defs.get? ({ name := $bLit } : $symTy) = none))
  -- conclusion: ∀ env aᵢ vᵢ, ConvTo … → ConvTo w env (fn a…) (Exec v…)
  let n := inp.formalSyms.size
  let envId := mkIdent `env
  let aIds := inp.formalSyms.map fun s =>
    mkIdent (Name.appendAfter `a s!"_{(formalBinderName s.name)}")
  let vIds := inp.formalSyms.map fun s =>
    mkIdent (Name.appendAfter `v s!"_{(formalBinderName s.name)}")
  let convTo : Term := mkCIdent ``ACL2.Replay.ConvTo
  let nilT : Term := mkCIdent ``SExpr.nil
  let appArgs ← aIds.foldrM (init := nilT)
    fun a acc => `($(mkCIdent ``SExpr.cons) $a $acc)
  let appT ← `($(mkCIdent ``SExpr.cons)
      ($(mkCIdent ``SExpr.atom) ($(mkCIdent ``Atom.symbol)
        $(mkCIdent inp.symName))) $appArgs)
  let execApp := Syntax.mkApp inp.execId (vIds.map (fun i => (i : Term)))
  let concl ← `($convTo $wId $envId $appT $execApp)
  let stmtCore ← (aIds.zip vIds).foldrM (init := concl) fun (a, v) acc =>
    `($convTo $wId $envId $a $v → $acc)
  let allIds := aIds ++ vIds
  let stmt ← `(∀ ($envId:ident : $(mkCIdent ``ACL2.Env))
      ($[$allIds:ident]* : $sexprTy), $stmtCore)
  -- proof pieces
  let benvSyms : Array Term := inp.formalNames.map fun n => (mkCIdent n : Term)
  let vTerms := vIds.map (fun i => (i : Term))
  let benv ← `($(mkCIdent ``bindArgs) [$[$benvSyms],*] [$[$vTerms],*])
  -- env-get proof for formal i: i tail steps then head
  let getProof (i : Nat) : CommandElabM Term := do
    let base : Term := mkCIdent ``bindArgs_get_head
    (List.range i).foldlM (init := base) fun acc _ =>
      `(($(mkCIdent ``bindArgs_get_tail) (by decide)).trans $acc)
  let hvIds := inp.formalSyms.map fun s =>
    mkIdent (Name.appendAfter `hv s!"_{(formalBinderName s.name)}")
  let hvHaves ← (Array.range n).mapM fun i => do
    let gp ← getProof i
    `(tactic| have $(hvIds[i]!):ident := $(mkCIdent ``re_val_var_get)
        $wId $benv $(mkCIdent inp.formalNames[i]!) $(vIds[i]!) $gp)
  let ihId := mkIdent `ih
  let hnId := mkIdent `hn
  let ctx : CorrCtx :=
    { wId := wId, selfAcl := selfAcl,
      measure := inp.measure,
      formalAcls := inp.formalSyms.map (·.name),
      hvMap := (inp.formalSyms.zip hvIds).toList.map
        fun (s, id) => (s.name, id),
      valMap := (inp.formalSyms.zip vIds).toList.map
        fun (s, id) => (s.name, id),
      defnHypMap := defnAcls.zip defnHypIds,
      builtinHypMap := builtinAcls.zip builtinHypIds,
      execId := inp.execId, ihId := ihId, hnId := hnId,
      measureExecId := inp.measureExecId, decreaseId := inp.decreaseId }
  let walk ← corrTerm ctx "" inp.body
  let eqDefId : Term :=
    mkCIdent ((← liftTermElabM <|
      realizeGlobalConstNoOverloadWithInfo inp.execId) ++ `eq_def)
  let hbodyId := mkIdent `hbody
  let hbodyGoal ← `($convTo $wId $benv $(mkCIdent inp.bodyName) $execApp)
  let natTy : Term := mkCIdent ``Nat
  let ccT : Term := mkCIdent ``SExpr.consCount
  let (hbodyStmt, hbodyTac) ← do
    match inp.recursive, inp.measure with
    | true, .m1 mIdx => do
      let vm := vIds[mIdx]!
      let others := (vIds.zipIdx.filter (·.2 != mIdx)).map (·.1)
      let stmt ←
        if others.isEmpty then
          `(∀ ($vm:ident : $sexprTy), $hbodyGoal)
        else
          `(∀ ($vm:ident : $sexprTy), ∀ ($[$others:ident]* : $sexprTy),
              $hbodyGoal)
      let motive ←
        if others.isEmpty then
          `(fun $vm:ident => $hbodyGoal)
        else
          `(fun $vm:ident => ∀ ($[$others:ident]* : $sexprTy), $hbodyGoal)
      let introIds := #[vm, ihId] ++ others
      let tac ← `(Lean.Parser.Tactic.tacticSeq|
          refine $(mkCIdent ``consCount_strong_induction) $motive ?_
          intro $[$introIds:ident]*
          $[$hvHaves:tactic]*
          rw [$eqDefId:term]
          exact $walk)
      pure (stmt, tac)
    | true, .m2 i j => do
      -- Nat strong induction over the pair-sum (merge2's shape)
      let nId := mkIdent `n
      let sumT ← `($ccT $(vIds[i]!) + $ccT $(vIds[j]!))
      let stmt ← `(∀ ($nId:ident : $natTy) ($[$vIds:ident]* : $sexprTy),
          $sumT = $nId → $hbodyGoal)
      let introIds := #[nId, ihId] ++ vIds ++ #[hnId]
      let tac ← `(Lean.Parser.Tactic.tacticSeq|
          refine fun $nId:ident => Nat.strong_induction_on $nId ?_
          intro $[$introIds:ident]*
          $[$hvHaves:tactic]*
          rw [$eqDefId:term]
          exact $walk)
      pure (stmt, tac)
    | true, .mUser i => do
      -- the userFn row: Nat strong induction over the MEASURE EXEC's
      -- `Logic.toNat` value (M2's scaffold, with the emitted measure in
      -- place of the count sum)
      let nId := mkIdent `n
      let measT ← `($(mkCIdent ``Logic.toNat) ($(inp.measureExecId) $(vIds[i]!)))
      let stmt ← `(∀ ($nId:ident : $natTy) ($[$vIds:ident]* : $sexprTy),
          $measT = $nId → $hbodyGoal)
      let introIds := #[nId, ihId] ++ vIds ++ #[hnId]
      let tac ← `(Lean.Parser.Tactic.tacticSeq|
          refine fun $nId:ident => Nat.strong_induction_on $nId ?_
          intro $[$introIds:ident]*
          $[$hvHaves:tactic]*
          rw [$eqDefId:term]
          exact $walk)
      pure (stmt, tac)
    | false, _ => do
      -- plain defs have no equation lemma; delta-unfold instead
      let stmt ← `(∀ ($[$vIds:ident]* : $sexprTy), $hbodyGoal)
      let tac ← `(Lean.Parser.Tactic.tacticSeq|
          intro $[$vIds:ident]*
          $[$hvHaves:tactic]*
          unfold $(mkIdent (inp.execId.getId)):ident
          exact $walk)
      pure (stmt, tac)
  -- closing: conv_defn_N + hbody applied at (measured, others) order
  let hIds := inp.formalSyms.map fun s =>
    mkIdent (Name.appendAfter `h s!"_{(formalBinderName s.name)}")
  let hbodyApp ← do
    match inp.recursive, inp.measure with
    | true, .m1 mIdx =>
      let vm := vIds[mIdx]!
      let others := (vIds.zipIdx.filter (·.2 != mIdx)).map (·.1)
      pure <| Syntax.mkApp hbodyId
        (#[(vm : Term)] ++ others.map (fun i => (i : Term)))
    | true, .m2 i j => do
      let sumT ← `($ccT $(vIds[i]!) + $ccT $(vIds[j]!))
      let rflP ← `(rfl)
      pure <| Syntax.mkApp hbodyId (#[sumT] ++ vTerms ++ #[rflP])
    | true, .mUser i => do
      let measT ← `($(mkCIdent ``Logic.toNat) ($(inp.measureExecId) $(vIds[i]!)))
      let rflP ← `(rfl)
      pure <| Syntax.mkApp hbodyId (#[measT] ++ vTerms ++ #[rflP])
    | false, _ => pure <| Syntax.mkApp hbodyId vTerms
  let some hSelfId := (defnAcls.zip defnHypIds).lookup selfAcl
    | throwError "derive_exec% corr: internal — self defn hyp missing"
  let closing ← mkConvDefn wId n (hIds.map (fun i => (i : Term))).toList
    hSelfId hbodyApp
  let introIds := #[envId] ++ aIds ++ vIds ++ hIds
  let proof ← `(by
      have $hbodyId:ident : $hbodyStmt := by $hbodyTac
      intro $[$introIds:ident]*
      exact $closing)
  let allBinders := defnBinders.toArray ++ builtinBinders.toArray
  let thm ← `(theorem $corrId ($wId:ident : $(mkCIdent ``ACL2.World))
      $allBinders* : $stmt := $proof)
  elabCommand thm
  return (defnAcls, builtinAcls)

syntax corrClause := &" corr " ident

/-- THE `userFn` MEASURE CLAUSE (R4 wave 2g). `via "<ACL2-FN>"` names the
    emitted `:MEASURE`'s head function — its registered exec kit supplies
    the measure exec — and `decreasing <thm>` names the REPLAYED decrease
    for the recursion site. Like `measured` itself, the clause is a
    TRANSCRIPTION of the emitted `:MEASURE`, checked at the kit's
    consumers. -/
syntax userMeasureClause := &" via " str &" decreasing " ident

syntax (name := deriveExecCmd)
  (docComment)? "derive_exec% " ident (corrClause)? " for " ident
  &" formals " "[" ident,* "]" &" body " ident
  (&" measured " num (num)? (userMeasureClause)?)? : command

/-- `derive_exec% <execName> [corr <corrName>] for <symConst> formals
    [<symConsts>] body <bodyConst> measured <i>` — generate the M1 exec
    def (+ optionally the stage-1 corr theorem) and register the kit.
    `measured i` is the 0-based index of the measured formal (from the
    emitted `:MEASURE (ACL2-COUNT <formal_i>)`); `measured i j` is the M2
    sum row; `measured i via "<FN>" decreasing <thm>` is the `userFn`
    row. -/
@[command_elab deriveExecCmd] def elabDeriveExec : CommandElab := fun stx => do
    -- raw destructuring (two optional groups defeat the quotation-pattern
    -- lifter): [0] doc? [1] atom [2] exec [3] corrClause? [4] for [5] sym
    -- [6] formals [7] "[" [8] formal idents [9] "]" [10] body [11] bodyC
    -- [12] measured [13] num
    let doc? : Option (TSyntax ``Lean.Parser.Command.docComment) :=
      if stx[0].getNumArgs > 0 then some ⟨stx[0][0]⟩ else none
    let execId : Ident := ⟨stx[2]⟩
    let corrId? : Option Ident :=
      if stx[3].getNumArgs > 0 then some ⟨stx[3][0][1]⟩ else none
    let symId : Ident := ⟨stx[5]⟩
    let formalIds : Array Ident := stx[8].getSepArgs.map (⟨·⟩)
    let bodyId : Ident := ⟨stx[11]⟩
    -- optional measured clause: [12] is a null node wrapping
    -- (atom " measured ") num (num)?
    let measured? : Option (Nat × Option Nat) ← do
      if stx[12].getNumArgs == 0 then pure none
      else
        -- the optional group flattens: [0] atom " measured " [1] num
        -- [2] (num)? [3] (userMeasureClause)?
        let mstx := stx[12]
        let some idxN := mstx[1].isNatLit?
          | throwError "derive_exec%: measured index must be a numeral"
        let idx2? : Option Nat :=
          if mstx[2].getNumArgs > 0 then mstx[2][0].isNatLit? else none
        pure (some (idxN, idx2?))
    -- the userFn clause: [0] " via " [1] str [2] " decreasing " [3] ident
    let user? : Option (String × Ident) ←
      if stx[12].getNumArgs == 0 || stx[12][3].getNumArgs == 0 then
        pure (none : Option (String × Ident))
      else do
        let ustx := stx[12][3][0]
        let some mAcl := ustx[1].isStrLit?
          | throwError "derive_exec%: the measure function name must be a \
              string literal"
        let decId : Ident := ⟨ustx[3]⟩
        pure (some (mAcl, decId))
    let symName ← liftTermElabM <| realizeGlobalConstNoOverloadWithInfo symId
    let bodyName ← liftTermElabM <| realizeGlobalConstNoOverloadWithInfo bodyId
    let formalNames ← formalIds.mapM fun fid =>
      liftTermElabM <| realizeGlobalConstNoOverloadWithInfo fid
    -- evaluate the symbol/body constants (compiled defs in scope)
    let sym ← liftTermElabM <| unsafe evalExpr Symbol
      (mkConst ``ACL2.Symbol) (mkConst symName)
    let body ← liftTermElabM <| unsafe evalExpr SExpr
      (mkConst ``ACL2.SExpr) (mkConst bodyName)
    let formalSyms ← formalNames.mapM fun fn =>
      liftTermElabM <| unsafe evalExpr Symbol
        (mkConst ``ACL2.Symbol) (mkConst fn)
    -- F4b: the clause is a fidelity claim about the emitted :MEASURE —
    -- required exactly when the defun recurses
    let sitesEarly := selfCallSites sym.name body
    let measure : MeasureSpec ← do
      match measured?, sitesEarly.isEmpty with
      | some _, true =>
        throwError "derive_exec%: 'measured' supplied but {sym.name} is \
            non-recursive (no emitted :MEASURE — drop the clause)"
      | none, false =>
        throwError "derive_exec%: {sym.name} recurses but no 'measured' \
            clause was given (transcribe the emitted :MEASURE)"
      | none, true => pure (.m1 0)  -- unused: no sites, no measure
      | some (i, j?), false =>
        match user?, j? with
        | some _, some _ =>
          throwError "derive_exec%: 'measured i j via …' — the userFn row \
              is the SINGLE-measured-formal shape; a two-position sum \
              measure has no user measure function (fail-closed)"
        | some _, none => pure (.mUser i)
        | none, some j => pure (.m2 i j)
        | none, none => pure (.m1 i)
    let idxOk (k : Nat) : CommandElabM Unit := do
      unless k < formalSyms.size do
        throwError "derive_exec%: measured index {k} out of range \
            ({formalSyms.size} formals)"
    match measure with
    | .m1 k => idxOk k
    | .mUser k => idxOk k
    | .m2 k l => do idxOk k; idxOk l
    -- THE USER MEASURE's exec, resolved through the SAME kit registry the
    -- body's callees are resolved through (fail-closed: a measure
    -- function with no registered kit is a hard error naming it)
    let measurePair : Ident × Ident ←
      match user? with
      | none => pure (mkIdent `unusedMeasureExec, mkIdent `unusedDecrease)
      | some (mAcl, decId) => do
        let some mkit := findKit (← getEnv) mAcl
          | throwError "derive_exec%: the measure function {mAcl} has no \
              registered exec kit — the userFn row reads the measure \
              THROUGH its exec, so generate or register that kit first \
              (fail-closed)"
        pure (mkCIdent mkit.execName, decId)
    let measureExecId : Ident := measurePair.1
    let decreaseId : Ident := measurePair.2
    -- binder idents, in formal order
    let binderIds : Array Ident := formalSyms.map fun s =>
      mkIdent (formalBinderName s.name)
    ensureDistinct "formal binder" binderIds
    let formalMap : List (String × Ident) :=
      (formalSyms.zip binderIds).toList.map fun (s, id) => (s.name, id)
    -- measure-class validation of every self-call site, producing the
    -- decreasing_by script per site
    let sites := selfCallSites sym.name body
    match measure with
    | .mUser _ =>
      unless sites.length == 1 do
        throwError "derive_exec%: the userFn measure row's declared shape \
            class is a SINGLE guarded fixpoint recursion site, and \
            {sym.name} has {sites.length} — each site needs its own \
            replayed decrease, so the clause cannot name them \
            (frontier — extend the clause when a witness exists)"
    | _ => pure ()
    let mut scripts : Array (TSyntax ``Lean.Parser.Tactic.tacticSeq) := #[]
    for site in sites do
      unless site.length == formalSyms.size do
        throwError "derive_exec%: self-call arity {site.length} ≠ \
            {formalSyms.size}"
      match measure with
      | .mUser i => do
        -- the userFn row: the measured argument is whatever the body
        -- recurses on (a call, not a destructor chain), and the decrease
        -- is the REPLAYED theorem — never derived here. The one thing
        -- checked is that the site actually MOVES the measured formal.
        if destructorChain site[i]! == some ([], formalSyms[i]!.name) then
          throwError "derive_exec%: the userFn site recurses on the \
              measured formal ITSELF ({formalSyms[i]!.name}) — no \
              decrease is possible (fail-closed)"
        let pf ← `($decreaseId _ (by first
            | assumption
            | exact $(mkCIdent ``guard_false_of_not_true) (by assumption)))
        scripts := scripts.push
          (← `(Lean.Parser.Tactic.tacticSeq| exact $pf))
      | .m1 i => do
        -- M1: the measured argument is a destructor chain over the
        -- measured formal
        let measuredAcl := formalSyms[i]!.name
        let some (chain, v) := destructorChain site[i]!
          | throwError "derive_exec%: measured argument {repr site[i]!} \
              is not a destructor chain (M3 frontier — hand-write this \
              kit)"
        unless v == measuredAcl do
          throwError "derive_exec%: measured argument descends {v}, not \
              the measured formal {measuredAcl} (frontier)"
        scripts := scripts.push (← decreaseScript chain)
      | .m2 i j => do
        -- M2: exactly one measured side descends by a single CDR, the
        -- other is the bare formal
        let lemName ←
          match destructorChain site[i]!, destructorChain site[j]! with
          | some (["CDR"], fi), some ([], fj) => do
            unless fi == formalSyms[i]!.name && fj == formalSyms[j]!.name do
              throwError "derive_exec%: the M2 site descends ({fi}, {fj}) \
                  but the measured formals are ({formalSyms[i]!.name}, \
                  {formalSyms[j]!.name}) — the site's decrease is not the \
                  measured one (fail-closed)"
            pure ``consCount_cdr_sum_lt_left_consp
          | some ([], fi), some (["CDR"], fj) => do
            unless fi == formalSyms[i]!.name && fj == formalSyms[j]!.name do
              throwError "derive_exec%: the M2 site descends ({fi}, {fj}) \
                  but the measured formals are ({formalSyms[i]!.name}, \
                  {formalSyms[j]!.name}) — the site's decrease is not the \
                  measured one (fail-closed)"
            pure ``consCount_cdr_sum_lt_right_consp
          | _, _ =>
            throwError "derive_exec%: M2 site {repr site} is not a \
                single-CDR one-side decrease (frontier — hand-write this \
                kit)"
        let pf ← `($(mkCIdent lemName) (by assumption))
        scripts := scripts.push
          (← `(Lean.Parser.Tactic.tacticSeq| exact $pf))
    let bodyS ← execTerm sym.name execId formalMap body
    let sexprTy : Term := mkCIdent ``ACL2.SExpr
    let binders ← binderIds.mapM fun id =>
      `(bracketedBinderF| ($id:ident : $sexprTy))
    let cmd ← do
      if sites.isEmpty then
        -- non-recursive defun: a plain def, no measure
        `($[$doc?:docComment]? def $execId $binders* : $sexprTy := $bodyS)
      else do
        let measT ← match measure with
          | .m1 i => `($(mkCIdent ``SExpr.consCount) $(binderIds[i]!))
          | .mUser i =>
            `($(mkCIdent ``Logic.toNat) ($measureExecId $(binderIds[i]!)))
          | .m2 i j =>
            `($(mkCIdent ``SExpr.consCount) $(binderIds[i]!)
                + $(mkCIdent ``SExpr.consCount) $(binderIds[j]!))
        `($[$doc?:docComment]? def $execId $binders* : $sexprTy := $bodyS
          termination_by $measT
          decreasing_by all_goals first $[| $scripts]*)
    elabCommand cmd
    let inp : KitInput :=
      { execId := execId, symName := symName, bodyName := bodyName,
        formalNames := formalNames, sym := sym, body := body,
        formalSyms := formalSyms, measure := measure,
        recursive := !sites.isEmpty,
        measureExecId := measureExecId, decreaseId := decreaseId }
    -- corr (optional clause)
    let (corrName, defnAcls, builtinAcls) ←
      match corrId? with
      | some corrId => do
        let (d, b) ← genCorr inp corrId
        let cn ← liftTermElabM <| realizeGlobalConstNoOverloadWithInfo corrId
        pure (cn, d, b)
      | none => pure (Name.anonymous, [], [])
    -- register
    let execName ← liftTermElabM <|
      realizeGlobalConstNoOverloadWithInfo execId
    registerKit
      { aclName := sym.name, execName := execName,
        arity := formalSyms.size, corrName := corrName,
        symC := symName, formalCs := formalNames.toList,
        bodyC := bodyName, defnHyps := defnAcls,
        builtinHyps := builtinAcls }

syntax (name := registerExecKitCmd)
  "register_exec_kit% " str " => " ident &" arity " num : command

/-- Register a HAND-WRITTEN exec kit (M3 measures — msort, qsort, evens'
    callers) so generated callers can reference it. -/
@[command_elab registerExecKitCmd] def elabRegisterExecKit : CommandElab :=
  fun stx => do
    match stx with
    | `(register_exec_kit% $acl:str => $execId:ident arity $n:num) => do
      let execName ← liftTermElabM <|
        realizeGlobalConstNoOverloadWithInfo execId
      registerKit
        { aclName := acl.getString, execName := execName,
          arity := n.getNat }
    | _ => throwUnsupportedSyntax

syntax (name := registerExecCorrCmd)
  "register_exec_corr% " str " => " ident &" for " ident
  &" formals " "[" ident,* "]" &" body " ident : command

/-- ATTACH a HAND-WRITTEN kit's stage-1 CORR metadata (R4 wave 2g) — the
    module header's "corr-side callee use additionally needs the corr
    fields — extend the registration when a generated corr first needs a
    hand callee". First consumer: `BSORT`'s GENERATED corr, whose body
    calls the hand-written `BNEXT`.

    Attach rather than register, exactly like `registerKitEnc`: the exec
    registration stays where the exec is, and the corr metadata is added
    where the corr theorem is in scope. The hypothesis TELESCOPE is
    DERIVED from the body by `canonicalTelescope` — the same derivation
    `genCorr` uses for its own — so a hand corr whose telescope deviates
    from the canonical order fails closed at the CALLER's elaboration
    (an application type mismatch), never silently. Re-attachment is
    refused, so a corr cannot be redirected. -/
@[command_elab registerExecCorrCmd] def elabRegisterExecCorr : CommandElab :=
  fun stx => do
    match stx with
    | `(register_exec_corr% $acl:str => $corrId:ident for $symId:ident
        formals [$formalIds,*] body $bodyId:ident) => do
      let some kit := findKit (← getEnv) acl.getString
        | throwError "register_exec_corr%: no registered exec kit for \
            {acl.getString} (register the exec first)"
      unless kit.corrName == .anonymous do
        throwError "register_exec_corr%: {acl.getString} already has corr \
            {kit.corrName} — re-attachment would silently redirect a \
            caller's corr walk (fail-closed)"
      let corrName ← liftTermElabM <|
        realizeGlobalConstNoOverloadWithInfo corrId
      let symName ← liftTermElabM <|
        realizeGlobalConstNoOverloadWithInfo symId
      let bodyName ← liftTermElabM <|
        realizeGlobalConstNoOverloadWithInfo bodyId
      let formalNames ← formalIds.getElems.mapM fun fid =>
        liftTermElabM <| realizeGlobalConstNoOverloadWithInfo fid
      unless formalNames.size == kit.arity do
        throwError "register_exec_corr%: {acl.getString} has arity \
            {kit.arity} but {formalNames.size} formals were given \
            (fail-closed)"
      let sym ← liftTermElabM <| unsafe evalExpr Symbol
        (mkConst ``ACL2.Symbol) (mkConst symName)
      let body ← liftTermElabM <| unsafe evalExpr SExpr
        (mkConst ``ACL2.SExpr) (mkConst bodyName)
      let (defnAcls, builtinAcls) ← canonicalTelescope sym.name body
      let info : KitInfo :=
        { kit with corrName := corrName, symC := symName,
                   formalCs := formalNames.toList, bodyC := bodyName,
                   defnHyps := defnAcls, builtinHyps := builtinAcls }
      modifyEnv fun env => execKitExt.addEntry env info
    | _ => throwUnsupportedSyntax

end ACL2.ExecGen
