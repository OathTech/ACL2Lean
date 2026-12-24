import ACL2Lean.ProofLog.Fields
import ACL2Lean.ProofLogTypes
import ACL2Lean.EvalOpt

/-! The recorded lemma instances of a `:use` hint. Parsing and replay use
the same binding checks, including for functional instances. -/

namespace ACL2.ProofLog

/-- The lambda case of a translated functional substitution. Use the
    evaluator's check for distinct, legal formals. -/
def instanceLambda (term : SExpr) : Except String (List Symbol × SExpr) := do
  let .cons (.atom (.symbol lam)) (.cons fs (.cons body .nil)) := term
    | throw s!"USE-HINT: expected a lambda, got {repr term}"
  unless lam.isNamed "LAMBDA" do throw s!"USE-HINT: expected LAMBDA, got {repr lam}"
  let some formals := lamFormals? fs
    | throw s!"USE-HINT: invalid :FUNCTIONAL-INSTANCE lambda formals {repr fs}"
  return (formals, body)

/-- Decode the doublets emitted by `translate-lmi`. Both kinds of
    substitution have distinct keys. Only plain instances bind variables
    (`translate-substitution` and `translate-functional-substitution` in
    history-management.lisp). Keep their order and translated terms intact.
    A function name is a legal alternative to a lambda in the record,
    though replay currently requires a lambda. -/
def instanceBindings (raw : SExpr) (functional : Bool := false) :
    Except String (List (Symbol × SExpr)) := do
  let kind := if functional then "FUNCTIONAL-INSTANCE" else "INSTANCE"
  let some pairs := raw.toList?
    | throw s!"USE-HINT: malformed :{kind} substitution {repr raw}"
  let mut subst : List (Symbol × SExpr) := []
  for pair in pairs do
    let .cons (.atom (.symbol v)) (.cons term .nil) := pair
      | throw s!"USE-HINT: malformed :{kind} binding {repr pair}"
    if (subst.lookup v).isSome then throw s!"USE-HINT: :{kind} binds {v.name} twice"
    if functional then
      unless term matches .atom (.symbol _) do
        let _ ← instanceLambda term
    else
      unless legalVariable v do throw s!"USE-HINT: :{kind} cannot bind {v.name}"
    subst := (v, term) :: subst
  return subst.reverse

/-- ACL2 translates nested instances recursively. Preserve the inner lemma
    designator verbatim for the replay arm that checks support for it. -/
private def checkInstanceBindings (lmi : SExpr) : Except String Unit := do
  if let .cons (.atom (.keyword kind)) args := lmi then
    if kind == "INSTANCE" || kind == "FUNCTIONAL-INSTANCE" then
      let .cons inner raw := args | throw s!"USE-HINT: missing lemma in :{kind}"
      let _ ← instanceBindings raw (functional := kind == "FUNCTIONAL-INSTANCE")
      checkInstanceBindings inner

/-- Match the payload emitted by `apply-top-hints-clause` in prove.lisp.
    `:LMI-TYPED-DISPLAY` is for people reading the log. Only the translated
    list participates in the positional pairing with `:HYPS`. -/
def parseUseHint (fields : Fields) : Except String TraceEvent := do
  if (fields.lookup "LMI-LST").isSome then
    throw "USE-HINT: :LMI-LST (lemma instances as typed) predates :LMI-TRANSLATED. Recapture the log"
  let requiredList (key : String) : Except String (List SExpr) := do
    let some value := fields.lookup key | throw s!"USE-HINT: missing :{key}"
    let some items := value.toList? | throw s!"USE-HINT: :{key} not a list: {repr value}"
    return items
  let lmis ← requiredList "LMI-TRANSLATED"
  checkKeys "USE-HINT" fields ["ORIGIN", "EQUIV", "HYPS", "LMI-TRANSLATED",
    "LMI-TYPED-DISPLAY", "CONSTRAINT-CL", "APPLICATION-CLAUSES"]
  for (key, expected) in [("ORIGIN", "USE-HINT/PAYLOAD"), ("EQUIV", "EQUAL")] do
    let some (.atom (.symbol s)) := fields.lookup key
      | throw s!"USE-HINT: expected :{key} {expected}"
    unless s.isNamed expected do throw s!"USE-HINT: expected :{key} {expected}"
  let hyps ← requiredList "HYPS"
  unless lmis.length == hyps.length do
    throw s!"USE-HINT: {lmis.length} :LMI-TRANSLATED entries for {hyps.length} :HYPS"
  lmis.forM checkInstanceBindings
  let ccl ← requiredList "CONSTRAINT-CL"
  let appC ← (← requiredList "APPLICATION-CLAUSES").mapM fun c => do
    let some lits := c.toList? | throw s!"USE-HINT: application clause not a list: {repr c}"
    return lits
  return .useHint hyps ccl appC lmis

end ACL2.ProofLog
