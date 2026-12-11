/-
  WORLD-TRANSPORT failures are visible (2026-12-11; owner ruling: refuse,
  never a silent fallback).

  `Runner.buildPairTransport` builds the per-(consumer, dep) constant that
  carries a dep book's replayed statements to the consumer's world. It was
  `tryBuildPairTransport`, returning `none` for every failure behind a
  `catch _`; the caller then re-replayed the dep's trees with nothing to
  show for it, and one such hidden failure made books replay 3-5x slower.
  Its precondition is that the dep world is included in the consumer's
  (the callers check that, and report a world that is not); under it no
  failure is legitimate, so each one throws.

  The tests call it on small worlds defined here.
-/
import ACL2Lean.Replay.Runner

open ACL2 ACL2.Replay Lean Lean.Elab Lean.Meta

namespace ACL2.Tests.TransportRefusals

private def X : Symbol := { name := "X" }
private def xBody : SExpr := .atom (.symbol X)

/-- A dep world with one function … -/
def depW : World := { defs := ({} : DefMap).insert { name := "MY-F" } ([X], xBody) }
/-- … a consumer world that extends it … -/
def consW : World := { defs := depW.defs.insert { name := "MY-G" } ([X], xBody) }
/-- … one that extends it with a function named as a BUILTIN (no world
    built from a log has one) … -/
def carW : World := { defs := depW.defs.insert { name := "CAR" } ([X], xBody) }
/-- … and one that does not include it (`MY-F` has another body). -/
def otherW : World := { defs := ({} : DefMap).insert { name := "MY-F" } ([X], .nil) }

/-- Does `act` throw, with `needle` in the message? -/
private def throwsWith (act : TermElabM Unit) (needle : String) : TermElabM Bool := do
  try
    act
    pure false
  catch e =>
    -- the formatter wraps long messages: compare modulo whitespace
    let words (t : String) : List String :=
      (t.split fun c => c.isWhitespace).toList.map (·.toString) |>.filter (· ≠ "")
    let msg := " ".intercalate (words (← e.toMessageData.toString))
    pure ((msg.splitOn (" ".intercalate (words needle))).length > 1)

#eval show TermElabM Unit from do
  let depE := mkConst ``depW
  -- the consumer defines a builtin: was `none`
  unless ← throwsWith
      (discard <| Runner.buildPairTransport "tcar" "tdep" depW carW depE (mkConst ``carW))
      "defines CAR, an evaluator builtin" do
    throwError "buildPairTransport did not refuse a consumer world defining CAR"
  -- the dep world is not included: was `none`
  unless ← throwsWith
      (discard <| Runner.buildPairTransport "tother" "tdep" depW otherW depE (mkConst ``otherW))
      "the dep world is not included" do
    throwError "buildPairTransport did not refuse a world that does not include the dep's"
  -- the world EXPRESSIONS do not denote the checked values (here: swapped),
  -- so the kernel-side proof fails after the compiled checks passed: was
  -- `none` through the `catch _`
  unless ← throwsWith
      (discard <| Runner.buildPairTransport "tswap" "tdep" depW consW (mkConst ``consW) depE)
      "failed although both side conditions hold" do
    throwError "buildPairTransport did not report a failed pair-constant proof"
  -- control: an honest pair builds, and is reused by name
  let n1 ← Runner.buildPairTransport "tcons" "tdep" depW consW depE (mkConst ``consW)
  let n2 ← Runner.buildPairTransport "tcons" "tdep" depW consW depE (mkConst ``consW)
  unless n1 == n2 && (← getEnv).contains n1 do
    throwError "buildPairTransport: the pair constant was not built or not reused"

end ACL2.Tests.TransportRefusals
