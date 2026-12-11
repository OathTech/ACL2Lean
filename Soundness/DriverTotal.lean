import ACL2Lean.Imported.Waypoints.Macro
import Soundness.WorldTotal

/-!
# The replay driver's totality proofs, as terms

`world_total%` hands out the totality proof the replay driver builds for a
function of a development. Nothing here proves totality: the proof is the
driver's (`buildTotalEnv`, `ACL2Lean/Replay/Driver/Provers.lean`), built
from the proof log's admission data exactly as for a theorem replay. Its
statement is the driver's (`mkTotalityHypType`); `total_of_driver1` …
`total_of_driver3` (`Soundness/WorldTotal.lean`) turn it into `Total`.

The driver is not changed; this calls its public functions with the
configuration `instantiate_parametric%` uses.
-/

namespace ACL2.Soundness

open ACL2 ACL2.Replay ACL2.Replay.Driver Lean Lean.Meta Lean.Elab

/-- `world_total% dev world "FN"`: the replay driver's totality proof for
    the function `FN` of the development `dev`, over its derived world
    constant `world`. The proof is the one `buildTotalEnv` assembles from
    the log's admission data for a theorem replay (the `total:FN`
    hypothesis discharge), with the configuration `instantiate_parametric%`
    uses; this elaborator only hands it out. Fails if the driver has no
    totality proof for `FN`. -/
elab "world_total% " devId:ident worldId:ident fn:str : term => do
  let devName ← Lean.resolveGlobalConstNoOverload devId
  let worldName ← Lean.resolveGlobalConstNoOverload worldId
  let dev ← unsafe Driver.evalDevelopmentConst devName
  Driver.registerWorldConst (mkConst worldName) dev.toWorld
  Meta.withLocalDeclD `env (mkConst ``Env) fun envV => do
    let ch := ACL2.Replay.Runner.bookChannels dev
    let cfg := ACL2.Replay.Runner.mkBookConfig dev dev.toWorld (mkConst worldName) envV
    let totalEnv ← buildTotalEnv cfg dev.justifications (tpCors := ch.tps)
    match totalEnv.find? (fun (n, _, _) => n == fn.getString) with
    | some (_, _, pf) =>
      let pf ← instantiateMVars pf
      if pf.hasFVar then
        throwError "world_total%: the totality proof for {fn.getString} is not closed"
      pure pf
    | none => throwError "world_total%: the driver has no totality proof for {fn.getString}"

end ACL2.Soundness
