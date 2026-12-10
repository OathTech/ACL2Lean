import Soundness.Defs
import ACL2Lean.ClauseTree

/-!
# The definitions in `Soundness/Defs.lean` are the captured ones

`soundness/defs/ground-zero-defuns.txt` holds, verbatim, the proof-log marker
line and the 16 `(:DEFUN f :FORMALS … :BODY … :SOURCE :GROUND-ZERO)` records
the instrumented ACL2 emitted for `soundness/defs/kestrel-defined.lisp`
(`capture.sh` there regenerates or re-checks it). The checks below run the
PIPELINE'S OWN CODE on that text — `ProofLog.parse`, then
`ClauseTree.buildDevelopment`, then `Development.toWorld`
(`ACL2Lean/ProofLog.lean`, `ACL2Lean/ClauseTree.lean`, compiled into this
workspace unmodified) — and compare the resulting world with `kestrelWorld`:
the same 16 entries, each with the formals and body `kdef` gives.

These are `#guard`s: build-time tests run by compiled evaluation. They tie
the Lean data to the captured text; they are not part of any theorem. Lake
does not track `include_str` files: after changing the records file, touch
this file's contents or delete its build output to re-run them.
-/

namespace ACL2.Soundness.Provenance

open ACL2

/-- The captured records (a minimal proof log). -/
def recordsText : String := include_str "../defs/ground-zero-defuns.txt"

/-- The world the pipeline builds from the captured records. -/
def pipelineWorld : Except String World := do
  let log ← ProofLog.parse recordsText
  let dev ← ClauseTree.buildDevelopment log
  pure dev.toWorld

/-- The pipeline's world has exactly the entries of `kestrelWorld`: 16 of
    them, and for each of the 16 names the same (formals, body). -/
def pipelineWorldMatches : Bool :=
  match pipelineWorld with
  | .ok w =>
    w.defs.size == 16 && kestrelWorld.defs.size == 16 &&
      kNames.all fun f =>
        (w.defs.get? (mkSym f)).isSome &&
          decide (w.defs.get? (mkSym f) = kestrelWorld.defs.get? (mkSym f))
  | .error _ => false

#guard pipelineWorldMatches
-- every `kNames` name has a `kdef` entry, and none is listed as a builtin
#guard kNames.all fun f => (kdef f).isSome && !builtinNames.contains f

end ACL2.Soundness.Provenance
