import Soundness.Defs

/-!
# The definitions in `Soundness/Defs.lean` are the captured ones

`soundness/defs/ground-zero-defuns.txt` holds, verbatim, the 16
`(:DEFUN f :FORMALS … :BODY … :SOURCE :GROUND-ZERO)` records the instrumented
ACL2 emitted for `soundness/defs/kestrel-defined.lisp` (`capture.sh` there
regenerates or re-checks it). The checks below read that file with the
project's reader (`Parse.parseAll`, the reader `ProofLog.parse` uses), take
`:FORMALS` and `:BODY` of each record as `ProofLog.parseEvent` does for a
`:DEFUN` event, and compare with `kdef`: same formals, and the body is
`Tm.toSExpr` of the `Tm` written in `Defs.lean`.

These are `#guard`s: build-time tests run by compiled evaluation. They tie
the Lean data to the captured text; they are not part of any theorem.
-/

namespace ACL2.Soundness.Provenance

open ACL2

/-- The captured records. -/
def recordsText : String := include_str "../defs/ground-zero-defuns.txt"

/-- The value after keyword `k` in a property list. -/
def plistGet (k : String) : List SExpr → Option SExpr
  | .atom (.keyword k') :: v :: rest => if k' == k then some v else plistGet k rest
  | _ => none

/-- `(name, formals, body)` of a ground-zero `:DEFUN` record; `none` for
    anything else. -/
def readRecord (s : SExpr) : Option (String × List Symbol × SExpr) :=
  match s.toList? with
  | some (.atom (.keyword "DEFUN") :: .atom (.symbol name) :: fields) =>
    match plistGet "FORMALS" fields, plistGet "BODY" fields, plistGet "SOURCE" fields with
    | some formalsE, some body, some (.atom (.keyword "GROUND-ZERO")) =>
      match formalsE.toList? with
      | some fs =>
        (fs.mapM fun (e : SExpr) => match e with | .atom (.symbol x) => some x | _ => none).map fun formals =>
          (name.name, formals, body)
      | none => none
    | _, _, _ => none
  | _ => none

/-- The records as parsed, or `none` if the file does not parse or a record
    is not a ground-zero `:DEFUN`. -/
def records : Option (List (String × List Symbol × SExpr)) :=
  match Parse.parseAll recordsText with
  | .ok ss => ss.mapM readRecord
  | .error _ => none

/-- Record number `i` is the definition `kdef` gives for the `i`-th name. -/
def recordMatches (r : String × List Symbol × SExpr) (f : String) : Bool :=
  match kdef f with
  | some d => r.1 == f && decide (r.2.1 = d.1.map mkSym) && decide (r.2.2 = d.2.toSExpr)
  | none => false

-- the file parses into exactly the 16 records, in `kNames` order …
#guard (records.map fun rs => rs.map (·.1)) == some kNames
-- … and each is the `kdef` entry (formals and body)
#guard (records.map fun rs => (rs.zip kNames).all fun (r, f) => recordMatches r f) == some true
-- every `kNames` name has a `kdef` entry, and no name is a builtin
#guard kNames.all fun f => (kdef f).isSome && !builtinNames.contains f

end ACL2.Soundness.Provenance
