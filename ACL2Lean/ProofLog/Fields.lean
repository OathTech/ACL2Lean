import ACL2Lean.Syntax

/-! Decode proof-log property lists before any field is read. -/

namespace ACL2.ProofLog

abbrev Fields := List (String × SExpr)

/-- Decode the whole property list before any lookup. A second value for
    a key makes the record ambiguous even if the first value checks out.
    Values can themselves be keywords, e.g. `:SOURCE :LOCAL`. -/
def parseFields (ctx : String) (items : List SExpr) : Except String Fields :=
  let rec go (acc : Fields) : List SExpr → Except String Fields
    | [] => .ok acc.reverse
    | .atom (.keyword k) :: v :: rest =>
      if (acc.lookup k).isSome then .error s!"{ctx}: duplicate :{k}"
      else go ((k, v) :: acc) rest
    | [.atom (.keyword k)] => .error s!"{ctx}: missing value for :{k}"
    | key :: _ => .error s!"{ctx}: expected a keyword, got {repr key}"
  go [] items

def recordFields (ctx : String) (raw : SExpr) : Except String Fields := do
  let some items := raw.toList? | throw s!"{ctx}: expected plist, got {repr raw}"
  parseFields ctx items

/-- Records with a closed vocabulary must account for every field. -/
def checkKeys (ctx : String) (fields : Fields) (known : List String) :
    Except String Unit := do
  for (key, _) in fields do
    unless known.contains key do throw s!"{ctx}: unexpected :{key}"

end ACL2.ProofLog
