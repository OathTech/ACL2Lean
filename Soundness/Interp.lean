import Soundness.Attr
import Soundness.Rules
import ACL2Lean.EvalOpt

/-!
# This project's model as a structure for the Kestrel syntax

`ourStruct sym` interprets every Kestrel function symbol over this project's
value universe `SExpr`:

1. `IF` by `Logic.if_` (in our evaluator `IF` is a special form, not a
   `callBuiltin` entry);
2. otherwise by the evaluator's own primitive table `callBuiltin`
   (`ACL2Lean/EvalOpt.lean`) whenever it answers — so the interpretation of a
   primitive IS the trusted core's, not a restatement of it;
3. otherwise, for the 16 functions the Kestrel logic introduces by a
   DEFINITIONAL axiom and our `callBuiltin` does not carry (`O-P`, `O<`,
   `ACL2-COUNT`, `MEMBER-EQUAL`, …), by the Lean functions in `Ext` below.
   These are NOT part of this project's trusted core: in the pipeline such
   functions are `World` entries evaluated by `evalOpt`. The two are related
   in `Soundness/Agree.lean`: for 15 of the 16, `evalOpt` running ACL2's
   definition converges to the `Ext` value on every argument; for
   `MEMBER-SYMBOL-NAME` it does not converge (no `SYMBOL-NAME` primitive);
4. otherwise — the 6 primitives the Kestrel logic axiomatises and our model
   has no counterpart for at all (`SYMBOL-NAME`, `SYMBOL-PACKAGE-NAME`,
   `INTERN-IN-PACKAGE-OF-SYMBOL`, `PKG-WITNESS`, `PKG-IMPORTS`,
   `BAD-ATOM<=`) and every other symbol — by the parameter `sym`.

Dispatch is by symbol NAME only, the package is ignored: that is what our
evaluator does (docs/BUGS.md BUG-017) and the interpretation mirrors it.
-/

namespace ACL2.Soundness

open ACL2.Logic (lispSym acl2Sym)

/-- The interpretation of the symbols our model has nothing to say about. -/
abbrev SymPrims := KSymbol → List SExpr → SExpr

/-- A Kestrel symbol's name as a Lean `String` (bytes read as code points
    0–255). -/
def kname (s : KSymbol) : String :=
  String.ofList (s.name.map (fun b => Char.ofNat b.toNat))

/-- The symbol `LIST` as our model spells it (`coerce` tests for exactly
    this value). -/
abbrev symListVal : SExpr := .atom (.symbol { name := "LIST" })
/-- The symbol `STRING` as our reader produces it. -/
abbrev symStringVal : SExpr := .atom (.symbol { name := "STRING" })
abbrev intVal (n : Int) : SExpr := .atom (.number (.int n))
/-- The string value with these character codes. -/
abbrev strVal (codes : List UInt8) : SExpr := .atom (.string codes)
/-- The string value an ASCII literal denotes, as the Kestrel library's
    `Term.stringAscii` spells it. -/
abbrev strLit (s : String) : SExpr := strVal (s.toList.map Char.toUInt8)

/-! ## Lean counterparts of the Kestrel logic's DEFINED functions

Each mirrors the right-hand side of the corresponding Kestrel definitional
axiom (`axiomXDef`), with the recursion made structural on `SExpr`. -/
namespace Ext

def characterListp : SExpr → SExpr
  | .cons a b => Logic.if_ (Logic.characterp a) (characterListp b) .nil
  | x => Logic.equal x .nil

def memberSymbolName (sym : SymPrims) (str : SExpr) : SExpr → SExpr
  | .cons a b =>
    Logic.if_ (Logic.equal str (sym (lispSym "SYMBOL-NAME") [a])) (.cons a b)
      (memberSymbolName sym str b)
  | _ => .nil

def makeCharacterList : SExpr → SExpr
  | .cons a b =>
    Logic.if_ (Logic.characterp a) (.cons a (makeCharacterList b))
      (.cons (Logic.codeChar (intVal 0)) (makeCharacterList b))
  | _ => .nil

def oFirstExpt (x : SExpr) : SExpr :=
  Logic.if_ (Logic.atom x) (intVal 0) (Logic.car (Logic.car x))

def oFirstCoeff (x : SExpr) : SExpr :=
  Logic.if_ (Logic.atom x) x (Logic.cdr (Logic.car x))

/-- `O<` when the first argument is finite (an atom). -/
def oLtFin (x y : SExpr) : SExpr :=
  Logic.if_ (Logic.not (Logic.atom y)) (Logic.not (Logic.atom y)) (Logic.lt x y)

def oLt : SExpr → SExpr → SExpr
  | .cons (.cons e c) r, y =>
    Logic.if_ (Logic.atom y) .nil
      (Logic.if_ (Logic.not (Logic.equal e (oFirstExpt y)))
        (oLt e (oFirstExpt y))
        (Logic.if_ (Logic.not (Logic.equal c (oFirstCoeff y)))
          (Logic.lt c (oFirstCoeff y))
          (oLt r (Logic.cdr y))))
  | .cons a r, y =>
    -- `(car x)` is an atom, so `(o-first-expt x)` = `(o-first-coeff x)` = NIL
    Logic.if_ (Logic.atom y) .nil
      (Logic.if_ (Logic.not (Logic.equal .nil (oFirstExpt y)))
        (oLtFin .nil (oFirstExpt y))
        (Logic.if_ (Logic.not (Logic.equal (Logic.cdr a) (oFirstCoeff y)))
          (Logic.lt (Logic.cdr a) (oFirstCoeff y))
          (oLt r (Logic.cdr y))))
  | x, y => oLtFin x y

def oP : SExpr → SExpr
  | .cons (.cons e c) r =>
    Logic.if_ (oP e)
      (Logic.if_ (Logic.not (Logic.equal (intVal 0) e))
        (Logic.if_ (Logic.posp c)
          (Logic.if_ (oP r) (oLt (oFirstExpt r) e) .nil) .nil) .nil) .nil
  | .cons _ _ => .nil
  | x => Logic.natp x

def length (x : SExpr) : SExpr :=
  Logic.if_ (Logic.stringp x) (Logic.len (Logic.coerce x symListVal)) (Logic.len x)

def integerAbs (x : SExpr) : SExpr :=
  Logic.if_ (Logic.integerp x) (Logic.if_ (Logic.lt x (intVal 0)) (Logic.neg x) x)
    (intVal 0)

/-- `ACL2-COUNT` on a rational: the rational branch of its definition. -/
def ratCount (x : SExpr) : SExpr :=
  Logic.if_ (Logic.integerp x) (integerAbs x)
    (Logic.plus (integerAbs (Logic.numerator x)) (Logic.denominator x))

/-- The complex branch recurs on `(realpart x)` and `(imagpart x)`, which are
    rationals; the recursion is spelled with `ratCount` so that it is
    structural (`acl2Count_rational`, `Soundness/Strings.lean`, relates the
    two). -/
def acl2Count : SExpr → SExpr
  | .cons a b => Logic.plus (intVal 1) (Logic.plus (acl2Count a) (acl2Count b))
  | x =>
    Logic.if_ (Logic.rationalp x) (ratCount x)
      (Logic.if_ (Logic.complexRationalp x)
        (Logic.plus (intVal 1)
          (Logic.plus (ratCount (Logic.realpart x)) (ratCount (Logic.imagpart x))))
        (Logic.if_ (Logic.stringp x) (length x) (intVal 0)))

def symbolListp : SExpr → SExpr
  | .cons a b => Logic.if_ (Logic.symbolp a) (symbolListp b) .nil
  | x => Logic.equal x .nil

def memberEqual (x : SExpr) : SExpr → SExpr
  | .cons a b => Logic.if_ (Logic.equal x a) (.cons a b) (memberEqual x b)
  | _ => .nil

def noDuplicatespEqual : SExpr → SExpr
  | .cons a b => Logic.if_ (memberEqual a b) .nil (noDuplicatespEqual b)
  | _ => .t

def badAtom (x : SExpr) : SExpr :=
  Logic.not
    (Logic.or (Logic.consp x) (Logic.or (Logic.acl2Numberp x)
      (Logic.or (Logic.symbolp x) (Logic.or (Logic.characterp x) (Logic.stringp x)))))

end Ext

/-- The table of defined-function counterparts (step 3 of the dispatch). -/
def defFn (sym : SymPrims) (name : String) (args : List SExpr) : Option SExpr :=
  match name, args with
  | "ACL2-COUNT", [a] => some (Ext.acl2Count a)
  | "BAD-ATOM", [a] => some (Ext.badAtom a)
  | "CHARACTER-LISTP", [a] => some (Ext.characterListp a)
  | "INTEGER-ABS", [a] => some (Ext.integerAbs a)
  | "LENGTH", [a] => some (Ext.length a)
  | "MAKE-CHARACTER-LIST", [a] => some (Ext.makeCharacterList a)
  | "MEMBER-EQUAL", [a, b] => some (Ext.memberEqual a b)
  | "MEMBER-SYMBOL-NAME", [a, b] => some (Ext.memberSymbolName sym a b)
  | "NO-DUPLICATESP-EQUAL", [a] => some (Ext.noDuplicatespEqual a)
  | "O-FINP", [a] => some (Logic.atom a)
  | "O-FIRST-COEFF", [a] => some (Ext.oFirstCoeff a)
  | "O-FIRST-EXPT", [a] => some (Ext.oFirstExpt a)
  | "O<", [a, b] => some (Ext.oLt a b)
  | "O-P", [a] => some (Ext.oP a)
  | "O-RST", [a] => some (Logic.cdr a)
  | "SYMBOL-LISTP", [a] => some (Ext.symbolListp a)
  | _, _ => none

/-- The interpretation of Kestrel function symbols in our model. -/
def ourFn (sym : SymPrims) : KSymbol → List SExpr → SExpr := fun f args =>
  if kname f = "IF" then
    match args with
    | [c, a, b] => Logic.if_ c a b
    | _ => sym f args
  else
    match callBuiltin (kname f) args with
    | some v => v
    | none =>
      match defFn sym (kname f) args with
      | some v => v
      | none => sym f args

/-- The four logical constants in our model. `STRING` is the symbol as our
    reader produces it. -/
def ourConst : KConst → SExpr
  | .zero => intVal 0
  | .one => intVal 1
  | .nil => .nil
  | .string => symStringVal

/-- This project's model, as a structure for the Kestrel syntax. -/
def ourStruct (sym : SymPrims) : KStruct SExpr := ⟨ourConst, ourFn sym⟩

@[ksimp] theorem const_zero (sym : SymPrims) : (ourStruct sym).const .zero = intVal 0 := rfl
@[ksimp] theorem const_one (sym : SymPrims) : (ourStruct sym).const .one = intVal 1 := rfl
@[ksimp] theorem const_nil (sym : SymPrims) : (ourStruct sym).const .nil = .nil := rfl
@[ksimp] theorem const_string (sym : SymPrims) :
    (ourStruct sym).const .string = symStringVal := rfl

@[ksimp] theorem fn_IF (sym : SymPrims) (c a b : SExpr) :
    (ourStruct sym).fn (lispSym "IF") [c, a, b] = Logic.if_ c a b := rfl

@[ksimp] theorem fn_ACL2_NUMBERP (sym : SymPrims) (a : SExpr) :
    (ourStruct sym).fn (acl2Sym "ACL2-NUMBERP") [a] = Logic.acl2Numberp a := rfl

@[ksimp] theorem fn_ATOM (sym : SymPrims) (a : SExpr) :
    (ourStruct sym).fn (lispSym "ATOM") [a] = Logic.atom a := rfl

@[ksimp] theorem fn_BINARY_Plus (sym : SymPrims) (a b : SExpr) :
    (ourStruct sym).fn (acl2Sym "BINARY-+") [a, b] = Logic.plus a b := rfl

@[ksimp] theorem fn_BINARY_Times (sym : SymPrims) (a b : SExpr) :
    (ourStruct sym).fn (acl2Sym "BINARY-*") [a, b] = Logic.times a b := rfl

@[ksimp] theorem fn_BOOLEANP (sym : SymPrims) (a : SExpr) :
    (ourStruct sym).fn (acl2Sym "BOOLEANP") [a] = Logic.booleanp a := rfl

@[ksimp] theorem fn_CAR (sym : SymPrims) (a : SExpr) :
    (ourStruct sym).fn (lispSym "CAR") [a] = Logic.car a := rfl

@[ksimp] theorem fn_CDR (sym : SymPrims) (a : SExpr) :
    (ourStruct sym).fn (lispSym "CDR") [a] = Logic.cdr a := rfl

@[ksimp] theorem fn_CHARACTERP (sym : SymPrims) (a : SExpr) :
    (ourStruct sym).fn (lispSym "CHARACTERP") [a] = Logic.characterp a := rfl

@[ksimp] theorem fn_CHAR_CODE (sym : SymPrims) (a : SExpr) :
    (ourStruct sym).fn (lispSym "CHAR-CODE") [a] = Logic.charCode a := rfl

@[ksimp] theorem fn_CODE_CHAR (sym : SymPrims) (a : SExpr) :
    (ourStruct sym).fn (acl2Sym "CODE-CHAR") [a] = Logic.codeChar a := rfl

@[ksimp] theorem fn_COERCE (sym : SymPrims) (a b : SExpr) :
    (ourStruct sym).fn (acl2Sym "COERCE") [a, b] = Logic.coerce a b := rfl

@[ksimp] theorem fn_COMPLEX_RATIONALP (sym : SymPrims) (a : SExpr) :
    (ourStruct sym).fn (acl2Sym "COMPLEX-RATIONALP") [a] = Logic.complexRationalp a := rfl

@[ksimp] theorem fn_CONS (sym : SymPrims) (a b : SExpr) :
    (ourStruct sym).fn (lispSym "CONS") [a, b] = SExpr.cons a b := rfl

@[ksimp] theorem fn_CONSP (sym : SymPrims) (a : SExpr) :
    (ourStruct sym).fn (lispSym "CONSP") [a] = Logic.consp a := rfl

@[ksimp] theorem fn_DENOMINATOR (sym : SymPrims) (a : SExpr) :
    (ourStruct sym).fn (lispSym "DENOMINATOR") [a] = Logic.denominator a := rfl

@[ksimp] theorem fn_EQUAL (sym : SymPrims) (a b : SExpr) :
    (ourStruct sym).fn (lispSym "EQUAL") [a, b] = Logic.equal a b := rfl

@[ksimp] theorem fn_FIX (sym : SymPrims) (a : SExpr) :
    (ourStruct sym).fn (acl2Sym "FIX") [a] = Logic.fix a := rfl

@[ksimp] theorem fn_IFF (sym : SymPrims) (a b : SExpr) :
    (ourStruct sym).fn (acl2Sym "IFF") [a, b] = Logic.iff a b := rfl

@[ksimp] theorem fn_IMAGPART (sym : SymPrims) (a : SExpr) :
    (ourStruct sym).fn (lispSym "IMAGPART") [a] = Logic.imagpart a := rfl

@[ksimp] theorem fn_IMPLIES (sym : SymPrims) (a b : SExpr) :
    (ourStruct sym).fn (acl2Sym "IMPLIES") [a, b] = Logic.implies a b := rfl

@[ksimp] theorem fn_INTEGERP (sym : SymPrims) (a : SExpr) :
    (ourStruct sym).fn (lispSym "INTEGERP") [a] = Logic.integerp a := rfl

@[ksimp] theorem fn_LEN (sym : SymPrims) (a : SExpr) :
    (ourStruct sym).fn (acl2Sym "LEN") [a] = Logic.len a := rfl

@[ksimp] theorem fn_Lt (sym : SymPrims) (a b : SExpr) :
    (ourStruct sym).fn (lispSym "<") [a, b] = Logic.lt a b := rfl

@[ksimp] theorem fn_NATP (sym : SymPrims) (a : SExpr) :
    (ourStruct sym).fn (acl2Sym "NATP") [a] = Logic.natp a := rfl

@[ksimp] theorem fn_NOT (sym : SymPrims) (a : SExpr) :
    (ourStruct sym).fn (lispSym "NOT") [a] = Logic.not a := rfl

@[ksimp] theorem fn_NUMERATOR (sym : SymPrims) (a : SExpr) :
    (ourStruct sym).fn (lispSym "NUMERATOR") [a] = Logic.numerator a := rfl

@[ksimp] theorem fn_POSP (sym : SymPrims) (a : SExpr) :
    (ourStruct sym).fn (acl2Sym "POSP") [a] = Logic.posp a := rfl

@[ksimp] theorem fn_RATIONALP (sym : SymPrims) (a : SExpr) :
    (ourStruct sym).fn (lispSym "RATIONALP") [a] = Logic.rationalp a := rfl

@[ksimp] theorem fn_REALPART (sym : SymPrims) (a : SExpr) :
    (ourStruct sym).fn (lispSym "REALPART") [a] = Logic.realpart a := rfl

@[ksimp] theorem fn_STRINGP (sym : SymPrims) (a : SExpr) :
    (ourStruct sym).fn (lispSym "STRINGP") [a] = Logic.stringp a := rfl

@[ksimp] theorem fn_SYMBOLP (sym : SymPrims) (a : SExpr) :
    (ourStruct sym).fn (lispSym "SYMBOLP") [a] = Logic.symbolp a := rfl

@[ksimp] theorem fn_UNARYMinus (sym : SymPrims) (a : SExpr) :
    (ourStruct sym).fn (acl2Sym "UNARY--") [a] = Logic.neg a := rfl

@[ksimp] theorem fn_UNARYSlash (sym : SymPrims) (a : SExpr) :
    (ourStruct sym).fn (acl2Sym "UNARY-/") [a] = Logic.reciprocal a := rfl

@[ksimp] theorem fn_ACL2_COUNT (sym : SymPrims) (a : SExpr) :
    (ourStruct sym).fn (acl2Sym "ACL2-COUNT") [a] = Ext.acl2Count a := rfl

@[ksimp] theorem fn_BAD_ATOM (sym : SymPrims) (a : SExpr) :
    (ourStruct sym).fn (acl2Sym "BAD-ATOM") [a] = Ext.badAtom a := rfl

@[ksimp] theorem fn_CHARACTER_LISTP (sym : SymPrims) (a : SExpr) :
    (ourStruct sym).fn (acl2Sym "CHARACTER-LISTP") [a] = Ext.characterListp a := rfl

@[ksimp] theorem fn_INTEGER_ABS (sym : SymPrims) (a : SExpr) :
    (ourStruct sym).fn (acl2Sym "INTEGER-ABS") [a] = Ext.integerAbs a := rfl

@[ksimp] theorem fn_LENGTH (sym : SymPrims) (a : SExpr) :
    (ourStruct sym).fn (lispSym "LENGTH") [a] = Ext.length a := rfl

@[ksimp] theorem fn_MAKE_CHARACTER_LIST (sym : SymPrims) (a : SExpr) :
    (ourStruct sym).fn (acl2Sym "MAKE-CHARACTER-LIST") [a] = Ext.makeCharacterList a := rfl

@[ksimp] theorem fn_MEMBER_EQUAL (sym : SymPrims) (a b : SExpr) :
    (ourStruct sym).fn (acl2Sym "MEMBER-EQUAL") [a, b] = Ext.memberEqual a b := rfl

@[ksimp] theorem fn_MEMBER_SYMBOL_NAME (sym : SymPrims) (a b : SExpr) :
    (ourStruct sym).fn (acl2Sym "MEMBER-SYMBOL-NAME") [a, b] = Ext.memberSymbolName sym a b := rfl

@[ksimp] theorem fn_NO_DUPLICATESP_EQUAL (sym : SymPrims) (a : SExpr) :
    (ourStruct sym).fn (acl2Sym "NO-DUPLICATESP-EQUAL") [a] = Ext.noDuplicatespEqual a := rfl

@[ksimp] theorem fn_O_FINP (sym : SymPrims) (a : SExpr) :
    (ourStruct sym).fn (acl2Sym "O-FINP") [a] = Logic.atom a := rfl

@[ksimp] theorem fn_O_FIRST_COEFF (sym : SymPrims) (a : SExpr) :
    (ourStruct sym).fn (acl2Sym "O-FIRST-COEFF") [a] = Ext.oFirstCoeff a := rfl

@[ksimp] theorem fn_O_FIRST_EXPT (sym : SymPrims) (a : SExpr) :
    (ourStruct sym).fn (acl2Sym "O-FIRST-EXPT") [a] = Ext.oFirstExpt a := rfl

@[ksimp] theorem fn_OLt (sym : SymPrims) (a b : SExpr) :
    (ourStruct sym).fn (acl2Sym "O<") [a, b] = Ext.oLt a b := rfl

@[ksimp] theorem fn_O_P (sym : SymPrims) (a : SExpr) :
    (ourStruct sym).fn (acl2Sym "O-P") [a] = Ext.oP a := rfl

@[ksimp] theorem fn_O_RST (sym : SymPrims) (a : SExpr) :
    (ourStruct sym).fn (acl2Sym "O-RST") [a] = Logic.cdr a := rfl

@[ksimp] theorem fn_SYMBOL_LISTP (sym : SymPrims) (a : SExpr) :
    (ourStruct sym).fn (acl2Sym "SYMBOL-LISTP") [a] = Ext.symbolListp a := rfl

@[ksimp] theorem fn_COMPLEX (sym : SymPrims) (a b : SExpr) :
    (ourStruct sym).fn (lispSym "COMPLEX") [a, b] = Logic.complex a b := rfl

@[ksimp] theorem fn_INTERN_IN_PACKAGE_OF_SYMBOL (sym : SymPrims) (a b : SExpr) :
    (ourStruct sym).fn (acl2Sym "INTERN-IN-PACKAGE-OF-SYMBOL") [a, b] = sym (acl2Sym "INTERN-IN-PACKAGE-OF-SYMBOL") [a, b] := rfl

@[ksimp] theorem fn_PKG_IMPORTS (sym : SymPrims) (a : SExpr) :
    (ourStruct sym).fn (acl2Sym "PKG-IMPORTS") [a] = sym (acl2Sym "PKG-IMPORTS") [a] := rfl

@[ksimp] theorem fn_PKG_WITNESS (sym : SymPrims) (a : SExpr) :
    (ourStruct sym).fn (acl2Sym "PKG-WITNESS") [a] = sym (acl2Sym "PKG-WITNESS") [a] := rfl

@[ksimp] theorem fn_SYMBOL_NAME (sym : SymPrims) (a : SExpr) :
    (ourStruct sym).fn (lispSym "SYMBOL-NAME") [a] = sym (lispSym "SYMBOL-NAME") [a] := rfl

@[ksimp] theorem fn_SYMBOL_PACKAGE_NAME (sym : SymPrims) (a : SExpr) :
    (ourStruct sym).fn (acl2Sym "SYMBOL-PACKAGE-NAME") [a] = sym (acl2Sym "SYMBOL-PACKAGE-NAME") [a] := rfl

@[ksimp] theorem fn_BAD_ATOMLeq (sym : SymPrims) (a b : SExpr) :
    (ourStruct sym).fn (acl2Sym "BAD-ATOM<=") [a, b] = sym (acl2Sym "BAD-ATOM<=") [a, b] := rfl

end ACL2.Soundness
