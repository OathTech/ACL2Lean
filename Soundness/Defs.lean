import Soundness.Conv

/-!
# ACL2's own definitions of the 16 Kestrel-defined functions

The Kestrel logic introduces 16 functions by definitional axioms that this
project's evaluator does not carry in `callBuiltin`. In the pipeline they are
`World` entries: ACL2's defuns, taken from the ground-zero snapshot records
`(:DEFUN f :FORMALS … :BODY … :SOURCE :GROUND-ZERO)` of a proof log and
entered by `Development.toWorld` (`ACL2Lean/ClauseTree.lean`) as
`defs.insert { name := f } (formals, body)`.

`kdef` below is those 16 definitions, transcribed from the records in
`Soundness/defs/ground-zero-defuns.txt` (captured from the instrumented ACL2
by `Soundness/defs/capture.sh`; provenance in `ground-zero-defuns.meta`).
`Soundness/DefsProvenance.lean` checks, at build time, that every entry here
is exactly what the project's reader makes of the corresponding record. The
bodies are ACL2's NORMALIZED bodies (`(body fn t wrld)`): macros expanded,
constants quoted, `IF` tests oriented by ACL2. How each differs from the
Kestrel defining axiom is tabulated in `Soundness/README.md`.
-/

namespace ACL2.Soundness

/-! The five variables of the captured bodies are legal variables: what
`evT` and `evalOpt` ask before reading one from the environment. -/
@[simp] theorem legalVariable_X : legalVariable { name := "X" } = true := by decide
@[simp] theorem legalVariable_Y : legalVariable { name := "Y" } = true := by decide
@[simp] theorem legalVariable_L : legalVariable { name := "L" } = true := by decide
@[simp] theorem legalVariable_LST : legalVariable { name := "LST" } = true := by decide
@[simp] theorem legalVariable_STR : legalVariable { name := "STR" } = true := by decide

namespace Body

private abbrev X : Tm := .var "X"
private abbrev Y : Tm := .var "Y"
private abbrev L : Tm := .var "L"
private abbrev LST : Tm := .var "LST"
private abbrev STR : Tm := .var "STR"
private abbrev qNil : Tm := .quote .nil
private abbrev qT : Tm := .quote SExpr.t
private abbrev q0 : Tm := .quote (.atom (.number (.int 0)))
private abbrev q1 : Tm := .quote (.atom (.number (.int 1)))
private abbrev c1 (f : String) (a : Tm) : Tm := .call f [a]
private abbrev c2 (f : String) (a b : Tm) : Tm := .call f [a, b]

/-- `(IF (CONSP X) 'NIL 'T)` -/
def oFinp : Tm := .ite (c1 "CONSP" X) qNil qT

/-- `(IF (O-FINP X) '0 (CAR (CAR X)))` -/
def oFirstExpt : Tm := .ite (c1 "O-FINP" X) q0 (c1 "CAR" (c1 "CAR" X))

/-- `(IF (O-FINP X) X (CDR (CAR X)))` -/
def oFirstCoeff : Tm := .ite (c1 "O-FINP" X) X (c1 "CDR" (c1 "CAR" X))

/-- `(CDR X)` -/
def oRst : Tm := c1 "CDR" X

/-- `(IF (O-FINP X) (IF (O-FINP Y) (< X Y) 'T) (IF (O-FINP Y) 'NIL
      (IF (EQUAL (O-FIRST-EXPT X) (O-FIRST-EXPT Y))
          (IF (EQUAL (O-FIRST-COEFF X) (O-FIRST-COEFF Y))
              (O< (O-RST X) (O-RST Y))
              (< (O-FIRST-COEFF X) (O-FIRST-COEFF Y)))
          (O< (O-FIRST-EXPT X) (O-FIRST-EXPT Y)))))` -/
def oLt : Tm :=
  .ite (c1 "O-FINP" X)
    (.ite (c1 "O-FINP" Y) (c2 "<" X Y) qT)
    (.ite (c1 "O-FINP" Y) qNil
      (.ite (c2 "EQUAL" (c1 "O-FIRST-EXPT" X) (c1 "O-FIRST-EXPT" Y))
        (.ite (c2 "EQUAL" (c1 "O-FIRST-COEFF" X) (c1 "O-FIRST-COEFF" Y))
          (c2 "O<" (c1 "O-RST" X) (c1 "O-RST" Y))
          (c2 "<" (c1 "O-FIRST-COEFF" X) (c1 "O-FIRST-COEFF" Y)))
        (c2 "O<" (c1 "O-FIRST-EXPT" X) (c1 "O-FIRST-EXPT" Y))))

/-- `(IF (O-FINP X) (NATP X) (IF (CONSP (CAR X))
      (IF (O-P (O-FIRST-EXPT X))
          (IF (EQUAL '0 (O-FIRST-EXPT X)) 'NIL
              (IF (POSP (O-FIRST-COEFF X))
                  (IF (O-P (O-RST X))
                      (O< (O-FIRST-EXPT (O-RST X)) (O-FIRST-EXPT X)) 'NIL)
                  'NIL))
          'NIL)
      'NIL))` -/
def oP : Tm :=
  .ite (c1 "O-FINP" X) (c1 "NATP" X)
    (.ite (c1 "CONSP" (c1 "CAR" X))
      (.ite (c1 "O-P" (c1 "O-FIRST-EXPT" X))
        (.ite (c2 "EQUAL" q0 (c1 "O-FIRST-EXPT" X)) qNil
          (.ite (c1 "POSP" (c1 "O-FIRST-COEFF" X))
            (.ite (c1 "O-P" (c1 "O-RST" X))
              (c2 "O<" (c1 "O-FIRST-EXPT" (c1 "O-RST" X)) (c1 "O-FIRST-EXPT" X)) qNil)
            qNil))
        qNil)
      qNil)

/-- `(IF (INTEGERP X) (IF (< X '0) (UNARY-- X) X) '0)` -/
def integerAbs : Tm :=
  .ite (c1 "INTEGERP" X) (.ite (c2 "<" X q0) (c1 "UNARY--" X) X) q0

/-- `(IF (STRINGP X) (LEN (COERCE X 'LIST)) (LEN X))` -/
def length : Tm :=
  .ite (c1 "STRINGP" X)
    (c1 "LEN" (c2 "COERCE" X (.quote (.atom (.symbol (mkSym "LIST")))))) (c1 "LEN" X)

/-- `(IF (CONSP X) (BINARY-+ '1 (BINARY-+ (ACL2-COUNT (CAR X)) (ACL2-COUNT (CDR X))))
      (IF (RATIONALP X)
          (IF (INTEGERP X) (INTEGER-ABS X)
              (BINARY-+ (INTEGER-ABS (NUMERATOR X)) (DENOMINATOR X)))
          (IF (COMPLEX-RATIONALP X)
              (BINARY-+ '1 (BINARY-+ (ACL2-COUNT (REALPART X)) (ACL2-COUNT (IMAGPART X))))
              (IF (STRINGP X) (LENGTH X) '0))))` -/
def acl2Count : Tm :=
  .ite (c1 "CONSP" X)
    (c2 "BINARY-+" q1 (c2 "BINARY-+" (c1 "ACL2-COUNT" (c1 "CAR" X))
      (c1 "ACL2-COUNT" (c1 "CDR" X))))
    (.ite (c1 "RATIONALP" X)
      (.ite (c1 "INTEGERP" X) (c1 "INTEGER-ABS" X)
        (c2 "BINARY-+" (c1 "INTEGER-ABS" (c1 "NUMERATOR" X)) (c1 "DENOMINATOR" X)))
      (.ite (c1 "COMPLEX-RATIONALP" X)
        (c2 "BINARY-+" q1 (c2 "BINARY-+" (c1 "ACL2-COUNT" (c1 "REALPART" X))
          (c1 "ACL2-COUNT" (c1 "IMAGPART" X))))
        (.ite (c1 "STRINGP" X) (c1 "LENGTH" X) q0)))

/-- `(IF (CONSP LST) (IF (EQUAL X (CAR LST)) LST (MEMBER-EQUAL X (CDR LST))) 'NIL)` -/
def memberEqual : Tm :=
  .ite (c1 "CONSP" LST)
    (.ite (c2 "EQUAL" X (c1 "CAR" LST)) LST (c2 "MEMBER-EQUAL" X (c1 "CDR" LST))) qNil

/-- `(IF (CONSP L) (IF (CHARACTERP (CAR L)) (CHARACTER-LISTP (CDR L)) 'NIL) (EQUAL L 'NIL))` -/
def characterListp : Tm :=
  .ite (c1 "CONSP" L)
    (.ite (c1 "CHARACTERP" (c1 "CAR" L)) (c1 "CHARACTER-LISTP" (c1 "CDR" L)) qNil)
    (c2 "EQUAL" L qNil)

/-- `(IF (CONSP LST) (IF (SYMBOLP (CAR LST)) (SYMBOL-LISTP (CDR LST)) 'NIL) (EQUAL LST 'NIL))` -/
def symbolListp : Tm :=
  .ite (c1 "CONSP" LST)
    (.ite (c1 "SYMBOLP" (c1 "CAR" LST)) (c1 "SYMBOL-LISTP" (c1 "CDR" LST)) qNil)
    (c2 "EQUAL" LST qNil)

/-- `(IF (CONSP L) (IF (MEMBER-EQUAL (CAR L) (CDR L)) 'NIL (NO-DUPLICATESP-EQUAL (CDR L))) 'T)` -/
def noDuplicatespEqual : Tm :=
  .ite (c1 "CONSP" L)
    (.ite (c2 "MEMBER-EQUAL" (c1 "CAR" L) (c1 "CDR" L)) qNil
      (c1 "NO-DUPLICATESP-EQUAL" (c1 "CDR" L)))
    qT

/-- `(IF (CONSP X) 'NIL (IF (ACL2-NUMBERP X) 'NIL (IF (SYMBOLP X) 'NIL
      (IF (CHARACTERP X) 'NIL (IF (STRINGP X) 'NIL 'T)))))` -/
def badAtom : Tm :=
  .ite (c1 "CONSP" X) qNil
    (.ite (c1 "ACL2-NUMBERP" X) qNil
      (.ite (c1 "SYMBOLP" X) qNil
        (.ite (c1 "CHARACTERP" X) qNil (.ite (c1 "STRINGP" X) qNil qT))))

/-- `(IF (CONSP X) (IF (CHARACTERP (CAR X)) (CONS (CAR X) (MAKE-CHARACTER-LIST (CDR X)))
      (CONS '#\<code 0> (MAKE-CHARACTER-LIST (CDR X)))) 'NIL)` — ACL2 has folded
    `(code-char 0)` to the character constant. -/
def makeCharacterList : Tm :=
  .ite (c1 "CONSP" X)
    (.ite (c1 "CHARACTERP" (c1 "CAR" X))
      (c2 "CONS" (c1 "CAR" X) (c1 "MAKE-CHARACTER-LIST" (c1 "CDR" X)))
      (c2 "CONS" (.quote (.atom (.char 0))) (c1 "MAKE-CHARACTER-LIST" (c1 "CDR" X))))
    qNil

/-- `(IF (CONSP L) (IF (EQUAL STR (SYMBOL-NAME (CAR L))) L
      (MEMBER-SYMBOL-NAME STR (CDR L))) 'NIL)` -/
def memberSymbolName : Tm :=
  .ite (c1 "CONSP" L)
    (.ite (c2 "EQUAL" STR (c1 "SYMBOL-NAME" (c1 "CAR" L))) L
      (c2 "MEMBER-SYMBOL-NAME" STR (c1 "CDR" L)))
    qNil

end Body

/-- ACL2's definition (formals, normalized body) of each of the 16 functions,
    by name. -/
def kdef (f : String) : Option (List String × Tm) :=
  if f = "ACL2-COUNT" then some (["X"], Body.acl2Count)
  else if f = "BAD-ATOM" then some (["X"], Body.badAtom)
  else if f = "CHARACTER-LISTP" then some (["L"], Body.characterListp)
  else if f = "INTEGER-ABS" then some (["X"], Body.integerAbs)
  else if f = "LENGTH" then some (["X"], Body.length)
  else if f = "MAKE-CHARACTER-LIST" then some (["X"], Body.makeCharacterList)
  else if f = "MEMBER-EQUAL" then some (["X", "LST"], Body.memberEqual)
  else if f = "MEMBER-SYMBOL-NAME" then some (["STR", "L"], Body.memberSymbolName)
  else if f = "NO-DUPLICATESP-EQUAL" then some (["L"], Body.noDuplicatespEqual)
  else if f = "O-FINP" then some (["X"], Body.oFinp)
  else if f = "O-FIRST-COEFF" then some (["X"], Body.oFirstCoeff)
  else if f = "O-FIRST-EXPT" then some (["X"], Body.oFirstExpt)
  else if f = "O<" then some (["X", "Y"], Body.oLt)
  else if f = "O-P" then some (["X"], Body.oP)
  else if f = "O-RST" then some (["X"], Body.oRst)
  else if f = "SYMBOL-LISTP" then some (["LST"], Body.symbolListp)
  else none

/-- The 16 names, in the order of `Soundness/defs/ground-zero-defuns.txt`. -/
def kNames : List String :=
  ["ACL2-COUNT", "BAD-ATOM", "CHARACTER-LISTP", "INTEGER-ABS", "LENGTH",
   "MAKE-CHARACTER-LIST", "MEMBER-EQUAL", "MEMBER-SYMBOL-NAME", "NO-DUPLICATESP-EQUAL",
   "O-FINP", "O-FIRST-COEFF", "O-FIRST-EXPT", "O<", "O-P", "O-RST", "SYMBOL-LISTP"]

/-- The world entry `Development.toWorld` makes of a definition. -/
def kEntry (f : String) (d : List String × Tm) : Symbol × (List Symbol × SExpr) :=
  (mkSym f, (d.1.map mkSym, d.2.toSExpr))

/-- The world holding exactly ACL2's definitions of the 16 functions. -/
def kestrelWorld : World :=
  World.ofDefs ⟨kNames.filterMap fun f => (kdef f).map (kEntry f)⟩

/-- What the theorems below need of a world: it holds ACL2's definitions of
    the 16 functions, and defines nothing under a name the evaluator has a
    builtin for (a name `callBuiltin` answers at some arity). The second is
    the pipeline's own invariant: `Development.toWorld` drops a snapshot
    defun whose name is in `builtinNames`, the list of `callBuiltin`'s arms.
    It is what makes the evaluator's dispatch order (world first, then
    `callBuiltin`, by name) agree with `ourFn`'s (`callBuiltin` first). A
    world may define further functions. -/
class HasKestrelDefs (w : World) : Prop where
  defs : ∀ f d, kdef f = some d → w.defs.get? (mkSym f) = some ((kEntry f d).2)
  noShadow : ∀ f vs v, callBuiltin f vs = some v → w.defs.get? (mkSym f) = none

end ACL2.Soundness
