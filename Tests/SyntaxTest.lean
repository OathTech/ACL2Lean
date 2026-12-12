import ACL2Lean.EntryTerm

open ACL2

private def sym (n : String) : SExpr := .atom (.symbol { name := n })
private def int (n : Int) : SExpr := .atom (.number (.int n))

-- === SExpr.ofList / toList? ===

#guard SExpr.ofList [] = SExpr.nil
#guard SExpr.ofList [int 1, int 2] = SExpr.cons (int 1) (SExpr.cons (int 2) .nil)

#guard SExpr.nil.toList? = some []
#guard (SExpr.ofList [int 1, int 2]).toList? = some [int 1, int 2]
-- Improper list (dotted pair) → none
#guard (SExpr.cons (int 1) (int 2)).toList? = none
-- Atom → none
#guard (int 5).toList? = none

-- === headSymbol? ===

#guard (SExpr.ofList [sym "foo", int 1]).headSymbol? = some { name := "foo" }
#guard SExpr.nil.headSymbol? = none
#guard (int 5).headSymbol? = none
-- Keyword head → none
#guard (SExpr.cons (.atom (.keyword "k")) .nil).headSymbol? = none

-- === SExpr.toString ===

#guard SExpr.nil.toString = "NIL"
#guard SExpr.t.toString = "T"
#guard (SExpr.ofList [sym "a", sym "b"]).toString = "(a b)"
-- Dotted pair
#guard (SExpr.cons (sym "a") (sym "b")).toString = "(a . b)"
#guard (int 42).toString = "42"

-- === Symbol ===

#guard ({ name := "CAR" : Symbol }).normalizedName = "car"
-- isNamed uses direct comparison (kernel-reducible). All symbol names
-- and target strings must be lowercase (parser lowercases symbols).
#guard ({ name := "car" : Symbol }).isNamed "car"
#guard !({ name := "car" : Symbol }).isNamed "cdr"

-- === Event.classify ===

-- defun
#guard match Event.classify (SExpr.ofList [sym "defun", sym "foo", SExpr.ofList [sym "x"], sym "x"]) with
  | .ok (.defun { name := "foo", .. } [{ name := "x", .. }] _ _ _) => true
  | _ => false

-- defthm
#guard match Event.classify (SExpr.ofList [sym "defthm", sym "my-thm",
    SExpr.ofList [sym "equal", sym "x", sym "x"]]) with
  | .ok (.defthm { name := "my-thm", .. } _) => true
  | _ => false

-- in-package
#guard match Event.classify (SExpr.ofList [sym "in-package", .atom (.string (textToBytes "ACL2"))]) with
  | .ok (.inPackage "ACL2") => true
  | _ => false

-- include-book
#guard match Event.classify (SExpr.ofList [sym "include-book", .atom (.string (textToBytes "arithmetic"))]) with
  | .ok (.includeBook "arithmetic" _) => true
  | _ => false

-- local wrapping
#guard match Event.classify (SExpr.ofList [sym "local",
    SExpr.ofList [sym "defthm", sym "helper",
      SExpr.ofList [sym "equal", sym "x", sym "x"]]]) with
  | .ok (.local (.defthm { name := "helper", .. } _)) => true
  | _ => false

-- defconst
#guard match Event.classify (SExpr.ofList [sym "defconst", sym "*c*", int 42]) with
  | .ok (.defconst { name := "*c*", .. } _) => true
  | _ => false

-- known no-ops produce .skip
#guard match Event.classify (SExpr.ofList [sym "program"]) with
  | .ok (.skip _) => true
  | _ => false

-- malformed forms fail CLOSED (were panic!-defaults before the 2026-07-06
-- fail-closed audit)
#guard match Event.classify (SExpr.ofList [sym "defun", sym "foo"]) with
  | .error _ => true
  | _ => false
#guard match Event.classify (SExpr.ofList [sym "no-such-event", sym "x"]) with
  | .error _ => true
  | _ => false
#guard match Event.classify (SExpr.ofList [sym "defthm", sym "t1",
    SExpr.ofList [sym "equal", sym "x", sym "x"], .atom (.keyword "hints")]) with
  | .error _ => true
  | _ => false

-- === Event.flatten ===

-- local is peeled off
#guard match Event.flatten (.local (.defthm { name := "x" } { body := .nil })) with
  | [.defthm { name := "x", .. } _] => true
  | _ => false

-- mutual-recursion is flattened
#guard (Event.flatten (.mutualRecursion
  [.defun { name := "f" } [] none [] .nil,
   .defun { name := "g" } [] none [] .nil])).length = 2

-- === World.step ===

/-- Does installing `ev` into the empty world succeed, in a world satisfying
    `p`? A refused event fails the guard. -/
private def stepOk (ev : Event) (p : World → Bool) : Bool :=
  match World.empty.step ev with
  | .ok w => p w
  | .error _ => false

/-- Is installing `ev` into `w` refused, with `needle` in the message? -/
private def stepRefusedIn (w : World) (ev : Event) (needle : String) : Bool :=
  match w.step ev with
  | .ok _ => false
  | .error e => (e.splitOn needle).length > 1

private def stepRefused (ev : Event) (needle : String) : Bool :=
  stepRefusedIn World.empty ev needle

-- defun populates defs
#guard stepOk (.defun { name := "foo" } [{ name := "x" }] none [] (sym "x"))
  fun w => w.defs.contains { name := "foo" }

-- defthm populates theorems
#guard stepOk (.defthm { name := "bar" } { body := .nil })
  fun w => w.theorems.contains { name := "bar" }

-- defconst is REFUSED (2026-12-12): the evaluator has no constants and
-- gives a `*c*` name no value, so the event cannot be honoured. Until then
-- it was stored in `consts`, which nothing reads.
#guard stepRefused (.defconst { name := "*c*" } (int 42)) "defconst *c*: constants are not modelled"

-- in-package updates package
#guard stepOk (.inPackage "MY-PKG") fun w => w.package.current = "MY-PKG"

-- defmacro populates macros
#guard stepOk (.defmacro { name := "m" } [{ name := "x" }] none [] (sym "x"))
  fun w => w.macros.contains { name := "m" }

-- defrec populates recs
#guard stepOk (.defrec { name := "r" } [{ name := "f1" }])
  fun w => w.recs.contains { name := "r" }

-- defstobj populates stobjs
#guard stepOk (.defstobj { name := "st" } []) fun w => w.stobjs.contains { name := "st" }

-- table populates tables
#guard stepOk (.table { name := "tbl" } []) fun w => w.tables.contains { name := "tbl" }

-- inTheory appends to theories
#guard stepOk (.inTheory .nil) fun w => w.theories.length = 1

-- local unwraps to inner event
#guard stepOk (.local (.defun { name := "loc" } [] none [] .nil))
  fun w => w.defs.contains { name := "loc" }

-- mutual-recursion flattens into world
#guard stepOk (.mutualRecursion
  [.defun { name := "f" } [] none [] .nil,
   .defun { name := "g" } [] none [] .nil])
  fun w => w.defs.contains { name := "f" } && w.defs.contains { name := "g" }

-- encapsulate flattens into world
#guard stepOk (.encapsulate [.defun { name := "enc" } [] none [] .nil])
  fun w => w.defs.contains { name := "enc" }

-- skip is no-op
#guard stepOk (.skip .nil) fun w => w.defs.size = 0

-- include-book is no-op
#guard stepOk (.includeBook "foo" []) fun w => w.defs.size = 0

-- === World.step refusals (2026-12-11; owner ruling: refuse, never a made-up
-- meaning). ACL2 rejects each of these defuns (observed in the image that
-- day); `World.step` installed every one. ===

private def X : Symbol := { name := "X" }
private def Y : Symbol := { name := "Y" }
/-- `(defun name formals (list formals…))`: a body that is a term over
    exactly its formals, so that only the name or the formals can be the
    reason the event is refused (`World.step` checks the body too, since
    2026-12-12; `Tests/EntryTermTest.lean`). -/
private def dfn (name : String) (formals : List Symbol) : Event :=
  .defun { name := name } formals none []
    (SExpr.ofList (sym "LIST" :: formals.map fun f => .atom (.symbol f)))

-- a NAME the evaluator already gives a meaning to: a builtin ("The name CAR
-- is in use as a function") or a special form. The builtin's definition
-- replaced the builtin (world-first dispatch); the special form's was dead.
#guard stepRefused (dfn "CAR" [X]) "defun CAR: the name is an evaluator builtin"
#guard stepRefused (dfn "BINARY-+" [X, Y]) "defun BINARY-+: the name is an evaluator builtin"
#guard stepRefused (dfn "LEN" [X]) "defun LEN: the name is an evaluator builtin"
#guard stepRefused (dfn "IF" [X]) "defun IF: the name is a special form"
#guard stepRefused (dfn "QUOTE" [X]) "defun QUOTE: the name is a special form"
#guard stepRefused (dfn "LAMBDA" [X]) "defun LAMBDA: the name is a special form"
-- `LET` and `LET*` are not special forms of the evaluator (2026-12-12), and
-- are still not names a book may define: ACL2 rejects the event ("Symbols in
-- the main Lisp package, such as LET, may not be defined or constrained";
-- observed 2026-12-12), and the entry points translate a `let` away
#guard stepRefused (dfn "LET" [X]) "defun LET: the name is an ACL2 macro"
#guard stepRefused (dfn "LET*" [X]) "defun LET*: the name is an ACL2 macro"
-- every builtin, special form and translated macro, at once
#guard (builtinNames ++ specialFormNames ++ translatedMacroNames).all fun n =>
  (World.empty.step (dfn n [X])).toOption.isNone
-- … wherever the defun sits
#guard stepRefused (.local (dfn "CAR" [X])) "defun CAR"
#guard stepRefused (.mutualRecursion [dfn "F" [X], dfn "CDR" [X]]) "defun CDR"
#guard stepRefused (.encapsulate [dfn "CONS" [X, Y]]) "defun CONS"
-- and `World.replay` stops at it
#guard (World.replay [dfn "F" [X], dfn "CAR" [X], dfn "G" [X]]).toOption.isNone
#guard ((World.replay [dfn "F" [X], dfn "G" [X]]).toOption.map
  fun w => w.defs.size) = some 2
-- a like-named symbol of ANOTHER package is an ordinary function name
-- (BUG-017: the evaluator dispatches builtins for ACL2-package heads only)
#guard stepOk (.defun { package := "ACL2-PC", name := "CAR" } [X] none [] (sym "X"))
  fun w => w.defs.contains { package := "ACL2-PC", name := "CAR" }
-- names that merely contain a builtin's name are fine
#guard stepOk (dfn "MY-CAR" [X]) fun w => w.defs.contains { name := "MY-CAR" }

-- FORMALS that are not "a true list of distinct, legal variable names"
#guard stepRefused (dfn "F" [{ name := "T" }]) "defun F: the formal T is not a legal variable name"
#guard stepRefused (dfn "F" [{ name := "NIL" }]) "the formal NIL is not a legal variable name"
#guard stepRefused (dfn "F" [X, { name := "T" }]) "the formal T is not a legal variable name"
#guard stepRefused (dfn "F" [X, X]) "defun F: a formal occurs more than once"
#guard stepRefused (dfn "F" [X, Y, X]) "a formal occurs more than once"
#guard stepRefused (dfn "F" [{ name := "*C*" }]) "the formal *C* is not a legal variable name"
#guard stepRefused (dfn "F" [{ name := "*" }]) "the formal * is not a legal variable name"
#guard stepRefused (dfn "F" [{ name := "**" }]) "the formal ** is not a legal variable name"
#guard stepRefused (dfn "F" [{ name := "&REST" }]) "the formal &REST is not a legal variable name"
#guard stepRefused (dfn "F" [X, { name := "&OPTIONAL" }, Y]) "the formal &OPTIONAL"
#guard stepRefused (dfn "F" [{ name := "&" }]) "the formal & is not a legal variable name"
-- the constant and lambda-keyword tests are on the NAME, in every package
-- (ACL2's `legal-variable-or-constant-namep`)
#guard stepRefused (dfn "F" [{ package := "ACL2-PC", name := "*C*" }]) "the formal *C*"
#guard stepRefused (dfn "F" [{ package := "ACL2-PC", name := "&REST" }]) "the formal &REST"
-- controls (ACL2 admits each): a `*` or `&` that is not at the position
-- tested, `ACL2-PC::T`, and names containing T / NIL
#guard stepOk (dfn "F" [{ name := "*X" }, { name := "X*" }, { name := "A*B" }, { name := "A&B" },
    { name := "X&" }]) fun w => w.defs.contains { name := "F" }
#guard stepOk (dfn "F" [{ package := "ACL2-PC", name := "T" }, { name := "TT" }, { name := "NILL" }])
  fun w => w.defs.contains { name := "F" }
#guard stepOk (dfn "F" []) fun w => w.defs.contains { name := "F" }
-- a defmacro's formals are a macro lambda list: `&rest` belongs there
#guard stepOk (.defmacro { name := "M" } [{ name := "&REST" }, X] none [] (sym "X"))
  fun w => w.macros.contains { name := "M" }

-- the same refusals from SOURCE TEXT, through the reader and `classify`
-- (the `eval-in` path)
private def bookWorld (src : String) : Except String World := do
  let forms ← Parse.parseAll src
  let evs ← forms.mapM Event.classify
  World.replay evs
private def bookRefused (src needle : String) : Bool :=
  match bookWorld src with
  | .ok _ => false
  | .error e => (e.splitOn needle).length > 1

#guard bookRefused "(defun car (x) '42)" "defun CAR: the name is an evaluator builtin"
#guard bookRefused "(defun if (x y z) '42)" "defun IF: the name is a special form"
#guard bookRefused "(defun f1 (t) t)" "the formal T is not a legal variable name"
#guard bookRefused "(defun f3 (x x) x)" "a formal occurs more than once"
#guard bookRefused "(defun f4 (*c*) *c*)" "the formal *C* is not a legal variable name"
#guard bookRefused "(defun f5 (&rest) &rest)" "the formal &REST is not a legal variable name"
-- `(defun f2 (nil) 1)`: the reader gives NIL its own constructor, so
-- `classify` already refuses it as a non-symbol formal
#guard bookRefused "(defun f2 (nil) '1)" "non-symbol formal in defun"
#guard bookRefused "(defun g (x) x) (local (defun cdr (x) x))" "defun CDR"
-- a well-formed book still loads, and its definitions evaluate
#guard ((bookWorld "(defun my-id (x) x) (defun my-pair (x y) (cons x y))").toOption.map
  fun w => evalOpt 100 w {} (SExpr.ofList [sym "MY-PAIR",
    SExpr.ofList [sym "QUOTE", int 1], SExpr.ofList [sym "QUOTE", int 2]]))
  = some (some (.cons (int 1) (int 2)))

-- === make-event (item: `dequasiquote` removed 2026-12-11) ===
-- A spelled-out `(quasiquote …)` skeleton is not peeled: ACL2 has no such
-- function and rejects the form; until 2026-12-11 this defined `ZZ`.
#guard ((bookWorld "(make-event (quasiquote (defun zz (x) x)))").toOption.map
  fun w => w.defs.contains { name := "ZZ" }) = some false
#guard (Event.generatedEvents (SExpr.ofList [SExpr.ofList [sym "QUASIQUOTE",
  SExpr.ofList [sym "DEFTHM", sym "TH", SExpr.ofList [sym "EQUAL", sym "X", sym "X"]]]])).isEmpty

-- === TheoremOption ===

#guard match TheoremOption.fromSExprs
    [.atom (.keyword "hints"), .nil, .atom (.keyword "rule-classes"), .nil] with
  | .ok opts => opts.length = 2
  | .error _ => false
-- malformed plist fails closed
#guard match TheoremOption.fromSExprs [.atom (.keyword "hints")] with
  | .error _ => true
  | _ => false

#guard TheoremOption.findValue? [{ key := "hints", value := int 1 }] "hints" = some (int 1)
#guard TheoremOption.findValue? [{ key := "hints", value := int 1 }] "other" = none
