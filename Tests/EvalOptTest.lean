/-
  evalOpt semantic characterization tests.

  Currently: the `let` (parallel) vs `let*` (sequential) binding distinction — a trust-core
  fidelity point that must NOT regress. ACL2's `let` evaluates every binding's value in the
  OUTER environment (bindings are simultaneous); `let*` threads them sequentially. So with
  `y`'s value referring to a same-clause `x`:
    (let  ((x (quote 1)) (y x)) y)  ⇒ y sees the OUTER x (here unbound ⇒ nil)
    (let* ((x (quote 1)) (y x)) y)  ⇒ y sees the just-bound x = 1
  These MUST differ; if they ever coincide, `let` has silently become `let*` (the bug the
  adversarial audit caught — the differential battery had no `let` term, so add one there
  too: see scripts/diff_eval.sh).
-/
import ACL2Lean.EvalOpt
import ACL2Lean.Parser

open ACL2

/-- The value of the ONE form in `s` (empty world, empty environment), or
    `none` if `s` does not parse as exactly one form. Every guard compares
    against `some …`, so a test whose text fails to parse FAILS: until
    2026-12-11 the helper turned a parse error into the term `NIL`, which
    evaluates to `NIL`, and ignored anything after the first form. -/
private def evs (s : String) : Option (Option SExpr) :=
  (ACL2.Parse.parseOne s).toOption.map (evalOpt 100 World.empty {})
private def intV (n : Int) : SExpr := .atom (.number (.int n))

-- the helper itself: text that is not exactly one form has no reading
#guard evs "(quote 1" = none
#guard evs "(quote 1) (quote 2)" = none
#guard evs "(quote 1) junk" = none
#guard evs "" = none
#guard evs "(quote 1) ; a comment is not a second form" = some (some (intV 1))

-- `let*` is sequential: y = (just-bound) x = 1.
#guard evs "(let* ((x (quote 1)) (y x)) y)" = some (some (intV 1))
-- `let` is parallel: y sees the OUTER x (unbound here) ⇒ nil — NOT 1.
#guard evs "(let ((x (quote 1)) (y x)) y)" = some (some .nil)
-- They must differ (the regression guard, stated directly).
#guard evs "(let ((x (quote 1)) (y x)) y)" ≠ evs "(let* ((x (quote 1)) (y x)) y)"

-- With an outer binding both are well-defined and still differ:
-- parallel `let` ⇒ inner y = outer x = 10; sequential `let*` ⇒ inner y = inner x = 1.
#guard evs "(let ((x (quote 10))) (let ((x (quote 1)) (y x)) y))" = some (some (intV 10))
#guard evs "(let ((x (quote 10))) (let* ((x (quote 1)) (y x)) y))" = some (some (intV 1))

/-! ## Refusals of 2026-12-11 (owner ruling: refuse, never a made-up meaning)

These are on terms BUILT DIRECTLY: the reader no longer produces a symbol of
another package (BUG-035), so the differential corpus cannot reach the
evaluator with one. -/

private def sy (name : String) : SExpr := .atom (.symbol { name := name })
/-- The symbol `ACL2-PC::name`: a real ACL2 package that does not import
    `name`, so the symbol is a different object from `name`. -/
private def pc (name : String) : SExpr :=
  .atom (.symbol { package := "ACL2-PC", name := name })
private def q (v : SExpr) : SExpr := SExpr.ofList [sy "QUOTE", v]
private def list12 : SExpr := SExpr.ofList [intV 1, intV 2]
private def ev (t : SExpr) : Option SExpr := evalOpt 100 World.empty {} t
private def evIn (w : World) (t : SExpr) : Option SExpr := evalOpt 100 w {} t

-- BUILTINS are dispatched for ACL2-package symbols only (BUG-017). ACL2:
-- `(acl2-pc::car '(1 2))` is a translate error; here it evaluated to 1.
#guard ev (SExpr.ofList [sy "CAR", q list12]) = some (intV 1)
#guard ev (SExpr.ofList [pc "CAR", q list12]) = none
#guard ev (SExpr.ofList [pc "CONS", q (intV 1), q (intV 2)]) = none
#guard ev (SExpr.ofList [pc "BINARY-+", q (intV 1), q (intV 2)]) = none
#guard ev (SExpr.ofList [pc "LIST"]) = none
#guard ev (SExpr.ofList [.atom (.symbol { package := "COMMON-LISP", name := "CAR" }),
        q list12]) = none
#guard callBuiltinSym { name := "CAR" } [list12] = some (intV 1)
#guard callBuiltinSym { package := "ACL2-PC", name := "CAR" } [list12] = none
-- every builtin name is refused under another package, at every arity up to 3
#guard builtinNames.all fun n =>
  [[], [intV 1], [intV 1, intV 2], [intV 1, intV 2, intV 3]].all fun args =>
    callBuiltinSym { package := "ACL2-PC", name := n } args == none

-- SPECIAL FORMS are recognised for ACL2-package symbols only.
#guard ev (SExpr.ofList [sy "IF", SExpr.t, q (intV 1), q (intV 2)]) = some (intV 1)
#guard ev (SExpr.ofList [pc "IF", SExpr.t, q (intV 1), q (intV 2)]) = none
#guard ev (SExpr.ofList [pc "QUOTE", intV 7]) = none
#guard ev (SExpr.ofList [pc "QUOTE", sy "X"]) = none
#guard ev (SExpr.ofList [pc "LET", SExpr.ofList [SExpr.ofList [sy "X", q (intV 1)]],
        sy "X"]) = none
#guard ev (SExpr.ofList [pc "LET*", SExpr.ofList [SExpr.ofList [sy "X", q (intV 1)]],
        sy "X"]) = none
#guard ev (SExpr.ofList
        [SExpr.ofList [sy "LAMBDA", SExpr.ofList [sy "X"], sy "X"], q (intV 5)])
      = some (intV 5)
#guard ev (SExpr.ofList
        [SExpr.ofList [pc "LAMBDA", SExpr.ofList [sy "X"], sy "X"], q (intV 5)]) = none
#guard specialFormNames.all fun n =>
  !(Symbol.isNamed { package := "ACL2-PC", name := n } n) && Symbol.isNamed { name := n } n
-- `ACL2-PC::T` is an ordinary variable, not the constant: unbound it is NIL
-- (the unbound-variable default the owner deferred), bound it is its value.
#guard ev (pc "T") = some .nil
#guard evalOpt 100 World.empty
        (({} : Env).insert { package := "ACL2-PC", name := "T" } (intV 3)) (pc "T")
      = some (intV 3)
-- A foreign-package head that the WORLD defines is still called: that is a
-- user function which happens to share a builtin's name.
private def pcWorld : World :=
  { defs := ({} : DefMap).insert { package := "ACL2-PC", name := "CAR" }
      ([{ name := "X" }], q (intV 42)) }
#guard evIn pcWorld (SExpr.ofList [pc "CAR", q list12]) = some (intV 42)
#guard evIn pcWorld (SExpr.ofList [sy "CAR", q list12]) = some (intV 1)

-- BINDERS. ACL2 rejects a `let` or lambda that binds `T` or `NIL`, or that
-- binds a variable twice (BUG-018). Here `(let ((t 5)) t)` was 5, the
-- repeated lambda formal took its FIRST actual and the repeated `let`
-- variable its LAST.
#guard evs "(let ((t (quote 5))) t)" = some none
#guard evs "(let* ((t (quote 5))) t)" = some none
#guard evs "((lambda (t) t) (quote 5))" = some none
#guard evs "(let ((x (quote 1)) (t (quote 5))) x)" = some none
#guard evs "(let ((nil (quote 5))) (quote 7))" = some none
#guard evs "((lambda (nil) (quote 7)) (quote 5))" = some none
#guard evs "(let ((x (quote 1)) (x (quote 2))) x)" = some none
#guard evs "((lambda (x x) x) (quote 1) (quote 2))" = some none
#guard evs "((lambda (x y x) y) (quote 1) (quote 2) (quote 3))" = some none
-- a binder that is the SYMBOL named NIL (not producible by the reader)
#guard ev (SExpr.ofList [sy "LET", SExpr.ofList [SExpr.ofList [sy "NIL", q (intV 5)]],
        q (intV 7)]) = none
#guard ev (SExpr.ofList
        [SExpr.ofList [sy "LAMBDA", SExpr.ofList [sy "NIL"], q (intV 7)], q (intV 5)]) = none
#guard lamFormals? (SExpr.ofList [sy "X", sy "Y"]) = some [{ name := "X" }, { name := "Y" }]
#guard lamFormals? (SExpr.ofList [sy "X", sy "X"]) = none
#guard lamFormals? (SExpr.ofList [sy "X", SExpr.t]) = none
#guard lamFormals? (SExpr.ofList [sy "X", sy "NIL"]) = none
-- controls: `let*` may rebind (it is nested `let`s); nesting is not a
-- repeat; `ACL2-PC::T` and names merely containing T/NIL may be bound
#guard evs "(let* ((x (quote 1)) (x (quote 2))) x)" = some (some (intV 2))
#guard evs "(let ((x (quote 1))) (let ((x (quote 2))) x))" = some (some (intV 2))
#guard evs "((lambda (x) ((lambda (x) x) (quote 2))) (quote 1))" = some (some (intV 2))
#guard evs "(let ((tt (quote 5)) (nill (quote 6))) (cons tt nill))"
      = some (some (.cons (intV 5) (intV 6)))
#guard ev (SExpr.ofList
        [SExpr.ofList [sy "LAMBDA", SExpr.ofList [pc "T"], pc "T"], q (intV 5)])
      = some (intV 5)

/-! ## Refusals of 2026-12-11, second batch -/

-- BINDERS with the syntax of a CONSTANT (`*…*`) or of a LAMBDA KEYWORD
-- (`&…`). ACL2 rejects each in `let`, `let*` and lambda ("attempts to bind
-- *C*, which has the syntax of a constant"; "attempts to bind &REST, which
-- is a lambda keyword"); every one of these evaluated to 1.
#guard evs "(let ((*c* (quote 1))) *c*)" = some none
#guard evs "(let* ((*c* (quote 1))) *c*)" = some none
#guard evs "((lambda (*c*) *c*) (quote 1))" = some none
#guard evs "(let ((* (quote 1))) *)" = some none
#guard evs "(let ((** (quote 1))) **)" = some none
#guard evs "(let ((*a*b* (quote 1))) *a*b*)" = some none
#guard evs "(let ((x (quote 2)) (*c* (quote 1))) x)" = some none
#guard evs "(let ((&rest (quote 1))) &rest)" = some none
#guard evs "(let* ((&rest (quote 1))) &rest)" = some none
#guard evs "((lambda (&rest) &rest) (quote 1))" = some none
#guard evs "((lambda (x &optional) x) (quote 1) (quote 2))" = some none
#guard evs "(let ((& (quote 1))) &)" = some none
#guard evs "(let ((&foo (quote 1))) &foo)" = some none
-- the tests are on the NAME, whatever the package (ACL2's
-- `legal-variable-or-constant-namep`); built directly, the reader has no
-- other package
#guard ev (SExpr.ofList
        [SExpr.ofList [sy "LAMBDA", SExpr.ofList [pc "*C*"], q (intV 7)], q (intV 5)]) = none
#guard ev (SExpr.ofList
        [SExpr.ofList [sy "LAMBDA", SExpr.ofList [pc "&REST"], q (intV 7)], q (intV 5)]) = none
-- controls, each 1 in ACL2 too: a `*` at one end only, `&` not first
#guard evs "(let ((*x (quote 1))) *x)" = some (some (intV 1))
#guard evs "(let ((x* (quote 1))) x*)" = some (some (intV 1))
#guard evs "(let ((a*b (quote 1))) a*b)" = some (some (intV 1))
#guard evs "((lambda (a&b) a&b) (quote 1))" = some (some (intV 1))
#guard evs "(let ((x& (quote 1))) x&)" = some (some (intV 1))
#guard constantNameSyntax "*C*" && constantNameSyntax "*" && constantNameSyntax "**"
#guard !constantNameSyntax "" && !constantNameSyntax "*X" && !constantNameSyntax "X*"
        && !constantNameSyntax "X"
#guard lambdaKeywordSyntax "&REST" && lambdaKeywordSyntax "&" && !lambdaKeywordSyntax ""
        && !lambdaKeywordSyntax "X&" && !lambdaKeywordSyntax "REST"
#guard binderOk { name := "X" } && !binderOk { name := "T" } && !binderOk { name := "NIL" }
        && !binderOk { name := "*C*" } && !binderOk { name := "&REST" }
-- the two tests reduce in the kernel on a literal name (the replay proves
-- `lamFormals? … = some …` by `decide`)
example : lamFormals? (SExpr.ofList [sy "X", sy "LONGER-NAME"])
    = some [{ name := "X" }, { name := "LONGER-NAME" }] := by decide
example : lamFormals? (SExpr.ofList [sy "X", sy "*C*"]) = none := by decide
-- BUG-038 (open): ACL2 also rejects binders from its list of Common Lisp
-- specials and constants (`PI`, `+`, …); the model cannot tell them apart
#guard evs "(let ((pi (quote 1))) pi)" = some (some (intV 1))

-- ARITY. A world function called with the wrong number of arguments has no
-- value (ACL2: "MY-ID takes 1 argument but in the call (MY-ID) it is given
-- no arguments"); `bindArgs` is never reached with lists of unequal length.
private def idWorld : World :=
  { defs := (({} : DefMap).insert { name := "MY-ID" } ([{ name := "X" }], sy "X")).insert
      { name := "MY-K" } ([{ name := "X" }, { name := "Y" }], sy "Y") }
#guard evIn idWorld (SExpr.ofList [sy "MY-ID", q (intV 1)]) = some (intV 1)
#guard evIn idWorld (SExpr.ofList [sy "MY-ID"]) = none
#guard evIn idWorld (SExpr.ofList [sy "MY-ID", q (intV 1), q (intV 2)]) = none
#guard evIn idWorld (SExpr.ofList [sy "MY-K", q (intV 1)]) = none
#guard evIn idWorld (SExpr.ofList [sy "MY-K", q (intV 1), q (intV 2)]) = some (intV 2)
#guard evIn idWorld (SExpr.ofList [sy "MY-K", q (intV 1), q (intV 2), q (intV 3)]) = none
-- a lambda likewise, and a builtin
#guard evs "((lambda (x y) x) (quote 1))" = some none
#guard evs "((lambda (x) x) (quote 1) (quote 2))" = some none
#guard evs "(car (quote (1 2)) (quote 7))" = some none
#guard evs "(cons (quote 1))" = some none
