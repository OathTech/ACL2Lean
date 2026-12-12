/-
  evalOpt semantic characterization tests.

  The `let` (parallel) vs `let*` (sequential) binding distinction is a
  fidelity point that must NOT regress. ACL2's `let` evaluates every binding's value in the
  OUTER environment (bindings are simultaneous); `let*` threads them sequentially. So with
  `y`'s value referring to a same-clause `x`:
    (let  ((x (quote 1)) (y x)) y)  ⇒ y sees the OUTER x (here unbound ⇒ nil)
    (let* ((x (quote 1)) (y x)) y)  ⇒ y sees the just-bound x = 1
  These MUST differ; if they ever coincide, `let` has silently become `let*` (the bug the
  adversarial audit caught — the differential battery had no `let` term, so add one there
  too: see scripts/diff_eval.sh).

  Since 2026-12-12 the evaluator has no `LET` / `LET*`: it reads translated
  terms, and the distinction is made by the entry points' translation to
  lambda applications (`EntryTerm.translate`). The text tests below therefore
  go through `translate` (WITHOUT the entry points' static check, so an open
  form still reads its free variable as `NIL`, and a binder ACL2 rejects
  reaches the evaluator's lambda arm and is refused there). What `evalOpt`
  does with a `LET` it is handed directly is pinned further down.
-/
import ACL2Lean.EntryTerm
import ACL2Lean.Parser

open ACL2

/-- The value of the TRANSLATION of the one form in `s` (empty world, empty
    environment; `none` inside if it does not translate or has no value), or
    `none` if `s` does not parse as exactly one form. Every guard compares
    against `some …`, so a test whose text fails to parse FAILS: until
    2026-12-11 the helper turned a parse error into the term `NIL`, which
    evaluates to `NIL`, and ignored anything after the first form. -/
private def evs (s : String) : Option (Option SExpr) :=
  (ACL2.Parse.parseOne s).toOption.map fun form =>
    (EntryTerm.translate form).toOption.bind (evalOpt 100 World.empty {})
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
#guard ev (SExpr.ofList
        [SExpr.ofList [sy "LAMBDA", SExpr.ofList [sy "X"], sy "X"], q (intV 5)])
      = some (intV 5)
#guard ev (SExpr.ofList
        [SExpr.ofList [pc "LAMBDA", SExpr.ofList [sy "X"], sy "X"], q (intV 5)]) = none
#guard specialFormNames.all fun n =>
  !(Symbol.isNamed { package := "ACL2-PC", name := n } n) && Symbol.isNamed { name := n } n
-- `LET` and `LET*` are NOT special forms (2026-12-12): a term headed by one,
-- handed to `evalOpt` untranslated, is a call of a function of that name. No
-- world built from a log or a book defines one (`defunNameRefusal?`), so it
-- has no value: the binding list is evaluated as an argument and is not a
-- term. Until 2026-12-12 the first three evaluated to 1.
private def letX1 (head : SExpr) : SExpr :=
  SExpr.ofList [head, SExpr.ofList [SExpr.ofList [sy "X", q (intV 1)]], sy "X"]
#guard ev (letX1 (sy "LET")) = none
#guard ev (letX1 (sy "LET*")) = none
#guard [1, 2, 3, 10, 1000].all fun fuel =>
  evalOpt fuel World.empty {} (letX1 (sy "LET")) == none
#guard ev (letX1 (pc "LET")) = none
#guard ev (SExpr.ofList [sy "LET", SExpr.nil, q (intV 5)]) = none
#guard !specialFormNames.contains "LET" && !specialFormNames.contains "LET*"
-- … and in a (hand-built) world that does define a function named `LET`, it
-- is that function, called on evaluated arguments like any other
private def letWorld : World :=
  { defs := ({} : DefMap).insert { name := "LET" }
      ([{ name := "A" }, { name := "B" }], SExpr.ofList [sy "CONS", sy "B", sy "A"]) }
#guard evIn letWorld (SExpr.ofList [sy "LET", q (intV 1), q (intV 2)])
      = some (.cons (intV 2) (intV 1))
#guard evIn letWorld (letX1 (sy "LET")) = none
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
#guard (EntryTerm.translate (SExpr.ofList [sy "LET",
          SExpr.ofList [SExpr.ofList [sy "NIL", q (intV 5)]], q (intV 7)])).toOption.bind ev
      = none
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
#guard legalVariable { name := "X" } && !legalVariable { name := "T" }
        && !legalVariable { name := "NIL" } && !legalVariable { name := "*C*" }
        && !legalVariable { name := "&REST" }
-- the two tests reduce in the kernel on a literal name (the replay proves
-- `lamFormals? … = some …` by `decide`)
example : lamFormals? (SExpr.ofList [sy "X", sy "LONGER-NAME"])
    = some [{ name := "X" }, { name := "LONGER-NAME" }] := by decide
example : lamFormals? (SExpr.ofList [sy "X", sy "*C*"]) = none := by decide

/-! ## One notion of legal variable (owner ruling 2026-12-12)

`legalVariable` is ACL2's `legal-variablep`. The same predicate decides
what may be bound and what is read from the environment. -/

/-- ACL2's `*common-lisp-specials-and-constants*`, as printed by
    `acl2/saved_acl2` on 2026-12-12 (122 names). -/
private def commonLispSpecialsAndConstants : List String :=
  ["*", "**", "***", "*BREAK-ON-SIGNALS*", "*COMPILE-FILE-PATHNAME*", "*COMPILE-FILE-TRUENAME*",
   "*COMPILE-PRINT*", "*COMPILE-VERBOSE*", "*DEBUG-IO*", "*DEBUGGER-HOOK*",
   "*DEFAULT-PATHNAME-DEFAULTS*", "*ERROR-OUTPUT*", "*FEATURES*", "*GENSYM-COUNTER*",
   "*LOAD-PATHNAME*", "*LOAD-PRINT*", "*LOAD-TRUENAME*", "*LOAD-VERBOSE*", "*MACROEXPAND-HOOK*",
   "*MODULES*", "*PACKAGE*", "*PRINT-ARRAY*", "*PRINT-BASE*", "*PRINT-CASE*", "*PRINT-CIRCLE*",
   "*PRINT-ESCAPE*", "*PRINT-GENSYM*", "*PRINT-LENGTH*", "*PRINT-LEVEL*", "*PRINT-LINES*",
   "*PRINT-MISER-WIDTH*", "*PRINT-PPRINT-DISPATCH*", "*PRINT-PRETTY*", "*PRINT-RADIX*",
   "*PRINT-READABLY*", "*PRINT-RIGHT-MARGIN*", "*QUERY-IO*", "*RANDOM-STATE*", "*READ-BASE*",
   "*READ-DEFAULT-FLOAT-FORMAT*", "*READ-EVAL*", "*READ-SUPPRESS*", "*READTABLE*",
   "*STANDARD-INPUT*", "*STANDARD-OUTPUT*", "*TERMINAL-IO*", "*TRACE-OUTPUT*", "+", "++", "+++",
   "-", "/", "//", "///", "ARRAY-DIMENSION-LIMIT", "ARRAY-RANK-LIMIT", "ARRAY-TOTAL-SIZE-LIMIT",
   "BOOLE-1", "BOOLE-2", "BOOLE-AND", "BOOLE-ANDC1", "BOOLE-ANDC2", "BOOLE-C1", "BOOLE-C2",
   "BOOLE-CLR", "BOOLE-EQV", "BOOLE-IOR", "BOOLE-NAND", "BOOLE-NOR", "BOOLE-ORC1", "BOOLE-ORC2",
   "BOOLE-SET", "BOOLE-XOR", "CALL-ARGUMENTS-LIMIT", "CHAR-CODE-LIMIT", "DOUBLE-FLOAT-EPSILON",
   "DOUBLE-FLOAT-NEGATIVE-EPSILON", "INTERNAL-TIME-UNITS-PER-SECOND", "LAMBDA-LIST-KEYWORDS",
   "LAMBDA-PARAMETERS-LIMIT", "LEAST-NEGATIVE-DOUBLE-FLOAT", "LEAST-NEGATIVE-LONG-FLOAT",
   "LEAST-NEGATIVE-NORMALIZED-DOUBLE-FLOAT", "LEAST-NEGATIVE-NORMALIZED-LONG-FLOAT",
   "LEAST-NEGATIVE-NORMALIZED-SHORT-FLOAT", "LEAST-NEGATIVE-NORMALIZED-SINGLE-FLOAT",
   "LEAST-NEGATIVE-SHORT-FLOAT", "LEAST-NEGATIVE-SINGLE-FLOAT", "LEAST-POSITIVE-DOUBLE-FLOAT",
   "LEAST-POSITIVE-LONG-FLOAT", "LEAST-POSITIVE-NORMALIZED-DOUBLE-FLOAT",
   "LEAST-POSITIVE-NORMALIZED-LONG-FLOAT", "LEAST-POSITIVE-NORMALIZED-SHORT-FLOAT",
   "LEAST-POSITIVE-NORMALIZED-SINGLE-FLOAT", "LEAST-POSITIVE-SHORT-FLOAT",
   "LEAST-POSITIVE-SINGLE-FLOAT", "LONG-FLOAT-EPSILON", "LONG-FLOAT-NEGATIVE-EPSILON",
   "MOST-NEGATIVE-DOUBLE-FLOAT", "MOST-NEGATIVE-FIXNUM", "MOST-NEGATIVE-LONG-FLOAT",
   "MOST-NEGATIVE-SHORT-FLOAT", "MOST-NEGATIVE-SINGLE-FLOAT", "MOST-POSITIVE-DOUBLE-FLOAT",
   "MOST-POSITIVE-FIXNUM", "MOST-POSITIVE-LONG-FLOAT", "MOST-POSITIVE-SHORT-FLOAT",
   "MOST-POSITIVE-SINGLE-FLOAT", "MULTIPLE-VALUES-LIMIT", "NIL", "PI", "SHORT-FLOAT-EPSILON",
   "SHORT-FLOAT-NEGATIVE-EPSILON", "SINGLE-FLOAT-EPSILON", "SINGLE-FLOAT-NEGATIVE-EPSILON", "T",
   "REPLACE", "FILL", "CHARACTER", "=", "BREAK", "PRIN1"]

-- the core's character table spells exactly these names, in this order
#guard specialNameChars = commonLispSpecialsAndConstants.map String.toList
#guard commonLispSpecialsAndConstants.length = 122
-- none of them is a legal variable (ACL2 package), and each is one in a
-- package that does not import it, unless its name alone rules it out
#guard commonLispSpecialsAndConstants.all fun n => !legalVariable { name := n }
#guard commonLispSpecialsAndConstants.all fun n =>
        legalVariable { package := "ACL2-PC", name := n }
          == (!constantNameSyntax n && !lambdaKeywordSyntax n)
-- the spread observed in the image (see `legalVariable`)
#guard ["X", "CAR", "REST", "MAX", "X*", "*X", "X&", "", "TT", "NILL", "P", "PIVOT"].all
        fun n => legalVariable { name := n }
#guard ["T", "NIL", "PI", "MOST-POSITIVE-FIXNUM", "+", "-", "/", "=", "FILL", "REPLACE",
        "CHARACTER", "BREAK", "PRIN1", "*C*", "*", "**", "&REST", "&"].all
        fun n => !legalVariable { name := n }
#guard legalVariable { package := "ACL2-PC", name := "PI" }
        && legalVariable { package := "ACL2-PC", name := "T" }
        && !legalVariable { package := "ACL2-PC", name := "*C*" }
        && !legalVariable { package := "ACL2-PC", name := "&X" }
-- no `COMMON-LISP`-package symbol is a variable in the model
#guard !legalVariable { package := "COMMON-LISP", name := "CAR" }
-- it reduces in the kernel (the replay proves it by `decide`)
example : legalVariable { name := "LONGER-NAME-FOR-A-VARIABLE" } = true := by decide
example : legalVariable { name := "PI" } = false := by decide

-- BINDING a Common Lisp special or constant (BUG-038, fixed): each was 1
#guard evs "(let ((pi (quote 1))) pi)" = some none
#guard evs "(let* ((pi (quote 1))) pi)" = some none
#guard evs "((lambda (pi) pi) (quote 1))" = some none
#guard evs "(let ((most-positive-fixnum (quote 1))) (quote 2))" = some none
#guard evs "(let ((fill (quote 1))) fill)" = some none
#guard evs "(let ((+ (quote 1))) (quote 2))" = some none
-- controls: main-Lisp names that are not in the list bind, as in ACL2
#guard evs "(let ((max (quote 1))) max)" = some (some (intV 1))
#guard evs "(let ((rest (quote 1)) (car (quote 2))) (cons rest car))"
      = some (some (.cons (intV 1) (intV 2)))

-- LOOKUP. `T` is the constant: the environment is not consulted. Until
-- 2026-12-12 an entry for `T` won, and this was 0.
private def envT0 : Env := ({} : Env).insert { name := "T" } (intV 0)
#guard evalOpt 100 World.empty envT0 SExpr.t = some SExpr.t
#guard evalOpt 100 World.empty envT0 (SExpr.ofList [sy "CONS", SExpr.t, SExpr.t])
      = some (.cons SExpr.t SExpr.t)
-- an ordinary environment is unaffected: a bound legal variable is its
-- binding, an unbound one is NIL (the total valuation an `Env` denotes)
private def envX5 : Env := envT0.insert { name := "X" } (intV 5)
#guard evalOpt 100 World.empty envX5 (sy "X") = some (intV 5)
#guard evalOpt 100 World.empty envX5 (sy "Y") = some .nil
#guard evalOpt 100 World.empty envX5 (SExpr.ofList [sy "CONS", sy "X", SExpr.t])
      = some (.cons (intV 5) SExpr.t)
#guard evalOpt 100 World.empty envX5 (pc "T") = some .nil
#guard evalOpt 100 World.empty
        (envX5.insert { package := "ACL2-PC", name := "T" } (intV 7)) (pc "T") = some (intV 7)
-- a bare symbol that is neither `T` nor a legal variable has NO value,
-- bound or not: a constant name (no `defconst` is modelled), a lambda
-- keyword, a Common Lisp special, and the symbol atom named NIL (which the
-- reader never produces; `nil` reads as `SExpr.nil`)
private def envJunk : Env :=
  ((((({} : Env).insert { name := "*C*" } (intV 1)).insert { name := "&REST" } (intV 2)).insert
    { name := "PI" } (intV 3)).insert { name := "NIL" } (intV 4))
#guard ["*C*", "&REST", "PI", "NIL", "+", "MOST-POSITIVE-FIXNUM"].all fun n =>
        evalOpt 100 World.empty envJunk (sy n) == none
          && evalOpt 100 World.empty {} (sy n) == none
#guard evs "*c*" = some none
#guard evs "pi" = some none
#guard evs "&rest" = some none
#guard evs "(cons (quote 1) pi)" = some none
#guard evs "nil" = some (some .nil)
#guard evs "t" = some (some SExpr.t)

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
