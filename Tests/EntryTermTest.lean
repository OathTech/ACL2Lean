/-
  The entry points' static well-formedness pass (`ACL2Lean/EntryTerm.lean`;
  owner ruling 2026-12-12, BUG-042 / BUG-043).

  Every "ACL2 rejects" / "ACL2 gives" below was observed in `acl2/saved_acl2`
  on 2026-12-12 (forms piped to `ACL2_CUSTOMIZATION=NONE acl2/saved_acl2
  --no-sysinit`); the same forms are pinned against the image by
  `Tests/differential/corpus/entry-wellformed.lisp` and `legal-variable.lisp`.
  The book-level cases (a `defun` body) have no differential stream and are
  pinned here only.
-/
import ACL2Lean.EntryTerm
import ACL2Lean.Parser

open ACL2 ACL2.EntryTerm

private def intV (n : Int) : SExpr := .atom (.number (.int n))

/-- The outcome of the ONE form in `s` at an entry point over `w`, as text:
    the printed value, `<stuck>`, or `<refused>`. A text that does not parse
    as one form is `<parse error>`, which no guard expects. -/
private def outIn (w : World) (s : String) : String :=
  match Parse.parseOne s with
  | .error _ => "<parse error>"
  | .ok form =>
      match evalForm 1000 w form with
      | .value v => s!"{repr v}"
      | .stuck => "<stuck>"
      | .refused _ => "<refused>"
private def out (s : String) : String := outIn World.empty s

/-- Is the one form in `s` refused over `w`, with `needle` in the reason? -/
private def refusedIn (w : World) (s needle : String) : Bool :=
  match Parse.parseOne s with
  | .error _ => false
  | .ok form =>
      match evalForm 1000 w form with
      | .refused why => (why.splitOn needle).length > 1
      | .value _ | .stuck => false
private def refused (s needle : String) : Bool := refusedIn World.empty s needle

-- === BUG-042: a free variable anywhere in the form (ACL2: "Global
-- variables, such as X, are not allowed"). Each had a value until
-- 2026-12-12: NIL, (NIL . 1), (1), (1 . 2), 1, 1, (1 . 3). ===
#guard refused "x" "global variables, such as [X]"
#guard refused "(cons x '1)" "global variables, such as [X]"
#guard refused "(let ((x '1)) (cons x y))" "global variables, such as [Y]"
#guard refused "(cons '1 (if 'nil zz '2))" "global variables, such as [ZZ]"
#guard refused "(let ((y '1)) (if 'nil x y))" "global variables, such as [X]"
#guard refused "((lambda (y) (if 'nil zz y)) '1)" "global variables, such as [ZZ]"
#guard refused "(cons '1 (if (consp '1) zz '3))" "global variables, such as [ZZ]"
#guard refused "((lambda (x) (cons x y)) '1)" "global variables, such as [Y]"
#guard refused "(let ((x (if 'nil zz '1))) x)" "global variables, such as [ZZ]"
#guard refused "(cons x (cons y x))" "global variables, such as [X, Y]"
-- a `let` value form is in the OUTER scope: this `x` is free
#guard refused "(let ((x '1) (y x)) (cons x y))" "global variables, such as [X]"
-- … and in a `let*` it is not
#guard out "(let* ((x '1) (y x)) (cons x y))" = "(1 . 1)"

-- === the top-level `if` (ACL2's `trans-eval0`): the test is checked and
-- evaluated, then only the chosen branch, recursively; the other branch is
-- never read ===
#guard out "(if 'nil zz '2)" = "2"
#guard out "(if (consp '1) zz '3)" = "3"
#guard out "(if 't (if 'nil zz '3) zz)" = "3"
#guard out "(if 'nil pi '2)" = "2"
#guard out "(if 't '1 (1 2 3))" = "1"
#guard out "(if 't '1 (foo))" = "1"
-- the TEST is a form like any other
#guard refused "(if zz '1 '2)" "global variables, such as [ZZ]"
#guard refused "(if (cons '1 (if 'nil zz '2)) '1 '2)" "global variables"
-- the chosen branch is checked
#guard refused "(if 't zz '2)" "global variables, such as [ZZ]"
#guard refused "(if 't (cons '1 (if 'nil pi '2)) '3)" "PI"
-- only a 4-element `if` is special: this one is an arity error
#guard refused "(if 't '1)" "IF takes 3 arguments"
#guard refused "(if 't '1 '2 '3)" "IF takes 3 arguments"
-- not at top level, no exception
#guard refused "(cons (if 'nil zz '2) '1)" "global variables"
-- `(let* () body)` macroexpands to `body` before the `if` test is looked for
#guard out "(let* () (if 'nil zz '2))" = "2"
#guard out "(let* () (let* () (if 'nil zz '2)))" = "2"
#guard refused "(let () (if 'nil zz '2))" "global variables"

-- === BUG-043: a non-term where it is not evaluated. Values until
-- 2026-12-12: (1 . 2), 1, (1 . 2), (1 . 2). ===
#guard refused "(cons '1 (if 'nil pi '2))" "the symbol PI is neither a legal variable"
#guard refused "(let ((x '1)) (if 't x pi))" "the symbol PI"
#guard refused "(cons '1 (if 'nil (let ((pi '1)) pi) '2))" "the bindings of (LET ((PI"
#guard refused "(cons '1 (if 'nil (let ((x '1) (x '2)) x) '2))" "none bound twice"
-- the other bare symbols that are not variables
#guard refused "(cons '1 (if 'nil *zz* '2))" "the symbol *ZZ*"
#guard refused "(cons '1 (if 'nil &rest '2))" "the symbol &REST"
#guard out "(cons '1 (if 'nil t '2))" = "(1 . 2)"
#guard out "(cons '1 (if 'nil nil '2))" = "(1 . 2)"
#guard out "(cons '1 (if 'nil :k '2))" = "(1 . 2)"
#guard out "(cons 1 (cons \"a\" (cons #\\a 'x)))" = "(1 \"a\" #\\a . X)"

-- === special forms, wherever they are ===
#guard refused "(cons '1 (if 'nil (quote 1 2) '2))" "the proper form of a quoted constant"
#guard refused "(cons '1 (if 'nil (quote) '2))" "the proper form of a quoted constant"
#guard refused "(cons '1 (if 'nil (quote . 1) '2))" "the proper form of a quoted constant"
#guard refused "(cons '1 (if 'nil (if 't '1) '2))" "IF takes 3 arguments"
#guard refused "(cons '1 (if 'nil (if 't '1 . 2) '2))" "IF takes 3 arguments"
-- `let`: bindings a list of doublets, exactly one body
#guard refused "(cons '1 (if 'nil (let ((x)) x) '2))" "the bindings of"
#guard refused "(cons '1 (if 'nil (let ((x '1 '2)) x) '2))" "the bindings of"
#guard refused "(cons '1 (if 'nil (let ((x '1) . 5) x) '2))" "are not a list"
#guard refused "(cons '1 (if 'nil (let x '1) '2))" "are not a list"
#guard refused "(cons '1 (if 'nil (let ((1 '1)) '2) '2))" "the bindings of"
#guard refused "(cons '1 (if 'nil (let ((x '1))) '2))" "the proper form of a LET"
#guard refused "(cons '1 (if 'nil (let ((x '1)) x x) '2))" "the proper form of a LET"
#guard refused "(cons '1 (if 'nil (let* ((x)) x) '2))" "the bindings of"
#guard refused "(cons '1 (if 'nil (let* x '1) '2))" "are not a list"
-- lambda applications
#guard refused "(cons '1 (if 'nil ((lambda (x) x)) '2))" "takes 1 argument and is passed 0 arguments"
#guard refused "(cons '1 (if 'nil ((lambda (x) x) '1 '2) '2))" "takes 1 argument and is passed 2"
#guard refused "(cons '1 (if 'nil ((lambda (pi) pi) '1) '2))" "not a list of distinct legal variables"
#guard refused "(cons '1 (if 'nil ((lambda (x x) x) '1 '2) '2))" "not a list of distinct legal"
#guard refused "(cons '1 (if 'nil ((lambda x '2) '1) '2))" "not a list of distinct legal"
#guard refused "(cons '1 (if 'nil ((lambda (1) '2) '1) '2))" "not a list of distinct legal"
#guard refused "(cons '1 (if 'nil ((lambda (x) x x) '1) '2))" "must begin with a symbol or a LAMBDA"
#guard refused "(cons '1 (if 'nil ((lambda (x)) '1) '2))" "must begin with a symbol or a LAMBDA"
#guard refused "(cons '1 (if 'nil ((foo (x) x) '1) '2))" "must begin with a symbol or a LAMBDA"
#guard refused "(cons '1 (if 'nil (1 2) '2))" "must begin with a symbol or a LAMBDA"
#guard refused "(cons '1 (if 'nil (\"a\" 2) '2))" "must begin with a symbol or a LAMBDA"
#guard refused "(cons '1 (if 'nil (nil 2) '2))" "must begin with a symbol or a LAMBDA"
#guard refused "(cons '1 (if 'nil (:k 2) '2))" "must begin with a symbol or a LAMBDA"

-- === calls: an undefined function, a wrong number of arguments, a call
-- that does not end in NIL. Values until 2026-12-12: (1 . 2) each. ===
#guard refused "(cons '1 (if 'nil (foo '1) '2))" "the symbol FOO has no definition"
#guard refused "(cons '1 (if 'nil (car '1 '2) '2))" "the evaluator's CAR is not a function of 2 arguments"
#guard refused "(cons '1 (if 'nil (cons '1) '2))" "the evaluator's CONS is not a function of 1 argument"
#guard refused "(cons '1 (if 'nil (car . 1) '2))" "must end in NIL"
#guard refused "(cons '1 (if 'nil (car '1 . 2) '2))" "must end in NIL"
#guard refused "(cons '1 (if 'nil (lambda (x) x) '2))" "the symbol LAMBDA has no definition"
-- a like-named symbol of another package is not the builtin (BUG-017)
-- (the reader gives no such symbol, BUG-035, so the question is put directly)
#guard (callRefusal? { world := World.empty } { package := "ACL2-PC", name := "CAR" } 1).isSome
#guard (callRefusal? { world := World.empty } { name := "CAR" } 1).isNone
-- `list` takes any number of arguments; `-` takes one or two
#guard out "(list)" = "NIL"
#guard out "(list '1 '2 '3)" = "(1 2 3)"
#guard out "(cons (- '1) (- '3 '1))" = "(-1 . 2)"
#guard refused "(cons '1 (if 'nil (- '1 '2 '3) '2))" "the evaluator's - is not a function of 3"
-- every builtin name has SOME accepted argument count, and the pass and the
-- evaluator agree on which: for each count 0..4, the call is accepted by
-- the pass exactly when the evaluator gives it a value
#guard builtinNames.all fun n =>
  (List.range 5).all fun k =>
    let s : Symbol := { name := n }
    let call := SExpr.cons (.atom (.symbol s)) (SExpr.ofList (List.replicate k (intV 0)))
    (callRefusal? { world := World.empty } s k).isNone
      == (evalOpt 5 World.empty {} call).isSome
#guard builtinNames.all fun n =>
  (List.range 5).any fun k => (callRefusal? { world := World.empty } { name := n } k).isNone

-- === a bound variable that is not used (ACL2: "The variable X is not used
-- in the body of the LET expression that binds X"; a lambda application is
-- read as a LET, a LET* as nested LETs). Values until 2026-12-12: 2, 2, 2,
-- 1, (1 . 3). ===
#guard refused "(let ((x '1)) '2)" "the variable [X] is bound but not used"
#guard refused "((lambda (x) '2) '1)" "the variable [X] is bound but not used"
#guard refused "(let* ((x '1) (x '2)) x)" "the variable [X] is bound but not used"
#guard refused "(let* ((x '1) (y '2)) x)" "the variable [Y] is bound but not used"
#guard refused "(cons '1 (if 'nil ((lambda (x) '2) '1) '3))" "the variable [X] is bound but not used"
#guard refused "(let ((x '1) (y '2)) x)" "the variable [Y] is bound but not used"
-- controls: used through a nested binder, rebound and used, used only in a
-- later `let*` value
#guard out "(let ((x '1)) (let ((y x)) y))" = "1"
#guard out "(let* ((x '1) (x (cons x x))) x)" = "(1 . 1)"
#guard out "(let* ((x '1) (y (cons x x))) (cons x y))" = "(1 1 . 1)"
#guard out "(let () '5)" = "5"
#guard out "(let* () '5)" = "5"
-- an open lambda sees the enclosing binding (ACL2 closes it over `y`)
#guard out "(let ((y '2)) ((lambda (x) (cons x y)) '1))" = "(1 . 2)"
#guard out "(let ((x '1) (y '2)) (cons y x))" = "(2 . 1)"
-- shadowing: the inner `x` is the lambda's
#guard out "(let ((x '1)) (cons x ((lambda (x) x) '2)))" = "(1 . 2)"
-- the outer `x` is NOT used: its only occurrence is the rebound one
#guard refused "(let ((x '1)) ((lambda (x) x) '2))" "the variable [X] is bound but not used"

-- === refused here, accepted by ACL2 (BUG-044): what the evaluator does not
-- model is not in the entry language, evaluated or not ===
#guard refused "(cons '1 (if 'nil (and '1 '2) '3))" "the symbol AND has no definition"
#guard refused "(cons '1 (if 'nil *standard-co* '2))" "the symbol *STANDARD-CO*"
#guard refused "(let ((x '1)) (declare (ignore x)) '2)" "declarations are not modelled"
#guard refused "((lambda (x) (declare (ignore x)) '2) '1)" "must begin with a symbol or a LAMBDA"
#guard refused "state" "STATE names a single-threaded object"

-- === `defun` bodies loaded from a `.lisp` book (`World.step`) ===
private def bookWorld (src : String) : Except String World := do
  let forms ← Parse.parseAll src
  let evs ← forms.mapM Event.classify
  World.replay evs
private def bookRefused (src needle : String) : Bool :=
  match bookWorld src with
  | .ok _ => false
  | .error e => (e.splitOn needle).length > 1
private def bookOk (src : String) : Bool := (bookWorld src).toOption.isSome

-- ACL2: "The body of F4 contains a free occurrence of the variable symbol Y"
#guard bookRefused "(defun f4 (x) (cons x y))" "defun F4: the body contains a free occurrence of [Y]"
-- no lazy top-level `if` in a defun (ACL2 rejects this one too)
#guard bookRefused "(defun f11 (x) (if 't x zz))" "defun F11: the body contains a free occurrence of [ZZ]"
-- a non-term in a branch (BUG-043 in a body)
#guard bookRefused "(defun f9 (x) (if (consp x) (cons '1 (if 'nil pi x)) x))"
  "defun F9: the body is not a term: the symbol PI"
#guard bookRefused "(defun f12 (x) (let ((y x)) x))" "the variable [Y] is bound but not used"
-- ACL2: "The formal variable Y is not used in the definition of F5 but is
-- not DECLAREd IGNOREd or IGNORABLE"
#guard bookRefused "(defun f5 (x y) x)" "defun F5: the formal [Y] is not used in the body"
#guard bookOk "(defun f13 (x y) (declare (ignore y)) x)"
#guard bookOk "(defun f13 (x y) (declare (ignorable y)) x)"
#guard bookOk "(defun f13 (x y) (declare (ignorable x y)) x)"
#guard bookOk "(defun f13 (x y) (declare (xargs :guard t) (ignore y)) x)"
#guard bookRefused "(defun f13 (x y) (declare (ignore x y)) x)" "[X] is declared IGNOREd and used"
#guard bookRefused "(defun f13 (x y) (declare (frob y)) x)" "is not one a defun may have"
#guard bookOk "(defun f15 () '1)"
-- recursion: the function is known, with its arity, while its body is read
#guard bookOk "(defun f7 (x) (if (consp x) (f7 (cdr x)) '0))"
#guard bookRefused "(defun f8 (x) (if (consp x) (f8 (cdr x) x) '0))"
  "defun F8: the body is not a term: F8 takes 1 argument but is given 2 arguments"
-- a forward reference is refused (ACL2: "The symbol G6 … has neither a
-- function nor macro definition"), an earlier definition is not
#guard bookRefused "(defun f6 (x) (g6 x)) (defun g6 (x) x)" "defun F6: the body is not a term: the symbol G6"
#guard bookOk "(defun g6 (x) x) (defun f6 (x) (g6 x))"
#guard bookRefused "(defun g6 (x) x) (defun f6 (x) (g6 x x))" "G6 takes 1 argument but is given 2"
-- mutual recursion: every member is known in every body
#guard bookOk "(mutual-recursion
  (defun ev1 (x) (if (consp x) (od1 (cdr x)) 't))
  (defun od1 (x) (if (consp x) (ev1 (cdr x)) 'nil)))"
#guard bookRefused "(mutual-recursion
  (defun ev1 (x) (if (consp x) (od1 (cdr x) x) 't))
  (defun od1 (x) (if (consp x) (ev1 (cdr x)) 'nil)))" "OD1 takes 1 argument but is given 2"
#guard bookRefused "(mutual-recursion (defun ev1 (x) x) (defthm foo (equal x x)))"
  "mutual-recursion: every member must be a defun"
-- … but not outside it
#guard bookRefused "(defun ev1 (x) (if (consp x) (od1 (cdr x)) 't))
  (defun od1 (x) (if (consp x) (ev1 (cdr x)) 'nil))" "defun EV1: the body is not a term: the symbol OD1"
-- inside `local` and `encapsulate` alike
#guard bookRefused "(local (defun f4 (x) (cons x y)))" "defun F4"
#guard bookRefused "(encapsulate () (defun f4 (x) (cons x y)))" "defun F4"
-- refused here, admitted by ACL2 (BUG-044): a body that uses a macro or a
-- function the evaluator does not model
#guard bookRefused "(defun f17 (x) (and x x))" "defun F17: the body is not a term: the symbol AND"
-- the world a book builds is what its forms are checked against
#guard (bookWorld "(defun g6 (x) x)").toOption.map (outIn · "(g6 '5)") = some "5"
#guard (bookWorld "(defun g6 (x) x)").toOption.map (outIn · "(cons '1 (if 'nil (g6) '2))")
  = some "<refused>"
#guard (bookWorld "(defun g6 (x) x)").toOption.map (outIn · "(cons '1 (if 'nil (g7 '1) '2))")
  = some "<refused>"

-- --- STOBJ NAMES (review of 2026-12-12). `state` is not an ordinary
-- variable anywhere; a stobj a book declares is not one at the prompt
-- (ACL2 admits `(defstobj st fld) (defun f32 (st) st)`: in a `defun` body
-- an undeclared user stobj is an ordinary variable). ---
#guard refused "(let ((state '1)) state)" "STATE names a single-threaded object"
#guard refused "((lambda (state) state) '1)" "STATE names a single-threaded object"
#guard refused "(let* ((state '1)) state)" "STATE names a single-threaded object"
#guard refused "(let ((x state)) x)" "STATE names a single-threaded object"
#guard refused "(cons '1 (if 'nil (let ((state '1)) state) '2))" "single-threaded object"
#guard bookRefused "(defun f (state) state)" "defun F: the formal [STATE] names a single-threaded object"
#guard bookRefused "(defun f (x) (let ((state x)) state))" "single-threaded object"
#guard bookOk "(defstobj st fld) (defun f32 (st) st)"
#guard (bookWorld "(defstobj st fld)").toOption.map (outIn · "(let ((st '1)) st)")
  = some "<refused>"
#guard (bookWorld "(defstobj st fld)").toOption.map (outIn · "st") = some "<refused>"
#guard out "(let ((st '1)) st)" = "1"

-- --- IGNORE / IGNORABLE must name formals (ACL2: "The variables of an
-- IGNORE declaration must be introduced in the immediately superior
-- lexical environment") ---
#guard bookRefused "(defun f (x) (declare (ignore y)) x)"
  "defun F: [Y] is declared IGNOREd or IGNORABLE and is not a formal"
#guard bookRefused "(defun f (x) (declare (ignorable y)) x)" "is not a formal"
#guard bookOk "(defun f (x y) (declare (ignorable y)) x)"

-- --- A KEYWORD AS A FORM is a keyword command of ACL2's `ld` (BUG-046);
-- inside a form, and in the branch a top-level `if` chooses, it is the
-- constant ---
#guard refused ":k" "the keyword :K stands as a form"
#guard out "(if 't :k '2)" = ":K"
#guard out "(cons :k '1)" = "(:K . 1)"

-- === THE TRANSLATION (`EntryTerm.translate`; owner ruling 2026-12-12): `let`,
-- `let*` and lambda applications become CLOSED lambda applications, as
-- ACL2's translate makes them (`translate11-let`, `make-lambda-term`). The
-- evaluator has no `LET`; what the entry points evaluate, and what
-- `World.step` stores as a `defun` body, is this translation.
--
-- Each expected term below is what the image returned on 2026-12-12 for
--   (mv-let (erp val)
--     (translate-cmp '<form> t nil nil 'top (w state) (default-state-vars t))
--     (if erp (list :error) val))
-- (the term `:trans` prints; this is translation with `stobjs-out` `t`, as
-- for a theorem, and an independent review got the same terms with
-- `'(nil)`, as for an executable form), fed to `ACL2_CUSTOMIZATION=NONE
-- acl2/saved_acl2 --no-sysinit`. The forms use quoted constants and function names only,
-- so that ACL2's translation differs from the form in nothing but the
-- lambdas; they are open on purpose (the extra formals a closed lambda
-- gets, and their ORDER, are the point), so `translate` is called without
-- the static check, which would refuse a free variable. ===

/-- Is the translation of the one form in `s` exactly the term `want`? -/
private def transIs (s want : String) : Bool :=
  match Parse.parseOne s, Parse.parseOne want with
  | .ok form, .ok term =>
      match translate form with
      | .ok t => t == term
      | .error _ => false
  | _, _ => false

#guard transIs "(let ((x '1)) x)" "((LAMBDA (X) X) '1)"
#guard transIs "(let ((x '1) (y '2)) (cons x y))" "((LAMBDA (X Y) (CONS X Y)) '1 '2)"
#guard transIs "(let ((x (cons a b))) (cons x (cons c (cons a d))))"
  "((LAMBDA (X D A C) (CONS X (CONS C (CONS A D)))) (CONS A B) D A C)"
#guard transIs "(let () (cons a b))" "((LAMBDA (B A) (CONS A B)) B A)"
#guard transIs "(let () '5)" "((LAMBDA NIL '5))"
#guard transIs "(let* () (cons a b))" "(CONS A B)"
#guard transIs "(let* ((x (cons a 'nil)) (y (cons x b))) (cons y (cons x c)))"
  "((LAMBDA (X C B) ((LAMBDA (Y C X) (CONS Y (CONS X C))) (CONS X B) C X)) (CONS A 'NIL) C B)"
#guard transIs "(let* ((x '1) (x (cons x x))) x)" "((LAMBDA (X) ((LAMBDA (X) X) (CONS X X))) '1)"
#guard transIs "(let* ((x a)) (cons x b))" "((LAMBDA (X B) (CONS X B)) A B)"
#guard transIs "((lambda (x) (cons x y)) (cons z 'nil))"
  "((LAMBDA (X Y) (CONS X Y)) (CONS Z 'NIL) Y)"
#guard transIs "((lambda (x y) (cons x y)) y x)" "((LAMBDA (X Y) (CONS X Y)) Y X)"
#guard transIs "((lambda () (cons a b)))" "((LAMBDA (B A) (CONS A B)) B A)"
#guard transIs "(let ((x a)) (let ((y x)) (cons y (cons b x))))"
  "((LAMBDA (X B) ((LAMBDA (Y X B) (CONS Y (CONS B X))) X X B)) A B)"
#guard transIs "(if (let ((x a)) x) (let ((x b)) (cons x a)) 'nil)"
  "(IF ((LAMBDA (X) X) A) ((LAMBDA (X A) (CONS X A)) B A) 'NIL)"
#guard transIs "(let ((x a)) (if x (cons b c) (cons c b)))"
  "((LAMBDA (X C B) (IF X (CONS B C) (CONS C B))) A C B)"
#guard transIs "(let ((x '1)) (cons x '(a b)))" "((LAMBDA (X) (CONS X '(A B))) '1)"
#guard transIs "(let ((x a) (y a)) (cons x (cons y (cons x a))))"
  "((LAMBDA (X Y A) (CONS X (CONS Y (CONS X A)))) A A A)"
#guard transIs "(cons (let ((x a)) x) (let ((a b)) (cons a c)))"
  "(CONS ((LAMBDA (X) X) A) ((LAMBDA (A C) (CONS A C)) B C))"
#guard transIs "(let ((x x)) x)" "((LAMBDA (X) X) X)"
#guard transIs "(let ((x y) (y x)) (cons x y))" "((LAMBDA (X Y) (CONS X Y)) Y X)"
#guard transIs "(let ((x a)) (let ((x (cons x b))) (cons x c)))"
  "((LAMBDA (X C B) ((LAMBDA (X C) (CONS X C)) (CONS X B) C)) A C B)"
#guard transIs "(let ((x (let ((y a)) (cons y b)))) (cons x c))"
  "((LAMBDA (X C) (CONS X C)) ((LAMBDA (Y B) (CONS Y B)) A B) C)"
#guard transIs "(let ((x a)) ((lambda (y) (cons x (cons y z))) b))"
  "((LAMBDA (X Z B) ((LAMBDA (Y Z X) (CONS X (CONS Y Z))) B Z X)) A Z B)"
#guard transIs "(let* ((x a) (y (let ((x (cons x x))) (cons x b)))) (cons x (cons y c)))"
  "((LAMBDA (X C B) ((LAMBDA (Y C X) (CONS X (CONS Y C))) ((LAMBDA (X B) (CONS X B)) (CONS X X) B) C X)) A C B)"
#guard transIs "(let ((x '(let ((y 1)) y))) (cons x (quote (lambda (z) z))))"
  "((LAMBDA (X) (CONS X '(LAMBDA (Z) Z))) '(LET ((Y 1)) Y))"
#guard transIs "(cons a (cons b (cons a (cons c b))))" "(CONS A (CONS B (CONS A (CONS C B))))"
#guard transIs "(equal (car (cons a b)) a)" "(EQUAL (CAR (CONS A B)) A)"

-- what is translated is a term of the evaluator with no `LET` left in it:
-- the same value as before the evaluator's arms were removed
#guard out "(let ((x '1) (y '2)) (cons x y))" = "(1 . 2)"
#guard out "(let ((x '10)) (let ((x '1) (y x)) (cons x y)))" = "(1 . 10)"
#guard out "(let ((x '10)) (cons x (let* ((x '1) (y x)) (cons x y))))" = "(10 1 . 1)"
#guard out "(let* ((x '1) (y (cons x x)) (x (cons y x))) x)" = "((1 . 1) . 1)"
-- a quoted `let` is data, not a form
#guard out "(car '(let ((x 1)) x))" = "LET"
-- malformed shapes are errors of `translate` too (the check refuses them first)
#guard (Parse.parseOne "(let ((x '1)) x x)").toOption.map (fun f => (translate f).toOption.isNone)
  = some true
#guard (Parse.parseOne "(let ((x)) x)").toOption.map (fun f => (translate f).toOption.isNone)
  = some true
#guard (Parse.parseOne "((lambda (x x) x) '1 '2)").toOption.map
  (fun f => (translate f).toOption.isNone) = some true
#guard (Parse.parseOne "((lambda (x) x) '1 '2)").toOption.map
  (fun f => (translate f).toOption.isNone) = some true
-- a `defun` body is stored translated (ACL2's stored body is the same term)
#guard (bookWorld "(defun f (a) (let ((x (cons a a))) (cons x a)))").toOption.map
    (fun w => (w.defs.get? { name := "F" }).map fun d => toString d.2)
  = some (some "((LAMBDA (X A) (CONS X A)) (CONS A A) A)")
#guard (bookWorld "(defun f (a) (let ((x (cons a a))) (cons x a)))").toOption.map
    (outIn · "(f '1)") = some "((1 . 1) . 1)"
