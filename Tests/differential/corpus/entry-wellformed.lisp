; Differential corpus: the STATIC well-formedness pass of the entry points
; (`ACL2Lean/EntryTerm.lean`; owner ruling 2026-12-12; BUG-042, BUG-043).
;
; ACL2 translates a form before it evaluates it, and translation fails if any
; part of the form is not a term, evaluated or not. `evalOpt` looks only at
; what it evaluates, so until 2026-12-12 each `refuse` row below whose fault
; sits in a branch that is not taken had a value here (`(1 . 2)` for most).
; The free-variable and non-variable-symbol rows are in legal-variable.lisp.
; Every class is one `translate11` (acl2/translate.lisp) branches on.

; --- CALLS: an undefined function, a wrong number of arguments, a call that
; does not end in NIL, a head that is neither a symbol nor a lambda ---
;@ refuse
(cons '1 (if 'nil (foo '1) '2))
;@ refuse
(cons '1 (if 'nil (car '1 '2) '2))
;@ refuse
(cons '1 (if 'nil (cons '1) '2))
;@ refuse
(cons '1 (if 'nil (car . 1) '2))
;@ refuse
(cons '1 (if 'nil (car '1 . 2) '2))
;@ refuse
(cons '1 (if 'nil (1 2) '2))
;@ refuse
(cons '1 (if 'nil ("a" 2) '2))
;@ refuse
(cons '1 (if 'nil (nil 2) '2))
;@ refuse
(cons '1 (if 'nil (:k 2) '2))
;@ refuse
(cons '1 (if 'nil (lambda (x) x) '2))
;@ refuse
(cons '1 (if 'nil ((foo (x) x) '1) '2))
; controls
;@ match
(cons '1 (if 'nil (car '(1)) '2))
;@ match
(list)
;@ match
(list '1 '2 '3)
;@ match
(cons (- '1) (- '3 '1))

; --- QUOTE and IF: `(quote x)` exactly; `if` has three arguments ---
;@ refuse
(cons '1 (if 'nil (quote 1 2) '2))
;@ refuse
(cons '1 (if 'nil (quote) '2))
;@ refuse
(cons '1 (if 'nil (if 't '1) '2))
;@ refuse
(cons '1 (if 'nil (if 't '1 '2 '3) '2))
; controls: constants are terms wherever they are
;@ match
(cons '1 (if 'nil :k '2))
;@ match
(cons '1 (if 'nil t '2))
;@ match
(cons '1 (if 'nil nil '2))
;@ match
(cons 1 (cons "a" (cons #\a 'x)))

; --- LET / LET*: the bindings a list of (variable value) pairs, one body ---
;@ refuse
(cons '1 (if 'nil (let ((x)) x) '2))
;@ refuse
(cons '1 (if 'nil (let ((x '1 '2)) x) '2))
;@ refuse
(cons '1 (if 'nil (let ((x '1) . 5) x) '2))
;@ refuse
(cons '1 (if 'nil (let x '1) '2))
;@ refuse
(cons '1 (if 'nil (let ((1 '1)) '2) '2))
;@ refuse
(cons '1 (if 'nil (let ((x '1))) '2))
;@ refuse
(cons '1 (if 'nil (let ((x '1)) x x) '2))
;@ refuse
(cons '1 (if 'nil (let* ((x)) x) '2))
;@ refuse
(cons '1 (if 'nil (let* x '1) '2))
; controls
;@ match
(let () '5)
;@ match
(let* () '5)
;@ match
(let ((x '1) (y '2)) (cons y x))
;@ match
(let* ((x '1) (y (cons x x))) (cons x y))
;@ match
(let* ((x '1) (x (cons x x))) x)

; --- LAMBDA applications: formals distinct legal variables, as many actuals
; as formals, one body ---
;@ refuse
(cons '1 (if 'nil ((lambda (x) x)) '2))
;@ refuse
(cons '1 (if 'nil ((lambda (x) x) '1 '2) '2))
;@ refuse
(cons '1 (if 'nil ((lambda (pi) pi) '1) '2))
;@ refuse
(cons '1 (if 'nil ((lambda (x x) x) '1 '2) '2))
;@ refuse
(cons '1 (if 'nil ((lambda x '2) '1) '2))
;@ refuse
(cons '1 (if 'nil ((lambda (1) '2) '1) '2))
;@ refuse
(cons '1 (if 'nil ((lambda (x) x x) '1) '2))
;@ refuse
(cons '1 (if 'nil ((lambda (x)) '1) '2))
; controls: an open lambda sees the enclosing binding (ACL2 reads the
; application as a LET and closes the lambda over `y`); shadowing
;@ match
(let ((y '2)) ((lambda (x) (cons x y)) '1))
;@ match
(let ((x '1)) (cons x ((lambda (x) x) '2)))

; --- A BOUND VARIABLE THAT IS NOT USED. ACL2: "The variable X is not used in
; the body of the LET expression that binds X. But X is not declared IGNOREd
; or IGNORABLE" (translate11-let; a lambda application is read as a LET, a
; LET* as nested LETs). Until 2026-12-12 these evaluated here, taken or not:
; 2, 2, 2, 1, 1, (1 . 3), 2. ---
;@ refuse
(let ((x '1)) '2)
;@ refuse
((lambda (x) '2) '1)
;@ refuse
(let* ((x '1) (x '2)) x)
;@ refuse
(let* ((x '1) (y '2)) x)
;@ refuse
(let ((x '1) (y '2)) x)
;@ refuse
(cons '1 (if 'nil ((lambda (x) '2) '1) '3))
; the outer `x` is not used: the only occurrence is the lambda's own
;@ refuse
(let ((x '1)) ((lambda (x) x) '2))
; control: used through a nested binder
;@ match
(let ((x '1)) (let ((y x)) y))

; --- THE TOP-LEVEL `if` (trans-eval0): the test is translated and evaluated,
; then only the chosen branch, recursively; the other branch is never read,
; whatever it is. (The free-variable and `pi` rows are in
; legal-variable.lisp.) ---
;@ match
(if 't '1 (1 2 3))
;@ match
(if 't '1 (foo))
;@ match
(if 'nil (let ((x '1)) '2) '3)
;@ match
(if 't (if 'nil (car '1 '2) '3) (quote))
; trans-eval0 macroexpands first, and `(let* () body)` expands to `body`
;@ match
(let* () (if 'nil zz '2))
;@ match
(let* () (let* () (if 'nil (foo) '2)))
; the test is a form like any other, and so is the chosen branch
;@ refuse
(if zz '1 '2)
;@ refuse
(if (cons '1 (if 'nil zz '2)) '1 '2)
;@ refuse
(if 't zz '2)
;@ refuse
(if 't (cons '1 (if 'nil (foo) '2)) '3)
; only a 4-element `if` is special
;@ refuse
(if 't '1)
;@ refuse
(if 't '1 '2 '3)
; and only at top level: under `let` (which is not a macro) or as an argument
; the whole form is translated
;@ refuse
(let () (if 'nil zz '2))
;@ refuse
(cons (if 'nil zz '2) '1)
;@ refuse
(let ((x (if 'nil zz '1))) x)

; --- REFUSED HERE, EVALUATED BY ACL2 (BUG-044). The pass refuses a form that
; mentions something the evaluator does not model (a macro, a function, a
; defined constant), whether or not the mention is evaluated: such a form is
; not in the entry language. Until 2026-12-12 these three had ACL2's value
; here, by never being looked at. ---
;@ known-bug bug:BUG-044 lean <refused>
(cons '1 (if 'nil (and '1 '2) '3))
;@ known-bug bug:BUG-044 lean <refused>
(cons '1 (if 'nil *standard-co* '2))
;@ known-bug bug:BUG-044 lean <refused>
(cons '1 (if 'nil (binary-append '(1) '(2)) '3))
; declarations in a LET or a lambda are not modelled (no value here before
; the pass either)
;@ unsupported
(let ((x '1)) (declare (ignore x)) '2)
;@ unsupported
((lambda (x) (declare (ignore x)) '2) '1)
; the stobj `state` is not modelled: ACL2 prints <state>; here it is a free
; variable (it read as NIL until 2026-12-12)
;@ unsupported
state
; ACL2 rejects `state` where an ordinary object is expected ((NIL . 1) here
; until 2026-12-12), and an ordinary object where `state` is: binding it
; ("The ordinary object '1 is being used where the single-threaded object
; STATE was expected"; each of these was 1 here until the review of
; 2026-12-12, `state` being a legal variable)
;@ refuse
(cons state '1)
;@ refuse
(let ((x state)) x)
;@ refuse
(let ((state '1)) state)
;@ refuse
((lambda (state) state) '1)
;@ refuse
(let* ((state '1)) state)
;@ refuse
(cons '1 (if 'nil (let ((state '1)) state) '2))
; `let*` with a declaration and no bindings still expands to its body in ACL2
;@ unsupported
(let* () (declare (ignorable)) (if 'nil zz '2))

; --- A KEYWORD AS A FORM is a keyword COMMAND to ACL2's `ld`, not a term:
; "Unrecognized keyword command :K". It printed :K here until 2026-12-12
; (BUG-046: a command that exists, such as `:cons 1 2`, reads the following
; forms as its arguments, which no row can hold). Inside a form, and in the
; branch a top-level `if` chooses, a keyword is the constant. ---
;@ refuse
:k
;@ match
(if 't :k '2)
;@ match
(cons :k '1)
