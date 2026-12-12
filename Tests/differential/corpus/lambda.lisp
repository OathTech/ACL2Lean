; Differential corpus: LAMBDA APPLICATIONS — ACL2's internal binding form.
; `let`/`mv-let` TRANSLATE to ((LAMBDA (formals) body) actuals), and the
; replay path consumes translated terms, so the interpreter's lambda
; semantics are load-bearing for every replayed statement over a world whose
; defun bodies bind locals (S2 arc, 2026-07-24). Raw lambda applications are
; legal ACL2 top-level input, so the semantics pin differentially.
; SEMANTICS (header corrected per S2 audit F5/F6, 2026-07-25): our arm
; evaluates the actuals in the OUTER env and the body in the outer env
; EXTENDED by formals↦values. ACL2's own ev-rec uses a FRESH alist
; (translate.lisp: (pairlis$ formals args)) — but ACL2 only ever sees
; TRANSLATED lambdas, which lambda-to-let/make-lambda-term CLOSE over
; their lexical scope ("lambdas must be closed in ACL2"). We consume the
; surface form WITHOUT translating, so an open inner body IS observable
; to us, and the extension is what reproduces translate's closure: the
; nested entry below is exactly the discriminating pin (extension ⇒ 15,
; matching ACL2 after ITS translate closes the inner lambda; a fresh env
; gives 10). The other entries have closed bodies and pass under either
; semantics — the nested pin is the one carrying the decision.

;@ match
((lambda (y) (binary-* y y)) '3)

;@ match
((lambda (x y) (cons x y)) '1 '2)

;@ match
((lambda (y) y) 'a)

; parallel binding: both actuals see the outer scope, not each other
;@ match
((lambda (x y) (cons y x)) '1 '2)

; nested lambda application (let inside let after translation)
;@ match
((lambda (y) ((lambda (z) (binary-+ y z)) (binary-* y '2))) '5)

; formal shadows a builtin fn name in VALUE position (namespaces are
; separate: CAR the formal vs car the function)
;@ match
((lambda (car) (cons car car)) '7)

; the surface macro and its translation agree
;@ match
(let ((y '3)) (binary-* y y))

;@ match
(let ((x '1) (y '2)) (cons x y))

; quoted lambda-looking constant is NOT an application — stays inert data
;@ match
(quote (lambda (y) y))

; DUPLICATE bound variable (BUG-018, S2 audit 2026-07-25; FIXED 2026-12-11):
; ACL2's translate REFUSES both spellings ("improper let expression … binds
; X, which occurs more than once"). We evaluated both, and they disagreed
; (lambda arm first-formal-wins ⇒ 1; surface LET fold last-binding-wins ⇒
; 2); both are refused: the lambda by the evaluator (`lamFormals?`), the
; `let` at the entry points before it is translated (`letBindersOk`).
;@ refuse
((lambda (x x) x) '1 '2)
;@ refuse
(let ((x '1) (x '2)) x)
;@ refuse
((lambda (x y x) y) '1 '2 '3)

; Binding T or NIL (FIXED 2026-12-11): ACL2 refuses ("attempts to bind T,
; which has the syntax of a constant"). We bound T, so `(let ((t '5)) t)`
; was 5; the evaluator now returns nothing.
;@ refuse
(let ((t '5)) t)
;@ refuse
(let* ((t '5)) t)
;@ refuse
((lambda (t) t) '5)
;@ refuse
(let ((x '1) (t '5)) x)
;@ refuse
(let ((nil '5)) nil)
;@ refuse
((lambda (nil) '7) '5)
; controls: shadowing by NESTING is not a duplicate, and binders that are
; neither T nor NIL still bind
;@ match
((lambda (x) (cons x ((lambda (x) x) '2))) '1)
;@ match
(let ((tt '5) (nill '6)) (cons tt nill))

; Binding a name with the syntax of a CONSTANT (`*…*`, including `*` and
; `**`) or of a LAMBDA KEYWORD (`&…`) (FIXED 2026-12-11, second batch): ACL2
; refuses ("attempts to bind *C*, which has the syntax of a constant";
; "attempts to bind &REST, which is a lambda keyword"). We bound them: each
; of these was 1. The evaluator now returns nothing (`legalVariable`).
;@ refuse
(let ((*c* '1)) *c*)
;@ refuse
(let* ((*c* '1)) *c*)
;@ refuse
((lambda (*c*) *c*) '1)
;@ refuse
(let ((* '1)) *)
;@ refuse
(let ((** '1)) **)
;@ refuse
(let ((x '2) (*a*b* '1)) x)
;@ refuse
(let ((&rest '1)) &rest)
;@ refuse
(let* ((&rest '1)) &rest)
;@ refuse
((lambda (&rest) &rest) '1)
;@ refuse
((lambda (x &optional) x) '1 '2)
;@ refuse
(let ((& '1)) &)
;@ refuse
(let ((&foo '1)) &foo)
; controls: a `*` at one end only, or an `&` that is not first, is an
; ordinary variable name in ACL2 too
;@ match
(let ((*x '1)) *x)
;@ match
(let ((x* '1)) x*)
;@ match
(let ((a*b '1) (a&b '2) (x& '3)) (cons a*b (cons a&b x&)))
;@ match
((lambda (*x x*) (cons *x x*)) '1 '2)
; BUG-038 (FIXED 2026-12-12): ACL2 also refuses a binder from its list of
; Common Lisp specials and constants ("attempts to bind PI, which belongs to
; the list *common-lisp-specials-and-constants* of symbols from the main Lisp
; package"). Each of these was 1 here; the evaluator now returns nothing
; (`legalVariable`). The whole list is in legal-variable.lisp.
;@ refuse
(let ((pi '1)) pi)
;@ refuse
((lambda (pi) pi) '1)
;@ refuse
(let ((most-positive-fixnum '1)) most-positive-fixnum)

; ARITY of a lambda application (pinned 2026-12-11): the wrong number of
; actuals is refused by both, never a partial binding
;@ refuse
((lambda (x y) x) '1)
;@ refuse
((lambda (x) x) '1 '2)

; lambda carrying a DECLARE form: legal ACL2 (lambda-to-let accepts length
; ≥ 3), unmodeled by our exact-3-shape arm — masquerade gap, documented
;@ unsupported
((lambda (x) (declare (ignore x)) 'a) '1)
