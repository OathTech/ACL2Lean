; Differential corpus: LET / LET* through translation. Since 2026-12-12 the
; evaluator has no LET arm: the entry points translate a binding form to a
; closed lambda application the way ACL2's translate11-let does (the lambda's
; formals are extended by the body's other free variables, which are passed
; through), and a defun body is stored translated. These forms pin the VALUES
; against ACL2; the translated TERMS are pinned against `:trans` output in
; Tests/EntryTermTest.lean.
;@world let-bodies

; free variables of the body reach the enclosing binding
;@ match
(let ((x '1)) (let ((y '2)) (cons x y)))
;@ match
(let ((x '1) (y '2)) (let ((z (cons x y))) (cons z (cons y x))))
; parallel binding: the actuals see the OUTER bindings
;@ match
(let ((x '1) (y '2)) (let ((x y) (y x)) (cons x y)))
; sequential binding
;@ match
(let ((x '1) (y '2)) (cons x (let* ((x y) (y x)) (cons x y))))
;@ match
(let ((x '10)) (cons x (let* ((x '1) (y x)) (cons x y))))
;@ match
(let* ((x '1) (y (cons x x)) (z (cons y x))) (cons z (cons y x)))
; shadowing, and the outer binding restored after the inner form
;@ match
(let ((x '1)) (cons (let ((x '2)) x) x))
; no bindings: the body's free variables still pass through
;@ match
(let ((x '1)) (cons x (let () x)))
;@ match
(let ((x '1)) (cons x (let* () x)))
; in an IF: test, and both branches
;@ match
(let ((x 'nil)) (if (let ((y x)) y) '1 (let ((z '2)) (cons z x))))
;@ match
(if (let ((x '1)) x) (let ((y '2)) y) '3)
; inside a lambda body, and a lambda inside a LET body
;@ match
((lambda (a) (let ((b (cons a a))) (cons b a))) '1)
;@ match
(let ((a '1)) ((lambda (b) (let ((c (cons a b))) (cons c b))) '2))
; in an argument position of a builtin
;@ match
(binary-+ (let ((x '2)) (binary-* x x)) (let* ((x '3) (y x)) (binary-* x y)))
; defun bodies with LET / LET* (stored translated)
;@ match
(lt-pair '1)
;@ match
(lt-seq '1 '2)
;@ match
(lt-shadow '1)
;@ match
(lt-len '(a b c))
;@ match
(lt-swap '1 '2)
;@ match
(let ((x (lt-pair '1))) (lt-swap x (lt-len x)))
; a quoted LET form is data
;@ match
'(let ((x 1)) x)
; refused by both: not a closed term, an unused binding, a bad binding list
;@ refuse
(let ((x y)) x)
;@ refuse
(let ((x '1) (y '2)) x)
;@ refuse
(let* ((x '1) (y '2)) x)
;@ refuse
(let ((x '1) (x '2)) x)
