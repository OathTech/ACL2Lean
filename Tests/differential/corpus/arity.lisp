; Differential corpus: ARITY — a call with the wrong number of arguments.
; ACL2's translate rejects it ("MY-LEN takes 1 argument but in the call
; (MY-LEN) it is given no arguments"). Our evaluator returns nothing: it
; binds a world definition's formals (`bindArgs`) only when there are as
; many actuals as formals, and a builtin has no entry at another arity. So
; `bindArgs`' value on lists of unequal length (a partial environment) is
; never the meaning of a call. Pinned 2026-12-11 (second refusal batch);
; evaluated in the `simple` book world (my-len: 1 formal, my-app: 2).
;@world simple

;@ refuse
(my-len)
;@ refuse
(my-len '(1 2) '(3))
;@ refuse
(my-app '(1 2))
;@ refuse
(my-app '(1) '(2) '(3))
;@ refuse
(my-app)
; … nested: the inner call is the ill-formed one
;@ refuse
(my-len (my-app '(1 2)))
;@ refuse
(cons (my-len) '1)
; builtins
;@ refuse
(car '(1 2) '7)
;@ refuse
(cons '1)
;@ refuse
(binary-+ '1 '2 '3)
;@ refuse
(consp)
; controls
;@ match
(my-len '(1 2))
;@ match
(my-app '(1 2) '(3))
