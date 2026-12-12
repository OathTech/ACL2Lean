; LEGAL VARIABLES (owner ruling 2026-12-12; `legalVariable` in
; ACL2Lean/EvalOpt.lean is ACL2's `legal-variablep`). One predicate decides
; what may be BOUND and what is LOOKED UP in the environment.
;
; Observed in acl2/saved_acl2, 2026-12-12:
;   (legal-variablep 'x) = T, likewise car, rest, max, x*, *x, x&;
;   NIL for t, nil, pi, most-positive-fixnum, +, =, fill, *c*, *, &rest, &.
;   (let ((pi '1)) pi): "attempts to bind PI, which belongs to the list
;     *common-lisp-specials-and-constants* of symbols from the main Lisp
;     package";
;   pi: "The symbol PI is being used as a variable or constant symbol but
;     does not have the proper syntax";
;   *c*: "The symbol *C* (in package "ACL2") has the syntax of a constant,
;     but has not been defined";
;   &rest: "Such names must not start with ampersands".

; READING a bare symbol that is neither T/NIL nor a legal variable: both
; decline. (Until 2026-12-12 each of these was NIL here: an unbound
; "variable".)
;@ refuse
pi
;@ refuse
most-positive-fixnum
;@ refuse
*c*
;@ refuse
&rest
;@ refuse
(cons '1 pi)
;@ refuse
(if 't *c* '2)
; ... except in the untaken branch of a TOP-LEVEL `if`. This row matches
; only because of a special case in ACL2: `trans-eval0` (translate.lisp)
; evaluates the test of a top-level 4-element `if` and translates only the
; chosen branch. Anywhere else ACL2 rejects the whole term (BUG-043, below).
;@ match
(if 'nil pi '2)
;@ match
(quote pi)
; T and NIL are constants
;@ match
t
;@ match
nil
;@ match
(cons t nil)

; BINDING: controls. Main-Lisp-package names that are NOT in
; *common-lisp-specials-and-constants* are legal variables.
;@ match
(let ((max '1)) max)
;@ match
(let ((rest '1) (car '2)) (cons rest car))
;@ match
((lambda (list) list) '1)

; BINDING every member of *common-lisp-specials-and-constants*, in the
; list's order (122 names, as the image prints the list; BUG-038, fixed
; 2026-12-12: the unstarred ones evaluated to 1 here). Both decline each.

;@ refuse
(let ((* '1)) *)
;@ refuse
(let ((** '1)) **)
;@ refuse
(let ((*** '1)) ***)
;@ refuse
(let ((*break-on-signals* '1)) *break-on-signals*)
;@ refuse
(let ((*compile-file-pathname* '1)) *compile-file-pathname*)
;@ refuse
(let ((*compile-file-truename* '1)) *compile-file-truename*)
;@ refuse
(let ((*compile-print* '1)) *compile-print*)
;@ refuse
(let ((*compile-verbose* '1)) *compile-verbose*)
;@ refuse
(let ((*debug-io* '1)) *debug-io*)
;@ refuse
(let ((*debugger-hook* '1)) *debugger-hook*)
;@ refuse
(let ((*default-pathname-defaults* '1)) *default-pathname-defaults*)
;@ refuse
(let ((*error-output* '1)) *error-output*)
;@ refuse
(let ((*features* '1)) *features*)
;@ refuse
(let ((*gensym-counter* '1)) *gensym-counter*)
;@ refuse
(let ((*load-pathname* '1)) *load-pathname*)
;@ refuse
(let ((*load-print* '1)) *load-print*)
;@ refuse
(let ((*load-truename* '1)) *load-truename*)
;@ refuse
(let ((*load-verbose* '1)) *load-verbose*)
;@ refuse
(let ((*macroexpand-hook* '1)) *macroexpand-hook*)
;@ refuse
(let ((*modules* '1)) *modules*)
;@ refuse
(let ((*package* '1)) *package*)
;@ refuse
(let ((*print-array* '1)) *print-array*)
;@ refuse
(let ((*print-base* '1)) *print-base*)
;@ refuse
(let ((*print-case* '1)) *print-case*)
;@ refuse
(let ((*print-circle* '1)) *print-circle*)
;@ refuse
(let ((*print-escape* '1)) *print-escape*)
;@ refuse
(let ((*print-gensym* '1)) *print-gensym*)
;@ refuse
(let ((*print-length* '1)) *print-length*)
;@ refuse
(let ((*print-level* '1)) *print-level*)
;@ refuse
(let ((*print-lines* '1)) *print-lines*)
;@ refuse
(let ((*print-miser-width* '1)) *print-miser-width*)
;@ refuse
(let ((*print-pprint-dispatch* '1)) *print-pprint-dispatch*)
;@ refuse
(let ((*print-pretty* '1)) *print-pretty*)
;@ refuse
(let ((*print-radix* '1)) *print-radix*)
;@ refuse
(let ((*print-readably* '1)) *print-readably*)
;@ refuse
(let ((*print-right-margin* '1)) *print-right-margin*)
;@ refuse
(let ((*query-io* '1)) *query-io*)
;@ refuse
(let ((*random-state* '1)) *random-state*)
;@ refuse
(let ((*read-base* '1)) *read-base*)
;@ refuse
(let ((*read-default-float-format* '1)) *read-default-float-format*)
;@ refuse
(let ((*read-eval* '1)) *read-eval*)
;@ refuse
(let ((*read-suppress* '1)) *read-suppress*)
;@ refuse
(let ((*readtable* '1)) *readtable*)
;@ refuse
(let ((*standard-input* '1)) *standard-input*)
;@ refuse
(let ((*standard-output* '1)) *standard-output*)
;@ refuse
(let ((*terminal-io* '1)) *terminal-io*)
;@ refuse
(let ((*trace-output* '1)) *trace-output*)
;@ refuse
(let ((+ '1)) +)
;@ refuse
(let ((++ '1)) ++)
;@ refuse
(let ((+++ '1)) +++)
;@ refuse
(let ((- '1)) -)
;@ refuse
(let ((/ '1)) /)
;@ refuse
(let ((// '1)) //)
;@ refuse
(let ((/// '1)) ///)
;@ refuse
(let ((array-dimension-limit '1)) array-dimension-limit)
;@ refuse
(let ((array-rank-limit '1)) array-rank-limit)
;@ refuse
(let ((array-total-size-limit '1)) array-total-size-limit)
;@ refuse
(let ((boole-1 '1)) boole-1)
;@ refuse
(let ((boole-2 '1)) boole-2)
;@ refuse
(let ((boole-and '1)) boole-and)
;@ refuse
(let ((boole-andc1 '1)) boole-andc1)
;@ refuse
(let ((boole-andc2 '1)) boole-andc2)
;@ refuse
(let ((boole-c1 '1)) boole-c1)
;@ refuse
(let ((boole-c2 '1)) boole-c2)
;@ refuse
(let ((boole-clr '1)) boole-clr)
;@ refuse
(let ((boole-eqv '1)) boole-eqv)
;@ refuse
(let ((boole-ior '1)) boole-ior)
;@ refuse
(let ((boole-nand '1)) boole-nand)
;@ refuse
(let ((boole-nor '1)) boole-nor)
;@ refuse
(let ((boole-orc1 '1)) boole-orc1)
;@ refuse
(let ((boole-orc2 '1)) boole-orc2)
;@ refuse
(let ((boole-set '1)) boole-set)
;@ refuse
(let ((boole-xor '1)) boole-xor)
;@ refuse
(let ((call-arguments-limit '1)) call-arguments-limit)
;@ refuse
(let ((char-code-limit '1)) char-code-limit)
;@ refuse
(let ((double-float-epsilon '1)) double-float-epsilon)
;@ refuse
(let ((double-float-negative-epsilon '1)) double-float-negative-epsilon)
;@ refuse
(let ((internal-time-units-per-second '1)) internal-time-units-per-second)
;@ refuse
(let ((lambda-list-keywords '1)) lambda-list-keywords)
;@ refuse
(let ((lambda-parameters-limit '1)) lambda-parameters-limit)
;@ refuse
(let ((least-negative-double-float '1)) least-negative-double-float)
;@ refuse
(let ((least-negative-long-float '1)) least-negative-long-float)
;@ refuse
(let ((least-negative-normalized-double-float '1)) least-negative-normalized-double-float)
;@ refuse
(let ((least-negative-normalized-long-float '1)) least-negative-normalized-long-float)
;@ refuse
(let ((least-negative-normalized-short-float '1)) least-negative-normalized-short-float)
;@ refuse
(let ((least-negative-normalized-single-float '1)) least-negative-normalized-single-float)
;@ refuse
(let ((least-negative-short-float '1)) least-negative-short-float)
;@ refuse
(let ((least-negative-single-float '1)) least-negative-single-float)
;@ refuse
(let ((least-positive-double-float '1)) least-positive-double-float)
;@ refuse
(let ((least-positive-long-float '1)) least-positive-long-float)
;@ refuse
(let ((least-positive-normalized-double-float '1)) least-positive-normalized-double-float)
;@ refuse
(let ((least-positive-normalized-long-float '1)) least-positive-normalized-long-float)
;@ refuse
(let ((least-positive-normalized-short-float '1)) least-positive-normalized-short-float)
;@ refuse
(let ((least-positive-normalized-single-float '1)) least-positive-normalized-single-float)
;@ refuse
(let ((least-positive-short-float '1)) least-positive-short-float)
;@ refuse
(let ((least-positive-single-float '1)) least-positive-single-float)
;@ refuse
(let ((long-float-epsilon '1)) long-float-epsilon)
;@ refuse
(let ((long-float-negative-epsilon '1)) long-float-negative-epsilon)
;@ refuse
(let ((most-negative-double-float '1)) most-negative-double-float)
;@ refuse
(let ((most-negative-fixnum '1)) most-negative-fixnum)
;@ refuse
(let ((most-negative-long-float '1)) most-negative-long-float)
;@ refuse
(let ((most-negative-short-float '1)) most-negative-short-float)
;@ refuse
(let ((most-negative-single-float '1)) most-negative-single-float)
;@ refuse
(let ((most-positive-double-float '1)) most-positive-double-float)
;@ refuse
(let ((most-positive-fixnum '1)) most-positive-fixnum)
;@ refuse
(let ((most-positive-long-float '1)) most-positive-long-float)
;@ refuse
(let ((most-positive-short-float '1)) most-positive-short-float)
;@ refuse
(let ((most-positive-single-float '1)) most-positive-single-float)
;@ refuse
(let ((multiple-values-limit '1)) multiple-values-limit)
;@ refuse
(let ((nil '1)) nil)
;@ refuse
(let ((pi '1)) pi)
;@ refuse
(let ((short-float-epsilon '1)) short-float-epsilon)
;@ refuse
(let ((short-float-negative-epsilon '1)) short-float-negative-epsilon)
;@ refuse
(let ((single-float-epsilon '1)) single-float-epsilon)
;@ refuse
(let ((single-float-negative-epsilon '1)) single-float-negative-epsilon)
;@ refuse
(let ((t '1)) t)
;@ refuse
(let ((replace '1)) replace)
;@ refuse
(let ((fill '1)) fill)
;@ refuse
(let ((character '1)) character)
;@ refuse
(let ((= '1)) =)
;@ refuse
(let ((break '1)) break)
;@ refuse
(let ((prin1 '1)) prin1)

; FREE VARIABLE at the prompt (BUG-042, open). ACL2 rejects a form that has
; a free variable ("Global variables, such as X, are not allowed"), and the
; check is STATIC: `trans-eval1` (translate.lisp) asks for `(all-vars term)`
; of the whole translated term before evaluating anything, so a free
; variable in a branch that would not be taken is rejected too. The one
; exception is a top-level 4-element `if`: `trans-eval0` evaluates its test
; and goes on with the chosen branch alone, recursively. The evaluator
; reads an unbound legal variable as NIL (the default of the total
; valuation an environment denotes), only where it is evaluated, and the
; `eval` entry points evaluate in the empty environment.
;@ known-bug bug:BUG-042 lean NIL
x
;@ known-bug bug:BUG-042 lean (NIL . 1)
(cons x '1)
;@ known-bug bug:BUG-042 lean (1)
(let ((x '1)) (cons x y))
; not at top level, in a branch that is not taken: ACL2 still rejects
;@ known-bug bug:BUG-042 lean (1 . 2)
(cons '1 (if 'nil zz '2))
;@ known-bug bug:BUG-042 lean 1
(let ((y '1)) (if 'nil x y))
;@ known-bug bug:BUG-042 lean 1
((lambda (y) (if 'nil zz y)) '1)
;@ known-bug bug:BUG-042 lean (1 . 3)
(cons '1 (if (consp '1) zz '3))
; the top-level `if` special case: the untaken branch is never translated
;@ match
(if 'nil zz '2)
;@ match
(if (consp '1) zz '3)
;@ match
(if 't (if 'nil zz '3) zz)

; A NON-TERM IN AN UNTAKEN BRANCH (BUG-043, open). ACL2's translate rejects
; the whole form when any part of it is not a term: a symbol that is neither
; a constant nor a legal variable, or an illegal binder. The evaluator looks
; only at what it evaluates, so these have a value here. (`(if 'nil pi '2)`
; above matches only through the top-level `if` special case.)
;@ known-bug bug:BUG-043 lean (1 . 2)
(cons '1 (if 'nil pi '2))
;@ known-bug bug:BUG-043 lean 1
(let ((x '1)) (if 't x pi))
;@ known-bug bug:BUG-043 lean (1 . 2)
(cons '1 (if 'nil (let ((pi '1)) pi) '2))
;@ known-bug bug:BUG-043 lean (1 . 2)
(cons '1 (if 'nil (let ((x '1) (x '2)) x) '2))
