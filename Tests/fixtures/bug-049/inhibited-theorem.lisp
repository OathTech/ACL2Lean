(in-package "ACL2")

; BUG-049 fixture source (the shape recorded in docs/BUGS.md). Captured with
; the fork at 2eb34cfbbf (before the fix) into
; inhibited-theorem.2eb34cfbbf.log: INH's proof is inhibited, so the log has
; (:DEFTHM INH ...) with no :STEP and no (:QED), and AFTER-INH's Goal step
; begins with INH's CAR-CONS rewrite step.

(with-output :off prove
  (defthm inh
    (equal (car (cons x y)) x)))

(defthm after-inh
  (equal (cdr (cons x y)) y))
