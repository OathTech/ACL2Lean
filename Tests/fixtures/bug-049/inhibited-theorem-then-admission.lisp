(in-package "ACL2")

; BUG-049 fixture source. Captured with the fork at 2eb34cfbbf (before the
; fix) into inhibited-theorem-then-admission.2eb34cfbbf.log: INH's proof is
; inhibited, and the next proof in the log is the admission of WALK, whose
; steps and (:QED) close INH's block.

(with-output :off prove
  (defthm inh
    (equal (cdr (cons x y)) y)))

(defun walk (x y)
  (declare (xargs :measure (acl2-count x)))
  (if (consp x)
      (walk (cdr x) (cons y y))
    (if (equal (car (cons y x)) y) 0 (walk x y))))
