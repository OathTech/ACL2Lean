(in-package "ACL2")

; BUG-049 fixture source. Captured with the fork at 2eb34cfbbf (before the
; fix) into inhibited-admission.2eb34cfbbf.log: the admission of WALK is
; proved in the waterfall with proof output inhibited, so the log has no
; record of that proof and AFTER-WALK's Goal step begins with its rewrite
; steps.

(with-output :off prove
  (defun walk (x y)
    (declare (xargs :measure (acl2-count x)))
    (if (consp x)
        (walk (cdr x) (cons y y))
      (if (equal (car (cons y x)) y) 0 (walk x y)))))

(defthm after-walk
  (equal (car (cons x (walk x y))) x))
