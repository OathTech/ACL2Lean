(in-package "ACL2")

; CAPTURE BOOK for the soundness workspace (soundness/README.md).
; Purpose: make the fork's ground-zero snapshot emit the (:DEFUN ... :SOURCE
; :GROUND-ZERO) record of each of the 16 functions the Kestrel ACL2 logic
; introduces by a definitional axiom and this project's evaluator does not
; carry as a builtin. Each theorem below exists only to CITE its function
; (the snapshot covers the cited closure); none is a result.

(defthm cite-acl2-count (equal (acl2-count (cons x y)) (+ 1 (acl2-count x) (acl2-count y))))
(defthm cite-bad-atom (not (bad-atom (cons x y))))
(defthm cite-character-listp (implies (character-listp (cons x y)) (characterp x)))
(defthm cite-integer-abs (implies (not (integerp x)) (equal (integer-abs x) 0)))
(defthm cite-length (implies (stringp x) (equal (length x) (len (coerce x 'list)))))
(defthm cite-make-character-list (implies (atom x) (equal (make-character-list x) nil)))
(defthm cite-member-equal (implies (atom l) (not (member-equal x l))))
(defthm cite-member-symbol-name (implies (atom l) (not (member-symbol-name s l)))
  :hints (("Goal" :in-theory (enable member-symbol-name))))
(defthm cite-no-duplicatesp-equal (implies (atom l) (no-duplicatesp-equal l)))
(defthm cite-o-finp (not (o-finp (cons x y))))
(defthm cite-o-first-coeff (implies (atom x) (equal (o-first-coeff x) x)))
(defthm cite-o-first-expt (implies (atom x) (equal (o-first-expt x) 0)))
(defthm cite-o< (implies (and (atom x) (consp y)) (o< x y)))
(defthm cite-o-p (implies (atom x) (equal (o-p x) (natp x))))
(defthm cite-o-rst (equal (o-rst (cons x y)) y))
(defthm cite-symbol-listp (implies (symbol-listp (cons x y)) (symbolp x)))
