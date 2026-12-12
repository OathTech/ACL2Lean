(in-package "ACL2")

; COVERAGE/output settings (map frame: event forms; BUG-049): a book that
; inhibits proof output, turns gag-mode on, or inhibits every output type
; must leave the same proof records as one that does not. Before fork commit
; 174884c6e8 the :STEP and (:QED) records were written only when PROVE output
; was printed, so each inhibited proof below was missing from the log and its
; rewrite steps were drained into the next proof's first :STEP.
; Wild anchors: centaur/vl/loader/parser/properties.lisp:498
; (with-output :off (prove proof-tree) (defthm ...)); defun-sk, whose -SUFF
; theorem is proved under with-output (cov-defun-sk).

(defun app (x y)
  (if (consp x)
      (cons (car x) (app (cdr x) y))
    y))

(defun len2 (x)
  (if (consp x)
      (+ 1 (len2 (cdr x)))
    0))

; an inhibited theorem, followed by a theorem
(with-output :off prove
  (defthm app-nil
    (implies (true-listp x)
             (equal (app x nil) x))))

(defthm len2-app
  (equal (len2 (app x y))
         (+ (len2 x) (len2 y))))

; an inhibited admission that ACL2 proves in the waterfall (the measure
; conjecture needs CAR-CONS), followed by a theorem
(with-output :off :all
  (defun walk (x y)
    (declare (xargs :measure (acl2-count x)))
    (if (consp x)
        (walk (cdr x) (cons y y))
      (if (equal (car (cons y x)) y) 0 (walk x y)))))

(defthm app-cons-car
  (equal (car (app (cons a b) y)) a))

; gag-mode on and every output type inhibited, for the rest of the book
(set-gag-mode t)
(set-inhibit-output-lst *valid-output-names*)

(defthm app-assoc
  (equal (app (app a b) c)
         (app a (app b c))))
