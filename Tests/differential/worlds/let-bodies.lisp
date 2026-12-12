; World book for Tests/differential/corpus/let-translation.lisp: defuns whose
; bodies bind with LET / LET* (no sample book has one). Loaded with `ld` by
; ACL2 and through `World.step` by `acl2lean eval-in`, which stores each body
; as ACL2's translated term.
(in-package "ACL2")

(defun lt-pair (a)
  (let ((x (cons a a)))
    (cons x a)))

(defun lt-seq (a b)
  (let* ((x (cons a b))
         (y (cons x a)))
    (cons y b)))

(defun lt-shadow (a)
  (cons a (let ((a (cons a a))) a)))

(defun lt-len (l)
  (if (consp l)
      (let ((n (lt-len (cdr l))))
        (binary-+ '1 n))
    '0))

(defun lt-swap (a b)
  (let ((a b) (b a))
    (cons a b)))
