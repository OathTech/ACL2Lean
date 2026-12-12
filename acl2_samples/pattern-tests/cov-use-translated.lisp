(in-package "ACL2")

; COVERAGE/:use hints (map frame: hints): a lemma instance whose substitution
; is typed with macros and unquoted constants. ACL2 translates it before
; instantiating; the log's :LMI-TRANSLATED carries the translated
; substitution ((A (CONS '1 (CONS '2 'NIL))) (B (BINARY-APPEND U V))) and the
; replay instantiates APP-ASSOC with it. The typed form
; ((a (list 1 2)) (b (append u v))) is in :LMI-TYPED-DISPLAY only.
; Wild anchor: projects/groups/support/products.lisp:407
; (:use ((:instance product-in-products-aux (p (list x y)) ...))).

(defun app (x y)
  (if (consp x)
      (cons (car x) (app (cdr x) y))
    y))

(defthm app-assoc
  (equal (app (app a b) c)
         (app a (app b c))))

(defthm app-assoc-at-a-list
  (equal (app (app (list 1 2) (append u v)) c)
         (app (list 1 2) (app (append u v) c)))
  :hints (("Goal" :use ((:instance app-assoc
                                   (a (list 1 2))
                                   (b (append u v)))))))
