; Differential corpus: STRICT READING (owner ruling 2026-12-11: where the
; reader gave erroneous input a made-up meaning it now agrees with ACL2 or
; refuses). This file holds the forms on which the reader now AGREES with
; ACL2; the refusals are in reader-refusals.lisp (isolated, because a parse
; error aborts a batched Lean stream). Observed in acl2/saved_acl2
; 2026-12-11. Values are compared through predicates where our printer does
; not bar-escape a symbol name (BUG-016).

; ── numerals. Lean's `String.toInt?` accepts `_` digit separators and no
;    leading `+`; the Common Lisp reader is the other way round. Until
;    2026-12-11 `1_000` read as the integer 1000 (ACL2: a symbol) and `+5`
;    as a symbol (ACL2: the integer 5). ──
;@ match
(symbolp '1_000)
;@ match
(equal '1_000 '1000)
;@ match
(integerp '1_000)
;@ match
(symbolp '1_0/2)
;@ match
(symbolp '1/2_0)
;@ match
(symbolp '_1)
;@ match
(symbolp '1_)
;@ match
(integerp '+5)
;@ match
(equal '+5 '5)
;@ match
(integerp '+0)
;@ match
(equal '-0 '0)
;@ match
(equal '+5/2 '5/2)
;@ match
(rationalp '+5/2)
;@ match
(equal '+4/2 '2)
;@ match
(equal '+5. '5)
;@ match
(symbolp '5/+2)
;@ match
(symbolp '5/-2)
;@ match
(symbolp '1/2/3)
;@ match
(symbolp '+)
;@ match
(symbolp '-)
;@ match
(symbolp '1+)
;@ match
(symbolp '+-5)
;@ match
(symbolp '--5)
;@ match
(symbolp '+_5)
;@ match
(binary-+ '+5 '-5)
;@ match
(equal '#u1_000 '1000)
;@ match
(equal '#u+5 '5)

; ── keywords: the well-formed ones still read ──
;@ match
(equal ':123 ':123)
;@ match
(symbolp ':123)
;@ match
(equal ':123 '123)
;@ match
(equal ':. ':.)
;@ match
(equal ':a-b ':A-B)

; ── the `acl2::` prefix names the package every bare token is read in ──
;@ match
(equal 'acl2::car 'car)
;@ match
(equal 'ACL2::foo 'foo)
;@ match
(equal 'acl2::t 't)
;@ match
(symbolp 'acl2::123)
;@ match
(equal 'acl2::123 '123)
;@ match
(acl2::car '(1 2))
;@ match
(acl2::if 't '1 '2)

; ── dots: the dotted-pair separator and dot-bearing symbols still read ──
;@ match
(equal '(a . b) (cons 'a 'b))
;@ match
(symbolp '.b)
;@ match
(symbolp 'a.)
;@ match
(equal '(a .b) (cons 'a (cons '.b 'nil)))

; ── a TERMINATED block comment, nested or not, is skipped ──
;@ match
(car '(1 #| x #| y |# z |# 2))
