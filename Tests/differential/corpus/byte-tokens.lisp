;@isolate
; Differential corpus: NON-ASCII bytes outside string literals (one form per
; session; this file is UTF-8 and holds non-ASCII text on purpose).
;
; `#\` followed by a multi-byte character is a reader error in ACL2 too (it
; reads one character per byte, so `#\é` is `#\` plus a two-character name
; that is not one of the six character names); both sides refuse.
;
; In a SYMBOL or KEYWORD token ACL2 accepts non-ASCII bytes (one character
; per byte; its host Lisp upcases the Latin-1 letters of an unescaped token,
; so '€ and '|€| are different symbols). Our reader refuses them (BUG-033):
; fail-closed, never a wrong value.

;@ refuse
(char-code #\é)
;@ refuse
#\€
;@ known-bug bug:BUG-033 lean <refused>
(equal 'é 'é)
;@ known-bug bug:BUG-033 lean <refused>
(equal '€ '|€|)
;@ known-bug bug:BUG-033 lean <refused>
(symbolp '|é|)
;@ known-bug bug:BUG-033 lean <refused>
(symbolp :é)
;@ known-bug bug:BUG-033 lean <refused>
(equal 'acl2::é 'é)
