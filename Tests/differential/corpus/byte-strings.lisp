; Differential corpus: STRINGS ARE BYTE SEQUENCES (BUG-028, fixed 2026-12-10).
; An ACL2 string is a sequence of characters with codes 0-255, and ACL2
; reads and prints one character per BYTE: a non-ASCII character in source
; text is as many ACL2 characters as its UTF-8 encoding has bytes. This file
; is UTF-8 and holds non-ASCII text on purpose. The model stores a string as
; its list of codes, the reader decodes source bytes, and the stream
; evaluator writes one byte per character, so the printed values (which
; contain bytes above 127, some of them not valid UTF-8 on their own) are
; compared byte for byte. All values verified against acl2/saved_acl2 by the
; harness.

; a 3-byte character is three ACL2 characters (codes 226 130 172)
;@ match
(coerce "€" 'list)
;@ match
(len (coerce "€" 'list))
;@ match
(char-code (car (coerce "€" 'list)))
;@ match
(char-code (car (cdr (coerce "€" 'list))))
;@ match
(char-code (car (cdr (cdr (coerce "€" 'list)))))
; a 2-byte character is two (codes 195 169)
;@ match
(len (coerce "é" 'list))
;@ match
(char-code (car (coerce "é" 'list)))
; the string prints as the bytes it was read from
;@ match
"€"
;@ match
"naïve café"
; coerce-inverse-2: list then string is the identity on every string
;@ match
(equal (coerce (coerce "€" 'list) 'string) "€")
;@ match
(coerce (coerce "é€" 'list) 'string)
; coerce-inverse-1 on characters above 127
;@ match
(coerce (coerce (cons (code-char 233) (cons (code-char 200) 'nil)) 'string) 'list)
; strings built from codes: one byte each, 233 alone is NOT the text "é"
;@ match
(coerce (cons (code-char 233) (cons (code-char 200) 'nil)) 'string)
;@ match
(equal (coerce (cons (code-char 233) 'nil) 'string) "é")
;@ match
(equal (coerce (cons (code-char 195) (cons (code-char 169) 'nil)) 'string) "é")
;@ match
(equal (code-char 226) (car (coerce "€" 'list)))
; characters above 127 print as their byte; code/char round trips
;@ match
(code-char 233)
;@ match
(code-char 128)
;@ match
(code-char 160)
;@ match
(code-char 255)
;@ match
(char-code (code-char 255))
;@ match
(char-code (code-char 128))
;@ match
(characterp (car (coerce "€" 'list)))
; string order is by character code: "é" (195 …) is above "z" (122), below "€" (226 …)
;@ match
(lexorder "é" "z")
;@ match
(lexorder "z" "é")
;@ match
(lexorder "é" "€")
;@ match
(lexorder "€" "é")
;@ match
(lexorder "é" "é")
; a string is below every symbol and above every character, whatever its bytes
;@ match
(lexorder "€" 'a)
;@ match
(lexorder (code-char 255) "")
;@ match
(string-append "é" "€")
;@ match
(len (coerce (string-append "é" "€") 'list))
; a backslash in a string literal escapes the next BYTE
;@ match
(equal (coerce "\é" 'list) (coerce "é" 'list))
; the printer escapes exactly the double quote and the backslash
;@ match
(coerce "a\"b\\c" 'list)
;@ match
(coerce (cons (code-char 34) (cons (code-char 92) (cons (code-char 65) 'nil))) 'string)
;@ match
"a\"b\\c"
;@ match
(len (coerce "a\"b\\c" 'list))
; a tab inside a string prints raw (the harness collapses whitespace on both sides)
;@ match
(coerce (cons (code-char 65) (cons (code-char 9) (cons (code-char 66) 'nil))) 'string)
