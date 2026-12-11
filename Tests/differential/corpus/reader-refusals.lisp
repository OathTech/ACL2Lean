;@isolate
; Differential corpus: READER REFUSALS (owner ruling 2026-12-11: where the
; reader gave erroneous or unrepresentable input a made-up meaning, it now
; refuses). Run in PER-FORM ISOLATION (the `;@isolate` directive above): a
; parse error aborts a Lean parse stream and several of these halt the ACL2
; session. Each test is ONE single-line form preceded by one `;@` line.
; Observed in acl2/saved_acl2 2026-12-11.
;
;   refuse                   — ACL2 rejects the input too.
;   known-bug lean <refused> — ACL2 reads the input and has a value; the
;                              reader refuses (over-strict, never a wrong
;                              value). Each is a BUG in docs/BUGS.md.

; ── backquote and comma. Until 2026-12-11 they read as lists headed by the
;    made-up symbols QUASIQUOTE / UNQUOTE / UNQUOTE-SPLICING (so
;    `(car '`(a))` was QUASIQUOTE; ACL2: QUOTE). ACL2 expands a backquote
;    form at read time and rejects a comma outside one. ──
;@ known-bug bug:BUG-034 lean <refused>
`(a b)
;@ known-bug bug:BUG-034 lean <refused>
`(a ,(car '(1 2)))
;@ known-bug bug:BUG-034 lean <refused>
(car '`(a))
;@ refuse
'(a ,b)
;@ refuse
'(a ,@b)
;@ refuse
(car ',a)

; ── keyword tokens. Until 2026-12-11 whatever followed the first colon was
;    the keyword's name: `:` read as the keyword named "", `:a:b` as the one
;    named "A:B", `::foo` as the one named ":FOO" (ACL2: `:FOO`), `:a|b|` as
;    the one named "A|B|" (ACL2: `:|Ab|`). ──
;@ refuse
(equal ': ':)
;@ refuse
':a:b
;@ refuse
':a::b
;@ known-bug bug:BUG-037 lean <refused>
(equal '::foo ':foo)
;@ known-bug bug:BUG-010 lean <refused>
(equal ':a|b| ':|Ab|)
;@ known-bug bug:BUG-010 lean <refused>
(equal ':\a ':|a|)

; ── package prefixes: only `acl2::` is read. Until 2026-12-11 any `pkg::`
;    was carried into the symbol unchecked. ──
; a package that does not exist: ACL2 rejects ("Package FOO does not exist");
; we read a symbol
;@ refuse
'foo::bar
;@ refuse
(equal 'my-pkg::x 'my-pkg::x)
; `(acl2-pc::car '(1 2))` evaluated to 1 (BUG-017: builtins dispatched by name
; alone). ACL2 reads the symbol and its translate rejects the call.
;@ refuse
(acl2-pc::car '(1 2))
;@ refuse
(acl2-pc::if 't '1 '2)
; the ACL2 package imports CAR from COMMON-LISP, so `common-lisp::car` IS
; `car`; we read a second, distinct CAR (BUG-013's open row, value NIL here)
;@ known-bug bug:BUG-013 lean <refused>
(equal 'car 'common-lisp::car)
;@ known-bug bug:BUG-013 lean <refused>
(symbolp 'common-lisp::car)
; the rest were read as ACL2 reads them and are refused all the same (BUG-035)
;@ known-bug bug:BUG-035 lean <refused>
(equal 'common-lisp::nil nil)
;@ known-bug bug:BUG-035 lean <refused>
(equal 'common-lisp::t t)
;@ known-bug bug:BUG-035 lean <refused>
(if 'common-lisp::nil 'truthy 'falsy)
;@ known-bug bug:BUG-035 lean <refused>
(lexorder 'common-lisp::nil nil)
;@ known-bug bug:BUG-035 lean <refused>
(lexorder 'acl2::foo 'common-lisp::foo)
;@ known-bug bug:BUG-035 lean <refused>
(equal :foo 'keyword::foo)
;@ known-bug bug:BUG-035 lean <refused>
(lexorder :foo 'keyword::foo)
;@ known-bug bug:BUG-035 lean <refused>
(lexorder 'keyword::foo :foo)
;@ known-bug bug:BUG-035 lean <refused>
(equal :nil 'keyword::nil)
;@ known-bug bug:BUG-035 lean <refused>
(equal 'acl2-pc::car 'car)
;@ known-bug bug:BUG-035 lean <refused>
(symbolp 'acl2-user::x)
; malformed package markers: ACL2 rejects them too
;@ refuse
'acl2:car
;@ refuse
'acl2:::a

; ── an unterminated `#|` block comment. Until 2026-12-11 the reader hit a
;    `panic!` whose default value was the empty stream: the rest of the
;    input was dropped and what came before evaluated (`'(1 2) #| open`
;    printed (1 2) and exited 0). ACL2 hits end of file inside the comment. ──
;@ refuse
(car '(1 2 #| x ))
;@ refuse
(car '(1 2)) #| open #| inner |# still open

; ── a token of dots only. Until 2026-12-11 `.`, `..` and `...` read as
;    symbols and `(. a)` as a two-element list. ACL2: "dot context error",
;    "too many dots", "Nothing appears before . in list". ──
;@ refuse
(symbolp '.)
;@ refuse
(symbolp '..)
;@ refuse
(symbolp '...)
;@ refuse
'(. a)
;@ refuse
'(a .)
;@ refuse
'(a . b c)

; ── a form feed (Page, code 12) between tokens; the byte is in the two
;    forms below. Until 2026-12-11 the reader LOOPED FOREVER on it (it ends
;    a token but was not skipped). ACL2 reads it as whitespace. ──
;@ known-bug bug:BUG-036 lean <refused>
(car'(7 8))
;@ known-bug bug:BUG-036 lean <refused>
(equal '(12) '(1 2))
