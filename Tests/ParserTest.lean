import ACL2Lean.Parser

open ACL2

/-- The one form `input` holds, read as the reader reads source text
    (`Parse.sourceStream`: its UTF-8 bytes); `none` on any error, trailing
    input included. Until 2026-12-11 this and `parseFails` fed the reader
    `input.toList`, Lean characters and not bytes, which is not what any
    file or command line gives it. -/
private def parseOne (input : String) : Option SExpr :=
  (Parse.parseOne input).toOption

private def parseAll (input : String) : Option (List SExpr) :=
  match Parse.parseAll input with
  | .ok sxs => some sxs
  | .error _ => none

/-- Is reading the FIRST form of `input` an error? (Trailing input is not
    looked at: these tests are about the form itself.) -/
private def parseFails (input : String) : Bool :=
  match Parse.parseSExpr (Parse.sourceStream input) with
  | .error _ => true
  | .ok _ => false

-- === Atoms ===

-- BUG-009 / BUG-030: canonical complex reading and fail-closed components.
#guard parseOne "#C(2/4 0/3)" = some (Logic.mkNumber 1 2)
#guard parseOne "#c(1 . (2))" = some (Logic.mkParts 1 2)
#guard parseOne "#C(#C(1 0) #f1.5)" = some (Logic.mkParts 1 (mkRat 3 2))
#guard parseOne "#C(1 ; real component\n 2)" = some (Logic.mkParts 1 2)
#guard parseFails "#C(1)"
#guard parseFails "#C(1 2 3)"
#guard parseFails "#C(1 . 2)"
#guard parseFails "#C(nil 2)"
#guard parseFails "#C(#C(1 2) 3)"
#guard parseFails "1/0"
#guard parseFails "#C(1 2/0)"

-- nil → SExpr.nil (was .atom (.bool false) before Atom.bool removal)
#guard parseOne "nil" = some SExpr.nil

-- t → SExpr.t (was .atom (.bool true) before Atom.bool removal)
#guard parseOne "t" = some SExpr.t

-- Case-insensitive: NIL and T
#guard parseOne "NIL" = some SExpr.nil
#guard parseOne "T" = some SExpr.t

-- Integers
#guard parseOne "42" = some (.atom (.number (.int 42)))
#guard parseOne "-7" = some (.atom (.number (.int (-7))))
#guard parseOne "0" = some (.atom (.number (.int 0)))

-- Rational literals
#guard parseOne "3/4" = some (Logic.mkNumber 3 4)
#guard parseOne "-1/3" = some (Logic.mkNumber (-1) 3)

-- String literals
#guard parseOne "\"hello\"" = some (.atom (.string (textToBytes "hello")))
#guard parseOne "\"\"" = some (.atom (.string (textToBytes "")))

-- Keywords: unescaped tokens upcase (readtable :upcase, BUG-002)
#guard parseOne ":foo" = some (.atom (.keyword "FOO"))
#guard parseOne ":SYSTEM" = some (.atom (.keyword "SYSTEM"))

-- Symbols: unescaped tokens upcase (readtable :upcase, BUG-002)
#guard parseOne "car" = some (.atom (.symbol { name := "CAR" }))
#guard parseOne "CAR" = some (.atom (.symbol { name := "CAR" }))

-- Package-qualified symbols
#guard parseOne "ACL2::CAR" = some (.atom (.symbol { package := "ACL2", name := "CAR" }))

-- Escaped symbols with pipes
#guard parseOne "|My Symbol|" = some (.atom (.symbol { name := "My Symbol" }))

-- Character literals
#guard (parseOne "#\\a").isSome

-- === Lists ===

-- Empty list
#guard parseOne "()" = some SExpr.nil

-- Simple list
#guard parseOne "(1 2 3)" = some (SExpr.ofList
  [.atom (.number (.int 1)), .atom (.number (.int 2)), .atom (.number (.int 3))])

-- Dotted pairs: a lone `.` is the dotted-cdr separator (true cons), not a symbol.
#guard parseOne "(a . b)" =
  some (.cons (.atom (.symbol { name := "A" })) (.atom (.symbol { name := "B" })))
#guard parseOne "(1 2 . 3)" =
  some (.cons (.atom (.number (.int 1)))
    (.cons (.atom (.number (.int 2))) (.atom (.number (.int 3)))))
-- `(a . (b))` is the proper list `(a b)`.
#guard parseOne "(a . (b))" = some (SExpr.ofList
  [.atom (.symbol { name := "A" }), .atom (.symbol { name := "B" })])

-- Nested list
#guard parseOne "(a (b c))" = some (SExpr.ofList
  [.atom (.symbol { name := "A" }),
   SExpr.ofList [.atom (.symbol { name := "B" }), .atom (.symbol { name := "C" })]])

-- === Quoting ===

-- 'T → (quote t)
#guard parseOne "'T" = some (SExpr.ofList [.atom (.symbol { name := "QUOTE" }), SExpr.t])

-- '(1 2 3) → quoted cons chain
#guard parseOne "'(1 2 3)" = some (SExpr.ofList
  [ .atom (.symbol { name := "QUOTE" })
  , SExpr.ofList [.atom (.number (.int 1)), .atom (.number (.int 2)), .atom (.number (.int 3))]
  ])

-- Backquote and comma are parse errors (owner ruling 2026-12-11; BUG-034).
-- They were read as lists headed by the made-up symbols QUASIQUOTE / UNQUOTE
-- / UNQUOTE-SPLICING.
#guard parseFails "`x"
#guard parseFails "`(a b)"
#guard parseFails ",x"
#guard parseFails ",@x"
#guard parseFails "'(a ,b)"
#guard parseFails "'(a ,@b)"
#guard parseFails "(a`b)"

-- === Comments ===

-- Line comment
#guard parseOne "; comment\n42" = some (.atom (.number (.int 42)))

-- Block comment
#guard parseOne "#| block |# 42" = some (.atom (.number (.int 42)))

-- === parseAll ===

-- Multiple expressions
#guard parseAll "nil t 42" = some [SExpr.nil, SExpr.t, .atom (.number (.int 42))]

-- Empty input
#guard parseAll "" = some []

-- Single expression
#guard parseAll "(+ 1 2)" = some [SExpr.ofList
  [.atom (.symbol { name := "+" }), .atom (.number (.int 1)), .atom (.number (.int 2))]]
-- (`+` has no letters, so upcase is a no-op)

-- === Reader conditionals fail CLOSED ===

-- The old implementation ignored the feature test (and had #+/#- backwards
-- from Common Lisp); rather than mistranslate source silently, both now
-- hard-fail (fail-closed audit 2026-07-06, N4).
#guard parseOne "#- foo 42" = none
#guard parseOne "#+ acl2 (do-stuff) 42" = none

-- === String escapes ===

-- String with escaped quote
#guard parseOne "\"a\\\"b\"" = some (.atom (.string (textToBytes "a\"b")))

-- === Nested block comments ===

#guard parseOne "#| outer #| inner |# still comment |# 42" = some (.atom (.number (.int 42)))

-- === Error cases ===

-- Unmatched close paren
#guard parseFails ")"

-- Empty input for parseSExpr
#guard parseFails ""

-- Unterminated string
#guard parseFails "\"hello"

-- Unterminated list
#guard parseFails "(1 2"

-- === Strings are byte sequences (BUG-028); non-ASCII tokens (BUG-033) ===
-- Values pinned against real ACL2 in Tests/differential/corpus/byte-strings.lisp
-- and byte-tokens.lisp.

-- `parseAll` reads source text one character per UTF-8 byte: "€" is the
-- three characters 226 130 172, "é" the two characters 195 169
#guard parseAll "\"€\"" = some [.atom (.string [226, 130, 172])]
#guard parseAll "\"é\"" = some [.atom (.string [195, 169])]
#guard parseAll "\"a\\éb\"" = some [.atom (.string [97, 195, 169, 98])]
-- a multi-byte character after `#\` is a character-name error, as in ACL2
#guard parseAll "#\\é" = none
-- a code point above 255 handed to the reader DIRECTLY (a stream that did
-- not come from `Parse.sourceStream`; these two guards are the only ones
-- that build one) is refused, never truncated (it was `#\¬`, code 172,
-- before the fix)
#guard (Parse.parseSExpr "\"€\"".toList).toOption.isNone
#guard (Parse.parseSExpr "#\\€".toList).toOption.isNone
-- the same text through the source path is its bytes
#guard parseOne "\"€\"" = some (.atom (.string [226, 130, 172]))
-- non-ASCII in symbol and keyword tokens is refused, escaped or not
#guard parseAll "é" = none
#guard parseAll "|é|" = none
#guard parseAll ":é" = none
#guard parseAll ":|é|" = none
#guard parseAll "acl2::é" = none
-- the printer writes a string as ACL2 does: only `"` and `\` are escaped
#guard toString (SExpr.atom (.string (textToBytes "a\"b\\c"))) = "\"a\\\"b\\\\c\""
#guard toString (SExpr.atom (.string [65, 10, 66])) = "\"A\nB\""
#guard toString (SExpr.atom (.string [226, 130, 172])) = "\"\u00e2\u0082\u00ac\""

-- source BYTES that are not UTF-8 read the same way, one character per byte
-- (real ACL2, 2026-12-10: `(len (coerce "<E9>" 'list))` = 1, `(char-code
-- #\<E9>)` = 233)
#guard (Parse.parseAllBytes ⟨#[34, 0xE9, 34]⟩).toOption = some [.atom (.string [233])]
#guard (Parse.parseAllBytes ⟨#[35, 92, 0xE9]⟩).toOption = some [.atom (.char 233)]
#guard (Parse.parseAllBytes "\"€\"".toUTF8).toOption = some [.atom (.string [226, 130, 172])]

-- === Refusals of 2026-12-11 (owner ruling: refuse, never a made-up meaning) ===

-- Numerals are read strictly. `1_000` is a SYMBOL in ACL2 (it was the number
-- 1000 here: Lean's `String.toInt?` takes `_` separators); `+5` is the
-- integer 5 (it was a symbol here).
#guard parseOne "1_000" = some (.atom (.symbol { name := "1_000" }))
#guard parseOne "1_0/2" = some (.atom (.symbol { name := "1_0/2" }))
#guard parseOne "1/2_0" = some (.atom (.symbol { name := "1/2_0" }))
#guard parseOne "_1" = some (.atom (.symbol { name := "_1" }))
#guard parseOne "+5" = some (.atom (.number (.int 5)))
#guard parseOne "-5" = some (.atom (.number (.int (-5))))
#guard parseOne "+5/2" = some (Logic.mkNumber 5 2)
#guard parseOne "-5/2" = some (Logic.mkNumber (-5) 2)
#guard parseOne "+4/2" = some (.atom (.number (.int 2)))
#guard parseOne "+5." = some (.atom (.number (.int 5)))
#guard parseOne "5/+2" = some (.atom (.symbol { name := "5/+2" }))
#guard parseOne "5/-2" = some (.atom (.symbol { name := "5/-2" }))
#guard parseOne "1/2/3" = some (.atom (.symbol { name := "1/2/3" }))
#guard parseOne "+" = some (.atom (.symbol { name := "+" }))
#guard parseOne "-" = some (.atom (.symbol { name := "-" }))
#guard parseOne "1+" = some (.atom (.symbol { name := "1+" }))
#guard parseOne "+-5" = some (.atom (.symbol { name := "+-5" }))
#guard parseOne "#u1_000" = some (.atom (.number (.int 1000)))
#guard parseFails "#1_0r5"

-- Keyword tokens are checked.
#guard parseFails ":"
#guard parseFails "(:)"
#guard parseFails "::"
#guard parseFails "::foo"
#guard parseFails ":a:b"
#guard parseFails ":a::b"
#guard parseFails ":a|b|"
#guard parseFails ":a\\b"
#guard parseOne ":123" = some (.atom (.keyword "123"))
#guard parseOne ":." = some (.atom (.keyword "."))
#guard parseOne ":a-b" = some (.atom (.keyword "A-B"))

-- The only package prefix read is `acl2::`.
#guard parseOne "acl2::car" = some (.atom (.symbol { name := "CAR" }))
#guard parseOne "AcL2::foo" = some (.atom (.symbol { name := "FOO" }))
#guard parseOne "acl2::nil" = some SExpr.nil
#guard parseOne "acl2::t" = some SExpr.t
#guard parseOne "acl2::123" = some (.atom (.symbol { name := "123" }))
#guard parseFails "common-lisp::car"
#guard parseFails "common-lisp::nil"
#guard parseFails "common-lisp::t"
#guard parseFails "common-lisp::foo"
#guard parseFails "keyword::foo"
#guard parseFails "acl2-pc::car"
#guard parseFails "acl2-user::x"
#guard parseFails "foo::bar"
#guard parseFails "j::foo"
#guard parseFails "acl2:car"
#guard parseFails "common-lisp:car"
#guard parseFails "keyword:foo"
#guard parseFails "acl2::"
#guard parseFails "acl2:::a"
#guard parseFails "acl2::a::b"
#guard parseFails "::foo"

-- An unterminated block comment, a token of dots, and a form feed are errors.
#guard parseAll "(1 2) #| open" = none
#guard parseAll "(car '(1 2 #| x ))" = none
#guard parseAll "#| a #| b |# still open" = none
#guard parseAll "1 #| a #| b |# c |# 2" = some [.atom (.number (.int 1)), .atom (.number (.int 2))]
#guard parseFails "."
#guard parseFails "'."
#guard parseFails ".."
#guard parseFails "..."
#guard parseFails "(. a)"
#guard parseFails "(a .)"
#guard parseFails "(a . b c)"
#guard parseFails "(a . . b)"
#guard parseOne "(a .b)" = some (SExpr.ofList
  [.atom (.symbol { name := "A" }), .atom (.symbol { name := ".B" })])
#guard parseAll "(1\x0c2)" = none
#guard parseAll "\x0c" = none
#guard parseAll "a\x0cb" = none
#guard parseAll "1 \x0c 2" = none
-- inside a string or a comment a form feed is just a character
#guard parseAll "\"\x0c\"" = some [.atom (.string [12])]
#guard parseAll "; \x0c\n1" = some [.atom (.number (.int 1))]

-- === `Parse.parseOne`: exactly one form (2026-12-11) ===
-- The single-expression commands read their argument with it; anything
-- after the form but whitespace and comments is an error (it was ignored).
#guard parseOne "(car x)" = some (SExpr.ofList [.atom (.symbol { name := "CAR" }),
  .atom (.symbol { name := "X" })])
#guard parseOne "(car x) junk" = none
#guard parseOne "(car x) (cdr x)" = none
#guard parseOne "(car x) )" = none
#guard parseOne "1 2" = none
#guard parseOne "" = none
#guard parseOne "  ; nothing but a comment\n" = none
#guard parseOne "  1 ; trailing comment\n  #| and a block |#  " = some (.atom (.number (.int 1)))
