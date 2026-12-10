import ACL2Lean.Parser

open ACL2

private def parseOne (input : String) : Option SExpr :=
  match Parse.parseSExpr input.toList with
  | .ok (sx, rest) =>
    if (Parse.skipWS rest).isEmpty then some sx else none
  | .error _ => none

private def parseAll (input : String) : Option (List SExpr) :=
  match Parse.parseAll input with
  | .ok sxs => some sxs
  | .error _ => none

private def parseFails (input : String) : Bool :=
  match Parse.parseSExpr input.toList with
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

-- Quasiquote
#guard parseOne "`x" = some (SExpr.ofList
  [.atom (.symbol { name := "QUASIQUOTE" }), .atom (.symbol { name := "X" })])

-- Unquote
#guard parseOne ",x" = some (SExpr.ofList
  [.atom (.symbol { name := "UNQUOTE" }), .atom (.symbol { name := "X" })])

-- Unquote-splicing
#guard parseOne ",@x" = some (SExpr.ofList
  [.atom (.symbol { name := "UNQUOTE-SPLICING" }), .atom (.symbol { name := "X" })])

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
-- a code point above 255 handed to the reader directly is refused, never
-- truncated (it was `#\¬`, code 172, before the fix)
#guard parseOne "\"€\"" = none
#guard parseOne "#\\€" = none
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
