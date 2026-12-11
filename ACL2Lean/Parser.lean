import ACL2Lean.Syntax
import ACL2Lean.Logic

namespace ACL2

namespace Parse

abbrev Stream := List Char

/-- The reader's input for source BYTES: one stream element per byte, as
    the character with that code (0–255). This is how ACL2 reads source —
    one character per byte, whatever the bytes — so a non-ASCII character
    in a string literal is as many ACL2 characters as it has bytes (observed
    in the real image, 2026-12-10: `(length "€")` = 3 and `(coerce "€"
    'list)` has codes 226 130 172; a lone byte E9, which is not UTF-8, is
    the one character with code 233; BUG-028). Every reader entry point
    goes through this, so the stream never holds a code above 255. -/
def byteStream (bs : ByteArray) : Stream :=
  bs.toList.map fun b => Char.ofNat b.toNat

/-- The reader's input for a piece of source TEXT: the stream of its UTF-8
    bytes. -/
def sourceStream (s : String) : Stream := byteStream s.toUTF8

/-- The ACL2 character code of a stream element. `none` above 255: no ACL2
    character has such a code, and none arises from `sourceStream`; a caller
    that hands the reader raw Unicode text is refused, never truncated. -/
private def charByte? (c : Char) : Option UInt8 :=
  if c.toNat < 256 then some (UInt8.ofNat c.toNat) else none

/-- Non-ASCII characters in a symbol, keyword or package token are REFUSED
    (BUG-033). ACL2 accepts them (one character per byte, and its host Lisp
    upcases the Latin-1 letters of an unescaped token: observed 2026-12-10,
    `'€` has name codes 194 130 172, `'|€|` has 226 130 172); the reader
    does not model that case folding, and symbol names are Lean `String`s,
    so it fails closed rather than produce a name ACL2 would not. -/
private def asciiToken (what : String) (tok : String) : Except String Unit :=
  if tok.toList.any (fun c => c.toNat ≥ 128) then
    .error s!"non-ASCII character in {what} token unsupported (ACL2 reads one \
              character per byte and upcases Latin-1 letters; not modeled — \
              fail-closed, see BUG-033)"
  else .ok ()

-- ACL2 reads unescaped symbol tokens with readtable-case :upcase
-- (*acl2-readtable* = (copy-readtable nil), acl2.lisp:2026), so a bare token's
-- name is UPCASED; `|bar|`-escaped tokens are read verbatim (handled on the
-- `|` path, which does NOT call this). Symbol identity is exact (name,package)
-- string equality (symbol-equality, axioms.lisp:16884). See
-- docs/notes/2026-07-08_symbol-case-semantics.md.
private def normalizeSymbolName (name : String) : String :=
  name.map Char.toUpper

private def normalizePackageName (name : String) : String :=
  name.map Char.toUpper

private def dropWhile (p : Char → Bool) : Stream → Stream
  | [] => []
  | c :: cs => if p c then dropWhile p cs else c :: cs

private def span (p : Char → Bool) : Stream → (List Char × Stream)
  | [] => ([], [])
  | c :: cs =>
      if p c then
        let (taken, rest) := span p cs
        (c :: taken, rest)
      else
        ([], c :: cs)

/-- Skip whitespace and comments. An UNTERMINATED `#|` block comment is an
    ERROR, as in ACL2 (end of file inside the comment; observed 2026-12-11).
    It was a `panic!` whose default value truncated the input silently. -/
partial def skipWS : Stream → Except String Stream
  | [] => .ok []
  | c :: cs =>
      if c = ';' then
        skipWS (dropWhile (fun d => d ≠ '\n') cs)
      else if c = ' ' ∨ c = '\n' ∨ c = '\t' ∨ c = '\r' then
        skipWS cs
      else if c = '#' then
        match cs with
        | '|' :: rest =>
            let rec skipBlock : Nat → Stream → Except String Stream
              | 0, r => skipWS r
              | _, [] => .error "unterminated #| block comment"
              | d, '#' :: '|' :: r => skipBlock (d + 1) r
              | d, '|' :: '#' :: r => skipBlock (d - 1) r
              | d, _ :: r => skipBlock d r
            skipBlock 1 rest
        | _ => .ok (c :: cs)
      else
        .ok (c :: cs)

private def readString : Stream → Except String (List UInt8 × Stream)
  | [] => .error "unterminated string"
  | c :: cs =>
      if c = '"' then
        let rec go : List Char → Stream → Except String (List UInt8 × Stream)
          | _, [] => .error "unterminated string"
          | acc, '"' :: rest =>
              -- an ACL2 string is its characters' codes (BUG-028)
              match acc.reverse.mapM charByte? with
              | some bytes => .ok (bytes, rest)
              | none => .error "string literal holds a character with code above 255 \
                                (not an ACL2 character; read source through \
                                `Parse.sourceStream`)"
          | acc, '\\' :: rest =>
              match rest with
              | [] => .error "unterminated escape"
              | h :: tl => go (h :: acc) tl
          | acc, h :: rest => go (h :: acc) rest
        go [] cs
      else
        .error "string literal must start with quote"

/-- Chars that CONTINUE an atom token. BUG-020 fix (2026-07-26): this now
    carries the SAME terminator set as `isCharTokChar` below — ACL2's
    `*acl2-read-character-terminators*` (Tab, Newline, Page, Space, `"`,
    `'`, `(`, `)`, `;`, backtick, `,`) plus `\r` (CL whitespace; kept from
    the old set). Previously only parens+whitespace terminated, so real
    ACL2 read `(A B;C D)` as `(A B D)` and `(A'B)` as `(A 'B)` while we
    silently read `B;C` / `A'B` as single tokens — the reader's one
    FAIL-OPEN divergence (BUG-010/015 hard-fail; this didn't). -/
private def isAtomChar (c : Char) : Bool :=
  ¬ (c = '(' ∨ c = ')' ∨ c = ' ' ∨ c = '\n' ∨ c = '\r' ∨ c = '\t' ∨
     c = '\x0c' ∨ c = '"' ∨ c = '\'' ∨ c = ';' ∨ c = '`' ∨ c = ',')

/-- Chars that CONTINUE a `#\` character token: anything that is not one of
    ACL2's `*acl2-read-character-terminators*` (acl2.lisp:1871):
    Tab, Newline, Page, Space, `"`, `'`, `(`, `)`, `;`, backtick, `,`. -/
private def isCharTokChar (c : Char) : Bool :=
  ¬ (c = '\t' ∨ c = '\n' ∨ c = '\x0c' ∨ c = ' ' ∨ c = '"' ∨ c = '\'' ∨
     c = '(' ∨ c = ')' ∨ c = ';' ∨ c = '`' ∨ c = ',')

private def readAtom (cs : Stream) : (String × Stream) :=
  let (tok, rest) := span isAtomChar cs
  (String.ofList tok, rest)

/-- Digit value of `c` in `base` (2–36), or `none` if not a digit in that base.
    Case-insensitive for the letter digits (a–z / A–Z), matching Common Lisp's
    radix reader. -/
private def digitInBase (base : Nat) (c : Char) : Option Nat :=
  let v :=
    if '0' ≤ c ∧ c ≤ '9' then some (c.toNat - '0'.toNat)
    else if 'a' ≤ c ∧ c ≤ 'z' then some (c.toNat - 'a'.toNat + 10)
    else if 'A' ≤ c ∧ c ≤ 'Z' then some (c.toNat - 'A'.toNat + 10)
    else none
  match v with
  | some d => if d < base then some d else none
  | none => none

/-- Read a radix integer literal body — `[sign] digit+` in `base` — from the
    token `readAtom` delimits. ACL2 uses the standard CL radix reader
    (`#x`/`#b`/`#o`/`#Nr`), so a missing/ill-formed body is a reader error
    (fail-closed, no silent default). Returns the integer and the rest stream. -/
private def readRadixInt (base : Nat) (cs : Stream) : Except String (Int × Stream) :=
  let (tok, rest) := readAtom cs
  let chars := tok.toList
  let (neg, digits) := match chars with
    | '-' :: ds => (true, ds)
    | '+' :: ds => (false, ds)
    | ds => (false, ds)
  if digits.isEmpty then
    .error s!"radix literal (base {base}): no digits in {tok}"
  else
    let rec go : List Char → Nat → Option Nat
      | [], acc => some acc
      | c :: cs, acc => match digitInBase base c with
        | some d => go cs (acc * base + d)
        | none => none
    match go digits 0 with
    | some n => .ok ((if neg then -(Int.ofNat n) else Int.ofNat n), rest)
    | none => .error s!"radix literal (base {base}): bad digit in {tok}"

/-- Read an ACL2 `#f<float>` literal body (acl2-fns.lisp `sharp-f-read`:1469),
    which RATIONALIZES float syntax into an EXACT rational (ACL2 has no host
    floats). Grammar (already past the `#f`): an optional `x`/`X` selects base
    16 (mantissa base 16, exponent base 2, exponent marker `p`/`P`); otherwise
    base 10 (exponent marker `e`/`E`). Then `[sign] digits [. digits] [expmark
    [sign] digits]`. The value is `± (before + after / mantBase^|after|) *
    expBase^exp`. Returns the value (via `Logic.mkNumber`, so it reduces to an
    integer when the denominator is 1) and the rest stream. Malformed → error
    (fail-closed). Consumes exactly the delimited token (`readAtom`). -/
private def readSharpF (cs : Stream) : Except String (SExpr × Stream) :=
  let (tok, rest) := readAtom cs
  let chars0 := tok.toList
  -- optional hex selector
  let (base16, chars1) := match chars0 with
    | 'x' :: cs | 'X' :: cs => (true, cs)
    | cs => (false, cs)
  let mantBase : Nat := if base16 then 16 else 10
  let expBase : Int := if base16 then 2 else 10
  let isExpMark := fun c => if base16 then (c = 'p' ∨ c = 'P') else (c = 'e' ∨ c = 'E')
  -- sign
  let (neg, chars2) := match chars1 with
    | '-' :: cs => (true, cs)
    | '+' :: cs => (false, cs)
    | cs => (false, cs)
  -- accumulate a run of base-`b` digits, DISCARDING `_` separators (ACL2
  -- `read-digits` skips #\_ in every run) → (value, digit-count, rest).
  let rec digsB : Nat → List Char → Int → Nat → (Int × Nat × List Char)
    | b, c :: cs, acc, cnt =>
      if c = '_' then digsB b cs acc cnt
      else match digitInBase b c with
        | some d => digsB b cs (acc * (Int.ofNat b) + Int.ofNat d) (cnt + 1)
        | none => (acc, cnt, c :: cs)
    | _, [], acc, cnt => (acc, cnt, [])
  -- mantissa/fraction use base `mantBase`; the EXPONENT is ALWAYS base 10
  -- (ACL2 read-exp calls read-digits with base-16-p = nil — only the mantissa
  -- is hex; the p/P exponent's DIGITS are decimal, the exponent BASE is 2).
  let digs := digsB mantBase
  let (before, _, afterDot0) := digs chars2 0 0
  -- fractional part (optional)
  let (numer, denomExp, afterFrac) := match afterDot0 with
    | '.' :: cs =>
      let (afterVal, afterCnt, r) := digs cs 0 0
      -- significand = before + after / mantBase^afterCnt  = (before*mantBase^cnt + after) / mantBase^cnt
      (before * (Int.ofNat mantBase) ^ afterCnt + afterVal, afterCnt, r)
    | cs => (before, 0, cs)
  -- exponent (optional) — digits in BASE 10 regardless of mantBase
  let expE : Except String (Int × List Char) := match afterFrac with
    | c :: cs =>
      if isExpMark c then
        let (esign, cs1) := match cs with
          | '-' :: t => (true, t) | '+' :: t => (false, t) | t => (false, t)
        let (eval, ecnt, r) := digsB 10 cs1 0 0
        if ecnt == 0 then .error s!"#f literal: empty exponent in {tok}"
        else .ok ((if esign then -eval else eval), r)
      else .error s!"#f literal: unexpected '{c}' in {tok}"
    | [] => .ok (0, [])
  match expE with
  | .error e => .error e
  | .ok (exp, leftover) =>
    -- (ACL2 `read-digits` returns 0 for an empty run, so a digitless `#f`/`#fx`
    -- / `#f.` is 0 — not an error. We follow suit; `beforeCnt`/`denomExp` may
    -- both be 0.)
    if !leftover.isEmpty then .error s!"#f literal: trailing chars in {tok}"
    else
      -- value = ± numer / mantBase^denomExp * expBase^exp
      let signedNum := if neg then -numer else numer
      -- fold the exponent into numerator/denominator (exact)
      let num0 : Int := signedNum * (if exp ≥ 0 then expBase ^ exp.toNat else 1)
      let den0 : Int := (Int.ofNat mantBase) ^ denomExp * (if exp < 0 then expBase ^ (-exp).toNat else 1)
      -- Logic.mkNumber reduces gcd + collapses denom 1 → integer
      .ok (Logic.mkNumber num0 den0.natAbs, rest)

/-- `digit+` in base 10, and nothing else. Lean's `String.toNat?` also
    accepts `_` digit separators, which the Common Lisp reader does not
    (`1_000` is a SYMBOL in ACL2; observed 2026-12-11), so numerals are read
    with this instead. Public: clause-id parsing (`ClauseId.parse`) reads its
    numerals with it too. -/
def decimalNat? (cs : List Char) : Option Nat :=
  if cs.isEmpty then none
  else cs.foldlM (fun acc c =>
    if '0' ≤ c ∧ c ≤ '9' then some (acc * 10 + (c.toNat - '0'.toNat)) else none) 0

/-- `[sign] digit+` in base 10: the Common Lisp decimal-integer token, with
    either sign (`+5` IS the integer 5 in ACL2; observed 2026-12-11). -/
private def signedDecimal? (tok : String) : Option Int :=
  match tok.toList with
  | '-' :: ds => (decimalNat? ds).map fun n => -(Int.ofNat n)
  | '+' :: ds => (decimalNat? ds).map Int.ofNat
  | ds => (decimalNat? ds).map Int.ofNat

/-- `[sign] digit+ '.'` — a trailing-dot DECIMAL INTEGER (CL: the dot forces
    base 10). Returns the integer, or `none` if the (already-upcased) token is
    not this shape. E.g. `1.`→1, `-5.`→-5, `10.`→10; `1.5`/`1`/`.5`→none. -/
private def trailingDotInteger? (tok : String) : Option Int :=
  let chars := tok.toList
  let (neg, body) := match chars with
    | '-' :: cs => (true, cs)
    | '+' :: cs => (false, cs)
    | cs => (false, cs)
  match body.reverse with
  | '.' :: revInit =>
    let init := revInit.reverse
    match decimalNat? init with
    | some n => some (if neg then -(Int.ofNat n) else Int.ofNat n)
    | none => none
  | _ => none

/-- Does the (already-upcased) token match Common Lisp FLOAT syntax? ACL2 has no
    float type, so its reader REFUSES these (BUG-004). CL float at base 10 is
    `[sign] {d}* '.' {d}+ [exp]` or `[sign] {d}+ ['.' {d}*] exp`, where the
    exponent marker is one of E/S/F/D/L (case-insensitive; upcased here) followed
    by `[sign] {d}+`. A trailing-dot integer (`1.`) is NOT a float — it is handled
    by `trailingDotInteger?`. -/
private def numericTokenIsFloat (tok : String) : Bool :=
  let chars := tok.toList
  let body := match chars with
    | '-' :: cs => cs
    | '+' :: cs => cs
    | cs => cs
  let isDigit := fun c => decide ('0' ≤ c ∧ c ≤ '9')
  let isExp := fun c => c == 'E' || c == 'S' || c == 'F' || c == 'D' || c == 'L'
  -- split off an optional exponent: mantissa [exp-marker sign? digit+]
  let rec splitExp : List Char → Option (List Char × List Char)
    | [] => none
    | c :: cs => if isExp c then some ([], cs) else
        match splitExp cs with
        | some (m, e) => some (c :: m, e)
        | none => none
  match splitExp body with
  | some (mant, exp) =>
    -- with an exponent: mantissa is digits with at most one '.', ≥1 digit;
    -- exponent is [sign] digit+ or digit+. (`1E3` is a float too.)
    let mantOk := mant.any isDigit && mant.all (fun c => isDigit c || c == '.') &&
                  (mant.filter (· == '.')).length ≤ 1
    let expOk := match exp with
      | s :: ds => (s == '-' || s == '+') && !ds.isEmpty && ds.all isDigit
      | [] => false
    mantOk && (expOk || (!exp.isEmpty && exp.all isDigit))
  | none =>
    -- no exponent: a float needs a '.' with a fractional DIGIT after it. Only
    -- digits and a single '.', ≥1 digit, and NOT trailing-dot (`1.5`/`.5` are
    -- floats; `1.` is a trailing-dot integer, handled elsewhere).
    let hasDot := body.contains '.'
    let onlyNumChars := body.all (fun c => isDigit c || c == '.')
    let oneDot := (body.filter (· == '.')).length ≤ 1
    let notTrailingDot := match body.reverse with
      | '.' :: _ => false
      | _ => true
    hasDot && onlyNumChars && oneDot && body.any isDigit && notTrailingDot

mutual
  partial def parseList (cs : Stream) (acc : List SExpr := [])
      : Except String (SExpr × Stream) :=
    match skipWS cs with
    | .error e => .error e
    | .ok cs =>
    match cs with
    | [] => .error "unterminated list"
    | ')' :: rest => .ok (SExpr.ofList acc.reverse, rest)
    | '.' :: rest =>
        -- A lone `.` (followed by a delimiter/EOF) with a head already read is the
        -- dotted-cdr separator: `(a … z . tl)` ⇒ the improper list with final cdr
        -- `tl`. (A bare `.` is never a legal Lisp symbol, so this is unambiguous; a
        -- `.` that begins an atom — e.g. `.5` — is followed by an atom char and is
        -- parsed normally below.)
        let lone := match rest with | [] => true | c :: _ => !isAtomChar c
        if lone && !acc.isEmpty then
          match parseSExpr rest with
          | .error e => .error e
          | .ok (tl, rest2) =>
              match skipWS rest2 with
              | .error e => .error e
              | .ok (')' :: rest3) => .ok (acc.reverse.foldr SExpr.cons tl, rest3)
              | .ok _ => .error "malformed dotted list: expected ) after dotted cdr"
        else
          match parseSExpr cs with
          | .error e => .error e
          | .ok (sx, rest') => parseList rest' (sx :: acc)
    | _ =>
        match parseSExpr cs with
        | .error e => .error e
        | .ok (sx, rest) => parseList rest (sx :: acc)

  partial def parseQuote (tag : String) (cs : Stream)
      : Except String (SExpr × Stream) :=
    match parseSExpr cs with
    | .error e => .error e
    | .ok (sx, rest) =>
        let sym := SExpr.atom (.symbol { name := tag })
        let quoted := SExpr.ofList [sym, sx]
        .ok (quoted, rest)

  partial def parseSExpr (input : Stream) : Except String (SExpr × Stream) :=
    match skipWS input with
    | .error e => .error e
    | .ok cs =>
    match cs with
    | [] => .error "unexpected end of file"
    | '(' :: rest => parseList rest
    | ')' :: _ => .error "unexpected )"
    -- Reader-constructed head symbols use ACL2's uppercase names (`'x` reads as
    -- `(QUOTE x)`; the symbol is QUOTE, not quote).
    | '\'' :: rest => parseQuote "QUOTE" rest
    -- Backquote and comma are REFUSED (owner ruling 2026-12-11). They were
    -- read as lists headed by the made-up symbols QUASIQUOTE / UNQUOTE /
    -- UNQUOTE-SPLICING, which no ACL2 object is: ACL2 expands a backquote
    -- form at read time (`'`(a)` is `(QUOTE (A))`) and rejects a comma
    -- outside one. Backquote expansion is not modelled (BUG-034).
    | '`' :: _ =>
        .error "backquote unsupported — ACL2 expands it at read time, which \
                the reader does not model (fail-closed, see BUG-034)"
    | ',' :: _ =>
        .error "comma unsupported — legal only inside a backquote form, \
                which the reader does not model (fail-closed, see BUG-034)"
    -- A form feed is WHITESPACE to ACL2; here it is REFUSED (owner ruling
    -- 2026-12-11, BUG-036). It terminates a token but was not skipped, so
    -- the reader looped forever on an empty token.
    | '\x0c' :: _ =>
        .error "form feed (Page) character between tokens unsupported \
                (ACL2 reads it as whitespace; fail-closed, see BUG-036)"
    | '"' :: _ =>
        match readString cs with
        | .error e => .error e
        | .ok (str, rest) =>
            .ok (SExpr.atom (.string str), rest)
    | '|' :: rest =>
        let rec go : List Char → Stream → Except String (String × Stream)
          | _, [] => .error "unterminated escaped symbol"
          | acc, '|' :: rest => .ok (String.ofList acc.reverse, rest)
          | acc, h :: rest => go (h :: acc) rest
        match go [] rest with
        | .error e => .error e
        -- `|bar|` is read VERBATIM (no case change). But nil/t are ordinary
        -- symbols named "NIL"/"T", so `|NIL|` IS nil and `|T|` IS t (confirmed:
        -- (equal '|NIL| nil) = T in ACL2), while `|nil|` (name "nil") is a
        -- distinct symbol. Map the verbatim name to the canonical constructors.
        | .ok (str, rest) =>
            match asciiToken "symbol" str with
            | .error e => .error e
            | .ok () =>
            -- FAIL-CLOSED if the closing `|` is followed by more token chars
            -- (`|ABC|xyz`): that is the mixed-escaping case (per-run escaping
            -- unimplemented, BUG-010) — reading only `ABC` and leaving `xyz`
            -- would mis-parse. A proper delimiter/EOF is fine.
            match rest with
            | c :: _ =>
              if isAtomChar c then
                .error s!"escaped symbol |…| followed by more token chars \
                          (mixed per-run escaping unsupported; frontier — \
                          fail-closed, see BUG-010): |{str}|{c}…"
              else if str = "NIL" then .ok (SExpr.nil, rest)
              else if str = "T" then .ok (SExpr.t, rest)
              else .ok (SExpr.atom (.symbol { name := str }), rest)
            | [] =>
              if str = "NIL" then .ok (SExpr.nil, rest)
              else if str = "T" then .ok (SExpr.t, rest)
              else .ok (SExpr.atom (.symbol { name := str }), rest)
    | '#' :: '\\' :: rest =>
        -- ACL2 character syntax (acl2-fns.lisp `acl2-read-character-string`,
        -- researched in docs/notes/2026-07-08_acl2-character-semantics.md):
        -- the FIRST char after `#\` is taken literally (even if it is itself a
        -- terminator, e.g. `#\(`), then further chars are read up to a
        -- character terminator. A single char → that character; a multi-char
        -- token → case-insensitive match against the six names Space/Tab/
        -- Newline/Page/Rubout/Return (their codes); any other multi-char token
        -- is a reader ERROR (fail-closed, matching ACL2).
        match rest with
        | [] => .error "unexpected end of input after #\\"
        | c0 :: rest' =>
            let (more, tail) := span isCharTokChar rest'
            if more.isEmpty then
              -- single character: its code. ACL2 chars are 0–255; a code
              -- above that cannot arise from `sourceStream` and is refused
              -- (it was truncated mod 256 before BUG-028's fix). A multi-byte
              -- character after `#\` reaches the name arm below and is an
              -- error there, as in ACL2 (observed 2026-12-10: `#\é` is a
              -- reader error that halts the session).
              match charByte? c0 with
              | some b => .ok (SExpr.atom (.char b), tail)
              | none => .error "character literal with code above 255 (not an \
                                ACL2 character; read source through \
                                `Parse.sourceStream`)"
            else
              let name := (String.ofList (c0 :: more)).toUpper
              match name with
              | "SPACE"   => .ok (SExpr.atom (.char 32), tail)
              | "TAB"     => .ok (SExpr.atom (.char 9), tail)
              | "NEWLINE" => .ok (SExpr.atom (.char 10), tail)
              | "PAGE"    => .ok (SExpr.atom (.char 12), tail)
              | "RUBOUT"  => .ok (SExpr.atom (.char 127), tail)
              | "RETURN"  => .ok (SExpr.atom (.char 13), tail)
              | _ => .error s!"invalid character name #\\{String.ofList (c0 :: more)} \
                              (expected a single char or one of Space, Tab, \
                              Newline, Page, Rubout, Return)"
    -- Reader conditionals: the old implementation ignored the feature test
    -- (`#+` always dropped the guarded form, `#-` always kept it — both
    -- backwards from Common Lisp for a present feature). Evaluating feature
    -- expressions honestly needs a *features* model we don't have, so
    -- hard-fail instead of silently mistranslating source (fail-closed
    -- audit N4; no `#+`/`#-` in the current corpus).
    | '#' :: '+' :: _ =>
        .error "reader conditional #+ unsupported — the translator has no \
                *features* model (fail-closed; see 2026-07-06 audit N4)"
    | '#' :: '-' :: _ =>
        .error "reader conditional #- unsupported — the translator has no \
                *features* model (fail-closed; see 2026-07-06 audit N4)"
    -- Radix integer literals (standard CL reader; *acl2-readtable* leaves these
    -- to the default reader). `#x`/`#X` hex, `#b`/`#B` binary, `#o`/`#O` octal,
    -- and `#Nr`/`#NR` arbitrary radix 2–36. Digits and prefix are
    -- case-insensitive; a sign is allowed; the value is the INTEGER (BUG-005).
    | '#' :: c :: rest =>
        let mkInt : Except String (Int × Stream) → Except String (SExpr × Stream) := fun r =>
          match r with
          | .error e => .error e
          | .ok (n, rest') => .ok (SExpr.atom (.number (.int n)), rest')
        if c = 'c' ∨ c = 'C' then
          -- Read a proper two-element list before checking rationality.
          -- This also admits proper dotted notation and inner #C forms
          -- that normalize to a rational. Reader errors never use COMPLEX's
          -- guard-off completion on invalid components (BUG-009).
          match parseSExpr rest with
          | .error e => .error e
          | .ok (.cons r (.cons i .nil), tail) =>
            if Logic.rationalp r == .t && Logic.rationalp i == .t then
              .ok (Logic.complex r i, tail)
            else .error "complex literal #C requires two rational components"
          | .ok _ => .error "complex literal #C requires a proper list of two rationals"
        else if c = 'x' ∨ c = 'X' then mkInt (readRadixInt 16 rest)
        else if c = 'b' ∨ c = 'B' then mkInt (readRadixInt 2 rest)
        else if c = 'o' ∨ c = 'O' then mkInt (readRadixInt 8 rest)
        else if c = 'f' ∨ c = 'F' then
          -- `#f<float>` — ACL2's exact-rational float reader (BUG-011).
          readSharpF rest
        else if c = 'u' ∨ c = 'U' then
          -- `#u<numeral>` — ACL2's underscore-separated numeral (acl2-fns.lisp
          -- sharp-u-read:1416): read the following token, DISCARD every `_`, and
          -- parse the result as a number. A leading B/O/X (case-insensitive)
          -- makes it a radix literal (as if `#`-prefixed); otherwise it is a
          -- base-10 integer (BUG-011). Floats/rationals in `#u` are not modeled
          -- (fail-closed).
          let (rawTok, rest') := readAtom rest
          let stripped := (rawTok.toList.filter (· ≠ '_'))
          match stripped with
          | [] => .error "reader macro #u: no numeral"
          | d :: ds =>
            let bodyStr := String.ofList ds
            let parseIntStr : String → Except String (SExpr × Stream) := fun s =>
              match signedDecimal? s with
              | some n => .ok (SExpr.atom (.number (.int n)), rest')
              | none => .error s!"reader macro #u: {String.ofList stripped} is not a numeral"
            if d = 'x' ∨ d = 'X' then mkInt (readRadixInt 16 (bodyStr.toList ++ [' ']))
            else if d = 'b' ∨ d = 'B' then mkInt (readRadixInt 2 (bodyStr.toList ++ [' ']))
            else if d = 'o' ∨ d = 'O' then mkInt (readRadixInt 8 (bodyStr.toList ++ [' ']))
            else parseIntStr (String.ofList stripped)
        else if '0' ≤ c ∧ c ≤ '9' then
          -- `#Nr<digits>` — read the radix N (base-10, may be >1 digit), then
          -- `r`/`R`, then the digits in base N.
          let (radixDigits, afterRadix) := span (fun c => '0' ≤ c ∧ c ≤ '9') rest
          let radixStr := String.ofList (c :: radixDigits)
          match decimalNat? radixStr.toList, afterRadix with
          | some base, rc :: body =>
              if rc ≠ 'r' ∧ rc ≠ 'R' then
                .error s!"unrecognized reader macro: #{radixStr}… (expected #Nr radix)"
              else if base < 2 ∨ base > 36 then
                .error s!"radix literal #{radixStr}r: base must be 2–36"
              else mkInt (readRadixInt base body)
          | _, _ =>
              .error s!"unrecognized reader macro: #{radixStr}… (expected #Nr radix)"
        else .error s!"unrecognized reader macro: #{String.ofList [c]}"
    | '#' :: [] => .error "unexpected # at end of input"
    | ':' :: '|' :: rest =>
        -- `:|...|` — a keyword whose name is read VERBATIM from the escaped
        -- token (same rule as the top-level `|bar|` symbol path: no case
        -- change). ACL2 makes `:|ABC|` and `:abc` the SAME keyword (both name
        -- "ABC"), and `:|abc|` a DISTINCT one (name "abc").
        let rec goKw : List Char → Stream → Except String (String × Stream)
          | _, [] => .error "unterminated escaped keyword"
          | acc, '|' :: rest => .ok (String.ofList acc.reverse, rest)
          | acc, h :: rest => goKw (h :: acc) rest
        match goKw [] rest with
        | .error e => .error e
        | .ok (str, rest) =>
            match asciiToken "keyword" str with
            | .error e => .error e
            | .ok () =>
            -- FAIL-CLOSED on trailing token chars (mixed escaping, BUG-010).
            match rest with
            | c :: _ =>
              if isAtomChar c then
                .error s!"escaped keyword :|…| followed by more token chars \
                          (mixed per-run escaping unsupported; frontier — \
                          fail-closed, see BUG-010): :|{str}|{c}…"
              else .ok (SExpr.atom (.keyword str), rest)
            | [] => .ok (SExpr.atom (.keyword str), rest)
    | ':' :: _ =>
        let (tok, rest) := readAtom cs
        match asciiToken "keyword" tok with
        | .error e => .error e
        | .ok () =>
        let body := (tok.drop 1).toString
        -- The token after the colon is CHECKED (owner ruling 2026-12-11); it
        -- was taken as the keyword's name whatever it held. ACL2 rejects an
        -- empty name (`:`) and a further colon (`:a:b`, `:a::b`); it accepts
        -- `::foo` as `:FOO` (refused here, BUG-037) and `|`/`\` escapes
        -- inside the token (`:a|b|` is `:|Ab|`; not modelled, BUG-010).
        if body.isEmpty then
          .error "keyword with an empty name: a lone `:`"
        else if body.contains ':' then
          .error s!"malformed keyword token (more than one colon): {tok} \
                    (ACL2 reads `::foo` as `:FOO` and rejects the rest; \
                    fail-closed, see BUG-037)"
        else if body.contains '|' || body.contains '\\' then
          .error s!"keyword token with interior '|' or '\\' escape unsupported \
                    (per-run readtable escaping not implemented; frontier — \
                    fail-closed, see BUG-010): {tok}"
        else
        -- Bare keywords obey the same :upcase rule (name upcased); the KEYWORD
        -- package is implicit.
        let kw := body.map Char.toUpper
        .ok (SExpr.atom (.keyword kw), rest)
    | _ =>
        let (rawTok, rest) := readAtom cs
        -- An EMPTY token means the stream did not advance: fail rather than
        -- loop (every terminator is handled by an arm above, so this is a
        -- guard, not a reachable case).
        if rawTok.isEmpty then .error "reader made no progress (empty token)"
        -- A token of dots only (`.`, `..`, `...`) is not a symbol: ACL2
        -- rejects it ("dot context error" / "too many dots"; observed
        -- 2026-12-11). The dotted-pair separator is consumed by `parseList`
        -- and never reaches here.
        else if rawTok.all (· = '.') then
          .error s!"a token of dots only is not a symbol: {rawTok}"
        else
        match asciiToken "symbol" rawTok with
        | .error e => .error e
        | .ok () =>
        -- FAIL-CLOSED on mixed/partial escaping within a token (BUG-010).
        -- `readAtom` treats `|` and `\` as ordinary atom chars, so a token
        -- with an interior/leading escaped RUN (`a|B|c`, `foo\Bar`) is NOT
        -- handled by the whole-token `|bar|` branch above — ACL2 upcases the
        -- UNESCAPED runs and keeps escaped runs verbatim within one token,
        -- which we do not implement. Rather than silently upcase wholesale
        -- (a wrong symbol name), hard-fail: this is a frontier, not a value.
        if rawTok.contains '|' || rawTok.contains '\\' then
          .error s!"symbol token with interior '|' or '\\' escape unsupported \
                    (per-run readtable escaping not implemented; frontier — \
                    fail-closed, see BUG-010): {rawTok}"
        else
        let tok := normalizeSymbolName rawTok
        -- nil/t recognition against the UPCASED token (ACL2 names "NIL"/"T").
        if tok = "NIL" then .ok (SExpr.nil, rest)
        else if tok = "T" then .ok (SExpr.t, rest)
        else if rawTok.contains ':' then
          -- PACKAGE-QUALIFIED token. In the CL reader an unescaped colon is
          -- ALWAYS a package marker; leading-colon keywords (`:foo`) and
          -- `|…|`-escaped tokens were handled by the branches above, so a
          -- colon-bearing token HERE is a package reference and NEVER a
          -- number or dotted symbol.
          --
          -- The ONLY prefix accepted is `acl2::` (owner ruling 2026-12-11),
          -- which names the package every unprefixed token is already read
          -- in: `acl2::foo` IS `foo`. Every other prefix is REFUSED, where
          -- before the package was carried into the symbol unchecked:
          --  * a package that does not exist (`foo::bar`) is a reader error
          --    in ACL2 and was read as a symbol;
          --  * `common-lisp::car` IS `car` in ACL2 (the ACL2 package imports
          --    it) and was read as a second, distinct `CAR` — the spelling
          --    the soundness result (`Soundness/SymTarget.lean`) needs the
          --    reader never to produce;
          --  * `keyword::foo` (the keyword `:foo`), `common-lisp::nil`/`t`
          --    and symbols of other real packages (`acl2-pc::x`) were read
          --    as ACL2 reads them; they are refused all the same, because
          --    telling them from the first two cases needs the package and
          --    import tables the reader does not have (BUG-035).
          -- Single-colon `pkg:name` is EXTERNAL-symbol access (`keyword:foo`
          -- IS `:foo`, `acl2:car` is a reader ERROR in ACL2); it is refused
          -- for every package (BUG-015). Any other colon shape (`a:::b`,
          -- `a::b::c`, `foo::`, `a:b::c`) is malformed. Splitting on "::"
          -- separates them: a valid form yields exactly two nonempty parts
          -- with no residual colon.
          match rawTok.splitOn "::" with
          | [pkg, name] =>
              if pkg.isEmpty || name.isEmpty || pkg.contains ':' || name.contains ':' then
                .error s!"malformed package-qualified symbol: {rawTok}"
              else if normalizePackageName pkg != "ACL2" then
                .error s!"package prefix other than `acl2::` unsupported \
                          (the reader has no package or import tables; \
                          fail-closed, see BUG-035): {rawTok}"
              else
                let n := normalizeSymbolName name
                -- `acl2::nil` / `acl2::t` ARE nil / t (the ACL2 package
                -- imports them; verified vs running ACL2 2026-07-11): map
                -- to the canonical values, as for the unprefixed tokens.
                -- `acl2::123` is the SYMBOL named "123", not a number.
                if n == "NIL" then .ok (SExpr.nil, rest)
                else if n == "T" then .ok (SExpr.t, rest)
                else .ok (SExpr.atom (.symbol { name := n }), rest)
          | _ =>
              -- zero `::` (single-colon `pkg:name`) or more than one (`a::b::c`)
              .error s!"single-colon or malformed package marker unsupported \
                        (external-symbol access `pkg:name` needs per-package \
                        export tables; frontier — fail-closed, see BUG-015): \
                        {rawTok}"
        else
          -- Numerals are read STRICTLY (`signedDecimal?` / `decimalNat?`):
          -- `[sign] digit+` and `[sign] digit+ / digit+`, nothing else. A
          -- token that is not one (`1_000`, `5/+2`, `1/2/3`) is a symbol, as
          -- in ACL2.
          match signedDecimal? tok with
          | some n => .ok (SExpr.atom (.number (.int n)), rest)
          | none =>
            if tok.contains '/' then
              let parts := tok.splitOn "/"
              match parts with
              | [numStr, denStr] =>
                  match signedDecimal? numStr, decimalNat? denStr.toList with
                  -- Route through `Logic.mkNumber` so the literal is normalized
                  -- exactly as ACL2's reader does: gcd-reduce, and collapse a
                  -- denominator-1 rational to the integer (so `4/2` reads as the
                  -- integer 2 and `2/4` as `1/2`). Building `.rational n d` raw
                  -- here was the number-normalization divergence the
                  -- differential suite pinned (5/1 ≠ 5, 2/4 ≠ 1/2).
                  | some n, some d =>
                    if d == 0 then .error s!"zero denominator in rational literal: {tok} (BUG-030)"
                    else .ok (Logic.mkNumber n d, rest)
                  | _, _ => .ok (SExpr.atom (.symbol { name := tok }), rest)
              | _ => .ok (SExpr.atom (.symbol { name := tok }), rest)
            else if numericTokenIsFloat tok then
              -- BUG-004: ACL2 uses the standard CL reader at *read-base* = 10
              -- (acl2.lisp:2026 / axioms.lisp:21116). A token matching CL FLOAT
              -- syntax (a fractional digit after '.', or an exponent marker) is
              -- a float, which ACL2 has no type for — its reader REFUSES it.
              .error s!"float literal unsupported — ACL2 has no floating-point \
                        type (its reader refuses '{tok}'); fail-closed (BUG-004)"
            else if trailingDotInteger? tok |>.isSome then
              -- [sign] digit+ '.' (trailing dot, no fractional digit) is a
              -- DECIMAL INTEGER in CL (the dot forces base 10): 1.=1, -5.=-5.
              .ok (SExpr.atom (.number (.int (trailingDotInteger? tok).get!)), rest)
            else if tok.contains '.' then
              -- a '.'-bearing token that is neither a float nor a trailing-dot
              -- integer (e.g. FOO.BAR) is an ordinary symbol.
              .ok (SExpr.atom (.symbol { name := tok }), rest)
            else
              -- colon-free, dot-free, non-numeric: a plain ACL2-package symbol.
              .ok (SExpr.atom (.symbol { name := tok }), rest)
end

/-- Parse all s-expressions from a reader stream. -/
partial def parseStream (input : Stream) : Except String (List SExpr) :=
  let rec loop : Stream → List SExpr → Except String (List SExpr)
    | cs, acc =>
      match skipWS cs with
      | .error e => .error e
      | .ok cs =>
      match cs with
      | [] => .ok acc.reverse
      | ')' :: _ => .error "extra )"
      | _ =>
          match parseSExpr cs with
          | .error e => .error e
          | .ok (sx, rest) => loop rest (sx :: acc)
  loop input []

/-- Parse all s-expressions from a string (read as its UTF-8 bytes). -/
def parseAll (str : String) : Except String (List SExpr) :=
  parseStream (sourceStream str)

/-- Parse all s-expressions from source bytes — a file or stream as ACL2
    reads it, valid UTF-8 or not. -/
def parseAllBytes (bs : ByteArray) : Except String (List SExpr) :=
  parseStream (byteStream bs)

/-- Parse source text holding EXACTLY ONE s-expression (read as its UTF-8
    bytes, like every other entry point). Anything after it other than
    whitespace and comments is an error: the single-expression commands
    (`acl2lean eval "<expr>"`) and the test helpers read their input with
    this, so `(car x) junk` is refused rather than read as `(car x)`. -/
def parseOne (input : String) : Except String SExpr := do
  let (sx, rest) ← parseSExpr (sourceStream input)
  let rest ← skipWS rest
  if rest.isEmpty then
    pure sx
  else
    throw s!"unexpected trailing input: {String.ofList rest}"

private def parsedUppercaseDefunLooksRight : Bool :=
  match parseOne "(DEFUN FOO (X) (DECLARE (XARGS :GUARD (INTEGERP X))) (IF T X NIL))" with
  | .ok sx =>
      match Event.classify sx with
      | .ok (.defun { name := "FOO", .. } [{ name := "X", .. }] _ decls body) =>
          decls.length = 1 && body.headSymbol? = some { name := "IF" }
      | _ => false
  | .error _ => false

private def parsedQualifiedBuiltinLooksRight : Bool :=
  match parseOne "ACL2::CAR" with
  | .ok (SExpr.atom (.symbol { package := "ACL2", name := "CAR", .. })) => true
  | _ => false

private def parsedUppercaseKeywordLooksRight : Bool :=
  match parseOne ":SYSTEM" with
  | .ok (SExpr.atom (.keyword "SYSTEM")) => true
  | _ => false

private def parsedDefthmMetadataLooksRight : Bool :=
  match parseOne "(DEFTHM FOO (EQUAL X X) :RULE-CLASSES (:LINEAR :REWRITE) :HINTS ((\"Goal\" :USE BAR :IN-THEORY (DISABLE BAZ))))" with
  | .ok sx =>
      match Event.classify sx with
      | .ok (.defthm { name := "FOO", .. } info) =>
          info.ruleClasses.map (·.name) = ["linear", "rewrite"] &&
            match info.hintGoals with
            | [hint] =>
                hint.goal = "Goal" &&
                hint.findOption? "use" = some (.atom (.symbol { name := "BAR" })) &&
                hint.inTheory? = some (.disable [.atom (.symbol { name := "BAZ" })])
            | _ => false
      | _ => false
  | .error _ => false

private def parsedTopLevelInTheoryLooksRight : Bool :=
  match parseOne "(IN-THEORY (E/D (COMMUTATIVITY-OF-+)
                                 (ASSOCIATIVITY-OF-+)))" with
  | .ok sx =>
      match Event.classify sx with
      | .ok (.inTheory expr) =>
          TheoryExpr.ofSExpr expr =
            .e_d
              [.atom (.symbol { name := "COMMUTATIVITY-OF-+" })]
              [.atom (.symbol { name := "ASSOCIATIVITY-OF-+" })]
      | _ => false
  | .error _ => false

private def parsedWithOutputWrappedDefthmLooksRight : Bool :=
  match parseOne "(WITH-OUTPUT :OFF :ALL (DEFTHM WRAPPED (EQUAL X X)))" with
  | .ok sx =>
      match Event.classify sx with
      | .ok (.defthm { name := "WRAPPED", .. } info) =>
          info.body = SExpr.ofList
            [ .atom (.symbol { name := "EQUAL" })
            , .atom (.symbol { name := "X" })
            , .atom (.symbol { name := "X" })
            ]
      | _ => false
  | .error _ => false

/-- A `make-event` whose form is built with backquote is REFUSED by the
    reader (owner ruling 2026-12-11; BUG-034). Until then this guard pinned
    that the backquoted skeleton was read as a made-up `(QUASIQUOTE …)` list
    and its nested `defthm`s recovered from it. -/
private def backquotedMakeEventIsRefused : Bool :=
  match parseOne "(MAKE-EVENT `(ENCAPSULATE NIL
                                 (LOCAL
                                  (DEFTHM CHECK-IT!-WORKS
                                    (EQUAL X X)
                                    :RULE-CLASSES NIL))))" with
  | .ok _ => false
  | .error _ => true

private def parsedProofBuilderInstructionsLookRight : Bool :=
  match parseOne "(DEFTHM APPLY$-PRIM-META-FN-CORRECT
                     (EQUAL (APPLY$-PRIM-META-FN-EV TERM ALIST)
                            (APPLY$-PRIM-META-FN-EV (META-APPLY$-PRIM TERM) ALIST))
                     :INSTRUCTIONS
                     ((QUIET!
                       (:BASH (\"Goal\"
                               :IN-THEORY '((:DEFINITION HONS-ASSOC-EQUAL)
                                            (:DEFINITION HONS-EQUAL))))
                       (:IN-THEORY (UNION-THEORIES
                                    '((:DEFINITION APPLY$-PRIM))
                                    (CURRENT-THEORY :HERE)))
                       (:REPEAT :PROVE)))
                     :RULE-CLASSES ((:META :TRIGGER-FNS (APPLY$-PRIM))))" with
  | .ok sx =>
      match Event.classify sx with
      | .ok (.defthm { name := "APPLY$-PRIM-META-FN-CORRECT", .. } info) =>
          match info.instructions with
          | [ .block "quiet!" [bashInst, theoryInst, .block "repeat" [.atom "prove"]] ] =>
              let bashOk :=
                match bashInst.goalHints with
                | [hint] =>
                    hint.goal = "Goal" &&
                      hint.inTheory?.isSome
                | _ => false
              let theoryOk :=
                match theoryInst.theoryExpr? with
                | some (.raw expr) =>
                    match expr.toList? with
                    | some (.atom (.symbol head) :: _) => head.isNamed "UNION-THEORIES"
                    | _ => false
                | _ => false
              bashOk && theoryOk
          | _ => false
      | _ => false
  | .error _ => false

#guard parsedQualifiedBuiltinLooksRight
#guard parsedUppercaseKeywordLooksRight
#guard parsedUppercaseDefunLooksRight
#guard parsedDefthmMetadataLooksRight
#guard parsedTopLevelInTheoryLooksRight
#guard parsedWithOutputWrappedDefthmLooksRight
#guard backquotedMakeEventIsRefused
#guard parsedProofBuilderInstructionsLookRight

end Parse

end ACL2
