import Std.Data.HashMap
import Lean
import Init.Data.Rat.Basic

open Lean

namespace ACL2

/-- Decidable symbol-identity CANONICITY (BUG-013 minimal fix + BUG-014): the
    `COMMON-LISP` package's `NIL` and `T` are exactly ACL2's `nil`/`t`, whose
    canonical representations are the `SExpr.nil` constructor and `SExpr.t`
    (the ACL2-package `T` symbol, viewed as COMMON-LISP by `lexorder`). A
    `Symbol` value spelling them as COMMON-LISP symbols would be a SECOND
    representation of the same ACL2 object — the BUG-012 duplication pattern
    in the symbol space (breaking `equal` faithfulness and lexorder
    antisymmetry/transitivity) — so it is unrepresentable. Likewise the
    entire `KEYWORD` package (BUG-014): `keyword::foo` IS `:foo` in ACL2
    (verified 2026-07-12: `(equal :foo 'keyword::foo)` = `T`), and keywords
    already have a canonical representation, the `Atom.keyword` constructor —
    a `Symbol` in package `KEYWORD` would duplicate it. The parser maps all
    these spellings to the canonical values. Full package-import modeling
    (the ~977 COMMON-LISP imports, e.g. `'car`'s true package) remains
    BUG-013. -/
def canonSym (pkg name : String) : Bool :=
  !(pkg == "COMMON-LISP" && (name == "NIL" || name == "T")) && pkg != "KEYWORD"

/-- Symbols cover ACL2 package-qualified names (e.g. `ACL2::CAR`).
    The canonicity field has a tactic default that closes for any literal
    package (and for the default "ACL2" package with a COMPUTED name, since
    `canonSym` short-circuits on the package alone) — so existing literal
    and parser construction sites elaborate unchanged; only a site that
    computes the PACKAGE must supply the proof (or map to nil/t) itself. -/
structure Symbol where
  package : String := "ACL2"
  name : String
  canon : canonSym package name = true := by first | rfl | decide

instance : Inhabited Symbol := ⟨{ name := "" }⟩

/-- Equality on `Symbol` is equality of the DATA; the canonicity proof is
    propositionally irrelevant. -/
instance : DecidableEq Symbol := fun a b =>
  if h : a.package = b.package ∧ a.name = b.name then
    .isTrue (by cases a; cases b; obtain ⟨h1, h2⟩ := h; subst h1; subst h2; rfl)
  else
    .isFalse (fun hc => by cases hc; exact h ⟨rfl, rfl⟩)

instance : Hashable Symbol where
  hash s := hash (s.package, s.name)

-- BEq via DecidableEq (kernel-reducible, lawful; needed for
-- Std.HashMap.getElem?_insert).
instance : BEq Symbol where
  beq a b := decide (a = b)

instance : LawfulBEq Symbol where
  eq_of_beq h := of_decide_eq_true h
  rfl := decide_eq_true rfl

namespace Symbol

@[inline] def normalizedName (s : Symbol) : String :=
  s.name.map Char.toLower

/-- Is `s` the ACL2-package symbol called `name`?

    The symbol's name is stored UPPERCASE by the parser (ACL2 readtable
    :upcase; BUG-002). The target `name` must therefore ALSO be uppercase
    (all call sites use uppercase literals — "QUOTE"/"IF"/"CAR"/…). We use
    direct string comparison, which is kernel-reducible (unlike
    String.map Char.toLower, which goes through @[irreducible]
    String.mapAux and blocks kernel reduction in proofs — so a
    case-folding comparator would break the by-decide reduction proofs in
    EvalLemmas/DpLift). This compares against the real stored name; it is
    NOT a case-insensitive fold.

    The PACKAGE is compared too (owner ruling 2026-12-11). Every name this
    is asked about (`QUOTE`, `IF`, `LAMBDA`, `T`, event and hint heads) is a
    symbol of the ACL2 package, or one it imports from COMMON-LISP, whose
    canonical representation has package field `"ACL2"`. A like-named symbol
    of another package (`ACL2-PC::IF`) is a different ACL2 object; comparing
    names alone treated it as the special form. The name is compared FIRST:
    most questions are answered "no" by it, so the replay's `decide` proofs
    of those reduce as they did before the package was compared. -/
@[inline] def isNamed (s : Symbol) (name : String) : Bool :=
  s.name == name && s.package == "ACL2"

end Symbol

instance : Repr Symbol where
  reprPrec s _ :=
    if s.package == "ACL2" then s.name else s.package ++ "::" ++ s.name

/-- Keywords are stored without the leading colon. -/
abbrev Keyword := String

/-- Decidable CANONICITY of a ratio: denominator ≥ 2 and the fraction is in
    lowest terms. This is exactly ACL2's number value space: every ACL2
    rational with denominator 1 IS an integer, and ratios are always reduced —
    `2/4` is not a distinct object from `1/2`. -/
def canonRat (n : Int) (d : Nat) : Bool := 2 ≤ d && n.natAbs.gcd d == 1

/-- ACL2 numbers, CANONICAL BY CONSTRUCTION (BUG-012, Option A —
    docs/notes/2026-07-11_canonical-number-design.md): one representation per
    value, mirroring ACL2's value-space restriction at the type level. A
    `rational` carries the (proof-irrelevant, decidable) canonicity invariant;
    construct via `Logic.mkNumber`, never raw. Genuine complex rationals have
    canonical rational components and a nonzero imaginary part (BUG-009);
    construct via `Number.fromParts`, which collapses zero imaginary parts.
    There is NO decimal constructor
    — ACL2 has no such value type (the former `decimal` was unreachable from
    the parser/evaluator). -/
inductive Number
  | int (value : Int)
  | rational (numerator : Int) (denominator : Nat)
             (canon : canonRat numerator denominator = true)
  | complex (real imag : Rat) (imagNonzero : imag.num ≠ 0)

/-- Equality on `Number` is equality of the DATA; the canonicity proofs are
    propositionally irrelevant. -/
instance : DecidableEq Number := fun a b =>
  match a, b with
  | .int m, .int n =>
    if h : m = n then .isTrue (by subst h; rfl)
    else .isFalse (fun hc => by cases hc; exact h rfl)
  | .rational n1 d1 c1, .rational n2 d2 c2 =>
    if h : n1 = n2 ∧ d1 = d2 then
      .isTrue (by obtain ⟨h1, h2⟩ := h; subst h1; subst h2; rfl)
    else
      .isFalse (fun hc => by cases hc; exact h ⟨rfl, rfl⟩)
  | .int _, .rational _ _ _ => .isFalse (by intro h; cases h)
  | .rational _ _ _, .int _ => .isFalse (by intro h; cases h)
  | .complex r₁ i₁ _, .complex r₂ i₂ _ =>
    if h : r₁ = r₂ ∧ i₁ = i₂ then
      .isTrue (by obtain ⟨hr, hi⟩ := h; subst hr; subst hi; rfl)
    else .isFalse (fun hc => by cases hc; exact h ⟨rfl, rfl⟩)
  | .complex .., .int _ | .complex .., .rational .. =>
    .isFalse (by intro h; cases h)
  | .int _, .complex .. | .rational .., .complex .. =>
    .isFalse (by intro h; cases h)

namespace Number

/-- Embed a canonical rational in ACL2's integer/proper-ratio value space. -/
def fromRat (q : Rat) : Number :=
  if hd : q.den = 1 then .int q.num
  else .rational q.num q.den (by
    have hp := q.den_pos
    have hc := q.reduced
    simp only [canonRat, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
    exact ⟨by omega, hc⟩)

/-- Canonical numeric construction: an imaginary zero is a rational value. -/
def fromParts (real imag : Rat) : Number :=
  if hi : imag.num = 0 then fromRat real
  else .complex real imag hi

/-- ACL2 rational spelling, including integer spelling for denominator one.
    Core Rat's Lean-expression printer is not an ACL2 reader format. -/
def ratString (q : Rat) : String :=
  if q.den == 1 then toString q.num else s!"{q.num}/{q.den}"

end Number

instance : Repr Number where
  reprPrec n _ := match n with
    | .int v => repr v
    | .rational n d _ => s!"{n}/{d}"
    | .complex r i _ => s!"#C({Number.ratString r} {Number.ratString i})"

inductive Atom
  | symbol (value : Symbol)
  | keyword (value : Keyword)
  /-- An ACL2 STRING: a finite sequence of ACL2 characters, i.e. of codes
      0–255 — stored as exactly that, the list of codes (BUG-028). Every
      value of this type is an ACL2 string and every ACL2 string is one
      value: there is no invariant to carry and nothing to truncate
      (`coerce` to a list is a `map`). It is NOT a Lean `String` (Unicode
      scalar values), which contains strings ACL2 does not have. Source text
      denotes the string of its BYTES (`Parse.sourceStream`): ACL2 reads and
      prints one character per byte. -/
  | string (value : List UInt8)
  | number (value : Number)
  /-- An ACL2 CHARACTER: the code points 0–255 exactly (ACL2's character
      domain — `char-code` is `< 256`). Stored as the raw code. A character is
      a DISTINCT object from the like-named symbol/string under `equal`. -/
  | char (value : UInt8)
  deriving DecidableEq

/-- Render a character the way ACL2's printer does (axioms.lisp:22537, kept in
    sync with the reader `acl2-read-character-string`): `#\` then, for the six
    named codes, the NAME; otherwise the raw character. See
    docs/notes/2026-07-08_acl2-character-semantics.md. -/
def reprChar (c : UInt8) : String :=
  "#\\" ++ match c.toNat with
    | 10  => "Newline"
    | 32  => "Space"
    | 12  => "Page"
    | 9   => "Tab"
    | 127 => "Rubout"
    | 13  => "Return"
    | n   => String.singleton (Char.ofNat n)

/-- The bytes of an ACL2 string as TEXT, one code point (0–255) per byte.
    For display, and for the places that use an ACL2 string as a Lean-side
    name (`in-package`, `include-book`, proof-log fields). Written out one
    byte per code point (`Main.lean`), this is ACL2's own output. -/
def bytesToText (bs : List UInt8) : String :=
  String.ofList (bs.map fun b => Char.ofNat b.toNat)

/-- The ACL2 string a piece of Lean text denotes: its UTF-8 bytes, which is
    what ACL2 reads from the same text in a source file. The identity on
    ASCII. -/
def textToBytes (s : String) : List UInt8 := s.toUTF8.toList

/-- Render a string the way ACL2's printer does: between double quotes, with
    a backslash before each `"` and `\` and every other character raw (a
    newline prints as a newline). -/
def reprString (bs : List UInt8) : String :=
  "\"" ++ String.ofList (bs.foldr (fun b acc =>
    let c := Char.ofNat b.toNat
    if c = '"' ∨ c = '\\' then '\\' :: c :: acc else c :: acc) []) ++ "\""

instance : Repr Atom where
  reprPrec a _ := match a with
    | .symbol s => repr s
    | .keyword k => ":" ++ k
    | .string s => reprString s
    | .number n => repr n
    | .char c => reprChar c

/-- Minimal s-expression structure to model ACL2 source. -/
inductive SExpr
  | nil
  | atom (a : Atom)
  | cons (car : SExpr) (cdr : SExpr)
  deriving DecidableEq, Inhabited

/-- ACL2 `t` — the canonical truthy value. -/
-- ACL2's `t` is the symbol with name "T" (readtable :upcase; symbol-name = "T").
abbrev SExpr.t : SExpr := .atom (.symbol { name := "T" })

namespace SExpr

/-- Build a proper list. -/
@[simp] def ofList : List SExpr → SExpr
  | [] => SExpr.nil
  | a :: tl => SExpr.cons a (ofList tl)

/-- Attempt to view an s-expression as a proper list. -/
def toList? : SExpr → Option (List SExpr)
  | .nil => .some []
  | .atom _ => .none
  | .cons hd tl => do
      let rest ← toList? tl
      .some (hd :: rest)

/-- Return the first symbol for quick event classification. -/
def headSymbol? : SExpr → Option Symbol
  | .cons (.atom (.symbol s)) _ => some s
  | .cons (.atom (.keyword _)) _ => none
  | .cons (.atom _) _ => none
  | _ => none

end SExpr

partial def SExpr.toString : SExpr → String
  | .nil => "NIL"
  | .atom a => s!"{repr a}"
  -- ACL2's printer ABBREVIATES a 2-element list whose CAR is the symbol QUOTE:
  -- `(quote X)` prints as `'X` (BUG-003). This fires ONLY for the exact
  -- 2-element form (`(quote)`, `(quote a b)`, and improper `(1 quote a)` all
  -- print literally, handled by the general spine below), and — because the
  -- recursive `SExpr.toString` call re-enters here — at ANY nesting depth.
  | .cons (.atom (.symbol s)) (.cons x .nil) =>
    if s.name == "QUOTE" then "'" ++ SExpr.toString x
    else "(" ++ SExpr.toString (.atom (.symbol s)) ++ " " ++ SExpr.toString x ++ ")"
  | s@(.cons _ _) =>
    -- Render a cons like ACL2 (and standard Lisp): walk the list spine,
    -- printing successive CARs space-separated, and use the dot ONLY for a
    -- final non-nil atomic cdr — so `(1 . (2 . 3))` prints as `(1 2 . 3)` and
    -- a proper list `(1 2 3)` has no dot. (The old code special-cased only the
    -- fully-proper case and emitted nested dotted pairs otherwise, which ACL2
    -- never prints — a serialization-fidelity gap for the differential surface.)
    "(" ++ spine s ++ ")"
where
  /-- Render the elements of a (possibly improper) list without the enclosing
      parens: `a b c` for a proper list, `a b . tl` for an improper one. -/
  spine : SExpr → String
  | .cons car .nil => SExpr.toString car
  | .cons car (tl@(.cons _ _)) => SExpr.toString car ++ " " ++ spine tl
  | .cons car cdr => SExpr.toString car ++ " . " ++ SExpr.toString cdr
  | other => SExpr.toString other

instance : ToString SExpr where
  toString := SExpr.toString

instance : Repr SExpr where
  reprPrec s _ := s.toString

structure TheoremOption where
  key : Keyword
  value : SExpr
  deriving DecidableEq, Inhabited, Repr

inductive TheoryExpr
  | enable (items : List SExpr)
  | disable (items : List SExpr)
  | e_d (enabled : List SExpr) (disabled : List SExpr)
  | raw (expr : SExpr)
  deriving DecidableEq, Inhabited, Repr

structure GoalHint where
  goal : String
  options : List TheoremOption := []
  deriving DecidableEq, Inhabited, Repr

inductive ProofInstruction
  | atom (name : String)
  | command (name : String) (args : List SExpr := [])
  | block (name : String) (steps : List ProofInstruction)
  | raw (expr : SExpr)
  deriving Inhabited, Repr

structure RuleClass where
  name : String
  options : List TheoremOption := []
  deriving DecidableEq, Inhabited, Repr

structure TheoremInfo where
  body : SExpr
  options : List TheoremOption := []
  deriving DecidableEq, Inhabited, Repr

namespace TheoremOption

@[inline] private def normalizeKey (key : Keyword) : Keyword :=
  key.map Char.toLower

/-- Parse a keyword/value plist into options — fails CLOSED on a malformed
    plist. (Was `panic!`, which in Lean prints and returns the `Inhabited`
    default `[]` rather than aborting — a loud default, not a hard fail;
    fail-closed audit 2026-07-06.) -/
def fromSExprs : List SExpr → Except String (List TheoremOption)
  | .atom (.keyword key) :: value :: rest => do
      pure ({ key := normalizeKey key, value } :: (← fromSExprs rest))
  | [] => .ok []
  | [.atom (.keyword key)] => .error s!"keyword without value in theorem options: :{key}"
  | item :: _ => .error s!"expected keyword in theorem options, got: {repr item}"

def findValue? (options : List TheoremOption) (key : Keyword) : Option SExpr :=
  let key := normalizeKey key
  (options.find? fun option => option.key = key).map (·.value)

def render (option : TheoremOption) : String :=
  s!":{option.key} {option.value}"

end TheoremOption

namespace TheoryExpr

private def unpackItems (expr : SExpr) : List SExpr :=
  match expr.toList? with
  | some items => items
  | none => [expr]

def ofSExpr (expr : SExpr) : TheoryExpr :=
  match expr.toList? with
  | some (SExpr.atom (.symbol head) :: rest) =>
      if head.isNamed "ENABLE" then
        .enable rest
      else if head.isNamed "DISABLE" then
        .disable rest
      else if head.isNamed "E/D" then
        match rest with
        | [enabled, disabled] => .e_d (unpackItems enabled) (unpackItems disabled)
        | _ => .raw expr
      else
        .raw expr
  | _ => .raw expr

private def renderItems (items : List SExpr) : String :=
  String.intercalate ", " (items.map toString)

def summary : TheoryExpr → String
  | .enable items => s!"enable [{renderItems items}]"
  | .disable items => s!"disable [{renderItems items}]"
  | .e_d enabled disabled =>
      s!"e/d enable [{renderItems enabled}] disable [{renderItems disabled}]"
  | .raw expr => toString expr

end TheoryExpr

namespace GoalHint

private def renderGoal (expr : SExpr) : String :=
  match expr with
  | .atom (.string s) => bytesToText s
  | .atom (.symbol s) => toString (SExpr.atom (.symbol s))
  | _ => toString expr

def ofSExpr? (expr : SExpr) : Option GoalHint := do
  let items ← expr.toList?
  match items with
  | goalExpr :: rest =>
      -- display-metadata helper: a malformed plist joins this function's
      -- existing `none` arms (silent-drop inventory, deferred class — the
      -- load-bearing gate is `Event.classify`, which THROWS on it)
      some { goal := renderGoal goalExpr,
             options := ← (TheoremOption.fromSExprs rest).toOption }
  | [] => none

def findOption? (hint : GoalHint) (key : Keyword) : Option SExpr :=
  TheoremOption.findValue? hint.options key

def inTheory? (hint : GoalHint) : Option TheoryExpr :=
  hint.findOption? "in-theory" |>.map TheoryExpr.ofSExpr

def summary (hint : GoalHint) : String :=
  let basics :=
    [ hint.findOption? "use" |>.map (fun useExpr => s!"use {useExpr}")
    , hint.inTheory? |>.map (fun theoryExpr => s!"in-theory {theoryExpr.summary}")
    , hint.findOption? "induct" |>.map (fun inductExpr => s!"induct {inductExpr}")
    , hint.findOption? "expand" |>.map (fun expandExpr => s!"expand {expandExpr}")
    , hint.findOption? "do-not-induct" |>.map (fun dniExpr => s!"do-not-induct {dniExpr}")
    ].filterMap id
  let handled := ["use", "in-theory", "induct", "expand", "do-not-induct"]
  let extras :=
    hint.options
      |>.filter (fun option => !handled.contains option.key)
      |>.map TheoremOption.render
  let parts := basics ++ extras
  if parts.isEmpty then
    s!"hint {hint.goal}"
  else
    s!"hint {hint.goal}: {String.intercalate "; " parts}"

end GoalHint

namespace ProofInstruction

@[inline] private def renderIndent (indent : Nat) : String :=
  String.ofList (List.replicate indent ' ')

private def instructionName? : SExpr → Option String
  -- Proof-builder instruction names are matched case-INSENSITIVELY against
  -- lowercase literals (`"bash"`, `"quiet!"`, …) below, so canonicalize to
  -- lowercase for BOTH keyword and symbol heads. (Symbol/keyword names are now
  -- stored uppercase — readtable :upcase — so a raw keyword key would be
  -- uppercase and miss those matches.)
  | .atom (.keyword key) => some (key.map Char.toLower)
  | .atom (.symbol sym) => some sym.normalizedName
  | _ => none

private def isQuotedName (name : String) : Bool :=
  name = "quote" || name = "quasiquote" || name = "unquote" || name = "unquote-splicing"

private def allowsNestedSteps (name : String) : Bool :=
  name = "quiet!" || name = "repeat"

private def looksLikeInstruction : SExpr → Bool
  | .atom (.keyword _) => true
  | .atom (.symbol _) => true
  | expr =>
      match expr.toList? with
      | some (head :: _) =>
          match instructionName? head with
          | some name => !isQuotedName name
          | none => false
      | _ => false

partial def ofSExpr : SExpr → ProofInstruction
  | .atom (.keyword key) => .atom (key.map Char.toLower)
  | .atom (.symbol sym) => .atom sym.normalizedName
  | expr =>
      match expr.toList? with
      | some (head :: rest) =>
          match instructionName? head with
          | some name =>
              if allowsNestedSteps name && rest.all looksLikeInstruction then
                .block name (rest.map ofSExpr)
              else
                .command name rest
          | none => .raw expr
      | _ => .raw expr

private def goalHintsFromExpr (expr : SExpr) : List GoalHint :=
  match GoalHint.ofSExpr? expr with
  | some hint => [hint]
  | none =>
      match expr.toList? with
      | some items => items.filterMap GoalHint.ofSExpr?
      | none => []

def goalHints : ProofInstruction → List GoalHint
  | .command "bash" args => (args.map goalHintsFromExpr).foldr List.append []
  | _ => []

def theoryExpr? : ProofInstruction → Option TheoryExpr
  | .command "in-theory" [expr] => some (TheoryExpr.ofSExpr expr)
  | _ => none

private def renderArgs (args : List SExpr) : String :=
  String.intercalate "; " (args.map toString)

partial def renderLines (indent : Nat := 0) : ProofInstruction → List String
  | .atom name => [s!"{renderIndent indent}{name}"]
  | .raw expr => [s!"{renderIndent indent}{expr}"]
  | .command "bash" args =>
      let hints := goalHints (.command "bash" args)
      if hints.isEmpty then
        [s!"{renderIndent indent}bash: {renderArgs args}"]
      else
        let header := s!"{renderIndent indent}bash:"
        let hintLines := hints.map (fun hint => s!"{renderIndent (indent + 2)}{hint.summary}")
        header :: hintLines
  | inst@(.command "in-theory" args) =>
      match inst.theoryExpr? with
      | some theoryExpr => [s!"{renderIndent indent}in-theory: {theoryExpr.summary}"]
      | none => [s!"{renderIndent indent}in-theory: {renderArgs args}"]
  | .command name args =>
      if args.isEmpty then
        [s!"{renderIndent indent}{name}"]
      else
        [s!"{renderIndent indent}{name}: {renderArgs args}"]
  | .block name steps =>
      let header := s!"{renderIndent indent}{name}"
      header :: (steps.map (renderLines (indent + 2))).foldr List.append []

end ProofInstruction

namespace RuleClass

def ofSExpr? : SExpr → Option RuleClass
  | .atom (.keyword key) => some { name := key.map Char.toLower }
  | expr => do
      let items ← expr.toList?
      match items with
      | .atom (.keyword key) :: rest =>
          -- display-metadata helper: malformed plist → `none` like the arm
          -- below (deferred class; `Event.classify` is the throwing gate)
          some { name := key.map Char.toLower,
                 options := ← (TheoremOption.fromSExprs rest).toOption }
      | _ => none

def summary (ruleClass : RuleClass) : String :=
  let extraKeys := ruleClass.options.map (fun option => s!":{option.key}")
  if extraKeys.isEmpty then
    ruleClass.name
  else
    s!"{ruleClass.name} ({String.intercalate ", " extraKeys})"

end RuleClass

namespace TheoremInfo

def findOption? (info : TheoremInfo) (key : Keyword) : Option SExpr :=
  TheoremOption.findValue? info.options key

def hintGoals (info : TheoremInfo) : List GoalHint :=
  match info.findOption? "hints" with
  | some hints =>
      match hints.toList? with
      | some goals => goals.filterMap GoalHint.ofSExpr?
      | none => []
  | none => []

def ruleClasses (info : TheoremInfo) : List RuleClass :=
  match info.findOption? "rule-classes" with
  | some .nil => []
  | some (.atom (.keyword key)) => [{ name := key.map Char.toLower }]
  | some expr =>
      match expr.toList? with
      | some items => items.filterMap RuleClass.ofSExpr?
      | none => []
  | none => []

def extraOptions (info : TheoremInfo) : List TheoremOption :=
  info.options.filter (fun option =>
    option.key ≠ "hints" && option.key ≠ "rule-classes" && option.key ≠ "instructions")

def instructions (info : TheoremInfo) : List ProofInstruction :=
  match info.findOption? "instructions" with
  | some instructionsExpr =>
      match instructionsExpr.toList? with
      | some items => items.map ProofInstruction.ofSExpr
      | none => [ProofInstruction.ofSExpr instructionsExpr]
  | none => []

end TheoremInfo

/-- Capture the ACL2 package context for events. -/
structure PackageState where
  current : String := "ACL2"
  openImports : Std.HashMap String (List String) := {}
  deriving Inhabited, Repr

/-- Top-level ACL2 event skeleton. -/
inductive Event
  | inPackage (name : String)
  | includeBook (path : String) (dirs : List String := [])
  | defun (name : Symbol) (formals : List Symbol) (doc : Option String) (decls : List SExpr) (body : SExpr)
  | defthm (name : Symbol) (info : TheoremInfo)
  | defmacro (name : Symbol) (formals : List Symbol) (doc : Option String) (decls : List SExpr) (body : SExpr)
  | mutualRecursion (events : List Event)
  | local (event : Event)
  | inTheory (expr : SExpr)
  | encapsulate (events : List Event)
  | makeEvent (body : SExpr)
  | defrec (name : Symbol) (fields : List Symbol)
  | defconst (name : Symbol) (value : SExpr)
  | defstobj (name : Symbol) (fields : List SExpr)
  | table (name : Symbol) (args : List SExpr)
  | skip (raw : SExpr)
  deriving Repr, Inhabited

namespace Event

/-- Peel off docstrings and declarations from a function body list. -/
partial def parseDefunBody (doc : Option String) (decls : List SExpr) (rest : List SExpr) : (Option String × List SExpr × SExpr) :=
  match rest with
  | SExpr.atom (.string s) :: rest => parseDefunBody (some (bytesToText s)) decls rest
  | (d@(SExpr.cons (SExpr.atom (.symbol sym)) _)) :: rest =>
      if sym.normalizedName = "declare" then
        parseDefunBody doc (d :: decls) rest
      else
        let body := match d :: rest with
          | [b] => b
          | many => SExpr.ofList many
        (doc, decls.reverse, body)
  | rest =>
        let body := match rest with
        | [b] => b
        | _ => SExpr.ofList rest
      (doc, decls.reverse, body)

/--
Best-effort recovery of a quasiquoted event skeleton.

This does not execute ACL2; it only peels away quasiquote syntax so that static
`make-event` expansions can still expose nested `defthm` / `defconst` forms.
-/
private partial def dequasiquote (depth : Nat) : SExpr → SExpr
  | expr@(.cons (.atom (.symbol sym)) (.cons inner .nil)) =>
      if sym.isNamed "QUASIQUOTE" then
        if depth = 0 then
          dequasiquote (depth + 1) inner
        else
          SExpr.ofList [SExpr.atom (.symbol sym), dequasiquote (depth + 1) inner]
      else if sym.isNamed "UNQUOTE" || sym.isNamed "UNQUOTE-SPLICING" then
        if depth = 1 then
          inner
        else
          SExpr.ofList [SExpr.atom (.symbol sym), dequasiquote (depth - 1) inner]
      else
        match expr with
        | .cons car cdr => .cons (dequasiquote depth car) (dequasiquote depth cdr)
        | _ => expr
  | .cons car cdr => .cons (dequasiquote depth car) (dequasiquote depth cdr)
  | expr => expr

/--
Peel lightweight wrappers that ACL2 commonly uses around generated events.

This stays syntactic: it does not attempt to evaluate arbitrary `let`/`cond`
terms produced inside `make-event`.
-/
private partial def unwrapGeneratedEventExpr (expr : SExpr) : SExpr :=
  let expr := dequasiquote 0 expr
  match expr.toList? with
  | some (.atom (.symbol sym) :: rest) =>
      if sym.isNamed "VALUE" || sym.isNamed "VALUE-TRIPLE" then
        match rest.reverse with
        | inner :: _ => unwrapGeneratedEventExpr inner
        | [] => expr
      else
        expr
  | _ => expr

/-- Classify an ACL2 event from its raw syntax — fails CLOSED on malformed
    or unrecognized forms. (Was `panic!`, which in Lean prints to stderr and
    returns the `Inhabited` default — it does NOT abort, so a malformed form
    silently continued as a defaulted `Event` on the world/statement build
    path; fail-closed audit 2026-07-06.) -/
partial def classify (sexpr : SExpr) : Except String Event :=
  match sexpr with
  | .cons (.atom (.symbol sym)) rest =>
      match sym.normalizedName with
      | "in-package" =>
          match rest.toList? with
          | some [SExpr.atom (.string pkg)] => .ok (.inPackage (bytesToText pkg))
          | some [SExpr.atom (.symbol pkg)] => .ok (.inPackage pkg.name)
          | _ => .error s!"malformed in-package: {repr sexpr}"
      | "include-book" =>
          match rest.toList? with
          | some (SExpr.atom (.string path) :: tail) =>
              -- include-book tail is keyword-value pairs; extract just the keywords
              let dirs := tail.filterMap fun
                | SExpr.atom (.keyword kw) => some kw
                | _ => none
              .ok (.includeBook (bytesToText path) dirs)
          | some (SExpr.atom (.symbol path) :: tail) =>
              let dirs := tail.filterMap fun
                | SExpr.atom (.keyword kw) => some kw
                | _ => none
              .ok (.includeBook path.name dirs)
          | _ => .error s!"malformed include-book: {repr sexpr}"
      | "defun" =>
          match rest.toList? with
          | some (SExpr.atom (.symbol name) :: params :: rest) => do
              let fmls ← match params.toList? with
                | some lst =>
                    lst.mapM fun
                      | SExpr.atom (.symbol s) => .ok s
                      | other => .error s!"non-symbol formal in defun: {repr other}"
                | none => .error s!"non-list formals in defun: {repr params}"
              let (doc, decls, bodyExpr) := parseDefunBody none [] rest
              pure (.defun name fmls doc decls bodyExpr)
          | _ => .error s!"malformed defun: {repr sexpr}"
      | "defthm" =>
          match rest.toList? with
          | some (SExpr.atom (.symbol name) :: body :: options) => do
              pure (.defthm name { body, options := ← TheoremOption.fromSExprs options })
          | _ => .error s!"malformed defthm: {repr sexpr}"
      | "defmacro" =>
          match rest.toList? with
          | some (SExpr.atom (.symbol name) :: params :: rest) => do
              let fmls ← match params.toList? with
                | some lst =>
                    lst.mapM fun
                      | SExpr.atom (.symbol s) => .ok s
                      | other => .error s!"non-symbol formal in defmacro: {repr other}"
                | none => .error s!"non-list formals in defmacro: {repr params}"
              let (doc, decls, bodyExpr) := parseDefunBody none [] rest
              pure (.defmacro name fmls doc decls bodyExpr)
          | _ => .error s!"malformed defmacro: {repr sexpr}"
      | "local" =>
          match rest.toList? with
          | some [inner] => do pure (.local (← classify inner))
          | _ => .error s!"malformed local: {repr sexpr}"
      | "with-output" =>
          match rest.toList? with
          | some args =>
              match args.reverse with
              | inner :: _ => classify inner
              | [] => .error s!"empty with-output: {repr sexpr}"
          | _ => .error s!"malformed with-output: {repr sexpr}"
      | "in-theory" =>
          match rest.toList? with
          | some [expr] => .ok (.inTheory expr)
          | _ => .error s!"malformed in-theory: {repr sexpr}"
      | "mutual-recursion" =>
          match rest.toList? with
          | some lst => do pure (.mutualRecursion (← lst.mapM classify))
          | _ => .error s!"malformed mutual-recursion: {repr sexpr}"
      | "encapsulate" =>
          match rest.toList? with
          | some (_ :: events) => do pure (.encapsulate (← events.mapM classify))
          | _ => .error s!"malformed encapsulate: {repr sexpr}"
      | "make-event" => .ok (.makeEvent rest)
      | "defrec" =>
          match rest.toList? with
          | some (SExpr.atom (.symbol name) :: params :: _) => do
              let fmls ← match params.toList? with
                | some lst =>
                    lst.mapM fun
                      | SExpr.atom (.symbol s) => .ok s
                      | other => .error s!"non-symbol field in defrec: {repr other}"
                | none => .error s!"non-list fields in defrec: {repr params}"
              pure (.defrec name fmls)
          | _ => .error s!"malformed defrec: {repr sexpr}"
      | "defconst" =>
          match rest.toList? with
          | some [SExpr.atom (.symbol name), val] => .ok (.defconst name val)
          | _ => .error s!"malformed defconst: {repr sexpr}"
      | "defstobj" =>
          match rest.toList? with
          | some (SExpr.atom (.symbol name) :: fields) => .ok (.defstobj name fields)
          | _ => .error s!"malformed defstobj: {repr sexpr}"
      | "table" =>
          match rest.toList? with
          | some (SExpr.atom (.symbol name) :: args) => .ok (.table name args)
          | _ => .error s!"malformed table: {repr sexpr}"
      -- Known no-ops: explicitly listed ACL2 forms we intentionally skip
      | "program" => .ok (.skip sexpr)
      | "set-verify-guards-eagerness" => .ok (.skip sexpr)
      | "defequiv" => .ok (.skip sexpr)
      | "defcong" => .ok (.skip sexpr)
      | "comp" => .ok (.skip sexpr)
      | "verify-guards" => .ok (.skip sexpr)
      | "verify-termination" => .ok (.skip sexpr)
      | other => .error s!"unrecognized ACL2 event: {other} in {repr sexpr}"
  | _ => .error s!"expected event form (cons), got: {repr sexpr}"

/-- Recover statically visible nested events from a `make-event`. A
    classification FAILURE yields `[]` — fail-closed, not a default: the
    surrounding `.makeEvent` then survives `flatten` untouched and is
    hard-rejected downstream (`checkTranslatable`). -/
def generatedEvents (body : SExpr) : List Event :=
  match body.toList? with
  | some [generatedExpr] =>
      let recovered := unwrapGeneratedEventExpr generatedExpr
      match classify recovered with
      | .ok (.skip _) | .error _ => []
      | .ok event => [event]
  | _ => []

/-- Flatten nested ACL2 event structure into replay order. -/
partial def flatten : Event → List Event
  | .local inner => flatten inner
  | .mutualRecursion events => events.foldr (fun ev acc => flatten ev ++ acc) []
  | .encapsulate events => events.foldr (fun ev acc => flatten ev ++ acc) []
  | .makeEvent body =>
      let generated := generatedEvents body
      if generated.isEmpty then
        [.makeEvent body]
      else
        generated.foldr (fun ev acc => flatten ev ++ acc) []
  | event => [event]

def flattenList (events : List Event) : List Event :=
  events.foldr (fun ev acc => flatten ev ++ acc) []

end Event

/-- Reduction-friendly finite map: function name → (formals, body). An association
    list that mirrors the `HashMap` interface the world used (`get?` / `insert` /
    `[k]?` / `contains` / `size` / `{}`), but whose lookups **reduce by `decide`/`rfl`
    on a concrete map**. This is what lets the replay driver *derive* the structural
    facts `w.defs.get? fn = some (formals, body)` / `= none` on the fly, instead of
    consuming hand-written `simp [World.empty]` theorems.

    `evalOpt` does one lookup per function call — O(n) on the assoc list vs O(1) on a
    `HashMap` — but the corpus has a handful of functions and `evalOpt` is fuel-bounded
    (proof/test use, not production execution), so this is immaterial. -/
structure DefMap where
  entries : List (Symbol × (List Symbol × SExpr)) := []
  deriving Repr, Inhabited, DecidableEq

namespace DefMap

/-- Lookup by key: the first matching entry. Since `insert` prepends and drops the
    prior binding, that is the latest insert. Reduces on a concrete map. -/
def get? (m : DefMap) (s : Symbol) : Option (List Symbol × SExpr) :=
  let rec go : List (Symbol × (List Symbol × SExpr)) → Option (List Symbol × SExpr)
    | [] => none
    | (k, v) :: rest => if k == s then some v else go rest
  go m.entries

/-- Insert/overwrite: drop any existing binding for `s`, then prepend. Matches
    `HashMap.insert` (latest wins) while keeping the list duplicate-free. -/
def insert (m : DefMap) (s : Symbol) (v : List Symbol × SExpr) : DefMap :=
  ⟨(s, v) :: m.entries.filter (fun kv => kv.1 != s)⟩

/-- Whether a key is bound. -/
def contains (m : DefMap) (s : Symbol) : Bool := (m.get? s).isSome

/-- Number of distinct bound keys (the assoc list is kept duplicate-free). -/
def size (m : DefMap) : Nat := m.entries.length

/-- `m[s]?` is `m.get? s` (and so also reduces on a concrete map). -/
instance : GetElem? DefMap Symbol (List Symbol × SExpr) (fun _ _ => True) where
  getElem m s _ := (m.get? s).getD default
  getElem? m s := m.get? s

/-- Bridge `[s]?` and `get?` for `simp` (they are definitionally equal). The `HashMap`
    repr had an analogous simp normal form; keep proofs that wrote `w.defs[s]?` working. -/
@[simp] theorem getElem?_eq_get? (m : DefMap) (s : Symbol) : m[s]? = m.get? s := rfl

end DefMap

/-- Semantics: interpret events into a growing environment. -/
structure World where
  package : PackageState := {}
  defs : DefMap := {}
  macros : Std.HashMap Symbol (List Symbol × SExpr) := {}
  theorems : Std.HashMap Symbol TheoremInfo := {}
  theories : List TheoryExpr := []
  consts : Std.HashMap Symbol SExpr := {}
  recs : Std.HashMap Symbol (List Symbol) := {}
  stobjs : Std.HashMap Symbol (List SExpr) := {}
  tables : Std.HashMap Symbol (List SExpr) := {}
  deriving Repr

instance : Inhabited World :=
  ⟨{ package := {}, defs := {}, macros := {} }⟩

namespace World

/-- Install an event, currently ignoring proof obligations. -/
partial def step (w : World) (event : Event) : World :=
  match event with
  | .inPackage name => { w with package := { w.package with current := name } }
  | .includeBook _ _ => w
  | .defun name formals _ _ body => { w with defs := w.defs.insert name (formals, body) }
  | .defthm name info => { w with theorems := w.theorems.insert name info }
  | .defmacro name formals _ _ body => { w with macros := w.macros.insert name (formals, body) }
  | .local e => step w e
  | .inTheory expr => { w with theories := w.theories ++ [TheoryExpr.ofSExpr expr] }
  | .mutualRecursion evs => evs.foldl step w
  | .encapsulate evs => evs.foldl step w
  | .makeEvent body =>
      match Event.generatedEvents body with
      | [] => w
      | generated => generated.foldl step w
  | .defrec name fields => { w with recs := w.recs.insert name fields }
  | .defconst name value => { w with consts := w.consts.insert name value }
  | .defstobj name fields => { w with stobjs := w.stobjs.insert name fields }
  | .table name args => { w with tables := w.tables.insert name args }
  | .skip _ => w

/-- Replay a script of events. -/
def empty : World := { package := {}, defs := {}, macros := {} }

/-- A world that is just its function map (all other fields default/empty). `evalOpt`
    reads only `defs`, so this is the world the replay reasons over — used as the concrete
    target when projecting a `World` from a reconstructed `Development` (the reflected form
    a generated world def takes). -/
def ofDefs (defs : DefMap) : World := { defs }

/-- Replay a script of events starting from an empty world. -/
def replay (events : List Event) : World :=
  events.foldl step empty

/-- Replay events extending an existing world. -/
def extend (w : World) (events : List Event) : World :=
  events.foldl step w

end World

/-- Environment maps variable symbols to their values. A minimal ASSOC LIST —
    deliberately NOT a hash map: the trusted core (Layer 1) must stay small and
    auditable, and the KERNEL must be able to REDUCE evaluation (the
    executable-counterpart replay re-checks ACL2's computations by reduction;
    `Std.HashMap`'s string hashing is opaque to the kernel). `insert` prepends,
    so `get?` (first match) sees the newest binding — observationally the
    hash-map `insert`/`get?` semantics. -/
structure Env where
  entries : List (Symbol × SExpr)
  deriving Repr

namespace Env

def get? (e : Env) (s : Symbol) : Option SExpr :=
  e.entries.lookup s

def insert (e : Env) (s : Symbol) (v : SExpr) : Env :=
  ⟨(s, v) :: e.entries⟩

instance : EmptyCollection Env := ⟨⟨[]⟩⟩
instance : Inhabited Env := ⟨{}⟩

@[simp] theorem get?_insert (e : Env) (s s' : Symbol) (v : SExpr) :
    (e.insert s v).get? s' = if s' == s then some v else e.get? s' := by
  cases h : s' == s <;> simp [get?, insert, List.lookup, h]

@[simp] theorem get?_empty (s : Symbol) : ({} : Env).get? s = none := rfl

end Env

end ACL2
