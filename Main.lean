import ACL2Lean

private def theoremMatches (needle : String) (name : ACL2.Symbol) : Bool :=
  name.normalizedName = needle.map Char.toLower

private def printTheoremMetadata (name : ACL2.Symbol) (info : ACL2.TheoremInfo) : IO Unit := do
  IO.println s!"theorem {repr name}"
  let ruleClasses := info.ruleClasses.map ACL2.RuleClass.summary
  if ruleClasses.isEmpty then
    IO.println "  rule-classes: none"
  else
    IO.println s!"  rule-classes: {String.intercalate ", " ruleClasses}"
  let hints := info.hintGoals
  if hints.isEmpty then
    IO.println "  hints: none"
  else
    for hint in hints do
      IO.println s!"  {hint.summary}"
  let instructions := info.instructions
  if !instructions.isEmpty then
    IO.println "  instructions:"
    for instruction in instructions do
      for line in ACL2.ProofInstruction.renderLines 4 instruction do
        IO.println line
  let extraKeys := info.extraOptions.map (fun option => s!":{option.key}")
  if !extraKeys.isEmpty then
    IO.println s!"  other-options: {String.intercalate ", " extraKeys}"

/-- Write one line of printed value the way ACL2 does: ONE BYTE PER
    CHARACTER. The printer renders an ACL2 character with code `n` as the
    code point `n` (`reprChar`, `reprString`), and ACL2 writes it as the
    byte `n` (observed in the real image, 2026-12-10: `"€"` prints as the
    three bytes it was read from, `(code-char 233)` as `#\` and the byte
    E9), where `IO.println` would write the UTF-8 encoding of the code
    point. A code point above 255 has no such byte: fail closed. -/
private def putValueLine (line : String) : IO Unit := do
  let mut out := ByteArray.empty
  for c in line.toList do
    if c.toNat < 256 then out := out.push (UInt8.ofNat c.toNat)
    else throw (IO.userError s!"value line holds a code point above 255 ({c.toNat}): \
                                not printable as ACL2 characters")
  let stdout ← IO.getStdout
  stdout.write (out.push 10)
  stdout.flush

/-- All of stdin as BYTES (ACL2 reads one character per byte, so the input
    need not be valid UTF-8, which `IO.FS.Stream.readToEnd` requires). -/
private partial def readStdinBytes : IO ByteArray := do
  let stdin ← IO.getStdin
  let rec loop (acc : ByteArray) : IO ByteArray := do
    let chunk ← stdin.read 65536
    if chunk.isEmpty then pure acc else loop (acc ++ chunk)
  loop ByteArray.empty

/-- Evaluate a STREAM of s-expression forms against a fixed world, printing one
    outcome per form — the same "forms in → values out" interface ACL2 presents
    when you pipe forms to its stdin. This is what makes the Lean interpreter
    differentially comparable to ACL2 as a peer: feed both the same corpus of
    forms, diff the two value streams. Line N of the output is the outcome of
    form N of the input: its value; `<stuck>` (a closed term the evaluator
    gave no value at the fuel); or `<refused>` (not a closed term of the entry
    language: `EntryTerm.evalForm`, the static pass ACL2's translate makes
    before it evaluates; the reason goes to stderr). The stream is always
    read to its end, so the lines stay aligned; if any form was refused the
    command then FAILS (exit status 1). NOTE: this is a plain interpreter
    capability (batch evaluation) — it carries NO test/expectation logic;
    comparison lives entirely in the external differential manager. -/
private def evalFormStream (w : ACL2.World) (input : ByteArray) : IO Unit := do
  match ACL2.Parse.parseAllBytes input with
  | .error e => throw (IO.userError s!"Parse error: {e}")
  | .ok forms =>
      let fuel := 100000
      let mut refused := 0
      for form in forms do
        match ACL2.EntryTerm.evalForm fuel w form with
        | .value res => putValueLine s!"{repr res}"
        | .stuck => putValueLine "<stuck>"
        | .refused why =>
            putValueLine "<refused>"
            IO.eprintln s!"Refused: {why}"
            refused := refused + 1
      if refused > 0 then
        throw (IO.userError s!"{refused} form(s) refused: not closed terms of the entry \
                               language")

/-- Evaluate the ONE expression in `exprStr` against `w` and print its
    value. The text must hold exactly one form (`Parse.parseOne`): until
    2026-12-11 everything after the first form was ignored, so
    `eval "(car '(1 2)) junk ("` printed 1. A parse error, trailing input, a
    form that is not a closed term (`EntryTerm.evalForm`; until 2026-12-12
    `eval "(cons '1 (if 'nil zz '2))"` printed `(1 . 2)`) and a term with no
    value each fail the command (exit status 1). -/
private def evalOneForm (w : ACL2.World) (exprStr : String) : IO Unit := do
  match ACL2.Parse.parseOne exprStr with
  | .error e => throw (IO.userError s!"Parse error: {e}")
  | .ok sexpr =>
      let fuel := 100000
      match ACL2.EntryTerm.evalForm fuel w sexpr with
      | .refused why => throw (IO.userError s!"Refused: {why}")
      | .stuck => throw (IO.userError s!"Eval: no value at fuel {fuel} (an unmodelled \
                                         computation, or one needing more fuel)")
      | .value res => putValueLine s!"{repr res}"

/-- The world a book's events build, or a failed command: `World.replay`
    refuses a `defun` that redefines an evaluator builtin or special form,
    whose formals ACL2 rejects, or whose body is not a term over its
    formals (`EntryTerm.defunBodyRefusal?`). -/
private def loadWorld (evs : List ACL2.Event) : IO ACL2.World :=
  match ACL2.World.replay evs with
  | .ok w => pure w
  | .error e => throw (IO.userError s!"Load error: {e}")

def main (args : List String) : IO Unit := do
  match args with
  | ["report"] => do
      IO.println "ACL2 to Lean 4 Bridge - Corpus Report"
      ACL2.reportSamples
  | ["eval"] => do
      -- Stream mode: forms from stdin → one value per form (empty world).
      -- Same interface as `acl2 < forms.lisp`; the peer for differential testing.
      let input ← readStdinBytes
      evalFormStream ACL2.World.empty input
  | ["eval", exprStr] => do
      evalOneForm ACL2.World.empty exprStr
  | ["eval-in", path] => do
      -- Stream mode against the world loaded from `path`: forms from stdin →
      -- one value per form. Peer to `acl2 < (book then forms)`.
      let events ← ACL2.loadEventsFromFile path
      match events with
      | .error e => throw (IO.userError s!"Load error: {e}")
      | .ok evs =>
          let w ← loadWorld evs
          let input ← readStdinBytes
          evalFormStream w input
  | ["eval-in", path, exprStr] => do
      let events ← ACL2.loadEventsFromFile path
      match events with
      | .error e => throw (IO.userError s!"Load error: {e}")
      | .ok evs =>
          let w ← loadWorld evs
          evalOneForm w exprStr
  | ["gen-world", path] => do
      let events ← ACL2.loadEventsFromFile path
      match events with
      | .error e => IO.eprintln s!"Load error: {e}"
      | .ok evs =>
          let bookName := ACL2.WorldGen.bookNameFromPath path
          match ACL2.WorldGen.generateWorld bookName evs with
          | .error e => throw (IO.userError e)
          | .ok src => IO.println src
  | ["metadata", path] => do
      let events ← ACL2.loadEventsFromFile path
      match events with
      | .error e => IO.eprintln s!"Load error: {e}"
      | .ok evs => do
          for ev in ACL2.Event.flattenList evs do
            match ev with
            | .defthm name info =>
                printTheoremMetadata name info
            | _ => pure ()
  | ["metadata", path, theoremName] => do
      let events ← ACL2.loadEventsFromFile path
      match events with
      | .error e => IO.eprintln s!"Load error: {e}"
      | .ok evs =>
          let flat := ACL2.Event.flattenList evs
          match flat.find? (fun
            | .defthm name _ => theoremMatches theoremName name
            | _ => false) with
          | some ev =>
              match ev with
              | .defthm name info => printTheoremMetadata name info
              | _ => IO.eprintln s!"No theorem named {theoremName} in {path}"
          | _ => IO.eprintln s!"No theorem named {theoremName} in {path}"
  | ["parse-proof-log", path] => do
      let contents ← IO.FS.readFile path
      match ACL2.ProofLog.parse contents with
      | .ok log =>
          IO.println (log.summary)
          IO.println ""
          for event in log.events do
            match event with
            | .encapsulateBegin sigs =>
                IO.println s!"  ENCAPSULATE-BEGIN sigs: \
                  {String.intercalate " " (sigs.map (·.name))}"
            | .encapsulateEnd =>
                IO.println "  ENCAPSULATE-END"
            | .groundZeroRecognizerTuples specs =>
                IO.println s!"  GROUND-ZERO-RECOGNIZER-TUPLES:                   {specs.length} tuple(s)"
            | .includeBookEdge book parent =>
                IO.println s!"  INCLUDE-BOOK-EDGE {book} ←                   {parent.getD "<top>"}"
            | .captureEnd _ =>
                IO.println "  CAPTURE-END (complete)"
            | .constraints fns formulas =>
                IO.println s!"  CONSTRAINTS for \
                  {String.intercalate " " (fns.map (·.name))}: \
                  {formulas.length} formula(s)"
            | .step s =>
                IO.println s!"  STEP {s.clauseId} [{s.processor}] → {repr s.result}"
                if !s.runes.isEmpty then
                  let runeStrs := s.runes.map fun r => match r.idx with
                    | none => s!"(:{r.ty} {r.name})"
                    | some k => s!"(:{r.ty} {r.name} . {k})"
                  IO.println s!"    runes: {String.intercalate " " runeStrs}"
                let rwSteps := s.rewriteSteps
                if !rwSteps.isEmpty then
                  IO.println s!"    rewrites: {rwSteps.length} steps"
                  for rw in rwSteps do
                    let idxSuffix := match rw.rune.idx with
                      | none => ""
                      | some k => s!" . {k}"
                    IO.println s!"      {rw.rune.ty}:{rw.rune.name}{idxSuffix}"
            | .defun name formals body just =>
                let formalStr := String.intercalate " " (formals.map (·.name))
                IO.println s!"\n  DEFUN {name} ({formalStr}) = {body}"
                if let some j := just then
                  IO.println s!"    admission: measure {j.measure} under {j.wfRel.name}"
            | .witnessDefun name formals body just =>
                let formalStr := String.intercalate " " (formals.map (·.name))
                IO.println s!"\n  WITNESS-DEFUN {name} ({formalStr}) = {body}  [scoped; excluded from the world]"
                if let some j := just then
                  IO.println s!"    admission: measure {j.measure} under {j.wfRel.name}"
            | .defthm name _ source _ displayFormula =>
                let srcStr := match source with
                  | .local => " [local]"
                  | .includeBook => " [include-book]"
                  | .unknown => ""
                IO.println s!"\n  DEFTHM {name}{srcStr}: {displayFormula}"
            | .typePrescription name corollary basicTs leaves allTps =>
                -- `allTps` (the R2 fork batch's `:ALL-TPS` channel) was
                -- added to the constructor without a display arm, which
                -- left this match NON-EXHAUSTIVE and `lake build Main`
                -- red (the sprint's fast-gates build ACL2Lean/Tests, not
                -- Main, so it went unseen). Bound and displayed here.
                IO.println s!"\n  TYPE-PRESCRIPTION {name}: {corollary} \
                  (basicts={basicTs}, {leaves.length} leaves, \
                  {allTps.length} all-tps)"
            | .poolConsider name =>
                IO.println s!"  POOL-CONSIDER *{String.intercalate "." (name.map toString)}"
            | .poolSubsumed name byName =>
                IO.println s!"  POOL-SUBSUMED *{String.intercalate "." (name.map toString)} by *{String.intercalate "." (byName.map toString)}"
            | .rules specs =>
                IO.println s!"\n  RULES ({specs.length} stored):"
                for r in specs do
                  IO.println s!"    {r.name} [{r.equiv}]: {r.lhs} ⇒ {r.rhs} (hyps: {r.hyps.length})"
            | .groundZeroDefun name formals body just =>
                let formalStr := String.intercalate " " (formals.map (·.name))
                IO.println s!"\n  GROUND-ZERO DEFUN {name} ({formalStr}) = {body}"
                if let some j := just then
                  IO.println s!"    admission (recomputed): measure {j.measure} under {j.wfRel.name}"
            | .groundZeroRules specs =>
                IO.println s!"\n  GROUND-ZERO-RULES ({specs.length} snapshot):"
                for r in specs do
                  let mf := r.matchFree.elim "" (fun v => s!" match-free {v}")
                  IO.println s!"    {r.name} [{r.equiv}]: {r.lhs} ⇒ {r.rhs} (hyps: {r.hyps.length}){mf}"
            | .groundZeroFcRules specs =>
                IO.println s!"\n  GROUND-ZERO-FC-RULES ({specs.length} snapshot):"
                for r in specs do
                  IO.println s!"    {r.name}: trigger {r.trigger} ({r.hyps.length} hyps, {r.concls.length} concls)"
            | .groundZeroLinearRules specs =>
                IO.println s!"\n  GROUND-ZERO-LINEAR-RULES ({specs.length} snapshot):"
                for r in specs do
                  IO.println s!"    {r.name}: {r.hyps.length} hyps ⇒ {r.concl} (max-term {r.maxTerm})"
            | .induction i =>
                IO.println s!"  INDUCTION {repr i.term} → {i.subgoalCount} subgoals"
            | .qed =>
                IO.println "  QED"
      | .error e => IO.eprintln s!"Parse error: {e}"
  | ["dump-proof-tree", path] => do
      let contents ← IO.FS.readFile path
      match ACL2.ProofLog.parse contents with
      | .error e => throw (IO.userError s!"Parse error: {e}")
      | .ok log =>
          match ACL2.ClauseTree.buildDevelopment log with
          -- Exit non-zero so callers/CI detect the failure (a failed/truncated
          -- ACL2 proof must not look like a clean run).
          | .error e => throw (IO.userError s!"Reconstruction error: {e}")
          | .ok dev => ACL2.printDevelopment dev
  | _ => do
      IO.println "Usage:"
      IO.println "  acl2lean report"
      IO.println "  acl2lean eval \"(expr)\"            # evaluate one form"
      IO.println "  acl2lean eval                     # forms from stdin → one value/form (ACL2-peer stream)"
      IO.println "  acl2lean eval-in file.lisp \"(expr)\"  # one form against a book's world"
      IO.println "  acl2lean eval-in file.lisp        # forms from stdin against a book's world"
      IO.println "  acl2lean gen-world file.lisp"
      IO.println "  acl2lean metadata file.lisp [theorem]"
      IO.println "  acl2lean parse-proof-log file.proof-log"
      IO.println "  acl2lean dump-proof-tree file.proof-log"
