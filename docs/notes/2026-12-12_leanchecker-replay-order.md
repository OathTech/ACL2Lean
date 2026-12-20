# `leanchecker --from-export` rejects valid proofs that need a string literal expanded (2026-12-12)

A draft upstream report for Lean v4.35.0, ready for the owner to file. Nothing
has been filed. The second half records what this means for
`just validate-products`.

## Report

**Title.** `leanchecker --from-export` (and so `lake comparator`) can replay a
declaration before `String.ofList` / `Char.ofNat`, and then rejects a valid
proof that needs a string literal expanded.

**Versions.** Lean 4.35.0, commit `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`,
x86_64 Linux; the bundled `leanexport` (lean4export 3.1.0, format 3.1.0) and
`leanchecker`.

**Repro** (core only, no dependencies). `R.lean`:

```lean
theorem t : ("ACL2" == "A") = false := Eq.refl false
theorem t_ok : ("ACL2" == "A") = false :=
  (fun (_ : List Char → String) (_ : Nat → Char) => Eq.refl false) String.ofList Char.ofNat
theorem u : "A".utf8ByteSize = 1 := Eq.refl 1
```

```sh
lean -o R.olean R.lean                      # accepted
for d in t t_ok u; do
  LEAN_PATH=. leanexport R -- $d > $d.ndjson
  leanchecker --from-export $d.ndjson
done
LEAN_PATH=. leanexport R > whole.ndjson
leanchecker --from-export whole.ndjson
```

**Actual.**

```
== t        (exit 1)
Lean default kernel rejects the solution: while replaying declaration 't':
(kernel) declaration type mismatch, 't' has type
  Eq Bool.false Bool.false
but it is expected to have type
  Eq (BEq.beq "ACL2" "A") Bool.false
== t_ok     (exit 0)
Lean default kernel accepts the solution
== u        (exit 1)
Lean default kernel rejects the solution: while replaying declaration 'u':
(kernel) unknown constant 'String.ofList'
== whole    (exit 0)
Lean default kernel accepts the solution
```

**Expected.** All four accepted. `lean` accepts the three theorems, and
`nanoda_bin` accepts `t.ndjson` and `u.ndjson`.

**Cause.** The export is complete: `t.ndjson` and `u.ndjson` both declare
`String.ofList` and `Char.ofNat` with everything they depend on, although
neither theorem mentions them (`lake comparator` names them as export targets
as well). What is wrong is the order of the replay.
`Lean.Kernel.Environment.replay` (`src/Lean/Replay.lean`) walks the constants
in `NameSet` order and, before sending one to the kernel, replays only what
`ci.getUsedConstantsAsSet` returns. A string literal is not a constant
reference, so nothing makes `String.ofList` and `Char.ofNat` precede a
declaration whose check has the kernel expand a literal to
`String.ofList [Char.ofNat …]`. If that declaration comes first, the kernel
either reports `unknown constant 'String.ofList'` (`u`) or fails a
definitional-equality check that needed the expansion and reports a type
mismatch (`t`). `t_ok` differs from `t` only in mentioning the two constants,
which puts them ahead of it, and it is accepted. `checkExport` in
`src/LeanChecker.lean` starts from an empty environment, so nothing else
supplies them.

A whole-module export is exposed to the same defect and passes because, among
many thousands of constants, something that mentions the two constants is
replayed early. The outcome is fixed by the hashes of the names in the export
(`Name.quickCmp`), so it is deterministic for a given export and can flip when
the set of constants changes.

**Suggested fix.** Replay the constants the kernel's literal extensions refer
to before anything else when starting from an empty environment (the list
`Lake.Check.primitiveTargets` already names them), or have `replayConstant`
treat a declaration containing a string literal as depending on
`String.ofList` and `Char.ofNat` (and a `Nat` literal on `Nat`).

**Also.** `lake comparator` runs `leanchecker` with `--silent`, so the user
sees only `Lean default kernel rejected the solution` and not the kernel's
message.

## What it means here

- The defect can only reject. A missing constant makes the kernel fail; it
  cannot make it accept a wrong proof. An accepting run is unaffected.
- The products depend on literal expansion throughout: every `Symbol` literal
  carries a `canonSym … = true` proof closed by `rfl`. So whether
  `just validate-products` passes depends on where the two constants fall in
  the replay order of the solution export.
- At `2d41c5e` it passes run with `--inadvisably-no-sandbox`, inside the
  development sandbox: nanoda and the Lean kernel both accept all 21
  products. (Added 2026-12-20: on the root-workspace layout it also passes under the
  comparator's own sandbox; see `validation/README.md`.) A one-off simulation of the replay order over that export
  (14,549 constants) put `Char.ofNat` and `String.ofList` at positions 992
  and 998; of the 5,552 constants carrying a string literal, 4 precede them
  (`ACL2.Symbol.canon._autoParam`, `ACL2.canonSym`, `Rat.den_nz._autoParam`,
  `Rat.reduced._autoParam`), and none of those needs a literal expanded. The
  same export is also accepted when the two constants and their dependencies
  are replayed first and the rest afterwards. The red recorded on 2026-12-10
  was on an earlier tree with a different constant set; it was not rebuilt.
- So the check can go red again after any change to the products' proofs,
  with no fault in them. The signature is: statement match and nanoda pass,
  then `Lean default kernel rejected the solution`. To see the kernel's
  message, export by hand from the repository root
  (`lake env leanexport Solution -- <the names the comparator printed>`) and
  run `leanchecker --from-export` on the result. A type mismatch or
  `unknown constant` on a declaration containing a string literal is this
  defect.
- No workaround was adopted. Nothing in the comparator's configuration
  controls the replay order. Choosing declaration names for their hash order,
  or replaying a whole-module export of the solution's import closure
  (Mathlib included) in the hope that the order comes out right, would rest on
  the same accident. Making the project's string-literal-carrying
  declarations mention the two constants would mean changing `Symbol` in the
  trusted core for a tool defect.
- The nanoda stack overflow recorded on 2026-12-10 did not recur: nanoda
  accepts the project export and both repro exports above. Its cause on the
  earlier tree was not established.
