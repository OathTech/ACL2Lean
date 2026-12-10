#!/usr/bin/env bash
# Capture ACL2's own definitions of the 16 functions the Kestrel ACL2 logic
# introduces by definitional axioms and this project's evaluator does not carry
# as builtins, as the project's pipeline sees them: the
# (:DEFUN ... :SOURCE :GROUND-ZERO) snapshot records the instrumented ACL2 in
# acl2/ emits for a book that cites them.
#
#   capture.sh           run ACL2 on kestrel-defined.lisp, rewrite
#                        ground-zero-defuns.txt and ground-zero-defuns.meta
#   capture.sh --check   run ACL2 and compare with the committed
#                        ground-zero-defuns.txt (exit 1 on any difference)
#
# Needs the ACL2 image (acl2/saved_acl2, or $ACL2). The Lean build does NOT
# need it: Soundness/DefsProvenance.lean reads the committed
# ground-zero-defuns.txt. The same driver forms as scripts/capture-proof-log.sh
# are used; that script is not called because it also deletes build output of
# the main workspace.
set -euo pipefail

here="$(cd "$(dirname "$0")" && pwd)"
ACL2="${ACL2:-$here/../../acl2/saved_acl2}"
book="$here/kestrel-defined.lisp"
log="$here/kestrel-defined.proof-log"
out="$here/ground-zero-defuns.txt"
meta="$here/ground-zero-defuns.meta"
names=(ACL2-COUNT BAD-ATOM CHARACTER-LISTP INTEGER-ABS LENGTH MAKE-CHARACTER-LIST
       MEMBER-EQUAL MEMBER-SYMBOL-NAME NO-DUPLICATESP-EQUAL O-FINP O-FIRST-COEFF
       O-FIRST-EXPT 'O<' O-P O-RST SYMBOL-LISTP)

[ -x "$ACL2" ] || { echo "capture.sh: no ACL2 executable at $ACL2" >&2; exit 1; }

printf '(set-raw-proof-format :structured)
(ld "%s")
(emit-ground-zero-snapshots state)
(emit-capture-manifest state)
(good-bye)
' "$book" | "$ACL2" --no-sysinit > "$log.tmp" 2>&1

fail() { echo "capture.sh: $1 (ACL2 output kept at $log.tmp)" >&2; exit 1; }
tail -n 5 "$log.tmp" | grep -a -q '^(:CAPTURE-END .*:STATUS :COMPLETE)$' \
  || fail "no (:CAPTURE-END ... :STATUS :COMPLETE) record"
if grep -a -q '^(:EVENT-FAILED' "$log.tmp"; then fail "an event failed"; fi
want="$(grep -c '^(defthm ' "$book")"
got="$(grep -a -c '^(:QED)' "$log.tmp")"
[ "$want" = "$got" ] || fail "$got (:QED) records for $want defthms"

# The records file is itself a (minimal) proof log: ACL2's own marker line,
# then the 16 records, so the project's ProofLog.parse reads it as is.
n="$(grep -a -c -x '(:BEGIN-PROOF-LOG)' "$log.tmp" || true)"
[ "$n" = 1 ] || fail "$n (:BEGIN-PROOF-LOG) marker lines (want 1)"
grep -a -x '(:BEGIN-PROOF-LOG)' "$log.tmp" > "$out.tmp"
for f in "${names[@]}"; do
  n="$(grep -a -c -F "(:DEFUN $f :FORMALS " "$log.tmp" || true)"
  [ "$n" = 1 ] || fail "$n ground-zero records for $f (want 1)"
  grep -a -F "(:DEFUN $f :FORMALS " "$log.tmp" | grep -a -q ':SOURCE :GROUND-ZERO)$' \
    || fail "record for $f is not a one-line :SOURCE :GROUND-ZERO record"
  grep -a -F "(:DEFUN $f :FORMALS " "$log.tmp" >> "$out.tmp"
done
mv "$log.tmp" "$log"

if [ "${1:-}" = "--check" ]; then
  if cmp -s "$out.tmp" "$out"; then
    rm -f "$out.tmp"; echo "capture.sh: ground-zero-defuns.txt matches a fresh capture"
  else
    echo "capture.sh: ground-zero-defuns.txt DIFFERS from a fresh capture ($out.tmp)" >&2
    exit 1
  fi
else
  mv "$out.tmp" "$out"
  acl2dir="$(dirname "$ACL2")"
  commit="$(git -C "$acl2dir" rev-parse HEAD 2>/dev/null || echo unknown)"
  if [ "$commit" != unknown ] && [ -n "$(git -C "$acl2dir" status --porcelain 2>/dev/null)" ]; then
    commit="$commit-dirty"
  fi
  {
    echo "acl2-commit: $commit"
    echo "book: soundness/defs/kestrel-defined.lisp"
    echo "book-sha256: $(sha256sum "$book" | cut -d' ' -f1)"
    echo "log-sha256: $(sha256sum "$log" | cut -d' ' -f1)"
    echo "records-sha256: $(sha256sum "$out" | cut -d' ' -f1)"
    echo "captured-at: $(date -u +%Y-%m-%dT%H:%M:%SZ)"
  } > "$meta"
  echo "capture.sh: wrote the marker and $(($(wc -l < "$out") - 1)) records to $out"
fi
