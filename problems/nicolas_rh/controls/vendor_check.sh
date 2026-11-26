#!/usr/bin/env bash
# Every vendored LeanClassics file except MertensThird.lean must be byte-identical to problems/lean_classics in this
# checkout. Both packages are on Lean v4.35.0 / Mathlib 56a00585 since 2026-11-05 (nicolas_rh via
# problems/robin1984_v435), so the copies track the current sources again.
# Planted control: run with PLANT=1 to append a byte to a scratch copy; the check must then report DIFF and exit 1.
set -u
cd "$(dirname "$0")/.."
LC=../lean_classics
bad=0; n=0
for f in LeanClassics/*.lean; do
  [ "$(basename "$f")" = MertensThird.lean ] && continue
  src="$LC/$f"; n=$((n+1))
  [ -f "$src" ] || { echo "MISSING in lean_classics: $f"; bad=1; continue; }
  if [ "${PLANT:-0}" = 1 ] && [ "$n" = 1 ]; then tmp=$(mktemp); cp "$f" "$tmp"; printf ' ' >> "$tmp"; f="$tmp"; fi
  if cmp -s "$f" "$src"; then echo "SAME $f"; else echo "DIFF $f"; bad=1; fi
done
echo "files=$n"
[ "$n" -eq 14 ] || { echo "WRONG FILE COUNT"; exit 1; }
exit $bad
