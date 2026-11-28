#!/usr/bin/env bash
# PLANTED CONTROL for PartitionsJensen: controls/StatementPlant.lean reuses real proofs on one hundred and forty-four wrong
# statements (among them beta = 2 admitted, so the hypothesis beta < 2 is shown to be used). Lean MUST
# report an error inside each of the 144 theorems and no error outside them. Compared as sets of theorem
# names. Then controls/StatementPlantTrue.lean (the same 144 with the real hypotheses) MUST be green.
set -u
cd "$(dirname "$0")/.."
f=controls/StatementPlant.lean
for g in PartitionsJensen/*.lean; do echo "sha256 $(sha256sum $g | cut -d' ' -f1)  $g"; done
echo "sha256 $(sha256sum $f | cut -d' ' -f1)  $f"
out=$(mktemp); lake env lean -DmaxErrors=1000 $f > "$out" 2>&1; rc=$?
python3 - "$f" "$out" "$rc" <<'PY'
import re, sys
f, out, rc = sys.argv[1], sys.argv[2], int(sys.argv[3])
lines = open(f).read().splitlines()
starts = [(i + 1, m.group(1)) for i, l in enumerate(lines) if (m := re.match(r"theorem (\w+)", l))]
end = next(i + 1 for i, l in enumerate(lines) if l.startswith("end StatementPlant"))
spans = [(s, (starts[k + 1][0] - 1 if k + 1 < len(starts) else end), n) for k, (s, n) in enumerate(starts)]
want = {n for _, _, n in spans}
errs = [int(m.group(1)) for m in re.finditer(r"StatementPlant\.lean:(\d+):\d+: error", open(out).read())]
got, stray = set(), []
for e in errs:
    hit = [n for s, t, n in spans if s <= e <= t]
    (got.update(hit) if hit else stray.append(e))
print(f"lean rc={rc} (want non-zero); planted={sorted(want)}; red={sorted(got)}; error lines={errs}; stray={stray}")
print("\n".join(l[:160] for l in open(out).read().splitlines() if "error" in l))
ok = rc != 0 and got == want and not stray and len(want) == 144
print(f"STATEMENT PLANT: {'RED AS PLANTED (144 of 144)' if ok else 'FAILED TO GO RED'}")
sys.exit(0 if ok else 1)
PY
prc=$?
t=controls/StatementPlantTrue.lean
echo "sha256 $(sha256sum $t | cut -d' ' -f1)  $t"
tout=$(mktemp); lake env lean $t > "$tout" 2>&1; trc=$?
nerr=$(grep -c "error" "$tout")
echo "self-plant: lean rc=$trc errors=$nerr (want 0 and 0)"
if [ $trc -eq 0 ] && [ "$nerr" -eq 0 ]; then echo "SELF-PLANT: GREEN AS REQUIRED"; else cat "$tout"; echo "SELF-PLANT: FAILED"; exit 1; fi
exit $prc
