#!/usr/bin/env bash
# PLANTED CONTROLS for Speiser. CertPlant.lean (corrupted certificates) and StatementPlant.lean (real
# proofs on wrong statements) MUST each go red in exactly their planted theorems, compared as sets of
# theorem names; StatementPlantTrue.lean (the true forms) MUST compile with no error.
set -u
cd "$(dirname "$0")/.."
for g in Speiser/*.lean controls/*.lean; do echo "sha256 $(sha256sum $g | cut -d' ' -f1)  $g"; done
fail=0
for f in controls/CertPlant.lean controls/StatementPlant.lean controls/LinePlant.lean controls/ConversePlant.lean controls/LowZerosPlant.lean controls/HorizontalPlant.lean controls/EtaPlant.lean; do
  out=$(mktemp); lake env lean $f > "$out" 2>&1; rc=$?
  python3 - "$f" "$out" "$rc" <<'PY' || fail=1
import re, sys
f, out, rc = sys.argv[1], sys.argv[2], int(sys.argv[3])
lines = open(f).read().splitlines()
starts = [(i + 1, m.group(1)) for i, l in enumerate(lines) if (m := re.match(r"theorem (\w+)", l))]
end = next(i + 1 for i, l in enumerate(lines) if l.startswith("end "))
spans = [(s, (starts[k + 1][0] - 1 if k + 1 < len(starts) else end), n) for k, (s, n) in enumerate(starts)]
want = {n for _, _, n in spans}
base = f.split("/")[-1].replace(".", r"\.")
errs = [int(m.group(1)) for m in re.finditer(base + r":(\d+):\d+: error", open(out).read())]
got, stray = set(), []
for e in errs:
    hit = [n for s, t, n in spans if s <= e <= t]
    (got.update(hit) if hit else stray.append(e))
print(f"{f}: lean rc={rc} (want non-zero); planted={sorted(want)}; red={sorted(got)}; stray={stray}")
print("\n".join("  " + l[:200] for l in open(out).read().splitlines() if ": error" in l))
ok = rc != 0 and got == want and not stray and len(want) > 0 and "heartbeats" not in open(out).read()
print(f"{f}: {'RED AS PLANTED (%d of %d)' % (len(got), len(want)) if ok else 'FAILED TO GO RED'}")
sys.exit(0 if ok else 1)
PY
done
for t in controls/StatementPlantTrue.lean controls/LinePlantTrue.lean controls/ConversePlantTrue.lean controls/LowZerosPlantTrue.lean controls/HorizontalPlantTrue.lean controls/EtaPlantTrue.lean; do
  tout=$(mktemp); lake env lean $t > "$tout" 2>&1; trc=$?
  nerr=$(grep -c ": error" "$tout")
  echo "$t: lean rc=$trc errors=$nerr (want 0 and 0)"
  if [ $trc -eq 0 ] && [ "$nerr" -eq 0 ]; then echo "SELF-PLANT: GREEN AS REQUIRED"; else cat "$tout"; echo "SELF-PLANT: FAILED"; fail=1; fi
done
[ $fail -eq 0 ] && echo "PLANTS: ALL AS REQUIRED" || echo "PLANTS: FAILED"
exit $fail
