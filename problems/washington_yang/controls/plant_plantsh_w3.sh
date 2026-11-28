#!/usr/bin/env bash
# Control of the control: replace plant p4's raised slope by row 0's real slope (an honest certificate, whose
# check holds, so `¬ check` cannot be proved); plant_w3.sh must then report CONTROL BROKEN.
set -u
cd "$(dirname "$0")/.."
cp controls/W3Plant.lean controls/W3Plant.lean.orig
real=$(grep -oE 'lambda := \([0-9]+ / [0-9]+\)' WashingtonYang/Finite/Rows/Row00.lean | head -1 | sed 's/lambda := //')
python3 - "$real" <<'PY'
import re, sys
p = 'controls/W3Plant.lean'; s = open(p).read()
line = next(l for l in s.split('\n') if l.startswith('theorem p4_lambda_up'))
line2 = re.sub(r'lambda := \([0-9]+ / [0-9]+\)', 'lambda := ' + sys.argv[1], line)
s2 = s.replace(line, line2)
assert s2 != s, 'MUTATION DID NOT APPLY'
open(p, 'w').write(s2)
PY
ok=$?
out=$(bash controls/plant_w3.sh); mv controls/W3Plant.lean.orig controls/W3Plant.lean
echo "$out"
if [ "$ok" -eq 0 ] && echo "$out" | tail -1 | grep -qx "CONTROL BROKEN"; then echo "PLANT CAUGHT"; exit 0; else echo "PLANT MISSED"; exit 1; fi
