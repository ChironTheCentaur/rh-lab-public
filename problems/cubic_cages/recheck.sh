#!/bin/bash
# Re-checks one stored level from runs/LEVEL alone: unpacks ckpt (+ models), re-makes the CNF, requires its sha256
# to equal the one in the stored cert.json, then re-runs certify.sh (validate, LRAT + lrat_check.py, DRAT +
# drat-trim) on it. Prints RECHECK PASS LEVEL iff the hash matches and the new cert.json says CERTIFIED.
# Usage: recheck.sh LEVEL [NAME]   (NAME = cage for uniqueness levels: petersen heawood mcgee tutte8)
set -u
HERE=$(cd "$(dirname "$0")" && pwd); L=$1; NAME=${2:-}; S="$HERE/runs/$L"; T=$(mktemp -d)
N=$(python3 -c "import json;print(json.load(open('$S/cert.json'))['n'])"); G=$(python3 -c "import json;print(json.load(open('$S/cert.json'))['g'])")
WANT=$(python3 -c "import json;print(json.load(open('$S/cert.json'))['cnf_sha256'])")
xz -dc "$S/ckpt.txt.xz" > "$T/ckpt.txt"; [ -f "$S/models.txt.xz" ] && xz -dc "$S/models.txt.xz" > "$T/models.txt"
"$HERE/certify.sh" $N $G "$T" $NAME > /dev/null 2>&1
GOT=$(python3 -c "import json;print(json.load(open('$T/cert.json'))['cnf_sha256'])"); V=$(python3 -c "import json;print(json.load(open('$T/cert.json'))['verdict'])")
echo "$L: n=$N g=$G cnf $GOT (stored $WANT) -> $V"
rm -rf "$T"
[ "$GOT" = "$WANT" ] && [ "$V" = CERTIFIED ] && echo "RECHECK PASS $L" || echo "RECHECK FAIL $L"
