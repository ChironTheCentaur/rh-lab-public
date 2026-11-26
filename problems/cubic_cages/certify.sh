#!/bin/bash
# One level end to end:  certify.sh N G RUNDIR [NAME]
# RUNDIR holds ckpt.txt (and, for a uniqueness run, models.txt). Builds the CNF (cagesat.py mkcnf), validates
# it independently (validate_cnf.py; with models, check_models.py NAME first), proves UNSAT twice:
# CaDiCaL LRAT -> lrat_check.py, CaDiCaL DRAT -> drat-trim. Writes RUNDIR/cert.json with the verdict LINES and
# the sha256 of the CNF that every checker read. Verdicts are the 's VERIFIED' / 'VALID' / 'MODELS OK' lines,
# never exit codes (drat-trim exits 0 on TIMEOUT). Exit 0 iff all of them are present.
set -u
N=$1; G=$2; D=$3; NAME=${4:-}
HERE=$(cd "$(dirname "$0")" && pwd)
CAD=${CADICAL:-/home/user/work/tools/cadical/build/cadical}
DT=${DRATTRIM:-/home/user/work/tools/drat-trim}
cd "$D"
python3 "$HERE/cagesat.py" mkcnf $N $G . p.cnf > mk.out
SHA0=$(sha256sum p.cnf | cut -c1-64)
if [ -s models.txt ]; then
  python3 "$HERE/check_models.py" "$NAME" models.txt > models_check.out 2>&1
  python3 "$HERE/validate_cnf.py" $N $G p.cnf --models models.txt > validate.out 2>&1
else
  echo "no models" > models_check.out
  python3 "$HERE/validate_cnf.py" $N $G p.cnf > validate.out 2>&1
fi
SECONDS=0
"$CAD" -q --lrat=true --binary=false p.cnf p.lrat > cad_lrat.out 2>&1; TL=$SECONDS
python3 "$HERE/lrat_check.py" p.cnf p.lrat > lratcheck.out 2>&1; TLC=$SECONDS
LRAT_SHA=$(sha256sum p.lrat | cut -c1-64)
"$CAD" -q --binary=false p.cnf p.drat > cad_drat.out 2>&1; TD=$SECONDS
"$DT" p.cnf p.drat -t 50000 > drattrim.out 2>&1; TDC=$SECONDS
DRAT_SHA=$(sha256sum p.drat | cut -c1-64)
SHA1=$(sha256sum p.cnf | cut -c1-64)
python3 - "$N" "$G" "$SHA0" "$SHA1" "$LRAT_SHA" "$DRAT_SHA" "$TL" "$TLC" "$TD" "$TDC" <<'PY'
import sys, json, re
n, g, s0, s1, ls, ds, tl, tlc, td, tdc = sys.argv[1:]
rd = lambda f: open(f).read().replace("\r", "\n")
v = {"cnf_valid": rd("validate.out").strip().split("\n")[-1] == "VALID",
     "cadical_lrat_unsat": "s UNSATISFIABLE" in rd("cad_lrat.out"),
     "lrat_check": any(l.strip() == "s VERIFIED" for l in rd("lratcheck.out").split("\n")),
     "cadical_drat_unsat": "s UNSATISFIABLE" in rd("cad_drat.out"),
     "drat_trim": any(l.strip() == "s VERIFIED" for l in rd("drattrim.out").split("\n")),
     "cnf_unchanged": s0 == s1}
mc = rd("models_check.out")
v["models"] = "MODELS OK" in mc if "no models" not in mc else "none"
res = {"n": int(n), "g": int(g), "cnf_sha256": s0, "lrat_sha256": ls, "drat_sha256": ds, "checks": v,
       "validate": rd("validate.out").strip().split("\n")[0], "sec_cumulative": [int(tl), int(tlc), int(td), int(tdc)]}
res["verdict"] = "CERTIFIED" if all(x is True or x == "none" for x in v.values()) else "NOT CERTIFIED"
json.dump(res, open("cert.json", "w"), indent=1)
print(json.dumps(res))
sys.exit(0 if res["verdict"] == "CERTIFIED" else 1)
PY
