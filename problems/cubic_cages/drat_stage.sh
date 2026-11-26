#!/bin/bash
# Re-runs only the DRAT half of certify.sh for a level whose LRAT half already passed (lratcheck.out says
# s VERIFIED), then writes cert.json as certify.sh does. For long levels (n = 62) whose certify.sh run was cut.
# Usage: drat_stage.sh N G RUNDIR
set -u
N=$1; G=$2; D=$3
HERE=$(cd "$(dirname "$0")" && pwd)
CAD=${CADICAL:-/home/user/work/tools/cadical/build/cadical}
DT=${DRATTRIM:-/home/user/work/tools/drat-trim}
cd "$D"
SHA0=$(sha256sum p.cnf | cut -c1-64)
SECONDS=0
"$CAD" -q --binary=false p.cnf p.drat > cad_drat.out 2>&1; TD=$SECONDS
"$DT" p.cnf p.drat -t 200000 > drattrim.out 2>&1; TDC=$SECONDS
DRAT_SHA=$(sha256sum p.drat | cut -c1-64)
SHA1=$(sha256sum p.cnf | cut -c1-64)
python3 - "$N" "$G" "$SHA0" "$SHA1" "$DRAT_SHA" "$TD" "$TDC" <<'PY'
import sys, json
n, g, s0, s1, ds, td, tdc = sys.argv[1:]
rd = lambda f: open(f).read().replace("\r", "\n")
v = {"cnf_valid": rd("validate.out").strip().split("\n")[-1] == "VALID",
     "cadical_lrat_unsat": "s UNSATISFIABLE" in rd("cad_lrat.out"),
     "lrat_check": any(l.strip() == "s VERIFIED" for l in rd("lratcheck.out").split("\n")),
     "cadical_drat_unsat": "s UNSATISFIABLE" in rd("cad_drat.out"),
     "drat_trim": any(l.strip() == "s VERIFIED" for l in rd("drattrim.out").split("\n")),
     "cnf_unchanged": s0 == s1, "models": "none"}
res = {"n": int(n), "g": int(g), "cnf_sha256": s0, "lrat_sha256": "not recorded (proof deleted after s VERIFIED for disk)",
       "drat_sha256": ds, "checks": v, "validate": rd("validate.out").strip().split("\n")[0],
       "sec_drat_stage": [int(td), int(tdc)], "note": "LRAT half by certify.sh; DRAT half by drat_stage.sh"}
res["verdict"] = "CERTIFIED" if all(x is True or x == "none" for x in v.values()) else "NOT CERTIFIED"
json.dump(res, open("cert.json", "w"), indent=1); print(json.dumps(res)[:400])
PY
