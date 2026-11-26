#!/bin/bash
# Planted controls for drat-trim (adapted from problems/erdos64_f4_n30/controls): pristine must print
# 's VERIFIED'; each defect must not. Usage: attack_dratrim.sh N G cert.cnf. The verdict is the 's ' line.
set -u
N=$1; G=$2; CNF=$3; D=$(mktemp -d)
CAD=${CADICAL:-/home/user/work/tools/cadical/build/cadical}; DT=${DRATTRIM:-/home/user/work/tools/drat-trim}
"$CAD" -q --binary=false "$CNF" "$D/a.drat" > /dev/null
v() { "$DT" "$1" "$2" -t 20000 2>&1 | tr '\r' '\n' | grep '^s ' | tail -1; }
r=$(v "$CNF" "$D/a.drat"); echo "pristine: $r"; [ "$r" = "s VERIFIED" ] || bad=1
L=$(wc -l < "$D/a.drat"); { head -n $((L / 2)) "$D/a.drat"; echo "0"; } > "$D/b.drat"
r=$(v "$CNF" "$D/b.drat"); echo "premature empty clause (cut at line $((L / 2)) of $L): $r"; [ "$r" = "s VERIFIED" ] && bad=1
{ echo "-1 0"; cat "$D/a.drat"; } > "$D/c.drat"; r=$(v "$CNF" "$D/c.drat"); echo "false unit -1 (e(0,1) is a BFS unit) first: $r"
[ "$r" = "s VERIFIED" ] && bad=1
python3 - "$N" "$G" "$CNF" "$D/nocyc.cnf" <<'PY'
import sys
n, g = int(sys.argv[1]), int(sys.argv[2]); m = n * (n - 1) // 2
L = [l for l in open(sys.argv[3]) if l[0] not in "cp" and l.strip()]
def longest(l):
    t = [int(x) for x in l.split()[:-1]]
    return len(t) == g - 1 and all(x < 0 for x in t)
K = [l for l in L if not longest(l)]
open(sys.argv[4], "w").write(f"p cnf {m} {len(K)}\n" + "".join(K))
print(f"dropped {len(L) - len(K)} clauses of {g - 1} negative literals (the longest blocked cycles)")
PY
r=$(v "$D/nocyc.cnf" "$D/a.drat"); echo "proof against the CNF without its C$((G-1)) clauses: $r"; [ "$r" = "s VERIFIED" ] && bad=1
rm -rf "$D"
[ "${bad:-0}" = 0 ] && echo "ATTACK PASS" || echo "ATTACK FAIL"
