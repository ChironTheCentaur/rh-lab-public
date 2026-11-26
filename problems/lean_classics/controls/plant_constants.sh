#!/usr/bin/env bash
# Planted control for the generated LeanClassics/Constants.lean: change the canonical value of liuBeta (last digit)
# and of Cgap (+1) in a copy; exactly the bridge theorems of those two constants must fail (a set comparison of
# error lines against the lines of `theorem liuBeta_eq_*` / `theorem Cgap_eq_*` in the pristine file), nothing else.
# Then the script-side planted self-test (labkit/test_constants.py) must report ALL PLANTS RED, PRISTINE PASS.
set -u
cd "$(dirname "$0")/.."
export PATH="$HOME/.elan/bin:$PATH"
P=controls/ConstantsPlant.lean
sed -e 's/^def liuBeta : ℝ := 874957019420098947 /def liuBeta : ℝ := 874957019420098948 /' \
    -e 's/^def Cgap : ℝ := \([0-9]*\)$/def Cgap : ℝ := \1 + 1/' LeanClassics/Constants.lean > $P
nchg=$(diff LeanClassics/Constants.lean $P | grep -c '^>')
lake env lean $P > controls/ConstantsPlant.out 2>&1
rc=$?
got=$(grep -oE "^$P:[0-9]+:[0-9]+: error" controls/ConstantsPlant.out | cut -d: -f2 | sort -n | uniq | tr '\n' ' ')
want=$(grep -nE '^theorem (liuBeta|Cgap)_eq_' LeanClassics/Constants.lean | cut -d: -f1 | sort -n | tr '\n' ' ')
echo "changed-lines=$nchg rc=$rc error-lines={ $got} want={ $want}"
python3 -I ../../labkit/test_constants.py > controls/ConstantsPlant.selftest 2>&1
st=$?
tail -1 controls/ConstantsPlant.selftest
if [ "$nchg" -eq 2 ] && [ "$rc" -ne 0 ] && [ -n "$want" ] && [ "$got" = "$want" ] && [ "$st" -eq 0 ]; then
  echo "RED AS PLANTED"; exit 0
else
  echo "CONTROL BROKEN"; exit 1
fi
