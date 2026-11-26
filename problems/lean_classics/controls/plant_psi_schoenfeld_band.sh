#!/usr/bin/env bash
# Planted control: controls/PsiSchoenfeldBandPlant.lean must fail with errors at exactly lines { 39 46 60 }
# (a set comparison, not a count), and nowhere else (ok1, ok2 must be accepted; 39 = tail factor 0.30 < 1/pi, 46 = band constant log2/(130 pi), 60 = slow schedule l/8).
set -u
cd "$(dirname "$0")/.."
export PATH="$HOME/.elan/bin:$PATH"
lake env lean controls/PsiSchoenfeldBandPlant.lean > controls/PsiSchoenfeldBandPlant.out 2>&1
rc=$?
got=$(grep -oE '^controls/PsiSchoenfeldBandPlant.lean:[0-9]+:[0-9]+: error' controls/PsiSchoenfeldBandPlant.out | cut -d: -f2 | sort -n | uniq | tr '\n' ' ')
want="39 46 60 "
echo "rc=$rc error-lines={ $got} want={ $want}"
if [ "$rc" -ne 0 ] && [ "$got" = "$want" ]; then
  echo "RED AS PLANTED"; exit 0
else
  echo "CONTROL BROKEN"; exit 1
fi
