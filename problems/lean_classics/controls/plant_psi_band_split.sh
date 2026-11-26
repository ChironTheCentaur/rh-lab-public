#!/usr/bin/env bash
# Planted control: controls/PsiBandSplitPlant.lean must fail with errors at exactly lines { 45 }
# (a set comparison, not a count), and nowhere else (ok1 must be accepted; line 45 is the band identity with the count error dropped).
set -u
cd "$(dirname "$0")/.."
export PATH="$HOME/.elan/bin:$PATH"
lake env lean controls/PsiBandSplitPlant.lean > controls/PsiBandSplitPlant.out 2>&1
rc=$?
got=$(grep -oE '^controls/PsiBandSplitPlant.lean:[0-9]+:[0-9]+: error' controls/PsiBandSplitPlant.out | cut -d: -f2 | sort -n | uniq | tr '\n' ' ')
want="45 "
echo "rc=$rc error-lines={ $got} want={ $want}"
if [ "$rc" -ne 0 ] && [ "$got" = "$want" ]; then
  echo "RED AS PLANTED"; exit 0
else
  echo "CONTROL BROKEN"; exit 1
fi
