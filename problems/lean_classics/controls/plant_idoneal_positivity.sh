#!/usr/bin/env bash
# Planted control: controls/IdonealPositivityPlant.lean must fail with errors at exactly lines { 10 12 15 18 } (the
# proof-term line of each of the 4 near misses; a set comparison, not a count), and nowhere else (the 2 positive
# controls after them, the true statements of LFunction_one_re_pos, LFunction_one_im_eq_zero, norm_LFunction_one_eq_re, must be accepted). Each failure
# must be a type mismatch, not a heartbeat timeout.
set -u
cd "$(dirname "$0")/.."
export PATH="$HOME/.elan/bin:$PATH"
lake env lean controls/IdonealPositivityPlant.lean > controls/IdonealPositivityPlant.out 2>&1
rc=$?
got=$(grep -oE '^controls/IdonealPositivityPlant.lean:[0-9]+:[0-9]+: error' controls/IdonealPositivityPlant.out | cut -d: -f2 | sort -n | uniq | tr '\n' ' ')
want="10 12 15 18 "
timeouts=$(grep -c 'heartbeats\|timeout' controls/IdonealPositivityPlant.out)
echo "rc=$rc error-lines={ $got} want={ $want} timeouts=$timeouts"
if [ "$rc" -ne 0 ] && [ "$got" = "$want" ] && [ "$timeouts" -eq 0 ]; then
  echo "RED AS PLANTED"; exit 0
else
  echo "CONTROL BROKEN"; exit 1
fi
