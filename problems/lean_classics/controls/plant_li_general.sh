#!/usr/bin/env bash
# Planted control: controls/LiGeneralPlant.lean must fail with errors at exactly lines { 8 12 15 19 23 27 31 35 }
# (the proof terms of near misses 1-8; a set comparison, not a count), and nowhere else (the retyped true
# statements and the independent checks after them must be accepted).
set -u
cd "$(dirname "$0")/.."
export PATH="$HOME/.elan/bin:$PATH"
lake env lean controls/LiGeneralPlant.lean > controls/LiGeneralPlant.out 2>&1
rc=$?
got=$(grep -oE '^controls/LiGeneralPlant.lean:[0-9]+:[0-9]+: error' controls/LiGeneralPlant.out | cut -d: -f2 | sort -n | uniq | tr '\n' ' ')
want="8 12 15 19 23 27 31 35 "
echo "rc=$rc error-lines={ $got} want={ $want}"
if [ "$rc" -ne 0 ] && [ "$got" = "$want" ]; then
  echo "RED AS PLANTED"; exit 0
else
  echo "CONTROL BROKEN"; exit 1
fi
