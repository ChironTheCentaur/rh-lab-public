#!/usr/bin/env bash
# Planted control: controls/LandauLiouvillePlant.lean must fail with errors at exactly lines { 11 15 19 23 26 28 } (a set
# comparison, not a count), and nowhere else (the retyped true statements after them must be accepted).
set -u
cd "$(dirname "$0")/.."
export PATH="$HOME/.elan/bin:$PATH"
lake env lean controls/LandauLiouvillePlant.lean > controls/LandauLiouvillePlant.out 2>&1
rc=$?
got=$(grep -oE '^controls/LandauLiouvillePlant.lean:[0-9]+:[0-9]+: error' controls/LandauLiouvillePlant.out | cut -d: -f2 | sort -n | uniq | tr '\n' ' ')
want="11 15 19 23 26 28 "
echo "rc=$rc error-lines={ $got} want={ $want}"
if [ "$rc" -ne 0 ] && [ "$got" = "$want" ]; then
  echo "RED AS PLANTED"; exit 0
else
  echo "CONTROL BROKEN"; exit 1
fi
