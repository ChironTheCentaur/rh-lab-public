#!/usr/bin/env bash
# Planted control: controls/EknBoundPlant.lean must fail with errors at exactly lines { 9 13 17 21 } (a set, not a count)
# and nowhere else; the positive control pos12 (the true m = 12 table entry, after them) must be accepted.
#   9 B[12] 1% smaller   13 the m=12 entry used for m=13   17 sqrt witness w+1 (w^2 > B)   21 |G| <= |G[2]| |(2G)[2]| (false)
# Failures must be norm_num / type errors, not heartbeat timeouts.
set -u
cd "$(dirname "$0")/.."
export PATH="$HOME/.elan/bin:$PATH"
lake env lean controls/EknBoundPlant.lean > controls/EknBoundPlant.out 2>&1
rc=$?
got=$(grep -oE '^controls/EknBoundPlant.lean:[0-9]+:[0-9]+: error' controls/EknBoundPlant.out | cut -d: -f2 | sort -n | uniq | tr '\n' ' ')
want="9 13 17 21 "
timeouts=$(grep -c 'heartbeats\|timeout' controls/EknBoundPlant.out)
echo "rc=$rc error-lines={ $got} want={ $want} timeouts=$timeouts"
if [ "$rc" -ne 0 ] && [ "$got" = "$want" ] && [ "$timeouts" -eq 0 ]; then
  echo "RED AS PLANTED"; exit 0
else
  echo "CONTROL BROKEN"; exit 1
fi
