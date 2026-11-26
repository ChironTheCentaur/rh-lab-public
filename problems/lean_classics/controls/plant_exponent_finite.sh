#!/usr/bin/env bash
# Planted control: controls/ExponentFinitePlant.lean must fail with errors at exactly lines
# { 15 19 24 29 34 39 44 50 } (a set comparison, not a count) and nowhere else (the 4 positive controls after them,
# the true instances lt_two_pow_{3A,5A,3B,5B}, must be accepted). Each failure must be a type mismatch or an
# unsolved norm_num goal, not a heartbeat timeout:
#   15 false H1 (χ(p) = 1 allowed)         19 C0 3% larger than proved (criterion fails)
#   24/29/34/39 N − 1 for 3A/5A/3B/5B with its own B (criterion fails)
#   44 split-prime inequality without log q  50 variant A error terms without the 1/1000 slack
set -u
cd "$(dirname "$0")/.."
export PATH="$HOME/.elan/bin:$PATH"
lake env lean controls/ExponentFinitePlant.lean > controls/ExponentFinitePlant.out 2>&1
rc=$?
got=$(grep -oE '^controls/ExponentFinitePlant.lean:[0-9]+:[0-9]+: error' controls/ExponentFinitePlant.out | cut -d: -f2 | sort -n | uniq | tr '\n' ' ')
want="15 19 24 29 34 39 44 50 "
timeouts=$(grep -c 'heartbeats\|timeout' controls/ExponentFinitePlant.out)
echo "rc=$rc error-lines={ $got} want={ $want} timeouts=$timeouts"
if [ "$rc" -ne 0 ] && [ "$got" = "$want" ] && [ "$timeouts" -eq 0 ]; then
  echo "RED AS PLANTED"; exit 0
else
  echo "CONTROL BROKEN"; exit 1
fi
