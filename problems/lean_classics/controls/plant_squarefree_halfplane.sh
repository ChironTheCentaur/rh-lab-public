#!/usr/bin/env bash
# Planted control for LeanClassics.SquarefreeHalfPlane (squarefree count under a zero-free half-plane).
# controls/SquarefreeHalfPlanePlant.lean MUST fail with errors at exactly lines { 9 14 19 24 26 31 } (a set
# comparison, not a count): six near misses (exponent 8/17 -> 7/17, range b < 1 -> b <= 1, constant 24C -> 23C, no
# zero-free hypothesis, 8/17 -> 9/17 arithmetic, Mertens exponent a -> a/2), none by timeout, and nowhere else (the
# positive controls after them, retyped true statements, MUST be accepted).
set -u
cd "$(dirname "$0")/.."
export PATH="$HOME/.elan/bin:$PATH"
lake env lean controls/SquarefreeHalfPlanePlant.lean > controls/SquarefreeHalfPlanePlant.out 2>&1
rc=$?
got=$(grep -oE '^controls/SquarefreeHalfPlanePlant.lean:[0-9]+:[0-9]+: error' controls/SquarefreeHalfPlanePlant.out | cut -d: -f2 | sort -n | uniq | tr '\n' ' ')
want="9 14 19 24 26 31 "
tmo=$(grep -ciE 'heartbeat|timeout' controls/SquarefreeHalfPlanePlant.out)
echo "lean: rc=$rc error-lines={ $got} want={ $want} timeouts=$tmo"
if [ "$rc" -ne 0 ] && [ "$got" = "$want" ] && [ "$tmo" = 0 ]; then echo "RED AS PLANTED"; exit 0; else echo "CONTROL BROKEN"; exit 1; fi
