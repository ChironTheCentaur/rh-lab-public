#!/usr/bin/env bash
# Planted control: controls/LeastPrimeOutsidePlant.lean must fail with errors at exactly lines
# { 18 23 29 34 39 56 63 } (a set comparison, not a count) and nowhere else (the 4 positive controls after them,
# crit, Klp_lt, exists_prime_not_mem_lit, exists_prime_nonsquare, must be accepted). No heartbeat timeouts:
#   18 criterion with C doubled (norm_num)      23 A one bit smaller, 2^61 (norm_num)
#   29 exponent 15 instead of 16                34 proper-subgroup hypothesis dropped
#   39 ψ ≤ ‖ψ(x,χ)‖ without the non-coprime sum  56 Chebyshev lower bound x/3 by the x/4 route
#   63 one-character theorem at χ = 1
set -u
cd "$(dirname "$0")/.."
export PATH="$HOME/.elan/bin:$PATH"
lake env lean controls/LeastPrimeOutsidePlant.lean > controls/LeastPrimeOutsidePlant.out 2>&1
rc=$?
got=$(grep -oE '^controls/LeastPrimeOutsidePlant.lean:[0-9]+:[0-9]+: error' controls/LeastPrimeOutsidePlant.out | cut -d: -f2 | sort -n | uniq | tr '\n' ' ')
want="18 23 29 34 39 56 63 "
timeouts=$(grep -c 'heartbeats\|timeout' controls/LeastPrimeOutsidePlant.out)
echo "rc=$rc error-lines={ $got} want={ $want} timeouts=$timeouts"
if [ "$rc" -ne 0 ] && [ "$got" = "$want" ] && [ "$timeouts" -eq 0 ]; then
  echo "RED AS PLANTED"; exit 0
else
  echo "CONTROL BROKEN"; exit 1
fi
