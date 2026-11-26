#!/usr/bin/env bash
# Planted control: controls/PsiGammaSharpPlant.lean must fail with errors at exactly lines { 8 11 }
# (a set comparison, not a count), and nowhere else (ok1, ok2 must be accepted).
set -u
cd "$(dirname "$0")/.."
export PATH="$HOME/.elan/bin:$PATH"
lake env lean controls/PsiGammaSharpPlant.lean > controls/PsiGammaSharpPlant.out 2>&1
rc=$?
got=$(grep -oE '^controls/PsiGammaSharpPlant.lean:[0-9]+:[0-9]+: error' controls/PsiGammaSharpPlant.out | cut -d: -f2 | sort -n | uniq | tr '\n' ' ')
want="8 11 "
echo "rc=$rc error-lines={ $got} want={ $want}"
if [ "$rc" -ne 0 ] && [ "$got" = "$want" ]; then
  echo "RED AS PLANTED"; exit 0
else
  echo "CONTROL BROKEN"; exit 1
fi
