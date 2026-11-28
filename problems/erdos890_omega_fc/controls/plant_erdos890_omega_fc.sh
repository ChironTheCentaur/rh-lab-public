#!/usr/bin/env bash
# Planted control: controls/Erdos890OmegaFCPlant.lean must fail with errors at exactly lines { 7 11 } (a set comparison,
# not a count), and nowhere else (the true restatement after them must be accepted).
set -u
cd "$(dirname "$0")/.."
export PATH="$HOME/.elan/bin:$PATH"
lake env lean controls/Erdos890OmegaFCPlant.lean > controls/Erdos890OmegaFCPlant.out 2>&1
rc=$?
got=$(grep -oE '^controls/Erdos890OmegaFCPlant.lean:[0-9]+:[0-9]+: error' controls/Erdos890OmegaFCPlant.out | cut -d: -f2 | sort -n | uniq | tr '\n' ' ')
want="7 11 "
echo "rc=$rc error-lines={ $got} want={ $want}"
if [ "$rc" -ne 0 ] && [ "$got" = "$want" ]; then
  echo "RED AS PLANTED"; exit 0
else
  echo "CONTROL BROKEN"; exit 1
fi
