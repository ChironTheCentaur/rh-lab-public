#!/usr/bin/env bash
# Planted control: controls/PowerfulFCPlant.lean must fail with errors at exactly lines { 8 12 23 30 47 57 63 87 98 104 119 126 134 148 153 166 173 196 204 224 231 } (a set comparison,
# not a count), and nowhere else (the true restatement after them must be accepted).
set -u
cd "$(dirname "$0")/.."
export PATH="$HOME/.elan/bin:$PATH"
lake env lean controls/PowerfulFCPlant.lean > controls/PowerfulFCPlant.out 2>&1
rc=$?
got=$(grep -oE '^controls/PowerfulFCPlant.lean:[0-9]+:[0-9]+: error' controls/PowerfulFCPlant.out | cut -d: -f2 | sort -n | uniq | tr '\n' ' ')
want="8 12 23 30 47 57 63 87 98 104 119 126 134 148 153 166 173 196 204 224 231 "
echo "rc=$rc error-lines={ $got} want={ $want}"
if [ "$rc" -ne 0 ] && [ "$got" = "$want" ]; then
  echo "RED AS PLANTED"; exit 0
else
  echo "CONTROL BROKEN"; exit 1
fi
