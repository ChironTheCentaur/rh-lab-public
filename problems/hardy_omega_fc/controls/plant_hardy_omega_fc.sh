#!/usr/bin/env bash
# Planted control: controls/HardyOmegaFCPlant.lean must fail with errors at exactly lines { 9 13 18 22 35 38 42 57 60 63 75 77 80 83 95 97 104 106 109 111 120 121 124 125 133 135 137 139 147 151 154 155 167 169 171 172 173 } (a set
# comparison, not a count), and nowhere else (the true restatements after them must be accepted).
set -u
cd "$(dirname "$0")/.."
export PATH="$HOME/.elan/bin:$PATH"
lake env lean controls/HardyOmegaFCPlant.lean > controls/HardyOmegaFCPlant.out 2>&1
rc=$?
got=$(grep -oE '^controls/HardyOmegaFCPlant.lean:[0-9]+:[0-9]+: error' controls/HardyOmegaFCPlant.out | cut -d: -f2 | sort -n | uniq | tr '\n' ' ')
want="9 13 18 22 35 38 42 57 60 63 75 77 80 83 95 97 104 106 109 111 120 121 124 125 133 135 137 139 147 151 154 155 167 169 171 172 173 "
echo "rc=$rc error-lines={ $got} want={ $want}"
if [ "$rc" -ne 0 ] && [ "$got" = "$want" ]; then
  echo "RED AS PLANTED"; exit 0
else
  echo "CONTROL BROKEN"; exit 1
fi
