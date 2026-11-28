#!/usr/bin/env bash
# Planted control: controls/BallRivoalFCPlant.lean must fail with errors at exactly lines { 8 12 15 18 22 28 48 54 58 62 68 72 77 93 100 107 112 119 140 144 148 152 168 172 176 180 199 205 212 219 231 236 241 247 252 256 260 264 268 272 277 283 287 291 294 } (a set
# comparison, not a count), and nowhere else (the true restatements after them must be accepted).
set -u
cd "$(dirname "$0")/.."
export PATH="$HOME/.elan/bin:$PATH"
lake env lean controls/BallRivoalFCPlant.lean > controls/BallRivoalFCPlant.out 2>&1
rc=$?
got=$(grep -oE '^controls/BallRivoalFCPlant.lean:[0-9]+:[0-9]+: error' controls/BallRivoalFCPlant.out | cut -d: -f2 | sort -n | uniq | tr '\n' ' ')
want="8 12 15 18 22 28 48 54 58 62 68 72 77 93 100 107 112 119 140 144 148 152 168 172 176 180 199 205 212 219 231 236 241 247 252 256 260 264 268 272 277 283 287 291 294 "
echo "rc=$rc error-lines={ $got} want={ $want}"
if [ "$rc" -ne 0 ] && [ "$got" = "$want" ]; then
  echo "RED AS PLANTED"; exit 0
else
  echo "CONTROL BROKEN"; exit 1
fi
