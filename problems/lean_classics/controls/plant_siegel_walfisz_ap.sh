#!/usr/bin/env bash
# Planted controls for LeanClassics.SiegelWalfiszAP − x/φ(q) ≤ C x^b log²(qx)).
# (1) controls/SiegelWalfiszAPPlant.lean must fail with errors at exactly lines { 6 8 10 12 14 16 } (a set
#     comparison, not a count) and nowhere else: the retyped true statements (lines 18-21) must be accepted.
# (2) Shape (the rung's point): each progression theorem's statement must contain
#     `∃ C : ℝ, ∀ (q : ℕ) [NeZero q] (a : ZMod q), IsUnit a →` (constant chosen BEFORE q and a) and the main
#     term `x / q.totient`. Planted: rung 1's per-χ theorem SiegelWalfiszB.psiChi_le MUST be flagged.
#     Names compared as sets.
set -u
cd "$(dirname "$0")/.."
export PATH="$HOME/.elan/bin:$PATH"
lake env lean controls/SiegelWalfiszAPPlant.lean > controls/SiegelWalfiszAPPlant.out 2>&1
rc=$?
got=$(tr -d '\r' < controls/SiegelWalfiszAPPlant.out | grep -oE '^controls/SiegelWalfiszAPPlant.lean:[0-9]+:[0-9]+: error' | cut -d: -f2 | sort -n | uniq | tr '\n' ' ')
want="6 8 10 12 14 16 "
echo "lean: rc=$rc error-lines={ $got} want={ $want}"
ok1=0; if [ "$rc" -ne 0 ] && [ "$got" = "$want" ]; then ok1=1; fi
# statement of NAME in FILE: from its `theorem` line to the first line containing `:=`, CR stripped, joined
stmt() { tr -d '\r' < "$2" | awk -v n="$1" '
  $0 ~ "^theorem "n"([ ({:]|$)" {on=1}
  on {printf "%s ", $0; if (index($0, ":=")) exit}'; }
shape() { printf '%s\n' "$1" | grep -q '∃ C : ℝ, ∀ (q : ℕ) \[NeZero q\] (a : ZMod q), IsUnit a →' &&
          printf '%s\n' "$1" | grep -q 'x / q\.totient'; }
real="psiAP_le psiAP_le_of_liu psiAP_le_of_oai"
flagged=""; empty=""
for n in $real; do
  s=$(stmt "$n" LeanClassics/SiegelWalfiszAP.lean); [ -n "$s" ] || empty="$empty $n"
  shape "$s" || flagged="$flagged $n"
done
s=$(stmt psiChi_le LeanClassics/SiegelWalfiszB.lean); [ -n "$s" ] || empty="$empty psiChi_le"
shape "$s" || flagged="$flagged psiChi_le"
norm() { printf '%s\n' $1 | grep . | LC_ALL=C sort | tr '\n' ' '; }
gotf=$(norm "$flagged"); wantf=$(norm "psiChi_le")
echo "shape: flagged={ $gotf} want={ $wantf} unreadable={$empty }"
ok2=0; if [ -z "$empty" ] && [ "$gotf" = "$wantf" ]; then ok2=1; fi
if [ $ok1 = 1 ] && [ $ok2 = 1 ]; then echo "RED AS PLANTED"; exit 0; else echo "CONTROL BROKEN"; exit 1; fi
