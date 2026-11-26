#!/usr/bin/env bash
# Planted controls for LeanClassics.SiegelWalfiszNamed (the rung 2 and rung 3 constants as numerals).
# (1) controls/SiegelWalfiszNamedPlant.lean must fail with errors at exactly lines { 6 8 10 12 14 16 } (a set
#     comparison, not a count) and nowhere else: the retyped true statements (lines 18-21) must be accepted.
# (2) Named shape (the point of the file): the statements of the named theorems must contain no `∃`.
#     Planted: rung 3's existential SiegelWalfiszAP.psiAP_le MUST be flagged. Names compared as sets.
set -u
cd "$(dirname "$0")/.."
export PATH="$HOME/.elan/bin:$PATH"
lake env lean controls/SiegelWalfiszNamedPlant.lean > controls/SiegelWalfiszNamedPlant.out 2>&1
rc=$?
got=$(tr -d '\r' < controls/SiegelWalfiszNamedPlant.out | grep -oE '^controls/SiegelWalfiszNamedPlant.lean:[0-9]+:[0-9]+: error' | cut -d: -f2 | sort -n | uniq | tr '\n' ' ')
want="6 8 10 12 14 16 "
echo "lean: rc=$rc error-lines={ $got} want={ $want}"
ok1=0; if [ "$rc" -ne 0 ] && [ "$got" = "$want" ]; then ok1=1; fi
# statement of NAME in FILE: from its `theorem` line to the first line containing `:=`, CR stripped, joined
stmt() { tr -d '\r' < "$2" | awk -v n="$1" '
  $0 ~ "^theorem "n"([ ({:]|$)" {on=1}
  on {printf "%s ", $0; if (index($0, ":=")) exit}'; }
named() { ! printf '%s\n' "$1" | grep -q '∃'; }
real="localCountChi_named localCountChi_87 psiChi_le_named psiAP_le_named psiAP_le_named2 psiAP_le_named_liu psiAP_le_named_oai"
flagged=""; empty=""
for n in $real; do
  s=$(stmt "$n" LeanClassics/SiegelWalfiszNamed.lean); [ -n "$s" ] || empty="$empty $n"
  named "$s" || flagged="$flagged $n"
done
s=$(stmt psiAP_le LeanClassics/SiegelWalfiszAP.lean); [ -n "$s" ] || empty="$empty psiAP_le"
named "$s" || flagged="$flagged psiAP_le"
norm() { printf '%s\n' $1 | grep . | LC_ALL=C sort | tr '\n' ' '; }
gotf=$(norm "$flagged"); wantf=$(norm "psiAP_le")
echo "shape: flagged={ $gotf} want={ $wantf} unreadable={$empty }"
ok2=0; if [ -z "$empty" ] && [ "$gotf" = "$wantf" ]; then ok2=1; fi
if [ $ok1 = 1 ] && [ $ok2 = 1 ]; then echo "RED AS PLANTED"; exit 0; else echo "CONTROL BROKEN"; exit 1; fi
