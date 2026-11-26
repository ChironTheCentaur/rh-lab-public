#!/usr/bin/env bash
# Planted controls for LeanClassics.SiegelWalfiszUniform.
# (1) controls/SiegelWalfiszUniformPlant.lean must fail with errors at exactly lines { 6 8 10 12 14 } (a set
#     comparison, not a count) and nowhere else: the retyped true statements (lines 16-18) must be accepted.
# (2) Uniformity shape (the rung's point): the statement of each uniform theorem must open with
#     `∃ C₀ : ℝ, ∀ (q : ℕ)` -- the constant chosen BEFORE the modulus. Planted: rung 1's per-χ theorem
#     SiegelWalfiszB.psiChi_le (∀ q ... ∃ C) MUST be flagged. Names compared as sets.
set -u
cd "$(dirname "$0")/.."
export PATH="$HOME/.elan/bin:$PATH"
lake env lean controls/SiegelWalfiszUniformPlant.lean > controls/SiegelWalfiszUniformPlant.out 2>&1
rc=$?
got=$(tr -d '\r' < controls/SiegelWalfiszUniformPlant.out | grep -oE '^controls/SiegelWalfiszUniformPlant.lean:[0-9]+:[0-9]+: error' | cut -d: -f2 | sort -n | uniq | tr '\n' ' ')
want="6 8 10 12 14 "
echo "lean: rc=$rc error-lines={ $got} want={ $want}"
ok1=0; if [ "$rc" -ne 0 ] && [ "$got" = "$want" ]; then ok1=1; fi
# statement of NAME in FILE: from its `theorem` line to the first `:= by` / `:=` line, CR stripped, joined
stmt() { tr -d '\r' < "$2" | awk -v n="$1" '
  $0 ~ "^theorem "n"([ ({:]|$)" {on=1}
  on {printf "%s ", $0; if (index($0, ":=")) exit}'; }
uniform() { printf '%s\n' "$1" | grep -q '^theorem [A-Za-z_]* *\(([^)]*) *\)*: *∃ C₀ : ℝ, ∀ (q : ℕ)'; }
real="psiChi_le_uniform psiChi_le_uniform_of_liu psiChi_le_uniform_of_oai"
flagged=""; empty=""
for n in $real; do
  s=$(stmt "$n" LeanClassics/SiegelWalfiszUniform.lean); [ -n "$s" ] || empty="$empty $n"
  uniform "$s" || flagged="$flagged $n"
done
s=$(stmt psiChi_le LeanClassics/SiegelWalfiszB.lean); [ -n "$s" ] || empty="$empty psiChi_le"
uniform "$s" || flagged="$flagged psiChi_le"
norm() { printf '%s\n' $1 | grep . | LC_ALL=C sort | tr '\n' ' '; }
gotf=$(norm "$flagged"); wantf=$(norm "psiChi_le")
echo "shape: flagged={ $gotf} want={ $wantf} unreadable={$empty }"
ok2=0; if [ -z "$empty" ] && [ "$gotf" = "$wantf" ]; then ok2=1; fi
if [ $ok1 = 1 ] && [ $ok2 = 1 ]; then echo "RED AS PLANTED"; exit 0; else echo "CONTROL BROKEN"; exit 1; fi
