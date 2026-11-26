#!/usr/bin/env bash
# Control for audit.sh's coverage rule (2026-10-26): the expected declarations are derived from the #print axioms
# lines of AxiomAudit.lean, not hand-set, so this shows that a run which reports fewer, more, or different names
# than requested still FAILS. Exit 0 and "RED AS PLANTED" iff every planted case is judged as planted.
#   bash controls/plant_audit_truncate.sh [REAL_AUDIT_LOG]
# Cases A-F run on output synthesised from AxiomAudit.lean in Lean's format (long axiom lists wrapped over lines,
# as Lean prints them; one axiom-free record). With REAL_AUDIT_LOG (the `lake env lean AxiomAudit.lean` log of a
# lean-batch run on this tree) cases R0-R2 also run on real output. Each case compares the SETS of names audit.sh
# reports missing and extra against the planted ones; a FAIL for any other reason does not count as red.
set -u
cd "$(dirname "$0")/.."
src=AxiomAudit.lean; real=${1:-}
tmp=$(mktemp -d); trap 'rm -rf "$tmp"' EXIT
mapfile -t names < <(tr -d '\r' <"$src" | grep -E '^#print axioms[[:space:]]+[^[:space:]]+[[:space:]]*$' | awk '{print $3}')
N=${#names[@]}
[ "$N" -ge 4 ] || { echo "CONTROL BROKEN: $src requests only $N declarations"; exit 1; }
last=${names[$((N-1))]}; mid=${names[$((N/2))]}; first=${names[0]}
primed=; for x in "${names[@]}"; do case $x in *\') primed=$x; break;; esac; done
[ -n "$primed" ] || primed=${names[1]}
echo "census: $N names from $src; last=$last mid=$mid primed=$primed"
rec() {  # one record in Lean's format; every 7th wraps its list over lines, the 5th is axiom-free
  case $2 in
    5) printf "'%s' does not depend on any axioms\n" "$1";;
    *) if [ $(($2 % 7)) -eq 0 ]; then printf "'%s' depends on axioms: [propext,\n Classical.choice,\n Quot.sound]\n" "$1"
       else printf "'%s' depends on axioms: [propext, Classical.choice, Quot.sound]\n" "$1"; fi;;
  esac
}
synth() {  # synth SKIP DUP_OF EXTRA: every name in order, SKIP replaced by DUP_OF's record (or dropped), then EXTRA
  local i=0 x
  for x in "${names[@]}"; do
    i=$((i+1))
    if [ "$x" = "$1" ]; then [ -n "$2" ] && rec "$2" "$i"; continue; fi
    rec "$x" "$i"
  done
  [ -n "$3" ] && rec "$3" 1
  return 0
}
ok=1
judge() {  # judge CASE OUTFILE WANT_RESULT WANT_MISSING WANT_EXTRA
  local out rc miss extra verdict
  out=$(bash audit.sh --check-output "$2" "$src" 2>&1); rc=$?
  miss=$(printf '%s\n' "$out" | sed -n 's/^  missing: //p' | LC_ALL=C sort -u | tr '\n' ' ')
  extra=$(printf '%s\n' "$out" | sed -n 's/^  extra:   //p' | LC_ALL=C sort -u | tr '\n' ' ')
  if printf '%s\n' "$out" | grep -q '^AUDIT PASS: '; then verdict=PASS; [ $rc -eq 0 ] || verdict=PASS-BUT-RC$rc
  elif printf '%s\n' "$out" | grep -q '^AUDIT FAIL: expected [0-9]* axiom reports'; then verdict=COVERAGE-FAIL
    [ $rc -eq 1 ] || verdict=COVERAGE-FAIL-BUT-RC$rc
  else verdict="OTHER($(printf '%s\n' "$out" | grep -m1 '^AUDIT ' || echo none))"; fi
  echo "case $1: rc=$rc verdict=$verdict missing=$(show "$miss") extra=$(show "$extra") want $3 missing=$(show "$4") extra=$(show "$5")"
  [ "$verdict" = "$3" ] && [ "$miss" = "$4" ] && [ "$extra" = "$5" ] || { echo "  ^ NOT AS PLANTED"; ok=0; }
}
show() {  # a name set in full when small, else its size and first two names
  local k; k=$(echo $1 | wc -w)
  if [ "$k" -le 3 ]; then echo "{ $1}"; else echo "{ $(echo $1 | cut -d' ' -f1-2) ... } ($k names)"; fi
}
sp() { [ -n "$1" ] && printf '%s ' "$@" | tr ' ' '\n' | grep . | LC_ALL=C sort -u | tr '\n' ' '; }

synth "" "" "" >"$tmp/A";                                    judge A "$tmp/A" PASS "" ""
synth "$last" "" "" >"$tmp/B";                               judge B "$tmp/B" COVERAGE-FAIL "$(sp "$last")" ""
# C: killed mid-record: the tail stops inside the last (wrapped) record's axiom list
synth "" "" "" | head -c -14 >"$tmp/C"; printf '\n' >>"$tmp/C"; tail -c 60 "$tmp/C" | tr '\n' '|'; echo
judge C "$tmp/C" COVERAGE-FAIL "$(sp "$last")" ""
synth "$mid" "" "" >"$tmp/D";                                judge D "$tmp/D" COVERAGE-FAIL "$(sp "$mid")" ""
# E: one report doubled in place of another: the COUNT is unchanged, so the old hand-set count would have passed
synth "$primed" "$first" "" >"$tmp/E"
echo "  E has $(grep -cE "depends on axioms|does not depend on any axioms" "$tmp/E") reports for $N requested"
judge E "$tmp/E" COVERAGE-FAIL "$(sp "$primed")" "$(sp "$first")"
synth "" "" "LeanClassics.labkit_planted_extra" >"$tmp/F";   judge F "$tmp/F" COVERAGE-FAIL "" "$(sp LeanClassics.labkit_planted_extra)"
if [ -n "$real" ]; then
  [ -f "$real" ] || { echo "CONTROL BROKEN: no such log $real"; exit 1; }
  echo "real log: $real sha256 $(sha256sum <"$real" | cut -c1-64)"
  judge R0 "$real" PASS "" ""
  # R1: the real log cut off at 60% of its bytes, mid-line, as a killed process leaves it
  head -c $(( $(wc -c <"$real") * 6 / 10 )) "$real" >"$tmp/R1"; printf '\n' >>"$tmp/R1"
  cut1=$(comm -23 <(printf '%s\n' "${names[@]}" | LC_ALL=C sort -u) \
    <(tr '\n' ' ' <"$tmp/R1" | sed 's/ \+/ /g' | grep -oE "'[^ ]+' (depends on axioms: \[[^]]*\]|does not depend on any axioms)" \
      | sed -E "s/^'([^ ]+)' (depends|does).*/\1/" | LC_ALL=C sort -u) | tr '\n' ' ')
  echo "  R1 keeps $(wc -c <"$tmp/R1") bytes; names absent from it (computed here, independently): $(echo $cut1 | wc -w)"
  [ -n "$cut1" ] || { echo "  ^ R1 removed nothing"; ok=0; }
  judge R1 "$tmp/R1" COVERAGE-FAIL "$cut1" ""
  # R2: the real log with the last name's record deleted (one line, or its wrapped continuation lines too)
  awk -v n="'$last'" 'skip && /^ / { next } { skip = 0 } index($0, n " ") == 1 { skip = 1; next } { print }' "$real" >"$tmp/R2"
  judge R2 "$tmp/R2" COVERAGE-FAIL "$(sp "$last")" ""
else
  echo "real log: none given (cases R0-R2 NOT RUN)"
fi
echo "audit.sh sha256 $(sha256sum <audit.sh | cut -c1-64)  $src sha256 $(sha256sum <"$src" | cut -c1-64)"
if [ $ok -eq 1 ]; then echo "RED AS PLANTED"; exit 0; else echo "CONTROL BROKEN"; exit 1; fi
