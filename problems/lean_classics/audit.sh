#!/usr/bin/env bash
# Axiom audit for LeanClassics. Exit status is derived from the #print axioms output, not from lean's
# exit code (lean exits 0 when a theorem depends on sorryAx).
#   bash audit.sh                 audit the shipped theorems (AxiomAudit.lean); must PASS
#   bash audit.sh --plant         audit a planted `sorry` (PlantedSorry.lean); must FAIL
#   bash audit.sh --plant-subset  control for the subset rule (controls/AuditSubsetPlant.lean): must flag exactly
#                                 the sorryAx and custom-axiom plants and accept the three subset-only ones
#   bash audit.sh --check-output OUT [SRC]
#                                 judge saved lean output OUT against the #print axioms lines of SRC (default
#                                 AxiomAudit.lean) without building; controls/plant_audit_truncate.sh drives it
# Coverage (2026-10-26, replaces a hand-set count every proof PR had to bump): the expected declarations are the
# `#print axioms NAME` lines of the audited file, and the names reported must equal them as a MULTISET (each name
# exactly as often as it is requested). A truncated or partial run, a dropped report, or one report doubled in place
# of another all fail; a count alone misses the last of these. labkit/jobs/mkjob.py derives names.txt the same way.
# Rule: every declaration's axioms must be a SUBSET of {propext, Classical.choice, Quot.sound},
# none included. A constructive proof that skips Classical.choice passes; sorryAx or any other axiom fails. This is
# the same rule labkit/leanax.py applies to every lean-batch verdict.
set -u
cd "$(dirname "$0")"
file=AxiomAudit.lean; mode=audit; saved=
if [ "${1:-}" = "--plant" ]; then file=PlantedSorry.lean; fi
if [ "${1:-}" = "--plant-subset" ]; then file=controls/AuditSubsetPlant.lean; mode=subset; fi
if [ "${1:-}" = "--check-output" ]; then
  saved=${2:?usage: audit.sh --check-output OUT [SRC]}; file=${3:-AxiomAudit.lean}
  [ -f "$saved" ] || { echo "AUDIT FAIL: no such output file $saved"; exit 1; }
fi
[ -f "$file" ] || { echo "AUDIT FAIL: no such audit file $file"; exit 1; }
# the requested declarations, one per `#print axioms NAME` line (the same rule as mkjob.py's names.txt)
want=$(tr -d '\r' <"$file" | grep -E '^#print axioms[[:space:]]+[^[:space:]]+[[:space:]]*$' | awk '{print $3}' \
  | LC_ALL=C sort)
expect=$(printf '%s' "$want" | grep -c . || true)
[ "$expect" -gt 0 ] || { echo "AUDIT FAIL: $file requests no declarations (an audit of nothing cannot pass)"; exit 1; }
if [ -n "$saved" ]; then
  out=$(cat "$saved"); status=0
else
  lake build >/dev/null 2>&1 || { echo "AUDIT FAIL: lake build failed"; exit 1; }
  out=$(lake env lean "$file" 2>&1); status=$?
fi
printf '%s\n' "$out"
[ $status -eq 0 ] || { echo "AUDIT FAIL: lean exited $status"; exit 1; }
# one record per declaration (both forms: an axiom list, or none at all): join continuation lines first
recs=$(printf '%s\n' "$out" | tr '\n' ' ' | sed 's/ \+/ /g' \
  | grep -oE "'[^ ]+' (depends on axioms: \[[^]]*\]|does not depend on any axioms)")
n=$(printf '%s\n' "$recs" | grep -cE "depends on axioms|does not depend on any axioms" || true)
# the reported names (a name may end in a prime, so it runs to the last quote before the phrase), as a multiset
got=$(printf '%s\n' "$recs" | grep -E . | sed -E "s/^'([^ ]+)' (depends on axioms|does not depend on any axioms).*/\\1/" \
  | LC_ALL=C sort)
if [ "$n" -ne "$expect" ] || [ "$got" != "$want" ]; then
  echo "AUDIT FAIL: expected $expect axiom reports (the #print axioms lines of $file), got $n; names differ:"
  # comm on the sorted multisets: column 1 = requested but not reported, column 2 = reported but not requested
  LC_ALL=C comm -3 <(printf '%s\n' "$want") <(printf '%s\n' "$got") \
    | awk -F'\t' '{ if ($1 != "") { m++; print "  missing: " $1 } else { e++; print "  extra:   " $2 } }
                  END { printf "  %d missing, %d extra\n", m, e }'
  exit 1
fi
# a record is bad iff its list names anything outside the three standard axioms
bad=$(printf '%s\n' "$recs" | awk '
  /does not depend on any axioms/ { next }
  { l = $0; sub(/.*depends on axioms: \[/, "", l); sub(/\]$/, "", l); k = split(l, a, /, */); ok = 1
    for (i = 1; i <= k; i++) if (a[i] != "propext" && a[i] != "Classical.choice" && a[i] != "Quot.sound") ok = 0
    if (!ok) print }')
if [ "$mode" = subset ]; then
  # set comparison of the flagged names against the planted ones, not a count
  got=$(printf '%s\n' "$bad" | grep -oE "^'[^ ]+'" | tr -d "'" | sort | tr '\n' ' ')
  want="AuditSubsetPlant.plant_custom AuditSubsetPlant.plant_sorry "
  echo "flagged={ $got} want={ $want}"
  if [ "$got" = "$want" ]; then echo "RED AS PLANTED"; exit 0; else echo "CONTROL BROKEN"; exit 1; fi
fi
if [ -n "$bad" ]; then echo "AUDIT FAIL: non-standard axioms:"; printf '%s\n' "$bad"; exit 1; fi
echo "AUDIT PASS: $n declarations, axioms a subset of [propext, Classical.choice, Quot.sound]"
sha256sum LeanClassics/*.lean LeanClassics.lean lake-manifest.json
