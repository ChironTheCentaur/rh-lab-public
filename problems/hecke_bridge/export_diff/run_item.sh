#!/usr/bin/env bash
# One item of the lean-batch job (job/spec.json): `real` runs verdict.sh with its output in the run directory
# (so the tracked out/ stays untouched and the git pin stays clean); `defused` runs attack_defused.sh, which must
# report CONTROL BROKEN.
set -u
D=$(cd "$(dirname "$0")" && pwd)
case "$1" in
  real) EXPORT_DIFF_OUT="${RUN_OUT:?set RUN_OUT}/real" bash "$D/verdict.sh" ;;
  defused) bash "$D/attack_defused.sh" ;;
  *) echo "unknown item $1"; exit 2 ;;
esac
