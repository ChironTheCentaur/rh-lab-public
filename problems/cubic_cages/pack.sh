#!/bin/bash
# Copies one run_all.sh output dir into runs/ (checkpoints and models xz-compressed, logs, cert.json; CNFs and
# proofs are not stored: the CNF is re-made byte-identically from ckpt + models by cagesat.py mkcnf, and its
# sha256 is in cert.json). Usage: pack.sh RUNDIR LEVEL
set -eu
HERE=$(cd "$(dirname "$0")" && pwd); S=$1; D="$HERE/runs/$2"; mkdir -p "$D"
for f in cert.json search.out validate.out lratcheck.out drattrim.out cad_lrat.out cad_drat.out models_check.out mk.out cegar.json enum.json; do
  [ -f "$S/$f" ] && tr '\r' '\n' < "$S/$f" > "$D/$f"
done
xz -T2 -9 -c "$S/ckpt.txt" > "$D/ckpt.txt.xz"
[ -s "$S/models.txt" ] && xz -T2 -9 -c "$S/models.txt" > "$D/models.txt.xz"
true
