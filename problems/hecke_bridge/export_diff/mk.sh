#!/usr/bin/env bash
# mk.sh IMPORT_MOD "`MOD1, `MOD2" OUT.tsv MODE DUMP.lean : instantiate Dump.lean.in, then run `lake env lean DUMP.lean`
# from the package directory
sed -e "s|@IMPORT@|$1|; s|@MODS@|$2|g; s|@OUT@|$3|; s|@MODE@|$4|" "$(dirname "$0")/Dump.lean.in" > "$5"
