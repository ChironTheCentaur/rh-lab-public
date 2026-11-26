#!/usr/bin/env bash
# Attack on the control: a copy of this directory whose Dump leaves definition VALUES out of the hash must make
# plant.sh report CONTROL BROKEN (exit 1). Run by the lean-batch job as its planted item.
set -u
D=$(cd "$(dirname "$0")" && pwd); T=$(mktemp -d); trap 'rm -rf "$T"' EXIT
mkdir -p "$T/hecke_bridge"; cp -r "$D" "$T/hecke_bridge/export_diff"; rm -rf "$T/hecke_bridge/export_diff/out"
sed -i 's/| .defnInfo v => ("def", \[v.type, v.value\], \[\])/| .defnInfo v => ("def", [v.type], [])/' \
  "$T/hecke_bridge/export_diff/Dump.lean.in"
cmp -s "$D/Dump.lean.in" "$T/hecke_bridge/export_diff/Dump.lean.in" && { echo "ATTACK NOT APPLIED (sed changed nothing)"; exit 0; }
for x in HeckeBridge lakefile.toml lake-manifest.json lean-toolchain .lake; do ln -s "$D/../$x" "$T/hecke_bridge/$x"; done
ln -s "$D/../../lean_classics" "$T/lean_classics"
env -u EXPORT_DIFF_OUT bash "$T/hecke_bridge/export_diff/plant.sh"
