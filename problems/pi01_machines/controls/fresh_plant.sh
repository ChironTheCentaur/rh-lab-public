#!/usr/bin/env bash
# Import-level kernel plant for the fresh-replay step, run from the package root under labkit/runner.py:
#   bash controls/fresh_plant.sh
# KPlant adds `KPlant.bad : False` with the kernel check skipped; KPlant2 imports it. Built OUTSIDE the package tree.
# Non-fresh leanchecker on KPlant2 does not re-check the import (printed for the record); `--fresh` must reject it,
# and this script's exit status is that of `leanchecker --fresh KPlant2`.
set -u
d=${LABKIT_RUNDIR:?run under labkit/runner.py}/fresh_plant; rm -rf "$d"; mkdir -p "$d/src" "$d/out"
cat > "$d/src/KPlant.lean" <<'L'
import Lean
open Lean Elab Command
set_option debug.skipKernelTC true in
run_cmd liftCoreM <| addDecl (.thmDecl { name := `KPlant.bad, levelParams := [], type := mkConst ``False, value := mkConst ``True.intro })
L
printf 'import KPlant\ntheorem KPlant2.use : False := KPlant.bad\n' > "$d/src/KPlant2.lean"
lake env lean -R "$d/src" "$d/src/KPlant.lean" -o "$d/out/KPlant.olean" || { echo "PLANT BUILD FAILED"; exit 3; }
lake env bash -c "LEAN_PATH=\$LEAN_PATH:$d/out lean -R $d/src $d/src/KPlant2.lean -o $d/out/KPlant2.olean" \
  || { echo "PLANT BUILD FAILED"; exit 3; }
lake env bash -c "LEAN_PATH=\$LEAN_PATH:$d/out leanchecker KPlant2"; echo "nonfresh_exit=$?"
exec lake env bash -c "LEAN_PATH=\$LEAN_PATH:$d/out leanchecker --fresh KPlant2"
