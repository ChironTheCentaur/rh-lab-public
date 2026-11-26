#!/bin/bash
# Second-kernel replay of mills_uncond: export closure of the 4 main theorems, nanoda + con-leche + exportaxioms, plants.
set -u
P=${P:?set P to a built mills_uncond checkout with NanodaPlant.lean as a lib}
O=${O:?set O to an output directory}
B=$HOME/.elan/toolchains/leanprover--lean4---v4.35.0/bin
export PATH=$B:$HOME/.elan/bin:$PATH
cd $P
MAIN="MillsUncond.eventually_prime_interval_two_thirds MillsUncond.eventually_prime_between_cubes MillsUncond.mills_exists' MillsUncond.mills_exists_least"
echo "== export main"; lake env leanexport MillsUncond -- $MAIN > $O/main.ndjson; echo "export rc=$?"
echo "== export plants"
lake env leanexport NanodaPlant -- NanodaPlant.plantSorry > $O/plant_sorry.ndjson; echo "rc=$?"
lake env leanexport NanodaPlant -- NanodaPlant.plantAxThm > $O/plant_ax.ndjson; echo "rc=$?"
ls -l $O/*.ndjson; sha256sum $O/main.ndjson | tee $O/main.sha256
cfg() { cat > $O/cfg_$1.json <<J
{"export_file_path": "$2", "use_stdin": false, "permitted_axioms": ["propext","Classical.choice","Quot.sound"],
 "unpermitted_axiom_hard_error": false, "nat_extension": true, "string_extension": true,
 "pp_declars": [$3], "pp_output_path": "$O/pp_$1.txt", "pp_to_stdout": false, "print_success_message": true}
J
}
cfg main $O/main.ndjson '"MillsUncond.mills_exists'"'"'", "MillsUncond.mills_exists_least", "Mills.IsMills", "Mills.IsMinMills", "MillsUncond.eventually_prime_between_cubes"'
cfg sorry $O/plant_sorry.ndjson ''
cfg ax $O/plant_ax.ndjson ''
for k in sorry ax main; do echo "== nanoda $k"; /usr/bin/time -v nanoda_bin $O/cfg_$k.json > $O/nanoda_$k.out 2> $O/nanoda_$k.err; echo "nanoda $k rc=$?"; tail -3 $O/nanoda_$k.out; grep -E "Maximum resident|Elapsed" $O/nanoda_$k.err; grep -m3 -i "error\|panic" $O/nanoda_$k.err; done
for k in sorry ax; do echo "== con-leche $k"; con-leche --verified $O/plant_$k.ndjson > $O/conleche_$k.out 2>&1; echo "con-leche $k rc=$?"; tail -2 $O/conleche_$k.out; done
echo "== con-leche main"; /usr/bin/time -v con-leche --verified --jobs=4 $O/main.ndjson > $O/conleche_main.out 2> $O/conleche_main.err; echo "con-leche main rc=$?"; tail -2 $O/conleche_main.out; grep -E "Maximum resident|Elapsed" $O/conleche_main.err
echo "== exportaxioms main"; python3 -m labkit.exportaxioms $O/main.ndjson --sha256-file $O/main.sha256 --require-name MillsUncond.mills_exists\' --require-name MillsUncond.mills_exists_least --require-name MillsUncond.eventually_prime_between_cubes --require-name MillsUncond.eventually_prime_interval_two_thirds > $O/exportaxioms_main.out 2>&1; echo "exportaxioms main rc=$?"; tail -4 $O/exportaxioms_main.out
echo "== exportaxioms plant_ax (must FAIL)"; python3 -m labkit.exportaxioms $O/plant_ax.ndjson > $O/exportaxioms_ax.out 2>&1; echo "exportaxioms ax rc=$?"; tail -2 $O/exportaxioms_ax.out
echo "== ALL DONE"
