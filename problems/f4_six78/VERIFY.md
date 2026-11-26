# VERIFY

One command, from `problems/f4_six78/` (Lean toolchain from `lean/lean-toolchain`, Mathlib via `lake exe cache get`):

```
cd lean && lake exe cache get && cd .. && python3 audit/audit.py      # must end "VERDICT: PASS"
python3 audit/audit.py --plant                                          # must end "VERDICT: FAIL"
```

`audit.py` refuses forbidden text, runs `lake build` (about 20 min on 4 cores), prints `#print axioms` for every
theorem in `lean/Six78/*.lean` plus planted declarations, compares the verdicts as sets, compiles five files that must
fail (`audit/controls/`), and prints the sha256 of every source it checked.

To regenerate the data and the per-graph modules from the graph6 files (byte-identical output expected):

```
python3 gen.py && python3 gen_h82.py && git diff --stat lean/Six78
```

Source data (sha256):

```
f626f75dc404b940c60187fb6808d8cac03935ee8883e206e70f96cf5e8898f1  data/f4_78_six.g6
0b4c5f7c1f3141a7e087a1ce314e84dd577a7b3cbf2a3898f6af8a1255191f74  data/plant_exoo_literal.g6
84b7da0b3ebee1a3f3065556d88e73916c681ad185721ca1ff9736a6f54f80f7  data/H82.g6
```

These equal the files in. The labkit lean-batch VERDICT for
the pushed commit is in.
