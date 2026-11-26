# Second-kernel replay of mills_uncond: PASS (2026-11-26)

Package bytes: main 6433bf89 (unchanged at 74e04228 for every `MillsUncond/*.lean`, lakefile, manifest; compared with `cmp`).
Toolchain v4.35.0 bundled tools (not rebuilt by us): `leanexport` (lean4export 3.1.0), `nanoda_bin` 0.4.19, `con-leche`.

Export: `leanexport MillsUncond -- MillsUncond.eventually_prime_interval_two_thirds MillsUncond.eventually_prime_between_cubes
MillsUncond.mills_exists' MillsUncond.mills_exists_least`, i.e. the whole closure of the four theorems (Sidon incl. its
vendored RiemannGaussian, Mathlib, core). 570,020,516 bytes, sha256 in `main.sha256` (8e9bc77d...).

| Check | Main export | Plant: `sorry` (NanodaPlant.plantSorry) | Plant: new axiom (NanodaPlant.plantAxThm) |
|---|---|---|---|
| nanoda 0.4.19, permitted = 3 std axioms | `Checked 70210 declarations with no errors`, rc 0, 95 s | REJECTED rc 101: declaration not found in infer_const, sorryAx | REJECTED rc 101: ... NanodaPlant.plantAx |
| con-leche --verified | `accepted 68015 declarations`, rc 0, 45 s | REJECTED rc 2: use of the sorryAx axiom in value of NanodaPlant.plantSorry | REJECTED rc 2: non-standard axiom (NanodaPlant.plantAx) |
| axiom census by name components (`census.py`, same bytes: sha256 printed) | 70210 declarations; axioms exactly propext, Quot.sound, Classical.choice; the 4 theorems declared; PASS | FAIL: sorryAx | FAIL: NanodaPlant.plantAx |

Count trap (empty export passes nanoda with "Checked 0"): census and nanoda both count 70210 on the same bytes.
The census also fails on a missing required name (checked by hand: `--require Not.A.Name` -> FAIL).
con-leche counts 68015 (its own declaration accounting; it accepts, and rejects both plants).
Pretty-printed back by nanoda (`pp_main.txt`): `mills_exists'`, `mills_exists_least`, `Mills.IsMills`, `Mills.IsMinMills`,
`eventually_prime_between_cubes` match the Lean sources and formal-conjectures' definitions.

Why `census.py` and not `labkit.exportaxioms`: exportaxioms reads name records only from lines that START with
`{"str"` / `{"num"`; lean4export 3.1.0 writes `{"in":N,"str":...}`, so exportaxioms refuses the file loudly
("name id 4 undefined", rc 2). Not a silent pass, but labkit needs a fix for the 3.x format.

Reproduce: `bash run.sh` after `lake build MillsUncond NanodaPlant` in a checkout with `NanodaPlant.lean` added as a lib
(then fix the two nanoda runs: the pp file must exist first, `touch pp_*.txt`, and `/usr/bin/time` is absent on the build machine).
