# robin_finite: Robin's inequality, unconditionally, for 5040 < n with log n < 10^6 (Lean)

PIN (2026-11-05): **Lean v4.35.0 / Mathlib 56a00585**, Robin1984 from `problems/robin1984_v435` (Robin1984 acab1a3
and its PNT+ fork ported by script, PNT+ rebased onto upstream 127b50e3) instead of the git package on v4.33.1. No
source file of this package changed for the move. New lean-batch verdict in `verdicts/`. Version numbers
further down are from the original build.

STATUS: PROVED (2026-10-23). lean-batch **PASS** at `51c55ecb` (`verdicts/VERDICT_lean-batch_51c55ec.txt`): build,
73 audited names on `propext`, `Classical.choice`, `Quot.sound` only, per-module `leanchecker` replay 65 of 65,
regen byte-identical, all planted controls red as planted. No `sorry`, no new axiom, no RH hypothesis.

## Statement

```
theorem RobinFinite.robin_of_log_lt {n : Nat} (hn : 5040 < n) (hlog : Real.log (n : Real) < 1000000) :
    ((ArithmeticFunction.sigma 1 n : Nat) : Real) <
      Real.exp Real.eulerMascheroniConstant * (n : Real) * Real.log (Real.log (n : Real))
```

Mathlib's `σ₁`, `Real.eulerMascheroniConstant`, `Real.log`; no hypothesis beyond the two shown (no RH).
`log n < 10^6` is `n < e^{1000000} ≈ 10^{434294.48}`.

## Incumbents (the comparative table the contract requires)

| source | range of n > 5040 where Robin's inequality is certified | kind of certificate |
|---|---|---|
| kimihiro64/Robin1984 `acab1a3`, `Robin1984.nativeRobinInequality_finite_log` | log n < 74500 (n < 10^{32355}) | Lean, kernel-checked |
| **this package** | **log n < 1000000 (n < 10^{434294})** | **Lean, kernel-checked** |
| K. Briggs, *Abundant numbers and the Riemann hypothesis*, Experiment. Math. 15(2) (2006) 251–256 | n ≤ 10^{10^{10}} | computation over colossally abundant numbers, not formal |
| T. Morrill, D. Platt, *Robin's inequality for 25-free integers*, arXiv:1809.10813v4 (2020), Theorem 13 | n ≤ 10^{10^{13.11485}} | computation, not formal |

So this extends the **Lean-certified** range by a factor of about 13.4 in log n; it is far below the published
computational ranges and settles nothing open. Robin1984 does not need a larger finite range (above log n = 74500
it uses RH), so the unconditional range there is exactly what its certificate covers.

(Briggs and Morrill–Platt ranges read from arXiv:1809.10813v4, which states both; Zimov arXiv:2510.23889 cites the
latter as 10^{10^{13.099}}, an earlier version's figure.)

## Method

Robin1984's own row format (`RobinFiniteRow`) and soundness theorem (`RobinFiniteRowChecks.sound`): a row is an
interval `[lo, hi]` of `log n`, a tangent slope `λ`, the colossally-abundant box (prime powers `p^j` with
`p ≤ cuts[j-1]`) and exact rational bounds; `decide +kernel` checks it. This package only supplies new rows and the
prime products they need:

* 26 rows chaining `log n` from 74500 to about 1052182 (`scripts/gen.py`: float search proposes each row, an exact
  `Fraction` mirror of every Lean check accepts it, Lean decides).
* Prime products above 70850, where Robin1984's trial-division blocks stop (they are capped at 100000): blocks
  checked by one gcd per integer against `K!`, `K = 1008` (`RobinFinite/FastCore.lean`,
  `prime_iff_gcd_factorial`: for `K < n < (K+1)^2`, `n` is prime iff `gcd n K! = 1`).

## Files

| file | content |
|---|---|
| `RobinFinite/FastCore.lean` | `prime_iff_gcd_factorial`, `fastProd`, `fastProd_eq`, `FastBlockChecks` |
| `RobinFinite/BigG.lean` | `bigK`, `bigG`, `bigG_eq : bigG = bigK!` |
| `RobinFinite/Blocks/ChunkNNN.lean` | 8 blocks each, one `decide +kernel` per chunk (the split pieces) |
| `RobinFinite/Blocks/All.lean` | `allBlocks`, `allBlocks_checks` (glue) |
| `RobinFinite/Fast.lean` | `productChecks_of_fast`: Robin1984's 105 blocks below 70850 + ours |
| `RobinFinite/Rows/RowNNN.lean` | one row each |
| `RobinFinite/Rows/All.lean` | cover from 74500, `nativeRobin_of_log_lt_newRows` (glue with Robin1984's finite range) |
| `RobinFinite/Generated.lean` | the headline in Mathlib's terms |
| `scripts/gen.py`, `scripts/emit.py` | generator, Lean writer |
| `scripts/plants.py`, `controls/plant.sh` | planted controls, below |
| `AxiomAudit.lean`, `PlantedSorry.lean` | axiom audit with planted sorry/axiom |

## Planted controls

| control | what is planted | must |
|---|---|---|
| `controls/plant.sh` (`CertPlant.lean`, from `scripts/plants.py`) | P1 block numerator +1; P2 a block above `(K+1)^2` whose gcd-product counts the composite `1009^2`; P3 first row with `lo` lowered to 60000; P4 last row with `hi` raised 5%; P5 first row with `λ` raised 1%; P6 first row with `gainUpper` lowered by 1e-9; P7 the cover with the middle row dropped; P8 the best honest tangent row through `log 5040`, where Robin's inequality fails (5040 is the last exception; best miss 5.59e-3 in log) | each `¬ check(plant)` proved by `decide +kernel`, i.e. the kernel evaluates the certificate's own check to false; the Python mirror rejects all eight too |
| `controls/plant_plantsh.sh` | P5 replaced by the real row's slope | `plant.sh` must report CONTROL BROKEN |
| `scripts/regen_check.sh` | none: regenerates every generated file from scratch | byte-identical to the committed files |
| `controls/plant_regen.sh` | one digit of row 10's slope changed in a copy | `regen_check.sh` must fail naming `Row010.lean` |
| `AxiomAudit.lean` | `Plants.plant_sorry`, `Plants.plant_axiom` | flagged; every real name on `propext`, `Classical.choice`, `Quot.sound` only |
| `PlantedSorry.lean` | a `sorry` proof of Robin for all n | must fail the audit |

Stating the plants positively and expecting `decide` errors does not work: for the `Rat`-valued checks the elaborator
reports "reduction got stuck", indistinguishable from a check that cannot evaluate (seen in the first run).

## Engineering notes

* Mathlib's kernel `Nat.Prime` instance (trial division by every `m < p`) on the second-layer cut (~1400) took
  13.6 GB and was killed for row 19. `wilsonAux` tests `i` by `gcd i (i-1)! = 1` with the factorial carried
  along (`wilsonBox_eq`); the heaviest row is then 8.7 s and 3.4 GB.
* Rows are built one at a time (`scripts/build_seq.sh`).
* The row format's endpoint check uses `γ ≥ 0.57721`; the peak margin at the colossally abundant tangent is about
  `0.07/√(log n)`, so this format stops working near log n ≈ 3·10^7. log n < 10^7 would need 71 rows and ~22 MB of
  block literals.

## Reproduce

```
cd problems/robin_finite
python3 scripts/gen.py 1000000 /tmp/rf && python3 scripts/emit.py /tmp/rf/plan.pkl . --bound 1000000
python3 scripts/plants.py /tmp/rf/plan.pkl .
lake exe cache get && lake build RobinFinite && lake env lean AxiomAudit.lean && bash controls/plant.sh
```
