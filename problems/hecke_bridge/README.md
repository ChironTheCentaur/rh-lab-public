# hecke_bridge: OpenAI's Hecke `LFunction` is the Hecke L-series

Closes caveat (1) of the R26-R30 fidelity review (`rh-map-checks/pipeline/rounds/R26-R30-review/HECKE_FIDELITY.md`):
the identification of OpenAI's theta-Mellin `LFunction χ s` (openai/math `fd4aeeb2`,
`lean/ComparatorChallenges/HeckeSevenEighths.lean`) with the Hecke L-series of ℚ(√−3) was a by-hand derivation.
It is now a Lean theorem.

Lake package on **OpenAI's Mathlib pin** `d13f23b723b8a846827a245b89c10fc7d3f11612` (Lean v4.34.1), not lean_classics'
51e6992e: OpenAI's file uses `Asymptotics.IsBigO.fun_sum`, which 51e6992e does not have. OpenAI applies no patch to
Mathlib (`problems/qrh1/patch_files.tsv` lists patches to other packages only).

| file | role |
|---|---|
| `vendor/HeckeSevenEighths.lean` | OpenAI's file, verbatim (sha256 `cb5e404f…cfc2`, as in HECKE_FIDELITY.md); not built |
| `HeckeBridge/Defs.lean` | the same bytes minus the sorry'd theorem stanza (lines 237-240) |
| `scripts/hecke_defs_check.py` | PASS iff vendor hashes to `cb5e404f…` and Defs = vendor minus that stanza, byte for byte |
| `HeckeBridge/Bridge.lean` | the bridge |
| `controls/` | planted controls (below) |

## Theorems (namespace `HeckeBridge`, all `[propext, Classical.choice, Quot.sound]`)

| name | statement |
|---|---|
| `hasSum_LFunction_int` | `1 < s.re → HasSum (fun z : ℤ × ℤ => (if z = 0 then 0 else elementCoeff χ (coordinateElement z.1 z.2) * ((z.1^2 − z.1*z.2 + z.2^2 : ℤ) : ℂ) ^ (−s)) / 6) (LFunction χ s)` |
| `hasSum_LFunction` | for every `φ : K →+* ℂ`: `1 < s.re → HasSum (fun z : O => (if z = 0 then 0 else elementCoeff χ z * ((‖φ z‖^2 : ℝ) : ℂ) ^ (−s)) / 6) (LFunction χ s)`, i.e. `LFunction χ s = (1/6) Σ_{z≠0} χ(z) |z|^(−2s)` |
| `LFunction_eq_tsum` | the same as a `tsum` equation |
| `differentiableAt_LFunction` | `s ≠ 0 → s ≠ 1 → DifferentiableAt ℂ (LFunction χ) s` |
| `eqOn_LFunction_of_differentiableOn` | any `G` differentiable on `ℂ ∖ {0,1}` whose value is the series on `Re s > 1` equals `LFunction χ` on `ℂ ∖ {0,1}` |
| `continuation_ne_zero_of_oai` | from OpenAI's statement `H` (verbatim, as a hypothesis): such a `G` has no zero in `Re s > 7/8`, `s ≠ 1` |
| `hasSum_continuedLattice` | `1 < s.re → HasSum (fun z => coeffA χ z / (normForm z : ℂ) ^ s) (continuedLattice χ s)` |

Proof route: each grid term `(a, b, e)` is a product of two rescaled Hurwitz even kernels, a sum over `(m, n) ∈ ℤ²`
(`hasSum_int_evenKernel`); `(a, b, e, m, n) ↦ (a + N(m+n), b + N(2n+e))` is a bijection onto ℤ² (`toXY_bijective`)
under which the exponent becomes `−πx(X² − XY + Y²)` and the weight becomes `χ(X + Yω)` (period `N ∈ 𝔪`); the
constant term `f₀` is the `(0,0,0)` weight; Mathlib's `hasSum_mellin` + `WeakFEPair.hasMellin` (k = 1) give the
Dirichlet series, summable by `EisensteinSeries.summable_one_div_norm_rpow`. `{1, ω}` is a ℤ-basis of `O`
(`integralPowerBasis`, φ(3) = 2) and `|φ(X + Yω)|² = X² − XY + Y²` from `φ(ω)² + φ(ω) + 1 = 0`.

## Not covered
* The sum is over nonzero **elements** of O, weighted 1/6. Passing to the sum over nonzero **ideals**
  Σ η(𝔞) N𝔞^(−s) still uses class number 1 and |O^×| = 6 (by hand; standard).
* Nothing here re-checks OpenAI's proof of `LFunction_ne_zero_of_seven_eighths_lt_re`; that is QRH1's audit.

## Checks
`lake build`; `lake env lean AxiomAudit.lean`; `PlantedSorry.lean` (must show `sorryAx`);
`bash controls/plant_hecke_bridge.sh` (8 false near-miss statements must fail at exactly lines {7 9 11 13 16 18 21 23},
2 retyped true ones must pass); `bash controls/plant_defs_mutation.sh` (Bridge on pristine Defs compiles; on Defs
mutated at the yShift scale, the 1/6, or the xShift residue it fails; the byte-binding checker rejects a mutated Defs).
