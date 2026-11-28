# hardy_omega_fc: Hardy's Ω(x^{1/4}) for the Dirichlet divisor problem, in formal-conjectures' wording

Target (rung D4): `DirichletDivisorProblem.divisor_error_hardy : ¬ (divisorError =o[atTop] fun x => x ^ ((1 : ℝ) / 4))`
from google-deepmind/formal-conjectures `FormalConjectures/Wikipedia/DirichletDivisorProblem.lean` (commit
`ea8e3e19`, `category research solved`, proof `sorry`). FC's definitions are copied verbatim in
`HardyOmegaFC/Divisor.lean` (Apache-2.0, The Formal Conjectures Authors) and checked by
`controls/hardy_omega_fc_fidelity.py`.

Status: **DONE.** `divisor_error_dirichlet` (Δ = O(√x), `HardyOmegaFC/DivisorDirichlet.lean`, `STATUS_D0.md`) and `divisor_error_hardy` are proved in FC's exact wording (`HardyOmegaFC/DivisorHardy.lean`), standard axioms, no hypothesis (rungs D1-D4, `STATUS_D1.md` … `STATUS_D4.md`). D1: the reduction
`divisor_error_hardy_of_lowerBound : LowerBoundD → ¬ (divisorError =o[atTop] fun x => x ^ ((1 : ℝ) / 4))`,
standard axioms, lean-batch PASS at `05d3b4cc` (`verdicts/`). D2: `HardyD2.norm_zeta_sq_div_sq_ge`
(`‖ζ(s)²/s‖² ≥ |t|^{−4σ}/(2K⁴)·‖ζ(1−s)‖⁴`, 0 ≤ σ ≤ 1/2, |t| ≥ 2) via a vendored vertical Stirling. D3: `HardyD3.fourth_moment_ge(_neg)` (`∫_T^{2T} ‖ζ(σ±it)‖⁴ ≥ T/16`,
5/8 ≤ σ ≤ 3/4, T ≥ 80⁴) from a first moment. D4: dyadic blocks give `HardyD4.lowerBoundD`, then D1 gives the target (Route (no Voronoi): if Δ = o(x^{1/4}) then G(s) = ∫_1^∞ Δ(x) x^{−s−1} dx = ζ(s)²/s − 1/(s−1)² − (2γ−1)/(s−1)
continues to Re s > 1/4 and Plancherel gives ε ∫ |G(1/4+ε+it)|² dt → 0; a lower bound ε ∫ |ζ(1/4+ε+it)²/s|² ≥ c
contradicts it.

## Circle track (FC `GaussCircleProblem.error_not_isLittleO`)

Rung C1 DONE (`STATUS_C1.md`): FC's `N`, `E` and `ℝ²` notation copied in `HardyOmegaFC/Circle.lean`;
`HardyC1.error_not_isLittleO_of_smoothedVoronoi : SmoothedVoronoiC → ¬E =o[atTop] (fun r => √r * √√r.log)`
(`HardyOmegaFC/CircleReduction.lean`, lattice sums in `CircleLattice.lean`). C2 Poisson (`CirclePoisson.lean`), C3 disc
transform (`DiscFourier.lean`), C4 `J₁` asymptotic (`DiscAsymp.lean`), C5 `HardyC5.smoothedVoronoiC`
(`CircleVoronoi.lean`, `STATUS_C5.md`). **C6 DONE:** `GaussCircleProblem.error_not_isLittleO` in FC's exact wording
(`HardyOmegaFC/CircleHardy.lean`), standard axioms, no hypothesis. Plan.
Fidelity: `python3 -I controls/hardy_omega_fc_fidelity.py FC --only circle` must PASS.

## Incumbents (comparative claim, per the contract)

| who | what | status |
|---|---|---|
| Hardy 1916 (Proc. LMS 15) | Δ(x) = Ω(x^{1/4}) (in fact with a (log x)^{1/4} factor) | the mathematics, on paper |
| Hafner 1981; Soundararajan 2003 | sharper Ω with log-log factors | on paper; not targeted |
| formal-conjectures `ea8e3e19` | the statement | `sorry` |
| FC PRs #2612, #3136 (closed) | "loophole" submissions | `sorryAx` present; not proofs |
| GitHub code search 2026-11-26 (PLAN.md §1) | a Lean proof of the statement | none found (a miss is not proof of absence) |
| FC main 2026-11-26 (STATUS_D4.md) | the statement | still `sorry` |
| this package | `divisor_error_hardy` | proved (D4), standard axioms |

## Checks

| check | command (from this directory) | must |
|---|---|---|
| build | `lake build` | succeed |
| axioms | `lake env lean AxiomAudit.lean` | real names: `propext, Classical.choice, Quot.sound` only; both `Plants.*` flagged |
| planted sorry | `lake env lean PlantedSorry.lean` | show `sorryAx` |
| planted wrong statements | `bash controls/plant_hardy_omega_fc.sh` | `RED AS PLANTED` (errors at exactly the line set in the script's `want`) |
| statement fidelity | `git clone https://github.com/google-deepmind/formal-conjectures FC && git -C FC checkout ea8e3e198ded6fc73efb7f5653b74b28ac4ae1a8 && python3 -I controls/hardy_omega_fc_fidelity.py FC --only divisor` | `PASS` (10 items EQUAL; the two theorems and their files' namespace/open lines read from DivisorHardy.lean and DivisorDirichlet.lean), and `--self-test` catches every planted mutation |
