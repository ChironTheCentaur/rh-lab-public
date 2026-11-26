# nicolas_rh: Nicolas's criterion `RiemannHypothesis ↔ NicolasStatement`, in Lean

PIN (2026-11-05): **Lean v4.35.0 / Mathlib 56a00585**, Robin1984 from `problems/robin1984_v435` (Robin1984 acab1a3
and its PNT+ fork ported by script, PNT+ rebased onto upstream 127b50e3) instead of the git package on v4.33.1. No
NicolasRH source changed for the move; `LeanClassics/Gronwall.lean` and `Robin.lean` were re-copied from the ported
lean_classics, and `controls/vendor_check.sh` compares with the lean_classics in this checkout again. New lean-batch verdict in `verdicts/`. Version numbers
further down are from the original build.

Status (2026-10-23): **both directions proved**, `#print axioms` shows only `propext`, `Classical.choice`,
`Quot.sound`. `RiemannHypothesis` is Mathlib's (`Mathlib/NumberTheory/LSeries/RiemannZeta.lean`).

```
theorem NicolasRH.riemannHypothesis_iff_nicolasStatement : RiemannHypothesis ↔ NicolasStatement
theorem NicolasRH.nicolasStatement_of_riemannHypothesis (hRH : RiemannHypothesis) : NicolasStatement
theorem NicolasRH.Converse.not_nicolasStatement_of_not_riemannHypothesis (hNotRH : ¬ RiemannHypothesis) :
    ¬ NicolasStatement
theorem NicolasRH.Converse.frequently_not_nicolasIneq_of_not_riemannHypothesis (hNotRH : ¬ RiemannHypothesis) :
    ∃ᶠ k : ℕ in atTop, ¬ NicolasIneq k
```

The converse uses no power saving for `θ` (the old input (B) of `NicolasRH/Transfer.lean`, which is false when
the real parts of the zeros have supremum 1). It follows Nicolas 1983, end of §4: evaluate `log f` only at the
maxima of `y(x) = K(x) − x^{−b}`, where `θ(x) − x` is small (`NicolasRH/Converse.lean`, below).

`NicolasStatement` is `∀ k ≥ 1, e^γ log log N_k < N_k / φ(N_k)`, `N_k = p_1 ⋯ p_k`: Nicolas, *Petites valeurs
de la fonction d'Euler*, J. Number Theory 17 (1983) 375–388, Théorème 2 (credit source as for
`LeanClassics/Nicolas.lean`: arXiv:1012.3613, Choie–Planat–Solé).

## Why a separate package

The analytic input is Robin 1984's Lemma 2 (the weighted explicit formula under RH, with the zero sum
`β = γ + 2 − log 4π`), which kimihiro64/Robin1984 has formalized on Lean v4.33.1. `problems/lean_classics` is on
v4.33.0-rc2 with zeta23, so it cannot import Robin1984. This package pins Robin1984 at `acab1a3` (which brings
its own pins: Mathlib v4.33.1 `0df444a3`, the PNT+ fork kimihiro64/PrimeNumberTheoremAnd `f8f58c74`, leancert
`621a43d7`; `lake-manifest.json` matches Robin1984's own manifest entry for entry).

`NicolasRH/Statement.lean` copies `primorialK`, `NicolasIneq`, `NicolasStatement`, `nicolasFunction` **verbatim**
from `LeanClassics/Nicolas.lean` (61ccf0b4, lines 36–50), with the proof of `nicolasStatement_iff`, so the
statement proved here is the same text as the one stated on's branch.

## Files

| file | main statements | depends on |
|---|---|---|
| `NicolasRH/Statement.lean` | the four definitions above; `nicolasIneq_iff`, `nicolasStatement_iff` (`NicolasStatement ↔ ∀ x ≥ 2, f(x) < 1`) | Mathlib |
| `NicolasRH/Analytic.lean` | `nicolasLogMertensOscillation_neg`: **RH ⇒ `log f(x) < 0` for every `x ≥ e⁷`**; `robinZeroKernel_half_one_lower` (the `√t` kernel is `≥ 2x^{−1/2}/log x − 2x^{−1/2}/log² x`); `key_ineq` (the closing numeric inequality); `log_le_sqrt` (`log x ≤ (7/32)√x` for `x ≥ e⁷`) | Robin1984: `nicolasLogMertensOscillation_le_K_add_four_div`, `robin_theta_tail_eq_psi_sub_prime_power`, `robinPsiWeightedErrorIntegral_bounds_all` (RH), `three_root_integrals_le_robinPrimePowerWeightedTail`, `integral_psi_root_mul_robinRealWeight_bounds` (RH), `robin_zero_constant_le_one_twentieth`, `robin_log_two_pi_upper`; PNT+ `hγ_lo` |
| `NicolasRH/Finite.lean` | `finite_check`: for `3 ≤ m ≤ 1096`, `e^γ log log m# < m#/φ(m#)`, by `run_ok : run 1094 2 2 1 = true` (`decide +kernel`, about 50 s) and `run_sound`/`cond_sound` | Robin1984 `RobinPrimeTrial` (trial division, proved `↔ Nat.Prime` below 100000); PNT+ `hγ_hi` (for `e^γ < 1.78115`) |
| `NicolasRH/OmegaPlus.lean` | input (A): `frequently_rpow_le_nicolasJ_of_zero` (`ζ(ρ) = 0`, `Re ρ > 1/2`, `1 − Re ρ < b ≤ 1/2` ⇒ `J(x) ≥ x^{−b}` i.o., Landau's argument for the sign Robin1984 does not do), `mertensError_eq` (`D = −K − S`), `primePowerTail_le` (`J − K ≤ 8x^{−1/2}`), `frequently_mertensError_le_of_zero` (`D(x) ≤ −½x^{−b}` i.o.), `exists_frequently_mertensError_le_of_not_riemannHypothesis` | Robin1984 `NicolasLandau/*` (Mellin continuation of `J`, rightmost-ray blow-up, Landau principle), `NicolasOscillation` |
| `NicolasRH/Transfer.lean` | `LeanClassics/NicolasOmega.lean`'s transfer, copied; `frequently_not_nicolasIneq_of_zero`, `not_nicolasStatement_of_zero` (¬RH half modulo (B)) | `OmegaPlus`, `Statement` |
| `NicolasRH/Converse.lean` | `nicolasK_sub` (`K(a) − K(c) = ∫_a^c (θ − t) w`), `continuousOn_turning` (`y = K − x^{−b}` continuous), `theta_sub_le` (`θ(x) − θ(y) ≤ log x` for `y ≤ x ≤ y + 1`), `abs_thetaError_le_of_max` (**if `y(x ± h) ≤ y(x)`, `0 < h ≤ 1`, then `\|θ(x) − x\| ≤ 2 log x + 4b x^{1−b} log x`**), `exists_turning_point` (beyond every `X`, an interior maximum of `y` on `[X₁, Z]` with `y > 0`), `frequently_one_lt_nicolasFunction_of_zero` (`ζ(ρ) = 0`, `Re ρ > 1/2` ⇒ `f(x) > 1` i.o.), `not_nicolasStatement_of_not_riemannHypothesis`, `riemannHypothesis_iff_nicolasStatement` | `Transfer` (lower bound `log f ≥ −D − 10(θ/x − 1)²`), `OmegaPlus` (`J ≥ x^{−b'}` i.o., `D ≤ −K + 4/x`, `J − K ≤ 8x^{−1/2}`), Robin1984 `exists_nicolasJ_omegaMinus_of_riemannZeta_zero_re_gt_half`, `nicolasK_le_J`, `nicolasThetaTail_integrableOn_Ioi_two`, `Main` |
| `NicolasRH/Main.lean` | `nicolasStatement_of_riemannHypothesis`; `nicolasFunction_eq_robin` (our `f` is Robin1984's) | the three above |
| `NicolasRH/SolePlanat.lean` | **Solé–Planat criterion** (Solé–Planat 2011, Theorem 2): `riemannHypothesis_iff_solePlanatStatement : RiemannHypothesis ↔ ∀ k ≥ 3, e^γ/ζ(2) < Ψ(N_k)/(N_k log log N_k)` (`Ψ(n) = n ∏_{p∣n}(1 + 1/p)`, `ζ(2) = π²/6` by `zeta_two_eq`); `smoothSum_lt`, `zeta_two_sub_smoothSum_le` (`∏_{p<N}(1 − 1/p²)⁻¹ < ζ(2) ≤ ∏_{p<N}(1 − 1/p²)⁻¹ + 2/N`); `frequently_rpow_div_four_lt_log_nicolasFunction_of_zero` (Converse's `f(x) > 1` i.o. with the margin `log f(x) > x^{−b}/4` kept) | `Converse` (`riemannHypothesis_iff_nicolasStatement`, `exists_turning_point`, `abs_thetaError_le_of_max`), `Transfer`, Mathlib's finite Euler product over smooth numbers and `hasSum_zeta_two` |

### The argument

`log f(x) ≤ K(x) + 4/x` and `K = J − T` (Robin1984). Under RH, `J(x) ≤ β x^{−1/2}/log x · (1 + 1/log x + 4/log² x)`
and `T(x) ≥ ∫_x^∞ ψ(√t) w(t) dt ≥ 2x^{−1/2}/log x − (lower order)`. With `u = x^{−1/2}`, `v = 1/log x`, the sum
of every error term is at most `(7/8 + 0.061 + 2/7 + 0.120 + 0.0575) uv ≈ 1.40 uv` against the main term `2uv`
once `x ≥ e⁷` (`log x ≤ (7/32)√x` there, from Mathlib's `log_div_self_rpow_antitoneOn`). Below `e⁷`,
`f(x) = f(⌊x⌋)` and `⌊x⌋ ≤ 1096` is covered by the certificate.

Certificate for one `m` (`N = m#`, `F = φ(m#)`): `A = ⌊10⁸N/(178115F)⌋`, `M = ⌊(1 + A/1024000)^{1024}⌋`; check
`N·1000^M < 2718^M`. Soundness: `log N < M ≤ exp(A/1000)` and `A/1000 · 1.78115 ≤ N/F`, `e^γ < 1.78115`.
Tightest case is near `m = 1093`: `log N ≈ 1060.6` against `M = 1107` (computed by `run`'s own arithmetic in a
Python re-run, not a Lean output).

### The converse argument (`Converse.lean`)

Take a zero `ρ` with `Re ρ > 1/2`, `r = 1 − Re ρ`, and `r < b' < b < 1/2`. `y(x) = K(x) − x^{−b}`.

1. `y < 0` arbitrarily far out: Robin1984's `J = Ω₋(x^{−b''})` and `K ≤ J`.
2. `y > 0` arbitrarily far out: `J(x) ≥ x^{−b'}` i.o. (`OmegaPlus`, input (A)) and `J − K ≤ 8x^{−1/2}`.
3. Pick `X₁ < x₁ < Z` beyond `X` with `y(X₁) < 0 < y(x₁)`, `y(Z) < 0`. `y` is continuous on `[X₁, Z]`
   (`K` is a primitive of an integrable function), so it has a maximum `x*`, which is interior because it is `≥ y(x₁) > 0`.
4. With `h = min(1, x* − X₁, Z − x*)`: on `[x* − h, x*]` and `[x*, x* + h]` `θ` moves by at most `log x*`
   (one integer), so `θ − t` is within `2 log x*` of `θ(x*) − x*`. If `θ(x*) − x* < −2 log x*`, then
   `K(x*) − K(x* + h) = ∫ (θ − t) w < 0`, against `y(x* + h) ≤ y(x*)`. If `θ(x*) − x* − 2 log x* = m > 0`, then
   `m w(x*) h ≤ K(x* − h) − K(x*) ≤ (x* − h)^{−b} − x*^{−b} ≤ 4bh x*^{−b}/x*` (Bernoulli), and
   `w(x) ≥ 1/(x² log x)` gives `m ≤ 4b x*^{1−b} log x*`.
5. So `|θ(x*)/x* − 1| ≤ 4 x*^{−b} log x*`, and `log f(x*) ≥ K(x*) − 4/x* − 10(θ/x − 1)² > x*^{−b}(1 − 1/2 − 1/4) > 0`
   once `4/x ≤ x^{−b}/2` and `x^{−b} log² x ≤ 1/640`.

Nicolas's own step 3 (one zero of `y′` per prime gap, and `S = Ω±` from Ingham to make the sequence infinite)
is not needed in this form: the maximum on `[X₁, Z]` exists beyond every `X`.

## Checks

| check | result | record |
|---|---|---|
| labkit `lean-batch` at 1bfa6a5: build, `#print axioms` over all 33 theorems/lemmas (`AxiomAudit.lean`, generated by `controls/gen_audit.py`) with planted `Plants.plant_sorry`/`Plants.plant_axiom`, plant audit (`PlantedSorry.lean`), leanchecker kernel replay of the 4 modules plus `LabkitKernelPlant`, source scan | **PASS**: 33 names on propext, Classical.choice, Quot.sound only; 5 of 5 replay items as expected; 4 planted controls red; 19 self-plants caught | `verdicts/VERDICT_lean-batch_1bfa6a5.txt` |
| labkit `lean-batch` at 9a408dc (OmegaPlus + Transfer added): build, `#print axioms` over 81 names with the two planted declarations, plant audit, leanchecker replay of 6 modules plus `LabkitKernelPlant`, source scan, `controls/plant_omega.sh` and `controls/plant.sh` as steps | **PASS**: 81 names on the three standard axioms; 7 of 7 replay items as expected; 4 planted controls red; 25 self-plants caught. Same narrowing of the build-log sorry rule as at 1bfa6a5 (`verdicts/check_9a408dc_original.json` is mkjob's original; dependency sorries in `verdicts/deps_sorry_9a408dc.txt`) | `verdicts/VERDICT_lean-batch_9a408dc.txt` |
| labkit `lean-batch` at b089e63 (Converse added): build, `#print axioms` over 102 names with the two planted declarations, plant audit, leanchecker replay of 7 modules plus `LabkitKernelPlant`, source scan, `controls/plant_omega.sh`, `controls/plant.sh`, `controls/plant_converse.sh` as steps | **PASS**: 102 names on the three standard axioms; 8 of 8 replay items as expected; 4 planted controls red; 28 self-plants caught. Same narrowing of the build-log sorry rule (`verdicts/check_b089e63_original.json` is mkjob's original; the 15 dependency sorries, none in this package, are in `verdicts/deps_sorry_b089e63.txt`) | `verdicts/VERDICT_lean-batch_b089e63.txt` |
| labkit `lean-batch` at 4bc201b (Extraordinary + vendored LeanClassics added): build, `#print axioms` over 106 names with the two planted declarations, plant audit, leanchecker replay of 8 modules plus `LabkitKernelPlant`, source scan, `controls/plant_omega.sh`, `controls/plant.sh`, `controls/plant_converse.sh`, `controls/plant_extraordinary.sh`, `controls/vendor_check.sh` as steps | **PASS** (17 checks, 4 planted controls red, 24 self-plants caught). Same narrowing of the build-log sorry rule, widened to cover the vendored `LeanClassics/` files too; `verdicts/check_4bc201b_original.json` is mkjob's original and `verdicts/VERDICT_lean-batch_4bc201b_original_FAIL.txt` its verdict; the same 15 dependency sorries are in `verdicts/deps_sorry_4bc201b.txt` | `verdicts/VERDICT_lean-batch_4bc201b.txt` |
| labkit `lean-batch` at 75b93fa (SolePlanat added): build, `#print axioms` over 126 names with the two planted declarations, plant audit, leanchecker replay of 9 modules plus `LabkitKernelPlant`, source scan, the five `controls/plant_*.sh` (new: `plant_soleplanat.sh`, lines {9, 12, 14, 16, 18} of `controls/SolePlanatPlant.lean`) and `controls/vendor_check.sh` as steps | **PASS** (18 checks, 4 planted controls red, 25 self-plants caught). mkjob's original spec and check (without the package's plant steps and with the unnarrowed sorry rule) are kept as `verdicts/*_75b93fa_original.json`; the build-log rule is the package's narrowed one, as at 4bc201b; the same 15 dependency sorries are in `verdicts/deps_sorry_75b93fa.txt` | `verdicts/VERDICT_lean-batch_75b93fa.txt` |
| `controls/plant_converse.sh` → `controls/ConversePlant.lean` must fail at exactly lines {7, 13, 19, 23, 26, 27}: `θ` across a gap of 2 (false at `θ(3) − θ(1)`), the turning-point bound without `2 log x`, the same with `h ≤ 2`, the ¬RH half from a zero with `Re ρ ≥ 1/2`, and the criterion with `¬NicolasStatement` (both directions fail) | RED AS PLANTED (set compared); reports CONTROL BROKEN when claim 1 is restored to the true gap-1 statement | `controls/plant_converse.out` |
| `controls/plant_omega.sh` → `controls/OmegaPlusPlant.lean` must fail at exactly lines {6, 9, 13, 17}: `J − K ≤ 8x^{−1}`, `D ≤ −K + 4/x − 1`, input (A) at `b = 1 − Re ρ`, the ¬RH half with `2a = 1 − Re ρ` | RED AS PLANTED (set compared) | `controls/plant_omega.out` |
| `controls/plant.sh` → `controls/NicolasRHPlant.lean` must fail at exactly lines {9, 13, 24}: the walk from a wrong start `φ(2) = 2` (kernel evaluates `false`), one certificate at `N/φ(N) = 1`, `N = 2310` where the inequality is false (kernel `false`), and `key_ineq` with the cut-off weakened to `log x ≤ √x/2` (false at `v = 1/7`, `u = 1/14`) | RED AS PLANTED (3 of 3, set compared); the script itself reports CONTROL BROKEN when line 9 is restored to the true start `φ(2) = 1` | `controls/plant.out` |

**Deviation from the generated manifest, stated.** The first verdict from mkjob's own `check.json` was **FAIL**
(`verdicts/VERDICT_lean-batch_1bfa6a5_original_FAIL.txt`): the build log contains 15 "declaration uses `sorry`"
warnings, all of them in **dependencies** built from source (PNT+ fork: `ZetaSummary`, `Wiener`, `RosserSchoenfeldPrime`,
`RosserSchoenfeldZeta`; LeanCert `Li2`), listed in `verdicts/deps_sorry_1bfa6a5.txt`. None is in this package. The
build-log rule was narrowed to this package's own files (`verdicts/check_1bfa6a5.json`; the original is
`check_1bfa6a5_original.json`). Its self-plant (a `NicolasRH/Main.lean` sorry line) is CAUGHT. The verdict was
re-judged from the same run with the spec hash unchanged. The axiom audit is the check that those dependency sorries
do not reach the results: all 33 names show only the three standard axioms.

## Incumbents (2026-10-22)

| statement | Mathlib v4.33.1 | PNT+ (fork f8f58c7) | kimihiro64/Robin1984 acab1a3 | `LeanClassics/Nicolas.lean` ( branch) | this package |
|---|---|---|---|---|---|
| Nicolas's function `f` | none | none | `nicolasFunction` (same `f`) | `nicolasFunction` | copied from LeanClassics, proved equal to Robin1984's |
| `NicolasStatement ↔ ∀ x ≥ 2, f(x) < 1` | none | none | none found | `nicolasStatement_iff` | copied, with proof |
| RH ⇒ `f(x) < 1` for all `x ≥ 2` (Nicolas Thm 2) | none | none | none found: its RH bounds are used for Robin's inequality (upper bounds on `∏(1 − 1/p)⁻¹`); its Nicolas file proves the Ω₋ oscillation only | not proved | **here** |
| `NicolasStatement` ⇒ RH, and RH ↔ `NicolasStatement` (Nicolas Thm 2 converse, Thm 3(c)) | none | none (`totient` appears only in Erdős 392, Wiener, Consequences, Iwaniec–Kowalski Ch. 1 files, none about `N_k/φ(N_k)`) | none found: no `totient` anywhere in its tree; it proves the Ω₋ of `J`, used here | not proved | **here** (`riemannHypothesis_iff_nicolasStatement`) |
| RH ⇒ Robin's inequality (`n > 5040`) | none | none | proved | not proved | not touched |

Searches of 2026-10-23: `grep -rln totient` over the pinned Robin1984 and PNT+ trees. Earlier prior-art searches for the criterion itself are those of `problems/lean_classics/NICOLAS.md` (Mathlib, PNT+,
Robin1984, Vilin97/lean-pool, GitHub code search), not repeated here. BLIND: open PRs, Zulip, other repositories.

## Build

```
cd problems/nicolas_rh
lake exe cache get        # Mathlib v4.33.1 cache
lake build NicolasRH      # builds the needed part of PNT+ fork and Robin1984 from source (~25 min on 4 cores)
lake env lean AxiomAudit.lean
bash controls/plant.sh
```
