# speiser: RH ⇒ ζ′ has no zeros in 0 < Re s < 1/2 (Speiser's criterion, forward direction)

**Pin (2026-11-05): Lean v4.35.0, PNT+ 127b50e3, Mathlib 56a00585** (`labkit.pinbump --via PrimeNumberTheoremAnd`, ref `problems/pntplus_upstream`). `SpeiserLean/` is now SPL1 plus the scripted port in `port_v435/` (`fix_v435.py`, 5 counted rules; `verify_port.sh` rebuilds it byte for byte and fails on a planted byte): one proof edit in the vendored Arda file, and PNT+'s `IEANTN/HadamardLogDerivative.lean` (not built by PNT+ itself, broken at 127b50e3) vendored as `SpeiserLean.Vendor.PNTHadamardLogDerivative` with two proof edits. No statement changed. lean-batch PASS at f39f7f56 (`verdicts/VERDICT_lean-batch_f39f7f56.txt`, 23 modules via `ReplayCensus.lean`, exact replay). Version numbers further down are from the original build.

Status (2026-10-24): **forward direction proved** (RH ⇒ Speiser's condition); the converse is proved **modulo clear
heights** (below). The full converse is not proved here.

## Horizontal monotonicity of |ζ| ⇔ RH (2026-10-25, `Speiser/Horizontal.lean`)

Matiyasevich–Saidak–Zvengrowski (arXiv:1205.2773, Acta Arith. 166 (2014), DOI 10.4064/aa166-2-4; abstract read
2026-10-25, body not read): for `|t| ≥ 8`, `|ζ(σ + it)|` strictly decreases on `σ < 0`, and extending this to
`σ < 1/2` is equivalent to RH. Proved here, both directions, three standard axioms:

```lean
theorem Speiser.Horizontal.strictAntiOn_norm_zeta_nonpos {t : ℝ} (ht : 8 ≤ |t|) :
    StrictAntiOn (fun σ : ℝ => ‖riemannZeta ((σ : ℂ) + t * I)‖) (Set.Iic 0)
theorem Speiser.Horizontal.riemannHypothesis_iff_strictAntiOn_norm_zeta :
    RiemannHypothesis ↔ ∀ t : ℝ, 8 ≤ |t| →
      StrictAntiOn (fun σ : ℝ => ‖riemannZeta ((σ : ℂ) + t * I)‖) (Set.Iio (1 / 2))
theorem Speiser.Horizontal.riemannHypothesis_iff_strictAntiOn_norm_zeta_strip :
    RiemannHypothesis ↔ ∀ t : ℝ, 8 ≤ |t| →
      StrictAntiOn (fun σ : ℝ => ‖riemannZeta ((σ : ℂ) + t * I)‖) (Set.Ioo 0 (1 / 2))
```

Route: `ζ'/ζ = ξ'/ξ − G` off the real axis (`logDeriv_riemannZeta_eq'`); left of the line `Re ξ'/ξ ≤ 0` by the
package's pair lemma (`re_L_nonpos`: its disc condition holds for every zero when `σ ≤ 0`, and for every zero under
RH); `Re G > 0` for `0 < σ ≤ 1/2` is `Line.re_gammaFactor_pos'`. **New for `σ ≤ 0`**: Euler's reflection gives
`G(s) = G(−s) + 1/(s−1) + 1/(s+1) + 1/s − (π/2) cot(π(s/2+1))` (`Gf_reflect`), `G(−s)` is within `epsG` of `Aval`
(`abs_re_Gf_sub_Aval_le`, `Re(−s) ≥ 0`), `|Re cot w| ≤ 1/(2 (Im w)²)`, and the remaining elementary bound
`H(a, t²)` (`a = −σ`) increases in `t²`, so it suffices at `t² = 64`: `K(a) ≥ 1/20` on `[0, 200]` by a LeanCert
bisection closed by `decide +kernel` (`kcheck`, depth 14) and by hand for `a ≥ 200`. Sampled minimum of `K`: about
`0.077` at `a ≈ 2.24` (float sampling, not a checked figure). Then `d/dσ |ζ|² = 2|ζ|² Re ζ'/ζ < 0`. Converse: a zero
off the line reflects (`ρ ↦ 1 − conj ρ`) to one with `0 < β < 1/2`, `|γ| > 12` (`LowZeros.twelve_lt_abs_im`), where
`|ζ| = 0` cannot strictly decrease to the right.

Controls `controls/HorizontalPlant.lean` (must go red, 5 of 5): certificate threshold raised to `1/10`, certificate
depth cut to 3, height lowered to `|t| ≥ 4` (at `t² = 16`, `K` dips to about `−0.34`), the unconditional statement
pushed to `σ < 1/2`, the converse from the right half `1/2 < σ < 1`. `HorizontalPlantTrue.lean` must compile.

The `η` version, the double inequality and the closed half-line `σ ≤ 1/2` for `ζ` are in `Speiser/Eta.lean` (next
section); the `ξ` version (Sondow–Dumitrescu, every `t`) is `problems/lean_classics/LeanClassics/XiMonotoneFull.lean`.

## Horizontal monotonicity of |η| ⇔ RH (2026-10-25, `Speiser/Eta.lean`)

MSZ Theorems 1.3 and 1.4 for the Dirichlet eta function, `dirichletEta s := (1 − 2^{1−s}) ζ(s)`
(`hasSum_dirichletEta`: it is `∑ (−1)^n/(n+1)^s` for `Re s > 1`). Both directions, three standard axioms:

```lean
theorem Speiser.Eta.re_logDeriv_chain {s : ℂ} (hσ : s.re < 1 / 2) (ht : 8 ≤ |s.im|) (hζ : riemannZeta s ≠ 0) :
    (deriv dirichletEta s / dirichletEta s).re < (deriv riemannZeta s / riemannZeta s).re ∧
      (deriv riemannZeta s / riemannZeta s).re < (logDeriv riemannXi s).re
theorem Speiser.Eta.strictAntiOn_norm_eta_nonpos {t : ℝ} (ht : 8 ≤ |t|) :
    StrictAntiOn (fun σ : ℝ => ‖dirichletEta ((σ : ℂ) + t * I)‖) (Set.Iic 0)
theorem Speiser.Eta.riemannHypothesis_iff_strictAntiOn_norm_eta :
    RiemannHypothesis ↔ ∀ t : ℝ, 8 ≤ |t| →
      StrictAntiOn (fun σ : ℝ => ‖dirichletEta ((σ : ℂ) + t * I)‖) (Set.Iic (1 / 2))
theorem Speiser.Eta.riemannHypothesis_iff_strictAntiOn_norm_zeta_Iic :
    RiemannHypothesis ↔ ∀ t : ℝ, 8 ≤ |t| →
      StrictAntiOn (fun σ : ℝ => ‖riemannZeta ((σ : ℂ) + t * I)‖) (Set.Iic (1 / 2))
```

plus the `σ < 1/2` and `0 < σ < 1/2` forms of the η iff. Route: `η'/η = ζ'/ζ + log 2 · u/(1−u)`, `u = 2^{1−s}`,
`|u| > 1` for `σ < 1`, so `Re (u/(1−u)) = (Re u − |u|²)/|1−u|² < 0`; then `Horizontal`'s signs of `Re ζ'/ζ` and
`Re G`. Closed half-lines come from `strictAntiOn_of_deriv_neg` (continuity on the set, negative derivative on its
interior). Converse: a zero of `ζ` at `0 < β < 1/2` is a zero of `η`.

Controls `controls/EtaPlant.lean` (must go red, 7 of 7): height `|t| ≥ 4`, the unconditional statement pushed to
`σ ≤ 1/2`, the converse from `1/2 < σ < 1`, the chain reversed, `1 − 2^{1−s} ≠ 0` claimed for `σ < 2`, the series
claimed for `σ > 1/2`, the closed ζ criterion moved to `σ ≤ 3/4`. `EtaPlantTrue.lean` must compile.

Not proved: any statement for `|t| < 8` (MSZ note it is false for `|t| < 6.2897` for ζ and η), and the
alternating-series identity for `0 < σ ≤ 1` (the definition is the continuation formula).

## The converse modulo clear heights (2026-10-24, `Speiser/Converse.lean`, `Speiser/ConverseIff.lean`)

For a nontrivial zero `ρ = β + iγ` let its disc be `|s − (1/2 + iγ)| < |β − 1/2|` (empty on the line). A height `T`
is **clear** if the line `Im s = T` meets no disc: `(β − 1/2)² ≤ (T − γ)²` for every zero in the strip.

```lean
theorem Speiser.Converse.re_eq_half_between (hS : SpeiserCondition) {T₁ T₂ : ℝ} (hT₁ : 8 ≤ T₁)
    (hc₁ : ClearHeight T₁) (hc₂ : ClearHeight T₂) {ρ : ℂ} (hζ : riemannZeta ρ = 0)
    (h0 : 0 < ρ.re) (h1 : ρ.re < 1) (hγ1 : T₁ < ρ.im) (hγ2 : ρ.im < T₂) : ρ.re = 1 / 2
theorem Speiser.Converse.riemannHypothesis_of_speiser (hS : SpeiserCondition) (hlow : RHUpTo (17 / 2))
    (hclear : ∀ M : ℝ, ∃ T ≥ M, ClearHeight T) : RiemannHypothesis
theorem Speiser.Converse.riemannHypothesis_iff_speiser_and_clear (hlow : RHUpTo (17 / 2)) :
    RiemannHypothesis ↔ SpeiserCondition ∧ ∀ M : ℝ, ∃ T ≥ M, ClearHeight T
```

`SpeiserCondition` is `∀ s, 0 < Re s → Re s < 1/2 → ζ′(s) ≠ 0`; `RHUpTo T₀` says every zero in the strip with
`|Im ρ| ≤ T₀` is on the line (the first zero has `γ ≈ 14.13`; this is an explicit hypothesis here, not proved).

Proof (maximum principle, no argument principle): outside every disc and left of the line, SPL1's pair lemma gives
`Re ξ′/ξ ≤ 0` (`re_L_nonpos`, the closed form) and `Re G > 0` for `|t| ≥ 8`, so `Re ζ′/ζ < 0`; on the line the same
holds by Spira (`Line.lean`). If `ζ(ρ₀) = 0` with `β₀ < 1/2` lies between clear heights, take the component `K` of
(union of discs) ∩ `{0 < σ < 1/2, T₁ < t < T₂}` containing `ρ₀ + (0, 1/2 − β₀)`. Speiser's condition makes `h = ζ/ζ′`
holomorphic on `K`; it is continuous on the closure (`tendsto_div_deriv_zero` at line zeros of `ζ′`, which are zeros
of `ζ`). Every frontier point is on the line or outside every disc, so `Re h ≤ 0` there, and `|exp h| ≤ 1` on `K`
(Mathlib's `Complex.norm_le_of_forall_mem_frontier_norm_le`). But `h(ρ₀) = 0`, `h′(ρ₀) = 1`, so `Re h(ρ₀ + ε) > 0`
for small `ε > 0`. Zeros right of the line reduce to this by `ρ ↦ 1 − conj ρ`.

**Low heights discharged** (`Speiser/LowZeros.lean`, unconditional): `Speiser.LowZeros.twelve_lt_abs_im`: every zero of `ξ`
has `|Im ρ| > 12`, hence `rhUpTo_twelve` and the unconditional

```lean
theorem Speiser.LowZeros.riemannHypothesis_iff_speiser_and_clear' :
    RiemannHypothesis ↔ SpeiserCondition ∧ ∀ M : ℝ, ∃ T ≥ M, ClearHeight T
```

Proof: at `s = 3 + iτ` the zero sum `2 Re L(s)` has, for each zero, the positive summand
`(c−u)/((c−u)²+y²) + (c+u)/((c+u)²+y²)` (`c = 5/2`, `u = β − 1/2`, `y = τ − γ`; no RH), so it is at most `2U` with `U` the
package's certified exterior bound. `pair_lower` shows the summand exceeds `2U` for `|u| ≤ 1/2`, `|y| ≤ d` from two
rational inequalities at `u² = 0, 1/4` (the cleared form is concave in `u²`). Windows (absolute heights):

| point | certified `Re L ≤ U` | `d` | excludes `γ` in |
|---|---|---|---|
| `3 + 3 i` | `341/2500` | `341/100` | `[−0.41, 6.41]` |
| `3 + 17/2 i` | `1933/10000` | `253/100` | `[5.97, 11.03]` |
| `3 + 23/2 i` | `837/2500` | `11/10` | `[10.40, 12.60]` |

The RH-conditional `zero_ge_12` (Data.lean) used the same points with the summand at `u = 0` only and wider `d`.
Planted controls `controls/LowZerosPlant.lean`: `d` widened to `7/2`, `U` lowered to `1/10`, height `15` (past the first
zero, `γ ≈ 14.13`); all must go red.

**What is left for the full converse**: Speiser's condition ⇒ clear heights beyond every bound (and `RHUpTo (17/2)`).
Levinson–Montgomery get the counting this needs from the argument principle: `N₁⁻(T) = N⁻(T) + O(log T)`, so under
Speiser's condition only `O(log T)` zeros lie off the line up to `T`; their discs have height-width `< 1` each, so
they cannot cover `[T, 2T]` and clear heights exist beyond every bound. That count (argument principle on a rectangle
plus Jensen-type bounds for `arg ζ′/ζ` on horizontal segments) is not formalized here.

| source | statement | status |
|---|---|---|
| Speiser 1934 | RH ⇔ ζ′ ≠ 0 on `0 < σ < 1/2` | paper (not read here) |
| Levinson–Montgomery 1974, Acta Math. 133 (as stated in Garunkštis, arXiv:1904.03123) | `N₁⁻(T) = N⁻(T) + O(log T)`; equality along `Tⱼ → ∞` unless `N⁻(T) > T/2` for all large `T` | paper (not read here) |
| rh-lab `Speiser.riemannHypothesis_imp_deriv_riemannZeta_ne_zero` | forward direction | Lean, proved |
| zeta23 e1a4e650, PNT+ 3853b4ba, Mathlib (this pin), grep `speiser`, `levinson` | — | no Lean statement of the converse found |
| **this package** | converse between clear heights; RH ⇔ Speiser ∧ unbounded clear heights, given `RHUpTo (17/2)` | **Lean, proved** |

BLIND: TauCeti, openai/math, Mathlib open PRs, Zulip. The maximum-principle route is not claimed to be new.


## Statement

```lean
theorem Speiser.riemannHypothesis_imp_deriv_riemannZeta_ne_zero :
    RiemannHypothesis → ∀ s : ℂ, 0 < s.re → s.re < 1 / 2 → deriv riemannZeta s ≠ 0
```

`RiemannHypothesis` is Mathlib's. Speiser (1934) proved RH ⇔ ζ′ ≠ 0 on `0 < Re s < 1/2`; the modern proof is
Levinson–Montgomery (1974). This package proves the **forward direction only**. The converse (ζ′ ≠ 0 on the left half
of the strip ⇒ RH) needs an argument-principle count of zeros of ζ′ against zeros of ζ along a contour, and is not
attempted here (see "Not proved").

Also here (`Speiser/Line.lean`, unconditional): **Spira's lemma on the critical line** for `|t| ≥ 8`,

```lean
theorem Speiser.Line.re_logDeriv_riemannZeta_neg_line {s : ℂ} (hs : s.re = 1 / 2) (ht : 8 ≤ |s.im|)
    (hζ : riemannZeta s ≠ 0) : (deriv riemannZeta s / riemannZeta s).re < 0
theorem Speiser.Line.riemannZeta_eq_zero_of_deriv_eq_zero_line {s : ℂ} (hs : s.re = 1 / 2)
    (ht : 8 ≤ |s.im|) (hd : deriv riemannZeta s = 0) : riemannZeta s = 0
```

On the line `Re ξ'/ξ = 0` (from `ξ(s) = ξ(1 − s)` and `1 − conj s = s`), so `Re ζ'/ζ = −Re G`, and `Re G > 0` there by
SPL1's step 4 re-proved with `σ ≤ 1/2` (`re_gammaFactor_pos'`; SPL1 stated it for `σ < 1/2`). Spira (*On the Riemann zeta
function*, J. London Math. Soc. (2) 44, 325–328, Corollary 3, as cited by Garunkštis, arXiv:1904.03123; not read here)
proved the line statement; the `|t| ≥ 8` restriction is this package's. These are the right-edge facts of
Levinson–Montgomery's contour for the converse, which is not attempted (see "Not proved").

## Proof route

| range of `t = Im s` | argument | Lean |
|---|---|---|
| `|t| ≥ 8` | Hadamard log-derivative of ξ, pairing `ρ ↔ 1 − conj ρ`, `Re G > 0` | `SpeiserLean.speiser_upto` (byte-identical copy of `problems/rh_transfer/speiser_lean`) |
| `0 ≤ t ≤ 5` | `Re L(s) > Re G(s)` | `re_region` + certificates `pz_r0`, `rg_r0` |
| `5 ≤ t < 8` (three bands) | `Im L(s) < Im G(s)` | `im_region` + `pz_r1..3`, `rg_r1..3` |
| `t < 0` | conjugation (`deriv_riemannZeta_conj`, PNT+) | `riemannHypothesis_imp_deriv_riemannZeta_ne_zero` |

Here `ζ′/ζ = L − G` with `L = ξ′/ξ` and `G(s) = 1/(s−1) − ½ log π + ½ ψ(s/2+1)` (`SpeiserLean.logDeriv_riemannZeta_eq`),
so a zero of ζ′ off the line would force `L(s) = G(s)`.

* **Zero sums** (`Sums.lean`): from PNT+'s Hadamard factorisation of ξ, `L(u) − L(v) = Σ_ρ (1/(u−ρ) − 1/(v−ρ))`
  (no Hadamard constant). Under RH: `Re L(s) = Σ_ρ x/(x² + (t−γ)²)` and
  `2 Im L(s) = Σ_ρ [(γ−t)/(x²+(t−γ)²) − (γ+t)/(x²+(t+γ)²)]`, `x = σ − 1/2`, zeros with multiplicity.
* **Exterior data** (`Exterior.lean`, `ExtExpr.lean`): at `s = k + iτ`, `k ∈ {3, 4}`,
  `Re L(s) ≤ −Σ_{n≤30} Λ(n) n^{−k} cos(τ log n) + T(31)/31^{k−3} + Aval(k, τ) + ε(k)` from the Dirichlet series of ζ′/ζ,
  an explicit tail bound, and the gamma-factor bounds (`GBounds.lean`: digamma shifted by 50, Arda's
  `norm_digamma_sub_log_le`). Under RH the left side is `Σ_ρ a/(a² + (τ−γ)²)`, `a = k − 1/2`. **No value of ζ inside the
  critical strip is used anywhere.**
* **Zero-free window** (`no_zero_near`, `zero_ge_12`): one term of that positive sum is at most the bound, which excludes
  zeros with `|γ| < 12` (three windows around `τ = 3, 17/2, 23/2`).
* **Per-zero majorants** (`PerZero.lean`): for `|γ| ≥ 12`, each summand of `−Re L(s)` (resp. `Im L(s)`) is at most an
  explicit function of `|γ|` (`maj_re`, `maj_im`), which is checked to be at most `Σ_e λ_e H_e(γ)` with
  `Σ_ρ H_e(γ_ρ) = 2 Re L(s_e)`; so the whole sum is at most `Σ_e 2 λ_e U_e` (`sum_le_wbound`).
* **Certificates** (`Check.lean`, `Data.lean`): every numerical inequality is a LeanCert `checkLowerBoundBox` call
  inside a bisection checker (`low1`, `low2`, soundness `low1_sound`, `low2_sound`), closed by `decide +kernel`
  (kernel reduction; **no `native_decide`**). `Data.lean` is generated by `design/design.py` (untrusted: it only proposes
  points, weights and constants that the kernel then re-checks).

## Certificate data

Generated by `design/design.py` into `Speiser/DataExt.lean` and `Speiser/Data.lean`; the tables below are printed
from `design/cert.json` by `design/tables.py`. Every inequality is re-checked in the kernel; the "sampled extremum"
column is the design script's float sampling, not a checked figure.

| exterior point `k + iτ` | certified `Re L ≤ U` |
|---|---|
| `3 + 3 i` | `341/2500` |
| `3 + 17/2 i` | `1933/10000` |
| `3 + 23/2 i` | `837/2500` |
| `3 + 10 i` | `2417/10000` |
| `3 + 11 i` | `2969/10000` |
| `4 + 0 i` | `1733/10000` |
| `4 + 1 i` | `1739/10000` |
| `4 + 4 i` | `1849/10000` |
| `4 + 6 i` | `1013/5000` |
| `4 + 7 i` | `433/2000` |
| `4 + 8 i` | `2353/10000` |
| `4 + 9 i` | `2611/10000` |
| `4 + 16 i` | `127/250` |

| zero-free window: `|γ|` in | point `3 + iτ` | radius `d` |
|---|---|---|
| [0, 3229/500] | τ = 3 | 1729/500 |
| [3229/500, 1384/125] | τ = 17/2 | 643/250 |
| [1384/125, 12] | τ = 23/2 | 1097/1000 |

| region | bound on the zero sum `Σ 2λU` (absolute) | checked constant `c` (absolute) | sampled extremum of the G side (absolute, design only) |
|---|---|---|---|
| `0 ≤ t ≤ 5`: −Re L ≤ Σ < c ≤ −(Aval + ε) ≤ −Re G | 0.040537 | 61/1000 | 0.100227 |
| `5 ≤ t ≤ 6`: Im L ≤ Σ < c ≤ Bval − ε ≤ Im G | 0.331680 | 73/200 | 0.429689 |
| `6 ≤ t ≤ 7`: Im L ≤ Σ < c ≤ Bval − ε ≤ Im G | 0.398735 | 107/250 | 0.486077 |
| `7 ≤ t ≤ 8`: Im L ≤ Σ < c ≤ Bval − ε ≤ Im G | 0.477273 | 247/500 | 0.526725 |

Exterior bounds use `N = 30` Dirichlet terms, the digamma shift `M = 50`, and Taylor depth 20 in LeanCert with each
cosine argument shifted by `2πm` (`m` from the design script; any `m` is sound, `cos_shift`). The per-zero
inequalities (`pz_r0..3`) are checked on `w = 1/|γ| ∈ [0, 1/12]` by bisection to depth at most 16; the regions
(`rg_r0..3`) by quadrisection of `[0, 1/2] × [T1, T2]` to depth at most 10.

## Checks

| check | result | record |
|---|---|---|
| `lake build Speiser` (Lean v4.33.1, PNT+ 3853b4ba, LeanCert 621a43d7 as pinned by PNT+'s manifest) | builds; the two certificate files take about 6 and 4 minutes of kernel reduction | — |
| `AxiomAudit.lean` (generated by `controls/gen_audit.py`: every theorem in `Speiser/*.lean`, plus 2 planted declarations) | 118 names on `propext, Classical.choice, Quot.sound` only; `Plants.plant_sorry` shows `sorryAx`, `Plants.plant_axiom` shows `Plants.falseAxiom` | `verdicts/VERDICT_lean-batch_77fc269b.txt` |
| `PlantedSorry.lean` (whole strip `0 < Re s < 1`; the converse) | both show `sorryAx` | `verdicts/VERDICT_lean-batch_77fc269b.txt` |
| `controls/CertPlant.lean` (generated by `controls/gen_plants.py`): an exterior bound lowered by 3/1000, both region constants pushed 1/100 past the sampled extremum, the per-zero weights scaled by 9/10, a zero-free radius widened by 11/10 | RED AS PLANTED 5 of 5 (compared as sets of theorem names) | `controls/plants.out` |
| `controls/StatementPlant.lean`: the real proofs on a widened strip, a bound 1/100 tighter than certified, the region bound without its height hypothesis; `StatementPlantTrue.lean` with the true forms | RED AS PLANTED 3 of 3; self-plant GREEN | `controls/plants.out` |
| `controls/LinePlant.lean`: the line lemmas on `|t| ≥ 4`, the reversed sign, and `σ = 1/3`; `LinePlantTrue.lean` with the true forms | RED AS PLANTED 3 of 3; self-plant GREEN | `controls/plants.out` |
| source scan | no `sorry`, `admit`, `native_decide` in `Speiser/` or `SpeiserLean/` | `verdicts/VERDICT_lean-batch_77fc269b.txt` |

Scripted check for `LowZeros.lean`: labkit `lean-batch` at e5cd8377 plus the `plants` step, **PASS**: 153 names on the
three standard axioms, 16 replay items (15 modules + kernel plant, red), `ConversePlant` 4 of 4 and `LowZerosPlant` 3 of 3
red as planted, both true-form files green, record `verdicts/VERDICT_lean-batch_e5cd8377.txt` (plants log
`verdicts/plants_e5cd8377.out`).

Scripted check for the converse files: labkit `lean-batch` at 22a26570 plus a `plants` step running `controls/plants.sh`,
**PASS**: 144 names on the three standard axioms, 15 replay items (14 modules + kernel plant, red), `ConversePlant`
4 of 4 red as planted and `ConversePlantTrue` green, record `verdicts/VERDICT_lean-batch_22a26570.txt` (plants log
`verdicts/plants_22a26570.out`; `controls/plants.out` is the 6fee3d0a record).

Scripted check: labkit `lean-batch` at 6fee3d0a (with `Line.lean`), **PASS**: 118 names, 12 modules plus the kernel plant, record
`verdicts/VERDICT_lean-batch_6fee3d0a.txt`. Earlier: `lean-batch` at 77fc269b, **PASS**: build, audit (112 names within the three standard axioms,
2 audit plants red), plant audit (both `PlantedSorry` names on `sorryAx`), leanchecker replay of each of the 11 modules
plus the kernel plant (red), source scan 0 hits in 11 files; 19 self-plants caught. The per-module replay does not
re-check imports (Mathlib, PNT+, LeanCert). Record: `verdicts/VERDICT_lean-batch_77fc269b.txt`.

## Incumbents (2026-10-23)

| source | statement | status |
|---|---|---|
| rh-lab `problems/rh_transfer/speiser_lean` (SPL1, 2026-10-01) | `speiser_upto`: RH up to height `T` ⇒ ζ′ ≠ 0 for `0 < σ < 1/2`, `8 ≤ |t| ≤ T − 1/2` | proved, reused here unchanged |
| Arda `telperion` `zero_free_bridge` (as recorded in SPL1's `PROGRESS.md`) | `speiser_box_probe_of_numeric`: a conditional box `[1/4, 3/8] × [6, 10]` | conditional; mission statement `sorry` |
| GitHub code search (SPL1 `LOCAL_GITHUB_SEARCH.md`, 2026-10-01): `Speiser language:Lean`, `"deriv riemannZeta"`, `riemannZeta "deriv" "≠ 0"` | — | no Lean statement of Speiser's theorem found (names only, files not opened) |
| Web search 2026-10-23 ("Speiser theorem zeta derivative Lean formalization") | — | papers on zeros of ζ′ only; no formalization found |
| **this package** | RH ⇒ ζ′ ≠ 0 on `0 < Re s < 1/2`, all `t` | **proved** (forward direction) |

BLIND: Mathlib open PRs, Zulip, TauCeti and openai/math beyond name searches, repositories GitHub code search does
not index. "Not found" is a search result, not a novelty claim.

## Not proved

* **The full converse** (ζ′ ≠ 0 on `0 < Re s < 1/2` ⇒ RH). Proved only modulo clear heights beyond every bound and
  `RHUpTo (17/2)` (see "The converse modulo clear heights"). The missing step is Levinson–Montgomery's count
  `N₁⁻(T) = N⁻(T) + O(log T)` (argument principle; TauCeti has one on Lean v4.36, zeta23 has rectangle tools on
  Mathlib v4.33.0-rc2; neither at this package's pin).
* The region `t < 8` is handled by certificates rather than by a uniform argument; changing `N`, `M` or the points
  needs `design/design.py` rerun and the kernel checks rebuilt.

## Reproduce

```
cd problems/speiser
lake exe cache get          # Mathlib cache (via PNT+'s manifest)
lake build Speiser          # ~15 min, most of it the kernel certificate checks
lake env lean AxiomAudit.lean
lake env lean PlantedSorry.lean
bash controls/plants.sh     # ~6 min
```
