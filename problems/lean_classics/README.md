# lean_classics: classical zeta theorems in Lean, on top of zeta23

Status (2026-10-22): 179 files, 653 audited declarations after the Nicolas batch (`Nicolas.lean`, 38 declarations); 176 files, 553 audited declarations after the Robin finite-check batch (see the batch's lean-batch VERDICT); 167 files and 428 declarations after the Robin/Gronwall batch (2026-10-21). Earlier status (2026-10-14): **all one hundred and sixty-four files build; `#print axioms` shows only `propext`, `Classical.choice`,
`Quot.sound` for all three hundred and fifty-two theorems.** A `leanchecker` kernel replay of all one hundred and sixty-four modules passes,
and rejects a planted ill-typed theorem. The statements have not been independently reviewed.

A Lake package requiring `anthropics/zeta-23-lean` at `e1a4e6508154ea59f030480661590a9fe3018011`
(subDir `zeta23`), which pins Lean `v4.33.0-rc2` and Mathlib `51e6992efd06126df61a496bebf8f49482a4e129`.
Note this is a different Mathlib from the RH map's `49fd9dee`.

| Theorem | Lean name | Statement |
|---|---|---|
| Hardy (1914) | `LeanClassics.riemannZeta_zeros_on_critical_line_infinite` | `{s : ℂ \| riemannZeta s = 0 ∧ s.re = 1/2}.Infinite` |
| Hardy, simple zeros | `LeanClassics.riemannZeta_simple_zeros_on_critical_line_infinite` | same set intersected with `analyticOrderAt riemannZeta s = 1`, infinite |
| Riemann–von Mangoldt | `LeanClassics.RvM.riemann_von_mangoldt` | `∃ C T₀, ∀ T ≥ T₀, \|N(T) − ((T/2π)log(T/2π) − T/2π)\| ≤ C·log T`, N(T) = Σ over ζ-zeros with 0 < Re < 1, 0 < Im ≤ T of `(analyticOrderAt riemannZeta ρ).toNat` |
| N(T) ~ (T/2π) log T | `LeanClassics.RvM.zeroCount_isEquivalent` | `IsEquivalent atTop N (fun T => T/(2π) * log T)`, same N(T) |
| Selberg (1942), positive proportion | `LeanClassics.RvM.selberg_positive_proportion` | `∃ T₀, ∀ T ≥ T₀, T·log T/(12π) ≤ #{s \| ζ s = 0 ∧ Re s = 1/2 ∧ 0 < Im s ≤ T}` |
| Littlewood's criterion (1912), sufficient direction | `LeanClassics.Mertens.littlewood_criterion` | `(∀ ε > 0, (n ↦ ∑_{k∈[1,n]} μ k) =O[atTop] (n ↦ n^(1/2+ε))) → RiemannHypothesis` (Mathlib's) |
| Redheffer (1977): det R_n = M(n), and the criterion's sufficient direction | `LeanClassics.Redheffer.det_redheffer`, `riemannHypothesis_of_det_redheffer_bound` | `(redheffer (n+1)).det = ∑_{k∈[1,n+1]} μ k`, R[i][j] = 1 iff j = 0 or i+1 ∣ j+1 (0-indexed); `(∀ ε > 0, (n ↦ det R_n) =O[atTop] (n ↦ n^(1/2+ε))) → RiemannHypothesis` |
| ψ criterion, sufficient direction (converse of von Koch 1901) | `LeanClassics.Psi.riemannHypothesis_of_psi_bound` | `(∀ ε > 0, (x ↦ Chebyshev.psi x − x) =O[atTop] (x ↦ x^(1/2+ε))) → RiemannHypothesis` |
| Bounded gaps between zeros | `LeanClassics.RvM.riemannZeta_zero_in_window` | `∃ H T₀, 0 < H ∧ ∀ T ≥ T₀, ∃ ρ, ζ ρ = 0 ∧ 0 < Re ρ < 1 ∧ T < Im ρ ≤ T + H` |
| Littlewood (1924): gaps between zeros tend to 0 (no rate), three forms | `LeanClassics.ZeroGaps.riemannZeta_zero_in_short_window`, `riemannZeta_zero_gap_lt`, `eventually_zero_in_window` | `0 < δ → ∃ T₀, ∀ T ≥ T₀, ∃ ρ, ζ ρ = 0 ∧ 0 < Re ρ < 1 ∧ T < Im ρ ≤ T + δ`; after every strip zero ρ with `T₀ ≤ Im ρ` another with `Im ρ < Im ρ′ ≤ Im ρ + δ`; the same as `∀ᶠ T in atTop` |
| Littlewood (1924) with his rate: gaps between zeros are O(1/log log log T) (Titchmarsh Thm 9.12), unconditional | `LeanClassics.ZeroGapsRate.riemannZeta_zero_in_window_rate`, `riemannZeta_zero_gap_rate`, `eventually_zero_near_rate` | `∃ A, 0 < A ∧ ∃ T₀, ∀ T ≥ T₀, ∃ ρ, ζ ρ = 0 ∧ 0 < Re ρ < 1 ∧ T < Im ρ ≤ T + A / log (log (log T))`; after every strip zero ρ with `T₀ ≤ Im ρ` another with `Im ρ < Im ρ′ ≤ Im ρ + A / log log log (Im ρ)`; explicit `A = Aconst = 22 log(1/(1 − log 4/log 6))` for `|Im ρ − T| ≤ δ`, every `δ ∈ [A/log log log T, 1/4]`, `∀ᶠ T in atTop` |
| Littlewood (1924) under RH: S(T) = O(log T / log log T) (Titchmarsh Thm 14.13), Selberg–Montgomery–Vaughan route | `LeanClassics.SBound.S_bound`, `riemannHypothesis_S_bound`, `S_isBigO` | `RiemannHypothesis → ∃ C T₀, ∀ T ≥ T₀, ζ(1/2+iT) ≠ 0 → |S T| ≤ C · log T / log log T`, with `S T = (1/π)·arg-variation of ζ along 2 → 2+iT → 1/2+iT` (the same `S` as `LeanClassics.S1.S`); the Mathlib-only form with `deriv ζ / ζ`; `S =O[atTop ⊓ 𝓟{ζ(1/2+iT) ≠ 0}] log T / log log T` |
| Littlewood (1924) under RH: gaps between zeros are O(1/log log T) | `LeanClassics.SBound.zero_gap` | `RiemannHypothesis → ∃ A T₀, 0 < A ∧ ∀ T ≥ T₀, ∃ ρ, ζ ρ = 0 ∧ 0 < Re ρ < 1 ∧ T < Im ρ ≤ T + A / log (log T)` |
| Littlewood (1924) under RH: log \|ζ(1/2 + iT)\| ≤ C log T / log log T (Titchmarsh Thm 14.14 (A)), hence \|ζ(1/2 + iT)\| ≤ exp(C log T / log log T); Selberg's method, the real-part twin of `SBound`, one-sided (four statements) | `LeanClassics.LogZetaRH.log_norm_zeta_half_le`, `norm_zeta_half_le_exp`, `log_norm_zeta_half_le_abs`, `posLog_norm_zeta_half_isBigO` | `RiemannHypothesis → ∃ C T₀, ∀ T ≥ T₀, Real.log ‖riemannZeta (1/2 + T·I)‖ ≤ C · (log T / log log T)` (at a zero the left side is `Real.log 0 = 0`); `‖ζ(1/2 + T·I)‖ ≤ exp(C · log T / log log T)`; the same with `\|t\|` for `T₀ ≤ \|t\|`; `posLog ‖ζ(1/2 + T·I)‖ =O[atTop] log T / log log T` |
| Littlewood (1924) under RH, off the line and both signs (Titchmarsh §14.14): \|log \|ζ(σ + iT)\|\| ≤ C log T / log log T for σ ≥ 1/2 + 16/log log T, so log \|1/ζ\| and log \|ζ\| are both O(log T / log log T) there; Selberg's method from a general start point (`norm_integral_upper_of_le`), explicit intermediate 2 + (13M+124)(xℓ + (log(T+3)+5)/ℓ) for σ ≥ 1/2 + 8/ℓ | `LeanClassics.LogZetaInvRH.abs_log_norm_zeta_le`, `log_norm_inv_zeta_le`, `norm_inv_zeta_le_exp`, `abs_log_norm_zeta_le_abs`, `log_norm_zeta_isBigO`, `log_norm_inv_zeta_isBigO`, `abs_log_norm_le_explicit` | `RiemannHypothesis → ∃ C T₀, ∀ T ≥ T₀, ∀ σ ≥ 1/2 + 16/log log T, \|Real.log ‖riemannZeta (σ + T·I)‖\| ≤ C · (log T / log log T)`; `Real.log ‖(ζ(σ + T·I))⁻¹‖ ≤ C · (log T / log log T)`; `‖ζ⁻¹‖, ‖ζ‖ ≤ exp(C · log T / log log T)`; the same with `\|t\|`; for fixed σ > 1/2, `log ‖ζ(σ+T·I)‖` and `log ‖ζ(σ+T·I)⁻¹‖ =O[atTop] log T / log log T`. Control `controls/plant_logzeta_inv_rh.sh` |
| Littlewood's RH bounds with an explicit constant: \|ζ′/ζ(z)\| ≤ 4 on Re z ≥ 2, hence for every T ≥ exp(exp 16) log \|ζ(1/2 + iT)\| ≤ 2113 log T / log log T and, for σ ≥ 1/2 + 16/log log T, \|log \|ζ(σ + iT)\|\| ≤ 2114 log T / log log T (far from sharp; Chandee–Soundararajan's log 2/2 + o(1) is the incumbent on the line) | `LeanClassics.LogZetaExplicitRH.norm_logDeriv_le_four`, `log_norm_zeta_half_le_explicit`, `abs_log_norm_zeta_le_explicit`, `log_norm_inv_zeta_le_explicit` | `∀ z, 2 ≤ z.re → ‖logDeriv riemannZeta z‖ ≤ 4`; `RiemannHypothesis → exp (exp 16) ≤ T → Real.log ‖ζ(1/2 + T·I)‖ ≤ 2113 · (log T / log log T)`; with `1/2 + 16/log log T ≤ σ`: `\|Real.log ‖ζ(σ + T·I)‖\| ≤ 2114 · (…)`, `Real.log ‖ζ(σ + T·I)⁻¹‖ ≤ 2114 · (…)` and `‖ζ⁻¹‖ ≤ exp(2114 · …)`. Control `controls/plant_logzeta_explicit_rh.sh` |
| Littlewood (1924) under RH, the σ-dependent shape (Titchmarsh §14.14; §14.5 for ζ′/ζ): for fixed 1/2 < σ < 1, \|log \|ζ(σ + iT)\|\| ≤ C (log T)^{2−2σ} / log log T (so log \|1/ζ\| too) and \|ζ′/ζ(σ + iT)\| ≤ C (log T)^{2−2σ}, with no ε (sharpens `RHLogBound`/`RHLogDeriv`, exponent 2 − 2σ + ε, and `LogZetaInvRH`, exponent 1); route: the explicit formula at x = e·y minus the one at y, which cancels the non-decaying (ζ′/ζ)′ part so the zero sum decays like y^{1/2−σ}, absorption at every u ≥ σ, integration over [σ, 2] (the 1/log log T comes from ∫ n^{−u} du = n^{−σ}/log n), Chebyshev + Abel summation, y = (log T)²; explicit σ-uniform intermediate | `LeanClassics.LogZetaSigmaRH.abs_log_norm_zeta_sigma_le`, `log_norm_zeta_sigma_isBigO`, `log_norm_inv_zeta_sigma_isBigO`, `norm_zeta_sigma_le_exp`, `norm_logDeriv_zeta_sigma_le`, `logDeriv_zeta_sigma_isBigO`, `abs_log_norm_le_sigma`, `norm_logDeriv_le`, `g_le` | `RiemannHypothesis → 1/2 < σ → σ < 1 → ∃ C T₀, ∀ T ≥ T₀, \|Real.log ‖riemannZeta (σ + T·I)‖\| ≤ C · (log T ^ (2 − 2σ) / log log T)`; `log ‖ζ‖`, `log ‖ζ⁻¹‖ =O[atTop] log T ^ (2−2σ) / log log T`; `‖ζ‖, ‖ζ⁻¹‖ ≤ exp(C · …)`; `‖logDeriv riemannZeta (σ + T·I)‖ ≤ C · log T ^ (2 − 2σ)`; explicit: for y > 1, e·y ≤ T, 8 y^{1/2−σ} ≤ σ − 1/2: `\|log ‖ζ(σ+iT)‖\| ≤ 2 + 3(M+6) + 4 ∑_{n ≤ ey} Λ(n) n^{−σ}/log n + 8(log(T+3)+6)/(σ−1/2) · y^{1/2−σ}/log y`; Chebyshev `∑_{n≤x} Λ(n) n^{−σ} ≤ (log 4 + 4) x^{1−σ}/(1−σ)` (0 ≤ σ < 1). Control `controls/plant_logzeta_sigma_rh.sh` |
| The same σ-shape under Θ ≤ b (no RH): if ζ has no zeros with Re s > b and 0 < b < σ < 1, then \|log \|ζ(σ + iT)\|\| ≤ C (log T)^{(1−σ)/(1−b)} / log log T (so log \|1/ζ\| too) and \|ζ′/ζ(σ + iT)\| ≤ C (log T)^{(1−σ)/(1−b)}; at b = 1/2 the exponent is 2 − 2σ. Hadamard's real part ∑ m_ρ (Re s − Re ρ)/\|s − ρ\|² with no hypothesis on the zeros (`hasSum_P_gen`); y = (log T)^{1/(1−b)} | `LeanClassics.LogZetaSigmaB.abs_log_norm_zeta_le_b`, `log_norm_zeta_isBigO_b`, `log_norm_inv_zeta_isBigO_b`, `norm_logDeriv_zeta_le_b`, `logDeriv_zeta_isBigO_b`, `abs_log_norm_le_b`, `norm_logDeriv_le_b`, `hasSum_P_gen` | `SBMGen.ZeroFreeRight b → 0 < b → b < σ → σ < 1 → ∃ C T₀, ∀ T ≥ T₀, \|Real.log ‖riemannZeta (σ + T·I)‖\| ≤ C · (log T ^ ((1−σ)/(1−b)) / log log T)`; the `=O[atTop]` forms for `log ‖ζ‖`, `log ‖ζ⁻¹‖`, `logDeriv riemannZeta`; explicit: for y > 1, e·y ≤ T, 8 y^{b−σ} ≤ σ − b: `\|log ‖ζ(σ+iT)‖\| ≤ 2 + 4(M+6) + 4 ∑_{n ≤ ey} Λ(n) n^{−σ}/log n + 8(log(T+3)+6)/(σ−b) · y^{b−σ}/log y`. Control `controls/plant_logzeta_sigma_b.sh` |
| ∑ m_ρ/γ² converges | `LeanClassics.RvM.summable_mult_div_im_sq` | `Summable` over `{ρ // ζ ρ = 0 ∧ 0 < Re ρ < 1 ∧ 0 < Im ρ}` of `(analyticOrderAt riemannZeta ρ).toNat / (Im ρ)^2` |
| Bohr–Landau (1914): N(σ, T) = O(T) for each σ > 1/2 | `LeanClassics.Density.bohr_landau` | `1/2 < σ → ∃ C, ∀ T ≥ 3, (Nsigma σ 0 T : ℝ) ≤ C * T`, Nsigma σ T₁ T₂ = Σ over ζ-zeros with 0 < Re < 1, σ ≤ Re ρ, T₁ < Im ρ ≤ T₂ of `(analyticOrderAt riemannZeta ρ).toNat` |
| Almost all zeros lie within ε of the critical line | `LeanClassics.Density.almost_all_zeros_near_line` | `0 < ε → Tendsto (fun T => (Noff ε T : ℝ) / N(T)) atTop (𝓝 0)`, Noff ε T counts (with multiplicity) zeros with 0 < Im ρ ≤ T and ε ≤ \|Re ρ − 1/2\| |
| Mean square of ζ right of 1/2 | `LeanClassics.Density.integral_norm_sq_zeta_le` | `1/2 < σ₁ → ∃ C, ∀ σ ∈ Icc σ₁ σ₂, ∀ X ≥ 1, ∫ t in 1..X, ‖ζ(σ + it)‖² ≤ C * X` |
| ∑ m_ρ/γ diverges | `LeanClassics.RvM.not_summable_mult_div_im` | `¬ Summable` of the same with `/ Im ρ` |
| Hadamard: exponent of convergence 1 | `LeanClassics.RvM.summable_mult_div_im_rpow_iff` | `∀ a : ℝ, Summable` over the same subtype of `(analyticOrderAt riemannZeta ρ).toNat / (Im ρ)^a` `↔ 1 < a` |
| ∑_{0<γ≤T} m_ρ/γ = log²(T/2π)/(4π) + A + O(log T/T) (classical, partial summation from RvM) | `LeanClassics.ZeroRecip.sum_mult_div_im_eq` | `∃ A C T₀, ∀ T ≥ T₀, \|∑ᶠ ρ ∈ {ρ \| ζ ρ = 0 ∧ 0 < Re ρ < 1 ∧ 0 < Im ρ ≤ T}, (analyticOrderAt riemannZeta ρ).toNat / Im ρ − (log(T/(2π))²/(4π) + A)\| ≤ C·log T / T` |
| Tail of ∑ m_ρ/γ²: ∑_{γ>T} m_ρ/γ² = (log(T/2π) + 1)/(2πT) + O(log T/T²) | `LeanClassics.ZeroRecip.tsum_sub_sum_mult_div_im_sq` | `∃ C T₀, ∀ T ≥ T₀, \|∑'` over `{ρ // ζ ρ = 0 ∧ 0 < Re ρ < 1 ∧ 0 < Im ρ}` of `m_ρ/(Im ρ)²` `−` the same `∑ᶠ` over `0 < Im ρ ≤ T` `− (log(T/(2π)) + 1)/(2πT)\| ≤ C·log T / T²` |
| n-th zero: γ_n ~ 2πn/log n (inversion of Riemann–von Mangoldt) | `LeanClassics.NthZero.nth_zero_asymptotic`, `..._isEquivalent` | `Tendsto (fun n : ℕ => sInf {T \| n ≤ ∑ᶠ ρ ∈ {ρ \| ζ ρ = 0 ∧ 0 < Re ρ < 1 ∧ 0 < Im ρ ≤ T}, (analyticOrderAt riemannZeta ρ).toNat} * log n / (2πn)) atTop (𝓝 1)`; equivalently `γ ~[atTop] fun n => 2πn / log n` |
| Zero-free region of width A/log⁹\|t\| (PNT+) | `LeanClassics.ZeroFree.riemannZeta_ne_zero_of_log9_region` | `∃ A > 0, ∀ s, 3 < \|Im s\| → 1 − A/log⁹\|Im s\| ≤ Re s → ζ s ≠ 0` (weaker than de la Vallée Poussin's 1/log) |
| ζ < 0 on (0,1) | `LeanClassics.RealZeros.riemannZeta_re_neg_of_mem_Ioo`, `..._ne_zero_of_mem_Ioo` | `0 < σ < 1 → (riemannZeta σ).re < 0`, hence `riemannZeta σ ≠ 0` |
| de la Vallée Poussin zero-free region (1899) | `LeanClassics.DVP.riemannZeta_ne_zero_of_dvp_region` | `∃ c > 0, ∀ s, 1 ≤ \|Im s\| → 1 − c/log(\|Im s\| + 2) ≤ Re s → ζ s ≠ 0` |
| de la Vallée Poussin's region with explicit constants (two statements), and the explicit 3-4-1 inequality behind them | `LeanClassics.DVPExplicit.riemannZeta_ne_zero_of_explicit_region`, `riemannZeta_ne_zero_of_explicit_region_large`, `four_div_le` | `1 ≤ \|Im s\| → 1 − 1/(150 · log(\|Im s\| + 2)) ≤ Re s → ζ s ≠ 0`; `exp 16 ≤ \|Im s\| → 1 − 1/(40 · log \|Im s\|) ≤ Re s → ζ s ≠ 0`; for a nontrivial zero β + iγ with \|γ\| ≥ 1 and 1 < σ ≤ 1 + 1/20, `4/(σ − β) ≤ 3/(σ − 1) + 2 log(\|γ\| + 6) + log(2\|γ\| + 6)/2 + 19/4` |
| Classical zero-free region in atlas-lean's wording (`ZetaClassicalZeroFreeRegionWanted`, atlas-lean 50dd620b, statement copied word for word, checked by `scripts/atlas_defs.py`); `DVPExplicit` for \|Im s\| ≥ 1 plus zeta23's `ZetaNoZerosInBox 1` for \|Im s\| < 1. Incumbents: math-inc/strongpnt `ZetaZeroFree_p`, mizar/PseudoPrimeLean `exists_zeroFree_all_heights` (log² form) | `LeanClassics.AtlasZeroFree.riemannZeta_ne_zero_of_classical_zero_free_region` | `∃ c : ℝ, 0 < c ∧ ∀ s : ℂ, s ≠ 1 → 1 − c / log (2 + \|Im s\|) < Re s → riemannZeta s ≠ 0` |
| Lindelöf's convexity bound (1908) | `LeanClassics.Lindelof.riemannZeta_convexity_bound`, `riemannZeta_half_convexity_bound` | `∃ C, ∀ σ t, 0 ≤ σ → σ ≤ 1 → 3 ≤ \|t\| → ‖ζ (σ + t·I)‖ ≤ C·\|t\|^((1−σ)/2)·log\|t\|`; on the line, `‖ζ (1/2 + t·I)‖ ≤ C·\|t\|^(1/4)·log\|t\|` |
| Lagarias's criterion (1999), both directions | `LeanClassics.Lagarias.riemannHypothesis_iff_re_logDeriv_xi_pos` | `RiemannHypothesis ↔ ∀ s, 1/2 < Re s → ξ s ≠ 0 → 0 < Re (logDeriv ξ s)`, ξ s = s(s−1)/2·`completedRiemannZeta₀` s + 1/2 |
| Amoroso's criterion, both directions: RH ⇔ h̃(F_N) = O(N^(1/2+ε)) for every ε > 0, F_N = ∏_{n≤N} Φ_n, h̃(F) = (1/2π)∫_{−π}^{π} log⁺\|F_N(e^{iθ})\| dθ; with \|M(N)\| ≤ 4 h̃(F_N) for every N and \|M(n)\| ≤ C n^a (1/2 < a ≤ 1) ⇒ h̃(F_N) ≤ B N^a (three statements) | `LeanClassics.Amoroso.riemannHypothesis_iff_amoroso`, `abs_M_le_four_mul_height`, `height_F_le` | `RiemannHypothesis ↔ ∀ ε : ℝ, 0 < ε → (fun N : ℕ => height (F N)) =O[atTop] fun N : ℕ => (N : ℝ) ^ ((1 : ℝ) / 2 + ε)`, `F N = ∏ n ∈ Finset.Icc 1 N, Polynomial.cyclotomic n ℂ`, `height P = (2 * π)⁻¹ * ∫ θ in (-π)..π, Real.posLog ‖P.eval (exp (θ * I))‖`; `\|M N\| ≤ 4 * height (F N)`, M the Mertens function (real-valued) |
| Sondow–Dumitrescu criterion (2010) | `LeanClassics.Lagarias.riemannHypothesis_iff_strictMonoOn_norm_xi` | `RiemannHypothesis ↔ ∀ t, StrictMonoOn (fun σ => ‖ξ (σ + t·I)‖) (Ioi (1/2))`, same ξ |
| Lagarias (2005), differenced ξ, as RH equivalences (Lagarias proves RH ⇒; the converses are elementary and ours): RH ⇔ \|ξ(s − h)\| < \|ξ(s + h)\| for every h > 0, Re s > 1/2; RH ⇔ every E_h(z) = ξ(1/2 + h − iz), h > 0, is Hermite–Biehler (de Branges); RH ⇔ for every h > 0 and \|c\| = 1 every zero of ξ(s + h) − cξ(s − h) has Re s = 1/2; RH ⇒ the zeros of Lagarias's A_h, B_h lie on the line; the converses need only arbitrarily small h; on Re s = 1/2 the two sides are equal (arXiv:math/0601653; the unconditional |h| ≥ 1/2 case is not formalized) | `LeanClassics.XiDifference.riemannHypothesis_iff_norm_xi_sub_lt`, `riemannHypothesis_iff_hermiteBiehler`, `riemannHypothesis_iff_differenced_zeros`, `re_eq_half_of_A_eq_zero`, `re_eq_half_of_B_eq_zero`, `rh_of_norm_xi_sub_lt`, `rh_of_differenced_zeros`, `norm_xi_sub_eq_norm_xi_add_of_re_eq_half` | `RiemannHypothesis ↔ ∀ h : ℝ, 0 < h → ∀ s : ℂ, 1 / 2 < s.re → ‖ξ (s - h)‖ < ‖ξ (s + h)‖`; `RiemannHypothesis ↔ ∀ h : ℝ, 0 < h → ∀ z : ℂ, 0 < z.im → ‖conj (E h (conj z))‖ < ‖E h z‖`, `E h z = ξ (1 / 2 + h - I * z)`; `RiemannHypothesis ↔ ∀ h : ℝ, 0 < h → ∀ c : ℂ, ‖c‖ = 1 → ∀ s : ℂ, ξ (s + h) = c * ξ (s - h) → s.re = 1 / 2`, same ξ |
| RH ⇒ all zeros of ξ′ lie on the critical line | `LeanClassics.Lagarias.re_eq_half_of_deriv_ξ_eq_zero` | `RiemannHypothesis → deriv ξ s = 0 → s.re = 1/2`, same ξ |
| Hadamard's partial fractions for ξ′/ξ (Davenport ch. 12 (8)) | `LeanClassics.ZeroSum.hasSum_logDeriv_ξ`, `summable_norm_hadamard` | for `ξ s ≠ 0`: `HasSum` over `StripZero` of `(analyticOrderAt riemannZeta ρ).toNat * (1/(s − ρ) + 1/ρ)` to `logDeriv ξ s + (1 + γ/2 − log(4π)/2)`, i.e. ξ′/ξ = B + ∑_ρ m_ρ(1/(s−ρ) + 1/ρ) with B = −(1 + γ/2 − ½ log 4π); the norms are summable |
| Hadamard's product for ξ (Davenport ch. 12 (5)) | `LeanClassics.ZeroSum.hasProd_xi`, `summable_norm_hadamard_factor_sub_one` | for every s: `HasProd` over `Σ ρ : StripZero, Fin (analyticOrderAt riemannZeta ρ).toNat` of `(1 − s/ρ)·exp(s/ρ)` to `2·ξ s·exp((1 + γ/2 − log(4π)/2)·s)`, i.e. ξ(s) = ξ(0)e^{Bs}∏_ρ(1 − s/ρ)e^{s/ρ} with ξ(0) = 1/2; the product converges absolutely |
| Partial fractions for ζ′/ζ (Davenport ch. 12 (17)) | `LeanClassics.ZeroSum.hasSum_logDeriv_riemannZeta`, `logDeriv_riemannZeta_eq` | for `s ≠ 0`, `s ≠ 1`, `ζ s ≠ 0`: `HasSum` over `StripZero` of `(analyticOrderAt riemannZeta ρ).toNat * (1/(s − ρ) + 1/ρ)` to `logDeriv riemannZeta s + 1/s + 1/(s−1) + logDeriv Gammaℝ s + (1 + γ/2 − log(4π)/2)`; and `logDeriv riemannZeta s = logDeriv ξ s − 1/s − 1/(s−1) − logDeriv Gammaℝ s` |
| Hadamard's product for ζ (Davenport ch. 12 (11)) | `LeanClassics.ZeroSum.riemannZeta_eq_hadamard_product` | for `s ≠ 1`: `riemannZeta s = exp((log(2π) − 1 − γ/2)·s) / (2(s − 1)) · (Gamma (s/2 + 1))⁻¹ · ∏'` over `Σ ρ : StripZero, Fin (analyticOrderAt riemannZeta ρ).toNat` of `(1 − s/ρ)·exp(s/ρ)` (with Mathlib's 1/Γ = 0 at poles, this includes the trivial zeros) |
| von Koch (1901): RH ⇒ ψ(x) = x + O(x^(1/2+ε)), and the ψ criterion as an equivalence | `LeanClassics.VonKoch.psi_bound_of_riemannHypothesis`, `riemannHypothesis_iff_psi_bound` | `RiemannHypothesis → ∀ ε > 0, (x ↦ Chebyshev.psi x − x) =O[atTop] (x ↦ x^(1/2+ε))`; and `RiemannHypothesis ↔` the same bound for every `ε > 0` |
| von Koch (1901), sharp form: RH ⇒ ψ(x) = x + O(√x log² x), with an explicit constant for x ≥ 16 (two statements) | `LeanClassics.VonKochSharp.psi_sub_isBigO_of_riemannHypothesis`, `psi_sharp_explicit` | `RiemannHypothesis → (fun x => Chebyshev.psi x - x) =O[atTop] fun x => Real.sqrt x * Real.log x ^ 2`; and `RiemannHypothesis → ∃ C, ∀ x ≥ 16, \|ψ x − x\| ≤ C * (√x * (log x)²)` |
| Under RH: θ(x) = x + O(√x log² x) for all x ≥ 2; von Koch (1901), π(x) = Li(x) + O(√x log x); a prime in (x, x + C√x log² x] for large x, one log factor weaker than Cramér's (1920) √x log x (four statements) | `LeanClassics.PiSharp.theta_sharp_global`, `primeCounting_sharp_explicit`, `primeCounting_sub_Li_isBigO_of_riemannHypothesis`, `exists_prime_between_sharp_of_riemannHypothesis` | `RiemannHypothesis → (fun x => (Nat.primeCounting ⌊x⌋₊ : ℝ) - ∫ t in (2:ℝ)..x, 1 / Real.log t) =O[atTop] fun x => Real.sqrt x * Real.log x`; `RiemannHypothesis → ∃ C, ∀ᶠ x in atTop, ∃ p : ℕ, p.Prime ∧ x < p ∧ (p : ℝ) ≤ x + C * (Real.sqrt x * Real.log x ^ 2)`; the explicit forms for x ≥ 2 |
| von Koch's criteria in sharp form: RH ⇔ ψ(x) = x + O(√x log² x), RH ⇔ θ(x) = x + O(√x log² x), RH ⇔ π(x) = Li(x) + O(√x log x) (three statements) | `LeanClassics.SharpIff.riemannHypothesis_iff_psi_sharp`, `riemannHypothesis_iff_theta_sharp`, `riemannHypothesis_iff_primeCounting_sharp` | `RiemannHypothesis ↔ (x ↦ Chebyshev.psi x − x) =O[atTop] (x ↦ √x * Real.log x ^ 2)`; the same with `Chebyshev.theta`; `RiemannHypothesis ↔ (x ↦ (Nat.primeCounting ⌊x⌋₊ : ℝ) − ∫ t in (2 : ℝ)..x, 1 / Real.log t) =O[atTop] (x ↦ √x * Real.log x)` |
| RH ⇔ ψ₁(x) = ∑_{n≤x} Λ(n)(x − n) = x²/2 + O(x^(3/2+ε)) for every ε > 0, the integrated ψ criterion (three statements) | `LeanClassics.PsiOne.psi1_bound_of_riemannHypothesis`, `riemannHypothesis_of_psi1_bound`, `riemannHypothesis_iff_psi1_bound` | `RiemannHypothesis ↔ ∀ ε : ℝ, 0 < ε → (x ↦ psi1 x − x ^ 2 / 2) =O[atTop] (x ↦ x ^ (3/2 + ε))`, `psi1 x = ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, Λ n * (x − n)` (`PsiOneIntegral.psi1_eq_integral` identifies it with ∫₀ˣ ψ); the other two are its directions |
| ψ₁(x) = ∑_{n≤x} Λ(n)(x − n) = ∫₀ˣ ψ(t) dt for x ≥ 0, and RH ⇔ ∫₀ˣ ψ(t) dt = x²/2 + O(x^(3/2+ε)) for every ε > 0 (two statements) | `LeanClassics.PsiOneIntegral.psi1_eq_integral`, `riemannHypothesis_iff_integral_psi_bound` | `0 ≤ x → psi1 x = ∫ t in (0 : ℝ)..x, Chebyshev.psi t`, `RiemannHypothesis ↔ ∀ ε : ℝ, 0 < ε → (x ↦ (∫ t in (0 : ℝ)..x, Chebyshev.psi t) − x ^ 2 / 2) =O[atTop] (x ↦ x ^ (3/2 + ε))` |
| RH ⇔ θ(x) = x + O(x^(1/2+ε)) | `LeanClassics.PiCriterion.riemannHypothesis_iff_theta_bound` | `RiemannHypothesis ↔ ∀ ε > 0, (x ↦ Chebyshev.theta x − x) =O[atTop] (x ↦ x^(1/2+ε))` |
| RH ⇔ π(x) = Li(x) + O(x^(1/2+ε)) | `LeanClassics.PiCriterion.riemannHypothesis_iff_primeCounting_bound` | `RiemannHypothesis ↔ ∀ ε > 0, (x ↦ (Nat.primeCounting ⌊x⌋₊ : ℝ) − ∫ t in 2..x, 1 / Real.log t) =O[atTop] (x ↦ x^(1/2+ε))` (Li is the offset integral from 2, written out in the statement) |
| Ω-theorem for ψ (Landau): ψ(x) − x is not O(x^α) for any α < 1/2 | `LeanClassics.PsiOmega.psi_sub_not_isBigO` | `α < 1/2 → ¬ (x ↦ Chebyshev.psi x − x) =O[atTop] (x ↦ x^α)` |
| ψ(n) − n changes sign infinitely often (unconditional; the stronger Ω±(√x) form is `PsiSchmidt` below), and ε(ψ(n) − n) ≥ 0 for all n ≥ N₀ is impossible for ε ≠ 0 (two statements) | `LeanClassics.PsiSign.psi_sub_sign_change`, `not_eventually_sign` | `(∃ᶠ n : ℕ in atTop, Chebyshev.psi n < n) ∧ (∃ᶠ n : ℕ in atTop, (n : ℝ) < Chebyshev.psi n)`, `ε ≠ 0 → (∀ n, N₀ ≤ n → 0 ≤ ε * (Chebyshev.psi n − n)) → False` |
| Ω± for ψ: for 0 ≤ θ < 1/2 and every real c, ψ(n) − n > c n^θ and ψ(n) − n < −c n^θ each hold for infinitely many n (unconditional; Ω±(√x) is `PsiSchmidt`), and c n^θ + ε(ψ(n) − n) ≥ 0 for all n ≥ N₀ is impossible for ε ≠ 0 (two statements) | `LeanClassics.PsiOmegaPM.psi_sub_omega_pm`, `not_eventually_bound` | `0 ≤ θ → θ < 1/2 → (∃ᶠ n : ℕ in atTop, c * n ^ θ < Chebyshev.psi n − n) ∧ (∃ᶠ n : ℕ in atTop, Chebyshev.psi n − n < −(c * n ^ θ))`, `ε ≠ 0 → 0 ≤ θ → θ < 1/2 → (∀ n, N₀ ≤ n → 0 ≤ c * n ^ θ + ε * (Chebyshev.psi n − n)) → False` |
| E. Schmidt (1903), ψ(x) − x = Ω±(√x): for some c > 0, ψ(n) − n > c√n and ψ(n) − n < −c√n each for infinitely many n; any c with 0 ≤ c < 1/\|ρ\| works, ρ a zero of ζ on the critical line; a bound c√n + ε(ψ(n) − n) ≥ 0 for all n ≥ N₀ forces \|ε\| ≤ \|c\|\|ρ\| (four statements) | `LeanClassics.PsiSchmidt.psi_sub_omega_pm_sqrt`, `psi_sub_omega_pm_sqrt_of_zero`, `not_eventually_bound`, `abs_le_of_bound` | `∃ c : ℝ, 0 < c ∧ (∃ᶠ n : ℕ in atTop, c * n ^ (1/2 : ℝ) < Chebyshev.psi n − n) ∧ (∃ᶠ n : ℕ in atTop, Chebyshev.psi n − n < −(c * n ^ (1/2 : ℝ)))`; `riemannZeta ρ = 0 → ρ.re = 1/2 → 0 ≤ c → c * ‖ρ‖ < 1 → …` |
| θ(x) − x = Ω₋(√x): for every c < 1, θ(n) − n < −c√n for infinitely many n; any c < c′ + 1 works when 0 ≤ c′ and c′\|ρ\| < 1 for a zero ρ of ζ on the critical line, so some c > 1 works (three statements; unconditional) | `LeanClassics.ThetaSchmidt.theta_sub_lt_neg_sqrt`, `theta_sub_omega_minus_sqrt_of_zero`, `theta_sub_omega_minus_sqrt` | `c < 1 → ∃ᶠ n : ℕ in atTop, Chebyshev.theta n − n < −(c * n ^ (1/2 : ℝ))`; `riemannZeta ρ = 0 → ρ.re = 1/2 → 0 ≤ c′ → c′ * ‖ρ‖ < 1 → c < c′ + 1 → …`; `∃ c : ℝ, 1 < c ∧ …` |
| Ω-theorem for the Mertens function: M(n) is not O(n^α) for any α < 1/2 | `LeanClassics.MertensOmega.mertens_not_isBigO` | `α < 1/2 → ¬ (n ↦ ∑ k ∈ Finset.Icc 1 n, (μ k : ℂ)) =O[atTop] (n ↦ (n : ℝ)^α)` |
| The Mertens function changes sign infinitely often: M(n) < 0 for infinitely many n and M(n) > 0 for infinitely many n, and ε·M(n) ≥ 0 for all n ≥ N₀ is impossible for ε ≠ 0 (two statements) | `LeanClassics.MertensSign.mertens_sign_change`, `not_eventually_sign` | `(∃ᶠ n : ℕ in atTop, ∑ k ∈ Finset.Icc 1 n, (μ k : ℝ) < 0) ∧ (∃ᶠ n : ℕ in atTop, 0 < ∑ k ∈ Finset.Icc 1 n, (μ k : ℝ))`, `ε ≠ 0 → (∀ n, N₀ ≤ n → 0 ≤ ε * ∑ k ∈ Finset.Icc 1 n, (μ k : ℝ)) → False` |
| M(n) = Ω±(n^θ) for every θ < 1/2: for 0 ≤ θ < 1/2 and every real c, M(n) > c n^θ and M(n) < −c n^θ each hold for infinitely many n (unconditional; Ω±(√n) is `MertensSchmidt`), and c n^θ + ε M(n) ≥ 0 for all n ≥ N₀ is impossible for ε ≠ 0 (two statements) | `LeanClassics.MertensOmegaPM.mertens_omega_pm`, `not_eventually_bound` | `0 ≤ θ → θ < 1/2 → (∃ᶠ n : ℕ in atTop, c * n ^ θ < ∑ k ∈ Finset.Icc 1 n, (μ k : ℝ)) ∧ (∃ᶠ n : ℕ in atTop, ∑ k ∈ Finset.Icc 1 n, (μ k : ℝ) < −(c * n ^ θ))`, `ε ≠ 0 → 0 ≤ θ → θ < 1/2 → (∀ n, N₀ ≤ n → 0 ≤ c * n ^ θ + ε * ∑ k ∈ Finset.Icc 1 n, (μ k : ℝ)) → False` |
| M(x) = Ω±(√x): for some c > 0, M(n) > c√n and M(n) < −c√n each for infinitely many n; any c with 0 ≤ c and c\|ρ\|\|ζ′(ρ)\| < 1 works, ρ a simple zero of ζ on the critical line; a bound c√n + ε M(n) ≥ 0 for all n ≥ N₀ forces \|ε\| ≤ \|c\|\|ρ\|\|ζ′(ρ)\| (four statements) | `LeanClassics.MertensSchmidt.mertens_omega_pm_sqrt`, `mertens_omega_pm_sqrt_of_simple_zero`, `not_eventually_bound`, `abs_le_of_bound` | `∃ c : ℝ, 0 < c ∧ (∃ᶠ n : ℕ in atTop, c * n ^ (1/2 : ℝ) < ∑ k ∈ Finset.Icc 1 n, (μ k : ℝ)) ∧ (∃ᶠ n : ℕ in atTop, ∑ k ∈ Finset.Icc 1 n, (μ k : ℝ) < −(c * n ^ (1/2 : ℝ)))`; `analyticOrderAt riemannZeta ρ = 1 → ρ.re = 1/2 → 0 ≤ c → c * ‖ρ‖ * ‖deriv riemannZeta ρ‖ < 1 → …` |
| Ω± from any zero: if ζ(ρ) = 0 and 0 ≤ θ < Re ρ, then for every real c, ψ(n) − n and M(n) each exceed c n^θ for infinitely many n and are below −c n^θ for infinitely many n; c n^θ + ε(ψ(n) − n) ≥ 0, or c n^θ + ε M(n) ≥ 0, for all n ≥ N₀ is impossible for ε ≠ 0 (four statements) | `LeanClassics.OmegaOfZero.psi_sub_omega_pm_of_zero`, `mertens_omega_pm_of_zero`, `psi_not_eventually_bound_of_zero`, `mertens_not_eventually_bound_of_zero` | `riemannZeta ρ = 0 → 0 ≤ θ → θ < ρ.re → (∃ᶠ n : ℕ in atTop, c * n ^ θ < Chebyshev.psi n − n) ∧ (∃ᶠ n : ℕ in atTop, Chebyshev.psi n − n < −(c * n ^ θ))`, and the same for `∑ k ∈ Finset.Icc 1 n, (μ k : ℝ)` |
| Zeros in a unit window: N(T+1) − N(T) = O(log T) | `LeanClassics.ShortWindow.zeroCount_add_one_sub_le` | `∃ C T₀, ∀ T ≥ T₀,` (count of `ρ` with `ζ ρ = 0`, `0 < Re ρ < 1`, `0 < Im ρ ≤ T + 1`, by `analyticOrderAt` multiplicity) − (same with `Im ρ ≤ T`) `≤ C · log T` |
| Mertens' first theorem over primes: ∑_{p≤x} log p/p = log x + O(1) | `LeanClassics.MertensSecond.sum_log_div_prime_sub_log_isBigO` | `(x ↦ ∑ p ∈ Finset.Icc 0 ⌊x⌋₊ with p.Prime, Real.log p / p − Real.log x) =O[atTop] (fun _ ↦ 1)` |
| Mertens' second theorem: ∑_{p≤x} 1/p = log log x + B + O(1/log x) | `LeanClassics.MertensSecond.sum_inv_prime_sub_log_log_isBigO` | `∃ B, (x ↦ ∑ p ∈ Finset.Icc 0 ⌊x⌋₊ with p.Prime, 1/p − Real.log (Real.log x) − B) =O[atTop] (x ↦ 1 / Real.log x)` (B is identified by the next two rows) |
| Mertens' second theorem, explicit form | `LeanClassics.MertensSecond.sum_inv_prime_explicit` | `∃ B K, 0 ≤ K ∧ ∀ x ≥ 2, \|∑ p ∈ Finset.Icc 0 ⌊x⌋₊ with p.Prime, 1/p − Real.log (Real.log x) − B\| ≤ K / Real.log x` |
| Mertens' constant: ∑_{p≤x} 1/p − log log x → γ + ∑_p (log(1 − 1/p) + 1/p) | `LeanClassics.MertensThird.tendsto_sum_inv_prime_sub_log_log` | `Tendsto (x ↦ ∑ p ∈ Finset.Icc 0 ⌊x⌋₊ with p.Prime, 1/p − Real.log (Real.log x)) atTop (𝓝 (γ + ∑' n, if n.Prime then Real.log (1 − 1/n) + 1/n else 0))` (γ = `Real.eulerMascheroniConstant`) |
| Mertens' third theorem: ∏_{p≤x} (1 − 1/p)⁻¹ ~ e^γ log x | `LeanClassics.MertensThird.tendsto_prod_div_log` | `Tendsto (x ↦ (∏ p ∈ Finset.Icc 0 ⌊x⌋₊ with p.Prime, (1 − 1/p)⁻¹) / Real.log x) atTop (𝓝 (Real.exp γ))` |
| Prime number theorem with error: θ(x) = x + O(x·exp(−c (log x)^{1/10})) | `LeanClassics.PNT.theta_sub_isBigO` | `∃ c > 0, (x ↦ Chebyshev.theta x − x) =O[atTop] (x ↦ x * PNT.f c x)`, `PNT.f c x = Real.exp (−c * Real.log x ^ (1/10))` |
| π(x) = Li(x) + O(x·exp(−c (log x)^{1/10})) | `LeanClassics.PNT.primeCounting_sub_Li_isBigO` | `∃ c > 0, (x ↦ (Nat.primeCounting ⌊x⌋₊ : ℝ) − ∫ t in (2:ℝ)..x, 1 / Real.log t) =O[atTop] (x ↦ x * PNT.f c x)` |
| ψ(x) ~ x and θ(x) ~ x | `LeanClassics.PNT.psi_isEquivalent`, `theta_isEquivalent` | `Chebyshev.psi ~[atTop] id`; `Chebyshev.theta ~[atTop] id` |
| Prime number theorem: π(x) ~ x/log x | `LeanClassics.PNT.primeCounting_isEquivalent` | `(x ↦ (Nat.primeCounting ⌊x⌋₊ : ℝ)) ~[atTop] (x ↦ x / Real.log x)` |
| The n-th prime: p_n ~ n log n | `LeanClassics.PNT.nth_prime_isEquivalent` | `(n ↦ (Nat.nth Nat.Prime n : ℝ)) ~[atTop] (n ↦ n * Real.log n)` (p_0 = 2) |
| Landau (1899): M(x) = o(x) | `LeanClassics.Landau.mertens_isLittleO` | `(N ↦ ∑ n ∈ Finset.Icc 1 N, (μ n : ℝ)) =o[atTop] (N ↦ (N : ℝ))` |
| L(x) = o(x) and ∑ λ(n)/n = 0, the Liouville forms of M(x) = o(x) and ∑ μ(n)/n = 0 (two statements) | `LeanClassics.LiouvilleLandau.liouville_isLittleO`, `tendsto_sum_liouville_div` | `(N ↦ ∑ n ∈ Finset.Icc 1 N, (liouville n : ℝ)) =o[atTop] (N ↦ (N : ℝ))`; `Tendsto (N ↦ ∑ n ∈ Finset.Icc 1 N, (liouville n : ℝ) / n) atTop (𝓝 0)` |
| \|∑_{n≤N} μ(n)/n\| ≤ 1 for every N, and ∑_{d≤N} λ(d)⌊N/d⌋ = ⌊√N⌋ (two statements) | `LeanClassics.MoebiusBound.abs_sum_moebius_div_le_one`, `sum_liouville_floor` | `\|∑ n ∈ Finset.Icc 1 N, (μ n : ℝ) / n\| ≤ 1`; `∑ d ∈ Finset.Icc 1 N, (liouville d : ℤ) * ((N / d : ℕ) : ℤ) = (Nat.sqrt N : ℤ)` |
| von Mangoldt (1897): ∑ μ(n)/n = 0 | `LeanClassics.MoebiusSum.tendsto_sum_moebius_div` | `Tendsto (N ↦ ∑ n ∈ Finset.Icc 1 N, (μ n : ℝ) / n) atTop (𝓝 0)` |
| Littlewood (1912): RH ⇒ Lindelöf hypothesis | `LeanClassics.RHLindelof.lindelof_of_riemannHypothesis` | `RiemannHypothesis → ∀ ε : ℝ, 0 < ε → ∃ C, ∀ t : ℝ, 3 ≤ \|t\| → ‖ζ (1/2 + t·I)‖ ≤ C·\|t\|^ε` |
| Littlewood (1912), Titchmarsh §14.2: under RH, ζ and 1/ζ are O(\|t\|^ε) on Re s = σ, 1/2 < σ ≤ 1 | `LeanClassics.RHZetaBounds.zeta_and_inv_bound_of_riemannHypothesis` | `RiemannHypothesis → 1/2 < σ → σ ≤ 1 → 0 < ε → ∃ C, ∀ t : ℝ, 3 ≤ \|t\| → ‖ζ (σ + t·I)‖ ≤ C·\|t\|^ε ∧ ‖ζ (σ + t·I)‖⁻¹ ≤ C·\|t\|^ε` |
| Under RH, for 1/2 < σ < 1 and ε > 0: \|ζ(σ+it)\| ≤ exp(C (log t)^{2−2σ+ε}) and \|ζ(σ+it)\|⁻¹ ≤ exp(C (log t)^{2−2σ+ε}) for all large t, the bound on log\|ζ\| in Titchmarsh §14.2 (the bound on arg ζ is `RHArgBound` below) | `LeanClassics.RHLogBound.zeta_exp_bound_of_riemannHypothesis` | `RiemannHypothesis → 1/2 < σ → σ < 1 → 0 < ε → ∃ C T, ∀ t, T ≤ t → ‖ζ (σ + t·I)‖ ≤ exp (C · log t ^ (2 − 2σ + ε)) ∧ ‖ζ (σ + t·I)‖⁻¹ ≤ exp (C · log t ^ (2 − 2σ + ε))` |
| Under RH, for 1/2 < σ < 1 and ε > 0: \|ζ′(σ+it)/ζ(σ+it)\| ≤ C (log t)^{2−2σ+ε} for all large t | `LeanClassics.RHLogDeriv.logDeriv_bound_of_riemannHypothesis` | `RiemannHypothesis → 1/2 < σ → σ < 1 → 0 < ε → ∃ C T, ∀ t, T ≤ t → ‖deriv riemannZeta (σ + t·I) / riemannZeta (σ + t·I)‖ ≤ C · log t ^ (2 − 2σ + ε)` |
| Both bounds above uniformly in σ: under RH, for σ₀ > 1/2 and ε > 0 there are C, T with \|ζ(σ+it)\|^{±1} ≤ exp(C (log t)^{2−2σ+ε}) and \|ζ′(σ+it)/ζ(σ+it)\| ≤ C (log t)^{2−2σ+ε} for all σ₀ ≤ σ ≤ 1 and t ≥ T (two statements) | `LeanClassics.RHLogUniform.zeta_exp_bound_uniform`, `logDeriv_bound_uniform` | `RiemannHypothesis → 1/2 < σ₀ → 0 < ε → ∃ C T, ∀ σ, σ₀ ≤ σ → σ ≤ 1 → ∀ t, T ≤ t → ‖ζ (σ + t·I)‖ ≤ exp (C · log t ^ (2 − 2σ + ε)) ∧ ‖ζ (σ + t·I)‖⁻¹ ≤ exp (C · log t ^ (2 − 2σ + ε))`; the same with `‖deriv riemannZeta (σ + t·I) / riemannZeta (σ + t·I)‖ ≤ C · log t ^ (2 − 2σ + ε)` |
| Under RH, the continuous variation of log ζ(u + it) from u = 2 to u = σ (whose imaginary part is the change of arg ζ) is O((log t)^{2−2σ+ε}): for σ₀ > 1/2 and ε > 0 there are C, T such that for all σ₀ ≤ σ ≤ 1 and t ≥ T some continuous L on [σ, 2] has exp(L u) = ζ(u + it) and \|L σ − L 2\| ≤ C (log t)^{2−2σ+ε}; also for fixed 1/2 < σ < 1 (two statements) | `LeanClassics.RHArgBound.log_variation_uniform`, `log_variation_of_riemannHypothesis` | `RiemannHypothesis → 1/2 < σ₀ → 0 < ε → ∃ C T, ∀ σ, σ₀ ≤ σ → σ ≤ 1 → ∀ t, T ≤ t → ∃ L : ℝ → ℂ, ContinuousOn L (Icc σ 2) ∧ (∀ u ∈ Icc σ 2, exp (L u) = ζ (u + t·I)) ∧ ‖L σ − L 2‖ ≤ C · log t ^ (2 − 2σ + ε)` |
| Littlewood (1912): under RH, on the 1-line \|ζ(1+it)\|^{±1} = O(log log \|t\|) and \|ζ′/ζ(1+it)\| = O(log log \|t\|) (four statements, t ≥ T and \|t\| ≥ T) | `LeanClassics.LittlewoodOne.zeta_one_line_of_riemannHypothesis`, `logDeriv_one_line_of_riemannHypothesis`, `zeta_one_line_abs_of_riemannHypothesis`, `logDeriv_one_line_abs_of_riemannHypothesis` | `RiemannHypothesis → ∃ C T, ∀ t, T ≤ t → ‖ζ (1 + t·I)‖ ≤ C · log (log t) ∧ ‖ζ (1 + t·I)‖⁻¹ ≤ C · log (log t)`; `RiemannHypothesis → ∃ C T, ∀ t, T ≤ t → ‖deriv riemannZeta (1 + t·I) / riemannZeta (1 + t·I)‖ ≤ C · log (log t)`; the `_abs_` forms with `T ≤ \|t\|` and `log (log \|t\|)` |
| Littlewood (1925/1928, Proc. LMS (2) 24 and 27), sharp constants: under RH, \|ζ(1+it)\| ≤ (2e^γ+ε) log log \|t\| and 1/\|ζ(1+it)\| ≤ (12e^γ/π²+ε) log log \|t\| for \|t\| large (two statements; the proof is a smoothed Perron formula plus Mertens' third theorem, not Littlewood's; his Ω-results showing the constants are best possible are not proved) | `LeanClassics.LittlewoodSharp.zeta_one_line_sharp`, `zeta_one_line_sharp_abs` | `RiemannHypothesis → 0 < ε → ∃ T, ∀ t, T ≤ t → ‖ζ (1 + t·I)‖ ≤ (2·exp γ + ε)·log (log t) ∧ ‖ζ (1 + t·I)‖⁻¹ ≤ (12·exp γ/π² + ε)·log (log t)`; the `_abs` form with `T ≤ \|t\|` and `log (log \|t\|)`. Supporting lemmas: `perron_error`, `log_norm_zeta_approx`, `R_bounds`, `zeta_one_line_of_gt_two` |
| Littlewood (1926/1928), Ω-results on the 1-line (the constants of the sharp bounds are best possible up to the factor 2): unconditionally, \|ζ(1+it)\| ≥ (e^γ−ε) log log t and 1/\|ζ(1+it)\| ≥ (6e^γ/π²−ε) log log t for arbitrarily large t (two statements; unconditional; the proof is a multidimensional Fejér-kernel Kronecker argument at σ = 1 + δ plus ζ′ = O(log² t) to reach the 1-line, not Littlewood's) | `LeanClassics.LittlewoodOmega.zeta_one_line_omega`, `inv_zeta_one_line_omega` | `0 < ε → ∃ᶠ t in atTop, (exp γ − ε)·log (log t) ≤ ‖ζ (1 + t·I)‖`; `0 < ε → ∃ᶠ t in atTop, (6·exp γ/π² − ε)·log (log t) ≤ ‖ζ (1 + t·I)‖⁻¹`. Supporting lemmas: `mean_one` (Fejér-product mean value), `core_sigma`, `transfer` |
| Unconditional: for σ > 1, ε > 0 and any T, some t ≥ T has \|ζ(σ + it) − ζ(σ)\| < ε (so sup_{t ≥ T} \|ζ(σ + it)\| = \|ζ(σ)\|); hence ζ is unbounded on {Re s > 1, Im s ≥ T} for every T (two statements) | `LeanClassics.ZetaNearReal.exists_norm_zeta_sub_lt`, `zeta_unbounded` | `1 < σ → 0 < ε → ∀ T, ∃ t, T ≤ t ∧ ‖ζ (σ + t·I) − ζ σ‖ < ε`; `∀ M T, ∃ s, 1 < s.re ∧ T ≤ s.im ∧ M ≤ ‖ζ s‖` |
| Unconditional: for σ > 1, \|ζ(2σ)\| ≤ \|ζ(σ + it)\|·\|ζ(σ)\|, so ζ(2σ)/ζ(σ) ≤ \|ζ(σ + it)\| (two statements; with `ZetaNearReal.norm_zeta_le`, ζ(2σ)/ζ(σ) ≤ \|ζ(σ + it)\| ≤ ζ(σ)) | `LeanClassics.ZetaLowerBound.norm_zeta_two_mul_le`, `div_le_norm_zeta` | `1 < σ → ‖ζ (2σ)‖ ≤ ‖ζ (σ + t·I)‖ · ‖ζ σ‖`; `1 < σ → ‖ζ (2σ)‖ / ‖ζ σ‖ ≤ ‖ζ (σ + t·I)‖` |
| Unconditional: for σ > 1, \|ζ′/ζ(σ + it)\| ≤ \|ζ′/ζ(σ)\| (from Mathlib's −ζ′/ζ = Σ Λ(n) n^{−s}) | `LeanClassics.ZetaLogDerivReal.norm_logDeriv_le` | `1 < σ → ‖ζ' (σ + t·I) / ζ (σ + t·I)‖ ≤ ‖ζ' σ / ζ σ‖` |
| Unconditional: for real σ > 1, 1/(σ − 1) ≤ \|ζ(σ)\| ≤ σ/(σ − 1) (two statements) | `LeanClassics.ZetaRealBounds.one_div_sub_one_le_norm_zeta`, `norm_zeta_le_div_sub_one` | `1 < σ → 1 / (σ - 1) ≤ ‖ζ σ‖`; `1 < σ → ‖ζ σ‖ ≤ σ / (σ - 1)` |
| Unconditional: for σ > 1, 1/\|ζ(σ + it)\| ≤ \|ζ(σ)\| ≤ σ/(σ − 1) (two statements) | `LeanClassics.ZetaInvBound.norm_inv_zeta_le`, `norm_inv_zeta_le_div` | `1 < σ → ‖ζ (σ + t·I)‖⁻¹ ≤ ‖ζ σ‖`; `1 < σ → ‖ζ (σ + t·I)‖⁻¹ ≤ σ / (σ - 1)` |
| Unconditional: for σ > 1, (1/T) ∫₀ᵀ \|ζ(σ + it)\|² dt → \|ζ(2σ)\|; in general (1/T) ∫₀ᵀ \|∑ aₙ e^{iλₙt}\|² dt → ∑ \|aₙ\|² for ∑ \|aₙ\| < ∞ and distinct real λₙ (two statements) | `LeanClassics.ZetaMeanSquare.tendsto_mean_sq_zeta`, `tendsto_mean_sq` | `1 < σ → Tendsto (fun T => 1 / T * ∫ t in 0..T, ‖ζ (σ + t·I)‖ ^ 2) atTop (𝓝 ‖ζ (2σ)‖)` |
| Unconditional: for σ > 1, (1/T) ∫₀ᵀ \|1/ζ(σ + it)\|² dt → ∑ μ(n)² n^{−2σ} = \|ζ(2σ)\|/\|ζ(4σ)\|, with ∑ μ(n)² n^{−s} = ζ(s)/ζ(2s) for Re s > 1 (three statements) | `LeanClassics.ZetaInvMeanSquare.tendsto_mean_sq_inv_zeta`, `tendsto_mean_sq_inv_zeta'`, `tsum_moebius_sq` | `1 < σ → Tendsto (fun T => 1 / T * ∫ t in 0..T, ‖(ζ (σ + t·I))⁻¹‖ ^ 2) atTop (𝓝 (‖ζ (2σ)‖ / ‖ζ (4σ)‖))`; `1 < s.re → ∑' n, μ n ^ 2 * n ^ (-s) = ζ s / ζ (2 * s)` |
| Unconditional: for σ > 1, (1/T) ∫₀ᵀ \|ζ(σ + it)\|⁴ dt → ∑ d(n)² n^{−2σ} = \|ζ(2σ)\|⁴/\|ζ(4σ)\|, with ∑ d(n)² n^{−s} = ζ(s)⁴/ζ(2s) proved for Re s > 2 only (three statements) | `LeanClassics.ZetaFourthMoment.tendsto_mean_fourth_zeta`, `tendsto_mean_fourth_zeta'`, `tsum_sigma_zero_sq` | `1 < σ → Tendsto (fun T => 1 / T * ∫ t in 0..T, ‖ζ (σ + t·I)‖ ^ 4) atTop (𝓝 (‖ζ (2σ)‖ ^ 4 / ‖ζ (4σ)‖))`; `2 < s.re → ∑' n, σ₀ n ^ 2 * n ^ (-s) = ζ s ^ 4 / ζ (2 * s)` |
| Unconditional: for σ > 1, (1/T) ∫₀ᵀ \|ζ′/ζ(σ + it)\|² dt → ∑ Λ(n)² n^{−2σ} | `LeanClassics.ZetaLogDerivMeanSquare.tendsto_mean_sq_logDeriv_zeta` | `1 < σ → Tendsto (fun T => 1 / T * ∫ t in 0..T, ‖ζ' (σ + t·I) / ζ (σ + t·I)‖ ^ 2) atTop (𝓝 (∑' n, Λ (n + 1) ^ 2 * ((n + 1) ^ (-σ)) ^ 2))` |
| Unconditional: for σ > 1, (1/T) ∫₀ᵀ ζ(σ + it) dt → 1, (1/T) ∫₀ᵀ 1/ζ(σ + it) dt → 1 and (1/T) ∫₀ᵀ ζ′/ζ(σ + it) dt → 0; in general (1/T) ∫₀ᵀ ∑ aₙ e^{iλₙt} dt → a₀ when λ₀ = 0 and λₙ ≠ 0 otherwise (four statements) | `LeanClassics.ZetaMeanValue.tendsto_mean_zeta`, `tendsto_mean_inv_zeta`, `tendsto_mean_logDeriv_zeta`, `tendsto_mean` | `1 < σ → Tendsto (fun T => (1 / T) * ∫ t in 0..T, ζ (σ + t·I)) atTop (𝓝 1)` |
| Unconditional: Dirichlet's divisor problem with an explicit constant, \|∑_{n ≤ N} d(n) − N log N − (2γ − 1)N\| ≤ 10√N for N ≥ 1, and the hyperbola identity ∑_{a ≤ N} ⌊N/a⌋ + M² = 2 ∑_{a ≤ M} ⌊N/a⌋ for M = ⌊√N⌋ (two statements) | `LeanClassics.DivisorProblem.abs_sum_sigma_zero_sub_le`, `hyperbola` | `1 ≤ N → \|∑ n ∈ Ioc 0 N, σ₀ n − (N log N + (2γ − 1) N)\| ≤ 10 √N` |
| Unconditional: the number of squarefree n ≤ N is 6N/π² + O(√N), with \|#{n ≤ N squarefree} − 6N/π²\| ≤ 5√N for N ≥ 1; also μ(n)² = ∑_{d² ∣ n} μ(d) and ∑ μ(d)/d² = 6/π² (three statements) | `LeanClassics.SquarefreeCount.abs_card_squarefree_sub_le`, `sum_moebius_sq_dvd`, `tsum_moebius_div_sq` | `1 ≤ N → \|#{n ∈ Ioc 0 N \| Squarefree n} − 6 N / π ^ 2\| ≤ 5 √N` |
| Unconditional: the totient sum is 3N²/π² + O(N log N), with \|∑_{n ≤ N} φ(n) − 3N²/π²\| ≤ N(log N + 1) for N ≥ 1; also ∑_{n ≤ N} φ(n) = ∑_{a ≤ N} μ(a) ∑_{b ≤ N/a} b (two statements) | `LeanClassics.TotientSum.abs_sum_totient_sub_le`, `sum_totient_eq` | `1 ≤ N → \|∑ n ∈ Ioc 0 N, φ n − 3 N ^ 2 / π ^ 2\| ≤ N (log N + 1)` |
| Unconditional: the sum of divisors σ(n) = ∑_{d ∣ n} d has average π²N/12, with \|∑_{n ≤ N} σ(n) − π²N²/12\| ≤ N(log N + 1) for N ≥ 1; also ∑_{n ≤ N} σ(n) = ∑_{a ≤ N} ∑_{b ≤ N/a} b (two statements) | `LeanClassics.SigmaSum.abs_sum_sigma_one_sub_le`, `sum_sigma_one_eq` | `1 ≤ N → \|∑ n ∈ Ioc 0 N, σ 1 n − π ^ 2 N ^ 2 / 12\| ≤ N (log N + 1)` |
| Unconditional: \|∑_{n ≤ N} φ(n)/n − 6N/π²\| ≤ log N + 2 and \|∑_{n ≤ N} σ(n)/n − π²N/6\| ≤ log N + 2 for N ≥ 1, with φ(n)/n = ∑_{d ∣ n} μ(d)/d and σ(n)/n = ∑_{d ∣ n} 1/d for n ≥ 1 (four statements) | `LeanClassics.RatioSums.abs_sum_totient_div_sub_le`, `abs_sum_sigma_div_sub_le`, `totient_div_eq`, `sigma_div_eq` | `1 ≤ N → \|∑ n ∈ Ioc 0 N, φ n / n − 6 N / π ^ 2\| ≤ log N + 2` |
| Unconditional: the number of coprime pairs (a, b) with 1 ≤ a, b ≤ N is 6N²/π² + O(N log N), with \|#{coprime pairs} − 6N²/π²\| ≤ N(2 log N + 3) for N ≥ 1; also #{coprime pairs} = ∑_{d ≤ N} μ(d) ⌊N/d⌋² (two statements) | `LeanClassics.CoprimePairs.abs_card_coprime_sub_le`, `card_coprime_eq` | `1 ≤ N → \|#{p ∈ Ioc 0 N ×ˢ Ioc 0 N \| Coprime p.1 p.2} − 6 N ^ 2 / π ^ 2\| ≤ N (2 log N + 3)` |
| Unconditional: the average number of distinct prime factors, ∑_{n ≤ N} ω(n) = N log log N + BN + O(N/log N) for N ≥ 2 with explicit-form error, where B is the constant of Mertens' second theorem above; also ∑_{n ≤ N} ω(n) = ∑_{p ≤ N} ⌊N/p⌋ and π(N) ≤ (2 log 4 + 2)N/log N for N ≥ 2 (three statements) | `LeanClassics.OmegaSum.abs_sum_omega_sub_le`, `sum_omega_eq`, `primeCounting_le` | `∃ B K, 0 ≤ K ∧ ∀ N ≥ 2, \|∑ n ∈ Ioc 0 N, ω n − N log log N − B N\| ≤ K N / log N` |
| Unconditional: ∑_{n ≤ N} φ(n)/n² = (6/π²) log N + O(1) for N ≥ 1, with the constant π²/6 + 1 + ∑' log d/d²; also ∑_{n ≤ N} φ(n)/n² = ∑_{d ≤ N} (μ(d)/d²) H(⌊N/d⌋) with H the harmonic numbers (two statements) | `LeanClassics.TotientLogSum.abs_sum_totient_div_sq_sub_le`, `sum_totient_div_sq_eq` | `∃ C, ∀ N ≥ 1, \|∑ n ∈ Ioc 0 N, φ n / n ^ 2 − 6 / π ^ 2 · log N\| ≤ C` |
| Unconditional: ∑_{n ≤ N} σ(n)/n² = (π²/6) log N + O(1) for N ≥ 1, with the constant π²/6 + 1 + ∑' log d/d²; also ∑_{n ≤ N} σ(n)/n² = ∑_{d ≤ N} (1/d²) H(⌊N/d⌋) (two statements) | `LeanClassics.SigmaLogSum.abs_sum_sigma_div_sq_sub_le`, `sum_sigma_div_sq_eq` | `∃ C, ∀ N ≥ 1, \|∑ n ∈ Ioc 0 N, σ 1 n / n ^ 2 − π ^ 2 / 6 · log N\| ≤ C` |
| Unconditional: Chebyshev's identity ∑_{d ≤ N} Λ(d)⌊N/d⌋ = log N! for every N; \|∑_{d ≤ N} Λ(d)⌊N/d⌋ − N log N\| ≤ N and log N − 1 ≤ ∑_{d ≤ N} Λ(d)/d for N ≥ 1 (the last is one-sided; three statements) | `LeanClassics.ChebyshevIdentity.sum_vonMangoldt_floor`, `abs_sum_vonMangoldt_floor_sub_le`, `sub_one_le_sum_vonMangoldt_div` | `∑ d ∈ Ioc 0 N, Λ d · (N / d) = log N!` |
| Unconditional: the harmonic sum over squarefree numbers, ∑_{n ≤ N} μ(n)²/n = (6/π²) log N + O(1) for N ≥ 1, with the constant π²/6 + 4∑' log k/k² + 1; also ∑_{n ≤ N} μ(n)²/n = ∑_{k ≤ N} (μ(k)/k²) H(⌊N/k²⌋) and ∑_{n ≤ N, m ∣ n} 1/n = H(⌊N/m⌋)/m for m ≥ 1 (three statements) | `LeanClassics.SquarefreeHarmonic.abs_sum_moebius_sq_div_sub_le`, `sum_moebius_sq_div_eq`, `sum_dvd_inv` | `∃ C, ∀ N ≥ 1, \|∑ n ∈ Ioc 0 N, μ n ^ 2 / n − 6 / π ^ 2 · log N\| ≤ C` |
| Unconditional: the number of squarefree divisors, ∑_{n ≤ N} 2^{ω(n)} = (6/π²) N log N + O(N) for N ≥ 1; also 2^{ω(n)} = ∑_{d ∣ n} μ(d)² for n ≥ 1 and ∑_{n ≤ N} 2^{ω(n)} = ∑_{d ≤ N} μ(d)² ⌊N/d⌋ (three statements) | `LeanClassics.TwoPowOmega.abs_sum_two_pow_omega_sub_le`, `two_pow_omega_eq`, `sum_two_pow_omega_eq` | `∃ C, ∀ N ≥ 1, \|∑ n ∈ Ioc 0 N, 2 ^ ω n − 6 / π ^ 2 · N log N\| ≤ C N` |
| Unconditional: the average gcd, ∑_{a, b ≤ N} gcd(a, b) = (6/π²) N² log N + O(N²) for N ≥ 1; also ∑_{a, b ≤ N} gcd(a, b) = ∑_{d ≤ N} φ(d) ⌊N/d⌋² (two statements) | `LeanClassics.GcdSum.abs_sum_gcd_sub_le`, `sum_gcd_eq` | `∃ C, ∀ N ≥ 1, \|∑ p ∈ Ioc 0 N ×ˢ Ioc 0 N, gcd p.1 p.2 − 6 / π ^ 2 · N ^ 2 log N\| ≤ C N ^ 2` |
| Unconditional: \|∑_{n ≤ N} d(n)/n − (log N)²/2\| ≤ 2 log N + 1 for N ≥ 1; also ∑_{n ≤ N} d(n)/n = ∑_{a ≤ N} H(⌊N/a⌋)/a and (log N)²/2 ≤ ∑_{a ≤ N} log(N/a)/a ≤ (log N)²/2 + log N (three statements) | `LeanClassics.DivisorHarmonic.abs_sum_sigma_zero_div_sub_le`, `sum_sigma_zero_div_eq`, `logSum_bounds` | `1 ≤ N → \|∑ n ∈ Ioc 0 N, σ 0 n / n − log N ^ 2 / 2\| ≤ 2 log N + 1` |
| Dirichlet series for Re s > 2 (only this range): ∑ σ(n)/n^s = ζ(s)ζ(s − 1), ∑ φ(n)/n^s = ζ(s − 1)/ζ(s) and ∑ n/n^s = ζ(s − 1) (three statements) | `LeanClassics.SigmaTotientLSeries.LSeries_sigma_one`, `LSeries_totient`, `LSeries_id` | `2 < s.re → LSeries (fun n ↦ σ 1 n) s = riemannZeta s * riemannZeta (s − 1)` |
| Dirichlet series for Re s > 1: ∑ μ(n)²/n^s = ζ(s)/ζ(2s) (absolutely convergent) and ∑ 2^{ω(n)}/n^s = ζ(s)²/ζ(2s); also μ(n)² = ∑_{d ∣ n} Q(d) with Q(k²) = μ(k) and Q = 0 off the squares (three statements) | `LeanClassics.SquarefreeLSeries.LSeries_moebius_sq`, `LSeries_two_pow_omega`, `zeta_mul_Q` | `1 < s.re → LSeries (fun n ↦ μ n ^ 2) s = riemannZeta s / riemannZeta (2 * s)` |
| Divisor bound: for every ε > 0 there is C with d(n) ≤ C n^ε for all n ≠ 0 (C = K^B, K = max 1 (1/(ε log 2)), B = ⌈2^{1/ε}⌉; nothing sharper) | `LeanClassics.DivisorBound.sigma_zero_le_rpow` | `0 < ε → ∃ C, ∀ n ≠ 0, (σ 0 n : ℝ) ≤ C * n ^ ε` |
| (6/π²) n² ≤ σ(n) φ(n) ≤ n² (the lower bound for n ≠ 0), from σ(n) φ(n) = n² ∏_{p ∣ n} (1 − p^{−(a_p+1)}) (three statements; optimality of 6/π² not proved) | `LeanClassics.SigmaTotientBounds.sigma_mul_totient_le`, `sigma_mul_totient_ge`, `sigma_mul_totient_eq` | `n ≠ 0 → 6 / π ^ 2 * n ^ 2 ≤ σ 1 n * φ n` |
| d(n) ≤ 2⌊√n⌋ and d(n) ≤ 2√n for every n (two statements) | `LeanClassics.DivisorSqrt.sigma_zero_le_two_mul_sqrt`, `sigma_zero_le_two_mul_real_sqrt` | `σ 0 n ≤ 2 * Nat.sqrt n` |
| σ(n) ≤ n H(n) ≤ n(1 + log n) for every n; 2^{Ω(n)} ≤ n and 2^{ω(n)} ≤ d(n) for n ≠ 0, Ω with multiplicity, ω distinct (four statements) | `LeanClassics.SigmaOmegaBounds.sigma_one_le_harmonic`, `sigma_one_le`, `two_pow_cardFactors_le`, `two_pow_cardDistinctFactors_le` | `(σ 1 n : ℝ) ≤ n * (1 + Real.log n)` |
| n ≤ 2 φ(n)² and √(n/2) ≤ φ(n) for every n (two statements) | `LeanClassics.TotientLower.le_two_mul_totient_sq`, `sqrt_half_le_totient` | `n ≤ 2 * n.totient ^ 2` |
| ∑_{n ≤ N} Ω(n) = N log log N + O(N) for N ≥ 2, Ω with multiplicity; 0 ≤ ∑_{n ≤ N} (Ω(n) − ω(n)) ≤ 2N; Ω(N!) = ∑_{n ≤ N} Ω(n) (three statements; uses zeta23 via `OmegaSum`; no second-order constant) | `LeanClassics.BigOmegaSum.abs_sum_cardFactors_sub_le`, `sum_cardFactors_sub_sum_omega_le`, `cardFactors_factorial` | `∃ C, ∀ N ≥ 2, \|∑ Ω n − N log log N\| ≤ C N` |
| Legendre's count of integers coprime to m: \|#{1 ≤ n ≤ N : gcd(n, m) = 1} − N φ(m)/m\| ≤ 2^{ω(m)} for m ≠ 0 and every N; also #{1 ≤ n ≤ N : gcd(n, m) = 1} = ∑_{d ∣ m} μ(d) ⌊N/d⌋ and φ(m) = ∑_{d ∣ m} μ(d) (m/d) (three statements) | `LeanClassics.CoprimeCount.abs_card_coprime_sub_le`, `card_coprime_eq`, `totient_eq_sum` | `m ≠ 0 → \|#{n ∈ Ioc 0 N \| n.Coprime m} − N φ m / m\| ≤ 2 ^ ω m` |
| The variance of ω(n): ∑_{n ≤ N} (ω(n) − log log N)² ≤ C N (1 + log log N) for N ≥ 3; also ∑_{n ≤ N} ω(n)² ≤ N S² + N S with S = ∑_{p ≤ N} 1/p (two statements; uses zeta23 via `OmegaSum` and `MertensSecond`; no asymptotic for the variance) | `LeanClassics.OmegaVariance.sum_omega_sub_sq_le`, `sum_omega_sq_le` | `∃ C, ∀ N ≥ 3, ∑ n ∈ Ioc 0 N, (ω n − log log N) ^ 2 ≤ C N (1 + log log N)` |
| ω(n) is usually near log log N: #{1 ≤ n ≤ N : \|ω(n) − log log N\| ≥ t} ≤ C N (1 + log log N)/t² for N ≥ 3, t > 0; the proportion with \|ω(n) − log log N\| ≥ ε(1 + log log N) is at most C/(ε²(1 + log log N)) (two statements; finite-N bounds only, no limit statement; uses zeta23 via `OmegaVariance`) | `LeanClassics.OmegaNormalOrder.card_omega_far_le`, `card_omega_far_div_le` | `∃ C, ∀ N ≥ 3, ∀ t > 0, #{n ∈ Ioc 0 N \| t ≤ \|ω n − log log N\|} ≤ C N (1 + log log N) / t ^ 2` |
| d(n) is odd exactly when n is a perfect square (n ≠ 0); also n ≠ 0 is a square iff every exponent of its prime factorization is even (two statements) | `LeanClassics.DivisorParity.odd_sigma_zero_iff`, `isSquare_iff_even_factorization` | `n ≠ 0 → (Odd (σ 0 n) ↔ IsSquare n)` |
| σ(n) is odd exactly when n = k² or n = 2k² (n ≠ 0); equivalently every odd prime occurs in n to an even power (two statements) | `LeanClassics.SigmaParity.odd_sigma_one_iff`, `odd_sigma_one_iff_even_factorization` | `n ≠ 0 → (Odd (σ 1 n) ↔ (∃ k, n = k ^ 2) ∨ ∃ k, n = 2 * k ^ 2)` |
| The shape of an odd perfect number: if n is odd and σ(n) = 2n then n = q^a m² with q prime, q ≡ 1 (mod 4), a ≡ 1 (mod 4) and q ∤ m (nothing about existence) | `LeanClassics.OddPerfect.odd_perfect_eq` | `Odd n → σ 1 n = 2 * n → ∃ q a m, q.Prime ∧ q % 4 = 1 ∧ a % 4 = 1 ∧ ¬ q ∣ m ∧ n = q ^ a * m ^ 2` |
| σ(n)/n is unbounded: for every real C there is n ≥ 1 with σ(n) > C n; also H(k) ≤ σ(k!)/k! (two statements; no growth rate) | `LeanClassics.AbundancyUnbounded.exists_sigma_one_gt`, `harmonic_le_sigma_one_factorial_div` | `∃ n, 1 ≤ n ∧ C * n < σ 1 n` |
| σ(n)/n grows along divisibility: d ∣ n, n ≠ 0 ⇒ σ(d)/d ≤ σ(n)/n, strictly if d < n; so if σ(n) = 2n (n ≠ 0) then σ(kn) > 2kn for every k ≥ 2 (three statements) | `LeanClassics.AbundancyMono.sigma_one_div_le_of_dvd`, `sigma_one_div_lt_of_dvd`, `two_mul_lt_sigma_one_of_perfect` | `σ 1 n = 2 * n → 2 ≤ k → 2 * (k * n) < σ 1 (k * n)` |
| d(n²) = ∑_{d ∣ n} 2^ω(d) for every n; for Re s > 1, ∑ d(n²) n^{−s} = ζ(s)³/ζ(2s), absolutely convergent (two statements) | `LeanClassics.DivisorSquareLSeries.sigma_zero_sq_eq`, `LSeries_sigma_zero_sq` | `1 < s.re → LSeries (fun n ↦ σ 0 (n ^ 2)) s = riemannZeta s ^ 3 / riemannZeta (2 * s)` |
| d(n)² = ∑_{m ∣ n} d(m²) for every n; for Re s > 1, ∑ d(n)² n^{−s} = ζ(s)⁴/ζ(2s), absolutely convergent (two statements) | `LeanClassics.SquaredDivisorLSeries.sq_sigma_zero_eq`, `LSeries_sq_sigma_zero` | `1 < s.re → LSeries (fun n ↦ σ 0 n ^ 2) s = riemannZeta s ^ 4 / riemannZeta (2 * s)` |
| Dirichlet series for natural k and Re s > k + 1 (only this range): ∑ σ_k(n) n^{−s} = ζ(s)ζ(s − k), absolutely convergent, and ∑ n^k n^{−s} = ζ(s − k) (two statements) | `LeanClassics.SigmaPowLSeries.LSeries_sigma`, `LSeries_pow` | `k + 1 < s.re → LSeries (fun n ↦ σ k n) s = riemannZeta s * riemannZeta (s − k)` |
| For J_k = μ * n^k (defined in the file) and natural k: ∑_{d ∣ n} J_k(d) = n^k for n ≥ 1, and for Re s > k + 1 (only this range) ∑ J_k(n) n^{−s} = ζ(s − k)/ζ(s), absolutely convergent (two statements) | `LeanClassics.MoebiusPowLSeries.sum_divisors_J`, `LSeries_J` | `k + 1 < s.re → LSeries (fun n ↦ J k n) s = riemannZeta (s − k) / riemannZeta s` |
| ∑_{0 ≤ k < n} gcd(n, k) = ∑_{d ∣ n} d φ(n/d) for every n; for Re s > 2 (only this range) its Dirichlet series is ζ(s − 1)²/ζ(s), absolutely convergent (two statements) | `LeanClassics.GcdSumLSeries.sum_gcd_eq`, `LSeries_sum_gcd` | `2 < s.re → LSeries (fun n ↦ ∑ k ∈ range n, n.gcd k) s = riemannZeta (s − 1) ^ 2 / riemannZeta s` |
| For d_k = ζ^k (Dirichlet convolution power): d_2 = d, the divisor count; for every natural k and Re s > 1, ∑ d_k(n) n^{−s} = ζ(s)^k, absolutely convergent (two statements) | `LeanClassics.DivisorKLSeries.zeta_sq_eq_sigma_zero`, `LSeries_zeta_pow` | `1 < s.re → LSeries (fun n ↦ (ζ ^ k) n) s = riemannZeta s ^ k` |
| ∑_{d ∣ n} d(d)³ = (∑_{d ∣ n} d(d))² for every n, with d the divisor count | `LeanClassics.DivisorCubeSum.sum_sigma_zero_cube_eq` | `∑ d ∈ n.divisors, σ 0 d ^ 3 = (∑ d ∈ n.divisors, σ 0 d) ^ 2` |
| d(n) is not O((log n)^k) for any natural k: for all k, N and real C there is n ≥ N with d(n) > C (log n)^k (two statements) | `LeanClassics.DivisorLogPower.exists_sigma_zero_gt`, `not_isBigO_sigma_zero` | `¬ (fun n ↦ (σ 0 n : ℝ)) =O[atTop] fun n ↦ Real.log n ^ k` |
| Along every tail, σ(n)/n is unbounded and φ(n)/n gets arbitrarily small: for all C and N there is n ≥ N, n ≥ 1, with σ(n) > C n; for all ε > 0 and N there is n ≥ N, n ≥ 1, with φ(n) < ε n (two statements) | `LeanClassics.TotientSmall.exists_ge_sigma_one_gt`, `exists_ge_totient_lt` | `0 < ε → ∃ n, N ≤ n ∧ 1 ≤ n ∧ (n.totient : ℝ) < ε * n` |
| n/φ(n) = ∑_{d ∣ n} μ(d)²/φ(d) for every n; for N ≥ 1, \|∑_{n ≤ N} n/φ(n) − cN\| ≤ 6√N with c = ∑_{d ≥ 1} μ(d)²/(d φ(d)) (closed form of c not proved) (two statements) | `LeanClassics.NTotientSum.div_totient_eq_sum`, `abs_sum_div_totient_sub_le` | `1 ≤ N → \|∑ n ∈ Ioc 0 N, n / φ n − (∑' d, μ d ^ 2 / (d * φ d)) * N\| ≤ 6 * √N` |
| For n ≥ 1, summing over the units u of ℤ/nℤ, ∑_u gcd(u − 1, n) = φ(n) d(n) (u − 1 represented in [0, n)) | `LeanClassics.GcdShiftSum.sum_units_gcd_sub_one` | `∑ u : (ZMod n)ˣ, ((u : ZMod n) − 1).val.gcd n = n.totient * σ 0 n` |
| For n ≥ 2, the residues 0 ≤ k < n coprime to n sum to n φ(n)/2 | `LeanClassics.CoprimeResidueSum.two_mul_sum_coprime` | `2 ≤ n → 2 * ∑ k ∈ range n with n.Coprime k, k = n * n.totient` |
| det (gcd(i, j))_{1 ≤ i, j ≤ n} = φ(1) φ(2) ⋯ φ(n) for every n (integer matrix) | `LeanClassics.GcdMatrixDet.det_gcd_matrix` | `(Matrix.of fun i j : Fin n ↦ ((i + 1).gcd (j + 1) : ℤ)).det = ∏ k : Fin n, ((k + 1).totient : ℤ)` |
| For every arithmetic function F : ℕ → ℤ and every n, det (F(gcd(i, j)))_{1 ≤ i, j ≤ n} = ∏_{k ≤ n} (μ * F)(k) (Dirichlet convolution) | `LeanClassics.GcdMatrixDetMoebius.det_matrix_gcd` | `(Matrix.of fun i j : Fin n ↦ F ((i + 1).gcd (j + 1))).det = ∏ k : Fin n, (μ * F) (k + 1)` |
| C(2p − 1, p − 1) ≡ 1 (mod p²) for every prime p ≥ 3 | `LeanClassics.CentralBinomCongr.choose_two_mul_sub_one_modEq` | `p.Prime → 3 ≤ p → (2 * p − 1).choose (p − 1) ≡ 1 [MOD p ^ 2]` |
| C(2p − 1, p − 1) ≡ 1 (mod p³) for every prime p ≥ 5 | `LeanClassics.CentralBinomCube.choose_two_mul_sub_one_modEq_cube` | `p.Prime → 5 ≤ p → (2 * p − 1).choose (p − 1) ≡ 1 [MOD p ^ 3]` |
| p² divides the numerator ∑_{k=1}^{p−1} (p − 1)!/k of H(p − 1) for every prime p ≥ 5 | `LeanClassics.HarmonicCongr.sq_dvd_sum_factorial_div` | `p.Prime → 5 ≤ p → p ^ 2 ∣ ∑ i ∈ range (p − 1), (p − 1)! / (i + 1)` (natural-number division, exact here since i + 1 ∣ (p − 1)!); the numerator is over the common denominator (p − 1)!, not reduced |
| C(2p, p) ≡ 2 (mod p³) for every prime p ≥ 5, and C(2p, p) ≡ 2 (mod p²) for every prime p ≥ 3 (two statements) | `LeanClassics.CentralBinomTwo.choose_two_mul_modEq_cube`, `choose_two_mul_modEq_sq` | `p.Prime → 5 ≤ p → (2 * p).choose p ≡ 2 [MOD p ^ 3]`; `p.Prime → 3 ≤ p → (2 * p).choose p ≡ 2 [MOD p ^ 2]` |
| p divides ∑_{k=1}^{p−1} ((p − 1)!/k)², the numerator of ∑_{k=1}^{p−1} 1/k² over the denominator ((p − 1)!)², for every prime p ≥ 5 | `LeanClassics.HarmonicSqCongr.dvd_sum_factorial_div_sq` | `p.Prime → 5 ≤ p → p ∣ ∑ i ∈ range (p − 1), ((p − 1)! / (i + 1)) ^ 2` (natural-number division, exact here); not stated for the reduced numerator |
| C(np − 1, p − 1) ≡ 1 (mod p³) and C(np, p) ≡ n (mod p³) for every prime p ≥ 5 and every n ≥ 1 (two statements) | `LeanClassics.ChooseMulPrime.choose_mul_sub_one_modEq_cube`, `choose_mul_modEq_cube` | `p.Prime → 5 ≤ p → 1 ≤ n → (n * p − 1).choose (p − 1) ≡ 1 [MOD p ^ 3]`; `p.Prime → 5 ≤ p → 1 ≤ n → (n * p).choose p ≡ n [MOD p ^ 3]` |
| For q ≥ 1 and every natural n, ∑_{0 ≤ k < q, gcd(k, q) = 1} exp(2πi kn/q) = ∑_{e ∣ q, e ∣ n} μ(q/e) e; at n = 1 the primitive q-th roots of unity sum to μ(q) (two statements) | `LeanClassics.CoprimeRootSum.sum_coprime_exp`, `sum_coprime_exp_one` | `q ≠ 0 → ∑ k ∈ range q with k.Coprime q, exp (2 * π * I * k * n / q) = ∑ e ∈ q.divisors with e ∣ n, (μ (q / e) : ℂ) * e`; `q ≠ 0 → ∑ k ∈ range q with k.Coprime q, exp (2 * π * I * k / q) = (μ q : ℂ)` |
| With c(q, n) = ∑_{0 ≤ k < q, gcd(k, q) = 1} exp(2πi kn/q) (the file's own `c`): c(q, n) = (μ * g_n)(q), g_n(e) = e if e ∣ n and 0 otherwise (the file's own `g`), and c(q₁q₂, n) = c(q₁, n) c(q₂, n) when gcd(q₁, q₂) = 1 (two statements) | `LeanClassics.CoprimeRootSumMul.c_eq_mul_apply`, `c_mul_of_coprime` | `c q n = ((μ : ArithmeticFunction ℂ) * g n) q`; `q₁.Coprime q₂ → c (q₁ * q₂) n = c q₁ n * c q₂ n` |
| For a prime p, k ≥ 1 and every natural n, c(p^k, n) = p^k [p^k ∣ n] − p^{k−1} [p^{k−1} ∣ n], with c from `CoprimeRootSumMul` | `LeanClassics.CoprimeRootSumPrimePow.c_prime_pow` | `p.Prime → 1 ≤ k → c (p ^ k) n = (if p ^ k ∣ n then ((p ^ k : ℕ) : ℂ) else 0) − (if p ^ (k − 1) ∣ n then ((p ^ (k − 1) : ℕ) : ℂ) else 0)` |
| With c from `CoprimeRootSumMul`: c(q, n) = μ(q) when q ≠ 0 and gcd(n, q) = 1, and c(q, 0) = φ(q) for every q (two statements) | `LeanClassics.CoprimeRootSumValues.c_of_coprime`, `c_zero` | `q ≠ 0 → n.Coprime q → c q n = (μ q : ℂ)`; `c q 0 = (q.totient : ℂ)` |
| With c from `CoprimeRootSumMul`: ∑_{d ∣ m} c(d, n) = m if m ∣ n and 0 otherwise, for all natural m, n | `LeanClassics.CoprimeRootSumDivisors.sum_divisors_c` | `∑ d ∈ m.divisors, c d n = if m ∣ n then (m : ℂ) else 0` |
| For an odd prime p and every k: y² = 1 in ℤ/p^kℤ forces y = ±1, and the product of all units of ℤ/p^kℤ is −1 (two statements; the second is stated with `[NeZero (p ^ k)]`) | `LeanClassics.UnitsProdPrimePow.sq_eq_one`, `prod_units_eq_neg_one` | `p.Prime → p ≠ 2 → y * y = 1 → y = 1 ∨ y = −1` for `y : ZMod (p ^ k)`; `[NeZero (p ^ k)] → p.Prime → p ≠ 2 → ∏ x : (ZMod (p ^ k))ˣ, x = −1` |
| For a prime p and m ≥ 1, ∑_{k=1}^{p−1} k^m ≡ p − 1 (mod p) if p − 1 ∣ m, and ≡ 0 (mod p) otherwise | `LeanClassics.PowerSumModPrime.sum_pow_modEq` | `p.Prime → 1 ≤ m → ∑ i ∈ range (p − 1), (i + 1) ^ m ≡ (if p − 1 ∣ m then p − 1 else 0) [MOD p]` |
| For a prime p and p ∤ a, with q(a) = (a^{p−1} − 1)/p (the file's own `q`, exact natural division): p ∣ a^{p−1} − 1, q(ab) ≡ q(a) + q(b) (mod p) for p ∤ b, and q(aⁿ) ≡ n q(a) (mod p) (three statements) | `LeanClassics.PowSubOneQuotient.dvd_pow_sub_one`, `q_mul_modEq`, `q_pow_modEq` | `p.Prime → ¬p ∣ a → p ∣ a ^ (p − 1) − 1`; `p.Prime → ¬p ∣ a → ¬p ∣ b → q p (a * b) ≡ q p a + q p b [MOD p]`; `p.Prime → ¬p ∣ a → q p (a ^ n) ≡ n * q p a [MOD p]` |
| For a prime p, in ℤ/pℤ: C(p − 1, k) = (−1)^k for k ≤ p − 1, and C(p − 2, k) = (−1)^k (k + 1) for k ≤ p − 2 (two statements) | `LeanClassics.ChoosePredPrime.choose_sub_one`, `choose_sub_two` | `p.Prime → k ≤ p − 1 → (((p − 1).choose k : ℕ) : ZMod p) = (−1) ^ k`; `p.Prime → k ≤ p − 2 → (((p − 2).choose k : ℕ) : ZMod p) = (−1) ^ k * (k + 1)` |
| For a prime p and 1 ≤ k ≤ p, (k − 1)! (p − k)! ≡ (−1)^k (mod p) (from Wilson's theorem and C(p − 1, k − 1) ≡ (−1)^(k − 1)) | `LeanClassics.FactMulFactPrime.fact_mul_fact` | `p.Prime → 1 ≤ k → k ≤ p → (((k − 1)! * (p − k)! : ℕ) : ZMod p) = (−1) ^ k` |
| For every prime p, ((p − 1)/2)!² ≡ (−1)^((p + 1)/2) (mod p) (natural division); so ((p − 1)/2)!² ≡ −1 for p ≡ 1 (mod 4), and ((p − 1)/2)! ≡ ±1 for p ≡ 3 (mod 4), the sign not decided (three statements) | `LeanClassics.HalfFactorialSq.half_factorial_sq`, `half_factorial_sq_of_mod_four_eq_one`, `half_factorial_of_mod_four_eq_three` | `p.Prime → (((p − 1) / 2)! : ZMod p) ^ 2 = (−1) ^ ((p + 1) / 2)`; `p.Prime → p % 4 = 1 → (((p − 1) / 2)! : ZMod p) ^ 2 = −1`; `p.Prime → p % 4 = 3 → (((p − 1) / 2)! : ZMod p) = 1 ∨ … = −1` |
| For k ≥ 3: y² = 1 in ℤ/2^kℤ forces y ∈ {1, −1, 2^(k−1) + 1, −(2^(k−1) + 1)}, and the product of all units of ℤ/2^kℤ is 1 (two statements; the second is stated with `[NeZero (2 ^ k)]`) | `LeanClassics.UnitsProdTwoPow.sq_eq_one`, `prod_units_eq_one` | `3 ≤ k → y * y = 1 → y = 1 ∨ y = −1 ∨ y = 2 ^ (k − 1) + 1 ∨ y = −(2 ^ (k − 1) + 1)` for `y : ZMod (2 ^ k)`; `[NeZero (2 ^ k)] → 3 ≤ k → ∏ x : (ZMod (2 ^ k))ˣ, x = 1` |
| Lindelöf's convexity theorem: if \|ζ(σᵢ + it)\| ≤ Cᵢ\|t\|^{aᵢ} for \|t\| ≥ 3 on two lines 0 ≤ σ₁ < σ₂ ≤ 1 (0 ≤ aᵢ ≤ 1), then for every ε > 0, \|ζ(σ + it)\| ≤ C\|t\|^{a(σ) + ε} for σ₁ ≤ σ ≤ σ₂, \|t\| ≥ 3, with a linear (so μ is convex on [0, 1]); and the Lindelöf hypothesis gives \|ζ(σ + it)\| ≪_ε \|t\|^ε uniformly for 1/2 ≤ σ ≤ 1 (two statements) | `LeanClassics.Convexity.zeta_convexity`, `zeta_bound_of_lindelof` | `0 ≤ σ₁ → σ₁ < σ₂ → σ₂ ≤ 1 → 0 ≤ a₁ → a₁ ≤ 1 → 0 ≤ a₂ → a₂ ≤ 1 → (∀ t, 3 ≤ \|t\| → ‖ζ (σ₁ + t·I)‖ ≤ C₁ · \|t\| ^ a₁) → (… σ₂ …) → 0 < ε → ∃ C, ∀ σ, σ₁ ≤ σ → σ ≤ σ₂ → ∀ t, 3 ≤ \|t\| → ‖ζ (σ + t·I)‖ ≤ C · \|t\| ^ (a₁ + (a₂ − a₁)(σ − σ₁)/(σ₂ − σ₁) + ε)`; `(∀ ε > 0, ∃ C, ∀ t, 3 ≤ \|t\| → ‖ζ (1/2 + t·I)‖ ≤ C · \|t\| ^ ε) → 0 < ε → ∃ C, ∀ σ, 1/2 ≤ σ → σ ≤ 1 → ∀ t, 3 ≤ \|t\| → ‖ζ (σ + t·I)‖ ≤ C · \|t\| ^ ε` |
| The Lindelöf hypothesis gives \|ζ(σ + it)\| ≪_ε \|t\|^{1/2 − σ + ε} uniformly for 0 ≤ σ ≤ 1/2 (so μ(σ) ≤ max(1/2 − σ, 0) on [0, 1] under LH) | `LeanClassics.ConvexityLeft.zeta_bound_left_of_lindelof` | `(∀ ε > 0, ∃ C, ∀ t, 3 ≤ \|t\| → ‖ζ (1/2 + t·I)‖ ≤ C · \|t\| ^ ε) → 0 < ε → ∃ C, ∀ σ, 0 ≤ σ → σ ≤ 1/2 → ∀ t, 3 ≤ \|t\| → ‖ζ (σ + t·I)‖ ≤ C · \|t\| ^ (1/2 − σ + ε)` |
| Littlewood (1912): under RH, M(n) = O(n^{1/2+ε}); with the sufficient direction above, Littlewood's criterion both ways (two statements) | `LeanClassics.MertensRH.mertens_bound_of_riemannHypothesis`, `riemannHypothesis_iff_mertens_bound` | `RiemannHypothesis → ∀ ε > 0, (n ↦ ∑ k ∈ Finset.Icc 1 n, (μ k : ℂ)) =O[atTop] (n ↦ (n : ℝ)^(1/2+ε))`; `RiemannHypothesis ↔ ∀ ε > 0, (same bound)` |
| Redheffer's criterion both ways: under RH, det R_n = O(n^{1/2+ε}) (two statements) | `LeanClassics.RedhefferRH.det_redheffer_bound_of_riemannHypothesis`, `riemannHypothesis_iff_det_redheffer_bound` | `RiemannHypothesis → ∀ ε > 0, (n ↦ ((redheffer n).det : ℂ)) =O[atTop] (n ↦ (n : ℝ)^(1/2+ε))`; `RiemannHypothesis ↔ ∀ ε > 0, (same bound)`, same `redheffer` |
| Littlewood (1912): RH ⇔ ∑ μ(n)/n^σ converges for every real σ > 1/2 | `LeanClassics.MoebiusSeries.riemannHypothesis_iff_moebius_series_converges` | `RiemannHypothesis ↔ ∀ σ : ℝ, 1/2 < σ → ∃ L : ℝ, Tendsto (N ↦ ∑ n ∈ Finset.Icc 1 N, (μ n : ℝ) / (n : ℝ)^σ) atTop (𝓝 L)` (the limit is not identified with 1/ζ(σ)) |
| Littlewood (1912): under RH, ∑ μ(n)/n^s = 1/ζ(s) for Re s > 1/2, s ≠ 1, and conversely (two statements) | `LeanClassics.MoebiusLSeries.tendsto_moebius_series_of_riemannHypothesis`, `riemannHypothesis_iff_tendsto_moebius_series` | `RiemannHypothesis → 1/2 < s.re → s ≠ 1 → Tendsto (N ↦ ∑ n ∈ Finset.Icc 1 N, (μ n : ℂ) / (n : ℂ)^s) atTop (𝓝 (riemannZeta s)⁻¹)`; `RiemannHypothesis ↔ ∀ s : ℂ, 1/2 < s.re → s ≠ 1 → (same limit)`. s = 1 is excluded because Mathlib's `riemannZeta 1` is a finite junk value (the series converges to 0 there, `MoebiusSum`) |
| Salem (1953), the direction that implies RH: if for every 1/2 < σ < 1 every bounded measurable solution f of ∫ e^{−σy} f(y)/(e^{e^{x−y}} + 1) dy = 0 (all real x) vanishes a.e., then RH; with the Mellin transform ∫₀^∞ u^{s−1}/(e^u + 1) du = Γ(s)(1 − 2^{1−s})ζ(s) for Re s > 0, s ≠ 1 (three statements; the converse, so the criterion both ways, is `SalemConverse` below) | `LeanClassics.Salem.riemannHypothesis_of_salem`, `not_salemCondition_of_zero`, `mellin_g` | `(∀ σ : ℝ, 1/2 < σ → σ < 1 → SalemCondition σ) → RiemannHypothesis`; `riemannZeta s = 0 → 0 < s.re → s ≠ 1 → ¬ SalemCondition s.re`; `0 < s.re → s ≠ 1 → mellin g s = Gamma s * (1 − 2^(1 − s)) * riemannZeta s`. `g u = (Real.exp u + 1)⁻¹`; `SalemCondition σ`: every `f : ℝ → ℂ`, `AEStronglyMeasurable`, `‖f y‖ ≤ C`, with `∫ y, exp(−σy) * f y / (exp(exp(x − y)) + 1) = 0` for all `x`, has `f =ᵐ 0` |
| Salem (1953), both ways: RH ⇔ for every 1/2 < σ < 1 every bounded measurable solution of Salem's equation vanishes a.e.; for 0 < σ < 1, Salem's condition at σ ⇔ ζ has no zero on Re s = σ (three statements) | `LeanClassics.SalemConverse.riemannHypothesis_iff_salem`, `salemCondition_iff`, `salemCondition_of_riemannHypothesis` | `RiemannHypothesis ↔ ∀ σ : ℝ, 1/2 < σ → σ < 1 → SalemCondition σ`; `0 < σ → σ < 1 → (SalemCondition σ ↔ ∀ t : ℝ, riemannZeta (σ + t * I) ≠ 0)`; `RiemannHypothesis → 1/2 < σ → σ < 1 → SalemCondition σ`, with `SalemCondition` the definition in `Salem.lean`, unchanged |
| Bagchi (2006), Theorem 2, both ways: RH ⇔ E(s) = 1/s is in the closed linear span in H²(Re s > 1/2) of G_l(s) = (l^{−s} − l^{−1})ζ(s)/s, l ≥ 2 ⇔ … of F_λ(s) = (λ^s − λ)ζ(s)/s, 0 ≤ λ ≤ 1 (two statements, plus the line identity) | `LeanClassics.Bagchi.riemannHypothesis_iff_bagchi`, `riemannHypothesis_iff_bagchi_F`, `lintegral_line` | `RiemannHypothesis ↔ ∀ η > 0, ∃ N a, ∀ σ > 1/2, ∫⁻ t, ‖E (σ + t * I) − ∑ k ∈ range N, a k * G (k + 2) (σ + t * I)‖ₑ ^ 2 ≤ ENNReal.ofReal η`; the same with `∃ N a θ, (∀ k, 0 ≤ θ k ≤ 1) ∧ …` and `F (θ k)`; `∫⁻ … = ENNReal.ofReal (2π ∫₀¹ ‖gfun N a θ x‖² x^{2σ−1})` |
| Farey sequences: ∑_{x ∈ F_N} e(x) = M(N); Landau's and Franel's criteria (1924), sufficient directions (three statements) | `LeanClassics.Farey.sum_farey`, `riemannHypothesis_of_landau_bound`, `riemannHypothesis_of_franel_bound` | `∑ x ∈ farey N, e x = ∑ q ∈ Icc 1 N, (μ q : ℂ)`; `(∀ ε > 0, (N ↦ D N) =O[atTop] (N ↦ N^(1/2+ε))) → RiemannHypothesis`; `(∀ ε : ℝ, 0 < ε → (N ↦ D2 N) =O[atTop] (N ↦ N^(−1+ε))) → RiemannHypothesis`. `farey N` = {a/q : 1 ≤ a ≤ q ≤ N, gcd(a, q) = 1} ⊆ ℚ, `e x = exp(2πix)`, `r N ν` its ν-th element in increasing order (0-indexed), `D N = ∑_ν \|r N ν − (ν+1)/Φ\|`, `D2 N = ∑_ν (r N ν − (ν+1)/Φ)²`, Φ = \|farey N\| |
| Nyman (1950), sufficient direction, with the Mellin transform of {θ/x} on (0, 1) (two statements) | `LeanClassics.Nyman.integral_fract_div_mul_cpow`, `riemannHypothesis_of_nyman` | `0 < θ → θ ≤ 1 → 0 < s.re → s.re < 1 → ∫ x in Ioc 0 1, (Int.fract (θ / x) : ℂ) * x^(s−1) = −θ/(1 − s) − θ^s * riemannZeta s / s`; `(∀ ε : ℝ, 0 < ε → ∃ n (c : Fin n → ℂ) (θ : Fin n → ℝ), (∀ k, 0 < θ k ∧ θ k ≤ 1) ∧ ∑ k, c k * θ k = 0 ∧ ∫ x in Ioc 0 1, ‖1 − ∑ k, c k * Int.fract (θ k / x)‖² < ε) → RiemannHypothesis` |
| RH ⇔ m(N) = ∑_{n ≤ N} μ(n)/n = O(N^{−1/2+ε}) for every ε > 0 (two statements) | `LeanClassics.MoebiusDivN.sum_moebius_div_isBigO_of_riemannHypothesis`, `riemannHypothesis_iff_sum_moebius_div_isBigO` | `RiemannHypothesis → 0 < ε → m =O[atTop] (N ↦ (N : ℝ)^(−1/2 + ε))` with `m N = ∑ n ∈ Finset.Icc 1 N, (μ n : ℝ) / n`; `RiemannHypothesis ↔ ∀ ε : ℝ, 0 < ε → (N ↦ ∑ n ∈ Finset.Icc 1 N, (μ n : ℝ) / n) =O[atTop] (N ↦ (N : ℝ)^(−1/2 + ε))` |
| The weak Mertens hypothesis implies RH (Titchmarsh §14.29): ∑_{n ≤ N} (M(n)/n)² = O(log N) ⇒ RH (Titchmarsh writes ∫₁^X (M(x)/x)² dx; equivalent, M being constant on [n, n+1)) | `LeanClassics.WeakMertens.riemannHypothesis_of_weak_mertens` | `(N ↦ ∑ n ∈ Finset.Icc 1 N, ((∑ k ∈ Finset.Icc 1 n, (μ k : ℝ)) / n)^2) =O[atTop] (N ↦ Real.log N) → RiemannHypothesis` |
| The weak Mertens hypothesis implies that the zeros are simple (Titchmarsh §14.29): ∑_{n≤N} (M(n)/n)² = O(log N), or \|M(N)\| ≤ C√N, makes every zero of ζ with Re ρ > 0 simple; the general step: a zero on the critical line is simple if ζ(s)Φ(s) = Z(s) on Re s > 1/2 with \|Φ(s)\| ≤ \|s\|K/(σ − 1/2) and Z(ρ) ≠ 0 (three statements) | `LeanClassics.WeakMertensSimple.analyticOrderAt_eq_one_of_weak_mertens`, `analyticOrderAt_eq_one_of_mertens_conjecture`, `analyticOrderAt_eq_one_of_mul` | `(weak Mertens) → riemannZeta ρ = 0 → 0 < ρ.re → analyticOrderAt riemannZeta ρ = 1`; `(∀ N, \|M(N)\| ≤ C * √N) → …` |
| The weak Liouville hypothesis: ∑_{n≤N} (L(n)/n)² = O(log N) implies RH and that every zero with Re ρ > 0 is simple, and \|L(N)\| ≤ C√N gives simple zeros (three statements) | `LeanClassics.WeakLiouville.riemannHypothesis_of_weak_liouville`, `analyticOrderAt_eq_one_of_weak_liouville`, `analyticOrderAt_eq_one_of_liouville_sqrt` | `(fun N => ∑ n ∈ Finset.Icc 1 N, ((∑ k ∈ Finset.Icc 1 n, (liouville k : ℝ)) / n)^2) =O[atTop] (fun N => Real.log N) → RiemannHypothesis`; `… → riemannZeta ρ = 0 → 0 < ρ.re → analyticOrderAt riemannZeta ρ = 1` |
| Mertens' conjecture (weak form, any constant) implies RH, and so does the same bound for Liouville's L(N): \|M(N)\| ≤ C√N ⇒ RH; \|L(N)\| ≤ C√N ⇒ RH (two statements) | `LeanClassics.MertensConjecture.riemannHypothesis_of_mertens_conjecture`, `riemannHypothesis_of_liouville_sqrt_bound` | `(∀ N : ℕ, \|∑ k ∈ Finset.Icc 1 N, (μ k : ℝ)\| ≤ C * Real.sqrt N) → RiemannHypothesis`; the same with `(liouville k : ℝ)` |
| Landau (1905): a Dirichlet series with nonnegative coefficients has a singularity at the real point of its abscissa of absolute convergence; so if it continues holomorphically to Re s > σ₀, it converges absolutely there (two statements) | `LeanClassics.LandauNonneg.landau_nonneg`, `abscissaOfAbsConv_le_of_differentiableOn` | `(∀ k, 0 ≤ a k) → abscissaOfAbsConv (fun k => (a k : ℂ)) = σ → 0 < r → DifferentiableOn ℂ F ({s \| σ < s.re} ∪ Metric.ball (σ : ℂ) r) → Set.EqOn F (LSeries fun k => (a k : ℂ)) {s \| σ < s.re} → False`; `(∀ k, 0 ≤ a k) → LSeriesSummable (fun k => (a k : ℂ)) x → DifferentiableOn ℂ F {s \| σ₀ < s.re} → Set.EqOn F (LSeries …) {s \| x < s.re} → abscissaOfAbsConv (fun k => (a k : ℂ)) ≤ σ₀` |
| Pólya's conjecture implies RH: L(N) ≤ 0 for all large N ⇒ RH (Pólya's conjecture is false, Haselgrove 1958); likewise L(N) ≥ 0 for all large N, and ε·L(N) ≥ 0 for any ε ≠ 0 (three statements) | `LeanClassics.Polya.riemannHypothesis_of_polya`, `riemannHypothesis_of_liouville_nonneg`, `riemannHypothesis_of_eventually_sign` | `(∀ N, N₀ ≤ N → ∑ k ∈ Finset.Icc 1 N, (liouville k : ℝ) ≤ 0) → RiemannHypothesis`; the same with `0 ≤ ∑ …`; `ε ≠ 0 → (∀ N, N₀ ≤ N → 0 ≤ ε * ∑ k ∈ Finset.Icc 1 N, (liouville k : ℝ)) → RiemannHypothesis` |
| Pólya's conjecture implies that the zeros of ζ are simple: if L(N) ≤ 0 for all large N, every zero ρ with Re ρ > 0 is simple; likewise if L(N) ≥ 0, or ε·L(N) ≥ 0 with ε ≠ 0, for all large N (three statements) | `LeanClassics.PolyaSimple.analyticOrderAt_eq_one_of_polya`, `analyticOrderAt_eq_one_of_liouville_nonneg`, `analyticOrderAt_eq_one_of_eventually_sign` | `(∀ N, N₀ ≤ N → ∑ k ∈ Finset.Icc 1 N, (liouville k : ℝ) ≤ 0) → riemannZeta ρ = 0 → 0 < ρ.re → analyticOrderAt riemannZeta ρ = 1`; the same with `0 ≤ ∑ …` and with `0 ≤ ε * ∑ …`, `ε ≠ 0` |
| Liouville's L(N) = ∑_{n ≤ N} λ(n) is not O(N^α) for any α < 1/2 (unconditional; uses the pole of ζ(2s) at s = 1/2, not a zero of ζ) | `LeanClassics.LiouvilleOmega.liouville_not_isBigO` | `α < 1/2 → ¬ (n ↦ ∑ k ∈ Finset.Icc 1 n, (liouville k : ℝ)) =O[atTop] (n ↦ n ^ α)` |
| L(N) < −c N^θ for infinitely many N, for every θ < 1/2 and every real c (unconditional; Ω₋(√N) is `LiouvilleSchmidt`), and c N^θ + L(N) ≥ 0 for all N ≥ N₀ is impossible (two statements) | `LeanClassics.LiouvilleOmegaMinus.liouville_omega_minus`, `not_eventually_bound` | `θ < 1/2 → ∃ᶠ n : ℕ in atTop, ∑ k ∈ Finset.Icc 1 n, (liouville k : ℝ) < −(c * n ^ θ)`, `θ < 1/2 → (∀ n, N₀ ≤ n → 0 ≤ c * n ^ θ + ∑ k ∈ Finset.Icc 1 n, (liouville k : ℝ)) → False` |
| L(N) = Ω₋(√N): for some c > 0, L(N) < −c√N for infinitely many N; any real c with c·(−Re ζ(1/2)) < 1 works, and c√N + L(N) ≥ 0 for all N ≥ N₀ is impossible for such c (three statements) | `LeanClassics.LiouvilleSchmidt.liouville_omega_minus_sqrt`, `liouville_omega_minus_sqrt_of_lt`, `not_eventually_bound` | `∃ c : ℝ, 0 < c ∧ ∃ᶠ n : ℕ in atTop, ∑ k ∈ Finset.Icc 1 n, (liouville k : ℝ) < −(c * n ^ (1/2 : ℝ))`; `c * −(riemannZeta (1/2)).re < 1 → ∃ᶠ n : ℕ in atTop, …` |
| Turán's conjecture implies RH: if T(N) = ∑_{n≤N} λ(n)/n ≥ 0 for all large N, RH holds; likewise ε·T(N) ≥ 0 for large N, ε ≠ 0 (two statements) | `LeanClassics.Turan.riemannHypothesis_of_turan`, `riemannHypothesis_of_turan_eventually_sign` | `(∀ n, N₀ ≤ n → 0 ≤ ∑ k ∈ Finset.Icc 1 n, (liouville k : ℝ) / k) → RiemannHypothesis` |
| If T(N) = ∑_{n≤N} λ(n)/n ≥ 0 for all large N, or ε·T(N) ≥ 0 with ε ≠ 0, every zero ρ of ζ with Re ρ > 0 is simple (two statements) | `LeanClassics.TuranSimple.analyticOrderAt_eq_one_of_turan`, `analyticOrderAt_eq_one_of_turan_eventually_sign` | `(∀ n, N₀ ≤ n → 0 ≤ ∑ k ∈ Finset.Icc 1 n, (liouville k : ℝ) / k) → riemannZeta ρ = 0 → 0 < ρ.re → analyticOrderAt riemannZeta ρ = 1`; the same with `0 ≤ ε * ∑ …`, `ε ≠ 0` |
| RH ⇔ 1/ζ(s) continues holomorphically from Re s > 1 to Re s > 1/2, and RH ⇔ ζ′(s)/ζ(s) + 1/(s − 1) does (Titchmarsh §14.2 style; two statements) | `LeanClassics.ZetaContinuation.riemannHypothesis_iff_inv_zeta_continuation`, `riemannHypothesis_iff_logDeriv_continuation` | `RiemannHypothesis ↔ ∃ g : ℂ → ℂ, DifferentiableOn ℂ g {s \| 1 / 2 < s.re} ∧ ∀ s : ℂ, 1 < s.re → g s = (riemannZeta s)⁻¹`; the same with `g s = deriv riemannZeta s / riemannZeta s + (s - 1)⁻¹` |
| RH ⇔ Liouville's L(N) = ∑_{n ≤ N} λ(n) = O(N^{1/2+ε}) for every ε > 0, with λ = q * μ (q = λ * 1) and μ = ν * λ (ν = μ² * μ) (three statements) | `LeanClassics.LiouvilleRH.liouville_eq`, `moebius_eq`, `riemannHypothesis_iff_liouville_bound` | `liouville = q * μ` with `q = liouville * (ζ : ArithmeticFunction ℤ)`; `(μ : ArithmeticFunction ℤ) = nu * liouville` with `nu = pmul μ μ * μ`; `RiemannHypothesis ↔ ∀ ε : ℝ, 0 < ε → (N ↦ ∑ n ∈ Finset.Icc 1 N, (liouville n : ℝ)) =O[atTop] (N ↦ (N : ℝ)^(1/2 + ε))`, Mathlib's `ArithmeticFunction.liouville` |
| RH ⇔ ∑ λ(n)/n^σ converges for every real σ > 1/2; in general, for a(0) = 0, ∑_{n≤N} a(n) = O(N^{1/2+ε}) for every ε > 0 iff ∑ a(n)/n^σ converges for every σ > 1/2 (two statements) | `LeanClassics.LiouvilleSeries.bound_iff_series_converges`, `riemannHypothesis_iff_liouville_series_converges` | `a 0 = 0 → ((∀ ε : ℝ, 0 < ε → (N ↦ ∑ n ∈ Finset.Icc 1 N, a n) =O[atTop] (N ↦ (N : ℝ)^(1/2 + ε))) ↔ ∀ σ : ℝ, 1/2 < σ → ∃ L : ℝ, Tendsto (N ↦ ∑ n ∈ Finset.Icc 1 N, a n / (n : ℝ)^σ) atTop (𝓝 L))`; `RiemannHypothesis ↔ ∀ σ : ℝ, 1/2 < σ → ∃ L : ℝ, Tendsto (N ↦ ∑ n ∈ Finset.Icc 1 N, (liouville n : ℝ) / (n : ℝ)^σ) atTop (𝓝 L)` |
| Liouville's series: ∑ λ(n)/n^s = ζ(2s)/ζ(s) for Re s > 1; RH ⇔ ∑_{n ≥ 1} λ(n)/n^s converges to ζ(2s)/ζ(s) for every s with Re s > 1/2, s ≠ 1 (three statements) | `LeanClassics.LiouvilleLSeries.LSeries_liouville`, `tendsto_liouville_series_of_riemannHypothesis`, `riemannHypothesis_iff_tendsto_liouville_series` | `1 < s.re → LSeries (fun n => (liouville n : ℂ)) s = riemannZeta (2 * s) / riemannZeta s`; `RiemannHypothesis → 1/2 < s.re → s ≠ 1 → Tendsto (N ↦ ∑ n ∈ Finset.Icc 1 N, (liouville n : ℂ) / (n : ℂ)^s) atTop (𝓝 (riemannZeta (2 * s) / riemannZeta s))`; `RiemannHypothesis ↔ ∀ s : ℂ, 1/2 < s.re → s ≠ 1 → Tendsto (…same…)` |
| RH ⇔ ℓ(N) = ∑_{n ≤ N} λ(n)/n = O(N^{−1/2+ε}) for every ε > 0 (two statements) | `LeanClassics.LiouvilleDivN.sum_liouville_div_isBigO_of_riemannHypothesis`, `riemannHypothesis_iff_sum_liouville_div_isBigO` | `RiemannHypothesis → 0 < ε → ell =O[atTop] (N ↦ (N : ℝ)^(−1/2+ε))`; `RiemannHypothesis ↔ ∀ ε > 0, (N ↦ ∑ n ∈ Finset.Icc 1 N, (liouville n : ℝ) / n) =O[atTop] (N ↦ (N : ℝ)^(−1/2+ε))`. `ell N = ∑ n ∈ Finset.Icc 1 N, (liouville n : ℝ) / n` |
| Franel's and Landau's criteria (1924), both ways; ∫₀¹ {mx}{nx} dx = 1/4 + gcd(m,n)²/(12mn) (five statements) | `LeanClassics.Franel.integral_fract_mul_fract`, `franel_bound_of_riemannHypothesis`, `landau_bound_of_riemannHypothesis`, `riemannHypothesis_iff_franel_bound`, `riemannHypothesis_iff_landau_bound` | `0 < m → 0 < n → ∫ y in 0..1, Int.fract (m*y) * Int.fract (n*y) = 1/4 + (Nat.gcd m n)^2/(12*m*n)`; `RiemannHypothesis → ∀ ε : ℝ, 0 < ε → (N ↦ Farey.D2 N) =O[atTop] (N ↦ N^(−1+ε))`; `RiemannHypothesis → ∀ ε > 0, (N ↦ Farey.D N) =O[atTop] (N ↦ N^(1/2+ε))`; `RiemannHypothesis ↔ ∀ ε : ℝ, 0 < ε → (N ↦ Farey.D2 N) =O[atTop] (N ↦ N^(−1+ε))`; `RiemannHypothesis ↔ ∀ ε > 0, (N ↦ Farey.D N) =O[atTop] (N ↦ N^(1/2+ε))`. `D`, `D2` as in `Farey` above |
| Franel–Landau in atlas-lean's wording (`franel_landau`, atlas-lean 50dd620b): atlas' `Farey.fareyFinset`, `Farey.fareySeq` copied verbatim (checked by `scripts/atlas_defs.py`); atlas' sum ∑_{k<L} (F_N(k) − k/(L−1))² equals `Farey.D2 N` for every N (atlas' sequence is 0 followed by ours) (three statements) | `LeanClassics.AtlasFranel.card_fareyFinset`, `atlasSum_eq_D2`, `franel_landau` | `1 ≤ N → (fareyFinset N).card = Φ N + 1`; `atlasSum N = Farey.D2 N`; `RiemannHypothesis ↔ ∀ ε : ℝ, 0 < ε → (N ↦ ∑ k : Fin (fareySeq N).length, (((fareySeq N).get k : ℝ) − k/((fareySeq N).length − 1))²) =O[atTop] (N ↦ N^(−1+ε))`. No incumbent found (code search 2026-11-26) |
| Riesz's criterion (1916), both ways: RH ⇔ R(x) = ∑_{k≥1} (−1)^{k+1} x^k/((k−1)! ζ(2k)) = O(x^{1/4+ε}) for every ε > 0; R(x) = x ∑ μ(n)/n² e^{−x/n²}; ∫₀^∞ R(x) x^{−s−1} dx = Γ(1−s)/ζ(2s) for 1/2 < Re s < 1 (five statements) | `LeanClassics.Riesz.riesz_eq`, `mellin_riesz`, `riesz_bound_of_riemannHypothesis`, `riemannHypothesis_of_riesz_bound`, `riemannHypothesis_iff_riesz_bound` | `riesz x = (G x : ℂ)`; `1/2 < s.re → s.re < 1 → mellin (fun x => riesz x) (−s) = Complex.Gamma (1 − s) * LSeries (fun n => (μ n : ℂ)) (2 * s)`; `RiemannHypothesis → ∀ ε > 0, riesz =O[atTop] (x ↦ x^(1/4+ε))`; `(∀ ε > 0, riesz =O[atTop] (x ↦ x^(1/4+ε))) → RiemannHypothesis`; `RiemannHypothesis ↔ ∀ ε > 0, riesz =O[atTop] (x ↦ x^(1/4+ε))`. `riesz x = ∑' k : ℕ, (−1)^k * x^(k+1) / (k! * riemannZeta (2k+2))`, `G x = ∑' n, μ n * h (x/n²)`, `h u = u * exp(−u)` |
| Hardy–Littlewood's criterion (1918), ε-form, both ways: RH ⇔ H(x) = ∑_{k≥1} (−x)^k/(k! ζ(2k+1)) = O(x^{−1/4+ε}) for every ε > 0 (Hardy and Littlewood state O(x^{−1/4}); not proved here); H(x) = ∑ μ(n)/n (e^{−x/n²} − 1); ∫₀^∞ x^{z−1}(e^{−x} − 1) dx = Γ(z) for −1 < Re z < 0; ∫₀^∞ H(x) x^{−s−1} dx = Γ(−s)/ζ(2s+1) for 0 < Re s < 1 (six statements) | `LeanClassics.HardyLittlewood.hl_eq`, `mellin_E_sub_one`, `mellin_hl`, `hl_bound_of_riemannHypothesis`, `riemannHypothesis_of_hl_bound`, `riemannHypothesis_iff_hl_bound` | `hl x = (Hm x : ℂ)`; `−1 < z.re → z.re < 0 → mellin (fun t => Riesz.E t − 1) z = Complex.Gamma z`; `0 < s.re → s.re < 1 → mellin (fun x => hl x) (−s) = Complex.Gamma (−s) * LSeries (fun n => (μ n : ℂ)) (2 * s + 1)`; `RiemannHypothesis → ∀ ε > 0, hl =O[atTop] (x ↦ x^(−1/4+ε))`; `(∀ ε > 0, hl =O[atTop] (x ↦ x^(−1/4+ε))) → RiemannHypothesis`; `RiemannHypothesis ↔ ∀ ε > 0, hl =O[atTop] (x ↦ x^(−1/4+ε))`. `hl x = ∑' k : ℕ, (−x)^(k+1) / ((k+1)! * riemannZeta (2k+3))`, `Hm x = ∑' n, μ n / n * (exp(−x/n²) − 1)`, `Riesz.E t = exp(−t)` |
| Báez-Duarte's criterion (2003), both ways: RH ⇔ c_k = ∑_{j=0}^k (−1)^j C(k,j)/ζ(2j+2) = O(k^{−3/4+ε}) for every ε > 0; c_k = ∑ μ(n)/n² (1 − 1/n²)^k; Riesz's Möbius form is x e^{−x} ∑_k c_k x^k/k! (five statements) | `LeanClassics.BaezDuarte.c_eq`, `G_eq`, `c_bound_of_riemannHypothesis`, `riemannHypothesis_of_c_bound`, `riemannHypothesis_iff_c_bound` | `c k = (D k : ℂ)`; `Riesz.G x = x * exp(−x) * ∑' k, D k * x^k / k!`; `RiemannHypothesis → ∀ ε > 0, c =O[atTop] (k ↦ (k : ℝ)^(−3/4+ε))`; `(∀ ε > 0, c =O[atTop] (k ↦ (k : ℝ)^(−3/4+ε))) → RiemannHypothesis`; `RiemannHypothesis ↔ ∀ ε > 0, c =O[atTop] (k ↦ (k : ℝ)^(−3/4+ε))`. `c k = ∑ j ∈ range (k+1), (−1)^j * k.choose j / riemannZeta (2j+2)`, `D k = ∑' n, μ n * g k (1/n²)`, `g k u = u (1 − u)^k`, `Riesz.G x = ∑' n, μ n * Riesz.h (x/n²)`, `Riesz.h u = u e^{−u}` |
| Primes in (x, (1+ε)x]: π((1+ε)x) − π(x) ~ εx/log x, so such a prime exists for large x (two statements) | `LeanClassics.PrimeGaps.primeCounting_window_isEquivalent`, `eventually_exists_prime_between` | `0 < ε → (x ↦ (π ⌊(1+ε)x⌋₊ : ℝ) − π ⌊x⌋₊) ~[atTop] (x ↦ ε * (x / Real.log x))`; `0 < ε → ∀ᶠ x in atTop, ∃ p, p.Prime ∧ x < p ∧ p ≤ (1+ε)x` |
| Cramér (1920), weak form: RH gives a prime in (x, x + Cx^{1/2+ε}] | `LeanClassics.PrimeGaps.exists_prime_between_of_riemannHypothesis` | `RiemannHypothesis → 0 < ε → ∃ C, ∀ᶠ x in atTop, ∃ p, p.Prime ∧ x < p ∧ p ≤ x + C * x^(1/2+ε)` |
| Cramér (1920): RH gives a prime in (x, x + C√x log x] for large x, with the window estimate behind it (two statements) | `LeanClassics.Cramer.exists_prime_between_of_riemannHypothesis`, `window_bound` | `RiemannHypothesis → ∃ C, ∀ᶠ x in atTop, ∃ p : ℕ, p.Prime ∧ x < p ∧ (p : ℝ) ≤ x + C * (Real.sqrt x * Real.log x)`; `window_bound`: under RH, e^a η ≤ ∑ Λ(n) ΔQ(log n) + 2η + e^{(a+2η)/2}(K₁ + K₂ log(5c/η + 3)) for a ≥ 1, 0 < η ≤ 1/2 |
| Selberg (1943) under RH, Saffari–Vaughan δ-form: the mean square of primes in short intervals | `LeanClassics.Selberg.selberg_mean_square` | `RiemannHypothesis → ∃ K, 0 ≤ K ∧ ∀ X δ, 0 < δ → δ ≤ 1 → 1 ≤ δ * X → ∫ x in X..2X, (ψ(x + δx) − ψ x − δx)² ≤ K · δ · X² · log(2/δ)²` |
| Selberg (1943) under RH: almost all intervals (x, x + f(x) log² x] contain a prime | `LeanClassics.Selberg.volume_no_prime_le` | `RiemannHypothesis → ∃ K, 0 ≤ K ∧ ∀ X H, 1 ≤ X → 16 log(4X)² ≤ H → H ≤ √X → volume {x ∈ (X, 2X] \| no prime p with x < p ≤ x + H} ≤ ofReal (K · X · log(4X)² / H)` |
| RH ⇔ ∑_{n ≤ N} Λ(n)/n = log N − γ + O(N^{−1/2+ε}) for every ε > 0, with the constant −γ identified (three statements) | `LeanClassics.VonMangoldtDivN.sum_vonMangoldt_div_of_riemannHypothesis`, `riemannHypothesis_of_sum_vonMangoldt_div`, `riemannHypothesis_iff_sum_vonMangoldt_div` | `RiemannHypothesis ↔ ∀ ε : ℝ, 0 < ε → (N ↦ ∑ n ∈ Finset.Icc 1 N, Λ n / (n : ℝ) − Real.log N + Real.eulerMascheroniConstant) =O[atTop] (N ↦ (N : ℝ)^(−1/2 + ε))`; the other two are its directions |
| RH ⇔ ∑_{p ≤ N} log p/p = log N + E + O(N^{−1/2+ε}) for every ε > 0, with E = −γ − ∑_{n≥1} (Λ(n) − w(n))/n, the series over prime powers p^k, k ≥ 2 (three statements) | `LeanClassics.MertensFirstRH.sum_log_prime_div_of_riemannHypothesis`, `riemannHypothesis_of_sum_log_prime_div`, `riemannHypothesis_iff_sum_log_prime_div` | `RiemannHypothesis ↔ ∀ ε : ℝ, 0 < ε → (N ↦ ∑ p ∈ Finset.Icc 1 N with p.Prime, Real.log p / p − Real.log N − E) =O[atTop] (N ↦ (N : ℝ)^(−1/2 + ε))`, `E = −Real.eulerMascheroniConstant − ∑' n, (Λ n − w n) / n`, `w n = if n.Prime then Real.log n else 0`; the other two are its directions |
| Mertens' first constant in classical form: ∑_{n≥1} (Λ(n) − w(n))/n = ∑_p log p/(p(p − 1)), so E = −γ − ∑_p log p/(p(p − 1)), and the RH criterion restated with it (three statements) | `LeanClassics.MertensFirstConstant.hasSum_d`, `E_eq`, `riemannHypothesis_iff_sum_log_prime_div'` | `HasSum MertensFirstRH.d (∑' p : Nat.Primes, Real.log p / (p * (p − 1)))`, `MertensFirstRH.E = −Real.eulerMascheroniConstant − ∑' p : Nat.Primes, Real.log p / (p * (p − 1))`, `RiemannHypothesis ↔ ∀ ε : ℝ, 0 < ε → (N ↦ ∑ p ∈ Finset.Icc 1 N with p.Prime, Real.log p / p − Real.log N + Real.eulerMascheroniConstant + ∑' p : Nat.Primes, Real.log p / (p * (p − 1))) =O[atTop] (N ↦ (N : ℝ)^(−1/2 + ε))` |
| RH ⇔ Mertens' second theorem with a square-root error: ∑_{p ≤ x} 1/p = log log x + B + O(x^{−1/2+ε}) for every ε > 0, B = 1 − log log 2 + ∫₂^∞ (S(t) − log t)/(t log² t) dt (three statements) | `LeanClassics.MertensSecondRH.sum_inv_prime_of_riemannHypothesis`, `riemannHypothesis_of_sum_inv_prime`, `riemannHypothesis_iff_sum_inv_prime` | `RiemannHypothesis ↔ ∀ ε : ℝ, 0 < ε → (x ↦ P x − Real.log (Real.log x) − B) =O[atTop] (x ↦ x^(−1/2 + ε))`, `P x = ∑ p ∈ Finset.Icc 0 ⌊x⌋₊ with p.Prime, (1 / p : ℝ)`, `B = 1 − Real.log (Real.log 2) + ∫ t in Ioi 2, MertensSecond.h t`, `h t = t⁻¹ * (S t − Real.log t) / Real.log t ^ 2`; the other two are its directions |
| RH ⇔ Mertens' third theorem with a square-root error, ∏_{p ≤ x} (1 − 1/p)⁻¹ = e^γ log x (1 + O(x^{−1/2+ε})), in log and product forms (two statements) | `LeanClassics.MertensThirdRH.riemannHypothesis_iff_log_prod`, `riemannHypothesis_iff_prod` | `RiemannHypothesis ↔ ∀ ε : ℝ, 0 < ε → (x ↦ Real.log (Q x) − Real.log (Real.log x) − Real.eulerMascheroniConstant) =O[atTop] (x ↦ x^(−1/2 + ε))`; `RiemannHypothesis ↔ ∀ ε : ℝ, 0 < ε → (x ↦ Q x / (Real.exp Real.eulerMascheroniConstant * Real.log x) − 1) =O[atTop] (x ↦ x^(−1/2 + ε))`, `Q x = ∏ p ∈ Finset.Icc 0 ⌊x⌋₊ with p.Prime, (1 − 1 / (p : ℝ))⁻¹` |
| Riemann (1859): Ξ(t) = ξ(1/2+it) is real and even; its real zeros are the zeros of ζ on the line | `LeanClassics.Lagarias.im_xi_half_add_eq_zero`, `xi_half_sub_eq`, `riemannZeta_half_add_eq_zero_iff` | `(ξ (1/2 + t·I)).im = 0`; `ξ (1/2 − t·I) = ξ (1/2 + t·I)`; `ζ (1/2 + t·I) = 0 ↔ ξ (1/2 + t·I) = 0`, same ξ |
| Riemann (1859), his own formulation: RH ⇔ every zero of Ξ(t) = ξ(1/2+it) is real | `LeanClassics.XiReal.riemannHypothesis_iff_xi_zeros_real` | `RiemannHypothesis ↔ ∀ t : ℂ, Lagarias.ξ (1/2 + t·I) = 0 → t.im = 0` |
| Davenport's constant ∑_ρ Re(1/ρ) | `LeanClassics.ZeroSum.hasSum_re_inv_zeros` | `HasSum` over `{ρ // ζ ρ = 0 ∧ 0 < Re ρ < 1}` of `(analyticOrderAt riemannZeta ρ).toNat * Re(1/ρ)` to `1 + γ/2 − log(4π)/2` (γ = `Real.eulerMascheroniConstant`) |
| Li's criterion (Li 1997; zero-sum form of Bombieri–Lagarias 1999): RH ⇔ λ_n ≥ 0 for all n ≥ 1, and the strict form RH ⇔ λ_n > 0 for all n ≥ 1; λ_n is the absolutely convergent sum of real parts (see the note below); also λ_0 = 0, λ_1 = 1 + γ/2 − ½ log 4π (four statements) | `LeanClassics.Li.riemannHypothesis_iff_liCoeff_nonneg`, `riemannHypothesis_iff_liCoeff_pos`, `liCoeff_zero`, `liCoeff_one` | `RiemannHypothesis ↔ ∀ n : ℕ, 1 ≤ n → 0 ≤ liCoeff n`; the same with `0 < liCoeff n`; `liCoeff n = ∑'` over `StripZero` of `(analyticOrderAt riemannZeta ρ).toNat * (1 − (1 − 1/ρ)^n).re` (summable: `summable_li`) |
| ∑ 1/\|ρ\|² criterion: RH ⇔ ∑ m_ρ/\|ρ\|² = 2 + γ − log 4π | `LeanClassics.ZeroSum.riemannHypothesis_iff_tsum_mult_div_normSq`, `hasSum_mult_div_normSq` | `RiemannHypothesis ↔ ∑'` over `StripZero` of `(analyticOrderAt riemannZeta ρ).toNat / normSq ρ = 2 + γ − log(4π)`; unconditionally the sum is `HasSum` to `2 + γ − log(4π) + ½ ∑' m_ρ(1 − 2 Re ρ)²/(normSq ρ · normSq (1 − ρ))` |
| Riemann (1859): only trivial zeros outside the strip | `LeanClassics.TrivialZeros.riemannZeta_eq_zero_iff`, `..._ofReal_eq_zero_iff` | `ζ s = 0 ↔ (∃ n : ℕ, s = −2(n+1)) ∨ (0 < Re s < 1 ∧ ζ s = 0)`; for real x, `ζ x = 0 ↔ ∃ n : ℕ, x = −2(n+1)` |
| Euler–Mascheroni bounds | `LeanClassics.EulerGammaBounds.eulerMascheroniConstant_gt`, `_lt`, `exp_eulerMascheroniConstant_gt`, `_lt` | `0.57715 < γ < 0.57725`, `1.78095 < e^γ < 1.78115` (from `H(n) − log n − 1/(2n) ≤ γ ≤ H(n) − log(n + 1/2)` at `n = 40`) |
| Robin's inequality fails at its 26 small exceptions (incl. 5040) | `LeanClassics.Robin.not_robinIneq_of_mem_exceptions`, `not_robinIneq_5040` | `n ∈ {3, 4, 5, 6, 8, …, 2520, 5040} → ¬ σ(n) < e^γ n log log n`; that no other `3 ≤ n ≤ 5040` fails is `RobinFinite.robinIneq_of_le_5040` below; not proved: Robin's criterion (RH ⟺ the inequality for all `n > 5040`) in either direction |
| Robin ⇒ Lagarias, pointwise (Lagarias 2002, Lemma 3.1) | `LeanClassics.Robin.exp_mul_log_log_lt_exp_harmonic_mul_log`, `lagarias_strict_of_robinIneq`, `lagariasIneq_of_robinStatement` | `3 ≤ n → e^γ n log log n < exp(H n) log(H n)`; `σ(n) < e^γ n log log n → σ(n) < H n + exp(H n) log(H n)`; the `n ≤ 5040` part is `RobinFinite.lagariasIneq_of_le_5040` below |
| Robin's inequality for `n ≤ 5040` off the 26 exceptions, so the exceptions are exactly the failures there (finite check: 31 kernel-checked chunk certificates from `scripts/robin_chunks.py`, `σ` by divisor pairs `d ≤ √n`) | `LeanClassics.RobinFinite.robinIneq_of_le_5040`, `robinIneq_iff_of_le_5040`, `not_robinIneq_of_le_two`, `robinStatement_iff` | `3 ≤ n → n ≤ 5040 → n ∉ exceptions → σ(n) < e^γ n log log n`; `n ≤ 5040 → (σ(n) < e^γ n log log n ↔ 3 ≤ n ∧ n ∉ exceptions)`; `RobinStatement ↔ ∀ n ≥ 3, n ∉ exceptions → RobinIneq n` |
| Lagarias's inequality for `n ≤ 5040`, so Robin's statement gives it for every `n` | `LeanClassics.RobinFinite.lagariasIneq_of_le_5040`, `lagariasIneq_of_robinStatement'` | `n ≤ 5040 → σ(n) ≤ H n + exp(H n) log(H n)`; `RobinStatement → ∀ n, σ(n) ≤ H n + exp(H n) log(H n)`. Not proved: Lagarias's criterion (the inequality for all `n` ⟺ RH) |
| Robin's statement reduces to superabundant numbers | `LeanClassics.RobinFinite.robinStatement_iff_superabundant` | `RobinStatement ↔ ∀ n, IsSuperabundant n → 5040 < n → RobinIneq n`, `IsSuperabundant n := 0 < n ∧ ∀ k, 0 < k → k < n → σ(k)/k < σ(n)/n`; uses the finite checks `robinIneq_of_le_5759` and `σ(m)/m < 19345/5040` for `m ≤ 5040`. A reduction only: Robin's criterion is not proved |
| Robin's inequality for odd `n` and for squarefree `n` (Choie–Lichiardopol–Moree–Solé 2007, Thms 2 and 1), **conditional on one named hypothesis** `RSPrimorialBound` (Rosser–Schoenfeld 1962 Thm 15 at primorials `N_k`, `k ≥ 5`, constant 2.51; not proved here) | `LeanClassics.RobinOddSquarefree.robinIneq_of_odd`, `robinIneq_of_squarefree`, `not_robinIneq_odd_exceptions`, `not_robinIneq_squarefree_exceptions`; unconditional parts `robinIneq_of_odd_of_card_le`, `robinIneq_of_squarefree_of_card_le` | `RSPrimorialBound → Odd n → n ∉ {1,3,5,9} → RobinIneq n`; `RSPrimorialBound → Squarefree n → n ∉ {1,2,3,5,6,10,30} → RobinIneq n`; both lists exact; unconditional for `n > 5040` with `ω(n) ≤ 4`. CLMS prove both unconditionally on paper; discharging the hypothesis is open here |
| Robin's inequality, at most three prime factors | `LeanClassics.Robin.robinIneq_of_card_primeFactors_le_three` | `5040 < n → n.primeFactors.card ≤ 3 → σ(n) < e^γ n log log n` (unconditional), via `σ(n)/n < ∏_{p∣n} p/(p−1)` (`sigma_div_lt_prod_primeFactors`) |
| Gronwall (1913): limsup σ(n)/(n log log n) = e^γ | `LeanClassics.Gronwall.gronwall_upper`, `gronwall_lower`, `robin_constant_optimal` | `ε > 0 → ∀ᶠ n, σ(n) ≤ (e^γ+ε) n log log n` and `ε > 0 → ∃ᶠ n, (e^γ−ε) n log log n < σ(n)`; so `c < e^γ → ∃ᶠ n, ¬ σ(n) < c n log log n`. From the repo's Mertens' third theorem (`MertensThird.tendsto_prod_div_log`) |
| Nicolas (1983), unconditional half: primorials are the champions of n/φ(n), and the criterion's right-hand side ⟺ f(x) < 1 for every x ≥ 2, with f(x) = e^γ log θ(x) ∏_{p≤x}(1 − 1/p) and f(x) → 1 | `LeanClassics.Nicolas.div_totient_le_primorialK`, `primorialK_le`, `nicolasIneq_iff`, `nicolasStatement_iff`, `tendsto_nicolasFunction`, `tendsto_primorialK_div` | `N_k = primorialK k = ∏_{i<k} nth Prime i`; `n ≠ 0 → n/φ(n) ≤ N_ω/φ(N_ω)` and `N_ω ≤ n` (`ω = n.primeFactors.card`); `NicolasIneq k := e^γ log log N_k < N_k/φ(N_k)`, `NicolasStatement := ∀ k ≥ 1, NicolasIneq k`; `NicolasIneq (π ⌊x⌋₊) ↔ nicolasFunction x < 1`; `NicolasStatement ↔ ∀ x ≥ 2, nicolasFunction x < 1`; `Tendsto nicolasFunction atTop (𝓝 1)`; `N_k/(φ(N_k) log log N_k) → e^γ`. Not proved: Nicolas's criterion (RH ⟺ `NicolasStatement`) in either direction |
| Landau (1903): limsup n/(φ(n) log log n) = e^γ | `LeanClassics.Nicolas.eventually_div_totient_lt`, `frequently_lt_div_totient` | `e^γ < c → ∀ᶠ n, n/φ(n) < c log log n`; `c < e^γ → ∃ᶠ n, c log log n < n/φ(n)` (at the primorials) |
| Kusmin (1927), Landau (1928); Graham–Kolesnik Thm 2.1, first-derivative test | `LeanClassics.VanDerCorput.kusmin_landau`, `kusmin_landau_inv`, `kusmin_landau_discrete` | `f'` = derivative of `f` on `[m, m+N−1]` (`m ∈ ℤ`), `f'` monotone there, `k+λ ≤ f' ≤ k+1−λ` (`k ∈ ℤ`, `0 < λ ≤ 1/2`) ⇒ `‖∑_{n<N} e(f(m+n))‖ ≤ cot(πλ/2)`, and `≤ 1/λ`; `e x = exp(2πix)`. Attained at `f(t) = t/2`, `N = 1` (`sum_e_half_le`). Control `controls/plant_van_der_corput.sh` |
| van der Corput (1922); Graham–Kolesnik Thm 2.2, second-derivative test | `LeanClassics.VanDerCorput.van_der_corput_second`, `van_der_corput_second_delta` | `f'`, `f''` = derivatives of `f`, `f'` on `[m, m+N−1]` (`m ∈ ℤ`), `λ ≤ f'' ≤ αλ` there (`λ > 0`) ⇒ `‖∑_{n<N} e(f(m+n))‖ ≤ 4αN√λ + 7/√λ`; for `N ≥ 1` and any `0 < δ ≤ 1/2`, `≤ (αλ(N−1)+2)(2δ/λ + 1 + 1/δ)`. From `kusmin_landau_inv` on the blocks where `⌊f'+δ⌋` is constant. Control `controls/plant_van_der_corput_second.sh` |
| Weyl (1916), van der Corput (1931); Graham–Kolesnik Lemma 2.5, Weyl–van der Corput inequality (A-process) | `LeanClassics.VanDerCorput.weyl_van_der_corput`, `weyl_van_der_corput_norm`, `weyl_van_der_corput_unimodular` | `u : ℕ → ℂ`, `1 ≤ H` ⇒ `‖∑_{n<N} u n‖² ≤ (N+H−1)/H · Re ∑_{\|d\|<H} (1 − \|d\|/H) C(d)`, `C(d) = ∑_{0≤k, k+d<N} u(k+d) conj(u k)`; norm form `≤ (N+H−1)/H · (∑_{n<N} ‖u n‖² + 2∑_{1≤h<H} (1 − h/H) ‖∑_{n<N−h} u(n+h) conj(u n)‖)`; unimodular form with `∑‖u n‖² = N` | Zero-extend `u`, Cauchy–Schwarz over the `N+H−1` windows of length `H`, regroup the cross terms by `h − h'` (`H − \|d\|` pairs each). Control `controls/plant_van_der_corput_weyl.sh` |

Statements mention only Mathlib's `riemannZeta`, `Complex.re/im`, `analyticOrderAt`, `finsum`, `Set.ncard`,
`ArithmeticFunction.moebius`, `Chebyshev.psi`, `Chebyshev.theta`, `Nat.primeCounting`, `Nat.Prime`, `Finset.filter`, `Nat.floor`, `intervalIntegral`, `completedRiemannZeta₀`, `logDeriv`, `StrictMonoOn`, `HasSum`, `HasProd`, `Complex.exp`, `Complex.Gammaℝ`, `Complex.Gamma`, `Real.eulerMascheroniConstant`, `Real.rpow`, `Real.log`, `Matrix.det`, `Complex.normSq`, `deriv`, `Asymptotics` and
`RiemannHypothesis`.

How they are proved:
* Hardy: zeta23's unconditional Theorem A/B cumulative forms give N₀*(0,T) ≥ (1/3)·N(0,T) for large T,
  and N(0,T) → ∞ (`Zeta23.tendsto_Ncount_zero_atTop` with `Zeta23.riemannVonMangoldt_zeta`). A finite
  set of on-line zeros would bound N₀*.
* Riemann–von Mangoldt: zeta23 proves only the dyadic window form; this file re-runs its argument
  principle on one window (c, T₂] with a fixed zero-free height c, and telescopes zeta23's dyadic
  Stirling estimate using the exact identity F(2T) − F(T) = T·ell1(T)/(2π), F(T) = (T/2π)(log(T/2π) − 1).
* Corollaries: N(T) − F(T) = O(log T) = o(T log T); Selberg from N ≥ (T log T)/(4π) eventually and
  zeta23's N₀* ≥ (1/3)N.
* Littlewood: Mathlib-only (does not use zeta23). Partial summation gives 1/ζ(s) = s·mellin f(−s) on
  Re s > 1 with f = 1_{t>1}·M(⌊t⌋); the bound makes the Mellin transform holomorphic on Re s > 1/2;
  (s−1)ζ(s)·s·mellin f(−s) − (s−1) vanishes there by the identity theorem, so ζ ≠ 0 on Re s > 1/2;
  Λ(s) = Λ(1−s) handles Re s < 1/2. The converse is `MertensRH` below.
* Gaps: N(T+H) − N(T) ≥ (H/2π)(log(T/2π) − 1) − C(log(T+H) + log T) > 0 for H = 2π(3C+1), T large.
* ∑ m/γ²: zeta23's local count N(t, t+1] ≤ A₀ log(|t|+3) bounds each unit window by A₀ log(n+3)/n²
  ≤ 4A₀ n^{-3/2}. ∑ m/γ: the window sum up to T is ≥ N(T)/T ≥ log T/(4π).
* Zero-free region: a restatement of PrimeNumberTheoremAnd's `ZetaZeroFree` (vendored in zeta23,
  `Zeta23.FromPNTPlus.ZetaBounds`) plus Mathlib's Re s ≥ 1; the proof is theirs, only the wrapper is ours.
* ζ < 0 on (0,1): PNT+'s Euler–Maclaurin form at N = 1 gives ζ(σ) = 1/2 − 1/(1−σ) + σ∫_1^∞(⌊x⌋+1/2−x)x^{−σ−1},
  and the last term has norm ≤ 1/2.
* de la Vallée Poussin: 3 + 4cos θ + cos 2θ ≥ 0 applied to −Re ζ'/ζ = ∑ Λ(n) n^{−σ} cos(t log n), with the
  one-sided bounds from zeta23's identity Re ξ'/ξ(s) = ∑ m_ρ(σ − β)/|s − ρ|² (proved there without
  Hadamard) and its Γℝ'/Γℝ bound; σ = 1 + 1/(2K log(4+2|γ|)), K = 8C + 13, gives β ≤ 1 − 1/(14K log(4+2|γ|)).
  Prior art: upstream PrimeNumberTheoremAnd states the same classical region as `ZetaZeroFree1`, and
  openai/math has one too. Neither is in zeta23's vendored PNT+ prefix, and neither was checked here, so
  this is an independent, audited proof, not the only one.
* de la Vallée Poussin, explicit (`DVPExplicit`): the same argument with every constant written out. The only
  non-explicit input of `DVP`, zeta23's ‖Γℝ'/Γℝ(w)‖ ≤ C log(2 + ‖w‖), is replaced by the one-sided
  Re Γℝ'/Γℝ(s) ≤ (1/2) log(‖s‖ + 4) − 1/2 on Re s ≥ 1, from ψ(z) = ψ(z + 2) − 1/z − 1/(z + 1) and Arda's
  ‖ψ(w) − log w‖ ≤ 1/(Re w − 1) on Re w ≥ 2 (vendored byte-identical as `ArdaDigamma`, a second copy of
  problems/speiser's). This gives `four_div_le`, then σ = 1 + (1/22)/log(|γ| + 2) gives R = 150 for |γ| ≥ 1 and
  σ = 1 + 0.16/log|γ| gives R = 40 for |γ| ≥ e¹⁶ (the method's limit is about 34.8). Published constants are far
  smaller (Kadiri 2005: 5.70176; Mossinghoff–Trudgian 2015: 5.573412; MTY 2024: 5.558691; BTY: 4.896, as stated in
  PNT+'s IEANTN stubs, all `sorry` at PNT+ 127b50e3). Searched for an explicit Lean region with no `sorry`: PNT+
  127b50e3 (only the non-explicit `ZetaZeroFree1`), openai/math 1581d4cb (only the non-explicit
  `exists_zeta_large_height_zero_free_region`), Mathlib 51e6992e (Re s ≥ 1 only); none found. Isabelle's AFP
  PNT_with_Remainder has R = 952320 with log(|γ| + 2).
* Lagarias: (⇒) every term of zeta23's ∑ m_ρ(σ − β)/|s − ρ|² is positive when all β = 1/2.
  (⇐) d/dσ |ξ(σ+iγ)|² = 2|ξ|² Re ξ'/ξ ≥ 0, so a zero β + iγ with β > 1/2 forces ξ = 0 on all of
  (1/2, β] + iγ, contradicting finiteness of zeros in a window.
* Sondow–Dumitrescu: d/dσ |ξ(σ+it)|² = 2|ξ|² Re ξ'/ξ, positive under RH by Lagarias (⇒) wherever ξ ≠ 0,
  and ξ has finitely many zeros on the segment, so |ξ| is strictly increasing. Conversely monotone |ξ|
  vanishes on (1/2, β] + iγ below a zero β + iγ, contradicting finiteness of zeros in a window.
* Davenport's constant: zeta23's Re ξ'/ξ(1) = ∑ m_ρ (1 − β)/|1 − ρ|², reindexed by ρ ↦ 1 − ρ̄ to ∑ m_ρ Re(1/ρ),
  and ξ'(1)/ξ(1) = Λ₀(1) = 1 + (γ − log 4π)/2 by Mathlib's `completedRiemannZeta₀_one`.
* Li's criterion: λ_n here is ∑_ρ m_ρ Re(1 − (1 − 1/ρ)ⁿ), absolutely convergent since
  Re(1 − (1 − u)ⁿ) = n Re u + O_n(|u|²) with u = 1/ρ, Re u = β/|ρ|² ≤ 1/|ρ|² and ∑ m_ρ/|ρ|² < ∞. Li's
  λ_n (sum over ρ and ρ̄ together, or the symmetric limit) is real and equal to it because the zeros are
  closed under conjugation; that identification, and Li's formula λ_n = (1/(n−1)!) dⁿ/dsⁿ[s^{n−1} log ξ(s)]
  at s = 1, are NOT proved here. (⇒) |1 − 1/ρ| = 1 when β = 1/2, so every term is ≥ 0; strictly, some
  zero has (1 − 1/ρ)ⁿ ≠ 1 (infinitely many zeros, `RvM.not_summable_mult_div_im`; n n-th roots of unity).
  (⇐) a zero with β ≠ 1/2 gives, after ρ ↦ 1 − ρ̄, one with |1 − 1/ρ| > 1. Let M > 1 be the largest
  |1 − 1/ρ| (finitely many zeros have |1/ρ| ≥ δ), S the zeros attaining it. Compactness of the torus gives
  arbitrarily large n with Re((w/M)ⁿ) ≥ 1/2 for every w of S; the S terms are then ≤ 1 − Mⁿ/2, the other
  near ones ≤ 1 + r₂ⁿ (r₂ < M), the far ones ≤ (n + n²(1 + δ)ⁿ) m_ρ/|ρ|², so λ_n < 0 for such n.
* Trivial zeros: Mathlib-only. For Re s ≤ 0, s ≠ 0, put w = 1 − s; in ζ(1 − w) = 2(2π)^{−w}Γ(w)cos(πw/2)ζ(w)
  only cos(πw/2) can vanish, so w is an odd integer. The real case adds ζ < 0 on (0,1) from RealZeros.
* Exponent of convergence: for a > 1 the window method of ∑ m_ρ/γ² with ∑ log(k+3)/k^a < ∞; for a ≤ 1,
  only finitely many zeros have γ < 1 and γ^a ≤ γ beyond, so summability would contradict ∑ m_ρ/γ = ∞.
* Ξ real and even: ξ(1 − s) = ξ(s) and ξ(s̄) = conj ξ(s) from zeta23; zeros via zeta23's `xi_eq_zero_iff`.
* Ξ's zeros real: zeta23's `xi_eq_zero_iff` (ξ(s) = 0 iff s is a zero of ζ in the open strip) and `TrivialZeros.riemannZeta_eq_zero_iff`; Re(1/2 + it) = 1/2 − Im t.
* Lindelöf: |ζ(1+it)| ≪ log|t| is PNT+'s `ZetaUpperBnd`; on Re s = 0 the functional equation and
  |Γ(1−it)|² = πt/sinh(πt) (reflection plus conjugation) give |ζ(it)| ≤ |t|^{1/2}|ζ(1−it)|. Mathlib's
  `PhragmenLindelof.vertical_strip` is applied, for each t₀, to (s−1)ζ(s)·e^{(s−it₀)²}·(1+|t₀|)^{−(3−s)/2}; the
  Gaussian keeps the boundary bounds uniform in t₀, and |ζ(s)| ≪ |t|e^{2|t|} in the strip (PNT+'s
  Euler–Maclaurin formula with N = 1, the functional equation, |Γ(w)| ≤ Γ(Re w)) gives the growth hypothesis.
* Redheffer: R is the divisibility matrix Z (unit upper triangular) with its first column set to ones.
  Splitting that column as e₁ + (0,1,…,1) gives det R = 1 + (adj Z · u)₁ (Cramer), and row 1 of adj Z is μ
  because μZ = e₁ (∑_{d∣k} μ(d) = [k=1]). The criterion is then Littlewood's. An earlier Lean proof of the
  identity exists outside this package; this one is
  written independently and audited here.
* ∑ 1/|ρ|²: split m/|ρ|² = mβ/|ρ|² + m(1−β)/|ρ|²; the first part is Davenport's constant. Reindexing by
  ρ ↦ 1 − ρ̄ and averaging, twice the difference of the two parts is ∑ m(1−2β)²/(|ρ|²|1−ρ|²) ≥ 0, using
  |1−ρ|² − |ρ|² = 1 − 2β. That sum vanishes iff every β = 1/2.
* ξ′ zeros: for Re s > 1/2, RH gives ξ(s) ≠ 0 and Re ξ′/ξ(s) > 0 (Lagarias, ⇒), so ξ′(s) ≠ 0; ξ′(1−s) = −ξ′(s).
* Hadamard: G(s) = ∑ m_ρ(1/(s−ρ) + 1/ρ) is dominated near any s₀ with ξ(s₀) ≠ 0 by K·m_ρ/(1+γ_ρ²) (zeta23's zero-density sum), so it is holomorphic on U = {ξ ≠ 0}, which is connected (complement of a countable set). Re G = Re ξ′/ξ + Davenport's constant (zeta23's Re ξ′/ξ = ∑ m_ρ Re 1/(s−ρ) plus `hasSum_re_inv_zeros`), so ξ′/ξ − G + const has real part 0 on U; by the open mapping theorem it is constant, and it vanishes at s = 0 since ξ′/ξ(0) = −Λ₀(1) and G(0) = 0.
* Hadamard product: |(1 − z)e^z − 1| ≤ 3|z|² for |z| ≤ 1 and ∑ m_ρ/|ρ|² < ∞ give a locally uniformly convergent product P (Mathlib's `hasProdUniformlyOn_one_add`), so P is entire. Off the zeros `logDeriv_tprod_eq_tsum` and the partial fractions give logDeriv P = ξ′/ξ + Davenport's constant = logDeriv Q for Q = 2ξ(s)e^{const·s}; so P/Q has derivative 0 on the connected set {ξ ≠ 0}, equals 1 at s = 0, and P = Q on that dense set, hence everywhere.
* ζ′/ζ partial fractions: ζ(z) = 2ξ(z)/(z(z−1))·Γℝ(z)⁻¹ for z ≠ 0, 1 (Mathlib's `riemannZeta_def_of_ne_zero`, `completedRiemannZeta_eq`), with 1/Γℝ entire; ζ(s) ≠ 0 rules out the poles −2n of Γℝ other than 0. Take logarithmic derivatives and insert `hasSum_logDeriv_ξ`.
* ζ product: ζ = 2ξ/(s(s−1))·Γℝ⁻¹, Γℝ(s) = π^{−s/2}Γ(s/2) and (s/2)Γ(s/2) = Γ(s/2+1), with the ξ product; s = 0 and s = −2n are checked directly (ζ(0) = −1/2, and both sides vanish at −2n).
* von Koch: zeta23's Weil explicit formula (`EF_lit_zeta`) applied to the C² compactly supported k(u) = e^{u/2}s(2u)(1 − s((u − a)/η)), s = `Real.smoothTransition`, η = x^{−1/2}; a = log x and a = log x − η bracket ψ(x). The main term ∫k(u)e^{u/2}du is x + O(√x); under RH every zero ordinate γ is real and |h(γ)| ≤ ‖k′‖₁^{1−θ}‖k″‖₁^θ/|γ|^{1+θ} with ‖k′‖₁ ≪ √x log x, ‖k″‖₁ ≪ √x(log x + 1/η), so the zero sum is ≪ x^{1/2+θ/2} log x by `summable_mult_div_im_rpow`; the Γ-integral is bounded the same way from |Re ψ(1/4 + ir/2)| ≪ log(2 + |r|). Explicitly |ψ(x) − x| ≤ C x^{1/2+ε} for x ≥ 16, 0 < ε ≤ 1.
* θ and π: ψ − θ = O(√x) (Mathlib's `Chebyshev.isBigO_psi_sub_theta_sqrt`) carries the ψ criterion to θ. Mathlib's Abel summation gives π(x) = θ(x)/log x + ∫₂ˣ θ(t)/(t log²t) dt and θ(x) = π(x) log x − ∫₂ˣ π(t)/t dt; the fundamental theorem of calculus gives the same identities for t ↦ t and Li up to constants (Li(x) = x/log x − 2/log 2 + ∫₂ˣ dt/log²t, Li(x) log x − ∫₂ˣ Li(t)/t dt = x − 2). Subtracting, and ∫₂ˣ t^{r−1} dt ≤ x^r/r, each error transfers with exponent 1/2+ε (log x ≤ x^{ε/2}/(ε/2) absorbs the log x factor).
* Ω-theorems: the ψ and Littlewood continuation arguments run with a single exponent α ∈ (0, 1): ψ(x) − x = O(x^α) (or M(n) = O(n^α)) continues −ζ'/ζ − ζ (or 1/ζ) holomorphically to Re s > α, so ζ has no zeros there. Hardy's zeros on Re s = 1/2 contradict this for α < 1/2; smaller α is raised to 1/4 first. Uses `Hardy`, so it rests on zeta23.
* Unit window: Riemann–von Mangoldt at T and T + 1, and F(T+1) − F(T) ≤ log(T+1)/2π for F(T) = (T/2π)log(T/2π) − T/2π since T log(1 + 1/T) ≤ 1.
* Mertens: zeta23's `Zeta23.Cheb.mertensFirst` (von Mangoldt form, ported from PNT+) plus Abel summation (Mathlib's `sum_mul_eq_sub_integral_mul₁`) of Λ − 1_prime·log against 1/t, whose partial sums ψ − θ are O(√t), gives the prime form. A second Abel summation against 1/log t gives ∑ 1/p = S(x)/log x + ∫₂ˣ S(t)/(t log²t) dt with S(t) = log t + R(t), |R| ≤ K; ∫₂ˣ dt/(t log t) = log log x − log log 2 and ∫ R/(t log²t) converges on (2, ∞) with tail ≤ K/log x (∫ₓ^∞ dt/(t log²t) = 1/log x).
* Mertens' third: for σ = 1 + ε, Abel summation to infinity gives ∑_p p^{−σ} = ε∫₂^∞ t^{−σ}P(t) dt (P(t) = ∑_{p≤t} 1/p), and with P = log log t + B + r, |r| ≤ K/log t, the substitution t = e^{v/ε} turns ε∫₂^∞ t^{−σ}(P − B) dt + log ε into ∫_{ε log 2}^∞ e^{−v} log v dv + o(1) → ∫₀^∞ e^{−v} log v dv = Γ′(1) = −γ (Mathlib's `hasDerivAt_GammaIntegral`, `eulerMascheroniConstant_eq_neg_deriv`; dominated convergence for the r-term). Mathlib's Euler product `riemannZeta_eulerProduct_exp_log` gives log ζ(σ) = ∑_p p^{−σ} + ∑_p δ(p^{−σ}) with δ(y) = −log(1 − y) − y, |δ(y)| ≤ 2y², and `riemannZeta_residue_one` gives log ζ(1 + ε) + log ε → 0; dominated convergence on ∑_p δ(p^{−σ}) yields B = γ − ∑_p δ(1/p). Exponentiating ∑_{p≤x} −log(1 − 1/p) = P(x) + ∑_{p≤x} δ(1/p) gives the product. Mathlib-only beyond `MertensSecond`.
* PNT: zeta23 vendors PNT+'s `MediumPNT`, ψ(x) − x = O(x·exp(−c (log x)^{1/10})), which is sorry-free there and shows only the three standard axioms (zeta23 does not vendor PNT+'s `Wiener.lean`, whose two sorrys are the open question for the map's PNT+ citation). ψ − θ = O(√x) (Mathlib) and √x ≤ x·exp(−c (log x)^{1/10}) for large x give θ. Abel summation (Mathlib's `primeCounting_eq_theta_div_log_add_integral`) gives π − Li = (θ(x) − x)/log x + ∫₂ˣ (θ(t) − t)/(t log²t) dt + 2/log 2; splitting the integral at √x, where exp(−c (log t)^{1/10}) ≤ exp(−(c/2)(log x)^{1/10}), gives the same error with c/2. Then π ~ x/log x from Li(x) = x/log x + O(√x + x/log²x), and p_n ~ n log n from π(p_n) = n + 1 by taking logarithms twice.
* Landau: μ·log = −μ ∗ Λ (Mathlib's `sum_moebius_mul_log_eq` and ζ ∗ μ = 1) and `sum_Ioc_mul_eq_sum_sum` give ∑_{n≤N} μ(n) log n = −∑_{d≤N} μ(d) ψ(N/d). Since ∑_{d≤N} μ(d)⌊N/d⌋ = 1, |∑ μ(d) N/d| ≤ N + 1; ψ ~ x gives |ψ(y) − y| ≤ εy + C_ε, and ∑_{d≤N} 1/d ≤ 1 + log N, so the sum is ≤ εN log N + O_ε(N). Stirling's lower bound gives ∑_{n≤N} log(N/n) ≤ N, which turns this into |M(N)| ≤ εN + O_ε(N/log N).
* L(x) = o(x), ∑ λ(n)/n = 0: uses `LiouvilleRH` (λ = q ∗ μ, q the indicator of the squares, ∑ \|q(a)\|/a < ∞), `Landau` and `MoebiusSum`. `sum_Ioc_mul_eq_sum_sum` gives L(N) = ∑_{a≤N} q(a) M(⌊N/a⌋) and ∑_{n≤N} λ(n)/n = ∑_{a≤N} (q(a)/a) m(⌊N/a⌋), m(y) = ∑_{n≤y} μ(n)/n. Each term of L(N)/N is at most \|q(a)\|\|M(m)\|/m with m = ⌊N/a⌋, so it tends to 0, and is at most \|q(a)\|/a (\|M(m)\| ≤ m); in the second sum m(⌊N/a⌋) → 0 and \|m\| ≤ B. Tannery's theorem (Mathlib's `tendsto_tsum_of_dominated_convergence`) finishes both.
* \|m(N)\| ≤ 1, ∑ λ(d)⌊N/d⌋ = ⌊√N⌋: uses `Landau.sum_moebius_floor` (∑_{d≤N} μ(d)⌊N/d⌋ = 1), `LiouvilleRH` and `LiouvilleLSeries.q_sq`. For \|f\| ≤ 1, N∑_{d≤N} f(d)/d − ∑_{d≤N} f(d)⌊N/d⌋ = ∑_{1<d≤N} f(d)(N/d − ⌊N/d⌋) has absolute value at most N − 1, so \|N m(N) − 1\| ≤ N − 1. Mathlib's `sum_Ioc_mul_zeta_eq_sum` turns ∑_{d≤N} λ(d)⌊N/d⌋ into ∑_{n≤N} q(n), q = λ ∗ 1, which is 1 on the squares and 0 elsewhere, and e ↦ e² maps [1, ⌊√N⌋] onto the squares in [1, N].
* Prime gaps: log((1+ε)x) − log x is constant, so the PNT gives π((1+ε)x) ~ (1+ε)x/log x and the window count ~ εx/log x → ∞. Under RH, if (x, y] with y = x + Cx^r, r = 1/2 + min(ε, 1/4), held no prime then θ(y) = θ(x), and y − x = (θ(x) − x) − (θ(y) − y) ≤ 3|C₀|x^r < Cx^r by `PiCriterion.theta_bound_of_riemannHypothesis`.
* ∑ μ(n)/n = 0: ∑_{d≤N} μ(d)⌊N/d⌋ = 1 gives N·m(N) = 1 + ∑ μ(d){N/d}. Split at a = ⌊N/K⌋: d ≤ a contributes ≤ N/K; on (a, N], ⌊N/d⌋ < K and ∑ μ(d)⌊N/d⌋ = ∑_{k≤K}(M(N/k) − M(a)), while summation by parts gives ∑_{a<d≤N} μ(d)/d = M(N)/(N+1) − M(a)/(a+1) + ∑ M(d)/(d(d+1)). With |M(n)| ≤ ηn + C_η (Landau) everything is ≤ N/K + ηN(3K+2) + O_{η,K}(1).
* RH ⇒ Lindelöf: under RH, B(z) = ζ(2 + it + z) has no zeros on |z| ≤ 3/2 − δ/4 (t ≥ 6), so zeta23/PNT+'s `LogOfAnalyticFunction` gives J with J(0) = 0, Re J = log|B| − log|B(0)|. Mathlib's `borelCaratheodory_zero` with |ζ(2 + it)| ≥ 1/3 and |ζ(s)| ≤ K|Im s| on Re s ≥ 1/2 (PNT+'s `ZetaUpperBnd`, `Lindelof.norm_zeta_le_right`) gives |J| ≤ 4M₁ on |z| = 1/2 and |J| ≤ 6 log(6Kt)/δ on |z| = 3/2 − δ. Hadamard's three circles, derived here from Mathlib's three-lines theorem (`norm_le_interp_of_mem_verticalClosedStrip'`) via z = e^w, gives |J(−(3/2 − 2δ))| ≪ (log t)^θ with θ < 1, so |ζ(1/2 + 2δ + it)| ≤ 2t^ε for large t (negative t by conjugation, bounded t by compactness). Phragmén–Lindelöf (Mathlib's `PhragmenLindelof.vertical_strip`) on 0 ≤ Re s ≤ b = 1/2 + 2δ for (s − 1)ζ(s)·e^{(s − it₀)²}·(1+|t₀|)^{−(3/2 − βs)}, generalising `Lindelof.h`, with the σ = 0 bound from `Lindelof.F_line_bounds`, gives |ζ(1/2 + it)| ≪ |t|^{2δ + ε} log|t|. Not proved: the converse, or Lindelöf unconditionally.
* RH ⇒ ζ^{±1} ≤ exp(C(log t)^{2−2σ+ε}): `RHLindelof`'s argument (`bc_bound`, `three_circles`, `norm_zeta_le_lin`, PNT+'s `LogOfAnalyticFunction`) with the centre moved to σ₁ + it: Borel–Carathéodory gives \|J\| ≤ 4M₁r₁/η on \|z\| ≤ r₁ = σ₁ − 1 − η (Re s ≥ 1 + η/2 on the larger disc) and \|J\| ≤ 4r₃ log(6Kt)/η on \|z\| ≤ r₃ = σ₁ − 1/2 − η. Three circles at r₂ = σ₁ − σ gives the exponent θ = log(r₂/r₁)/log(r₃/r₁) ≤ 2(1 + η − σ) + (1 + η − σ)/r₁ (log y ≤ y − 1 twice), at most 2 − 2σ + ε for η ≤ ε/8 and r₁ = 1 + 1/ε.
* RH ⇒ ζ′/ζ = O((log t)^{2−2σ+ε}): the same J, now from `LogOfAnalyticFunction` with r = r₃ so that J′ = B′/B on \|z\| ≤ r₃. Three circles at every radius r ∈ [r₁, σ₁ − σ + δ] bounds \|J\| by a^{1−θ(r)} b^{θ(r)} ≤ a^{1−θ} b^θ, θ = θ(σ₁ − σ + δ), once a ≤ b (t ≥ e^{M₁}); Mathlib's Cauchy estimate `Complex.norm_deriv_le_of_forall_mem_sphere_norm_le` on the circle of radius δ about σ − σ₁ gives \|ζ′/ζ(σ + it)\| ≤ a^{1−θ} b^θ/δ, and δ, η ≤ ε/8 keep θ ≤ 2 − 2σ + ε.
* Uniformity in σ: with η (and δ) chosen from σ₀ rather than σ, the centre σ₁, the radii r₁, r₃ and the constants a, D do not depend on σ, and `log_bound_general` and `deriv_bound_general` apply to every σ₀ ≤ σ ≤ 1.
* arg ζ under RH: J′ = B′/B and J(0) = 0 give B = B(0)e^J on the disc (B e^{−J} has zero derivative there; Mathlib's `IsOpen.is_const_of_deriv_eq_zero`), so L u = J(u − σ₁) + log B(0) is a continuous logarithm of ζ(u + it) on [σ, 2], and \|L σ − L 2\| ≤ \|J(σ − σ₁)\| + \|J(2 − σ₁)\| ≤ a^{1−θ}b^θ + a (three circles and the inner Borel–Carathéodory bound).
* ζ(σ + it) near ζ(σ): simultaneous Dirichlet approximation, proved here by pigeonhole (`exists_simultaneous_approx`: Q^k + 1 points (fract(mα_j))_j in Q^k boxes), gives 1 ≤ d ≤ Q^N with d·L·log(n + 1)/(2π) within 1/Q of an integer for n < N; at t = Ld ≥ T each (n + 1)^{−it} is within 2π/Q of 1, so \|ζ(σ + it) − ζ(σ)\| ≤ (2π/Q)ζ(σ) + 2∑_{n ≥ N}(n + 1)^{−σ}. Unboundedness uses Mathlib's `riemannZeta_residue_one` for \|ζ(σ)\| ≥ 1/(2(σ − 1)) near 1.
* Convexity: `RHLindelof.hg` (F(s)e^{(s − it₀)²}(1 + |t₀|)^{−(α − βs)}, F = (s − 1)ζ) and `hg_line_bound` with Mathlib's `PhragmenLindelof.vertical_strip` on σ₁ ≤ Re s ≤ σ₂ (growth from `Lindelof.norm_zeta_le_strip`); the line bounds for F come from the hypotheses for |t| ≥ 3 and compactness for |t| ≤ 3, and log(|t| + 3) ≤ (|t| + 3)^ε/ε absorbs the logarithm.
* ζ^{±1} under RH: the Borel–Carathéodory/three-circles step of RH ⇒ Lindelöf bounds |J| = |log ζ(σ + it) − log ζ(2 + it)| ≤ ε log t for large t; with 1/3 ≤ |ζ(2 + it)| ≤ 2 this gives |ζ| ≤ 2t^ε and |ζ|⁻¹ ≤ 3t^ε. Negative t by conjugation; 3 ≤ |t| ≤ T by compactness (ζ continuous and, under RH, nonzero there).
* RH ⇒ M(n) = O(n^{1/2+ε}): the Borel–Carathéodory and three-circles bound of `RHLindelof` (`bc_bound`, `three_circles`, PNT+'s `LogOfAnalyticFunction`), applied at every radius r ≤ 3/2 − 2δ, gives \|1/ζ(σ + it)\| ≤ C\|t\|^ε uniformly for 1/2 + 2δ ≤ σ ≤ 2, \|t\| ≥ T. With zeta23/PNT+'s smoothing `Smooth1 ν ε` (`SmoothExistence`, `MellinOfSmooth1a/b`, `Smooth1Properties_below/above`), Mellin inversion (Mathlib's `mellinInv_mellin_eq`, as PNT+'s `SmoothedChebyshevDirichlet` does for Λ) gives ∑ μ(n) Smooth1(n/X) = (1/2πi)∫_{(2)} (s − 1)/ζ₁(s)·M̃(s)·X^s ds; the integrand is holomorphic on Re s > 1/2 under RH, so the line moves to σ₀ = 1/2 + 2δ (rectangle integrals via PNT+'s `HolomorphicOn.vanishesOnRectangle`, horizontal edges → 0). There \|M̃\| ≤ min(C₀/\|s\|, C₂/(ε\|s\|²)) interpolates to ≪ ε^{−2η}\|s\|^{−(1+2η)}, so the sum is ≪ ε^{−2η}X^{σ₀}. Smooth1(n/X) differs from 1_{n≤X} only on a window of width O(εX); taking the smoothing width X^{−1/2}, δ = min(ε,1)/8 and η = min(ε,1)/4 gives M(N) ≪ N^{1/2+ε}. With `Mertens.littlewood_criterion`, the equivalence.
* Redheffer both ways: `det_redheffer` turns the Littlewood bound into the det R_n bound (n ≥ 1). `Redheffer.lean`'s header still says the converse is not proved; it is left unedited so its hash stays fixed, and `RedhefferRH` supplies the converse.
* ∑ μ(n)/n^σ: Abel summation both ways, Mathlib-only beyond `MertensRH`. S_σ(N) = M(N)N^{−σ} + ∑_{n<N} M(n)(n^{−σ} − (n+1)^{−σ}); under RH |M(n)| ≤ Cn^θ with θ = (σ + 1/2)/2 < σ, and n^{−σ} − (n+1)^{−σ} ≤ σn^{−σ−1} (from e^y ≥ 1 + y and log(1 + 1/x) ≤ 1/x), so the sum converges absolutely and M(N)N^{−σ} → 0. Conversely M(N) = S_σ(N)N^σ − ∑_{n<N} S_σ(n)((n+1)^σ − n^σ) telescopes to |M(N)| ≤ 2·sup|S_σ|·N^σ, and Littlewood's criterion gives RH.
* ∑ μ(n)/n^s = 1/ζ(s): the same Abel summation over ℂ, with |n^{−s} − (n+1)^{−s}| ≤ |s|n^{−Re s−1} (Mathlib's `norm_image_sub_le_of_norm_deriv_le_segment'`), bounds the terms M(n)(n^{−s} − (n+1)^{−s}) on {σ₀ < Re s, |s| < R} by a summable sequence, so their sum F is holomorphic on Re s > 1/2 (Mathlib's `differentiableOn_tsum_of_summable_norm`) and is the limit of the partial sums there. On Re s > 1, F = 1/ζ by absolute convergence (`MertensRH.inv_zeta_eq_tsum`), and the identity theorem (`AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq`) gives F = (s − 1)/ζ₁(s) = 1/ζ(s) on Re s > 1/2, s ≠ 1. Conversely, real σ ≠ 1 gives convergence of the real series, σ = 1 is `MoebiusSum`, and `MoebiusSeries` gives RH.
* Farey: Mathlib-only beyond `Mertens.littlewood_criterion`. a/q ↦ e(a/q) maps the Farey fractions with denominator q bijectively onto the primitive q-th roots of unity (Mathlib's `Complex.isPrimitiveRoot_iff`, `isPrimitiveRoot_exp_of_coprime`; injective since 0 < x ≤ 1). The q-th roots of unity sum to [q = 1] (multiplying by a primitive root permutes them) and split into primitive d-th roots, d ∣ q (`IsPrimitiveRoot.nthRoots_one_eq_biUnion_primitiveRoots`), so Möbius inversion (`sum_eq_iff_sum_mul_moebius_eq`) gives ∑ primitive q-th roots = μ(q) and ∑_{x∈F_N} e(x) = M(N). As ∑_{ν≤Φ} e(ν/Φ) = 0 (Φ ≥ 2) and \|e(x) − e(y)\| ≤ 2π\|x − y\|, \|M(N)\| ≤ 2π·D(N); Littlewood's criterion gives Landau's form. Franel's follows by Cauchy–Schwarz, D² ≤ Φ·D2, with Φ ≤ N². The converses are in `Franel`.
* Nyman: x = θ/u (Mathlib's `mellin_comp_inv`, `mellin_comp_mul_left`) turns ∫₀¹ {θ/x}x^{s−1}dx into θ^s ∫_θ^∞ {u}u^{−s−1}du = θ^s((1 − θ^{1−s})/(1 − s) + K(s)), and PNT+'s `Zeta0EqZeta` (N = 1) gives ζ(s) = s/(s − 1) − sK(s), K(s) = ∫₁^∞ {u}u^{−s−1}du, for Re s > 0. At a zero ρ with 1/2 < Re ρ < 1, ∫₀¹ (1 − f)x^{ρ−1} = 1/ρ + (∑c_kθ_k)/(1 − ρ) = 1/ρ, while |∫₀¹ g·x^{ρ−1}| ≤ (t∫|g|² + t⁻¹∫x^{2Re ρ−2})/2 for every t > 0; choosing t, then ε, contradicts ∫|1 − f|² < ε. Other zeros: the functional equation reflects Re < 1/2, and Mathlib's `riemannZeta_ne_zero_of_one_le_re` covers Re ≥ 1. Not proved: the converse (RH ⇒ the approximation, the hard direction of Nyman–Beurling).
* μ(n)/n: Mathlib-only beyond `MoebiusSum` (von Mangoldt's ∑ μ(n)/n = 0), `MoebiusLSeries.mertens_eventually` and `MoebiusSeries`. Under RH |M(n)| ≤ Cn^θ, θ = 1/2 + min(ε, 1/4); Abel summation writes m(N') − m(N) = M(N')/N' − M(N)/N + ∑_{N≤n<N'} M(n)/(n(n+1)), and n^θ/(n(n+1)) ≤ (2/a)(n^{−a} − (n+1)^{−a}) with a = 1 − θ (from log(1 + 1/x) ≥ 1/(x+1)) telescopes the sum; N' → ∞ gives |m(N)| ≤ (C + 2C/a)N^{−a}. Conversely, Abel summation against k^{1−σ} gives ∑ μ(n)/n^σ = m(N)N^{1−σ} − ∑_{n<N} m(n)((n+1)^{1−σ} − n^{1−σ}), whose terms are O(n^{−1−ε}) with ε = (σ − 1/2)/2 (Bernoulli's inequality, Mathlib's `rpow_one_add_le_one_add_mul_self`, for σ ≤ 1), so Littlewood's criterion `MoebiusSeries` gives RH.
* Liouville: Mathlib-only beyond `MertensRH`. q = λ * 1 and ν = μ² * μ are multiplicative; on prime powers q(p^k) = ∑_{j≤k}(−1)^j = [k even] and ν(p^k) = 1, 0, −1, 0, … (Mathlib's `IsMultiplicative.eq_iff_eq_on_prime_powers` gives μ² * λ = 1, so μ = ν * λ; λ = q * μ from `coe_zeta_mul_moebius`). Through `multiplicative_factorization` and `prod_factorization_pow_eq_self`, q and ν are bounded by 1 and vanish off the squares, so ∑ |f(a)|a^{−θ} ≤ ∑ e^{−2θ} < ∞ for θ > 1/2. Mathlib's `sum_Ioc_mul_eq_sum_sum` gives ∑_{n≤N}(f * g)(n) = ∑_{a≤N} f(a)G(N/a), at most C N^θ ∑ |f(a)|a^{−θ} when |G(m)| ≤ Cm^θ; (q, μ) and (ν, λ) carry each bound to the other, and Littlewood's criterion both ways finishes.
* λ(n)/n^σ: Mathlib-only beyond `LiouvilleRH` and `MoebiusSeries.rpow_neg_sub_le`. The Abel summation of `MoebiusSeries`, written for any real sequence a with a(0) = 0, gives both directions of the general equivalence; a = λ and `LiouvilleRH` give the criterion.
* Liouville's L-series: Mathlib-only beyond `LiouvilleRH`, `LiouvilleSeries` and `MoebiusLSeries.cpow_neg_sub_le`. For Re s > 1, λ = q * μ (`LiouvilleRH.liouville_eq`) and Mathlib's `LSeries_mul'` give L(λ) = L(q)·L(μ); q(e²) = 1 for e ≥ 1 (multiplicativity, every exponent of e² even) and q vanishes off the squares, so reindexing by e ↦ (e+1)² gives L(q, s) = ∑ (e+1)^{−2s} = ζ(2s); L(μ) = 1/ζ is Mathlib's `LSeries_zeta_mul_Lseries_moebius`. Under RH the Abel summation of `MoebiusLSeries`, run with L(N) = O(N^θ) (θ > 1/2, `LiouvilleRH`), gives a limit F holomorphic on Re s > 1/2; ζ₁(s)F(s) − (s − 1)ζ(2s) vanishes on Re s > 1 and hence on Re s > 1/2 by the identity theorem, and ζ(s) ≠ 0 there turns this into F = ζ(2s)/ζ(s). Conversely, convergence at real σ = 1/2 + min(ε, 1/4) bounds L(N) by B N^σ (`LiouvilleSeries.bound_of_converges`, real parts), and `LiouvilleRH` gives RH.
* λ(n)/n: Mathlib-only beyond `LiouvilleLSeries`, `LiouvilleSeries` and `MoebiusDivN`. Under RH, ℓ(N) → F(1) (`LiouvilleLSeries.tendsto_Sc` at s = 1, real parts), and ζ₁(s)F(s) = (s − 1)ζ(2s) on Re s > 1/2 (the identity theorem as in `LiouvilleLSeries`) with Mathlib's `riemannZeta₁_one` gives F(1) = 0. The rest is `MoebiusDivN`'s argument with λ for μ: Abel summation with L(n) = O(n^{1/2+e}), e = min(ε, 1/4), bounds ℓ(N) − ℓ(N') by a telescoping sum, and N' → ∞ gives |ℓ(N)| ≤ (C + 2C/a)N^{−a}, a = 1/2 − e; conversely Abel summation against k^{1−σ} makes ∑ λ(n)/n^σ converge for every σ > 1/2, and `LiouvilleSeries` gives RH.
* Franel–Landau converse: Mathlib-only beyond `Farey`, `MertensRH` and `LiouvilleRH`, following Franel's 1924 route. On each piece [i/m, (i+1)/m], {my} = my − i, and integrating by parts against P(t) = t² − t + 1/6 and its primitive R gives the piece in closed form; the R terms telescope and ∑_{i<m} P({ni/m}) = gcd(m,n)²/(6m) (n·i mod m permutes residues after removing the gcd), so ∫₀¹ {mx}{nx} = 1/4 + gcd²/(12mn). Counting Farey fractions ≤ x by denominator with Möbius inversion gives C(x) = ∑_{e≤N} ⌊ex⌋ M(N/e), so E(x) = C(x) − Φx = −∑_e M(N/e){ex} on [0, 1] (∑_e M(N/e) = 1, Φ = ∑_e e·M(N/e)). Squaring and integrating, with |M(n)| ≤ K n^θ (θ > 1/2) and ∑∑ gcd(e,e′)²(ee′)^{−1−θ} bounded, gives ∫₀¹ E² ≤ 1/4 + Z N^{2θ}. Consecutive Farey points are ≥ 1/N² apart and C = ν on (r_ν − 1/N², r_ν), so (Φr_ν − ν − 1)² ≤ 2E² + 2 there; integrating over these disjoint intervals gives Φ² D2 ≤ 2N² ∫E² + 2Φ. Φ = ∑_d μ(d) ⌊N/d⌋(⌊N/d⌋+1)/2 ≥ N²/8 − N(1 + log N)/2 (∑_{d≥2} 1/d² ≤ 3/4, Mathlib's `harmonic_le_one_add_log`), so Φ ≥ N²/16 eventually. RH gives the Mertens bound with θ = 1/2 + ε/4, hence D2 = O(N^{−1+ε}); D² ≤ N² D2 (`Farey.D_sq_le`) gives Landau's.
* Riesz: Mathlib-only beyond `MertensRH`, `LiouvilleRH`, `MoebiusDivN.abel`, `MoebiusSeries.icc_eq_range` and `Nyman.riemannHypothesis_of_strip`. 1/ζ(2k) = ∑ μ(n) n^{−2k} (Mathlib's `LSeries_zeta_mul_Lseries_moebius`); the double series is absolutely summable (≤ |x|^{k+1}/k! · 1/n²), so swapping sums and the exponential series give R(x) = ∑ μ(n) h(x/n²). RH ⇒ bound: Abel summation with |M(n)| ≤ K n^θ, θ = 1/2 + 2 min(ε, 1/8); by the mean value theorem and |h′(u)| ≤ 27/(1+u)², |h(x/(n+1)²) − h(x/n²)| ≤ 1296 x n/(n² + x)²; splitting at n = √x, ∑ x n^{1+θ}/(n² + x)² ≤ 3 x^{θ/2}; the boundary term K x N^{θ−2} → 0. Bound ⇒ RH: termwise Mellin transforms (Γ's integral via `GammaIntegral_eq_mellin`, `mellin_comp_mul_left`; Fubini by `integral_tsum_of_summable_integral_norm`, the norms summing like n^{−2σ}) give Γ(1−s)/ζ(2s) on 1/2 < Re s < 1. R is continuous and O(x) at 0, so with the bound `mellin_differentiableAt_of_isBigO_rpow` makes the transform holomorphic on 1/4 + ε < Re s < 1; ζ₁(2s)·mellin − (2s−1)Γ(1−s) vanishes there by the identity theorem, contradicting a zero ρ with 1/2 < Re ρ < 1 (take ε = (Re ρ − 1/2)/4) since Γ has no zeros.
* Hardy–Littlewood (ε-form): Mathlib-only beyond `Riesz`, `MoebiusDivN`, `MoebiusSeries.icc_eq_range` and `Nyman.riemannHypothesis_of_strip`. 1/ζ(2k+1) = ∑ μ(n) n^{−2k−1} and the exponential series give H(x) = ∑ μ(n)/n (e^{−x/n²} − 1). RH ⇒ bound: Abel summation with m(n) = ∑_{k≤n} μ(k)/k = O(n^θ), θ = −1/2 + 2 min(ε, 1/8) (`MoebiusDivN`; a global bound for θ < 0 from the eventual one); 0 ≤ e^{−x/(n+1)²} − e^{−x/n²} ≤ 96 x n/(n² + x)² by convexity and e^{−v} ≤ 2/(1+v)², and the split sum of `Riesz` (for −1 ≤ θ ≤ 1) gives |H(x)| ≤ 288 K x^{θ/2}. Bound ⇒ RH: ∫₀^∞ x^{z−1}(e^{−x} − 1) dx = Γ(z+1)/z = Γ(z) by `integral_Ioi_mul_deriv_eq_deriv_mul`; termwise (Fubini as in `Riesz`, norms summing like n^{−1−2σ}) the transform of H at −s is Γ(−s)/ζ(2s+1). H is continuous and O(x) at 0, so the bound makes it holomorphic on −1/4 + ε < Re s < 1, where ζ₁(2s+1)·mellin + 2Γ(1−s) vanishes by the identity theorem (Γ(1−s) = −sΓ(−s)); at s = (ρ−1)/2 for a zero ρ with 1/2 < Re ρ < 1 (ε = (Re ρ − 1/2)/4) this gives Γ(1−s) = 0.
* Báez-Duarte: Mathlib-only beyond `Riesz`, `MertensRH`, `LiouvilleRH`, `MoebiusDivN.abel` and `MoebiusSeries.icc_eq_range`. 1/ζ(2j+2) = ∑ μ(n) n^{−2j−2} (`Riesz.inv_zeta`) and the binomial theorem give c_k = ∑ μ(n) g_k(1/n²). RH ⇒ bound: Abel summation with |M(n)| ≤ K n^θ, θ = 1/2 + 2 min(ε, 1/8); for k = m + 1, |g_k′(u)| = (1−u)^m |1 − (m+2)u| ≤ 3(1+mu)e^{−mu} ≤ 81/(1+mu)², so by the mean value theorem |g_k(1/(n+1)²) − g_k(1/n²)| ≤ 3888 n/(n² + m)², and `Riesz.sum_le` (x = m) gives |c_{m+1}| ≤ 11664 K m^{θ/2−1}. Bound ⇒ RH: swapping the absolutely summable double series (≤ |x|^k/k! · 1/n²) gives Riesz's G(x) = x e^{−x} ∑ c_k x^k/k!; with |c_k| ≤ K(k+1)^{−a}, a = 3/4 − min(ε, 1/8), and (k+1)^{−a} ≤ (x/2)^{−a} + 2^{x/2}2^{−k−1}, the Poisson average is at most K((x/2)^{−a} + e^{−(1−log 2)x/2}/2), so |G(x)| ≤ 6K x^{1−a} for x ≥ 1 (log 2 ≤ 3/4) and Riesz's criterion (`Riesz.riemannHypothesis_of_riesz_bound`) gives RH. Báez-Duarte, "A sequential Riesz-like criterion for the Riemann hypothesis", Int. J. Math. Math. Sci. 2005:21, 3527–3537.
* Weak Mertens: Mathlib-only beyond `MoebiusLSeries` (its F(s) = ∑ M(n)(n^{−s} − (n+1)^{−s}), the term bounds and S_s(N) → 1/ζ(s) for Re s > 1), `MoebiusDivN.abel`, `MoebiusSeries.rpow_neg_sub_le`, `LiouvilleRH.global_bound` and `Nyman.riemannHypothesis_of_strip`. A(N) = ∑_{n≤N} (M(n)/n)² ≤ K N^{δ/2} (log x ≤ x^{δ/2}/(δ/2)); Abel summation against n^{−δ}, with n^{−δ} − (n+1)^{−δ} ≤ δ n^{−δ−1}, bounds the partial sums of ∑ (M(n)/n)² n^{−δ} by K + Kδ ∑ n^{−δ/2−1}. With δ = σ − 1/2, 2ab ≤ a² + b² (a = |M(n)| n^{−1−δ/2}, b = n^{−σ+δ/2}) gives ∑ |M(n)| n^{−σ−1} < ∞ for σ > 1/2, which bounds F's terms by |s| |M(n)| n^{−σ−1} uniformly on {σ₀ < Re s, |s| < R}, so F is holomorphic on Re s > 1/2 (`differentiableOn_tsum_of_summable_norm`). On Re s > 1, |M(N)| ≤ N makes M(N)N^{−s} → 0, so F = 1/ζ there, and ζ₁(s)F(s) − (s − 1) (ζ₁ = (s − 1)ζ, Mathlib's `riemannZeta₁`) vanishes on Re s > 1/2 by the identity theorem; at a zero ρ with 1/2 < Re ρ < 1 it equals 1 − ρ ≠ 0. The simplicity of the zeros, which Titchmarsh derives from the same hypothesis, is `WeakMertensSimple`; ∑ 1/|ρζ′(ρ)|² < ∞ is not proved.
* Weak Mertens ⇒ simple zeros: S(N) = ∑_{n≤N} (G(n)/n)² ≤ C(1 + log N) for all N; Abel summation against n^{−δ}, log n ≤ n^{δ/2}/(δ/2) and ∑ n^{−1−a} ≤ B/a (from ζ(1 + a) = h(1 + a)/a with h = (s − 1)ζ(s) bounded on [1, 2]) give ∑ (G(n)/n)² n^{−δ} ≤ C′/δ for 0 < δ ≤ 1, and 2ab ≤ a² + b² gives ∑ \|G(n)\| n^{−σ−1} ≤ K/(σ − 1/2), proved for any sequence G. With G = M this bounds F(s) = 1/ζ(s) by \|s\|K/(σ − 1/2). At a zero of order m on Re s = 1/2, ζ(s) = (s − ρ)^m v(s), and on s = σ + iγ, \|Z(s)\| = \|ζ(s)F(s)\| ≤ 2\|v(ρ)\|\|s\|K(σ − 1/2)^{m−1}, so m ≥ 2 contradicts Z(ρ) ≠ 0 (Z = 1 here). Off the line, `WeakMertens` gives RH. \|M(N)\| ≤ C√N gives S(N) ≤ C²H_N.
* Weak Liouville: the same with G = L and `LiouvilleLSeries`' F(s) = ∑ L(n)(n^{−s} − (n+1)^{−s}) = ζ(2s)/ζ(s) on Re s > 1; the identity theorem gives ζ(s)F(s) = ζ(2s) on Re s > 1/2, s ≠ 1, so a zero with 1/2 < Re ρ < 1 would make ζ(2ρ) = 0 with Re 2ρ > 1. On the line Z(s) = ζ(2s) has Z(ρ) ≠ 0 (Re 2ρ = 1; ρ ≠ 1/2 by `RealZeros`).
* Mertens' conjecture: Littlewood's criterion (`MertensRH`, `LiouvilleRH`) with √N ≤ N^{1/2+ε} for N ≥ 1. The C = 1 form of Mertens' conjecture is false (Odlyzko–te Riele 1985); the statement here assumes only some constant C.
* Continuation of 1/ζ and ζ′/ζ: Mathlib-only beyond `PsiCriterion.rh_of_no_zeros`. With h = ζ₁ (Mathlib's `riemannZeta₁`, = (s − 1)ζ(s) off 1, h(1) = 1), RH makes h zero-free on Re s > 1/2, so (s − 1)/h and h′/h are the continuations. Conversely g·h − (s − 1), resp. h′ − g·h, vanishes on Re s > 1 and so on the half-plane (identity theorem); at a zero ρ ≠ 1 of ζ the first equals 1 − ρ ≠ 0, and for the second ord_ρ h′ = ord_ρ h − 1 < ord_ρ(g·h), with ord_ρ h finite since h(1) = 1 (the order argument of `PsiCriterion`).
* Sharp von Koch: reruns `VonKoch`'s argument (zeta23's Weil explicit formula with the smoothed kernel, the local zero count, PNT+ via `RealZeros`) with the free exponent θ = 1/log x in place of a fixed ε. Under RH every zero term carries x^(1/2), the L¹ norms of the kernel and its two derivatives are bounded without loss in θ, and the zero sum ∑ m/|γ|^(1+θ) and the Γ-factor integral are both O(1/θ²) = O(log² x); the smoothing error is O(√x). Assembly gives \|ψ(x) − x\| ≤ (4 + 84Dc²)√x log² x for x ≥ 16.
* Sharp π and gaps: θ from ψ via Mathlib's ψ − θ = O(√x), and a bounded range below 16. For π, `PiCriterion`'s identity π − Li = (θ − x)/log x + ∫₂ˣ (θ(t) − t)/(t log² t) dt + 2/log 2 with integrand O(t^(−1/2)). For the gap, no prime in (x, y], y = x + C√x log² x ≤ 2x, gives θ(y) = θ(x) (`PrimeGaps.theta_eq_of_no_prime`), so C√x log² x = y − x ≤ \|θ(y) − y\| + \|θ(x) − x\| ≤ 9C₀√x log² x, false for C = 9C₀ + 1.
* Cramér: the window kernel D = k_{a+η} − k_a (`VonKoch`'s test function at two cut-offs) is e^{u/2} times a bump on [a, a + 2η] with integral η, so in zeta23's Weil explicit formula its main term is ≥ e^a η. Under RH, ‖D‖₁ ≤ 2ηM and ‖D″‖₁ ≤ 10cM/η (M = e^{(a+2η)/2}) give |h(r)| ≤ 2‖D‖₁T²/(T² + r²) with T = 5c/η; zeta23's local zero count N(t, t+1] ≤ A₀ log(|t| + 3), summed over unit windows against (1 + t/T)^{−3/2}, bounds ∑_ρ m_ρ T²/(T² + γ²) by O(T log T), and the Γ-integral the same way, so the error is O(√x log x) at a = log x. With η = L log x/√x the main term is L√x log x; prime powers p^k, k ≥ 2, in a window (x, y] with y ≤ 2x number at most √y − √x + 1 + y^{1/3} (p ↦ p is injective there), so for L large a prime lies in (x, x + 4L√x log x].
* Selberg: for δX ≥ 16 put η = √(δ/X), ℓ = log(1 + δ); ψ(x + δx) − ψ(x) lies between the smoothed sums of two windows `kW = k_Q − k_P` (VonKoch's test function) with (P, Q) = log x + (0, ℓ − η) and log x + (−η, ℓ). On the window `kW(u) = √x g(u − log x)` with g(v) = e^{v/2}B(v), so zeta23's explicit formula gives W − δx = x(m₀ − δ) + ĝ(i/2) + √x H(log x) − √x S(log x), |m₀ − δ| ≤ 5η. The zero sum S(u) = ∑ m_ρ ĝ(γ) e^{iγu} is bounded in mean square over every window of length 3/2 by expanding |S|² and using the kernel 1/(1 + (γ − γ′)²), whose sum over zeros is O(log(|t| + 3)) under RH (from Re ζ′/ζ(2 + it)) (`SelbergZero`, `SelbergAux`); the Γ-term H is a Fourier transform and is bounded by Plancherel (`SelbergGamma`). |ĝ(r)|² ≤ (9 + 36c²)δ²/(1 + δ²r²) gives ∫ (|ĝ|² weighted) = O(δ log²(2/δ)). For δX < 16 the bound is pointwise. The corollary is Markov's inequality with δ = H/2X, the prime powers in a window with no prime being counted through ψ = ∑ θ(x^{1/n}).
* Λ(n)/n: Mathlib-only beyond `VonKoch` (the ψ criterion both ways), `LiouvilleSeries`, `MoebiusDivN` and `PsiCriterion.LSeries_a`. With a(n) = Λ(n) − 1, A(N) = ψ(N) − N and ∑_{n≤N} Λ(n)/n = m(N) + H_N, m(N) = ∑_{n≤N} a(n)/n, and 0 ≤ H_N − log N − γ ≤ 1/N (Mathlib's `eulerMascheroniSeq` bounds). Under RH, A(N) = O(N^θ) for θ > 1/2, so m(N) → L, and `LiouvilleDivN`'s Abel summation (with L removed at n = 1) gives m(N) − L = O(N^{−1/2+ε}). The constant: summation by parts gives |∑ a(n)/n^{1+δ} − L| ≤ δK∑ n^{−5/4} from |m(n) − L| ≤ Kn^{−1/4}; the series is −ζ′/ζ(1+δ) − ζ(1+δ), and ζ′/ζ + 1/(s−1) = ζ₁′/ζ₁ → γ (Mathlib's `deriv_riemannZeta₁_one`) with ζ − 1/(s−1) → γ, so L = −2γ. Conversely, m(N) + 2γ = O(N^{−1/2+ε}); adding 2γ to a(1) and summing by parts against n^{1−σ} makes ∑ a(n)/n^σ converge for σ > 1/2, so A(N) = O(N^{1/2+ε}) (`LiouvilleSeries.bound_iff_series_converges`), and the ψ criterion gives RH.
* log p/p: Mathlib-only beyond `VonMangoldtDivN` (its Abel-summation lemmas, the H_N bound and the limit −2γ) and `PiCriterion` (the θ criterion both ways). With b(n) = w(n) − 1, ∑_{n≤N} b(n) = θ(N) − N and ∑_{p≤N} log p/p = m(N) + H_N. Under RH, θ(N) − N = O(N^θ) for θ > 1/2, so m(N) → L and m(N) − L = O(N^{−1/2+ε}); the nonnegative series ∑ (Λ(n) − w(n))/n has partial sums m_Λ(N) − m(N) → −2γ − L, so L = E − γ. Conversely, adding γ − E to b(1) and summing by parts against n^{1−σ} gives θ(N) − N = O(N^{1/2+ε}) and the θ criterion gives RH. That E's series equals ∑_p log p/(p(p − 1)) is `MertensFirstConstant`.
* 1/p: Mathlib-only beyond `MertensSecond` (its Abel summation against 1/log t, the tail ∫ₓ^∞ dt/(t log² t) = 1/log x and its explicit O(1/log x) bound), `MertensFirstRH` and `PiCriterion`. For x ≥ 2, P(x) − log log x − B = (S(x) − log x)/log x − ∫ₓ^∞ (S(t) − log t)/(t log² t) dt. Under RH, |S(t) − log t − E| ≤ K t^θ on [2, ∞), θ = −1/2 + min(ε, 1/4) (`MertensFirstRH` on ⌊t⌋, with log t − log ⌊t⌋ ≤ 2/t and ⌊t⌋^θ ≤ 2t^θ, made global because S(t) − log t is bounded); E cancels against E∫ₓ^∞ dt/(t log² t), and ∫ₓ^∞ t^{θ−1} dt = x^θ/(−θ) bounds the rest. Conversely, Abel summation of 1/p against t log t gives θ(x) = x log x P(x) − ∫₂ˣ (log t + 1)P(t) dt; t log t (log log t + B) − t is a primitive of (log t + 1)(log log t + B), so θ(x) − x = x log x R(x) − ∫₂ˣ (log t + 1)R(t) dt + const with R = P − log log − B; |R(t)| ≤ K t^{−1/2+ε/2} on [2, ∞) and log x ≤ x^{ε/2}/(ε/2) give θ(x) − x = O(x^{1/2+ε}), and the θ criterion gives RH.
* Mertens' third theorem: Mathlib-only beyond `MertensSecondRH` and `MertensThird` (its B = γ − ∑_p δ(p), δ(p) = −log(1 − 1/p) − 1/p, and |δ(n)| ≤ 2/n²). `MertensSecondRH.error_eq` gives the unconditional |P(x) − log log x − B| ≤ 2K/log x, so B_eq applies to its integral-form B; log Q(x) = P(x) + ∑_{p≤x} δ(p), so log Q(x) − log log x − γ = (P(x) − log log x − B) − ∑_{p>x} δ(p), and the tail is at most 2/⌊x⌋ ≤ 4/x (telescoping 2/n² ≤ 2/(n−1) − 2/n). The product form uses |e^u − 1| ≤ 2|u| for |u| ≤ 1 and |log(1 + v)| ≤ 2|v| for |v| ≤ 1/2, both errors tending to 0.
* Sharp von Koch iffs: Mathlib-only beyond `VonKochSharp`, `PiSharp`, `VonKoch` and `PiCriterion`. The forward directions are `VonKochSharp` and `PiSharp`; conversely √x logᵏ x ≤ δ^{−k} x^{1/2+ε} for x ≥ 1 (log x ≤ x^δ/δ, δ = ε/(k + 1)), so each sharp bound gives the ε-form and the ψ, θ and π criteria give RH.
* Mertens' first constant: Mathlib-only beyond `MertensFirstRH`. (Λ(n) − w(n))/n vanishes off the prime powers p^k, k ≥ 2 (Λ(p) = log p = w(p)), where it is log p/p^k; (p, j) ↦ p^{j+2} is injective on primes × ℕ (`Nat.Prime.pow_inj`), so the series is the double series ∑_p ∑_j log p/p^{j+2}, whose inner sums are geometric, log p/(p(p − 1)). It converges absolutely because log p ≤ 2√p gives log p/(p(p − 1)) ≤ 4 p^{−3/2}.
* ψ₁ criterion: Mathlib-only beyond `VonKoch`, `PsiCriterion` (its `LSeries_a`: ∑ (Λ(n) − 1)n^{−s} = −ζ'/ζ − ζ), `ZetaContinuation` (RH ⇔ ζ'/ζ + 1/(s − 1) continues to Re s > 1/2) and `VonMangoldtDivN.global_bound`. With b(n) = Λ(n) − 1 and F(x) = ∑ b(n) max(x − n, 0), ψ₁(x) − x²/2 − F(x) = −{x}²/2 − ⌊x⌋/2. (⇒) F(x) = ∑_{n<N} A(n) + A(N)(x − N), N = ⌊x⌋, A(n) = ψ(n) − n = O(n^{1/2+ε}). (⇐) ∫_n^∞ (t − n)t^{−s−2} dt = n^{−s}/(s(s + 1)) (Mathlib's `integral_Ioi_cpow_of_lt`); integrating termwise (`integral_tsum_of_summable_integral_norm`, the norms summing to ∑ |b(n)| n^{−σ}/(σ(σ + 1))) gives s(s + 1)·mellin F(−s − 1) = −ζ'/ζ − ζ on Re s > 1; F is continuous and O(x^{3/2+ε}), so the left side is holomorphic on Re s > 1/2 (`mellin_differentiableAt_of_isBigO_rpow`), and subtracting Mathlib's entire ζ₀ = ζ − 1/(s − 1) continues ζ'/ζ + 1/(s − 1).
* ψ₁ as an integral: Mathlib-only beyond `PsiOne`. On (0, x], ψ(t) = ∑_{1≤n≤⌊x⌋} Λ(n)·1_{[n,∞)}(t), and the integral of 1_{[n,∞)} over (0, x] is the length of [n, x], x − n.
* Landau's theorem: Mathlib-only. Take p = σ + 1 and expand the extension F in its Taylor series at p (Mathlib's `Complex.hasSum_taylorSeries_on_ball`); the ball of radius 1 + η, 3η < r², lies in {Re s > σ} ∪ B(σ, r). Mathlib's `LSeries_iteratedDeriv` gives F⁽ⁿ⁾(p) = (−1)ⁿ ∑ a(k)(log k)ⁿ k^{−p}, so at y = σ − η/2 the Taylor series is a double series of nonnegative terms; `summable_prod_of_nonneg` swaps the order, and ∑ₙ ((1 + η/2) log k)ⁿ/n! = k^{1+η/2} (the exponential series) gives ∑ a(k) k^{−y} < ∞, so the abscissa is ≤ y < σ. The half-plane form glues the extension to the L-series by the identity theorem.
* Pólya ⇒ RH: uses `LandauNonneg`, `LiouvilleLSeries` (Abel summation ∑ λ(n) n^{−s} = ∑ L(n)(n^{−s} − (n+1)^{−s}) = ζ(2s)/ζ(s) on Re s > 1), `ZetaContinuation`, `PsiCriterion.rh_of_no_zeros` and `RealZeros` (ζ ≠ 0 on (0, 1), which rests on the PNT+ files vendored in zeta23). Two mean-value steps bound L(n)(n^{−s} − (n+1)^{−s} − s n^{−s−1}) by \|s\|\|s+1\| n^{−Re s−1}, so its sum E(s) is holomorphic on Re s > 0 and ζ(2s)/ζ(s) = s ∑ L(n) n^{−s−1} + E(s) on Re s > 1. With b(n) = εL(n) ≥ 0 for n ≥ N₀ and h = ζ₁, Φ(w) = L(L, w)(w − 1)h(w − 1) + E(w − 1)h(w − 1) − ζ(2w − 2)(w − 2) vanishes on Re w > 2, hence wherever ∑ b(n) n^{−w} converges absolutely and Re w > 3/2. If the abscissa w_c of b exceeded 3/2, h(w_c − 1) ≠ 0 would give a holomorphic extension of the L-series of b to a ball about w_c, contradicting Landau. So Φ = 0 on Re w > 3/2, and at a zero ρ (Re ρ > 1/2, ρ ≠ 1) this says ζ(2ρ)(ρ − 1) = 0, impossible.
* Pólya ⇒ simple zeros: uses `Polya` (its Φ, E, P and the Landau step putting the abscissa of b at most 3/2), `WeakMertensSimple.analyticOrderAt_eq_one_of_mul`, and `WeakLiouville`'s argument, restated with a summation bound as hypothesis since `WeakLiouville` takes the weak Liouville hypothesis. Φ = 0 at w = σ + 1 gives (σ − 1/2)L(b, σ + 1) = εY(σ), Y(σ) = h(2σ)(σ − 1)/(2σh(σ)) − (σ − 1/2)(E(σ)/σ + L(P, σ + 1)), and Y is continuous on [1/2, 3/2] (h(σ) ≠ 0 for σ > 0), so bounded. As b ≥ 0, \|L(n)\| ≤ \|ε\|⁻¹b(n) for n ≥ N₀, which gives ∑ \|L(n)\| n^{−σ−1} ≤ K/(σ − 1/2) for 1/2 < σ ≤ 3/2; then F = ∑ L(n)(n^{−s} − (n+1)^{−s}) satisfies \|F(s)\| ≤ \|s\|K/(σ − 1/2) and ζF = ζ(2s), RH comes from `Polya`, and a zero of order m ≥ 2 on the line contradicts the bound.
* ψ sign changes: uses `Polya` (its `cpow_neg_sub_le'` and `rem_le`), `LandauNonneg`, `PsiCriterion` (`LSeries_a`, `deriv_riemannZeta_eq`), `ZetaContinuation`, `RealZeros` and `Hardy`. With A(n) = ψ(n) − n, |A(n)| ≤ (log 4 + 5)n (Mathlib's `Chebyshev.psi_le_const_mul_self`), and Abel summation gives ∑ (Λ(n) − 1)n^{−s} = s ∑ A(n)n^{−s−1} + E(s), E holomorphic on Re s > 0. If ε A(n) ≥ 0 for n ≥ N₀, then, as in `Polya`, Φ(w) = L(A, w)(w − 1)h(w − 1) + E(w − 1)h(w − 1) + h′(w − 1) + ζ₀(w − 1)h(w − 1), h = (s − 1)ζ(s), vanishes on Re w > 2, and Landau's theorem pushes the abscissa of ε A down to 1 (h ≠ 0 on (0, 1]). Then s L(A, s + 1) + E(s) continues −ζ′/ζ − ζ to Re s > 0, and `PsiOmega`'s comparison of the analytic orders of h and h′ rules out zeros there, against Hardy's zeros on Re s = 1/2.
* M sign changes: uses `PsiSign` (the same Abel summation, remainder E and Landau step, with M(n) in place of ψ(n) − n and |M(n)| ≤ n), `Polya`, `LandauNonneg` and `Hardy`. Here 1/ζ(s) = s ∑ M(n)n^{−s−1} + E(s), Φ(w) = L(M, w)(w − 1)h(w − 1) + E(w − 1)h(w − 1) − (w − 2) vanishes on Re w > 2, and once Landau's theorem puts the abscissa of ε M at 1, h(s)(s L(M, s + 1) + E(s)) = s − 1 on Re s > 0 (identity theorem), which fails at a zero of ζ on Re s = 1/2.
* ψ Ω±: uses `PsiSign` (its Abel summation, remainder E and order argument), `LandauNonneg` and `Hardy`. With b(n) = c n^θ + ε(ψ(n) − n) ≥ 0 for n ≥ N₀, L(ψ − id, w) = L(P, w) + ε⁻¹L(b, w) − ε⁻¹c ζ(w − θ) with P finitely supported; Φ vanishes on Re w > 2 and is holomorphic for Re w > 1 + θ wherever L(b, ·) converges, so Landau's theorem puts the abscissa of b at most 1 + θ, s L(ψ − id, s + 1) + E(s) continues to Re s > θ, and comparing analytic orders of h and h′ there excludes zeros of ζ with Re s > θ, against a zero on Re s = 1/2.
* M Ω±: uses `MertensSign` (Abel summation, remainder E), `PsiOmegaPM` (the n^θ coefficients and L(n^θ, w) = ζ(w − θ)), `LandauNonneg` and `Hardy`. With b(n) = c n^θ + ε M(n) ≥ 0 for n ≥ N₀, Landau's theorem puts the abscissa of b at most 1 + θ, so g(s) = s L(M, s + 1) + E(s) is holomorphic on Re s > θ and h(s) g(s) = s − 1 there, which fails at a zero of ζ on Re s = 1/2.
* Ω± from any zero: `PsiOmegaPM.riemannZeta_ne_zero` and `MertensOmegaPM.riemannZeta_ne_zero` need only θ < 1, and θ < Re ρ < 1 because ζ has no zeros on Re s ≥ 1 (Mathlib's `riemannZeta_ne_zero_of_one_le_re`).
* Schmidt: uses `PsiOmegaPM` with θ = 1/2 (Landau's theorem puts the abscissa of b(n) = c√n + ε(ψ(n) − n) at most 3/2, and ζ has no zeros on Re s > 1/2), `Hardy` and `PsiSign`. On Re s > 1/2, ε⁻¹L(b, s + 1) = Q(s) − h′(s)/(s h(s)) + ε⁻¹c ζ(s + 1/2) with Q continuous on Re s = 1/2. Near a zero ρ of order m, (s − ρ)h′/h → m (from h = (s − ρ)^m u, Mathlib's `analyticOrderAt_eq_natCast`), so (s − ρ)ε⁻¹L(b, s + 1) → −m/ρ; at 1/2, (s − 1/2)ε⁻¹L(b, s + 1) → ε⁻¹c. Nonnegative coefficients give \|L(b, σ + 1 + iγ)\| ≤ L(b, σ + 1), and letting σ → 1/2 gives m/\|ρ\| ≤ \|c\|/\|ε\|.
* θ Ω₋: uses `PsiSchmidt`, `PsiSign` and `PNT`. ψ(x) − θ(x) ≥ ψ(√x) (Mathlib's `Chebyshev.psi_sub_theta_ge_psi_add_psi_add_psi`) and ψ(y) ~ y (`PNT.psi_isEquivalent`) give θ(n) − n ≤ ψ(n) − n − a√n for all large n, for any a < 1; ψ(n) < n infinitely often (`PsiSign`) or ψ(n) − n < −c′√n infinitely often (`PsiSchmidt`) finishes. The Ω₊ side, θ(x) − x > c√x infinitely often, is not proved.
* Turán ⇒ RH: Abel summation with T(n) = ∑_{k≤n} λ(k)/k, \|T(n)\| ≤ H_n ≤ 5n^{1/4} (Mathlib's `harmonic_le_one_add_log`), gives ζ(2s + 2)/ζ(s + 1) = s L(T, s + 1) + E(s) with E holomorphic on Re s > −1/2 and E(0) = 0. Φ(w) = ((w − 1)L(T, w) + E(w − 1))h(w) − (w − 1)ζ(2w) vanishes on Re w > 2; near a real w_c > 1/2 the L-series of b = εT continues as ε·dslope N 1 / h, N(w) = (w − 1)ζ(2w) − E(w − 1)h(w) − (w − 1)L(P, w)h(w), N(1) = 0 (Mathlib's `Complex.differentiableOn_dslope`). Landau's theorem then gives Φ = 0 on Re w > 1/2, and a zero ρ there would give (ρ − 1)ζ(2ρ) = 0.
* Turán ⇒ simple zeros: uses `Turan` (its Φ, E, P and the Landau step putting the abscissa of b at most 1/2), `PolyaSimple.riemannZeta₁_ne_zero` and `WeakMertensSimple.analyticOrderAt_eq_one_of_mul`. \|T(n)\| ≤ 5n^{1/4} gives \|E(s)\| ≤ 5\|s\|\|s + 1\|∑ n^{−5/4} for Re s ≥ −1/2. For 1/2 < σ < 3/4, Φ(σ) = 0 gives (σ − 1/2)ε⁻¹L(b, σ) = h(2σ)/(2h(σ)) − (σ − 1/2)L(P, σ) − (σ − 1/2)E(σ − 1)/(σ − 1), bounded by compactness; for σ ≥ 3/4, L(b, σ) ≤ L(b, 3/4). So \|L(b, w)\| ≤ C/(Re w − 1/2), and Φ′(w) = ((w − 1)(L(P, w) + ε⁻¹L(b, w)) + E(w − 1))/(w + 1) has ζΦ′ = ζ(2w)/(w + 1) and \|Φ′(w)\| ≤ \|w\|K′/(Re w − 1/2) (\|w − 1\| ≤ \|w + 1\|).
* M Ω±(√x): uses `MertensOmegaPM` with θ = 1/2 (abscissa of b(n) = c√n + ε M(n) at most 3/2, no zeros on Re s > 1/2), `MertensSign`, `PsiSchmidt` (the limit lemmas and the path σ + iγ) and the simple zeros of `riemannZeta_simple_zeros_on_critical_line_infinite` (`Hardy`, from zeta23's `thmB₀_mult_cumulative`; Hardy's 1914 theorem says nothing about multiplicity). On Re s > 1/2, h(s)g(s) = s − 1 gives ε⁻¹L(b, s + 1) = Q(s) + 1/(sζ(s)) + ε⁻¹c ζ(s + 1/2) with Q holomorphic on Re s > 0. At a simple zero ρ, ζ(s) = (s − ρ)v(s) with v(ρ) = ζ′(ρ) ≠ 0, so (s − ρ)ε⁻¹L(b, s + 1) → 1/(ρζ′(ρ)); at 1/2 it tends to ε⁻¹c. Since \|L(b, σ + 1 + iγ)\| ≤ L(b, σ + 1) (b ≥ 0), letting σ → 1/2 gives \|ε\| ≤ \|c\|\|ρ\|\|ζ′(ρ)\|.
* L not O(N^α): uses `Polya` (Abel summation ζ(2s)/ζ(s) = s L(L, s + 1) + E(s), E holomorphic on Re s > 0). If |L(n)| ≤ C n^β with 0 ≤ β < 1/2, F(s) = s L(L, s + 1) + E(s) is holomorphic on Re s > β and Ψ(s) = (2s − 1)h(s)F(s) − (s − 1)h(2s) vanishes there (identity theorem from Re s > 1); but Ψ(1/2) = h(1)/2 = 1/2.
* L Ω₋: uses `Polya` (its Φ and Landau step, with c ζ(w − θ) added), `PsiOmegaPM` (the n^θ coefficients), `LandauNonneg` and `RealZeros`. With b(n) = c n^θ + L(n) ≥ 0 for n ≥ N₀, the abscissa of b is at most 3/2, and Φ = 0 gives (2s − 1)s h(s) L(b, s + 1) = k(s) for real s ∈ (1/2, 1), where k is continuous at 1/2 with k(1/2) = −1/2. The left side has nonnegative real part since L(b, s + 1) ≥ 0, (2s − 1)s(s − 1) < 0 and Re ζ(s) < 0.
* L Ω₋(√N): `LiouvilleOmegaMinus`'s Landau step needs only θ ≤ 1/2 and is redone here with that hypothesis. With θ = 1/2, (2s − 1)ζ(s + 1/2) = 2h(s + 1/2) makes k(s) = (s − 1)h(2s) − (2s − 1)h(s)(s L(P, s + 1) + E(s)) + 2cs h(s)h(s + 1/2) continuous at 1/2 with k(1/2) = −1/2 + c h(1/2), h(1/2) = −ζ(1/2)/2. For real s ∈ (1/2, 1), (2s − 1)s h(s)L(b, s + 1) = k(s) has nonnegative real part, so c·(−Re ζ(1/2)) ≥ 1; `RealZeros` gives Re ζ(1/2) < 0.
* ψ criterion: Mathlib-only. Same continuation for ∑(Λ(n) − 1)n^{-s} = −ζ'/ζ − ζ; with h = (s−1)ζ(s)
  entire, (s−1)h' = h·(1 − (s−1)g − h) on Re s > 1/2, and comparing analytic orders at a zero
  (ord h' + 1 = ord h, finite) gives a contradiction. The converse is `VonKoch` above.


## Weil's positivity criterion (`WeilPositivity`, `WeilLaplace`, `WeilConverse`, 2026-10-24)

`LeanClassics.Weil.riemannHypothesis_iff_weil_nonneg`: **RH ⇔ W(f ⋆ f̃) ≥ 0 (real, nonnegative) for every
f ∈ C²_c(ℝ, ℂ)**, with f̃(u) = conj f(−u) and W the Weil distribution, the arithmetic side of the Guinand–Weil explicit
formula (Iwaniec–Kowalski Thm 5.12; zeta23's `Zeta23.EF.literatureRHS`, h(z) = ∫ k(u)e^{izu} du):
W(k) = h(i/2) + h(−i/2) − Σ Λ(n)n^{−1/2}(k(log n) + k(−log n)) + (1/2π)∫ h(r)[Re ψ(1/4 + ir/2) − log π] dr.
`riemannHypothesis_iff_weil_nonneg_smooth` is the same with smooth f and `Re W ≥ 0`.

* Explicit formula: zeta23's `Zeta23.WeilEF.EF_lit_zetaZeroConfig` (all of it already in the pinned zeta23), applied to
  k = f ⋆ g̃ with zeta23's `paperFT_weilTest`, gives W(f ⋆ g̃) = Σ_ρ m_ρ h_f(γ_ρ) conj(h_g(conj γ_ρ)) (`weilDistribution_weilTest`).
* RH ⇒ positivity: γ_ρ is real, so each term is m_ρ|h_f(γ_ρ)|².
* Positivity ⇒ RH: the form is Hermitian (reflection ρ ↦ 1 − conj ρ) and translation invariant, so positivity of
  W(τ_tφ + cφ) for all c bounds Φ(t) = W(τ_tφ, φ) = Σ_ρ a_ρ e^{(ρ−1/2)t} by W(φ, φ). `WeilLaplace.exp_sum_coeff_eq_zero`:
  such a bounded sum has a_ρ = 0 whenever Re ρ > 1/2 (the Laplace transform is holomorphic on Re s > 0 and equals
  Σ a_ρ/(s − ρ + 1/2) on Re s > 1/2; the half-plane minus the poles is connected, being the image of ℂ minus a
  countable set under w ↦ e^{Re w} + i Im w). A dilated smooth bump makes a_ρ ≠ 0 at a chosen zero.
* Control: `controls/plant_weil.sh` (8 near misses in `controls/WeilPlant.lean` must fail at exactly their lines, none by
  timeout; 12 retyped true statements must be accepted).

## Verify
### Check at 96c8864 (Weil's positivity criterion)

`lean-batch` at 96c8864: build, `#print axioms` over 750 names, leanchecker replay of 189 modules plus the kernel
plant, `controls/plant_weil.sh` (8 near misses in `controls/WeilPlant.lean` red at exactly their lines, none by timeout;
12 true retypings accepted) and every existing plant. **PASS**.

## Bombieri's multiplicative form and Li's coefficients (`WeilBombieri`, `WeilLi`, 2026-10-24)

* `LeanClassics.Weil.riemannHypothesis_iff_bombieri`: **RH ⇔ Σ_ρ m_ρ ĝ(ρ) conj ĝ(1 − ρ̄) ≥ 0 for every smooth g with
  compact support in (0, ∞)**, ĝ = Mathlib's `mellin`. The substitution x = eᵘ, f(u) = g(eᵘ)e^{u/2} (`toAdd`, inverse
  `fromAdd`) is a bijection onto C_c^∞(ℝ) with ĝ(s) = h_f((s − 1/2)/i) (`mellin_eq_paperFT`, for every s), so Bombieri's
  sum is W(f, f) and the iff follows from `riemannHypothesis_iff_weil_nonneg_smooth`.
  `bombieriSum_eq_weilDistribution` is the multiplicative explicit formula for this class.
* `bombieriSum_liTest` (Bombieri–Lagarias 1999): with g_n(x) = P_n(log x) on (0, 1), P_n(t) = Σ_{j<n} C(n, j+1)tʲ/j!,
  ĝ_n(s) = 1 − (1 − 1/s)ⁿ for Re s > 0 (`mellin_liTest`, from the moments ∫_0^∞ tᵏe^{−st} dt = k!/s^{k+1}), and
  **Bombieri's sum at g_n is 2λ_n** with λ_n = `Li.liCoeff n`: (1 − 1/ρ)(1 − 1/(1 − ρ)) = 1 turns each term
  ĝ_n(ρ)ĝ_n(1 − ρ) into ĝ_n(ρ) + ĝ_n(1 − ρ); the sum converges absolutely, is real by `W_swap`, and its real part is λ_n
  twice (once after reindexing ρ ↦ 1 − ρ̄). `riemannHypothesis_iff_bombieriSum_liTest_nonneg` restates Li's criterion
  this way. The g_n jump at x = 1, so they are outside the smooth class and no explicit formula is used for them.
* Control: `controls/plant_weil_bombieri.sh` (8 near misses in `controls/WeilBombieriPlant.lean` must fail at exactly
  their lines, none by timeout; 11 true retypings must be accepted).

### Check at 26a5736 (Bombieri's form and Li's coefficients)

`lean-batch` at 26a5736: build, `#print axioms` over 779 names, leanchecker replay of 192 modules plus the kernel
plant, `controls/plant_weil_bombieri.sh` and every existing plant. **PASS**.
Re-run at 81e8711, 861 names, 201 modules, every plant including `plant_bsy.sh`: **PASS**
.


```
cd problems/lean_classics
lake exe cache get          # Mathlib 51e6992e prebuilt cache
bash audit.sh               # builds, then #print axioms; must print AUDIT PASS (exit 0)
bash audit.sh --plant       # control: a planted sorry; must print AUDIT FAIL (exit 1)
bash audit.sh --plant-subset  # control: flags exactly the sorryAx + custom-axiom plants; RED AS PLANTED (exit 0)
bash controls/plant_audit_truncate.sh [AUDIT_LOG]  # control: truncated/partial/doubled output FAILS; RED AS PLANTED
bash replay.sh              # leanchecker kernel replay of each module + planted-control; REPLAY PASS
```

`audit.sh` derives its verdict from the `#print axioms` text (lean exits 0 on `sorryAx`), requires every
declaration's axioms to be a subset of `[propext, Classical.choice, Quot.sound]` and that the reported names equal the
`#print axioms` lines of the audited file as a multiset, and prints the sha256 of the sources it audited. The expected
declarations are derived from `AxiomAudit.lean` (2026-10-26), so a proof PR adds its `#print axioms` lines and does
not edit `audit.sh`; `controls/plant_audit_truncate.sh` shows that a truncated run, a dropped report, an extra one,
and one report doubled in place of another (same count) all still fail.

Audit run 2026-10-22 (fresh `lake exe cache get`): PASS on 653 declarations;
the plant FAILs with `sorryAx`. The previous run: PASS on 553 declarations. `lean --json` on each source reports no errors, warnings or info messages. Source hashes:

```
bea00ae72b450487c258aca51dd067d12101d11b15725885509c405ff209bb48  LeanClassics/AbundancyMono.lean
da2293f0be087d029d6fc0b21f68b24dfeae29a99f944bc992f4d70db9d28e1d  LeanClassics/AbundancyUnbounded.lean
d75f29e0a23f5b711954bd93b82dc835ef9a2e7981b5d41393cb41349387c4e0  LeanClassics/BaezDuarte.lean
2198a8ec1a605dc7d2c453bed88cb4efa4e6077806182f072e87b865049a2e91  LeanClassics/BigOmegaSum.lean
a3bf1ad01b3d9355f3125bec111829aa0ecc122e5aa545dbba715e16745862f3  LeanClassics/CentralBinomCongr.lean
67303ea84545567515f56a427fe836c49e0d1c68eebbe05e15cef2b49ea1b840  LeanClassics/CentralBinomCube.lean
089558ce3197dfc8aabb4f4ddccf28899994f5904e972e7e356074faa787e0a5  LeanClassics/CentralBinomTwo.lean
c424edea6efd0764d95a0d7fe3e1a91ed21fe3f3cda4ed5989fa78c2a30ab902  LeanClassics/ChebyshevIdentity.lean
351c7f3a8aafe7e8911efb09fc05ac67d8cdaac12aff211a0180952c71abc2bf  LeanClassics/ChooseMulPrime.lean
695d5ae646e30acb7d115c9a87a67e616f4602d58c8094da865e05c6548a225e  LeanClassics/ChoosePredPrime.lean
63416760b8c1e2dd61330525ee3d91c841d16f768b3f74425873ae64c2a49656  LeanClassics/Convexity.lean
70779ced3eedd89dcefc7c8ad8497b287ee1addd9de926f17a428dcc3ba92ab7  LeanClassics/ConvexityLeft.lean
adf1e9f0c11fc5c1fa08b54b387b1242e22c1bc8916b33b43bb07ff8a753245a  LeanClassics/CoprimeCount.lean
385908db8fff9d6f2ab7c6fc656012ee78ac09c59ae198eccf48422b16830159  LeanClassics/CoprimePairs.lean
72cb5c3e10066ab7526cf3f292f92fa142d04290908922f32226345cde2318fd  LeanClassics/CoprimeResidueSum.lean
56976de7a41dc5b2b9cb4611742f56449002bd64fd6c10fc78c34e162fc51d6c  LeanClassics/CoprimeRootSum.lean
d8ebaf5497ff016c2d1828bd92227feb358e9852dd7b43d09d9f715bbebd4585  LeanClassics/CoprimeRootSumDivisors.lean
b8382d0de4203154fa48d0d5c0244e1654440a6681c140c475032126ee406066  LeanClassics/CoprimeRootSumMul.lean
9b07646d2169483e9206751f61f617fa528ab5ea5f531f11bad3f825835f09f6  LeanClassics/CoprimeRootSumPrimePow.lean
b19e4a8129f54c8fe099a7e2671f812ced2ae67c50fe33f6ec1bf9fce32bebd1  LeanClassics/CoprimeRootSumValues.lean
17aa437a308f873617326c9599ee822af5068d0974a36de2963be41d9059b298  LeanClassics/Corollaries.lean
57428065f3f85c6ed2f59d826c7376b718687107e11e8674a5651167ebe2bc10  LeanClassics/Cramer.lean
0c5137dde36a0cb478113ecab1e0c543891e4de63ff63ab897fa698d92f764d6  LeanClassics/DVP.lean
d6eef0158e8e22a0c35eb9c709a2fff6384e174360d3ee60020d1232ca4493bb  LeanClassics/DivisorBound.lean
2d38a6e5765d6f017ff2bc0e088f684e2be22ad370f8d9d8dbbb53f9b1b10068  LeanClassics/DivisorCubeSum.lean
680a35ae197489a8f87c069aac581c799a73c395aa4ba92a143495c04161c29f  LeanClassics/DivisorHarmonic.lean
bdef6bcd448ef38d636c8b090f0b0d8ac1d53cb53da91da8ade517146093eed2  LeanClassics/DivisorKLSeries.lean
08e7bf94de601324c30b23abe367412384ecc0673783420d0dec0fd9eda1a9da  LeanClassics/DivisorLogPower.lean
b2119b14dddbd14bc17b98aa280c8efe4be5dd843456680ac3a8e7ce27e26fa6  LeanClassics/DivisorParity.lean
fcadc27cb854e660b44d1a374677ef383840c0f534fb3c23e22717745bac7a68  LeanClassics/DivisorProblem.lean
8256d68128f17f5eb009b8a51635ac3d73156150f2b67fa59248d66dadd82a30  LeanClassics/DivisorSqrt.lean
c53dd3c5567299187927505748c0a005af569e1104a2f2197c71ac4937b9afc2  LeanClassics/DivisorSquareLSeries.lean
97fb3133bb3707596eff758c6da77fbd95e9f79dac10518ffda14557e9130168  LeanClassics/EulerGammaBounds.lean
da729b43e13652c3e04459822cac0ce899d9dbaf97b799cf223c09ea8b06ff9e  LeanClassics/FactMulFactPrime.lean
1778e57099eb0e9fe8e79b76a16d87c857ef5a9356ccac897965a3f271e67848  LeanClassics/Farey.lean
18e45d3bd9c0bcf75d4e2cc4758689c1e38b16de151c774ec75f329da15961e5  LeanClassics/Franel.lean
8d60ec387f17d828e4ff8e560f4e8a29f8b0aab52a9ed89b8e8dc6b73a7a333a  LeanClassics/Gaps.lean
6539c29fac785d5ec42d2679f11823dc7275a6bd0dc03c746119ee30595cfb4a  LeanClassics/GcdMatrixDet.lean
d4b6e25d66b587873a28201dbb1d0f54372cfdd0399b10f16d7e8a916c42d0de  LeanClassics/GcdMatrixDetMoebius.lean
28eb03d1d89bdd465e6247de7f543e4cd2b03ae9bf0dddd246d7591a4942ef25  LeanClassics/GcdShiftSum.lean
3a29b5259e3bb915d764ff927b95dd24704954feb10d5786ae0565b04b6f62d1  LeanClassics/GcdSum.lean
2391ffd59454c49829c4a696240aca716de9b260073b113aaa77bcecb3179def  LeanClassics/GcdSumLSeries.lean
299edcad71b9f62c82d2c0306b91db937dc557015cac9ab3ecbadbe7488ac20d  LeanClassics/Gronwall.lean
4a04579e97ef08314e305f5134bedf28aeb73e59d4648661c57f983347950862  LeanClassics/Hadamard.lean
0e10d0c920f98f237c4d3ccb2b270d3e7e4612c10e24134b6cb3b9f5eb223d13  LeanClassics/HadamardProduct.lean
2aedc539e033b8cf88c5f2a93f0c5e0daaa9ca5fbcb970c964c509c27b691a3a  LeanClassics/HalfFactorialSq.lean
5f5c473deaa7fc7ece306285b2bf997ebeb69f20ec4813cb99abfd1eaf57ccb1  LeanClassics/Hardy.lean
bd898dd4cd512be4be6e34a730cf655190f787800bb454752f2bd4e25d583a1f  LeanClassics/HardyLittlewood.lean
b75290ab7d12f82347f16beb91312039acfe8e7a4da4f0e1fb7f8c0856ea7f1d  LeanClassics/HarmonicCongr.lean
aa0373d2abee6fb879eefd878fa913f3e999f9df78d5b79c120dd7268ed1b070  LeanClassics/HarmonicSqCongr.lean
eb3053c7506a4d06d17e8e25776c7075397a09b26a62c6c43032396a860ad7d7  LeanClassics/KernelPlant.lean
7f7dbdb6b4dc986b40e954d809f402643ebf9e7f31f25e0b55f8a70095074512  LeanClassics/Lagarias.lean
3fd356a82f49769e47508db8d93115bdce8adbe1c45065e15b0bf6410e995d30  LeanClassics/Landau.lean
ad4ac4c305a90dfa506b0b3532f0122467737714a1588dbf157d256f39f15622  LeanClassics/LandauNonneg.lean
183ebdbea7b89d93326ae406a06f22066c5340fac2b5dd59acbbaaaaef397283  LeanClassics/LiCriterion.lean
0b63024bb8bd7d2c0f5a8fd5697f5910fbcf4633b2363f7d6c8bd3530f2592f5  LeanClassics/LiFormula.lean
60eb4c7f31423e9f1c435c4d61c3a0166a960ff93e2d7c2d4c1ad0bff74705c0  LeanClassics/LiSymmetric.lean
48ec96ab3b3677a9c80f7d10134977df1caaaee7c263eaf45de281d2a4a33b89  LeanClassics/Lindelof.lean
e1f4181bcb6a98357d239533bdc4e1f01994e0c1cc4321f980a6ab643fbfaa9c  LeanClassics/LiouvilleDivN.lean
d37ce4f2e1bc3d8cbea780708e8885a6582549060c082792a4733fc8afe53a3d  LeanClassics/LiouvilleLSeries.lean
630fed03f0c35ea0bfcb15cc61838072665d7e6c9a98dbe97f8bec3e4ad8de81  LeanClassics/LiouvilleLandau.lean
50f34a1fe985999b73b42ae5f5ef3e6f7c41f8a2c9baccbab79c039ed35e342d  LeanClassics/LiouvilleOmega.lean
39b77d678b365921630ba6e7ae0438d6093537290ad4690a536d5b7f693d3d69  LeanClassics/LiouvilleOmegaMinus.lean
3b07174c9d6698cd697151f4a63bbe9566b0070b94f450c81e14293fd53f3902  LeanClassics/LiouvilleRH.lean
1ebaf395bd8f22e3ca3efac7619445ec9716d2f6fb6dcd868b46694ff5161dd2  LeanClassics/LiouvilleSchmidt.lean
f9d8a19f362b760418510f7fdc3348ca03aedc4fee85cda8c3a932f195e995f0  LeanClassics/LiouvilleSeries.lean
dbcc7aa471036798e97f4a03d208e19d06b3bf22f1d332dc26d95957d23b352a  LeanClassics/MertensConjecture.lean
2a1169fe226b76e87428aeeb102d960cad120669636b6e19773277d33ac6560c  LeanClassics/MertensCriterion.lean
96d64a846d8d9e36cd18b0152a1d3129f689421121ccd219a820bea6978c6060  LeanClassics/MertensFirstConstant.lean
f9f9736c620dc7e0f24f94645218855072e40a014e4408b53245681f4bb91698  LeanClassics/MertensFirstRH.lean
af4ec075f5fbeb5afb8a99de92975a85eeb44042399b61c5fc97eb3ac827e808  LeanClassics/MertensOmegaPM.lean
572066679cd43475abe2df3e400b3e90d69dc5d18c3986e61768aae949620694  LeanClassics/MertensRH.lean
276b85149209d3912089af55d000d8c13f4988232fb757aea0867f4e6d17b870  LeanClassics/MertensSchmidt.lean
b6531981363798cf9005b916d668617614512a1dc0dc680113b1891fad4ab222  LeanClassics/MertensSecond.lean
623c614cefd515dc875c005da8d394c832bd6c4524fef6d993a810f27df234de  LeanClassics/MertensSecondRH.lean
a327a275acc693b564bbb3341d346d1f196b2c58e14d184a9a36a1f5be2b80f9  LeanClassics/MertensSign.lean
f1ad5be761e9423a47c0e99c20af59008f1b04df0d76e29286f4c85beceed62a  LeanClassics/MertensThird.lean
da1e8cc928a6b0e999e60f60903c11dcb75ae75f75f803d3155b02e3d179420a  LeanClassics/MertensThirdRH.lean
5fa1c91d1cadc6b94b74a04e700389735bdd235c824e4e5cf389a3fc314de0cb  LeanClassics/MoebiusBound.lean
a38400d8d0d5876d38cee4a165accd86b38a1b0e0bd40b889554d32f987badad  LeanClassics/MoebiusDivN.lean
023d30dfcbfd092c3b2029fadec0dcd030c836b500024bd1d2f2b290a08f996b  LeanClassics/MoebiusLSeries.lean
edf989f441200643b2ec30e37893a6a61ab224cb8c510f7617da62c781de2e75  LeanClassics/MoebiusPowLSeries.lean
b890485a31dc90ccf71303d78b5b5adbe042bfe3b3ba911e7e245731f11c47c1  LeanClassics/MoebiusSeries.lean
e6690f5df2aa870c17bcf6212f0d3577bab4efb6a9c3fa35be88bc9478e537e3  LeanClassics/MoebiusSum.lean
7b7c6ee3a17accf0c2880b0f1fb27856643ff8dd6fb42bcfa7cfdf5ce0519e0c  LeanClassics/NTotientSum.lean
0dc7fee0b3c4b506f06c061bdbda6c10b1166425d621e09302d4cbf13ba8ebde  LeanClassics/Nicolas.lean
9829dcc4cc52127884b5d1bfe0005d4e43cba433c2bba6a13e5cbb85a2744027  LeanClassics/NormSqCriterion.lean
adfc26f50308a4368e6b5a541c16f84037312e2102f6043575d856301293e35c  LeanClassics/Nyman.lean
dd1cd5a702ba4bdc501b8767b074a1775173ef7267551241f964d4e1aedcddba  LeanClassics/OddPerfect.lean
02a7de0de97fddcd64bf6808a2ca10d0525bdbd861c0a02a6a274d23ccbc8610  LeanClassics/Omega.lean
a356364a702232bef2ac5e3dcd9c9c847a261cbe0f1211e503899f21d43a2054  LeanClassics/OmegaNormalOrder.lean
5f5c939e9f187b2eabcd186dccad67085681e909b8e3e606d82df5462ae64aca  LeanClassics/OmegaOfZero.lean
474cc0d8a5332bec0a2ab3e46dc0da984ade9abef53dac2b52dded8b691bad0a  LeanClassics/OmegaSum.lean
b728730a5d2e53e640a390901cc1ef26568e734b336df177b723603e054a2850  LeanClassics/OmegaVariance.lean
9a078debb82624481719643b468d8edbef369643ba0114b02f5232a7ce1b4ace  LeanClassics/PNT.lean
a83fb61ba3eda2e8654c0731c31b27e0418cd1fd40f573a221de3f996fe19006  LeanClassics/PiCriterion.lean
dfc3de2e5a824d03a04dce0c0ff8fde35e00d6700944ec750da98553b3f33e2d  LeanClassics/PiSharp.lean
ec10e00e31de22c2bbce99a8e9b8bb9971aeacd9c1dffd326f628c907c9706b9  LeanClassics/Polya.lean
efd6a58c73987504e808022ea41f10929627d79b9ea09f861126104751183f84  LeanClassics/PolyaSimple.lean
ecec3a86c77e60b8f42da1b9930cf57c08a8d6d83270c9842350854c6f76b9b6  LeanClassics/PowSubOneQuotient.lean
680e19752854ce30857ab77e9a4aaa7b24d2229d3522a10454ecc5f934304c97  LeanClassics/PowerSumModPrime.lean
3167b88956b1d5d8a2b41fdc6a398b6a35ac7c31ebab9013e65600029e58e201  LeanClassics/PrimeGaps.lean
752693e4e9075a9aead3beb4528cd620d742afea4f1fcb4818425f57b061b03b  LeanClassics/PsiCriterion.lean
2da6a0af8f6835fc2b0bba894ceb9e59aca3469e641006f2934b5928f1cf9d45  LeanClassics/PsiOmegaPM.lean
af63312246b5b88c66358d6fa3d96ea9908dd1724ae811a2281b8b1a876e9a56  LeanClassics/PsiOne.lean
69372bb1d1b4ff1c7a052658d152982c774169c3ee9dce097274015203b0f58f  LeanClassics/PsiOneIntegral.lean
5cd900d23c09fcc55d53f47fe31f1b42e6dd36f6d5f9d04593578b7a77bca57c  LeanClassics/PsiSchmidt.lean
47b95083dbf589c357d4194a1f3b2b01ea06cecedd54f3e2c00967ea46e01d23  LeanClassics/PsiSign.lean
52501790aa678d41817a24a3319473f9c425a65b4a7ed5cee4933cf4d648eee4  LeanClassics/RHArgBound.lean
ce084958d5a62f3bd3526473645ee1dffb9ca4a557ac8b56276497abcdd90e99  LeanClassics/RHLindelof.lean
f21f30eb8418cafb3708bd477f3f83d02cdbbd954dbdc7201516b7262d1b60d0  LeanClassics/RHLogBound.lean
bc6a367d430873212e2bbc0bc30c7217ceb4841da02fc24a7ed9f785192353f2  LeanClassics/RHLogDeriv.lean
6ee3fbfcb4b41b1ba9d5f9768a768984c7094819eddd6da81e1477531fde202b  LeanClassics/RHLogUniform.lean
96942c61f7b56a247e589f932f9a89d277aad2305eda3fca5cfcee4b6185ea94  LeanClassics/RHZetaBounds.lean
5e2802498e4a9cc1a46b429b00de0d30f2ab7c227804e59f8519d2f1d05ab784  LeanClassics/RatioSums.lean
16eb62ef3ed2ddb20d020130993eea41474686ba2802b1c9751371d89d69c3dd  LeanClassics/RealZeros.lean
1c20385e4b73250fab91a5d06499004c807d4b968c2fde946834554f58d6e9bc  LeanClassics/Redheffer.lean
78dfd26a841b528d2edd4bb96b58558c0a869e9955a8593a8be03a09e1c3c541  LeanClassics/RedhefferRH.lean
5f5a47de9c0d6486d8faa9c4a1f6fe652ad8a4968309a9d247065a24a49b5a04  LeanClassics/RiemannVonMangoldt.lean
d24538069bca6a999c65379d3c7f5131684c41ccc9d0b84a7de4e83344a15de0  LeanClassics/RiemannXi.lean
ca4eb972a255918e5ace994c8e17d8200570b5591837d534cc9f1b0c0279dc6b  LeanClassics/Riesz.lean
698ec07dedfa472d9b79a91fa8657ab51ddf5bb5069a9bcec70a7310efce6beb  LeanClassics/Robin.lean
a1b264ff20a70e64904208613a4e45efef29a73f3b34b29715466c8d53218e06  LeanClassics/RobinCheck.lean
29ef1515b44975c368d8749e12585e3907fd6ea9344fecdd37616de04e19af57  LeanClassics/RobinFinite.lean
872e29cbe0d258aa77d586b8f2078987425d7877723a7cb328bb7779150256b1  LeanClassics/RobinFiniteA.lean
1a4c5c4cea4ec5e1aedd1d8bbefd5e92ac670250d5979c9fd8c62fef97434937  LeanClassics/RobinFiniteB.lean
62a47ed94ed5f469e4b91937617cf710742c540e141ba97d9a070abdc7a515d2  LeanClassics/RobinFiniteC.lean
acae0df43b9091f957cb56eb2ce80d102e38b69b5cd570b92ec6c9b0f269f88f  LeanClassics/RobinFiniteD.lean
8ef9ed71ebdd9b34aa2cc43aee58dbdee543fba4cc599103369a4f4a74a2e28d  LeanClassics/RobinFiniteE.lean
96fc4b34995f7a6288bf0408e4bc1ebefa8c68565af16d89704bbc4c8750fc40  LeanClassics/RobinSuperabundant.lean
b584d8f39c58e854fe21c1c8427c4f4bc3c24b372d0dffd630b7d59d6c6f6b72  LeanClassics/SharpIff.lean
d4813c96b01e7243ddd10d9cd0515f4b36c39527fa9015c54a1bd23d91f4ba80  LeanClassics/ShortWindow.lean
a396a81bf86afd28705ec37a15e3164e07fcc669cee554c55aad9d181381fa51  LeanClassics/SigmaLogSum.lean
afb98e7819621ecfb1c92cbad8a89279f918cfc95fd07b1f5ae9fefff0415d40  LeanClassics/SigmaOmegaBounds.lean
fdabba177f53fa84d2aa03ea87e7bb41a4ca39196249e9a5697231af0c602cec  LeanClassics/SigmaParity.lean
0342661868fc1fcca2c295fd979fafe357058b3c6084fccb3dad2b79683527a2  LeanClassics/SigmaPowLSeries.lean
399faf9b9ce66c088cd39947a960223252fa6140ec63fa8b15c6b423c0023771  LeanClassics/SigmaSum.lean
2befe2781b364687350c3fb93f527811633a8204fdd1024f490b1b8b89fce055  LeanClassics/SigmaTotientBounds.lean
adb0af2b9c128d3d0a37693d65f339280293d90a043b19b50b8f4fbfd99e991e  LeanClassics/SigmaTotientLSeries.lean
a79130e5d31ece4254fa67974d427f4c3d3b58948e7a3ac8815c67fe75003ea5  LeanClassics/SquaredDivisorLSeries.lean
7f6e0864d43d58a738ee2fe1fcc325f13be3ccc5ccd127dd1a1b1ffed0acad9c  LeanClassics/SquarefreeCount.lean
39101bd3ff549aebd1cf5163f312ced4e5cdc4aff63979b05eb75e04aef53e73  LeanClassics/SquarefreeHarmonic.lean
d5662dc9f62224b7f9e2b95882175663cfdb94c5b2ab8896a222bda73fa275fc  LeanClassics/SquarefreeLSeries.lean
64293200d25a76f5f240d48b0c7b55d9d6d6cbf13bd95aad90a6dfa7d0f72535  LeanClassics/ThetaSchmidt.lean
19a624d4615b54434cdedd0ab9eba6f4c916df225fcf74830c3c3f9dbd6aa6ae  LeanClassics/TotientLogSum.lean
fa6d35c088929f51592b955540c01388eda092691a6b95cb015721c6988fbcd2  LeanClassics/TotientLower.lean
72894ffbaad7726517dd86152e36c9709c36065bf2e73329ad900bd19e112b1a  LeanClassics/TotientSmall.lean
2717b58521c290581ac08c47c7f253e373bfb67517289fdeec713f908e776d4a  LeanClassics/TotientSum.lean
0e2967aeddfa6a44c0c5f9eac6f150a0304cd5c93695b6c52ac5597f90ded9b7  LeanClassics/TrivialZeros.lean
2e30cb8a7724852cbf63b5b8ecbd2db0bcecf04ee7bd3fe1d7a4584c0c331274  LeanClassics/Turan.lean
5bc8a947a0f7d4da1a33b85b64b5e030cf7be20fea82480f8ac12e295ec0821b  LeanClassics/TuranSimple.lean
4aed58b6e1bf954443845a471d8518c886a287a215d39f9a6c2812b5ebc30df4  LeanClassics/TwoPowOmega.lean
71af14341980946d7db9ee0917d48292e22e1526ebe473fe30bb67a2fc335aaf  LeanClassics/UnitsProdPrimePow.lean
db5e71bda034ac96367b826d3ac2d7558ecd80547f1ac5567dc4997333ea4982  LeanClassics/UnitsProdTwoPow.lean
39bbf420c5a1a3a6589830a0105cd24c2db133b6a19c74488d25bcd6d5c1c431  LeanClassics/VonKoch.lean
80e67a00986cfdc79aca48ad206b45cfa420082d2cd6db29180e99fd36f3a8bb  LeanClassics/VonKochSharp.lean
ab3ddae3b2e795e41e58371fa3ec1fc50349e09c6a983e7a008b5abf62bfea87  LeanClassics/VonMangoldtDivN.lean
aaf68e6ca3ac1f0e90d161a235a57484cc05412f9b08f2153ef7368c80b338eb  LeanClassics/WeakLiouville.lean
d2b9e9c9ccd437b3f12b56b97261af8fbe5992ea22f9746d5bf3367a1eda9845  LeanClassics/WeakMertens.lean
b1043ad86d706b93ceaa81e8d10a5162a62a3bf6430e22e2cdd2be2abaa6e726  LeanClassics/WeakMertensSimple.lean
8064ef84319594114c1025b1c1d968f9fa99b8dfc1a954537b1830bf1afbc0ba  LeanClassics/XiDerivZeros.lean
a31b47a41e32acce07e1e723d78c4c4b0a8435f54fd17160888010f2cc555248  LeanClassics/XiMonotone.lean
6fd081d964b17823e1d8c1ea59a00b987183654e8a2ae28d90ca16f82d72ddd8  LeanClassics/XiReal.lean
968967c5dabd1734f02252b27c1754f4b25b18f2ba0f7de05fe44862707ce0c6  LeanClassics/ZeroExponent.lean
b83196621d708e7cf30c3244f8ee738f599348ee7a129c7c6780eae1d67de5f9  LeanClassics/ZeroFree.lean
154d64fd7bee08b7db2442008a8e30acc884424f9e1441376bed0508b4e7d9fd  LeanClassics/ZeroSumConstant.lean
9d0395e9ba0e111e93e67836ba9f0440778ab4a24e54387435b60ba2a8e9fe2e  LeanClassics/ZeroSums.lean
28c9cd8254c2f668b6b47b127386852aa3b9a0b9ec919d11864b8b14343f1615  LeanClassics/ZetaContinuation.lean
b39dd7e50984a0670a3aa08a7d2645e63b03203fbaf04b89e213451b21afaf73  LeanClassics/ZetaFourthMoment.lean
8dade60e185006150ccc6eebfc4bed69241c7a42f7904f9cc52f491db668f96c  LeanClassics/ZetaInvBound.lean
74e59643342b0f64bec807467f6532d7454eb9cd481683b16c9db8cc34397118  LeanClassics/ZetaInvMeanSquare.lean
e9b1e9d09a3997de78de98c0392a157eb4dd0f446b821803e9a9ee3a6e759019  LeanClassics/ZetaLogDerivMeanSquare.lean
ee1f0658deaaf2b405eed2113ff452df3b4cd1cd99561a4dfc01e9c804cda245  LeanClassics/ZetaLogDerivReal.lean
4704b13b658fb9342a4d993d74f04b4b3bf74043073b19986194b0ee9b586a10  LeanClassics/ZetaLowerBound.lean
7d46af21d1e0b7b4088bb4d226aa73ada4a4e3a70c9cda9f0a82bf735f31a295  LeanClassics/ZetaMeanSquare.lean
67ac11dde93998dfbd2d9caf389e582a7f11ac772da924ce0a101fa37d684244  LeanClassics/ZetaMeanValue.lean
8229587d0e4fa74b63b8f6112197cb1ccaf3785d9ee5f8142d96d32f16e21490  LeanClassics/ZetaNearReal.lean
bc24cb35d3b84c7541b71ab6843aabe76a72ae794b176d7352afdf38e889d4a3  LeanClassics/ZetaPartialFractions.lean
6e193bebe356cc9e06550283a39bf1f0ea6ffd06e0065ce4f219d4248d1acd48  LeanClassics/ZetaProduct.lean
fd1affac76c8cc68e34e5e9f4388244e3a25b22d8aa974761764691470987f6e  LeanClassics/ZetaRealBounds.lean
a330ecb649cd5ee1dcd479d6a7c86560efd6db774ed945b93d599020f6881d36  LeanClassics.lean
f4cd58c2ada11f88137bd90b05d968ccd65488bdc91fdacd651d31550ae21662  lake-manifest.json
```

Trust base: the result is only as good as zeta23 at the pinned commit (its Theorem A/B and RvM
pieces are imported, not re-proved). zeta23 itself shows only the three standard axioms under these
theorems, which the audit covers transitively.

### Check at 4bc201b (Caveney–Nicolas–Sondow extraordinary numbers)

`lean-batch` at 4bc201b: build, `#print axioms` over 686 names, leanchecker replay of 184 modules,
`controls/plant_extraordinary.sh` (must fail on exactly lines {9, 11, 14, 16, 18, 21} of
`controls/ExtraordinaryPlant.lean`) and the existing plants. **PASS**.
The source scan leaves out `LeanClassics/KernelPlant.lean`, the deliberate kernel-replay control.

### Weak form of Li's criterion (`LeanClassics/LiWeak.lean`, 2026-10-24)

`riemannHypothesis_iff_liCoeff_ge_neg_exp`: RH ⇔ for every ε > 0 there is C with λ_n ≥ −C·e^{εn} for every
n ≥ 1 (Bombieri–Lagarias 1999, Theorem 1 specialised to ζ; the paper's wording was not reachable, as for
`LiCriterion.lean`). λ_n is `liCoeff n` from `LiCriterion.lean`. The key lemma `exists_liCoeff_le_neg_pow`
(a zero with Re ρ < 1/2 gives M > 1 and λ_n ≤ −Mⁿ/4 for infinitely many n) is `exists_liCoeff_neg`'s proof
with the threshold 1/2 → 1/4. Control: `controls/LiWeakPlant.lean` claims −Mⁿ/2 with the proof copied and
must fail (`linarith failed`). Check: `lean-batch` at 9d8185e (build, axiom audit, leanchecker replay of every module, all Li/Nicolas/Franel/extraordinary plants incl. `LiWeakPlant`): **PASS**.

### Squarefree numbers under RH (`LeanClassics/SquarefreeRH.lean`, 2026-10-24)

`card_squarefree_sub_le_of_RH`: under RH, for every ε > 0 there is C with
|#{1 ≤ n ≤ N : n squarefree} − 6N/π²| ≤ C N^{2/5+ε} for all N ≥ 1 (unconditionally O(√N),
`SquarefreeCount.lean`). The exponent 2/5 is the classical one from M(x) = O(x^{1/2+ε}) alone
(attributed to Axer 1911; Montgomery–Vaughan 1981 improve it to 9/28; neither source re-read here).
Inputs: `MertensRH.mertens_bound_of_riemannHypothesis` and `SquarefreeCount.sum_moebius_sq_eq`/`tail_le`.
Control: `controls/SquarefreeRHPlant.lean` (exponent 1/3 + ε, proof copied) must fail (`linarith failed`).
Check: `lean-batch` at 48a1354 (build, axiom audit of 699 names, leanchecker replay of 186 modules, every plant incl.
`SquarefreeRHPlant`): **PASS**.

## Volchkov's criterion, RH ⇒ the equality (`VolShift`, `VolLine`, `VolJ`, `VolGamma`, `VolBound`, `VolchkovRH`, 2026-10-24)

* `Volchkov.volchkovIntegral_of_riemannHypothesis`: under RH,
  ∫₀^∞ ∫_{1/2}^∞ (1 − 12t²)/(1 + 4t²)³ · log|ζ(σ + it)| dσ dt = π(3 − γ)/32 (`volchkovIntegral`, γ = Euler's constant).
* The converse (the equality ⇒ RH) is proved in `VolConverse`, see below.
* Control: `controls/plant_volchkov.sh` (6 near misses in `controls/VolchkovPlant.lean` must fail at exactly their lines;
  the true restatements must be accepted).

## Volchkov's criterion, converse, step 1: Green's identity on rectangles (`VolGreen`, 2026-10-24)

* `Volchkov.Green.green_rect`: for `f` analytic on a neighbourhood of `Q = [x₀, x₁] × [y₀, y₁]`, zero-free on the border,
  zeros `Z` inside, and a `C²` weight `ψ` (second derivative continuous), unconditionally
  ∫∫_Q log‖f‖ Δψ = 2π ∑_{ρ ∈ Z} ord_ρ f · ψ(ρ) + ∮_{∂Q} (log‖f‖ ∂ₙψ − ψ ∂ₙ log‖f‖) (`flux` writes the four sides out).
* Also: `flux_re_analytic` / `flux_re_pole` (harmonic weights `Re g`, `Re A/(s − s₀)`, from zeta23's weighted argument
  principle), `exists_hermite` (Hermite interpolation at a finite set), `integrableOn_log_norm` (log‖f‖ is integrable on
  a compact set when no zero there has infinite order), `divergence_rect` (Mathlib's divergence theorem on `ℂ`).
* This is the identity the converse needs (weight φ_c·χ_n); the converse is in `VolConverse`, below.
* Control: `controls/plant_volgreen.sh` (7 near misses in `controls/VolGreenPlant.lean` must fail at exactly their lines;
  the true restatements must be accepted).

## Volchkov's criterion, the converse: equality ⇒ RH (`VolStrip`, `VolLowZero`, `VolWeight`, `VolConvBound`, `VolConverse`, 2026-10-24)

* `Volchkov.Converse.riemannHypothesis_of_volchkovIntegral`: if
  ∫₀^∞ ∫_{1/2}^∞ (1 − 12t²)/(1 + 4t²)³ · log|ζ(σ + it)| dσ dt = π(3 − γ)/32 then RH.
  `riemannHypothesis_iff_volchkovIntegral`: **Volchkov's criterion, both directions.**
* Route (all unconditional until the last step), with R = (s − 1)ζ and u = log‖R‖ − log‖s − 1‖:
  * `VolStrip`: ∫∫_{1/2 < σ ≤ 3} |log‖R‖|/(1/4 + t²) < ∞ (shifted-line Jensen + Fatou); `VolConvBound.integrable_MV`
    extends it to u/(1/4 + t²) on (1/2, ∞) × ℝ.
  * `VolLowZero`: ζ(s) ≠ 0 for 1/2 ≤ σ < 1, t² ≤ 1/12 (so zeros of R in σ > 1/2 have 3t² ≥ 1/4).
  * `VolWeight`: weight ψ = Kχη + Re F_c(χη − 1) with K = −(1/8)/(1 + 4t²) (K″ = k), F_c = (1/32)(1/(c + 1/2 − s) +
    1/(s − c + 1/2)), smooth cutoffs χ_n, η_n; `green_weight` (from `green_rect`) and `phi_neg`: φ_c = K + Re F_c < 0 at
    zeros with σ > c.
  * `VolConvBound.bound_c`: for a good line 1/2 < c < 1 and a zero ρ₀ of R with Re ρ₀ > c,
    ∫∫_{σ > c} k u ≤ 2π φ_c(ρ₀) + C(c) (rectangles, then dominated convergence n → ∞).
  * `VolConverse`: c ↓ 1/2 along good lines; C(c) → π(3 − γ)/16 (R′/R(1) = γ), V(1/2) = 2 × Volchkov's integral
    (`Vc_half`, Fubini + symmetry), so an off-line zero gives a strictly smaller integral.
Check: `lean-batch` at 3548f1a (build, axiom audit of 1112 names, leanchecker replay of 213 modules, every plant incl.
`VolConversePlant`): **PASS**.

* Control: `controls/plant_volconverse.sh` (8 near misses in `controls/VolConversePlant.lean` must fail at exactly their
  lines { 9 12 15 17 24 31 33 36 }; the true restatements must be accepted).

## Nyman's criterion, both directions (`NymanPlancherel`, `NymanRatio`, `NymanSmooth`, `NymanConverse`, 2026-10-25)

* `Nyman.Converse.nyman_of_riemannHypothesis`: under RH, for every η > 0 there are n, c : Fin n → ℂ and
  θ : Fin n → ℝ with 0 < θ_k ≤ 1, ∑ c_k θ_k = 0 and ∫₀¹ |1 − ∑ c_k {θ_k/x}|² dx < η.
  `Nyman.Converse.riemannHypothesis_iff_nyman`: **Nyman's criterion (1950), both directions**, with the sufficient
  direction `Nyman.riemannHypothesis_of_nyman` (`Nyman.lean`). The statement is the finite-combination form on
  L²(0, 1) as stated in Nyman's thesis and in Bagchi (2006); neither source was re-read here.
* Route (Bagchi-style coefficients, smooth cut-off):
  * `NymanPlancherel.integral_norm_sq_mellin`: for g measurable and bounded on (0, 1],
    ∫₀¹ |g|² = ∫ |∫₀¹ g(x) x^{s(ξ)−1} dx|² dξ, s(ξ) = 1/2 + 2πiξ (Mathlib's L² Fourier transform, bridged to the
    pointwise one through tempered distributions).
  * `NymanRatio.norm_zeta_half_le`: under RH, |ζ(1/2 + it)| ≤ |ζ(1/2 + ε + it)| (|t| + 3)^{Kε} for 0 < ε ≤ 1/4
    (Re ζ′/ζ ≥ −K log(|t| + 3) on 1/2 < σ ≤ 3/4 from Lagarias's positivity and Γℝ bounds).
  * `NymanSmooth.smoothed_inv_zeta`: under RH, |∑ μ(n) n^{−w} S(n/N) − 1/ζ(w)| ≤ C N^{−ε/2} (1 + |t|)^{1/8} on
    w = 1/2 + ε + it, N ≥ 1, S = PNT+'s `Smooth1 ν κ` (Perron with bounded coefficients, then the line is moved
    across the pole of the Mellin kernel at 0 with PNT+'s rectangle residue theorem).
  * `NymanConverse`: θ_k = 1/(k + 1), c = −b + (∑ b_n/n) δ₁ with b_n = μ(n) n^{−ε} S(n/N), so ∑ c_k θ_k = 0 and
    ∫₀¹ (1 − f) x^{s−1} = (1 + ζ(s)(D(1+ε) − D(s+ε)))/s (`mellin_nyman`, `sum_cN_cpow`). The three pieces
    1 − ζ(s)/ζ(s+ε) (dominated convergence as ε → 0; zeros on the line are a null set via `Zeta23.zerosIn_finite`),
    ζ(s)(D(s+ε) − 1/ζ(s+ε)) (Lindelöf under RH and the bound above) and ζ(s)D(1+ε) (D(1+ε) → 1/ζ(1+ε) and
    |1/ζ(1+ε)| ≤ ε) are each made smaller than η/9.
* Not claimed: any rate of approximation. The integer-dilation form is exposed as
  `Nyman.Converse.nyman_integer_of_riemannHypothesis` (θ_k = 1/(k+1)); Báez-Duarte's L²(0, ∞) statement is in
  `BaezDuarteSpan.lean` (next section).
* Control: `controls/plant_nyman.sh` (8 near misses in `controls/NymanPlant.lean` must fail at exactly their lines
  { 11 18 24 28 33 38 46 54 }; the true restatements must be accepted).
Check: `lean-batch` at 23687c7 (build, axiom audit of 1160 names, leanchecker replay of 217 modules, every plant incl.
`plant_nyman.sh`): **PASS**.

## Báez-Duarte's criterion, L²(0, ∞) form, both directions (`BaezDuarteSpan`, 2026-10-25)

* Definitions: `rho k x = {1/(k x)}` (ρ_k), `chi = 1_{(0,1]}` (complex-valued), `err c = chi − ∑_{k<n} c_k ρ_{k+1}`.
* `BaezDuarteSpan.riemannHypothesis_iff_baezDuarte`: RH ⇔ for every η > 0 there are n and c : Fin n → ℂ with
  ∫₀^∞ |χ(x) − ∑_{k<n} c_k ρ_{k+1}(x)|² dx < η (integer dilations k ≥ 1 only, no side condition on the c_k).
  `memLp_err`: the error is in L²(0, ∞) for every c, so the integral is an honest L² norm (not a junk 0).
* `BaezDuarteSpan.riemannHypothesis_iff_mem_closure_span`: RH ⇔ `chiL ∈ (span ℂ (range rhoL)).topologicalClosure`
  in `Lp ℂ 2 (volume.restrict (Ioi 0))`, `rhoL k` = ρ_{k+1}; the step is `norm_sq_comb`
  (‖χ − ∑ c_k ρ_{k+1}‖² = ∫₀^∞ |err c|²).
* Route, through Nyman's criterion: for x > 1 every 1/((k+1)x) lies in (0, 1), so the combination equals A/x there,
  A = ∑ c_k/(k+1), and ∫₀^∞ |err|² = ∫₀¹ |err|² + |A|² (`integral_split`). Necessity: the integer-dilation Nyman
  converse gives A = 0. Sufficiency: |A|² < η, and adding −A{1/x} (θ = 1) gives a Nyman function with
  ∫₀¹ |1 − f'|² ≤ 2∫₀¹ |err|² + 2|A|², so `Nyman.riemannHypothesis_of_nyman` applies.
* Statement source: L. Báez-Duarte, "A strengthening of the Nyman-Beurling criterion for the Riemann Hypothesis",
  arXiv:math/0202141, Theorem 1.1 (RH ⇔ χ ∈ closure of span{ρ_a : a ∈ ℕ} in L²(0, ∞), ρ_a(x) = {1/(ax)}), checked
  against the arXiv text 2026-10-25; that paper proves RH ⇒ χ ∈ closure and calls the converse clear. Bagchi
  (arXiv:math/0607733) attributes the Möbius coefficients μ(l)/l^ε to Báez-Duarte. Journal data not re-checked.
* Not claimed: any rate of approximation (Burnol's lower bound, Báez-Duarte's explicit coefficients).
* Check: `lean-batch` at 975f9d2a (build, `#print axioms` over 1186 names, leanchecker replay of 218 modules plus
  the kernel plant, every plant including `plant_baezduarte_span.sh`): **PASS**. Checked on the 975f9d2a tree: PASS, 30 checks, 2 controls red as planted, 35 self-plants caught.
* Control: `controls/plant_baezduarte_span.sh` (9 near misses in `controls/BaezDuarteSpanPlant.lean` must fail at
  exactly their lines { 9 13 17 23 27 30 33 36 40 }; the true restatements must be accepted).

## Salem's criterion, both directions (`SalemConverse`, 2026-10-25)

* `SalemConverse.riemannHypothesis_iff_salem`: RH ⇔ ∀ σ ∈ (1/2, 1), `SalemCondition σ` (the definition in `Salem.lean`,
  unchanged). `salemCondition_iff`: for 0 < σ < 1, `SalemCondition σ` ⇔ ζ(σ + it) ≠ 0 for every real t.
* Route (no general Wiener Tauberian theorem): Salem's equation is ∫ f(y) K(y − x) dy = 0 with
  K(u) = e^{−σu}/(e^{e^{−u}} + 1), |K(u)| ≤ e^{−σ|u|} (`norm_K_le`), and 𝓕K(ξ) = mellin g (σ + 2πiξ)
  (`fourier_K`) = Γ(s)(1 − 2^{1−s})ζ(s), smooth in ξ (`contDiff_kap`) and zero-free when the line is (`kap_ne_zero`).
  For a test function u and R > 0, Ψ = χ(·/R)𝓕u/κ is smooth with compact support, ψ = 𝓕⁻¹Ψ is Schwartz, and
  ψ ⋆ K = ρ_R ⋆ u with ρ_R(t) = Rρ(Rt), ρ = 𝓕⁻¹χ (`conv_eq`: both are continuous, integrable and have Fourier
  transform χ(·/R)𝓕u; Mathlib's `Real.fourier_mul_convolution_eq` and `Continuous.fourierInv_fourier_eq`). Fubini
  (`integral_mul_convolution`) gives ∫ f (ρ_R ⋆ u) = 0 and = ∫ ρ(s) F(s/R) ds with F(t) = ∫ f(y) u(y − t) dy
  continuous and bounded; dominated convergence (R = n + 1 → ∞) and ∫ ρ = χ(0) = 1 give ∫ u f = 0, so f = 0 a.e.
  (Mathlib's `ae_eq_zero_of_integral_contDiff_smul_eq_zero`).
* Statement source: as for `Salem.lean` (Salem, C. R. Acad. Sci. Paris 236 (1953) 1127–1128, statement read in
  Patkowski arXiv:2003.00581). The proof here is ours (Mathlib Fourier analysis), not Salem's.
* Check: `lean-batch` at 91d2262d (build, `#print axioms` over 1214 names incl. 28 new, leanchecker replay of 218
  modules plus the kernel plant, every plant including `plant_salem_converse.sh`): **PASS**, 31 checks, 2 controls red
  as planted, 36 self-plants caught.
* Control: `controls/plant_salem_converse.sh` (7 near misses in `controls/SalemConversePlant.lean` must fail at
  exactly their lines { 7 11 14 17 21 24 27 }; the true restatements must be accepted).

## Bohr–Landau zero density, and almost all zeros near the line (`DensityMV`, `DensityTail`, `DensityMeanSquare`, `DensityJensen`, `ZeroDensity`, `ZeroDensityAlmostAll`, 2026-10-25)

* `Density.bohr_landau`: for every σ > 1/2 there is C with N(σ, T) ≤ C·T for all T ≥ 3, where
  `Nsigma σ T₁ T₂` counts zeros of ζ with 0 < Re ρ < 1, σ ≤ Re ρ, T₁ < Im ρ ≤ T₂, with multiplicity
  (`(analyticOrderAt riemannZeta ρ).toNat`, the same count as `RvM.Ncount`).
* `Density.nsigma_reflect`: the count with Re ρ ≤ 1 − σ equals N(σ, T₁, T₂) (ρ ↦ 1 − ρ̄ preserves multiplicity).
* `Density.almost_all_zeros_near_line`: for every ε > 0, #{ρ : 0 < Im ρ ≤ T, |Re ρ − 1/2| ≥ ε} / N(T) → 0,
  both counts with multiplicity (from the two bounds above and N(T) ~ (T/2π) log T, `RvM.zeroCount_isEquivalent`).
* `Density.integral_norm_sq_zeta_le`: ∫₁^X |ζ(σ + it)|² dt ≤ C·X uniformly for σ in a compact subset of (1/2, ∞).
* Route. Mean square: ζ(s) = ∑_{n<N} n^{−s} + N^{1−s}/(s−1) − N^{−s}/2 − s∫_N^∞ ({x} − 1/2) x^{−s−1} dx with
  N = ⌈X⌉ (PNT+'s `Zeta0EqZeta`, through zeta23); the Dirichlet polynomial by Montgomery–Vaughan's mean value
  theorem (`DensityMV`, from zeta23's `MV.mvDiag_thirteen`, gaps |log m − log n| ≥ 1/(min+1)), the tail by
  Plancherel in Mellin form (`DensityTail`, from `Nyman.Plancherel.integral_norm_sq_mellin`: ≤ (π/2) N^{−2σ}).
  Counting: Jensen's formula (Mathlib's `circleAverage_log_norm`, `DensityJensen`) on discs centred at 2 + it of
  radius 3/2 − δ/3, with |ζ(2 + it)| ≥ 1/6 and log x ≤ x²/2, bounds the zeros with Re ρ ≥ 1/2 + δ and
  |Im ρ − t| ≤ δ/3 by (9/2δ)(circle average of |ζ|²/2 + log 6); integrating over t ∈ [A, B] and swapping
  (Fubini on compact rectangles) turns the average into the mean square. This is the textbook proof
  (Titchmarsh §9.15, there with Littlewood's lemma; Jensen here).
* Statement sources: H. Bohr and E. Landau, "Ein Satz über Dirichletsche Reihen mit Anwendung auf die ζ-Funktion
  und die L-Funktionen", Rend. Circ. Mat. Palermo 37 (1914) 269–272; Titchmarsh, *The Theory of the Riemann
  Zeta-Function*, 2nd ed., Theorems 9.15(A)/(B) and §9.15. Citation data not re-checked against the source.
* Credits: zeta23 (Montgomery–Vaughan, zero counting, reflection), PNT+ (`Zeta0EqZeta`, via zeta23), this
  package's Nyman Plancherel and RvM, Mathlib (Jensen's formula, Fubini).
* Incumbents (comparative claim, so the table):

  | Source | Zero-density statement | Status |
  |---|---|---|
  | Mathlib | none | — |
  | PNT+ 127b50e3, `IEANTN/ZetaDefinitions.lean` `zero_density_bound` | a structure *assuming* N(σ,T) ≤ c₁T^p log^q T + c₂ log² T | hypothesis |
  | PNT+ 127b50e3, `FioriKadiriSwidinsky.corollary_2_9` | N(σ,T) ≪ T^{8/3(1−σ)} log^{5−2σ} T, σ ∈ table 8 | `bound := by sorry` |
  | this work | N(σ,T) ≤ C·T, every σ > 1/2 (constant not explicit) | proved, standard axioms |

  So this is weaker than Fiori–Kadiri–Swidinsky's (unproved in PNT+) exponent, and is the first sorry-free zero
  density bound we found in either library.
* Not claimed: the asymptotic ∫₁^X |ζ(σ+it)|² ~ ζ(2σ) X, Carlson-type bounds N(σ,T) = O(T^{4σ(1−σ)+ε}),
  N(σ,T) = o(T) for fixed σ, or any explicit constant.
* Check: `lean-batch` at da2ca865 (build, `#print axioms` over 1252 names incl. 38 new, leanchecker replay of
  224 modules plus the kernel plant, every plant including `plant_density.sh`): **PASS**, 32 checks, 2 controls red
  as planted, 37 self-plants caught.
* Control: `controls/plant_density.sh` (9 near misses in `controls/DensityPlant.lean` must fail at exactly their
  lines { 8 11 13 17 21 25 29 36 43 }; the true restatements must be accepted). Plants 1–5 and 7 are false
  statements (σ = 1/2 allowed, a bounded count, reflection to N(1 − σ), ε = 0, mean square at σ₁ = 1/2, gap
  1/(r+1)); plants 6, 8, 9 (tail constant π/4, Jensen constant log 2 for log 6, MV constant 13) are stronger than what is
  proved, and are rejected as unproved, not as false.

## Littlewood's bounds on the 1-line under RH (`LittlewoodOne`, 2026-10-25)

* `LittlewoodOne.zeta_one_line_of_riemannHypothesis`: under RH there are C, T with ‖ζ(1 + it)‖ ≤ C log log t and
  ‖ζ(1 + it)‖⁻¹ ≤ C log log t for t ≥ T; `logDeriv_one_line_of_riemannHypothesis`: ‖ζ′/ζ(1 + it)‖ ≤ C log log t.
  The `_abs_` forms take T ≤ |t| (ζ(conj s) = conj ζ(s), Mathlib's `riemannZeta_conj` and zeta23's
  `deriv_riemannZeta_conj`). `RHLogUniform` at σ = 1 gives only (log t)^ε; this is the log log t refinement.
* `LittlewoodOne.logDeriv_le_sum`: under RH, ‖ζ′/ζ(u + it)‖ ≤ E + ∑_{n < ⌈2X⌉} Λ(n) n^{−u} for 1 ≤ u ≤ 2, t ≥ T,
  X = (log t)^40. Route: PNT+'s smoothed Perron kernel (`Smooth1`, ε = 1/2) for the coefficients Λ(n)n^{−s} − [n = 1]F(s),
  F = −ζ′/ζ, so the integrand (F(s + w) − F(s))/w · 𝓜ν(w/2) X^w is holomorphic at w = 0; the line Re w = 3/2 is moved
  by Cauchy's theorem on two half-strips to Re(s + w) = 3/4, where `RHLogUniform.logDeriv_bound_uniform` gives
  C log τ and X^{3/4−u} ≤ (log t)^{−10} absorbs it; the horizontal pieces use PNT+'s uniform log⁹ bound
  (`LogDerivZetaBndUnif`).
* ζ′/ζ: `Zeta23.Cheb.mertensFirst` bounds the sum by log 2X + C = 40 log log t + C′. ζ^{±1}: σ ↦ ±log‖ζ(σ + it)‖ +
  ∑_{n<N} Λ(n)n^{−σ}/log n is monotone on [1, 2] (its derivative has one sign by the bound above), and
  ∑_{n<N} Λ(n)/(n log n) ≤ log log N + C (`MertensSecond`'s prime-sum bound plus the prime-power tail).
* Source: J. E. Littlewood, C. R. Acad. Sci. Paris 154 (1912), 263–266; Titchmarsh §14.8–14.9. Not
  re-read against the source; the proof here is not Littlewood's.
* Not claimed: any explicit or sharp constant, the matching Ω-results, or anything off the 1-line.
* Control: `controls/plant_littlewood_one.sh` (8 near misses in `controls/LittlewoodOnePlant.lean` must fail at exactly
  their lines { 10 15 19 24 30 36 41 45 }; the true restatements must be accepted).
* Check: `lean-batch` at a7c5f9f3 (build, `#print axioms` over 1226 names, leanchecker replay of 219 modules plus
  the kernel plant, every plant including `plant_littlewood_one.sh`): **PASS**, 31 checks, 2 controls red as planted,
  36 self-plants caught.
  Re-run at 6817f305 over 1292 names and 226 replay items:
  **PASS**, 33 checks, 2 controls red as planted, 38 self-plants caught.


## Bagchi's Hardy-space criterion, Theorem 2 in full (`BagchiHardy`, 2026-10-25)

* Definitions: `E s = 1/s`, `G k s = (k^{−s} − k⁻¹) ζ(s)/s`, `F l s = (l^s − l) ζ(s)/s` (Bagchi's F_λ),
  `gfun N a θ x = 1 + ∑_{k<N} a_k ({θ_k/x} − θ_k {1/x})`, `θG k = 1/(k+2)`.
* `Bagchi.riemannHypothesis_iff_bagchi` (Theorem 2 (i) ⇔ (ii)): RH ⇔ for every η > 0 there are N, a with
  ∫⁻ |E − ∑_{k<N} a_k G_{k+2}|²(σ + it) dt ≤ η on every line σ > 1/2, i.e. E is in the closed span of {G_l : l ≥ 2}
  in H²(Ω) with ‖F‖² = sup_σ (1/2π)∫|F(σ+it)|² dt (G_1 = 0, so l ≥ 2 is Bagchi's l ≥ 1). The integral is a lower
  Lebesgue integral, so a non-integrable difference reads ∞, never a junk 0.
* `Bagchi.riemannHypothesis_iff_bagchi_F` (Theorem 2 (i) ⇔ (iii)): the same with finitely many F_λ, 0 ≤ λ ≤ 1.
* Route: `mellin_gfun` (∫₀¹ g x^{s−1} = E − ∑ a_k F_{θ_k} for Re s > 0, s ≠ 1, from Nyman's formula extended past
  Re s < 1: `integral_fract_div_mul_cpow'`), Plancherel on Re s = σ (`lintegral_line`: the line integral equals
  2π∫₀¹ |g|² x^{2σ−1}), σ → 1/2⁺ by dominated convergence (`tendsto_integral_sigma`). Then RH ⇒ (ii) is
  `Nyman.Converse.nyman_integer_of_riemannHypothesis`, (ii) ⇒ (iii) is `G_eq_F`, and (iii) ⇒ RH is
  `Nyman.riemannHypothesis_of_nyman` (θ_k = 0 terms vanish and are re-labelled θ = 1 with coefficient 0).
  Bagchi proves (iii) ⇒ (i) with invariant subspaces of H²(Ω); this proof does not.
* Sanity value: `lintegral_norm_sq_E` gives ∫ |1/(σ+it)|² dt = π/σ through the Plancherel chain; the control file
  re-derives π/σ independently from Mathlib's ∫(1+x²)⁻¹ = π.
* Statement source: B. Bagchi, Proc. Indian Acad. Sci. (Math. Sci.) 116 (2006) 137–146, arXiv:math/0607733,
  Theorem 2 and the definitions of H²(Ω), F_λ, G_l, E above it, checked against the arXiv PDF text 2026-10-25.
* Not claimed: a Hilbert-space object `H²(Ω)` in Lean (the closure is stated through the norm, on representatives
  that agree with the analytic functions off s = 1), Bagchi's Theorem 7 or the square-free refinement.
* Prior art: none found for a Lean formalization (one web search, 2026-10-25).
* Check: `lean-batch` at 93b132aa (build, `#print axioms` over 1237 names incl. 23 new, leanchecker replay of 219
  modules plus the kernel plant, every plant including `plant_bagchi.sh`): **PASS**, 32 checks, 2 controls red as
  planted, 37 self-plants caught.
* Control: `controls/plant_bagchi.sh` (9 near misses in `controls/BagchiPlant.lean` must fail at exactly their lines
  { 9 15 20 25 29 34 37 43 46 }; the true restatements and the independent π/σ check must be accepted). Shown to go
  red when a positive control is broken.


## Sekatskii's generalized Li criterion (`LiGeneral`, 2026-10-25)

* Definition: `liCoeffGen a n = ∑' ρ : StripZero, m_ρ * Re(1 − ((ρ − a)/(ρ + a − 1))ⁿ)`, the sum of real parts over the
  distinct nontrivial zeros with multiplicity (absolutely convergent, `summable_liGen`), Li's convention from `LiCriterion`.
* `LiGeneral.riemannHypothesis_iff_liCoeffGen_nonneg`: for every real a ≠ 1/2, RH ⇔ k_{n,a} ≥ 0 for every n ≥ 1;
  `riemannHypothesis_iff_liCoeffGen_pos`: the strict form; `frequently_liCoeffGen_neg`: off RH, k_{n,a} < 0 for
  infinitely many n; `liCoeffGen_one`: k_{n,1} = λ_n (Li's coefficient).
* Route: a Bombieri–Lagarias theorem for general multisets (`blSum_nonneg`, `blSum_pos`, `exists_blSum_neg`: points z_i,
  multiplicities m_i ≥ 1, ∑ m_i/|z_i|² < ∞, finitely many in each disc, |Re z_i| ≤ K), applied to the rescaled zeros
  z_ρ = (ρ + a − 1)/(2a − 1), for which 1 − 1/z_ρ = (ρ − a)/(ρ + a − 1) and Re z_ρ − 1/2 = (Re ρ − 1/2)/(2a − 1).
  `exists_blSum_neg` is `LiCriterion.exists_liCoeff_neg` with Re(1/ρ) ≤ 1/|ρ|² replaced by |Re(1/z)| ≤ K/|z|².
  ρ + a − 1 ≠ 0 uses `RealZeros.riemannZeta_ne_zero_of_mem_Ioo`.
* Statement source: S. K. Sekatskii, arXiv:1304.7895v3, Theorem 1 (read from the arXiv PDF 2026-10-25; journal version
  per the arXiv text "Ukrainian Math. J., 64, 371-383, 2014", not checked). Sekatskii pairs conjugate zeros; the sum
  of real parts is the same real number (as for λ_n, `LiSymmetric`).
* Not claimed: Sekatskii's derivative formula k_{n,a} = 1/(n−1)! dⁿ/dzⁿ[(z − a)^{n−1} log ξ(z)] at z = 1 − a
  (only a = 1 exists, `LiFormula`), complex a, or the arithmetic interpretation.
* Control: `controls/plant_li_general.sh` (8 near misses in `controls/LiGeneralPlant.lean`, incl. the excluded a = 1/2,
  must fail at exactly their lines { 8 12 15 19 23 27 31 35 }; the true restatements, k_{1,1} = λ_1 and an independent
  proof that k_{n,1/2} = 0 must be accepted).
* Prior art: none found for a Lean formalization (one web search, 2026-10-25).


## Merlini's criterion: Sekatskii–Beltraminelli–Merlini Theorems 2 and 3 at b = 1/2 (`SBMDisc`, `SBM`, 2026-10-25)

* `SBM.riemannHypothesis_iff_sbm`: for every real a > 0,
  RH ⇔ (a/π) ∫_ℝ log|ζ(1/2 + it)| / (a² + t²) dt = log|ζ(a + 1/2)(a − 1/2)/(a + 1/2)| (Theorem 2, credited in the
  paper to Merlini); `SBM.riemannHypothesis_iff_sbm_mul`: RH ⇔ (a/π) ∫ log|ζ(1/2 + it)(−1/2 + it)| / (a² + t²) dt
  = log|ζ(a + 1/2)(a − 1/2)| (Theorem 3). Both integrands are integrable unconditionally (`integrable_sbm`,
  `integrable_sbm_mul`), so neither integral is Mathlib's junk 0.
* Convention: at a = 1/2 the right sides contain a − 1/2 = 0 and use `Real.log 0 = 0`; the true value there,
  log|lim_{s→1} (s − 1)ζ(s)| = 0, is the same, so the statements hold for every a > 0 (the paper's Theorem 3 excludes
  a + b = 1). At a = 1/2 Theorem 2 is the Balazard–Saias–Yor criterion; the control derives `BSY.riemannHypothesis_iff_bsy`'s
  statement from it by `norm_num`.
* Route: c = 2a. The affine map A(s) = 1/2 + δ + c(s − 1/2) composed with `BSY.toS` maps the disc onto Re s > 1/2 + δ,
  0 ↦ 1/2 + δ + c/2, and the circle onto the line 1/2 + δ + ict. `SBMDisc` re-runs the BSY disc argument for
  G = R ∘ A ∘ toS, R(s) = (s − 1)ζ(s): Jensen at r < 1 with the term log|G(0)| (G(0) ≠ 0 unconditionally, from
  `RealZeros`), Fatou for r → 1 (`circleIntegrable_and_le_G`), and under RH the mean value identity for δ > 0
  (`circleAverage_log_norm_G`, majorant from `BSY.norm_riemannZeta₁_le` and `BSY.exists_log_norm_R_ge`). `SBM`:
  δ → 0 by dominated convergence (majorant `BSY.abs_log_norm_R_shift_le` at height ct plus the rescaled
  `BSY.integrable_bsy`), an off-line zero ρ raises the line integral strictly above 2π log|R(a + 1/2)|
  (`lt_integral_R_line`), the substitution t = 2aτ (`integral_scale`), and the average of log|−1/2 + it| is
  log(a + 1/2) (`circleAverage_log_norm_A_sub_one`, from Mathlib's `circleAverage_log_norm_sub_const₀/₁`).
* Statement source: S. K. Sekatskii, S. Beltraminelli, D. Merlini, "A few equalities involving integrals of the
  logarithm of the Riemann ς-function and equivalent to the Riemann hypothesis", arXiv:0806.1596, Theorems 2 and 3
  (read from the arXiv PDF 2026-10-25), with b = 1/2.
* Not claimed here: the paper's general b ∈ (1/2, 1) (now in `SBMGen`, next section), complex a, the arg ζ (imaginary part)
  equalities, or the explicit zero sum ∑ log|(a + σ_k − b + it_k)/(a − σ_k + b − it_k)| as an identity (only the strict
  inequality it implies).
* Control: `controls/plant_sbm.sh` (8 near misses in `controls/SBMPlant.lean` must fail at exactly their lines
  { 10 15 21 26 31 36 40 45 }; the true restatements, the a = 1/2 reduction to BSY and the BSY criterion itself must be
  accepted). Shown to go red (CONTROL BROKEN) when near miss 1 is made true.
* Prior art: none found for a Lean formalization (one web search, 2026-10-25).

## Merlini's criterion on every line: Sekatskii–Beltraminelli–Merlini Theorems 2, 3 and 4 for 1/2 ≤ b < 1 (`SBMGenBase`, `SBMGenDisc`, `SBMGen`, 2026-10-25)

* `SBMGen.ZeroFreeRight b`: every zero of ζ has Re s ≤ b. `riemannHypothesis_iff_zeroFreeRight_half`: RH ⇔
  `ZeroFreeRight (1/2)`.
* `SBMGen.zeroFreeRight_iff_sbm_mul` (Theorem 3): for a > 0 and 1/2 ≤ b < 1, `ZeroFreeRight b` ⇔
  (a/π) ∫ log|ζ(b + it)(b − 1 + it)| / (a² + t²) dt = log|ζ(a + b)(a + b − 1)|.
* `SBMGen.zeroFreeRight_iff_sbm` (Theorem 2): the same with integrand log|ζ(b + it)| / (a² + t²) and right side
  log|ζ(a + b)(a + b − 1)/(a − b + 1)|, under a + b ≠ 1. That hypothesis is needed in Lean: at a + b = 1 the right side
  is `Real.log 0 = 0` while the true value is log|lim (s − 1)ζ(s)| − log(2 − 2b) = −log(2 − 2b) ≠ 0 for b > 1/2. (The
  paper excludes a + b = 1 in Theorem 3; in Lean Theorem 3 needs no exclusion, since both sides there read 0 correctly.)
* `SBMGen.zeroFreeRight_iff_sbm_four` (Theorem 4): for 0 ≤ α < 1/2, `ZeroFreeRight (1/2 + α)` ⇔
  ∫ log|ζ(1/2 + α + it)(−1/2 + α + it)| / ((1/2 − α)² + t²) dt = 0 (Theorem 3 at a = 1 − b).
* `SBMGen.riemannHypothesis_iff_sbm_mul_b`: b = 1/2 gives back `SBM.riemannHypothesis_iff_sbm_mul`.
* Route: δ = b − 1/2 moves `SBM`'s disc argument to the line b. The unconditional half (Jensen + Fatou,
  `lt_integral_R_line`) carries over verbatim. Under `ZeroFreeRight b`, `SBMGenBase` replaces the RH-only lower
  bound `BSY.exists_log_norm_R_ge` by: Re ξ′/ξ ≥ 0 right of b (zeta23 `re_logDeriv_xi_eq_tsum`), a termwise
  comparison of the zero sum with the line Re s = 2 (`ratio_le`, factor 8/δ²), PNT+'s bound for ζ′/ζ on Re s = 2,
  Stirling for the Γ term, and integration of Re ζ′/ζ from σ to 2 (`log_norm_zeta_ge`, `exists_log_norm_R_ge`).
  `SBMGenDisc` re-runs the exact circle identity; `SBMGen` re-runs dominated convergence on the line b.
* Statement source: arXiv:0806.1596, Theorems 2, 3 and 4 (read from the arXiv PDF 2026-10-25).
* Not claimed: complex a, the arg ζ equalities, b ≥ 1 (true but not stated: `ZeroFreeRight 1` is Mathlib's
  zero-free half-plane), the explicit zero sum as an identity.
* Control: `controls/plant_sbm_gen.sh` (9 near misses in `controls/SBMGenPlant.lean` must fail at exactly lines
  { 13 18 23 29 34 40 43 48 53 }: b = 1/4, Theorem 2 without a + b ≠ 1, denominator a + b + 1, factor a/(2π),
  Theorem 4 at α = 1/2, the (a + b − 1) factor dropped, `ZeroFreeRight (3/4)` as RH, the line identity without the
  hypothesis, the strict inequality reversed; the true restatements, an independent `ZeroFreeRight 1` from
  `riemannZeta_ne_zero_of_one_lt_re`, and the b = 1/2 reduction to `SBM` must be accepted). Shown to go red
  (CONTROL BROKEN) when near miss 7 is made true.
* Prior art: none found for a Lean formalization of the general-b statements.

## Sondow–Dumitrescu in full: |ξ| along horizontal lines (`XiMonotoneFull`, 2026-10-25)

Sondow–Dumitrescu, Period. Math. Hungar. 60 (2010), arXiv:1005.1104 (statements read 2026-10-25); unconditional
half-planes as in Matiyasevich–Saidak–Zvengrowski Corollary 2.5 (arXiv:1205.2773). `XiMonotone` already had RH ⟺
strict increase on σ > 1/2. New, namespace `LeanClassics.SondowDumitrescu`, three standard axioms:

* `strictMonoOn_norm_xi_Ici` / `strictAntiOn_norm_xi_Iic` (Theorem 1): every zero has β ≤ σ₀ (resp. β ≥ σ₀) ⇒ for
  every t, |ξ(σ + it)| strictly increasing on σ ≥ σ₀ (resp. decreasing on σ ≤ σ₀).
* `strictMonoOn_norm_xi_one`, `strictAntiOn_norm_xi_zero`: unconditionally, on σ ≥ 1 and σ ≤ 0, every t.
* `riemannHypothesis_iff_strictAntiOn_norm_xi` (Corollary 1 (ii)): RH ⟺ ∀ t, strictly decreasing on σ < 1/2; and the
  closed forms `riemannHypothesis_iff_strictAntiOn_norm_xi_Iic` (σ ≤ 1/2), `_strictMonoOn_norm_xi_Ici` (σ ≥ 1/2).

Route: zeta23's Re ξ'/ξ(s) = ∑ m_ρ (σ − β)/|s − ρ|² is strictly signed once σ is on one side of every β (a zero
exists, `exists_isNontrivialZero`); `strictMonoOn_of_deriv_pos` on the closed half-line. Converses through
|ξ(σ + it)| = |ξ(1 − σ + it)| (`norm_xi_reflect`) and `rh_of_monotoneOn_norm_xi`. Control
`controls/plant_xi_monotone_full.sh`: 6 near misses (σ ≥ 9/10, σ ≤ 1/10, "increasing" on σ < 1/2, Theorem 1 with
zeros on the wrong side, reflection about 0, closed criterion at σ ≤ 1/4) must fail at exactly lines
{8 11 15 19 22 26}; the true statements after them must be accepted.

## Explicit-constant M(x), rungs 1–2: named ζ growth and 1/ζ constants (`MertensExplicitK`, 2026-11-09)

`RHLindelof.norm_zeta_le_lin` states `∃ K, 1 ≤ K ∧ …`
with K from PNT+'s unnamed `ZetaUpperBnd`, and `MertensB.inv_bound_at_b` takes K as a hypothesis and carries
Z(5/4) = ζ(5/4). Both are made explicit here; nothing in `RHLindelof` or `MertensB` changes. Namespace
`LeanClassics.MertensExplicitK`, three standard axioms:

* `norm_zeta_le_strip`: 1/2 ≤ Re s ≤ 2, |Im s| ≥ 2 ⇒ |ζ(s)| ≤ 2 + 4|Im s| (PNT+'s Euler–Maclaurin, N = 1; the
  proof of `Lindelof.norm_zeta_le_right`, which stops at Re s ≤ 1).
* `norm_zeta_le_five`: Re s ≥ 1/2, |Im s| ≥ 4 ⇒ |ζ(s)| ≤ 5|Im s|. `norm_zeta_le_lin_five` is
  `norm_zeta_le_lin` with the witness K = 5.
* `Z_five_quarters_le`: Z(5/4) = ζ(5/4) ≤ 13/2 (Euler–Maclaurin at s = 5/4: 1 + 4 + 1/2 + 1).
* `inv_bound_explicit`: ZeroFreeRight b, 1/2 ≤ b < 1, 0 < δ ≤ (1 − b)/4, t ≥ 6, 0 ≤ r ≤ 2 − b − 2δ ⇒
  |ζ(2 − r + it)|⁻¹ ≤ 3 exp(4 log(45/2) + (4 log(45/2))^{1−θ} (6 log(30t)/δ)^θ), θ = `thetaB b δ`.

Control `controls/plant_mertens_explicit_k.sh`: 7 near misses (K = 4, Z(5/4) ≤ 6, no Re s ≥ 1/2, strip to Re s ≤ 3,
45/2 → 44/2, log 30t → log 29t, r up to 2 − b − δ) must fail at exactly lines {7 10 12 15 21 27 33}, the retyped
true statements after them must be accepted, and a no-`∃` shape check over the new statements must flag exactly the
planted ∃-form original `norm_zeta_le_lin`.

## Explicit-constant M(x), rungs 3–5: |M(n)| ≤ Cmertens(b, ε) n^{b+ε} (`MertensExplicitG`, `MertensExplicitSmooth`, `MertensExplicit`, 2026-11-10)

`MertensB.mertens_bound_of_zeroFreeRight` (O-form) with every constant named. Three standard axioms.

* `MertensExplicit.mertens_explicit`: ZeroFreeRight b, 1/2 ≤ b < 1, 0 < ε ≤ 1 − b, n ≥ 1 ⇒
  |∑_{k ≤ n} μ(k)| ≤ `Cmertens b ε` · n^{b+ε}; `mertens_explicit_all` (every ε > 0, constant at min ε (1 − b));
  instances `_oai` (7/8), `_liu` (`QuasiRH.bLiu`), `_rh` (1/2, regression).
* `Cmertens b ε = Kphi b (ε/8) (ε/4) (7/4) 13440 / (π ε/4) + 3 log 2 + 1`, `Kphi = CG · (3A)^{1−2η}(6A′)^{2η} · 4^{1+2η}`,
  `CG = max(21 exp(6 log 900/δ), 90 exp(4 log(45/2) + Pyoung))`, `Pyoung = ((4 log(45/2))^{1−θ}(6/δ)^θ η^{−θ})^{1/(1−θ)}`,
  θ = `thetaB b δ`.
* What replaced each hidden constant: the cutoff T of `inv_zeta_strip_b` → Young's inequality (`young_aux`,
  `inv_zeta_high`); the compactness bound of `G_bound_b` → Borel–Carathéodory for ζ₁ = (s − 1)ζ at |t| ≤ 6 with
  |ζ₁| ≤ 300 (`norm_zeta1_le_box`, `inv_zeta1_low`, `G_low`); the Mellin constants → C₀ = 3A, C₂ = 6A′
  (`mellin_smooth_le`); ∫(1 + |t|)^{−(1+η)} = 2/η; the bump from `SmoothExistence` → ν = ν₀/I₀,
  ν₀(x) = s(4x − 2)s(8 − 4x), I₀ ≥ 4/7, |ν| ≤ 7/4, |ν′| ≤ 13440 (`RampExplicit`); `unsmooth`'s c → 3 log 2.
* **Size** (`scripts/mertens_explicit_size.py`, mpmath interval arithmetic, 200 bits; the formula there is retyped
  from the Lean definitions, checked by a direct evaluation and planted changes, not by Lean):

```
b | eps | log10(log Cmertens) interval
7/8 | 1/8 | [226.767639252, 226.767639252]
7/8 | 1/100 | [4566.67918461, 4566.67918461]
bLiu | 125042980579901053/1000000000000000000 | [226.689239603, 226.689239603]
1/2 (RH) | 1/2 | [66.7582649923, 66.7582649923]
1/2 (RH) | 1/100 | [8261.67343083, 8261.67343083]
```

  So Cmertens(7/8, 1/8) ≈ exp(5.9·10^226). The constant is doubly exponential (θ → 1 as δ → 0 makes
  1/(1 − θ) large), and the bound is weaker than the trivial |M(n)| ≤ n for every n anyone can write down. It is a
  formal named constant, not a numerically useful one.
* Control `controls/plant_mertens_explicit.sh`: 10 near misses fail at exactly lines {11 15 20 22 26 29 34 38 43 47},
  none by timeout; the retyped true statements after them are accepted; a no-`∃` shape check over 22 statements and
  8 constant bodies flags exactly the planted ∃-form originals `G_bound_b`, `smoothed_bound_b`, `unsmooth` (an ∃
  planted into `I0`'s body turns it CONTROL BROKEN); and the size script's self-test passes.

## Squarefree count under a zero-free half-plane: error O(N^{1/(3−b)+ε}), unconditionally O(N^{8/17+ε}) (`SquarefreeHalfPlane`, 2026-11-10)

`LeanClassics.SquarefreeHalfPlane`, three standard axioms:

| theorem | statement |
|---|---|
| `card_squarefree_sub_le_of_mert` | `|M(n)| ≤ C n^a` ∀n (0 < a ≤ 1) ⇒ `|Q(N) − 6N/π²| ≤ (1 + 24C) N^{1/(3−a)}`, N ≥ 1 |
| `card_squarefree_sub_le_of_zeroFreeRight` | `ZeroFreeRight b`, 1/2 ≤ b < 1 ⇒ ∀ε>0 ∃C ∀N≥1, `|Q(N) − 6N/π²| ≤ C N^{1/(3−b)+ε}` |
| `card_squarefree_sub_le_of_oai` | `OAIQuasiRH` ⇒ the same with exponent `8/17 + ε` |
| `card_squarefree_sub_le_of_liu` | `LiuHalfPlane` ⇒ the same with exponent `1/(3 − bLiu) + ε` (≈ 0.470579) |
| `exponent_seven_eighths`, `exponent_half` | `1/(3 − 7/8) = 8/17`; control `1/(3 − 1/2) = 2/5` (`SquarefreeRH`'s exponent) |

`Q(N) = #{1 ≤ n ≤ N : n squarefree}`. Proof: `SquarefreeRH`'s split at `y = ⌊N^{1/(3−a)}⌋` with its lemmas
`abs_sum_Ioc_le`, `abs_tail_le` (already stated for any Mertens exponent) and `MertensB.mertens_bound_of_zeroFreeRight`;
`N · y^{a−2} ≍ N^{1/(3−a)}` exactly. The implication is the classical Axer-type argument; the half-plane is what is new.
With `OAIQuasiRH` discharged, this is an unconditional exponent below 1/2 (Erdős problem 969; best
unconditional in print is 1/2 with a sub-power saving, Walfisz). Incumbent table and novelty check:
`problems/squarefree_halfplane/INCUMBENTS.md`. Control: `controls/plant_squarefree_halfplane.sh` (six near misses,
error lines {9 14 19 24 26 31}, positive controls accepted).

## Connes' matrix QW as the Weil form (`ConnesQW`, 2026-11-16)

`LeanClassics.ConnesQW.QW L N` is Connes–Consani–Moscovici's truncated Weil matrix `QW_λ^N` (arXiv:2511.22755, `L = 2 log λ`):
the Gram matrix, entry `(n, m) = weilDistribution (U_m ⋆ Ũ_n)`, of CCM's trigonometric basis
`U_n(y) = L^{-1/2} e^{2πin(y + L/2)/L}` on `[−L/2, L/2]` (additive variable `y = log u`; the phase `(−1)^n` is CCM's), with
`weilDistribution` the same arithmetic side of the explicit formula that `Weil.riemannHypothesis_iff_weil_nonneg` uses.

| Lean name (namespace `LeanClassics.ConnesQW`) | statement |
|---|---|
| `W_self_nonneg` | RH ⇒ `0 ≤ Z.W f f` for EVERY `f : ℝ → ℂ` (no regularity) |
| `star_dotProduct_QW_mulVec` | `TrigWindowEF L` ⇒ `star x ⬝ᵥ (QW L N *ᵥ x) = Z.W F F`, `F = Σ x_m U_m` |
| `QW_isHermitian` | `TrigWindowEF L` ⇒ `QW L N` Hermitian |
| `QW_posSemidef_of_RH` | **RH + `TrigWindowEF L` ⇒ `(QW L N).PosSemidef`**, every `L`, `N` |

Hypothesis of `QW_posSemidef_of_RH` (named `Prop`): `TrigWindowEF L` = Weil's explicit formula, with a summable zero side,
for the test functions `U_m ⋆ Ũ_n` (Lipschitz, not C²). **Removed by `ConnesQWLimit.QW_posSemidef_of_RH'`: RH ⇒
`(QW L N).PosSemidef` for every `L > 0`, `N`, with no other hypothesis**. Route: mollify the basis (`trigJ L j n = ϕ_j ⋆ U_n`, C^∞_c), so zeta23's explicit formula makes the mollified
Gram matrices `QWJ L N j` PSD under RH; every entry converges to `QW L N` (`tendsto_weilForm_trigJ`: `h(±i/2)` via
`ĥ_{f⋆g̃} = ĥ_f conj ĥ_g` for the discontinuous basis, the finite prime sum and the archimedean integral by dominated
convergence with `|Û_n(r)| ≤ B/(1+|r|)`, `|ϕ̂_j| ≤ 1`, `VonKoch.gammaBracket_bound`); PSD is closed. The explicit formula
for `U_m ⋆ Ũ_n` itself (`TrigWindowEF`) is still not proved and is no longer needed. Plant
`controls/plant_connes_qw_limit.sh` (7 near misses).
Not done: identifying `QW L N` with CvS's form (11) in `problems/connes_cvs`.

Numerical sanity control (float, not a certificate): `problems/connes_approximants/qw_literature_check.py` evaluates
exactly this definition (archimedean term on the frequency side) and compares it, keyed by `(n, m)`, with the certified W1
entries (CCM's time-side Ψ#): x = 13, N = 2, 25 of 25 entries agree to 1.84e-25 absolute; plants arch_sign, no_primes,
half, transpose_shift, no_phase are all caught (`qw_check/`). Planted Lean control: `controls/plant_connes_qw.sh`
(7 near misses must fail exactly at their `expect-error` lines; the retyped true statements must be accepted).

### The N-limit of the bottom of the spectrum (`ConnesQWNLimit`, 2026-11-16)

`eps L N = ⨅ {x | star x ⬝ᵥ x = 1}, Re (star x ⬝ᵥ (QW L N *ᵥ x))` (Rayleigh form of the bottom eigenvalue; defined for
any matrix, and a real infimum: `bddBelow_rayleigh`, bound `−Σ‖QW_{nm}‖`; `eps_zero`: `eps L 0 = Re QW(U_0, U_0)`).

| Lean name (namespace `LeanClassics.ConnesQW`) | statement |
|---|---|
| `rayleigh_pad` | zero-padding `Idx N → Idx M` (`N ≤ M`) preserves the quadratic form (entries at padded indices are equal by `rfl`) |
| `eps_antitone` | **`N ↦ eps L N` antitone, unconditionally** (Galerkin monotonicity) |
| `eps_nonneg_of_RH` | **RH, `0 < L` ⇒ `0 ≤ eps L N`** for every `N` (from `QW_posSemidef_of_RH'`) |
| `tendsto_eps_of_RH` | **RH, `0 < L` ⇒ `eps L N → ⨅ N, eps L N`** as `N → ∞` |
| `iInf_eps_nonneg_of_RH` | RH, `0 < L` ⇒ the limit is `≥ 0` |

Not claimed: the value of the limit (expected `0` with a prolate ground state; open), or
`eps L N > 0`. Plant `controls/plant_connes_qw_nlimit.sh` (8 near misses: no RH, reversed monotonicity, strict positivity,
`0 ≤ L`, limit `= 0`, limit without RH, padding doubling the norm, `Im` for `Re` at `N = 0`).

## formal-conjectures' Beurling-Nyman and Weil criteria, verbatim (`FCNyman`, `FCWeil`, 2026-11-26)

google-deepmind/formal-conjectures `FormalConjectures/Paper/RiemannHypothesisEquivalents.lean` (main 9097e2f9, pinned
copy `fc_pin/RiemannHypothesisEquivalents@9097e2f9.lean`) leaves two statements as `sorry`. Both are proved here, the
statements and definitions copied verbatim (only the `@[category]` attribute lines dropped), standard axioms only:

| Lean name | statement |
|---|---|
| `LeanClassics.FCRH.RiemannHypothesis.beurling_nyman_criterion` | FC's statement: RH ↔ `Dense` FC's set of `fractScalarInvSumL2 n c θ`, `θ ν ∈ Ioc 0 1`, `Σ c ν θ ν = 0` |
| `LeanClassics.FCRH.RiemannHypothesis.weil_positivity_criterion` | FC's statement: RH ↔ ∀ smooth `g : C_c(ℝ, ℝ)`, `IsTestFunction g →` `weilArchimedean (g ⋆ g(−·)) + Σ' p, weilNonArchimedean p (g ⋆ g(−·)) ≤ 0` |
| `LeanClassics.FCWeilArch.gammaTerm_eq_neg_archC` | the Gamma term of zeta23's explicit formula is `−weilArchimedean` (complex form), `k ∈ C²_c` |
| `LeanClassics.FCWeilBridge.primeSum_eq` | `Σ_n Λ(n) n^{−1/2}(G(log n) + G(−log n)) = Σ' p, weilNonArchimedean p G`, compact support |
| `LeanClassics.FCWeilProof.riemannHypothesis_of_weil_nonneg_test` | Weil positivity on test functions (`h(±i/2) = 0`) ⇒ RH |

* Nyman: from `Nyman.Converse` / `Nyman.riemannHypothesis_of_nyman`, with Beurling's dilation and a Dynkin argument for
  FC's real span with the constraint `Σ cθ = 0`.
* Weil: `weilDistribution k = h(i/2) + h(−i/2) − primeC k − archC k` (`FCWeilBridge.weilDistribution_eq`); test
  functions kill the pole terms. FC ⇒ RH: a complex `f = a + ib` has `Re W(f⋆f̃) = W(a⋆ã) + W(b⋆b̃)` (cross term real),
  and the converse of `WeilConverse` is rerun with `φ = τ₋₁φ₀ + τ₁φ₀ − 2cosh(1/2)φ₀` (transform
  `(2cos z − 2cosh(1/2))h_{φ₀}`, zero at `±i/2`, nonzero at every `γ_ρ` since `|Im γ_ρ| < 1/2`).
* Verbatim check: `python3 -I scripts/fc_verbatim_check.py` (exit 0 = PASS; `--fc PATH` for a fresh FC main);
  `--selftest` plants a mutation in every block, a dropped block, a corrupted pin and a truncated statement (10 of 10 red).
* Control: `controls/plant_fc_criteria.sh` (7 near misses in `controls/FCCriteriaPlant.lean` must fail at exactly their
  lines { 13 17 22 27 31 35 40 }; the true restatements must be accepted).
* Not claimed: fidelity of FC's statements to Connes [Co26]; FC builds on Lean 4.33.1 Mathlib, this on 4.35 (same text).
* Check: `lean-batch` owed (see the PR).

## formal-conjectures' Li criterion, verbatim (`FCLi`, 2026-11-26)

Same FC file and pin. `li_criterion : RiemannHypothesis ↔ ∀ n > 0, 0 < lambda n` is proved for FC's exact text, with
FC's `nontrivialPosZeros` and `lambda` copied verbatim into `FCRHDefs` (block `li_defs`). Standard axioms only.

| Lean name | statement |
|---|---|
| `LeanClassics.FCRH.RiemannHypothesis.li_criterion` | FC's statement, both directions |
| `LeanClassics.FCRH.RiemannHypothesis.lambda_pos_of_RH` | RH ⇒ `0 < lambda n` for `n ≥ 1` |
| `LeanClassics.FCRH.RiemannHypothesis.exists_lambda_neg` | ¬RH ⇒ `lambda n < 0` for arbitrarily large `n` |

* FC's `lambda` sums over the zeros with `Im ρ > 0`, each once (no multiplicity), weight 2; ours (`Li.liCoeff`) sums
  over all strip zeros with multiplicity. Both are instances of Bombieri–Lagarias for a general family
  (`LiGeneral.blSum_pos`, `LiGeneral.exists_blSum_neg`, any weights `≥ 1`): `lambda n = blSum (fun _ => 2) (·.1) n` by
  `rfl`; summability and finite discs transfer through the injection into `StripZero`; a zero with `Im ρ < 0` is
  replaced by its conjugate and there are no real zeros in `(0, 1)`.
* Incumbent: senamakel/li-criterion-rh proves the RH ⇒ positivity direction for FC's text and states the converse is not
  formalised there. The converse for FC's `lambda` is new here.
* Not proved: `li_criterion_rhs` (no hypothesis) is RH itself; only via grh-lean (RESTS_ON_GRH).
* Verbatim check: the same script (now also `opens_li`, `li_criterion`, and the Robin block in
  `../fc_robin_lagarias`; `--selftest` 15 of 15 red).
* Control: `controls/plant_fc_li.sh` (6 near misses in `controls/FCLiPlant.lean` must fail at exactly lines
  { 7 9 11 13 16 18 }; the retyped true statement and its halves are accepted). RED AS PLANTED.
