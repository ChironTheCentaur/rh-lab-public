import DbnConverse
-- Control for DobnerConv/Series/Saddle/Main: the lines marked FAIL must each fail; nothing else may.
open Complex Filter Topology DbnConverse.Dobner DeBruijnNewman
open scoped Real

-- 1. the Gaussian-average formula claimed for t > 0 (it needs t < 0)
example {t : ℝ} (ht : 0 < t) (z : ℂ) : H t z = ((Real.sqrt (4 * π * (-t)) : ℝ) : ℂ)⁻¹ * ∫ x : ℝ, Complex.exp (-(1 / (4 * (-t)) : ℂ) * x ^ 2) * H 0 (z + x) := H_eq_gaussian_average ht z -- FAIL
-- 2. the Gaussian-average formula with the normalisation (πc)^{-1/2} in place of (4πc)^{-1/2}
example {t : ℝ} (ht : t < 0) (z : ℂ) : H t z = ((Real.sqrt (π * (-t)) : ℝ) : ℂ)⁻¹ * ∫ x : ℝ, Complex.exp (-(1 / (4 * (-t)) : ℂ) * x ^ 2) * H 0 (z + x) := H_eq_gaussian_average ht z -- FAIL
-- 3. the Dirichlet-series expansion claimed on Re w ≥ 1 (it needs Re w ≥ 2)
example {t : ℝ} (ht : t < 0) {w : ℂ} (hw : 1 ≤ w.re) : xiT t w = ((Real.sqrt (π * (-t)) : ℝ) : ℂ)⁻¹ * ∑' n : ℕ, cexp (-(Lg n * w) - (-t) * Lg n ^ 2 / 4) * ∫ v : ℝ, gK (-t) (w + (-t) * Lg n / 2) (w + v * I) := xiT_eq_tsum ht hw -- FAIL
-- 4. the line shift claimed from Re z = 0 (γ has poles on the negative real axis)
example {c : ℝ} (hc : 0 < c) (W : ℂ) {σ₂ : ℝ} (h₂ : 0 ≤ σ₂) : ∫ v : ℝ, gK c W ((0 : ℝ) + v * I) = ∫ v : ℝ, gK c W (σ₂ + v * I) := integral_gK_shift hc W (le_refl 0) h₂ -- FAIL
-- 5. the saddle-point limit claimed to be 1 instead of √(πc)
example {c : ℝ} (hc : 0 < c) (a b : ℝ) {h : ℝ} (hh : 0 ≤ h) : Tendsto (fun s => ∫ v : ℝ, Rat c (4 + |a| + |b|) s h v) (stripTop a b) (𝓝 1) := tendsto_integral_Rat hc a b hh -- FAIL
-- 6. the saddle-point limit claimed for a negative shift h
example {c : ℝ} (hc : 0 < c) (a b : ℝ) : Tendsto (fun s => ∫ v : ℝ, Rat c (4 + |a| + |b|) s (-1) v) (stripTop a b) (𝓝 ((Real.sqrt (π * c) : ℝ) : ℂ)) := tendsto_integral_Rat hc a b (by norm_num) -- FAIL
-- 7. the main approximation theorem claimed for c = 0 (t = 0)
example (a b : ℝ) : ∀ ε > 0, ∃ Y : ℝ, ∀ s : ℂ, a ≤ s.re → s.re ≤ b → Y ≤ s.im → ‖xiT (-0) (JJ 0 s) / gamT 0 s - zetaT (-0) s‖ < ε := xiT_div_gamT_sub_zetaT (le_refl 0) a b -- FAIL
-- 8. a non-real zero of H_t claimed for t > 0 (false for t ≥ 1/2, where every zero is real)
example {t : ℝ} (ht : 0 < t) : ∃ z : ℂ, H t z = 0 ∧ z.im ≠ 0 := exists_nonreal_zero_H ht -- FAIL
-- 9. Λ > 0 strictly in place of Λ ≥ 0
example : 0 < deBruijnNewmanConstant := newmanConjecture -- FAIL
-- 10. the Gaussian bound for Γ with q = 0 (Γ is not bounded)
example : ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 1 ≤ x → Real.Gamma x ≤ C * Real.exp (0 * x ^ 2) := exists_Gamma_le_exp_sq (le_refl 0) -- FAIL
-- 11. the lower bound for |γ| claimed without the height condition
example (a b : ℝ) : ∃ A : ℝ, 0 < A ∧ ∀ s : ℂ, a ≤ s.re → s.re ≤ b → Real.exp (-(A * (1 + s.im))) ≤ ‖gam s‖ := exists_norm_gam_ge a b -- FAIL
-- 12. Re J(s) ≥ T claimed without the height condition
example {c : ℝ} (hc : 0 < c) (a T : ℝ) : ∀ s : ℂ, a ≤ s.re → T ≤ (JJ c s).re := (exists_le_re_JJ hc a T).2 -- FAIL

-- Positive controls: the true statements, retyped, are accepted.
example : DbnConverse.RodgersTao.NewmanConjecture := newmanConjecture
example : 0 ≤ deBruijnNewmanConstant := newmanConjecture
example : ∃ z : ℂ, H (-1) z = 0 ∧ z.im ≠ 0 := exists_nonreal_zero_H (by norm_num)
example (s : ℂ) : xiT 0 s = xi s := xiT_zero s
example {t : ℝ} (ht : t < 0) (s : ℂ) : xiT t s = ((Real.sqrt (π * (-t)) : ℝ) : ℂ)⁻¹ * ∫ v : ℝ, Complex.exp (-(1 / (-t) : ℂ) * v ^ 2) * xi (s + I * v) := xiT_eq_gaussian_average ht s
example {c : ℝ} (hc : 0 < c) (a b : ℝ) {h : ℝ} (hh : 0 ≤ h) : Tendsto (fun s => ∫ v : ℝ, Rat c (4 + |a| + |b|) s h v) (stripTop a b) (𝓝 ((Real.sqrt (π * c) : ℝ) : ℂ)) := tendsto_integral_Rat hc a b hh
