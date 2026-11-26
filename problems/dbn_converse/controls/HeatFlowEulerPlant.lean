import DbnConverse
-- Control for HeatFlowEuler: the lines marked FAIL must each fail; nothing else may.
open DbnConverse.HeatFlow.TwoDensity Filter Topology LSeries

-- 1. 1/zeta bound without 1 < sigma
example {s : ℂ} {σ : ℝ} (hσ : σ ≤ s.re) : ‖(riemannZeta s)⁻¹‖ ≤ Zs σ := by refine norm_inv_zeta_le ?_ hσ -- FAIL
-- 2. 1/zeta bound at sigma ABOVE Re s
example {s : ℂ} {σ : ℝ} (h1 : 1 < σ) (hσ : s.re ≤ σ) : ‖(riemannZeta s)⁻¹‖ ≤ Zs σ := norm_inv_zeta_le h1 hσ -- FAIL
-- 3. zeta'/zeta bounded by Z instead of psi
example {s : ℂ} {σ : ℝ} (h1 : 1 < σ) (hσ : σ ≤ s.re) : ‖logDeriv riemannZeta s‖ ≤ Zs σ := norm_logDeriv_zeta_le h1 hσ -- FAIL
-- 4. monotonicity reversed
example {f : ℕ → ℂ} {σ σ' : ℝ} (hσ : σ ≤ σ') (hf : LSeriesSummable f σ) : ∑' n, ‖term f σ n‖ ≤ ∑' n, ‖term f σ' n‖ := tsum_norm_term_anti hσ hf -- FAIL
-- 5. iota' with the wrong sign
example {s g : ℂ → ℂ} {z₀ : ℂ} (hs : ∀ᶠ z in 𝓝 z₀, DifferentiableAt ℂ s z) (hg : ∀ᶠ w in 𝓝 (s z₀), DifferentiableAt ℂ g w) (hg0 : g (s z₀) ≠ 0) : deriv (fun w => (g (s w))⁻¹) z₀ = (deriv s z₀ * logDeriv g (s z₀)) * (g (s z₀))⁻¹ := (iota_derivs hs hg hg0).1 -- FAIL
-- 6. product rule without the factor 2
example {f h : ℂ → ℂ} {z₀ : ℂ} (hf : ∀ᶠ z in 𝓝 z₀, DifferentiableAt ℂ f z) (hh : ∀ᶠ z in 𝓝 z₀, DifferentiableAt ℂ h z) : deriv (deriv fun z => f z * h z) z₀ = deriv (deriv f) z₀ * h z₀ + deriv f z₀ * deriv h z₀ + f z₀ * deriv (deriv h) z₀ := (deriv2_mul hf hh).2 -- FAIL
-- 7. iota'' bound without the psi^2 term
example {s1 s2 r r' i0 : ℂ} {Z c1 c2 κ ψ ψ2 : ℝ} (hi0 : ‖i0‖ ≤ Z) (hs1 : ‖s1‖ ≤ c1) (hs1sq : ‖s1‖ ^ 2 ≤ c2) (hs2 : ‖s2‖ ≤ κ) (hr : ‖r‖ ≤ ψ) (hr' : ‖r'‖ ≤ ψ2) : ‖(-(s2 * r + s1 ^ 2 * r') + (s1 * r) ^ 2) * i0‖ ≤ Z * (κ * ψ + c2 * ψ2) := (iota_bounds hi0 hs1 hs1sq hs2 hr hr').2 -- FAIL
-- 8. eps' bound without the c1 psi e0 term
example {T s g : ℂ → ℂ} {z₀ : ℂ} (hT : ∀ᶠ z in 𝓝 z₀, DifferentiableAt ℂ T z) (hs : ∀ᶠ z in 𝓝 z₀, DifferentiableAt ℂ s z) (hg : ∀ᶠ w in 𝓝 (s z₀), DifferentiableAt ℂ g w) (hg0 : g (s z₀) ≠ 0) {e0 e1 e2 Z c1 c2 κ ψ ψ2 : ℝ} (hT0 : ‖T z₀‖ ≤ e0) (hT1 : ‖deriv T z₀‖ ≤ e1) (hT2 : ‖deriv (deriv T) z₀‖ ≤ e2) (hi0 : ‖(g (s z₀))⁻¹‖ ≤ Z) (hs1 : ‖deriv s z₀‖ ≤ c1) (hs1sq : ‖deriv s z₀‖ ^ 2 ≤ c2) (hs2 : ‖deriv (deriv s) z₀‖ ≤ κ) (hr : ‖logDeriv g (s z₀)‖ ≤ ψ) (hr' : ‖deriv (logDeriv g) (s z₀)‖ ≤ ψ2) : ‖deriv (fun z => T z * (g (s z))⁻¹) z₀‖ ≤ Z * e1 := (eps_bounds hT hs hg hg0 hT0 hT1 hT2 hi0 hs1 hs1sq hs2 hr hr').2.1 -- FAIL
-- passing controls
example {s : ℂ} {σ : ℝ} (h1 : 1 < σ) (hσ : σ ≤ s.re) : ‖deriv (logDeriv riemannZeta) s‖ ≤ psi2S σ := norm_deriv_logDeriv_zeta_le h1 hσ
example {T s g : ℂ → ℂ} {z₀ : ℂ} (hT : ∀ᶠ z in 𝓝 z₀, DifferentiableAt ℂ T z) (hs : ∀ᶠ z in 𝓝 z₀, DifferentiableAt ℂ s z) (hg : ∀ᶠ w in 𝓝 (s z₀), DifferentiableAt ℂ g w) (hg0 : g (s z₀) ≠ 0) {e0 e1 e2 Z c1 c2 κ ψ ψ2 : ℝ} (hT0 : ‖T z₀‖ ≤ e0) (hT1 : ‖deriv T z₀‖ ≤ e1) (hT2 : ‖deriv (deriv T) z₀‖ ≤ e2) (hi0 : ‖(g (s z₀))⁻¹‖ ≤ Z) (hs1 : ‖deriv s z₀‖ ≤ c1) (hs1sq : ‖deriv s z₀‖ ^ 2 ≤ c2) (hs2 : ‖deriv (deriv s) z₀‖ ≤ κ) (hr : ‖logDeriv g (s z₀)‖ ≤ ψ) (hr' : ‖deriv (logDeriv g) (s z₀)‖ ≤ ψ2) : ‖deriv (fun z => T z * (g (s z))⁻¹) z₀‖ ≤ Z * (e1 + c1 * ψ * e0) := (eps_bounds hT hs hg hg0 hT0 hT1 hT2 hi0 hs1 hs1sq hs2 hr hr').2.1
