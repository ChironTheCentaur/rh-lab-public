import DbnConverse
-- Control for HeatFlowTwoDensity: the lines marked FAIL must each fail; nothing else may.
open DbnConverse.HeatFlow.TwoDensity Filter Topology

-- 1. C* with +c1 psi (sign of the zeta term flipped)
example {a s1 r e0 e1 : ℂ} {A c1 ψ ε0 ε1 : ℝ} (ha : A ≤ -a.im) (hs1 : ‖s1‖ ≤ c1) (hr : ‖r‖ ≤ ψ) (he0 : ‖e0‖ ≤ ε0) (hε0 : ε0 < 1) (he1 : ‖e1‖ ≤ ε1) : A + c1 * ψ - ε1 / (1 - ε0) ≤ -(a + s1 * r + e1 / (1 + e0)).im := neg_im_ge ha hs1 hr he0 hε0 he1 -- FAIL
-- 2. C* with ε1/(1+ε0) (denominator too generous)
example {a s1 r e0 e1 : ℂ} {A c1 ψ ε0 ε1 : ℝ} (ha : A ≤ -a.im) (hs1 : ‖s1‖ ≤ c1) (hr : ‖r‖ ≤ ψ) (he0 : ‖e0‖ ≤ ε0) (hε0 : ε0 < 1) (he1 : ‖e1‖ ≤ ε1) : A - c1 * ψ - ε1 / (1 + ε0) ≤ -(a + s1 * r + e1 / (1 + e0)).im := neg_im_ge ha hs1 hr he0 hε0 he1 -- FAIL
-- 3. G* without the squared term
example {a' s1 s2 r r' e0 e1 e2 : ℂ} {c2 ψ ψ2 ε0 ε1 ε2 κ : ℝ} (hκ : ‖a'‖ + ‖s2‖ * ψ ≤ κ) (hs1 : ‖s1‖ ^ 2 ≤ c2) (hr : ‖r‖ ≤ ψ) (hr' : ‖r'‖ ≤ ψ2) (he0 : ‖e0‖ ≤ ε0) (hε0 : ε0 < 1) (he1 : ‖e1‖ ≤ ε1) (he2 : ‖e2‖ ≤ ε2) : -(a' + s2 * r + s1 ^ 2 * r' + e2 / (1 + e0) - (e1 / (1 + e0)) ^ 2).re ≤ c2 * ψ2 + ε2 / (1 - ε0) + κ := neg_re_le hκ hs1 hr hr' he0 hε0 he1 he2 -- FAIL
-- 4. C* step without the bound ε0 < 1
example {a s1 r e0 e1 : ℂ} {A c1 ψ ε0 ε1 : ℝ} (ha : A ≤ -a.im) (hs1 : ‖s1‖ ≤ c1) (hr : ‖r‖ ≤ ψ) (he0 : ‖e0‖ ≤ ε0) (he1 : ‖e1‖ ≤ ε1) : A - c1 * ψ - ε1 / (1 - ε0) ≤ -(a + s1 * r + e1 / (1 + e0)).im := neg_im_ge ha hs1 hr he0 he1 -- FAIL
-- 5. decomposition with s' in place of s'^2 on the (g'/g)' term
example {H B s g ε : ℂ → ℂ} {z₀ : ℂ} (hH : ∀ᶠ z in 𝓝 z₀, H z = B z * g (s z) * (1 + ε z)) (hB : ∀ᶠ z in 𝓝 z₀, DifferentiableAt ℂ B z) (hs : ∀ᶠ z in 𝓝 z₀, DifferentiableAt ℂ s z) (hg : ∀ᶠ w in 𝓝 (s z₀), DifferentiableAt ℂ g w) (hε : ∀ᶠ z in 𝓝 z₀, DifferentiableAt ℂ ε z) (hB0 : B z₀ ≠ 0) (hg0 : g (s z₀) ≠ 0) (hε0 : 1 + ε z₀ ≠ 0) : deriv (logDeriv H) z₀ = deriv (logDeriv B) z₀ + deriv (deriv s) z₀ * logDeriv g (s z₀) + deriv s z₀ * deriv (logDeriv g) (s z₀) + deriv (deriv ε) z₀ / (1 + ε z₀) - (deriv ε z₀ / (1 + ε z₀)) ^ 2 := (logDeriv_decomp hH hB hs hg hε hB0 hg0 hε0).2 -- FAIL
-- 6. decomposition without g(s z₀) ≠ 0
example {H B s g ε : ℂ → ℂ} {z₀ : ℂ} (hH : ∀ᶠ z in 𝓝 z₀, H z = B z * g (s z) * (1 + ε z)) (hB : ∀ᶠ z in 𝓝 z₀, DifferentiableAt ℂ B z) (hs : ∀ᶠ z in 𝓝 z₀, DifferentiableAt ℂ s z) (hg : ∀ᶠ w in 𝓝 (s z₀), DifferentiableAt ℂ g w) (hε : ∀ᶠ z in 𝓝 z₀, DifferentiableAt ℂ ε z) (hB0 : B z₀ ≠ 0) (hε0 : 1 + ε z₀ ≠ 0) : logDeriv H z₀ = logDeriv B z₀ + deriv s z₀ * logDeriv g (s z₀) + deriv ε z₀ / (1 + ε z₀) := (logDeriv_decomp hH hB hs hg hε hB0 hε0).1 -- FAIL
-- 7. Leibniz: ε1 without the k1 e0 term
example {T0 T1 T2 i0 i1 i2 : ℂ} {e0 e1 e2 Z k1 k2 : ℝ} (hT0 : ‖T0‖ ≤ e0) (hT1 : ‖T1‖ ≤ e1) (hT2 : ‖T2‖ ≤ e2) (hi0 : ‖i0‖ ≤ Z) (hi1 : ‖i1‖ ≤ Z * k1) (hi2 : ‖i2‖ ≤ Z * k2) : ‖T1 * i0 + T0 * i1‖ ≤ Z * e1 := (leibniz_bounds hT0 hT1 hT2 hi0 hi1 hi2).2.1 -- FAIL
-- 8. Leibniz: ε2 with k1 e1 instead of 2 k1 e1
example {T0 T1 T2 i0 i1 i2 : ℂ} {e0 e1 e2 Z k1 k2 : ℝ} (hT0 : ‖T0‖ ≤ e0) (hT1 : ‖T1‖ ≤ e1) (hT2 : ‖T2‖ ≤ e2) (hi0 : ‖i0‖ ≤ Z) (hi1 : ‖i1‖ ≤ Z * k1) (hi2 : ‖i2‖ ≤ Z * k2) : ‖T2 * i0 + 2 * (T1 * i1) + T0 * i2‖ ≤ Z * (e2 + k1 * e1 + k2 * e0) := (leibniz_bounds hT0 hT1 hT2 hi0 hi1 hi2).2.2 -- FAIL
-- passing controls
example {a s1 r e0 e1 : ℂ} {A c1 ψ ε0 ε1 : ℝ} (ha : A ≤ -a.im) (hs1 : ‖s1‖ ≤ c1) (hr : ‖r‖ ≤ ψ) (he0 : ‖e0‖ ≤ ε0) (hε0 : ε0 < 1) (he1 : ‖e1‖ ≤ ε1) : A - c1 * ψ - ε1 / (1 - ε0) ≤ -(a + s1 * r + e1 / (1 + e0)).im := neg_im_ge ha hs1 hr he0 hε0 he1
example {T0 T1 T2 i0 i1 i2 : ℂ} {e0 e1 e2 Z k1 k2 : ℝ} (hT0 : ‖T0‖ ≤ e0) (hT1 : ‖T1‖ ≤ e1) (hT2 : ‖T2‖ ≤ e2) (hi0 : ‖i0‖ ≤ Z) (hi1 : ‖i1‖ ≤ Z * k1) (hi2 : ‖i2‖ ≤ Z * k2) : ‖T2 * i0 + 2 * (T1 * i1) + T0 * i2‖ ≤ Z * (e2 + 2 * k1 * e1 + k2 * e0) := (leibniz_bounds hT0 hT1 hT2 hi0 hi1 hi2).2.2
