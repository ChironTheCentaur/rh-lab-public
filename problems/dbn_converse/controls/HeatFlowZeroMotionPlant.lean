import DbnConverse
-- Control for HeatFlowZeroMotion: the lines marked FAIL must each fail; nothing else may.
open DbnConverse DbnConverse.HeatFlow DbnConverse.HeatFlow.ZeroMotion DbnConverse.HeatFlow.Danskin DbnConverse.HeatFlow.Comparison DbnConverse.HeatFlow.Lambda DeBruijnNewman Real Set Filter Topology

-- 1. velocity with the sign flipped (forward heat equation)
example {w : ℝ → ℂ} {t : ℝ} {w' : ℂ} (hw : HasDerivAt w w' t) (hz : ∀ᶠ s in 𝓝 t, H s (w s) = 0) (hd : deriv (H t) (w t) ≠ 0) : w' = -(deriv (deriv (H t)) (w t) / deriv (H t) (w t)) := zero_velocity hw hz hd -- FAIL
-- 2. velocity without simplicity
example {w : ℝ → ℂ} {t : ℝ} {w' : ℂ} (hw : HasDerivAt w w' t) (hz : ∀ᶠ s in 𝓝 t, H s (w s) = 0) : w' = deriv (deriv (H t)) (w t) / deriv (H t) (w t) := zero_velocity hw hz -- FAIL
-- 3. velocity from a single zero (not a path of zeros)
example {w : ℝ → ℂ} {t : ℝ} {w' : ℂ} (hw : HasDerivAt w w' t) (hz : H t (w t) = 0) (hd : deriv (H t) (w t) ≠ 0) : w' = deriv (deriv (H t)) (w t) / deriv (H t) (w t) := zero_velocity hw hz hd -- FAIL
-- 4. a zero curve through a possibly multiple zero
example {t₀ : ℝ} {w₀ : ℂ} (hz : H t₀ w₀ = 0) : ∃ w : ℝ → ℂ, w t₀ = w₀ ∧ ∀ᶠ t in 𝓝 t₀, H t (w t) = 0 := by obtain ⟨w, h0, -, hev, -⟩ := exists_zero_curve hz; exact ⟨w, h0, hev.mono fun t h => h.1⟩ -- FAIL
-- 5. the height velocity read off the real part
example {t₀ : ℝ} {w₀ : ℂ} (hz : H t₀ w₀ = 0) (hd : deriv (H t₀) w₀ ≠ 0) : ∃ w : ℝ → ℂ, w t₀ = w₀ ∧ HasDerivAt (fun t => (w t).im) (deriv (deriv (H t₀)) w₀ / deriv (H t₀) w₀).re t₀ := by obtain ⟨w, h0, hd', -⟩ := exists_zero_curve_im hz hd; exact ⟨w, h0, hd'⟩ -- FAIL
-- 6. TopZeroKernel for row 24 gives RowDini at row 24
example (hz : TopZeroKernel 24) : RowDini topHeight 24 := rowDini_of_topBranchKernel (by norm_num) (topBranchKernel_of_topZeroKernel hz) -- FAIL
-- 7. the bound claimed at 13962/100000
example (hq : OAIQuasiRH) (hz : ∀ i < 24, TopZeroKernel i) : deBruijnNewmanConstant ≤ ((13962 / 100000 : ℝ) : EReal) := deBruijnNewmanConstant_le_heatFlow_of_topZeros_oai hq hz -- FAIL
-- 8. the bound from only the first 23 rows
example (hq : OAIQuasiRH) (hz : ∀ i < 23, TopZeroKernel i) : deBruijnNewmanConstant ≤ ((13963 / 100000 : ℝ) : EReal) := deBruijnNewmanConstant_le_heatFlow_of_topZeros_oai hq hz -- FAIL
-- passing controls
example (hq : OAIQuasiRH) (hz : ∀ i < 24, TopZeroKernel i) : deBruijnNewmanConstant ≤ ((13963 / 100000 : ℝ) : EReal) := deBruijnNewmanConstant_le_heatFlow_of_topZeros_oai hq hz
example (i : ℕ) (hz : TopZeroKernel i) : TopBranchKernel i := topBranchKernel_of_topZeroKernel hz
example : ContDiff ℝ 1 HC := contDiff_HC
