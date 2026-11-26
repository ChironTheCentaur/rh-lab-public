import DbnConverse
-- Control for HeatFlowStrip: the lines marked FAIL must each fail; nothing else may.
open DbnConverse DbnConverse.HeatFlow.StripFlow DbnConverse.HeatFlow.Lambda DeBruijnNewman Real Set Filter Topology

-- 1. strip shrinking at rate 2 per unit E in place of 1 (D - 2E)
example {t₀ D E : ℝ} (hE : 0 < E) (hH : ∀ w, H t₀ w = 0 → w.im ^ 2 ≤ D) : ∀ w, H (t₀ + E / 2) w = 0 → w.im = 0 ∨ w.im ^ 2 ≤ D - 2 * E := H_zeros_of_strip hE hH -- FAIL
-- 2. the flow at the faster time t₀ + E/4
example {t₀ D E : ℝ} (hE : 0 < E) (hH : ∀ w, H t₀ w = 0 → w.im ^ 2 ≤ D) : ∀ w, H (t₀ + E / 4) w = 0 → w.im = 0 ∨ w.im ^ 2 ≤ D - E := H_zeros_of_strip hE hH -- FAIL
-- 3. the strip lemma for Gt with D − (k+1) a² in place of D − k a²
example {t₀ D a : ℝ} (ha : 0 < a) (hH : ∀ w, H t₀ w = 0 → w.im ^ 2 ≤ D) (k : ℕ) : ∀ w, Gt t₀ a k w = 0 → w.im = 0 ∨ w.im ^ 2 ≤ D - (k + 1) * a ^ 2 := Gt_zeros_of_strip ha hH k -- FAIL
-- 4. convergence to H_{t₀+E} in place of H_{t₀+E/2}
example {t₀ E : ℝ} (hE : 0 ≤ E) : TendstoLocallyUniformly (fun n : ℕ => Gt t₀ (Real.sqrt (E / n)) n) (H (t₀ + E)) atTop := tendstoLocallyUniformly_Gt hE -- FAIL
-- 5. the strip theorem with the max dropped (zeros would leave the real line at negative D − 2(t − t₀))
example : ∀ t₀ D : ℝ, 0 ≤ t₀ → 0 ≤ D → (∀ w, H t₀ w = 0 → w.im ^ 2 ≤ D) → ∀ t, t₀ ≤ t → ∀ w, H t w = 0 → w.im ^ 2 ≤ D - 2 * (t - t₀) := deBruijnStripFlow -- FAIL
-- 6. the discharged R3b bound for a half-plane b ≤ 1
example {b : ℝ} (hb1 : 1 / 2 ≤ b) (hb2 : b ≤ 1) (hb : ZetaZeroFreeRight b) (hcont : TopHeightContinuous) (hdyn : TopHeightDynamics) : deBruijnNewmanConstant ≤ ((13963 / 100000 : ℝ) : EReal) := DbnConverse.HeatFlow.StripFlow.deBruijnNewmanConstant_le_heatFlow hb1 hb2 hb hcont hdyn -- FAIL
-- 7. the discharged R3b bound claimed at 13962/100000
example (hq : OAIQuasiRH) (hcont : TopHeightContinuous) (hdyn : TopHeightDynamics) : deBruijnNewmanConstant ≤ ((13962 / 100000 : ℝ) : EReal) := DbnConverse.HeatFlow.StripFlow.deBruijnNewmanConstant_le_heatFlow_oai hq hcont hdyn -- FAIL
-- 8. Gt_zero_eq at the wrong time
example (t₀ a : ℝ) : Gt t₀ a 0 = H (t₀ + 1) := Gt_zero_eq t₀ a -- FAIL
