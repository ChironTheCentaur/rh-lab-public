import DbnConverse
-- Control for HeatFlowComparison / HeatFlowLambda: the lines marked FAIL must each fail; nothing else may.
open DbnConverse DbnConverse.HeatFlow.Comparison DbnConverse.HeatFlow.Lambda DeBruijnNewman Real Set Filter Topology

-- 1. the chained table landing at 1/26 instead of q_24 = 1/25
example {f : ℝ → ℝ} (hc : ContinuousOn f (Icc 0 (tRow 24))) (ha : AntitoneOn f (Icc 0 (tRow 24))) (h0 : f 0 ≤ 9 / 16) (hd : ∀ i < 24, RowDini f i) : f (tRow 24) ≤ 1 / 26 := le_final hc ha h0 hd -- FAIL
-- 2. the chained table started from f 0 ≤ 5/8 instead of 9/16
example {f : ℝ → ℝ} (hc : ContinuousOn f (Icc 0 (tRow 24))) (ha : AntitoneOn f (Icc 0 (tRow 24))) (h0 : f 0 ≤ 5 / 8) (hd : ∀ i < 24, RowDini f i) : f (tRow 24) ≤ 1 / 25 := le_final hc ha h0 hd -- FAIL
-- 3. one row with a non-decreasing f in place of non-increasing
example {f : ℝ → ℝ} {k t₀ d q₀ q₁ b : ℝ} (hk : 0 < k) (hd : 0 ≤ d) (hc : ContinuousOn f (Icc t₀ (t₀ + d))) (ha : MonotoneOn f (Icc t₀ (t₀ + d))) (h₀ : f t₀ ≤ q₀) (hbq : b ≤ q₁) (hgate : 2 + k * q₀ ≤ exp (k * d) * (2 + k * q₁)) (hdini : ∀ x ∈ Ico t₀ (t₀ + d), b < f x → f x ≤ q₀ → ∀ r, -2 - k * f x < r → ∃ᶠ z in 𝓝[>] x, slope f x z < r) : f (t₀ + d) ≤ q₁ := step_le hk hd hc ha h₀ hbq hgate hdini -- FAIL
-- 4. a 25th gate
example : 2 + kRow 24 * qRow 24 ≤ exp (kRow 24 * dRow 24) * (2 + kRow 24 * qRow 25) := gate_row (by norm_num) -- FAIL
-- 5. final time plus half-height 13962/100000 in place of 13963/100000
example : tRow 24 + (1 / 25 : ℝ) / 2 = 13962 / 100000 := tRow_24_add -- FAIL
-- 6. the conditional bound for a half-plane b ≤ 1 (q_0 = 1 > 9/16)
example {b : ℝ} (hb1 : 1 / 2 ≤ b) (hb2 : b ≤ 1) (hb : ZetaZeroFreeRight b) (hflow : DeBruijnStripFlow) (hcont : TopHeightContinuous) (hdyn : TopHeightDynamics) : deBruijnNewmanConstant ≤ ((13963 / 100000 : ℝ) : EReal) := deBruijnNewmanConstant_le_heatFlow hb1 hb2 hb hflow hcont hdyn -- FAIL
-- 7. the conditional bound claimed at 13962/100000
example (hq : OAIQuasiRH) (hflow : DeBruijnStripFlow) (hcont : TopHeightContinuous) (hdyn : TopHeightDynamics) : deBruijnNewmanConstant ≤ ((13962 / 100000 : ℝ) : EReal) := deBruijnNewmanConstant_le_heatFlow_oai hq hflow hcont hdyn -- FAIL
-- 8. Λ ≤ t + M(t)/3 in place of t + M(t)/2
example {D t : ℝ} (hflow : DeBruijnStripFlow) (hD : 0 ≤ D) (h0 : ∀ w, H 0 w = 0 → w.im ^ 2 ≤ D) (ht : 0 ≤ t) : deBruijnNewmanConstant ≤ ((t + topHeight t / 3 : ℝ) : EReal) := le_add_topHeight hflow hD h0 ht -- FAIL
