import DbnConverse
-- Control for HeatFlowSemicont: the lines marked FAIL must each fail; nothing else may.
open DbnConverse DbnConverse.HeatFlow DbnConverse.HeatFlow.Semicont DbnConverse.HeatFlow.Comparison DbnConverse.HeatFlow.Lambda DeBruijnNewman Real Set Filter Topology

-- 1. the semicontinuous barrier with the antitone hypothesis dropped
example {f : ℝ → ℝ} {k t₀ t₁ q₀ : ℝ} (hk : 0 < k) (hf : LowerSemicontinuousOn f (Icc t₀ t₁)) (h₀ : f t₀ ≤ q₀) (hdini : ∀ x ∈ Ico t₀ t₁, barrier k t₀ q₀ x ≤ f x → ∀ r, -2 - k * f x < r → ∃ᶠ z in 𝓝[>] x, slope f x z < r) : ∀ x ∈ Icc t₀ t₁, f x ≤ barrier k t₀ q₀ x := le_barrier_of_lsc hk hf h₀ hdini -- FAIL
-- 2. the semicontinuous barrier with UPPER semicontinuity in place of lower
example {f : ℝ → ℝ} {k t₀ t₁ q₀ : ℝ} (hk : 0 < k) (hf : UpperSemicontinuousOn f (Icc t₀ t₁)) (ha : AntitoneOn f (Icc t₀ t₁)) (h₀ : f t₀ ≤ q₀) (hdini : ∀ x ∈ Ico t₀ t₁, barrier k t₀ q₀ x ≤ f x → ∀ r, -2 - k * f x < r → ∃ᶠ z in 𝓝[>] x, slope f x z < r) : ∀ x ∈ Icc t₀ t₁, f x ≤ barrier k t₀ q₀ x := le_barrier_of_lsc hk hf ha h₀ hdini -- FAIL
-- 3. the chained table with the final height 1/26 in place of 1/25
example {f : ℝ → ℝ} (hc : LowerSemicontinuousOn f (Icc 0 (tRow 24))) (ha : AntitoneOn f (Icc 0 (tRow 24))) (h0 : f 0 ≤ 9 / 16) (hdini : ∀ i < 24, RowDini f i) : f (tRow 24) ≤ 1 / 26 := le_final_of_lsc hc ha h0 hdini -- FAIL
-- 4. topHeight lower semicontinuous on all of ℝ (negative times included)
example {D : ℝ} (hD : 0 ≤ D) (h0 : ∀ w, H 0 w = 0 → w.im ^ 2 ≤ D) : LowerSemicontinuousOn topHeight univ := lowerSemicontinuousOn_topHeight hD h0 -- FAIL
-- 5. topHeight claimed continuous from the same inputs
example {D : ℝ} (hD : 0 ≤ D) (h0 : ∀ w, H 0 w = 0 → w.im ^ 2 ≤ D) : ContinuousOn topHeight (Ici 0) := lowerSemicontinuousOn_topHeight hD h0 -- FAIL
-- 6. the bound for a half-plane b ≤ 1
example {b : ℝ} (hb1 : 1 / 2 ≤ b) (hb2 : b ≤ 1) (hb : ZetaZeroFreeRight b) (hdyn : TopHeightDynamics) : deBruijnNewmanConstant ≤ ((13963 / 100000 : ℝ) : EReal) := DbnConverse.HeatFlow.Semicont.deBruijnNewmanConstant_le_heatFlow hb1 hb2 hb hdyn -- FAIL
-- 7. the bound claimed at 13962/100000
example (hq : OAIQuasiRH) (hdyn : TopHeightDynamics) : deBruijnNewmanConstant ≤ ((13962 / 100000 : ℝ) : EReal) := DbnConverse.HeatFlow.Semicont.deBruijnNewmanConstant_le_heatFlow_oai hq hdyn -- FAIL
-- 8. the bound with TopHeightDynamics dropped too
example (hq : OAIQuasiRH) : deBruijnNewmanConstant ≤ ((13963 / 100000 : ℝ) : EReal) := DbnConverse.HeatFlow.Semicont.deBruijnNewmanConstant_le_heatFlow_oai hq -- FAIL
-- passing controls: the true statements hold
example (hq : OAIQuasiRH) (hdyn : TopHeightDynamics) : deBruijnNewmanConstant ≤ ((13963 / 100000 : ℝ) : EReal) := DbnConverse.HeatFlow.Semicont.deBruijnNewmanConstant_le_heatFlow_oai hq hdyn
example {D : ℝ} (hD : 0 ≤ D) (h0 : ∀ w, H 0 w = 0 → w.im ^ 2 ≤ D) : LowerSemicontinuousOn topHeight (Ici 0) := lowerSemicontinuousOn_topHeight hD h0
