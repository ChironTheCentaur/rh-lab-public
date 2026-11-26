import DbnConverse
-- Control for HeatFlowKernel (DbnConverse/HeatFlowKernel.lean): the lines marked FAIL must each fail; nothing else may. Each is a near miss.
open DbnConverse.HeatFlow Real Set Filter Topology

-- 1. closed form of K_Y with +v² in place of −v²
example {Y d v : ℝ} (h1 : d ^ 2 + (Y - v) ^ 2 ≠ 0) (h2 : d ^ 2 + (Y + v) ^ 2 ≠ 0) : pairKernel Y d v = 2 * Y * (d ^ 2 + Y ^ 2 + v ^ 2) / ((d ^ 2 + (Y - v) ^ 2) * (d ^ 2 + (Y + v) ^ 2)) := pairKernel_eq h1 h2 -- FAIL
-- 2. K_p = 4pw/Δ in place of 2pw/Δ
example {p d v : ℝ} (h1 : d ^ 2 + (p - v) ^ 2 ≠ 0) (h2 : d ^ 2 + (p + v) ^ 2 ≠ 0) : pairKernel p d v = 4 * p * kw (p ^ 2) (d ^ 2) (v ^ 2) / kΔ (p ^ 2) (d ^ 2) (v ^ 2) := pairKernel_eq_DΔ h1 h2 -- FAIL
-- 3. own pair: 2p/(B + q) in place of 2p/(B − q)
example {p h : ℝ} (hh : 0 ≤ h) (hhp : h < p) : pairKernel p 0 h = 2 * p / (p ^ 2 + h ^ 2) := pairKernel_own hh hhp -- FAIL
-- 4. own pair derivative with the sign flipped
example {p h : ℝ} (hh : 0 ≤ h) (hhp : h < p) : pairKernelDeriv p 0 h = 2 * (p ^ 2 + h ^ 2) / (p ^ 2 - h ^ 2) ^ 2 := pairKernelDeriv_own hh hhp -- FAIL
-- 5. the kernel lemma without the exclusion (d,v) ≠ (0,h)
example {p A₂ lam mu : ℝ} (hp : 0 < p) (hA₂ : 0 < A₂) (hA₂B : A₂ < p ^ 2) (hΦ : ∀ D r : ℝ, 0 ≤ D → 0 ≤ r → r ≤ A₂ → 0 ≤ kernelPoly (p ^ 2) A₂ lam mu D r) {h d v : ℝ} (hh : 0 < h) (hhA : h ^ 2 ≤ A₂) (hv0 : 0 ≤ v) (hvh : v ≤ h) : h * (lam / p * pairKernel p d v - mu * pairKernelDeriv p d v) ≤ pairKernel h d v := kernel_derivative hp hA₂ hA₂B hΦ hh hhA hv0 hvh (by simp) -- FAIL
-- 6. the kernel lemma with λp in place of λ/p
example {p A₂ lam mu : ℝ} (hp : 0 < p) (hA₂ : 0 < A₂) (hA₂B : A₂ < p ^ 2) (hΦ : ∀ D r : ℝ, 0 ≤ D → 0 ≤ r → r ≤ A₂ → 0 ≤ kernelPoly (p ^ 2) A₂ lam mu D r) {h d v : ℝ} (hh : 0 < h) (hhA : h ^ 2 ≤ A₂) (hv0 : 0 ≤ v) (hvh : v ≤ h) (hne : (d, v) ≠ (0, h)) : h * (lam * p * pairKernel p d v - mu * pairKernelDeriv p d v) ≤ pairKernel h d v := kernel_derivative hp hA₂ hA₂B hΦ hh hhA hv0 hvh hne -- FAIL
-- 7. the λ = 1, μ = 0 case with 4A₂ ≤ B in place of 5A₂ ≤ B
example {B A₂ D r : ℝ} (hB : 4 * A₂ ≤ B) (hD : 0 ≤ D) (hr : 0 ≤ r) (hrA : r ≤ A₂) : 0 ≤ kernelPoly B A₂ 1 0 D r := kernelPoly_one_zero_nonneg hB hD hr hrA -- FAIL
-- 8. the step-rate bracket for q above q_i
example {p q qi lam mu C G : ℝ} (hp : 0 < p) (hlam : 0 ≤ lam) (hmu : 0 ≤ mu) (hq0 : 0 ≤ q) (hq : qi ≤ q) (hqi : qi < p ^ 2) : stepRate p qi lam mu C G / 4 ≤ lam / p * (C - 2 * p / (p ^ 2 - q)) - mu * (G + 2 * (p ^ 2 + q) / (p ^ 2 - q) ^ 2) := ownBracket_ge_stepRate hp hlam hmu hq0 hq hqi -- FAIL
-- 9. squared-height inequality with −1 in place of −2
example {h h' S' k : ℝ} (hh : 0 < h) (hvel : h' = -1 / h - 2 * S') (hS : h * k / 4 ≤ S') : 2 * h * h' ≤ -1 - k * h ^ 2 := sq_velocity_le hh hvel hS -- FAIL
-- 10. the gate with e^{−kd} in place of e^{kd}
example {k t₀ q₀ q₁ d : ℝ} (hk : 0 < k) : barrier k t₀ q₀ (t₀ + d) ≤ q₁ ↔ 2 + k * q₀ ≤ exp (-(k * d)) * (2 + k * q₁) := barrier_le_iff_gate hk -- FAIL
-- 11. hitting time with the log ratio inverted
example {k t₀ q₀ b : ℝ} (hk : 0 < k) (hq₀ : 0 < 2 + k * q₀) (hb : 0 < 2 + k * b) : barrier k t₀ q₀ (t₀ + 1 / k * log ((2 + k * b) / (2 + k * q₀))) = b := barrier_hitTime hk hq₀ hb -- FAIL
-- 12. comparison concluding the barrier started at q₀/2
example {f : ℝ → ℝ} {k t₀ t₁ q₀ : ℝ} (hk : 0 < k) (hf : ContinuousOn f (Icc t₀ t₁)) (h₀ : f t₀ ≤ q₀) (hd : ∀ x ∈ Ico t₀ t₁, barrier k t₀ q₀ x ≤ f x → ∀ r, -2 - k * f x < r → ∃ᶠ z in 𝓝[>] x, slope f x z < r) : ∀ x ∈ Icc t₀ t₁, f x ≤ barrier k t₀ (q₀ / 2) x := le_barrier hk hf h₀ hd -- FAIL
-- 13. one-step rate 4675/987
example : (21 / 4 : ℝ) - 8 / (16 - 9 / 16) = 4675 / 987 := one_step_rate -- FAIL
-- 14. a pair at distance 1 and height 1 against h = 0
example {d v : ℝ} (hd : 1 ≤ |d|) (hv : |v| ≤ 1) : 0 < pairKernel 0 d v := pairKernel_pos_of_one_le (by norm_num) hd hv -- FAIL

-- Positive controls: the true statements, retyped
example {p h : ℝ} (hh : 0 ≤ h) (hhp : h < p) : pairKernel p 0 h = 2 * p / (p ^ 2 - h ^ 2) := pairKernel_own hh hhp
example {p h : ℝ} (hh : 0 ≤ h) (hhp : h < p) : pairKernelDeriv p 0 h = -2 * (p ^ 2 + h ^ 2) / (p ^ 2 - h ^ 2) ^ 2 := pairKernelDeriv_own hh hhp
example {k t₀ q₀ q₁ d : ℝ} (hk : 0 < k) : barrier k t₀ q₀ (t₀ + d) ≤ q₁ ↔ 2 + k * q₀ ≤ exp (k * d) * (2 + k * q₁) := barrier_le_iff_gate hk
example {B A₂ D r : ℝ} (hB : 5 * A₂ ≤ B) (hD : 0 ≤ D) (hr : 0 ≤ r) (hrA : r ≤ A₂) : 0 ≤ kernelPoly B A₂ 1 0 D r := kernelPoly_one_zero_nonneg hB hD hr hrA
example : (21 / 4 : ℝ) - 8 / (16 - 9 / 16) = 4675 / 988 := one_step_rate
