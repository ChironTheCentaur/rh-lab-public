import LeanClassics.MontgomerySpike
-- Control for MontgomerySpike: every example before "Positive controls" MUST fail
-- (lines pinned in controls/plant_montgomery_spike.sh); the positive controls after it MUST NOT.
open Complex Filter Topology LeanClassics.MontgomeryEF LeanClassics.MontgomeryMean LeanClassics.MontgomerySpike

-- 1. `log(2 + T) ≥ 1` claimed for all `T ≥ 0` (false at T = 0: log 2 < 1)
example {T : ℝ} (hT : 0 ≤ T) : 1 ≤ Real.log (2 + T) := one_le_log_two_add hT
-- 2. the density term at `g(L)` instead of `g(−L)`
example {g : ℝ → ℂ} {a L t : ℝ} (hg : ContDiff ℝ 2 g) (hsupp : ∀ v, g v ≠ 0 → |v| ≤ a) :
    ∫ r : ℝ, Zeta23.paperFT (LeanClassics.MontgomeryEF.mk g L t) r = 2 * Real.pi * g L := integral_paperFT_mk hg hsupp
-- 3. the spike without RH
example {g : ℝ → ℂ} {a L M T : ℝ} (hg : ContDiff ℝ 2 g) (ha : 0 ≤ a) (hsupp : ∀ v, g v ≠ 0 → |v| ≤ a)
    (hM : ∀ v, ‖g v‖ ≤ M) (hT : 1 ≤ T) :
    |(∫ t in (0 : ℝ)..T, ‖Zr g L t‖ ^ 2) - ‖g (-L)‖ ^ 2 * (T * Real.log (2 + T) ^ 2)|
      ≤ T * Real.log (2 + T) * (367 * ‖g (-L)‖ ^ 2 + 2 * Qs g M a L) := spike_mean_sq ‹_› hg ha hsupp hM hT
-- 4. the Γ-integral comparison with 98 in place of 198
example {T : ℝ} (hT : 1 ≤ T) :
    |(∫ t in (0 : ℝ)..T, Zeta23.EF.gammaBracket t ^ 2) - T * Real.log (2 + T) ^ 2|
      ≤ 98 * T * Real.log (2 + T) := abs_integral_gammaBracket_sq_sub_le hT
-- 5. the limit with one log instead of two
example (hRH : RiemannHypothesis) {g : ℝ → ℂ} {a L : ℝ} (hg : ContDiff ℝ 2 g) (ha : 0 ≤ a)
    (hsupp : ∀ v, g v ≠ 0 → |v| ≤ a) :
    Tendsto (fun T : ℝ => (∫ t in (0 : ℝ)..T, ‖Zr g L t‖ ^ 2) / (T * Real.log (2 + T))) atTop
      (𝓝 (‖g (-L)‖ ^ 2)) := tendsto_spike hRH hg ha hsupp
-- 6. the limit claimed to be `2 ‖g(−L)‖²`
example (hRH : RiemannHypothesis) {g : ℝ → ℂ} {a L : ℝ} (hg : ContDiff ℝ 2 g) (ha : 0 ≤ a)
    (hsupp : ∀ v, g v ≠ 0 → |v| ≤ a) :
    Tendsto (fun T : ℝ => (∫ t in (0 : ℝ)..T, ‖Zr g L t‖ ^ 2) / (T * Real.log (2 + T) ^ 2)) atTop
      (𝓝 (2 * ‖g (-L)‖ ^ 2)) := tendsto_spike hRH hg ha hsupp

-- Positive controls: the true statements, retyped, are accepted.
example {T : ℝ} (hT : 1 ≤ T) : 1 ≤ Real.log (2 + T) := one_le_log_two_add hT
example {g : ℝ → ℂ} {a L t : ℝ} (hg : ContDiff ℝ 2 g) (hsupp : ∀ v, g v ≠ 0 → |v| ≤ a) :
    ∫ r : ℝ, Zeta23.paperFT (LeanClassics.MontgomeryEF.mk g L t) r = 2 * Real.pi * g (-L) := integral_paperFT_mk hg hsupp
example (hRH : RiemannHypothesis) {g : ℝ → ℂ} {a L M T : ℝ} (hg : ContDiff ℝ 2 g) (ha : 0 ≤ a)
    (hsupp : ∀ v, g v ≠ 0 → |v| ≤ a) (hM : ∀ v, ‖g v‖ ≤ M) (hT : 1 ≤ T) :
    |(∫ t in (0 : ℝ)..T, ‖Zr g L t‖ ^ 2) - ‖g (-L)‖ ^ 2 * (T * Real.log (2 + T) ^ 2)|
      ≤ T * Real.log (2 + T) * (367 * ‖g (-L)‖ ^ 2 + 2 * Qs g M a L) := spike_mean_sq hRH hg ha hsupp hM hT
example {T : ℝ} (hT : 1 ≤ T) :
    |(∫ t in (0 : ℝ)..T, Zeta23.EF.gammaBracket t ^ 2) - T * Real.log (2 + T) ^ 2|
      ≤ 198 * T * Real.log (2 + T) := abs_integral_gammaBracket_sq_sub_le hT
example (hRH : RiemannHypothesis) {g : ℝ → ℂ} {a L : ℝ} (hg : ContDiff ℝ 2 g) (ha : 0 ≤ a)
    (hsupp : ∀ v, g v ≠ 0 → |v| ≤ a) :
    Tendsto (fun T : ℝ => (∫ t in (0 : ℝ)..T, ‖Zr g L t‖ ^ 2) / (T * Real.log (2 + T) ^ 2)) atTop
      (𝓝 (‖g (-L)‖ ^ 2)) := tendsto_spike hRH hg ha hsupp
