import LeanClassics.MontgomeryAsymp
-- Control for MontgomeryAsymp: every example before "Positive controls" MUST fail
-- (lines pinned in controls/plant_montgomery_asymp.sh); the positive controls after it MUST NOT.
open Complex Filter Topology LeanClassics.MontgomeryMean LeanClassics.MontgomeryAsymp

-- 1. the exponential bound with 24 instead of 48
example {L : ℝ} (hL : 0 ≤ L) : L ^ 3 * Real.exp (-(L / 2)) ≤ 24 := pow_three_mul_exp_neg_le hL
-- 2. the rate without RH
example {g : ℝ → ℂ} {a : ℝ} (hg : ContDiff ℝ 2 g) (ha : 0 ≤ a) (hsupp : ∀ v, g v ≠ 0 → |v| ≤ a) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {L T : ℝ}, a + 1 ≤ L → 0 < T →
      |(∫ t in (0 : ℝ)..T, ‖Zr g L t‖ ^ 2) / (T * L) - ∫ v : ℝ, ‖g v‖ ^ 2|
        ≤ C * (1 / Real.sqrt L + L ^ 2 * Real.exp L / T) := zero_sum_mean_sq_rate ‹_› hg ha hsupp
-- 3. the rate with 1/L in place of 1/√L
example (hRH : RiemannHypothesis) {g : ℝ → ℂ} {a : ℝ} (hg : ContDiff ℝ 2 g) (ha : 0 ≤ a)
    (hsupp : ∀ v, g v ≠ 0 → |v| ≤ a) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {L T : ℝ}, a + 1 ≤ L → 0 < T →
      |(∫ t in (0 : ℝ)..T, ‖Zr g L t‖ ^ 2) / (T * L) - ∫ v : ℝ, ‖g v‖ ^ 2|
        ≤ C * (1 / L + L ^ 2 * Real.exp L / T) := zero_sum_mean_sq_rate hRH hg ha hsupp
-- 4. the asymptotic with limit 2 ∫ ‖g‖²
example (hRH : RiemannHypothesis) {g : ℝ → ℂ} {a : ℝ} (hg : ContDiff ℝ 2 g) (ha : 0 ≤ a)
    (hsupp : ∀ v, g v ≠ 0 → |v| ≤ a) {ι : Type} {l : Filter ι} {Lf Tf : ι → ℝ}
    (hL : Tendsto Lf l atTop) (hLT : Tendsto (fun i => Lf i ^ 2 * Real.exp (Lf i) / Tf i) l (𝓝 0))
    (hT : ∀ᶠ i in l, 0 < Tf i) :
    Tendsto (fun i => (∫ t in (0 : ℝ)..Tf i, ‖Zr g (Lf i) t‖ ^ 2) / (Tf i * Lf i)) l
      (𝓝 (2 * ∫ v : ℝ, ‖g v‖ ^ 2)) := tendsto_zero_sum_mean_sq hRH hg ha hsupp hL hLT hT
-- 5. F(α) = α claimed for 0 < α < 2
example (hRH : RiemannHypothesis) {g : ℝ → ℂ} {a : ℝ} (hg : ContDiff ℝ 2 g) (ha : 0 ≤ a)
    (hsupp : ∀ v, g v ≠ 0 → |v| ≤ a) {α : ℝ} (h0 : 0 < α) (h1 : α < 2) :
    Tendsto (fun T : ℝ => (∫ t in (0 : ℝ)..T, ‖Zr g (α * Real.log T) t‖ ^ 2) / (T * (α * Real.log T))) atTop
      (𝓝 (∫ v : ℝ, ‖g v‖ ^ 2)) := tendsto_zero_sum_mean_sq_alpha hRH hg ha hsupp h0 h1

-- Positive controls: the true statements, retyped, are accepted.
example {L : ℝ} (hL : 0 ≤ L) : L ^ 3 * Real.exp (-(L / 2)) ≤ 48 := pow_three_mul_exp_neg_le hL
example (hRH : RiemannHypothesis) {g : ℝ → ℂ} {a : ℝ} (hg : ContDiff ℝ 2 g) (ha : 0 ≤ a)
    (hsupp : ∀ v, g v ≠ 0 → |v| ≤ a) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {L T : ℝ}, a + 1 ≤ L → 0 < T →
      |(∫ t in (0 : ℝ)..T, ‖Zr g L t‖ ^ 2) / (T * L) - ∫ v : ℝ, ‖g v‖ ^ 2|
        ≤ C * (1 / Real.sqrt L + L ^ 2 * Real.exp L / T) := zero_sum_mean_sq_rate hRH hg ha hsupp
example (hRH : RiemannHypothesis) {g : ℝ → ℂ} {a : ℝ} (hg : ContDiff ℝ 2 g) (ha : 0 ≤ a)
    (hsupp : ∀ v, g v ≠ 0 → |v| ≤ a) {α : ℝ} (h0 : 0 < α) (h1 : α < 1) :
    Tendsto (fun T : ℝ => (∫ t in (0 : ℝ)..T, ‖Zr g (α * Real.log T) t‖ ^ 2) / (T * (α * Real.log T))) atTop
      (𝓝 (∫ v : ℝ, ‖g v‖ ^ 2)) := tendsto_zero_sum_mean_sq_alpha hRH hg ha hsupp h0 h1
