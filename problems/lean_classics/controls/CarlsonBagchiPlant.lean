import LeanClassics.BagchiRecurrence
-- Control for Carlson / BagchiRecurrence: every example before "Positive controls" MUST fail
-- (lines pinned in controls/plant_carlson_bagchi.sh); the positive controls after it MUST NOT.
open Filter Set MeasureTheory LeanClassics.Density LeanClassics.Carlson LeanClassics.BagchiRecurrence
open LeanClassics.SBMGen LeanClassics.Abscissa

-- 1. N(σ, T) = o(T) at σ = 1/2 (false: at least half of the ~ (T/2π) log T zeros have Re ρ ≥ 1/2)
example : (fun T : ℝ => (Nsigma (1 / 2) 0 T : ℝ)) =o[atTop] fun T : ℝ => T :=
  Nsigma_isLittleO le_rfl
-- 2. the window mean square small on Re s = 1/2 (σ₁ = 1/2 is outside the hypothesis)
example : ∀ᶠ X : ℕ in atTop, ∃ T₁ : ℝ, ∀ T : ℝ, T₁ ≤ T → ∀ σ' ∈ Icc (1 / 2 : ℝ) 11,
    ∫ u in (T - 7)..(2 * T + 7), ‖LeanClassics.DensityHyp.fN X ((σ' : ℂ) + u * Complex.I)‖ ^ 2 ≤ 1 * T :=
  fN_window_small le_rfl one_pos
-- 3. c_n = 0 below N instead of below X (false: c_2 = 1 for N = 10, X = 2)
example : cf 10 2 2 = 0 := cf_eq_zero_of_lt (by norm_num) (by norm_num)
-- 4. the partial-sum bound at θ = 1 (false: 1 + 1/2 ≤ 2^0 / 0 = 0)
example : ∑ n ∈ Finset.range 2, ((n : ℝ) + 1) ^ (-(1 : ℝ)) ≤ (2 : ℝ) ^ (1 - 1 : ℝ) / (1 - 1) :=
  sum_rpow_neg_le one_pos le_rfl 2
-- 5. return times of density 2 in an empty strip (false: [0, T] has measure T)
example (K : Set ℂ) (hK : IsCompact K) (hKs : K ⊆ {s : ℂ | 1 < s.re ∧ s.re < 1}) :
    ∀ᶠ T in atTop, ENNReal.ofReal (2 * T) ≤ volume (returnSet K 1 T) :=
  by obtain ⟨c, hc, h⟩ := stronglyRecurrent_of_one_le le_rfl K hK hKs 1 one_pos; exact h
-- 6. dropping the max: strong recurrence on b < Re s < 1 gives Θ ≤ b for b < 1/2 (false: Θ ≥ 1/2)
example (h : StronglyRecurrent (1 / 4)) : ZeroFreeRight (1 / 4) :=
  zeroFreeRight_of_stronglyRecurrent h

-- Positive controls: the true statements, retyped
example {σ : ℝ} (hσ : 1 / 2 < σ) : (fun T : ℝ => (Nsigma σ 0 T : ℝ)) =o[atTop] fun T : ℝ => T :=
  Nsigma_isLittleO hσ
example {b : ℝ} (h : StronglyRecurrent b) : zeroAbscissa ≤ max b (1 / 2) :=
  zeroAbscissa_le_of_stronglyRecurrent h
example (h : StronglyRecurrent (1 / 2)) : RiemannHypothesis :=
  riemannHypothesis_of_stronglyRecurrent h
example {b : ℝ} (h : WeaklyRecurrent b) : ZeroFreeRight (max b (1 / 2)) :=
  zeroFreeRight_of_weaklyRecurrent h
example : StronglyRecurrent 1 := stronglyRecurrent_of_one_le le_rfl
