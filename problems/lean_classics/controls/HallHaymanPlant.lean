import LeanClassics.HallHayman
-- Control for HallHayman: every example before "Positive controls" MUST fail
-- (lines pinned in controls/plant_hall_hayman.sh); the positive controls after it MUST NOT.
open Filter Real LeanClassics.ZeroGaps LeanClassics.HallHayman

-- 1. window constant π/4 + ε (half of what is proved: π/2 + ε)
example {ε : ℝ} (hε : 0 < ε) : ∃ T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T → ∃ ρ : ℂ, riemannZeta ρ = 0 ∧ 0 < ρ.re ∧
    ρ.re < 1 ∧ T < ρ.im ∧ ρ.im ≤ T + (π / 4 + ε) / Real.log (Real.log (Real.log T)) :=
  riemannZeta_zero_in_window_hallHayman hε
-- 2. distance constant π/8 + ε (half of what is proved: π/4 + ε)
example {ε : ℝ} (hε : 0 < ε) : ∀ᶠ T in atTop, ∃ ρ : ℂ, riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧
    |ρ.im - T| ≤ (π / 8 + ε) / Real.log (Real.log (Real.log T)) :=
  eventually_zero_near_hallHayman hε
-- 3. the zero claimed on the critical line (the theorem gives only 0 < Re ρ < 1)
example {ε : ℝ} (hε : 0 < ε) : ∃ T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T → ∃ ρ : ℂ, riemannZeta ρ = 0 ∧
    ρ.re = 1 / 2 ∧ T < ρ.im ∧ ρ.im ≤ T + (π / 2 + ε) / Real.log (Real.log (Real.log T)) :=
  riemannZeta_zero_in_window_hallHayman hε
-- 4. the RH-strength rate (one log fewer)
example {ε : ℝ} (hε : 0 < ε) : ∃ T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T → ∃ ρ : ℂ, riemannZeta ρ = 0 ∧ 0 < ρ.re ∧
    ρ.re < 1 ∧ T < ρ.im ∧ ρ.im ≤ T + (π / 2 + ε) / Real.log (Real.log T) :=
  riemannZeta_zero_in_window_hallHayman hε
-- 5. ε = 0 allowed (the theorem needs ε > 0)
example : ∃ T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T → ∃ ρ : ℂ, riemannZeta ρ = 0 ∧ 0 < ρ.re ∧
    ρ.re < 1 ∧ T < ρ.im ∧ ρ.im ≤ T + (π / 2) / Real.log (Real.log (Real.log T)) :=
  riemannZeta_zero_in_window_hallHayman le_rfl
-- 6. the two-constants exponent doubled
example {f : ℂ → ℂ} {X h ε : ℝ} (hX : 0 < X) (hh : 0 < h) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hf : DiffContOnCl ℂ f (Set.Ioo 0 X ×ℂ Set.Ioo (-h) h))
    (hle : ∀ z ∈ (Set.Icc 0 X ×ℂ Set.Icc (-h) h), ‖f z‖ ≤ 1)
    (hright : ∀ y ∈ Set.Icc (-h) h, ‖f ((X : ℂ) + y * Complex.I)‖ ≤ ε) :
    ∀ z ∈ (Set.Icc 0 X ×ℂ Set.Icc (-h) h), ‖f z‖ ≤ ε ^ (2 * Hm X h z) :=
  siegel hX hh hε0 hε1 hf hle hright
-- 7. the majorant lower bound with 1/6 in place of 1/12
example {b η : ℝ} (hb0 : 0 < b) (hb : b ≤ 1 / 16) (hη : 0 < η) {z : ℂ}
    (hre1 : 1 / 4 - b / 2 ≤ z.re) (him : |z.im| ≤ b / 2) :
    Real.exp (-(π * (1 + 2 * η) / (4 * b))) / 6 ≤ Hm (3 / 4 + η) b z :=
  Hm_lower hb0 hb hη hre1 him
-- 8. the right-edge comparison reversed (|ζ'/ζ| at the farther line bounds the nearer one)
example {σ₀ σ : ℝ} (hσ₀ : 1 < σ₀) (hσ : σ₀ ≤ σ) (t : ℝ) :
    ‖deriv riemannZeta ((σ₀ : ℂ) + t * Complex.I) / riemannZeta ((σ₀ : ℂ) + t * Complex.I)‖ ≤
      ‖deriv riemannZeta (σ : ℂ) / riemannZeta (σ : ℂ)‖ :=
  norm_logDeriv_le_of_le hσ₀ hσ t

-- Positive controls: the true statements, retyped, are accepted.
example {ε : ℝ} (hε : 0 < ε) : ∃ T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T → ∃ ρ : ℂ, riemannZeta ρ = 0 ∧ 0 < ρ.re ∧
    ρ.re < 1 ∧ T < ρ.im ∧ ρ.im ≤ T + (π / 2 + ε) / Real.log (Real.log (Real.log T)) :=
  riemannZeta_zero_in_window_hallHayman hε
example {ε : ℝ} (hε : 0 < ε) : ∀ᶠ T in atTop, ∃ ρ : ℂ, riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧
    |ρ.im - T| ≤ (π / 4 + ε) / Real.log (Real.log (Real.log T)) :=
  eventually_zero_near_hallHayman hε
example {ε : ℝ} (hε : 0 < ε) : ∃ T₀ : ℝ, ∀ ρ : ℂ, riemannZeta ρ = 0 → 0 < ρ.re → ρ.re < 1 →
    T₀ ≤ ρ.im → ∃ ρ' : ℂ, riemannZeta ρ' = 0 ∧ 0 < ρ'.re ∧ ρ'.re < 1 ∧ ρ.im < ρ'.im ∧
      ρ'.im ≤ ρ.im + (π / 2 + ε) / Real.log (Real.log (Real.log ρ.im)) :=
  riemannZeta_zero_gap_hallHayman hε
example {b η : ℝ} (hb0 : 0 < b) (hb : b ≤ 1 / 16) (hη : 0 < η) {z : ℂ}
    (hre1 : 1 / 4 - b / 2 ≤ z.re) (him : |z.im| ≤ b / 2) :
    Real.exp (-(π * (1 + 2 * η) / (4 * b))) / 12 ≤ Hm (3 / 4 + η) b z :=
  Hm_lower hb0 hb hη hre1 him
