import LeanClassics.OffLineZero
-- Control for OffLineZero and Li.exists_liCoeff_le_neg_pow_ge: every example before "Positive controls" MUST fail
-- (lines pinned in controls/plant_offline_zero.sh); the positive controls after it MUST NOT.
open LeanClassics LeanClassics.ZeroSum LeanClassics.Li LeanClassics.Abscissa LeanClassics.OffLine LeanClassics.SBMGen

-- 1. Li rate with constant 1/2 instead of 1/4
example (ρ : StripZero) (h : 1 / 2 < ρ.1.re) : ∀ L : ℕ, ∃ n ≥ L, liCoeff n ≤ -(liRate ρ ^ n / 2) := liCoeff_le_neg_liRate_pow ρ h
-- 2. rate > 1 on the line itself
example (ρ : StripZero) (h : 1 / 2 ≤ ρ.1.re) : 1 < liRate ρ := one_lt_liRate ρ h
-- 3. rate identity without the square
example (ρ : StripZero) : liRate ρ = 1 + (2 * ρ.1.re - 1) / ((1 - ρ.1.re) ^ 2 + ρ.1.im ^ 2) := liRate_sq ρ
-- 4. class empty iff every zero is strictly left of the line
example : RiemannHypothesis ↔ ∀ ρ : StripZero, ρ.1.re < 1 / 2 := riemannHypothesis_iff_forall_re_le_half
-- 5. a zero right of the line b = Re ρ itself
example (ρ : StripZero) : ¬ZeroFreeRight ρ.1.re := not_zeroFreeRight ρ le_rfl
-- 6. von Koch row failing at b = Re ρ
example (ρ : StripZero) {b : ℝ} (hb : b ≤ ρ.1.re) : ¬∀ ε > 0, (fun x : ℝ => Chebyshev.psi x - x) =O[Filter.atTop] fun x : ℝ => x ^ (b + ε) := not_psi_row ρ hb
-- 7. Li bound with M strictly above the zero's own rate
example {ρ₀ : StripZero} (h₀ : ρ₀.1.re < 1 / 2) : ∃ M : ℝ, 1 < M ∧ ‖1 - 1 / ρ₀.1‖ < M ∧ ∀ L : ℕ, ∃ n ≥ L, liCoeff n ≤ -(M ^ n / 4) := exists_liCoeff_le_neg_pow_ge h₀
-- 8. Θ strictly above Re ρ
example (ρ : StripZero) : ρ.1.re < zeroAbscissa := re_le_zeroAbscissa ρ

-- Positive controls (retyped true statements)
example (ρ : StripZero) (h : 1 / 2 < ρ.1.re) : ∀ L : ℕ, ∃ n ≥ L, liCoeff n ≤ -(liRate ρ ^ n / 4) := liCoeff_le_neg_liRate_pow ρ h
example (ρ : StripZero) (h : 1 / 2 < ρ.1.re) : 1 < liRate ρ := one_lt_liRate ρ h
example : RiemannHypothesis ↔ ∀ ρ : StripZero, ρ.1.re ≤ 1 / 2 := riemannHypothesis_iff_forall_re_le_half
example (ρ : StripZero) {b : ℝ} (hb : b < ρ.1.re) : ¬ZeroFreeRight b := not_zeroFreeRight ρ hb
