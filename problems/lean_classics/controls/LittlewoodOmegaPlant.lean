import LeanClassics.LittlewoodOmega
-- Control for LittlewoodOmega: every example before "Positive controls" MUST fail (lines pinned in
-- controls/plant_littlewood_omega.sh); the positive controls after it MUST NOT. Each is a near miss.
open Complex Real Filter LeanClassics.LittlewoodOmega

-- 1. the ζ Ω-result with e^γ + ε (above the proved constant)
example {ε : ℝ} (hε : 0 < ε) : ∃ᶠ t in atTop,
    (Real.exp Real.eulerMascheroniConstant + ε) * Real.log (Real.log t) ≤ ‖riemannZeta (1 + t * I)‖ :=
  zeta_one_line_omega hε
-- 2. the ζ Ω-result with ε = 0
example : ∃ᶠ t in atTop,
    Real.exp Real.eulerMascheroniConstant * Real.log (Real.log t) ≤ ‖riemannZeta (1 + t * I)‖ := by
  simpa using zeta_one_line_omega (ε := 0) (by norm_num)
-- 3. "eventually" in place of "frequently"
example {ε : ℝ} (hε : 0 < ε) : ∀ᶠ t in atTop,
    (Real.exp Real.eulerMascheroniConstant - ε) * Real.log (Real.log t) ≤ ‖riemannZeta (1 + t * I)‖ :=
  zeta_one_line_omega hε
-- 4. the 1/ζ Ω-result with 12e^γ/π² (the RH upper constant) in place of 6e^γ/π²
example {ε : ℝ} (hε : 0 < ε) : ∃ᶠ t in atTop,
    (12 * Real.exp Real.eulerMascheroniConstant / π ^ 2 - ε) * Real.log (Real.log t) ≤
      ‖riemannZeta (1 + t * I)‖⁻¹ :=
  inv_zeta_one_line_omega hε
-- 5. log t in place of log log t
example {ε : ℝ} (hε : 0 < ε) : ∃ᶠ t in atTop,
    (Real.exp Real.eulerMascheroniConstant - ε) * Real.log t ≤ ‖riemannZeta (1 + t * I)‖ :=
  zeta_one_line_omega hε
-- 6. the σ > 1 statement with the sign w = 2
example {y M : ℕ} (hM : 1 ≤ M) {σ : ℝ} (hσ : 1 < σ) {η : ℝ} (hη : 0 < η) {T : ℝ}
    (hT : (4 / (σ - 1) + η) * (4 * (M : ℝ) ^ (Nat.primesBelow (y + 1)).card *
      Ybd M (Nat.primesBelow (y + 1))) < η * T) :
    ∃ t ∈ Set.Icc T (2 * T),
      ∑ p ∈ Nat.primesBelow (y + 1), 2 * (-Real.log (1 - 2 * (p : ℝ) ^ (-σ))) -
        4 * (1 + Real.log y) / M - 2 * η < 2 * Real.log ‖riemannZeta ((σ : ℂ) + t * I)‖ :=
  core_sigma hM (w := 2) (by norm_num) hσ hη hT
-- 7. the kernel mass with no error term
example (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) (M : ℕ) (hM : 1 ≤ M) {T : ℝ} (hT : 0 ≤ T) :
    (∫ t in T..2 * T, (Phi S M 1 t : ℂ)) = T := by
  have := mean_one M 1 hS (by norm_num) hM hT
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm this (norm_nonneg _)))
-- 8. the transfer with δ² in place of δ
example : ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 3 < t → ∀ δ : ℝ, 0 ≤ δ → δ ≤ 1 →
    ‖riemannZeta (((1 + δ : ℝ) : ℂ) + t * I) - riemannZeta (1 + t * I)‖ ≤
      C * Real.log t ^ 2 * δ ^ 2 :=
  transfer

-- Positive controls: the true statements, retyped
example {ε : ℝ} (hε : 0 < ε) : ∃ᶠ t in atTop,
    (Real.exp Real.eulerMascheroniConstant - ε) * Real.log (Real.log t) ≤ ‖riemannZeta (1 + t * I)‖ :=
  zeta_one_line_omega hε
example {ε : ℝ} (hε : 0 < ε) : ∃ᶠ t in atTop,
    (6 * Real.exp Real.eulerMascheroniConstant / π ^ 2 - ε) * Real.log (Real.log t) ≤
      ‖riemannZeta (1 + t * I)‖⁻¹ :=
  inv_zeta_one_line_omega hε
example {y M : ℕ} (hM : 1 ≤ M) {σ : ℝ} (hσ : 1 < σ) {η : ℝ} (hη : 0 < η) {T : ℝ}
    (hT : (4 / (σ - 1) + η) * (4 * (M : ℝ) ^ (Nat.primesBelow (y + 1)).card *
      Ybd M (Nat.primesBelow (y + 1))) < η * T) :
    ∃ t ∈ Set.Icc T (2 * T),
      ∑ p ∈ Nat.primesBelow (y + 1), -1 * (-Real.log (1 - -1 * (p : ℝ) ^ (-σ))) -
        4 * (1 + Real.log y) / M - 2 * η < -1 * Real.log ‖riemannZeta ((σ : ℂ) + t * I)‖ :=
  core_sigma hM (w := -1) (by norm_num) hσ hη hT
example (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) (M : ℕ) (hM : 1 ≤ M) {T : ℝ} (hT : 0 ≤ T) :
    ‖(∫ t in T..2 * T, (Phi S M 1 t : ℂ)) - T‖ ≤ 4 * (M : ℝ) ^ S.card * Ybd M S :=
  mean_one M 1 hS (by norm_num) hM hT
example : ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 3 < t → ∀ δ : ℝ, 0 ≤ δ → δ ≤ 1 →
    ‖riemannZeta (((1 + δ : ℝ) : ℂ) + t * I) - riemannZeta (1 + t * I)‖ ≤ C * Real.log t ^ 2 * δ :=
  transfer
