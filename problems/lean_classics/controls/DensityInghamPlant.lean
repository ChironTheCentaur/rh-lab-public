import LeanClassics.DensityIngham
-- Control for DensityIngham: every example before "Positive controls" MUST fail (lines are pinned in
-- controls/plant_densityingham.sh); the positive controls after it MUST NOT.
open Complex Real Set Filter Asymptotics LeanClassics.Density LeanClassics.DensityHyp
open LeanClassics.DensityIngham

-- 1. Ingham with 8/3 (needs mu = 1/6, not available)
example (σ : ℝ) {ε : ℝ} (hε : 0 < ε) :
    (fun T : ℝ => (Nsigma σ 0 T : ℝ)) =O[atTop] fun T : ℝ => T ^ (8 / 3 * (1 - σ) + ε) :=
  Nsigma_isBigO_ingham σ hε
-- 2. Ingham with no ε
example (σ : ℝ) :
    (fun T : ℝ => (Nsigma σ 0 T : ℝ)) =O[atTop] fun T : ℝ => T ^ (3 * (1 - σ)) :=
  Nsigma_isBigO_ingham σ one_pos
-- 3. μ-form with (1 + μ) instead of (1 + 2μ)
example {μ : ℝ} (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1 / 2)
    (hMu : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ t : ℝ, 3 ≤ |t| →
      ‖riemannZeta (1 / 2 + t * I)‖ ≤ C * |t| ^ (μ + ε)) (σ : ℝ) {ε : ℝ} (hε : 0 < ε) :
    (fun T : ℝ => (Nsigma σ 0 T : ℝ)) =O[atTop] fun T : ℝ => T ^ (2 * (1 + μ) * (1 - σ) + ε) :=
  Nsigma_isBigO_ingham_of_mu hμ0 hμ1 hMu σ hε
-- 4. right-line mean square with 26 S instead of 52 S
example {N : ℕ} (hN : 1 ≤ N) {δ α : ℝ} (hδ : 0 < δ) (hα : 1 + δ ≤ α) {a b : ℝ} (hab : a ≤ b) :
    ∫ t in a..b, ‖fN N ((α : ℂ) + t * I)‖ ^ 2 ≤ (b - a) * (Sd δ / N) + 26 * Sd δ :=
  integral_fN_right_le hN hδ hα hab
-- 5. right-line mean square on Re s = 1 (δ = 0)
example {N : ℕ} (hN : 1 ≤ N) {a b : ℝ} (hab : a ≤ b) :
    ∫ t in a..b, ‖fN N ((1 : ℂ) + t * I)‖ ^ 2 ≤ (b - a) * (Sd 0 / N) + 52 * Sd 0 :=
  integral_fN_right_le hN (le_refl 0) (by norm_num) hab
-- 6. coefficient bound |c_n| ≤ 1 instead of d(n)
example (N n : ℕ) : ‖cf N n‖ ≤ 1 :=
  norm_cf_le N n
-- 7. weight with T instead of T²
example {T A u : ℝ} (hT : 1 ≤ T) (hA1 : 1 ≤ A) (hA2 : A ≤ 2) :
    ‖(A : ℂ) + u * I - 1‖ ^ 2 * ‖gW (3 * T / 2) T ((A : ℂ) + u * I)‖ ^ 2 ≤ 8 * Real.exp 8 * T :=
  weight_le hT hA1 hA2
-- 8. Dirichlet series on Re s > 1/2
example {N : ℕ} (hN : 1 ≤ N) {s : ℂ} (hs : 1 / 2 < s.re) :
    HasSum (LSeries.term (cf N) s) (fN N s) :=
  hasSum_fN hN hs
-- 9. right-line window bound with T instead of T²
example {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) {T : ℝ} (hT : 14 ≤ T) (τ : ℝ) :
    ∫ t in (T - 7)..(2 * T + 7),
        ‖Fw ⌈T⌉₊ (3 * T / 2) T (((1 + δ : ℝ) : ℂ) + ((t : ℂ) + τ) * I)‖ ^ 2 ≤
      (432 * Real.exp 8 * Sd δ) * T :=
  J2_le_ingham hδ hδ1 hT τ

-- Positive controls
example (σ : ℝ) {ε : ℝ} (hε : 0 < ε) :
    (fun T : ℝ => (Nsigma σ 0 T : ℝ)) =O[atTop] fun T : ℝ => T ^ (3 * (1 - σ) + ε) :=
  Nsigma_isBigO_ingham σ hε
example {N : ℕ} (hN : 1 ≤ N) {δ α : ℝ} (hδ : 0 < δ) (hα : 1 + δ ≤ α) {a b : ℝ} (hab : a ≤ b) :
    ∫ t in a..b, ‖fN N ((α : ℂ) + t * I)‖ ^ 2 ≤ (b - a) * (Sd δ / N) + 52 * Sd δ :=
  integral_fN_right_le hN hδ hα hab
example (N n : ℕ) : ‖cf N n‖ ≤ (ArithmeticFunction.sigma 0 n : ℝ) :=
  norm_cf_le N n
