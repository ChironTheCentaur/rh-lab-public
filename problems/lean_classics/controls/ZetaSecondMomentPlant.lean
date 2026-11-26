import LeanClassics.ZetaSecondMoment
-- Control for ZetaSecondMoment: every example before "Positive controls" MUST fail (lines are pinned in
-- controls/plant_zeta_second_moment.sh); the positive controls after it MUST NOT.
open Complex Real Set Filter Asymptotics LeanClassics.ZetaSecondMoment

-- 1. main term 2 X log X
example : ∃ C : ℝ, ∀ X : ℝ, 3 ≤ X →
    |(∫ t in (1 : ℝ)..X, ‖riemannZeta (1 / 2 + t * I)‖ ^ 2) - 2 * X * Real.log X| ≤
      C * X * Real.sqrt (Real.log X) :=
  integral_norm_sq_zeta_half_sub_le
-- 2. error O(X) instead of O(X √(log X)) (true by Ingham, not proved here)
example : ∃ C : ℝ, ∀ X : ℝ, 3 ≤ X →
    |(∫ t in (1 : ℝ)..X, ‖riemannZeta (1 / 2 + t * I)‖ ^ 2) - X * Real.log X| ≤ C * X :=
  integral_norm_sq_zeta_half_sub_le
-- 3. main term (T/2π) log T
example : (fun T : ℝ => ∫ t in (0 : ℝ)..T, ‖riemannZeta (1 / 2 + t * I)‖ ^ 2) ~[atTop]
    fun T : ℝ => T * Real.log T / (2 * π) :=
  integral_norm_sq_zeta_half_isEquivalent
-- 4. the line Re s = 1/4
example : (fun T : ℝ => ∫ t in (0 : ℝ)..T, ‖riemannZeta (1 / 4 + t * I)‖ ^ 2) ~[atTop]
    fun T : ℝ => T * Real.log T :=
  integral_norm_sq_zeta_half_isEquivalent
-- 5. Montgomery–Vaughan with 13 instead of 26
example {ι : Type} [Fintype ι] [DecidableEq ι] (x : ι → ℂ)
    {freq δ : ι → ℝ} (hinj : Function.Injective freq) (hδ : ∀ r, 0 < δ r)
    (hsep : ∀ r s, r ≠ s → δ r ≤ |freq r - freq s|) {a b : ℝ} :
    |(∫ t in a..b, ‖∑ r, x r * cexp ((freq r : ℂ) * t * I)‖ ^ 2) - (b - a) * ∑ r, ‖x r‖ ^ 2| ≤
      13 * ∑ r, ‖x r‖ ^ 2 / δ r :=
  abs_integral_norm_sq_sum_sub_le x hinj hδ hsep
-- 6. Dirichlet polynomial with 26 N instead of 52 N
example {σ : ℝ} (hσ : 1 / 2 ≤ σ) (N : ℕ) (a b : ℝ) :
    |(∫ t in a..b, ‖∑ n ∈ Finset.range N, 1 / ((n : ℂ) + 1) ^ ((σ : ℂ) + t * I)‖ ^ 2) -
      (b - a) * ∑ n ∈ Finset.range N, ((n : ℝ) + 1) ^ (-(2 * σ))| ≤ 26 * N :=
  abs_integral_norm_sq_dirichlet_sub_le hσ N a b
-- 7. remainder mean square without the π term
example {X : ℝ} (hX : 1 ≤ X) : ∫ t in (1 : ℝ)..X, ‖E X t‖ ^ 2 ≤ 9 * X :=
  integral_norm_sq_E_le hX
-- 8. upper bound with 1/η in place of 1 + 1/η
example (a e : ℂ) {η : ℝ} (hη : 0 < η) :
    ‖a + e‖ ^ 2 ≤ (1 + η) * ‖a‖ ^ 2 + 1 / η * ‖e‖ ^ 2 :=
  (norm_add_sq_bounds a e hη).2

-- Positive controls: the shipped statements, retyped
example : ∃ C : ℝ, ∀ X : ℝ, 3 ≤ X →
    |(∫ t in (1 : ℝ)..X, ‖riemannZeta (1 / 2 + t * I)‖ ^ 2) - X * Real.log X| ≤
      C * X * Real.sqrt (Real.log X) :=
  integral_norm_sq_zeta_half_sub_le
example : ∃ C : ℝ, ∀ Y : ℝ, 3 ≤ Y →
    |(∫ u in (0 : ℝ)..Y, ‖riemannZeta (1 / 2 + u * I)‖ ^ 2) - Y * Real.log Y| ≤
      C * Y * Real.sqrt (Real.log Y) :=
  integral_zero_norm_sq_zeta_half_sub_le
example : (fun T : ℝ => ∫ t in (0 : ℝ)..T, ‖riemannZeta (1 / 2 + t * I)‖ ^ 2) ~[atTop]
    fun T : ℝ => T * Real.log T :=
  integral_norm_sq_zeta_half_isEquivalent
example {X : ℝ} (hX : 1 ≤ X) : ∫ t in (1 : ℝ)..X, ‖E X t‖ ^ 2 ≤ 3 * (3 + π) * X :=
  integral_norm_sq_E_le hX
example (a e : ℂ) {η : ℝ} (hη : 0 < η) :
    ‖a + e‖ ^ 2 ≤ (1 + η) * ‖a‖ ^ 2 + (1 + 1 / η) * ‖e‖ ^ 2 :=
  (norm_add_sq_bounds a e hη).2
