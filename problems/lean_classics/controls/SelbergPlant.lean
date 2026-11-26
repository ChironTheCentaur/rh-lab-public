import LeanClassics.Selberg
-- Control for Selberg*: every example before "Positive controls" MUST fail
-- (lines pinned in controls/plant_selberg.sh); the positive controls after it MUST NOT.
open MeasureTheory Set LeanClassics.Selberg

-- 1. log(2/δ) to the first power (the theorem has log²)
example (hRH : RiemannHypothesis) : ∃ K : ℝ, 0 ≤ K ∧ ∀ X δ : ℝ, 0 < δ → δ ≤ 1 → 1 ≤ δ * X →
    ∫ x in X..2 * X, (Chebyshev.psi (x + δ * x) - Chebyshev.psi x - δ * x) ^ 2
      ≤ K * δ * X ^ 2 * Real.log (2 / δ) := selberg_mean_square hRH
-- 2. δ² in place of δ
example (hRH : RiemannHypothesis) : ∃ K : ℝ, 0 ≤ K ∧ ∀ X δ : ℝ, 0 < δ → δ ≤ 1 → 1 ≤ δ * X →
    ∫ x in X..2 * X, (Chebyshev.psi (x + δ * x) - Chebyshev.psi x - δ * x) ^ 2
      ≤ K * δ ^ 2 * X ^ 2 * Real.log (2 / δ) ^ 2 := selberg_mean_square hRH
-- 3. unconditional (no RH hypothesis)
example : ∃ K : ℝ, 0 ≤ K ∧ ∀ X δ : ℝ, 0 < δ → δ ≤ 1 → 1 ≤ δ * X →
    ∫ x in X..2 * X, (Chebyshev.psi (x + δ * x) - Chebyshev.psi x - δ * x) ^ 2
      ≤ K * δ * X ^ 2 * Real.log (2 / δ) ^ 2 := selberg_mean_square
-- 4. the corollary with log(4X) to the first power
example (hRH : RiemannHypothesis) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ X H : ℝ, 1 ≤ X → 16 * Real.log (4 * X) ^ 2 ≤ H → H ≤ Real.sqrt X →
      volume {x ∈ Ioc X (2 * X) | ∀ p : ℕ, p.Prime → ¬ (x < p ∧ (p : ℝ) ≤ x + H)}
        ≤ ENNReal.ofReal (K * X * Real.log (4 * X) / H) := volume_no_prime_le hRH
-- 5. the corollary down to H ≥ 16 log(4X)
example (hRH : RiemannHypothesis) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ X H : ℝ, 1 ≤ X → 16 * Real.log (4 * X) ≤ H → H ≤ Real.sqrt X →
      volume {x ∈ Ioc X (2 * X) | ∀ p : ℕ, p.Prime → ¬ (x < p ∧ (p : ℝ) ≤ x + H)}
        ≤ ENNReal.ofReal (K * X * Real.log (4 * X) ^ 2 / H) := volume_no_prime_le hRH
-- 6. ψ(y) − ψ(x) ≤ (y − x) log y (false: x = 1.9, y = 2)
example {x y : ℝ} (hx : 1 ≤ x) (hxy : x ≤ y) :
    Chebyshev.psi y - Chebyshev.psi x ≤ (y - x) * Real.log y := psi_sub_le hx hxy
-- 7. root gap 1/4 (false: y = x + √x, n = 2 gives about 1/2)
example {x y : ℝ} (hx : 1 ≤ x) (hxy : x ≤ y) (hyx : y - x ≤ Real.sqrt x) {n : ℕ} (hn : 2 ≤ n) :
    y ^ ((1 : ℝ) / n) - x ^ ((1 : ℝ) / n) ≤ 1 / 4 := rpow_inv_sub_le hx hxy hyx hn
-- 8. change of variables with 2X² (it needs (2X)² = 4X²)
example {F : ℝ → ℝ} (hF : Continuous F) (hF0 : ∀ u, 0 ≤ F u) {X : ℝ} (hX : 0 < X) :
    ∫ x in X..2 * X, x * F (Real.log x) ≤ 2 * X ^ 2 * ∫ u in Real.log X..Real.log X + 3 / 2, F u :=
  integral_mul_comp_log_le hF hF0 hX
-- 9. main-term lower bound e^q − e^p (it is e^q − e^{p+η})
example {p q η : ℝ} (hη : 0 < η) (hpq : p ≤ q) (hpq' : p + η ≤ q) :
    Real.exp q - Real.exp p ≤ ∫ v, Real.exp v * Bw p q η v := (main_bounds hη hpq hpq').1

-- Positive controls: the true statements, retyped
example (hRH : RiemannHypothesis) : ∃ K : ℝ, 0 ≤ K ∧ ∀ X δ : ℝ, 0 < δ → δ ≤ 1 → 1 ≤ δ * X →
    ∫ x in X..2 * X, (Chebyshev.psi (x + δ * x) - Chebyshev.psi x - δ * x) ^ 2
      ≤ K * δ * X ^ 2 * Real.log (2 / δ) ^ 2 := selberg_mean_square hRH
example (hRH : RiemannHypothesis) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ X H : ℝ, 1 ≤ X → 16 * Real.log (4 * X) ^ 2 ≤ H → H ≤ Real.sqrt X →
      volume {x ∈ Ioc X (2 * X) | ∀ p : ℕ, p.Prime → ¬ (x < p ∧ (p : ℝ) ≤ x + H)}
        ≤ ENNReal.ofReal (K * X * Real.log (4 * X) ^ 2 / H) := volume_no_prime_le hRH
example {x y : ℝ} (hx : 1 ≤ x) (hxy : x ≤ y) :
    Chebyshev.psi y - Chebyshev.psi x ≤ (y - x + 1) * Real.log y := psi_sub_le hx hxy
example {x y : ℝ} (hx : 1 ≤ x) (hxy : x ≤ y) (hyx : y - x ≤ Real.sqrt x) {n : ℕ} (hn : 2 ≤ n) :
    y ^ ((1 : ℝ) / n) - x ^ ((1 : ℝ) / n) ≤ 1 := rpow_inv_sub_le hx hxy hyx hn
example {F : ℝ → ℝ} (hF : Continuous F) (hF0 : ∀ u, 0 ≤ F u) {X : ℝ} (hX : 0 < X) :
    ∫ x in X..2 * X, x * F (Real.log x) ≤ 4 * X ^ 2 * ∫ u in Real.log X..Real.log X + 3 / 2, F u :=
  integral_mul_comp_log_le hF hF0 hX
example {p q η : ℝ} (hη : 0 < η) (hpq : p ≤ q) (hpq' : p + η ≤ q) :
    Real.exp q - Real.exp (p + η) ≤ ∫ v, Real.exp v * Bw p q η v := (main_bounds hη hpq hpq').1
