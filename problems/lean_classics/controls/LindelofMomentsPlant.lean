import LeanClassics.LindelofMoments
-- Control for LindelofMoments: every example before "Positive controls" MUST fail
-- (lines pinned in controls/plant_lindelof_moments.sh); the positive controls after it MUST NOT.
open Complex LeanClassics.LindelofMoments

-- 1. the iff with moments ≪ T^ε (the theorem has T^{1+ε})
example : (∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ t : ℝ, 3 ≤ |t| →
      ‖riemannZeta (1 / 2 + t * I)‖ ≤ C * |t| ^ ε) ↔
    (∀ k : ℕ, 0 < k → ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ T : ℝ, 1 ≤ T →
      ∫ t in (0 : ℝ)..T, ‖riemannZeta (1 / 2 + t * I)‖ ^ (2 * k) ≤ C * T ^ ε) := lindelof_iff_moments
-- 2. one moment gives exponent 1/(4k) + ε (the theorem has 1/(2k) + ε)
example {k : ℕ} (hk : 0 < k)
    (hmom : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ T : ℝ, 1 ≤ T →
      ∫ t in (0 : ℝ)..T, ‖riemannZeta (1 / 2 + t * I)‖ ^ (2 * k) ≤ C * T ^ (1 + ε))
    {ε : ℝ} (hε : 0 < ε) : ∃ C : ℝ, ∀ t : ℝ, 3 ≤ |t| →
      ‖riemannZeta (1 / 2 + t * I)‖ ≤ C * |t| ^ (1 / (4 * k) + ε) :=
  zeta_half_bound_of_moment hk hmom hε
-- 3. one moment gives exponent 1/(2k) with no ε
example {k : ℕ} (hk : 0 < k)
    (hmom : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ T : ℝ, 1 ≤ T →
      ∫ t in (0 : ℝ)..T, ‖riemannZeta (1 / 2 + t * I)‖ ^ (2 * k) ≤ C * T ^ (1 + ε)) :
    ∃ C : ℝ, ∀ t : ℝ, 3 ≤ |t| → ‖riemannZeta (1 / 2 + t * I)‖ ≤ C * |t| ^ (1 / (2 * k) : ℝ) :=
  zeta_half_bound_of_moment hk hmom one_pos
-- 4. the moment bounds without the Lindelöf hypothesis
example (k : ℕ) {ε : ℝ} (hε : 0 < ε) : ∃ C : ℝ, ∀ T : ℝ, 1 ≤ T →
    ∫ t in (0 : ℝ)..T, ‖riemannZeta (1 / 2 + t * I)‖ ^ (2 * k) ≤ C * T ^ (1 + ε) :=
  moments_of_lindelof k hε
-- 5. the line bound on Re s = 1/2 itself (δ = 0)
example {n : ℕ} {e C : ℝ} (he : 0 ≤ e)
    (hmom : ∀ T : ℝ, 1 ≤ T →
      ∫ t in (0 : ℝ)..T, ‖riemannZeta (1 / 2 + t * I)‖ ^ n ≤ C * T ^ (1 + e)) :
    ∃ C' : ℝ, ∀ t₀ : ℝ, 8 ≤ t₀ →
      ‖riemannZeta (((1 / 2 + 0 : ℝ) : ℂ) + t₀ * I)‖ ^ n ≤ C' * t₀ ^ (1 + e) :=
  line_bound_of_moment le_rfl (by norm_num) he hmom
-- 6. the Gaussian with + (y − b)² (false: x = a, y = b + 1)
example (x y a b : ℝ) :
    ‖cexp (((x : ℂ) + y * I - ((a : ℂ) + b * I)) ^ 2)‖ = Real.exp ((x - a) ^ 2 + (y - b) ^ 2) :=
  norm_gauss x y a b
-- 7. (a t)^n e^{−t²/4} ≤ (a/4)^n n! (false: n = 1, a = 1, t = 2)
example {a t : ℝ} (n : ℕ) (ha : 0 ≤ a) (ht : 1 ≤ t) :
    (a * t) ^ n * Real.exp (-(t ^ 2 / 4)) ≤ (a / 4) ^ n * n.factorial := pow_mul_exp_le n ha ht
-- 8. |ζ(−σ + it)| = |ζ(σ + it)| (false: σ = 2, t = 0)
example (σ t : ℝ) :
    ‖riemannZeta (((-σ : ℝ) : ℂ) + t * I)‖ = ‖riemannZeta ((σ : ℂ) + t * I)‖ := norm_zeta_neg σ t

-- Positive controls: the true statements, retyped
example : (∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ t : ℝ, 3 ≤ |t| →
      ‖riemannZeta (1 / 2 + t * I)‖ ≤ C * |t| ^ ε) ↔
    (∀ k : ℕ, 0 < k → ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ T : ℝ, 1 ≤ T →
      ∫ t in (0 : ℝ)..T, ‖riemannZeta (1 / 2 + t * I)‖ ^ (2 * k) ≤ C * T ^ (1 + ε)) :=
  lindelof_iff_moments
example {k : ℕ} (hk : 0 < k)
    (hmom : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ T : ℝ, 1 ≤ T →
      ∫ t in (0 : ℝ)..T, ‖riemannZeta (1 / 2 + t * I)‖ ^ (2 * k) ≤ C * T ^ (1 + ε))
    {ε : ℝ} (hε : 0 < ε) : ∃ C : ℝ, ∀ t : ℝ, 3 ≤ |t| →
      ‖riemannZeta (1 / 2 + t * I)‖ ≤ C * |t| ^ (1 / (2 * k) + ε) :=
  zeta_half_bound_of_moment hk hmom hε
example (hLH : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ t : ℝ, 3 ≤ |t| →
      ‖riemannZeta (1 / 2 + t * I)‖ ≤ C * |t| ^ ε) (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, ∀ T : ℝ, 1 ≤ T →
      ∫ t in (0 : ℝ)..T, ‖riemannZeta (1 / 2 + t * I)‖ ^ (2 * k) ≤ C * T ^ (1 + ε) :=
  moments_of_lindelof hLH k hε
example (x y a b : ℝ) :
    ‖cexp (((x : ℂ) + y * I - ((a : ℂ) + b * I)) ^ 2)‖ = Real.exp ((x - a) ^ 2 - (y - b) ^ 2) :=
  norm_gauss x y a b
example {a t : ℝ} (n : ℕ) (ha : 0 ≤ a) (ht : 1 ≤ t) :
    (a * t) ^ n * Real.exp (-(t ^ 2 / 4)) ≤ (4 * a) ^ n * n.factorial := pow_mul_exp_le n ha ht
example (σ t : ℝ) :
    ‖riemannZeta ((σ : ℂ) + (-t : ℝ) * I)‖ = ‖riemannZeta ((σ : ℂ) + t * I)‖ := norm_zeta_neg σ t
