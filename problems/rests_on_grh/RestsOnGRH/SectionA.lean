import LeanClassics
import LeanClassics.SBoundGaps
import Main

/-!
# Section A: analytic RH ⇒ X theorems, resting on grh-lean (RESTS_ON_GRH)

Each theorem applies a LeanClassics `RiemannHypothesis → X` theorem to grh-lean's `riemannHypothesis`. Statements
are copied from the conditional theorems with `hRH` removed; hypotheses other than RH (e.g. `ELI2`) are kept.
-/

open Filter Topology Asymptotics Complex

namespace RestsOnGRH

section
open LeanClassics.PiSharp
theorem theta_sharp_global_onGRH :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 2 ≤ t →
      |Chebyshev.theta t - t| ≤ C * (Real.sqrt t * Real.log t ^ 2) :=
  LeanClassics.PiSharp.theta_sharp_global riemannHypothesis
end

section
open LeanClassics.Cramer
theorem exists_prime_between_onGRH :
    ∃ C : ℝ, ∀ᶠ x : ℝ in atTop, ∃ p : ℕ, p.Prime ∧ x < p ∧
      (p : ℝ) ≤ x + C * (Real.sqrt x * Real.log x) :=
  LeanClassics.Cramer.exists_prime_between_of_riemannHypothesis riemannHypothesis
end

section
open LeanClassics.Selberg
theorem selberg_mean_square_onGRH :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ X δ : ℝ, 0 < δ → δ ≤ 1 → 1 ≤ δ * X →
      ∫ x in X..2 * X, (Chebyshev.psi (x + δ * x) - Chebyshev.psi x - δ * x) ^ 2
        ≤ K * δ * X ^ 2 * Real.log (2 / δ) ^ 2 :=
  LeanClassics.Selberg.selberg_mean_square riemannHypothesis
end

section
open LeanClassics.SBound
theorem S_bound_onGRH : ∃ C T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T →
    riemannZeta (1 / 2 + T * I) ≠ 0 → |S T| ≤ C * (Real.log T / Real.log (Real.log T)) :=
  LeanClassics.SBound.S_bound riemannHypothesis

theorem riemannHypothesis_S_bound_onGRH : ∃ C T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T →
    riemannZeta (1 / 2 + T * I) ≠ 0 →
    |(I * (∫ t in (0 : ℝ)..T, deriv riemannZeta (2 + t * I) / riemannZeta (2 + t * I))
      - ∫ σ in (1 / 2 : ℝ)..2, deriv riemannZeta (σ + T * I) / riemannZeta (σ + T * I)).im
        / Real.pi| ≤ C * (Real.log T / Real.log (Real.log T)) :=
  LeanClassics.SBound.riemannHypothesis_S_bound riemannHypothesis

theorem S_isBigO_onGRH :
    S =O[atTop ⊓ 𝓟 {T : ℝ | riemannZeta (1 / 2 + T * I) ≠ 0}]
      fun T => Real.log T / Real.log (Real.log T) :=
  LeanClassics.SBound.S_isBigO riemannHypothesis

/-- Littlewood (1924), resting on grh-lean: gaps between zeta zeros are `O(1 / log log T)`. -/
theorem zero_gap_onGRH : ∃ A T₀ : ℝ, 0 < A ∧ ∀ T : ℝ, T₀ ≤ T →
    ∃ ρ : ℂ, riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ T < ρ.im ∧
      ρ.im ≤ T + A / Real.log (Real.log T) :=
  LeanClassics.SBound.zero_gap riemannHypothesis
end

section
open LeanClassics.MertensFirstRH
theorem sum_log_prime_div_onGRH {ε : ℝ} (hε : 0 < ε) :
    (fun N : ℕ => ∑ p ∈ Finset.Icc 1 N with p.Prime, Real.log p / p - Real.log N - E) =O[atTop]
      fun N : ℕ => (N : ℝ) ^ (-(1 : ℝ) / 2 + ε) :=
  LeanClassics.MertensFirstRH.sum_log_prime_div_of_riemannHypothesis riemannHypothesis hε
end

section
open LeanClassics.MertensSecondRH
theorem sum_inv_prime_onGRH {ε : ℝ} (hε : 0 < ε) :
    (fun x : ℝ => P x - Real.log (Real.log x) - B) =O[atTop]
      fun x : ℝ => x ^ (-(1 : ℝ) / 2 + ε) :=
  LeanClassics.MertensSecondRH.sum_inv_prime_of_riemannHypothesis riemannHypothesis hε
end

section
open LeanClassics.MertensThirdRH
theorem log_prod_onGRH : ∀ ε : ℝ, 0 < ε →
      (fun x : ℝ => Real.log (Q x) - Real.log (Real.log x) - Real.eulerMascheroniConstant)
        =O[atTop] fun x : ℝ => x ^ (-(1 : ℝ) / 2 + ε) :=
  LeanClassics.MertensThirdRH.riemannHypothesis_iff_log_prod.1 riemannHypothesis

theorem prod_onGRH : ∀ ε : ℝ, 0 < ε →
      (fun x : ℝ => Q x / (Real.exp Real.eulerMascheroniConstant * Real.log x) - 1)
        =O[atTop] fun x : ℝ => x ^ (-(1 : ℝ) / 2 + ε) :=
  LeanClassics.MertensThirdRH.riemannHypothesis_iff_prod.1 riemannHypothesis
end

section
open LeanClassics.LiouvilleRH ArithmeticFunction
theorem liouville_bound_onGRH : ∀ ε : ℝ, 0 < ε →
      (fun N : ℕ => ∑ n ∈ Finset.Icc 1 N, (liouville n : ℝ)) =O[atTop]
        fun N : ℕ => (N : ℝ) ^ ((1 : ℝ) / 2 + ε) :=
  LeanClassics.LiouvilleRH.riemannHypothesis_iff_liouville_bound.1 riemannHypothesis
end

section
open LeanClassics.MoebiusDivN
theorem sum_moebius_div_isBigO_onGRH {ε : ℝ} (hε : 0 < ε) :
    m =O[atTop] fun N : ℕ => (N : ℝ) ^ (-(1 : ℝ) / 2 + ε) :=
  LeanClassics.MoebiusDivN.sum_moebius_div_isBigO_of_riemannHypothesis riemannHypothesis hε
end

section
theorem zeta_and_inv_bound_onGRH {σ : ℝ} (hσ : 1 / 2 < σ) (hσ1 : σ ≤ 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, ∀ t : ℝ, 3 ≤ |t| →
      ‖riemannZeta (σ + t * I)‖ ≤ C * |t| ^ ε ∧ ‖riemannZeta (σ + t * I)‖⁻¹ ≤ C * |t| ^ ε :=
  LeanClassics.RHZetaBounds.zeta_and_inv_bound_of_riemannHypothesis riemannHypothesis hσ hσ1 hε

theorem logDeriv_bound_onGRH {σ : ℝ} (hσ : 1 / 2 < σ) (hσ1 : σ < 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ C T : ℝ, ∀ t : ℝ, T ≤ t →
      ‖deriv riemannZeta ((σ : ℂ) + t * I) / riemannZeta ((σ : ℂ) + t * I)‖ ≤
        C * Real.log t ^ (2 - 2 * σ + ε) :=
  LeanClassics.RHLogDeriv.logDeriv_bound_of_riemannHypothesis riemannHypothesis hσ hσ1 hε

theorem log_variation_onGRH {σ : ℝ} (hσ : 1 / 2 < σ) (hσ1 : σ < 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ C T : ℝ, ∀ t : ℝ, T ≤ t →
      ∃ L : ℝ → ℂ, ContinuousOn L (Set.Icc σ 2) ∧
        (∀ u ∈ Set.Icc σ 2, Complex.exp (L u) = riemannZeta ((u : ℂ) + t * I)) ∧
        ‖L σ - L 2‖ ≤ C * Real.log t ^ (2 - 2 * σ + ε) :=
  LeanClassics.RHArgBound.log_variation_of_riemannHypothesis riemannHypothesis hσ hσ1 hε

theorem zeta_one_line_onGRH :
    ∃ C T : ℝ, ∀ t : ℝ, T ≤ t →
      ‖riemannZeta (1 + t * I)‖ ≤ C * Real.log (Real.log t) ∧
        ‖riemannZeta (1 + t * I)‖⁻¹ ≤ C * Real.log (Real.log t) :=
  LeanClassics.LittlewoodOne.zeta_one_line_of_riemannHypothesis riemannHypothesis
end

section
open LeanClassics.Density
theorem Nsigma_eq_zero_onGRH {σ : ℝ} (hσ : 1 / 2 < σ) (T₁ T₂ : ℝ) : Nsigma σ T₁ T₂ = 0 :=
  LeanClassics.Density.Nsigma_eq_zero_of_riemannHypothesis riemannHypothesis hσ T₁ T₂
end

section
open LeanClassics.SquarefreeRH Finset Real
theorem card_squarefree_sub_le_onGRH :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ N : ℕ, 1 ≤ N →
      |((((Ioc 0 N).filter Squarefree).card : ℕ) : ℝ) - 6 * N / π ^ 2| ≤
        C * (N : ℝ) ^ ((2 : ℝ) / 5 + ε) :=
  LeanClassics.SquarefreeRH.card_squarefree_sub_le_of_RH riemannHypothesis
end

section
open LeanClassics.PiLiIngham
open LeanClassics.PiLiOmegaPM (Li)
theorem frequently_Li_add_lt_primeCounting_onGRH (a : ℝ) :
    ∃ᶠ n : ℕ in atTop, Li n + a < Nat.primeCounting n :=
  LeanClassics.PiLiIngham.frequently_Li_add_lt_primeCounting_of_RH riemannHypothesis a

theorem frequently_Li_lt_primeCounting_onGRH :
    ∃ᶠ n : ℕ in atTop, Li n < Nat.primeCounting n :=
  LeanClassics.PiLiIngham.frequently_Li_lt_primeCounting_of_RH riemannHypothesis
end

section
open LeanClassics.PiLiSqrt
open LeanClassics.PiLiOmegaPM (Li)
theorem frequently_Li_add_sqrt_lt_primeCounting_onGRH (K : ℝ) :
    ∃ᶠ n : ℕ in atTop, Li n + K * √(n : ℝ) / Real.log n < Nat.primeCounting n :=
  LeanClassics.PiLiSqrt.frequently_Li_add_sqrt_lt_primeCounting_of_RH riemannHypothesis K

theorem frequently_primeCounting_lt_Li_sub_sqrt_onGRH (K : ℝ) :
    ∃ᶠ n : ℕ in atTop, (Nat.primeCounting n : ℝ) < Li n - K * √(n : ℝ) / Real.log n :=
  LeanClassics.PiLiSqrt.frequently_primeCounting_lt_Li_sub_sqrt_of_RH riemannHypothesis K
end

section
open LeanClassics.PiLiRate
open LeanClassics.PiLiOmegaPM (Li)
theorem frequently_rate_onGRH :
    ∃ᶠ n : ℕ in atTop, Li n + κc n * √(n : ℝ) / Real.log n < Nat.primeCounting n :=
  LeanClassics.PiLiRate.frequently_rate_of_RH riemannHypothesis
end

section
open LeanClassics.PiLiRateLower
open LeanClassics.PiLiOmegaPM (Li)
open LeanClassics.PiLiRate (κc)
theorem frequently_rate_lower_onGRH :
    ∃ᶠ n : ℕ in atTop, (Nat.primeCounting n : ℝ) < Li n - κc n * √(n : ℝ) / Real.log n :=
  LeanClassics.PiLiRateLower.frequently_rate_lower_of_RH riemannHypothesis
end

section
open LeanClassics.LittlewoodELI LeanClassics.LittlewoodELI2
open LeanClassics.LittlewoodBigO (lll)
/-- Keeps Littlewood's `ELI2` hypothesis: only RH is discharged. -/
theorem exists_theta_gt_rate_sq_onGRH (hE : ELI2) :
    ∃ c : ℝ, 0 < c ∧ ∃ᶠ t : ℝ in atTop, t + c * lll t ^ 2 * √t < Chebyshev.theta t :=
  LeanClassics.LittlewoodELI2.exists_theta_gt_rate_sq_of_RH riemannHypothesis hE
end

section
open LeanClassics.LittlewoodELI LeanClassics.LittlewoodELI2 LeanClassics.LittlewoodELI3
open LeanClassics.LittlewoodBigO (lll)
/-- Keeps Littlewood's `ELI2` hypothesis: only RH is discharged. -/
theorem exists_theta_lt_rate_sq_onGRH (hE : ELI2) :
    ∃ c : ℝ, 0 < c ∧ ∃ᶠ t : ℝ in atTop, Chebyshev.theta t < t - c * lll t ^ 2 * √t :=
  LeanClassics.LittlewoodELI3.exists_theta_lt_rate_sq_of_RH riemannHypothesis hE
end

section
open LeanClassics.LittlewoodELI LeanClassics.LittlewoodELI2 LeanClassics.SharpLittlewood Real
open LeanClassics.LittlewoodBigO (lll)
/-- Keeps the `ELI2At A` hypothesis: only RH is discharged. -/
theorem theta_gt_rate_sq_sharp_onGRH {A : ℕ} (hE : ELI2At A) {c : ℝ}
    (hc0 : 0 ≤ c) (hc : c < 1 / (4 * π * ((max A 2 : ℕ) : ℝ) ^ 2)) :
    ∃ᶠ t : ℝ in atTop, t + c * lll t ^ 2 * √t < Chebyshev.theta t :=
  LeanClassics.SharpLittlewood.theta_gt_rate_sq_sharp_of_RH riemannHypothesis hE hc0 hc
end

section
open LeanClassics.NymanLower Set
theorem nymanWeighted_exponent_onGRH {σ : ℝ} (hσ : 1 / 2 < σ)
    (hσ1 : σ < 1) {η : ℝ} (hη : 0 < η) :
    ∃ κ : ℝ, 0 < κ ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ M : ℕ, 1 ≤ M →
      (∃ c : Fin M → ℂ, ∑ k : Fin M, c k * ((1 / ((k : ℝ) + 1) : ℝ) : ℂ) = 0 ∧
        ∫ x in Ioc (0 : ℝ) 1,
          ‖1 - ∑ k : Fin M, c k * ((Int.fract ((1 / ((k : ℝ) + 1)) / x) : ℝ) : ℂ)‖ ^ 2 *
            x ^ (2 * σ - 1) ≤ C * (M : ℝ) ^ (-(2 * σ - 1 - η))) ∧
      (∀ c : Fin M → ℂ, ∑ k : Fin M, c k * ((1 / ((k : ℝ) + 1) : ℝ) : ℂ) = 0 →
        κ * (M : ℝ) ^ (-(2 * σ - 1 + η)) ≤
          ∫ x in Ioc (0 : ℝ) 1,
            ‖1 - ∑ k : Fin M, c k * ((Int.fract ((1 / ((k : ℝ) + 1)) / x) : ℝ) : ℂ)‖ ^ 2 *
              x ^ (2 * σ - 1)) :=
  LeanClassics.NymanLower.nymanWeighted_exponent_of_RH riemannHypothesis hσ hσ1 hη
end

end RestsOnGRH
