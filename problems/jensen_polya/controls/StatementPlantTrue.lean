import JensenPolya

/-! SELF-PLANT for `controls/statement_plant.sh`: the eleven statements of `StatementPlant.lean` put
back to their true form, with the same proof terms. This file MUST elaborate with no error; it shows
each planted failure comes from the wrong statement, not from the proof term. -/

open Polynomial Complex JensenPolya
open scoped Nat

namespace StatementPlantTrue

theorem wrongTuran {α : ℕ → ℝ} {n : ℕ} (ha : α (n + 2) ≠ 0) :
    IsHyperbolic (jensenPoly α 2 n) ↔ α n * α (n + 2) ≤ α (n + 1) ^ 2 :=
  isHyperbolic_jensenPoly_two_iff ha

theorem onePlusXSqHyperbolic :
    ¬ IsHyperbolic (jensenPoly (fun j => if j = 1 then 0 else 1) 2 0) :=
  fun h => absurd ((isHyperbolic_jensenPoly_two_iff (by norm_num)).mp h) (by norm_num)

theorem wrongNormalization {z : ℂ} (h1 : z ≠ 1 / 2) (h2 : z ≠ -1 / 2) :
    HasSum (fun n => (xiGamma n : ℂ) * z ^ (2 * n) / (n ! : ℂ))
      ((-1 + 4 * z ^ 2) * completedRiemannZeta (1 / 2 + z)) :=
  hasSum_xiGamma h1 h2

theorem xiZeroFree (s : ℝ) : riemannXi s ≠ 0 :=
  riemannXi_ofReal_ne_zero s

theorem allZerosOnLine (hJ : ∀ d, IsHyperbolic (jensenPoly xiGamma d 0)) :
    ∀ s, riemannZeta s = 0 → (¬∃ n : ℕ, s = -2 * (n + 1)) → s ≠ 1 → s.re = 1 / 2 :=
  fun s hs ht h1 => riemannHypothesis_of_jensen hJ s hs (by assumption) (by assumption)

theorem shiftWithoutNonzero {α : ℕ → ℝ} {d n : ℕ} (h : IsHyperbolic (jensenPoly α (d + n) 0))
    (hne : jensenPoly α d n ≠ 0) :
    IsHyperbolic (jensenPoly α d n) :=
  isHyperbolic_jensenPoly_of_shift h (by assumption)

theorem converseWithoutRH (hRH : RiemannHypothesis) : ∀ d n, IsHyperbolic (jensenPoly xiGamma d n) :=
  isHyperbolic_jensenPoly_xiGamma_of_RH (by assumption)

theorem realRootedHyperbolic {α : ℕ → ℝ} {d n : ℕ} (h : RealRooted (jensenPoly α d n))
    (hne : α (n + d) ≠ 0) : IsHyperbolic (jensenPoly α d n) :=
  h.resolve_left (jensenPoly_ne_zero (by assumption))

theorem signWithoutRH (hRH : RiemannHypothesis) (m : ℕ) : 0 < xiGamma 0 * xiGamma m :=
  xiGamma_zero_mul_xiGamma_pos_of_RH (by assumption) m

theorem zerosPositive (hRH : RiemannHypothesis)
    (p : Complex.Hadamard.divisorZeroIndex₀ egfXi (Set.univ : Set ℂ)) :
    (Complex.Hadamard.divisorZeroIndex₀_val p).re < 0 :=
  egfXi_zero_re_neg_of_RH hRH p

theorem allNonzeroPastN (N : ℕ) : ∃ j, N < j ∧ xiGamma j ≠ 0 :=
  exists_gt_xiGamma_ne_zero N

end StatementPlantTrue
