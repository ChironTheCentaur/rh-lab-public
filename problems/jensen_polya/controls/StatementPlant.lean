import JensenPolya

/-! PLANTED CONTROL: each theorem below reuses a real proof on a wrong statement and MUST fail to
elaborate. `controls/statement_plant.sh` checks that `lean` reports at least one error inside each
planted theorem (compared as a set of theorem names) and none outside them.
-/

open Polynomial Complex JensenPolya
open scoped Nat

namespace StatementPlant

/-- Turán inequality reversed. -/
theorem wrongTuran {α : ℕ → ℝ} {n : ℕ} (ha : α (n + 2) ≠ 0) :
    IsHyperbolic (jensenPoly α 2 n) ↔ α (n + 1) ^ 2 ≤ α n * α (n + 2) :=
  isHyperbolic_jensenPoly_two_iff ha

/-- `1 + X²` claimed hyperbolic through the Turán criterion. -/
theorem onePlusXSqHyperbolic :
    IsHyperbolic (jensenPoly (fun j => if j = 1 then 0 else 1) 2 0) :=
  (isHyperbolic_jensenPoly_two_iff (by norm_num)).mpr (by norm_num)

/-- GORZ eq. (1) with `1 + 4z²` in place of `−1 + 4z²`. -/
theorem wrongNormalization {z : ℂ} (h1 : z ≠ 1 / 2) (h2 : z ≠ -1 / 2) :
    HasSum (fun n => (xiGamma n : ℂ) * z ^ (2 * n) / (n ! : ℂ))
      ((1 + 4 * z ^ 2) * completedRiemannZeta (1 / 2 + z)) :=
  hasSum_xiGamma h1 h2

/-- `ξ` claimed zero-free everywhere, from the real-axis statement. -/
theorem xiZeroFree (s : ℂ) : riemannXi s ≠ 0 :=
  riemannXi_ofReal_ne_zero s

/-- Conclusion strengthened to every zero of `ζ` (trivial zeros included). -/
theorem allZerosOnLine (hJ : ∀ d, IsHyperbolic (jensenPoly xiGamma d 0)) :
    ∀ s, riemannZeta s = 0 → s.re = 1 / 2 :=
  fun s hs => riemannHypothesis_of_jensen hJ s hs (by assumption) (by assumption)

/-- The shift reduction without the nonvanishing hypothesis. -/
theorem shiftWithoutNonzero {α : ℕ → ℝ} {d n : ℕ} (h : IsHyperbolic (jensenPoly α (d + n) 0)) :
    IsHyperbolic (jensenPoly α d n) :=
  isHyperbolic_jensenPoly_of_shift h (by assumption)

/-- The converse without its hypothesis RH. -/
theorem converseWithoutRH : ∀ d n, IsHyperbolic (jensenPoly xiGamma d n) :=
  isHyperbolic_jensenPoly_xiGamma_of_RH (by assumption)

/-- Real-rooted upgraded to hyperbolic without the nonvanishing of the top coefficient. -/
theorem realRootedHyperbolic {α : ℕ → ℝ} {d n : ℕ} (h : RealRooted (jensenPoly α d n)) :
    IsHyperbolic (jensenPoly α d n) :=
  h.resolve_left (jensenPoly_ne_zero (by assumption))

/-- The sign statement for `γ` without RH. -/
theorem signWithoutRH (m : ℕ) : 0 < xiGamma 0 * xiGamma m :=
  xiGamma_zero_mul_xiGamma_pos_of_RH (by assumption) m

/-- The zeros of `F` claimed positive under RH. -/
theorem zerosPositive (hRH : RiemannHypothesis)
    (p : Complex.Hadamard.divisorZeroIndex₀ egfXi (Set.univ : Set ℂ)) :
    0 < (Complex.Hadamard.divisorZeroIndex₀_val p).re :=
  egfXi_zero_re_neg_of_RH hRH p

/-- Growth lemma strengthened to "every `γ(j)` past `N` is nonzero". -/
theorem allNonzeroPastN (N : ℕ) : ∀ j, N < j → xiGamma j ≠ 0 :=
  exists_gt_xiGamma_ne_zero N

end StatementPlant
