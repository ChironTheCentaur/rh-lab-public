import JensenPolya.Xi

/-!
# Sanity controls (proved, audited with the rest)

* The hypothesis of `im_eq_zero_of_jensen` can hold: for `α ≡ 1` (so `F(w) = e^w`) every
  `J^{d,0}_α = (X + 1)^d` is hyperbolic.
* The conclusion bites: for `α = (1, 0, 2, 0, 0, …)` (so `F(w) = 1 + w²`, zeros `±i`) the theorem
  itself rules out hyperbolicity of all `J^{d,0}_α`.
* `IsHyperbolic` discriminates: `X² + 1` is not hyperbolic, `X² − 1` is.
* `xiGamma 0 = 8 ξ(1/2)`.
-/

open Polynomial Complex
open scoped Nat

namespace JensenPolya.Controls

theorem jensenPoly_const_one (d : ℕ) : jensenPoly (fun _ => 1) d 0 = (X + 1) ^ d := by
  rw [add_pow, jensenPoly]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [one_pow, mul_one, mul_one, C_eq_natCast, mul_comm]

theorem isHyperbolic_jensenPoly_const_one (d : ℕ) : IsHyperbolic (jensenPoly (fun _ => 1) d 0) := by
  intro z hz
  rw [jensenPoly_const_one, map_pow, map_add, aeval_X, map_one] at hz
  have : z + 1 = 0 := pow_eq_zero_iff'.mp hz |>.1
  have hz' : z = -1 := by linear_combination this
  rw [hz']
  simp

/-- `α = (1, 0, 2, 0, 0, …)`, so that `∑ α(j) w^j / j! = 1 + w²`. -/
def onePlusSq (j : ℕ) : ℝ := if j = 0 then 1 else if j = 2 then 2 else 0

theorem onePlusSq_eq_zero {j : ℕ} (hj : j ∉ Finset.range 3) : onePlusSq j = 0 := by
  simp only [Finset.mem_range, not_lt] at hj
  simp [onePlusSq, show j ≠ 0 by omega, show j ≠ 2 by omega]

theorem egf_onePlusSq (w : ℂ) : egf onePlusSq w = 1 + w ^ 2 := by
  rw [egf, tsum_eq_sum (s := Finset.range 3) fun j hj => by simp [onePlusSq_eq_zero hj]]
  simp [Finset.sum_range_succ, onePlusSq]

theorem entireEgf_onePlusSq : EntireEgf onePlusSq := fun r _ =>
  summable_of_ne_finset_zero (s := Finset.range 3) fun j hj => by simp [onePlusSq_eq_zero hj]

theorem not_forall_isHyperbolic_onePlusSq :
    ¬ ∀ d, IsHyperbolic (jensenPoly onePlusSq d 0) := by
  intro h
  have him := im_eq_zero_of_jensen entireEgf_onePlusSq h ⟨0, by simp [egf_onePlusSq]⟩
    (w₀ := I) (by rw [egf_onePlusSq, I_sq]; ring)
  simp at him

theorem not_isHyperbolic_X_sq_add_one : ¬ IsHyperbolic (X ^ 2 + 1 : ℝ[X]) := by
  intro h
  have := h I (by simp)
  simp at this

theorem isHyperbolic_X_sq_sub_one : IsHyperbolic (X ^ 2 - 1 : ℝ[X]) := by
  intro z hz
  simp only [map_sub, map_pow, aeval_X, map_one] at hz
  have : (z - 1) * (z + 1) = 0 := by linear_combination hz
  rcases mul_eq_zero.mp this with h | h
  · rw [show z = 1 by linear_combination h]; simp
  · rw [show z = -1 by linear_combination h]; simp

theorem xiGamma_zero : xiGamma 0 = 8 * (riemannXi (1 / 2)).re := by
  simp [xiGamma, xiShift]

end JensenPolya.Controls
