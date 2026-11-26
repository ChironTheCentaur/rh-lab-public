import LeanClassics.LiouvilleRH

open Filter Asymptotics
open scoped ArithmeticFunction.Moebius
open ArithmeticFunction (liouville)

/-!
# The Mertens and Pólya-type bounds imply RH

* `riemannHypothesis_of_mertens_conjecture`: if `|M(N)| ≤ C √N` for all `N` (Mertens' conjecture,
  in its weak form with a constant; the form with C = 1 is false, Odlyzko–te Riele 1985), RH holds.
* `riemannHypothesis_of_liouville_sqrt_bound`: the same for Liouville's `L(N)`.

Both are Littlewood's criterion (`MertensRH`, `LiouvilleRH`): `√N ≤ N^{1/2+ε}` for `N ≥ 1`.
-/

noncomputable section

namespace LeanClassics.MertensConjecture

lemma isBigO_of_sqrt {f : ℕ → ℝ} {C : ℝ} (h : ∀ N : ℕ, |f N| ≤ C * Real.sqrt N) {ε : ℝ}
    (hε : 0 < ε) : f =O[atTop] fun N : ℕ => (N : ℝ) ^ ((1 : ℝ) / 2 + ε) := by
  refine IsBigO.of_bound (max C 0) ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)]
  calc |f N| ≤ C * Real.sqrt N := h N
    _ ≤ max C 0 * Real.sqrt N := mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
    _ ≤ max C 0 * (N : ℝ) ^ ((1 : ℝ) / 2 + ε) := by
        refine mul_le_mul_of_nonneg_left ?_ (le_max_right _ _)
        rw [Real.sqrt_eq_rpow]
        exact Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)

/-- **Mertens' conjecture (weak form) implies RH**: `|M(N)| ≤ C √N` for all `N` gives RH. -/
theorem riemannHypothesis_of_mertens_conjecture {C : ℝ}
    (h : ∀ N : ℕ, |∑ k ∈ Finset.Icc 1 N, (μ k : ℝ)| ≤ C * Real.sqrt N) : RiemannHypothesis := by
  refine MertensRH.riemannHypothesis_iff_mertens_bound.2 fun ε hε => ?_
  rw [← isBigO_norm_left]
  simp_rw [LiouvilleRH.norm_mertens]
  rw [isBigO_norm_left]
  exact isBigO_of_sqrt h hε

/-- **A √N bound on Liouville's `L(N)` implies RH.** -/
theorem riemannHypothesis_of_liouville_sqrt_bound {C : ℝ}
    (h : ∀ N : ℕ, |∑ k ∈ Finset.Icc 1 N, (liouville k : ℝ)| ≤ C * Real.sqrt N) :
    RiemannHypothesis :=
  LiouvilleRH.riemannHypothesis_iff_liouville_bound.2 fun _ hε => isBigO_of_sqrt h hε

end LeanClassics.MertensConjecture
