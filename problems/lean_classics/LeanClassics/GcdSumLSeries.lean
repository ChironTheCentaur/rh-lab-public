import LeanClassics.SigmaTotientLSeries

/-!
# `∑_{k < n} gcd(n, k) = ∑_{d ∣ n} d φ(n/d)` and its Dirichlet series `ζ(s − 1)²/ζ(s)`

`sum_gcd_eq`: for every natural `n`, `∑_{0 ≤ k < n} gcd(n, k) = ∑_{d ∣ n} d φ(n/d)`.

`LSeries_sum_gcd`: for `Re s > 2`,
`∑_{n ≥ 1} (∑_{0 ≤ k < n} gcd(n, k)) n^{−s} = ζ(s − 1)²/ζ(s)`, and the series converges
absolutely. Only the range `Re s > 2` is proved here.

Proof. Group `k` by `d = gcd(n, k)`: there are `φ(n/d)` of them (Mathlib's
`Nat.totient_div_of_dvd`). So the sum is `(id * φ)(n)`, and Mathlib's `LSeries_mul'` with
`SigmaTotientLSeries.LSeries_id` and `SigmaTotientLSeries.LSeries_totient` finishes.
-/

open Complex ArithmeticFunction LSeries Finset
open scoped LSeries.notation ArithmeticFunction.zeta

noncomputable section

namespace LeanClassics.GcdSumLSeries

open LeanClassics.SigmaTotientLSeries (T LSeries_id LSeriesSummable_id LSeries_totient
  LSeriesSummable_totient)

/-- `∑_{0 ≤ k < n} gcd(n, k) = ∑_{d ∣ n} d φ(n/d)`. -/
theorem sum_gcd_eq (n : ℕ) :
    ∑ k ∈ range n, n.gcd k = ∑ d ∈ n.divisors, d * (n / d).totient := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  rw [← sum_fiberwise_of_maps_to (g := fun k => n.gcd k) (t := n.divisors)
    fun k _ => Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left n k, hn⟩]
  refine sum_congr rfl fun d hd => ?_
  rw [Nat.totient_div_of_dvd (Nat.dvd_of_mem_divisors hd), sum_congr rfl
    (g := fun _ => d) fun k hk => (mem_filter.mp hk).2, sum_const, smul_eq_mul, mul_comm]

lemma pow_one_mul_T_apply (n : ℕ) :
    (pow 1 * T) n = ∑ k ∈ range n, n.gcd k := by
  rw [mul_apply, Nat.sum_divisorsAntidiagonal (fun a b => pow 1 a * T b), sum_gcd_eq]
  refine sum_congr rfl fun d hd => ?_
  rw [pow_apply, if_neg (by simp [(Nat.pos_of_mem_divisors hd).ne']), pow_one]
  rfl

/-- `∑ (∑_{k < n} gcd(n, k)) n^{−s} = ζ(s − 1)²/ζ(s)` for `Re s > 2`, with the series absolutely
convergent. -/
theorem LSeries_sum_gcd {s : ℂ} (hs : 2 < s.re) :
    LSeries (fun n => ((∑ k ∈ range n, n.gcd k : ℕ) : ℂ)) s =
        riemannZeta (s - 1) ^ 2 / riemannZeta s ∧
      LSeriesSummable (fun n => ((∑ k ∈ range n, n.gcd k : ℕ) : ℂ)) s := by
  set P : ArithmeticFunction ℂ := ((pow 1 : ArithmeticFunction ℕ) : ArithmeticFunction ℂ)
  set F : ArithmeticFunction ℂ := ((T : ArithmeticFunction ℕ) : ArithmeticFunction ℂ)
  have hP : ⇑P = fun n : ℕ => (n : ℂ) := by funext n; simp [P]
  have hF : ⇑F = fun n => (n.totient : ℂ) := by funext n; simp only [F, natCoe_apply]; rfl
  have hsP : LSeriesSummable ⇑P s := by rw [hP]; exact LSeriesSummable_id hs
  have hsF : LSeriesSummable ⇑F s := by rw [hF]; exact LSeriesSummable_totient hs
  have h1 : (fun n => ((∑ k ∈ range n, n.gcd k : ℕ) : ℂ)) = ⇑(P * F) := by
    funext n
    simp only [P, F, ← natCoe_mul, natCoe_apply, pow_one_mul_T_apply]
  refine ⟨?_, ?_⟩
  · rw [h1, LSeries_mul' hsP hsF, hP, hF, LSeries_id hs, LSeries_totient hs, sq, mul_div_assoc]
  · rw [h1]; exact LSeriesSummable_mul hsP hsF

end LeanClassics.GcdSumLSeries
