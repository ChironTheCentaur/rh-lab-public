import LeanClassics.ChebyshevIdentity
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.NumberTheory.Chebyshev

/-!
# Explicit Mertens-type bounds for the primorial bound (rung R2, session 2)

All unconditional, with explicit constants. `θ` and `ψ` are Mathlib's `Chebyshev.theta`, `Chebyshev.psi`;
`primesLE n` is the set of primes `≤ n`.

* `log_factorial_le`: `log n! ≤ n log n − n + (log n)/2 + 1` for `n ≥ 1` (Mathlib's Stirling sequence is
  antitone, with value `e/√2` at `1`).
* `sum_log_div_prime_le`: `∑_{p ≤ n} log p / p ≤ log n + 2/5` for `n ≥ 1000` (Legendre:
  `∑_p log p ⌊n/p⌋ ≤ ∑_d Λ(d) ⌊n/d⌋ = log n!`, `ChebyshevIdentity.sum_vonMangoldt_floor`; and
  `θ(n) ≤ n log 4`).
* `psi_ge`: `ψ(n) ≥ n log 2 − log(n + 1)` (Mathlib `Chebyshev.psi_ge`).
* `theta_ge_third`: `θ(n) ≥ n/3` for `n ≥ 2000` (with `|ψ − θ| ≤ 2 √x log x`,
  Mathlib `abs_psi_sub_theta_le_sqrt_mul_log`).
-/

open Real Finset

noncomputable section

namespace LeanClassics.RobinMertensExplicit

/-! ### Stirling upper bound -/

theorem log_factorial_le {n : ℕ} (hn : 1 ≤ n) :
    log (n.factorial : ℝ) ≤ n * log n - n + log n / 2 + 1 := by
  have hanti := Stirling.stirlingSeq'_antitone (Nat.zero_le (n - 1))
  simp only [Function.comp, Nat.succ_eq_add_one, Nat.sub_add_cancel hn, zero_add] at hanti
  rw [Stirling.stirlingSeq_one, Stirling.stirlingSeq] at hanti
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hD : 0 < √(2 * n : ℝ) * (n / exp 1) ^ n := by positivity
  rw [div_le_iff₀ hD] at hanti
  have hf : (0 : ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
  have h := log_le_log hf hanti
  have hs2 : (0 : ℝ) < √2 := by positivity
  rw [log_mul (by positivity) hD.ne', log_mul (by positivity) (by positivity), log_div (by positivity)
    hs2.ne', log_exp, log_pow, log_div hn0.ne' (exp_pos 1).ne', log_exp, log_sqrt (by positivity),
    log_sqrt (by norm_num), log_mul (by norm_num) hn0.ne'] at h
  linarith

/-! ### Mertens' first theorem, upper half -/

lemma real_div_le_floor_add_one (n p : ℕ) (hp : 0 < p) :
    (n : ℝ) / p ≤ ((n / p : ℕ) : ℝ) + 1 := by
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  rw [div_le_iff₀ hp']
  have h1 : n = p * (n / p) + n % p := (Nat.div_add_mod n p).symm
  have h2 : n % p < p := Nat.mod_lt n hp
  have : (n : ℝ) = p * ((n / p : ℕ) : ℝ) + ((n % p : ℕ) : ℝ) := by exact_mod_cast h1
  have h3 : ((n % p : ℕ) : ℝ) ≤ p := by exact_mod_cast h2.le
  nlinarith

lemma sum_log_mul_floor_le_log_factorial (n : ℕ) :
    ∑ p ∈ Nat.primesLE n, log p * ((n / p : ℕ) : ℝ) ≤ log (n.factorial : ℝ) := by
  rw [← ChebyshevIdentity.sum_vonMangoldt_floor]
  have hsub : Nat.primesLE n ⊆ Ioc 0 n := by
    intro p hp
    rw [Nat.mem_primesLE] at hp
    exact mem_Ioc.mpr ⟨hp.2.pos, hp.1⟩
  calc ∑ p ∈ Nat.primesLE n, log p * ((n / p : ℕ) : ℝ)
      = ∑ p ∈ Nat.primesLE n, ArithmeticFunction.vonMangoldt p * ((n / p : ℕ) : ℝ) := by
        refine sum_congr rfl fun p hp => ?_
        rw [ArithmeticFunction.vonMangoldt_apply_prime (Nat.mem_primesLE.mp hp).2]
    _ ≤ ∑ d ∈ Ioc 0 n, ArithmeticFunction.vonMangoldt d * ((n / d : ℕ) : ℝ) :=
        sum_le_sum_of_subset_of_nonneg hsub fun d _ _ =>
          mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (by positivity)

lemma log_le_div_hundred {x : ℝ} (hx : 1000 ≤ x) : log x ≤ x / 100 := by
  have h1000 : log (1000 : ℝ) ≤ 6.9081 := by
    have : log (1000 : ℝ) = 3 * (log 2 + log 5) := by
      rw [show (1000 : ℝ) = (2 * 5) ^ 3 by norm_num, log_pow, log_mul (by norm_num) (by norm_num)]
      norm_num
    rw [this]; linarith [log_two_lt_d9, log_five_lt_d9]
  have h := log_le_sub_one_of_pos (show 0 < x / 1000 by linarith)
  rw [log_div (by linarith) (by norm_num)] at h
  linarith

/-- **Mertens' first theorem, explicit upper half**: `∑_{p ≤ n} log p/p ≤ log n + 2/5` for `n ≥ 1000`. -/
theorem sum_log_div_prime_le {n : ℕ} (hn : 1000 ≤ n) :
    ∑ p ∈ Nat.primesLE n, log p / p ≤ log n + 2 / 5 := by
  have hnr : (1000 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  -- `n · ∑ log p / p ≤ ∑ log p ⌊n/p⌋ + θ(n)`
  have hmain : (n : ℝ) * ∑ p ∈ Nat.primesLE n, log p / p ≤
      ∑ p ∈ Nat.primesLE n, log p * ((n / p : ℕ) : ℝ) + ∑ p ∈ Nat.primesLE n, log p := by
    rw [mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun p hp => ?_
    have hpP := (Nat.mem_primesLE.mp hp).2
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hpP.pos
    have hlog : 0 ≤ log (p : ℝ) := log_nonneg (by exact_mod_cast hpP.one_lt.le)
    have := real_div_le_floor_add_one n p hpP.pos
    calc (n : ℝ) * (log p / p) = log p * ((n : ℝ) / p) := by ring
      _ ≤ log p * (((n / p : ℕ) : ℝ) + 1) := mul_le_mul_of_nonneg_left this hlog
      _ = _ := by ring
  have htheta : ∑ p ∈ Nat.primesLE n, log (p : ℝ) ≤ log 4 * n := by
    rw [← Chebyshev.theta_eq_sum_primesLE_log]
    exact Chebyshev.theta_le_log4_mul_x (by positivity)
  have hfact := log_factorial_le (n := n) (by omega)
  have hleg := sum_log_mul_floor_le_log_factorial n
  have hlog4 : log (4 : ℝ) < 1.3863 := by
    have : log (4 : ℝ) = 2 * log 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, log_pow]; norm_num
    rw [this]; linarith [log_two_lt_d9]
  have hsmall := log_le_div_hundred hnr
  -- combine: n A ≤ n log n − n + log n / 2 + 1 + n log 4 ≤ n (log n + 2/5)
  have hA : (n : ℝ) * ∑ p ∈ Nat.primesLE n, log p / p ≤ n * (log n + 2 / 5) := by
    nlinarith
  exact le_of_mul_le_mul_left hA hn0

/-! ### Chebyshev's lower bound for `θ` -/

theorem psi_ge (n : ℕ) : n * log 2 - log (n + 1) ≤ Chebyshev.psi n := Chebyshev.psi_ge n

/-- **`θ(n) ≥ n/3` for `n ≥ 2000`.** -/
theorem theta_ge_third {n : ℕ} (hn : 2000 ≤ n) : (n : ℝ) / 3 ≤ Chebyshev.theta n := by
  have hnr : (2000 : ℝ) ≤ n := by exact_mod_cast hn
  have hψ := psi_ge n
  have hd := Chebyshev.abs_psi_sub_theta_le_sqrt_mul_log (x := (n : ℝ)) (by linarith)
  have hd' : Chebyshev.psi n - Chebyshev.theta n ≤ 2 * √(n : ℝ) * log n := (le_abs_self _).trans hd
  set s := √(n : ℝ) with hs
  have hs0 : 0 ≤ s := sqrt_nonneg _
  have hss : s * s = n := mul_self_sqrt (by positivity)
  have hs44 : (44.7 : ℝ) ≤ s := by
    rw [hs, le_sqrt (by norm_num) (by positivity)]; linarith
  have hlogn : log (n : ℝ) = 2 * log s := by
    rw [← hss, log_mul (by positivity) (by positivity)]; ring
  have hlog45 : log (45 : ℝ) ≤ 3.807 := by
    have : log (45 : ℝ) = 2 * log 3 + log 5 := by
      rw [show (45 : ℝ) = 3 ^ 2 * 5 by norm_num, log_mul (by norm_num) (by norm_num), log_pow]; norm_num
    rw [this]; linarith [log_three_lt_d9, log_five_lt_d9]
  have hlogs : log s ≤ 2.807 + s / 45 := by
    have h := log_le_sub_one_of_pos (show 0 < s / 45 by linarith)
    rw [log_div (by linarith) (by norm_num)] at h
    linarith
  have hlogn1 : log ((n : ℝ) + 1) ≤ 0.7 + 2 * log s := by
    have : (n : ℝ) + 1 ≤ 2 * n := by linarith
    have h := log_le_log (by positivity) this
    rw [log_mul (by norm_num) (by positivity), hlogn] at h
    linarith [log_two_lt_d9]
  have hlog2 := log_two_gt_d9
  have hlogs0 : 0 ≤ log s := log_nonneg (by linarith)
  -- `θ ≥ n log 2 − log(n+1) − 4 s log s ≥ n/3`
  have hprod : s * log s ≤ 2.807 * s + s * s / 45 := by
    nlinarith [mul_le_mul_of_nonneg_left hlogs hs0]
  have hls : log s ≤ s := (log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  have hnn : (n : ℝ) = s * s := hss.symm
  have key : (n : ℝ) / 3 ≤ n * log 2 - log ((n : ℝ) + 1) - 2 * s * log n := by
    rw [hlogn, hnn]
    rw [hnn] at hlogn1
    nlinarith
  linarith

end LeanClassics.RobinMertensExplicit
