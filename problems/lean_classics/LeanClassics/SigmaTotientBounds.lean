import Mathlib

/-!
# `6/π² · n² ≤ σ(n) φ(n) ≤ n²`

`sigma_mul_totient_le`: for every natural `n`, `σ(n) φ(n) ≤ n²`.

`sigma_mul_totient_ge`: for every natural `n ≠ 0`, `(6/π²) n² ≤ σ(n) φ(n)`.

Here `σ(n) = ∑_{d ∣ n} d` is Mathlib's `ArithmeticFunction.sigma 1` and `φ` is `Nat.totient`.
Only the two inequalities are proved here (not that `6/π²` is the best constant).

Proof. `σ φ` is multiplicative and `σ(p^a) φ(p^a) = p^{2a}(1 − p^{−(a+1)})` (`prime_pow_eq`), so
`σ(n) φ(n) = n² ∏_{p ∣ n} (1 − p^{−(a_p+1)})` (`sigma_mul_totient_eq`). Each factor lies in
`[1 − p^{−2}, 1]`, and `∏_{p < N} (1 − p^{−2})⁻¹ = ∑_{m N-smooth} m^{−2} ≤ π²/6` (Mathlib's
`EulerProduct.prod_primesBelow_geometric_eq_tsum_smoothNumbers` and `hasSum_zeta_two`).
-/

open Real Finset

noncomputable section

namespace LeanClassics.SigmaTotientBounds

/-- `σ(p^a) φ(p^a) = p^{2a}(1 − 1/p^{a+1})` for a prime `p` and `a ≥ 1`. -/
lemma prime_pow_eq {p a : ℕ} (hp : p.Prime) (ha : 1 ≤ a) :
    (ArithmeticFunction.sigma 1 (p ^ a) : ℝ) * ((p ^ a).totient : ℝ) =
      (p : ℝ) ^ (2 * a) * (1 - 1 / (p : ℝ) ^ (a + 1)) := by
  obtain ⟨b, rfl⟩ : ∃ b, a = b + 1 := ⟨a - 1, by omega⟩
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  rw [ArithmeticFunction.sigma_one_apply_prime_pow hp, Nat.totient_prime_pow_succ hp]
  push_cast [Nat.cast_sub hp.one_le]
  have hg := geom_sum_mul (p : ℝ) (b + 1 + 1)
  have e : (p : ℝ) ^ (2 * (b + 1)) = (p : ℝ) ^ b * (p : ℝ) ^ (b + 1 + 1) := by
    rw [← pow_add]; congr 1; ring
  have hq : (p : ℝ) ^ (b + 1 + 1) * (1 - 1 / (p : ℝ) ^ (b + 1 + 1)) =
      (p : ℝ) ^ (b + 1 + 1) - 1 := by
    rw [mul_one_sub, mul_one_div_cancel (by positivity)]
  rw [e, mul_assoc, hq, ← hg]
  ring

/-- `σ(n) φ(n) = n² ∏_{p ∣ n} (1 − 1/p^{a_p+1})` for `n ≠ 0`, with `a_p` the exponent of `p`. -/
lemma sigma_mul_totient_eq {n : ℕ} (hn : n ≠ 0) :
    (ArithmeticFunction.sigma 1 n : ℝ) * (n.totient : ℝ) =
      (n : ℝ) ^ 2 * ∏ p ∈ n.primeFactors, (1 - 1 / (p : ℝ) ^ (n.factorization p + 1)) := by
  have hmul := Nat.multiplicative_factorization
    (fun m => (ArithmeticFunction.sigma 1 m : ℝ) * (m.totient : ℝ))
    (fun x y hxy => by
      rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hxy, Nat.totient_mul hxy]
      push_cast
      ring)
    (by simp) hn
  rw [hmul, Nat.prod_factorization_eq_prod_primeFactors]
  have hn2 : (n : ℝ) ^ 2 = ∏ p ∈ n.primeFactors, (p : ℝ) ^ (2 * n.factorization p) := by
    conv_lhs => rw [Nat.prod_primeFactors_pow_factorization hn]
    push_cast
    rw [← prod_pow]
    refine prod_congr rfl fun p _ => ?_
    rw [← pow_mul, mul_comm]
  rw [hn2, ← prod_mul_distrib]
  refine prod_congr rfl fun p hp => ?_
  exact prime_pow_eq (Nat.prime_of_mem_primeFactors hp)
    ((Nat.prime_of_mem_primeFactors hp).factorization_pos_of_dvd hn
      (Nat.dvd_of_mem_primeFactors hp))

/-- The completely multiplicative function `m ↦ 1/m²` (with value `0` at `0`). -/
def invSq : ℕ →* ℝ where
  toFun m := ((m : ℝ) ^ 2)⁻¹
  map_one' := by simp
  map_mul' m n := by push_cast; rw [mul_pow, mul_inv]

lemma summable_invSq : Summable invSq := by
  have h := hasSum_zeta_two.summable
  simp only [one_div] at h
  exact h

/-- `∏_{p < N} (1 − 1/p²)⁻¹ ≤ π²/6`. -/
lemma prod_primesBelow_le (N : ℕ) :
    ∏ p ∈ N.primesBelow, (1 - 1 / (p : ℝ) ^ 2)⁻¹ ≤ π ^ 2 / 6 := by
  have h := EulerProduct.prod_primesBelow_geometric_eq_tsum_smoothNumbers summable_invSq N
  have e : ∏ p ∈ N.primesBelow, (1 - 1 / (p : ℝ) ^ 2)⁻¹ =
      ∏ p ∈ N.primesBelow, (1 - invSq p)⁻¹ := by
    refine prod_congr rfl fun p _ => ?_
    simp [invSq, one_div]
  rw [e, h, ← hasSum_zeta_two.tsum_eq]
  have hle := summable_invSq.tsum_subtype_le (⇑invSq) (N.smoothNumbers)
    (fun m => by simp only [invSq, MonoidHom.coe_mk, OneHom.coe_mk]; positivity)
  refine hle.trans (le_of_eq ?_)
  refine tsum_congr fun m => ?_
  simp [invSq, one_div]

/-- `σ(n) φ(n) ≤ n²`. -/
theorem sigma_mul_totient_le (n : ℕ) :
    (ArithmeticFunction.sigma 1 n : ℝ) * (n.totient : ℝ) ≤ (n : ℝ) ^ 2 := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  rw [sigma_mul_totient_eq hn]
  refine mul_le_of_le_one_right (by positivity) (prod_le_one₀ (fun p hp => ?_) fun p hp => ?_)
  · have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_le
    have : 1 / (p : ℝ) ^ (n.factorization p + 1) ≤ 1 :=
      div_le_one_of_le₀ (one_le_pow₀ hp1) (by positivity)
    linarith
  · have : 0 ≤ 1 / (p : ℝ) ^ (n.factorization p + 1) := by positivity
    linarith

/-- `(6/π²) n² ≤ σ(n) φ(n)` for `n ≠ 0`. -/
theorem sigma_mul_totient_ge {n : ℕ} (hn : n ≠ 0) :
    6 / π ^ 2 * (n : ℝ) ^ 2 ≤ (ArithmeticFunction.sigma 1 n : ℝ) * (n.totient : ℝ) := by
  rw [sigma_mul_totient_eq hn, mul_comm]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  set P := (n + 1).primesBelow
  have hsub : n.primeFactors ⊆ P := fun p hp => by
    rw [Nat.mem_primesBelow]
    exact ⟨Nat.lt_succ_of_le (Nat.le_of_mem_primeFactors hp), Nat.prime_of_mem_primeFactors hp⟩
  have hf : ∀ p ∈ P, 0 < 1 - 1 / (p : ℝ) ^ 2 ∧ 1 - 1 / (p : ℝ) ^ 2 ≤ 1 := fun p hp => by
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primesBelow hp).two_le
    have h4 : (4 : ℝ) ≤ (p : ℝ) ^ 2 := by nlinarith
    have : 1 / (p : ℝ) ^ 2 ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) h4
    have : 0 ≤ 1 / (p : ℝ) ^ 2 := by positivity
    constructor <;> linarith
  -- the full product over primes below `n + 1` is at least `6/π²`
  have hP : 6 / π ^ 2 ≤ ∏ p ∈ P, (1 - 1 / (p : ℝ) ^ 2) := by
    have hpos : 0 < ∏ p ∈ P, (1 - 1 / (p : ℝ) ^ 2) := prod_pos fun p hp => (hf p hp).1
    have h := prod_primesBelow_le (n + 1)
    rw [prod_inv_distrib] at h
    rw [div_le_iff₀ (by positivity)]
    have := (inv_le_iff_one_le_mul₀' hpos).mp h
    linarith
  -- dropping primes not dividing `n` only increases the product
  have hdrop : ∏ p ∈ P, (1 - 1 / (p : ℝ) ^ 2) ≤ ∏ p ∈ n.primeFactors, (1 - 1 / (p : ℝ) ^ 2) := by
    rw [← prod_sdiff hsub]
    refine mul_le_of_le_one_left (prod_nonneg fun p hp => (hf p (hsub hp)).1.le)
      (prod_le_one₀ (fun p hp => (hf p (mem_sdiff.mp hp).1).1.le)
        fun p hp => (hf p (mem_sdiff.mp hp).1).2)
  -- each factor `1 − 1/p^{a+1}` is at least `1 − 1/p²`
  have hfac : ∏ p ∈ n.primeFactors, (1 - 1 / (p : ℝ) ^ 2) ≤
      ∏ p ∈ n.primeFactors, (1 - 1 / (p : ℝ) ^ (n.factorization p + 1)) := by
    refine prod_le_prod₀ (fun p hp => (hf p (hsub hp)).1.le) fun p hp => ?_
    have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_le
    have ha : 1 ≤ n.factorization p :=
      (Nat.prime_of_mem_primeFactors hp).factorization_pos_of_dvd hn
        (Nat.dvd_of_mem_primeFactors hp)
    have : (p : ℝ) ^ 2 ≤ (p : ℝ) ^ (n.factorization p + 1) := pow_le_pow_right₀ hp1 (by omega)
    have : 1 / (p : ℝ) ^ (n.factorization p + 1) ≤ 1 / (p : ℝ) ^ 2 :=
      one_div_le_one_div_of_le (by positivity) this
    linarith
  linarith

end LeanClassics.SigmaTotientBounds
