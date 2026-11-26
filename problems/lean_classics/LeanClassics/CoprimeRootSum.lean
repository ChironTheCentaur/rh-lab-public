import LeanClassics.CoprimePairs

/-!
# `∑_{k mod q, gcd(k, q) = 1} e(kn/q) = ∑_{e ∣ gcd(q, n)} μ(q/e) e`

`sum_coprime_exp`: for every natural `q ≠ 0` and every natural `n`,
`∑_{0 ≤ k < q, gcd(k, q) = 1} exp(2πi kn/q) = ∑_{e ∣ q, e ∣ n} μ(q/e) e`.

`sum_coprime_exp_one`: the case `n = 1`, `∑_{0 ≤ k < q, gcd(k, q) = 1} exp(2πi k/q) = μ(q)`: the
primitive `q`-th roots of unity sum to `μ(q)`.

Proof. `[gcd(k, q) = 1] = ∑_{d ∣ gcd(k, q)} μ(d)` (`CoprimePairs.sum_moebius_divisors`); swap the
sums, write the multiples of `d` below `q` as `dj`, `j < q/d`, and use
`∑_{j < m} exp(2πi jn/m) = m [m ∣ n]` (`sum_range_exp`, from Mathlib's `isPrimitiveRoot_exp`
and `geom_sum_eq`). Then reindex `d ↦ q/d` (Mathlib's `Nat.sum_div_divisors`).
-/

open Finset Complex ArithmeticFunction Real
open scoped ArithmeticFunction.Moebius

noncomputable section

namespace LeanClassics.CoprimeRootSum

/-- `∑_{j < m} exp(2πi jn/m) = m` if `m ∣ n` and `0` otherwise, for `m ≠ 0`. -/
lemma sum_range_exp {m : ℕ} (hm : m ≠ 0) (n : ℕ) :
    ∑ j ∈ range m, exp (2 * π * I * j * n / m) = if m ∣ n then (m : ℂ) else 0 := by
  have hζ := isPrimitiveRoot_exp m hm
  have e : ∀ j ∈ range m, exp (2 * π * I * j * n / m) = (exp (2 * π * I / m) ^ n) ^ j :=
    fun j _ => by
      rw [← pow_mul, ← Complex.exp_nat_mul]
      congr 1
      push_cast
      ring
  rw [sum_congr rfl e]
  split_ifs with h
  · simp only [(hζ.pow_eq_one_iff_dvd n).mpr h, one_pow, sum_const, card_range, nsmul_eq_mul,
      mul_one]
  · have hx : exp (2 * π * I / m) ^ n ≠ 1 := fun h1 => h ((hζ.pow_eq_one_iff_dvd n).mp h1)
    have hxm : (exp (2 * π * I / m) ^ n) ^ m = 1 := by
      rw [← pow_mul, mul_comm n m, pow_mul, hζ.pow_eq_one, one_pow]
    rw [geom_sum_eq hx, hxm, sub_self, zero_div]

/-- The multiples of `d ∣ q` below `q` are `dj`, `j < q/d`. -/
lemma sum_filter_dvd {q d : ℕ} (hd : d ∣ q) (hd0 : d ≠ 0) (g : ℕ → ℂ) :
    ∑ k ∈ range q with d ∣ k, g k = ∑ j ∈ range (q / d), g (d * j) := by
  have hdpos := Nat.pos_of_ne_zero hd0
  refine sum_nbij' (fun k => k / d) (fun j => d * j) (fun k hk => ?_) (fun j hj => ?_)
    (fun k hk => ?_) (fun j _ => Nat.mul_div_cancel_left j hdpos) (fun k hk => ?_)
  · obtain ⟨hk1, hk2⟩ := mem_filter.mp hk
    exact mem_range.mpr (Nat.div_lt_div_of_lt_of_dvd hd (mem_range.mp hk1))
  · have hj' := mem_range.mp hj
    refine mem_filter.mpr ⟨mem_range.mpr ?_, Dvd.intro j rfl⟩
    calc d * j < d * (q / d) := Nat.mul_lt_mul_of_pos_left hj' hdpos
      _ = q := Nat.mul_div_cancel' hd
  · exact Nat.mul_div_cancel' (mem_filter.mp hk).2
  · rw [Nat.mul_div_cancel' (mem_filter.mp hk).2]

/-- `∑_{0 ≤ k < q, gcd(k, q) = 1} exp(2πi kn/q) = ∑_{e ∣ q, e ∣ n} μ(q/e) e` for `q ≠ 0`. -/
theorem sum_coprime_exp {q : ℕ} (hq : q ≠ 0) (n : ℕ) :
    ∑ k ∈ range q with k.Coprime q, exp (2 * π * I * k * n / q) =
      ∑ e ∈ q.divisors with e ∣ n, (μ (q / e) : ℂ) * e := by
  have h1 : ∀ k ∈ range q, (if k.Coprime q then exp (2 * π * I * k * n / q) else 0) =
      ∑ d ∈ q.divisors, if d ∣ k then (μ d : ℂ) * exp (2 * π * I * k * n / q) else 0 :=
    fun k _ => by
      have hg0 : 0 < Nat.gcd k q := Nat.gcd_pos_of_pos_right _ (Nat.pos_of_ne_zero hq)
      rw [← sum_filter]
      have hf : {d ∈ q.divisors | d ∣ k} = (Nat.gcd k q).divisors := by
        ext d
        simp only [mem_filter, Nat.mem_divisors, Nat.dvd_gcd_iff]
        constructor
        · rintro ⟨⟨hdq, -⟩, hdk⟩
          exact ⟨⟨hdk, hdq⟩, hg0.ne'⟩
        · rintro ⟨⟨hdk, hdq⟩, -⟩
          exact ⟨⟨hdq, hq⟩, hdk⟩
      rw [hf, ← sum_mul]
      have hs := congrArg (fun x : ℤ => (x : ℂ))
        (LeanClassics.CoprimePairs.sum_moebius_divisors (Nat.gcd k q))
      push_cast at hs
      rw [hs]
      by_cases hc : k.Coprime q
      · rw [if_pos hc, if_pos (show Nat.gcd k q = 1 from hc), one_mul]
      · rw [if_neg hc, if_neg (show ¬Nat.gcd k q = 1 from hc), zero_mul]
  rw [sum_filter, sum_congr rfl h1, sum_comm]
  have h2 : ∀ d ∈ q.divisors,
      (∑ k ∈ range q, if d ∣ k then (μ d : ℂ) * exp (2 * π * I * k * n / q) else 0) =
        (μ d : ℂ) * (if q / d ∣ n then ((q / d : ℕ) : ℂ) else 0) := fun d hd => by
    have hdq := Nat.dvd_of_mem_divisors hd
    have hd0 : d ≠ 0 := (Nat.pos_of_mem_divisors hd).ne'
    have hm0 : q / d ≠ 0 := (Nat.div_pos (Nat.divisor_le hd) (Nat.pos_of_ne_zero hd0)).ne'
    rw [← sum_filter, ← mul_sum, sum_filter_dvd hdq hd0, ← sum_range_exp hm0 n]
    congr 1
    refine sum_congr rfl fun j _ => ?_
    congr 1
    have hq' : (q : ℂ) = (d : ℂ) * ((q / d : ℕ) : ℂ) := by
      rw [← Nat.cast_mul, Nat.mul_div_cancel' hdq]
    have hd' : (d : ℂ) ≠ 0 := by exact_mod_cast hd0
    have hm' : ((q / d : ℕ) : ℂ) ≠ 0 := by exact_mod_cast hm0
    rw [hq', Nat.cast_mul]
    field_simp
  rw [sum_congr rfl h2, sum_filter,
    ← Nat.sum_div_divisors q (fun e => if e ∣ n then (μ (q / e) : ℂ) * e else 0)]
  refine sum_congr rfl fun d hd => ?_
  rw [Nat.div_div_self (Nat.dvd_of_mem_divisors hd) hq]
  split_ifs <;> simp

/-- The primitive `q`-th roots of unity sum to `μ(q)`. -/
theorem sum_coprime_exp_one {q : ℕ} (hq : q ≠ 0) :
    ∑ k ∈ range q with k.Coprime q, exp (2 * π * I * k / q) = (μ q : ℂ) := by
  have h := sum_coprime_exp hq 1
  simp only [Nat.cast_one, mul_one] at h
  rw [h]
  have h1 : {e ∈ q.divisors | e ∣ 1} = {1} := by
    ext e
    simp only [mem_filter, Nat.mem_divisors, Nat.dvd_one, mem_singleton]
    constructor
    · rintro ⟨-, h⟩
      exact h
    · rintro rfl
      exact ⟨⟨one_dvd q, hq⟩, rfl⟩
  rw [h1, sum_singleton, Nat.div_one, Nat.cast_one, mul_one]

end LeanClassics.CoprimeRootSum
