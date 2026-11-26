import LeanClassics.MertensFirstRH

/-!
# Mertens' first constant: `E = −γ − ∑_p log p/(p(p − 1))`

`MertensFirstRH` proves RH ⇔ `∑_{p ≤ N} log p/p = log N + E + O(N^{−1/2+ε})` with
`E = −γ − ∑_{n ≥ 1} (Λ(n) − w(n))/n`, where `w(n) = log n` for prime `n` and `0` otherwise. Here
that series is regrouped prime by prime into the classical form.

* `hasSum_d`: `∑_{n ≥ 1} (Λ(n) − w(n))/n = ∑_p log p/(p(p − 1))`, both sides converging. The summand
  vanishes off the prime powers `p^k`, `k ≥ 2`, where it is `log p/p^k`; `(p, j) ↦ p^{j+2}` is
  injective on primes × ℕ, and `∑_{j ≥ 0} log p/p^{j+2} = log p/(p(p − 1))` (geometric series).
  The double series converges because `log p/(p(p − 1)) ≤ 4 p^{−3/2}`.
* `E_eq`: `E = −γ − ∑_p log p/(p(p − 1))`.
* `riemannHypothesis_iff_sum_log_prime_div'`: RH ⇔
  `∑_{p ≤ N} log p/p − log N + γ + ∑_p log p/(p(p − 1)) = O(N^{−1/2+ε})` for every `ε > 0`.
-/

open Filter Topology Asymptotics
open scoped ArithmeticFunction.vonMangoldt

noncomputable section

namespace LeanClassics.MertensFirstConstant

open MertensFirstRH (w d E)

/-- The summand `log p/p^{j+2}` of the prime-power series, indexed by a prime `p` and `j ≥ 0`. -/
def t (q : Nat.Primes × ℕ) : ℝ := Real.log q.1 / ((q.1 : ℕ) : ℝ) ^ (q.2 + 2)

/-- The prime-by-prime sum `log p/(p(p − 1))`. -/
def G (p : Nat.Primes) : ℝ := Real.log p / ((p : ℝ) * ((p : ℝ) - 1))

lemma t_nonneg (q : Nat.Primes × ℕ) : 0 ≤ t q := by
  have hp : (1 : ℝ) ≤ ((q.1 : ℕ) : ℝ) := by exact_mod_cast q.1.2.one_lt.le
  exact div_nonneg (Real.log_nonneg hp) (by positivity)

lemma hasSum_t (p : Nat.Primes) : HasSum (fun j : ℕ => t (p, j)) (G p) := by
  have hp : (1 : ℝ) < (p : ℝ) := by exact_mod_cast p.2.one_lt
  have hp0 : (0 : ℝ) < (p : ℝ) := by linarith
  have hg := (hasSum_geometric_of_lt_one (inv_nonneg.2 hp0.le) (inv_lt_one_of_one_lt₀ hp)).mul_left
    (Real.log p / (p : ℝ) ^ 2)
  have h1 : (p : ℝ) - 1 ≠ 0 := by linarith
  have e1 : (fun j : ℕ => t (p, j)) = fun i => Real.log p / (p : ℝ) ^ 2 * ((p : ℝ)⁻¹) ^ i := by
    funext j
    simp only [t, pow_add, inv_pow]
    field_simp
  have e2 : G p = Real.log p / (p : ℝ) ^ 2 * (1 - (p : ℝ)⁻¹)⁻¹ := by
    have h2 : 1 - (p : ℝ)⁻¹ = ((p : ℝ) - 1) / p := by field_simp
    rw [h2, G]
    field_simp
  rw [e1, e2]
  exact hg

lemma G_le (p : Nat.Primes) : G p ≤ 4 * ((p : ℕ) : ℝ) ^ (-(3 : ℝ) / 2) := by
  have hp : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast p.2.two_le
  have hp0 : (0 : ℝ) < (p : ℝ) := by linarith
  have hlog := Real.log_le_rpow_div hp0.le (show (0 : ℝ) < 1 / 2 by norm_num)
  set s := (p : ℝ) ^ ((1 : ℝ) / 2) with hs
  have hs0 : 0 ≤ s := by positivity
  have e : (p : ℝ) ^ (-(3 : ℝ) / 2) = s / (p : ℝ) ^ 2 := by
    rw [show -(3 : ℝ) / 2 = 1 / 2 - 2 by norm_num, Real.rpow_sub hp0, hs]
    norm_cast
  rw [e, G, div_le_iff₀ (by nlinarith)]
  have key : 2 * s ≤ 4 * (s / (p : ℝ) ^ 2) * ((p : ℝ) * ((p : ℝ) - 1)) := by
    rw [show 4 * (s / (p : ℝ) ^ 2) * ((p : ℝ) * ((p : ℝ) - 1)) = 4 * s * ((p : ℝ) - 1) / p by
      field_simp]
    rw [le_div_iff₀ hp0]
    nlinarith
  have : s / (1 / 2) = 2 * s := by ring
  linarith

lemma summable_G : Summable G := by
  have hs : Summable fun n : ℕ => 4 * (n : ℝ) ^ (-(3 : ℝ) / 2) :=
    (Real.summable_nat_rpow.2 (by norm_num)).mul_left 4
  refine Summable.of_nonneg_of_le (fun p => ?_) G_le (hs.subtype {p | p.Prime})
  have hp : (1 : ℝ) < (p : ℝ) := by exact_mod_cast p.2.one_lt
  exact div_nonneg (Real.log_nonneg hp.le) (mul_nonneg (by linarith) (by linarith))

lemma summable_t : Summable t :=
  (summable_prod_of_nonneg t_nonneg).2
    ⟨fun p => (hasSum_t p).summable, summable_G.congr fun p => ((hasSum_t p).tsum_eq).symm⟩

lemma hasSum_t_G : HasSum t (∑' p, G p) := by
  have h := (summable_t.hasSum.prod_fiberwise hasSum_t).tsum_eq
  rw [h]
  exact summable_t.hasSum

/-- The embedding `(p, j) ↦ p^{j+2}` of primes × ℕ onto the prime powers with exponent `≥ 2`. -/
def g (q : Nat.Primes × ℕ) : ℕ := (q.1 : ℕ) ^ (q.2 + 2)

lemma g_injective : Function.Injective g := by
  rintro ⟨p, j⟩ ⟨q, k⟩ h
  obtain ⟨h1, h2⟩ := Nat.Prime.pow_inj (m := j + 1) (n := k + 1) p.2 q.2 h
  simp only [Prod.mk.injEq]
  exact ⟨Subtype.ext h1, by omega⟩

lemma d_g (q : Nat.Primes × ℕ) : d (g q) = t q := by
  have hnp : ¬ (g q).Prime := fun h => by have := Nat.Prime.eq_one_of_pow h; omega
  unfold d w
  rw [if_neg hnp]
  simp only [g, t]
  rw [ArithmeticFunction.vonMangoldt_apply_pow (by omega),
    ArithmeticFunction.vonMangoldt_apply_prime q.1.2]
  push_cast
  ring

lemma d_eq_zero (n : ℕ) (hn : n ∉ Set.range g) : d n = 0 := by
  by_contra hd
  have hw0 : 0 ≤ w n := by
    unfold w; split_ifs
    · exact Real.log_natCast_nonneg n
    · exact le_rfl
  have hΛ : Λ n ≠ w n := fun h => hd (by simp [d, h])
  have hΛ0 : Λ n ≠ 0 := fun h => hΛ (by
    have := MertensFirstRH.w_le n
    rw [h] at this ⊢
    linarith)
  obtain ⟨p, k, hp, hk, rfl⟩ := (isPrimePow_nat_iff _).1 (ArithmeticFunction.vonMangoldt_ne_zero_iff.1 hΛ0)
  rcases Nat.lt_or_ge k 2 with hk2 | hk2
  · obtain rfl : k = 1 := by omega
    apply hΛ
    simp [w, hp, ArithmeticFunction.vonMangoldt_apply_prime hp]
  · exact hn ⟨(⟨p, hp⟩, k - 2), by simp only [g]; congr 1; omega⟩

/-- **`∑_{n ≥ 1} (Λ(n) − w(n))/n = ∑_p log p/(p(p − 1))`**, both series converging. -/
theorem hasSum_d : HasSum d (∑' p : Nat.Primes, Real.log p / ((p : ℝ) * ((p : ℝ) - 1))) := by
  refine (g_injective.hasSum_iff d_eq_zero).1 ?_
  have : d ∘ g = t := funext d_g
  rw [this]
  exact hasSum_t_G

/-- **Mertens' constant in classical form: `E = −γ − ∑_p log p/(p(p − 1))`.** -/
theorem E_eq : E = -Real.eulerMascheroniConstant -
    ∑' p : Nat.Primes, Real.log p / ((p : ℝ) * ((p : ℝ) - 1)) := by
  rw [E, hasSum_d.tsum_eq]

/-- **RH ⇔ `∑_{p ≤ N} log p/p = log N − γ − ∑_p log p/(p(p − 1)) + O(N^{−1/2+ε})` for every
`ε > 0`.** -/
theorem riemannHypothesis_iff_sum_log_prime_div' :
    RiemannHypothesis ↔ ∀ ε : ℝ, 0 < ε →
      (fun N : ℕ => ∑ p ∈ Finset.Icc 1 N with p.Prime, Real.log p / p - Real.log N +
        Real.eulerMascheroniConstant +
          ∑' p : Nat.Primes, Real.log p / ((p : ℝ) * ((p : ℝ) - 1))) =O[atTop]
        fun N : ℕ => (N : ℝ) ^ (-(1 : ℝ) / 2 + ε) := by
  rw [MertensFirstRH.riemannHypothesis_iff_sum_log_prime_div, E_eq]
  constructor <;> intro h ε hε <;>
    refine (h ε hε).congr' (Eventually.of_forall fun N => ?_) EventuallyEq.rfl <;> ring

end LeanClassics.MertensFirstConstant
