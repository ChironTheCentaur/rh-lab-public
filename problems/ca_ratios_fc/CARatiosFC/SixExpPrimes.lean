import Mathlib
import SixExponentials

/-!
# Three primes cannot share a non-integral rational-valued exponent (six exponentials)

`CARatiosFC.int_of_three_primes_rpow_rat`: if `p, q, r` are distinct primes and `x : ℝ` makes `p^x`, `q^x`, `r^x`
all rational, then `x ∈ ℤ`. This is the corollary of the six exponentials theorem (Lang 1966, Ramachandra 1968)
used by Alaoglu and Erdős (1944, p. 455, there credited to Siegel for prime bases).

* If `x ∉ ℚ`, then `(1, x)` and `(log p, log q, log r)` are each ℚ-linearly independent, so by
  `SixExponentials.six_exponentials` one of `p, q, r, p^x, q^x, r^x` is transcendental: none is.
* If `x = s ∈ ℚ` and `p^s = a ∈ ℚ`, then `a^(den s) = p^(num s)`, so taking `p`-adic valuations
  `num s = den s · v_p(a)` and `s = v_p(a) ∈ ℤ`.

The six exponentials theorem is used as vendored from carlok/six-exponentials-lean (see `vendor/SOURCE.txt`).
-/

open Real

namespace CARatiosFC

/-- `p`-adic valuation of a product of integer powers of primes. -/
private lemma padicValRat_prime_zpow_self {p : ℕ} (hp : p.Prime) (n : ℤ) :
    haveI := Fact.mk hp
    padicValRat p ((p : ℚ) ^ n) = n := by
  have := Fact.mk hp
  rw [padicValRat.zpow, padicValRat.self hp.one_lt, mul_one]

private lemma padicValRat_prime_zpow_other {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (n : ℤ) :
    haveI := Fact.mk hp
    padicValRat p ((q : ℚ) ^ n) = 0 := by
  have := Fact.mk hp
  rw [padicValRat.zpow, padicValRat.of_nat, mul_eq_zero]
  right
  have : ¬ p ∣ q := fun h => hpq ((Nat.prime_dvd_prime_iff_eq hp hq).mp h)
  simp [padicValNat.eq_zero_of_not_dvd this]

/-- Integer relation `n₀ log p + n₁ log q + n₂ log r = 0` between distinct primes forces `n₀ = 0`. -/
lemma int_log_rel_first {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) {n₀ n₁ n₂ : ℤ}
    (h : (n₀ : ℝ) * Real.log p + n₁ * Real.log q + n₂ * Real.log r = 0) : n₀ = 0 := by
  have := Fact.mk hp
  set Q : ℚ := (p : ℚ) ^ n₀ * (q : ℚ) ^ n₁ * (r : ℚ) ^ n₂ with hQ
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq.pos
  have hr0 : (0 : ℝ) < r := by exact_mod_cast hr.pos
  have hz : ∀ (a : ℕ) (n : ℤ), (0 : ℝ) < a → ((a : ℝ) ^ n) = Real.exp (n * Real.log a) := by
    intro a n ha
    rw [← Real.rpow_intCast, Real.rpow_def_of_pos ha, mul_comm]
  have hQ1 : (Q : ℝ) = 1 := by
    rw [hQ]
    push_cast
    rw [hz p n₀ hp0, hz q n₁ hq0, hz r n₂ hr0, ← Real.exp_add, ← Real.exp_add, h, Real.exp_zero]
  have hQ1' : Q = 1 := by exact_mod_cast hQ1
  have hpne : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hqne : (q : ℚ) ≠ 0 := by exact_mod_cast hq.ne_zero
  have hrne : (r : ℚ) ≠ 0 := by exact_mod_cast hr.ne_zero
  have hv : padicValRat p Q = n₀ := by
    rw [hQ, padicValRat.mul (mul_ne_zero (zpow_ne_zero _ hpne) (zpow_ne_zero _ hqne)) (zpow_ne_zero _ hrne),
      padicValRat.mul (zpow_ne_zero _ hpne) (zpow_ne_zero _ hqne),
      padicValRat_prime_zpow_self hp, padicValRat_prime_zpow_other hp hq hpq,
      padicValRat_prime_zpow_other hp hr hpr]
    ring
  rw [hQ1', padicValRat.one] at hv
  exact hv.symm

/-- The logarithms of three distinct primes are linearly independent over `ℚ` (as complex numbers). -/
lemma linearIndependent_log_three_primes {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) :
    LinearIndependent ℚ ![((Real.log p : ℝ) : ℂ), ((Real.log q : ℝ) : ℂ), ((Real.log r : ℝ) : ℂ)] := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.tail_cons, Matrix.head_cons, Rat.smul_def] at hg
  have hreal : ((g 0 : ℝ) * Real.log p + (g 1 : ℝ) * Real.log q + (g 2 : ℝ) * Real.log r) = 0 := by
    have h' := congrArg Complex.re hg
    simp only [Complex.add_re, Complex.mul_re, Complex.ratCast_re, Complex.ratCast_im, Complex.ofReal_re,
      Complex.ofReal_im, mul_zero, sub_zero, Complex.zero_re] at h'
    exact h'
  -- clear denominators
  set d : ℕ := (g 0).den * (g 1).den * (g 2).den with hd
  have hdpos : (0 : ℚ) < d := by
    rw [hd]; push_cast; positivity
  have hint : ∀ a : ℚ, a.den ∣ d → ∃ n : ℤ, a * d = n := by
    intro a hdvd
    refine ⟨(a * d).num, ?_⟩
    have hden : (a * d).den = 1 := by
      obtain ⟨k, hk⟩ := hdvd
      rw [hk]; push_cast
      rw [← mul_assoc, Rat.mul_den_eq_num, ← Int.cast_natCast k, ← Int.cast_mul]
      exact Rat.den_intCast _
    exact (Rat.coe_int_num_of_den_eq_one hden).symm
  obtain ⟨n₀, h₀⟩ := hint (g 0) (Dvd.intro ((g 1).den * (g 2).den) (by rw [hd]; ring))
  obtain ⟨n₁, h₁⟩ := hint (g 1) (Dvd.intro ((g 0).den * (g 2).den) (by rw [hd]; ring))
  obtain ⟨n₂, h₂⟩ := hint (g 2) (Dvd.intro_left _ (by rw [hd]))
  have hrel : (n₀ : ℝ) * Real.log p + n₁ * Real.log q + n₂ * Real.log r = 0 := by
    have e₀ : (n₀ : ℝ) = (g 0 : ℝ) * d := by exact_mod_cast h₀.symm
    have e₁ : (n₁ : ℝ) = (g 1 : ℝ) * d := by exact_mod_cast h₁.symm
    have e₂ : (n₂ : ℝ) = (g 2 : ℝ) * d := by exact_mod_cast h₂.symm
    rw [e₀, e₁, e₂]
    linear_combination (d : ℝ) * hreal
  have z₀ : n₀ = 0 := int_log_rel_first hp hq hr hpq hpr hrel
  have z₁ : n₁ = 0 := int_log_rel_first (n₀ := n₁) (n₁ := n₀) (n₂ := n₂) hq hp hr hpq.symm hqr (by linear_combination hrel)
  have z₂ : n₂ = 0 := int_log_rel_first (n₀ := n₂) (n₁ := n₀) (n₂ := n₁) hr hp hq hpr.symm hqr.symm (by linear_combination hrel)
  have hdne : (d : ℚ) ≠ 0 := hdpos.ne'
  intro i
  fin_cases i
  · simpa [z₀, hdne] using h₀
  · simpa [z₁, hdne] using h₁
  · simpa [z₂, hdne] using h₂

/-- If `p^s` is rational for a prime `p` and a rational `s`, then `s` is an integer. -/
lemma int_of_rat_rpow_rat {p : ℕ} (hp : p.Prime) {s : ℚ} {a : ℚ} (ha : (p : ℝ) ^ (s : ℝ) = a) :
    ∃ k : ℤ, (s : ℝ) = k := by
  have := Fact.mk hp
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hapos : (0 : ℝ) < a := ha ▸ Real.rpow_pos_of_pos hp0 _
  have hane : a ≠ 0 := by
    intro h; rw [h] at hapos; simp at hapos
  -- a ^ den = p ^ num
  have key : (a : ℝ) ^ s.den = (p : ℝ) ^ s.num := by
    rw [← ha, ← Real.rpow_natCast, ← Real.rpow_mul hp0.le, ← Real.rpow_intCast]
    congr 1
    have := Rat.mul_den_eq_num s
    exact_mod_cast this
  have keyQ : a ^ s.den = (p : ℚ) ^ s.num := by
    apply Rat.cast_injective (α := ℝ)
    push_cast
    exact key
  have hv := congrArg (padicValRat p) keyQ
  rw [padicValRat.pow, padicValRat_prime_zpow_self hp] at hv
  refine ⟨padicValRat p a, ?_⟩
  have hden : (s.den : ℝ) ≠ 0 := by exact_mod_cast s.den_ne_zero
  have hs : (s : ℝ) = (s.num : ℝ) / s.den := by exact_mod_cast (Rat.num_div_den s).symm
  rw [hs, ← hv]
  push_cast
  field_simp

private lemma isAlgebraic_of_eq_rat {z : ℂ} {a : ℚ} (h : z = (a : ℂ)) : IsAlgebraic ℚ z := by
  rw [h]
  exact isAlgebraic_algebraMap (R := ℚ) (A := ℂ) a

/-- **Three primes and a rational-valued exponent** (six exponentials theorem): if `p, q, r` are distinct primes
and `p^x, q^x, r^x` are all rational, then `x` is an integer. -/
theorem int_of_three_primes_rpow_rat {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) {x : ℝ}
    (hxp : ∃ a : ℚ, (p : ℝ) ^ x = a) (hxq : ∃ b : ℚ, (q : ℝ) ^ x = b)
    (hxr : ∃ c : ℚ, (r : ℝ) ^ x = c) :
    ∃ k : ℤ, x = k := by
  obtain ⟨a, ha⟩ := hxp
  by_cases hrat : ∃ s : ℚ, x = s
  · obtain ⟨s, rfl⟩ := hrat
    exact int_of_rat_rpow_rat hp ha
  exfalso
  push Not at hrat
  obtain ⟨b, hb⟩ := hxq
  obtain ⟨c, hc⟩ := hxr
  have hx : LinearIndependent ℚ ![(1 : ℂ), (x : ℂ)] := by
    rw [LinearIndependent.pair_iff]
    intro s t hst
    simp only [Rat.smul_def, mul_one] at hst
    have hre := congrArg Complex.re hst
    simp at hre
    by_cases ht : t = 0
    · subst ht; simpa using hre
    · exfalso
      apply hrat (-s / t)
      have htR : (t : ℝ) ≠ 0 := by exact_mod_cast ht
      push_cast
      field_simp
      linarith
  have hy := linearIndependent_log_three_primes hp hq hr hpq hpr hqr
  obtain ⟨i, j, hT⟩ := SixExponentials.six_exponentials _ _ hx hy
  apply hT
  have e1 : ∀ m : ℕ, 0 < m → Complex.exp (1 * ((Real.log m : ℝ) : ℂ)) = ((m : ℚ) : ℂ) := by
    intro m hm
    rw [one_mul, ← Complex.ofReal_exp, Real.exp_log (by exact_mod_cast hm)]
    push_cast; rfl
  have ex : ∀ (m : ℕ) (e : ℚ), 0 < m → (m : ℝ) ^ x = e →
      Complex.exp ((x : ℂ) * ((Real.log m : ℝ) : ℂ)) = (e : ℂ) := by
    intro m e hm he
    rw [← Complex.ofReal_mul, ← Complex.ofReal_exp, mul_comm, ← Real.rpow_def_of_pos (by exact_mod_cast hm), he]
    push_cast; rfl
  fin_cases i <;> fin_cases j <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.tail_cons, Matrix.head_cons, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
  · exact isAlgebraic_of_eq_rat (e1 p hp.pos)
  · exact isAlgebraic_of_eq_rat (e1 q hq.pos)
  · exact isAlgebraic_of_eq_rat (e1 r hr.pos)
  · exact isAlgebraic_of_eq_rat (ex p a hp.pos ha)
  · exact isAlgebraic_of_eq_rat (ex q b hq.pos hb)
  · exact isAlgebraic_of_eq_rat (ex r c hr.pos hc)

end CARatiosFC
