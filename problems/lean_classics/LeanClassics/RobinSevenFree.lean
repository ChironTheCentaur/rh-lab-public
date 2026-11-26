import LeanClassics.RobinFiveFreeLiu

/-!
# Robin's inequality for 7-free `n`: rung S1 (explicit shortlist rank 2)

Target (Solé–Planat 2012): every 7-free `n > 5040` satisfies Robin's inequality. Plan and numerics:. The 5-free split at `P(n) = 73` does not transfer: the middle-range
bound `∏_{p ≤ y} f7 p < e^γ log y` fails at 66 primes `73 < y ≤ 661`. This file holds the pieces that do transfer.

* `sigma_div_le_prod_f7`: `σ(n)/n ≤ ∏_{p ∣ n} (1 + 1/p + … + 1/p⁶)` for 7-free `n`.
* `prod_one_sub_pow_seven_le`: `∏_{p ≤ y} (1 − p^{−7}) ≤ 0.99172` for `y ≥ 73` (`1/ζ(7) = 0.991719856`).
* `robinIneq_of_large_prime7` (induction step, unconditional): the 5-free proof with `FiveFree` → `SevenFree`; the
  cofactor checks `excOK_all` do not depend on the freeness and are reused.
* `robinIneq_of_large_log7`: `ThetaDusart 3.7 e^{16.12}`, all prime factors `≤ log n`, `log n ≥ 1.04·10⁷` ⇒ Robin.
  The margin is `log ζ(7) = 0.008314`; `a = 3.7` gives `ε ≤ 0.00827` at `L ≥ 16.15`. `a = 16.2` (the proved
  `ThetaBudgetQ.thetaDusart_Q`) is NOT enough.
* `thetaDusart_mono`, `thetaDusart37_of_3_2000`: `ThetaDusart 3 2000 ⇒ ThetaDusart 3.7 e^{16.12}`.

Not here (rungs S2, S3): the f7 kernel walk `661 < P(n) < 1.04·10⁷`, the colossally-abundant bound for `log n ≤ 663`,
the finite range `5760 ≤ n ≤ 10000`, and the assembly.
-/

open Real Finset LeanClassics.Robin LeanClassics.RobinFiveFree
open ArithmeticFunction (sigma isMultiplicative_sigma sigma_one_apply_prime_pow)

noncomputable section

namespace LeanClassics.RobinSevenFree

set_option leancert.trust "kernel"

/-- `n` is 7-free: no `p^7` divides `n`. -/
def SevenFree (n : ℕ) : Prop := ∀ p : ℕ, p.Prime → ¬ p ^ 7 ∣ n

/-- Every 5-free number is 7-free. -/
lemma sevenFree_of_fiveFree {n : ℕ} (h : FiveFree n) : SevenFree n := fun p hp hd =>
  h p hp ((pow_dvd_pow p (by norm_num : 5 ≤ 7)).trans hd)

/-- `f7 p = 1 + 1/p + … + 1/p⁶`. -/
def f7 (p : ℕ) : ℝ := ∑ i ∈ range 7, ((p : ℝ)⁻¹) ^ i

lemma one_le_f7 (p : ℕ) : 1 ≤ f7 p := by
  unfold f7
  rw [sum_range_succ' _ 6]
  simp only [pow_zero]
  have : 0 ≤ ∑ i ∈ range 6, ((p : ℝ)⁻¹) ^ (i + 1) := sum_nonneg fun i _ => by positivity
  linarith

lemma f7_eq {p : ℕ} (hp : 2 ≤ p) : f7 p = (1 - ((p : ℝ)⁻¹) ^ 7) * (1 - 1 / (p : ℝ))⁻¹ := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp
  set x := (p : ℝ)⁻¹ with hx
  have hx1 : x ≤ 1 / 2 := by rw [hx]; exact inv_anti₀ (by norm_num) hp2 |>.trans_eq (by norm_num)
  have hne : (1 : ℝ) - x ≠ 0 := by intro h; linarith
  have e : f7 p = 1 + x + x ^ 2 + x ^ 3 + x ^ 4 + x ^ 5 + x ^ 6 := by
    simp only [f7, sum_range_succ, sum_range_zero, pow_zero, pow_one, ← hx]; ring
  rw [e, one_div, ← hx, eq_mul_inv_iff_mul_eq₀ hne]
  ring

lemma sigma_prime_pow_div_le7 {p a : ℕ} (hp : p.Prime) (ha : a ≤ 6) :
    (sigma 1 (p ^ a) : ℝ) / (p : ℝ) ^ a ≤ f7 p := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  rw [sigma_one_apply_prime_pow hp, div_le_iff₀ (by positivity)]
  push_cast
  rw [← sum_range_reflect]
  have h1 : ∀ j ∈ range (a + 1), (p : ℝ) ^ (a + 1 - 1 - j) = ((p : ℝ)⁻¹) ^ j * (p : ℝ) ^ a := by
    intro j hj
    have hj' : j ≤ a := Nat.lt_succ_iff.mp (mem_range.mp hj)
    rw [show a + 1 - 1 - j = a - j by omega, pow_sub₀ _ hp0.ne' hj', inv_pow, mul_comm]
  rw [sum_congr rfl h1, ← sum_mul, f7]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact sum_le_sum_of_subset_of_nonneg (range_subset_range.mpr (by omega)) fun i _ _ => by positivity

lemma factorization_le_six {n p : ℕ} (hn : n ≠ 0) (h7 : SevenFree n) (hp : p.Prime) :
    n.factorization p ≤ 6 := by
  by_contra h
  exact h7 p hp ((hp.pow_dvd_iff_le_factorization hn).mpr (by omega))

/-- **`σ(n)/n ≤ ∏_{p ∣ n} (1 + 1/p + … + 1/p⁶)` for 7-free `n`.** -/
theorem sigma_div_le_prod_f7 {n : ℕ} (hn : n ≠ 0) (h7 : SevenFree n) :
    (sigma 1 n : ℝ) / n ≤ ∏ p ∈ n.primeFactors, f7 p := by
  have hσ : sigma 1 n = ∏ p ∈ n.primeFactors, sigma 1 (p ^ n.factorization p) := by
    rw [isMultiplicative_sigma.multiplicative_factorization (sigma 1) hn]
    rfl
  have hnprod : (n : ℝ) = ∏ p ∈ n.primeFactors, ((p : ℝ) ^ n.factorization p) := by
    conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hn]
    rw [Finsupp.prod]
    push_cast
    rfl
  rw [hσ, hnprod]
  push_cast
  rw [← prod_div_distrib]
  refine prod_le_prod₀ (fun p hp => ?_) (fun p hp => ?_)
  · have hp := Nat.prime_of_mem_primeFactors hp
    have : (0 : ℝ) < p := by exact_mod_cast hp.pos
    positivity
  · have hp := Nat.prime_of_mem_primeFactors hp
    exact_mod_cast sigma_prime_pow_div_le7 hp (factorization_le_six hn h7 hp)

lemma prod_f7_le_of_le {n : ℕ} {y : ℝ} (hy : ∀ p ∈ n.primeFactors, (p : ℝ) ≤ y) :
    ∏ p ∈ n.primeFactors, f7 p ≤ ∏ p ∈ S y, f7 p := by
  apply prod_le_prod_of_subset_of_one_le₀
  · intro p hp
    have hpr := Nat.prime_of_mem_primeFactors hp
    refine mem_S.mpr ⟨?_, hpr⟩
    exact Nat.le_floor (hy p hp)
  · intro p _; exact (zero_lt_one.trans_le (one_le_f7 p)).le
  · intro p _ _; exact one_le_f7 p

lemma prod_f7_eq (y : ℝ) :
    ∏ p ∈ S y, f7 p = (∏ p ∈ S y, (1 - ((p : ℝ)⁻¹) ^ 7)) * Gronwall.mertensProd y := by
  rw [Gronwall.mertensProd, ← S, ← prod_mul_distrib]
  exact prod_congr rfl fun p hp => f7_eq (mem_S.mp hp).2.two_le

/-- `∏_{p ≤ y} (1 − p^{−7}) ≤ 0.99172` for `y ≥ 73` (exact rational over `p ≤ 73`). -/
lemma prod_one_sub_pow_seven_le {y : ℝ} (hy : 73 ≤ y) :
    ∏ p ∈ S y, (1 - ((p : ℝ)⁻¹) ^ 7) ≤ 99172 / 100000 := by
  have hsub : (Icc 0 73).filter Nat.Prime ⊆ S y := by
    intro p hp
    rw [mem_filter, mem_Icc] at hp
    refine mem_S.mpr ⟨le_trans hp.1.2 (Nat.le_floor (by exact_mod_cast hy)), hp.2⟩
  have hle1 : ∀ p ∈ S y, (1 - ((p : ℝ)⁻¹) ^ 7) ≤ 1 := fun p _ => by
    have : 0 ≤ ((p : ℝ)⁻¹) ^ 7 := by positivity
    linarith
  have hnn : ∀ p ∈ S y, 0 ≤ (1 - ((p : ℝ)⁻¹) ^ 7) := fun p hp => by
    have h2 : (2 : ℝ) ≤ p := by exact_mod_cast (mem_S.mp hp).2.two_le
    have : (p : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
    have : ((p : ℝ)⁻¹) ^ 7 ≤ 1 := pow_le_one₀ (by positivity) this
    linarith
  have hT : ∏ p ∈ (Icc 0 73).filter Nat.Prime, (1 - ((p : ℝ)⁻¹) ^ 7) ≤ 99172 / 100000 := by
    rw [primesLE_73]
    norm_num
  rw [← prod_sdiff hsub]
  have hA : ∏ p ∈ S y \ (Icc 0 73).filter Nat.Prime, (1 - ((p : ℝ)⁻¹) ^ 7) ≤ 1 :=
    prod_le_one₀ (fun p hp => hnn p (mem_sdiff.mp hp).1) (fun p hp => hle1 p (mem_sdiff.mp hp).1)
  have hB : 0 ≤ ∏ p ∈ (Icc 0 73).filter Nat.Prime, (1 - ((p : ℝ)⁻¹) ^ 7) :=
    prod_nonneg fun p hp => hnn p (hsub hp)
  have hA0 : 0 ≤ ∏ p ∈ S y \ (Icc 0 73).filter Nat.Prime, (1 - ((p : ℝ)⁻¹) ^ 7) :=
    prod_nonneg fun p hp => hnn p (mem_sdiff.mp hp).1
  nlinarith

/-! ### Induction step: the largest prime factor exceeds `log n` (unconditional) -/

/-- **CLMS Lemma 11 for 7-free `n`**: if `n > 5040` is 7-free, `q ∣ n` is prime and `q > log n`, then Robin for
`n` follows from Robin for every smaller 7-free `m > 5040`. -/
theorem robinIneq_of_large_prime7 {n q : ℕ} (h7 : SevenFree n) (hn : 5040 < n) (hq : q.Prime) (hqn : q ∣ n)
    (hlog : log (n : ℝ) < q)
    (IH : ∀ m, m < n → 5040 < m → SevenFree m → RobinIneq m) : RobinIneq n := by
  obtain ⟨r, rfl⟩ := hqn
  have hr0 : r ≠ 0 := by rintro rfl; simp at hn
  have hq2 := hq.two_le
  have hq11 : 11 ≤ q := by
    have h8 : (8 : ℝ) < q := by
      have : log (5041 : ℝ) ≤ log ((q * r : ℕ) : ℝ) :=
        log_le_log (by norm_num) (by exact_mod_cast hn)
      linarith [eight_lt_log_5041]
    have h8' : 8 < q := by exact_mod_cast h8
    by_contra hc
    interval_cases q <;> norm_num at hq
  rcases Nat.lt_or_ge 5040 r with hr | hr
  · have h7r : SevenFree r := fun p hp hd => h7 p hp (dvd_mul_of_dvd_right hd q)
    have hlt : r < q * r := by nlinarith
    exact robinIneq_mul_of_robinIneq hq (by omega) hlog.le (IH r hlt hr h7r)
  · by_cases hs : r ∈ smallR
    · apply robinIneq_of_excOK (excOK_all r hs) hq
      unfold q0
      refine max_le hq11 ?_
      have : 5040 / r < q := (Nat.div_lt_iff_lt_mul (Nat.pos_of_ne_zero hr0)).mpr hn
      omega
    · have h3 : 3 ≤ r := by
        by_contra h; simp only [smallR, mem_insert] at hs; omega
      have hx : r ∉ exceptions := fun h => hs (by simp [smallR, h])
      exact robinIneq_mul_of_robinIneq hq (by omega) hlog.le (RobinFinite.robinIneq_of_le_5040 h3 hr hx)

/-! ### Large range: `log n ≥ 1.04·10⁷`, from `ThetaDusart 3.7 e^{16.12}` -/

/-- `ThetaDusart` is monotone in `a` and `Y` (for `Y ≥ 0`). -/
lemma thetaDusart_mono {a a' Y Y' : ℝ} (h : MertensThirdTheta.ThetaDusart a Y) (ha : a ≤ a') (hY : Y ≤ Y')
    (hY0 : 0 ≤ Y) : MertensThirdTheta.ThetaDusart a' Y' := fun x hx => by
  have hx0 : 0 ≤ x := hY0.trans (hY.trans hx)
  refine (h x (hY.trans hx)).trans ?_
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact mul_le_mul_of_nonneg_right ha hx0

lemma two_thousand_le_exp : (2000 : ℝ) ≤ exp (1612 / 100) := by leancert

/-- `ThetaDusart 3 2000` (the 5-free rung's hypothesis, Dusart's theorem form) implies the 7-free one. -/
lemma thetaDusart37_of_3_2000 (h : MertensThirdTheta.ThetaDusart 3 2000) :
    MertensThirdTheta.ThetaDusart (37 / 10) (exp (1612 / 100)) := by
  refine thetaDusart_mono h (by norm_num) ?_ (by norm_num)
  exact two_thousand_le_exp

/-- `0.99172 · e^ε < 1` for `0 ≤ ε ≤ 0.00827` (LeanCert, kernel). -/
lemma exp_small_lt7 : ∀ e ∈ Set.Icc (0 : ℝ) (827 / 100000), 99172 / 100000 * exp e < 1 := by
  certify_bound 20 (trust := kernel)

/-- **Large range for 7-free `n`**: `ThetaDusart 3.7 e^{16.12}`, every prime factor `≤ log n`, `log n ≥ 1.04·10⁷`. -/
theorem robinIneq_of_large_log7 (hθ : MertensThirdTheta.ThetaDusart (37 / 10) (exp (1612 / 100))) {n : ℕ}
    (h7 : SevenFree n) (hP : ∀ p ∈ n.primeFactors, (p : ℝ) ≤ log n) (hz : 10400000 ≤ log n) : RobinIneq n := by
  have hn0 : n ≠ 0 := by rintro rfl; simp at hz; linarith
  have hnr : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn0
  set z := log (n : ℝ) with hzdef
  have h1 := sigma_div_le_prod_f7 hn0 h7
  have h2 := prod_f7_le_of_le hP
  rw [prod_f7_eq] at h2
  have hQ := prod_one_sub_pow_seven_le (y := z) (by linarith)
  have hY2 : (2 : ℝ) ≤ exp (1612 / 100) := by linarith [add_one_le_exp (1612 / 100 : ℝ)]
  have hM := MertensThirdTheta.mertensProd_le hθ hY2 (RobinFiveFreeLiu.exp_1612_le.trans hz)
  set L := log z with hL
  have hL0' : (1615 / 100 : ℝ) ≤ L := RobinFiveFreeLiu.log_104_ge.trans (log_le_log (by norm_num) hz)
  have hL0 : 0 < L := by linarith
  set ε := 37 / 10 * (1 / (2 * L ^ 2) + 4 / (3 * L ^ 3)) with hε
  have hε0 : 0 ≤ ε := by positivity
  have hεb : ε ≤ 827 / 100000 := by
    have a1 : 1 / (2 * L ^ 2) ≤ 1 / (2 * (1615 / 100) ^ 2) :=
      one_div_le_one_div_of_le (by positivity) (by nlinarith)
    have a2 : 4 / (3 * L ^ 3) ≤ 4 / (3 * (1615 / 100) ^ 3) :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity)
        (by have := pow_le_pow_left₀ (by norm_num) hL0' 3; linarith)
    have : ε ≤ 37 / 10 * (1 / (2 * (1615 / 100) ^ 2) + 4 / (3 * (1615 / 100) ^ 3)) := by
      rw [hε]; nlinarith
    refine this.trans ?_; norm_num
  have hk : (99172 / 100000 : ℝ) * exp ε < 1 := exp_small_lt7 ε ⟨hε0, hεb⟩
  have hQ0 : 0 ≤ ∏ p ∈ S z, (1 - ((p : ℝ)⁻¹) ^ 7) := prod_nonneg fun p hp => by
    have h2 : (2 : ℝ) ≤ p := by exact_mod_cast (mem_S.mp hp).2.two_le
    have : (p : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
    have : ((p : ℝ)⁻¹) ^ 7 ≤ 1 := pow_le_one₀ (by positivity) this
    linarith
  have hM0 : 0 ≤ Gronwall.mertensProd z := (Nicolas.mertensProd_pos z).le
  have hg := exp_pos eulerMascheroniConstant
  set g := exp eulerMascheroniConstant
  have h3 : (∏ p ∈ S z, (1 - ((p : ℝ)⁻¹) ^ 7)) * Gronwall.mertensProd z ≤
      99172 / 100000 * (g * L * exp ε) := mul_le_mul hQ hM hM0 (by norm_num)
  have h4 : (sigma 1 n : ℝ) / n < g * L := by
    calc (sigma 1 n : ℝ) / n ≤ _ := h1.trans h2
      _ ≤ _ := h3
      _ = (g * L) * (99172 / 100000 * exp ε) := by ring
      _ < (g * L) * 1 := mul_lt_mul_of_pos_left hk (by positivity)
      _ = g * L := mul_one _
  unfold RobinIneq
  rw [div_lt_iff₀ hnr] at h4
  linarith

end LeanClassics.RobinSevenFree
