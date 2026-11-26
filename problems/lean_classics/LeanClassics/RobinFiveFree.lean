import LeanClassics.Gronwall
import LeanClassics.RobinPrimorialUncond
import LeanClassics.RobinSuperabundant

/-!
# Robin's inequality for 5-free `n`, conditional on Rosser–Schoenfeld (rung R3, complete)

Target: Choie–Lichiardopol–Moree–Solé (JTNB 19, 2007), Theorem 5: every 5-free `n > 5040` satisfies Robin's
inequality. Their proof uses one analytic input, their Lemma 4 = Rosser–Schoenfeld 1962:
`∏_{p ≤ x} p/(p − 1) ≤ e^γ (log x + 1/log x)` for `x > 1`. Here it is the named hypothesis `RSMertensThird`, stated
with the repo's `Gronwall.mertensProd x = ∏_{p ≤ x} (1 − 1/p)⁻¹`, so that a later formalization of that bound
discharges it with nothing else changed. Only `x ≥ 200` is ever used (`RSMertensThirdFrom 200`).

Session 2 (this part):
* `sigma_div_le_prod_f5`: for 5-free `n ≠ 0`, `σ(n)/n ≤ ∏_{p ∣ n} f5 p`, `f5 p = ∑_{i<5} p^{−i}`.
* `f5_eq`: `f5 p = (1 − p^{−5}) (1 − 1/p)⁻¹`.
* `prod_one_sub_pow_five_le`: `∏_{p ≤ y} (1 − p^{−5}) ≤ 0.96439` for `y ≥ 73` (exact rational over `p ≤ 73`).
* `robinIneq_of_large_log` (CLMS Lemma 15, upper range): `RSMertensThirdFrom 200`, `n` 5-free, every prime factor of
  `n` at most `log n`, `log n ≥ 200` ⇒ `RobinIneq n`.

Session 3:
* `sigma_prime_mul_le`: `σ(q r) ≤ (q + 1) σ(r)` for prime `q`.
* `loglog_step`: `(1 + 1/q) log log r ≤ log log (q r)` when `log (q r) ≤ q`.
* `robinIneq_of_large_prime` (CLMS Lemma 11, induction step): `n > 5040` 5-free, `q ∣ n` prime with `q > log n`,
  Robin for all smaller 5-free `m > 5040` ⇒ `RobinIneq n`. The cofactor `r = n/q` is either `> 5040` (induction),
  in `[3, 5040]` and not an exception (`RobinFinite`), or one of 28 small values (`excOK_all`, kernel-checked with
  `q ≥ max 11 (⌊5040/r⌋ + 1)`; smallest margin ≈ 0.071 at `r = 5040`). Unconditional.
* `robinIneq_of_mid` (CLMS Lemma 15, `73 < y < 200`): all prime factors `≤ y`, `y` prime, `y ≤ log n` ⇒ Robin,
  from `∏_{p ≤ y} f5 p < 1.78095 · log y` (`midOK_all`, kernel-checked; smallest margin ≈ 0.016 at `y = 113`).
  Unconditional.

Session 4 (assembly):
* `sigma_div_le_HR`, `prod_primorialK_le` (Hardy–Ramanujan reduction): with `A_t = {p ∣ n : e_p ≥ t}`,
  `σ(n)/n ≤ ∏_{t ≤ 4} ∏_{i < |A_t|} G p_i t` and `∏_{t ≤ 4} N_{|A_t|} ≤ n`.
* `hrRow_0` … `hrRow_21`, `hrOK_sound`: all 12650 count vectors `21 ≥ c₁ ≥ c₂ ≥ c₃ ≥ c₄`, kernel-checked
  (tables from `scripts/gen_robin_fivefree_tables.py`, each entry re-checked against `lg` by `logLo_ok`, `Atab_ok`).
* `robinIneq_of_small_primes` (CLMS Lemma 15, `P(n) ≤ 73`, `n ≥ 5760`). Unconditional.
* **`robinIneq_of_fiveFree_of_RS`**: `RSMertensThirdFrom 200` ⇒ every 5-free `n > 5040` satisfies Robin
  (strong induction; `n ≤ 5759` from `RobinFinite.robinIneq_of_le_5759`). `robinIneq_of_fiveFree`: the same from
  `RSMertensThird`. Planted control: `controls/plant_robin_fivefree.sh` (RED at lines {7 9 11 13}).
-/

open Real Finset LeanClassics.Robin
open ArithmeticFunction (sigma isMultiplicative_sigma sigma_one_apply_prime_pow)

noncomputable section

namespace LeanClassics.RobinFiveFree

/-- **Rosser–Schoenfeld 1962** (CLMS Lemma 4): `∏_{p ≤ x} p/(p − 1) ≤ e^γ (log x + 1/log x)` for `x > 1`.
A hypothesis here, not proved. -/
def RSMertensThird : Prop :=
  ∀ x : ℝ, 1 < x → Gronwall.mertensProd x ≤ exp eulerMascheroniConstant * (log x + 1 / log x)

/-- The same bound for `x ≥ X` only. -/
def RSMertensThirdFrom (X : ℝ) : Prop :=
  ∀ x : ℝ, X ≤ x → Gronwall.mertensProd x ≤ exp eulerMascheroniConstant * (log x + 1 / log x)

lemma rsMertensThirdFrom_of {X : ℝ} (hX : 1 < X) (h : RSMertensThird) : RSMertensThirdFrom X :=
  fun x hx => h x (hX.trans_le hx)

/-- `n` is 5-free: no `p^5` divides `n`. -/
def FiveFree (n : ℕ) : Prop := ∀ p : ℕ, p.Prime → ¬ p ^ 5 ∣ n

/-- `f5 p = 1 + 1/p + … + 1/p⁴`. -/
def f5 (p : ℕ) : ℝ := ∑ i ∈ range 5, ((p : ℝ)⁻¹) ^ i

lemma one_le_f5 (p : ℕ) : 1 ≤ f5 p := by
  unfold f5
  rw [sum_range_succ' _ 4]
  simp only [pow_zero]
  have : 0 ≤ ∑ i ∈ range 4, ((p : ℝ)⁻¹) ^ (i + 1) := sum_nonneg fun i _ => by positivity
  linarith

lemma f5_eq {p : ℕ} (hp : 2 ≤ p) : f5 p = (1 - ((p : ℝ)⁻¹) ^ 5) * (1 - 1 / (p : ℝ))⁻¹ := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp
  set x := (p : ℝ)⁻¹ with hx
  have hx1 : x ≤ 1 / 2 := by rw [hx]; exact inv_anti₀ (by norm_num) hp2 |>.trans_eq (by norm_num)
  have hne : (1 : ℝ) - x ≠ 0 := by intro h; linarith
  have e : f5 p = 1 + x + x ^ 2 + x ^ 3 + x ^ 4 := by
    simp only [f5, sum_range_succ, sum_range_zero, pow_zero, pow_one, ← hx]; ring
  rw [e, one_div, ← hx, eq_mul_inv_iff_mul_eq₀ hne]
  ring

lemma sigma_prime_pow_div_le {p a : ℕ} (hp : p.Prime) (ha : a ≤ 4) :
    (sigma 1 (p ^ a) : ℝ) / (p : ℝ) ^ a ≤ f5 p := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  rw [sigma_one_apply_prime_pow hp, div_le_iff₀ (by positivity)]
  push_cast
  rw [← sum_range_reflect]
  have h1 : ∀ j ∈ range (a + 1), (p : ℝ) ^ (a + 1 - 1 - j) = ((p : ℝ)⁻¹) ^ j * (p : ℝ) ^ a := by
    intro j hj
    have hj' : j ≤ a := Nat.lt_succ_iff.mp (mem_range.mp hj)
    rw [show a + 1 - 1 - j = a - j by omega, pow_sub₀ _ hp0.ne' hj', inv_pow, mul_comm]
  rw [sum_congr rfl h1, ← sum_mul, f5]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact sum_le_sum_of_subset_of_nonneg (range_subset_range.mpr (by omega)) fun i _ _ => by positivity

lemma factorization_le_four {n p : ℕ} (hn : n ≠ 0) (h5 : FiveFree n) (hp : p.Prime) :
    n.factorization p ≤ 4 := by
  by_contra h
  exact h5 p hp ((hp.pow_dvd_iff_le_factorization hn).mpr (by omega))

/-- **`σ(n)/n ≤ ∏_{p ∣ n} (1 + 1/p + … + 1/p⁴)` for 5-free `n`.** -/
theorem sigma_div_le_prod_f5 {n : ℕ} (hn : n ≠ 0) (h5 : FiveFree n) :
    (sigma 1 n : ℝ) / n ≤ ∏ p ∈ n.primeFactors, f5 p := by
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
    exact_mod_cast sigma_prime_pow_div_le hp (factorization_le_four hn h5 hp)

/-- The primes `≤ ⌊y⌋` (the index set of `Gronwall.mertensProd y`). -/
def S (y : ℝ) : Finset ℕ := (Icc 0 ⌊y⌋₊).filter Nat.Prime

lemma mem_S {y : ℝ} {p : ℕ} : p ∈ S y ↔ p ≤ ⌊y⌋₊ ∧ p.Prime := by
  simp [S]

lemma prod_f5_le_of_le {n : ℕ} {y : ℝ} (hy : ∀ p ∈ n.primeFactors, (p : ℝ) ≤ y) :
    ∏ p ∈ n.primeFactors, f5 p ≤ ∏ p ∈ S y, f5 p := by
  apply prod_le_prod_of_subset_of_one_le₀
  · intro p hp
    have hpr := Nat.prime_of_mem_primeFactors hp
    refine mem_S.mpr ⟨?_, hpr⟩
    exact Nat.le_floor (hy p hp)
  · intro p _; exact (zero_lt_one.trans_le (one_le_f5 p)).le
  · intro p _ _; exact one_le_f5 p

lemma prod_f5_eq (y : ℝ) :
    ∏ p ∈ S y, f5 p = (∏ p ∈ S y, (1 - ((p : ℝ)⁻¹) ^ 5)) * Gronwall.mertensProd y := by
  rw [Gronwall.mertensProd, ← S, ← prod_mul_distrib]
  exact prod_congr rfl fun p hp => f5_eq (mem_S.mp hp).2.two_le

/-! ### `∏_{p ≤ y} (1 − p^{−5}) ≤ 0.96439` for `y ≥ 73` -/

lemma primesLE_73 : (Icc 0 73).filter Nat.Prime =
    {2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73} := by
  decide +kernel

lemma prod_one_sub_pow_five_le {y : ℝ} (hy : 73 ≤ y) :
    ∏ p ∈ S y, (1 - ((p : ℝ)⁻¹) ^ 5) ≤ 96439 / 100000 := by
  have hsub : (Icc 0 73).filter Nat.Prime ⊆ S y := by
    intro p hp
    rw [mem_filter, mem_Icc] at hp
    refine mem_S.mpr ⟨le_trans hp.1.2 (Nat.le_floor (by exact_mod_cast hy)), hp.2⟩
  have hle1 : ∀ p ∈ S y, (1 - ((p : ℝ)⁻¹) ^ 5) ≤ 1 := fun p _ => by
    have : 0 ≤ ((p : ℝ)⁻¹) ^ 5 := by positivity
    linarith
  have hnn : ∀ p ∈ S y, 0 ≤ (1 - ((p : ℝ)⁻¹) ^ 5) := fun p hp => by
    have h2 : (2 : ℝ) ≤ p := by exact_mod_cast (mem_S.mp hp).2.two_le
    have : (p : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
    have : ((p : ℝ)⁻¹) ^ 5 ≤ 1 := pow_le_one₀ (by positivity) this
    linarith
  have hT : ∏ p ∈ (Icc 0 73).filter Nat.Prime, (1 - ((p : ℝ)⁻¹) ^ 5) ≤ 96439 / 100000 := by
    rw [primesLE_73]
    norm_num
  rw [← prod_sdiff hsub]
  have hA : ∏ p ∈ S y \ (Icc 0 73).filter Nat.Prime, (1 - ((p : ℝ)⁻¹) ^ 5) ≤ 1 :=
    prod_le_one₀ (fun p hp => hnn p (mem_sdiff.mp hp).1) (fun p hp => hle1 p (mem_sdiff.mp hp).1)
  have hB : 0 ≤ ∏ p ∈ (Icc 0 73).filter Nat.Prime, (1 - ((p : ℝ)⁻¹) ^ 5) :=
    prod_nonneg fun p hp => hnn p (hsub hp)
  have hA0 : 0 ≤ ∏ p ∈ S y \ (Icc 0 73).filter Nat.Prime, (1 - ((p : ℝ)⁻¹) ^ 5) :=
    prod_nonneg fun p hp => hnn p (mem_sdiff.mp hp).1
  nlinarith

/-! ### CLMS Lemma 15, upper range: `log n ≥ 200` -/

lemma log_two_hundred_ge : (5298 / 1000 : ℝ) ≤ log 200 := by
  have : log (200 : ℝ) = 3 * log 2 + 2 * log 5 := by
    rw [show (200 : ℝ) = 2 ^ 3 * 5 ^ 2 by norm_num, log_mul (by norm_num) (by norm_num), log_pow, log_pow]
    norm_num
  rw [this]; linarith [log_two_gt_d9, log_five_gt_d9]

/-- **CLMS Lemma 15 (range `log n ≥ 200`)**: under `RSMertensThirdFrom 200`, a 5-free `n` whose prime factors are
all `≤ log n`, with `log n ≥ 200`, satisfies Robin's inequality. -/
theorem robinIneq_of_large_log (hRS : RSMertensThirdFrom 200) {n : ℕ} (h5 : FiveFree n)
    (hP : ∀ p ∈ n.primeFactors, (p : ℝ) ≤ log n) (hz : 200 ≤ log n) : RobinIneq n := by
  have hn0 : n ≠ 0 := by rintro rfl; simp at hz; linarith
  have hnr : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn0
  set z := log (n : ℝ) with hzdef
  have h1 := sigma_div_le_prod_f5 hn0 h5
  have h2 := prod_f5_le_of_le hP
  rw [prod_f5_eq] at h2
  have hQ := prod_one_sub_pow_five_le (y := z) (by linarith)
  have hQ0 : 0 ≤ ∏ p ∈ S z, (1 - ((p : ℝ)⁻¹) ^ 5) := prod_nonneg fun p hp => by
    have h2 : (2 : ℝ) ≤ p := by exact_mod_cast (mem_S.mp hp).2.two_le
    have : (p : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
    have : ((p : ℝ)⁻¹) ^ 5 ≤ 1 := pow_le_one₀ (by positivity) this
    linarith
  have hM0 : 0 ≤ Gronwall.mertensProd z := (Nicolas.mertensProd_pos z).le
  have hRSz := hRS z hz
  set L := log z with hL
  have hL : 5298 / 1000 ≤ L := (log_two_hundred_ge).trans (log_le_log (by norm_num) hz)
  have hg := exp_pos eulerMascheroniConstant
  set g := exp eulerMascheroniConstant
  have h3 : (∏ p ∈ S z, (1 - ((p : ℝ)⁻¹) ^ 5)) * Gronwall.mertensProd z ≤
      96439 / 100000 * (g * (L + 1 / L)) :=
    mul_le_mul hQ hRSz hM0 (by norm_num)
  have hLL : 96439 / 100000 * (L + 1 / L) < L := by
    have hL0 : 0 < L := by linarith
    rw [show 96439 / 100000 * (L + 1 / L) = (96439 / 100000 * (L * L + 1)) / L by field_simp]
    rw [div_lt_iff₀ hL0]
    nlinarith
  have h4 : (sigma 1 n : ℝ) / n < g * L := by
    calc (sigma 1 n : ℝ) / n ≤ _ := h1.trans h2
      _ ≤ 96439 / 100000 * (g * (L + 1 / L)) := h3
      _ = g * (96439 / 100000 * (L + 1 / L)) := by ring
      _ < g * L := mul_lt_mul_of_pos_left hLL hg
  unfold RobinIneq
  rw [div_lt_iff₀ hnr] at h4
  linarith

/-! ### CLMS Lemma 11: the largest prime factor exceeds `log n` -/

/-- `σ(q r) ≤ (q + 1) σ(r)` for a prime `q`. -/
lemma sigma_prime_mul_le {q r : ℕ} (hq : q.Prime) (hr : r ≠ 0) :
    sigma 1 (q * r) ≤ (q + 1) * sigma 1 r := by
  set a := r.factorization q
  set m := r / q ^ a
  have hr' : q ^ a * m = r := Nat.ordProj_mul_ordCompl_eq_self r q
  have hcop : Nat.Coprime q m := Nat.coprime_ordCompl hq hr
  have hc1 : Nat.Coprime (q ^ (a + 1)) m := Nat.Coprime.pow_left _ hcop
  have hc0 : Nat.Coprime (q ^ a) m := Nat.Coprime.pow_left _ hcop
  have e1 : q * r = q ^ (a + 1) * m := by rw [← hr', pow_succ]; ring
  rw [e1, isMultiplicative_sigma.map_mul_of_coprime hc1]
  conv_rhs => rw [← hr', isMultiplicative_sigma.map_mul_of_coprime hc0]
  rw [sigma_one_apply_prime_pow hq, sigma_one_apply_prime_pow hq, ← mul_assoc]
  apply Nat.mul_le_mul_right
  rw [sum_range_succ' _ (a + 1)]
  have h1 : 1 ≤ ∑ i ∈ range (a + 1), q ^ i := by
    rw [sum_range_succ']; simp
  have h2 : ∑ i ∈ range (a + 1), q ^ (i + 1) = q * ∑ i ∈ range (a + 1), q ^ i := by
    rw [mul_sum]; exact sum_congr rfl fun i _ => by ring
  rw [h2]; simp only [pow_zero]
  nlinarith

/-- `(1 + 1/q) log log r ≤ log log (q r)` when `r > 1`, `q > 1` and `log (q r) ≤ q`. -/
lemma loglog_step {q r : ℝ} (hr : 1 < r) (hq : 1 < q) (hlog : log (q * r) ≤ q) :
    (1 + 1 / q) * log (log r) ≤ log (log (q * r)) := by
  have ha : 0 < log r := log_pos hr
  have hb : 0 < log q := log_pos hq
  have hL : log (q * r) = log q + log r := log_mul (by linarith) (by linarith)
  set a := log r
  set b := log q
  set L := log (q * r)
  have hL0 : 0 < L := by linarith
  have hq0 : 0 < q := by linarith
  -- log L − log a ≥ 1 − a/L = b/L
  have h1 : 1 - (L / a)⁻¹ ≤ log (L / a) := one_sub_inv_le_log_of_pos (div_pos hL0 ha)
  rw [log_div hL0.ne' ha.ne', inv_div] at h1
  have h2 : 1 - a / L = b / L := by field_simp; linarith
  -- log a ≤ b since a < L ≤ q
  have h3 : log a ≤ b := log_le_log ha (by linarith)
  have h4 : log a / q ≤ b / L := by
    calc log a / q ≤ b / q := div_le_div_of_nonneg_right h3 hq0.le
      _ ≤ b / L := div_le_div_of_nonneg_left hb.le hL0 hlog
  have : (1 + 1 / q) * log a = log a + log a / q := by ring
  linarith

/-- Transfer of Robin's inequality from `r` to `q r` (`q` prime, `log (q r) ≤ q`). -/
lemma robinIneq_mul_of_robinIneq {q r : ℕ} (hq : q.Prime) (hr : 1 < r) (hlog : log ((q * r : ℕ) : ℝ) ≤ q)
    (hR : RobinIneq r) : RobinIneq (q * r) := by
  unfold RobinIneq at *
  have hσ : (sigma 1 (q * r) : ℝ) ≤ (q + 1) * sigma 1 r := by
    exact_mod_cast sigma_prime_mul_le hq (by omega)
  have hq1 : (1 : ℝ) < q := by exact_mod_cast hq.one_lt
  have hr1 : (1 : ℝ) < r := by exact_mod_cast hr
  push_cast at hlog ⊢
  have hst := loglog_step hr1 hq1 hlog
  have hg := exp_pos eulerMascheroniConstant
  have hq0 : (0 : ℝ) < q := by linarith
  have hr0 : (0 : ℝ) < r := by linarith
  calc (sigma 1 (q * r) : ℝ) ≤ (q + 1) * sigma 1 r := hσ
    _ < (q + 1) * (exp eulerMascheroniConstant * r * log (log r)) :=
        mul_lt_mul_of_pos_left hR (by linarith)
    _ = exp eulerMascheroniConstant * (q * r) * ((1 + 1 / q) * log (log r)) := by field_simp
    _ ≤ exp eulerMascheroniConstant * (q * r) * log (log (q * r)) :=
        mul_le_mul_of_nonneg_left hst (by positivity)

/-- The 28 small cofactors `r` (`r ≤ 2` or a Robin exception). -/
def smallR : Finset ℕ := insert 1 (insert 2 exceptions)

/-- Lower bound for the cofactor-`r` prime: `q ≥ max 11 (⌊5040/r⌋ + 1)`. -/
def q0 (r : ℕ) : ℕ := max 11 (5040 / r + 1)

open LeanClassics.RobinPrimorialUncond in
/-- The certified check at a small cofactor `r`:
`(1 + 1/q0) σ(r)/r < 1.78095 · log log (q0 r)` (via `wlo`, `lg`). -/
def excOK (r : ℕ) : Bool :=
  let w := wlo ((q0 r * r : ℕ) : ℚ)
  decide (0 < w) && decide (0 < (lg w).lo) && decide (0 < r) &&
    decide ((1 + 1 / (q0 r : ℚ)) * ((sigma 1 r : ℕ) : ℚ) / r < 178095 / 100000 * (lg w).lo)

theorem excOK_all : ∀ r ∈ smallR, excOK r = true := by decide +kernel

open LeanClassics.RobinPrimorialUncond in
lemma robinIneq_of_excOK {q r : ℕ} (h : excOK r = true) (hq : q.Prime) (hqr : q0 r ≤ q) :
    RobinIneq (q * r) := by
  simp only [excOK, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hw, hlo⟩, hr⟩, hc⟩ := h
  set w := wlo ((q0 r * r : ℕ) : ℚ)
  set N : ℕ := q0 r * r
  have hq0pos : 0 < q0 r := lt_of_lt_of_le (by norm_num) (le_max_left 11 _)
  have hN1 : (1 : ℚ) ≤ (N : ℚ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (by positivity)
  -- 1.78095 · lo ≤ e^γ log log (q r)
  have hwN : (w : ℝ) ≤ log (N : ℝ) := by
    have := wlo_le hN1; push_cast at this ⊢; exact this
  have hNq : (N : ℝ) ≤ ((q * r : ℕ) : ℝ) := by exact_mod_cast Nat.mul_le_mul_right r hqr
  have hwr : (0 : ℝ) < w := by exact_mod_cast hw
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by positivity)
  have hll : log (w : ℝ) ≤ log (log ((q * r : ℕ) : ℝ)) :=
    log_le_log hwr (hwN.trans (log_le_log hN0 hNq))
  have hlg := lg_lo hw
  have hlo' : (0 : ℝ) < (lg w).lo := by exact_mod_cast hlo
  have hg := LeanClassics.EulerGammaBounds.exp_eulerMascheroniConstant_gt
  have hR : (178095 / 100000 : ℝ) * (lg w).lo ≤ exp eulerMascheroniConstant * log (log ((q * r : ℕ) : ℝ)) := by
    have : ((lg w).lo : ℝ) ≤ log (log ((q * r : ℕ) : ℝ)) := hlg.trans hll
    nlinarith
  -- σ(q r)/(q r) ≤ (1 + 1/q) σ(r)/r ≤ (1 + 1/q0) σ(r)/r
  have hc' : (1 + 1 / (q0 r : ℝ)) * (sigma 1 r : ℝ) / r < 178095 / 100000 * (lg w).lo := by
    have := (Rat.cast_lt (K := ℝ)).mpr hc
    push_cast at this
    exact this
  have hσ : (sigma 1 (q * r) : ℝ) ≤ (q + 1) * sigma 1 r := by
    exact_mod_cast sigma_prime_mul_le hq (by omega)
  have hqq : (q0 r : ℝ) ≤ q := by exact_mod_cast hqr
  have hq0r : (0 : ℝ) < q0 r := by exact_mod_cast hq0pos
  have hrr : (0 : ℝ) < r := by exact_mod_cast hr
  have hqr0 : (0 : ℝ) < q := by linarith
  have hs0 : (0 : ℝ) ≤ sigma 1 r := by positivity
  have hmono : (1 + 1 / (q : ℝ)) * (sigma 1 r : ℝ) / r ≤ (1 + 1 / (q0 r : ℝ)) * (sigma 1 r : ℝ) / r := by
    apply div_le_div_of_nonneg_right _ hrr.le
    apply mul_le_mul_of_nonneg_right _ hs0
    have := one_div_le_one_div_of_le hq0r hqq
    linarith
  unfold RobinIneq
  have hkey : (sigma 1 (q * r) : ℝ) / ((q * r : ℕ) : ℝ) < exp eulerMascheroniConstant * log (log ((q * r : ℕ) : ℝ)) := by
    have e : (q + 1) * (sigma 1 r : ℝ) / ((q * r : ℕ) : ℝ) = (1 + 1 / (q : ℝ)) * (sigma 1 r : ℝ) / r := by
      push_cast; field_simp
    calc (sigma 1 (q * r) : ℝ) / ((q * r : ℕ) : ℝ) ≤ (q + 1) * (sigma 1 r : ℝ) / ((q * r : ℕ) : ℝ) :=
          div_le_div_of_nonneg_right hσ (by positivity)
      _ = _ := e
      _ ≤ _ := hmono
      _ < _ := hc'
      _ ≤ _ := hR
  have hpos : (0 : ℝ) < ((q * r : ℕ) : ℝ) := by push_cast; positivity
  rw [div_lt_iff₀ hpos] at hkey
  push_cast at hkey ⊢
  linarith

lemma eight_lt_log_5041 : (8 : ℝ) < log 5041 := by
  rw [lt_log_iff_exp_lt (by norm_num)]
  have h := Real.exp_one_lt_d9
  have h8 : exp 8 = exp 1 ^ 8 := by rw [← exp_nat_mul]; norm_num
  rw [h8]
  calc exp 1 ^ 8 < (2.7182818286 : ℝ) ^ 8 := by gcongr
    _ < 5041 := by norm_num

/-- **CLMS Lemma 11 (induction step)**: if `n > 5040` is 5-free, `q` is its largest prime factor and `q > log n`,
then Robin's inequality for `n` follows from Robin's inequality for every smaller 5-free `m > 5040`. -/
theorem robinIneq_of_large_prime {n q : ℕ} (h5 : FiveFree n) (hn : 5040 < n) (hq : q.Prime) (hqn : q ∣ n)
    (hlog : log (n : ℝ) < q)
    (IH : ∀ m, m < n → 5040 < m → FiveFree m → RobinIneq m) : RobinIneq n := by
  obtain ⟨r, rfl⟩ := hqn
  have hr0 : r ≠ 0 := by rintro rfl; simp at hn
  have hq2 := hq.two_le
  -- q ≥ 11: q > log n > 8 and q is prime
  have hq11 : 11 ≤ q := by
    have h8 : (8 : ℝ) < q := by
      have : log (5041 : ℝ) ≤ log ((q * r : ℕ) : ℝ) :=
        log_le_log (by norm_num) (by exact_mod_cast hn)
      linarith [eight_lt_log_5041]
    have h8' : 8 < q := by exact_mod_cast h8
    by_contra hc
    interval_cases q <;> norm_num at hq
  rcases Nat.lt_or_ge 5040 r with hr | hr
  · -- r > 5040: induction
    have h5r : FiveFree r := fun p hp hd => h5 p hp (dvd_mul_of_dvd_right hd q)
    have hlt : r < q * r := by nlinarith
    exact robinIneq_mul_of_robinIneq hq (by omega) hlog.le (IH r hlt hr h5r)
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

/-! ### CLMS Lemma 15, middle range: `73 < P(n) < 200` -/

/-- `f5` over `ℚ`. -/
def f5Q (p : ℕ) : ℚ := ∑ i ∈ range 5, (1 / (p : ℚ)) ^ i

/-- `∏_{p ≤ y} f5 p` over `ℚ`. -/
def P5Q (y : ℕ) : ℚ := ∏ p ∈ (Icc 0 y).filter Nat.Prime, f5Q p

open LeanClassics.RobinPrimorialUncond in
/-- The certified check at `y`: `∏_{p ≤ y} f5 p < 1.78095 · log y`. -/
def midOK (y : ℕ) : Bool := decide (P5Q y < 178095 / 100000 * (lg y).lo)

theorem midOK_all : ∀ y ∈ (Ioo 73 200).filter Nat.Prime, midOK y = true := by decide +kernel

lemma P5Q_cast (y : ℕ) : (P5Q y : ℝ) = ∏ p ∈ S (y : ℝ), f5 p := by
  rw [P5Q, S, Nat.floor_natCast]
  push_cast
  refine prod_congr rfl fun p _ => ?_
  simp [f5Q, f5]

open LeanClassics.RobinPrimorialUncond in
/-- **CLMS Lemma 15 (range `73 < y < 200`)**: a 5-free `n` whose prime factors are all `≤ y`, for a prime
`73 < y < 200` with `y ≤ log n`, satisfies Robin's inequality. Unconditional. -/
theorem robinIneq_of_mid {n y : ℕ} (h5 : FiveFree n) (hy : y.Prime) (hy1 : 73 < y) (hy2 : y < 200)
    (hP : ∀ p ∈ n.primeFactors, p ≤ y) (hyn : (y : ℝ) ≤ log n) : RobinIneq n := by
  have hn0 : n ≠ 0 := by
    rintro rfl; simp at hyn; have : (0 : ℝ) < y := by exact_mod_cast hy.pos
    linarith
  have hnr : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn0
  have hc := midOK_all y (by simp [hy, hy1, hy2])
  simp only [midOK, decide_eq_true_eq] at hc
  have hc' : (P5Q y : ℝ) < 178095 / 100000 * (lg y).lo := by
    have := (Rat.cast_lt (K := ℝ)).mpr hc
    push_cast at this
    exact this
  have h1 := sigma_div_le_prod_f5 hn0 h5
  have h2 := prod_f5_le_of_le (n := n) (y := (y : ℝ)) (fun p hp => by exact_mod_cast hP p hp)
  rw [← P5Q_cast] at h2
  have hy0 : (0 : ℚ) < y := by exact_mod_cast hy.pos
  have hlg := lg_lo hy0
  push_cast at hlg
  have hyr : (0 : ℝ) < y := by exact_mod_cast hy.pos
  have hlog : log (y : ℝ) ≤ log (log n) := log_le_log hyr hyn
  have hg := LeanClassics.EulerGammaBounds.exp_eulerMascheroniConstant_gt
  have hlo0 : (0 : ℝ) ≤ log (y : ℝ) := log_nonneg (by exact_mod_cast hy.one_lt.le)
  have h3 : (178095 / 100000 : ℝ) * (lg y).lo ≤ exp eulerMascheroniConstant * log (log n) := by
    have : (178095 / 100000 : ℝ) * (lg y).lo ≤ 178095 / 100000 * log y := by linarith
    nlinarith
  have h4 : (sigma 1 n : ℝ) / n < exp eulerMascheroniConstant * log (log n) := by linarith
  unfold RobinIneq
  rw [div_lt_iff₀ hnr] at h4
  linarith

/-! ### CLMS Lemma 15, lower range: `P(n) ≤ 73` (Hardy–Ramanujan reduction)

Write `e_p` for the exponent of `p` in `n` and `A_t = {p ∣ n : e_p ≥ t}` (`t = 1..4`, `n` 5-free). Then
`σ(n)/n = ∏_t ∏_{p ∈ A_t} G p t` with `G p t = 1 + 1/(p + p² + … + p^t)`, antitone in `p`, so
`σ(n)/n ≤ ∏_t ∏_{i < |A_t|} G p_i t`, while `n = ∏_t ∏_{p ∈ A_t} p ≥ ∏_t N_{|A_t|}`. The ratio and the product
only depend on the four counts `c_t = |A_t|` (`21 ≥ c₁ ≥ c₂ ≥ c₃ ≥ c₄`), and all 12650 count vectors are checked
by the kernel (`hrOK_all`). -/

/-- `G p t = 1 + 1/(p (1 + p + … + p^{t−1}))`. -/
def G (p t : ℕ) : ℝ := 1 + 1 / ((p : ℝ) * ∑ i ∈ range t, (p : ℝ) ^ i)

lemma one_le_G (p t : ℕ) : 1 ≤ G p t := by
  unfold G
  have : 0 ≤ 1 / ((p : ℝ) * ∑ i ∈ range t, (p : ℝ) ^ i) := by positivity
  linarith

lemma G_anti {p q t : ℕ} (hp : p.Prime) (hpq : p ≤ q) : G q t ≤ G p t := by
  unfold G
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · simp
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp.one_lt.le
  have hpq' : (p : ℝ) ≤ q := by exact_mod_cast hpq
  have hs : (1 : ℝ) ≤ ∑ i ∈ range t, (p : ℝ) ^ i := by
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_lt ht
    rw [zero_add, sum_range_succ']
    simp only [pow_zero]
    have : 0 ≤ ∑ i ∈ range t, (p : ℝ) ^ (i + 1) := sum_nonneg fun i _ => by positivity
    linarith
  have hD : 0 < (p : ℝ) * ∑ i ∈ range t, (p : ℝ) ^ i := by positivity
  have hle : (p : ℝ) * ∑ i ∈ range t, (p : ℝ) ^ i ≤ (q : ℝ) * ∑ i ∈ range t, (q : ℝ) ^ i := by
    apply mul_le_mul hpq' _ (by positivity) (by linarith)
    exact sum_le_sum fun i _ => pow_le_pow_left₀ (by linarith) hpq' i
  linarith [one_div_le_one_div_of_le hD hle]

lemma sigma_pow_div_eq_prod_G {p : ℕ} (hp : p.Prime) (a : ℕ) :
    (sigma 1 (p ^ a) : ℝ) / (p : ℝ) ^ a = ∏ t ∈ Icc 1 a, G p t := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  induction a with
  | zero => simp
  | succ a ih =>
    rw [prod_Icc_succ_top (by omega), ← ih]
    rw [sigma_one_apply_prime_pow hp, sigma_one_apply_prime_pow hp]
    push_cast
    set s := ∑ i ∈ range (a + 1), (p : ℝ) ^ i with hs
    have hs1 : (1 : ℝ) ≤ s := by
      rw [hs, sum_range_succ']
      simp only [pow_zero]
      have : 0 ≤ ∑ i ∈ range a, (p : ℝ) ^ (i + 1) := sum_nonneg fun i _ => by positivity
      linarith
    have e1 : ∑ i ∈ range (a + 1 + 1), (p : ℝ) ^ i = p * s + 1 := by
      rw [sum_range_succ', hs, mul_sum]
      simp only [pow_zero, pow_succ]
      congr 1
      exact sum_congr rfl fun i _ => by ring
    rw [e1, G, ← hs]
    have : (0 : ℝ) < s := by linarith
    field_simp
    ring

lemma prod_Icc_eq_ite {M : Type*} [CommMonoid M] (f : ℕ → M) {e : ℕ} (he : e ≤ 4) :
    ∏ t ∈ Icc 1 e, f t = ∏ t ∈ Icc 1 4, (if t ≤ e then f t else 1) := by
  rw [← prod_filter]
  congr 1
  ext t
  simp only [mem_Icc, mem_filter]
  omega

/-- `A n t`: the primes dividing `n` to at least the `t`-th power. -/
def A (n t : ℕ) : Finset ℕ := n.primeFactors.filter fun p => t ≤ n.factorization p

lemma A_prime {n t p : ℕ} (hp : p ∈ A n t) : p.Prime :=
  Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1

lemma sigma_div_eq_prod {n : ℕ} (hn : n ≠ 0) :
    (sigma 1 n : ℝ) / n = ∏ p ∈ n.primeFactors, (sigma 1 (p ^ n.factorization p) : ℝ) /
      (p : ℝ) ^ n.factorization p := by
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

/-- **Hardy–Ramanujan bound**: `σ(n)/n ≤ ∏_{t=1}^{4} ∏_{i < |A_t|} G p_i t` for 5-free `n`. -/
theorem sigma_div_le_HR {n : ℕ} (hn : n ≠ 0) (h5 : FiveFree n) :
    (sigma 1 n : ℝ) / n ≤ ∏ t ∈ Icc 1 4, ∏ i ∈ range (A n t).card, G (Nat.nth Nat.Prime i) t := by
  rw [sigma_div_eq_prod hn]
  have e1 : ∀ p ∈ n.primeFactors, (sigma 1 (p ^ n.factorization p) : ℝ) / (p : ℝ) ^ n.factorization p =
      ∏ t ∈ Icc 1 4, (if t ≤ n.factorization p then G p t else 1) := fun p hp => by
    have hpr := Nat.prime_of_mem_primeFactors hp
    rw [sigma_pow_div_eq_prod_G hpr, prod_Icc_eq_ite _ (factorization_le_four hn h5 hpr)]
  rw [prod_congr rfl e1, prod_comm]
  refine prod_le_prod₀ (fun t _ => prod_nonneg fun p _ => ?_) (fun t _ => ?_)
  · split_ifs
    · exact (zero_le_one.trans (one_le_G p t))
    · exact zero_le_one
  · rw [prod_ite, prod_const_one, mul_one]
    exact RobinOddSquarefree.prod_le_prod_nth (fun p => G p t)
      (fun p _ => zero_le_one.trans (one_le_G p t)) (fun p q hp hpq => G_anti hp hpq) _
      (fun p hp => A_prime hp)

/-- `∏_{t=1}^{4} N_{|A_t|} ≤ n` for 5-free `n`. -/
theorem prod_primorialK_le {n : ℕ} (hn : n ≠ 0) (h5 : FiveFree n) :
    ∏ t ∈ Icc 1 4, Nicolas.primorialK (A n t).card ≤ n := by
  have hn' : n = ∏ p ∈ n.primeFactors, p ^ n.factorization p := by
    conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hn]
    rfl
  have e1 : ∀ p ∈ n.primeFactors, p ^ n.factorization p =
      ∏ t ∈ Icc 1 4, (if t ≤ n.factorization p then p else 1) := fun p hp => by
    have hpr := Nat.prime_of_mem_primeFactors hp
    rw [← prod_Icc_eq_ite (fun _ => p) (factorization_le_four hn h5 hpr), prod_const, Nat.card_Icc,
      Nat.add_sub_cancel]
  conv_rhs => rw [hn', prod_congr rfl e1, prod_comm]
  refine prod_le_prod fun t _ => ?_
  rw [prod_ite, prod_const_one, mul_one]
  exact (Nicolas.prod_primes_bounds _ fun p hp => A_prime hp).1

lemma A_card_le {n t : ℕ} (hP : ∀ p ∈ n.primeFactors, p ≤ 73) : (A n t).card ≤ 21 := by
  have hsub : A n t ⊆ (Icc 0 73).filter Nat.Prime := by
    intro p hp
    have hpf := (mem_filter.mp hp).1
    simp only [mem_filter, mem_Icc]
    exact ⟨⟨Nat.zero_le _, hP p hpf⟩, A_prime hp⟩
  calc (A n t).card ≤ ((Icc 0 73).filter Nat.Prime).card := card_le_card hsub
    _ = 21 := by rw [primesLE_73]; rfl

lemma A_card_anti {n t : ℕ} : (A n (t + 1)).card ≤ (A n t).card := by
  apply card_le_card
  intro p hp
  simp only [A, mem_filter] at hp ⊢
  exact ⟨hp.1, by omega⟩

/-! #### The kernel check over count vectors -/

/-- The first 21 primes (`≤ 73`). -/
def prL : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73]

/-- The `i`-th prime, `i < 21`, computably. -/
def pr (i : ℕ) : ℕ := prL.getD i 0

lemma nth_of_count {p i : ℕ} (hp : p.Prime) (hc : Nat.count Nat.Prime p = i) : Nat.nth Nat.Prime i = p :=
  hc ▸ Nat.nth_count hp

lemma nth_prime_eq {i : ℕ} (hi : i < 21) : Nat.nth Nat.Prime i = pr i := by
  interval_cases i <;> exact nth_of_count (by norm_num [pr, prL]) (by decide +kernel)

/-- `G` over `ℚ`. -/
def GQ (p t : ℕ) : ℚ := 1 + 1 / ((p : ℚ) * ∑ i ∈ range t, (p : ℚ) ^ i)

/-- One layer of the Hardy–Ramanujan ratio: `∏_{i < c} G p_i t`. -/
def RQ (c t : ℕ) : ℚ := ∏ i ∈ range c, GQ (pr i) t

/-- `N_c` computably. -/
def MQ (c : ℕ) : ℕ := ∏ i ∈ range c, pr i

/-- Literal lower bounds for `log p_i` (generated by `scripts/gen_robin_fivefree_tables.py`, checked by
`logLo_ok`). -/
def logLoL : List ℚ := [726712/1048576, 1151873/1048576, 1687513/1048576, 2040329/1048576, 2514270/1048576, 2689439/1048576, 2970734/1048576, 3087363/1048576, 3287699/1048576, 3530760/1048576, 3600691/1048576, 3786217/1048576, 3893857/1048576, 3943799/1048576, 4037067/1048576, 4163047/1048576, 4275503/1048576, 4310458/1048576, 4408834/1048576, 4469638/1048576, 4498767/1048576]

/-- Literal thresholds `AtabN[j]/1024 ≥ exp((64 + j)/64)` (same script; checked by `Atab_ok`). -/
def AtabN : List ℕ := [2784, 2828, 2873, 2918, 2964, 3011, 3058, 3106, 3155, 3205, 3255, 3306, 3358, 3411, 3465, 3520, 3575, 3631, 3688, 3747, 3806, 3865, 3926, 3988, 4051, 4115, 4179, 4245, 4312, 4380, 4449, 4519, 4590, 4662, 4736, 4810, 4886, 4963, 5041, 5121, 5201, 5283, 5366, 5451, 5537, 5624, 5712, 5802, 5894, 5987, 6081, 6177, 6274, 6373, 6473, 6575, 6678, 6784, 6890, 6999, 7109, 7221, 7335, 7450, 7568, 7687, 7808, 7931, 8056, 8183, 8311, 8442, 8575, 8710, 8847, 8987, 9128, 9272, 9418, 9566, 9717, 9870, 10025, 10183, 10344, 10506, 10672, 10840, 11011, 11184, 11360, 11539, 11721, 11905, 12093, 12283, 12477, 12673, 12873, 13075, 13281, 13490, 13703, 13919, 14138, 14360, 14587, 14816, 15050, 15287, 15527, 15772, 16020, 16272, 16529, 16789, 17053, 17322, 17595, 17872, 18153, 18439, 18729, 19024, 19324, 19628, 19937, 20251, 20570, 20894, 21223, 21557, 21897, 22242, 22592, 22948, 23309, 23676, 24049, 24428, 24812, 25203, 25600, 26003, 26412, 26828, 27251, 27680, 28116, 28559, 29008, 29465, 29929, 30400, 30879, 31365, 31859, 32361, 32871, 33388, 33914, 34448, 34991, 35542, 36101, 36670, 37247, 37834, 38430, 39035, 39650, 40274, 40908, 41552, 42207, 42871, 43546, 44232, 44929, 45636, 46355, 47085, 47826, 48580, 49345, 50122, 50911, 51713, 52527, 53354, 54194, 55048, 55915, 56795, 57690, 58598, 59521, 60458, 61410, 62377, 63359, 64357, 65371, 66400, 67446, 68508, 69587, 70683, 71796, 72926, 74075, 75241, 76426, 77630, 78852, 80094, 81355, 82636, 83938, 85259, 86602, 87966, 89351, 90758, 92187, 93639, 95114, 96611, 98133, 99678, 101248, 102842, 104462, 106107, 107778, 109475, 111199, 112950, 114729, 116535, 118371, 120235, 122128, 124051, 126005, 127989, 130005, 132052, 134131, 136244, 138389, 140569, 142782, 145031, 147315, 149634, 151991, 154384, 156815, 159285, 161793, 164341, 166929, 169558, 172228, 174940, 177695, 180493, 183336, 186223, 189155, 192134, 195160, 198233, 201355, 204526, 207747, 211018, 214341, 217717, 221145, 224628, 228165, 231758, 235408, 239115, 242880, 246705, 250590, 254536, 258545, 262616, 266752, 270952, 275219, 279553, 283956, 288427, 292969, 297583, 302269, 307029, 311864, 316775, 321764, 326831, 331978, 337206, 342516, 347910, 353388, 358954, 364606, 370348, 376180, 382104, 388121, 394233, 400442, 406748, 413153]

/-- `Atab j = AtabN[j]/1024`. -/
def Atab (j : ℕ) : ℚ := (AtabN.getD j 0 : ℚ) / 1024

def logLo (i : ℕ) : ℚ := logLoL.getD i 0

/-- `∑_{i < c} logLo i`, a lower bound for `log N_c`. -/
def LL (c : ℕ) : ℚ := ∑ i ∈ range c, logLo i

open LeanClassics.RobinPrimorialUncond in
theorem logLo_ok : ∀ i ∈ range 21, logLo i ≤ (lg (pr i)).lo := by decide +kernel

open LeanClassics.RobinPrimorialUncond in
theorem Atab_ok : ∀ j ∈ range 321, 0 < Atab j ∧ ((64 + j : ℕ) : ℚ) / 64 ≤ (lg (Atab j)).lo := by
  decide +kernel

open LeanClassics.RobinPrimorialUncond in
theorem L5760_ok : (8658 / 1000 : ℚ) ≤ (lg 5760).lo ∧ (2158 / 1000 : ℚ) ≤ (lg (8658 / 1000)).lo := by
  decide +kernel

/-- The check at one count vector. -/
def hrOK (c1 c2 c3 c4 : ℕ) : Bool :=
  let R := RQ c1 1 * RQ c2 2 * RQ c3 3 * RQ c4 4
  if MQ c1 * MQ c2 * MQ c3 * MQ c4 ≤ 5760 then decide (R < 178095 / 100000 * (2158 / 1000))
  else
    let k := ⌊R * 64 / (178095 / 100000)⌋₊ + 1
    decide (64 ≤ k) && decide (k - 64 < 321) && decide (Atab (k - 64) ≤ LL c1 + LL c2 + LL c3 + LL c4)

/-- All count vectors with first entry `c1`. -/
def hrRow (c1 : ℕ) : Bool :=
  (List.range (c1 + 1)).all fun c2 => (List.range (c2 + 1)).all fun c3 =>
    (List.range (c3 + 1)).all fun c4 => hrOK c1 c2 c3 c4

theorem hrRow_0 : hrRow 0 = true := by decide +kernel
theorem hrRow_1 : hrRow 1 = true := by decide +kernel
theorem hrRow_2 : hrRow 2 = true := by decide +kernel
theorem hrRow_3 : hrRow 3 = true := by decide +kernel
theorem hrRow_4 : hrRow 4 = true := by decide +kernel
theorem hrRow_5 : hrRow 5 = true := by decide +kernel
theorem hrRow_6 : hrRow 6 = true := by decide +kernel
theorem hrRow_7 : hrRow 7 = true := by decide +kernel
theorem hrRow_8 : hrRow 8 = true := by decide +kernel
theorem hrRow_9 : hrRow 9 = true := by decide +kernel
theorem hrRow_10 : hrRow 10 = true := by decide +kernel
theorem hrRow_11 : hrRow 11 = true := by decide +kernel
theorem hrRow_12 : hrRow 12 = true := by decide +kernel
theorem hrRow_13 : hrRow 13 = true := by decide +kernel
theorem hrRow_14 : hrRow 14 = true := by decide +kernel
theorem hrRow_15 : hrRow 15 = true := by decide +kernel
theorem hrRow_16 : hrRow 16 = true := by decide +kernel
theorem hrRow_17 : hrRow 17 = true := by decide +kernel
theorem hrRow_18 : hrRow 18 = true := by decide +kernel
theorem hrRow_19 : hrRow 19 = true := by decide +kernel
theorem hrRow_20 : hrRow 20 = true := by decide +kernel
theorem hrRow_21 : hrRow 21 = true := by decide +kernel

lemma hrRow_all {c1 : ℕ} (h : c1 ≤ 21) : hrRow c1 = true := by
  interval_cases c1
  · exact hrRow_0
  · exact hrRow_1
  · exact hrRow_2
  · exact hrRow_3
  · exact hrRow_4
  · exact hrRow_5
  · exact hrRow_6
  · exact hrRow_7
  · exact hrRow_8
  · exact hrRow_9
  · exact hrRow_10
  · exact hrRow_11
  · exact hrRow_12
  · exact hrRow_13
  · exact hrRow_14
  · exact hrRow_15
  · exact hrRow_16
  · exact hrRow_17
  · exact hrRow_18
  · exact hrRow_19
  · exact hrRow_20
  · exact hrRow_21

lemma hrOK_of {c1 c2 c3 c4 : ℕ} (h1 : c1 ≤ 21) (h2 : c2 ≤ c1) (h3 : c3 ≤ c2) (h4 : c4 ≤ c3) :
    hrOK c1 c2 c3 c4 = true := by
  have := hrRow_all h1
  simp only [hrRow, List.all_eq_true, List.mem_range] at this
  exact this c2 (by omega) c3 (by omega) c4 (by omega)

/-! #### Soundness of the check -/

lemma RQ_cast {c t : ℕ} (hc : c ≤ 21) : (RQ c t : ℝ) = ∏ i ∈ range c, G (Nat.nth Nat.Prime i) t := by
  rw [RQ]
  push_cast
  refine prod_congr rfl fun i hi => ?_
  rw [nth_prime_eq (by have := mem_range.mp hi; omega)]
  simp [GQ, G]

lemma MQ_eq {c : ℕ} (hc : c ≤ 21) : MQ c = Nicolas.primorialK c := by
  rw [MQ, Nicolas.primorialK]
  exact prod_congr rfl fun i hi => (nth_prime_eq (by have := mem_range.mp hi; omega)).symm

lemma LL_le {c : ℕ} (hc : c ≤ 21) : (LL c : ℝ) ≤ log (MQ c) := by
  rw [LL, MQ]
  push_cast
  have hpos : ∀ i ∈ range c, ((pr i : ℕ) : ℝ) ≠ 0 := fun i hi => by
    have := nth_prime_eq (i := i) (by have := mem_range.mp hi; omega)
    rw [← this]; exact_mod_cast (Nat.prime_nth_prime i).ne_zero
  rw [log_prod hpos]
  refine sum_le_sum fun i hi => ?_
  have hi' : i < 21 := by have := mem_range.mp hi; omega
  have h1 := logLo_ok i (mem_range.mpr hi')
  have hp : (0 : ℚ) < pr i := by
    rw [← nth_prime_eq hi']; exact_mod_cast (Nat.prime_nth_prime i).pos
  have h2 := RobinPrimorialUncond.lg_lo hp
  have h1' : (logLo i : ℝ) ≤ (RobinPrimorialUncond.lg (pr i)).lo := by exact_mod_cast h1
  push_cast at h2
  linarith

lemma prod_Icc_four {M : Type*} [CommMonoid M] (f : ℕ → M) : ∏ t ∈ Icc 1 4, f t = f 1 * f 2 * f 3 * f 4 := by
  rw [show Icc 1 4 = {1, 2, 3, 4} by rfl]
  simp [prod_insert, mul_assoc]

lemma log_log_5760_ge {N : ℕ} (hN : 5760 ≤ N) : (2158 / 1000 : ℝ) ≤ log (log N) := by
  obtain ⟨h1, h2⟩ := L5760_ok
  have a1 := RobinPrimorialUncond.lg_lo (q := 5760) (by norm_num)
  have a2 := RobinPrimorialUncond.lg_lo (q := 8658 / 1000) (by norm_num)
  have b1 : ((8658 / 1000 : ℚ) : ℝ) ≤ ((RobinPrimorialUncond.lg 5760).lo : ℝ) := by exact_mod_cast h1
  have b2 : ((2158 / 1000 : ℚ) : ℝ) ≤ ((RobinPrimorialUncond.lg (8658 / 1000)).lo : ℝ) := by exact_mod_cast h2
  push_cast at a1 a2 b1 b2
  have c1 : log (5760 : ℝ) ≤ log N := log_le_log (by norm_num) (by exact_mod_cast hN)
  have c2 : log (8658 / 1000 : ℝ) ≤ log (log N) := log_le_log (by norm_num) (by linarith)
  linarith

/-- Soundness: a passed check at `(c₁, c₂, c₃, c₄)` bounds the ratio by `e^γ log log N` for every
`N ≥ max(5760, N_{c₁} N_{c₂} N_{c₃} N_{c₄})`. -/
theorem hrOK_sound {c1 c2 c3 c4 N : ℕ} (h : hrOK c1 c2 c3 c4 = true) (h1 : c1 ≤ 21) (h2 : c2 ≤ 21)
    (h3 : c3 ≤ 21) (h4 : c4 ≤ 21) (hN : 5760 ≤ N) (hM : MQ c1 * MQ c2 * MQ c3 * MQ c4 ≤ N) :
    ((RQ c1 1 * RQ c2 2 * RQ c3 3 * RQ c4 4 : ℚ) : ℝ) < exp eulerMascheroniConstant * log (log N) := by
  have hg := LeanClassics.EulerGammaBounds.exp_eulerMascheroniConstant_gt
  set R := RQ c1 1 * RQ c2 2 * RQ c3 3 * RQ c4 4 with hR
  unfold hrOK at h
  simp only [← hR] at h
  split_ifs at h with hm
  · have hc : (R : ℝ) < 178095 / 100000 * (2158 / 1000) := by
      have := (Rat.cast_lt (K := ℝ)).mpr (of_decide_eq_true h)
      push_cast at this; exact this
    have := log_log_5760_ge hN
    nlinarith
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨hk1, hk2⟩, hA⟩ := h
    set k := ⌊R * 64 / (178095 / 100000)⌋₊ + 1 with hk
    obtain ⟨hA0, hAk⟩ := Atab_ok (k - 64) (mem_range.mpr hk2)
    rw [show 64 + (k - 64) = k by omega] at hAk
    set a := Atab (k - 64) with ha_def
    -- R < 1.78095 · k/64
    have hR0 : 0 ≤ R := by
      rw [hR]; unfold RQ GQ
      refine mul_nonneg (mul_nonneg (mul_nonneg ?_ ?_) ?_) ?_ <;>
        exact prod_nonneg fun i _ => by positivity
    have hRk : R < 178095 / 100000 * ((k : ℚ) / 64) := by
      have e : R * 64 / (178095 / 100000) < k := by
        rw [hk]; push_cast; exact Nat.lt_floor_add_one _
      rw [div_lt_iff₀ (by norm_num)] at e
      linarith
    have hRk' : (R : ℝ) < 178095 / 100000 * ((k : ℝ) / 64) := by
      have := (Rat.cast_lt (K := ℝ)).mpr hRk
      push_cast at this; exact this
    -- k/64 ≤ log a ≤ log (∑ LL) ≤ log log M ≤ log log N
    have ha := RobinPrimorialUncond.lg_lo hA0
    have hka : ((k : ℚ) / 64 : ℝ) ≤ ((RobinPrimorialUncond.lg a).lo : ℝ) := by
      have := (Rat.cast_le (K := ℝ)).mpr hAk; push_cast at this ⊢; exact this
    have hA' : (a : ℝ) ≤ (LL c1 : ℝ) + LL c2 + LL c3 + LL c4 := by
      have := (Rat.cast_le (K := ℝ)).mpr hA; push_cast at this; exact this
    have hMpos : ∀ c, c ≤ 21 → 0 < MQ c := fun c hc => by
      rw [MQ_eq hc]; exact Nicolas.primorialK_pos c
    have hlogM : (LL c1 : ℝ) + LL c2 + LL c3 + LL c4 ≤ log ((MQ c1 * MQ c2 * MQ c3 * MQ c4 : ℕ) : ℝ) := by
      have p1 := hMpos c1 h1; have p2 := hMpos c2 h2; have p3 := hMpos c3 h3; have p4 := hMpos c4 h4
      push_cast
      rw [log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
        log_mul (by positivity) (by positivity)]
      linarith [LL_le h1, LL_le h2, LL_le h3, LL_le h4]
    have hMN : log ((MQ c1 * MQ c2 * MQ c3 * MQ c4 : ℕ) : ℝ) ≤ log N := by
      have : 0 < MQ c1 * MQ c2 * MQ c3 * MQ c4 := by
        have p1 := hMpos c1 h1; have p2 := hMpos c2 h2; have p3 := hMpos c3 h3; have p4 := hMpos c4 h4
        positivity
      exact log_le_log (by exact_mod_cast this) (by exact_mod_cast hM)
    have ha0 : (0 : ℝ) < a := by exact_mod_cast hA0
    have hloga : log (a : ℝ) ≤ log (log N) := log_le_log ha0 (by linarith)
    push_cast at ha hka
    have hk0 : (0 : ℝ) ≤ (k : ℝ) / 64 := by positivity
    have : (k : ℝ) / 64 ≤ log (log N) := by linarith
    nlinarith

/-- **CLMS Lemma 15 (range `P(n) ≤ 73`)**: every 5-free `n ≥ 5760` whose prime factors are all `≤ 73`
satisfies Robin's inequality. Unconditional. -/
theorem robinIneq_of_small_primes {n : ℕ} (h5 : FiveFree n) (hn : 5760 ≤ n)
    (hP : ∀ p ∈ n.primeFactors, p ≤ 73) : RobinIneq n := by
  have hn0 : n ≠ 0 := by omega
  have hnr : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn0
  set c : ℕ → ℕ := fun t => (A n t).card with hc
  have hc21 : ∀ t, c t ≤ 21 := fun t => A_card_le hP
  have h12 : c 2 ≤ c 1 := A_card_anti
  have h23 : c 3 ≤ c 2 := A_card_anti
  have h34 : c 4 ≤ c 3 := A_card_anti
  have hok := hrOK_of (hc21 1) h12 h23 h34
  have hM : MQ (c 1) * MQ (c 2) * MQ (c 3) * MQ (c 4) ≤ n := by
    rw [MQ_eq (hc21 1), MQ_eq (hc21 2), MQ_eq (hc21 3), MQ_eq (hc21 4)]
    have := prod_primorialK_le hn0 h5
    rwa [prod_Icc_four] at this
  have hs := hrOK_sound hok (hc21 1) (hc21 2) (hc21 3) (hc21 4) hn hM
  have hHR := sigma_div_le_HR hn0 h5
  rw [prod_Icc_four] at hHR
  push_cast at hs
  rw [RQ_cast (hc21 1), RQ_cast (hc21 2), RQ_cast (hc21 3), RQ_cast (hc21 4)] at hs
  have h4 : (sigma 1 n : ℝ) / n < exp eulerMascheroniConstant * log (log n) := lt_of_le_of_lt hHR hs
  unfold RobinIneq
  rw [div_lt_iff₀ hnr] at h4
  linarith

/-! ### Assembly: CLMS Theorem 5 under Rosser–Schoenfeld -/

/-- **Robin's inequality for every 5-free `n > 5040`**, assuming the Rosser–Schoenfeld bound
`∏_{p ≤ x} p/(p − 1) ≤ e^γ (log x + 1/log x)` for `x ≥ 200` (CLMS 2007, Theorem 5). -/
theorem robinIneq_of_fiveFree_of_RS (hRS : RSMertensThirdFrom 200) :
    ∀ n : ℕ, FiveFree n → 5040 < n → RobinIneq n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n IH =>
  intro h5 hn
  rcases Nat.lt_or_ge n 5760 with hsmall | hbig
  · exact RobinFinite.robinIneq_of_le_5759 hn (by omega)
  have hn0 : n ≠ 0 := by omega
  have hne : n.primeFactors.Nonempty := Nat.nonempty_primeFactors.mpr (by omega)
  set q := n.primeFactors.max' hne with hq
  have hqmem : q ∈ n.primeFactors := max'_mem _ _
  have hqp : q.Prime := Nat.prime_of_mem_primeFactors hqmem
  have hmax : ∀ p ∈ n.primeFactors, p ≤ q := fun p hp => le_max' _ _ hp
  rcases lt_or_ge (log (n : ℝ)) q with hlog | hlog
  · exact robinIneq_of_large_prime h5 hn hqp (Nat.dvd_of_mem_primeFactors hqmem) hlog
      fun m hm hm' h5m => IH m hm h5m hm'
  rcases Nat.lt_or_ge 73 q with h73 | h73
  · rcases Nat.lt_or_ge q 200 with h200 | h200
    · exact robinIneq_of_mid h5 hqp h73 h200 hmax hlog
    · have hz : (200 : ℝ) ≤ log n := le_trans (by exact_mod_cast h200) hlog
      exact robinIneq_of_large_log hRS h5 (fun p hp => le_trans (by exact_mod_cast hmax p hp) hlog) hz
  · exact robinIneq_of_small_primes h5 hbig fun p hp => (hmax p hp).trans h73

/-- The same under the full Rosser–Schoenfeld statement (`x > 1`), as stated in CLMS Lemma 4. -/
theorem robinIneq_of_fiveFree (hRS : RSMertensThird) {n : ℕ} (h5 : FiveFree n) (hn : 5040 < n) :
    RobinIneq n :=
  robinIneq_of_fiveFree_of_RS (rsMertensThirdFrom_of (by norm_num) hRS) n h5 hn

end LeanClassics.RobinFiveFree
