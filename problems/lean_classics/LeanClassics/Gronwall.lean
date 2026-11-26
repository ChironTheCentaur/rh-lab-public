import LeanClassics.MertensThird
import LeanClassics.Robin

/-!
# Gronwall's theorem: `limsup σ(n) / (n log log n) = e^γ`

`σ(n) = ∑_{d ∣ n} d` is Mathlib's `ArithmeticFunction.sigma 1`, `γ` is Mathlib's
`Real.eulerMascheroniConstant`.

* `gronwall_upper`: for every `ε > 0`, eventually `σ(n) ≤ (e^γ + ε) n log log n`.
* `gronwall_lower`: for every `ε > 0`, `(e^γ − ε) n log log n < σ(n)` for infinitely many `n`.
* `robin_constant_optimal`: for every `c < e^γ`, `σ(n) < c n log log n` fails for infinitely many
  `n`, so the constant `e^γ` in Robin's inequality cannot be lowered.

Proof. Both halves rest on Mertens' third theorem `∏_{p ≤ x}(1 − 1/p)⁻¹ / log x → e^γ`
(`MertensThird.tendsto_prod_div_log`).

Upper half: `σ(n)/n < ∏_{p ∣ n} (1 − 1/p)⁻¹` (`Robin.sigma_div_lt_prod_primeFactors`). With
`y = log n`, the primes `p ∣ n` with `p ≤ y` contribute at most `∏_{p ≤ y}(1 − 1/p)⁻¹`. The primes
`p ∣ n` with `p > y` number `m ≤ y / log y` (their product divides `n`), and each contributes
`(1 − 1/p)⁻¹ ≤ e^{2/p} ≤ e^{2/y}`, so together at most `e^{2/log y} → 1`.

Lower half: for `x ≥ 2` take `k = 2(⌊log₂ x⌋ + 1)` and `n = ∏_{p ≤ x} p^k`. Then
`σ(n)/n = ∏_{p ≤ x}(1 − 1/p)⁻¹ · ∏_{p ≤ x}(1 − p^{−(k+1)}) ≥ ∏_{p ≤ x}(1 − 1/p)⁻¹ (1 − 1/x)`
(Bernoulli), and `log n ≤ k (x + 1) log x`, so `log log n ≤ (1 + o(1)) log x`.
-/

open Real Finset Filter Asymptotics Topology
open ArithmeticFunction (sigma isMultiplicative_sigma sigma_one_apply_prime_pow)

noncomputable section

namespace LeanClassics.Gronwall

/-- `∏_{p ≤ x} (1 − 1/p)⁻¹`, the product in Mertens' third theorem. -/
def mertensProd (x : ℝ) : ℝ := ∏ p ∈ Finset.Icc 0 ⌊x⌋₊ with p.Prime, (1 - 1 / (p : ℝ))⁻¹

lemma one_le_inv_one_sub {p : ℕ} (hp : p.Prime) : 1 ≤ (1 - 1 / (p : ℝ))⁻¹ := by
  have h2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have h : 0 < 1 - 1 / (p : ℝ) := by
    have : 1 / (p : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) h2
    linarith
  rw [one_le_inv₀ h]
  have : 0 < 1 / (p : ℝ) := by positivity
  linarith

lemma div_pred_eq {p : ℕ} (hp : p.Prime) : (p : ℝ) / (p - 1) = (1 - 1 / (p : ℝ))⁻¹ := by
  have h0 : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have h1 : (p : ℝ) - 1 ≠ 0 := by
    have : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
    linarith
  field_simp

/-- `(1 − t)⁻¹ ≤ e^{2t}` for `0 ≤ t ≤ 1/2`. -/
lemma inv_one_sub_le_exp {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1 / 2) : (1 - t)⁻¹ ≤ exp (2 * t) := by
  have hpos : 0 < (1 - t)⁻¹ := inv_pos.mpr (by linarith)
  rw [← exp_log hpos]
  apply exp_le_exp.mpr
  have := log_le_sub_one_of_pos hpos
  have hne : 1 - t ≠ 0 := by linarith
  have he : (1 - t)⁻¹ - 1 = t / (1 - t) := by field_simp; ring
  have : t / (1 - t) ≤ 2 * t := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  linarith

/-! ### Upper half -/

/-- For `n` with `y = log n ≥ 3`: `σ(n)/n ≤ ∏_{p ≤ y}(1 − 1/p)⁻¹ · e^{2/log y}`. -/
theorem sigma_div_le_mertensProd_mul_exp {n : ℕ} (hy : 3 ≤ log n) :
    (sigma 1 n : ℝ) / n ≤ mertensProd (log n) * exp (2 / log (log n)) := by
  set y := log (n : ℝ) with hy_def
  have hn2 : 2 ≤ n := by
    by_contra h
    push Not at h
    interval_cases n <;> simp [hy_def] at hy <;> linarith
  have hnr : (0 : ℝ) < n := by positivity
  have hly : 1 < log y := by
    have := log_le_log (by norm_num) hy
    linarith [log_three_gt_d9]
  have hly0 : 0 < log y := by linarith
  have hy0 : 0 < y := by linarith
  set S := n.primeFactors with hS
  have hSprime : ∀ p ∈ S, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors hp
  have h1 := Robin.sigma_div_lt_prod_primeFactors hn2
  rw [← hS, prod_congr rfl fun p hp => div_pred_eq (hSprime p hp)] at h1
  refine h1.le.trans ?_
  rw [← prod_filter_mul_prod_filter_not S (fun p => p ≤ ⌊y⌋₊)]
  set A := S.filter (fun p => p ≤ ⌊y⌋₊)
  set B := S.filter (fun p => ¬ p ≤ ⌊y⌋₊)
  have hfnn : ∀ p ∈ S, 0 ≤ (1 - 1 / (p : ℝ))⁻¹ := fun p hp =>
    zero_le_one.trans (one_le_inv_one_sub (hSprime p hp))
  -- small primes
  have hA : ∏ p ∈ A, (1 - 1 / (p : ℝ))⁻¹ ≤ mertensProd y := by
    unfold mertensProd
    refine prod_le_prod_of_subset_of_one_le₀ (fun p hp => ?_) (fun p hp => ?_) (fun p hp _ => ?_)
    · simp only [A, mem_filter] at hp
      simp only [mem_filter, mem_Icc]
      exact ⟨⟨Nat.zero_le _, hp.2⟩, hSprime p hp.1⟩
    · exact hfnn p (mem_filter.mp hp).1
    · exact one_le_inv_one_sub (mem_filter.mp hp).2
  -- large primes
  have hBgt : ∀ p ∈ B, y < p := fun p hp => by
    have := (mem_filter.mp hp).2
    push Not at this
    exact (Nat.floor_lt hy0.le).mp this
  have hBcard : (B.card : ℝ) * log y ≤ y := by
    have hprod : ∏ p ∈ B, (p : ℝ) ≤ n := by
      have hdvd : ∏ p ∈ B, p ∣ n :=
        (prod_dvd_prod_of_subset B S id (filter_subset _ _)).trans (Nat.prod_primeFactors_dvd n)
      rw [← Nat.cast_prod]
      exact_mod_cast Nat.le_of_dvd (by omega) hdvd
    have hpow : y ^ B.card ≤ ∏ p ∈ B, (p : ℝ) := by
      rw [← prod_const]
      exact prod_le_prod₀ (fun _ _ => hy0.le) (fun p hp => (hBgt p hp).le)
    have := log_le_log (by positivity) (hpow.trans hprod)
    rwa [log_pow] at this
  have hB : ∏ p ∈ B, (1 - 1 / (p : ℝ))⁻¹ ≤ exp (2 / log y) := by
    calc ∏ p ∈ B, (1 - 1 / (p : ℝ))⁻¹ ≤ ∏ p ∈ B, exp (2 * (1 / y)) := by
          refine prod_le_prod₀ (fun p hp => hfnn p (mem_filter.mp hp).1) (fun p hp => ?_)
          have hp := hBgt p hp
          have hp0 : (0 : ℝ) < p := hy0.trans hp
          refine (inv_one_sub_le_exp (by positivity) ?_).trans (exp_le_exp.mpr ?_)
          · rw [div_le_iff₀ hp0]; linarith
          · have : 1 / (p : ℝ) ≤ 1 / y := one_div_le_one_div_of_le hy0 hp.le
            linarith
      _ = exp (B.card * (2 * (1 / y))) := by rw [prod_const, ← exp_nat_mul]
      _ ≤ exp (2 / log y) := by
          apply exp_le_exp.mpr
          rw [show (B.card : ℝ) * (2 * (1 / y)) = 2 * (B.card * log y) / (y * log y) by
            field_simp]
          rw [div_le_div_iff₀ (by positivity) hly0]
          nlinarith
  have hAnn : 0 ≤ ∏ p ∈ A, (1 - 1 / (p : ℝ))⁻¹ :=
    prod_nonneg fun p hp => hfnn p (mem_filter.mp hp).1
  calc (∏ p ∈ A, (1 - 1 / (p : ℝ))⁻¹) * ∏ p ∈ B, (1 - 1 / (p : ℝ))⁻¹
      ≤ mertensProd y * exp (2 / log y) := mul_le_mul hA hB (prod_nonneg fun p hp =>
        hfnn p (mem_filter.mp hp).1) (hAnn.trans hA)

/-- **Gronwall, upper half**: for every `ε > 0`, eventually `σ(n) ≤ (e^γ + ε) n log log n`. -/
theorem gronwall_upper {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, (sigma 1 n : ℝ) ≤ (exp eulerMascheroniConstant + ε) * n * log (log n) := by
  set η := min ε 1 / 4 with hη_def
  have hη0 : 0 < η := by positivity
  have hη1 : η ≤ 1 / 4 := by rw [hη_def]; linarith [min_le_right ε 1]
  have hηε : 4 * η ≤ ε := by rw [hη_def]; linarith [min_le_left ε 1]
  have hE2 : exp eulerMascheroniConstant < 2 := by
    linarith [EulerGammaBounds.exp_eulerMascheroniConstant_lt]
  have hlog : Tendsto (fun n : ℕ => log (n : ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  -- Mertens at y = log n
  have hM : ∀ᶠ y : ℝ in atTop, mertensProd y ≤ (exp eulerMascheroniConstant + η) * log y := by
    have h := MertensThird.tendsto_prod_div_log
    have hev := h.eventually (gt_mem_nhds (show exp eulerMascheroniConstant <
      exp eulerMascheroniConstant + η by linarith))
    filter_upwards [hev, eventually_gt_atTop 1] with y hy hy1
    have hl : 0 < log y := log_pos hy1
    rw [div_lt_iff₀ hl] at hy
    exact hy.le
  -- `e^{2/log y} ≤ 1 + η`
  have hX : ∀ᶠ y : ℝ in atTop, exp (2 / log y) ≤ 1 + η := by
    have h0 : Tendsto (fun y : ℝ => exp (2 / log y)) atTop (𝓝 1) := by
      have := ((tendsto_const_nhds (x := (2 : ℝ))).div_atTop tendsto_log_atTop)
      have h1 := (continuous_exp.tendsto 0).comp this
      rw [exp_zero] at h1
      exact h1
    exact (h0.eventually (ge_mem_nhds (show (1 : ℝ) < 1 + η by linarith)))
  filter_upwards [hlog.eventually hM, hlog.eventually hX, hlog.eventually (eventually_ge_atTop 3)]
    with n hMn hXn h3
  have hnr : (0 : ℝ) < n := by
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h; simp at h3; linarith
    · exact_mod_cast h
  have hly : 0 < log (log n) := log_pos (by linarith)
  have hkey := sigma_div_le_mertensProd_mul_exp h3
  have hMp : 0 ≤ mertensProd (log n) := prod_nonneg fun p hp =>
    zero_le_one.trans (one_le_inv_one_sub (mem_filter.mp hp).2)
  rw [div_le_iff₀ hnr] at hkey
  have h4 : mertensProd (log n) * exp (2 / log (log n))
      ≤ (exp eulerMascheroniConstant + η) * log (log n) * (1 + η) :=
    mul_le_mul hMn hXn (exp_pos _).le (by positivity)
  have h5 : (exp eulerMascheroniConstant + η) * log (log n) * (1 + η)
      ≤ (exp eulerMascheroniConstant + ε) * log (log n) := by
    have : (exp eulerMascheroniConstant + η) * (1 + η) ≤ exp eulerMascheroniConstant + ε := by
      nlinarith [exp_pos eulerMascheroniConstant]
    nlinarith
  calc (sigma 1 n : ℝ) ≤ mertensProd (log n) * exp (2 / log (log n)) * n := hkey
    _ ≤ (exp eulerMascheroniConstant + ε) * log (log n) * n :=
        mul_le_mul_of_nonneg_right (h4.trans h5) hnr.le
    _ = (exp eulerMascheroniConstant + ε) * n * log (log n) := by ring

/-! ### Lower half -/

/-- The primes `p ≤ x`. -/
def primesUpTo (x : ℕ) : Finset ℕ := (Finset.Icc 0 x).filter Nat.Prime

/-- The exponent `k(x) = 2(⌊log₂ x⌋ + 1)`. -/
def expo (x : ℕ) : ℕ := 2 * (Nat.log 2 x + 1)

/-- The witness `n(x) = ∏_{p ≤ x} p^{k(x)}`. -/
def witness (x : ℕ) : ℕ := ∏ p ∈ primesUpTo x, p ^ expo x

lemma mertensProd_natCast (x : ℕ) :
    mertensProd x = ∏ p ∈ primesUpTo x, (1 - 1 / (p : ℝ))⁻¹ := by
  simp [mertensProd, primesUpTo]

lemma sigma_witness (x : ℕ) :
    sigma 1 (witness x) = ∏ p ∈ primesUpTo x, sigma 1 (p ^ expo x) := by
  unfold witness
  refine isMultiplicative_sigma.map_prod (fun p => p ^ expo x) _ fun p hp q hq hpq => ?_
  have hp' := (mem_filter.mp hp).2
  have hq' := (mem_filter.mp hq).2
  exact Nat.Coprime.pow _ _ ((Nat.coprime_primes hp' hq').mpr hpq)

lemma sigma_prime_pow_div {p : ℕ} (hp : p.Prime) (k : ℕ) :
    (sigma 1 (p ^ k) : ℝ) / (p : ℝ) ^ k = (1 - 1 / (p : ℝ))⁻¹ * (1 - (1 / (p : ℝ)) ^ (k + 1)) := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have hp0 : (p : ℝ) ≠ 0 := by positivity
  have hp1' : (p : ℝ) - 1 ≠ 0 := by linarith
  have hgeom : (∑ i ∈ range (k + 1), (p : ℝ) ^ i) = ((p : ℝ) ^ (k + 1) - 1) / (p - 1) := by
    rw [eq_div_iff hp1', geom_sum_mul]
  rw [sigma_one_apply_prime_pow hp]
  push_cast
  rw [hgeom, div_pow, one_pow]
  field_simp
  ring

lemma witness_ge (x : ℕ) (hx : 2 ≤ x) : 2 ^ expo x ≤ witness x := by
  unfold witness
  have h2 : 2 ∈ primesUpTo x := mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, hx⟩, Nat.prime_two⟩
  rw [← mul_prod_erase _ _ h2]
  have : 1 ≤ ∏ p ∈ (primesUpTo x).erase 2, p ^ expo x :=
    Nat.one_le_iff_ne_zero.mpr (prod_ne_zero_iff.mpr fun p hp =>
      pow_ne_zero _ (mem_filter.mp (mem_of_mem_erase hp)).2.ne_zero)
  nlinarith [Nat.one_le_two_pow (n := expo x)]

lemma log_witness_le (x : ℕ) (hx : 2 ≤ x) :
    log (witness x : ℝ) ≤ expo x * ((x + 1) * log x) := by
  unfold witness
  push_cast
  rw [log_prod (fun p hp => pow_ne_zero _ (by exact_mod_cast (mem_filter.mp hp).2.ne_zero))]
  simp_rw [log_pow]
  rw [← mul_sum]
  gcongr
  calc ∑ p ∈ primesUpTo x, log (p : ℝ) ≤ ∑ p ∈ primesUpTo x, log (x : ℝ) := by
        refine sum_le_sum fun p hp => log_le_log ?_ ?_
        · exact_mod_cast (mem_filter.mp hp).2.pos
        · exact_mod_cast (mem_Icc.mp (mem_filter.mp hp).1).2
    _ = (primesUpTo x).card * log x := by rw [sum_const, nsmul_eq_mul]
    _ ≤ (x + 1) * log x := by
        have hl0 : 0 ≤ log (x : ℝ) := log_nonneg (by exact_mod_cast (show 1 ≤ x by omega))
        have : (primesUpTo x).card ≤ (Finset.Icc 0 x).card := card_filter_le _ _
        simp only [Nat.card_Icc, tsub_zero] at this
        have hc : ((primesUpTo x).card : ℝ) ≤ x + 1 := by exact_mod_cast this
        exact mul_le_mul_of_nonneg_right hc hl0

lemma correction_ge (x : ℕ) (hx : 1 ≤ x) :
    1 - 1 / (x : ℝ) ≤ ∏ p ∈ primesUpTo x, (1 - (1 / (p : ℝ)) ^ (expo x + 1)) := by
  set k := expo x
  set a : ℝ := (1 / 2) ^ (k + 1)
  have ha0 : 0 ≤ a := by positivity
  have ha1 : a ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hfac : ∀ p ∈ primesUpTo x, 1 - a ≤ 1 - (1 / (p : ℝ)) ^ (k + 1) := fun p hp => by
    have h2 : (2 : ℝ) ≤ p := by exact_mod_cast (mem_filter.mp hp).2.two_le
    have : (1 / (p : ℝ)) ^ (k + 1) ≤ a :=
      pow_le_pow_left₀ (by positivity) (one_div_le_one_div_of_le (by norm_num) h2) _
    linarith
  have hcard : (primesUpTo x).card ≤ x + 1 := by
    have : (primesUpTo x).card ≤ (Finset.Icc 0 x).card := card_filter_le _ _
    simpa using this
  -- `2^k > x²`
  have hk : (x : ℝ) ^ 2 < 2 ^ k := by
    have h := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) x
    have : x ^ 2 < 2 ^ k := by
      calc x ^ 2 < (2 ^ (Nat.log 2 x).succ) ^ 2 := Nat.pow_lt_pow_left h (by norm_num)
        _ = 2 ^ k := by rw [← pow_mul]; congr 1; simp only [k, expo]; omega
    exact_mod_cast this
  have hxr : (1 : ℝ) ≤ x := by exact_mod_cast hx
  have hBern : 1 - ((x + 1 : ℕ) : ℝ) * a ≤ (1 - a) ^ (x + 1) := by
    have := one_add_mul_le_pow (a := -a) (by linarith) (x + 1)
    simpa [sub_eq_add_neg] using this
  have hxa : ((x + 1 : ℕ) : ℝ) * a ≤ 1 / x := by
    have h2k : a = 1 / (2 * 2 ^ k) := by simp [a, pow_succ]
    rw [h2k]
    push_cast
    rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  calc 1 - 1 / (x : ℝ) ≤ 1 - ((x + 1 : ℕ) : ℝ) * a := by linarith
    _ ≤ (1 - a) ^ (x + 1) := hBern
    _ ≤ (1 - a) ^ (primesUpTo x).card :=
        pow_le_pow_of_le_one (by linarith) (by linarith) hcard
    _ = ∏ p ∈ primesUpTo x, (1 - a) := (prod_const _).symm
    _ ≤ ∏ p ∈ primesUpTo x, (1 - (1 / (p : ℝ)) ^ (k + 1)) :=
        prod_le_prod₀ (fun _ _ => by linarith) hfac

/-- `σ(n(x))/n(x) ≥ ∏_{p ≤ x}(1 − 1/p)⁻¹ · (1 − 1/x)`. -/
theorem sigma_witness_div_ge (x : ℕ) (hx : 1 ≤ x) :
    mertensProd x * (1 - 1 / (x : ℝ)) ≤ (sigma 1 (witness x) : ℝ) / witness x := by
  rw [sigma_witness, mertensProd_natCast]
  unfold witness
  push_cast
  have hc : ∏ p ∈ primesUpTo x, (sigma 1 (p ^ expo x) : ℝ) / (p : ℝ) ^ expo x
      = ∏ p ∈ primesUpTo x, ((1 - 1 / (p : ℝ))⁻¹ * (1 - (1 / (p : ℝ)) ^ (expo x + 1))) :=
    prod_congr rfl fun p hp => sigma_prime_pow_div (mem_filter.mp hp).2 _
  rw [← prod_div_distrib, hc, prod_mul_distrib]
  have hP : 0 ≤ ∏ p ∈ primesUpTo x, (1 - 1 / (p : ℝ))⁻¹ := prod_nonneg fun p hp =>
    zero_le_one.trans (one_le_inv_one_sub (mem_filter.mp hp).2)
  exact mul_le_mul_of_nonneg_left (correction_ge x hx) hP

/-- `log k(x) + log 2 + log log x = o(log x)`, in the form used below. -/
lemma eventually_small {η : ℝ} (hη : 0 < η) :
    ∀ᶠ x : ℕ in atTop, log (expo x) + log 2 + log (log x) ≤ η * log x := by
  have hlog : Tendsto (fun x : ℕ => log (x : ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hll : (fun x : ℝ => log (log x)) =o[atTop] fun x => log x :=
    isLittleO_log_id_atTop.comp_tendsto tendsto_log_atTop
  have h1 := (hll.comp_tendsto tendsto_natCast_atTop_atTop).def (show 0 < η / 4 by positivity)
  have h2 := hlog.eventually (eventually_ge_atTop (4 * log 12 / η))
  filter_upwards [h1, h2, hlog.eventually (eventually_ge_atTop 1), eventually_ge_atTop 2]
    with x h1 h2 h3 hx2
  simp only [Function.comp, norm_eq_abs] at h1
  have hlx : 0 < log (x : ℝ) := by linarith
  have hlx' : |log (x : ℝ)| = log x := abs_of_pos hlx
  rw [hlx'] at h1
  have hll' : log (log (x : ℝ)) ≤ η / 4 * log x := (le_abs_self _).trans h1
  -- `k(x) ≤ 6 log x`
  have hL : (Nat.log 2 x : ℝ) * log 2 ≤ log x := by
    have := Nat.pow_log_le_self 2 (show x ≠ 0 by omega)
    have h := log_le_log (by positivity) (show ((2 ^ Nat.log 2 x : ℕ) : ℝ) ≤ x by exact_mod_cast this)
    push_cast at h
    rwa [log_pow] at h
  have hk : (expo x : ℝ) ≤ 6 * log x := by
    unfold expo
    push_cast
    have : (Nat.log 2 x : ℝ) ≤ 2 * log x := by
      have := log_two_gt_d9
      nlinarith [Nat.cast_nonneg (α := ℝ) (Nat.log 2 x)]
    linarith
  have hk0 : (0 : ℝ) < expo x := by unfold expo; positivity
  have hlk : log (expo x : ℝ) ≤ log 6 + log (log x) := by
    rw [← log_mul (by norm_num) hlx.ne']
    exact log_le_log hk0 hk
  have h12 : log 6 + log 2 = log 12 := by
    rw [← log_mul (by norm_num) (by norm_num)]; norm_num
  have hc : log 12 ≤ η / 4 * log x := by
    rw [div_le_iff₀ hη] at h2
    nlinarith
  nlinarith

/-- **Gronwall, lower half**: for every `ε > 0`, `(e^γ − ε) n log log n < σ(n)` for infinitely many
`n`. -/
theorem gronwall_lower {ε : ℝ} (hε : 0 < ε) :
    ∃ᶠ n : ℕ in atTop, (exp eulerMascheroniConstant - ε) * n * log (log n) < sigma 1 n := by
  set η := min ε 1 / 10 with hη_def
  have hη0 : 0 < η := by positivity
  have hη1 : η ≤ 1 / 10 := by rw [hη_def]; linarith [min_le_right ε 1]
  have hηε : 10 * η ≤ ε := by rw [hη_def]; linarith [min_le_left ε 1]
  have hE2 : exp eulerMascheroniConstant < 2 := by
    linarith [EulerGammaBounds.exp_eulerMascheroniConstant_lt]
  have hE1 : 1 < exp eulerMascheroniConstant := by
    linarith [EulerGammaBounds.exp_eulerMascheroniConstant_gt]
  have hM : ∀ᶠ x : ℕ in atTop, (exp eulerMascheroniConstant - η) * log x ≤ mertensProd x := by
    have h := MertensThird.tendsto_prod_div_log.comp tendsto_natCast_atTop_atTop
    have hev := h.eventually (lt_mem_nhds (show exp eulerMascheroniConstant - η <
      exp eulerMascheroniConstant by linarith))
    filter_upwards [hev, eventually_ge_atTop 2] with x hx hx2
    have hl : 0 < log (x : ℝ) := log_pos (by exact_mod_cast hx2)
    simp only [Function.comp] at hx
    rw [lt_div_iff₀ hl] at hx
    exact hx.le
  have hinv : ∀ᶠ x : ℕ in atTop, 1 / (x : ℝ) ≤ η := by
    filter_upwards [eventually_ge_atTop ⌈1 / η⌉₊, eventually_ge_atTop 1] with x hx hx1
    have hxr : (1 / η) ≤ x := (Nat.le_ceil _).trans (by exact_mod_cast hx)
    rw [div_le_iff₀ (by positivity)]
    rw [div_le_iff₀ hη0] at hxr
    linarith
  have hgood : ∀ᶠ x : ℕ in atTop,
      (exp eulerMascheroniConstant - ε) * witness x * log (log (witness x)) <
        sigma 1 (witness x) := by
    filter_upwards [hM, hinv, eventually_small hη0, eventually_ge_atTop 3] with x hMx hix hsx hx3
    have hx2 : 2 ≤ x := by omega
    have hxr : (3 : ℝ) ≤ x := by exact_mod_cast hx3
    have hlx : 1 < log (x : ℝ) := by
      have := log_le_log (by norm_num) hxr
      linarith [log_three_gt_d9]
    have hW := witness_ge x hx2
    have hk4 : 4 ≤ expo x := by
      unfold expo
      have : 1 ≤ Nat.log 2 x := Nat.le_log_of_pow_le (by norm_num) (by omega)
      omega
    have hW16 : (16 : ℝ) ≤ witness x := by
      have : 2 ^ 4 ≤ witness x := (Nat.pow_le_pow_right (by norm_num) hk4).trans hW
      exact_mod_cast this
    have hWr : (0 : ℝ) < witness x := by linarith
    have hlW : 1 < log (witness x : ℝ) := by
      have := log_le_log (by norm_num) hW16
      have h16 : log (16 : ℝ) = 4 * log 2 := by
        rw [show (16 : ℝ) = 2 ^ 4 by norm_num, log_pow]; norm_num
      linarith [log_two_gt_d9]
    have hllW : 0 < log (log (witness x : ℝ)) := log_pos hlW
    -- `log log n ≤ (1 + η) log x`
    have hllup : log (log (witness x : ℝ)) ≤ (1 + η) * log x := by
      have h1 := log_witness_le x hx2
      have hk0 : (0 : ℝ) < expo x := by positivity
      have hpos : 0 < (expo x : ℝ) * ((x + 1) * log x) := by positivity
      have h2 := log_le_log (by linarith) h1
      rw [log_mul hk0.ne' (by positivity), log_mul (by positivity) (by linarith)] at h2
      have hx1 : log ((x : ℝ) + 1) ≤ log 2 + log x := by
        rw [← log_mul (by norm_num) (by positivity)]
        exact log_le_log (by positivity) (by linarith)
      linarith
    have hσ := sigma_witness_div_ge x (by omega)
    rw [le_div_iff₀ hWr] at hσ
    have hM' : 0 < exp eulerMascheroniConstant - η := by linarith
    -- `(e^γ − ε) log log n < (e^γ − η)(1 − η) log x`
    have hkey : (exp eulerMascheroniConstant - ε) * log (log (witness x : ℝ))
        < (exp eulerMascheroniConstant - η) * log x * (1 - η) := by
      have hA : (exp eulerMascheroniConstant - ε) * log (log (witness x : ℝ))
          ≤ (exp eulerMascheroniConstant - 10 * η) * log (log (witness x : ℝ)) := by
        nlinarith
      have hB : (exp eulerMascheroniConstant - 10 * η) * log (log (witness x : ℝ))
          ≤ (exp eulerMascheroniConstant - 10 * η) * ((1 + η) * log x) := by
        rcases le_or_gt (exp eulerMascheroniConstant - 10 * η) 0 with h | h
        · nlinarith
        · exact mul_le_mul_of_nonneg_left hllup h.le
      have hC : (exp eulerMascheroniConstant - 10 * η) * ((1 + η) * log x)
          < (exp eulerMascheroniConstant - η) * log x * (1 - η) := by
        have : (exp eulerMascheroniConstant - 10 * η) * (1 + η)
            < (exp eulerMascheroniConstant - η) * (1 - η) := by nlinarith
        nlinarith
      linarith
    have hMx' : (exp eulerMascheroniConstant - η) * log x * (1 - η)
        ≤ mertensProd x * (1 - 1 / (x : ℝ)) := by
      apply mul_le_mul hMx (by linarith) (by linarith)
      exact prod_nonneg fun p hp => zero_le_one.trans (one_le_inv_one_sub (mem_filter.mp hp).2)
    calc (exp eulerMascheroniConstant - ε) * witness x * log (log (witness x : ℝ))
        = (exp eulerMascheroniConstant - ε) * log (log (witness x : ℝ)) * witness x := by ring
      _ < mertensProd x * (1 - 1 / (x : ℝ)) * witness x :=
          mul_lt_mul_of_pos_right (hkey.trans_le hMx') hWr
      _ ≤ sigma 1 (witness x) := hσ
  -- the witnesses are unbounded
  rw [frequently_atTop]
  intro N
  obtain ⟨x, hx⟩ := (hgood.and (eventually_ge_atTop N)).exists
  refine ⟨witness x, ?_, hx.1⟩
  have : x < 2 ^ expo x := by
    calc x < 2 ^ (Nat.log 2 x).succ := Nat.lt_pow_succ_log_self (by norm_num) x
      _ ≤ 2 ^ expo x := Nat.pow_le_pow_right (by norm_num) (by unfold expo; omega)
  have h2 : 2 ≤ x ∨ x < 2 := le_or_gt 2 x
  rcases h2 with h2 | h2
  · exact hx.2.trans (this.le.trans (witness_ge x h2))
  · -- `x < 2` cannot satisfy `hgood` for large `N`; handle via `N ≤ x < 2`
    have hW : 1 ≤ witness x := Nat.one_le_iff_ne_zero.mpr (prod_ne_zero_iff.mpr fun p hp =>
      pow_ne_zero _ (mem_filter.mp hp).2.ne_zero)
    omega

/-! ### Consequences -/

/-- The constant `e^γ` in Robin's inequality cannot be lowered: for every `c < e^γ`,
`σ(n) < c n log log n` fails for infinitely many `n`. -/
theorem robin_constant_optimal {c : ℝ} (hc : c < exp eulerMascheroniConstant) :
    ∃ᶠ n : ℕ in atTop, ¬ (sigma 1 n : ℝ) < c * n * log (log n) := by
  have h := gronwall_lower (ε := exp eulerMascheroniConstant - c) (by linarith)
  refine h.mono fun n hn => ?_
  rw [show exp eulerMascheroniConstant - (exp eulerMascheroniConstant - c) = c by ring] at hn
  exact not_lt.mpr hn.le

end LeanClassics.Gronwall
