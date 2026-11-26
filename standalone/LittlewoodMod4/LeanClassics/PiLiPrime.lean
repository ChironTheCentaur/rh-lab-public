import LeanClassics.PiLiTest
import LeanClassics.PiLiOmegaPM

/-!
# The prime side of Ingham's method on `π − Li`

For the test function `k_v` of `PiLiTest` the prime side of the explicit formula is
`P = Σ_k Λ(k) φ(log k)` and the main term is `M = ∫ e^u φ(u) du`. With
`κ(t) = δ⁻¹ sT′((t − v)/δ) ≥ 0` (support `[v, v + δ]`, `∫ κ = 1`), Abel summation and one integration by
parts give (`prime_sub_main_eq`)

  `P − M = ∫_{e^v}^{e^{v+1}} κ(log t)/t · (Π(⌊t⌋) − L(t)) dt`,  `L(t) = ∫_1^t σ(log y) dy = c₀ + Li(t)`.

So if `π(n) ≤ Li(n) + a` for all large `n` (any constant `a`; `a = li 2` gives the classical `li`), then, since `Π(n) − π(n) ≤ C √n / log n`
(`Pi_sub_primeCounting_le`), `c_v (P − M) ≤ C₀` with `C₀` independent of `δ` and `v`
(`prime_side_le`).
-/

open MeasureTheory Set Filter Topology
open scoped Real ArithmeticFunction.vonMangoldt

noncomputable section

namespace LeanClassics.PiLiPrime

open LeanClassics.PiLiTest LeanClassics.PiLiOmega
open LeanClassics.PiLiOmegaPM (Li)
open ArithmeticFunction (vonMangoldt)

local notation "sT" => Real.smoothTransition

/-! ### `Π(n) − π(n) ≤ C √n / log n` -/

lemma vonMangoldt_pos_two_le {k : ℕ} (hk : 0 < vonMangoldt k) : 2 ≤ k := by
  rcases Nat.lt_or_ge k 2 with h | h
  · interval_cases k <;> simp at hk
  · exact h

lemma sum_not_prime_eq (m : ℕ) :
    ∑ k ∈ Finset.Icc 1 m, (if k.Prime then 0 else vonMangoldt k) = Chebyshev.psi m - Chebyshev.theta m := by
  rw [Chebyshev.psi_sub_theta_eq_sum_not_prime, Nat.floor_natCast, Finset.sum_filter]
  refine Finset.sum_congr (by ext k; simp; omega) fun k _ => ?_
  split_ifs <;> rfl

lemma Pi_sub_primeCounting_le_aux {n : ℕ} (hn : 2 ≤ n) :
    Pi n - Nat.primeCounting n ≤
      (Chebyshev.psi ⌊√(n : ℝ)⌋₊ - Chebyshev.theta ⌊√(n : ℝ)⌋₊) / Real.log 2
        + 2 * (Chebyshev.psi n - Chebyshev.theta n) / Real.log n := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hln : 0 < Real.log n := Real.log_pos (by exact_mod_cast hn)
  set m := ⌊√(n : ℝ)⌋₊ with hm
  have hmn : m ≤ n := by
    rw [hm]; refine Nat.floor_le_of_le ?_
    have h1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
    exact Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩
  rw [PiLiOmegaPM.Pi_sub_primeCounting_eq, ← sum_not_prime_eq, ← sum_not_prime_eq,
    Finset.sum_div, Finset.mul_sum, Finset.sum_div]
  have hsplit : ∑ k ∈ Finset.Icc 1 m, (if k.Prime then 0 else vonMangoldt k) / Real.log 2 =
      ∑ k ∈ Finset.Icc 1 n, (if k ≤ m then (if k.Prime then 0 else vonMangoldt k) / Real.log 2 else 0) := by
    rw [← Finset.sum_filter]
    congr 1
    ext k; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
  rw [hsplit, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun k hk => ?_
  have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
  split_ifs with hp hkm
  · positivity
  · positivity
  · -- `k ≤ m`
    have hΛ := ArithmeticFunction.vonMangoldt_nonneg (n := k)
    have h2 : 0 ≤ 2 * vonMangoldt k / Real.log n := by positivity
    rcases hΛ.lt_or_eq with hpos | hzero
    · have hk2 := vonMangoldt_pos_two_le hpos
      have : Real.log 2 ≤ Real.log k := Real.log_le_log (by norm_num) (by exact_mod_cast hk2)
      have : vonMangoldt k / Real.log k ≤ vonMangoldt k / Real.log 2 :=
        div_le_div_of_nonneg_left hΛ hl2 this
      linarith
    · rw [← hzero]; simp
  · -- `k > m`, so `k > √n` and `log k > (log n)/2`
    have hΛ := ArithmeticFunction.vonMangoldt_nonneg (n := k)
    rcases hΛ.lt_or_eq with hpos | hzero
    · have hk2 := vonMangoldt_pos_two_le hpos
      have hks : √(n : ℝ) < k := by
        have := Nat.lt_floor_add_one (√(n : ℝ))
        have : m + 1 ≤ k := by omega
        calc √(n : ℝ) < (m : ℝ) + 1 := by rw [hm]; exact Nat.lt_floor_add_one _
          _ ≤ k := by exact_mod_cast this
      have hlog : Real.log n / 2 < Real.log k := by
        have h1 : Real.log √(n : ℝ) = Real.log n / 2 := by
          rw [Real.log_sqrt (by positivity)]
        rw [← h1]
        exact Real.log_lt_log (by positivity) hks
      rw [zero_add]
      rw [div_le_div_iff₀ (by linarith) hln]
      nlinarith
    · rw [← hzero]; simp

lemma eventually_log_le : ∀ᶠ n : ℕ in atTop, Real.log n * √√(n : ℝ) ≤ Real.log 2 * √(n : ℝ) := by
  -- `log n ≤ 8 n^{1/8}` and `n^{1/8} ≥ 12 > 8/log 2`
  have hl2 : (2 : ℝ) / 3 < Real.log 2 := by
    have := Real.log_two_gt_d9; linarith
  filter_upwards [eventually_ge_atTop (12 ^ 8 : ℕ)] with n hn
  have hn0 : (0 : ℝ) < n := by have : 0 < 12 ^ 8 := by norm_num
                               exact_mod_cast lt_of_lt_of_le this hn
  have hlog := Real.log_le_rpow_div hn0.le (by norm_num : (0 : ℝ) < 1 / 8)
  have h8 : (12 : ℝ) ≤ (n : ℝ) ^ (1 / 8 : ℝ) := by
    have : ((12 : ℝ) ^ 8) ^ (1 / 8 : ℝ) = 12 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
    rw [← this]
    exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast hn) (by norm_num)
  have e1 : √(n : ℝ) = (n : ℝ) ^ (1 / 8 : ℝ) * ((n : ℝ) ^ (1 / 8 : ℝ) * √√(n : ℝ)) := by
    rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hn0.le, ← Real.rpow_add hn0,
      ← Real.rpow_add hn0]
    norm_num
  have e2 : √√(n : ℝ) = (n : ℝ) ^ (1 / 8 : ℝ) * (n : ℝ) ^ (1 / 8 : ℝ) := by
    rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hn0.le, ← Real.rpow_add hn0]
    norm_num
  set t := (n : ℝ) ^ (1 / 8 : ℝ)
  have ht : 0 ≤ t := by positivity
  have e1' : √(n : ℝ) = t ^ 4 := by rw [e1, e2]; ring
  rw [e2, e1']
  have hl : Real.log n ≤ 8 * t := by rw [show t / (1 / 8 : ℝ) = 8 * t by ring] at hlog; exact hlog
  calc Real.log n * (t * t) ≤ 8 * t * (t * t) := mul_le_mul_of_nonneg_right hl (by positivity)
    _ ≤ (2 / 3) * t ^ 4 := by nlinarith [mul_le_mul_of_nonneg_left h8 (pow_nonneg ht 3)]
    _ ≤ Real.log 2 * t ^ 4 := by gcongr

lemma Pi_sub_primeCounting_le : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n : ℕ in atTop,
    Pi n - Nat.primeCounting n ≤ C * √(n : ℝ) / Real.log n := by
  obtain ⟨C, hC⟩ := Chebyshev.psi_sub_theta_le_mul_sqrt
  have hC0 : 0 ≤ C := by
    have := hC 1
    simp [Chebyshev.psi_eq_zero_of_le_one le_rfl, Chebyshev.theta_eq_zero_of_le_one le_rfl] at this
    exact this
  refine ⟨3 * C, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop 2, eventually_log_le] with n hn hlog
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hln : 0 < Real.log n := Real.log_pos (by exact_mod_cast hn)
  refine (Pi_sub_primeCounting_le_aux hn).trans ?_
  have h1 := hC ⌊√(n : ℝ)⌋₊
  have h2 := hC n
  have hfl : √(⌊√(n : ℝ)⌋₊ : ℝ) ≤ √√(n : ℝ) :=
    Real.sqrt_le_sqrt (Nat.floor_le (by positivity))
  have hA : (Chebyshev.psi ⌊√(n : ℝ)⌋₊ - Chebyshev.theta ⌊√(n : ℝ)⌋₊) / Real.log 2 ≤
      C * √(n : ℝ) / Real.log n := by
    rw [div_le_div_iff₀ hl2 hln]
    calc (Chebyshev.psi ⌊√(n : ℝ)⌋₊ - Chebyshev.theta ⌊√(n : ℝ)⌋₊) * Real.log n
        ≤ (C * √√(n : ℝ)) * Real.log n := by
          gcongr
          exact h1.trans (mul_le_mul_of_nonneg_left hfl hC0)
      _ = C * (Real.log n * √√(n : ℝ)) := by ring
      _ ≤ C * (Real.log 2 * √(n : ℝ)) := by gcongr
      _ = C * √(n : ℝ) * Real.log 2 := by ring
  have hB : 2 * (Chebyshev.psi n - Chebyshev.theta n) / Real.log n ≤ 2 * (C * √(n : ℝ)) / Real.log n := by
    gcongr
  calc _ ≤ C * √(n : ℝ) / Real.log n + 2 * (C * √(n : ℝ)) / Real.log n := add_le_add hA hB
    _ = 3 * C * √(n : ℝ) / Real.log n := by ring

/-! ### The prime side as an integral against `w` -/

/-- `w(t) = δ⁻¹ sT′((log t − v)/δ) / t = −(d/dt) q(log t)`. -/
def w (δ v t : ℝ) : ℝ := deriv sT ((Real.log t - v) / δ) / δ / t

/-- `A(t) = Σ_{k ≤ t} Λ(k)/log k = Π(⌊t⌋)`. -/
def A (t : ℝ) : ℝ := ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, vonMangoldt k / Real.log k

/-- `L(x) = ∫₁ˣ σ(log y) dy`. -/
def L (x : ℝ) : ℝ := ∫ y in (1 : ℝ)..x, σ (Real.log y)

variable {δ v : ℝ}

lemma A_eq (t : ℝ) : A t = Pi ⌊t⌋₊ := by
  rw [A, Pi, ← Finset.add_sum_Ioc_eq_sum_Icc (Nat.zero_le _), ← Finset.Icc_add_one_left_eq_Ioc]
  simp

lemma continuous_comp_log {h : ℝ → ℝ} (hc : Continuous h) (h0 : ∀ u ≤ 0, h u = 0) :
    Continuous fun x => h (Real.log x) := by
  rw [continuous_iff_continuousAt]; intro x
  by_cases hx : x = 0
  · subst hx
    have : (fun y => h (Real.log y)) =ᶠ[𝓝 0] fun _ => 0 := by
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) one_pos] with y hy
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hy
      refine h0 _ ?_
      rw [← Real.log_abs]
      exact Real.log_nonpos (abs_nonneg y) hy.le
    exact continuousAt_const.congr this.symm
  · exact hc.continuousAt.comp (Real.continuousAt_log hx)

lemma continuous_σ_log : Continuous fun x => σ (Real.log x) :=
  continuous_comp_log contDiff_σ.continuous fun _ hu => σ_eq_zero (by linarith)

lemma continuous_φ_log (hδ : 0 < δ) : Continuous fun x => φ δ v (Real.log x) :=
  continuous_comp_log contDiff_φ.continuous fun _ hu =>
    φ_eq_zero hδ fun hm => by linarith [hm.1]

lemma continuous_L : Continuous L :=
  continuous_iff_continuousAt.mpr fun x =>
    (continuous_σ_log.integral_hasStrictDerivAt 1 x).hasDerivAt.continuousAt

lemma hasDerivAt_L (x : ℝ) : HasDerivAt L (σ (Real.log x)) x :=
  (continuous_σ_log.integral_hasStrictDerivAt 1 x).hasDerivAt

lemma hasDerivAt_q_log (hδ : δ ≠ 0) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun x => q δ v (Real.log x)) (-w δ v x) x :=
  ((hasDerivAt_q (v := v) hδ (Real.log x)).comp x (Real.hasDerivAt_log hx.ne')).congr_deriv
    (by simp only [w]; ring)

lemma w_nonneg (hδ : 0 < δ) {x : ℝ} (hx : 0 < x) : 0 ≤ w δ v x := by
  unfold w; have := s1_nonneg ((Real.log x - v) / δ); positivity

lemma w_ne_zero (hδ : 0 < δ) {x : ℝ} (hx : 0 < x) (h : w δ v x ≠ 0) :
    Real.exp v ≤ x ∧ x ≤ Real.exp (v + δ) := by
  by_contra hc
  apply h
  unfold w
  rw [s1_comp_eq_zero hδ fun hm => hc ⟨(Real.le_log_iff_exp_le hx).mp hm.1,
    (Real.log_le_iff_le_exp hx).mp hm.2⟩]
  simp

lemma continuousOn_w : ContinuousOn (w δ v) (Ioi 0) := by
  unfold w
  refine ContinuousOn.div (ContinuousOn.div_const ?_ _) continuousOn_id fun x hx => (ne_of_gt hx)
  exact (s1_comp_contDiff δ v).continuous.comp_continuousOn
    (Real.continuousOn_log.mono fun x hx => ne_of_gt hx)

lemma intervalIntegrable_w {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IntervalIntegrable (w δ v) volume a b :=
  (continuousOn_w.mono fun _ hx => (lt_min ha hb).trans_le hx.1).intervalIntegrable

lemma two_le_exp (hv : 1 ≤ v) : (2 : ℝ) ≤ Real.exp v := by
  linarith [Real.add_one_le_exp v]

lemma integral_w (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hv : 2 ≤ v) :
    ∫ x in (2 : ℝ)..Real.exp (v + 1), w δ v x = 1 := by
  have hX : (2 : ℝ) ≤ Real.exp (v + 1) := two_le_exp (by linarith)
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x => -q δ v (Real.log x))
    (f' := w δ v) (a := 2) (b := Real.exp (v + 1)) (fun x hx => by
      have hx0 : 0 < x := by rw [uIcc_of_le hX] at hx; linarith [hx.1]
      have := (hasDerivAt_q_log (v := v) hδ.ne' hx0).neg
      rw [neg_neg] at this; exact this)
    (intervalIntegrable_w (by norm_num) (by positivity))
  rw [h, Real.log_exp, q_eq_zero hδ (by linarith), q_eq_one hδ]
  · ring
  · linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]

/-- Abel summation: `P = ∫_{(2, X]} w(t) A(t) dt`. -/
lemma sum_eq_integral (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hv : 2 ≤ v) :
    ∑ k ∈ Finset.Icc 0 ⌊Real.exp (v + 1)⌋₊, vonMangoldt k * φ δ v (Real.log k) =
      ∫ t in Ioc 2 (Real.exp (v + 1)), w δ v t * A t := by
  set X := Real.exp (v + 1) with hXdef
  have hX : (2 : ℝ) ≤ X := two_le_exp (by linarith)
  have hderiv : ∀ t ∈ Set.Icc (2 : ℝ) X, deriv (fun x => q δ v (Real.log x)) t = -w δ v t :=
    fun t ht => (hasDerivAt_q_log hδ.ne' (by linarith [ht.1])).deriv
  have key := sum_mul_eq_sub_integral_mul₁ (𝕜 := ℝ) (fun k : ℕ => vonMangoldt k / Real.log k)
    (f := fun x => q δ v (Real.log x)) (by simp) (by simp) X
    (fun t ht => (hasDerivAt_q_log hδ.ne' (by linarith [ht.1])).differentiableAt)
    (((continuousOn_w.mono fun x hx => by
        simp only [mem_Ioi]; linarith [hx.1]).neg.integrableOn_Icc).congr_fun
      (fun t ht => (hderiv t ht).symm) measurableSet_Icc)
  have hsum : ∑ k ∈ Finset.Icc 0 ⌊X⌋₊, vonMangoldt k * φ δ v (Real.log k) =
      ∑ k ∈ Finset.Icc 0 ⌊X⌋₊, q δ v (Real.log k) * (vonMangoldt k / Real.log k) := by
    refine Finset.sum_congr rfl fun k _ => ?_
    rcases Nat.lt_or_ge k 2 with hk | hk
    · interval_cases k <;> simp
    · have h2 : Real.log 2 ≤ Real.log k := Real.log_le_log (by norm_num) (by exact_mod_cast hk)
      rw [φ, σ_eq_inv (by linarith [Real.log_two_gt_d9])]
      ring
  rw [hsum, key, hXdef, Real.log_exp, q_eq_zero hδ (by linarith), zero_mul, zero_sub,
    ← integral_neg]
  refine setIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
  rw [hderiv t (Ioc_subset_Icc_self ht), A]
  ring

/-- Substitution `x = e^u` and one integration by parts: `M = ∫₁^X w(x) L(x) dx`. -/
lemma integral_exp_mul_φ (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hv : 2 ≤ v) :
    ∫ u, Real.exp u * φ δ v u = ∫ x in (1 : ℝ)..Real.exp (v + 1), w δ v x * L x := by
  have h1 : ∫ u, Real.exp u * φ δ v u = ∫ u in (0 : ℝ)..v + 1, Real.exp u * φ δ v u := by
    rw [intervalIntegral.integral_of_le (by linarith)]
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun u hu => ?_).symm
    rw [φ_eq_zero hδ fun hm => hu ⟨by linarith [hm.1], by linarith [hm.2]⟩, mul_zero]
  have h2 : ∫ u in (0 : ℝ)..v + 1, Real.exp u * φ δ v u =
      ∫ x in (1 : ℝ)..Real.exp (v + 1), φ δ v (Real.log x) := by
    have := intervalIntegral.integral_comp_mul_deriv (a := 0) (b := v + 1)
      (f := Real.exp) (f' := Real.exp) (g := fun x => φ δ v (Real.log x))
      (fun x _ => Real.hasDerivAt_exp x) Real.continuous_exp.continuousOn
      (continuous_φ_log hδ)
    rw [Real.exp_zero] at this
    rw [← this]
    refine intervalIntegral.integral_congr fun u _ => ?_
    simp only [Function.comp, Real.log_exp]; ring
  have hX : (1 : ℝ) ≤ Real.exp (v + 1) := Real.one_le_exp (by linarith)
  have h3 := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (a := 1) (b := Real.exp (v + 1)) (u := fun x => q δ v (Real.log x)) (v := L)
    (u' := fun x => -w δ v x) (v' := fun x => σ (Real.log x))
    (fun x hx => (hasDerivAt_q_log hδ.ne' (by
      rw [uIcc_of_le hX] at hx; linarith [hx.1])).continuousAt.continuousWithinAt)
    continuous_L.continuousOn
    (fun x hx => hasDerivAt_q_log hδ.ne' (by
      rw [min_eq_left hX] at hx; linarith [hx.1]))
    (fun x _ => hasDerivAt_L x)
    (intervalIntegrable_w (by norm_num) (by positivity)).neg
    (continuous_σ_log.intervalIntegrable _ _)
  rw [h1, h2]
  have h4 : ∫ x in (1 : ℝ)..Real.exp (v + 1), φ δ v (Real.log x) =
      ∫ x in (1 : ℝ)..Real.exp (v + 1), q δ v (Real.log x) * σ (Real.log x) := by
    refine intervalIntegral.integral_congr fun u _ => ?_
    simp only [φ]; ring
  have hL1 : L 1 = 0 := by simp [L]
  rw [h4, h3, Real.log_exp, q_eq_zero hδ (by linarith), hL1]
  simp only [neg_mul, intervalIntegral.integral_neg]
  ring

/-- `P − M ≤ B` when `A − L ≤ B` on `[e^v, e^{v+1}]`. -/
lemma P_sub_M_le (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hv : 2 ≤ v) {B : ℝ}
    (hB : ∀ x, Real.exp v ≤ x → x ≤ Real.exp (v + 1) → A x - L x ≤ B) :
    (∫ t in Ioc 2 (Real.exp (v + 1)), w δ v t * A t)
      - ∫ x in (1 : ℝ)..Real.exp (v + 1), w δ v x * L x ≤ B := by
  set X := Real.exp (v + 1) with hXdef
  have hX : (2 : ℝ) ≤ X := two_le_exp (by linarith)
  have hev : (2 : ℝ) < Real.exp v := by linarith [Real.add_one_le_exp v]
  have hwL : ∀ a b : ℝ, 0 < a → 0 < b → IntervalIntegrable (fun x => w δ v x * L x) volume a b :=
    fun a b ha hb => (continuousOn_w.mul continuous_L.continuousOn |>.mono
      fun x hx => (lt_min ha hb).trans_le hx.1 : ContinuousOn _ (uIcc a b)).intervalIntegrable
  have hM : ∫ x in (1 : ℝ)..X, w δ v x * L x = ∫ x in (2 : ℝ)..X, w δ v x * L x := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (b := 2) (hwL 1 2 one_pos two_pos)
      (hwL 2 X two_pos (by positivity))]
    have : ∫ x in (1 : ℝ)..2, w δ v x * L x = 0 := by
      rw [← intervalIntegral.integral_zero (a := (1 : ℝ)) (b := 2) (μ := volume)]
      refine intervalIntegral.integral_congr fun x hx => ?_
      rw [uIcc_of_le (by norm_num)] at hx
      by_cases hw : w δ v x = 0
      · simp [hw]
      · have := (w_ne_zero hδ (by linarith [hx.1]) hw).1; linarith [hx.2]
    rw [this, zero_add]
  have hwA : IntervalIntegrable (fun x => w δ v x * A x) volume 2 X := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hX]
    unfold A
    exact integrableOn_mul_sum_Icc (𝕜 := ℝ) (fun k : ℕ => vonMangoldt k / Real.log k)
      (m := 0) (by norm_num) ((continuousOn_w.mono fun x hx => by
        simp only [mem_Ioi]; linarith [hx.1]).integrableOn_Icc)
  rw [hM, ← intervalIntegral.integral_of_le hX, ← intervalIntegral.integral_sub hwA
    (hwL 2 X two_pos (by positivity))]
  calc ∫ x in (2 : ℝ)..X, w δ v x * A x - w δ v x * L x
      ≤ ∫ x in (2 : ℝ)..X, w δ v x * B := by
        refine intervalIntegral.integral_mono_on hX (hwA.sub (hwL 2 X two_pos (by positivity)))
          ((intervalIntegrable_w two_pos (by positivity)).mul_const B) fun x hx => ?_
        rw [← mul_sub]
        by_cases hw : w δ v x = 0
        · simp [hw]
        · have hx0 : 0 < x := by linarith [hx.1]
          have h := w_ne_zero hδ hx0 hw
          exact mul_le_mul_of_nonneg_left
            (hB x h.1 (h.2.trans (Real.exp_le_exp.mpr (by linarith)))) (w_nonneg hδ hx0)
    _ = B := by rw [intervalIntegral.integral_mul_const, hXdef, integral_w hδ hδ1 hv, one_mul]

/-! ### The bound under `π ≤ Li` -/

lemma L_eq (x : ℝ) (hx : 2 ≤ x) : L x = L 2 + Li x := by
  have hc : ∀ a b : ℝ, IntervalIntegrable (fun y => σ (Real.log y)) volume a b :=
    fun a b => continuous_σ_log.intervalIntegrable a b
  rw [L, ← intervalIntegral.integral_add_adjacent_intervals (hc 1 2) (hc 2 x), ← L, Li]
  congr 1
  refine intervalIntegral.integral_congr fun y hy => ?_
  rw [uIcc_of_le hx] at hy
  have : Real.log 2 ≤ Real.log y := Real.log_le_log (by norm_num) hy.1
  simp only [one_div]
  exact σ_eq_inv (by linarith [Real.log_two_gt_d9])

lemma Li_mono {a b : ℝ} (ha : 2 ≤ a) (hab : a ≤ b) : Li a ≤ Li b := by
  have hc : ∀ c d : ℝ, 2 ≤ c → 2 ≤ d →
      IntervalIntegrable (fun t => 1 / Real.log t) volume c d := by
    intro c d hc hd
    refine ContinuousOn.intervalIntegrable ?_
    refine continuousOn_const.div (Real.continuousOn_log.mono fun t ht => ?_) fun t ht => ?_
    · have : 2 ≤ t := (le_min hc hd).trans ht.1
      simp only [mem_compl_iff, mem_singleton_iff]; linarith
    · have : 2 ≤ t := (le_min hc hd).trans ht.1
      exact (Real.log_pos (by linarith)).ne'
  rw [Li, Li, ← intervalIntegral.integral_add_adjacent_intervals (hc 2 a le_rfl ha)
    (hc a b ha (ha.trans hab))]
  have : 0 ≤ ∫ t in a..b, 1 / Real.log t :=
    intervalIntegral.integral_nonneg hab fun t ht =>
      one_div_nonneg.mpr (Real.log_nonneg (by linarith [ht.1]))
  linarith

lemma A_sub_L_le {C a : ℝ} {N : ℕ} (hC0 : 0 ≤ C)
    (hN : ∀ n : ℕ, N ≤ n → (Pi n - Nat.primeCounting n ≤ C * √(n : ℝ) / Real.log n) ∧
      (Nat.primeCounting n : ℝ) ≤ Li n + a)
    (hv : 2 ≤ v) (hvN : (N : ℝ) + 1 ≤ Real.exp v) {x : ℝ} (hx1 : Real.exp v ≤ x)
    (hx2 : x ≤ Real.exp (v + 1)) :
    A x - L x ≤ 2 * C * Real.exp ((v + 1) / 2) / v + (|L 2| + |a|) := by
  set n := ⌊x⌋₊ with hn
  have hx0 : 0 ≤ x := (Real.exp_pos v).le.trans hx1
  have hnx : (n : ℝ) ≤ x := Nat.floor_le hx0
  have hxn : x - 1 < n := Nat.sub_one_lt_floor x
  have hNn : N ≤ n := Nat.le_floor (by linarith)
  have hev2 : (2 : ℝ) ≤ Real.exp (v / 2) := by linarith [Real.add_one_le_exp (v / 2)]
  have hsq : Real.exp (v / 2) * Real.exp (v / 2) = Real.exp v := by
    rw [← Real.exp_add]; ring_nf
  have hn2 : Real.exp (v / 2) ≤ n := by nlinarith
  have hn2' : (2 : ℝ) ≤ n := hev2.trans hn2
  have hlog : v / 2 ≤ Real.log n := (Real.le_log_iff_exp_le (by linarith)).mpr hn2
  have hsqrt : √(n : ℝ) ≤ Real.exp ((v + 1) / 2) := by
    rw [Real.exp_half]; exact Real.sqrt_le_sqrt (hnx.trans hx2)
  obtain ⟨h1, h2⟩ := hN n hNn
  have h3 : C * √(n : ℝ) / Real.log n ≤ 2 * C * Real.exp ((v + 1) / 2) / v := by
    rw [mul_div_assoc, show 2 * C * Real.exp ((v + 1) / 2) / v =
      C * (Real.exp ((v + 1) / 2) / (v / 2)) by field_simp]
    exact mul_le_mul_of_nonneg_left (div_le_div₀ (by positivity) hsqrt (by linarith) hlog) hC0
  have h4 := Li_mono hn2' hnx
  rw [A_eq, L_eq x (hn2'.trans hnx)]
  linarith [neg_abs_le (L 2), le_abs_self a]

lemma cv_le_one (hv : 0 ≤ v) : cv v ≤ 1 := by
  rw [cv, Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]
  have h := Real.add_one_le_exp (v / 2 - 1)
  rw [Real.exp_sub] at h
  have he := Real.exp_one_gt_d9
  have hp := Real.exp_pos (v / 2)
  rw [le_div_iff₀ (Real.exp_pos 1)] at h
  nlinarith

lemma cv_nonneg (hv : 0 ≤ v) : 0 ≤ cv v := by unfold cv; positivity

/-- **Prime side.** If `π(n) ≤ Li(n) + a` for all large `n`, then `c_v (P − M) ≤ C₀` for every
`δ ∈ (0, 1]` and every large `v`. -/
theorem prime_side_le {a : ℝ} (hπ : ∀ᶠ n : ℕ in atTop, (Nat.primeCounting n : ℝ) ≤ Li n + a) :
    ∃ C₀ V₀ : ℝ, 2 ≤ V₀ ∧ ∀ δ v : ℝ, 0 < δ → δ ≤ 1 → V₀ ≤ v →
      cv v * (∑ k ∈ Finset.Icc 0 ⌊Real.exp (v + 1)⌋₊, vonMangoldt k * φ δ v (Real.log k)
        - ∫ u, Real.exp u * φ δ v u) ≤ C₀ := by
  obtain ⟨C, hC0, hC⟩ := Pi_sub_primeCounting_le
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hC.and hπ)
  refine ⟨2 * C * Real.exp (1 / 2) + (|L 2| + |a|), max 2 (Real.log (N + 1)), le_max_left _ _,
    fun δ v hδ hδ1 hv => ?_⟩
  have hv2 : 2 ≤ v := (le_max_left _ _).trans hv
  have hvN : (N : ℝ) + 1 ≤ Real.exp v := by
    rw [← Real.exp_log (by positivity : (0 : ℝ) < N + 1)]
    exact Real.exp_le_exp.mpr ((le_max_right _ _).trans hv)
  rw [sum_eq_integral hδ hδ1 hv2, integral_exp_mul_φ hδ hδ1 hv2]
  have hPM := P_sub_M_le hδ hδ1 hv2 fun x hx1 hx2 => A_sub_L_le hC0 hN hv2 hvN hx1 hx2
  have e : Real.exp (-(v / 2)) * Real.exp ((v + 1) / 2) = Real.exp (1 / 2) := by
    rw [← Real.exp_add]; ring_nf
  have hvpos : 0 < v := by linarith
  calc cv v * _ ≤ cv v * (2 * C * Real.exp ((v + 1) / 2) / v + (|L 2| + |a|)) :=
        mul_le_mul_of_nonneg_left hPM (cv_nonneg hvpos.le)
    _ = 2 * C * Real.exp (1 / 2) + cv v * (|L 2| + |a|) := by
        rw [mul_add, ← e, cv]; field_simp
    _ ≤ 2 * C * Real.exp (1 / 2) + (|L 2| + |a|) := by
        have := cv_le_one hvpos.le
        have : 0 ≤ |L 2| + |a| := by positivity
        nlinarith

end LeanClassics.PiLiPrime
