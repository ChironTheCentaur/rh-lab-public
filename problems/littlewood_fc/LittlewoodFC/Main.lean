import LeanClassics.PiLiRateLower

/-!
# Littlewood 1914 in the exact form stated by formal-conjectures

formal-conjectures (google-deepmind/formal-conjectures, main 9097e2f9) states Littlewood's oscillation theorem as
`SkewesNumber.littlewood_pi_minus_li_infinite_sign_changes` in `FormalConjectures/Wikipedia/SkewesNumber.lean`, with
`Real.logIntegral` defined in `FormalConjecturesForMathlib/Analysis/SpecialFunctions/LogIntegral.lean`. That library
is on another Lean toolchain, so it cannot be imported here. Instead this file copies its two definitions verbatim
(`logIntegralTwo`, `logIntegral`; formal-conjectures is Apache-2.0, copyright The Formal Conjectures Authors) and the
two integrand lemmas it needs, and proves the statement with exactly the same text, from the unconditional rate
theorem `LeanClassics.PiLiRateLower.primeCounting_sub_Li_rate_omega_pm`.

`labkit`-free check that the copied text still matches the source: `controls/littlewood_fc_fidelity.py`.

The bridge itself is short:
* `logIntegral x = logIntegralTwo + Li x` by definition, where `Li x = ∫ t in 2..x, 1 / log t` is ours;
* `0 ≤ logIntegralTwo ≤ 2` (the integrand is positive and at most 2 on `(0,1)`);
* the rate term `κc n * √n / log n` tends to infinity, so it eventually exceeds `logIntegralTwo`;
* `∃ᶠ n in atTop` on `ℕ` is `Set.Infinite`.
-/

open MeasureTheory Filter

namespace LittlewoodFC

open LeanClassics.PiLiOmegaPM (Li)
open LeanClassics.PiLiRate (κc κc_mono κc_nonneg c₀ c₀_pos)

/-- Copied verbatim from formal-conjectures `Real.logIntegralTwo`: Cauchy principal value
$\operatorname{li}(2) = \int_0^1 \left(\frac{1}{\log(1 + u)} + \frac{1}{\log(1 - u)}\right) du$. -/
noncomputable def logIntegralTwo : ℝ :=
  ∫ u in Set.Ioo (0 : ℝ) 1, (1 / Real.log (1 + u) + 1 / Real.log (1 - u))

/-- Copied verbatim from formal-conjectures `Real.logIntegral`:
$\operatorname{li}(x) = \operatorname{li}(2) + \int_2^x \frac{dt}{\log t}$. -/
noncomputable def logIntegral (x : ℝ) : ℝ :=
  logIntegralTwo + ∫ t in (2 : ℝ)..x, 1 / Real.log t

/-- From formal-conjectures (`Real.logIntegralTwo_integrand_pos`). -/
theorem logIntegralTwo_integrand_pos {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) :
    0 < 1 / Real.log (1 + u) + 1 / Real.log (1 - u) := by
  have hpos : 0 < Real.log (1 + u) := Real.log_pos (by linarith)
  have hneg : Real.log (1 - u) < 0 := Real.log_neg (by linarith) (by linarith)
  have hsum : Real.log (1 - u) + Real.log (1 + u) < 0 := by
    rw [← Real.log_mul (by linarith) (by linarith)]
    exact Real.log_neg (by nlinarith) (by nlinarith)
  rw [div_add_div _ _ hpos.ne' hneg.ne]
  exact div_pos_of_neg_of_neg (by linarith) (mul_neg_of_pos_of_neg hpos hneg)

/-- From formal-conjectures (`Real.logIntegralTwo_integrand_le_two`). -/
theorem logIntegralTwo_integrand_le_two {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) :
    1 / Real.log (1 + u) + 1 / Real.log (1 - u) ≤ 2 := by
  have h1pu : 0 < 1 + u := by linarith
  have h1mu : 0 < 1 - u := by linarith
  have hpos : 0 < Real.log (1 + u) := Real.log_pos (by linarith)
  have hneg : 0 < -Real.log (1 - u) := neg_pos.mpr (Real.log_neg h1mu (by linarith))
  have hb1 : 1 / Real.log (1 + u) ≤ (1 + u) / u := by
    rw [div_le_div_iff₀ hpos hu0]
    have := mul_le_mul_of_nonneg_right (Real.one_sub_inv_le_log_of_pos h1pu) h1pu.le
    have : (1 - (1 + u)⁻¹) * (1 + u) = u := by field_simp [h1pu.ne']; ring
    linarith
  have hb2 : (1 - u) / u ≤ 1 / (-Real.log (1 - u)) := by
    rw [div_le_div_iff₀ hu0 hneg]
    have := mul_le_mul_of_nonneg_right (Real.one_sub_inv_le_log_of_pos h1mu) h1mu.le
    have : (1 - (1 - u)⁻¹) * (1 - u) = -u := by field_simp [h1mu.ne']; ring
    nlinarith
  have hsum2 : (1 + u) / u - (1 - u) / u = 2 := by field_simp [hu0.ne']; ring
  have hrew : 1 / (-Real.log (1 - u)) = -(1 / Real.log (1 - u)) := div_neg 1
  linarith

lemma logIntegral_eq (x : ℝ) : logIntegral x = logIntegralTwo + Li x := rfl

lemma logIntegralTwo_nonneg : 0 ≤ logIntegralTwo := by
  unfold logIntegralTwo
  exact setIntegral_nonneg measurableSet_Ioo fun u hu => (logIntegralTwo_integrand_pos hu.1 hu.2).le

lemma logIntegralTwo_le_two : logIntegralTwo ≤ 2 := by
  have h := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := Set.Ioo (0 : ℝ) 1) (C := 2)
    (f := fun u : ℝ => 1 / Real.log (1 + u) + 1 / Real.log (1 - u)) (by simp)
    (fun u hu => by
      rw [Real.norm_eq_abs, abs_of_pos (logIntegralTwo_integrand_pos hu.1 hu.2)]
      exact logIntegralTwo_integrand_le_two hu.1 hu.2)
  have hvol : volume.real (Set.Ioo (0 : ℝ) 1) = 1 := by
    rw [Real.volume_real_Ioo_of_le (by norm_num)]; norm_num
  rw [hvol, mul_one] at h
  exact (le_abs_self _).trans (by simpa [logIntegralTwo, Real.norm_eq_abs] using h)

lemma one_lt_log_log_100 : 1 < Real.log (Real.log 100) := by
  have h16 : Real.log 16 = 4 * Real.log 2 := by
    rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]; norm_num
  have hl2 := Real.log_two_gt_d9
  have hle : Real.log 16 ≤ Real.log 100 := Real.log_le_log (by norm_num) (by norm_num)
  have he := Real.exp_one_lt_d9
  have hpos : 0 < Real.log 100 := Real.log_pos (by norm_num)
  rw [Real.lt_log_iff_exp_lt hpos]
  linarith

lemma κc_100_pos : 0 < κc 100 := by
  unfold κc
  rw [max_self]
  exact mul_pos c₀_pos (Real.log_pos one_lt_log_log_100)

/-- The rate term eventually exceeds any constant, in particular `logIntegralTwo`. -/
lemma eventually_logIntegralTwo_lt_rate :
    ∀ᶠ n : ℕ in atTop, logIntegralTwo < κc n * √(n : ℝ) / Real.log n := by
  set k := κc 100 with hk
  have hk0 : 0 < k := κc_100_pos
  have hO := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).bound
    (show 0 < k / 3 by positivity)
  have hO' := tendsto_natCast_atTop_atTop.eventually hO
  filter_upwards [hO', eventually_ge_atTop 100] with n hn h100
  have hn1 : (100 : ℝ) ≤ n := by exact_mod_cast h100
  have hlog : 0 < Real.log n := Real.log_pos (by linarith)
  have hsq : (n : ℝ) ^ (1 / 2 : ℝ) = √(n : ℝ) := (Real.sqrt_eq_rpow _).symm
  rw [hsq, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hlog,
    abs_of_nonneg (Real.sqrt_nonneg _)] at hn
  have hκ : k ≤ κc n := κc_mono hn1
  have h3 : 3 ≤ k * √(n : ℝ) / Real.log n := by
    rw [le_div_iff₀ hlog]; nlinarith
  have h4 : k * √(n : ℝ) / Real.log n ≤ κc n * √(n : ℝ) / Real.log n :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hκ (Real.sqrt_nonneg _)) hlog.le
  linarith [logIntegralTwo_le_two]

/-- **Littlewood (1914), in formal-conjectures' exact wording** (`SkewesNumber.littlewood_pi_minus_li_infinite_sign_changes`,
with `Real.logIntegral` read as the verbatim copy `LittlewoodFC.logIntegral` above). Unconditional. -/
theorem littlewood_pi_minus_li_infinite_sign_changes :
    {m : ℕ | 2 ≤ m ∧ logIntegral (m : ℝ) < (Nat.primeCounting m : ℝ)}.Infinite ∧
      {n : ℕ | 2 ≤ n ∧ (Nat.primeCounting n : ℝ) < logIntegral (n : ℝ)}.Infinite := by
  obtain ⟨hup, hdown⟩ := LeanClassics.PiLiRateLower.primeCounting_sub_Li_rate_omega_pm
  constructor
  · rw [← Nat.frequently_atTop_iff_infinite]
    refine (hup.and_eventually (eventually_logIntegralTwo_lt_rate.and (eventually_ge_atTop 2))).mono ?_
    rintro n ⟨h, hr, hn⟩
    refine ⟨hn, ?_⟩
    rw [logIntegral_eq]
    linarith
  · rw [← Nat.frequently_atTop_iff_infinite]
    refine (hdown.and_eventually (eventually_ge_atTop 2)).mono ?_
    rintro n ⟨h, hn⟩
    refine ⟨hn, ?_⟩
    have hlog : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by omega))
    have hr : 0 ≤ κc n * √(n : ℝ) / Real.log n :=
      div_nonneg (mul_nonneg (κc_nonneg _) (Real.sqrt_nonneg _)) hlog
    rw [logIntegral_eq]
    linarith [logIntegralTwo_nonneg]

end LittlewoodFC
