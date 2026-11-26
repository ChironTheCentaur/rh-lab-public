/-
# A C² ramp with exact L¹ norms: the quintic smoothstep

Explicit-PNT project, rung E3b step S1.

`VonKoch`'s test function uses `Real.smoothTransition`, whose derivatives the repository bounds only by one sup
constant `c = 960`. A sharp explicit ψ bound needs the L¹ norms of the ramp's first two derivatives instead. For the
quintic smoothstep

    q(x) = 0 (x ≤ 0),   6x⁵ − 15x⁴ + 10x³ (0 ≤ x ≤ 1),   1 (x ≥ 1)

they are exact: `∫ |q'| = 1` (`integral_abs_q1`) and `∫ |q''| = 15/4` (`integral_abs_q2`). The ramp is C² on ℝ
(`contDiff_q`), which is the smoothness `Zeta23.WeilEF.EF_lit_zeta` asks of a test function. It is written without
cases as `q(x) = x₊³ (6x² − 15x + 10) − (x − 1)₊³ (6x² + 3x + 1)`, with `x₊³` C² (`contDiff_h3`).
-/
import Mathlib

open Real Set MeasureTheory Filter Topology

noncomputable section

namespace LeanClassics.QuinticRamp

/-! ### The C² function x₊³ -/

/-- `x₊³`. -/
def h3 (x : ℝ) : ℝ := max x 0 ^ 3
/-- `3 x₊²`, the derivative of `h3`. -/
def h2 (x : ℝ) : ℝ := 3 * max x 0 ^ 2
/-- `6 x₊`, the derivative of `h2`. -/
def h1 (x : ℝ) : ℝ := 6 * max x 0

lemma h1_continuous : Continuous h1 := continuous_const.mul (continuous_id.max continuous_const)

/-- A function that is `0` on `Iic 0` and agrees with `g` on `Ici 0`, with `g 0 = 0` and `g' 0 = 0`, has
derivative `0` at `0`; elsewhere it is locally `0` or locally `g`. -/
lemma hasDerivAt_pos_part {f g f' g' : ℝ → ℝ} (hf : ∀ x, f x = if 0 ≤ x then g x else 0)
    (hg : ∀ x, HasDerivAt g (g' x) x) (hf' : ∀ x, f' x = if 0 ≤ x then g' x else 0) (hg0 : g 0 = 0)
    (hg'0 : g' 0 = 0) (x : ℝ) : HasDerivAt f (f' x) x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · have e : f =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [Iio_mem_nhds hx] with y hy
      simp [hf, not_le.mpr (mem_Iio.mp hy)]
    have : f' x = 0 := by simp [hf', not_le.mpr hx]
    rw [this]
    exact (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq e
  · have hf0 : f 0 = 0 := by simp [hf, hg0]
    have hf'0 : f' 0 = 0 := by simp [hf', hg'0]
    have h1 : HasDerivWithinAt f (f' 0) (Ici 0) 0 := by
      have : f' 0 = g' 0 := by simp [hf']
      rw [this]
      refine (hg 0).hasDerivWithinAt.congr (fun y hy => ?_) ?_
      · simp [hf, mem_Ici.mp hy]
      · rw [hf0, hg0]
    have h2 : HasDerivWithinAt f (f' 0) (Iic 0) 0 := by
      rw [hf'0]
      refine (hasDerivWithinAt_const (0 : ℝ) (Iic 0) (0 : ℝ)).congr (fun y hy => ?_) hf0
      by_cases h : 0 ≤ y
      · simp [hf, le_antisymm (mem_Iic.mp hy) h, hg0]
      · simp [hf, h]
    have := h2.union h1
    rwa [Iic_union_Ici, hasDerivWithinAt_univ] at this
  · have e : f =ᶠ[𝓝 x] g := by
      filter_upwards [Ioi_mem_nhds hx] with y hy
      simp [hf, le_of_lt (mem_Ioi.mp hy)]
    have : f' x = g' x := by simp [hf', hx.le]
    rw [this]
    exact (hg x).congr_of_eventuallyEq e

lemma max_pow_eq (n : ℕ) (hn : n ≠ 0) (x : ℝ) : max x 0 ^ n = if 0 ≤ x then x ^ n else 0 := by
  split_ifs with h
  · rw [max_eq_left h]
  · rw [max_eq_right (not_le.mp h).le, zero_pow hn]

lemma hasDerivAt_h3 (x : ℝ) : HasDerivAt h3 (h2 x) x :=
  hasDerivAt_pos_part (g := fun x => x ^ 3) (g' := fun x => 3 * x ^ 2)
    (fun x => by simp only [h3, max_pow_eq 3 (by norm_num)])
    (fun x => by simpa using hasDerivAt_pow 3 x)
    (fun x => by simp only [h2, max_pow_eq 2 (by norm_num)]; split_ifs <;> simp)
    (by norm_num) (by norm_num) x

lemma hasDerivAt_h2 (x : ℝ) : HasDerivAt h2 (h1 x) x :=
  hasDerivAt_pos_part (g := fun x : ℝ => 3 * x ^ 2) (g' := fun x : ℝ => 6 * x)
    (fun x => by simp only [h2, max_pow_eq 2 (by norm_num)]; split_ifs <;> simp)
    (fun x : ℝ => by
      have := (hasDerivAt_pow 2 x).const_mul (3 : ℝ)
      convert this using 1; push_cast; ring)
    (fun x => by
      simp only [h1]; split_ifs with h
      · rw [max_eq_left h]
      · rw [max_eq_right (not_le.mp h).le, mul_zero])
    (by norm_num) (by norm_num) x

lemma deriv_h3 : deriv h3 = h2 := funext fun x => (hasDerivAt_h3 x).deriv
lemma deriv_h2 : deriv h2 = h1 := funext fun x => (hasDerivAt_h2 x).deriv

lemma contDiff_h2 : ContDiff ℝ 1 h2 :=
  contDiff_one_iff_deriv.mpr ⟨fun x => (hasDerivAt_h2 x).differentiableAt, by
    rw [deriv_h2]; exact h1_continuous⟩

lemma contDiff_h3 : ContDiff ℝ 2 h3 := by
  rw [show (2 : WithTop ℕ∞) = 1 + 1 from rfl, contDiff_succ_iff_deriv]
  exact ⟨fun x => (hasDerivAt_h3 x).differentiableAt, by simp, by rw [deriv_h3]; exact contDiff_h2⟩

/-! ### The ramp -/

/-- The quintic smoothstep, without cases. -/
def q (x : ℝ) : ℝ := h3 x * (6 * x ^ 2 - 15 * x + 10) - h3 (x - 1) * (6 * x ^ 2 + 3 * x + 1)

lemma contDiff_q : ContDiff ℝ 2 q := by
  have hp : ∀ a b c : ℝ, ContDiff ℝ 2 fun x : ℝ => a * x ^ 2 + b * x + c := fun a b c => by fun_prop
  have e : q = fun x => h3 x * (6 * x ^ 2 + (-15) * x + 10) - h3 (x - 1) * (6 * x ^ 2 + 3 * x + 1) := by
    funext x; simp only [q]; ring
  rw [e]
  exact (contDiff_h3.mul (hp 6 (-15) 10)).sub
    ((contDiff_h3.comp (contDiff_id.sub contDiff_const)).mul (hp 6 3 1))

lemma h3_of_nonpos {x : ℝ} (hx : x ≤ 0) : h3 x = 0 := by simp [h3, max_eq_right hx]
lemma h3_of_nonneg {x : ℝ} (hx : 0 ≤ x) : h3 x = x ^ 3 := by simp [h3, max_eq_left hx]
lemma h2_of_nonpos {x : ℝ} (hx : x ≤ 0) : h2 x = 0 := by simp [h2, max_eq_right hx]
lemma h2_of_nonneg {x : ℝ} (hx : 0 ≤ x) : h2 x = 3 * x ^ 2 := by simp [h2, max_eq_left hx]
lemma h1_of_nonpos {x : ℝ} (hx : x ≤ 0) : h1 x = 0 := by simp [h1, max_eq_right hx]
lemma h1_of_nonneg {x : ℝ} (hx : 0 ≤ x) : h1 x = 6 * x := by simp [h1, max_eq_left hx]

lemma q_of_nonpos {x : ℝ} (hx : x ≤ 0) : q x = 0 := by
  simp [q, h3_of_nonpos hx, h3_of_nonpos (by linarith : x - 1 ≤ 0)]

lemma q_of_mem {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) : q x = 6 * x ^ 5 - 15 * x ^ 4 + 10 * x ^ 3 := by
  simp only [q, h3_of_nonneg hx.1, h3_of_nonpos (by linarith [hx.2] : x - 1 ≤ 0)]; ring

lemma q_of_one_le {x : ℝ} (hx : 1 ≤ x) : q x = 1 := by
  simp only [q, h3_of_nonneg (by linarith : (0 : ℝ) ≤ x), h3_of_nonneg (by linarith : (0 : ℝ) ≤ x - 1)]; ring

/-- `q'`. -/
def q1 (x : ℝ) : ℝ := h2 x * (6 * x ^ 2 - 15 * x + 10) + h3 x * (12 * x - 15)
  - (h2 (x - 1) * (6 * x ^ 2 + 3 * x + 1) + h3 (x - 1) * (12 * x + 3))

/-- `q''`. -/
def q2 (x : ℝ) : ℝ := h1 x * (6 * x ^ 2 - 15 * x + 10) + 2 * h2 x * (12 * x - 15) + h3 x * 12
  - (h1 (x - 1) * (6 * x ^ 2 + 3 * x + 1) + 2 * h2 (x - 1) * (12 * x + 3) + h3 (x - 1) * 12)

lemma hasDerivAt_poly (a b c x : ℝ) :
    HasDerivAt (fun x : ℝ => a * x ^ 2 + b * x + c) (2 * a * x + b) x := by
  have := (((hasDerivAt_pow 2 x).const_mul a).add ((hasDerivAt_id x).const_mul b)).add_const c
  convert this using 1; simp; ring

lemma hasDerivAt_q (x : ℝ) : HasDerivAt q (q1 x) x := by
  have hs : HasDerivAt (fun x : ℝ => x - 1) 1 x := (hasDerivAt_id x).sub_const 1
  have A := (hasDerivAt_h3 x).mul (hasDerivAt_poly 6 (-15) 10 x)
  have B := ((hasDerivAt_h3 (x - 1)).comp x hs).mul (hasDerivAt_poly 6 3 1 x)
  convert A.sub B using 1
  · funext y; simp only [q, Pi.mul_apply, Pi.sub_apply, Function.comp_apply]; ring
  · simp only [q1, Function.comp_apply]; ring

lemma hasDerivAt_q1 (x : ℝ) : HasDerivAt q1 (q2 x) x := by
  have hs : HasDerivAt (fun x : ℝ => x - 1) 1 x := (hasDerivAt_id x).sub_const 1
  have hl : ∀ a b : ℝ, HasDerivAt (fun x : ℝ => a * x + b) a x := fun a b => by
    simpa using ((hasDerivAt_id x).const_mul a).add_const b
  have A := ((hasDerivAt_h2 x).mul (hasDerivAt_poly 6 (-15) 10 x)).add
    ((hasDerivAt_h3 x).mul (hl 12 (-15)))
  have B := (((hasDerivAt_h2 (x - 1)).comp x hs).mul (hasDerivAt_poly 6 3 1 x)).add
    (((hasDerivAt_h3 (x - 1)).comp x hs).mul (hl 12 3))
  convert A.sub B using 1
  · funext y; simp only [q1, Pi.mul_apply, Pi.add_apply, Pi.sub_apply, Function.comp_apply]; ring
  · simp only [q2, Function.comp_apply]; ring

lemma deriv_q : deriv q = q1 := funext fun x => (hasDerivAt_q x).deriv
lemma deriv_q1 : deriv q1 = q2 := funext fun x => (hasDerivAt_q1 x).deriv
lemma deriv_deriv_q : deriv (deriv q) = q2 := by rw [deriv_q, deriv_q1]

lemma q1_of_mem {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) : q1 x = 30 * x ^ 2 * (1 - x) ^ 2 := by
  simp only [q1, h2_of_nonneg hx.1, h3_of_nonneg hx.1, h2_of_nonpos (by linarith [hx.2] : x - 1 ≤ 0),
    h3_of_nonpos (by linarith [hx.2] : x - 1 ≤ 0)]; ring

lemma q2_of_mem {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) : q2 x = 60 * x * (1 - x) * (1 - 2 * x) := by
  simp only [q2, h1_of_nonneg hx.1, h2_of_nonneg hx.1, h3_of_nonneg hx.1,
    h1_of_nonpos (by linarith [hx.2] : x - 1 ≤ 0), h2_of_nonpos (by linarith [hx.2] : x - 1 ≤ 0),
    h3_of_nonpos (by linarith [hx.2] : x - 1 ≤ 0)]; ring

lemma q1_of_not_mem {x : ℝ} (hx : x ∉ Ioo (0 : ℝ) 1) : q1 x = 0 := by
  rcases not_and_or.mp hx with h | h
  · have h : x ≤ 0 := not_lt.mp h
    simp only [q1, h2_of_nonpos h, h3_of_nonpos h, h2_of_nonpos (by linarith : x - 1 ≤ 0),
      h3_of_nonpos (by linarith : x - 1 ≤ 0)]; ring
  · have h : 1 ≤ x := not_lt.mp h
    simp only [q1, h2_of_nonneg (by linarith : (0 : ℝ) ≤ x), h3_of_nonneg (by linarith : (0 : ℝ) ≤ x),
      h2_of_nonneg (by linarith : (0 : ℝ) ≤ x - 1), h3_of_nonneg (by linarith : (0 : ℝ) ≤ x - 1)]; ring

lemma q2_of_not_mem {x : ℝ} (hx : x ∉ Ioo (0 : ℝ) 1) : q2 x = 0 := by
  rcases not_and_or.mp hx with h | h
  · have h : x ≤ 0 := not_lt.mp h
    simp only [q2, h1_of_nonpos h, h2_of_nonpos h, h3_of_nonpos h, h1_of_nonpos (by linarith : x - 1 ≤ 0),
      h2_of_nonpos (by linarith : x - 1 ≤ 0), h3_of_nonpos (by linarith : x - 1 ≤ 0)]; ring
  · have h : 1 ≤ x := not_lt.mp h
    simp only [q2, h1_of_nonneg (by linarith : (0 : ℝ) ≤ x), h2_of_nonneg (by linarith : (0 : ℝ) ≤ x),
      h3_of_nonneg (by linarith : (0 : ℝ) ≤ x), h1_of_nonneg (by linarith : (0 : ℝ) ≤ x - 1),
      h2_of_nonneg (by linarith : (0 : ℝ) ≤ x - 1), h3_of_nonneg (by linarith : (0 : ℝ) ≤ x - 1)]; ring

lemma q1_nonneg (x : ℝ) : 0 ≤ q1 x := by
  by_cases hx : x ∈ Ioo (0 : ℝ) 1
  · rw [q1_of_mem (Ioo_subset_Icc_self hx)]; positivity
  · rw [q1_of_not_mem hx]

lemma continuous_q1 : Continuous q1 := continuous_iff_continuousAt.mpr fun x =>
  (hasDerivAt_q1 x).continuousAt
lemma continuous_q2 : Continuous q2 := by
  unfold q2 h1 h2 h3; fun_prop

/-! ### Sup bounds -/

lemma q1_le (x : ℝ) : q1 x ≤ 15 / 8 := by
  by_cases hx : x ∈ Ioo (0 : ℝ) 1
  · rw [q1_of_mem (Ioo_subset_Icc_self hx)]
    have h0 : 0 ≤ x * (1 - x) := mul_nonneg hx.1.le (by linarith [hx.2])
    have h1 : x * (1 - x) ≤ 1 / 4 := by nlinarith [sq_nonneg (x - 1 / 2)]
    nlinarith [mul_le_mul h1 h1 h0 (by norm_num)]
  · rw [q1_of_not_mem hx]; norm_num

lemma abs_q2_le (x : ℝ) : |q2 x| ≤ 6 := by
  by_cases hx : x ∈ Ioo (0 : ℝ) 1
  · rw [q2_of_mem (Ioo_subset_Icc_self hx), abs_le]
    obtain ⟨h0, h1⟩ := hx
    -- with y = 1 - 2x: 60x(1-x)(1-2x) = 15y(1-y^2); 6 - 15y + 15y^3 = 15(y-a)^2(y+2a) + (45a^2-15)y + 6 - 30a^3,
    -- a = 29/50, which is >= 0 for -1 <= y <= 1 (and symmetrically with -y)
    have hy1 : 0 ≤ (1 - 2 * x) + 29 / 25 := by linarith
    have hy2 : 0 ≤ -(1 - 2 * x) + 29 / 25 := by linarith
    constructor
    · nlinarith [mul_nonneg (sq_nonneg (-(1 - 2 * x) - 29 / 50)) hy2]
    · nlinarith [mul_nonneg (sq_nonneg ((1 - 2 * x) - 29 / 50)) hy1]
  · rw [q2_of_not_mem hx]; norm_num

/-! ### Exact L¹ norms -/

lemma integral_abs_eq_interval {f : ℝ → ℝ} (hf : ∀ x, x ∉ Ioo (0 : ℝ) 1 → f x = 0) :
    ∫ x, |f x| = ∫ x in (0 : ℝ)..1, |f x| := by
  rw [intervalIntegral.integral_of_le zero_le_one]
  refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_).symm
  rw [hf x fun h => hx (Ioo_subset_Ioc_self h), abs_zero]

/-- `∫ |q'| = 1`. -/
theorem integral_abs_q1 : ∫ x, |q1 x| = 1 := by
  rw [integral_abs_eq_interval fun x hx => q1_of_not_mem hx]
  have e : ∫ x in (0 : ℝ)..1, |q1 x| = ∫ x in (0 : ℝ)..1, q1 x :=
    intervalIntegral.integral_congr fun x _ => abs_of_nonneg (q1_nonneg x)
  rw [e, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hasDerivAt_q x)
    (continuous_q1.intervalIntegrable 0 1), q_of_one_le le_rfl, q_of_nonpos le_rfl]
  norm_num

/-- `∫ |q''| = 15/4`: `q''` is `≥ 0` on `[0, 1/2]` and `≤ 0` on `[1/2, 1]`, so the integral is `2 q'(1/2)`. -/
theorem integral_abs_q2 : ∫ x, |q2 x| = 15 / 4 := by
  rw [integral_abs_eq_interval fun x hx => q2_of_not_mem hx]
  have hi : ∀ a b : ℝ, IntervalIntegrable (fun x => |q2 x|) volume a b := fun a b =>
    (continuous_q2.abs).intervalIntegrable a b
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 (1 / 2)) (hi (1 / 2) 1)]
  have e1 : ∫ x in (0 : ℝ)..1 / 2, |q2 x| = ∫ x in (0 : ℝ)..1 / 2, q2 x := by
    refine intervalIntegral.integral_congr fun x hx => abs_of_nonneg ?_
    rw [uIcc_of_le (by norm_num)] at hx
    rw [q2_of_mem ⟨hx.1, by linarith [hx.2]⟩]
    exact mul_nonneg (mul_nonneg (by linarith [hx.1]) (by linarith [hx.2])) (by linarith [hx.2])
  have e2 : ∫ x in (1 / 2 : ℝ)..1, |q2 x| = ∫ x in (1 / 2 : ℝ)..1, -q2 x := by
    refine intervalIntegral.integral_congr fun x hx => abs_of_nonpos ?_
    rw [uIcc_of_le (by norm_num)] at hx
    rw [q2_of_mem ⟨by linarith [hx.1], hx.2⟩]
    have : 0 ≤ 60 * x * (1 - x) := mul_nonneg (by linarith [hx.1]) (by linarith [hx.2])
    nlinarith [hx.1]
  rw [e1, e2, intervalIntegral.integral_neg,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hasDerivAt_q1 x)
      (continuous_q2.intervalIntegrable _ _),
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hasDerivAt_q1 x)
      (continuous_q2.intervalIntegrable _ _),
    q1_of_mem ⟨by norm_num, by norm_num⟩, q1_of_mem ⟨le_rfl, zero_le_one⟩,
    q1_of_mem ⟨zero_le_one, le_rfl⟩]
  norm_num

end LeanClassics.QuinticRamp
