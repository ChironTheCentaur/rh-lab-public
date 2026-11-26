/-
# Sharp L¹ norms of the quintic-ramp test function

Explicit-PNT E3b step S2. For `VonKochQ.k a η` (u ↦ e^{u/2} q(2u)(1 − q((u − a)/η)), q the quintic smoothstep),
with `M = e^{(a+η)/2}`, `0 < η` and `1/2 ≤ a`:

* `I1_sharp`: ‖k′‖₁ ≤ 2M + 2;
* `I2_sharp`: ‖k″‖₁ ≤ (3/2 + 15/(4η)) M + 17.

`VonKochSharp` has ‖k′‖₁ ≤ 7cM and ‖k″‖₁ ≤ 14cM + 6c²M/η with one sup constant c (960 for smoothTransition).
Here every ramp derivative enters through its exact L¹ norm (`QuinticRamp.integral_abs_q1 = 1`,
`integral_abs_q2 = 15/4`), so the η-term carries 15/4 in place of 6c² ≈ 5.5·10⁶. The cross term E·P′·Q′
vanishes because P′ lives on [0, 1/2] and Q′ on [a, a + η] (this is where `1/2 ≤ a` is used).
-/
import LeanClassics.VonKochQ

open Real Set MeasureTheory Filter Topology
open LeanClassics.VonKochQ LeanClassics.QuinticRamp

noncomputable section

namespace LeanClassics.VonKochQSharp

/-! ### L¹ norms of the rescaled ramp derivatives -/

lemma integral_abs_comp_lin (g : ℝ → ℝ) {c d : ℝ} (hc : 0 < c) :
    ∫ u, |g ((u - d) / c)| = c * ∫ x, |g x| := by
  have h1 : ∫ u, |g ((u - d) / c)| = ∫ u, |g (u / c)| :=
    integral_sub_right_eq_self (fun u => |g (u / c)|) d
  rw [h1, Measure.integral_comp_div (fun x => |g x|) c, abs_of_pos hc, smul_eq_mul]

lemma integral_abs_comp_mul (g : ℝ → ℝ) {c : ℝ} (hc : 0 < c) :
    ∫ u, |g (c * u)| = c⁻¹ * ∫ x, |g x| := by
  rw [Measure.integral_comp_mul_left (fun x => |g x|) c, abs_of_pos (inv_pos.mpr hc), smul_eq_mul]

lemma integral_abs_P1 : ∫ u, |P1 u| = 1 := by
  have e : (fun u => |P1 u|) = fun u => 2 * |q1 (2 * u)| := by
    funext u; simp only [P1, sT_deriv, abs_mul, abs_two]
  rw [e, integral_const_mul, integral_abs_comp_mul q1 two_pos, integral_abs_q1]; norm_num

lemma integral_abs_P2 : ∫ u, |P2 u| = 15 / 2 := by
  have e : (fun u => |P2 u|) = fun u => 4 * |q2 (2 * u)| := by
    funext u; simp only [P2, sT_deriv2, abs_mul]; norm_num
  rw [e, integral_const_mul, integral_abs_comp_mul q2 two_pos, integral_abs_q2]; norm_num

lemma integral_abs_Q1 (a : ℝ) {η : ℝ} (hη : 0 < η) : ∫ u, |Q1 a η u| = 1 := by
  have e : (fun u => |Q1 a η u|) = fun u => η⁻¹ * |q1 ((u - a) / η)| := by
    funext u; simp only [Q1, sT_deriv, abs_neg, abs_div, abs_of_pos hη]; ring
  rw [e, integral_const_mul, integral_abs_comp_lin q1 hη, integral_abs_q1]; field_simp

lemma integral_abs_Q2 (a : ℝ) {η : ℝ} (hη : 0 < η) : ∫ u, |Q2 a η u| = 15 / 4 / η := by
  have e : (fun u => |Q2 a η u|) = fun u => (η ^ 2)⁻¹ * |q2 ((u - a) / η)| := by
    funext u; simp only [Q2, sT_deriv2, abs_neg, abs_div, abs_of_pos (pow_pos hη 2)]; ring
  rw [e, integral_const_mul, integral_abs_comp_lin q2 hη, integral_abs_q2]; field_simp

lemma cont_P1 : Continuous P1 := by
  unfold P1; rw [sT_deriv]; exact continuous_const.mul (continuous_q1.comp (continuous_const.mul continuous_id))
lemma cont_P2 : Continuous P2 := by
  unfold P2; rw [sT_deriv2]; exact continuous_const.mul (continuous_q2.comp (continuous_const.mul continuous_id))
lemma cont_Q1 (a η : ℝ) : Continuous (Q1 a η) := by
  unfold Q1; rw [sT_deriv]
  exact ((continuous_q1.comp ((continuous_id.sub continuous_const).div_const η)).div_const η).neg
lemma cont_Q2 (a η : ℝ) : Continuous (Q2 a η) := by
  unfold Q2; rw [sT_deriv2]
  exact ((continuous_q2.comp ((continuous_id.sub continuous_const).div_const η)).div_const _).neg

lemma P1_supp {u : ℝ} (hu : u ∉ Icc (0 : ℝ) (1 / 2)) : P1 u = 0 := by
  unfold P1; rw [s1_eq_zero]; · ring
  intro h; exact hu ⟨by linarith [h.1], by linarith [h.2]⟩

lemma P2_supp {u : ℝ} (hu : u ∉ Icc (0 : ℝ) (1 / 2)) : P2 u = 0 := by
  unfold P2; rw [s2_eq_zero]; · ring
  intro h; exact hu ⟨by linarith [h.1], by linarith [h.2]⟩

/-- `L¹` functions with compact support: the dominating functions below are integrable. -/
lemma integrable_of_supp {g : ℝ → ℝ} (hg : Continuous g) {s t : ℝ} (hs : ∀ u ∉ Icc s t, g u = 0) :
    Integrable g := by
  have : HasCompactSupport g := HasCompactSupport.intro isCompact_Icc hs
  exact hg.integrable_of_hasCompactSupport this

lemma exp_quarter_le : Real.exp (1 / 4) ≤ 2 := by
  have := Real.exp_bound_div_one_sub_of_interval' (x := 1 / 4) (by norm_num) (by norm_num)
  linarith [show (1 : ℝ) / (1 - 1 / 4) = 4 / 3 by norm_num]

lemma E_le_two {u : ℝ} (hu : u ≤ 1 / 2) : E u ≤ 2 := by
  unfold E
  exact (Real.exp_le_exp.mpr (by linarith)).trans exp_quarter_le

/-! ### Pointwise bounds by integrable majorants -/

lemma integral_indicator_E (C b : ℝ) (hb : 0 ≤ b) :
    ∫ u, (Icc 0 b).indicator (fun u => C * E u) u = C * (2 * (Real.exp (b / 2) - 1)) := by
  rw [integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hb, intervalIntegral.integral_const_mul]
  congr 1
  have := intervalIntegral.integral_comp_div (a := 0) (b := b) Real.exp (two_ne_zero (α := ℝ))
  simp only [E]
  rw [this, integral_exp, zero_div, Real.exp_zero, smul_eq_mul]

lemma integrable_indicator_E (C b : ℝ) :
    Integrable ((Icc 0 b).indicator (fun u => C * E u)) :=
  ((continuous_const.mul (Real.continuous_exp.comp (continuous_id.div_const 2))).integrableOn_Icc
    ).integrable_indicator measurableSet_Icc

lemma int_P1 : Integrable fun u => |P1 u| :=
  (integrable_of_supp cont_P1 fun _ hu => P1_supp hu).abs
lemma int_P2 : Integrable fun u => |P2 u| :=
  (integrable_of_supp cont_P2 fun _ hu => P2_supp hu).abs
lemma int_Q1 {a η : ℝ} (hη : 0 < η) : Integrable fun u => |Q1 a η u| :=
  (integrable_of_supp (cont_Q1 a η) fun _ hu => Q1_eq_zero hη hu).abs
lemma int_Q2 {a η : ℝ} (hη : 0 < η) : Integrable fun u => |Q2 a η u| :=
  (integrable_of_supp (cont_Q2 a η) fun _ hu => Q2_eq_zero hη hu).abs

lemma E_P1_le (u : ℝ) : |E u * P1 u| ≤ 2 * |P1 u| := by
  by_cases hu : u ∈ Icc (0 : ℝ) (1 / 2)
  · rw [abs_mul, abs_of_pos (E_pos u)]
    exact mul_le_mul_of_nonneg_right (E_le_two hu.2) (abs_nonneg _)
  · rw [P1_supp hu]; simp
lemma E_P2_le (u : ℝ) : |E u * P2 u| ≤ 2 * |P2 u| := by
  by_cases hu : u ∈ Icc (0 : ℝ) (1 / 2)
  · rw [abs_mul, abs_of_pos (E_pos u)]
    exact mul_le_mul_of_nonneg_right (E_le_two hu.2) (abs_nonneg _)
  · rw [P2_supp hu]; simp

lemma P1_Q1_eq_zero {a η : ℝ} (hη : 0 < η) (ha : 1 / 2 ≤ a) (u : ℝ) : P1 u * Q1 a η u = 0 := by
  by_cases hJ : u ∈ Icc a (a + η)
  · have : P1 u = 0 := by
      unfold P1; rw [sT_deriv, q1_of_not_mem]; · ring
      intro h; linarith [h.2, hJ.1]
    rw [this, zero_mul]
  · rw [Q1_eq_zero hη hJ, mul_zero]

variable {a η : ℝ} (hη : 0 < η)
include hη

lemma E_Q_le {u : ℝ} (g : ℝ) (hg : g = 0 ∨ u ≤ a + η) : |E u * g| ≤ M a η * |g| := by
  rcases hg with rfl | h
  · simp
  · rw [abs_mul]; exact mul_le_mul_of_nonneg_right (abs_E_le h) (abs_nonneg _)

lemma Q1_or {u : ℝ} : Q1 a η u = 0 ∨ u ≤ a + η := by
  by_cases hJ : u ∈ Icc a (a + η)
  · exact Or.inr hJ.2
  · exact Or.inl (Q1_eq_zero hη hJ)
lemma Q2_or {u : ℝ} : Q2 a η u = 0 ∨ u ≤ a + η := by
  by_cases hJ : u ∈ Icc a (a + η)
  · exact Or.inr hJ.2
  · exact Or.inl (Q2_eq_zero hη hJ)

lemma abs_F1_le (u : ℝ) : |F1 a η u| ≤ (Icc 0 (a + η)).indicator (fun u => (1 / 2) * E u) u
    + 2 * |P1 u| + M a η * |Q1 a η u| := by
  by_cases hu : u ∈ Icc 0 (a + η)
  · rw [indicator_of_mem hu]
    have t1 := abs_mul3_le (le_of_eq (abs_of_pos (by have := E_pos u; positivity) : |E u / 2| = E u / 2))
      (abs_P_le u) (abs_Q_le a η u)
    have t2 : |E u * P1 u * Q a η u| ≤ 2 * |P1 u| := by
      rw [abs_mul]; nlinarith [E_P1_le u, abs_Q_le a η u, abs_nonneg (E u * P1 u)]
    have t3 : |E u * P u * Q1 a η u| ≤ M a η * |Q1 a η u| := by
      rw [mul_comm (E u) (P u), mul_assoc, abs_mul]
      have := E_Q_le hη (Q1 a η u) (Q1_or hη)
      nlinarith [abs_P_le u, abs_nonneg (E u * Q1 a η u)]
    have := abs_add_three (E u / 2 * P u * Q a η u) (E u * P1 u * Q a η u) (E u * P u * Q1 a η u)
    unfold F1; linarith
  · rw [indicator_of_notMem hu, (F_eq_zero_of_not_mem hη hu).2.1, abs_zero, zero_add]
    have := abs_nonneg (P1 u); have := abs_nonneg (Q1 a η u)
    have : 0 ≤ M a η := (Real.exp_pos _).le
    positivity

lemma abs_F2_le (ha : 1 / 2 ≤ a) (u : ℝ) : |F2 a η u| ≤ (Icc 0 (a + η)).indicator (fun u => (1 / 4) * E u) u
    + 2 * |P1 u| + M a η * |Q1 a η u| + 2 * |P2 u| + M a η * |Q2 a η u| := by
  by_cases hu : u ∈ Icc 0 (a + η)
  · rw [indicator_of_mem hu]
    have t1 := abs_mul3_le (le_of_eq (abs_of_pos (by have := E_pos u; positivity) : |E u / 4| = E u / 4))
      (abs_P_le u) (abs_Q_le a η u)
    have t2 : |2 * (E u / 2) * P1 u * Q a η u| ≤ 2 * |P1 u| := by
      rw [show 2 * (E u / 2) * P1 u * Q a η u = E u * P1 u * Q a η u by ring, abs_mul]
      nlinarith [E_P1_le u, abs_Q_le a η u, abs_nonneg (E u * P1 u)]
    have t3 : |2 * (E u / 2) * P u * Q1 a η u| ≤ M a η * |Q1 a η u| := by
      rw [show 2 * (E u / 2) * P u * Q1 a η u = P u * (E u * Q1 a η u) by ring, abs_mul]
      have := E_Q_le hη (Q1 a η u) (Q1_or hη)
      nlinarith [abs_P_le u, abs_nonneg (E u * Q1 a η u)]
    have t4 : |E u * P2 u * Q a η u| ≤ 2 * |P2 u| := by
      rw [abs_mul]; nlinarith [E_P2_le u, abs_Q_le a η u, abs_nonneg (E u * P2 u)]
    have t5 : 2 * E u * P1 u * Q1 a η u = 0 := by
      rw [mul_assoc, P1_Q1_eq_zero hη ha u, mul_zero]
    have t6 : |E u * P u * Q2 a η u| ≤ M a η * |Q2 a η u| := by
      rw [mul_comm (E u) (P u), mul_assoc, abs_mul]
      have := E_Q_le hη (Q2 a η u) (Q2_or hη)
      nlinarith [abs_P_le u, abs_nonneg (E u * Q2 a η u)]
    have s1 := abs_add_three (E u / 4 * P u * Q a η u) (2 * (E u / 2) * P1 u * Q a η u)
      (2 * (E u / 2) * P u * Q1 a η u)
    have s2 := abs_add_le (E u / 4 * P u * Q a η u + 2 * (E u / 2) * P1 u * Q a η u
      + 2 * (E u / 2) * P u * Q1 a η u) (E u * P2 u * Q a η u + E u * P u * Q2 a η u)
    have s3 := abs_add_le (E u * P2 u * Q a η u) (E u * P u * Q2 a η u)
    have e : F2 a η u = E u / 4 * P u * Q a η u + 2 * (E u / 2) * P1 u * Q a η u
      + 2 * (E u / 2) * P u * Q1 a η u + (E u * P2 u * Q a η u + E u * P u * Q2 a η u) := by
      unfold F2; linear_combination t5
    rw [e]; linarith
  · rw [indicator_of_notMem hu, (F_eq_zero_of_not_mem hη hu).2.2, abs_zero, zero_add]
    have := abs_nonneg (P1 u); have := abs_nonneg (Q1 a η u); have := abs_nonneg (P2 u)
    have := abs_nonneg (Q2 a η u)
    have : 0 ≤ M a η := (Real.exp_pos _).le
    positivity

/-! ### The sharp L¹ norms -/

lemma two_E_le' (C b : ℝ) (hC : 0 ≤ C) : C * (2 * (Real.exp (b / 2) - 1)) ≤ 2 * C * Real.exp (b / 2) := by
  nlinarith

variable (ha : 1 / 2 ≤ a)
include ha

/-- ‖k′‖₁ ≤ 2M + 2. -/
theorem I1_sharp : ∫ u, ‖deriv (k a η) u‖ ≤ 2 * M a η + 2 := by
  obtain ⟨g1, hg1⟩ : ∃ g : ℝ → ℝ, g = fun u => (Icc 0 (a + η)).indicator (fun u => (1 / 2) * E u) u := ⟨_, rfl⟩
  obtain ⟨g2, hg2⟩ : ∃ g : ℝ → ℝ, g = fun u => 2 * |P1 u| := ⟨_, rfl⟩
  obtain ⟨g3, hg3⟩ : ∃ g : ℝ → ℝ, g = fun u => M a η * |Q1 a η u| := ⟨_, rfl⟩
  have h1 : Integrable g1 := by rw [hg1]; exact integrable_indicator_E _ _
  have h2 : Integrable g2 := by rw [hg2]; exact int_P1.const_mul 2
  have h3 : Integrable g3 := by rw [hg3]; exact (int_Q1 hη).const_mul _
  have h12 : Integrable fun u => g1 u + g2 u := h1.add h2
  have hint : Integrable fun u => g1 u + g2 u + g3 u := h12.add h3
  have := integral_mono_of_nonneg (f := fun u => ‖deriv (k a η) u‖) (g := fun u => g1 u + g2 u + g3 u)
    (Eventually.of_forall fun _ => norm_nonneg _) hint (Eventually.of_forall fun u => by
      simp only [deriv_k, Complex.norm_real, Real.norm_eq_abs, hg1, hg2, hg3]; exact abs_F1_le hη u)
  have e : ∫ u, g1 u + g2 u + g3 u = (∫ u, g1 u) + (∫ u, g2 u) + (∫ u, g3 u) := by
    rw [integral_add h12 h3, integral_add h1 h2]
  have v1 : ∫ u, g1 u = 1 / 2 * (2 * (Real.exp ((a + η) / 2) - 1)) := by
    rw [hg1]; exact integral_indicator_E _ _ (by linarith)
  have v2 : ∫ u, g2 u = 2 := by rw [hg2, integral_const_mul, integral_abs_P1]; norm_num
  have v3 : ∫ u, g3 u = M a η := by rw [hg3, integral_const_mul, integral_abs_Q1 a hη, mul_one]
  rw [e, v1, v2, v3] at this
  have h2' := two_E_le' hη (1 / 2) (a + η) (by norm_num)
  unfold M at *; linarith

/-- ‖k″‖₁ ≤ (3/2 + 15/(4η)) M + 17. -/
theorem I2_sharp : ∫ u, ‖deriv (deriv (k a η)) u‖ ≤ (3 / 2 + 15 / 4 / η) * M a η + 17 := by
  obtain ⟨g1, hg1⟩ : ∃ g : ℝ → ℝ, g = fun u => (Icc 0 (a + η)).indicator (fun u => (1 / 4) * E u) u := ⟨_, rfl⟩
  obtain ⟨g2, hg2⟩ : ∃ g : ℝ → ℝ, g = fun u => 2 * |P1 u| := ⟨_, rfl⟩
  obtain ⟨g3, hg3⟩ : ∃ g : ℝ → ℝ, g = fun u => M a η * |Q1 a η u| := ⟨_, rfl⟩
  obtain ⟨g4, hg4⟩ : ∃ g : ℝ → ℝ, g = fun u => 2 * |P2 u| := ⟨_, rfl⟩
  obtain ⟨g5, hg5⟩ : ∃ g : ℝ → ℝ, g = fun u => M a η * |Q2 a η u| := ⟨_, rfl⟩
  have h1 : Integrable g1 := by rw [hg1]; exact integrable_indicator_E _ _
  have h2 : Integrable g2 := by rw [hg2]; exact int_P1.const_mul 2
  have h3 : Integrable g3 := by rw [hg3]; exact (int_Q1 hη).const_mul _
  have h4 : Integrable g4 := by rw [hg4]; exact int_P2.const_mul 2
  have h5 : Integrable g5 := by rw [hg5]; exact (int_Q2 hη).const_mul _
  have h12 : Integrable fun u => g1 u + g2 u := h1.add h2
  have h123 : Integrable fun u => g1 u + g2 u + g3 u := h12.add h3
  have h1234 : Integrable fun u => g1 u + g2 u + g3 u + g4 u := h123.add h4
  have hint : Integrable fun u => g1 u + g2 u + g3 u + g4 u + g5 u := h1234.add h5
  have := integral_mono_of_nonneg (f := fun u => ‖deriv (deriv (k a η)) u‖)
    (g := fun u => g1 u + g2 u + g3 u + g4 u + g5 u)
    (Eventually.of_forall fun _ => norm_nonneg _) hint (Eventually.of_forall fun u => by
      simp only [deriv_deriv_k, Complex.norm_real, Real.norm_eq_abs, hg1, hg2, hg3, hg4, hg5]
      exact abs_F2_le hη ha u)
  have e : ∫ u, g1 u + g2 u + g3 u + g4 u + g5 u
      = (∫ u, g1 u) + (∫ u, g2 u) + (∫ u, g3 u) + (∫ u, g4 u) + (∫ u, g5 u) := by
    rw [integral_add h1234 h5, integral_add h123 h4, integral_add h12 h3, integral_add h1 h2]
  have v1 : ∫ u, g1 u = 1 / 4 * (2 * (Real.exp ((a + η) / 2) - 1)) := by
    rw [hg1]; exact integral_indicator_E _ _ (by linarith)
  have v2 : ∫ u, g2 u = 2 := by rw [hg2, integral_const_mul, integral_abs_P1]; norm_num
  have v3 : ∫ u, g3 u = M a η := by rw [hg3, integral_const_mul, integral_abs_Q1 a hη, mul_one]
  have v4 : ∫ u, g4 u = 15 := by rw [hg4, integral_const_mul, integral_abs_P2]; norm_num
  have v5 : ∫ u, g5 u = M a η * (15 / 4 / η) := by rw [hg5, integral_const_mul, integral_abs_Q2 a hη]
  rw [e, v1, v2, v3, v4, v5] at this
  have h2' := two_E_le' hη (1 / 4) (a + η) (by norm_num)
  have e2 : (3 / 2 + 15 / 4 / η) * M a η = 3 / 2 * M a η + M a η * (15 / 4 / η) := by ring
  rw [e2]; unfold M at *; linarith

end LeanClassics.VonKochQSharp
