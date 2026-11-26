/-
# Sharp L¹ norms of the septic-ramp test function

θ-sharpening rung S1b. Copy of `VonKochQSharp` for
`VonKochS.k a η` (u ↦ e^{u/2} q(2u)(1 − q((u − a)/η)), q the C³ septic smoothstep), with `M = e^{(a+η)/2}`,
`0 < η` and `1/2 ≤ a`:

* `I1_sharp`: ‖k′‖₁ ≤ 2M + 2;
* `I2_sharp`: ‖k″‖₁ ≤ (3/2 + 35/(8η)) M + 39/2;
* `I3_sharp`: ‖k‴‖₁ ≤ (1 + 105/(16η) + K₃/η²) M + 111/4 + 8 K₃, `K₃ = ∫|q'''| = 336√5/25` (`I3_sharp'`: K₃ ≤ 30.06).

Every ramp derivative enters through its exact L¹ norm (`SepticRamp.integral_abs_q1/q2/q3`). The cross terms
E·P^{(j)}·Q^{(l)} with j, l ≥ 1 vanish because P^{(j)} lives on [0, 1/2] and Q^{(l)} on [a, a + η] (`1/2 ≤ a`).
-/
import LeanClassics.VonKochS

open Real Set MeasureTheory Filter Topology
open LeanClassics.VonKochS LeanClassics.SepticRamp

noncomputable section

namespace LeanClassics.VonKochSSharp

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

lemma integral_abs_P2 : ∫ u, |P2 u| = 35 / 4 := by
  have e : (fun u => |P2 u|) = fun u => 4 * |q2 (2 * u)| := by
    funext u; simp only [P2, sT_deriv2, abs_mul]; norm_num
  rw [e, integral_const_mul, integral_abs_comp_mul q2 two_pos, integral_abs_q2]; norm_num

lemma integral_abs_Q1 (a : ℝ) {η : ℝ} (hη : 0 < η) : ∫ u, |Q1 a η u| = 1 := by
  have e : (fun u => |Q1 a η u|) = fun u => η⁻¹ * |q1 ((u - a) / η)| := by
    funext u; simp only [Q1, sT_deriv, abs_neg, abs_div, abs_of_pos hη]; ring
  rw [e, integral_const_mul, integral_abs_comp_lin q1 hη, integral_abs_q1]; field_simp

lemma integral_abs_Q2 (a : ℝ) {η : ℝ} (hη : 0 < η) : ∫ u, |Q2 a η u| = 35 / 8 / η := by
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

/-- ‖k″‖₁ ≤ (3/2 + 35/(8η)) M + 39/2. -/
theorem I2_sharp : ∫ u, ‖deriv (deriv (k a η)) u‖ ≤ (3 / 2 + 35 / 8 / η) * M a η + 39 / 2 := by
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
  have v4 : ∫ u, g4 u = 35 / 2 := by rw [hg4, integral_const_mul, integral_abs_P2]; norm_num
  have v5 : ∫ u, g5 u = M a η * (35 / 8 / η) := by rw [hg5, integral_const_mul, integral_abs_Q2 a hη]
  rw [e, v1, v2, v3, v4, v5] at this
  have h2' := two_E_le' hη (1 / 4) (a + η) (by norm_num)
  have e2 : (3 / 2 + 35 / 8 / η) * M a η = 3 / 2 * M a η + M a η * (35 / 8 / η) := by ring
  rw [e2]; unfold M at *; linarith

/-! ### The third derivative (rung S1b) -/

omit hη ha in
lemma integral_abs_P3 : ∫ u, |P3 u| = 4 * ∫ x, |q3 x| := by
  have e : (fun u => |P3 u|) = fun u => 8 * |q3 (2 * u)| := by
    funext u; simp only [P3, sT_deriv3, abs_mul]; norm_num
  rw [e, integral_const_mul, integral_abs_comp_mul q3 two_pos]; ring

omit ha in
lemma integral_abs_Q3 : ∫ u, |Q3 a η u| = (∫ x, |q3 x|) / η ^ 2 := by
  have e : (fun u => |Q3 a η u|) = fun u => (η ^ 3)⁻¹ * |q3 ((u - a) / η)| := by
    funext u; simp only [Q3, sT_deriv3, abs_neg, abs_div, abs_of_pos (pow_pos hη 3)]; ring
  rw [e, integral_const_mul, integral_abs_comp_lin q3 hη]; field_simp

omit hη ha in
lemma cont_P3 : Continuous P3 := by
  unfold P3; rw [sT_deriv3]
  exact continuous_const.mul (continuous_q3.comp (continuous_const.mul continuous_id))
omit hη ha in
lemma cont_Q3 : Continuous (Q3 a η) := by
  unfold Q3; rw [sT_deriv3]
  exact ((continuous_q3.comp ((continuous_id.sub continuous_const).div_const η)).div_const _).neg

omit hη ha in
lemma int_P3 : Integrable fun u => |P3 u| :=
  (integrable_of_supp cont_P3 fun _ hu => P3_eq_zero hu).abs
omit ha in
lemma int_Q3 : Integrable fun u => |Q3 a η u| :=
  (integrable_of_supp cont_Q3 fun _ hu => Q3_eq_zero hη hu).abs

omit hη ha in
lemma E_P3_le (u : ℝ) : |E u * P3 u| ≤ 2 * |P3 u| := by
  by_cases hu : u ∈ Icc (0 : ℝ) (1 / 2)
  · rw [abs_mul, abs_of_pos (E_pos u)]
    exact mul_le_mul_of_nonneg_right (E_le_two hu.2) (abs_nonneg _)
  · rw [P3_eq_zero hu]; simp

omit ha in
lemma Q3_or {u : ℝ} : Q3 a η u = 0 ∨ u ≤ a + η := by
  by_cases hJ : u ∈ Icc a (a + η)
  · exact Or.inr hJ.2
  · exact Or.inl (Q3_eq_zero hη hJ)

/-- On `[a, a + η]` (where every `Q^{(l)}`, `l ≥ 1`, lives) `2u ≥ 1`, so `P′ = P″ = 0` there. -/
lemma P12_zero_on {u : ℝ} (hJ : u ∈ Icc a (a + η)) : P1 u = 0 ∧ P2 u = 0 := by
  have h1 : (2 * u) ∉ Ioo (0 : ℝ) 1 := fun h => by linarith [h.2, hJ.1]
  constructor
  · unfold P1; rw [sT_deriv, q1_of_not_mem h1]; ring
  · unfold P2; rw [sT_deriv2, q2_of_not_mem h1]; ring

lemma cross_zero (u : ℝ) : P1 u * Q1 a η u = 0 ∧ P2 u * Q1 a η u = 0 ∧ P1 u * Q2 a η u = 0 := by
  by_cases hJ : u ∈ Icc a (a + η)
  · obtain ⟨h1, h2⟩ := P12_zero_on hη ha hJ
    simp [h1, h2]
  · simp [Q1_eq_zero hη hJ, Q2_eq_zero hη hJ]

lemma abs_F3_le (u : ℝ) : |F3 a η u| ≤ (Icc 0 (a + η)).indicator (fun u => (1 / 8) * E u) u
    + 3 / 2 * |P1 u| + 3 * |P2 u| + 2 * |P3 u|
    + 3 / 4 * (M a η * |Q1 a η u|) + 3 / 2 * (M a η * |Q2 a η u|) + M a η * |Q3 a η u| := by
  have hM : 0 ≤ M a η := (Real.exp_pos _).le
  by_cases hu : u ∈ Icc 0 (a + η)
  · rw [indicator_of_mem hu]
    obtain ⟨c1, c2, c3⟩ := cross_zero hη ha u
    have hP := abs_P_le u
    have hQ := abs_Q_le a η u
    have t1 := abs_mul3_le (le_of_eq (abs_of_pos (by have := E_pos u; positivity) : |E u / 8| = E u / 8))
      hP hQ
    have t2 : |3 * (E u / 4) * P1 u * Q a η u| ≤ 3 / 2 * |P1 u| := by
      rw [show 3 * (E u / 4) * P1 u * Q a η u = 3 / 4 * ((E u * P1 u) * Q a η u) by ring, abs_mul, abs_mul,
        abs_of_pos (by norm_num : (0 : ℝ) < 3 / 4)]
      nlinarith [E_P1_le u, abs_nonneg (E u * P1 u), abs_nonneg (Q a η u)]
    have t3 : |3 * (E u / 4) * P u * Q1 a η u| ≤ 3 / 4 * (M a η * |Q1 a η u|) := by
      rw [show 3 * (E u / 4) * P u * Q1 a η u = 3 / 4 * (P u * (E u * Q1 a η u)) by ring, abs_mul, abs_mul,
        abs_of_pos (by norm_num : (0 : ℝ) < 3 / 4)]
      have := E_Q_le hη (Q1 a η u) (Q1_or hη)
      nlinarith [abs_nonneg (E u * Q1 a η u), abs_nonneg (P u)]
    have t4 : |3 * (E u / 2) * P2 u * Q a η u| ≤ 3 * |P2 u| := by
      rw [show 3 * (E u / 2) * P2 u * Q a η u = 3 / 2 * ((E u * P2 u) * Q a η u) by ring, abs_mul, abs_mul,
        abs_of_pos (by norm_num : (0 : ℝ) < 3 / 2)]
      nlinarith [E_P2_le u, abs_nonneg (E u * P2 u), abs_nonneg (Q a η u)]
    have t6 : |3 * (E u / 2) * P u * Q2 a η u| ≤ 3 / 2 * (M a η * |Q2 a η u|) := by
      rw [show 3 * (E u / 2) * P u * Q2 a η u = 3 / 2 * (P u * (E u * Q2 a η u)) by ring, abs_mul, abs_mul,
        abs_of_pos (by norm_num : (0 : ℝ) < 3 / 2)]
      have := E_Q_le hη (Q2 a η u) (Q2_or hη)
      nlinarith [abs_nonneg (E u * Q2 a η u), abs_nonneg (P u)]
    have t7 : |E u * P3 u * Q a η u| ≤ 2 * |P3 u| := by
      rw [abs_mul]; nlinarith [E_P3_le u, abs_nonneg (E u * P3 u), abs_nonneg (Q a η u)]
    have t10 : |E u * P u * Q3 a η u| ≤ M a η * |Q3 a η u| := by
      rw [show E u * P u * Q3 a η u = P u * (E u * Q3 a η u) by ring, abs_mul]
      have := E_Q_le hη (Q3 a η u) (Q3_or hη)
      nlinarith [abs_nonneg (E u * Q3 a η u), abs_nonneg (P u)]
    have e : F3 a η u = E u / 8 * P u * Q a η u + 3 * (E u / 4) * P1 u * Q a η u
        + 3 * (E u / 4) * P u * Q1 a η u + 3 * (E u / 2) * P2 u * Q a η u + 3 * (E u / 2) * P u * Q2 a η u
        + E u * P3 u * Q a η u + E u * P u * Q3 a η u := by
      unfold F3
      linear_combination (3 * E u) * c1 + (3 * E u) * c2 + (3 * E u) * c3
    rw [e]
    have s := fun x y : ℝ => abs_add_le x y
    linarith [s (E u / 8 * P u * Q a η u + 3 * (E u / 4) * P1 u * Q a η u
        + 3 * (E u / 4) * P u * Q1 a η u + 3 * (E u / 2) * P2 u * Q a η u + 3 * (E u / 2) * P u * Q2 a η u
        + E u * P3 u * Q a η u) (E u * P u * Q3 a η u),
      s (E u / 8 * P u * Q a η u + 3 * (E u / 4) * P1 u * Q a η u
        + 3 * (E u / 4) * P u * Q1 a η u + 3 * (E u / 2) * P2 u * Q a η u + 3 * (E u / 2) * P u * Q2 a η u)
        (E u * P3 u * Q a η u),
      s (E u / 8 * P u * Q a η u + 3 * (E u / 4) * P1 u * Q a η u
        + 3 * (E u / 4) * P u * Q1 a η u + 3 * (E u / 2) * P2 u * Q a η u) (3 * (E u / 2) * P u * Q2 a η u),
      s (E u / 8 * P u * Q a η u + 3 * (E u / 4) * P1 u * Q a η u
        + 3 * (E u / 4) * P u * Q1 a η u) (3 * (E u / 2) * P2 u * Q a η u),
      s (E u / 8 * P u * Q a η u + 3 * (E u / 4) * P1 u * Q a η u) (3 * (E u / 4) * P u * Q1 a η u),
      s (E u / 8 * P u * Q a η u) (3 * (E u / 4) * P1 u * Q a η u)]
  · rw [indicator_of_notMem hu, F3_eq_zero_of_not_mem hη hu, abs_zero, zero_add]
    have := abs_nonneg (P1 u); have := abs_nonneg (P2 u); have := abs_nonneg (P3 u)
    have := abs_nonneg (Q1 a η u); have := abs_nonneg (Q2 a η u); have := abs_nonneg (Q3 a η u)
    positivity

/-- ‖k‴‖₁ ≤ (1 + 105/(16η) + K₃/η²) M + 111/4 + 8 K₃, with `K₃ = ∫|q'''|`. -/
theorem I3_sharp : ∫ u, ‖deriv (deriv (deriv (k a η))) u‖ ≤
    (1 + 105 / 16 / η + (∫ x, |q3 x|) / η ^ 2) * M a η + (111 / 4 + 8 * ∫ x, |q3 x|) := by
  set K := ∫ x, |q3 x| with hK
  obtain ⟨g1, hg1⟩ : ∃ g : ℝ → ℝ, g = fun u => (Icc 0 (a + η)).indicator (fun u => (1 / 8) * E u) u := ⟨_, rfl⟩
  obtain ⟨g2, hg2⟩ : ∃ g : ℝ → ℝ, g = fun u => 3 / 2 * |P1 u| := ⟨_, rfl⟩
  obtain ⟨g3, hg3⟩ : ∃ g : ℝ → ℝ, g = fun u => 3 * |P2 u| := ⟨_, rfl⟩
  obtain ⟨g4, hg4⟩ : ∃ g : ℝ → ℝ, g = fun u => 2 * |P3 u| := ⟨_, rfl⟩
  obtain ⟨g5, hg5⟩ : ∃ g : ℝ → ℝ, g = fun u => 3 / 4 * (M a η * |Q1 a η u|) := ⟨_, rfl⟩
  obtain ⟨g6, hg6⟩ : ∃ g : ℝ → ℝ, g = fun u => 3 / 2 * (M a η * |Q2 a η u|) := ⟨_, rfl⟩
  obtain ⟨g7, hg7⟩ : ∃ g : ℝ → ℝ, g = fun u => M a η * |Q3 a η u| := ⟨_, rfl⟩
  have h1 : Integrable g1 := by rw [hg1]; exact integrable_indicator_E _ _
  have h2 : Integrable g2 := by rw [hg2]; exact int_P1.const_mul _
  have h3 : Integrable g3 := by rw [hg3]; exact int_P2.const_mul _
  have h4 : Integrable g4 := by rw [hg4]; exact int_P3.const_mul _
  have h5 : Integrable g5 := by rw [hg5]; exact ((int_Q1 hη).const_mul _).const_mul _
  have h6 : Integrable g6 := by rw [hg6]; exact ((int_Q2 hη).const_mul _).const_mul _
  have h7 : Integrable g7 := by rw [hg7]; exact (int_Q3 hη).const_mul _
  have i2 : Integrable fun u => g1 u + g2 u := h1.add h2
  have i3 : Integrable fun u => g1 u + g2 u + g3 u := i2.add h3
  have i4 : Integrable fun u => g1 u + g2 u + g3 u + g4 u := i3.add h4
  have i5 : Integrable fun u => g1 u + g2 u + g3 u + g4 u + g5 u := i4.add h5
  have i6 : Integrable fun u => g1 u + g2 u + g3 u + g4 u + g5 u + g6 u := i5.add h6
  have i7 : Integrable fun u => g1 u + g2 u + g3 u + g4 u + g5 u + g6 u + g7 u := i6.add h7
  have := integral_mono_of_nonneg (f := fun u => ‖deriv (deriv (deriv (k a η))) u‖)
    (g := fun u => g1 u + g2 u + g3 u + g4 u + g5 u + g6 u + g7 u)
    (Eventually.of_forall fun _ => norm_nonneg _) i7 (Eventually.of_forall fun u => by
      simp only [deriv_deriv_deriv_k, Complex.norm_real, Real.norm_eq_abs, hg1, hg2, hg3, hg4, hg5, hg6, hg7]
      exact abs_F3_le hη ha u)
  rw [integral_add i6 h7, integral_add i5 h6, integral_add i4 h5, integral_add i3 h4, integral_add i2 h3,
    integral_add h1 h2] at this
  have v1 : ∫ u, g1 u = 1 / 8 * (2 * (Real.exp ((a + η) / 2) - 1)) := by
    rw [hg1]; exact integral_indicator_E _ _ (by linarith)
  have v2 : ∫ u, g2 u = 3 / 2 := by rw [hg2, integral_const_mul, integral_abs_P1]; norm_num
  have v3 : ∫ u, g3 u = 105 / 4 := by rw [hg3, integral_const_mul, integral_abs_P2]; norm_num
  have v4 : ∫ u, g4 u = 8 * K := by rw [hg4, integral_const_mul, integral_abs_P3]; ring
  have v5 : ∫ u, g5 u = 3 / 4 * M a η := by
    rw [hg5, integral_const_mul, integral_const_mul, integral_abs_Q1 a hη]; ring
  have v6 : ∫ u, g6 u = 3 / 2 * (M a η * (35 / 8 / η)) := by
    rw [hg6, integral_const_mul, integral_const_mul, integral_abs_Q2 a hη]
  have v7 : ∫ u, g7 u = M a η * (K / η ^ 2) := by rw [hg7, integral_const_mul, integral_abs_Q3 hη]
  rw [v1, v2, v3, v4, v5, v6, v7] at this
  have h2' := two_E_le' hη (1 / 8) (a + η) (by norm_num)
  have e2 : (1 + 105 / 16 / η + K / η ^ 2) * M a η + (111 / 4 + 8 * K)
      = M a η / 4 + 3 / 2 + 105 / 4 + 8 * K + 3 / 4 * M a η
        + 3 / 2 * (M a η * (35 / 8 / η)) + M a η * (K / η ^ 2) := by ring
  rw [e2]; unfold M at *; linarith

/-- `I3_sharp` with `K₃ ≤ 30.06`: ‖k‴‖₁ ≤ (1 + 105/(16η) + 30.06/η²) M + 268.23. -/
theorem I3_sharp' : ∫ u, ‖deriv (deriv (deriv (k a η))) u‖ ≤
    (1 + 105 / 16 / η + 3006 / 100 / η ^ 2) * M a η + 26823 / 100 := by
  have h := I3_sharp hη ha
  have hK := integral_abs_q3_le
  have hM : 0 ≤ M a η := (Real.exp_pos _).le
  have hη2 : 0 < η ^ 2 := pow_pos hη 2
  have : (∫ x, |q3 x|) / η ^ 2 ≤ 3006 / 100 / η ^ 2 := div_le_div_of_nonneg_right hK hη2.le
  nlinarith

end LeanClassics.VonKochSSharp
