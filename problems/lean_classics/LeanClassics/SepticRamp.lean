/-
# A C³ ramp with exact L¹ norms: the septic smoothstep

θ-sharpening project, rung S1a.

`ThetaBudgetQ.thetaDusart_Q` (|θ(x) − x| ≤ 16.2 x/log²x from e^16.12) uses the C² quintic ramp of `QuinticRamp`,
so the zeros above the verified height enter through `‖k″‖₁/γ²`. A C³ ramp allows a third integration by parts
and a `‖k‴‖₁/γ³` tail, which the float model (theta-sharpen-2026-11-16/model/sm3.out) prices at a ≈ 6.5 instead of
≈ 11. This file is the ramp. For the septic smoothstep

    q(x) = 0 (x ≤ 0),   35x⁴ − 84x⁵ + 70x⁶ − 20x⁷ (0 ≤ x ≤ 1),   1 (x ≥ 1)

the L¹ norms are exact: `∫ |q'| = 1`, `∫ |q''| = 35/8`, `∫ |q'''| = 336 √5 / 25` (≈ 30.05). The ramp is C³ on ℝ
(`contDiff_q`). It is written without cases as `q(x) = x₊⁴ A(x) + (x − 1)₊⁴ B(x)` with
`A = 35 − 84x + 70x² − 20x³`, `B = 1 + 4x + 10x² + 20x³`, and `x₊⁴` C³ (`contDiff_g4`).
-/
import Mathlib

open Real Set MeasureTheory Filter Topology

noncomputable section

namespace LeanClassics.SepticRamp

/-! ### The C³ function x₊⁴ and its derivatives -/

/-- `x₊⁴`. -/
def g4 (x : ℝ) : ℝ := max x 0 ^ 4
/-- `4 x₊³`. -/
def g3 (x : ℝ) : ℝ := 4 * max x 0 ^ 3
/-- `12 x₊²`. -/
def g2 (x : ℝ) : ℝ := 12 * max x 0 ^ 2
/-- `24 x₊`. -/
def g1 (x : ℝ) : ℝ := 24 * max x 0

lemma g1_continuous : Continuous g1 := continuous_const.mul (continuous_id.max continuous_const)

/-- A function that is `0` on `Iic 0` and agrees with `g` on `Ici 0`, with `g 0 = 0` and `g' 0 = 0`, has
derivative `0` at `0`; elsewhere it is locally `0` or locally `g`. (Copy of `QuinticRamp.hasDerivAt_pos_part`.) -/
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

lemma hasDerivAt_g4 (x : ℝ) : HasDerivAt g4 (g3 x) x :=
  hasDerivAt_pos_part (g := fun x => x ^ 4) (g' := fun x => 4 * x ^ 3)
    (fun x => by simp only [g4, max_pow_eq 4 (by norm_num)])
    (fun x => by simpa using hasDerivAt_pow 4 x)
    (fun x => by simp only [g3, max_pow_eq 3 (by norm_num)]; split_ifs <;> simp)
    (by norm_num) (by norm_num) x

lemma hasDerivAt_g3 (x : ℝ) : HasDerivAt g3 (g2 x) x :=
  hasDerivAt_pos_part (g := fun x : ℝ => 4 * x ^ 3) (g' := fun x : ℝ => 12 * x ^ 2)
    (fun x => by simp only [g3, max_pow_eq 3 (by norm_num)]; split_ifs <;> simp)
    (fun x : ℝ => by
      have := (hasDerivAt_pow 3 x).const_mul (4 : ℝ)
      convert this using 1; push_cast; ring)
    (fun x => by simp only [g2, max_pow_eq 2 (by norm_num)]; split_ifs <;> simp)
    (by norm_num) (by norm_num) x

lemma hasDerivAt_g2 (x : ℝ) : HasDerivAt g2 (g1 x) x :=
  hasDerivAt_pos_part (g := fun x : ℝ => 12 * x ^ 2) (g' := fun x : ℝ => 24 * x)
    (fun x => by simp only [g2, max_pow_eq 2 (by norm_num)]; split_ifs <;> simp)
    (fun x : ℝ => by
      have := (hasDerivAt_pow 2 x).const_mul (12 : ℝ)
      convert this using 1; push_cast; ring)
    (fun x => by
      simp only [g1]; split_ifs with h
      · rw [max_eq_left h]
      · rw [max_eq_right (not_le.mp h).le, mul_zero])
    (by norm_num) (by norm_num) x

lemma deriv_g4 : deriv g4 = g3 := funext fun x => (hasDerivAt_g4 x).deriv
lemma deriv_g3 : deriv g3 = g2 := funext fun x => (hasDerivAt_g3 x).deriv
lemma deriv_g2 : deriv g2 = g1 := funext fun x => (hasDerivAt_g2 x).deriv

lemma contDiff_g2 : ContDiff ℝ 1 g2 :=
  contDiff_one_iff_deriv.mpr ⟨fun x => (hasDerivAt_g2 x).differentiableAt, by
    rw [deriv_g2]; exact g1_continuous⟩

lemma contDiff_g3 : ContDiff ℝ 2 g3 := by
  rw [show (2 : WithTop ℕ∞) = 1 + 1 from rfl, contDiff_succ_iff_deriv]
  exact ⟨fun x => (hasDerivAt_g3 x).differentiableAt, by simp, by rw [deriv_g3]; exact contDiff_g2⟩

lemma contDiff_g4 : ContDiff ℝ 3 g4 := by
  rw [show (3 : WithTop ℕ∞) = 2 + 1 from rfl, contDiff_succ_iff_deriv]
  exact ⟨fun x => (hasDerivAt_g4 x).differentiableAt, by simp, by rw [deriv_g4]; exact contDiff_g3⟩

lemma g4_of_nonpos {x : ℝ} (hx : x ≤ 0) : g4 x = 0 := by simp [g4, max_eq_right hx]
lemma g4_of_nonneg {x : ℝ} (hx : 0 ≤ x) : g4 x = x ^ 4 := by simp [g4, max_eq_left hx]
lemma g3_of_nonpos {x : ℝ} (hx : x ≤ 0) : g3 x = 0 := by simp [g3, max_eq_right hx]
lemma g3_of_nonneg {x : ℝ} (hx : 0 ≤ x) : g3 x = 4 * x ^ 3 := by simp [g3, max_eq_left hx]
lemma g2_of_nonpos {x : ℝ} (hx : x ≤ 0) : g2 x = 0 := by simp [g2, max_eq_right hx]
lemma g2_of_nonneg {x : ℝ} (hx : 0 ≤ x) : g2 x = 12 * x ^ 2 := by simp [g2, max_eq_left hx]
lemma g1_of_nonpos {x : ℝ} (hx : x ≤ 0) : g1 x = 0 := by simp [g1, max_eq_right hx]
lemma g1_of_nonneg {x : ℝ} (hx : 0 ≤ x) : g1 x = 24 * x := by simp [g1, max_eq_left hx]

/-! ### The ramp and its first three derivatives -/

/-- `A(x) = 35 − 84x + 70x² − 20x³` and its derivatives. -/
def A0 (x : ℝ) : ℝ := 35 - 84 * x + 70 * x ^ 2 - 20 * x ^ 3
def A1 (x : ℝ) : ℝ := -84 + 140 * x - 60 * x ^ 2
def A2 (x : ℝ) : ℝ := 140 - 120 * x
/-- `B(x) = 1 + 4x + 10x² + 20x³` and its derivatives. -/
def B0 (x : ℝ) : ℝ := 1 + 4 * x + 10 * x ^ 2 + 20 * x ^ 3
def B1 (x : ℝ) : ℝ := 4 + 20 * x + 60 * x ^ 2
def B2 (x : ℝ) : ℝ := 20 + 120 * x

/-- The septic smoothstep, without cases. -/
def q (x : ℝ) : ℝ := g4 x * A0 x + g4 (x - 1) * B0 x
/-- `q'`. -/
def q1 (x : ℝ) : ℝ := g3 x * A0 x + g4 x * A1 x + (g3 (x - 1) * B0 x + g4 (x - 1) * B1 x)
/-- `q''`. -/
def q2 (x : ℝ) : ℝ := g2 x * A0 x + 2 * g3 x * A1 x + g4 x * A2 x
  + (g2 (x - 1) * B0 x + 2 * g3 (x - 1) * B1 x + g4 (x - 1) * B2 x)
/-- `q'''`. -/
def q3 (x : ℝ) : ℝ := g1 x * A0 x + 3 * g2 x * A1 x + 3 * g3 x * A2 x + g4 x * (-120)
  + (g1 (x - 1) * B0 x + 3 * g2 (x - 1) * B1 x + 3 * g3 (x - 1) * B2 x + g4 (x - 1) * 120)

lemma hasDerivAt_A0 (x : ℝ) : HasDerivAt A0 (A1 x) x := by
  unfold A0 A1
  have := ((((hasDerivAt_const x (35 : ℝ)).sub ((hasDerivAt_id x).const_mul 84)).add
    ((hasDerivAt_pow 2 x).const_mul 70)).sub ((hasDerivAt_pow 3 x).const_mul 20))
  convert this using 1
  · funext y; simp only [Pi.add_apply, Pi.sub_apply, id]; try ring
  · first | (norm_num; done) | (norm_num; ring)
lemma hasDerivAt_A1 (x : ℝ) : HasDerivAt A1 (A2 x) x := by
  unfold A1 A2
  have := (((hasDerivAt_const x (-84 : ℝ)).add ((hasDerivAt_id x).const_mul 140)).sub
    ((hasDerivAt_pow 2 x).const_mul 60))
  convert this using 1
  · funext y; simp only [Pi.add_apply, Pi.sub_apply, id]; try ring
  · first | (norm_num; done) | (norm_num; ring)
lemma hasDerivAt_A2 (x : ℝ) : HasDerivAt A2 (-120) x := by
  unfold A2
  have := (hasDerivAt_const x (140 : ℝ)).sub ((hasDerivAt_id x).const_mul 120)
  convert this using 1
  · funext y; simp only [Pi.add_apply, Pi.sub_apply, id]; try ring
  · first | (norm_num; done) | (norm_num; ring)
lemma hasDerivAt_B0 (x : ℝ) : HasDerivAt B0 (B1 x) x := by
  unfold B0 B1
  have := ((((hasDerivAt_const x (1 : ℝ)).add ((hasDerivAt_id x).const_mul 4)).add
    ((hasDerivAt_pow 2 x).const_mul 10)).add ((hasDerivAt_pow 3 x).const_mul 20))
  convert this using 1
  · funext y; simp only [Pi.add_apply, Pi.sub_apply, id]; try ring
  · first | (norm_num; done) | (norm_num; ring)
lemma hasDerivAt_B1 (x : ℝ) : HasDerivAt B1 (B2 x) x := by
  unfold B1 B2
  have := (((hasDerivAt_const x (4 : ℝ)).add ((hasDerivAt_id x).const_mul 20)).add
    ((hasDerivAt_pow 2 x).const_mul 60))
  convert this using 1
  · funext y; simp only [Pi.add_apply, Pi.sub_apply, id]; try ring
  · first | (norm_num; done) | (norm_num; ring)
lemma hasDerivAt_B2 (x : ℝ) : HasDerivAt B2 120 x := by
  unfold B2
  have := (hasDerivAt_const x (20 : ℝ)).add ((hasDerivAt_id x).const_mul 120)
  convert this using 1
  · funext y; simp only [Pi.add_apply, Pi.sub_apply, id]; try ring
  · first | (norm_num; done) | (norm_num; ring)

lemma hasDerivAt_shift {f f' : ℝ → ℝ} (hf : ∀ y, HasDerivAt f (f' y) y) (x : ℝ) :
    HasDerivAt (fun x => f (x - 1)) (f' (x - 1)) x := by
  have h2 : HasDerivAt (fun x : ℝ => x - 1) 1 x := (hasDerivAt_id x).sub_const 1
  have := (hf (x - 1)).comp x h2
  rw [mul_one] at this
  exact this

lemma hasDerivAt_q (x : ℝ) : HasDerivAt q (q1 x) x := by
  have A := (hasDerivAt_g4 x).mul (hasDerivAt_A0 x)
  have B := (hasDerivAt_shift hasDerivAt_g4 x).mul (hasDerivAt_B0 x)
  exact A.add B

lemma hasDerivAt_q1 (x : ℝ) : HasDerivAt q1 (q2 x) x := by
  have A := ((hasDerivAt_g3 x).mul (hasDerivAt_A0 x)).add ((hasDerivAt_g4 x).mul (hasDerivAt_A1 x))
  have B := ((hasDerivAt_shift hasDerivAt_g3 x).mul (hasDerivAt_B0 x)).add
    ((hasDerivAt_shift hasDerivAt_g4 x).mul (hasDerivAt_B1 x))
  convert A.add B using 1
  · funext y; simp only [q1, Pi.add_apply, Pi.mul_apply]
  · simp only [q2]; ring

lemma hasDerivAt_q2 (x : ℝ) : HasDerivAt q2 (q3 x) x := by
  have A := (((hasDerivAt_g2 x).mul (hasDerivAt_A0 x)).add
    (((hasDerivAt_g3 x).mul (hasDerivAt_A1 x)).const_mul 2)).add ((hasDerivAt_g4 x).mul (hasDerivAt_A2 x))
  have B := (((hasDerivAt_shift hasDerivAt_g2 x).mul (hasDerivAt_B0 x)).add
    (((hasDerivAt_shift hasDerivAt_g3 x).mul (hasDerivAt_B1 x)).const_mul 2)).add
    ((hasDerivAt_shift hasDerivAt_g4 x).mul (hasDerivAt_B2 x))
  convert A.add B using 1
  · funext y; simp only [q2, Pi.add_apply, Pi.mul_apply]; ring
  · simp only [q3]; ring

lemma deriv_q : deriv q = q1 := funext fun x => (hasDerivAt_q x).deriv
lemma deriv_q1 : deriv q1 = q2 := funext fun x => (hasDerivAt_q1 x).deriv
lemma deriv_q2 : deriv q2 = q3 := funext fun x => (hasDerivAt_q2 x).deriv
lemma deriv_deriv_q : deriv (deriv q) = q2 := by rw [deriv_q, deriv_q1]
lemma deriv_deriv_deriv_q : deriv (deriv (deriv q)) = q3 := by rw [deriv_q, deriv_q1, deriv_q2]

lemma continuous_q3 : Continuous q3 := by
  unfold q3 g1 g2 g3 g4 A0 A1 A2 B0 B1 B2; fun_prop

lemma contDiff_q2 : ContDiff ℝ 1 q2 :=
  contDiff_one_iff_deriv.mpr ⟨fun x => (hasDerivAt_q2 x).differentiableAt, by rw [deriv_q2]; exact continuous_q3⟩

lemma contDiff_q1 : ContDiff ℝ 2 q1 := by
  rw [show (2 : WithTop ℕ∞) = 1 + 1 from rfl, contDiff_succ_iff_deriv]
  exact ⟨fun x => (hasDerivAt_q1 x).differentiableAt, by simp, by rw [deriv_q1]; exact contDiff_q2⟩

lemma contDiff_q : ContDiff ℝ 3 q := by
  rw [show (3 : WithTop ℕ∞) = 2 + 1 from rfl, contDiff_succ_iff_deriv]
  exact ⟨fun x => (hasDerivAt_q x).differentiableAt, by simp, by rw [deriv_q]; exact contDiff_q1⟩

lemma continuous_q1 : Continuous q1 := contDiff_q1.continuous
lemma continuous_q2 : Continuous q2 := contDiff_q2.continuous

/-! ### Values on and off [0, 1] -/

lemma q_of_nonpos {x : ℝ} (hx : x ≤ 0) : q x = 0 := by
  simp [q, g4_of_nonpos hx, g4_of_nonpos (by linarith : x - 1 ≤ 0)]

lemma q_of_mem {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) : q x = 35 * x ^ 4 - 84 * x ^ 5 + 70 * x ^ 6 - 20 * x ^ 7 := by
  simp only [q, A0, B0, g4_of_nonneg hx.1, g4_of_nonpos (by linarith [hx.2] : x - 1 ≤ 0)]; ring

lemma q_of_one_le {x : ℝ} (hx : 1 ≤ x) : q x = 1 := by
  simp only [q, A0, B0, g4_of_nonneg (by linarith : (0 : ℝ) ≤ x), g4_of_nonneg (by linarith : (0 : ℝ) ≤ x - 1)]
  ring

lemma q1_of_mem {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) : q1 x = 140 * (x * (1 - x)) ^ 3 := by
  have h1 : x - 1 ≤ 0 := by linarith [hx.2]
  simp only [q1, A0, A1, B0, B1, g3_of_nonneg hx.1, g4_of_nonneg hx.1, g3_of_nonpos h1, g4_of_nonpos h1]; ring

lemma q2_of_mem {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) : q2 x = 420 * (x * (1 - x)) ^ 2 * (1 - 2 * x) := by
  have h1 : x - 1 ≤ 0 := by linarith [hx.2]
  simp only [q2, A0, A1, A2, B0, B1, B2, g2_of_nonneg hx.1, g3_of_nonneg hx.1, g4_of_nonneg hx.1,
    g2_of_nonpos h1, g3_of_nonpos h1, g4_of_nonpos h1]; ring

lemma q3_of_mem {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    q3 x = 840 * (x * (1 - x)) * (1 - 5 * (x * (1 - x))) := by
  have h1 : x - 1 ≤ 0 := by linarith [hx.2]
  simp only [q3, A0, A1, A2, B0, B1, B2, g1_of_nonneg hx.1, g2_of_nonneg hx.1, g3_of_nonneg hx.1,
    g4_of_nonneg hx.1, g1_of_nonpos h1, g2_of_nonpos h1, g3_of_nonpos h1, g4_of_nonpos h1]; ring

/-- Off `(0, 1)` the derivatives vanish (left: all `g`s vanish; right: the two polynomial halves cancel). -/
lemma q1_of_not_mem {x : ℝ} (hx : x ∉ Ioo (0 : ℝ) 1) : q1 x = 0 := by
  rcases not_and_or.mp hx with h | h
  · have h : x ≤ 0 := not_lt.mp h
    simp only [q1, g3_of_nonpos h, g4_of_nonpos h, g3_of_nonpos (by linarith : x - 1 ≤ 0),
      g4_of_nonpos (by linarith : x - 1 ≤ 0)]; ring
  · have h : 1 ≤ x := not_lt.mp h
    simp only [q1, A0, A1, B0, B1, g3_of_nonneg (by linarith : (0 : ℝ) ≤ x), g4_of_nonneg (by linarith : (0 : ℝ) ≤ x),
      g3_of_nonneg (by linarith : (0 : ℝ) ≤ x - 1), g4_of_nonneg (by linarith : (0 : ℝ) ≤ x - 1)]; ring

lemma q2_of_not_mem {x : ℝ} (hx : x ∉ Ioo (0 : ℝ) 1) : q2 x = 0 := by
  rcases not_and_or.mp hx with h | h
  · have h : x ≤ 0 := not_lt.mp h
    simp only [q2, g2_of_nonpos h, g3_of_nonpos h, g4_of_nonpos h, g2_of_nonpos (by linarith : x - 1 ≤ 0),
      g3_of_nonpos (by linarith : x - 1 ≤ 0), g4_of_nonpos (by linarith : x - 1 ≤ 0)]; ring
  · have h : 1 ≤ x := not_lt.mp h
    simp only [q2, A0, A1, A2, B0, B1, B2, g2_of_nonneg (by linarith : (0 : ℝ) ≤ x),
      g3_of_nonneg (by linarith : (0 : ℝ) ≤ x), g4_of_nonneg (by linarith : (0 : ℝ) ≤ x),
      g2_of_nonneg (by linarith : (0 : ℝ) ≤ x - 1), g3_of_nonneg (by linarith : (0 : ℝ) ≤ x - 1),
      g4_of_nonneg (by linarith : (0 : ℝ) ≤ x - 1)]; ring

lemma q3_of_not_mem {x : ℝ} (hx : x ∉ Ioo (0 : ℝ) 1) : q3 x = 0 := by
  rcases not_and_or.mp hx with h | h
  · have h : x ≤ 0 := not_lt.mp h
    simp only [q3, g1_of_nonpos h, g2_of_nonpos h, g3_of_nonpos h, g4_of_nonpos h,
      g1_of_nonpos (by linarith : x - 1 ≤ 0), g2_of_nonpos (by linarith : x - 1 ≤ 0),
      g3_of_nonpos (by linarith : x - 1 ≤ 0), g4_of_nonpos (by linarith : x - 1 ≤ 0)]; ring
  · have h : 1 ≤ x := not_lt.mp h
    simp only [q3, A0, A1, A2, B0, B1, B2, g1_of_nonneg (by linarith : (0 : ℝ) ≤ x),
      g2_of_nonneg (by linarith : (0 : ℝ) ≤ x), g3_of_nonneg (by linarith : (0 : ℝ) ≤ x),
      g4_of_nonneg (by linarith : (0 : ℝ) ≤ x), g1_of_nonneg (by linarith : (0 : ℝ) ≤ x - 1),
      g2_of_nonneg (by linarith : (0 : ℝ) ≤ x - 1), g3_of_nonneg (by linarith : (0 : ℝ) ≤ x - 1),
      g4_of_nonneg (by linarith : (0 : ℝ) ≤ x - 1)]; ring

lemma q1_nonneg (x : ℝ) : 0 ≤ q1 x := by
  by_cases hx : x ∈ Ioo (0 : ℝ) 1
  · rw [q1_of_mem (Ioo_subset_Icc_self hx)]
    have : 0 ≤ x * (1 - x) := mul_nonneg hx.1.le (by linarith [hx.2])
    positivity
  · rw [q1_of_not_mem hx]

lemma q_nonneg (x : ℝ) : 0 ≤ q x := by
  rcases le_total x 0 with h | h
  · rw [q_of_nonpos h]
  rcases le_total x 1 with h' | h'
  · -- q is the integral of q1 ≥ 0 from 0
    have := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := x) (fun y _ => hasDerivAt_q y)
      (continuous_q1.intervalIntegrable 0 x)
    rw [q_of_nonpos le_rfl, sub_zero] at this
    rw [← this]
    exact intervalIntegral.integral_nonneg h fun y _ => q1_nonneg y
  · rw [q_of_one_le h']; norm_num

lemma q_le_one (x : ℝ) : q x ≤ 1 := by
  rcases le_total x 1 with h | h
  · rcases le_total x 0 with h0 | h0
    · rw [q_of_nonpos h0]; norm_num
    have := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := x) (b := 1) (fun y _ => hasDerivAt_q y)
      (continuous_q1.intervalIntegrable x 1)
    rw [q_of_one_le le_rfl] at this
    have h2 : 0 ≤ ∫ y in x..1, q1 y := intervalIntegral.integral_nonneg h fun y _ => q1_nonneg y
    linarith
  · rw [q_of_one_le h]

/-! ### Sup bounds -/

lemma s_bounds {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) : 0 ≤ x * (1 - x) ∧ x * (1 - x) ≤ 1 / 4 :=
  ⟨mul_nonneg hx.1 (by linarith [hx.2]), by nlinarith [sq_nonneg (x - 1 / 2)]⟩

lemma abs_q1_le (x : ℝ) : |q1 x| ≤ 35 / 16 := by
  by_cases hx : x ∈ Ioo (0 : ℝ) 1
  · rw [abs_of_nonneg (q1_nonneg x), q1_of_mem (Ioo_subset_Icc_self hx)]
    obtain ⟨h0, h1⟩ := s_bounds (Ioo_subset_Icc_self hx)
    have : (x * (1 - x)) ^ 3 ≤ (1 / 4) ^ 3 := pow_le_pow_left₀ h0 h1 3
    nlinarith
  · rw [q1_of_not_mem hx]; norm_num

/-- `|q''| ≤ 8` (true sup `336/(25√5) ≈ 7.51`): `|1 − 2x|² = 1 − 4s` with `s = x(1 − x)`, and
`(420 s²)² (1 − 4s) ≤ 64` on `[0, 1/4]`. -/
lemma abs_q2_le (x : ℝ) : |q2 x| ≤ 8 := by
  by_cases hx : x ∈ Ioo (0 : ℝ) 1
  · rw [q2_of_mem (Ioo_subset_Icc_self hx)]
    obtain ⟨h0, h1⟩ := s_bounds (Ioo_subset_Icc_self hx)
    set s := x * (1 - x) with hs
    have hy : (1 - 2 * x) ^ 2 = 1 - 4 * s := by rw [hs]; ring
    rw [← abs_of_nonneg (show (0 : ℝ) ≤ 8 by norm_num), ← sq_le_sq, mul_pow, hy]
    -- 420² s⁴ (1 − 4s) ≤ 64 for 0 ≤ s ≤ 1/4 (max at s = 1/5: 176400/625 · 1/5 = 56.448)
    nlinarith [mul_nonneg (mul_nonneg h0 h0) (mul_nonneg h0 h0), sq_nonneg (s - 1 / 5),
      mul_nonneg (mul_nonneg h0 h0) (sq_nonneg (s - 1 / 5)), mul_nonneg (sub_nonneg.mpr h1) h0,
      mul_nonneg (mul_nonneg h0 h0) (mul_nonneg h0 (sub_nonneg.mpr h1))]
  · rw [q2_of_not_mem hx]; norm_num

lemma abs_q3_le (x : ℝ) : |q3 x| ≤ 105 / 2 := by
  by_cases hx : x ∈ Ioo (0 : ℝ) 1
  · rw [q3_of_mem (Ioo_subset_Icc_self hx), abs_le]
    obtain ⟨h0, h1⟩ := s_bounds (Ioo_subset_Icc_self hx)
    constructor <;> nlinarith [sq_nonneg (x * (1 - x) - 1 / 10)]
  · rw [q3_of_not_mem hx]; norm_num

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

/-- `∫ |q''| = 35/8`: `q''` is `≥ 0` on `[0, 1/2]` and `≤ 0` on `[1/2, 1]`, so the integral is `2 q'(1/2)`. -/
theorem integral_abs_q2 : ∫ x, |q2 x| = 35 / 8 := by
  rw [integral_abs_eq_interval fun x hx => q2_of_not_mem hx]
  have hi : ∀ a b : ℝ, IntervalIntegrable (fun x => |q2 x|) volume a b := fun a b =>
    (continuous_q2.abs).intervalIntegrable a b
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 (1 / 2)) (hi (1 / 2) 1)]
  have e1 : ∫ x in (0 : ℝ)..1 / 2, |q2 x| = ∫ x in (0 : ℝ)..1 / 2, q2 x := by
    refine intervalIntegral.integral_congr fun x hx => abs_of_nonneg ?_
    rw [uIcc_of_le (by norm_num)] at hx
    rw [q2_of_mem ⟨hx.1, by linarith [hx.2]⟩]
    have := (s_bounds ⟨hx.1, by linarith [hx.2]⟩).1
    have : 0 ≤ 1 - 2 * x := by linarith [hx.2]
    positivity
  have e2 : ∫ x in (1 / 2 : ℝ)..1, |q2 x| = ∫ x in (1 / 2 : ℝ)..1, -q2 x := by
    refine intervalIntegral.integral_congr fun x hx => abs_of_nonpos ?_
    rw [uIcc_of_le (by norm_num)] at hx
    rw [q2_of_mem ⟨by linarith [hx.1], hx.2⟩]
    have : 0 ≤ 420 * (x * (1 - x)) ^ 2 := by positivity
    nlinarith [hx.1]
  rw [e1, e2, intervalIntegral.integral_neg,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hasDerivAt_q1 x)
      (continuous_q2.intervalIntegrable _ _),
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hasDerivAt_q1 x)
      (continuous_q2.intervalIntegrable _ _),
    q1_of_mem ⟨by norm_num, by norm_num⟩, q1_of_mem ⟨le_rfl, zero_le_one⟩,
    q1_of_mem ⟨zero_le_one, le_rfl⟩]
  norm_num

/-- The two interior roots of `q'''`: `x∓ = (5 ∓ √5)/10`, where `x(1 − x) = 1/5`. -/
def xm : ℝ := (5 - √5) / 10
def xp : ℝ := (5 + √5) / 10

lemma sqrt5_sq : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
lemma sqrt5_bounds : 2 < √5 ∧ √5 < 3 := by
  constructor
  · rw [show (2 : ℝ) = √4 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  · rw [show (3 : ℝ) = √9 by rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

lemma xm_mem : xm ∈ Icc (0 : ℝ) 1 := by
  obtain ⟨h1, h2⟩ := sqrt5_bounds; constructor <;> simp only [xm] <;> linarith
lemma xp_mem : xp ∈ Icc (0 : ℝ) 1 := by
  obtain ⟨h1, h2⟩ := sqrt5_bounds; constructor <;> simp only [xp] <;> linarith

/-- `1 − 5x(1 − x) = 5 (x − x₋)(x − x₊)`. -/
lemma factor (x : ℝ) : 1 - 5 * (x * (1 - x)) = 5 * ((x - xm) * (x - xp)) := by
  simp only [xm, xp]; nlinarith [sqrt5_sq]

lemma q2_xm : q2 xm = 84 * √5 / 25 := by
  rw [q2_of_mem xm_mem]
  have hs : xm * (1 - xm) = 1 / 5 := by simp only [xm]; nlinarith [sqrt5_sq]
  rw [hs]; simp only [xm]; ring

lemma q2_xp : q2 xp = -(84 * √5 / 25) := by
  rw [q2_of_mem xp_mem]
  have hs : xp * (1 - xp) = 1 / 5 := by simp only [xp]; nlinarith [sqrt5_sq]
  rw [hs]; simp only [xp]; ring

/-- `∫ |q'''| = 336 √5 / 25`: `q''' ≥ 0` on `[0, x₋]` and `[x₊, 1]`, `≤ 0` on `[x₋, x₊]`, so the integral is
`2 q''(x₋) − 2 q''(x₊) = 4 q''(x₋)`. -/
theorem integral_abs_q3 : ∫ x, |q3 x| = 336 * √5 / 25 := by
  rw [integral_abs_eq_interval fun x hx => q3_of_not_mem hx]
  obtain ⟨hm0, hm1⟩ := xm_mem
  obtain ⟨hp0, hp1⟩ := xp_mem
  have hmp : xm ≤ xp := by simp only [xm, xp]; linarith [sqrt5_bounds.1]
  have hi : ∀ a b : ℝ, IntervalIntegrable (fun x => |q3 x|) volume a b := fun a b =>
    (continuous_q3.abs).intervalIntegrable a b
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 xm) (hi xm 1),
    ← intervalIntegral.integral_add_adjacent_intervals (hi xm xp) (hi xp 1)]
  have hq3 : ∀ x ∈ Icc (0 : ℝ) 1, q3 x = 840 * (x * (1 - x)) * (5 * ((x - xm) * (x - xp))) := by
    intro x hx; rw [q3_of_mem hx, factor]
  have e1 : ∫ x in (0 : ℝ)..xm, |q3 x| = ∫ x in (0 : ℝ)..xm, q3 x := by
    refine intervalIntegral.integral_congr fun x hx => abs_of_nonneg ?_
    rw [uIcc_of_le hm0] at hx
    have hx01 : x ∈ Icc (0 : ℝ) 1 := ⟨hx.1, by linarith [hx.2]⟩
    rw [hq3 x hx01]
    have := (s_bounds hx01).1
    have : 0 ≤ (x - xm) * (x - xp) := mul_nonneg_of_nonpos_of_nonpos (by linarith [hx.2]) (by linarith [hx.2])
    positivity
  have e2 : ∫ x in xm..xp, |q3 x| = ∫ x in xm..xp, -q3 x := by
    refine intervalIntegral.integral_congr fun x hx => abs_of_nonpos ?_
    rw [uIcc_of_le hmp] at hx
    have hx01 : x ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hx.1], by linarith [hx.2]⟩
    rw [hq3 x hx01]
    have := (s_bounds hx01).1
    have : (x - xm) * (x - xp) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith [hx.1]) (by linarith [hx.2])
    have : 0 ≤ 840 * (x * (1 - x)) := by positivity
    nlinarith
  have e3 : ∫ x in xp..1, |q3 x| = ∫ x in xp..1, q3 x := by
    refine intervalIntegral.integral_congr fun x hx => abs_of_nonneg ?_
    rw [uIcc_of_le hp1] at hx
    have hx01 : x ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hx.1], hx.2⟩
    rw [hq3 x hx01]
    have := (s_bounds hx01).1
    have : 0 ≤ (x - xm) * (x - xp) := mul_nonneg (by linarith [hx.1]) (by linarith [hx.1])
    positivity
  have ftc : ∀ a b : ℝ, ∫ x in a..b, q3 x = q2 b - q2 a := fun a b =>
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hasDerivAt_q2 x) (continuous_q3.intervalIntegrable _ _)
  rw [e1, e2, e3, intervalIntegral.integral_neg, ftc, ftc, ftc, q2_xm, q2_xp,
    q2_of_mem ⟨le_rfl, zero_le_one⟩, q2_of_mem ⟨zero_le_one, le_rfl⟩]
  ring

/-- `∫ |q'''| ≤ 30.06` (`336 √5 / 25 ≈ 30.0528`). -/
lemma integral_abs_q3_le : ∫ x, |q3 x| ≤ 3006 / 100 := by
  rw [integral_abs_q3]
  have h : √5 ≤ 22361 / 10000 := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  linarith

end LeanClassics.SepticRamp
