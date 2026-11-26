/-
Explicit M(x), rung 3 (part 1): an explicit bound |G(σ + it)| = |ζ(σ + it)|⁻¹ ≤ C_G (1 + |t|)^η on
b + 2δ ≤ σ ≤ 2, replacing the compactness constant of `MertensB.G_bound_b`.

* Low height |t| ≤ 6 (`inv_zeta1_low`): Borel–Carathéodory for log ζ₁, ζ₁(s) = (s − 1)ζ(s), on the disc about
  2 + it. ζ₁ is entire and has no zero right of b, |ζ₁(2 + it)| ≥ 1/3 and |ζ₁| ≤ 300 on the disc
  (`norm_zeta1_le_box`, Euler–Maclaurin N = 1), so |ζ₁(2 − r + it)|⁻¹ ≤ 3 exp(6 log 900/δ). No three circles:
  the point 2 − r + it lies inside the Borel–Carathéodory circle.
* Height |t| ≥ 6: `MertensExplicitK.inv_bound_explicit` and Young's inequality a y^θ ≤ η y + (a η^{−θ})^{1/(1−θ)}
  with y = log(30|t|), which removes the cutoff T of `MertensB.inv_zeta_strip_b`.
-/
import LeanClassics.MertensExplicitK

open Complex Real Set Filter Topology
open LeanClassics.RHLindelof LeanClassics.MertensB LeanClassics.MertensRH LeanClassics.SBMGen
open LeanClassics.MertensExplicitK

noncomputable section

namespace LeanClassics.MertensExplicitG

/-- |ζ₁(s)| = |(s − 1)ζ(s)| ≤ 300 on 1/2 ≤ Re s ≤ 4, |Im s| ≤ 8 (Euler–Maclaurin, N = 1). -/
lemma norm_zeta1_le_box {s : ℂ} (h0 : 1 / 2 ≤ s.re) (h1 : s.re ≤ 4) (ht : |s.im| ≤ 8) :
    ‖riemannZeta₁ s‖ ≤ 300 := by
  rcases eq_or_ne s 1 with rfl | hs1
  · rw [riemannZeta₁_one, norm_one]; norm_num
  have hσ0 : 0 < s.re := by linarith
  have hs0 : s ≠ 0 := by intro h; rw [h] at h0; simp at h0; linarith
  rw [show riemannZeta₁ s = Lindelof.F s from rfl, Lindelof.F_eq hs1,
    ← Zeta0EqZeta (N := 1) one_pos hσ0 hs1, riemannZeta0_apply]
  have hD := ZetaBnd_aux1b 1 le_rfl (σ := s.re) (t := s.im) hσ0
  have hsre : ((s.re : ℝ) : ℂ) + ((s.im : ℝ) : ℂ) * I = s := Complex.re_add_im s
  rw [hsre] at hD
  simp only [div_cpow_eq_cpow_neg, Nat.cast_one, Real.one_rpow] at hD
  set Iz := ∫ x in Ioi ((1 : ℕ) : ℝ), (⌊x⌋ + 1 / 2 - x) * (x : ℂ) ^ (-(s + 1)) with hIz
  have hI : ‖Iz‖ ≤ 2 := by
    rw [hIz]; simp only [Nat.cast_one]
    refine hD.trans ?_
    rw [div_le_iff₀ hσ0]; linarith
  have hA : ∑ n ∈ Finset.range (1 + 1), 1 / (n : ℂ) ^ s = 1 := by
    simp [Finset.sum_range_succ, Complex.zero_cpow hs0]
  have h1s : (1 : ℂ) - s ≠ 0 := sub_ne_zero.mpr (Ne.symm hs1)
  have hsm1 : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
  have e : (s - 1) * (∑ n ∈ Finset.range (1 + 1), 1 / (n : ℂ) ^ s +
      (-((1 : ℕ) : ℂ) ^ (1 - s) / (1 - s) + -((1 : ℕ) : ℂ) ^ (-s) / 2 + s * Iz)) =
      (s - 1) / 2 + 1 + (s - 1) * s * Iz := by
    rw [hA, Nat.cast_one, Complex.one_cpow, Complex.one_cpow]
    field_simp
    ring
  rw [e]
  have hn1 : ‖s - 1‖ ≤ 11 := by
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, sub_zero]
    have : |s.re - 1| ≤ 3 := abs_le.mpr ⟨by linarith, by linarith⟩
    linarith
  have hn : ‖s‖ ≤ 12 := by
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    have : |s.re| ≤ 4 := abs_le.mpr ⟨by linarith, by linarith⟩
    linarith
  calc ‖(s - 1) / 2 + 1 + (s - 1) * s * Iz‖
      ≤ ‖s - 1‖ / 2 + 1 + ‖s - 1‖ * ‖s‖ * ‖Iz‖ := by
        refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans ?_) ?_)
        · rw [norm_div, Complex.norm_two, norm_one]
        · rw [norm_mul, norm_mul]
    _ ≤ 11 / 2 + 1 + 11 * 12 * 2 := by
        gcongr
    _ ≤ 300 := by norm_num

/-- **Low height.** Given no zeros right of b, for |t| ≤ 6 and 0 ≤ r ≤ 2 − b − 2δ:
|ζ₁(2 − r + it)|⁻¹ ≤ 3 exp(6 log 900 / δ). -/
theorem inv_zeta1_low (hH : ZeroFreeRight b) (hb₀ : 1 / 2 ≤ b) (hb₁ : b < 1) {δ : ℝ} (hδ0 : 0 < δ)
    (hδ : δ ≤ (1 - b) / 4) {t : ℝ} (ht : |t| ≤ 6) {r : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ (2 - b) - 2 * δ) :
    ‖riemannZeta₁ (((2 - r : ℝ) : ℂ) + t * I)‖⁻¹ ≤ 3 * Real.exp (6 * Real.log 900 / δ) := by
  set c : ℂ := 2 + t * I with hc
  set B : ℂ → ℂ := fun z => riemannZeta₁ (c + z) with hB
  set R : ℝ := (2 - b) - δ / 4 with hR
  have hre : ∀ z : ℂ, (c + z).re = 2 + z.re := fun z => by simp [hc]
  have him : ∀ z : ℂ, (c + z).im = t + z.im := fun z => by simp [hc]
  have hzre : ∀ z : ℂ, -‖z‖ ≤ z.re := fun z => by
    linarith [neg_abs_le z.re, Complex.abs_re_le_norm z]
  have hzre' : ∀ z : ℂ, z.re ≤ ‖z‖ := fun z => (le_abs_self _).trans (Complex.abs_re_le_norm z)
  have hzim : ∀ z : ℂ, |z.im| ≤ ‖z‖ := Complex.abs_im_le_norm
  have hBan : AnalyticOnNhd ℂ B (Metric.closedBall 0 R) := by
    intro z _
    exact (differentiable_riemannZeta₁.comp ((differentiable_const c).add differentiable_id)).analyticAt z
  have hBne : ∀ z ∈ Metric.closedBall (0 : ℂ) R, B z ≠ 0 := by
    intro z hz
    have hzR : ‖z‖ ≤ R := mem_closedBall_zero_iff.mp hz
    refine zeta₁_ne_zero_b hH hb₀ hb₁ ?_
    rw [hre]; linarith [hzre z]
  obtain ⟨J, hJan, hJ0, -, hJre⟩ := LogOfAnalyticFunction (r := 1 / 4) (by norm_num) (by linarith) hBan hBne
  have hJd : DifferentiableOn ℂ J (Metric.ball 0 R) := hJan.differentiableOn
  have hB0lo : 1 / 3 ≤ ‖B 0‖ := by
    have hc1 : c ≠ 1 := by
      intro h; have := congrArg Complex.re h; simp [hc] at this
    have hB0 : B 0 = (c - 1) * riemannZeta c := by
      simp only [hB, add_zero]
      exact Lindelof.F_eq hc1
    rw [hB0, norm_mul]
    have h1 : 1 ≤ ‖c - 1‖ := by
      have := Complex.abs_re_le_norm (c - 1)
      have e : (c - 1).re = 1 := by simp [hc]; norm_num
      rw [e] at this; simpa using this
    have h2 : 1 / 3 ≤ ‖riemannZeta c‖ := norm_zeta_ge (by simp [hc])
    nlinarith [norm_nonneg (riemannZeta c)]
  have hReJ : ∀ z ∈ Metric.ball (0 : ℂ) R, ∀ U : ℝ, 0 < U → ‖B z‖ ≤ U →
      (J z).re ≤ Real.log (3 * U) := by
    intro z hz U hU hBz
    rw [← hJre z hz]
    have hBz0 : 0 < ‖B z‖ := norm_pos_iff.mpr (hBne z (Metric.ball_subset_closedBall hz))
    have hB00 : 0 < ‖B 0‖ := by linarith
    rw [← Real.log_div hBz0.ne' hB00.ne']
    apply Real.log_le_log (div_pos hBz0 hB00)
    rw [div_le_iff₀ hB00]
    nlinarith [mul_le_mul_of_nonneg_left hB0lo (by linarith : (0 : ℝ) ≤ 3 * U)]
  set M₃ : ℝ := Real.log 900 with hM₃
  have hM₃pos : 0 < M₃ := Real.log_pos (by norm_num)
  have hmaps₃ : ∀ w ∈ Metric.ball (0 : ℂ) ((2 - b) - δ / 2), (J w).re ≤ M₃ := by
    intro w hw
    have hw' : ‖w‖ < (2 - b) - δ / 2 := mem_ball_zero_iff.mp hw
    rw [hM₃, show (900 : ℝ) = 3 * 300 by norm_num]
    refine hReJ w (Metric.ball_subset_ball (by linarith) hw) _ (by norm_num) ?_
    have hi := abs_le.mp ((hzim w).trans hw'.le)
    have ht' := abs_le.mp ht
    refine norm_zeta1_le_box (by rw [hre]; linarith [hzre w]) (by rw [hre]; linarith [hzre' w]) ?_
    rw [him]; exact abs_le.mpr ⟨by linarith, by linarith⟩
  have houter : ∀ z : ℂ, ‖z‖ ≤ (2 - b) - δ → ‖J z‖ ≤ 6 * M₃ / δ := by
    intro z hz
    have := bc_bound (J := J) hM₃pos (hJd.mono (Metric.ball_subset_ball (by linarith))) hmaps₃
      hJ0 (by linarith) (by linarith) hz
    refine this.trans ?_
    rw [div_le_div_iff₀ (by linarith) hδ0]
    nlinarith [mul_pos hM₃pos (mul_pos hδ0 hδ0)]
  set z₂ : ℂ := -((r : ℝ) : ℂ) with hz₂
  have hr2 : ‖z₂‖ = r := by
    rw [hz₂, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr0]
  have hJz : ‖J z₂‖ ≤ 6 * M₃ / δ := houter z₂ (by rw [hr2]; linarith)
  have hcz : c + z₂ = ((2 - r : ℝ) : ℂ) + t * I := by
    rw [hc, hz₂]; push_cast; ring
  have hz2b : z₂ ∈ Metric.ball (0 : ℂ) R := mem_ball_zero_iff.mpr (by rw [hr2]; linarith)
  have hBz2 : 0 < ‖B z₂‖ := norm_pos_iff.mpr (hBne z₂ (Metric.ball_subset_closedBall hz2b))
  have hlog' : -‖J z₂‖ - Real.log 3 ≤ Real.log ‖B z₂‖ := by
    have h1 := hJre z₂ hz2b
    have h2 : -‖J z₂‖ ≤ (J z₂).re := by
      linarith [Complex.abs_re_le_norm (J z₂), neg_abs_le (J z₂).re]
    have h3 : Real.log (1 / 3) ≤ Real.log ‖B 0‖ := Real.log_le_log (by norm_num) hB0lo
    have h4 : Real.log (1 / 3) = -Real.log 3 := by rw [one_div, Real.log_inv]
    linarith
  have hfin' : ‖B z₂‖⁻¹ ≤ 3 * Real.exp ‖J z₂‖ := by
    calc ‖B z₂‖⁻¹ = Real.exp (-Real.log ‖B z₂‖) := by rw [Real.exp_neg, Real.exp_log hBz2]
      _ ≤ Real.exp (‖J z₂‖ + Real.log 3) := Real.exp_le_exp.mpr (by linarith)
      _ = 3 * Real.exp ‖J z₂‖ := by rw [Real.exp_add, Real.exp_log (by norm_num)]; ring
  have hBz2' : B z₂ = riemannZeta₁ (((2 - r : ℝ) : ℂ) + t * I) := by
    simp only [hB, hcz]
  rw [← hBz2']
  exact hfin'.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hJz) (by norm_num))

/-- Low height, for G = (s − 1)/ζ₁: |G(σ + it)| ≤ 21 exp(6 log 900/δ) for |t| ≤ 6, b + 2δ ≤ σ ≤ 2. -/
theorem G_low (hH : ZeroFreeRight b) (hb₀ : 1 / 2 ≤ b) (hb₁ : b < 1) {δ : ℝ} (hδ0 : 0 < δ)
    (hδ : δ ≤ (1 - b) / 4) {σ t : ℝ} (ht : |t| ≤ 6) (hσ0 : b + 2 * δ ≤ σ) (hσ1 : σ ≤ 2) :
    ‖G (σ + t * I)‖ ≤ 21 * Real.exp (6 * Real.log 900 / δ) := by
  have h := inv_zeta1_low hH hb₀ hb₁ hδ0 hδ ht (r := 2 - σ) (by linarith) (by linarith)
  rw [show ((2 - (2 - σ) : ℝ)) = σ by ring] at h
  unfold G
  rw [norm_div, div_eq_mul_inv]
  have hn : ‖(σ : ℂ) + t * I - 1‖ ≤ 7 := by
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
      Complex.ofReal_im, Complex.I_im, Complex.one_re, Complex.sub_im, Complex.add_im, Complex.mul_im,
      Complex.one_im]
    have : |σ + (t * 0 - 0 * 1) - 1| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
    have e : |0 + (t * 1 + 0 * 0) - 0| = |t| := by ring_nf
    linarith
  calc ‖(σ : ℂ) + t * I - 1‖ * ‖riemannZeta₁ (σ + t * I)‖⁻¹
      ≤ 7 * (3 * Real.exp (6 * Real.log 900 / δ)) :=
        mul_le_mul hn h (by positivity) (by norm_num)
    _ = 21 * Real.exp (6 * Real.log 900 / δ) := by ring

/-! ### Height |t| ≥ 6 and the explicit G bound -/

/-- Young's inequality in the form a y^θ ≤ η y + (a η^{−θ})^{1/(1−θ)}. -/
lemma young_aux {a y θ η : ℝ} (ha : 0 ≤ a) (hy : 0 ≤ y) (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) (hη : 0 < η) :
    a * y ^ θ ≤ η * y + (a * η ^ (-θ)) ^ (1 / (1 - θ)) := by
  set p₁ : ℝ := (a * η ^ (-θ)) ^ (1 / (1 - θ)) with hp₁
  have hx0 : 0 ≤ a * η ^ (-θ) := by positivity
  have hp₁0 : 0 ≤ p₁ := by positivity
  have h1 : p₁ ^ (1 - θ) = a * η ^ (-θ) := by
    rw [hp₁, ← Real.rpow_mul hx0, div_mul_cancel₀ (1 : ℝ) (by linarith : (1 - θ) ≠ 0), Real.rpow_one]
  have h2 : (η * y) ^ θ = η ^ θ * y ^ θ := Real.mul_rpow hη.le hy
  have hg := Real.geom_mean_le_arith_mean2_weighted (w₁ := 1 - θ) (w₂ := θ) (p₁ := p₁) (p₂ := η * y)
    (by linarith) hθ0 hp₁0 (by positivity) (by ring)
  rw [h1, h2] at hg
  have e : a * η ^ (-θ) * (η ^ θ * y ^ θ) = a * y ^ θ := by
    rw [Real.rpow_neg hη.le]
    have : η ^ θ ≠ 0 := (Real.rpow_pos_of_pos hη θ).ne'
    field_simp
  rw [e] at hg
  have h3 : θ * (η * y) ≤ η * y := by
    nlinarith [mul_nonneg (sub_nonneg.2 hθ1.le) (mul_nonneg hη.le hy)]
  have h4 : (1 - θ) * p₁ ≤ p₁ := by nlinarith [mul_nonneg hθ0 hp₁0]
  linarith

/-- The constant `log(45/2)` of rung 2. -/
def L45 : ℝ := Real.log (45 / 2)

lemma L45_pos : 0 < L45 := Real.log_pos (by norm_num)

/-- The Young remainder: P = (a η^{−θ})^{1/(1−θ)}, a = (4 log(45/2))^{1−θ} (6/δ)^θ, θ = thetaB b δ. -/
def Pyoung (b δ η : ℝ) : ℝ :=
  ((4 * L45) ^ (1 - thetaB b δ) * (6 / δ) ^ (thetaB b δ) * η ^ (-thetaB b δ)) ^ (1 / (1 - thetaB b δ))

/-- **The named constant of the G bound.** -/
def CG (b δ η : ℝ) : ℝ :=
  max (21 * Real.exp (6 * Real.log 900 / δ)) (90 * Real.exp (4 * L45 + Pyoung b δ η))

lemma CG_nonneg (b δ η : ℝ) : 0 ≤ CG b δ η :=
  le_trans (by positivity) (le_max_left _ _)

/-- For t ≥ 6 and b + 2δ ≤ σ ≤ 2: |ζ(σ + it)|⁻¹ ≤ 90 exp(4 log(45/2) + P) (1 + t)^η. -/
lemma inv_zeta_high (hH : ZeroFreeRight b) (hb₀ : 1 / 2 ≤ b) (hb₁ : b < 1) {δ : ℝ} (hδ0 : 0 < δ)
    (hδ : δ ≤ (1 - b) / 4) {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) {σ t : ℝ} (ht : 6 ≤ t)
    (hσ0 : b + 2 * δ ≤ σ) (hσ1 : σ ≤ 2) :
    ‖riemannZeta (σ + t * I)‖⁻¹ ≤ 90 * Real.exp (4 * L45 + Pyoung b δ η) * (1 + t) ^ η := by
  have h := inv_bound_explicit hH hb₀ hb₁ hδ0 hδ ht (r := 2 - σ) (by linarith) (by linarith)
  rw [show ((2 - (2 - σ) : ℝ)) = σ by ring] at h
  refine h.trans ?_
  have hθ0 : 0 ≤ thetaB b δ := thetaB_nonneg hb₀ hb₁ hδ
  have hθ1 : thetaB b δ < 1 := thetaB_lt_one hb₀ hb₁ hδ0 hδ
  set θ := thetaB b δ with hθ
  set y : ℝ := Real.log (30 * t) with hy
  have hy0 : 0 ≤ y := Real.log_nonneg (by linarith)
  set a : ℝ := (4 * L45) ^ (1 - θ) * (6 / δ) ^ θ with ha
  have ha0 : 0 ≤ a := by have := L45_pos; positivity
  have hyoung := young_aux ha0 hy0 hθ0 hθ1 hη
  have hP : (a * η ^ (-θ)) ^ (1 / (1 - θ)) = Pyoung b δ η := by
    rw [Pyoung, ha]
  rw [hP] at hyoung
  have hexp : 4 * Real.log (45 / 2) + (4 * Real.log (45 / 2)) ^ (1 - θ) * (6 * y / δ) ^ θ ≤
      4 * L45 + Pyoung b δ η + η * y := by
    have e1 : (4 * Real.log (45 / 2)) ^ (1 - θ) * (6 * y / δ) ^ θ = a * y ^ θ := by
      rw [show 6 * y / δ = (6 / δ) * y by ring, Real.mul_rpow (by positivity) hy0, ha, L45]; ring
    have e2 : L45 = Real.log (45 / 2) := rfl
    rw [e1, ← e2]; linarith
  have h30 : Real.exp (η * y) ≤ 30 * (1 + t) ^ η := by
    rw [hy, mul_comm, ← Real.rpow_def_of_pos (by linarith)]
    rw [Real.mul_rpow (by norm_num) (by linarith)]
    have h1 : (30 : ℝ) ^ η ≤ 30 := by
      calc (30 : ℝ) ^ η ≤ 30 ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hη1
        _ = 30 := Real.rpow_one 30
    have h2 : t ^ η ≤ (1 + t) ^ η := Real.rpow_le_rpow (by linarith) (by linarith) hη.le
    have h3 : 0 ≤ t ^ η := by positivity
    nlinarith [Real.rpow_nonneg (by linarith : (0 : ℝ) ≤ 1 + t) η]
  calc 3 * Real.exp (4 * Real.log (45 / 2) + (4 * Real.log (45 / 2)) ^ (1 - θ) * (6 * y / δ) ^ θ)
      ≤ 3 * Real.exp (4 * L45 + Pyoung b δ η + η * y) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp) (by norm_num)
    _ = 3 * Real.exp (4 * L45 + Pyoung b δ η) * Real.exp (η * y) := by rw [Real.exp_add]; ring
    _ ≤ 3 * Real.exp (4 * L45 + Pyoung b δ η) * (30 * (1 + t) ^ η) := by gcongr
    _ = 90 * Real.exp (4 * L45 + Pyoung b δ η) * (1 + t) ^ η := by ring

/-- **Rung 3, G bound.** Given no zeros right of b (1/2 ≤ b < 1), 0 < δ ≤ (1 − b)/4 and 0 < η ≤ 1:
|G(σ + it)| ≤ CG b δ η · (1 + |t|)^η on b + 2δ ≤ σ ≤ 2, every real t. -/
theorem G_bound_explicit (hH : ZeroFreeRight b) (hb₀ : 1 / 2 ≤ b) (hb₁ : b < 1) {δ : ℝ} (hδ0 : 0 < δ)
    (hδ : δ ≤ (1 - b) / 4) {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) {σ t : ℝ}
    (hσ0 : b + 2 * δ ≤ σ) (hσ1 : σ ≤ 2) :
    ‖G (σ + t * I)‖ ≤ CG b δ η * (1 + |t|) ^ η := by
  have hu : 1 ≤ (1 + |t|) ^ η := Real.one_le_rpow (by linarith [abs_nonneg t]) hη.le
  rcases le_or_gt |t| 6 with ht | ht
  · calc ‖G (σ + t * I)‖ ≤ 21 * Real.exp (6 * Real.log 900 / δ) := G_low hH hb₀ hb₁ hδ0 hδ ht hσ0 hσ1
      _ ≤ CG b δ η := le_max_left _ _
      _ ≤ CG b δ η * (1 + |t|) ^ η := le_mul_of_one_le_right (CG_nonneg _ _ _) hu
  have hne : (σ : ℂ) + t * I ≠ 1 := by
    intro h; have := congrArg Complex.im h; simp at this; rw [this] at ht; simp at ht; linarith
  rw [G_eq hne]
  have hmax : 90 * Real.exp (4 * L45 + Pyoung b δ η) ≤ CG b δ η := le_max_right _ _
  rcases le_or_gt 0 t with h0 | h0
  · rw [abs_of_nonneg h0] at ht ⊢
    rw [norm_inv]
    exact (inv_zeta_high hH hb₀ hb₁ hδ0 hδ hη hη1 ht.le hσ0 hσ1).trans
      (mul_le_mul_of_nonneg_right hmax (by positivity))
  · rw [abs_of_neg h0] at ht ⊢
    have hconj : (starRingEnd ℂ) ((σ : ℂ) + ((-t : ℝ) : ℂ) * I) = (σ : ℂ) + t * I := by
      apply Complex.ext <;> simp
    rw [norm_inv, ← hconj, riemannZeta_conj, Complex.norm_conj]
    exact (inv_zeta_high hH hb₀ hb₁ hδ0 hδ hη hη1 ht.le hσ0 hσ1).trans
      (mul_le_mul_of_nonneg_right hmax (by positivity))

end LeanClassics.MertensExplicitG
