import ConnesCvS.TestFn

/-!
# Chain step L1b, part 2a: the transform of the test function

`ft k z = ∫ k(u) e^{izu} du` (zeta23's `paperFT` of the real function `k`, for complex `z`).
For `h = Σ a_n cos(c_n y)` cut to `[−L/2, L/2]`, `E_n(z) = ∫_{−L/2}^{L/2} cos(c_n y) e^{izy} dy` satisfies
`(z² − c_n²) E_n(z) = 2z (−1)^n sin(zL/2)` for EVERY complex `z` (no division). Hence, for `b_n = a_n/(c_n² − t²)` with
`Σ (−1)^n b_n = 0`: `(z² − t²) Ĝ(z) = Ĥ(z)`, and the transform of `k = conv L h g` is `Ĥ(z) Ĝ(z)`, so
`(z² − t²) k̂(z) = Ĥ(z)²` for every complex `z`.
-/

open Real intervalIntegral MeasureTheory Set Finset Complex

namespace ConnesCvS.Transform

open SineForm TestFn

/-- `∫ k(u) e^{izu} du` (the `paperFT` of zeta23, for a real `k`). -/
noncomputable def ft (k : ℝ → ℝ) (z : ℂ) : ℂ := ∫ u : ℝ, (k u : ℂ) * cexp (I * z * u)

/-- `E_n(z) = ∫_{−L/2}^{L/2} cos(c y) e^{izy} dy` satisfies `(z² − c²) E = 2z (−1)^n sin(zL/2)` when `cL/2 = nπ`. -/
lemma cos_exp_identity {L : ℝ} (hL : 0 < L) (n : ℕ) (z : ℂ) :
    (z ^ 2 - (cc L n : ℂ) ^ 2) * ∫ y in (-(L / 2))..(L / 2), Complex.cos (cc L n * y) * cexp (I * z * y) =
      2 * z * (-1) ^ n * Complex.sin (z * (L / 2 : ℝ)) := by
  set c : ℂ := (cc L n : ℂ)
  set Φ : ℂ → ℂ := fun w => (I * z * Complex.cos (c * w) + c * Complex.sin (c * w)) * cexp (I * z * w)
  have hΦ : ∀ w : ℂ, HasDerivAt Φ ((c ^ 2 - z ^ 2) * (Complex.cos (c * w) * cexp (I * z * w))) w := by
    intro w
    have h1 : HasDerivAt (fun w : ℂ => c * w) c w := by simpa using (hasDerivAt_id w).const_mul c
    have h2 : HasDerivAt (fun w : ℂ => I * z * w) (I * z) w := by simpa using (hasDerivAt_id w).const_mul (I * z)
    have hc := (Complex.hasDerivAt_cos (c * w)).comp w h1
    have hs := (Complex.hasDerivAt_sin (c * w)).comp w h1
    have he := (Complex.hasDerivAt_exp (I * z * w)).comp w h2
    have := ((hc.const_mul (I * z)).add (hs.const_mul c)).mul he
    convert this using 1
    · funext v; simp [Φ]
    · simp only [Function.comp, Pi.add_apply]
      linear_combination (-(z ^ 2 * Complex.cos (c * w) * cexp (I * z * w))) * I_sq
  have hint : ∫ y in (-(L / 2))..(L / 2), (c ^ 2 - z ^ 2) * (Complex.cos (c * y) * cexp (I * z * y)) =
      Φ (L / 2 : ℝ) - Φ (-(L / 2) : ℝ) := by
    refine integral_eq_sub_of_hasDerivAt (fun y _ => (hΦ y).comp_ofReal) ?_
    exact (by fun_prop : Continuous fun y : ℝ =>
      (c ^ 2 - z ^ 2) * (Complex.cos (c * y) * cexp (I * z * y))).intervalIntegrable _ _
  rw [intervalIntegral.integral_const_mul] at hint
  have hcA : c * ((L / 2 : ℝ) : ℂ) = (n : ℂ) * π := by
    simp only [c]; rw [← ofReal_mul, cc_mul_half' L hL.ne']; push_cast; ring
  have hcA' : c * ((-(L / 2) : ℝ) : ℂ) = -((n : ℂ) * π) := by
    simp only [c]; rw [← ofReal_mul, cc_mul_half L hL.ne']; push_cast; ring
  have hcos : Complex.cos ((n : ℂ) * π) = (-1) ^ n := by
    rw [← ofReal_natCast, ← ofReal_mul, ← ofReal_cos, Real.cos_nat_mul_pi]; push_cast; ring
  have hsin : Complex.sin ((n : ℂ) * π) = 0 := by
    rw [← ofReal_natCast, ← ofReal_mul, ← ofReal_sin, Real.sin_nat_mul_pi]; simp
  simp only [Φ, hcA, hcA', Complex.cos_neg, Complex.sin_neg, hcos, hsin] at hint
  rw [show ∀ X : ℂ, (z ^ 2 - c ^ 2) * X = -((c ^ 2 - z ^ 2) * X) from fun X => by ring, hint]
  rw [Complex.sin, show I * z * ((L / 2 : ℝ) : ℂ) = z * ((L / 2 : ℝ) : ℂ) * I by ring,
    show I * z * ((-(L / 2) : ℝ) : ℂ) = -(z * ((L / 2 : ℝ) : ℂ)) * I by push_cast; ring]
  ring

/-- The transform of a cut function is an interval integral. -/
lemma ft_cut {L : ℝ} (hL : 0 < L) (h : ℝ → ℝ) (z : ℂ) :
    ft (cut L h) z = ∫ y in (-(L / 2))..(L / 2), (h y : ℂ) * cexp (I * z * y) := by
  unfold ft
  rw [intervalIntegral.integral_of_le (by linarith), ← integral_Icc_eq_integral_Ioc,
    ← MeasureTheory.integral_indicator measurableSet_Icc]
  congr 1; funext y
  by_cases hy : y ∈ Icc (-(L / 2)) (L / 2)
  · rw [Set.indicator_of_mem hy, cut_of_mem hy]
  · rw [Set.indicator_of_notMem hy, cut_of_notMem hy]; simp

/-- `E_n(z)`. -/
noncomputable def En (L : ℝ) (n : ℕ) (z : ℂ) : ℂ :=
  ∫ y in (-(L / 2))..(L / 2), Complex.cos (cc L n * y) * cexp (I * z * y)

/-- `Ĥ(z) = Σ a_n E_n(z)`. -/
lemma ft_cut_cosPoly {L : ℝ} (hL : 0 < L) (N : ℕ) (a : ℕ → ℝ) (z : ℂ) :
    ft (cut L (cosPoly L N a)) z = ∑ n ∈ range (N + 1), (a n : ℂ) * En L n z := by
  rw [ft_cut hL]
  unfold cosPoly En
  simp_rw [← intervalIntegral.integral_const_mul]
  rw [← intervalIntegral.integral_finsetSum (fun n _ => by
    apply Continuous.intervalIntegrable; fun_prop)]
  congr 1; funext y
  push_cast
  rw [Finset.sum_mul]
  refine sum_congr rfl fun n _ => ?_
  rw [← ofReal_mul, ← ofReal_cos]; push_cast; ring

/-- **Division-free ODE in transform space.** With `b_n = a_n/(c_n² − t²)`, `Σ (−1)^n b_n = 0`:
`(z² − t²) Ĝ(z) = Ĥ(z)` for every complex `z`. -/
theorem ft_g_eq {L t : ℝ} (hL : 0 < L) {N : ℕ} {a : ℕ → ℝ}
    (hoff : ∀ n ∈ range (N + 1), cc L n ^ 2 - t ^ 2 ≠ 0)
    (hS : ∑ n ∈ range (N + 1), (-1 : ℝ) ^ n * bco L t a n = 0) (z : ℂ) :
    (z ^ 2 - (t : ℂ) ^ 2) * ft (cut L (cosPoly L N (bco L t a))) z = ft (cut L (cosPoly L N a)) z := by
  rw [ft_cut_cosPoly hL, ft_cut_cosPoly hL, mul_sum]
  have hterm : ∀ n ∈ range (N + 1), (a n : ℂ) * En L n z =
      (z ^ 2 - (t : ℂ) ^ 2) * ((bco L t a n : ℂ) * En L n z) +
        (-(2 * z * Complex.sin (z * (L / 2 : ℝ)))) * (((-1 : ℝ) ^ n * bco L t a n : ℝ) : ℂ) := by
    intro n hn
    have hd := hoff n hn
    have hab : (a n : ℂ) = (bco L t a n : ℂ) * ((cc L n : ℂ) ^ 2 - (t : ℂ) ^ 2) := by
      unfold bco; push_cast
      rw [div_mul_cancel₀]
      exact_mod_cast hd
    have hE := cos_exp_identity hL n z
    unfold En
    rw [hab]
    push_cast at hE ⊢
    linear_combination (-(bco L t a n : ℂ)) * hE
  rw [sum_congr rfl hterm, sum_add_distrib, ← mul_sum, ← mul_sum, ← ofReal_sum, hS]
  simp

lemma norm_cexp_le {z : ℂ} {L x : ℝ} (hx : |x| ≤ L) : ‖cexp (I * z * x)‖ ≤ Real.exp (|z.im| * L) := by
  rw [Complex.norm_exp]
  apply Real.exp_le_exp.2
  have : (I * z * x).re = -(z.im * x) := by simp [Complex.mul_re]
  rw [this]
  calc -(z.im * x) ≤ |z.im * x| := neg_le_abs _
    _ = |z.im| * |x| := abs_mul _ _
    _ ≤ |z.im| * L := by gcongr

lemma integrable_ft_kernel {L : ℝ} (hL : 0 < L) {p q : ℝ → ℝ} (hp : Continuous p) (hq : Continuous q) (z : ℂ) :
    Integrable (Function.uncurry fun x s => (cut L p s : ℂ) * (cut L q (x - s) : ℂ) * cexp (I * z * x))
      (volume.prod volume) := by
  obtain ⟨P, hP0, hP⟩ := cut_bound (L := L) hp
  obtain ⟨Q, hQ0, hQ⟩ := cut_bound (L := L) hq
  set B := P * Q * Real.exp (|z.im| * L)
  set S : Set (ℝ × ℝ) := Icc (-L) L ×ˢ Icc (-(L / 2)) (L / 2)
  have hS : MeasurableSet S := measurableSet_Icc.prod measurableSet_Icc
  have hSf : (volume.prod volume) S ≠ ⊤ := ((isCompact_Icc.prod isCompact_Icc).measure_lt_top).ne
  have hg : Integrable (S.indicator fun _ => B) (volume.prod volume) :=
    (integrableOn_const hSf).integrable_indicator hS
  refine hg.mono' ?_ (Filter.Eventually.of_forall fun r => ?_)
  · have m1 : Measurable fun r : ℝ × ℝ => (cut L p r.2 : ℂ) :=
      Complex.measurable_ofReal.comp ((measurable_cut hp).comp measurable_snd)
    have m2 : Measurable fun r : ℝ × ℝ => (cut L q (r.1 - r.2) : ℂ) :=
      Complex.measurable_ofReal.comp ((measurable_cut hq).comp (measurable_fst.sub measurable_snd))
    have m3 : Measurable fun r : ℝ × ℝ => cexp (I * z * r.1) := by fun_prop
    exact ((m1.mul m2).mul m3).aestronglyMeasurable
  · obtain ⟨x, s⟩ := r
    simp only [Function.uncurry_apply_pair, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    by_cases hr : (x, s) ∈ S
    · rw [Set.indicator_of_mem hr]
      have hx : |x| ≤ L := abs_le.2 hr.1
      have := norm_cexp_le (z := z) hx
      have h1 := hP s; have h2 := hQ (x - s)
      calc |cut L p s| * |cut L q (x - s)| * ‖cexp (I * z * x)‖ ≤ P * Q * Real.exp (|z.im| * L) := by
            gcongr
        _ = B := rfl
    · rw [Set.indicator_of_notMem hr]
      by_cases hs : s ∈ Icc (-(L / 2)) (L / 2)
      · have : x - s ∉ Icc (-(L / 2)) (L / 2) := by
          rintro ⟨h1, h2⟩
          exact hr ⟨⟨by linarith [hs.1], by linarith [hs.2]⟩, hs⟩
        rw [cut_of_notMem this]; simp
      · rw [cut_of_notMem hs]; simp

/-- **Convolution theorem** (complex frequency): `ft (conv L p q) = ft (cut p) · ft (cut q)`. -/
theorem ft_conv {L : ℝ} (hL : 0 < L) {p q : ℝ → ℝ} (hp : Continuous p) (hq : Continuous q) (z : ℂ) :
    ft (conv L p q) z = ft (cut L p) z * ft (cut L q) z := by
  have h1 : ft (conv L p q) z = ∫ x, ∫ s, (cut L p s : ℂ) * (cut L q (x - s) : ℂ) * cexp (I * z * x) := by
    unfold ft conv
    congr 1; funext x
    rw [← integral_complex_ofReal, ← MeasureTheory.integral_mul_const]
    congr 1; funext s; push_cast; ring
  rw [h1, integral_integral_swap (integrable_ft_kernel hL hp hq z)]
  unfold ft
  rw [← MeasureTheory.integral_mul_const]
  congr 1; funext s
  rw [← integral_add_right_eq_self
    (fun x => (cut L p s : ℂ) * (cut L q (x - s) : ℂ) * cexp (I * z * x)) s,
    ← MeasureTheory.integral_const_mul]
  congr 1; funext w
  rw [add_sub_cancel_right, show I * z * ((w + s : ℝ) : ℂ) = I * z * s + I * z * w by push_cast; ring,
    Complex.exp_add]
  ring

/-- **The transform of the Weil test function.** `k = conv L h g`, `h = Σ a_n cos(c_n y)`, `g = Σ b_n cos(c_n y)`,
`b_n = a_n/(c_n² − t²)`, `Σ (−1)^n b_n = 0`. Then `(z² − t²) k̂(z) = ĥ(z)²` for every complex `z`
(`ĥ = ft (cut L h)`, which is `F` of `SineForm.integral_cosPoly_mul_cos` on the real line). -/
theorem ft_testFn {L t : ℝ} (hL : 0 < L) {N : ℕ} {a : ℕ → ℝ}
    (hoff : ∀ n ∈ range (N + 1), cc L n ^ 2 - t ^ 2 ≠ 0)
    (hS : ∑ n ∈ range (N + 1), (-1 : ℝ) ^ n * bco L t a n = 0) (z : ℂ) :
    (z ^ 2 - (t : ℂ) ^ 2) * ft (conv L (cosPoly L N a) (cosPoly L N (bco L t a))) z =
      ft (cut L (cosPoly L N a)) z ^ 2 := by
  rw [ft_conv hL (continuous_cosPoly L N a) (continuous_cosPoly L N _), ← ft_g_eq hL hoff hS z]
  ring

/-- Non-vacuity: the hypotheses of `ft_testFn` hold for the example of
`SineForm.weighted_sum_neg_hyps_satisfiable` (`L = 2π`, `h = 2 + cos y`, `t = √2`). -/
theorem ft_testFn_hyps_satisfiable :
    ∃ (L t : ℝ) (N : ℕ) (a : ℕ → ℝ), 0 < L ∧ (∀ n ∈ range (N + 1), cc L n ^ 2 - t ^ 2 ≠ 0) ∧
      ∑ n ∈ range (N + 1), (-1 : ℝ) ^ n * bco L t a n = 0 := by
  obtain ⟨L, t, N, a, hL, ht, hlat, hF, -, -⟩ := weighted_sum_neg_hyps_satisfiable
  have hoff : ∀ n ∈ range (N + 1), cc L n ^ 2 - t ^ 2 ≠ 0 := fun n _ => off_of_sin_ne hL ht hlat n
  refine ⟨L, t, N, a, hL, hoff, ?_⟩
  rw [integral_cosPoly_mul_cos hL ht hoff] at hF
  have : 2 * t * Real.sin (t * (L / 2)) ≠ 0 := mul_ne_zero (by positivity) hlat
  exact (mul_eq_zero.1 hF).resolve_left (neg_ne_zero.2 this)

end ConnesCvS.Transform
