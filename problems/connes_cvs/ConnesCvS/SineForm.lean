import ConnesCvS.UnimodalSine

/-!
# Lemma 2 of `problems/connes_approximants/UNIMODAL_REPORT.md` (sine form), chain step L1

Real form. `L > 0`, `c_n = 2πn/L`, a cosine polynomial `h(y) = Σ_{n ≤ N} a_n cos(c_n y)`, and `t > 0` off the
lattice (`c_n ≠ t`). Put `b_n = a_n/(c_n² − t²)` and `g(y) = Σ b_n cos(c_n y)`, so `g'' + t² g = −h`. If
`Σ (−1)^n b_n = 0` (this is `F(t) = 0`, see `fourier_cos_eq`) then `g(±L/2) = g'(±L/2) = 0`, and by variation of
constants `g(y) = −(1/t) ∫_{−L/2}^{y} sin(t(y − s)) h(s) ds`. Hence

    ∫_{−L/2}^{L/2} h g = −(1/t) ∫₀ᴸ k(u) sin(t u) du,     k = autocorr of h·1_{[−L/2, L/2]},

and `∫ h g = L a₀ b₀ + (L/2) Σ_{n ≥ 1} a_n b_n`.
-/

open Real intervalIntegral MeasureTheory Set Finset

namespace ConnesCvS.SineForm

open Autocorr UnimodalSine

/-- The lattice `c_n = 2πn/L`. -/
noncomputable def cc (L : ℝ) (n : ℕ) : ℝ := 2 * π * n / L

/-- A cosine polynomial `Σ_{n ≤ N} a_n cos(c_n y)`. -/
noncomputable def cosPoly (L : ℝ) (N : ℕ) (a : ℕ → ℝ) (y : ℝ) : ℝ :=
  ∑ n ∈ range (N + 1), a n * cos (cc L n * y)

/-- Its negated derivative's companion `Σ a_n c_n sin(c_n y)`. -/
noncomputable def sinPoly (L : ℝ) (N : ℕ) (a : ℕ → ℝ) (y : ℝ) : ℝ :=
  ∑ n ∈ range (N + 1), a n * cc L n * sin (cc L n * y)

lemma hasDerivAt_cosPoly (L : ℝ) (N : ℕ) (a : ℕ → ℝ) (y : ℝ) :
    HasDerivAt (cosPoly L N a) (-sinPoly L N a y) y := by
  unfold cosPoly sinPoly
  rw [← sum_neg_distrib]
  refine HasDerivAt.fun_sum fun n _ => ?_
  have h1 : HasDerivAt (fun y => cc L n * y) (cc L n) y := by
    simpa using (hasDerivAt_id y).const_mul (cc L n)
  have := ((hasDerivAt_cos (cc L n * y)).comp y h1).const_mul (a n)
  convert this using 1 <;> first | rfl | ring

lemma hasDerivAt_sinPoly (L : ℝ) (N : ℕ) (a : ℕ → ℝ) (y : ℝ) :
    HasDerivAt (sinPoly L N a) (∑ n ∈ range (N + 1), a n * cc L n ^ 2 * cos (cc L n * y)) y := by
  unfold sinPoly
  refine HasDerivAt.fun_sum fun n _ => ?_
  have h1 : HasDerivAt (fun y => cc L n * y) (cc L n) y := by
    simpa using (hasDerivAt_id y).const_mul (cc L n)
  have := ((hasDerivAt_sin (cc L n * y)).comp y h1).const_mul (a n * cc L n)
  convert this using 1 <;> first | rfl | ring

lemma continuous_cosPoly (L : ℝ) (N : ℕ) (a : ℕ → ℝ) : Continuous (cosPoly L N a) := by
  unfold cosPoly; fun_prop

/-- Harmonic-oscillator uniqueness: `E'' = −t² E`, `E(y₀) = E'(y₀) = 0` ⇒ `E = 0`. -/
lemma eq_zero_of_oscillator {E E' : ℝ → ℝ} {t y₀ : ℝ} (ht : t ≠ 0)
    (hE : ∀ y, HasDerivAt E (E' y) y) (hE' : ∀ y, HasDerivAt E' (-(t ^ 2) * E y) y)
    (h0 : E y₀ = 0) (h0' : E' y₀ = 0) (y : ℝ) : E y = 0 := by
  set V : ℝ → ℝ := fun y => E' y ^ 2 + t ^ 2 * E y ^ 2
  have hV : ∀ y, HasDerivAt V 0 y := by
    intro y
    have := ((hE' y).pow 2).add (((hE y).pow 2).const_mul (t ^ 2))
    convert this using 1
    simp only [Nat.cast_ofNat]
    ring
  have hc := is_const_of_deriv_eq_zero (fun y => (hV y).differentiableAt) (fun y => (hV y).deriv) y y₀
  have hV0 : V y₀ = 0 := by simp [V, h0, h0']
  have hVy : E' y ^ 2 + t ^ 2 * E y ^ 2 = 0 := by rw [← hV0]; exact hc
  have ht2 : 0 < t ^ 2 := by positivity
  have : E y ^ 2 = 0 := by nlinarith [sq_nonneg (E' y), sq_nonneg (E y)]
  exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp this

/-- Variation-of-constants integral `D(y) = ∫_{y₀}^{y} sin(t(y − s)) h(s) ds`, in the split form
`sin(ty) ∫ cos(ts) h − cos(ty) ∫ sin(ts) h`. -/
noncomputable def vc (h : ℝ → ℝ) (t y₀ y : ℝ) : ℝ :=
  sin (t * y) * (∫ s in y₀..y, cos (t * s) * h s) - cos (t * y) * (∫ s in y₀..y, sin (t * s) * h s)

lemma vc_eq (h : ℝ → ℝ) (hc : Continuous h) (t y₀ y : ℝ) :
    vc h t y₀ y = ∫ s in y₀..y, sin (t * (y - s)) * h s := by
  unfold vc
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_sub]
  · congr 1; ext s; rw [show t * (y - s) = t * y - t * s by ring, sin_sub]; ring
  all_goals exact (by fun_prop : Continuous fun s => _).intervalIntegrable _ _

/-- First derivative of `vc`. -/
noncomputable def vc' (h : ℝ → ℝ) (t y₀ y : ℝ) : ℝ :=
  t * (cos (t * y) * (∫ s in y₀..y, cos (t * s) * h s) + sin (t * y) * (∫ s in y₀..y, sin (t * s) * h s))

lemma hasDerivAt_vc (h : ℝ → ℝ) (hc : Continuous h) (t y₀ y : ℝ) :
    HasDerivAt (vc h t y₀) (vc' h t y₀ y) y := by
  have hC := ((by fun_prop : Continuous fun s => cos (t * s) * h s).integral_hasStrictDerivAt y₀ y).hasDerivAt
  have hS := ((by fun_prop : Continuous fun s => sin (t * s) * h s).integral_hasStrictDerivAt y₀ y).hasDerivAt
  have h1 : HasDerivAt (fun y => t * y) t y := by simpa using (hasDerivAt_id y).const_mul t
  have hs := (hasDerivAt_sin (t * y)).comp y h1
  have hco := (hasDerivAt_cos (t * y)).comp y h1
  have := (hs.mul hC).sub (hco.mul hS)
  unfold vc vc'
  convert this using 1 <;> first | rfl | (simp only [Function.comp]; ring)

lemma hasDerivAt_vc' (h : ℝ → ℝ) (hc : Continuous h) (t y₀ y : ℝ) :
    HasDerivAt (vc' h t y₀) (-(t ^ 2) * vc h t y₀ y + t * h y) y := by
  have hC := ((by fun_prop : Continuous fun s => cos (t * s) * h s).integral_hasStrictDerivAt y₀ y).hasDerivAt
  have hS := ((by fun_prop : Continuous fun s => sin (t * s) * h s).integral_hasStrictDerivAt y₀ y).hasDerivAt
  have h1 : HasDerivAt (fun y => t * y) t y := by simpa using (hasDerivAt_id y).const_mul t
  have hs := (hasDerivAt_sin (t * y)).comp y h1
  have hco := (hasDerivAt_cos (t * y)).comp y h1
  have := ((hco.mul hC).add (hs.mul hS)).const_mul t
  unfold vc vc'
  have hsc := sin_sq_add_cos_sq (t * y)
  convert this using 1
  · rfl
  · simp only [Function.comp]
    linear_combination (-(t * h y)) * hsc

/-- `b_n = a_n/(c_n² − t²)`. -/
noncomputable def bco (L t : ℝ) (a : ℕ → ℝ) (n : ℕ) : ℝ := a n / (cc L n ^ 2 - t ^ 2)

lemma cc_mul_half (L : ℝ) (hL : L ≠ 0) (n : ℕ) : cc L n * (-(L / 2)) = -(n * π) := by
  unfold cc; field_simp

/-- **Variation of constants.** Off the lattice, if `Σ (−1)^n b_n = 0` then
`g(y) = −(1/t) ∫_{−L/2}^{y} sin(t(y − s)) h(s) ds` for every `y`. -/
theorem cosPoly_bco_eq_vc {L t : ℝ} (hL : 0 < L) (ht : 0 < t) {N : ℕ} {a : ℕ → ℝ}
    (hoff : ∀ n ∈ range (N + 1), cc L n ^ 2 - t ^ 2 ≠ 0)
    (hS : ∑ n ∈ range (N + 1), (-1 : ℝ) ^ n * bco L t a n = 0) (y : ℝ) :
    cosPoly L N (bco L t a) y = -(1 / t) * vc (cosPoly L N a) t (-(L / 2)) y := by
  set h := cosPoly L N a
  set g := cosPoly L N (bco L t a)
  have hc : Continuous h := continuous_cosPoly L N a
  set E : ℝ → ℝ := fun y => g y + vc h t (-(L / 2)) y / t
  set E' : ℝ → ℝ := fun y => -sinPoly L N (bco L t a) y + vc' h t (-(L / 2)) y / t
  have hE : ∀ y, HasDerivAt E (E' y) y := fun y =>
    (hasDerivAt_cosPoly L N _ y).add ((hasDerivAt_vc h hc t (-(L / 2)) y).div_const t)
  have hkey : ∀ y, ∑ n ∈ range (N + 1), bco L t a n * cc L n ^ 2 * cos (cc L n * y) =
      t ^ 2 * g y + h y := by
    intro y
    simp only [g, h, cosPoly, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun n hn => ?_
    have := hoff n hn
    unfold bco
    field_simp
    ring
  have hE' : ∀ y, HasDerivAt E' (-(t ^ 2) * E y) y := by
    intro y
    have := (hasDerivAt_sinPoly L N (bco L t a) y).neg.add ((hasDerivAt_vc' h hc t (-(L / 2)) y).div_const t)
    convert this using 1
    simp only [E, hkey y]
    field_simp
    ring
  have h0 : E (-(L / 2)) = 0 := by
    simp only [E, g, vc, intervalIntegral.integral_same, mul_zero, sub_zero, zero_div, add_zero, cosPoly]
    rw [← hS]
    refine sum_congr rfl fun n _ => ?_
    rw [cc_mul_half L hL.ne', cos_neg, cos_nat_mul_pi]
    ring
  have h0' : E' (-(L / 2)) = 0 := by
    simp only [E', vc', intervalIntegral.integral_same, mul_zero, add_zero, zero_div, sinPoly]
    rw [neg_eq_zero]
    refine sum_eq_zero fun n _ => ?_
    rw [cc_mul_half L hL.ne', sin_neg, sin_nat_mul_pi]
    ring
  have hz := eq_zero_of_oscillator ht.ne' hE hE' h0 h0' y
  simp only [E] at hz
  have hg : g y = -(vc h t (-(L / 2)) y / t) := by linarith
  rw [hg]; ring

/-! ## Part 3: the Fubini identity `∫ h · vc = ∫₀ᴸ k(u) sin(t u) du` -/

/-- `h` cut to `[−L/2, L/2]`. -/
noncomputable def cut (L : ℝ) (h : ℝ → ℝ) : ℝ → ℝ := Set.indicator (Icc (-(L / 2)) (L / 2)) h

/-- The one-sided sine kernel `1_{u ≥ 0} sin(t u)`. -/
noncomputable def sk (t u : ℝ) : ℝ := if 0 ≤ u then sin (t * u) else 0

lemma measurable_cut {L : ℝ} {h : ℝ → ℝ} (hc : Continuous h) : Measurable (cut L h) :=
  hc.measurable.indicator measurableSet_Icc

lemma measurable_sk (t : ℝ) : Measurable (sk t) := by
  unfold sk
  exact Measurable.ite (measurableSet_le measurable_const measurable_id) (by fun_prop) measurable_const

lemma abs_sk_le (t u : ℝ) : |sk t u| ≤ 1 := by
  unfold sk; split_ifs
  · exact abs_sin_le_one _
  · simp

lemma cut_of_notMem {L : ℝ} {h : ℝ → ℝ} {x : ℝ} (hx : x ∉ Icc (-(L / 2)) (L / 2)) : cut L h x = 0 :=
  Set.indicator_of_notMem hx _

lemma cut_of_mem {L : ℝ} {h : ℝ → ℝ} {x : ℝ} (hx : x ∈ Icc (-(L / 2)) (L / 2)) : cut L h x = h x :=
  Set.indicator_of_mem hx _

lemma cut_bound {L : ℝ} {h : ℝ → ℝ} (hc : Continuous h) : ∃ M, 0 ≤ M ∧ ∀ x, |cut L h x| ≤ M := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := -(L / 2)) (b := L / 2)).exists_bound_of_continuousOn hc.continuousOn
  refine ⟨max C 0, le_max_right _ _, fun x => ?_⟩
  by_cases hx : x ∈ Icc (-(L / 2)) (L / 2)
  · rw [cut_of_mem hx]
    have := hC x hx
    rw [Real.norm_eq_abs] at this
    exact this.trans (le_max_left _ _)
  · rw [cut_of_notMem hx]; simp

lemma integrable_cut {L : ℝ} {h : ℝ → ℝ} (hc : Continuous h) : Integrable (cut L h) :=
  (hc.integrableOn_Icc).integrable_indicator measurableSet_Icc

lemma cut_supp {L : ℝ} {h : ℝ → ℝ} (x : ℝ) (hx : L / 2 < |x|) : cut L h x = 0 := by
  apply cut_of_notMem
  rintro ⟨h1, h2⟩
  exact absurd (abs_le.2 ⟨h1, h2⟩) (not_le.2 hx)

/-- `vc` as a full-line convolution, for `y ≤ L/2`. -/
lemma vc_eq_integral {L t : ℝ} (hL : 0 < L) {h : ℝ → ℝ} (hc : Continuous h) {y : ℝ}
    (hy : y ∈ Icc (-(L / 2)) (L / 2)) :
    vc h t (-(L / 2)) y = ∫ s, cut L h s * sk t (y - s) := by
  rw [vc_eq h hc, intervalIntegral.integral_of_le hy.1, ← integral_Icc_eq_integral_Ioc,
    ← MeasureTheory.integral_indicator measurableSet_Icc]
  congr 1; funext s
  by_cases hs : s ∈ Icc (-(L / 2)) y
  · rw [Set.indicator_of_mem hs, cut_of_mem ⟨hs.1, hs.2.trans hy.2⟩]
    unfold sk; rw [if_pos (sub_nonneg.2 hs.2)]; ring
  · rw [Set.indicator_of_notMem hs]
    rcases not_and_or.1 hs with h1 | h1
    · rw [cut_of_notMem (fun h' => h1 h'.1)]; ring
    · unfold sk; rw [if_neg (by push_neg at h1 ⊢; linarith)]; ring

/-- The integrand of the double integral is integrable on `ℝ²`. -/
lemma integrable_kernel {L t : ℝ} (hL : 0 < L) {h : ℝ → ℝ} (hc : Continuous h) :
    Integrable (Function.uncurry fun y u => cut L h y * cut L h (y - u) * sk t u)
      (volume.prod volume) := by
  obtain ⟨M, hM0, hM⟩ := cut_bound (L := L) hc
  set S : Set (ℝ × ℝ) := Icc (-(L / 2)) (L / 2) ×ˢ Icc (-L) L
  have hS : MeasurableSet S := measurableSet_Icc.prod measurableSet_Icc
  have hSf : (volume.prod volume) S ≠ ⊤ :=
    ((isCompact_Icc.prod isCompact_Icc).measure_lt_top).ne
  have hg : Integrable (S.indicator fun _ => M * M) (volume.prod volume) :=
    (integrableOn_const hSf).integrable_indicator hS
  refine hg.mono' ?_ (Filter.Eventually.of_forall fun p => ?_)
  · exact ((((measurable_cut hc).comp measurable_fst).mul
      ((measurable_cut hc).comp (measurable_fst.sub measurable_snd))).mul
      ((measurable_sk t).comp measurable_snd)).aestronglyMeasurable
  · obtain ⟨y, u⟩ := p
    simp only [Function.uncurry_apply_pair, Real.norm_eq_abs, abs_mul]
    by_cases hp : (y, u) ∈ S
    · rw [Set.indicator_of_mem hp]
      have h1 := hM y; have h2 := hM (y - u); have h3 := abs_sk_le t u
      calc |cut L h y| * |cut L h (y - u)| * |sk t u| ≤ M * M * 1 := by gcongr
        _ = M * M := by ring
    · rw [Set.indicator_of_notMem hp]
      by_cases hy : y ∈ Icc (-(L / 2)) (L / 2)
      · have : y - u ∉ Icc (-(L / 2)) (L / 2) := by
          rintro ⟨h1, h2⟩
          exact hp ⟨hy, ⟨show -L ≤ u by linarith [hy.1, hy.2], show u ≤ L by linarith [hy.1, hy.2]⟩⟩
        rw [cut_of_notMem this]; simp
      · rw [cut_of_notMem hy]; simp

/-- **Fubini identity.** For continuous `h`,
`∫_{−L/2}^{L/2} h(y) vc(y) dy = ∫₀ᴸ k(u) sin(t u) du` with `k = autocorr (cut L h)`. -/
theorem integral_mul_vc {L t : ℝ} (hL : 0 < L) {h : ℝ → ℝ} (hc : Continuous h) :
    ∫ y in (-(L / 2))..(L / 2), h y * vc h t (-(L / 2)) y =
      ∫ u in (0 : ℝ)..L, autocorr (cut L h) u * sin (t * u) := by
  have hle : -(L / 2) ≤ L / 2 := by linarith
  -- left side as a full-line integral
  have hl : ∫ y in (-(L / 2))..(L / 2), h y * vc h t (-(L / 2)) y =
      ∫ y, ∫ u, cut L h y * cut L h (y - u) * sk t u := by
    rw [intervalIntegral.integral_of_le hle, ← integral_Icc_eq_integral_Ioc,
      setIntegral_congr_fun measurableSet_Icc (g := fun y => h y * ∫ s, cut L h s * sk t (y - s))
        (fun y hy => by simp only; rw [vc_eq_integral hL hc hy]),
      ← MeasureTheory.integral_indicator measurableSet_Icc]
    congr 1; funext y
    by_cases hy : y ∈ Icc (-(L / 2)) (L / 2)
    · rw [Set.indicator_of_mem hy]
      rw [← integral_sub_left_eq_self (fun s => cut L h s * sk t (y - s)) volume y,
        ← MeasureTheory.integral_const_mul]
      congr 1; funext u
      rw [cut_of_mem hy, sub_sub_cancel]; ring
    · rw [Set.indicator_of_notMem hy]
      simp [cut_of_notMem hy]
  -- right side as a full-line integral
  have hr : ∫ u in (0 : ℝ)..L, autocorr (cut L h) u * sin (t * u) =
      ∫ u, sk t u * autocorr (cut L h) u := by
    rw [intervalIntegral.integral_of_le hL.le, ← MeasureTheory.integral_indicator measurableSet_Ioc]
    congr 1; funext u
    by_cases hu : u ∈ Ioc 0 L
    · rw [Set.indicator_of_mem hu]
      unfold sk; rw [if_pos hu.1.le]; ring
    · rw [Set.indicator_of_notMem hu]
      rcases le_or_gt u 0 with h0 | h0
      · unfold sk
        split_ifs with h1
        · rw [le_antisymm h0 h1]; simp
        · simp
      · have : L < u := by
          by_contra h'
          exact hu ⟨h0, not_lt.1 h'⟩
        rw [autocorr_eq_zero_of_ge (fun x hx => cut_supp x hx) this]; ring
  rw [hl, hr, integral_integral_swap (integrable_kernel hL hc)]
  congr 1; funext u
  unfold autocorr
  rw [← MeasureTheory.integral_const_mul,
    ← integral_add_right_eq_self (fun y => cut L h y * cut L h (y - u) * sk t u) u]
  congr 1; funext s
  rw [add_sub_cancel_right]; ring

/-! ## Part 4: continuity and positivity of `k = autocorr (cut L h)` -/

/-- For `u ≥ 0`, `k(u) = ∫_{−L/2}^{max(−L/2, L/2 − u)} h(s) h(s + u) ds`. -/
lemma autocorr_cut_eq {L : ℝ} {h : ℝ → ℝ} {u : ℝ} (hu : 0 ≤ u) :
    autocorr (cut L h) u = ∫ s in (-(L / 2))..(max (-(L / 2)) (L / 2 - u)), h s * h (s + u) := by
  have hpt : (fun s => cut L h s * cut L h (s + u)) =
      (Icc (-(L / 2)) (L / 2 - u)).indicator (fun s => h s * h (s + u)) := by
    funext s
    by_cases hs : s ∈ Icc (-(L / 2)) (L / 2 - u)
    · rw [Set.indicator_of_mem hs, cut_of_mem ⟨hs.1, by linarith [hs.2]⟩,
        cut_of_mem ⟨by linarith [hs.1], by linarith [hs.2]⟩]
    · rw [Set.indicator_of_notMem hs]
      rcases not_and_or.1 hs with h1 | h1
      · rw [cut_of_notMem (fun h' => h1 h'.1)]; ring
      · rw [cut_of_notMem (x := s + u) (fun h' => h1 (by linarith [h'.2]))]; ring
  unfold autocorr
  rw [hpt, MeasureTheory.integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc]
  rcases le_or_gt (-(L / 2)) (L / 2 - u) with hab | hab
  · rw [max_eq_right hab, intervalIntegral.integral_of_le hab]
  · rw [max_eq_left hab.le, intervalIntegral.integral_same, Ioc_eq_empty (not_lt.2 hab.le),
      Measure.restrict_empty, integral_zero_measure]

lemma continuousOn_autocorr_cut {L : ℝ} {h : ℝ → ℝ} (hc : Continuous h) :
    ContinuousOn (autocorr (cut L h)) (Ici 0) := by
  have hG := intervalIntegral.continuous_parametric_primitive_of_continuous
    (μ := volume) (a₀ := -(L / 2)) (f := fun u s => h s * h (s + u))
    (by simp only [Function.uncurry_def]; fun_prop)
  have hc2 : Continuous fun u : ℝ => (u, max (-(L / 2)) (L / 2 - u)) :=
    continuous_id.prodMk (continuous_const.max (by fun_prop))
  refine (hG.comp hc2).continuousOn.congr fun u hu => ?_
  simp only [Function.comp]
  exact autocorr_cut_eq hu

lemma autocorr_cut_pos {L : ℝ} (hL : 0 < L) {h : ℝ → ℝ} (hc : Continuous h) (h0 : h 0 ≠ 0) :
    0 < autocorr (cut L h) 0 := by
  rw [autocorr_cut_eq le_rfl, sub_zero, max_eq_right (by linarith)]
  simp only [add_zero]
  have hle : -(L / 2) < L / 2 := by linarith
  rw [intervalIntegral.integral_pos_iff_support_of_nonneg_ae'
    (Filter.Eventually.of_forall fun s => mul_self_nonneg (h s))
    ((hc.mul hc).intervalIntegrable _ _)]
  refine ⟨hle, ?_⟩
  set U : Set ℝ := {s | h s ≠ 0} ∩ Ioo (-(L / 2)) (L / 2)
  have hU : IsOpen U := (isOpen_ne_fun hc continuous_const).inter isOpen_Ioo
  have hU0 : (0 : ℝ) ∈ U := ⟨h0, by constructor <;> linarith⟩
  refine (hU.measure_pos volume ⟨0, hU0⟩).trans_le (measure_mono fun s hs => ⟨?_, ?_⟩)
  · exact mul_self_ne_zero.2 hs.1
  · exact Ioo_subset_Ioc_self hs.2

/-! ## Part 5: closed forms (Lemma 1 and orthogonality) -/

lemma integral_cos_sym (A p : ℝ) (hp : p ≠ 0) :
    ∫ y in (-A)..A, cos (p * y) = 2 * sin (p * A) / p := by
  rw [intervalIntegral.integral_comp_mul_left (fun y => cos y) hp, integral_cos, smul_eq_mul,
    mul_neg, sin_neg]
  field_simp; ring

lemma cos_mul_cos' (x y : ℝ) : cos x * cos y = cos (x - y) / 2 + cos (x + y) / 2 := by
  rw [cos_sub, cos_add]; ring

lemma cc_mul_half' (L : ℝ) (hL : L ≠ 0) (n : ℕ) : cc L n * (L / 2) = n * π := by
  unfold cc; field_simp

/-- `∫_{−L/2}^{L/2} cos(2πk y/L) dy = L [k = 0]`. -/
lemma integral_cos_lattice {L : ℝ} (hL : 0 < L) (k : ℤ) :
    ∫ y in (-(L / 2))..(L / 2), cos (2 * π * k / L * y) = if k = 0 then L else 0 := by
  split_ifs with hk
  · subst hk; simp
  · have hp : 2 * π * k / L ≠ 0 := by
      have : (k : ℝ) ≠ 0 := by exact_mod_cast hk
      have := pi_pos
      positivity
    rw [integral_cos_sym _ _ hp]
    have : 2 * π * k / L * (L / 2) = k * π := by field_simp
    rw [this, sin_int_mul_pi]; simp

/-- The weights `∫ cos²(c_n y)`: `L` for `n = 0`, `L/2` otherwise. -/
noncomputable def wt (L : ℝ) (n : ℕ) : ℝ := if n = 0 then L else L / 2

lemma integral_cos_mul_cos {L : ℝ} (hL : 0 < L) (n m : ℕ) :
    ∫ y in (-(L / 2))..(L / 2), cos (cc L n * y) * cos (cc L m * y) = if n = m then wt L n else 0 := by
  have e1 : ∀ y, cc L n * y - cc L m * y = 2 * π * (((n : ℤ) - m : ℤ) : ℝ) / L * y := by
    intro y; unfold cc; push_cast; ring
  have e2 : ∀ y, cc L n * y + cc L m * y = 2 * π * (((n : ℤ) + m : ℤ) : ℝ) / L * y := by
    intro y; unfold cc; push_cast; ring
  simp_rw [cos_mul_cos', e1, e2]
  rw [intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; fun_prop)
      (by apply Continuous.intervalIntegrable; fun_prop),
    intervalIntegral.integral_div, intervalIntegral.integral_div,
    integral_cos_lattice hL, integral_cos_lattice hL]
  unfold wt
  by_cases hnm : n = m
  · subst hnm
    by_cases hn : n = 0
    · subst hn; simp
    · have : ((n : ℤ) + n) ≠ 0 := by omega
      simp [hn, this]
  · have h1 : ((n : ℤ) - m) ≠ 0 := by omega
    have h2 : ((n : ℤ) + m) ≠ 0 := by omega
    simp [hnm, h1, h2]

/-- **Orthogonality.** `∫ (Σ a_n cos c_n y)(Σ b_n cos c_n y) = Σ wt_n a_n b_n`. -/
theorem integral_cosPoly_mul {L : ℝ} (hL : 0 < L) (N : ℕ) (a b : ℕ → ℝ) :
    ∫ y in (-(L / 2))..(L / 2), cosPoly L N a y * cosPoly L N b y =
      ∑ n ∈ range (N + 1), wt L n * (a n * b n) := by
  unfold cosPoly
  simp_rw [sum_mul_sum]
  rw [intervalIntegral.integral_finsetSum (fun n _ => by
    apply Continuous.intervalIntegrable; fun_prop)]
  refine sum_congr rfl fun n hn => ?_
  rw [intervalIntegral.integral_finsetSum (fun m _ => by
    apply Continuous.intervalIntegrable; fun_prop)]
  have : ∀ m ∈ range (N + 1), ∫ y in (-(L / 2))..(L / 2), a n * cos (cc L n * y) * (b m * cos (cc L m * y))
      = if n = m then wt L n * (a n * b n) else 0 := by
    intro m _
    have : (fun y => a n * cos (cc L n * y) * (b m * cos (cc L m * y))) =
        fun y => (a n * b m) * (cos (cc L n * y) * cos (cc L m * y)) := by funext y; ring
    rw [this, intervalIntegral.integral_const_mul, integral_cos_mul_cos hL]
    split_ifs with h
    · subst h; ring
    · ring
  rw [sum_congr rfl this, sum_ite_eq _ _ (fun _ => wt L n * (a n * b n)), if_pos hn]

/-- **Lemma 1.** `F(t) = ∫_{−L/2}^{L/2} h(y) cos(t y) dy = −2t sin(tL/2) Σ (−1)^n b_n` off the lattice. -/
theorem integral_cosPoly_mul_cos {L t : ℝ} (hL : 0 < L) (ht : 0 < t) {N : ℕ} {a : ℕ → ℝ}
    (hoff : ∀ n ∈ range (N + 1), cc L n ^ 2 - t ^ 2 ≠ 0) :
    ∫ y in (-(L / 2))..(L / 2), cosPoly L N a y * cos (t * y) =
      -(2 * t * sin (t * (L / 2))) * ∑ n ∈ range (N + 1), (-1 : ℝ) ^ n * bco L t a n := by
  unfold cosPoly
  simp_rw [sum_mul]
  rw [intervalIntegral.integral_finsetSum (fun n _ => by
    apply Continuous.intervalIntegrable; fun_prop), mul_sum]
  refine sum_congr rfl fun n hn => ?_
  have hd := hoff n hn
  have hcn : 0 ≤ cc L n := by unfold cc; positivity
  have hm : cc L n - t ≠ 0 := fun h => hd (by
    have : cc L n = t := by linarith
    rw [this]; ring)
  have hp : cc L n + t ≠ 0 := by linarith
  have e : (fun y => a n * cos (cc L n * y) * cos (t * y)) =
      fun y => a n * (cos ((cc L n - t) * y) / 2 + cos ((cc L n + t) * y) / 2) := by
    funext y; rw [mul_assoc, cos_mul_cos', ← sub_mul, ← add_mul]
  rw [e, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; fun_prop)
      (by apply Continuous.intervalIntegrable; fun_prop),
    intervalIntegral.integral_div, intervalIntegral.integral_div,
    integral_cos_sym _ _ hm, integral_cos_sym _ _ hp]
  have h1 : (cc L n - t) * (L / 2) = n * π - t * (L / 2) := by
    rw [sub_mul, cc_mul_half' L hL.ne']
  have h2 : (cc L n + t) * (L / 2) = n * π + t * (L / 2) := by
    rw [add_mul, cc_mul_half' L hL.ne']
  rw [h1, h2, sin_sub, sin_add, sin_nat_mul_pi, cos_nat_mul_pi]
  unfold bco
  have : cc L n ^ 2 - t ^ 2 = (cc L n - t) * (cc L n + t) := by ring
  rw [this]
  field_simp
  ring

/-! ## Part 6: the theorem -/

/-- Off the lattice: `sin(tL/2) ≠ 0` gives `c_n² ≠ t²` for every `n`. -/
lemma off_of_sin_ne {L t : ℝ} (hL : 0 < L) (ht : 0 < t) (hlat : sin (t * (L / 2)) ≠ 0) (n : ℕ) :
    cc L n ^ 2 - t ^ 2 ≠ 0 := by
  intro h
  have hcn : 0 ≤ cc L n := by unfold cc; positivity
  have : cc L n = t := by nlinarith
  apply hlat
  rw [← this, cc_mul_half' L hL.ne', sin_nat_mul_pi]

/-- **Theorem (chain step L1).** `h(y) = Σ_{n ≤ N} a_n cos(2πn y/L)` on `[−L/2, L/2]`, `t > 0` off the lattice
(`sin(tL/2) ≠ 0`) a zero of `F(t) = ∫_{−L/2}^{L/2} h(y) cos(ty) dy`. If `h·1_{[−L/2,L/2]}` is symmetric decreasing
and `h(0) ≠ 0`, then

    Σ_n wt_n a_n² / (c_n² − t²) < 0,      wt_0 = L, wt_n = L/2 (n ≥ 1).

With `a_0 = ξ_0/2`, `a_n = (−1)^n ξ_n` (`n ≥ 1`, `ξ` even) this sum is `(L/4) I(t)`, `I(t) = Σ_{|n|≤N} ξ_n²/(c_n² − t²)`;
so `I(t) < 0`. -/
theorem weighted_sum_neg {L t : ℝ} (hL : 0 < L) (ht : 0 < t) {N : ℕ} {a : ℕ → ℝ}
    (hlat : sin (t * (L / 2)) ≠ 0)
    (hF : ∫ y in (-(L / 2))..(L / 2), cosPoly L N a y * cos (t * y) = 0)
    (hH : SymmDecreasing (cut L (cosPoly L N a)))
    (h0 : cosPoly L N a 0 ≠ 0) :
    ∑ n ∈ range (N + 1), wt L n * (a n ^ 2 / (cc L n ^ 2 - t ^ 2)) < 0 := by
  have hoff : ∀ n ∈ range (N + 1), cc L n ^ 2 - t ^ 2 ≠ 0 :=
    fun n _ => off_of_sin_ne hL ht hlat n
  have hS : ∑ n ∈ range (N + 1), (-1 : ℝ) ^ n * bco L t a n = 0 := by
    rw [integral_cosPoly_mul_cos hL ht hoff] at hF
    have : 2 * t * sin (t * (L / 2)) ≠ 0 := mul_ne_zero (by positivity) hlat
    exact (mul_eq_zero.1 hF).resolve_left (neg_ne_zero.2 this)
  have hc : Continuous (cosPoly L N a) := continuous_cosPoly L N a
  obtain ⟨M, _, hM⟩ := cut_bound (L := L) hc
  have hpos := integral_autocorr_sin_pos hL ht hH (integrable_cut hc) hM
    (fun x hx => cut_supp x hx) (continuousOn_autocorr_cut hc) (autocorr_cut_pos hL hc h0)
  have hsum : ∑ n ∈ range (N + 1), wt L n * (a n ^ 2 / (cc L n ^ 2 - t ^ 2)) =
      ∫ y in (-(L / 2))..(L / 2), cosPoly L N a y * cosPoly L N (bco L t a) y := by
    rw [integral_cosPoly_mul hL]
    refine sum_congr rfl fun n _ => ?_
    unfold bco; ring
  have hg : ∫ y in (-(L / 2))..(L / 2), cosPoly L N a y * cosPoly L N (bco L t a) y =
      -(1 / t) * ∫ u in (0 : ℝ)..L, autocorr (cut L (cosPoly L N a)) u * sin (t * u) := by
    simp_rw [cosPoly_bco_eq_vc hL ht hoff hS]
    rw [← integral_mul_vc hL hc, ← intervalIntegral.integral_const_mul]
    congr 1; funext y; ring
  rw [hsum, hg]
  have : 0 < 1 / t := by positivity
  nlinarith

/-- **Satisfiability control** for `weighted_sum_neg`: `L = 2π`, `h(y) = 2 + cos y` (symmetric decreasing on
`[−π, π]`), `t = √2` (off the lattice `ℕ`), and `F(√2) = 0`. So the hypotheses are not vacuous. -/
theorem weighted_sum_neg_hyps_satisfiable :
    ∃ (L t : ℝ) (N : ℕ) (a : ℕ → ℝ), 0 < L ∧ 0 < t ∧ sin (t * (L / 2)) ≠ 0 ∧
      (∫ y in (-(L / 2))..(L / 2), cosPoly L N a y * cos (t * y)) = 0 ∧
      SymmDecreasing (cut L (cosPoly L N a)) ∧ cosPoly L N a 0 ≠ 0 := by
  set a : ℕ → ℝ := fun n => if n = 0 then 2 else 1 with ha
  have hL : (0 : ℝ) < 2 * π := by positivity
  have hcc : ∀ n : ℕ, cc (2 * π) n = n := fun n => by unfold cc; field_simp
  have hh : ∀ y, cosPoly (2 * π) 1 a y = 2 + cos y := by
    intro y; simp [cosPoly, Finset.sum_range_succ, hcc, a]
  have hs2 : (1 : ℝ) < √2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hs2' : √2 < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have ht : (0 : ℝ) < √2 := by positivity
  have hlat : sin (√2 * (2 * π / 2)) ≠ 0 := by
    have e : √2 * (2 * π / 2) = (√2 * π - π) + π := by ring
    rw [e, sin_add_pi]
    have := sin_pos_of_pos_of_lt_pi (x := √2 * π - π) (by nlinarith [pi_pos]) (by nlinarith [pi_pos])
    exact neg_ne_zero.2 this.ne'
  refine ⟨2 * π, √2, 1, a, hL, ht, hlat, ?_, ?_, ?_⟩
  · rw [integral_cosPoly_mul_cos hL ht (fun n _ => off_of_sin_ne hL ht hlat n)]
    have : ∑ n ∈ range (1 + 1), (-1 : ℝ) ^ n * bco (2 * π) √2 a n = 0 := by
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, bco, hcc, a]
      norm_num
    rw [this, mul_zero]
  · intro x y hxy
    by_cases hy : y ∈ Icc (-(2 * π / 2)) (2 * π / 2)
    · have hy' : |y| ≤ π := by rw [abs_le]; constructor <;> linarith [hy.1, hy.2]
      have hx : x ∈ Icc (-(2 * π / 2)) (2 * π / 2) := by
        have := abs_le.1 (hxy.trans hy'); constructor <;> linarith [this.1, this.2]
      rw [cut_of_mem hx, cut_of_mem hy, hh, hh, ← cos_abs y, ← cos_abs x]
      linarith [cos_le_cos_of_nonneg_of_le_pi (abs_nonneg x) hy' hxy]
    · rw [cut_of_notMem hy]
      by_cases hx : x ∈ Icc (-(2 * π / 2)) (2 * π / 2)
      · rw [cut_of_mem hx, hh]; linarith [neg_one_le_cos x]
      · rw [cut_of_notMem hx]
  · rw [hh, cos_zero]; norm_num

end ConnesCvS.SineForm
