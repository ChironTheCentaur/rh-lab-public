import HardyOmegaFC.Continuation
import LeanClassics.NymanPlancherel
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Rung D1, part 3: Plancherel and the reduction to a lower bound for `∫ |ζ(s)²/s|²`

* `plancherel_G` (item 4): under `Δ = O(x^{1/4})` and `σ > 1/4`, `t ↦ |G(σ+it)|²` is integrable and
  `∫ |G(σ+it)|² dt = 2π ∫ |φ_σ(u)|² du`, `φ_σ(u) = e^{σu} 1_{u<0} Δ(e^{−u})` (so `∫|φ_σ|² = ∫_1^∞ Δ(x)² x^{−2σ−1} dx`).
  `G(σ+it) = 𝓕φ_σ(−t/2π)` is Mathlib's `mellin_eq_fourier`; the identity is
  `LeanClassics.Nyman.Plancherel.integral_norm_sq_fourier` (`L¹ ∩ L²`) and a rescaling. Integrability of the Fourier
  side comes out of the same identity: were it not integrable, its Bochner integral would be `0`, forcing `φ_σ = 0`
  a.e. and so `𝓕φ_σ = 0`, which is integrable.
* `tendsto_eps_mul_integral` (item 5): under `Δ = o(x^{1/4})`, `ε ∫ |G(1/4+ε+it)|² dt → 0` as `ε → 0+`
  (`|φ_σ(u)|² ≤ C² 1_{(−L,0)}(u) + η² e^{2εu} 1_{u<0}`, whose integral is `C² L + η²/(2ε)`).
* `divisor_error_hardy_of_lowerBound` (item 6, the rung's deliverable): if `LowerBoundD` then FC's
  `¬ (divisorError =o[atTop] fun x => x ^ ((1 : ℝ) / 4))`. On `Re s = 1/4+ε`, `ζ(s)²/s = G(s) + P(s)` off `t = 0`,
  `|P(σ+it)|² ≤ K/(1+t²)`, so `ε ∫ |ζ²/s|² ≤ 2ε ∫ |G|² + 2Kπε → 0`, against `LowerBoundD`. `LowerBoundD` asks for the
  lower bound only when the integrand is integrable (here integrability is derived, not assumed), so it is implied by
  the unconditional form `c ≤ ε ∫ |ζ²/s|²` of the plan.
-/

open Filter Asymptotics Real Complex MeasureTheory Set Topology FourierTransform

noncomputable section

namespace DirichletDivisorProblem.HardyD1

/-- `φ_σ(u) = e^{σu} · 1_{e^{−u} > 1} Δ(e^{−u})`. -/
def phi (σ u : ℝ) : ℂ := Real.exp (σ * u) • Gf (Real.exp (-u))

lemma G_eq_fourier (σ t : ℝ) : G (σ + t * I) = 𝓕 (phi σ) (-t / (2 * π)) := by
  rw [G_eq_mellin, mellin_eq_fourier]
  have h1 : (fun u : ℝ => Real.exp (-(-((σ : ℂ) + t * I)).re * u) • Gf (Real.exp (-u))) = phi σ := by
    funext u; simp [phi]
  have h2 : (-((σ : ℂ) + t * I)).im / (2 * π) = -t / (2 * π) := by simp [neg_div]
  rw [h1, h2]

lemma measurable_phi (σ : ℝ) : Measurable (phi σ) :=
  (Real.measurable_exp.comp (measurable_const.mul measurable_id)).smul
    (measurable_Gf.comp (Real.measurable_exp.comp measurable_neg))

lemma phi_of_nonneg (σ : ℝ) {u : ℝ} (hu : 0 ≤ u) : phi σ u = 0 := by
  have : Real.exp (-u) ∉ Ioi (1 : ℝ) := fun h => by
    have : Real.exp (-u) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    exact absurd h (not_lt.mpr this)
  simp [phi, Gf, indicator_of_notMem this]

lemma norm_phi_of_neg (σ : ℝ) {u : ℝ} (hu : u < 0) :
    ‖phi σ u‖ = Real.exp (σ * u) * |divisorError (Real.exp (-u))| := by
  have : Real.exp (-u) ∈ Ioi (1 : ℝ) := Real.one_lt_exp_iff.mpr (by linarith)
  simp only [phi, Gf, indicator_of_mem this, norm_smul, Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _), Complex.norm_real]

lemma exp_neg_rpow_quarter (u : ℝ) : Real.exp (-u) ^ ((1 : ℝ) / 4) = Real.exp (-u / 4) := by
  rw [← Real.exp_mul]; ring_nf

/-- `|φ_σ(u)| ≤ C e^{(σ−1/4)u} 1_{u<0}` from `|Δ(x)| ≤ C x^{1/4}` on `[1, ∞)`. -/
lemma norm_phi_le {C : ℝ} (hC0 : 0 ≤ C) (hC : ∀ x, 1 ≤ x → |divisorError x| ≤ C * x ^ ((1 : ℝ) / 4))
    (σ u : ℝ) : ‖phi σ u‖ ≤ C * (Iio 0).indicator (fun u => Real.exp ((σ - 1 / 4) * u)) u := by
  rcases lt_or_ge u 0 with hu | hu
  · rw [norm_phi_of_neg σ hu, indicator_of_mem (show u ∈ Iio (0 : ℝ) from hu)]
    have h1 : 1 ≤ Real.exp (-u) := Real.one_le_exp_iff.mpr (by linarith)
    calc Real.exp (σ * u) * |divisorError (Real.exp (-u))|
        ≤ Real.exp (σ * u) * (C * Real.exp (-u) ^ ((1 : ℝ) / 4)) :=
          mul_le_mul_of_nonneg_left (hC _ h1) (Real.exp_pos _).le
      _ = C * Real.exp ((σ - 1 / 4) * u) := by
          rw [exp_neg_rpow_quarter, mul_left_comm, ← Real.exp_add]; ring_nf
  · rw [phi_of_nonneg σ hu, norm_zero, indicator_of_notMem (show u ∉ Iio (0 : ℝ) from not_lt.mpr hu),
      mul_zero]

lemma integrable_indicator_exp {a : ℝ} (ha : 0 < a) :
    Integrable ((Iio (0 : ℝ)).indicator fun u => Real.exp (a * u)) :=
  ((integrableOn_exp_mul_Iic ha 0).mono_set Iio_subset_Iic_self).integrable_indicator measurableSet_Iio

lemma indicator_exp_sq (a u : ℝ) :
    ((Iio (0 : ℝ)).indicator (fun u => Real.exp (a * u)) u) ^ 2 =
      (Iio (0 : ℝ)).indicator (fun u => Real.exp ((2 * a) * u)) u := by
  by_cases hu : u ∈ Iio (0 : ℝ)
  · simp only [indicator_of_mem hu, ← Real.exp_nat_mul]; ring_nf
  · simp [indicator_of_notMem hu]

lemma phi_integrable_memLp (h : QuarterBigO) {σ : ℝ} (hσ : 1 / 4 < σ) :
    Integrable (phi σ) ∧ MemLp (phi σ) 2 := by
  obtain ⟨C, hC0, hC⟩ := exists_bound_of_isBigO h
  have ha : 0 < σ - 1 / 4 := by linarith
  have hb := norm_phi_le hC0 hC σ
  refine ⟨((integrable_indicator_exp ha).const_mul C).mono' (measurable_phi σ).aestronglyMeasurable
    (Eventually.of_forall hb), ?_⟩
  refine (memLp_two_iff_integrable_sq_norm (measurable_phi σ).aestronglyMeasurable).mpr ?_
  refine ((integrable_indicator_exp (by linarith : 0 < 2 * (σ - 1 / 4))).const_mul (C ^ 2)).mono'
    ((measurable_phi σ).norm.pow_const 2).aestronglyMeasurable (Eventually.of_forall fun u => ?_)
  rw [Real.norm_of_nonneg (by positivity), ← indicator_exp_sq, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (hb u) 2

/-- The Fourier side of Plancherel is integrable (it has the same, finite, integral as `|f|²`, and a
non-integrable function has Bochner integral `0`). -/
lemma integrable_fourier_sq {f : ℝ → ℂ} (hf1 : Integrable f) (hf2 : MemLp f 2) :
    Integrable fun ξ => ‖𝓕 f ξ‖ ^ 2 := by
  by_contra hni
  have hP := LeanClassics.Nyman.Plancherel.integral_norm_sq_fourier hf1 hf2
  rw [integral_undef hni] at hP
  have hint : Integrable fun x => ‖f x‖ ^ 2 :=
    (memLp_two_iff_integrable_sq_norm hf1.aestronglyMeasurable).mp hf2
  have h0 : (fun x => ‖f x‖ ^ 2) =ᵐ[volume] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun x => by positivity) hint).mp hP.symm
  have hF : ∀ ξ, 𝓕 f ξ = 0 := fun ξ => by
    rw [Real.fourier_real_eq]
    refine integral_eq_zero_of_ae (h0.mono fun x hx => ?_)
    have : f x = 0 := by simpa using hx
    simp [this]
  exact hni (by simp only [hF]; simp)

/-- **Item 4 (Plancherel).** Under `Δ = O(x^{1/4})`, for `σ > 1/4`: `t ↦ |G(σ+it)|²` is integrable and
`∫ |G(σ+it)|² dt = 2π ∫ |φ_σ(u)|² du`. -/
theorem plancherel_G (h : QuarterBigO) {σ : ℝ} (hσ : 1 / 4 < σ) :
    Integrable (fun t : ℝ => ‖G (σ + t * I)‖ ^ 2) ∧
      ∫ t : ℝ, ‖G (σ + t * I)‖ ^ 2 = 2 * π * ∫ u, ‖phi σ u‖ ^ 2 := by
  obtain ⟨hφ1, hφ2⟩ := phi_integrable_memLp h hσ
  have hP := LeanClassics.Nyman.Plancherel.integral_norm_sq_fourier hφ1 hφ2
  have hFi := integrable_fourier_sq hφ1 hφ2
  have hfun : (fun t : ℝ => ‖G (σ + t * I)‖ ^ 2) =
      fun t => (fun ξ => ‖𝓕 (phi σ) ξ‖ ^ 2) ((-(1 / (2 * π))) * t) := by
    funext t; rw [G_eq_fourier]; rw [show -t / (2 * π) = -(1 / (2 * π)) * t by ring]
  have hc : (-(1 / (2 * π)) : ℝ) ≠ 0 := by
    have := Real.pi_pos; exact neg_ne_zero.mpr (by positivity)
  refine ⟨by rw [hfun]; exact hFi.comp_mul_left' hc, ?_⟩
  rw [hfun]
  calc ∫ t : ℝ, (fun ξ => ‖𝓕 (phi σ) ξ‖ ^ 2) ((-(1 / (2 * π))) * t)
      = |(-(1 / (2 * π)))⁻¹| • ∫ ξ : ℝ, ‖𝓕 (phi σ) ξ‖ ^ 2 :=
        Measure.integral_comp_mul_left (fun ξ => ‖𝓕 (phi σ) ξ‖ ^ 2) (-(1 / (2 * π)))
    _ = _ := ?_
  rw [hP, smul_eq_mul]
  congr 1
  rw [inv_neg, abs_neg, one_div, inv_inv, abs_of_pos (by positivity)]

/-- **Item 5.** Under `Δ = o(x^{1/4})`: `ε ∫ |G(1/4+ε+it)|² dt → 0` as `ε → 0+`. -/
theorem tendsto_eps_mul_integral (h : divisorError =o[atTop] fun x => x ^ ((1 : ℝ) / 4)) :
    Tendsto (fun ε : ℝ => ε * ∫ t : ℝ, ‖G (((1 / 4 + ε : ℝ)) + t * I)‖ ^ 2) (𝓝[>] 0) (𝓝 0) := by
  have hO : QuarterBigO := h.isBigO
  obtain ⟨C, hC0, hC⟩ := exists_bound_of_isBigO hO
  -- the `φ` form
  have hphi : Tendsto (fun ε : ℝ => ε * ∫ u, ‖phi (1 / 4 + ε) u‖ ^ 2) (𝓝[>] 0) (𝓝 0) := by
    refine Metric.tendsto_nhds.mpr fun δ hδ => ?_
    set η : ℝ := Real.sqrt (δ / 2)
    have hη : 0 < η := Real.sqrt_pos.mpr (by linarith)
    have hη2 : η ^ 2 = δ / 2 := Real.sq_sqrt (by linarith)
    obtain ⟨X, hX⟩ := eventually_atTop.mp (h.def hη)
    set L : ℝ := Real.log (max X 1)
    have hL0 : 0 ≤ L := Real.log_nonneg (le_max_right _ _)
    set M : ℝ := C ^ 2 * L
    have hM0 : 0 ≤ M := by positivity
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (Iio_mem_nhds (show (0 : ℝ) < δ / (4 * (M + 1)) by positivity))]
      with ε (hε : 0 < ε) (hεδ : ε < δ / (4 * (M + 1)))
    set σ : ℝ := 1 / 4 + ε
    -- pointwise majorant
    set R : ℝ → ℝ := fun u => C ^ 2 * (Ioo (-L) 0).indicator (fun _ => (1 : ℝ)) u +
      η ^ 2 * (Iio (0 : ℝ)).indicator (fun u => Real.exp ((2 * ε) * u)) u
    have hRi : Integrable R :=
      ((integrable_indicator_iff measurableSet_Ioo).mpr (integrableOn_const (by simp))).const_mul _
        |>.add ((integrable_indicator_exp (by linarith : 0 < 2 * ε)).const_mul _)
    have hle : ∀ u, ‖phi σ u‖ ^ 2 ≤ R u := by
      intro u
      have hR1 : 0 ≤ C ^ 2 * (Ioo (-L) 0).indicator (fun _ => (1 : ℝ)) u :=
        mul_nonneg (by positivity) (indicator_nonneg (fun _ _ => zero_le_one) _)
      have hR2 : 0 ≤ η ^ 2 * (Iio (0 : ℝ)).indicator (fun u => Real.exp ((2 * ε) * u)) u :=
        mul_nonneg (by positivity) (indicator_nonneg (fun _ _ => (Real.exp_pos _).le) _)
      rcases lt_or_ge u 0 with hu | hu
      · rcases lt_or_ge (-L) u with hLu | hLu
        · -- `|φ| ≤ C e^{εu} ≤ C`
          have hb := norm_phi_le hC0 hC σ u
          rw [indicator_of_mem (show u ∈ Iio (0 : ℝ) from hu)] at hb
          have he : Real.exp ((σ - 1 / 4) * u) ≤ 1 :=
            Real.exp_le_one_iff.mpr (by simp only [σ]; nlinarith)
          have : ‖phi σ u‖ ^ 2 ≤ C ^ 2 := by
            have h1 : ‖phi σ u‖ ≤ C := hb.trans (by nlinarith)
            exact pow_le_pow_left₀ (norm_nonneg _) h1 2
          simp only [R, indicator_of_mem (show u ∈ Ioo (-L) 0 from ⟨hLu, hu⟩), mul_one]
          linarith
        · -- `x = e^{−u} ≥ max X 1`, so `|Δ(x)| ≤ η x^{1/4}`
          have hx : max X 1 ≤ Real.exp (-u) := by
            rw [← Real.exp_log (lt_of_lt_of_le zero_lt_one (le_max_right X 1))]
            exact Real.exp_le_exp.mpr (by simp only [L] at hLu; linarith)
          have hΔ := hX _ ((le_max_left _ _).trans hx)
          rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity), exp_neg_rpow_quarter] at hΔ
          have h1 : ‖phi σ u‖ ≤ η * Real.exp (ε * u) := by
            rw [norm_phi_of_neg σ hu]
            calc Real.exp (σ * u) * |divisorError (Real.exp (-u))|
                ≤ Real.exp (σ * u) * (η * Real.exp (-u / 4)) :=
                  mul_le_mul_of_nonneg_left hΔ (Real.exp_pos _).le
              _ = η * Real.exp (ε * u) := by
                  rw [mul_left_comm, ← Real.exp_add]; simp only [σ]; ring_nf
          have : ‖phi σ u‖ ^ 2 ≤ η ^ 2 * Real.exp ((2 * ε) * u) := by
            calc ‖phi σ u‖ ^ 2 ≤ (η * Real.exp (ε * u)) ^ 2 :=
                  pow_le_pow_left₀ (norm_nonneg _) h1 2
              _ = η ^ 2 * Real.exp ((2 * ε) * u) := by
                  rw [mul_pow, ← Real.exp_nat_mul]; ring_nf
          simp only [R, indicator_of_mem (show u ∈ Iio (0 : ℝ) from hu)]
          linarith
      · rw [phi_of_nonneg σ hu, norm_zero]
        simp only [R]; norm_num; linarith
    have hint : ∫ u, R u = M + η ^ 2 / (2 * ε) := by
      simp only [R]
      rw [integral_add (((integrable_indicator_iff measurableSet_Ioo).mpr
          (integrableOn_const (by simp))).const_mul _)
          ((integrable_indicator_exp (by linarith : 0 < 2 * ε)).const_mul _),
        integral_const_mul, integral_const_mul, integral_indicator measurableSet_Ioo,
        integral_indicator measurableSet_Iio, setIntegral_const, Real.volume_real_Ioo_of_le (by linarith),
        setIntegral_congr_set Iio_ae_eq_Iic, integral_exp_mul_Iic (by linarith) 0]
      simp only [M, smul_eq_mul, mul_one, sub_neg_eq_add, zero_add, mul_zero, Real.exp_zero]
      ring
    have hI : ∫ u, ‖phi σ u‖ ^ 2 ≤ M + η ^ 2 / (2 * ε) := by
      rw [← hint]
      exact integral_mono_of_nonneg (Eventually.of_forall fun u => by positivity) hRi
        (Eventually.of_forall hle)
    have hI0 : 0 ≤ ∫ u, ‖phi σ u‖ ^ 2 := integral_nonneg fun u => by positivity
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg hε.le hI0)]
    have hεM : ε * M < δ / 4 := by
      have : ε * (M + 1) < δ / 4 := by
        rw [lt_div_iff₀ (by positivity)] at hεδ; nlinarith
      nlinarith
    calc ε * ∫ u, ‖phi σ u‖ ^ 2 ≤ ε * (M + η ^ 2 / (2 * ε)) := mul_le_mul_of_nonneg_left hI hε.le
      _ = ε * M + δ / 4 := by rw [hη2]; field_simp; ring
      _ < δ := by linarith
  have := hphi.const_mul (2 * π)
  rw [mul_zero] at this
  refine this.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  rw [(plancherel_G hO (by linarith : (1 : ℝ) / 4 < 1 / 4 + ε)).2]
  ring

/-- `|P(σ+it)|² ≤ K/(1+t²)` for `σ ≤ 1/2`, with `K = 4 (2 + |2γ−1|)²`. -/
lemma norm_P_sq_le {σ t : ℝ} (hσ : σ ≤ 1 / 2) :
    ‖P (σ + t * I)‖ ^ 2 ≤
      4 * (2 + ‖(2 * (eulerMascheroniConstant : ℂ) - 1)‖) ^ 2 * (1 + t ^ 2)⁻¹ := by
  set A : ℝ := ‖(2 * (eulerMascheroniConstant : ℂ) - 1)‖
  set w : ℝ := ‖(σ : ℂ) + t * I - 1‖
  have hw2 : w ^ 2 = (σ - 1) ^ 2 + t ^ 2 := by
    simp only [w, Complex.sq_norm, Complex.normSq_apply]
    simp; ring
  have hw0 : 0 ≤ w := norm_nonneg _
  have hw4 : (1 + t ^ 2) / 4 ≤ w ^ 2 := by rw [hw2]; nlinarith
  have hwh : 1 / 2 ≤ w := by nlinarith
  have hwpos : 0 < w := by linarith
  have hA : 0 ≤ A := norm_nonneg _
  have hP : ‖P (σ + t * I)‖ ≤ (2 + A) / w := by
    unfold P
    calc ‖1 / ((σ : ℂ) + t * I - 1) ^ 2 + (2 * (eulerMascheroniConstant : ℂ) - 1) /
          ((σ : ℂ) + t * I - 1)‖
        ≤ ‖1 / ((σ : ℂ) + t * I - 1) ^ 2‖ + ‖(2 * (eulerMascheroniConstant : ℂ) - 1) /
          ((σ : ℂ) + t * I - 1)‖ := norm_add_le _ _
      _ = 1 / w ^ 2 + A / w := by rw [norm_div, norm_div, norm_one, norm_pow]
      _ ≤ (2 + A) / w := by
          rw [add_div]
          have : 1 / w ^ 2 ≤ 2 / w := by
            rw [div_le_div_iff₀ (by positivity) hwpos]; nlinarith
          linarith
  calc ‖P (σ + t * I)‖ ^ 2 ≤ ((2 + A) / w) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hP 2
    _ = (2 + A) ^ 2 / w ^ 2 := by rw [div_pow]
    _ ≤ (2 + A) ^ 2 / ((1 + t ^ 2) / 4) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hw4
    _ = 4 * (2 + A) ^ 2 * (1 + t ^ 2)⁻¹ := by field_simp

/-- The lower bound that rungs D2-D4 must prove: `ε ∫ |ζ(1/4+ε+it)|⁴/|1/4+ε+it|² dt ≥ c > 0` for small `ε > 0`,
asked only when the integrand is integrable. -/
def LowerBoundD : Prop :=
  ∃ c > (0 : ℝ), ∀ᶠ ε : ℝ in 𝓝[>] 0,
    Integrable (fun t : ℝ => ‖riemannZeta (1 / 4 + (ε : ℂ) + t * I) ^ 2 / (1 / 4 + (ε : ℂ) + t * I)‖ ^ 2) →
      c ≤ ε * ∫ t : ℝ, ‖riemannZeta (1 / 4 + (ε : ℂ) + t * I) ^ 2 / (1 / 4 + (ε : ℂ) + t * I)‖ ^ 2

/-- The plan's unconditional form of the lower bound implies `LowerBoundD`. -/
lemma lowerBoundD_of_unconditional
    (h : ∃ c > (0 : ℝ), ∀ᶠ ε : ℝ in 𝓝[>] 0,
      c ≤ ε * ∫ t : ℝ, ‖riemannZeta (1 / 4 + (ε : ℂ) + t * I) ^ 2 / (1 / 4 + (ε : ℂ) + t * I)‖ ^ 2) :
    LowerBoundD := by
  obtain ⟨c, hc, hev⟩ := h
  exact ⟨c, hc, hev.mono fun _ h _ => h⟩

lemma line_ne {ε t : ℝ} (hε : 0 < ε) (hε' : ε < 1 / 4) :
    (1 / 4 + ε + t * I : ℂ) ≠ 0 ∧ (1 / 4 + ε + t * I : ℂ) ≠ 1 := by
  constructor <;> intro h <;> have := congrArg Complex.re h <;> simp at this <;> linarith

/-- **Item 6 (rung D1's deliverable).** `LowerBoundD` implies formal-conjectures' `divisor_error_hardy`
statement. -/
theorem divisor_error_hardy_of_lowerBound (hL : LowerBoundD) :
    ¬ (divisorError =o[atTop] fun x => x ^ ((1 : ℝ) / 4)) := by
  intro ho
  have hO : QuarterBigO := ho.isBigO
  obtain ⟨c, hc, hev⟩ := hL
  set A : ℝ := ‖(2 * (eulerMascheroniConstant : ℂ) - 1)‖
  set K : ℝ := 4 * (2 + A) ^ 2
  have hT := tendsto_eps_mul_integral ho
  have hT2 : Tendsto (fun ε : ℝ => 2 * (ε * ∫ t : ℝ, ‖G (((1 / 4 + ε : ℝ)) + t * I)‖ ^ 2) +
      2 * K * π * ε) (𝓝[>] 0) (𝓝 0) := by
    have h2 : Tendsto (fun ε : ℝ => 2 * K * π * ε) (𝓝[>] 0) (𝓝 0) := by
      have := (tendsto_id (x := 𝓝[>] (0 : ℝ))).mono_right nhdsWithin_le_nhds |>.const_mul (2 * K * π)
      simpa using this
    simpa using (hT.const_mul 2).add h2
  have hsmall := hT2.eventually_lt_const hc
  have hpos : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε ∧ ε < 1 / 4 :=
    (eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)).and
      (nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num)))
  obtain ⟨ε, hε1, hε2, hε0, hε14⟩ := (hev.and (hsmall.and hpos)).exists
  have hε2' : 2 * (ε * ∫ t : ℝ, ‖G (((1 / 4 + ε : ℝ)) + t * I)‖ ^ 2) + 2 * K * π * ε < c := hε2
  set Z : ℝ → ℝ := fun t => ‖riemannZeta (1 / 4 + (ε : ℂ) + t * I) ^ 2 / (1 / 4 + (ε : ℂ) + t * I)‖ ^ 2
  have hσ : (1 : ℝ) / 4 < 1 / 4 + ε := by linarith
  obtain ⟨hGi, -⟩ := plancherel_G hO hσ
  have hs : ∀ t : ℝ, ((1 / 4 + ε : ℝ) : ℂ) + t * I = 1 / 4 + ε + t * I := fun t => by push_cast; ring
  have key : ∀ t : ℝ, t ≠ 0 →
      Z t ≤ 2 * ‖G (((1 / 4 + ε : ℝ)) + t * I)‖ ^ 2 + 2 * (K * (1 + t ^ 2)⁻¹) := by
    intro t ht
    have hre : 1 / 4 < (((1 / 4 + ε : ℝ) : ℂ) + t * I).re := by simp; linarith
    have him : (((1 / 4 + ε : ℝ) : ℂ) + t * I).im ≠ 0 := by simpa using ht
    have hGe := G_eq_of_im_ne_zero hO hre him
    have hZ : riemannZeta (1 / 4 + (ε : ℂ) + t * I) ^ 2 / (1 / 4 + (ε : ℂ) + t * I) =
        G (((1 / 4 + ε : ℝ)) + t * I) + P (((1 / 4 + ε : ℝ)) + t * I) := by
      rw [← hs t, hGe]; ring
    have hPb := norm_P_sq_le (σ := 1 / 4 + ε) (t := t) (by linarith)
    have hK : K * (1 + t ^ 2)⁻¹ = 4 * (2 + A) ^ 2 * (1 + t ^ 2)⁻¹ := rfl
    simp only [Z, hZ]
    set g := ‖G (((1 / 4 + ε : ℝ)) + t * I)‖
    set p := ‖P (((1 / 4 + ε : ℝ)) + t * I)‖
    have hadd : ‖G (((1 / 4 + ε : ℝ)) + t * I) + P (((1 / 4 + ε : ℝ)) + t * I)‖ ≤ g + p :=
      norm_add_le _ _
    have h0 : 0 ≤ g := norm_nonneg _
    have h1 : 0 ≤ p := norm_nonneg _
    have h2 : ‖G (((1 / 4 + ε : ℝ)) + t * I) + P (((1 / 4 + ε : ℝ)) + t * I)‖ ^ 2 ≤ (g + p) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hadd 2
    nlinarith [sq_nonneg (g - p)]
  have hZc : Continuous Z := by
    have hsc : Continuous fun t : ℝ => (1 / 4 + ε + t * I : ℂ) := by fun_prop
    have hζ : Continuous fun t : ℝ => riemannZeta (1 / 4 + ε + t * I) := by
      refine continuous_iff_continuousAt.mpr fun t => ?_
      exact ContinuousAt.comp (g := riemannZeta) (f := fun t : ℝ => (1 / 4 + ε + t * I : ℂ))
        (differentiableAt_riemannZeta (line_ne hε0 hε14).2).continuousAt hsc.continuousAt
    exact ((hζ.pow 2).div hsc fun t => (line_ne hε0 hε14).1).norm.pow 2
  have hmaj : Integrable fun t : ℝ =>
      2 * ‖G (((1 / 4 + ε : ℝ)) + t * I)‖ ^ 2 + 2 * (K * (1 + t ^ 2)⁻¹) :=
    (hGi.const_mul 2).add ((integrable_inv_one_add_sq.const_mul K).const_mul 2)
  have hae : ∀ᵐ t ∂(volume : Measure ℝ),
      Z t ≤ 2 * ‖G (((1 / 4 + ε : ℝ)) + t * I)‖ ^ 2 + 2 * (K * (1 + t ^ 2)⁻¹) :=
    (Measure.ae_ne volume 0).mono fun t ht => key t ht
  have hZi : Integrable Z := hmaj.mono' hZc.aestronglyMeasurable
    (hae.mono fun t ht => by rw [Real.norm_of_nonneg (by positivity)]; exact ht)
  have hle : ∫ t, Z t ≤ 2 * (∫ t : ℝ, ‖G (((1 / 4 + ε : ℝ)) + t * I)‖ ^ 2) + 2 * K * π := by
    have := integral_mono_of_nonneg (Eventually.of_forall fun t => by positivity) hmaj hae
    rw [integral_add (hGi.const_mul 2) ((integrable_inv_one_add_sq.const_mul K).const_mul 2),
      integral_const_mul, integral_const_mul, integral_const_mul, integral_univ_inv_one_add_sq] at this
    linarith
  have hc' := hε1 hZi
  have : ε * ∫ t, Z t ≤ ε * (2 * (∫ t : ℝ, ‖G (((1 / 4 + ε : ℝ)) + t * I)‖ ^ 2) + 2 * K * π) :=
    mul_le_mul_of_nonneg_left hle hε0.le
  have hcZ : c ≤ ε * ∫ t, Z t := hc'
  nlinarith

end DirichletDivisorProblem.HardyD1
