import DbnConverse.HeatFlowNormalise
import DbnConverse.DobnerSeries

/-!
# Heat-flow rung D4d-6b-1: the Gaussian contour shift to `Im = T'` (HB eq (shifted-heat))

R. Hakimoglu-Brown, arXiv:2610.12803 (not refereed; main.tex sha256 143b57ba…), main.tex:396-410: before applying
Polymath Prop 6.2 on the line `Im s = T' = T + πt/8`, HB shift the Gaussian average defining `R_{t,N}` up by
`iπ√t/8`. With `η = iπ/4`:

    `R_{t,N}(σ + iT) = e^{−tη²/4} π^{−1/2} ∫ e^{−v²} e^{−√t v η} R₀_N(σ + √t v + iT') dv`.

PROVED here (no hypotheses):

* `integral_shift` — a generic horizontal contour shift `∫ F(v) dv = ∫ F(v + ih) dv` for `F` holomorphic on the closed
  strip `0 ≤ Im ≤ h` and dominated there by one integrable `M` with `M → 0` at `±∞` (rectangle theorem
  `integral_boundary_rect_eq_zero_of_differentiableOn`).
* `gaussAvg_shift` — the Gaussian average of any `g` holomorphic on `Im ∈ [Im s, Im s + πt/8]` with one sub-Gaussian
  exponent bounding it on the whole strip satisfies the shifted-heat identity.
* `differentiable_IN` — `s ↦ I_N(s)` is entire (differentiation under the integral sign; the `τ`-profile
  `e^{−πτ²+B|τ|}` dominates `log w · w^{−s}…` on a unit ball).
* `differentiableOn_R0` — `R₀_N` is holomorphic on `Im s > 0`.
* `norm_R0_strip` — `‖R₀_N(p)‖ ≤ exp(Gs N B |Re p|)` for `2 ≤ A ≤ Im p ≤ B` (uniform in the strip), `Gs` explicit.
* `Rt_shift` — **HB (shifted-heat)** for `R_{t,N}`, every `t > 0`, `N`, `σ`, `T ≥ 2`.
* `Rt_shift_Tp` — the same in the notation of `RemainderR`: `T = x/2`, `T' = Tp t x`, the integrand at
  `u + iT'` with `u = σ + √t v` real, as `AriasRS` needs it.
-/

open Complex MeasureTheory Set Filter Topology Metric
open scoped Real Interval

noncomputable section

namespace DbnConverse.HeatFlow.Shift

open DbnConverse.HeatFlow.Approx DbnConverse.HeatFlow.SubGaussian

/-! ### A generic horizontal contour shift -/

/-- The closed horizontal strip `0 ≤ Im z ≤ h`. -/
abbrev strip (h : ℝ) : Set ℂ := {z : ℂ | z.im ∈ Icc 0 h}

/-- **Horizontal contour shift.** -/
theorem integral_shift {F : ℂ → ℂ} {h : ℝ} (hh : 0 ≤ h) (hF : DifferentiableOn ℂ F (strip h))
    {M : ℝ → ℝ} (hM : Integrable M) (hMt : Tendsto M atTop (𝓝 0)) (hMb : Tendsto M atBot (𝓝 0))
    (hFM : ∀ y ∈ Icc 0 h, ∀ v : ℝ, ‖F (v + y * I)‖ ≤ M v) :
    ∫ v : ℝ, F (v + (0 : ℝ) * I) = ∫ v : ℝ, F (v + h * I) := by
  have hcont : ∀ y ∈ Icc 0 h, Continuous fun v : ℝ => F (v + y * I) := fun y hy =>
    hF.continuousOn.comp_continuous (by fun_prop) (fun v => by simpa [strip] using hy)
  have hint : ∀ y ∈ Icc 0 h, Integrable fun v : ℝ => F (v + y * I) := fun y hy =>
    hM.mono' (hcont y hy).aestronglyMeasurable (Eventually.of_forall fun v => hFM y hy v)
  have hside : ∀ V : ℝ, ‖∫ y in (0 : ℝ)..h, F (V + y * I)‖ ≤ M V * |h - 0| := fun V =>
    intervalIntegral.norm_integral_le_of_norm_le_const fun y hy => by
      rw [uIoc_of_le hh] at hy; exact hFM y ⟨hy.1.le, hy.2⟩ V
  have hrect : ∀ V : ℝ, (∫ x in (-V)..V, F (x + (0 : ℝ) * I)) - (∫ x in (-V)..V, F (x + h * I)) +
      I • (∫ y in (0 : ℝ)..h, F (V + y * I)) - I • (∫ y in (0 : ℝ)..h, F ((-V : ℝ) + y * I)) = 0 := by
    intro V
    have hsub : [[(((-V : ℝ) : ℂ)).re, ((V : ℂ) + h * I).re]] ×ℂ [[(((-V : ℝ) : ℂ)).im, ((V : ℂ) + h * I).im]]
        ⊆ strip h := by
      intro z hz
      rw [mem_reProdIm] at hz
      have h2 := hz.2
      simp only [ofReal_im, add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero, add_zero,
        zero_add] at h2
      rw [uIcc_of_le hh] at h2
      exact h2
    have := integral_boundary_rect_eq_zero_of_differentiableOn F ((-V : ℝ) : ℂ) ((V : ℂ) + h * I) (hF.mono hsub)
    simpa using this
  have hlim : Tendsto (fun V : ℝ => (∫ x in (-V)..V, F (x + (0 : ℝ) * I)) - (∫ x in (-V)..V, F (x + h * I)) +
      I • (∫ y in (0 : ℝ)..h, F (V + y * I)) - I • (∫ y in (0 : ℝ)..h, F ((-V : ℝ) + y * I))) atTop
      (𝓝 ((∫ v : ℝ, F (v + (0 : ℝ) * I)) - (∫ v : ℝ, F (v + h * I)) + I • (0 : ℂ) - I • (0 : ℂ))) := by
    have h0 := intervalIntegral_tendsto_integral (hint 0 ⟨le_rfl, hh⟩) tendsto_neg_atTop_atBot tendsto_id
    have h1 := intervalIntegral_tendsto_integral (hint h ⟨hh, le_rfl⟩) tendsto_neg_atTop_atBot tendsto_id
    have hs1 : Tendsto (fun V : ℝ => ∫ y in (0 : ℝ)..h, F (V + y * I)) atTop (𝓝 0) := by
      refine squeeze_zero_norm hside ?_
      simpa using hMt.mul_const |h - 0|
    have hs2 : Tendsto (fun V : ℝ => ∫ y in (0 : ℝ)..h, F ((-V : ℝ) + y * I)) atTop (𝓝 0) := by
      refine squeeze_zero_norm (fun V => hside (-V)) ?_
      simpa using (hMb.comp tendsto_neg_atTop_atBot).mul_const |h - 0|
    exact ((h0.sub h1).add (hs1.const_smul I)).sub (hs2.const_smul I)
  have := tendsto_nhds_unique (hlim.congr (fun V => hrect V)) tendsto_const_nhds
  simp only [smul_zero, add_zero, sub_zero] at this
  exact sub_eq_zero.1 this

/-! ### The shifted Gaussian average -/

lemma integrable_halfGauss : Integrable fun v : ℝ => Real.exp (-(1 / 2) * v ^ 2) :=
  integrable_exp_neg_mul_sq (by norm_num)

lemma tendsto_halfGauss_atTop : Tendsto (fun v : ℝ => Real.exp (-(1 / 2) * v ^ 2)) atTop (𝓝 0) :=
  (Dobner.tendsto_gauss_atTop one_pos 0).congr fun v => by congr 1; ring

lemma tendsto_halfGauss_atBot : Tendsto (fun v : ℝ => Real.exp (-(1 / 2) * v ^ 2)) atBot (𝓝 0) :=
  (Dobner.tendsto_gauss_atBot one_pos 0).congr fun v => by congr 1; ring

/-- `‖e^{−(v+iy)²}‖ = e^{−v²+y²}`. -/
lemma norm_gauss_shift (v y : ℝ) : ‖cexp (-((v : ℂ) + y * I) ^ 2)‖ = Real.exp (-v ^ 2 + y ^ 2) := by
  rw [Complex.norm_exp]; congr 1
  simp [sq]; ring

/-- `e^{−(v + ih)²} = e^{h²} e^{−v²} e^{−2hv·i}`. -/
lemma gauss_shift_eq (v h : ℝ) :
    cexp (-((v : ℂ) + h * I) ^ 2) = cexp ((h : ℂ) ^ 2) * (cexp (-(v : ℂ) ^ 2) * cexp (-(2 * h * v : ℂ) * I)) := by
  rw [← Complex.exp_add, ← Complex.exp_add]; congr 1
  linear_combination (-(h : ℂ) ^ 2) * I_sq

/-- **The shifted-heat identity for a general `g`** (HB main.tex:396-410). `η = iπ/4`, so
`e^{−tη²/4} = e^{tπ²/64}` and `e^{−√t vη} = e^{−iπ√t v/4}`. -/
theorem gaussAvg_shift {t : ℝ} (ht : 0 < t) (g : ℂ → ℂ) (s : ℂ)
    (hg : DifferentiableOn ℂ g {p : ℂ | p.im ∈ Icc s.im (s.im + π * t / 8)})
    {G : ℝ → ℝ} (hG : SlowE G)
    (hgG : ∀ y ∈ Icc (0 : ℝ) (π * t / 8), ∀ v : ℝ, ‖g (s + (Real.sqrt t : ℂ) * v + y * I)‖ ≤ Real.exp (G v)) :
    gaussAvg t g s = cexp (-(t * (π / 4 * I) ^ 2 / 4)) * (((Real.sqrt π : ℝ) : ℂ)⁻¹ *
      ∫ v : ℝ, cexp (-(v : ℂ) ^ 2) * cexp (-((Real.sqrt t : ℂ) * v * (π / 4 * I))) *
        g (s + (Real.sqrt t : ℂ) * v + (π * t / 8 : ℝ) * I)) := by
  set r := Real.sqrt t with hr
  have hr0 : 0 < r := Real.sqrt_pos.2 ht
  have hrr : r * r = t := Real.mul_self_sqrt ht.le
  set h := π * r / 8 with hhdef
  have hh : 0 ≤ h := by positivity
  have hrh : r * h = π * t / 8 := by rw [hhdef, ← hrr]; ring
  set F : ℂ → ℂ := fun z => cexp (-z ^ 2) * g (s + (r : ℂ) * z) with hF
  -- holomorphy on the strip
  have hFd : DifferentiableOn ℂ F (strip h) := by
    have hmap : MapsTo (fun z : ℂ => s + (r : ℂ) * z) (strip h) {p : ℂ | p.im ∈ Icc s.im (s.im + π * t / 8)} := by
      intro z hz
      simp only [strip, mem_ofPred_eq, mem_Icc] at hz ⊢
      have him : (s + (r : ℂ) * z).im = s.im + r * z.im := by simp
      rw [him]
      constructor
      · nlinarith
      · nlinarith
    have h1 : DifferentiableOn ℂ (fun z : ℂ => g (s + (r : ℂ) * z)) (strip h) :=
      hg.comp (by fun_prop : Differentiable ℂ fun z : ℂ => s + (r : ℂ) * z).differentiableOn hmap
    exact (by fun_prop : Differentiable ℂ fun z : ℂ => cexp (-z ^ 2)).differentiableOn.mul h1
  -- the dominating function
  obtain ⟨C, hC⟩ := hG (1 / 2) (by norm_num)
  set M : ℝ → ℝ := fun v => Real.exp (h ^ 2 + C) * Real.exp (-(1 / 2) * v ^ 2) with hM
  have hFM : ∀ y ∈ Icc 0 h, ∀ v : ℝ, ‖F (v + y * I)‖ ≤ M v := by
    intro y hy v
    have hy' : r * y ∈ Icc (0 : ℝ) (π * t / 8) := ⟨by nlinarith [hy.1], by rw [← hrh]; nlinarith [hy.2]⟩
    have hpt : s + (r : ℂ) * ((v : ℂ) + y * I) = s + (r : ℂ) * v + ((r * y : ℝ) : ℂ) * I := by push_cast; ring
    simp only [hF]
    rw [norm_mul, norm_gauss_shift, hpt]
    have hgv := (hgG (r * y) hy' v).trans (Real.exp_le_exp.2 (hC v))
    have hy2 : y ^ 2 ≤ h ^ 2 := by nlinarith [hy.1, hy.2]
    calc Real.exp (-v ^ 2 + y ^ 2) * ‖g (s + (r : ℂ) * v + ((r * y : ℝ) : ℂ) * I)‖
        ≤ Real.exp (-v ^ 2 + h ^ 2) * Real.exp (1 / 2 * v ^ 2 + C) :=
          mul_le_mul (Real.exp_le_exp.2 (by linarith)) hgv (norm_nonneg _) (Real.exp_pos _).le
      _ = M v := by simp only [hM]; rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  have hshift := integral_shift hh hFd (integrable_halfGauss.const_mul _)
    (by simpa using tendsto_halfGauss_atTop.const_mul (Real.exp (h ^ 2 + C)))
    (by simpa using tendsto_halfGauss_atBot.const_mul (Real.exp (h ^ 2 + C))) hFM
  -- rewrite both sides
  have hL : (∫ v : ℝ, F (v + (0 : ℝ) * I)) = ∫ v : ℝ, cexp (-(v : ℂ) ^ 2) * g (s + (r : ℂ) * v) := by
    congr 1; funext v; simp [hF]
  have hR : (∫ v : ℝ, F (v + h * I)) = cexp ((h : ℂ) ^ 2) * ∫ v : ℝ, cexp (-(v : ℂ) ^ 2) *
      cexp (-((r : ℂ) * v * (π / 4 * I))) * g (s + (r : ℂ) * v + (π * t / 8 : ℝ) * I) := by
    rw [← integral_const_mul]; congr 1; funext v
    simp only [hF]
    rw [gauss_shift_eq]
    have e1 : s + (r : ℂ) * ((v : ℂ) + h * I) = s + (r : ℂ) * v + (π * t / 8 : ℝ) * I := by
      rw [← hrh]; push_cast; ring
    have e2 : (-(2 * h * v : ℂ) * I) = -((r : ℂ) * v * (π / 4 * I)) := by
      rw [hhdef]; push_cast; ring
    rw [e1, e2]; ring
  have hexp : cexp ((h : ℂ) ^ 2) = cexp (-(t * (π / 4 * I) ^ 2 / 4)) := by
    congr 1
    have : (h : ℂ) ^ 2 = ((h ^ 2 : ℝ) : ℂ) := by push_cast; ring
    rw [this, hhdef, show (π * r / 8) ^ 2 = π ^ 2 * (r * r) / 64 by ring, hrr]
    push_cast
    linear_combination ((t : ℂ) * π ^ 2 / 64) * I_sq
  unfold gaussAvg
  rw [hL] at hshift
  rw [hshift, hR, hexp]
  ring

/-! ### `I_N` is entire -/

/-- `‖log w‖ ≤ |log ‖w‖| + π`. -/
lemma norm_log_le (w : ℂ) : ‖Complex.log w‖ ≤ |Real.log ‖w‖| + π := by
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  rw [Complex.log_re, Complex.log_im]
  linarith [Complex.abs_arg_le_pi w]

/-- The `s`-derivative of the Riemann–Siegel kernel. -/
lemma hasDerivAt_rsKer {w : ℂ} (hw : w ≠ 0) (s : ℂ) :
    HasDerivAt (fun s => rsKer s w) (-(Complex.log w) * rsKer s w) s := by
  have h1 : HasDerivAt (fun s : ℂ => -s) (-1) s := (hasDerivAt_id s).neg
  have h2 := h1.const_cpow (c := w) (Or.inl hw)
  have h3 := (h2.mul_const (cexp (π * I * w ^ 2))).div_const (cexp (π * I * w) - cexp (-(π * I * w)))
  unfold rsKer
  convert h3 using 1
  ring

lemma measurable_rsKer (N : ℕ) (s : ℂ) : Measurable fun τ : ℝ => rsKer s (wL N τ) := by
  unfold rsKer wL; fun_prop

lemma measurable_rsKer' (N : ℕ) (s : ℂ) :
    Measurable fun τ : ℝ => -(Complex.log (wL N τ)) * rsKer s (wL N τ) := by
  unfold rsKer wL; fun_prop

/-- `(c + 2|τ|) e^{−πτ²+B|τ|} ≤ (c + 1) e^{−πτ²+(B+2)|τ|}`. -/
lemma lin_prof_le {c : ℝ} (hc : 0 ≤ c) (B τ : ℝ) :
    (c + 2 * |τ|) * prof B τ ≤ (c + 1) * prof (B + 2) τ := by
  have he : prof (B + 2) τ = prof B τ * Real.exp (2 * |τ|) := by
    simp only [prof]; rw [← Real.exp_add]; congr 1; ring
  rw [he]
  have h1 := Real.add_one_le_exp (2 * |τ|)
  have hp : 0 < prof B τ := Real.exp_pos _
  have : c + 2 * |τ| ≤ (c + 1) * Real.exp (2 * |τ|) := by
    have := abs_nonneg τ; nlinarith
  nlinarith

/-- **`s ↦ I_N(s)` has a derivative everywhere** (differentiation under the integral sign). -/
theorem hasDerivAt_IN_integral (N : ℕ) (s₀ : ℂ) :
    HasDerivAt (fun s => ∫ τ : ℝ, rsKer s (wL N τ))
      (∫ τ : ℝ, -(Complex.log (wL N τ)) * rsKer s₀ (wL N τ)) s₀ := by
  set R : ℝ := ‖s₀‖ + 1
  have hR : 0 ≤ R := by positivity
  set KR : ℝ := π * R + R * Real.log 3 + (1 + ((N : ℝ) + 1 / 2)) + R * Real.log (1 + R)
  set c : ℝ := Real.log 3 + π + ((N : ℝ) + 1 / 2)
  have hc : 0 ≤ c := by have := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 3); positivity
  set bound : ℝ → ℝ := fun τ => 1 / 2 * Real.exp KR * ((c + 1) * prof (BN N + 2) τ)
  have hKp : ∀ s ∈ ball s₀ 1, Kp N s ≤ KR := by
    intro s hs
    have hs' : ‖s‖ ≤ R := by
      have := norm_le_norm_add_norm_sub' s s₀
      rw [mem_ball, dist_eq_norm] at hs
      simp only [R]; linarith
    have hre : |s.re| ≤ R := (Complex.abs_re_le_norm s).trans hs'
    have him : |s.im| ≤ R := (Complex.abs_im_le_norm s).trans hs'
    have hl3 : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
    have h1 : |s.re| * Real.log (1 + |s.re|) ≤ R * Real.log (1 + R) :=
      mul_le_mul hre (Real.log_le_log (by positivity) (by linarith)) (Real.log_nonneg (by
        have := abs_nonneg s.re; linarith)) hR
    simp only [Kp, KR]
    nlinarith [Real.pi_pos, abs_nonneg s.im, abs_nonneg s.re]
  have hlogw : ∀ τ : ℝ, ‖Complex.log (wL N τ)‖ ≤ c + 2 * |τ| := by
    intro τ
    refine (norm_log_le _).trans ?_
    have h := abs_log_norm_wL N τ
    have h2 : Real.log (1 + ((N : ℝ) + 1 / 2 + 2 * |τ|)) ≤ (N : ℝ) + 1 / 2 + 2 * |τ| := by
      have := Real.log_le_sub_one_of_pos (show 0 < 1 + ((N : ℝ) + 1 / 2 + 2 * |τ|) by positivity)
      linarith
    simp only [c]; linarith
  have hbd : ∀ τ : ℝ, ∀ s ∈ ball s₀ 1, ‖-(Complex.log (wL N τ)) * rsKer s (wL N τ)‖ ≤ bound τ := by
    intro τ s hs
    rw [norm_mul, norm_neg]
    have hk := norm_rsKer_le N s τ
    have hE : Real.exp (Kp N s) ≤ Real.exp KR := Real.exp_le_exp.2 (hKp s hs)
    have hp : 0 ≤ prof (BN N) τ := (Real.exp_pos _).le
    calc ‖Complex.log (wL N τ)‖ * ‖rsKer s (wL N τ)‖
        ≤ (c + 2 * |τ|) * (1 / 2 * Real.exp KR * prof (BN N) τ) := by
          apply mul_le_mul (hlogw τ) (hk.trans ?_) (norm_nonneg _) (by positivity)
          gcongr
      _ = 1 / 2 * Real.exp KR * ((c + 2 * |τ|) * prof (BN N) τ) := by ring
      _ ≤ bound τ := by
          simp only [bound]
          exact mul_le_mul_of_nonneg_left (lin_prof_le hc _ τ) (by positivity)
  have hbi : Integrable bound := ((integrable_prof (BN N + 2)).const_mul (c + 1)).const_mul _
  have hint0 : Integrable fun τ : ℝ => rsKer s₀ (wL N τ) :=
    ((integrable_prof (BN N)).const_mul (1 / 2 * Real.exp (Kp N s₀))).mono'
      (measurable_rsKer N s₀).aestronglyMeasurable (Eventually.of_forall fun τ => norm_rsKer_le N s₀ τ)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume) (ball_mem_nhds s₀ zero_lt_one)
    (Eventually.of_forall fun s => (measurable_rsKer N s).aestronglyMeasurable) hint0
    (measurable_rsKer' N s₀).aestronglyMeasurable (Eventually.of_forall fun τ s hs => hbd τ s hs) hbi
    (Eventually.of_forall fun τ s _ => hasDerivAt_rsKer (wL_ne_zero N τ) s)).2

/-- **`I_N` is entire.** -/
theorem differentiable_IN (N : ℕ) : Differentiable ℂ (IN N) := fun s₀ => by
  have h := ((hasDerivAt_IN_integral N s₀).const_mul (-cexp (π / 4 * I))).differentiableAt
  exact h

/-- `𝓜` is holomorphic off the real axis. -/
lemma differentiableAt_Mcal {p : ℂ} (hp : p.im ≠ 0) : DifferentiableAt ℂ Mcal p := by
  have hG : DifferentiableAt ℂ (fun p : ℂ => Gamma (p / 2)) p := by
    refine (Complex.differentiableAt_Gamma _ fun m h => ?_).comp p (by fun_prop)
    have := congrArg Complex.im h
    simp at this
    exact hp this
  have hpi : DifferentiableAt ℂ (fun p : ℂ => (π : ℂ) ^ (-p / 2)) p :=
    (by fun_prop : DifferentiableAt ℂ (fun p : ℂ => -p / 2) p).const_cpow
      (Or.inl (by exact_mod_cast Real.pi_pos.ne'))
  have hpoly : DifferentiableAt ℂ (fun p : ℂ => p * (p - 1) / 16) p := by fun_prop
  exact (hpoly.mul hpi).mul hG

/-- **`R₀_N` is holomorphic on the upper half-plane.** -/
theorem differentiableOn_R0 (N : ℕ) : DifferentiableOn ℂ (R0 N) {p : ℂ | 0 < p.im} := fun p hp =>
  ((differentiableAt_Mcal (ne_of_gt hp)).mul (differentiable_IN N p)).differentiableWithinAt

/-! ### A bound for `R₀_N` uniform on a horizontal strip -/

/-- The exponent `G(u)`, `u = |Re p|`, for `2 ≤ Im p ≤ B`. -/
def Gs (N : ℕ) (B u : ℝ) : ℝ :=
  (2 * B + Real.log B + π * B / 2 + Real.log (2 * π) / 2 + 1 + π * B + ((N : ℝ) + 3 / 2) + JN N) +
    (3 + Real.log π + Real.log B + Real.log 3) * u + 3 / 2 * (u * Real.log (1 + u))

lemma Gs_mono (N : ℕ) {B : ℝ} (hB : 1 ≤ B) {u u' : ℝ} (hu : 0 ≤ u) (huu : u ≤ u') : Gs N B u ≤ Gs N B u' := by
  have hlB := Real.log_nonneg hB
  have hlπ := Real.log_nonneg (by linarith [Real.pi_gt_three] : (1 : ℝ) ≤ π)
  have hl3 := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 3)
  have h1 : u * Real.log (1 + u) ≤ u' * Real.log (1 + u') :=
    mul_le_mul huu (Real.log_le_log (by linarith) (by linarith)) (Real.log_nonneg (by linarith)) (by linarith)
  simp only [Gs]
  nlinarith

/-- **Uniform strip bound**: for `2 ≤ A ≤ Im p ≤ B`, `‖R₀_N(p)‖ ≤ exp(Gs N B |Re p|)`. -/
theorem norm_R0_strip (N : ℕ) {A B : ℝ} (hA : 2 ≤ A) {p : ℂ} (hp1 : A ≤ p.im) (hp2 : p.im ≤ B) :
    ‖R0 N p‖ ≤ Real.exp (Gs N B |p.re|) := by
  set u := |p.re| with hu
  have hu0 : 0 ≤ u := abs_nonneg _
  have hB : 2 ≤ B := by linarith
  have hlB : 0 ≤ Real.log B := Real.log_nonneg (by linarith)
  have hl1u : Real.log (1 + u) ≤ u := by
    have := Real.log_le_sub_one_of_pos (show 0 < 1 + u by linarith); linarith
  have hl1u0 : 0 ≤ Real.log (1 + u) := Real.log_nonneg (by linarith)
  have himabs : |p.im| = p.im := abs_of_pos (by linarith)
  -- (1) the polynomial
  have a1 : ‖p * (p - 1) / 16‖ ≤ Real.exp (2 * (u + B)) := by
    set x := ‖p‖
    have hx : 0 ≤ x := norm_nonneg _
    have hxle : x ≤ u + B := by
      have := Complex.norm_le_abs_re_add_abs_im p
      rw [himabs] at this; linarith
    have h1 : ‖p * (p - 1) / 16‖ ≤ x * (x + 1) := by
      rw [norm_div, norm_mul, Complex.norm_ofNat]
      have : ‖p - 1‖ ≤ x + 1 := (norm_sub_le _ _).trans (by simp [x])
      have := mul_le_mul_of_nonneg_left this hx
      have : 0 ≤ x * ‖p - 1‖ := by positivity
      linarith [div_le_self this (by norm_num : (1 : ℝ) ≤ 16)]
    have h2 : x * (x + 1) ≤ Real.exp x * Real.exp x := by
      have b1 : x ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
      have b2 : x + 1 ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
      exact mul_le_mul b1 b2 (by linarith) (Real.exp_pos _).le
    rw [← Real.exp_add] at h2
    have h3 : Real.exp (x + x) ≤ Real.exp (2 * (u + B)) := Real.exp_le_exp.2 (by linarith)
    linarith
  -- (2) the power of π
  have a2 : ‖(π : ℂ) ^ (-p / 2)‖ ≤ Real.exp (Real.log π * u) := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos Real.pi_pos, Real.rpow_def_of_pos Real.pi_pos]
    apply Real.exp_le_exp.2
    have hl : 0 ≤ Real.log π := Real.log_nonneg (by linarith [Real.pi_gt_three])
    have hre : (-p / 2).re = -p.re / 2 := by simp
    rw [hre]
    have h2 : -p.re / 2 ≤ u := by have := neg_le_abs p.re; linarith
    exact mul_le_mul_of_nonneg_left h2 hl
  -- (3) Γ(p/2)
  have a3 : ‖Gamma (p / 2)‖ ≤ Real.exp (Real.log B + u * Real.log B + u + u * Real.log (1 + u) / 2 +
      π * B / 2 + Real.log (2 * π) / 2 + 1) := by
    set w := p / 2
    have hwim : w.im = p.im / 2 := by simp [w]
    have hwre : |w.re| = u / 2 := by simp [w, hu, abs_div]
    have hw1 : 1 ≤ |w.im| := by rw [hwim, abs_of_pos (by linarith)]; linarith
    have hwB : |w.im| ≤ B / 2 := by rw [hwim, abs_of_pos (by linarith)]; linarith
    have hw : w.im ≠ 0 := fun h => by rw [h, abs_zero] at hw1; linarith
    refine (norm_Gamma_le hw).trans (Real.exp_le_exp.2 ?_)
    have hn1 : 1 ≤ ‖w‖ := hw1.trans (Complex.abs_im_le_norm w)
    have hn2 : ‖w‖ ≤ B * (1 + u) := by
      have := Complex.norm_le_abs_re_add_abs_im w; nlinarith
    have hlog0 : 0 ≤ Real.log ‖w‖ := Real.log_nonneg hn1
    have hlog : |Real.log ‖w‖| ≤ Real.log B + Real.log (1 + u) := by
      rw [abs_of_nonneg hlog0, ← Real.log_mul (by linarith) (by linarith)]
      exact Real.log_le_log (by linarith) hn2
    have hA' : |w.re - 1 / 2| ≤ u / 2 + 1 / 2 := by
      have := abs_sub (w.re) (1 / 2); rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at this; linarith
    have hAB : |w.re - 1 / 2| * |Real.log ‖w‖| ≤ (u / 2 + 1 / 2) * (Real.log B + Real.log (1 + u)) :=
      mul_le_mul hA' hlog (abs_nonneg _) (by positivity)
    have hi1 : 1 / (12 * |w.im|) ≤ 1 / 12 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
    have hi2 : 1 / (24 * w.im ^ 2) ≤ 1 / 24 := by
      have hsq : 1 ≤ w.im ^ 2 := by rw [← sq_abs]; nlinarith
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]
      nlinarith
    have hπB : π * |w.im| ≤ π * B / 2 := by nlinarith [Real.pi_pos]
    rw [hwre]
    nlinarith
  -- (4) I_N
  have a4 : ‖IN N p‖ ≤ Real.exp (π * B + Real.log 3 * u + ((N : ℝ) + 3 / 2) + u * Real.log (1 + u) + JN N) := by
    refine (norm_IN_le N p).trans ?_
    have hK : Kp N p ≤ π * B + Real.log 3 * u + ((N : ℝ) + 3 / 2) + u * Real.log (1 + u) := by
      simp only [Kp]; rw [himabs, ← hu]; nlinarith [Real.pi_pos]
    have hJe : 1 / 2 * JN N ≤ Real.exp (JN N) := by
      have := Real.add_one_le_exp (JN N)
      have : 0 ≤ JN N := integral_nonneg fun τ => (Real.exp_pos _).le
      linarith
    calc 1 / 2 * Real.exp (Kp N p) * JN N = (1 / 2 * JN N) * Real.exp (Kp N p) := by ring
      _ ≤ Real.exp (JN N) * Real.exp (π * B + Real.log 3 * u + ((N : ℝ) + 3 / 2) + u * Real.log (1 + u)) :=
          mul_le_mul hJe (Real.exp_le_exp.2 hK) (Real.exp_pos _).le (Real.exp_pos _).le
      _ = _ := by rw [← Real.exp_add]; congr 1; ring
  -- assemble
  have hR0 : R0 N p = p * (p - 1) / 16 * (π : ℂ) ^ (-p / 2) * Gamma (p / 2) * IN N p := rfl
  rw [hR0, norm_mul, norm_mul, norm_mul]
  calc ‖p * (p - 1) / 16‖ * ‖(π : ℂ) ^ (-p / 2)‖ * ‖Gamma (p / 2)‖ * ‖IN N p‖
      ≤ Real.exp (2 * (u + B)) * Real.exp (Real.log π * u) *
          Real.exp (Real.log B + u * Real.log B + u + u * Real.log (1 + u) / 2 + π * B / 2 +
            Real.log (2 * π) / 2 + 1) *
          Real.exp (π * B + Real.log 3 * u + ((N : ℝ) + 3 / 2) + u * Real.log (1 + u) + JN N) := by
        gcongr
    _ = Real.exp (Gs N B u) := by
        rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; simp only [Gs]; ring

/-- The strip exponent along `p = s + √t v + iy` is sub-Gaussian in `v`. -/
lemma slowE_Gs (N : ℕ) {B : ℝ} (hB : 1 ≤ B) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    SlowE fun v => Gs N B (a + b * |v|) := by
  have hlB := Real.log_nonneg hB
  have hlπ := Real.log_nonneg (by linarith [Real.pi_gt_three] : (1 : ℝ) ≤ π)
  have hl3 := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 3)
  have := ((SlowE.const (2 * B + Real.log B + π * B / 2 + Real.log (2 * π) / 2 + 1 + π * B +
    ((N : ℝ) + 3 / 2) + JN N)).add ((SlowE.lin a hb).smul (show 0 ≤ 3 + Real.log π + Real.log B + Real.log 3
      by positivity))).add ((SlowE.ulog ha hb).smul (show (0 : ℝ) ≤ 3 / 2 by norm_num))
  exact this.mono fun v => le_of_eq (by simp only [Gs])

/-! ### HB (shifted-heat) for `R_{t,N}` -/

/-- **HB eq (shifted-heat)** (main.tex:396-410) for `R_{t,N}`, `t > 0`, `T ≥ 2`, `η = iπ/4`. -/
theorem Rt_shift {t : ℝ} (ht : 0 < t) (N : ℕ) (σ : ℝ) {T : ℝ} (hT : 2 ≤ T) :
    Rt t N (σ + T * I) = cexp (-(t * (π / 4 * I) ^ 2 / 4)) * (((Real.sqrt π : ℝ) : ℂ)⁻¹ *
      ∫ v : ℝ, cexp (-(v : ℂ) ^ 2) * cexp (-((Real.sqrt t : ℂ) * v * (π / 4 * I))) *
        R0 N (σ + T * I + (Real.sqrt t : ℂ) * v + (π * t / 8 : ℝ) * I)) := by
  set s : ℂ := σ + T * I
  have hsim : s.im = T := by simp [s]
  have hsre : s.re = σ := by simp [s]
  have hπt : 0 ≤ π * t / 8 := by positivity
  have hB : 2 ≤ T + π * t / 8 := by linarith
  refine gaussAvg_shift ht (R0 N) s ((differentiableOn_R0 N).mono fun p hp => ?_)
    (slowE_Gs N (B := T + π * t / 8) (by linarith) (abs_nonneg σ) (Real.sqrt_nonneg t)) fun y hy v => ?_
  · simp only [mem_ofPred_eq, mem_Icc, hsim] at hp ⊢; linarith [hp.1]
  · have him : (s + (Real.sqrt t : ℂ) * v + y * I).im = T + y := by simp [hsim]
    have hre : (s + (Real.sqrt t : ℂ) * v + y * I).re = σ + Real.sqrt t * v := by simp [hsre]
    refine (norm_R0_strip N (B := T + π * t / 8) hT (by rw [him]; linarith [hy.1]) (by rw [him]; linarith [hy.2])).trans ?_
    rw [hre]
    apply Real.exp_le_exp.2
    apply Gs_mono N (by linarith) (abs_nonneg _)
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg t)]

/-- **HB (shifted-heat) in the notation of `RemainderR` / `AriasRS`**: `T = x/2`, `T' = Tp t x = T + πt/8`, the
integrand evaluated at `u + iT'` with `u = σ + √t v` real, and `e^{−tη²/4} = e^{tπ²/64}`. -/
theorem Rt_shift_Tp {t : ℝ} (ht : 0 < t) (N : ℕ) (σ : ℝ) {x : ℝ} (hx : 4 ≤ x) :
    Rt t N (σ + (x / 2 : ℝ) * I) = (Real.exp (t * π ^ 2 / 64) : ℂ) * (((Real.sqrt π : ℝ) : ℂ)⁻¹ *
      ∫ v : ℝ, cexp (-(v : ℂ) ^ 2) * cexp (-((Real.sqrt t * v * (π / 4) : ℝ) : ℂ) * I) *
        R0 N (((σ + Real.sqrt t * v : ℝ) : ℂ) + (Tp t x : ℂ) * I)) := by
  rw [Rt_shift ht N σ (by linarith : 2 ≤ x / 2)]
  have hE : cexp (-(t * (π / 4 * I) ^ 2 / 4)) = (Real.exp (t * π ^ 2 / 64) : ℂ) := by
    rw [Complex.ofReal_exp]; congr 1; push_cast
    linear_combination (-(t : ℂ) * π ^ 2 / 64) * I_sq
  rw [hE]
  congr 2
  refine integral_congr_ae (Eventually.of_forall fun v => ?_)
  simp only [Tp]
  push_cast
  ring_nf

end DbnConverse.HeatFlow.Shift
