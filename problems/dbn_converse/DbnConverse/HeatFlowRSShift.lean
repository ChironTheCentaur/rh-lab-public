import DbnConverse.HeatFlowMellin

/-!
# Heat-flow rung D4d-8b, step R3: moving the line `0 ↙ 1` to the line through `0`

Route: `heatflow-r1-2026-11-12/d4d/SCOPE_D4d8b.md` (own; cf. Arias de Reyna, arXiv:2406.02403, Prop. 4.1).
In the rotated coordinate `ζ` (`w = ωζ`, `ω = e^{iπ/4}`, `Residues.G s ζ = ω · rsKer s (ωζ)`, D4d-8a), the line `0 ↙ 1` is
`Im ζ = y_0 = −hh/2` and the line through `0` is the real axis. On the closed strip `y_0 ≤ Im ζ ≤ 0` the only
singular point of `Residues.G s` is the corner `ζ = 0` (the pole of `1/sin(πw)` at `w = 0`, which is also the branch point of
`w^{−s}`). For `Re s < −1`, `‖Residues.G s ζ‖ ≤ C ‖ζ‖^{−Re s − 1} → 0` there, so `Residues.G s` is continuous on the closed strip and
Cauchy's theorem for rectangles (Mathlib, continuity on the closed rectangle suffices) moves the line with no
`δ`-limit.

* `IN_eq_real` — for `Re s < −1`: `I_0(s) = −∫_ℝ Residues.G s x dx`.
* `IN_ray` — for `Re s < −1`, splitting the real axis at `0` (`w = ±ωx`):
  `I_0(s) = −ω (e^{−iπs/4} − e^{3iπs/4}) ∫_0^∞ x^{−s} h(ωx) dx`, `h(u) = e^{iπu²}/(e^{iπu} − e^{−iπu})`.

No hypotheses, standard axioms. Float-checked (mpmath, 30 digits) at `s = −1.5 + 0.3i` and `s = −2.2 − 1.1i`.
-/

open Complex MeasureTheory Set Filter Topology Asymptotics
open scoped Real Interval

noncomputable section

namespace DbnConverse.HeatFlow.RSShift

open DbnConverse.HeatFlow.Approx DbnConverse.HeatFlow.SubGaussian DbnConverse.HeatFlow.Residues
  DbnConverse.HeatFlow.Mordell DbnConverse.HeatFlow.Mellin DbnConverse.HeatFlow.Shift DbnConverse.HeatFlow

/-! ### The closed strip `y_0 ≤ Im ζ ≤ 0` -/

lemma yL0_eq : yL 0 = -(hh / 2) := by simp only [yL]; push_cast; ring

lemma slit_top {ζ : ℂ} (h2 : ζ.im ≤ 0) (h0 : ζ ≠ 0) : ζ ∈ Uslit := by
  show om * ζ ∈ slitPlane
  rw [Complex.mem_slitPlane_iff, om_mul_re, om_mul_im]
  by_cases h : hh * (ζ.re + ζ.im) = 0
  · left
    have hs : ζ.re + ζ.im = 0 := (mul_eq_zero.1 h).resolve_left hh_pos.ne'
    have hre : ζ.re ≠ 0 := fun hr => h0 (Complex.ext (by simpa using hr) (by simp; linarith))
    have : 0 < ζ.re := lt_of_le_of_ne (by linarith) (Ne.symm hre)
    nlinarith [hh_pos]
  · right; exact h

lemma Gden_ne_top {ζ : ℂ} (h1 : yL 0 ≤ ζ.im) (h2 : ζ.im ≤ 0) (h0 : ζ ≠ 0) : Gden ζ ≠ 0 := by
  rw [Gden_eq]
  intro hz
  rcases mul_eq_zero.1 hz with h | h
  · simp [Complex.I_ne_zero] at h
  obtain ⟨k, hk⟩ := Complex.sin_eq_zero_iff.1 h
  have hπ : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
  have hw : om * ζ = k := by
    have := hk; rw [mul_comm (k : ℂ)] at this; exact mul_left_cancel₀ hπ this
  have hre := congrArg Complex.re hw
  have him := congrArg Complex.im hw
  rw [om_mul_re] at hre; rw [om_mul_im] at him
  simp only [intCast_re, intCast_im] at hre him
  have hsum : ζ.re + ζ.im = 0 := (mul_eq_zero.1 him).resolve_left hh_pos.ne'
  have hk' : (k : ℝ) = -(2 * hh) * ζ.im := by rw [← hre]; linarith
  rw [yL0_eq] at h1
  have hlo : (0 : ℝ) ≤ k := by rw [hk']; nlinarith [hh_pos]
  have hhi : (k : ℝ) ≤ 1 / 2 := by rw [hk']; nlinarith [hh_sq, hh_pos]
  have hk0 : k = 0 := by
    have a : (0 : ℤ) ≤ k := by exact_mod_cast hlo
    have b : k < 1 := by
      have : (k : ℝ) < ((1 : ℤ) : ℝ) := by push_cast; linarith
      exact_mod_cast this
    omega
  rw [hk0] at hk'
  push_cast at hk'
  have him0 : ζ.im = 0 := by
    rcases mul_eq_zero.1 hk'.symm with h | h
    · exact absurd h (by nlinarith [hh_pos])
    · exact h
  exact h0 (Complex.ext (by simp; linarith) (by simpa using him0))

lemma G_diff_top (s : ℂ) {ζ : ℂ} (h1 : yL 0 ≤ ζ.im) (h2 : ζ.im ≤ 0) (h0 : ζ ≠ 0) :
    DifferentiableAt ℂ (Residues.G s) ζ := by
  rw [show Residues.G s = fun ζ => Gnum s ζ / Gden ζ from funext (G_eq s)]
  exact ((Gnum_diff s).differentiableAt (isOpen_Uslit.mem_nhds (slit_top h2 h0))).div
    (Gden_diff ζ) (Gden_ne_top h1 h2 h0)

/-! ### Continuity at the corner `ζ = 0` for `Re s < −1` -/

lemma G_zero (s : ℂ) : Residues.G s 0 = 0 := by simp [Residues.G, rsKer]

/-- `π‖ζ‖ ≤ ‖Gden ζ‖` near `0` (simple zero with derivative `2πiω`). -/
lemma Gden_lower : ∀ᶠ ζ in 𝓝 (0 : ℂ), π * ‖ζ‖ ≤ ‖Gden ζ‖ := by
  have hd := Gden_hasDeriv 0
  have hp : pole 0 = 0 := by simp [pole]
  rw [hp] at hd
  have hG0 : Gden 0 = 0 := by simpa [hp] using Gden_pole 0
  have hlo := (hasDerivAt_iff_isLittleO.1 hd).def (show (0 : ℝ) < π by exact Real.pi_pos)
  filter_upwards [hlo] with ζ hζ
  rw [hG0, sub_zero, sub_zero, smul_eq_mul] at hζ
  have hnd : ‖ζ * (π * I * om * (2 * (-1) ^ 0))‖ = 2 * π * ‖ζ‖ := by
    rw [norm_mul]; simp [norm_om, abs_of_pos Real.pi_pos]; ring
  have h3 : ‖ζ * (π * I * om * (2 * (-1) ^ 0))‖ ≤ ‖Gden ζ‖ + ‖Gden ζ - ζ * (π * I * om * (2 * (-1) ^ 0))‖ := by
    have := norm_sub_le (Gden ζ) (Gden ζ - ζ * (π * I * om * (2 * (-1) ^ 0)))
    rwa [sub_sub_cancel] at this
  rw [hnd] at h3
  linarith

lemma norm_Gnum_le (s ζ : ℂ) (hζ : ‖ζ‖ ≤ 1) :
    ‖Gnum s ζ‖ ≤ Real.exp (π * |s.im| + π) * ‖ζ‖ ^ (-s.re) := by
  simp only [Gnum]
  rw [norm_mul, norm_om, one_mul, norm_mul]
  have h1 : ‖(om * ζ) ^ (-s)‖ ≤ ‖ζ‖ ^ (-s.re) * Real.exp (π * |s.im|) := by
    refine (Complex.norm_cpow_le _ _).trans ?_
    rw [norm_om_mul, neg_re, neg_im, div_eq_mul_inv, ← Real.exp_neg]
    apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg (norm_nonneg _) _)
    apply Real.exp_le_exp.2
    have := Complex.abs_arg_le_pi (om * ζ)
    have h : |arg (om * ζ) * -s.im| ≤ π * |s.im| := by
      rw [abs_mul, abs_neg]; exact mul_le_mul_of_nonneg_right this (abs_nonneg _)
    linarith [neg_abs_le (arg (om * ζ) * -s.im)]
  have h2 : ‖cexp (π * I * (om * ζ) ^ 2)‖ ≤ Real.exp π := by
    refine (Complex.norm_exp_le_exp_norm _).trans (Real.exp_le_exp.2 ?_)
    rw [norm_mul, norm_mul, norm_pow, norm_om_mul]
    simp only [Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
    have : ‖ζ‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg ζ]
    nlinarith [Real.pi_pos]
  calc ‖(om * ζ) ^ (-s)‖ * ‖cexp (π * I * (om * ζ) ^ 2)‖
      ≤ (‖ζ‖ ^ (-s.re) * Real.exp (π * |s.im|)) * Real.exp π :=
        mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
    _ = _ := by rw [Real.exp_add]; ring

lemma tendsto_G_zero {s : ℂ} (hs : s.re < -1) : Tendsto (Residues.G s) (𝓝 0) (𝓝 0) := by
  set C := Real.exp (π * |s.im| + π) / π
  have hp : 0 < -s.re - 1 := by linarith
  have hlim : Tendsto (fun ζ : ℂ => C * ‖ζ‖ ^ (-s.re - 1)) (𝓝 0) (𝓝 0) := by
    have h := ((continuous_norm.tendsto (0 : ℂ)).rpow_const (Or.inr hp.le)).const_mul C
    simpa [Real.zero_rpow hp.ne'] using h
  refine squeeze_zero_norm' ?_ hlim
  have hball : ∀ᶠ ζ in 𝓝 (0 : ℂ), ‖ζ‖ ≤ 1 := by
    filter_upwards [Metric.closedBall_mem_nhds (0 : ℂ) one_pos] with ζ hζ
    simpa using hζ
  filter_upwards [Gden_lower, hball] with ζ hlo hb
  by_cases hz : ζ = 0
  · subst hz; rw [G_zero, norm_zero]; positivity
  have hn : 0 < ‖ζ‖ := norm_pos_iff.2 hz
  have hden : 0 < ‖Gden ζ‖ := lt_of_lt_of_le (by positivity) hlo
  rw [G_eq, norm_div]
  have hnum := norm_Gnum_le s ζ hb
  rw [div_le_iff₀ hden]
  have e : ‖ζ‖ ^ (-s.re - 1) * ‖ζ‖ = ‖ζ‖ ^ (-s.re) := by
    rw [Real.rpow_sub_one hn.ne', div_mul_cancel₀ _ hn.ne']
  calc ‖Gnum s ζ‖ ≤ Real.exp (π * |s.im| + π) * ‖ζ‖ ^ (-s.re) := hnum
    _ = C * ‖ζ‖ ^ (-s.re - 1) * (π * ‖ζ‖) := by
        simp only [C]; rw [← e]; field_simp
    _ ≤ C * ‖ζ‖ ^ (-s.re - 1) * ‖Gden ζ‖ :=
        mul_le_mul_of_nonneg_left hlo (by positivity)

lemma continuousAt_G_top {s : ℂ} (hs : s.re < -1) {ζ : ℂ} (h1 : yL 0 ≤ ζ.im) (h2 : ζ.im ≤ 0) :
    ContinuousAt (Residues.G s) ζ := by
  by_cases hz : ζ = 0
  · subst hz; rw [ContinuousAt, G_zero]; exact tendsto_G_zero hs
  · exact (G_diff_top s h1 h2 hz).continuousAt

/-! ### The Gaussian bound on the vertical sides -/

/-- `norm_G_far` without the lower bound on `|y|`. -/
lemma norm_G_far' (s : ℂ) {x y : ℝ} (hx : |y| + 2 ≤ |x|) :
    ‖Residues.G s ((x : ℂ) + (y : ℂ) * I)‖ ≤
      Real.exp (π * |s.im| + |s.re| * (Real.log 3 + |y|) + π * y ^ 2) * Real.exp (|s.re| * |x| - π * x ^ 2) := by
  set ζ : ℂ := (x : ℂ) + (y : ℂ) * I
  set w := om * ζ
  have hζre : ζ.re = x := by simp [ζ]
  have hζim : ζ.im = y := by simp [ζ]
  have hnw : ‖w‖ = ‖ζ‖ := norm_om_mul ζ
  have hζx' : |x| ≤ ‖ζ‖ := by rw [← hζre]; exact Complex.abs_re_le_norm ζ
  have hζx : ‖ζ‖ ≤ |x| + |y| := by
    have := Complex.norm_le_abs_re_add_abs_im ζ; rwa [hζre, hζim] at this
  have hy0 := abs_nonneg y
  have hw0 : w ≠ 0 := by
    intro h; have : ‖w‖ = 0 := by rw [h, norm_zero]
    rw [hnw] at this; linarith
  have hden : 1 ≤ ‖cexp (π * I * w) - cexp (-(π * I * w))‖ := by
    apply den_ge_one
    rw [om_mul_im, hζre, hζim, abs_mul, abs_of_pos hh_pos]
    have : 2 ≤ |x + y| := by
      have := abs_sub_abs_le_abs_sub x (-y); rw [abs_neg, sub_neg_eq_add] at this; linarith
    nlinarith [hh_ge]
  have hpow := norm_cpow_neg_le hw0 s
  have hlog : |Real.log ‖w‖| ≤ Real.log 3 + |x| + |y| := by
    rw [hnw]; have := abs_log_le ‖ζ‖ (by linarith); linarith
  have hexp : ‖cexp (π * I * w ^ 2)‖ = Real.exp (-(π * x ^ 2) + π * y ^ 2) := by
    rw [Complex.norm_exp]
    have hre : ((π : ℂ) * I * w ^ 2).re = -π * (2 * w.re * w.im) := by
      simp [pow_two, Complex.mul_re, Complex.mul_im]; ring
    rw [hre, om_mul_re, om_mul_im, hζre, hζim]
    congr 1
    linear_combination (-(2 * π) * (x - y) * (x + y)) * hh_sq
  unfold Residues.G rsKer
  rw [norm_mul, norm_om, one_mul, norm_div, norm_mul]
  refine (div_le_self (by positivity) hden).trans ?_
  rw [hexp]
  have hσ : 0 ≤ |s.re| := abs_nonneg _
  have step : ‖w ^ (-s)‖ ≤ Real.exp (π * |s.im|) * Real.exp (|s.re| * (Real.log 3 + |x| + |y|)) :=
    hpow.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hlog hσ))
      (Real.exp_pos _).le)
  refine (mul_le_mul_of_nonneg_right step (Real.exp_pos _).le).trans (le_of_eq ?_)
  rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; ring

/-- The constant of the side bound on the strip `[y_0, 0]`. -/
abbrev Ctop (s : ℂ) : ℝ :=
  Real.exp (π * |s.im| + |s.re| * (Real.log 3 + 1) + π) * Real.exp (|s.re| ^ 2 / 2)

lemma abs_y_top {y : ℝ} (hy1 : yL 0 ≤ y) (hy2 : y ≤ 0) : |y| ≤ 1 := by
  rw [yL0_eq] at hy1
  rw [abs_le]; constructor <;> nlinarith [hh_le_one, hh_pos]

lemma side_top (s : ℂ) {V : ℝ} (hV : 4 ≤ |V|) {y : ℝ} (hy1 : yL 0 ≤ y) (hy2 : y ≤ 0) :
    ‖Residues.G s ((V : ℂ) + (y : ℂ) * I)‖ ≤ Ctop s * Real.exp (-(1 / 2) * V ^ 2) := by
  have hy := abs_y_top hy1 hy2
  have hfar := norm_G_far' s (x := V) (y := y) (by linarith)
  refine hfar.trans ?_
  have hσ := abs_nonneg s.re
  have hA : Real.exp (π * |s.im| + |s.re| * (Real.log 3 + |y|) + π * y ^ 2) ≤
      Real.exp (π * |s.im| + |s.re| * (Real.log 3 + 1) + π) := by
    apply Real.exp_le_exp.2
    have hy2' : y ^ 2 ≤ 1 := by rw [← sq_abs y]; nlinarith [abs_nonneg y]
    have := Real.pi_pos
    nlinarith [mul_le_mul_of_nonneg_left hy hσ]
  have hB := exp_lin_quad_le |s.re| V
  calc _ ≤ Real.exp (π * |s.im| + |s.re| * (Real.log 3 + 1) + π) *
        (Real.exp (|s.re| ^ 2 / 2) * Real.exp (-(1 / 2) * V ^ 2)) :=
        mul_le_mul hA hB (Real.exp_pos _).le (Real.exp_pos _).le
    _ = _ := by simp only [Ctop]; ring

/-! ### The line through `0` -/

lemma continuous_G_real {s : ℂ} (hs : s.re < -1) :
    Continuous fun x : ℝ => Residues.G s ((x : ℂ) + ((0 : ℝ) : ℂ) * I) := by
  rw [continuous_iff_continuousAt]
  intro x
  have h := continuousAt_G_top hs (ζ := (x : ℂ) + ((0 : ℝ) : ℂ) * I)
    (by simp [yL0_eq]; positivity) (by simp)
  exact ContinuousAt.comp (f := fun x : ℝ => (x : ℂ) + ((0 : ℝ) : ℂ) * I) h (by fun_prop)

lemma integrable_G_real {s : ℂ} (hs : s.re < -1) :
    Integrable fun x : ℝ => Residues.G s ((x : ℂ) + ((0 : ℝ) : ℂ) * I) := by
  set f := fun x : ℝ => Residues.G s ((x : ℂ) + ((0 : ℝ) : ℂ) * I)
  have hc := continuous_G_real hs
  have hin : IntegrableOn f (Icc (-2) 2) := hc.integrableOn_Icc
  set A := Real.exp (π * |s.im| + |s.re| * Real.log 3) * Real.exp (|s.re| ^ 2 / 2)
  have hg : Integrable fun x : ℝ => A * Real.exp (-(1 / 2) * x ^ 2) :=
    (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)).const_mul A
  have hout : IntegrableOn f (Icc (-2) 2)ᶜ := by
    refine (hg.integrableOn).mono' hc.aestronglyMeasurable.restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc.compl] with x hx
    have hx2 : 2 ≤ |x| := by
      simp only [mem_compl_iff, mem_Icc, not_and_or, not_le] at hx
      rcases hx with h | h
      · rw [abs_of_neg (by linarith)]; linarith
      · rw [abs_of_pos (by linarith)]; linarith
    have h := norm_G_far' s (x := x) (y := 0) (by simpa using hx2)
    refine h.trans ?_
    have hB := exp_lin_quad_le |s.re| x
    simp only [abs_zero, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero] at *
    calc _ ≤ Real.exp (π * |s.im| + |s.re| * Real.log 3) *
          (Real.exp (|s.re| ^ 2 / 2) * Real.exp (-(1 / 2) * x ^ 2)) :=
          mul_le_mul_of_nonneg_left hB (Real.exp_pos _).le
      _ = _ := by simp only [A]; ring
  have := hin.union hout
  rw [union_compl_self, integrableOn_univ] at this
  exact this

/-- **The shift** (`Re s < −1`): `∫_ℝ Residues.G s (x + i y_0) dx = ∫_ℝ Residues.G s x dx`. -/
theorem line_eq_real {s : ℂ} (hs : s.re < -1) :
    ∫ x : ℝ, Residues.G s ((x : ℂ) + (yL 0 : ℂ) * I) = ∫ x : ℝ, Residues.G s ((x : ℂ) + ((0 : ℝ) : ℂ) * I) := by
  set F := Residues.G s
  set yb := yL 0
  set yt : ℝ := 0
  have hbt : yb ≤ yt := by simp only [yb, yt, yL0_eq]; linarith [hh_pos]
  have hside : ∀ V : ℝ, 4 ≤ |V| →
      ‖∫ y in yb..yt, F ((V : ℂ) + (y : ℂ) * I)‖ ≤ Ctop s * Real.exp (-(1 / 2) * V ^ 2) * |yt - yb| :=
    fun V hV => intervalIntegral.norm_integral_le_of_norm_le_const fun y hy => by
      rw [uIoc_of_le hbt] at hy; exact side_top s hV hy.1.le hy.2
  have hrect : ∀ V : ℝ, 4 ≤ V →
      (∫ x in (-V)..V, F ((x : ℂ) + (yb : ℂ) * I)) - (∫ x in (-V)..V, F ((x : ℂ) + (yt : ℂ) * I)) +
      I • (∫ y in yb..yt, F ((V : ℂ) + (y : ℂ) * I)) - I • (∫ y in yb..yt, F (((-V : ℝ) : ℂ) + (y : ℂ) * I))
        = 0 := by
    intro V hV
    set z : ℂ := ((-V : ℝ) : ℂ) + (yb : ℂ) * I
    set w : ℂ := (V : ℂ) + (yt : ℂ) * I
    have hzre : z.re = -V := by simp [z]
    have hzim : z.im = yb := by simp [z]
    have hwre : w.re = V := by simp [w]
    have hwim : w.im = yt := by simp [w]
    have hVV : -V ≤ V := by linarith
    have Hc : ContinuousOn F ([[z.re, w.re]] ×ℂ [[z.im, w.im]]) := by
      intro ζ hζ
      rw [mem_reProdIm, hzim, hwim, uIcc_of_le hbt] at hζ
      exact (continuousAt_G_top hs hζ.2.1 hζ.2.2).continuousWithinAt
    have Hd : DifferentiableOn ℂ F
        (Ioo (min z.re w.re) (max z.re w.re) ×ℂ Ioo (min z.im w.im) (max z.im w.im)) := by
      intro ζ hζ
      rw [mem_reProdIm, hzim, hwim, min_eq_left hbt, max_eq_right hbt] at hζ
      have hne : ζ ≠ 0 := fun h => by rw [h] at hζ; simp [yt] at hζ
      exact (G_diff_top s hζ.2.1.le hζ.2.2.le hne).differentiableWithinAt
    have := integral_boundary_rect_eq_zero_of_continuousOn_of_differentiableOn F z w Hc Hd
    rw [hzre, hzim, hwre, hwim] at this
    exact this
  have hlim : Tendsto (fun V : ℝ =>
      (∫ x in (-V)..V, F ((x : ℂ) + (yb : ℂ) * I)) - (∫ x in (-V)..V, F ((x : ℂ) + (yt : ℂ) * I)) +
      I • (∫ y in yb..yt, F ((V : ℂ) + (y : ℂ) * I)) - I • (∫ y in yb..yt, F (((-V : ℝ) : ℂ) + (y : ℂ) * I)))
      atTop (𝓝 ((∫ x : ℝ, F ((x : ℂ) + (yb : ℂ) * I)) - (∫ x : ℝ, F ((x : ℂ) + (yt : ℂ) * I)) + I • (0 : ℂ)
        - I • (0 : ℂ))) := by
    have h0 := intervalIntegral_tendsto_integral (integrable_G_line 0 s) tendsto_neg_atTop_atBot tendsto_id
    have h1 := intervalIntegral_tendsto_integral (integrable_G_real hs) tendsto_neg_atTop_atBot tendsto_id
    have hM : Tendsto (fun V : ℝ => Ctop s * Real.exp (-(1 / 2) * V ^ 2) * |yt - yb|) atTop (𝓝 0) := by
      simpa using (tendsto_halfGauss_atTop.const_mul (Ctop s)).mul_const |yt - yb|
    have hs1 : Tendsto (fun V : ℝ => ∫ y in yb..yt, F ((V : ℂ) + (y : ℂ) * I)) atTop (𝓝 0) := by
      refine squeeze_zero_norm' ?_ hM
      filter_upwards [eventually_ge_atTop (4 : ℝ)] with V hV
      exact hside V (by rw [abs_of_nonneg (by linarith)]; exact hV)
    have hs2 : Tendsto (fun V : ℝ => ∫ y in yb..yt, F (((-V : ℝ) : ℂ) + (y : ℂ) * I)) atTop (𝓝 0) := by
      refine squeeze_zero_norm' ?_ hM
      filter_upwards [eventually_ge_atTop (4 : ℝ)] with V hV
      have := hside (-V) (by rw [abs_neg, abs_of_nonneg (by linarith)]; exact hV)
      simpa using this
    exact ((h0.sub h1).add (hs1.const_smul I)).sub (hs2.const_smul I)
  have hev : (fun V : ℝ =>
      (∫ x in (-V)..V, F ((x : ℂ) + (yb : ℂ) * I)) - (∫ x in (-V)..V, F ((x : ℂ) + (yt : ℂ) * I)) +
      I • (∫ y in yb..yt, F ((V : ℂ) + (y : ℂ) * I)) - I • (∫ y in yb..yt, F (((-V : ℝ) : ℂ) + (y : ℂ) * I)))
      =ᶠ[atTop] fun _ => (0 : ℂ) := by
    filter_upwards [eventually_ge_atTop (4 : ℝ)] with V hV using hrect V hV
  have := tendsto_nhds_unique (hlim.congr' hev) tendsto_const_nhds
  simp only [smul_zero, add_zero, sub_zero] at this
  exact sub_eq_zero.1 this

/-- **R3, first form** (`Re s < −1`): `I_0(s) = −∫_ℝ Residues.G s x dx`. -/
theorem IN_eq_real {s : ℂ} (hs : s.re < -1) :
    IN 0 s = -∫ x : ℝ, Residues.G s ((x : ℂ) + ((0 : ℝ) : ℂ) * I) := by
  rw [IN_eq_line, line_eq_real hs]

/-! ### Splitting at `0`: the two rays `w = ±ωx` -/

lemma log_om : log om = π / 4 * I := by
  apply Complex.log_exp
  · simp; linarith [Real.pi_pos]
  · simp; linarith [Real.pi_pos]

lemma neg_om_eq : -om = cexp (-(3 * π / 4 * I)) := by
  rw [show -(3 * (π : ℂ) / 4 * I) = π / 4 * I - π * I by ring, Complex.exp_sub, Complex.exp_pi_mul_I]
  ring

lemma log_neg_om : log (-om) = -(3 * π / 4 * I) := by
  rw [neg_om_eq]
  apply Complex.log_exp
  · simp; linarith [Real.pi_pos]
  · simp; linarith [Real.pi_pos]

lemma cpow_ofReal_mul {x : ℝ} (hx : 0 < x) {c : ℂ} (hc : c ≠ 0) (s : ℂ) :
    ((x : ℂ) * c) ^ (-s) = (x : ℂ) ^ (-s) * cexp (log c * -s) := by
  have hx0 : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hx.ne'
  rw [cpow_def_of_ne_zero (mul_ne_zero hx0 hc), cpow_def_of_ne_zero hx0, Complex.log_ofReal_mul hx hc,
    ← Complex.exp_add, Complex.ofReal_log hx.le]
  congr 1; ring

lemma hK_neg (u : ℂ) : hK (-u) = -hK u := by
  unfold hK
  rw [neg_sq, show cexp (π * I * -u) - cexp (-(π * I * -u)) = -(cexp (π * I * u) - cexp (-(π * I * u))) by
    rw [show (π : ℂ) * I * -u = -(π * I * u) by ring, neg_neg]; ring]
  rw [div_neg]

/-- the two rays combine: `G(x) + G(−x) = ω (e^{−iπs/4} − e^{3iπs/4}) x^{−s} h(ωx)` for `x > 0`. -/
lemma G_ray (s : ℂ) {x : ℝ} (hx : 0 < x) :
    Residues.G s ((x : ℂ) + ((0 : ℝ) : ℂ) * I) + Residues.G s (((-x : ℝ) : ℂ) + ((0 : ℝ) : ℂ) * I) =
      om * (cexp (-(π / 4 * I) * s) - cexp (3 * π / 4 * I * s)) * ((x : ℂ) ^ (-s) * hK (om * x)) := by
  have e1 : om * ((x : ℂ) + ((0 : ℝ) : ℂ) * I) = (x : ℂ) * om := by push_cast; ring
  have e2 : om * (((-x : ℝ) : ℂ) + ((0 : ℝ) : ℂ) * I) = -(om * x) := by push_cast; ring
  have e3 : -(om * (x : ℂ)) = (x : ℂ) * (-om) := by ring
  simp only [Residues.G, rsKer_eq]
  rw [e1, e2, hK_neg, e3, cpow_ofReal_mul hx om_ne_zero, cpow_ofReal_mul hx (neg_ne_zero.2 om_ne_zero),
    log_om, log_neg_om, mul_comm (x : ℂ) om]
  ring_nf

/-- **R3** (`Re s < −1`, Arias de Reyna Prop. 4.1, own proof):
`I_0(s) = −ω (e^{−iπs/4} − e^{3iπs/4}) ∫_0^∞ x^{−s} h(ωx) dx`. -/
theorem IN_ray {s : ℂ} (hs : s.re < -1) :
    IN 0 s = -om * (cexp (-(π / 4 * I) * s) - cexp (3 * π / 4 * I * s)) *
      ∫ x in Ioi (0 : ℝ), (x : ℂ) ^ (-s) * hK (om * x) := by
  set f := fun x : ℝ => Residues.G s ((x : ℂ) + ((0 : ℝ) : ℂ) * I) with hfdef
  have hf : Integrable f := integrable_G_real hs
  have hsplit := intervalIntegral.integral_Iic_add_Ioi (f := f) (b := 0) hf.integrableOn hf.integrableOn
  have hneg : ∫ x in Iic (0 : ℝ), f x = ∫ x in Ioi (0 : ℝ), f (-x) := by
    rw [integral_comp_neg_Ioi, neg_zero]
  have hfn : IntegrableOn (fun x => f (-x)) (Ioi 0) := hf.comp_neg.integrableOn
  have hsum : ∫ x : ℝ, f x = ∫ x in Ioi (0 : ℝ), (f x + f (-x)) := by
    rw [← hsplit, hneg, integral_add hf.integrableOn hfn, add_comm]
  have hpt : ∫ x in Ioi (0 : ℝ), (f x + f (-x)) =
      om * (cexp (-(π / 4 * I) * s) - cexp (3 * π / 4 * I * s)) *
        ∫ x in Ioi (0 : ℝ), (x : ℂ) ^ (-s) * hK (om * x) := by
    rw [← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioi (fun x hx => G_ray s hx)
  rw [IN_eq_real hs]
  change -(∫ x : ℝ, f x) = _
  rw [hsum, hpt]; ring

end DbnConverse.HeatFlow.RSShift
