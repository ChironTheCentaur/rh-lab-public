import DbnConverse.HeatFlowShift

/-!
# Heat-flow rung D4d-8a: the Riemann–Siegel residue expansion `RSResidues`, proved

Polymath15, arXiv:1904.12438v2 (e-print sha256 1be3bc38…), debruijn.tex after (xio): "shifting the contour
`0 ↙ 1` to `N ↙ N+1` past the poles at `1, …, N`" gives

    `R₀₀(s) = ∑_{n=1}^N r₀ₙ(s) + R₀_N(s)`.

D4d-3 (`HeatFlowApprox.lean`) carried this as the named statement `Approx.RSResidues`. This file proves it for
**every** `s ∈ ℂ` (the Prop only asks for `s ∉ ℤ`), with no hypotheses:

* Rotation. With `ω = e^{iπ/4}` and `G(ζ) = ω · rsKer s (ωζ)`, the slanted line `N + 1/2 + ωℝ` is the image of the
  horizontal line `Im ζ = y_N = −(N + 1/2)/√2`, and `I_N(s) = −∫_ℝ G(x + i y_N) dx` (`IN_eq_line`).
* One pole per strip. Between `y_{n+1}` and `y_n` the only pole of `G` is `p = (n+1) ω⁻¹`, simple, with residue
  `(n+1)^{−s}/(2πi)` (`pole_isBigO`, `G_principal`). On the rectangle `[−V, V] × [y_{n+1}, y_n]` PNT+'s
  `ResidueTheoremOnRectangleWithSimplePole'` gives the boundary integral `(n+1)^{−s}`.
* Vertical sides. For `|x| ≥ |y| + 2`, `‖G(x+iy)‖ ≤ C e^{|σ||x| − πx²}` (`norm_G_far`): the sides vanish as `V → ∞`.
* Hence `I_n(s) − I_{n+1}(s) = (n+1)^{−s}` (`IN_step`), and summing, `I_0 = ∑_{k=1}^N k^{−s} + I_N` (`IN_zero_eq`).
  Multiplying by `𝓜(s)` is `rsResidues : RSResidues`.

The orientation check: the line `N ↙ N+1` is traversed in direction `e^{5πi/4}`, so `I_N = −ω ∫ rsKer(N+1/2+ωτ) dτ`
(the definition `Approx.IN`), and the residue of `w^{−s}e^{iπw²}/(e^{iπw} − e^{−iπw})` at `w = n` is
`n^{−s}(−1)^{n²}/(2πi(−1)^n) = n^{−s}/(2πi)`.
-/

open Complex MeasureTheory Set Filter Topology Asymptotics
open scoped Real Interval

noncomputable section

namespace DbnConverse.HeatFlow.Residues

open DbnConverse.HeatFlow.Approx DbnConverse.HeatFlow.SubGaussian DbnConverse.HeatFlow.Shift
  DbnConverse.HeatFlow.PointBounds DbnConverse.HeatFlow

/-! ### The rotation `ω = e^{iπ/4}` -/

/-- `ω = e^{iπ/4}`. -/
abbrev om : ℂ := cexp (π / 4 * I)

/-- `ω̄ = e^{−iπ/4}`. -/
abbrev omb : ℂ := cexp (-(π / 4 * I))

lemma om_eq : om = (hh : ℂ) + (hh : ℂ) * I := exp_pi4

lemma omb_eq : omb = (hh : ℂ) - (hh : ℂ) * I := by
  show cexp (-((π : ℂ) / 4 * I)) = _
  rw [show -((π : ℂ) / 4 * I) = ((-(π / 4) : ℝ) : ℂ) * I by push_cast; ring, Complex.exp_mul_I,
    ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg, Real.cos_pi_div_four,
    Real.sin_pi_div_four]
  push_cast; ring

lemma om_mul_omb : om * omb = 1 := by
  rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]

lemma norm_om : ‖om‖ = 1 := by
  show ‖cexp ((π : ℂ) / 4 * I)‖ = 1
  rw [show (π : ℂ) / 4 * I = ((π / 4 : ℝ) : ℂ) * I by push_cast; ring, Complex.norm_exp_ofReal_mul_I]

lemma hh_ge : 2 / 3 ≤ hh := by nlinarith [hh_sq, hh_pos]

/-- `ω(x + iy) = hh(x − y) + i·hh(x + y)`. -/
lemma om_mul_re (z : ℂ) : (om * z).re = hh * (z.re - z.im) := by
  rw [om_eq]; simp; ring

lemma om_mul_im (z : ℂ) : (om * z).im = hh * (z.re + z.im) := by
  rw [om_eq]; simp; ring

lemma norm_om_mul (z : ℂ) : ‖om * z‖ = ‖z‖ := by rw [norm_mul, norm_om, one_mul]

/-! ### The rotated kernel and the lines -/

/-- The rotated Riemann–Siegel kernel `G(ζ) = ω · rsKer s (ωζ)`. -/
def G (s ζ : ℂ) : ℂ := om * rsKer s (om * ζ)

/-- The height `y_N = −(N + 1/2)/√2` of the rotated line `N ↙ N+1`. -/
abbrev yL (N : ℕ) : ℝ := -(((N : ℝ) + 1 / 2) * hh)

lemma om_mul_line (N : ℕ) (x : ℝ) : om * ((x : ℂ) + (yL N : ℂ) * I) = wL N (x + yL N) := by
  apply Complex.ext
  · rw [om_mul_re, wL_re]; simp only [yL, add_re, ofReal_re, mul_re, ofReal_im, I_re, I_im, add_im, mul_im]
    linear_combination (1 / 4 + (N : ℝ) / 2) * Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  · rw [om_mul_im, wL_im]; simp only [yL, add_re, ofReal_re, mul_re, ofReal_im, I_re, I_im, add_im, mul_im]
    ring

/-- `I_N(s) = −∫_ℝ G(x + i y_N) dx`. -/
lemma IN_eq_line (N : ℕ) (s : ℂ) : IN N s = -∫ x : ℝ, G s ((x : ℂ) + (yL N : ℂ) * I) := by
  have h : (fun x : ℝ => G s ((x : ℂ) + (yL N : ℂ) * I)) = fun x => om * rsKer s (wL N (x + yL N)) := by
    funext x; simp only [G, om_mul_line]
  rw [h, integral_const_mul, integral_add_right_eq_self (fun τ => rsKer s (wL N τ)) (yL N)]
  unfold IN; ring

lemma integrable_line (N : ℕ) (s : ℂ) : Integrable fun τ : ℝ => rsKer s (wL N τ) :=
  ((integrable_prof (BN N)).const_mul (1 / 2 * Real.exp (Kp N s))).mono'
    (measurable_rsKer N s).aestronglyMeasurable (Eventually.of_forall fun τ => norm_rsKer_le N s τ)

lemma integrable_G_line (N : ℕ) (s : ℂ) : Integrable fun x : ℝ => G s ((x : ℂ) + (yL N : ℂ) * I) := by
  refine (((integrable_line N s).comp_add_right (yL N)).const_mul om).congr (Eventually.of_forall fun x => ?_)
  simp only [G, om_mul_line]

/-! ### Far from the real axis of `w`: the Gaussian bound -/

lemma norm_cpow_neg_le {w : ℂ} (hw0 : w ≠ 0) (p : ℂ) :
    ‖w ^ (-p)‖ ≤ Real.exp (π * |p.im|) * Real.exp (|p.re| * |Real.log ‖w‖|) := by
  rw [Complex.norm_cpow_of_ne_zero hw0, Real.rpow_def_of_pos (norm_pos_iff.2 hw0), div_eq_mul_inv,
    ← Real.exp_neg, mul_comm, neg_re, neg_im]
  apply mul_le_mul
  · apply Real.exp_le_exp.2
    have := Complex.abs_arg_le_pi w
    have h : |arg w * -p.im| ≤ π * |p.im| := by
      rw [abs_mul, abs_neg]; exact mul_le_mul_of_nonneg_right this (abs_nonneg _)
    linarith [neg_abs_le (arg w * -p.im)]
  · apply Real.exp_le_exp.2
    calc Real.log ‖w‖ * -p.re ≤ |Real.log ‖w‖ * -p.re| := le_abs_self _
      _ = |p.re| * |Real.log ‖w‖| := by rw [abs_mul, abs_neg, mul_comm]
  · exact (Real.exp_pos _).le
  · exact (Real.exp_pos _).le

/-- `1 ≤ |e^{iπw} − e^{−iπw}|` once `|Im w| ≥ 1`. -/
lemma den_ge_one {w : ℂ} (hw : 1 ≤ |w.im|) : 1 ≤ ‖cexp (π * I * w) - cexp (-(π * I * w))‖ := by
  have h1 : ‖cexp (π * I * w)‖ = Real.exp (-(π * w.im)) := by
    rw [Complex.norm_exp]; congr 1; simp
  have h2 : ‖cexp (-(π * I * w))‖ = Real.exp (π * w.im) := by
    rw [Complex.norm_exp]; congr 1; simp
  have hπ := Real.pi_gt_three
  rcases le_abs'.1 hw with h | h
  · -- `Im w ≤ −1`
    have := norm_sub_norm_le (cexp (π * I * w)) (cexp (-(π * I * w)))
    rw [h1, h2] at this
    have e1 := Real.add_one_le_exp (-(π * w.im))
    have e2 : Real.exp (π * w.im) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
    nlinarith
  · have := norm_sub_norm_le (cexp (-(π * I * w))) (cexp (π * I * w))
    rw [norm_sub_rev, h1, h2] at this
    rw [norm_sub_rev]
    have e1 := Real.add_one_le_exp (π * w.im)
    have e2 : Real.exp (-(π * w.im)) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
    rw [norm_sub_rev] at this
    nlinarith

lemma abs_log_le (r : ℝ) (hr : 1 / 3 ≤ r) : |Real.log r| ≤ Real.log 3 + r := by
  have hr0 : 0 < r := by linarith
  have hl3 : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
  rw [abs_le]
  constructor
  · have := Real.log_le_log (by norm_num) hr
    rw [one_div, Real.log_inv] at this
    linarith
  · have := Real.log_le_sub_one_of_pos hr0
    linarith

/-- **Gaussian bound away from the poles**: for `|y| ≥ 1/3` and `|x| ≥ |y| + 2`,
`‖G(x+iy)‖ ≤ e^{π|Im s| + |Re s|(log 3 + |y|) + πy²} · e^{|Re s||x| − πx²}`. -/
lemma norm_G_far (s : ℂ) {x y : ℝ} (hy : 1 / 3 ≤ |y|) (hx : |y| + 2 ≤ |x|) :
    ‖G s ((x : ℂ) + (y : ℂ) * I)‖ ≤
      Real.exp (π * |s.im| + |s.re| * (Real.log 3 + |y|) + π * y ^ 2) * Real.exp (|s.re| * |x| - π * x ^ 2) := by
  set ζ : ℂ := (x : ℂ) + (y : ℂ) * I
  set w := om * ζ
  have hζre : ζ.re = x := by simp [ζ]
  have hζim : ζ.im = y := by simp [ζ]
  have hnw : ‖w‖ = ‖ζ‖ := norm_om_mul ζ
  have hζy : |y| ≤ ‖ζ‖ := by rw [← hζim]; exact Complex.abs_im_le_norm ζ
  have hζx : ‖ζ‖ ≤ |x| + |y| := by
    have := Complex.norm_le_abs_re_add_abs_im ζ; rwa [hζre, hζim] at this
  have hw0 : w ≠ 0 := by
    intro h; have : ‖w‖ = 0 := by rw [h, norm_zero]
    rw [hnw] at this; linarith
  -- denominator
  have hden : 1 ≤ ‖cexp (π * I * w) - cexp (-(π * I * w))‖ := by
    apply den_ge_one
    rw [om_mul_im, hζre, hζim, abs_mul, abs_of_pos hh_pos]
    have : 2 ≤ |x + y| := by
      have := abs_sub_abs_le_abs_sub x (-y); rw [abs_neg, sub_neg_eq_add] at this; linarith
    nlinarith [hh_ge]
  -- numerator pieces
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
  unfold G rsKer
  rw [norm_mul, norm_om, one_mul, norm_div, norm_mul]
  refine (div_le_self (by positivity) hden).trans ?_
  rw [hexp]
  have hσ : 0 ≤ |s.re| := abs_nonneg _
  have step : ‖w ^ (-s)‖ ≤ Real.exp (π * |s.im|) * Real.exp (|s.re| * (Real.log 3 + |x| + |y|)) :=
    hpow.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hlog hσ))
      (Real.exp_pos _).le)
  refine (mul_le_mul_of_nonneg_right step (Real.exp_pos _).le).trans (le_of_eq ?_)
  rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; ring

/-- `e^{|σ|V − πV²} ≤ e^{σ²/2} e^{−V²/2}`. -/
lemma exp_lin_quad_le (a V : ℝ) :
    Real.exp (a * |V| - π * V ^ 2) ≤ Real.exp (a ^ 2 / 2) * Real.exp (-(1 / 2) * V ^ 2) := by
  rw [← Real.exp_add]; apply Real.exp_le_exp.2
  have hπ := Real.pi_gt_three
  have hV : |V| ^ 2 = V ^ 2 := sq_abs V
  nlinarith [sq_nonneg (a - |V|), sq_nonneg V]

/-! ### The simple pole -/

/-- **Principal part at a simple zero of the denominator.** If `h`, `D` are holomorphic on an open `U ∋ p`,
`D p = 0` and `D'(p) = d ≠ 0`, then `h/D − (h p/d)/(ζ − p)` is bounded near `p`. -/
lemma pole_isBigO {h D : ℂ → ℂ} {U : Set ℂ} {p d : ℂ} (hU : IsOpen U) (hp : p ∈ U)
    (hh' : DifferentiableOn ℂ h U) (hD : DifferentiableOn ℂ D U) (hDp : D p = 0) (hd : HasDerivAt D d p)
    (hd0 : d ≠ 0) :
    (fun ζ => h ζ / D ζ - h p / d / (ζ - p)) =O[𝓝[≠] p] (1 : ℂ → ℂ) := by
  have hUn : U ∈ 𝓝 p := hU.mem_nhds hp
  set E := dslope D p
  have hE : DifferentiableOn ℂ E U := (Complex.differentiableOn_dslope hUn).2 hD
  have hEp : E p = d := by simp only [E, dslope_same, hd.deriv]
  set g : ℂ → ℂ := fun ζ => h ζ * d - h p * E ζ
  have hg : DifferentiableOn ℂ g U := (hh'.mul_const d).sub (hE.const_mul (h p))
  have hgp : g p = 0 := by simp only [g, hEp]; ring
  set Q := dslope g p
  have hQ : ContinuousAt Q p :=
    continuousAt_dslope_same.2 (hg.differentiableAt hUn)
  have hEc : ContinuousAt E p := (hE.differentiableAt hUn).continuousAt
  have hcont : ContinuousAt (fun ζ => Q ζ / (E ζ * d)) p :=
    hQ.div (hEc.mul continuousAt_const) (by rw [hEp]; exact mul_ne_zero hd0 hd0)
  have hbig : (fun ζ => Q ζ / (E ζ * d)) =O[𝓝 p] (1 : ℂ → ℂ) :=
    hcont.norm.isBoundedUnder_le.isBigO_one ℂ
  have hEne : ∀ᶠ ζ in 𝓝 p, E ζ ≠ 0 := hEc.eventually_ne (by rw [hEp]; exact hd0)
  refine (hbig.mono nhdsWithin_le_nhds).congr' ?_ EventuallyEq.rfl
  filter_upwards [nhdsWithin_le_nhds hEne, self_mem_nhdsWithin] with ζ hEζ hζ
  have hζp : ζ - p ≠ 0 := sub_ne_zero.2 hζ
  have hDζ : D ζ = (ζ - p) * E ζ := by
    have := sub_smul_dslope D p ζ
    rw [smul_eq_mul, hDp, sub_zero] at this; exact this.symm
  have hQζ : Q ζ = g ζ / (ζ - p) := by
    simp only [Q]; rw [dslope_of_ne _ hζ, slope_def_field, hgp, sub_zero]
  rw [hQζ, hDζ]
  simp only [g]
  field_simp

/-! ### The pole of `G` between `y_{n+1}` and `y_n` -/

/-- The pole `p_m = m ω̄`. -/
abbrev pole (m : ℕ) : ℂ := (m : ℂ) * omb

lemma om_mul_pole (m : ℕ) : om * pole m = m := by
  rw [pole, mul_comm (m : ℂ), ← mul_assoc, om_mul_omb, one_mul]

lemma pole_re (m : ℕ) : (pole m).re = m * hh := by rw [pole, omb_eq]; simp

lemma pole_im (m : ℕ) : (pole m).im = -(m * hh) := by rw [pole, omb_eq]; simp

/-- The numerator `ω (ωζ)^{−s} e^{iπ(ωζ)²}`. -/
abbrev Gnum (s ζ : ℂ) : ℂ := om * ((om * ζ) ^ (-s) * cexp (π * I * (om * ζ) ^ 2))

/-- The denominator `e^{iπωζ} − e^{−iπωζ}`. -/
abbrev Gden (ζ : ℂ) : ℂ := cexp (π * I * (om * ζ)) - cexp (-(π * I * (om * ζ)))

lemma G_eq (s ζ : ℂ) : G s ζ = Gnum s ζ / Gden ζ := by
  simp only [G, rsKer, Gnum, Gden]; ring

/-- The open set where `ωζ` is off the branch cut. -/
abbrev Uslit : Set ℂ := (fun ζ => om * ζ) ⁻¹' slitPlane

lemma isOpen_Uslit : IsOpen Uslit := isOpen_slitPlane.preimage (by fun_prop)

lemma Gnum_diff (s : ℂ) : DifferentiableOn ℂ (Gnum s) Uslit := by
  intro ζ hζ
  apply DifferentiableAt.differentiableWithinAt
  have h1 : DifferentiableAt ℂ (fun ζ => (om * ζ) ^ (-s)) ζ :=
    DifferentiableAt.cpow (by fun_prop) (differentiableAt_const _) hζ
  have h2 : DifferentiableAt ℂ (fun ζ => cexp (π * I * (om * ζ) ^ 2)) ζ := by fun_prop
  exact (h1.mul h2).const_mul om

lemma Gden_diff : Differentiable ℂ Gden := by unfold Gden; fun_prop

lemma Gden_eq (ζ : ℂ) : Gden ζ = 2 * I * Complex.sin (π * (om * ζ)) := den_eq _

lemma exp_pi_I_nat (m : ℕ) : cexp (π * I * m) = (-1) ^ m := by
  rw [show (π : ℂ) * I * m = m * (π * I) by ring, Complex.exp_nat_mul, Complex.exp_pi_mul_I]

lemma exp_neg_pi_I_nat (m : ℕ) : cexp (-(π * I * m)) = (-1) ^ m := by
  rw [Complex.exp_neg, exp_pi_I_nat, ← inv_pow, inv_neg, inv_one]

lemma Gden_pole (m : ℕ) : Gden (pole m) = 0 := by
  simp only [Gden, om_mul_pole, exp_pi_I_nat, exp_neg_pi_I_nat, sub_self]

lemma Gden_hasDeriv (m : ℕ) :
    HasDerivAt Gden (π * I * om * (2 * (-1) ^ m)) (pole m) := by
  have h1 : HasDerivAt (fun ζ : ℂ => π * I * (om * ζ)) (π * I * om) (pole m) := by
    have := ((hasDerivAt_id (pole m)).const_mul om).const_mul ((π : ℂ) * I)
    simpa [mul_assoc] using this
  have h2 : HasDerivAt (fun ζ : ℂ => cexp (π * I * (om * ζ))) (cexp (π * I * (om * pole m)) * (π * I * om))
      (pole m) := h1.cexp
  have h3 : HasDerivAt (fun ζ : ℂ => cexp (-(π * I * (om * ζ)))) (cexp (-(π * I * (om * pole m))) * -(π * I * om))
      (pole m) := h1.neg.cexp
  have := h2.sub h3
  convert this using 1
  rw [om_mul_pole, exp_pi_I_nat, exp_neg_pi_I_nat]; ring

lemma neg_one_pow_sq (m : ℕ) : ((-1 : ℂ) ^ m) ^ m = (-1) ^ m := by
  rcases Nat.even_or_odd m with h | h
  · rw [h.neg_one_pow, one_pow]
  · rw [h.neg_one_pow, h.neg_one_pow]

lemma Gnum_pole (s : ℂ) (m : ℕ) : Gnum s (pole m) = om * ((m : ℂ) ^ (-s) * (-1) ^ m) := by
  simp only [Gnum, om_mul_pole]
  congr 2
  rw [show (π : ℂ) * I * (m : ℂ) ^ 2 = ((m * m : ℕ) : ℂ) * (π * I) by push_cast; ring, Complex.exp_nat_mul,
    Complex.exp_pi_mul_I, pow_mul, neg_one_pow_sq]

lemma residue_value (s : ℂ) (m : ℕ) :
    Gnum s (pole m) / (π * I * om * (2 * (-1) ^ m)) = (m : ℂ) ^ (-s) / (2 * π * I) := by
  rw [Gnum_pole]
  have hom : om ≠ 0 := Complex.exp_ne_zero _
  have hpm : ((-1 : ℂ) ^ m) ≠ 0 := pow_ne_zero _ (by norm_num)
  have hπ : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
  field_simp

lemma G_principal (s : ℂ) {m : ℕ} (hm : 1 ≤ m) :
    (G s - fun ζ => (m : ℂ) ^ (-s) / (2 * π * I) / (ζ - pole m)) =O[𝓝[≠] pole m] (1 : ℂ → ℂ) := by
  have hp : pole m ∈ Uslit := by
    show om * pole m ∈ slitPlane
    rw [om_mul_pole]; exact Complex.mem_slitPlane_iff.2 (Or.inl (by simp; exact_mod_cast hm))
  have hd0 : (π : ℂ) * I * om * (2 * (-1) ^ m) ≠ 0 := by
    have hπ : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
    have := Complex.exp_ne_zero (π / 4 * I)
    simp [hπ, this, Complex.I_ne_zero]
  have := pole_isBigO isOpen_Uslit hp (Gnum_diff s) Gden_diff.differentiableOn (Gden_pole m) (Gden_hasDeriv m) hd0
  rw [residue_value] at this
  refine this.congr' ?_ EventuallyEq.rfl
  exact Eventually.of_forall fun ζ => by simp only [Pi.sub_apply, G_eq]

/-! ### Holomorphy on the strip minus the pole -/

lemma yL_succ_le (n : ℕ) : yL (n + 1) ≤ yL n := by
  simp only [yL]; push_cast; nlinarith [hh_pos]

lemma G_diff_strip (s : ℂ) (n : ℕ) {ζ : ℂ} (hζ1 : yL (n + 1) ≤ ζ.im) (hζ2 : ζ.im ≤ yL n)
    (hζp : ζ ≠ pole (n + 1)) : DifferentiableAt ℂ (G s) ζ := by
  have hy0 : ζ.im < 0 := by
    have : yL n < 0 := by simp only [yL]; nlinarith [hh_pos, (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    linarith
  have hslit : ζ ∈ Uslit := by
    show om * ζ ∈ slitPlane
    rw [Complex.mem_slitPlane_iff, om_mul_re, om_mul_im]
    by_cases h : hh * (ζ.re + ζ.im) = 0
    · left
      have : ζ.re + ζ.im = 0 := by
        rcases mul_eq_zero.1 h with h | h
        · exact absurd h hh_pos.ne'
        · exact h
      nlinarith [hh_pos]
    · right; exact h
  have hden : Gden ζ ≠ 0 := by
    rw [Gden_eq]
    intro h0
    rcases mul_eq_zero.1 h0 with h | h
    · simp [Complex.I_ne_zero] at h
    obtain ⟨k, hk⟩ := Complex.sin_eq_zero_iff.1 h
    have hπ : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
    have hw : om * ζ = k := by
      have := hk; rw [mul_comm (k : ℂ)] at this; exact mul_left_cancel₀ hπ this
    have hre := congrArg Complex.re hw
    have him := congrArg Complex.im hw
    rw [om_mul_re] at hre; rw [om_mul_im] at him
    simp only [intCast_re, intCast_im] at hre him
    have hsum : ζ.re + ζ.im = 0 := by
      rcases mul_eq_zero.1 him with h | h
      · exact absurd h hh_pos.ne'
      · exact h
    -- `k = −2 hh y`, and `y ∈ [y_{n+1}, y_n]` forces `k = n + 1`
    have hk' : (k : ℝ) = -(2 * hh) * ζ.im := by rw [← hre]; linarith
    simp only [yL] at hζ1 hζ2
    push_cast at hζ1 hζ2
    have hlo : ((n : ℝ) + 1 / 2) ≤ k := by
      rw [hk']; nlinarith [hh_sq, hh_pos]
    have hhi : (k : ℝ) ≤ (n : ℝ) + 1 + 1 / 2 := by
      rw [hk']; nlinarith [hh_sq, hh_pos]
    have hk1 : (n : ℤ) < k := by
      have : ((n : ℤ) : ℝ) < k := by push_cast; linarith
      exact_mod_cast this
    have hk2 : k < (n : ℤ) + 2 := by
      have : (k : ℝ) < ((n : ℤ) + 2 : ℤ) := by push_cast; linarith
      exact_mod_cast this
    have hkn : k = ((n + 1 : ℕ) : ℤ) := by push_cast; omega
    apply hζp
    have : om * ζ = om * pole (n + 1) := by rw [hw, om_mul_pole, hkn]; push_cast; ring
    exact mul_left_cancel₀ (Complex.exp_ne_zero _) this
  rw [show G s = fun ζ => Gnum s ζ / Gden ζ from funext (G_eq s)]
  exact ((Gnum_diff s).differentiableAt (isOpen_Uslit.mem_nhds hslit)).div
    (Gden_diff ζ) hden

/-! ### One strip: `I_n − I_{n+1} = (n+1)^{−s}` -/

lemma rect_eq (s : ℂ) (n : ℕ) {V : ℝ} (hV : (n : ℝ) + 2 ≤ V) :
    RectangleIntegral (G s) ((-V : ℝ) + (yL (n + 1) : ℂ) * I) ((V : ℂ) + (yL n : ℂ) * I) =
      ((n + 1 : ℕ) : ℂ) ^ (-s) := by
  set z : ℂ := ((-V : ℝ) : ℂ) + (yL (n + 1) : ℂ) * I
  set w : ℂ := (V : ℂ) + (yL n : ℂ) * I
  have hzre : z.re = -V := by simp [z]
  have hzim : z.im = yL (n + 1) := by simp [z]
  have hwre : w.re = V := by simp [w]
  have hwim : w.im = yL n := by simp [w]
  have hV0 : 0 < V := by have := (Nat.cast_nonneg n : (0 : ℝ) ≤ n); linarith
  have hpre := pole_re (n + 1)
  have hpim := pole_im (n + 1)
  have hle1 : z.re ≤ w.re := by rw [hzre, hwre]; linarith
  have hle2 : z.im ≤ w.im := by rw [hzim, hwim]; exact yL_succ_le n
  have hmem : Rectangle z w ∈ 𝓝 (pole (n + 1)) := by
    rw [rectangle_mem_nhds_iff, mem_reProdIm, uIoo_of_le hle1, uIoo_of_le hle2, hzre, hwre, hzim, hwim,
      hpre, hpim]
    simp only [yL, mem_Ioo]
    push_cast
    have hh1 := hh_le_one
    have hh0 := hh_pos
    have hn := (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
    refine ⟨⟨by nlinarith, by nlinarith⟩, ⟨by nlinarith, by nlinarith⟩⟩
  have hholo : HolomorphicOn (G s) (Rectangle z w \ {pole (n + 1)}) := by
    intro ζ hζ
    obtain ⟨hζR, hζp⟩ := hζ
    rw [Rectangle, mem_reProdIm, uIcc_of_le hle1, uIcc_of_le hle2, hzim, hwim] at hζR
    exact (G_diff_strip s n hζR.2.1 hζR.2.2 hζp).differentiableWithinAt
  have := ResidueTheoremOnRectangleWithSimplePole' hle1 hle2 hmem hholo (G_principal s (by omega))
  rw [RectangleIntegral'] at this
  have h2 : (2 * (π : ℂ) * I) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have := congrArg (fun u => (2 * (π : ℂ) * I) * u) this
  simp only [smul_eq_mul] at this
  rw [← mul_assoc, mul_one_div_cancel h2, one_mul] at this
  rw [this]; field_simp

lemma rect_expand (f : ℂ → ℂ) (a b c d : ℝ) :
    RectangleIntegral f ((a : ℂ) + (c : ℂ) * I) ((b : ℂ) + (d : ℂ) * I) =
      (∫ x in a..b, f ((x : ℂ) + (c : ℂ) * I)) - (∫ x in a..b, f ((x : ℂ) + (d : ℂ) * I)) +
      I • (∫ y in c..d, f ((b : ℂ) + (y : ℂ) * I)) - I • (∫ y in c..d, f ((a : ℂ) + (y : ℂ) * I)) := by
  simp [RectangleIntegral, HIntegral, VIntegral]

/-- The constant of the vertical-side bound on the strip `[y_{n+1}, y_n]`. -/
abbrev Cside (s : ℂ) (n : ℕ) : ℝ :=
  Real.exp (π * |s.im| + |s.re| * (Real.log 3 + ((n : ℝ) + 2)) + π * ((n : ℝ) + 2) ^ 2) *
    Real.exp (|s.re| ^ 2 / 2)

lemma side_le (s : ℂ) (n : ℕ) {V : ℝ} (hV : (n : ℝ) + 4 ≤ |V|) {y : ℝ} (hy1 : yL (n + 1) ≤ y)
    (hy2 : y ≤ yL n) : ‖G s ((V : ℂ) + (y : ℂ) * I)‖ ≤ Cside s n * Real.exp (-(1 / 2) * V ^ 2) := by
  have hn := (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
  have hh1 := hh_le_one
  have hh0 := hh_pos
  have hh2 := hh_ge
  simp only [yL] at hy1 hy2; push_cast at hy1
  have hyabs : |y| = -y := abs_of_neg (by nlinarith)
  have hylo : 1 / 3 ≤ |y| := by rw [hyabs]; nlinarith
  have hyhi : |y| ≤ (n : ℝ) + 2 := by rw [hyabs]; nlinarith
  have hfar := norm_G_far s (x := V) hylo (by linarith)
  refine hfar.trans ?_
  have hσ := abs_nonneg s.re
  have hA : Real.exp (π * |s.im| + |s.re| * (Real.log 3 + |y|) + π * y ^ 2) ≤
      Real.exp (π * |s.im| + |s.re| * (Real.log 3 + ((n : ℝ) + 2)) + π * ((n : ℝ) + 2) ^ 2) := by
    apply Real.exp_le_exp.2
    have hy2' : y ^ 2 ≤ ((n : ℝ) + 2) ^ 2 := by
      rw [← sq_abs y]; exact pow_le_pow_left₀ (abs_nonneg _) hyhi 2
    have := Real.pi_pos
    nlinarith [mul_le_mul_of_nonneg_left hyhi hσ]
  have hB := exp_lin_quad_le |s.re| V
  calc _ ≤ Real.exp (π * |s.im| + |s.re| * (Real.log 3 + ((n : ℝ) + 2)) + π * ((n : ℝ) + 2) ^ 2) *
        (Real.exp (|s.re| ^ 2 / 2) * Real.exp (-(1 / 2) * V ^ 2)) :=
        mul_le_mul hA hB (Real.exp_pos _).le (Real.exp_pos _).le
    _ = _ := by simp only [Cside]; ring

/-- **One strip**: `I_n(s) − I_{n+1}(s) = (n+1)^{−s}`. -/
theorem IN_step (s : ℂ) (n : ℕ) : IN n s - IN (n + 1) s = ((n + 1 : ℕ) : ℂ) ^ (-s) := by
  set F := G s
  set yb := yL (n + 1)
  set yt := yL n
  have hbt : yb ≤ yt := yL_succ_le n
  have hside : ∀ V : ℝ, (n : ℝ) + 4 ≤ |V| →
      ‖∫ y in yb..yt, F ((V : ℂ) + (y : ℂ) * I)‖ ≤ Cside s n * Real.exp (-(1 / 2) * V ^ 2) * |yt - yb| :=
    fun V hV => intervalIntegral.norm_integral_le_of_norm_le_const fun y hy => by
      rw [uIoc_of_le hbt] at hy; exact side_le s n hV hy.1.le hy.2
  have hrect : ∀ V : ℝ, (n : ℝ) + 4 ≤ V →
      (∫ x in (-V)..V, F ((x : ℂ) + (yb : ℂ) * I)) - (∫ x in (-V)..V, F ((x : ℂ) + (yt : ℂ) * I)) +
      I • (∫ y in yb..yt, F ((V : ℂ) + (y : ℂ) * I)) - I • (∫ y in yb..yt, F (((-V : ℝ) : ℂ) + (y : ℂ) * I))
        = ((n + 1 : ℕ) : ℂ) ^ (-s) := by
    intro V hV
    have := rect_eq s n (V := V) (by linarith)
    rw [← this, rect_expand]
  have hlim : Tendsto (fun V : ℝ =>
      (∫ x in (-V)..V, F ((x : ℂ) + (yb : ℂ) * I)) - (∫ x in (-V)..V, F ((x : ℂ) + (yt : ℂ) * I)) +
      I • (∫ y in yb..yt, F ((V : ℂ) + (y : ℂ) * I)) - I • (∫ y in yb..yt, F (((-V : ℝ) : ℂ) + (y : ℂ) * I)))
      atTop (𝓝 ((∫ x : ℝ, F ((x : ℂ) + (yb : ℂ) * I)) - (∫ x : ℝ, F ((x : ℂ) + (yt : ℂ) * I)) + I • (0 : ℂ)
        - I • (0 : ℂ))) := by
    have h0 := intervalIntegral_tendsto_integral (integrable_G_line (n + 1) s) tendsto_neg_atTop_atBot tendsto_id
    have h1 := intervalIntegral_tendsto_integral (integrable_G_line n s) tendsto_neg_atTop_atBot tendsto_id
    have hM : Tendsto (fun V : ℝ => Cside s n * Real.exp (-(1 / 2) * V ^ 2) * |yt - yb|) atTop (𝓝 0) := by
      simpa using (tendsto_halfGauss_atTop.const_mul (Cside s n)).mul_const |yt - yb|
    have hs1 : Tendsto (fun V : ℝ => ∫ y in yb..yt, F ((V : ℂ) + (y : ℂ) * I)) atTop (𝓝 0) := by
      refine squeeze_zero_norm' ?_ hM
      filter_upwards [eventually_ge_atTop ((n : ℝ) + 4)] with V hV
      exact hside V (by rw [abs_of_nonneg (by have := (Nat.cast_nonneg n : (0 : ℝ) ≤ n); linarith)]; exact hV)
    have hs2 : Tendsto (fun V : ℝ => ∫ y in yb..yt, F (((-V : ℝ) : ℂ) + (y : ℂ) * I)) atTop (𝓝 0) := by
      refine squeeze_zero_norm' ?_ hM
      filter_upwards [eventually_ge_atTop ((n : ℝ) + 4)] with V hV
      have := hside (-V) (by
        rw [abs_neg, abs_of_nonneg (by have := (Nat.cast_nonneg n : (0 : ℝ) ≤ n); linarith)]; exact hV)
      simpa using this
    exact ((h0.sub h1).add (hs1.const_smul I)).sub (hs2.const_smul I)
  have hev : (fun V : ℝ =>
      (∫ x in (-V)..V, F ((x : ℂ) + (yb : ℂ) * I)) - (∫ x in (-V)..V, F ((x : ℂ) + (yt : ℂ) * I)) +
      I • (∫ y in yb..yt, F ((V : ℂ) + (y : ℂ) * I)) - I • (∫ y in yb..yt, F (((-V : ℝ) : ℂ) + (y : ℂ) * I)))
      =ᶠ[atTop] fun _ => ((n + 1 : ℕ) : ℂ) ^ (-s) := by
    filter_upwards [eventually_ge_atTop ((n : ℝ) + 4)] with V hV using hrect V hV
  have := tendsto_nhds_unique (hlim.congr' hev) tendsto_const_nhds
  simp only [smul_zero, add_zero, sub_zero] at this
  rw [IN_eq_line, IN_eq_line, ← this]
  ring

/-- **Telescoped**: `I_0(s) = ∑_{k=1}^N k^{−s} + I_N(s)`. -/
theorem IN_zero_eq (s : ℂ) (N : ℕ) : IN 0 s = ∑ k ∈ Finset.Icc 1 N, (k : ℂ) ^ (-s) + IN N s := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih]
    have := IN_step s N
    linear_combination this

/-- **Polymath's residue expansion `RSResidues`, proved** (for every `s`, not only `s ∉ ℤ`). -/
theorem rsResidues : RSResidues := by
  intro N s _
  simp only [R0, r0]
  rw [IN_zero_eq s N, mul_add, Finset.mul_sum]

/-- `ApproxDisk X` from the three named statements left on main (D4d-6a's `approxDisk_of_props''''` with
`RSResidues` discharged). -/
theorem approxDisk_of_props_res (hRS : RSFormula) (hAr : AriasRS) (hRA : RemainderFromArias) :
    Assembly.ApproxDisk X :=
  Normalise.approxDisk_of_props'''' hRS rsResidues hAr hRA

/-- D4c-5c's `Λ ≤ 0.13963` with `RSResidues` discharged. -/
theorem deBruijnNewmanConstant_le_heatFlow_of_approxProps_res {b : ℝ} (hb1 : 1 / 2 ≤ b) (hb2 : b ≤ 7 / 8)
    (hb : DbnConverse.ZetaZeroFreeRight b) (hhead : LogDeriv.HeadLemma X)
    (hRS : RSFormula) (hAr : AriasRS) (hRA : RemainderFromArias)
    (hs : Rows.RowScalarsAll) (hk : ∀ i < 24, LogDeriv.TopSimpleAttain i) :
    DeBruijnNewman.deBruijnNewmanConstant ≤ ((13963 / 100000 : ℝ) : EReal) :=
  Normalise.deBruijnNewmanConstant_le_heatFlow_of_approxProps'''' hb1 hb2 hb hhead hRS rsResidues hAr hRA hs hk

end DbnConverse.HeatFlow.Residues
