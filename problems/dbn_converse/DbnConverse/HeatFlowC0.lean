import DbnConverse.HeatFlowSaddle
import DbnConverse.HeatFlowResidues

/-!
# Heat-flow rung D4d-9 R2: the leading Riemann–Siegel coefficient `C₀`

Rung R1 (`HeatFlowSaddle.lean`)
wrote `Q_N(u) = e^{iπ/8} ∫ e^{2πiz²} e^{h_u(z)} / (2i cos(πητ)) dτ`, `z = ρ/2 + ητ`, `η = e^{iπ/4}`. Here we treat
the `h = 0` term

    `C₀int(ρ) = e^{iπ/8} ∫_ℝ e^{2πiz²} / (2i cos(πητ)) dτ`,

a Mordell integral with Gaussian `e^{2πiw²}` (twice the `e^{iπw²}` of `HeatFlowMordell` on; that file is not on
main and its kernel is different, so the three-relation argument is redone here for this kernel):

* (a) **Residue at `w = 1`.** `F_0(p) − F_1(p) = −e^p` (`Fq_step`), the rectangle argument of D4d-8a
  (`HeatFlowResidues.lean`) with the entire numerator `e^{pw} e^{2πiw²}`; the residue carries `(−1)^m`.
* (b) **Translation.** `k(w+1) = −e^{4πiw} k(w)`, so `F_1(p) = −e^p F_0(p + 4πi)` (`Fq_one`).
* (c) **Gaussian.** `(1 − e^{2πiw})/(e^{iπw} − e^{−iπw}) = −e^{iπw}`, so `F_0(p) − F_0(p + 2πi)` is a complex Gaussian
  (`Fq_sub_shift`; Mathlib's `integral_cexp_quadratic`), applied at `p` and `p + 2πi`.

Eliminating gives `F_0(p)(1 + e^p) = e^p(g(p) + g(p + 2πi) − 1)` for every `p` (`Fq_closed`). At
`p = −2πi(1 − ρ)` this is, after the exponent bookkeeping,

    `C₀int(ρ) · 2cos(πρ) = e^{πi(ρ²/2 + 3/8)} − i√2 cos(πρ/2)`   (`C0int_mul_cos`, every real `ρ`),

so `C₀int = C0f` wherever `cos πρ ≠ 0` (`C0int_eq_C0f`): Polymath's (C0-def) is the `h = 0` saddle integral.

**The bound.** `‖C0f ρ‖ ≤ 1/2` on `[−1, 1]` (`norm_C0f_le`; equality at `ρ = ±1`). With `u = √2 cos(πρ/2) ≥ 0`,
`P = π(ρ − 1/2)/4`, `Q = π(ρ + 1/2)/4` and `S = sin(π(ρ² − 1/4)/4)`, the claim `‖numerator‖² ≤ cos²πρ` is
`u((u − 1)²(u + 2) − 4S²) ≥ 0` with `u − 1 = −2√2 sin P sin Q`; it follows from `|S| ≤ 4|PQ|/π` and
`2|x||y| ≤ π|sin x||sin y|` for `|x| ≤ π/8`, `|y| ≤ 3π/8` (`x − x³/6 < sin x`; room about 17%). The two removable
points `ρ = ±1/2` are reached by continuity of `C₀int` (dominated convergence): `‖C0int ρ‖ ≤ 1/2` for **every**
`ρ ∈ [−1, 1]` (`norm_C0int_le`).

Float check (mpmath, NOT a certificate): `d4d/d4d9/r2/c0_float.py` → `c0_float.out`.

PROVED here (no hypotheses, standard axioms): `Fq_step`, `Fq_one`, `Fq_sub_shift`, `Fq_closed`, `C0int_eq`,
`C0int_mul_cos`, `C0int_eq_C0f`, `norm_C0f_le`, `continuous_C0int`, `norm_C0int_le`.
-/

open Complex MeasureTheory Set Filter Topology Asymptotics
open scoped Real Interval

noncomputable section

namespace DbnConverse.HeatFlow.C0

open DbnConverse.HeatFlow.Approx DbnConverse.HeatFlow.SubGaussian DbnConverse.HeatFlow.Shift
  DbnConverse.HeatFlow.PointBounds DbnConverse.HeatFlow DbnConverse.HeatFlow.Residues

/-! ### The kernel and the line integrals -/

/-- `k(w) = e^{2πiw²}/(e^{iπw} − e^{−iπw})`. -/
def hK2 (w : ℂ) : ℂ := cexp (2 * π * I * w ^ 2) / (cexp (π * I * w) - cexp (-(π * I * w)))

/-- The integrand `e^{pw} k(w)`. -/
def mk2 (p w : ℂ) : ℂ := cexp (p * w) * hK2 w

/-- `F_N(p) = −ω ∫_ℝ e^{pw}k(w)|_{w = N + 1/2 + ωτ} dτ` (orientation of `Approx.IN`). -/
def Fq (N : ℕ) (p : ℂ) : ℂ := -cexp (π / 4 * I) * ∫ τ : ℝ, mk2 p (wL N τ)

lemma den_line_ne (N : ℕ) (τ : ℝ) : cexp (π * I * wL N τ) - cexp (-(π * I * wL N τ)) ≠ 0 := by
  intro h; have := norm_den_ge N τ; rw [h, norm_zero] at this; linarith

lemma continuous_mk2_line (p : ℂ) (N : ℕ) : Continuous fun τ : ℝ => mk2 p (wL N τ) := by
  unfold mk2 hK2
  refine Continuous.mul (by fun_prop) (Continuous.div (by fun_prop) (by fun_prop) (den_line_ne N))

lemma norm_cexp_mul_le (z u : ℂ) : ‖cexp (z * u)‖ ≤ Real.exp (‖z‖ * ‖u‖) := by
  rw [Complex.norm_exp, ← norm_mul]; exact Real.exp_le_exp.2 (Complex.re_le_norm _)

lemma cexp_two_sq (w : ℂ) : cexp (2 * π * I * w ^ 2) = cexp (π * I * w ^ 2) * cexp (π * I * w ^ 2) := by
  rw [← Complex.exp_add]; ring_nf

lemma norm_exp2_wL (N : ℕ) (τ : ℝ) :
    ‖cexp (2 * π * I * wL N τ ^ 2)‖ ≤ Real.exp (-π * τ ^ 2 + 4 * π * ((N : ℝ) + 1 / 2) * |τ|) := by
  rw [cexp_two_sq, norm_mul]
  have h := norm_exp_wL N τ
  calc _ ≤ Real.exp (-π * τ ^ 2 + 2 * π * ((N : ℝ) + 1 / 2) * |τ|) *
        Real.exp (-π * τ ^ 2 + 2 * π * ((N : ℝ) + 1 / 2) * |τ|) :=
        mul_le_mul h h (norm_nonneg _) (Real.exp_pos _).le
    _ ≤ _ := by
      rw [← Real.exp_add]; apply Real.exp_le_exp.2
      nlinarith [sq_nonneg τ, Real.pi_pos]

/-- **Pointwise bound on the line.** -/
lemma norm_mk2_line (p : ℂ) (N : ℕ) (τ : ℝ) :
    ‖mk2 p (wL N τ)‖ ≤ 1 / 2 * Real.exp (‖p‖ * ((N : ℝ) + 1 / 2)) *
      prof (2 * ‖p‖ + 4 * π * ((N : ℝ) + 1 / 2)) τ := by
  unfold mk2 hK2
  rw [norm_mul, norm_div]
  have h1 : ‖cexp (p * wL N τ)‖ ≤ Real.exp (‖p‖ * ((N : ℝ) + 1 / 2 + 2 * |τ|)) :=
    (norm_cexp_mul_le p _).trans (Real.exp_le_exp.2
      (mul_le_mul_of_nonneg_left (norm_wL_le N τ) (norm_nonneg p)))
  have h2 := norm_exp2_wL N τ
  have h3 := norm_den_ge N τ
  have hq : ‖cexp (2 * π * I * wL N τ ^ 2)‖ / ‖cexp (π * I * wL N τ) - cexp (-(π * I * wL N τ))‖ ≤
      Real.exp (-π * τ ^ 2 + 4 * π * ((N : ℝ) + 1 / 2) * |τ|) / 2 :=
    div_le_div₀ (Real.exp_pos _).le h2 (by norm_num) h3
  calc _ ≤ Real.exp (‖p‖ * ((N : ℝ) + 1 / 2 + 2 * |τ|)) *
        (Real.exp (-π * τ ^ 2 + 4 * π * ((N : ℝ) + 1 / 2) * |τ|) / 2) :=
        mul_le_mul h1 hq (by positivity) (Real.exp_pos _).le
    _ = _ := by
      simp only [prof]
      have e : ‖p‖ * ((N : ℝ) + 1 / 2 + 2 * |τ|) + (-π * τ ^ 2 + 4 * π * ((N : ℝ) + 1 / 2) * |τ|) =
          ‖p‖ * ((N : ℝ) + 1 / 2) + (-π * τ ^ 2 + (2 * ‖p‖ + 4 * π * ((N : ℝ) + 1 / 2)) * |τ|) := by ring
      rw [mul_div_assoc', ← Real.exp_add, e, Real.exp_add]; ring

lemma integrable_mk2_line (p : ℂ) (N : ℕ) : Integrable fun τ : ℝ => mk2 p (wL N τ) :=
  ((integrable_prof _).const_mul (1 / 2 * Real.exp (‖p‖ * ((N : ℝ) + 1 / 2)))).mono'
    (continuous_mk2_line p N).aestronglyMeasurable (Eventually.of_forall fun τ => norm_mk2_line p N τ)

/-! ### Rotated coordinates (as in D4d-8a) -/

/-- `G_p(ζ) = ω · e^{pωζ} k(ωζ)`. -/
def Gq (p ζ : ℂ) : ℂ := om * mk2 p (om * ζ)

lemma Fq_eq_line (N : ℕ) (p : ℂ) : Fq N p = -∫ x : ℝ, Gq p ((x : ℂ) + (yL N : ℂ) * I) := by
  have h : (fun x : ℝ => Gq p ((x : ℂ) + (yL N : ℂ) * I)) = fun x => om * mk2 p (wL N (x + yL N)) := by
    funext x; simp only [Gq, om_mul_line]
  rw [h, integral_const_mul, integral_add_right_eq_self (fun τ => mk2 p (wL N τ)) (yL N)]
  unfold Fq; ring

lemma integrable_Gq_line (N : ℕ) (p : ℂ) : Integrable fun x : ℝ => Gq p ((x : ℂ) + (yL N : ℂ) * I) := by
  refine (((integrable_mk2_line p N).comp_add_right (yL N)).const_mul om).congr (Eventually.of_forall fun x => ?_)
  simp only [Gq, om_mul_line]

/-- **Gaussian bound away from the poles**: for `|x| ≥ |y| + 2`,
`‖G_p(x+iy)‖ ≤ e^{‖p‖(|x|+|y|) − 2πx² + 2πy²}`. -/
lemma norm_Gq_far (p : ℂ) {x y : ℝ} (hx : |y| + 2 ≤ |x|) :
    ‖Gq p ((x : ℂ) + (y : ℂ) * I)‖ ≤ Real.exp (‖p‖ * (|x| + |y|) + (-(2 * π * x ^ 2) + 2 * π * y ^ 2)) := by
  set ζ : ℂ := (x : ℂ) + (y : ℂ) * I
  set w := om * ζ
  have hζre : ζ.re = x := by simp [ζ]
  have hζim : ζ.im = y := by simp [ζ]
  have hnw : ‖w‖ = ‖ζ‖ := norm_om_mul ζ
  have hζx : ‖ζ‖ ≤ |x| + |y| := by
    have := Complex.norm_le_abs_re_add_abs_im ζ; rwa [hζre, hζim] at this
  have hden : 1 ≤ ‖cexp (π * I * w) - cexp (-(π * I * w))‖ := by
    apply den_ge_one
    rw [om_mul_im, hζre, hζim, abs_mul, abs_of_pos hh_pos]
    have : 2 ≤ |x + y| := by
      have := abs_sub_abs_le_abs_sub x (-y); rw [abs_neg, sub_neg_eq_add] at this; linarith
    nlinarith [hh_ge]
  have hexp : ‖cexp (2 * π * I * w ^ 2)‖ = Real.exp (-(2 * π * x ^ 2) + 2 * π * y ^ 2) := by
    rw [Complex.norm_exp]
    have hre : ((2 : ℂ) * π * I * w ^ 2).re = -(2 * π) * (2 * w.re * w.im) := by
      simp [pow_two, Complex.mul_re, Complex.mul_im]; ring
    rw [hre, om_mul_re, om_mul_im, hζre, hζim]
    congr 1
    linear_combination (-(4 * π) * (x - y) * (x + y)) * hh_sq
  have hz : ‖cexp (p * w)‖ ≤ Real.exp (‖p‖ * (|x| + |y|)) :=
    (norm_cexp_mul_le p w).trans (Real.exp_le_exp.2
      (mul_le_mul_of_nonneg_left (by rw [hnw]; exact hζx) (norm_nonneg p)))
  unfold Gq mk2 hK2
  rw [norm_mul, norm_om, one_mul, norm_mul, norm_div]
  refine (mul_le_mul_of_nonneg_left (div_le_self (by positivity) hden) (norm_nonneg _)).trans ?_
  rw [hexp, Real.exp_add (‖p‖ * (|x| + |y|))]
  exact mul_le_mul_of_nonneg_right hz (Real.exp_pos _).le

/-! ### The simple pole at `w = m` -/

/-- The entire numerator `ω e^{pωζ} e^{2πi(ωζ)²}`. -/
abbrev Gqnum (p ζ : ℂ) : ℂ := om * (cexp (p * (om * ζ)) * cexp (2 * π * I * (om * ζ) ^ 2))

lemma Gq_eq (p ζ : ℂ) : Gq p ζ = Gqnum p ζ / Gden ζ := by
  simp only [Gq, mk2, hK2, Gqnum, Gden]; ring

lemma Gqnum_diff (p : ℂ) : Differentiable ℂ (Gqnum p) := by unfold Gqnum; fun_prop

lemma Gqnum_pole (p : ℂ) (m : ℕ) : Gqnum p (pole m) = om * cexp (p * m) := by
  simp only [Gqnum, om_mul_pole]
  rw [show (2 : ℂ) * π * I * (m : ℂ) ^ 2 = ((m * m : ℕ) : ℂ) * (2 * π * I) by push_cast; ring,
    Complex.exp_nat_mul_two_pi_mul_I, mul_one]

lemma residue_value_q (p : ℂ) (m : ℕ) :
    Gqnum p (pole m) / (π * I * om * (2 * (-1) ^ m)) = cexp (p * m) / (-1) ^ m / (2 * π * I) := by
  rw [Gqnum_pole]
  have hom : om ≠ 0 := Complex.exp_ne_zero _
  have hpm : ((-1 : ℂ) ^ m) ≠ 0 := pow_ne_zero _ (by norm_num)
  have hπ : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
  field_simp

lemma Gq_principal (p : ℂ) (m : ℕ) :
    (Gq p - fun ζ => cexp (p * m) / (-1) ^ m / (2 * π * I) / (ζ - pole m)) =O[𝓝[≠] pole m] (1 : ℂ → ℂ) := by
  have hd0 : (π : ℂ) * I * om * (2 * (-1) ^ m) ≠ 0 := by
    have hπ : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
    have := Complex.exp_ne_zero (π / 4 * I)
    simp [hπ, this, Complex.I_ne_zero]
  have := pole_isBigO isOpen_univ (mem_univ (pole m)) (Gqnum_diff p).differentiableOn
    Gden_diff.differentiableOn (Gden_pole m) (Gden_hasDeriv m) hd0
  rw [residue_value_q] at this
  refine this.congr' ?_ EventuallyEq.rfl
  exact Eventually.of_forall fun ζ => by simp only [Pi.sub_apply, Gq_eq]

/-- The denominator does not vanish on the closed strip `[y_{n+1}, y_n]` except at the pole `p_{n+1}`. -/
lemma Gden_ne_strip (n : ℕ) {ζ : ℂ} (hζ1 : yL (n + 1) ≤ ζ.im) (hζ2 : ζ.im ≤ yL n)
    (hζp : ζ ≠ pole (n + 1)) : Gden ζ ≠ 0 := by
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

lemma rect_eq_q (p : ℂ) (n : ℕ) {V : ℝ} (hV : (n : ℝ) + 2 ≤ V) :
    RectangleIntegral (Gq p) ((-V : ℝ) + (yL (n + 1) : ℂ) * I) ((V : ℂ) + (yL n : ℂ) * I) =
      cexp (p * ((n + 1 : ℕ) : ℂ)) / (-1) ^ (n + 1) := by
  set a : ℂ := ((-V : ℝ) : ℂ) + (yL (n + 1) : ℂ) * I
  set b : ℂ := (V : ℂ) + (yL n : ℂ) * I
  have hzre : a.re = -V := by simp [a]
  have hzim : a.im = yL (n + 1) := by simp [a]
  have hwre : b.re = V := by simp [b]
  have hwim : b.im = yL n := by simp [b]
  have hpre := pole_re (n + 1)
  have hpim := pole_im (n + 1)
  have hle1 : a.re ≤ b.re := by
    rw [hzre, hwre]; have := (Nat.cast_nonneg n : (0 : ℝ) ≤ n); linarith
  have hle2 : a.im ≤ b.im := by rw [hzim, hwim]; exact yL_succ_le n
  have hmem : Rectangle a b ∈ 𝓝 (pole (n + 1)) := by
    rw [rectangle_mem_nhds_iff, mem_reProdIm, uIoo_of_le hle1, uIoo_of_le hle2, hzre, hwre, hzim, hwim,
      hpre, hpim]
    simp only [yL, mem_Ioo]
    push_cast
    have hh1 := hh_le_one
    have hh0 := hh_pos
    have hn := (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
    refine ⟨⟨by nlinarith, by nlinarith⟩, ⟨by nlinarith, by nlinarith⟩⟩
  have hholo : HolomorphicOn (Gq p) (Rectangle a b \ {pole (n + 1)}) := by
    intro ζ hζ
    obtain ⟨hζR, hζp⟩ := hζ
    rw [Rectangle, mem_reProdIm, uIcc_of_le hle1, uIcc_of_le hle2, hzim, hwim] at hζR
    have hden := Gden_ne_strip n hζR.2.1 hζR.2.2 hζp
    rw [show Gq p = fun ζ => Gqnum p ζ / Gden ζ from funext (Gq_eq p)]
    exact ((Gqnum_diff p ζ).div (Gden_diff ζ) hden).differentiableWithinAt
  have := ResidueTheoremOnRectangleWithSimplePole' hle1 hle2 hmem hholo (Gq_principal p (n + 1))
  rw [RectangleIntegral'] at this
  have h2 : (2 * (π : ℂ) * I) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have := congrArg (fun u => (2 * (π : ℂ) * I) * u) this
  simp only [smul_eq_mul] at this
  rw [← mul_assoc, mul_one_div_cancel h2, one_mul] at this
  have hpm : ((-1 : ℂ) ^ (n + 1)) ≠ 0 := pow_ne_zero _ (by norm_num)
  rw [this]; field_simp

/-- The constant of the vertical-side bound on the strip `[y_{n+1}, y_n]`. -/
abbrev CsideQ (p : ℂ) (n : ℕ) : ℝ :=
  Real.exp (‖p‖ * ((n : ℝ) + 2) + 2 * π * ((n : ℝ) + 2) ^ 2) * Real.exp (‖p‖ ^ 2 / 2)

lemma side_le_q (p : ℂ) (n : ℕ) {V : ℝ} (hV : (n : ℝ) + 4 ≤ |V|) {y : ℝ} (hy1 : yL (n + 1) ≤ y)
    (hy2 : y ≤ yL n) : ‖Gq p ((V : ℂ) + (y : ℂ) * I)‖ ≤ CsideQ p n * Real.exp (-(1 / 2) * V ^ 2) := by
  have hn := (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
  have hh1 := hh_le_one
  have hh0 := hh_pos
  have hh2 := hh_ge
  simp only [yL] at hy1 hy2; push_cast at hy1
  have hyabs : |y| = -y := abs_of_neg (by nlinarith)
  have hyhi : |y| ≤ (n : ℝ) + 2 := by rw [hyabs]; nlinarith
  have hfar := norm_Gq_far p (x := V) (y := y) (by linarith)
  refine hfar.trans ?_
  have hz := norm_nonneg p
  have hy2' : y ^ 2 ≤ ((n : ℝ) + 2) ^ 2 := by
    rw [← sq_abs y]; exact pow_le_pow_left₀ (abs_nonneg _) hyhi 2
  have hB := exp_lin_quad_le ‖p‖ V
  have hB' : Real.exp (‖p‖ * |V| - 2 * π * V ^ 2) ≤ Real.exp (‖p‖ * |V| - π * V ^ 2) :=
    Real.exp_le_exp.2 (by nlinarith [sq_nonneg V, Real.pi_pos])
  have e : ‖p‖ * (|V| + |y|) + (-(2 * π * V ^ 2) + 2 * π * y ^ 2) =
      (‖p‖ * |y| + 2 * π * y ^ 2) + (‖p‖ * |V| - 2 * π * V ^ 2) := by ring
  rw [e, Real.exp_add]
  have hA : Real.exp (‖p‖ * |y| + 2 * π * y ^ 2) ≤
      Real.exp (‖p‖ * ((n : ℝ) + 2) + 2 * π * ((n : ℝ) + 2) ^ 2) := by
    apply Real.exp_le_exp.2
    have := Real.pi_pos
    nlinarith [mul_le_mul_of_nonneg_left hyhi hz]
  calc _ ≤ Real.exp (‖p‖ * ((n : ℝ) + 2) + 2 * π * ((n : ℝ) + 2) ^ 2) *
        (Real.exp (‖p‖ ^ 2 / 2) * Real.exp (-(1 / 2) * V ^ 2)) :=
        mul_le_mul hA (hB'.trans hB) (Real.exp_pos _).le (Real.exp_pos _).le
    _ = _ := by simp only [CsideQ]; ring

/-- **(a) One strip**: `F_n(p) − F_{n+1}(p) = e^{(n+1)p}/(−1)^{n+1}`. -/
theorem Fq_step (p : ℂ) (n : ℕ) :
    Fq n p - Fq (n + 1) p = cexp (p * ((n + 1 : ℕ) : ℂ)) / (-1) ^ (n + 1) := by
  set F := Gq p
  set yb := yL (n + 1)
  set yt := yL n
  set R := cexp (p * ((n + 1 : ℕ) : ℂ)) / (-1) ^ (n + 1)
  have hbt : yb ≤ yt := yL_succ_le n
  have hside : ∀ V : ℝ, (n : ℝ) + 4 ≤ |V| →
      ‖∫ y in yb..yt, F ((V : ℂ) + (y : ℂ) * I)‖ ≤ CsideQ p n * Real.exp (-(1 / 2) * V ^ 2) * |yt - yb| :=
    fun V hV => intervalIntegral.norm_integral_le_of_norm_le_const fun y hy => by
      rw [uIoc_of_le hbt] at hy; exact side_le_q p n hV hy.1.le hy.2
  have hrect : ∀ V : ℝ, (n : ℝ) + 4 ≤ V →
      (∫ x in (-V)..V, F ((x : ℂ) + (yb : ℂ) * I)) - (∫ x in (-V)..V, F ((x : ℂ) + (yt : ℂ) * I)) +
      I • (∫ y in yb..yt, F ((V : ℂ) + (y : ℂ) * I)) - I • (∫ y in yb..yt, F (((-V : ℝ) : ℂ) + (y : ℂ) * I))
        = R := by
    intro V hV
    rw [← rect_expand]
    exact rect_eq_q p n (V := V) (by linarith)
  have hlim : Tendsto (fun V : ℝ =>
      (∫ x in (-V)..V, F ((x : ℂ) + (yb : ℂ) * I)) - (∫ x in (-V)..V, F ((x : ℂ) + (yt : ℂ) * I)) +
      I • (∫ y in yb..yt, F ((V : ℂ) + (y : ℂ) * I)) - I • (∫ y in yb..yt, F (((-V : ℝ) : ℂ) + (y : ℂ) * I)))
      atTop (𝓝 ((∫ x : ℝ, F ((x : ℂ) + (yb : ℂ) * I)) - (∫ x : ℝ, F ((x : ℂ) + (yt : ℂ) * I)) + I • (0 : ℂ)
        - I • (0 : ℂ))) := by
    have h0 := intervalIntegral_tendsto_integral (integrable_Gq_line (n + 1) p) tendsto_neg_atTop_atBot
      tendsto_id
    have h1 := intervalIntegral_tendsto_integral (integrable_Gq_line n p) tendsto_neg_atTop_atBot tendsto_id
    have hM : Tendsto (fun V : ℝ => CsideQ p n * Real.exp (-(1 / 2) * V ^ 2) * |yt - yb|) atTop (𝓝 0) := by
      simpa using (tendsto_halfGauss_atTop.const_mul (CsideQ p n)).mul_const |yt - yb|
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
      =ᶠ[atTop] fun _ => R := by
    filter_upwards [eventually_ge_atTop ((n : ℝ) + 4)] with V hV using hrect V hV
  have := tendsto_nhds_unique (hlim.congr' hev) tendsto_const_nhds
  simp only [smul_zero, add_zero, sub_zero] at this
  rw [Fq_eq_line, Fq_eq_line, ← this]
  ring

/-! ### (b) Translation by one -/

lemma exp_pi_I' : cexp (π * I) = -1 := Complex.exp_pi_mul_I

lemma exp_neg_pi_I' : cexp (-(π * I)) = -1 := by rw [Complex.exp_neg, exp_pi_I']; norm_num

lemma exp_two_pi_I' : cexp (2 * π * I) = 1 := Complex.exp_two_pi_mul_I

/-- `k(w + 1) = −e^{4πiw} k(w)`. -/
lemma hK2_add_one (w : ℂ) : hK2 (w + 1) = -(cexp (4 * π * I * w) * hK2 w) := by
  unfold hK2
  have e1 : cexp (2 * π * I * (w + 1) ^ 2) = cexp (2 * π * I * w ^ 2) * cexp (4 * π * I * w) := by
    rw [show (2 : ℂ) * π * I * (w + 1) ^ 2 = 2 * π * I * w ^ 2 + 4 * π * I * w + 2 * π * I by ring,
      Complex.exp_add, Complex.exp_add, exp_two_pi_I', mul_one]
  have e2 : cexp (π * I * (w + 1)) = -cexp (π * I * w) := by
    rw [show (π : ℂ) * I * (w + 1) = π * I * w + π * I by ring, Complex.exp_add, exp_pi_I']; ring
  have e3 : cexp (-(π * I * (w + 1))) = -cexp (-(π * I * w)) := by
    rw [show -((π : ℂ) * I * (w + 1)) = -(π * I * w) + -(π * I) by ring, Complex.exp_add, exp_neg_pi_I']; ring
  rw [e1, e2, e3, show -cexp (π * I * w) - -cexp (-(π * I * w)) = -(cexp (π * I * w) - cexp (-(π * I * w)))
    by ring, div_neg, mul_div_assoc', mul_comm (cexp (2 * π * I * w ^ 2))]

/-- `e^{p(w+1)} k(w+1) = −e^p · e^{(p+4πi)w} k(w)`. -/
lemma mk2_add_one (p w : ℂ) : mk2 p (w + 1) = -(cexp p * mk2 (p + 4 * π * I) w) := by
  unfold mk2
  rw [hK2_add_one, show p * (w + 1) = p + p * w by ring, show (p + 4 * π * I) * w = p * w + 4 * π * I * w by ring,
    Complex.exp_add, Complex.exp_add]
  ring

lemma wL_one (τ : ℝ) : wL 1 τ = wL 0 τ + 1 := by simp only [wL]; push_cast; ring

/-- **(b)** `F_1(p) = −e^p F_0(p + 4πi)`. -/
theorem Fq_one (p : ℂ) : Fq 1 p = -(cexp p * Fq 0 (p + 4 * π * I)) := by
  unfold Fq
  simp_rw [wL_one, mk2_add_one]
  rw [integral_neg, integral_const_mul]; ring

/-! ### (c) The Gaussian difference -/

/-- `e^{pw}k(w) − e^{(p+2πi)w}k(w) = −e^{pw + 2πiw² + iπw}` off the zeros of the denominator. -/
lemma mk2_sub_shift (p w : ℂ) (hd : cexp (π * I * w) - cexp (-(π * I * w)) ≠ 0) :
    mk2 p w - mk2 (p + 2 * π * I) w = -cexp (p * w + 2 * π * I * w ^ 2 + π * I * w) := by
  unfold mk2 hK2
  have hqq : cexp (π * I * w) * cexp (-(π * I * w)) = 1 := by
    rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  have hsq : cexp (2 * π * I * w) = cexp (π * I * w) ^ 2 := by
    rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have e1 : cexp ((p + 2 * π * I) * w) = cexp (p * w) * cexp (π * I * w) ^ 2 := by
    rw [show (p + 2 * π * I) * w = p * w + 2 * π * I * w by ring, Complex.exp_add, hsq]
  have e2 : cexp (p * w + 2 * π * I * w ^ 2 + π * I * w) =
      cexp (p * w) * cexp (2 * π * I * w ^ 2) * cexp (π * I * w) := by
    rw [Complex.exp_add, Complex.exp_add]
  rw [e1, e2]
  generalize cexp (p * w) = a
  generalize cexp (2 * π * I * w ^ 2) = E
  generalize cexp (π * I * w) = q at hd hqq ⊢
  generalize cexp (-(π * I * w)) = q' at hd hqq ⊢
  field_simp
  linear_combination (-(a * E)) * hqq

lemma om_sq : om ^ 2 = I := by
  show cexp (π / 4 * I) ^ 2 = I
  rw [← Complex.exp_nat_mul, show ((2 : ℕ) : ℂ) * (π / 4 * I) = π / 2 * I by push_cast; ring,
    Complex.exp_pi_div_two_mul_I]

/-- The exponent along the line `w = 1/2 + ωτ`. -/
lemma expo_line2 (p : ℂ) (τ : ℝ) :
    p * wL 0 τ + 2 * π * I * wL 0 τ ^ 2 + π * I * wL 0 τ =
      (-(2 * π : ℂ)) * (τ : ℂ) ^ 2 + (om * (p + 3 * π * I)) * τ + (p / 2 + π * I) := by
  simp only [wL, Nat.cast_zero, zero_add]
  have h := om_sq
  linear_combination (2 * π * I * (τ : ℂ) ^ 2) * h + (2 * π * (τ : ℂ) ^ 2) * I_sq

/-- `(1/2)^{1/2} = 1/√2` in `ℂ`. -/
lemma half_cpow_half : ((1 / 2 : ℂ)) ^ (1 / 2 : ℂ) = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) := by
  have h := Complex.ofReal_cpow (x := (1 / 2 : ℝ)) (by norm_num) (1 / 2 : ℝ)
  push_cast at h
  rw [← h, ← Real.sqrt_eq_rpow, one_div, Real.sqrt_inv]

/-- The Gaussian value `g(p) = ω (1/√2) e^{i(p+3πi)²/8π + p/2 + iπ}`. -/
def gq (p : ℂ) : ℂ :=
  om * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * cexp (I * (p + 3 * π * I) ^ 2 / (8 * π) + (p / 2 + π * I))

/-- **(c)** `F_0(p) − F_0(p + 2πi) = g(p)`. -/
theorem Fq_sub_shift (p : ℂ) : Fq 0 p - Fq 0 (p + 2 * π * I) = gq p := by
  have hint : (∫ τ : ℝ, mk2 p (wL 0 τ)) - (∫ τ : ℝ, mk2 (p + 2 * π * I) (wL 0 τ)) =
      -∫ τ : ℝ, cexp ((-(2 * π : ℂ)) * (τ : ℂ) ^ 2 + (om * (p + 3 * π * I)) * τ + (p / 2 + π * I)) := by
    rw [← integral_sub (integrable_mk2_line p 0) (integrable_mk2_line _ 0), ← integral_neg]
    congr 1; funext τ
    rw [mk2_sub_shift p _ (den_line_ne 0 τ), expo_line2]
  have hb : (-(2 * π : ℂ)).re < 0 := by
    have : (-(2 * π : ℂ)).re = -(2 * π) := by simp
    rw [this]; linarith [Real.pi_pos]
  have hG := integral_cexp_quadratic hb (om * (p + 3 * π * I)) (p / 2 + π * I)
  have hπ : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
  have h1 : ((π : ℂ) / -(-(2 * π : ℂ))) = 1 / 2 := by rw [neg_neg]; field_simp
  rw [h1, half_cpow_half] at hG
  unfold Fq gq
  rw [show -cexp (π / 4 * I) * (∫ τ : ℝ, mk2 p (wL 0 τ)) - -cexp (π / 4 * I) * ∫ τ : ℝ, mk2 (p + 2 * π * I) (wL 0 τ)
      = -cexp (π / 4 * I) * ((∫ τ : ℝ, mk2 p (wL 0 τ)) - ∫ τ : ℝ, mk2 (p + 2 * π * I) (wL 0 τ)) by ring,
    hint, hG]
  rw [mul_pow, om_sq]
  have e : p / 2 + π * I - I * (p + 3 * π * I) ^ 2 / (4 * -(2 * π : ℂ)) =
      I * (p + 3 * π * I) ^ 2 / (8 * π) + (p / 2 + π * I) := by field_simp; ring
  rw [e]
  ring

/-- **Closed form (division-free), for every `p ∈ ℂ`**: `F_0(p)(1 + e^p) = e^p(g(p) + g(p + 2πi) − 1)`. -/
theorem Fq_closed (p : ℂ) :
    Fq 0 p * (1 + cexp p) = cexp p * (gq p + gq (p + 2 * π * I) - 1) := by
  have ha := Fq_step p 0
  have hb := Fq_one p
  have hc1 := Fq_sub_shift p
  have hc2 := Fq_sub_shift (p + 2 * π * I)
  rw [show p + 2 * π * I + 2 * π * I = p + 4 * π * I by ring] at hc2
  simp only [zero_add, Nat.cast_one, mul_one, pow_one, div_neg, div_one] at ha
  linear_combination ha + hb + cexp p * hc1 + cexp p * hc2

/-! ### The `h = 0` saddle integral equals `C0f` -/

/-- The `h = 0` saddle integrand `e^{2πiz²}/(2i cos(πητ))`, `z = ρ/2 + ητ` (rung R1's `saddleF` without `e^{h_u}`). -/
def C0F (ρ τ : ℝ) : ℂ :=
  cexp (2 * π * I * Saddle.zOf ρ τ ^ 2) / (2 * I * Complex.cos (π * Saddle.η * τ))

/-- `C₀int(ρ) = e^{iπ/8} ∫ e^{2πiz²}/(2i cos(πητ)) dτ`. -/
def C0int (ρ : ℝ) : ℂ := cexp (π / 8 * I) * ∫ τ : ℝ, C0F ρ τ

lemma den_C0 (τ : ℝ) :
    2 * I * Complex.cos (π * Saddle.η * τ) = cexp (π * I * wL 0 τ) - cexp (-(π * I * wL 0 τ)) := by
  have := Saddle.den_eq 0 τ
  rw [pow_zero, one_mul] at this
  exact this.symm

lemma norm_den_C0 (τ : ℝ) : 2 ≤ ‖2 * I * Complex.cos (π * Saddle.η * τ)‖ := by
  rw [den_C0]; exact norm_den_ge 0 τ

/-- The integrand of `C0int` is `e^{πi(1−ρ)²/2} · e^{pw}k(w)` on the line `w = 1/2 + ωτ`, `p = −2πi(1−ρ)`. -/
lemma C0F_eq (ρ τ : ℝ) :
    C0F ρ τ = cexp (π * I * (1 - (ρ : ℂ)) ^ 2 / 2) * mk2 (-(2 * π * I * (1 - (ρ : ℂ)))) (wL 0 τ) := by
  have hz : Saddle.zOf ρ τ = wL 0 τ - (1 - (ρ : ℂ)) / 2 := by
    simp only [Saddle.zOf, Saddle.η, wL]; push_cast; ring
  have hnum : cexp (2 * π * I * Saddle.zOf ρ τ ^ 2) = cexp (π * I * (1 - (ρ : ℂ)) ^ 2 / 2) *
      (cexp (-(2 * π * I * (1 - (ρ : ℂ))) * wL 0 τ) * cexp (2 * π * I * wL 0 τ ^ 2)) := by
    rw [hz, ← Complex.exp_add, ← Complex.exp_add]; congr 1; ring
  unfold C0F mk2 hK2
  rw [hnum, den_C0]
  ring

/-- `C₀int(ρ) · ω = −e^{iπ/8} e^{πi(1−ρ)²/2} F_0(−2πi(1−ρ))`. -/
theorem C0int_eq (ρ : ℝ) :
    C0int ρ * cexp (π / 4 * I) =
      -(cexp (π / 8 * I) * cexp (π * I * (1 - (ρ : ℂ)) ^ 2 / 2) * Fq 0 (-(2 * π * I * (1 - (ρ : ℂ))))) := by
  unfold C0int Fq
  simp_rw [C0F_eq]
  rw [integral_const_mul]; ring

lemma two_cos_real (x : ℝ) : 2 * (Real.cos x : ℂ) = cexp (I * x) + cexp (-(I * x)) := by
  rw [Complex.ofReal_cos, Complex.two_cos]; ring_nf

/-- **`C₀` in closed form.** For every real `ρ`:
`C₀int(ρ) · 2cos(πρ) = e^{πi(ρ²/2 + 3/8)} − i√2 cos(πρ/2)`. -/
theorem C0int_mul_cos (ρ : ℝ) :
    C0int ρ * (2 * (Real.cos (π * ρ) : ℂ)) =
      cexp (π * I * (ρ ^ 2 / 2 + 3 / 8)) - I * (Real.sqrt 2 : ℂ) * (Real.cos (π * ρ / 2) : ℂ) := by
  set r : ℂ := (ρ : ℂ) with hr
  set p : ℂ := -(2 * π * I * (1 - r)) with hp
  set K : ℂ := cexp (π * I * (r ^ 2 / 2 + 3 / 8)) with hK_def
  set s : ℂ := (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) with hs_def
  have hπ : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
  have hcl := Fq_closed p
  have hC := C0int_eq ρ
  rw [← hr, ← hp] at hC
  -- e^{iπ/8} e^{πi(1−r)²/2} e^p = ω e^{iπr} K
  have hK : cexp (π / 8 * I) * cexp (π * I * (1 - r) ^ 2 / 2) * cexp p =
      cexp (π / 4 * I) * cexp (π * I * r) * K := by
    rw [hK_def, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
    rw [show π / 8 * I + π * I * (1 - r) ^ 2 / 2 + p =
        (π / 4 * I + π * I * r + π * I * (r ^ 2 / 2 + 3 / 8)) + ((-1 : ℤ) : ℂ) * (2 * π * I) by
          rw [hp]; push_cast; ring,
      Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  -- e^p = e^{iπr}²
  have hq : cexp (π * I * r) * cexp (-(π * I * r)) = 1 := by
    rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  have hep : cexp p = cexp (π * I * r) * cexp (π * I * r) := by
    rw [← Complex.exp_add, show p = (π * I * r + π * I * r) + ((-1 : ℤ) : ℂ) * (2 * π * I) by
      rw [hp]; push_cast; ring, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  have hcos : 2 * (Real.cos (π * ρ) : ℂ) = cexp (π * I * r) + cexp (-(π * I * r)) := by
    rw [two_cos_real]; push_cast; simp only [hr]; ring_nf
  have h1p : 1 + cexp p = cexp (π * I * r) * (2 * (Real.cos (π * ρ) : ℂ)) := by
    rw [hep, hcos]; linear_combination (-1 : ℂ) * hq
  -- the Gaussian terms
  have hp3 : (p + 3 * π * I) ^ 2 = -((π : ℂ) ^ 2 * (1 + 2 * r) ^ 2) := by
    rw [hp]; linear_combination ((π : ℂ) ^ 2 * (1 + 2 * r) ^ 2) * I_sq
  have hp5 : (p + 2 * π * I + 3 * π * I) ^ 2 = -((π : ℂ) ^ 2 * (3 + 2 * r) ^ 2) := by
    rw [hp]; linear_combination ((π : ℂ) ^ 2 * (3 + 2 * r) ^ 2) * I_sq
  have hI2 : cexp (π / 2 * I) = I := Complex.exp_pi_div_two_mul_I
  have e1 : K * gq p = s * I * cexp (π * I * r / 2) := by
    unfold gq; rw [hK_def, ← hs_def, hp3]
    have : cexp (π * I * (r ^ 2 / 2 + 3 / 8)) * (cexp (π / 4 * I) * s *
        cexp (I * -((π : ℂ) ^ 2 * (1 + 2 * r) ^ 2) / (8 * π) + (p / 2 + π * I))) =
        s * cexp (π * I * (r ^ 2 / 2 + 3 / 8) + π / 4 * I +
          (I * -((π : ℂ) ^ 2 * (1 + 2 * r) ^ 2) / (8 * π) + (p / 2 + π * I))) := by
      simp only [Complex.exp_add]; ring
    rw [this, show π * I * (r ^ 2 / 2 + 3 / 8) + π / 4 * I +
        (I * -((π : ℂ) ^ 2 * (1 + 2 * r) ^ 2) / (8 * π) + (p / 2 + π * I)) = π * I * r / 2 + π / 2 * I by
          rw [hp]; field_simp; ring,
      Complex.exp_add, hI2]
    ring
  have e2 : K * gq (p + 2 * π * I) = s * I * cexp (-(π * I * r / 2)) := by
    unfold gq; rw [hK_def, ← hs_def, hp5]
    have : cexp (π * I * (r ^ 2 / 2 + 3 / 8)) * (cexp (π / 4 * I) * s *
        cexp (I * -((π : ℂ) ^ 2 * (3 + 2 * r) ^ 2) / (8 * π) + ((p + 2 * π * I) / 2 + π * I))) =
        s * cexp (π * I * (r ^ 2 / 2 + 3 / 8) + π / 4 * I +
          (I * -((π : ℂ) ^ 2 * (3 + 2 * r) ^ 2) / (8 * π) + ((p + 2 * π * I) / 2 + π * I))) := by
      simp only [Complex.exp_add]; ring
    rw [this, show π * I * (r ^ 2 / 2 + 3 / 8) + π / 4 * I +
        (I * -((π : ℂ) ^ 2 * (3 + 2 * r) ^ 2) / (8 * π) + ((p + 2 * π * I) / 2 + π * I)) =
          -(π * I * r / 2) + π / 2 * I by
          rw [hp]; field_simp; ring,
      Complex.exp_add, hI2]
    ring
  have hc2 : 2 * (Real.cos (π * ρ / 2) : ℂ) = cexp (π * I * r / 2) + cexp (-(π * I * r / 2)) := by
    rw [two_cos_real]; push_cast; simp only [hr]; ring_nf
  have hsR : (Real.sqrt 2)⁻¹ * 2 = Real.sqrt 2 := by
    have hne : Real.sqrt 2 ≠ 0 := by positivity
    rw [inv_mul_eq_iff_eq_mul₀ hne, Real.mul_self_sqrt (by norm_num)]
  have hs2 : s * 2 = (Real.sqrt 2 : ℂ) := by rw [hs_def]; exact_mod_cast hsR
  have hg : K * (gq p + gq (p + 2 * π * I)) = I * (Real.sqrt 2 : ℂ) * (Real.cos (π * ρ / 2) : ℂ) := by
    rw [mul_add, e1, e2]
    linear_combination (-(s * I)) * hc2 + (I * (Real.cos (π * ρ / 2) : ℂ)) * hs2
  have hom : cexp (π / 4 * I) * cexp (π * I * r) ≠ 0 := mul_ne_zero (Complex.exp_ne_zero _) (Complex.exp_ne_zero _)
  apply mul_left_cancel₀ hom
  calc cexp (π / 4 * I) * cexp (π * I * r) * (C0int ρ * (2 * (Real.cos (π * ρ) : ℂ)))
      = (C0int ρ * cexp (π / 4 * I)) * (cexp (π * I * r) * (2 * (Real.cos (π * ρ) : ℂ))) := by ring
    _ = -(cexp (π / 8 * I) * cexp (π * I * (1 - r) ^ 2 / 2)) * (Fq 0 p * (1 + cexp p)) := by
        rw [hC, ← h1p]; ring
    _ = -(cexp (π / 8 * I) * cexp (π * I * (1 - r) ^ 2 / 2) * cexp p) *
          (gq p + gq (p + 2 * π * I) - 1) := by rw [hcl]; ring
    _ = cexp (π / 4 * I) * cexp (π * I * r) * (K - K * (gq p + gq (p + 2 * π * I))) := by rw [hK]; ring
    _ = _ := by rw [hg]

/-- **`C₀int = C0f`** off the removable points `cos πρ = 0` (Polymath (C0-def) is the `h = 0` saddle integral). -/
theorem C0int_eq_C0f {ρ : ℝ} (h : Real.cos (π * ρ) ≠ 0) : C0int ρ = C0f ρ := by
  have h2 : (2 * (Real.cos (π * ρ) : ℂ)) ≠ 0 := mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.2 h)
  unfold C0f
  rw [eq_div_iff h2, C0int_mul_cos]

/-! ### `‖C0f‖ ≤ 1/2` on `[−1, 1]` -/

lemma sin_ge_sub_cube {x : ℝ} (hx : 0 ≤ x) : x - x ^ 3 / 6 ≤ Real.sin x := by
  rcases hx.eq_or_lt with h | h
  · subst h; simp
  · exact (Real.sin_gt_sub_cube h).le

lemma sin_abs_le_abs_sin (x : ℝ) : Real.sin |x| ≤ |Real.sin x| := by
  rcases le_total 0 x with h | h
  · rw [abs_of_nonneg h]; exact le_abs_self _
  · rw [abs_of_nonpos h, Real.sin_neg]; exact neg_le_abs _

/-- `2|x||y| ≤ π|sin x||sin y|` for `|x| ≤ π/8`, `|y| ≤ 3π/8`. -/
lemma two_mul_le_pi_sin {x y : ℝ} (hx : |x| ≤ π / 8) (hy : |y| ≤ 3 * π / 8) :
    2 * |x| * |y| ≤ π * |Real.sin x| * |Real.sin y| := by
  have ha0 : 0 ≤ |x| := abs_nonneg x
  have hb0 : 0 ≤ |y| := abs_nonneg y
  have hsa : |x| - |x| ^ 3 / 6 ≤ |Real.sin x| := (sin_ge_sub_cube ha0).trans (sin_abs_le_abs_sin x)
  have hsb : |y| - |y| ^ 3 / 6 ≤ |Real.sin y| := (sin_ge_sub_cube hb0).trans (sin_abs_le_abs_sin y)
  have hπ1 := Real.pi_gt_d2
  have hπ2 := Real.pi_lt_d2
  have ha1 : |x| ≤ 0.39375 := by linarith
  have hb1 : |y| ≤ 1.18125 := by linarith
  have ha2 : |x| ^ 2 ≤ 0.156 := by nlinarith
  have hb2 : |y| ^ 2 ≤ 1.396 := by nlinarith
  have h1 : 0.974 ≤ 1 - |x| ^ 2 / 6 := by linarith
  have h2 : 0.767 ≤ 1 - |y| ^ 2 / 6 := by linarith
  have h3 : 0.974 * 0.767 ≤ (1 - |x| ^ 2 / 6) * (1 - |y| ^ 2 / 6) := mul_le_mul h1 h2 (by norm_num) (by linarith)
  have h4 : 2 ≤ π * ((1 - |x| ^ 2 / 6) * (1 - |y| ^ 2 / 6)) := by nlinarith
  have hA : 0 ≤ |x| - |x| ^ 3 / 6 := by nlinarith
  have hB : 0 ≤ |y| - |y| ^ 3 / 6 := by nlinarith
  calc 2 * |x| * |y| = (|x| * |y|) * 2 := by ring
    _ ≤ (|x| * |y|) * (π * ((1 - |x| ^ 2 / 6) * (1 - |y| ^ 2 / 6))) :=
        mul_le_mul_of_nonneg_left h4 (mul_nonneg ha0 hb0)
    _ = π * (|x| - |x| ^ 3 / 6) * (|y| - |y| ^ 3 / 6) := by ring
    _ ≤ π * |Real.sin x| * |Real.sin y| :=
        mul_le_mul (mul_le_mul_of_nonneg_left hsa Real.pi_pos.le) hsb hB (by positivity)

/-- **The real inequality behind `‖C0f‖ ≤ 1/2`**: with `φ = π(ρ²/2 + 3/8)`,
`cos²φ + (sin φ − √2 cos(πρ/2))² ≤ cos²(πρ)` on `[−1, 1]`. -/
lemma num_sq_le {ρ : ℝ} (hρ : ρ ∈ Icc (-1 : ℝ) 1) :
    Real.cos (π * (ρ ^ 2 / 2 + 3 / 8)) ^ 2 +
      (Real.sin (π * (ρ ^ 2 / 2 + 3 / 8)) - Real.sqrt 2 * Real.cos (π * ρ / 2)) ^ 2 ≤
      Real.cos (π * ρ) ^ 2 := by
  obtain ⟨hρ1, hρ2⟩ := hρ
  have hπ := Real.pi_pos
  set c := Real.cos (π * ρ / 2) with hc_def
  have hc0 : 0 ≤ c := Real.cos_nonneg_of_mem_Icc ⟨by nlinarith, by nlinarith⟩
  have hcos : Real.cos (π * ρ) = 2 * c ^ 2 - 1 := by
    rw [show π * ρ = 2 * (π * ρ / 2) by ring, Real.cos_two_mul]
  set S := Real.sin (π * (ρ ^ 2 - 1 / 4) / 4) with hS_def
  have hsin : Real.sin (π * (ρ ^ 2 / 2 + 3 / 8)) = 1 - 2 * S ^ 2 := by
    rw [show π * (ρ ^ 2 / 2 + 3 / 8) = 2 * (π * (ρ ^ 2 - 1 / 4) / 4) + π / 2 by ring, Real.sin_add_pi_div_two,
      Real.cos_two_mul]
    linear_combination 2 * Real.sin_sq_add_cos_sq (π * (ρ ^ 2 - 1 / 4) / 4)
  set P := π * (ρ - 1 / 2) / 4 with hP
  set Q := π * (ρ + 1 / 2) / 4 with hQ
  have h22 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hu : Real.sqrt 2 * c - 1 = -(2 * Real.sqrt 2 * Real.sin P * Real.sin Q) := by
    have h := Real.cos_sub_cos (π * ρ / 2) (π / 4)
    rw [Real.cos_pi_div_four, show (π * ρ / 2 + π / 4) / 2 = Q by rw [hQ]; ring,
      show (π * ρ / 2 - π / 4) / 2 = P by rw [hP]; ring] at h
    linear_combination (Real.sqrt 2) * h + (1 / 2 : ℝ) * h22
  have hSb : |S| ≤ 4 * |P| * |Q| / π := by
    refine (Real.abs_sin_le_abs).trans (le_of_eq ?_)
    rw [show π * (ρ ^ 2 - 1 / 4) / 4 = 4 * P * Q / π by rw [hP, hQ]; field_simp; ring, abs_div, abs_mul, abs_mul,
      abs_of_pos hπ, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
  have hxy : 2 * |P| * |Q| ≤ π * |Real.sin P| * |Real.sin Q| := by
    have k1 := mul_nonneg hπ.le (sub_nonneg.2 hρ2)
    have k2 := mul_nonneg hπ.le (show 0 ≤ ρ + 1 by linarith)
    rcases le_total 0 ρ with h0 | h0
    · have k3 := mul_nonneg hπ.le h0
      exact two_mul_le_pi_sin (abs_le.2 ⟨by rw [hP]; nlinarith, by rw [hP]; nlinarith⟩)
        (abs_le.2 ⟨by rw [hQ]; nlinarith, by rw [hQ]; nlinarith⟩)
    · have k3 := mul_nonneg hπ.le (neg_nonneg.2 h0)
      have := two_mul_le_pi_sin (x := Q) (y := P) (abs_le.2 ⟨by rw [hQ]; nlinarith, by rw [hQ]; nlinarith⟩)
        (abs_le.2 ⟨by rw [hP]; nlinarith, by rw [hP]; nlinarith⟩)
      linarith
  have hS2 : S ^ 2 ≤ 4 * Real.sin P ^ 2 * Real.sin Q ^ 2 := by
    have h1 : |S| ≤ 2 * |Real.sin P| * |Real.sin Q| := by
      refine hSb.trans ?_
      rw [div_le_iff₀ hπ]; nlinarith
    have h3 : S ^ 2 ≤ (2 * |Real.sin P| * |Real.sin Q|) ^ 2 := by
      rw [← sq_abs S]; exact pow_le_pow_left₀ (abs_nonneg S) h1 2
    calc S ^ 2 ≤ (2 * |Real.sin P| * |Real.sin Q|) ^ 2 := h3
      _ = 4 * Real.sin P ^ 2 * Real.sin Q ^ 2 := by rw [mul_pow, mul_pow, sq_abs, sq_abs]; ring
  set u := Real.sqrt 2 * c with hu_def
  have hu0 : 0 ≤ u := mul_nonneg (Real.sqrt_nonneg 2) hc0
  have hu2 : u ^ 2 = 2 * c ^ 2 := by rw [hu_def, mul_pow, sq, h22]
  have hX : (u - 1) ^ 2 = 8 * Real.sin P ^ 2 * Real.sin Q ^ 2 := by
    rw [hu]; linear_combination (4 * Real.sin P ^ 2 * Real.sin Q ^ 2) * h22
  have hY : 4 * S ^ 2 ≤ (u - 1) ^ 2 * (u + 2) := by
    have := mul_nonneg (sq_nonneg (u - 1)) hu0
    nlinarith
  have hpy := Real.cos_sq_add_sin_sq (π * (ρ ^ 2 / 2 + 3 / 8))
  rw [hsin] at hpy ⊢
  rw [hcos]
  have hid : (2 * c ^ 2 - 1) ^ 2 - (Real.cos (π * (ρ ^ 2 / 2 + 3 / 8)) ^ 2 + (1 - 2 * S ^ 2 - u) ^ 2) =
      u * ((u - 1) ^ 2 * (u + 2) - 4 * S ^ 2) := by
    linear_combination (-1 : ℝ) * hpy + (-(2 * c ^ 2 + u ^ 2 - 2)) * hu2
  have := mul_nonneg hu0 (sub_nonneg.2 hY)
  linarith

/-- **`|C₀(ρ)| ≤ 1/2` on `[−1, 1]`** (Polymath / HB claim, now proved; equality at `ρ = ±1`). -/
theorem norm_C0f_le {ρ : ℝ} (hρ : ρ ∈ Icc (-1 : ℝ) 1) : ‖C0f ρ‖ ≤ 1 / 2 := by
  unfold C0f
  by_cases hc : Real.cos (π * ρ) = 0
  · simp [hc]
  rw [norm_div]
  have hden : ‖(2 * (Real.cos (π * ρ) : ℂ))‖ = 2 * |Real.cos (π * ρ)| := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]; norm_num
  have hN : cexp (π * I * (ρ ^ 2 / 2 + 3 / 8)) - I * (Real.sqrt 2 : ℂ) * (Real.cos (π * ρ / 2) : ℂ) =
      ((Real.cos (π * (ρ ^ 2 / 2 + 3 / 8)) : ℝ) : ℂ) +
        ((Real.sin (π * (ρ ^ 2 / 2 + 3 / 8)) - Real.sqrt 2 * Real.cos (π * ρ / 2) : ℝ) : ℂ) * I := by
    rw [show (π : ℂ) * I * ((ρ : ℂ) ^ 2 / 2 + 3 / 8) = ((π * (ρ ^ 2 / 2 + 3 / 8) : ℝ) : ℂ) * I by push_cast; ring,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    push_cast; ring
  rw [hN, Complex.norm_add_mul_I, hden]
  have hpos : 0 < 2 * |Real.cos (π * ρ)| := by positivity
  rw [div_le_iff₀ hpos]
  calc Real.sqrt (Real.cos (π * (ρ ^ 2 / 2 + 3 / 8)) ^ 2 +
        (Real.sin (π * (ρ ^ 2 / 2 + 3 / 8)) - Real.sqrt 2 * Real.cos (π * ρ / 2)) ^ 2)
      ≤ Real.sqrt (Real.cos (π * ρ) ^ 2) := Real.sqrt_le_sqrt (num_sq_le hρ)
    _ = |Real.cos (π * ρ)| := Real.sqrt_sq_eq_abs _
    _ = 1 / 2 * (2 * |Real.cos (π * ρ)|) := by ring

/-! ### Continuity of `C₀int` and the bound at the removable points -/

lemma zOf_eq (ρ τ : ℝ) : Saddle.zOf ρ τ = ((ρ / 2 + hh * τ : ℝ) : ℂ) + ((hh * τ : ℝ) : ℂ) * I := by
  simp only [Saddle.zOf, Saddle.η]; rw [exp_pi4]; push_cast; ring

lemma norm_C0F_le {ρ : ℝ} (hρ : |ρ| ≤ 1) (τ : ℝ) : ‖C0F ρ τ‖ ≤ prof (2 * π) τ / 2 := by
  unfold C0F
  rw [norm_div]
  have hnum : ‖cexp (2 * π * I * Saddle.zOf ρ τ ^ 2)‖ ≤ prof (2 * π) τ := by
    rw [zOf_eq, Complex.norm_exp]
    have hre : ((2 : ℂ) * π * I * (((ρ / 2 + hh * τ : ℝ) : ℂ) + ((hh * τ : ℝ) : ℂ) * I) ^ 2).re =
        -(4 * π * (ρ / 2 + hh * τ) * (hh * τ)) := by
      simp [pow_two, Complex.mul_re, Complex.mul_im]; ring
    rw [hre, prof]
    apply Real.exp_le_exp.2
    have hπ := Real.pi_pos
    have h1 : |ρ * hh * τ| ≤ |τ| := by
      rw [abs_mul, abs_mul, abs_of_pos hh_pos]
      have := abs_nonneg τ
      nlinarith [abs_nonneg ρ, hh_le_one, hh_pos, mul_le_mul hρ hh_le_one hh_pos.le zero_le_one]
    have h2 := neg_abs_le (ρ * hh * τ)
    have h3 : hh * hh = 1 / 2 := by rw [← sq]; exact hh_sq
    have e : -(4 * π * (ρ / 2 + hh * τ) * (hh * τ)) = -(2 * π) * (ρ * hh * τ) - 4 * π * (hh * hh) * τ ^ 2 := by
      ring
    rw [e, h3]
    nlinarith [sq_nonneg τ]
  calc _ ≤ prof (2 * π) τ / 2 := div_le_div₀ (Real.exp_pos _).le hnum (by norm_num) (norm_den_C0 τ)
    _ = _ := rfl

lemma continuous_C0F_tau (ρ : ℝ) : Continuous (C0F ρ) := by
  unfold C0F
  refine Continuous.div (by unfold Saddle.zOf; fun_prop) (by fun_prop) fun τ h => ?_
  have := norm_den_C0 τ; rw [h, norm_zero] at this; linarith

lemma continuousAt_C0int {ρ0 : ℝ} (h1 : -1 < ρ0) (h2 : ρ0 < 1) : ContinuousAt C0int ρ0 := by
  unfold C0int
  refine ContinuousAt.mul continuousAt_const ?_
  refine continuousAt_of_dominated (bound := fun τ => prof (2 * π) τ / 2)
    (Eventually.of_forall fun ρ => (continuous_C0F_tau ρ).aestronglyMeasurable) ?_
    ((integrable_prof _).div_const 2) (Eventually.of_forall fun τ => ?_)
  · filter_upwards [Icc_mem_nhds h1 h2] with ρ hρ
    exact Eventually.of_forall fun τ => norm_C0F_le (abs_le.2 ⟨hρ.1, hρ.2⟩) τ
  · unfold C0F Saddle.zOf; fun_prop

/-- Zeros of `cos πρ` are one apart. -/
lemma cos_ne_zero_near {ρ ρ' : ℝ} (h0 : Real.cos (π * ρ) = 0) (h1 : ρ < ρ') (h2 : ρ' < ρ + 1) :
    Real.cos (π * ρ') ≠ 0 := by
  intro h'
  obtain ⟨k, hk⟩ := Real.cos_eq_zero_iff.1 h0
  obtain ⟨k', hk'⟩ := Real.cos_eq_zero_iff.1 h'
  have hπ := Real.pi_ne_zero
  have e1 : ρ = (2 * k + 1) / 2 := mul_left_cancel₀ hπ (hk.trans (by ring))
  have e2 : ρ' = (2 * k' + 1) / 2 := mul_left_cancel₀ hπ (hk'.trans (by ring))
  rw [e1, e2] at h1 h2
  have a1 : (k : ℝ) < k' := by linarith
  have a2 : (k' : ℝ) < k + 1 := by linarith
  have b1 : k < k' := by exact_mod_cast a1
  have b2 : k' < k + 1 := by exact_mod_cast a2
  omega

/-- **`‖C₀int(ρ)‖ ≤ 1/2` for every `ρ ∈ [−1, 1]`**, the removable points `ρ = ±1/2` included (by continuity). -/
theorem norm_C0int_le {ρ : ℝ} (hρ : ρ ∈ Icc (-1 : ℝ) 1) : ‖C0int ρ‖ ≤ 1 / 2 := by
  by_cases hc : Real.cos (π * ρ) = 0
  · have hne1 : ρ ≠ 1 := by rintro rfl; rw [mul_one, Real.cos_pi] at hc; norm_num at hc
    have hne2 : ρ ≠ -1 := by rintro rfl; rw [mul_neg_one, Real.cos_neg, Real.cos_pi] at hc; norm_num at hc
    have hlt1 : ρ < 1 := lt_of_le_of_ne hρ.2 hne1
    have hgt1 : -1 < ρ := lt_of_le_of_ne hρ.1 (Ne.symm hne2)
    have hT : Tendsto (fun x => ‖C0int x‖) (𝓝[>] ρ) (𝓝 ‖C0int ρ‖) :=
      ((continuousAt_C0int hgt1 hlt1).norm).tendsto.mono_left nhdsWithin_le_nhds
    refine le_of_tendsto hT ?_
    filter_upwards [Ioo_mem_nhdsGT (show ρ < min (ρ + 1) 1 from lt_min (by linarith) hlt1)] with x hx
    have hx1 : x < ρ + 1 := lt_of_lt_of_le hx.2 (min_le_left _ _)
    have hx2 : x < 1 := lt_of_lt_of_le hx.2 (min_le_right _ _)
    rw [C0int_eq_C0f (cos_ne_zero_near hc hx.1 hx1)]
    exact norm_C0f_le ⟨by linarith [hx.1, hρ.1], hx2.le⟩
  · rw [C0int_eq_C0f hc]; exact norm_C0f_le hρ

end DbnConverse.HeatFlow.C0
