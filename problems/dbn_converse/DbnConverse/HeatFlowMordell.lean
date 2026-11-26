import DbnConverse.HeatFlowResidues

/-!
# Heat-flow rung D4d-8b, step R1: Riemann's closed form for the Mordell integral

Arias de Reyna, *Riemann's auxiliary function. Basic results* (arXiv:2406.02403), Corollary 2.3 (eq. riemcomputed),
going back to Riemann's Nachlass via Siegel (1932):

    `∫_{0↙1} e^{zu} e^{iπu²}/(e^{iπu} − e^{−iπu}) du = −1/(1 − e^{−z}) + e^{iz²/4π}/(e^{z/2} − e^{−z/2})`.

The line `0 ↙ 1` is the one of D4d-3 (`Approx.IN`): through `1/2`, traversed in direction `e^{5πi/4}`. We prove the
division-free form (valid for **every** `z ∈ ℂ`, no hypotheses)

    `F(z)(1 − e^z) = e^z − e^{iz²/4π + z/2}`        (`mordell_closed`),

from three facts:

* (a) **Residue at `u = 1`.** `F_0(z) − F_1(z) = e^z` (`Fm_step`), where `F_N` integrates over the parallel line
  through `N + 1/2`; the same rectangle argument as D4d-8a (`HeatFlowResidues.lean`), with `e^{zu}` in place of `u^{−s}`.
* (b) **Translation.** `h(u+1) = e^{2πiu} h(u)`, so `F_1(z) = e^z F_0(z + 2πi)` (`Fm_one`).
* (c) **Gaussian.** `h(u)(1 − e^{2πiu}) = −e^{iπ(u² + u)}`, so `F_0(z) − F_0(z + 2πi)` is a complex Gaussian integral
  along the slanted line, `= e^{iz²/4π − z/2}` (`Fm_sub_shift`; Mathlib's `integral_cexp_quadratic`).

Eliminating `F_0(z + 2πi)` gives the closed form. This is step R1 of the route in
`heatflow-r1-2026-11-12/d4d/SCOPE_D4d8b.md` towards `Approx.RSFormula` (Titchmarsh 2.10.6).
-/

open Complex MeasureTheory Set Filter Topology Asymptotics
open scoped Real Interval

noncomputable section

namespace DbnConverse.HeatFlow.Mordell

open DbnConverse.HeatFlow.Approx DbnConverse.HeatFlow.SubGaussian DbnConverse.HeatFlow.Shift
  DbnConverse.HeatFlow.PointBounds DbnConverse.HeatFlow DbnConverse.HeatFlow.Residues

/-! ### The kernel and the line integrals -/

/-- `h(u) = e^{iπu²}/(e^{iπu} − e^{−iπu})`. -/
def hK (u : ℂ) : ℂ := cexp (π * I * u ^ 2) / (cexp (π * I * u) - cexp (-(π * I * u)))

/-- The Mordell integrand `e^{zu} h(u)`. -/
def mk (z u : ℂ) : ℂ := cexp (z * u) * hK u

/-- `F_N(z) = ∫_{N ↙ N+1} e^{zu} h(u) du = −ω ∫_ℝ e^{zu}h(u)|_{u = N + 1/2 + ωτ} dτ` (orientation of `Approx.IN`). -/
def Fm (N : ℕ) (z : ℂ) : ℂ := -cexp (π / 4 * I) * ∫ τ : ℝ, mk z (wL N τ)

lemma den_line_ne (N : ℕ) (τ : ℝ) : cexp (π * I * wL N τ) - cexp (-(π * I * wL N τ)) ≠ 0 := by
  intro h; have := norm_den_ge N τ; rw [h, norm_zero] at this; linarith

lemma continuous_mk_line (z : ℂ) (N : ℕ) : Continuous fun τ : ℝ => mk z (wL N τ) := by
  unfold mk hK
  refine Continuous.mul (by fun_prop) (Continuous.div (by fun_prop) (by fun_prop) (den_line_ne N))

lemma norm_cexp_mul_le (z u : ℂ) : ‖cexp (z * u)‖ ≤ Real.exp (‖z‖ * ‖u‖) := by
  rw [Complex.norm_exp, ← norm_mul]; exact Real.exp_le_exp.2 (Complex.re_le_norm _)

/-- **Pointwise bound on the line.** -/
lemma norm_mk_line (z : ℂ) (N : ℕ) (τ : ℝ) :
    ‖mk z (wL N τ)‖ ≤ 1 / 2 * Real.exp (‖z‖ * ((N : ℝ) + 1 / 2)) *
      prof (2 * ‖z‖ + 2 * π * ((N : ℝ) + 1 / 2)) τ := by
  unfold mk hK
  rw [norm_mul, norm_div]
  have h1 : ‖cexp (z * wL N τ)‖ ≤ Real.exp (‖z‖ * ((N : ℝ) + 1 / 2 + 2 * |τ|)) :=
    (norm_cexp_mul_le z _).trans (Real.exp_le_exp.2
      (mul_le_mul_of_nonneg_left (norm_wL_le N τ) (norm_nonneg z)))
  have h2 := norm_exp_wL N τ
  have h3 := norm_den_ge N τ
  have hq : ‖cexp (π * I * wL N τ ^ 2)‖ / ‖cexp (π * I * wL N τ) - cexp (-(π * I * wL N τ))‖ ≤
      Real.exp (-π * τ ^ 2 + 2 * π * ((N : ℝ) + 1 / 2) * |τ|) / 2 :=
    div_le_div₀ (Real.exp_pos _).le h2 (by norm_num) h3
  calc _ ≤ Real.exp (‖z‖ * ((N : ℝ) + 1 / 2 + 2 * |τ|)) *
        (Real.exp (-π * τ ^ 2 + 2 * π * ((N : ℝ) + 1 / 2) * |τ|) / 2) :=
        mul_le_mul h1 hq (by positivity) (Real.exp_pos _).le
    _ = _ := by
      simp only [prof]
      have e : ‖z‖ * ((N : ℝ) + 1 / 2 + 2 * |τ|) + (-π * τ ^ 2 + 2 * π * ((N : ℝ) + 1 / 2) * |τ|) =
          ‖z‖ * ((N : ℝ) + 1 / 2) + (-π * τ ^ 2 + (2 * ‖z‖ + 2 * π * ((N : ℝ) + 1 / 2)) * |τ|) := by ring
      rw [mul_div_assoc', ← Real.exp_add, e, Real.exp_add]; ring

lemma integrable_mk_line (z : ℂ) (N : ℕ) : Integrable fun τ : ℝ => mk z (wL N τ) :=
  ((integrable_prof _).const_mul (1 / 2 * Real.exp (‖z‖ * ((N : ℝ) + 1 / 2)))).mono'
    (continuous_mk_line z N).aestronglyMeasurable (Eventually.of_forall fun τ => norm_mk_line z N τ)

/-! ### Rotated coordinates (as in D4d-8a) -/

/-- `G_z(ζ) = ω · e^{zωζ} h(ωζ)`. -/
def Gz (z ζ : ℂ) : ℂ := om * mk z (om * ζ)

lemma Fm_eq_line (N : ℕ) (z : ℂ) : Fm N z = -∫ x : ℝ, Gz z ((x : ℂ) + (yL N : ℂ) * I) := by
  have h : (fun x : ℝ => Gz z ((x : ℂ) + (yL N : ℂ) * I)) = fun x => om * mk z (wL N (x + yL N)) := by
    funext x; simp only [Gz, om_mul_line]
  rw [h, integral_const_mul, integral_add_right_eq_self (fun τ => mk z (wL N τ)) (yL N)]
  unfold Fm; ring

lemma integrable_Gz_line (N : ℕ) (z : ℂ) : Integrable fun x : ℝ => Gz z ((x : ℂ) + (yL N : ℂ) * I) := by
  refine (((integrable_mk_line z N).comp_add_right (yL N)).const_mul om).congr (Eventually.of_forall fun x => ?_)
  simp only [Gz, om_mul_line]

/-- **Gaussian bound away from the poles**: for `|x| ≥ |y| + 2`,
`‖G_z(x+iy)‖ ≤ e^{‖z‖(|x|+|y|) − πx² + πy²}`. -/
lemma norm_Gz_far (z : ℂ) {x y : ℝ} (hx : |y| + 2 ≤ |x|) :
    ‖Gz z ((x : ℂ) + (y : ℂ) * I)‖ ≤ Real.exp (‖z‖ * (|x| + |y|) + (-(π * x ^ 2) + π * y ^ 2)) := by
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
  have hexp : ‖cexp (π * I * w ^ 2)‖ = Real.exp (-(π * x ^ 2) + π * y ^ 2) := by
    rw [Complex.norm_exp]
    have hre : ((π : ℂ) * I * w ^ 2).re = -π * (2 * w.re * w.im) := by
      simp [pow_two, Complex.mul_re, Complex.mul_im]; ring
    rw [hre, om_mul_re, om_mul_im, hζre, hζim]
    congr 1
    linear_combination (-(2 * π) * (x - y) * (x + y)) * hh_sq
  have hz : ‖cexp (z * w)‖ ≤ Real.exp (‖z‖ * (|x| + |y|)) :=
    (norm_cexp_mul_le z w).trans (Real.exp_le_exp.2
      (mul_le_mul_of_nonneg_left (by rw [hnw]; exact hζx) (norm_nonneg z)))
  unfold Gz mk hK
  rw [norm_mul, norm_om, one_mul, norm_mul, norm_div]
  refine (mul_le_mul_of_nonneg_left (div_le_self (by positivity) hden) (norm_nonneg _)).trans ?_
  rw [hexp, Real.exp_add (‖z‖ * (|x| + |y|))]
  exact mul_le_mul_of_nonneg_right hz (Real.exp_pos _).le

/-! ### The simple pole at `u = m` -/

/-- The entire numerator `ω e^{zωζ} e^{iπ(ωζ)²}`. -/
abbrev Gznum (z ζ : ℂ) : ℂ := om * (cexp (z * (om * ζ)) * cexp (π * I * (om * ζ) ^ 2))

lemma Gz_eq (z ζ : ℂ) : Gz z ζ = Gznum z ζ / Gden ζ := by
  simp only [Gz, mk, hK, Gznum, Gden]; ring

lemma Gznum_diff (z : ℂ) : Differentiable ℂ (Gznum z) := by unfold Gznum; fun_prop

lemma Gznum_pole (z : ℂ) (m : ℕ) : Gznum z (pole m) = om * (cexp (z * m) * (-1) ^ m) := by
  simp only [Gznum, om_mul_pole]
  congr 2
  rw [show (π : ℂ) * I * (m : ℂ) ^ 2 = ((m * m : ℕ) : ℂ) * (π * I) by push_cast; ring, Complex.exp_nat_mul,
    Complex.exp_pi_mul_I, pow_mul, neg_one_pow_sq]

lemma residue_value_z (z : ℂ) (m : ℕ) :
    Gznum z (pole m) / (π * I * om * (2 * (-1) ^ m)) = cexp (z * m) / (2 * π * I) := by
  rw [Gznum_pole]
  have hom : om ≠ 0 := Complex.exp_ne_zero _
  have hpm : ((-1 : ℂ) ^ m) ≠ 0 := pow_ne_zero _ (by norm_num)
  have hπ : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
  field_simp

lemma Gz_principal (z : ℂ) (m : ℕ) :
    (Gz z - fun ζ => cexp (z * m) / (2 * π * I) / (ζ - pole m)) =O[𝓝[≠] pole m] (1 : ℂ → ℂ) := by
  have hd0 : (π : ℂ) * I * om * (2 * (-1) ^ m) ≠ 0 := by
    have hπ : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
    have := Complex.exp_ne_zero (π / 4 * I)
    simp [hπ, this, Complex.I_ne_zero]
  have := pole_isBigO isOpen_univ (mem_univ (pole m)) (Gznum_diff z).differentiableOn
    Gden_diff.differentiableOn (Gden_pole m) (Gden_hasDeriv m) hd0
  rw [residue_value_z] at this
  refine this.congr' ?_ EventuallyEq.rfl
  exact Eventually.of_forall fun ζ => by simp only [Pi.sub_apply, Gz_eq]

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

lemma rect_eq_z (z : ℂ) (n : ℕ) {V : ℝ} (hV : (n : ℝ) + 2 ≤ V) :
    RectangleIntegral (Gz z) ((-V : ℝ) + (yL (n + 1) : ℂ) * I) ((V : ℂ) + (yL n : ℂ) * I) =
      cexp (z * ((n + 1 : ℕ) : ℂ)) := by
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
  have hholo : HolomorphicOn (Gz z) (Rectangle a b \ {pole (n + 1)}) := by
    intro ζ hζ
    obtain ⟨hζR, hζp⟩ := hζ
    rw [Rectangle, mem_reProdIm, uIcc_of_le hle1, uIcc_of_le hle2, hzim, hwim] at hζR
    have hden := Gden_ne_strip n hζR.2.1 hζR.2.2 hζp
    rw [show Gz z = fun ζ => Gznum z ζ / Gden ζ from funext (Gz_eq z)]
    exact ((Gznum_diff z ζ).div (Gden_diff ζ) hden).differentiableWithinAt
  have := ResidueTheoremOnRectangleWithSimplePole' hle1 hle2 hmem hholo (Gz_principal z (n + 1))
  rw [RectangleIntegral'] at this
  have h2 : (2 * (π : ℂ) * I) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have := congrArg (fun u => (2 * (π : ℂ) * I) * u) this
  simp only [smul_eq_mul] at this
  rw [← mul_assoc, mul_one_div_cancel h2, one_mul] at this
  rw [this]; field_simp

/-- The constant of the vertical-side bound on the strip `[y_{n+1}, y_n]`. -/
abbrev CsideZ (z : ℂ) (n : ℕ) : ℝ :=
  Real.exp (‖z‖ * ((n : ℝ) + 2) + π * ((n : ℝ) + 2) ^ 2) * Real.exp (‖z‖ ^ 2 / 2)

lemma side_le_z (z : ℂ) (n : ℕ) {V : ℝ} (hV : (n : ℝ) + 4 ≤ |V|) {y : ℝ} (hy1 : yL (n + 1) ≤ y)
    (hy2 : y ≤ yL n) : ‖Gz z ((V : ℂ) + (y : ℂ) * I)‖ ≤ CsideZ z n * Real.exp (-(1 / 2) * V ^ 2) := by
  have hn := (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
  have hh1 := hh_le_one
  have hh0 := hh_pos
  have hh2 := hh_ge
  simp only [yL] at hy1 hy2; push_cast at hy1
  have hyabs : |y| = -y := abs_of_neg (by nlinarith)
  have hyhi : |y| ≤ (n : ℝ) + 2 := by rw [hyabs]; nlinarith
  have hfar := norm_Gz_far z (x := V) (y := y) (by linarith)
  refine hfar.trans ?_
  have hz := norm_nonneg z
  have hy2' : y ^ 2 ≤ ((n : ℝ) + 2) ^ 2 := by
    rw [← sq_abs y]; exact pow_le_pow_left₀ (abs_nonneg _) hyhi 2
  have hB := exp_lin_quad_le ‖z‖ V
  have e : ‖z‖ * (|V| + |y|) + (-(π * V ^ 2) + π * y ^ 2) =
      (‖z‖ * |y| + π * y ^ 2) + (‖z‖ * |V| - π * V ^ 2) := by ring
  rw [e, Real.exp_add]
  have hA : Real.exp (‖z‖ * |y| + π * y ^ 2) ≤ Real.exp (‖z‖ * ((n : ℝ) + 2) + π * ((n : ℝ) + 2) ^ 2) := by
    apply Real.exp_le_exp.2
    have := Real.pi_pos
    nlinarith [mul_le_mul_of_nonneg_left hyhi hz]
  calc _ ≤ Real.exp (‖z‖ * ((n : ℝ) + 2) + π * ((n : ℝ) + 2) ^ 2) *
        (Real.exp (‖z‖ ^ 2 / 2) * Real.exp (-(1 / 2) * V ^ 2)) :=
        mul_le_mul hA hB (Real.exp_pos _).le (Real.exp_pos _).le
    _ = _ := by simp only [CsideZ]; ring

/-- **(a) One strip**: `F_n(z) − F_{n+1}(z) = e^{(n+1)z}`. -/
theorem Fm_step (z : ℂ) (n : ℕ) : Fm n z - Fm (n + 1) z = cexp (z * ((n + 1 : ℕ) : ℂ)) := by
  set F := Gz z
  set yb := yL (n + 1)
  set yt := yL n
  have hbt : yb ≤ yt := yL_succ_le n
  have hside : ∀ V : ℝ, (n : ℝ) + 4 ≤ |V| →
      ‖∫ y in yb..yt, F ((V : ℂ) + (y : ℂ) * I)‖ ≤ CsideZ z n * Real.exp (-(1 / 2) * V ^ 2) * |yt - yb| :=
    fun V hV => intervalIntegral.norm_integral_le_of_norm_le_const fun y hy => by
      rw [uIoc_of_le hbt] at hy; exact side_le_z z n hV hy.1.le hy.2
  have hrect : ∀ V : ℝ, (n : ℝ) + 4 ≤ V →
      (∫ x in (-V)..V, F ((x : ℂ) + (yb : ℂ) * I)) - (∫ x in (-V)..V, F ((x : ℂ) + (yt : ℂ) * I)) +
      I • (∫ y in yb..yt, F ((V : ℂ) + (y : ℂ) * I)) - I • (∫ y in yb..yt, F (((-V : ℝ) : ℂ) + (y : ℂ) * I))
        = cexp (z * ((n + 1 : ℕ) : ℂ)) := by
    intro V hV
    have := rect_eq_z z n (V := V) (by linarith)
    rw [← this, rect_expand]
  have hlim : Tendsto (fun V : ℝ =>
      (∫ x in (-V)..V, F ((x : ℂ) + (yb : ℂ) * I)) - (∫ x in (-V)..V, F ((x : ℂ) + (yt : ℂ) * I)) +
      I • (∫ y in yb..yt, F ((V : ℂ) + (y : ℂ) * I)) - I • (∫ y in yb..yt, F (((-V : ℝ) : ℂ) + (y : ℂ) * I)))
      atTop (𝓝 ((∫ x : ℝ, F ((x : ℂ) + (yb : ℂ) * I)) - (∫ x : ℝ, F ((x : ℂ) + (yt : ℂ) * I)) + I • (0 : ℂ)
        - I • (0 : ℂ))) := by
    have h0 := intervalIntegral_tendsto_integral (integrable_Gz_line (n + 1) z) tendsto_neg_atTop_atBot
      tendsto_id
    have h1 := intervalIntegral_tendsto_integral (integrable_Gz_line n z) tendsto_neg_atTop_atBot tendsto_id
    have hM : Tendsto (fun V : ℝ => CsideZ z n * Real.exp (-(1 / 2) * V ^ 2) * |yt - yb|) atTop (𝓝 0) := by
      simpa using (tendsto_halfGauss_atTop.const_mul (CsideZ z n)).mul_const |yt - yb|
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
      =ᶠ[atTop] fun _ => cexp (z * ((n + 1 : ℕ) : ℂ)) := by
    filter_upwards [eventually_ge_atTop ((n : ℝ) + 4)] with V hV using hrect V hV
  have := tendsto_nhds_unique (hlim.congr' hev) tendsto_const_nhds
  simp only [smul_zero, add_zero, sub_zero] at this
  rw [Fm_eq_line, Fm_eq_line, ← this]
  ring

/-! ### (b) Translation by one -/

lemma exp_pi_I' : cexp (π * I) = -1 := Complex.exp_pi_mul_I

lemma exp_neg_pi_I' : cexp (-(π * I)) = -1 := by rw [Complex.exp_neg, exp_pi_I']; norm_num

/-- `h(u + 1) = e^{2πiu} h(u)`. -/
lemma hK_add_one (u : ℂ) : hK (u + 1) = cexp (2 * π * I * u) * hK u := by
  unfold hK
  have e1 : cexp (π * I * (u + 1) ^ 2) = -(cexp (π * I * u ^ 2) * cexp (2 * π * I * u)) := by
    rw [show (π : ℂ) * I * (u + 1) ^ 2 = π * I * u ^ 2 + 2 * π * I * u + π * I by ring, Complex.exp_add,
      Complex.exp_add, exp_pi_I']; ring
  have e2 : cexp (π * I * (u + 1)) = -cexp (π * I * u) := by
    rw [show (π : ℂ) * I * (u + 1) = π * I * u + π * I by ring, Complex.exp_add, exp_pi_I']; ring
  have e3 : cexp (-(π * I * (u + 1))) = -cexp (-(π * I * u)) := by
    rw [show -((π : ℂ) * I * (u + 1)) = -(π * I * u) + -(π * I) by ring, Complex.exp_add, exp_neg_pi_I']; ring
  rw [e1, e2, e3, show -cexp (π * I * u) - -cexp (-(π * I * u)) = -(cexp (π * I * u) - cexp (-(π * I * u)))
    by ring, neg_div_neg_eq, mul_div_assoc', mul_comm (cexp (π * I * u ^ 2))]

/-- `e^{z(u+1)} h(u+1) = e^z · e^{(z+2πi)u} h(u)`. -/
lemma mk_add_one (z u : ℂ) : mk z (u + 1) = cexp z * mk (z + 2 * π * I) u := by
  unfold mk
  rw [hK_add_one, show z * (u + 1) = z + z * u by ring, show (z + 2 * π * I) * u = z * u + 2 * π * I * u by ring,
    Complex.exp_add, Complex.exp_add]
  ring

lemma wL_one (τ : ℝ) : wL 1 τ = wL 0 τ + 1 := by simp only [wL]; push_cast; ring

/-- **(b)** `F_1(z) = e^z F_0(z + 2πi)`. -/
theorem Fm_one (z : ℂ) : Fm 1 z = cexp z * Fm 0 (z + 2 * π * I) := by
  unfold Fm
  simp_rw [wL_one, mk_add_one]
  rw [integral_const_mul]; ring

/-! ### (c) The Gaussian difference -/

/-- `e^{zu}h(u) − e^{(z+2πi)u}h(u) = −e^{zu + iπu² + iπu}` off the zeros of the denominator. -/
lemma mk_sub_shift (z u : ℂ) (hd : cexp (π * I * u) - cexp (-(π * I * u)) ≠ 0) :
    mk z u - mk (z + 2 * π * I) u = -cexp (z * u + π * I * u ^ 2 + π * I * u) := by
  unfold mk hK
  have hqq : cexp (π * I * u) * cexp (-(π * I * u)) = 1 := by
    rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  have hsq : cexp (2 * π * I * u) = cexp (π * I * u) ^ 2 := by
    rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have e1 : cexp ((z + 2 * π * I) * u) = cexp (z * u) * cexp (π * I * u) ^ 2 := by
    rw [show (z + 2 * π * I) * u = z * u + 2 * π * I * u by ring, Complex.exp_add, hsq]
  have e2 : cexp (z * u + π * I * u ^ 2 + π * I * u) =
      cexp (z * u) * cexp (π * I * u ^ 2) * cexp (π * I * u) := by
    rw [Complex.exp_add, Complex.exp_add]
  rw [e1, e2]
  generalize cexp (z * u) = a
  generalize cexp (π * I * u ^ 2) = E
  generalize cexp (π * I * u) = q at hd hqq ⊢
  generalize cexp (-(π * I * u)) = q' at hd hqq ⊢
  field_simp
  linear_combination (-(a * E)) * hqq

lemma om_sq : om ^ 2 = I := by
  show cexp (π / 4 * I) ^ 2 = I
  rw [← Complex.exp_nat_mul, show ((2 : ℕ) : ℂ) * (π / 4 * I) = π / 2 * I by push_cast; ring,
    Complex.exp_pi_div_two_mul_I]

/-- The exponent along the line `u = 1/2 + ωτ`. -/
lemma expo_line (z : ℂ) (τ : ℝ) :
    z * wL 0 τ + π * I * wL 0 τ ^ 2 + π * I * wL 0 τ =
      (-(π : ℂ)) * (τ : ℂ) ^ 2 + (om * (z + 2 * π * I)) * τ + (z / 2 + 3 * π * I / 4) := by
  simp only [wL, Nat.cast_zero, zero_add]
  have h := om_sq
  linear_combination (π * I * (τ : ℂ) ^ 2) * h + (-(π : ℂ) * (τ : ℂ) ^ 2 - (-(π : ℂ) * (τ : ℂ) ^ 2)) * h
    + (π : ℂ) * (τ : ℂ) ^ 2 * I_sq

/-- **(c)** `F_0(z) − F_0(z + 2πi) = e^{iz²/4π − z/2}`. -/
theorem Fm_sub_shift (z : ℂ) : Fm 0 z - Fm 0 (z + 2 * π * I) = cexp (I * z ^ 2 / (4 * π) - z / 2) := by
  have hint : (∫ τ : ℝ, mk z (wL 0 τ)) - (∫ τ : ℝ, mk (z + 2 * π * I) (wL 0 τ)) =
      -∫ τ : ℝ, cexp ((-(π : ℂ)) * (τ : ℂ) ^ 2 + (om * (z + 2 * π * I)) * τ + (z / 2 + 3 * π * I / 4)) := by
    rw [← integral_sub (integrable_mk_line z 0) (integrable_mk_line _ 0), ← integral_neg]
    congr 1; funext τ
    rw [mk_sub_shift z _ (den_line_ne 0 τ), expo_line]
  have hb : (-(π : ℂ)).re < 0 := by simp [Real.pi_pos]
  have hG := integral_cexp_quadratic hb (om * (z + 2 * π * I)) (z / 2 + 3 * π * I / 4)
  have hπ : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
  have h1 : ((π : ℂ) / -(-(π : ℂ))) ^ (1 / 2 : ℂ) = 1 := by rw [neg_neg, div_self hπ, Complex.one_cpow]
  rw [h1, one_mul] at hG
  unfold Fm
  rw [show -cexp (π / 4 * I) * (∫ τ : ℝ, mk z (wL 0 τ)) - -cexp (π / 4 * I) * ∫ τ : ℝ, mk (z + 2 * π * I) (wL 0 τ)
      = -cexp (π / 4 * I) * ((∫ τ : ℝ, mk z (wL 0 τ)) - ∫ τ : ℝ, mk (z + 2 * π * I) (wL 0 τ)) by ring,
    hint, hG, neg_mul_neg, ← Complex.exp_add]
  congr 1
  rw [mul_pow, om_sq]
  field_simp
  linear_combination (8 * π * z + 8 * π ^ 2 * I) * I_sq

/-- **Riemann's closed form (division-free), for every `z ∈ ℂ`**:
`F(z)(1 − e^z) = e^z − e^{iz²/4π + z/2}`, i.e. `F(z) = −1/(1 − e^{−z}) + e^{iz²/4π}/(e^{z/2} − e^{−z/2})`
whenever `e^z ≠ 1`. -/
theorem mordell_closed (z : ℂ) :
    Fm 0 z * (1 - cexp z) = cexp z - cexp (I * z ^ 2 / (4 * π) + z / 2) := by
  have ha := Fm_step z 0
  have hb := Fm_one z
  have hc := Fm_sub_shift z
  simp only [zero_add, Nat.cast_one, mul_one] at ha
  have hexp : cexp (I * z ^ 2 / (4 * π) + z / 2) = cexp z * cexp (I * z ^ 2 / (4 * π) - z / 2) := by
    rw [← Complex.exp_add]; congr 1; ring
  rw [hexp]
  linear_combination ha + hb + (-cexp z) * hc

/-- The closed form divided out: for `e^z ≠ 1`, `F(z) = e^z/(1 − e^z) − e^{iz²/4π + z/2}/(1 − e^z)`. -/
theorem mordell_eq (z : ℂ) (hz : cexp z ≠ 1) :
    Fm 0 z = (cexp z - cexp (I * z ^ 2 / (4 * π) + z / 2)) / (1 - cexp z) := by
  rw [eq_div_iff (sub_ne_zero.2 (Ne.symm hz)), mordell_closed]

end DbnConverse.HeatFlow.Mordell
