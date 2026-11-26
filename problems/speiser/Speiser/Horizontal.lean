/-
**Horizontal monotonicity of `|ζ|`** (Matiyasevich, Saidak, Zvengrowski, "Horizontal monotonicity of the
modulus of the zeta function, L-functions, and related functions", Acta Arith. 166 (2014) 189-200):

* unconditionally, for `|t| ≥ 8`, `σ ↦ |ζ(σ + it)|` is strictly decreasing on `σ ≤ 0`;
* RH holds iff, for every `|t| ≥ 8`, `σ ↦ |ζ(σ + it)|` is strictly decreasing on `σ < 1/2`.

Route. `ζ'/ζ = ξ'/ξ - G` with `G(s) = 1/(s-1) - (1/2) log π + (1/2) ψ(s/2 + 1)` (`Speiser.Gf`) wherever
`Im s ≠ 0`. Left of the line `Re ξ'/ξ ≤ 0` (the package's pair lemma `re_L_nonpos`; its disc condition holds
for every zero when `σ ≤ 0`, and for every zero under RH). So `Re ζ'/ζ < 0` once `Re G > 0`:

* `0 < σ ≤ 1/2`: `Speiser.Line.re_gammaFactor_pos'` (SPL1 step 4).
* `σ ≤ 0` (new here): Euler's reflection `Γ(z) Γ(1-z) = π / sin πz` gives
  `G(s) = G(-s) + 1/(s-1) + 1/(s+1) + 1/s - (π/2) cos(πw)/sin(πw)`, `w = s/2 + 1`; `G(-s)` has `Re (-s) ≥ 0`,
  where the package's `abs_re_Gf_sub_Aval_le` evaluates it to within `epsG`; the cotangent term has real part
  at most `1/(2 (π t/2)²)` in size. The resulting elementary lower bound is increasing in `t²`, so it is enough
  at `t² = 64`, a function `K(a)` of `a = -σ` alone: `K ≥ 1/20` on `[0, 200]` by a kernel-checked LeanCert
  bisection, and by hand for `a ≥ 200`.

Then `d/dσ |ζ|² = 2 |ζ|² Re ζ'/ζ < 0`. Conversely a zero off the line gives, after `ρ ↦ 1 - conj ρ`, a zero
`β + iγ` with `β < 1/2` and `|γ| > 12` (`Speiser.LowZeros.twelve_lt_abs_im`), and `|ζ| = 0` at `β` cannot
strictly decrease to the right of `β`.
-/
import Speiser.LowZeros
import Speiser.Exprs

open Complex ComplexConjugate LeanCert LeanCert.Core

noncomputable section

namespace Speiser.Horizontal

open Speiser

/-! ### `ζ'/ζ = ξ'/ξ - G` off the real axis -/

theorem gammaR_ne_zero_of_im {z : ℂ} (hz : z.im ≠ 0) : Gammaℝ z ≠ 0 := by
  intro h
  obtain ⟨n, hn⟩ := Gammaℝ_eq_zero_iff.mp h
  apply hz
  rw [hn]; simp

theorem half_add_one_ne_neg_nat {z : ℂ} (hz : z.im ≠ 0) : ∀ m : ℕ, z / 2 + 1 ≠ -m := by
  intro m h
  have := congrArg Complex.im h
  simp at this
  exact hz this

theorem riemannXi_eq_completedZetaFactor' {z : ℂ} (hz : z.im ≠ 0) :
    riemannXi z = Kadiri.completedZetaFactor z := by
  have hz0 : z ≠ 0 := by rintro rfl; simp at hz
  have hz1 : z ≠ 1 := by rintro rfl; simp at hz
  rw [riemannXi_eq_mul_completedRiemannZeta hz0 hz1]
  have hG : Gammaℝ z ≠ 0 := gammaR_ne_zero_of_im hz
  have hζ : riemannZeta z = completedRiemannZeta z / Gammaℝ z := riemannZeta_def_of_ne_zero hz0
  have hΛ : completedRiemannZeta z = Gammaℝ z * riemannZeta z := by
    rw [hζ]; field_simp
  rw [hΛ]
  unfold Kadiri.completedZetaFactor Kadiri.zetaPoleFactor Kadiri.zetaPiFactor Kadiri.zetaGammaFactor
  rw [Gammaℝ_def, SpeiserLean.cpow_pi_eq_exp, Complex.Gamma_add_one _ (by simpa using hz0)]
  ring

theorem riemannXi_ne_zero_of_im {z : ℂ} (hz : z.im ≠ 0) (hζ : riemannZeta z ≠ 0) :
    riemannXi z ≠ 0 := by
  rw [riemannXi_eq_completedZetaFactor' hz]
  unfold Kadiri.completedZetaFactor Kadiri.zetaPoleFactor Kadiri.zetaPiFactor Kadiri.zetaGammaFactor
  have hG : Gamma (z / 2 + 1) ≠ 0 := Complex.Gamma_ne_zero (half_add_one_ne_neg_nat hz)
  have hs : z - 1 ≠ 0 := sub_ne_zero.mpr (by rintro rfl; simp at hz)
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero hs (Complex.exp_ne_zero _)) hG) hζ

theorem riemannZeta_ne_zero_of_xi {z : ℂ} (hz : z.im ≠ 0) (hξ : riemannXi z ≠ 0) :
    riemannZeta z ≠ 0 := by
  intro hζ
  apply hξ
  rw [riemannXi_eq_completedZetaFactor' hz]
  unfold Kadiri.completedZetaFactor
  rw [hζ, mul_zero]

/-- `ζ'/ζ = ξ'/ξ - G` wherever `Im s ≠ 0` and `ζ(s) ≠ 0`. -/
theorem logDeriv_riemannZeta_eq' {s : ℂ} (hs : s.im ≠ 0) (hζ : riemannZeta s ≠ 0) :
    deriv riemannZeta s / riemannZeta s = logDeriv riemannXi s - Gf s := by
  have hev : riemannXi =ᶠ[nhds s] Kadiri.completedZetaFactor := by
    have hopen : IsOpen {z : ℂ | z.im ≠ 0} := isOpen_ne_fun Complex.continuous_im continuous_const
    filter_upwards [hopen.mem_nhds hs] with z hz
    exact riemannXi_eq_completedZetaFactor' hz
  have hL : logDeriv riemannXi s = logDeriv Kadiri.completedZetaFactor s := by
    simp only [logDeriv_apply, hev.deriv_eq, hev.eq_of_nhds]
  have hs1 : s ≠ 1 := by rintro rfl; simp at hs
  have hΓ : Kadiri.zetaGammaFactor s ≠ 0 := by
    unfold Kadiri.zetaGammaFactor
    exact Complex.Gamma_ne_zero (half_add_one_ne_neg_nat hs)
  rw [hL, Kadiri.logDeriv_completedZetaFactor s hs1 (half_add_one_ne_neg_nat hs) hΓ hζ, Gf]
  ring

/-! ### Euler's reflection for `ψ` -/

/-- `ψ(z) - ψ(1 - z) = -π cos(πz)/sin(πz)` off the integers. -/
theorem digamma_sub_digamma_one_sub {z : ℂ} (h1 : ∀ m : ℕ, z ≠ -m) (h2 : ∀ m : ℕ, 1 - z ≠ -m) :
    digamma z - digamma (1 - z) = -(Real.pi : ℂ) * Complex.cos (Real.pi * z) / Complex.sin (Real.pi * z) := by
  have hg1 : Gamma z ≠ 0 := Complex.Gamma_ne_zero h1
  have hg2 : Gamma (1 - z) ≠ 0 := Complex.Gamma_ne_zero h2
  have hd1 : DifferentiableAt ℂ Gamma z := Complex.differentiableAt_Gamma z h1
  have hd2 : DifferentiableAt ℂ Gamma (1 - z) := Complex.differentiableAt_Gamma (1 - z) h2
  have hsin : Complex.sin (Real.pi * z) ≠ 0 := by
    intro h
    have := Complex.Gamma_mul_Gamma_one_sub z
    rw [h, div_zero] at this
    exact mul_ne_zero hg1 hg2 this
  -- derivative of `z ↦ Γ(z) Γ(1 - z)`
  have hD : HasDerivAt (fun w => Gamma w * Gamma (1 - w))
      (deriv Gamma z * Gamma (1 - z) + Gamma z * (-deriv Gamma (1 - z))) z := by
    have h2' : HasDerivAt (fun w => Gamma (1 - w)) (-deriv Gamma (1 - z)) z := by
      have := hd2.hasDerivAt.comp z ((hasDerivAt_id z).const_sub 1)
      simpa [Function.comp_def] using this
    exact hd1.hasDerivAt.mul h2'
  -- derivative of `z ↦ π / sin(πz)`
  have hE : HasDerivAt (fun w => (Real.pi : ℂ) / Complex.sin (Real.pi * w))
      (-(Real.pi : ℂ) * (Complex.cos (Real.pi * z) * Real.pi) / Complex.sin (Real.pi * z) ^ 2) z := by
    have hs : HasDerivAt (fun w => Complex.sin (Real.pi * w)) (Complex.cos (Real.pi * z) * Real.pi) z := by
      have := (Complex.hasDerivAt_sin (Real.pi * z)).comp z ((hasDerivAt_id z).const_mul (Real.pi : ℂ))
      simpa [Function.comp_def] using this
    have := (hasDerivAt_const z (Real.pi : ℂ)).div hs hsin
    simpa [Pi.div_def] using this
  have hfun : (fun w => Gamma w * Gamma (1 - w)) = fun w => (Real.pi : ℂ) / Complex.sin (Real.pi * w) := by
    funext w; exact Complex.Gamma_mul_Gamma_one_sub w
  rw [hfun] at hD
  have heq := hD.unique hE
  rw [digamma_def, logDeriv_apply, logDeriv_apply]
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hprod : Gamma z * Gamma (1 - z) = Real.pi / Complex.sin (Real.pi * z) :=
    Complex.Gamma_mul_Gamma_one_sub z
  calc deriv Gamma z / Gamma z - deriv Gamma (1 - z) / Gamma (1 - z)
      = (deriv Gamma z * Gamma (1 - z) + Gamma z * -deriv Gamma (1 - z)) / (Gamma z * Gamma (1 - z)) := by
        field_simp; ring
    _ = (-(Real.pi : ℂ) * (Complex.cos (Real.pi * z) * Real.pi) / Complex.sin (Real.pi * z) ^ 2) /
        ((Real.pi : ℂ) / Complex.sin (Real.pi * z)) := by rw [heq, hprod]
    _ = -(Real.pi : ℂ) * Complex.cos (Real.pi * z) / Complex.sin (Real.pi * z) := by
        field_simp

/-- `G(s) = G(-s) + 1/(s-1) + 1/(s+1) + 1/s - (π/2) cos(πw)/sin(πw)`, `w = s/2 + 1`, off the real axis. -/
theorem Gf_reflect {s : ℂ} (hs : s.im ≠ 0) :
    Gf s = Gf (-s) + 1 / (s - 1) + 1 / (s + 1) + 1 / s -
      ((Real.pi / 2 : ℝ) : ℂ) * (Complex.cos (Real.pi * (s / 2 + 1)) / Complex.sin (Real.pi * (s / 2 + 1))) := by
  have h1 : ∀ m : ℕ, s / 2 + 1 ≠ -m := half_add_one_ne_neg_nat hs
  have h2 : ∀ m : ℕ, 1 - (s / 2 + 1) ≠ -m := by
    intro m h; have := congrArg Complex.im h; simp at this; exact hs this
  have h3 : ∀ m : ℕ, -s / 2 ≠ -m := by
    intro m h; have := congrArg Complex.im h; simp at this; exact hs this
  have hr := digamma_sub_digamma_one_sub h1 h2
  have ha := Complex.digamma_apply_add_one (-s / 2) h3
  have e1 : 1 - (s / 2 + 1) = -s / 2 := by ring
  have e2 : -s / 2 + 1 = (-s) / 2 + 1 := by ring
  rw [e1] at hr
  rw [e2] at ha
  have hs0 : s ≠ 0 := by rintro rfl; simp at hs
  have hs1 : s - 1 ≠ 0 := by intro h; apply hs; have := congrArg Complex.im h; simpa using this
  have hs2 : s + 1 ≠ 0 := by intro h; apply hs; have := congrArg Complex.im h; simpa using this
  have hs3 : -s - 1 ≠ 0 := by intro h; apply hs; have := congrArg Complex.im h; simpa using this
  unfold Gf
  rw [ha]
  push_cast
  have hsin : Complex.sin (Real.pi * (s / 2 + 1)) ≠ 0 := by
    intro h0
    have := Complex.Gamma_mul_Gamma_one_sub (s / 2 + 1)
    rw [h0, div_zero] at this
    exact mul_ne_zero (Complex.Gamma_ne_zero h1) (Complex.Gamma_ne_zero h2) this
  have hinv : (-s / 2)⁻¹ = -2 / s := by field_simp
  rw [hinv]
  have hrr : digamma (s / 2 + 1) = digamma (-s / 2) -
      (Real.pi : ℂ) * Complex.cos (Real.pi * (s / 2 + 1)) / Complex.sin (Real.pi * (s / 2 + 1)) := by
    linear_combination hr
  rw [hrr]
  field_simp
  ring

theorem sin_re' (w : ℂ) : (Complex.sin w).re = Real.sin w.re * Real.cosh w.im := by
  rw [Complex.sin_eq]
  simp [Complex.mul_re, Complex.mul_im, Complex.sin_ofReal_re, Complex.sin_ofReal_im, Complex.cos_ofReal_re,
    Complex.cos_ofReal_im, Complex.cosh_ofReal_re, Complex.cosh_ofReal_im, Complex.sinh_ofReal_re,
    Complex.sinh_ofReal_im]

theorem sin_im' (w : ℂ) : (Complex.sin w).im = Real.cos w.re * Real.sinh w.im := by
  rw [Complex.sin_eq]
  simp [Complex.mul_re, Complex.mul_im, Complex.sin_ofReal_re, Complex.sin_ofReal_im, Complex.cos_ofReal_re,
    Complex.cos_ofReal_im, Complex.cosh_ofReal_re, Complex.cosh_ofReal_im, Complex.sinh_ofReal_re,
    Complex.sinh_ofReal_im]

theorem cos_re' (w : ℂ) : (Complex.cos w).re = Real.cos w.re * Real.cosh w.im := by
  rw [Complex.cos_eq]
  simp [Complex.mul_re, Complex.mul_im, Complex.sin_ofReal_re, Complex.sin_ofReal_im, Complex.cos_ofReal_re,
    Complex.cos_ofReal_im, Complex.cosh_ofReal_re, Complex.cosh_ofReal_im, Complex.sinh_ofReal_re,
    Complex.sinh_ofReal_im]

theorem cos_im' (w : ℂ) : (Complex.cos w).im = -(Real.sin w.re * Real.sinh w.im) := by
  rw [Complex.cos_eq]
  simp [Complex.mul_re, Complex.mul_im, Complex.sin_ofReal_re, Complex.sin_ofReal_im, Complex.cos_ofReal_re,
    Complex.cos_ofReal_im, Complex.cosh_ofReal_re, Complex.cosh_ofReal_im, Complex.sinh_ofReal_re,
    Complex.sinh_ofReal_im]

/-- `|Re (cos w / sin w)| ≤ 1/(2 (Im w)²)`. -/
theorem abs_re_cot_le (w : ℂ) (hw : w.im ≠ 0) :
    |(Complex.cos w / Complex.sin w).re| ≤ 1 / (2 * w.im ^ 2) := by
  set x := w.re
  set y := w.im
  have hsh : y ^ 2 ≤ Real.sinh y ^ 2 := by
    rcases le_total 0 y with hy | hy
    · have := Real.self_le_sinh_iff.mpr hy; nlinarith
    · have := Real.sinh_le_self_iff.mpr hy; nlinarith
  have hy2 : 0 < y ^ 2 := by positivity
  have hD : Complex.normSq (Complex.sin w) = Real.sin x ^ 2 + Real.sinh y ^ 2 := by
    rw [Complex.normSq_apply, sin_re', sin_im']
    have := Real.cosh_sq y
    have := Real.sin_sq_add_cos_sq x
    nlinarith [this]
  rw [Complex.div_re, cos_re', cos_im', sin_re', sin_im', hD]
  have hc := Real.cosh_sq y
  have hnum : Real.cos x * Real.cosh y * (Real.sin x * Real.cosh y) / (Real.sin x ^ 2 + Real.sinh y ^ 2) +
      -(Real.sin x * Real.sinh y) * (Real.cos x * Real.sinh y) / (Real.sin x ^ 2 + Real.sinh y ^ 2) =
      Real.sin x * Real.cos x / (Real.sin x ^ 2 + Real.sinh y ^ 2) := by
    rw [← add_div]; congr 1; linear_combination (Real.sin x * Real.cos x) * hc
  rw [hnum, abs_div, abs_of_pos (by positivity : (0 : ℝ) < Real.sin x ^ 2 + Real.sinh y ^ 2)]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have h2 : 2 * |Real.sin x * Real.cos x| ≤ 1 := by
    rw [abs_mul]
    have := Real.sin_sq_add_cos_sq x
    nlinarith [sq_nonneg (|Real.sin x| - |Real.cos x|), sq_abs (Real.sin x), sq_abs (Real.cos x),
      abs_nonneg (Real.sin x), abs_nonneg (Real.cos x)]
  nlinarith [sq_nonneg (Real.sin x), abs_nonneg (Real.sin x * Real.cos x)]

/-! ### The elementary lower bound at `t² = 64` -/

/-- `K(a)`: the lower bound for `Re G(-a + it)` at `t² = 64`, before the cotangent term. -/
def Kfun (a : ℝ) : ℝ :=
  -(1 / 2 * Real.log Real.pi) +
      1 / 2 * (1 / 2 * Real.log ((a / 2 + 1 + Msh) ^ 2 + 16) -
        ∑ k ∈ Finset.range Msh, (a / 2 + 1 + k) / ((a / 2 + 1 + k) ^ 2 + 16)) -
    1 / (2 * (a / 2 + Msh)) - (a + 1) / ((a + 1) ^ 2 + 64) - a / (a ^ 2 + 64)

/-- The same bound at a general `q = t² ≥ 64`. -/
def Hfun (a q : ℝ) : ℝ :=
  -(1 / 2 * Real.log Real.pi) +
      1 / 2 * (1 / 2 * Real.log ((a / 2 + 1 + Msh) ^ 2 + q / 4) -
        ∑ k ∈ Finset.range Msh, (a / 2 + 1 + k) / ((a / 2 + 1 + k) ^ 2 + q / 4)) -
    1 / (2 * (a / 2 + Msh)) - (a + 1) / ((a + 1) ^ 2 + q) - a / (a ^ 2 + q)

/-- `H` is increasing in `q`: every term is. -/
theorem Kfun_le_Hfun {a q : ℝ} (ha : 0 ≤ a) (hq : 64 ≤ q) : Kfun a ≤ Hfun a q := by
  unfold Kfun Hfun
  have hlog : Real.log ((a / 2 + 1 + Msh) ^ 2 + 16) ≤ Real.log ((a / 2 + 1 + Msh) ^ 2 + q / 4) :=
    Real.log_le_log (by positivity) (by linarith)
  have hsum : ∑ k ∈ Finset.range Msh, (a / 2 + 1 + k) / ((a / 2 + 1 + k) ^ 2 + q / 4) ≤
      ∑ k ∈ Finset.range Msh, (a / 2 + 1 + k) / ((a / 2 + 1 + k) ^ 2 + 16) := by
    refine Finset.sum_le_sum (fun k _ => ?_)
    apply div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
  have h1 : (a + 1) / ((a + 1) ^ 2 + q) ≤ (a + 1) / ((a + 1) ^ 2 + 64) :=
    div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
  have h2 : a / (a ^ 2 + q) ≤ a / (a ^ 2 + 64) :=
    div_le_div_of_nonneg_left ha (by positivity) (by linarith)
  linarith

namespace E

def exprK : Expr :=
  let a := Expr.var 0
  Speiser.E.sub (Speiser.E.sub (Speiser.E.sub
    (.add (.neg (.mul (Speiser.E.c (1 / 2)) (.log (.namedConst .pi))))
      (.mul (Speiser.E.c (1 / 2))
        (Speiser.E.sub (.mul (Speiser.E.c (1 / 2))
            (.log (.add (Speiser.E.sq (.add (.mul (Speiser.E.c (1 / 2)) a) (Speiser.E.c (1 + 50))))
              (Speiser.E.c 16))))
          (Speiser.E.sumE (fun k => Speiser.E.dv (.add (.mul (Speiser.E.c (1 / 2)) a) (Speiser.E.c (1 + k)))
            (.add (Speiser.E.sq (.add (.mul (Speiser.E.c (1 / 2)) a) (Speiser.E.c (1 + k))))
              (Speiser.E.c 16))) 50))))
    (.inv (.mul (Speiser.E.c 2) (.add (.mul (Speiser.E.c (1 / 2)) a) (Speiser.E.c 50)))))
    (Speiser.E.dv (.add a (Speiser.E.c 1)) (.add (Speiser.E.sq (.add a (Speiser.E.c 1))) (Speiser.E.c 64))))
    (Speiser.E.dv a (.add (Speiser.E.sq a) (Speiser.E.c 64)))

theorem eval_exprK (a : ℝ) : Expr.eval (env1 a) exprK = Kfun a := by
  unfold exprK Kfun
  simp only [Msh, Expr.eval, Speiser.E.eval_sub, Speiser.E.eval_dv, Speiser.E.eval_sq, Speiser.E.eval_c,
    Speiser.E.eval_sumE, env1, MathConst.toReal, ↓reduceIte]
  push_cast
  ring_nf

end E

set_option maxRecDepth 100000 in
/-- **Certificate.** `K(a) ≥ 1/20` on `0 ≤ a ≤ 200` (kernel-checked LeanCert bisection). -/
theorem kcheck : low1 E.exprK (1 / 20) 14 0 200 = true := by
  decide +kernel

theorem Kfun_ge_small {a : ℝ} (h0 : 0 ≤ a) (h1 : a ≤ 200) : (1 / 20 : ℝ) ≤ Kfun a := by
  have := low1_sound E.exprK (1 / 20) 14 0 200 kcheck a (by simpa using h0) (by simpa using h1)
  rw [E.eval_exprK] at this
  simpa using this

theorem log_pi_lt : Real.log Real.pi < 1.3863 := by
  have h4 : Real.log Real.pi < Real.log 4 :=
    Real.log_lt_log Real.pi_pos (by linarith [Real.pi_lt_d2])
  have : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  have := Real.log_two_lt_d9
  norm_num at *
  linarith

theorem Kfun_ge_large {a : ℝ} (h : 200 ≤ a) : (1 / 20 : ℝ) ≤ Kfun a := by
  unfold Kfun
  have hx : ∀ k ∈ Finset.range Msh, (a / 2 + 1 + k) / ((a / 2 + 1 + k) ^ 2 + 16) ≤ 1 / 101 := by
    intro k _
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have hsum : ∑ k ∈ Finset.range Msh, (a / 2 + 1 + k) / ((a / 2 + 1 + k) ^ 2 + 16) ≤ 50 / 101 := by
    have := Finset.sum_le_sum hx
    simp only [Msh] at this ⊢
    norm_num at this ⊢
    linarith
  have hexp : Real.exp 3 < 151 := by
    have := Real.exp_one_lt_d9
    have h3 : Real.exp 3 = Real.exp 1 ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
    rw [h3]
    have h0 : (0 : ℝ) ≤ Real.exp 1 := (Real.exp_pos 1).le
    have hb : Real.exp 1 < 3 := by linarith
    have := pow_lt_pow_left₀ hb h0 (by norm_num : (3 : ℕ) ≠ 0)
    norm_num at this
    linarith
  have hlog : 6 ≤ Real.log ((a / 2 + 1 + Msh) ^ 2 + 16) := by
    have h151 : (151 : ℝ) ^ 2 ≤ (a / 2 + 1 + Msh) ^ 2 + 16 := by simp [Msh]; nlinarith
    have := Real.log_le_log (by positivity) h151
    rw [Real.log_pow] at this
    have h3 : 3 < Real.log 151 := by
      rw [Real.lt_log_iff_exp_lt (by norm_num)]; exact hexp
    push_cast at this
    linarith
  have hlp := log_pi_lt
  have he : 1 / (2 * (a / 2 + (Msh : ℝ))) ≤ 1 / 300 := by
    rw [div_le_div_iff₀ (by simp [Msh]; positivity) (by norm_num)]; simp [Msh]; linarith
  have h1 : (a + 1) / ((a + 1) ^ 2 + 64) ≤ 1 / 200 := by
    rw [div_le_iff₀ (by positivity)]; nlinarith
  have h2 : a / (a ^ 2 + 64) ≤ 1 / 200 := by
    rw [div_le_iff₀ (by positivity)]; nlinarith
  norm_num at *
  linarith

theorem Kfun_ge {a : ℝ} (h0 : 0 ≤ a) : (1 / 20 : ℝ) ≤ Kfun a := by
  rcases le_total a 200 with h | h
  · exact Kfun_ge_small h0 h
  · exact Kfun_ge_large h

/-! ### `Re G > 0` left of the strip -/

/-- `Re G(s) > 0` for `σ ≤ 0`, `|t| ≥ 8`. -/
theorem re_Gf_pos_left (s : ℂ) (hσ : s.re ≤ 0) (ht : 8 ≤ |s.im|) : 0 < (Gf s).re := by
  have him : s.im ≠ 0 := by intro h; rw [h] at ht; norm_num at ht
  have hq : 64 ≤ s.im ^ 2 := by nlinarith [sq_abs s.im, abs_nonneg s.im]
  set a := -s.re with ha_def
  have ha : 0 ≤ a := by linarith
  -- the reflection
  have hR := congrArg Complex.re (Gf_reflect him)
  simp only [Complex.add_re, Complex.sub_re, Complex.re_ofReal_mul] at hR
  -- `G(-s)` through `Aval`
  have hA := abs_re_Gf_sub_Aval_le (-s) (by simp; linarith)
  have hA' := (abs_le.mp hA).1
  simp only [Complex.neg_re, Complex.neg_im] at hA'
  -- the cotangent term
  set w := (Real.pi : ℂ) * (s / 2 + 1) with hw
  have hwim : w.im = Real.pi * s.im / 2 := by simp [hw]; ring
  have hwim0 : w.im ≠ 0 := by rw [hwim]; exact div_ne_zero (mul_ne_zero Real.pi_ne_zero him) two_ne_zero
  have hcot := abs_re_cot_le w hwim0
  have hpi3 : 3 < Real.pi := Real.pi_gt_three
  have hwim2 : 144 ≤ w.im ^ 2 := by
    rw [hwim]
    have hp2 : 9 < Real.pi ^ 2 := by nlinarith
    have : (Real.pi * s.im / 2) ^ 2 = Real.pi ^ 2 * s.im ^ 2 / 4 := by ring
    rw [this]
    nlinarith
  have hcot' : |(Complex.cos w / Complex.sin w).re| ≤ 1 / 288 :=
    le_trans hcot (by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith)
  have hcot'' : Real.pi / 2 * (Complex.cos w / Complex.sin w).re ≤ 1 / 100 := by
    have := (abs_le.mp hcot').2
    have hpi4 : Real.pi < 4 := Real.pi_lt_four
    nlinarith
  -- the pole terms
  have r1 : (1 / (s - 1)).re = (-a - 1) / ((a + 1) ^ 2 + s.im ^ 2) := by
    rw [SpeiserLean.re_one_div]; simp [ha_def]; ring_nf
  have r2 : (1 / (s + 1)).re = (1 - a) / ((a - 1) ^ 2 + s.im ^ 2) := by
    rw [SpeiserLean.re_one_div]; simp [ha_def]; ring_nf
  have r3 : (1 / s).re = -a / (a ^ 2 + s.im ^ 2) := by
    rw [SpeiserLean.re_one_div]; simp [ha_def]
  -- assemble: `Re G(s) ≥ H(a, t²) - 1/100`
  have hH : Hfun a (s.im ^ 2) - 1 / 100 ≤ (Gf s).re := by
    rw [hR, r1, r2, r3]
    unfold Aval at hA'
    unfold Hfun
    have e1 : (1 - a) / ((a - 1) ^ 2 + s.im ^ 2) = -((a - 1) / ((a - 1) ^ 2 + (-s.im) ^ 2)) := by
      rw [neg_sq, ← neg_div]; ring_nf
    have e2 : ((-s.im) / 2) ^ 2 = s.im ^ 2 / 4 := by ring
    have e3 : (-a - 1) / ((a + 1) ^ 2 + s.im ^ 2) = -((a + 1) / ((a + 1) ^ 2 + s.im ^ 2)) := by
      rw [← neg_div]; ring_nf
    have e4 : -a / (a ^ 2 + s.im ^ 2) = -(a / (a ^ 2 + s.im ^ 2)) := neg_div _ _
    simp only [e2] at hA'
    rw [e1, e3, e4]
    unfold epsG at hA'
    linarith
  have hK := Kfun_le_Hfun ha hq
  have hK2 := Kfun_ge ha
  linarith

/-- `Re G(s) > 0` for `σ ≤ 1/2`, `|t| ≥ 8`. -/
theorem re_Gf_pos (s : ℂ) (hσ : s.re ≤ 1 / 2) (ht : 8 ≤ |s.im|) : 0 < (Gf s).re := by
  rcases le_or_gt s.re 0 with h | h
  · exact re_Gf_pos_left s h ht
  · exact Speiser.Line.re_gammaFactor_pos' s h hσ ht

/-! ### The sign of `Re ζ'/ζ` -/

/-- Unconditionally, `Re ζ'/ζ(s) < 0` for `σ ≤ 0`, `|t| ≥ 8` (and `ζ(s) ≠ 0` there). -/
theorem re_logDeriv_neg_left {s : ℂ} (hσ : s.re ≤ 0) (ht : 8 ≤ |s.im|) :
    riemannZeta s ≠ 0 ∧ (deriv riemannZeta s / riemannZeta s).re < 0 := by
  have him : s.im ≠ 0 := by intro h; rw [h] at ht; norm_num at ht
  have hξ : riemannXi s ≠ 0 := by
    intro h
    have := SpeiserLean.riemannXi_zero_re_pos h
    linarith
  have hζ := riemannZeta_ne_zero_of_xi him hξ
  refine ⟨hζ, ?_⟩
  have hL := Speiser.Converse.re_L_nonpos s hξ (by linarith) (fun ρ hρ => by
    have h0 := SpeiserLean.riemannXi_zero_re_pos hρ
    have h1 := SpeiserLean.riemannXi_zero_re_lt_one hρ
    nlinarith [sq_nonneg (s.im - ρ.im)])
  have hG := re_Gf_pos s (by linarith) ht
  rw [logDeriv_riemannZeta_eq' him hζ, Complex.sub_re]
  linarith

/-- Under RH, `Re ζ'/ζ(s) < 0` for `σ < 1/2`, `|t| ≥ 8` (and `ζ(s) ≠ 0` there). -/
theorem re_logDeriv_neg_of_RH (hRH : RiemannHypothesis) {s : ℂ} (hσ : s.re < 1 / 2)
    (ht : 8 ≤ |s.im|) : riemannZeta s ≠ 0 ∧ (deriv riemannZeta s / riemannZeta s).re < 0 := by
  rcases le_or_gt s.re 0 with h0 | h0
  · exact re_logDeriv_neg_left h0 ht
  have him : s.im ≠ 0 := by intro h; rw [h] at ht; norm_num at ht
  have hζ := zeta_ne_of_RH hRH h0 hσ
  refine ⟨hζ, ?_⟩
  have hline : ∀ ρ : ℂ, riemannXi ρ = 0 → ρ.re = 1 / 2 := by
    intro ρ hρ
    have hr0 := SpeiserLean.riemannXi_zero_re_pos hρ
    have hr1 := SpeiserLean.riemannXi_zero_re_lt_one hρ
    exact (Speiser.Converse.riemannHypothesis_iff_strip.mp hRH) ρ
      (SpeiserLean.riemannZeta_eq_zero_of_riemannXi hρ hr0) hr0 hr1
  have hξ : riemannXi s ≠ 0 := fun h => by have := hline s h; linarith
  have hL := Speiser.Converse.re_L_nonpos s hξ hσ (fun ρ hρ => by
    rw [hline ρ hρ]; nlinarith [sq_nonneg (s.im - ρ.im), sq_nonneg (s.re - 1 / 2)])
  have hG := re_Gf_pos s hσ.le ht
  rw [logDeriv_riemannZeta_eq' him hζ, Complex.sub_re]
  linarith

/-! ### From the sign to monotonicity -/

theorem hasDerivAt_normSq_path (t σ : ℝ) (ht : t ≠ 0) :
    HasDerivAt (fun σ : ℝ => ‖riemannZeta ((σ : ℂ) + t * I)‖ ^ 2)
      (2 * inner ℝ (riemannZeta ((σ : ℂ) + t * I)) (deriv riemannZeta ((σ : ℂ) + t * I))) σ := by
  have hne : ((σ : ℂ) + t * I) ≠ 1 := by
    intro h; have := congrArg Complex.im h; simp at this; exact ht this
  have h := ((differentiableAt_riemannZeta hne).hasDerivAt.comp (σ : ℂ)
    ((hasDerivAt_id (σ : ℂ)).add_const (t * I)))
  simp only [mul_one] at h
  exact h.comp_ofReal.norm_sq

theorem inner_deriv_eq {f : ℂ → ℂ} {z : ℂ} (hz : f z ≠ 0) :
    inner ℝ (f z) (deriv f z) = Complex.normSq (f z) * (deriv f z / f z).re := by
  set L := deriv f z / f z with hL
  have hd : deriv f z = f z * L := by rw [hL]; field_simp
  rw [Complex.inner, hd, mul_comm (f z), mul_assoc, Complex.mul_conj, Complex.re_mul_ofReal, mul_comm]

/-- If `Re ζ'/ζ < 0` along `σ ∈ S` (convex) at height `t ≠ 0`, then `|ζ(σ + it)|` strictly decreases on `S`. -/
theorem strictAntiOn_of_re_neg {t : ℝ} (ht : t ≠ 0) {S : Set ℝ} (hS : Convex ℝ S)
    (hneg : ∀ σ ∈ S, riemannZeta ((σ : ℂ) + t * I) ≠ 0 ∧
      (deriv riemannZeta ((σ : ℂ) + t * I) / riemannZeta ((σ : ℂ) + t * I)).re < 0) :
    StrictAntiOn (fun σ : ℝ => ‖riemannZeta ((σ : ℂ) + t * I)‖) S := by
  have hsq : StrictAntiOn (fun σ : ℝ => ‖riemannZeta ((σ : ℂ) + t * I)‖ ^ 2) S := by
    apply strictAntiOn_of_hasDerivWithinAt_neg hS
      (f' := fun σ => 2 * inner ℝ (riemannZeta ((σ : ℂ) + t * I)) (deriv riemannZeta ((σ : ℂ) + t * I)))
    · intro σ _
      exact (hasDerivAt_normSq_path t σ ht).continuousAt.continuousWithinAt
    · intro σ _
      exact (hasDerivAt_normSq_path t σ ht).hasDerivWithinAt
    · intro σ hσ
      obtain ⟨hζ, hre⟩ := hneg σ (interior_subset hσ)
      rw [inner_deriv_eq (f := riemannZeta) hζ]
      have := Complex.normSq_pos.mpr hζ
      nlinarith
  intro x hx y hy hxy
  have := hsq hx hy hxy
  exact lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) this

/-! ### Main theorems -/

/-- **Matiyasevich–Saidak–Zvengrowski, unconditional part.** For `|t| ≥ 8`, `σ ↦ |ζ(σ + it)|` is strictly
decreasing on `σ ≤ 0`. -/
theorem strictAntiOn_norm_zeta_nonpos {t : ℝ} (ht : 8 ≤ |t|) :
    StrictAntiOn (fun σ : ℝ => ‖riemannZeta ((σ : ℂ) + t * I)‖) (Set.Iic 0) := by
  have ht0 : t ≠ 0 := by intro h; rw [h] at ht; norm_num at ht
  refine strictAntiOn_of_re_neg ht0 (convex_Iic 0) (fun σ hσ => ?_)
  exact re_logDeriv_neg_left (by simpa using hσ) (by simpa using ht)

/-- **RH ⇒ horizontal monotonicity** on `σ < 1/2` for every `|t| ≥ 8`. -/
theorem strictAntiOn_norm_zeta_of_RH (hRH : RiemannHypothesis) {t : ℝ} (ht : 8 ≤ |t|) :
    StrictAntiOn (fun σ : ℝ => ‖riemannZeta ((σ : ℂ) + t * I)‖) (Set.Iio (1 / 2)) := by
  have ht0 : t ≠ 0 := by intro h; rw [h] at ht; norm_num at ht
  refine strictAntiOn_of_re_neg ht0 (convex_Iio _) (fun σ hσ => ?_)
  exact re_logDeriv_neg_of_RH hRH (by simpa using hσ) (by simpa using ht)

/-- **Horizontal monotonicity on the left half of the strip ⇒ RH.** Strict decrease on `0 < σ < 1/2` for every
`|t| ≥ 8` already forces RH. -/
theorem riemannHypothesis_of_strictAntiOn_strip
    (h : ∀ t : ℝ, 8 ≤ |t| →
      StrictAntiOn (fun σ : ℝ => ‖riemannZeta ((σ : ℂ) + t * I)‖) (Set.Ioo 0 (1 / 2))) :
    RiemannHypothesis := by
  rw [Speiser.Converse.riemannHypothesis_iff_strip]
  -- a zero with `0 < β < 1/2` is impossible
  have key : ∀ ρ : ℂ, riemannXi ρ = 0 → ¬ ρ.re < 1 / 2 := by
    intro ρ hρ hlt
    have h0 := SpeiserLean.riemannXi_zero_re_pos hρ
    have hγ := Speiser.LowZeros.twelve_lt_abs_im hρ
    have hζ := SpeiserLean.riemannZeta_eq_zero_of_riemannXi hρ h0
    have hmono := h ρ.im (by linarith)
    have hx : ρ.re ∈ Set.Ioo (0 : ℝ) (1 / 2) := ⟨h0, hlt⟩
    have hy : (ρ.re + 1 / 2) / 2 ∈ Set.Ioo (0 : ℝ) (1 / 2) := ⟨by linarith, by linarith⟩
    have := hmono hx hy (by linarith)
    have hρeq : ((ρ.re : ℝ) : ℂ) + (ρ.im : ℂ) * I = ρ := Complex.re_add_im ρ
    simp only [hρeq, hζ, norm_zero] at this
    exact absurd this (not_lt.mpr (norm_nonneg _))
  intro ρ hζ h0 h1
  have hξ : riemannXi ρ = 0 := by
    have hρ1 : ρ ≠ 1 := by rintro rfl; simp at h1
    rw [SpeiserLean.riemannXi_eq_completedZetaFactor h0 hρ1]
    unfold Kadiri.completedZetaFactor; rw [hζ, mul_zero]
  rcases lt_trichotomy ρ.re (1 / 2) with hlt | heq | hgt
  · exact absurd hlt (key ρ hξ)
  · exact heq
  · have hξ' := Speiser.Converse.riemannXi_refl_zero hξ
    have : (1 - conj ρ).re < 1 / 2 := by simp; linarith
    exact absurd this (key _ hξ')

/-- **Matiyasevich–Saidak–Zvengrowski criterion.** RH holds iff, for every `|t| ≥ 8`, `σ ↦ |ζ(σ + it)|` is
strictly decreasing on `σ < 1/2`. -/
theorem riemannHypothesis_iff_strictAntiOn_norm_zeta :
    RiemannHypothesis ↔ ∀ t : ℝ, 8 ≤ |t| →
      StrictAntiOn (fun σ : ℝ => ‖riemannZeta ((σ : ℂ) + t * I)‖) (Set.Iio (1 / 2)) := by
  refine ⟨fun hRH t ht => strictAntiOn_norm_zeta_of_RH hRH ht, fun h => ?_⟩
  exact riemannHypothesis_of_strictAntiOn_strip (fun t ht =>
    (h t ht).mono (fun σ hσ => Set.mem_Iio.mpr hσ.2))

/-- The same criterion with the strip half `0 < σ < 1/2` in place of `σ < 1/2`. -/
theorem riemannHypothesis_iff_strictAntiOn_norm_zeta_strip :
    RiemannHypothesis ↔ ∀ t : ℝ, 8 ≤ |t| →
      StrictAntiOn (fun σ : ℝ => ‖riemannZeta ((σ : ℂ) + t * I)‖) (Set.Ioo 0 (1 / 2)) := by
  refine ⟨fun hRH t ht => (strictAntiOn_norm_zeta_of_RH hRH ht).mono
    (fun σ hσ => Set.mem_Iio.mpr hσ.2), riemannHypothesis_of_strictAntiOn_strip⟩

end Speiser.Horizontal
