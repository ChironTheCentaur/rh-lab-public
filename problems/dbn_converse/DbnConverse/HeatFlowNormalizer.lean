import Mathlib

/-
**Heat-flow rung D4c-3: HB's normalizer `B_t`, `s_B` and its bounds.**

R. Hakimoglu-Brown, arXiv:2610.12803 (not refereed), main.tex:215-228 defines, for `z = x + iy`,
`w = (1 − iz)/2`, `α(s) = 1/(2s) + 1/(s−1) + ½ Log(s/(2π))`, `M₀(s) = s(s−1)/16 · π^{−s/2} √(2π)
exp((s/2 − 1/2) Log(s/2) − s/2)`, `M_t = M₀ e^{tα²/4}`, `B_t(z) = M_t(w)`, `s_B = w + (t/2)α(w)`. Prop.
two-density (main.tex:1083-1097, 1179-1185) uses `B_t'/B_t = −iβ(w)/2`, `(B_t'/B_t)' = −β'(w)/4`,
`β = α + (t/2)αα'`, `−Im(B_t'/B_t) ≥ L/4 − 10⁻⁶`, and bounds on `s_B'`, `s_B''`. This file proves:

* `wOf`, `α`, `α₁ = α'`, `α₂ = α''`, `M0` (`M0_eq_cpow`: HB's form), `Mt`, `Bt`, `sB`, `β`, `β₁`;
* `hasDerivAt_α`, `hasDerivAt_α₁`, `hasDerivAt_M0` (`M₀'/M₀ = α`), `hasDerivAt_Mt` (`M_t'/M_t = β`) on `Re s > 1`;
* `logDeriv_Bt`, `deriv_logDeriv_Bt`, `deriv_sB`: `B_t'/B_t = −(i/2)β(w)`, `(B_t'/B_t)' = −β'(w)/4`,
  `s_B' = −(i/2)(1 + (t/2)α'(w))`, `s_B'' = −(t/8)α''(w)` for `Im z > 1`;
* `re_α_ge`, `re_α_wOf_ge`: `Re α(w) ≥ ½ log(x/(4π)) = L/2` exactly (each of the two rational terms has
  nonnegative real part when `Re w ≥ 1`); `norm_α_le`, `norm_α₁_le`, `norm_α₂_le` (`‖α'‖ ≤ 1/(2R) + 3/(2R²)`,
  `‖α''‖ ≤ 3/R³ + 1/(2R²)` with `R = x/2`: HB's `1/(x−6)` and `2/x² + 24/x³`), `norm_wOf_ge`;
* `normalizer_bounds`: `−Im(B_t'/B_t) ≥ ½Re α(w) − (t/4)‖α(w)‖‖α'(w)‖`, `‖(B_t'/B_t)'‖ = ‖β'(w)‖/4`,
  `‖s_B'‖ ≤ (1 + (t/2)‖α'(w)‖)/2`, `‖s_B''‖ = (t/8)‖α''(w)‖`.

The numeric step to HB's constants (`x ≥ X`, `L/4 > 5.5716`, `10⁻⁶`, `10⁻¹⁰`, `10⁻²⁰`) is D4c-5.
No hypotheses, no `sorry`.
-/

open Complex Filter Topology

noncomputable section

namespace DbnConverse.HeatFlow.Normalizer

/-! ### HB's normalizer (main.tex:215-228) -/

/-- `w = (1 − iz)/2`. -/
def wOf (z : ℂ) : ℂ := (1 - I * z) / 2

/-- `α(s) = 1/(2s) + 1/(s−1) + ½ Log(s/(2π))`. -/
def α (s : ℂ) : ℂ := 1 / (2 * s) + 1 / (s - 1) + 1 / 2 * log (s / (2 * Real.pi))

/-- `α'`. -/
def α₁ (s : ℂ) : ℂ := -1 / (2 * s ^ 2) - 1 / (s - 1) ^ 2 + 1 / (2 * s)

/-- `α''`. -/
def α₂ (s : ℂ) : ℂ := 1 / s ^ 3 + 2 / (s - 1) ^ 3 - 1 / (2 * s ^ 2)

/-- `M₀(s) = s(s−1)/16 · π^{−s/2} √(2π) exp((s/2 − 1/2) Log(s/2) − s/2)`, with `π^{−s/2}` written as
`exp(−(s/2) log π)`. -/
def M0 (s : ℂ) : ℂ :=
  s * (s - 1) / 16 * (Real.sqrt (2 * Real.pi) : ℂ) *
    exp (-(s / 2) * (Real.log Real.pi : ℂ) + (s / 2 - 1 / 2) * log (s / 2) - s / 2)

/-- `M0` is HB's `M₀` with `π^{−s/2}` as a complex power. -/
lemma M0_eq_cpow (s : ℂ) :
    M0 s = s * (s - 1) / 16 * (Real.pi : ℂ) ^ (-s / 2) * (Real.sqrt (2 * Real.pi) : ℂ) *
      exp ((s / 2 - 1 / 2) * log (s / 2) - s / 2) := by
  unfold M0
  rw [cpow_def_of_ne_zero (by exact_mod_cast Real.pi_ne_zero), ← Complex.ofReal_log Real.pi_pos.le,
    show -(s / 2) * (Real.log Real.pi : ℂ) + (s / 2 - 1 / 2) * log (s / 2) - s / 2
      = (Real.log Real.pi : ℂ) * (-s / 2) + ((s / 2 - 1 / 2) * log (s / 2) - s / 2) by ring, exp_add]
  ring

/-- `M_t(s) = M₀(s) e^{tα(s)²/4}`. -/
def Mt (t : ℝ) (s : ℂ) : ℂ := M0 s * exp (t * α s ^ 2 / 4)

/-- `B_t(z) = M_t(w)`. -/
def Bt (t : ℝ) (z : ℂ) : ℂ := Mt t (wOf z)

/-- `s_B = w + (t/2) α(w)`. -/
def sB (t : ℝ) (z : ℂ) : ℂ := wOf z + t / 2 * α (wOf z)

/-- `β = α + (t/2) α α'` and `β' = α' + (t/2)(α'² + α α'')`. -/
def β (t : ℝ) (s : ℂ) : ℂ := α s + t / 2 * α s * α₁ s
def β₁ (t : ℝ) (s : ℂ) : ℂ := α₁ s + t / 2 * (α₁ s ^ 2 + α s * α₂ s)

/-! ### Derivatives on `Re s > 1` -/

lemma slit_of_re_pos {s : ℂ} (h : 0 < s.re) : s ∈ slitPlane := Or.inl h

lemma ne_zero_of_one_lt_re {s : ℂ} (h : 1 < s.re) : s ≠ 0 := by
  intro e; rw [e] at h; simp at h; linarith

lemma sub_one_ne_zero_of_one_lt_re {s : ℂ} (h : 1 < s.re) : s - 1 ≠ 0 := by
  intro e; have : (s - 1).re = 0 := by rw [e]; simp
  simp at this; linarith

lemma log_div_two_pi {s : ℂ} (h : 1 < s.re) :
    log (s / (2 * Real.pi)) = log (s / 2) - (Real.log Real.pi : ℂ) := by
  have hs2 : s / 2 ≠ 0 := div_ne_zero (ne_zero_of_one_lt_re h) two_ne_zero
  have e : s / (2 * Real.pi) = s / 2 * ((1 / Real.pi : ℝ) : ℂ) := by
    push_cast; field_simp
  rw [e, log_mul_ofReal _ (by positivity) _ hs2, one_div, Real.log_inv]
  push_cast; ring

lemma hasDerivAt_α {s : ℂ} (h : 1 < s.re) : HasDerivAt α (α₁ s) s := by
  have h0 := ne_zero_of_one_lt_re h
  have h1 := sub_one_ne_zero_of_one_lt_re h
  have hsl : s / (2 * Real.pi) ∈ slitPlane := by
    apply slit_of_re_pos
    have : (s / (2 * Real.pi : ℂ)).re = s.re / (2 * Real.pi) := by
      rw [show (2 * Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; ring, div_ofReal_re]
    rw [this]; have := Real.pi_pos; positivity
  have d1 := (hasDerivAt_const s (1 : ℂ)).div ((hasDerivAt_id' s).const_mul (2 : ℂ))
    (mul_ne_zero two_ne_zero h0)
  have d2 := (hasDerivAt_const s (1 : ℂ)).div ((hasDerivAt_id' s).sub_const (1 : ℂ)) h1
  have d3 : HasDerivAt (fun s : ℂ => log (s / (2 * Real.pi)))
      ((s / (2 * Real.pi))⁻¹ * (1 / (2 * Real.pi))) s := by
    have := (hasDerivAt_log hsl).comp s ((hasDerivAt_id' s).div_const (2 * (Real.pi : ℂ)))
    exact this
  have := (d1.add d2).add (d3.const_mul (1 / 2 : ℂ))
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  refine this.congr_deriv ?_
  unfold α₁
  field_simp
  ring

lemma hasDerivAt_α₁ {s : ℂ} (h : 1 < s.re) : HasDerivAt α₁ (α₂ s) s := by
  have h0 := ne_zero_of_one_lt_re h
  have h1 := sub_one_ne_zero_of_one_lt_re h
  have d1 := (hasDerivAt_const s (-1 : ℂ)).div (((hasDerivAt_id' s).pow 2).const_mul (2 : ℂ))
    (mul_ne_zero two_ne_zero (pow_ne_zero 2 h0))
  have d2 := (hasDerivAt_const s (1 : ℂ)).div (((hasDerivAt_id' s).sub_const (1 : ℂ)).pow 2) (pow_ne_zero 2 h1)
  have d3 := (hasDerivAt_const s (1 : ℂ)).div ((hasDerivAt_id' s).const_mul (2 : ℂ))
    (mul_ne_zero two_ne_zero h0)
  have := (d1.sub d2).add d3
  refine this.congr_deriv ?_
  unfold α₂
  simp only [Pi.pow_apply]
  field_simp
  ring

/-- `M₀'/M₀ = α`. -/
lemma hasDerivAt_M0 {s : ℂ} (h : 1 < s.re) : HasDerivAt M0 (α s * M0 s) s := by
  have h0 := ne_zero_of_one_lt_re h
  have h1 := sub_one_ne_zero_of_one_lt_re h
  have hsl : s / 2 ∈ slitPlane := slit_of_re_pos (by simp; linarith)
  set c : ℂ := (Real.sqrt (2 * Real.pi) : ℂ)
  set E : ℂ → ℂ := fun s => -(s / 2) * (Real.log Real.pi : ℂ) + (s / 2 - 1 / 2) * log (s / 2) - s / 2
  have dE : HasDerivAt E (-(1 / 2) * (Real.log Real.pi : ℂ) + (1 / 2 * log (s / 2) +
      (s / 2 - 1 / 2) * ((s / 2)⁻¹ * (1 / 2))) - 1 / 2) s := by
    have a := ((hasDerivAt_id' s).div_const (2 : ℂ)).neg.mul_const (Real.log Real.pi : ℂ)
    have b := (((hasDerivAt_id' s).div_const (2 : ℂ)).sub_const (1 / 2 : ℂ)).mul
      ((hasDerivAt_log hsl).comp s ((hasDerivAt_id' s).div_const (2 : ℂ)))
    have c' := (hasDerivAt_id' s).div_const (2 : ℂ)
    convert (a.add b).sub c' using 1
    · funext y; simp [E]
    · simp
  have dP : HasDerivAt (fun s : ℂ => s * (s - 1) / 16 * c) ((1 * (s - 1) + s * 1) / 16 * c) s :=
    (((hasDerivAt_id' s).mul ((hasDerivAt_id' s).sub_const 1)).div_const 16).mul_const c
  have := dP.mul (dE.cexp)
  have e : M0 = fun s => s * (s - 1) / 16 * c * exp (E s) := rfl
  rw [e]
  convert this using 1
  unfold α
  rw [log_div_two_pi h]
  field_simp
  ring

/-- `M_t'/M_t = β`. -/
lemma hasDerivAt_Mt (t : ℝ) {s : ℂ} (h : 1 < s.re) : HasDerivAt (Mt t) (β t s * Mt t s) s := by
  have dexp : HasDerivAt (fun s => exp (t * α s ^ 2 / 4)) (exp (t * α s ^ 2 / 4) * (t * (2 * α s * α₁ s) / 4)) s := by
    have := (((hasDerivAt_α h).pow 2).const_mul (t : ℂ)).div_const 4
    convert this.cexp using 1
    simp
  exact ((hasDerivAt_M0 h).mul dexp).congr_deriv (by simp only [Mt, β]; ring)

lemma hasDerivAt_wOf (z : ℂ) : HasDerivAt wOf (-I / 2) z := by
  have := (((hasDerivAt_id' z).const_mul I).const_sub 1).div_const 2
  convert this using 1 <;> first | (funext y; simp [wOf]) | simp

lemma re_wOf (z : ℂ) : (wOf z).re = (1 + z.im) / 2 := by
  simp [wOf]

lemma im_wOf (z : ℂ) : (wOf z).im = -z.re / 2 := by
  simp [wOf]

lemma Mt_ne_zero (t : ℝ) {s : ℂ} (h : 1 < s.re) : Mt t s ≠ 0 := by
  have h0 := ne_zero_of_one_lt_re h
  have h1 := sub_one_ne_zero_of_one_lt_re h
  have hc : (Real.sqrt (2 * Real.pi) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (by positivity)).ne'
  unfold Mt M0
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (div_ne_zero (mul_ne_zero h0 h1) (by norm_num)) hc)
    (exp_ne_zero _)) (exp_ne_zero _)

/-- **`B_t'/B_t = −(i/2) β(w)`** for `Im z > 1`. -/
lemma logDeriv_Bt (t : ℝ) {z : ℂ} (hz : 1 < z.im) : logDeriv (Bt t) z = -I / 2 * β t (wOf z) := by
  have hw : 1 < (wOf z).re := by rw [re_wOf]; linarith
  have d := (hasDerivAt_Mt t hw).comp z (hasDerivAt_wOf z)
  rw [logDeriv_apply, show Bt t = Mt t ∘ wOf from rfl, d.deriv]
  have := Mt_ne_zero t hw
  simp only [Function.comp_apply]
  field_simp

/-- **`(B_t'/B_t)' = −β'(w)/4`** for `Im z > 1`. -/
lemma deriv_logDeriv_Bt (t : ℝ) {z : ℂ} (hz : 1 < z.im) :
    deriv (logDeriv (Bt t)) z = -β₁ t (wOf z) / 4 := by
  have hU : ∀ᶠ y in 𝓝 z, 1 < y.im := (continuous_im.isOpen_preimage _ isOpen_Ioi).mem_nhds hz
  have e : logDeriv (Bt t) =ᶠ[𝓝 z] fun y => -I / 2 * β t (wOf y) := by
    filter_upwards [hU] with y hy; exact logDeriv_Bt t hy
  rw [e.deriv_eq]
  have hw : 1 < (wOf z).re := by rw [re_wOf]; linarith
  have dβ : HasDerivAt (β t) (β₁ t (wOf z)) (wOf z) := by
    have a := hasDerivAt_α hw
    have b := hasDerivAt_α₁ hw
    exact (a.add ((a.const_mul ((t : ℂ) / 2)).mul b)).congr_deriv (by simp only [β₁]; ring)
  have : HasDerivAt (fun y => -I / 2 * β t (wOf y)) (-I / 2 * (β₁ t (wOf z) * (-I / 2))) z :=
    (dβ.comp z (hasDerivAt_wOf z)).const_mul (-I / 2)
  rw [this.deriv]
  have hI : I ^ 2 = -1 := I_sq
  linear_combination (β₁ t (wOf z) / 4) * hI

/-- `s_B' = −(i/2)(1 + (t/2) α'(w))` and `s_B'' = −(t/8) α''(w)` for `Im z > 1`. -/
lemma deriv_sB (t : ℝ) {z : ℂ} (hz : 1 < z.im) :
    deriv (sB t) z = -I / 2 * (1 + t / 2 * α₁ (wOf z)) ∧
    deriv (deriv (sB t)) z = -(t / 8) * α₂ (wOf z) := by
  have hU : ∀ᶠ y in 𝓝 z, 1 < y.im := (continuous_im.isOpen_preimage _ isOpen_Ioi).mem_nhds hz
  have d1 : ∀ y : ℂ, 1 < y.im → HasDerivAt (sB t) (-I / 2 * (1 + t / 2 * α₁ (wOf y))) y := by
    intro y hy
    have hw : 1 < (wOf y).re := by rw [re_wOf]; linarith
    have h' : HasDerivAt (fun y => wOf y + t / 2 * α (wOf y)) (-I / 2 + t / 2 * (α₁ (wOf y) * (-I / 2))) y :=
      (hasDerivAt_wOf y).add (((hasDerivAt_α hw).comp y (hasDerivAt_wOf y)).const_mul ((t : ℂ) / 2))
    exact h'.congr_deriv (by ring)
  refine ⟨(d1 z hz).deriv, ?_⟩
  have e : deriv (sB t) =ᶠ[𝓝 z] fun y => -I / 2 * (1 + t / 2 * α₁ (wOf y)) := by
    filter_upwards [hU] with y hy; exact (d1 y hy).deriv
  rw [e.deriv_eq]
  have hw : 1 < (wOf z).re := by rw [re_wOf]; linarith
  have : HasDerivAt (fun y => -I / 2 * (1 + t / 2 * α₁ (wOf y)))
      (-I / 2 * (t / 2 * (α₂ (wOf z) * (-I / 2)))) z :=
    ((((hasDerivAt_α₁ hw).comp z (hasDerivAt_wOf z)).const_mul ((t : ℂ) / 2)).const_add 1).const_mul (-I / 2)
  rw [this.deriv]
  have hI : I ^ 2 = -1 := I_sq
  linear_combination ((t : ℂ) * α₂ (wOf z) / 8) * hI

/-! ### Elementary bounds -/

/-- **`Re α(s) ≥ ½ log(‖s‖/(2π))`** for `Re s ≥ 1` (HB: `Re α(w) ≥ L/2`). -/
lemma re_α_ge {s : ℂ} (h : 1 < s.re) : Real.log (‖s‖ / (2 * Real.pi)) / 2 ≤ (α s).re := by
  have h0 := ne_zero_of_one_lt_re h
  have a1 : 0 ≤ (1 / (2 * s)).re := by
    rw [one_div, inv_re]; apply div_nonneg
    · simp; linarith
    · exact normSq_nonneg _
  have a2 : 0 ≤ (1 / (s - 1)).re := by
    rw [one_div, inv_re]; apply div_nonneg
    · simp; linarith
    · exact normSq_nonneg _
  have a3 : (1 / 2 * log (s / (2 * Real.pi))).re = Real.log (‖s‖ / (2 * Real.pi)) / 2 := by
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; ring, re_ofReal_mul, log_re, norm_div]
    rw [show ‖(2 * Real.pi : ℂ)‖ = 2 * Real.pi by
      rw [show (2 * Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; ring, norm_real,
        Real.norm_of_nonneg (by positivity)]]
    ring
  unfold α
  simp only [add_re]
  linarith

/-- `‖α'(s)‖ ≤ 1/(2R) + 3/(2R²)` when `‖s‖, ‖s−1‖ ≥ R > 0`. -/
lemma norm_α₁_le {s : ℂ} {R : ℝ} (hR : 0 < R) (hs : R ≤ ‖s‖) (hs1 : R ≤ ‖s - 1‖) :
    ‖α₁ s‖ ≤ 1 / (2 * R) + 3 / (2 * R ^ 2) := by
  have p0 : 0 < ‖s‖ := hR.trans_le hs
  have p1 : 0 < ‖s - 1‖ := hR.trans_le hs1
  have b1 : ‖-1 / (2 * s ^ 2)‖ ≤ 1 / (2 * R ^ 2) := by
    rw [norm_div, norm_neg, norm_one, norm_mul, norm_pow, Complex.norm_two]
    gcongr
  have b2 : ‖1 / (s - 1) ^ 2‖ ≤ 1 / R ^ 2 := by
    rw [norm_div, norm_one, norm_pow]; gcongr
  have b3 : ‖1 / (2 * s)‖ ≤ 1 / (2 * R) := by
    rw [norm_div, norm_one, norm_mul, Complex.norm_two]; gcongr
  calc ‖α₁ s‖ ≤ ‖-1 / (2 * s ^ 2)‖ + ‖1 / (s - 1) ^ 2‖ + ‖1 / (2 * s)‖ := by
        unfold α₁; exact (norm_add_le _ _).trans (by gcongr; exact norm_sub_le _ _)
    _ ≤ 1 / (2 * R ^ 2) + 1 / R ^ 2 + 1 / (2 * R) := by gcongr
    _ = 1 / (2 * R) + 3 / (2 * R ^ 2) := by field_simp; ring

/-- `‖α''(s)‖ ≤ 3/R³ + 1/(2R²)` when `‖s‖, ‖s−1‖ ≥ R > 0`. -/
lemma norm_α₂_le {s : ℂ} {R : ℝ} (hR : 0 < R) (hs : R ≤ ‖s‖) (hs1 : R ≤ ‖s - 1‖) :
    ‖α₂ s‖ ≤ 3 / R ^ 3 + 1 / (2 * R ^ 2) := by
  have b1 : ‖1 / s ^ 3‖ ≤ 1 / R ^ 3 := by rw [norm_div, norm_one, norm_pow]; gcongr
  have b2 : ‖2 / (s - 1) ^ 3‖ ≤ 2 / R ^ 3 := by
    rw [norm_div, Complex.norm_two, norm_pow]; gcongr
  have b3 : ‖1 / (2 * s ^ 2)‖ ≤ 1 / (2 * R ^ 2) := by
    rw [norm_div, norm_one, norm_mul, norm_pow, Complex.norm_two]; gcongr
  calc ‖α₂ s‖ ≤ ‖1 / s ^ 3‖ + ‖2 / (s - 1) ^ 3‖ + ‖1 / (2 * s ^ 2)‖ := by
        unfold α₂; exact (norm_sub_le _ _).trans (by gcongr; exact norm_add_le _ _)
    _ ≤ 1 / R ^ 3 + 2 / R ^ 3 + 1 / (2 * R ^ 2) := by gcongr
    _ = 3 / R ^ 3 + 1 / (2 * R ^ 2) := by ring

/-- `‖α(s)‖ ≤ 1/(2R) + 1/R + ½(|log(‖s‖/(2π))| + π)` when `‖s‖, ‖s−1‖ ≥ R > 0`. -/
lemma norm_α_le {s : ℂ} {R : ℝ} (hR : 0 < R) (hs : R ≤ ‖s‖) (hs1 : R ≤ ‖s - 1‖) :
    ‖α s‖ ≤ 1 / (2 * R) + 1 / R + (|Real.log (‖s‖ / (2 * Real.pi))| + Real.pi) / 2 := by
  have b1 : ‖1 / (2 * s)‖ ≤ 1 / (2 * R) := by
    rw [norm_div, norm_one, norm_mul, Complex.norm_two]; gcongr
  have b2 : ‖1 / (s - 1)‖ ≤ 1 / R := by rw [norm_div, norm_one]; gcongr
  have b3 : ‖1 / 2 * log (s / (2 * Real.pi))‖ ≤ (|Real.log (‖s‖ / (2 * Real.pi))| + Real.pi) / 2 := by
    have hn : ‖(2 * Real.pi : ℂ)‖ = 2 * Real.pi := by
      rw [show (2 * Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; ring, norm_real,
        Real.norm_of_nonneg (by positivity)]
    rw [norm_mul, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num]
    have := norm_le_abs_re_add_abs_im (log (s / (2 * Real.pi)))
    rw [log_re, norm_div, hn] at this
    have him : |(log (s / (2 * Real.pi))).im| ≤ Real.pi :=
      abs_le.mpr ⟨(neg_pi_lt_log_im _).le, log_im_le_pi _⟩
    linarith
  calc ‖α s‖ ≤ ‖1 / (2 * s)‖ + ‖1 / (s - 1)‖ + ‖1 / 2 * log (s / (2 * Real.pi))‖ := by
        unfold α; exact (norm_add_le _ _).trans (by gcongr; exact norm_add_le _ _)
    _ ≤ _ := by gcongr

/-- **Normalizer interface at `z₀`** (`Im z₀ > 1`): HB's `−Im(B_t'/B_t) = ½ Re β(w)`, so
`−Im(B_t'/B_t) ≥ ½ Re α(w) − (t/4)‖α(w)‖‖α'(w)‖`, `‖(B_t'/B_t)'‖ = ‖β'(w)‖/4`,
`‖s_B'‖ ≤ (1 + (t/2)‖α'(w)‖)/2`, `‖s_B''‖ = (t/8)‖α''(w)‖` (`t ≥ 0`). -/
theorem normalizer_bounds {t : ℝ} (ht : 0 ≤ t) {z : ℂ} (hz : 1 < z.im) :
    (α (wOf z)).re / 2 - t / 4 * (‖α (wOf z)‖ * ‖α₁ (wOf z)‖) ≤ -(logDeriv (Bt t) z).im ∧
    ‖deriv (logDeriv (Bt t)) z‖ = ‖β₁ t (wOf z)‖ / 4 ∧
    ‖deriv (sB t) z‖ ≤ (1 + t / 2 * ‖α₁ (wOf z)‖) / 2 ∧
    ‖deriv (deriv (sB t)) z‖ = t / 8 * ‖α₂ (wOf z)‖ := by
  obtain ⟨e1, e2⟩ := deriv_sB t hz
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [logDeriv_Bt t hz]
    have : (-I / 2 * β t (wOf z)).im = -(β t (wOf z)).re / 2 := by simp [div_eq_mul_inv]; ring
    rw [this]
    have hb : (t / 2 * α (wOf z) * α₁ (wOf z) : ℂ).re ≥ -(t / 2 * (‖α (wOf z)‖ * ‖α₁ (wOf z)‖)) := by
      have := (abs_le.mp (abs_re_le_norm (t / 2 * α (wOf z) * α₁ (wOf z) : ℂ))).1
      rw [norm_mul, norm_mul, show ‖((t : ℂ) / 2)‖ = t / 2 by
        rw [norm_div, norm_real, Complex.norm_two, Real.norm_of_nonneg ht]] at this
      linarith
    unfold β; simp only [add_re] at hb ⊢
    linarith
  · rw [deriv_logDeriv_Bt t hz, norm_div, norm_neg, show ‖(4 : ℂ)‖ = 4 by norm_num]
  · rw [e1, norm_mul, show ‖-I / 2‖ = 1 / 2 by simp]
    have : ‖1 + (t : ℂ) / 2 * α₁ (wOf z)‖ ≤ 1 + t / 2 * ‖α₁ (wOf z)‖ := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_one, norm_mul, show ‖((t : ℂ) / 2)‖ = t / 2 by
        rw [norm_div, norm_real, Complex.norm_two, Real.norm_of_nonneg ht]]
    linarith
  · rw [e2, norm_mul, norm_neg, show ‖((t : ℂ) / 8)‖ = t / 8 by
      rw [norm_div, norm_real, Real.norm_of_nonneg ht]; norm_num]

/-- `‖w‖, ‖w − 1‖ ≥ |x|/2` for `w = wOf (x + iy)`. -/
lemma norm_wOf_ge (z : ℂ) : |z.re| / 2 ≤ ‖wOf z‖ ∧ |z.re| / 2 ≤ ‖wOf z - 1‖ := by
  have e1 : |(wOf z).im| = |z.re| / 2 := by rw [im_wOf, abs_div, abs_neg, abs_two]
  have e2 : |(wOf z - 1).im| = |z.re| / 2 := by rw [sub_im, one_im, sub_zero, e1]
  exact ⟨e1 ▸ abs_im_le_norm _, e2 ▸ abs_im_le_norm _⟩

/-- **HB `Re α(w) ≥ L/2`, `L = log(x/(4π))`** for `z = x + iy`, `x > 0`, `y > 1`. -/
theorem re_α_wOf_ge {z : ℂ} (hz : 1 < z.im) (hx : 0 < z.re) :
    Real.log (z.re / (4 * Real.pi)) / 2 ≤ (α (wOf z)).re := by
  have hw : 1 < (wOf z).re := by rw [re_wOf]; linarith
  refine le_trans ?_ (re_α_ge hw)
  have h1 := (norm_wOf_ge z).1
  rw [abs_of_pos hx] at h1
  have hpi := Real.pi_pos
  have : z.re / (4 * Real.pi) ≤ ‖wOf z‖ / (2 * Real.pi) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
  have := Real.log_le_log (by positivity) this
  linarith

end DbnConverse.HeatFlow.Normalizer
