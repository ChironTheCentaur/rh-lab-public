import LeanClassics.LogZetaSigmaRH
import LeanClassics.SBMGenBase

/-!
# The `σ`-dependent bound for `log ζ` under `Θ ≤ b`

**Theorem.** If `ζ` has no zeros with `Re s > b` (`SBMGen.ZeroFreeRight b`), `0 < b < σ < 1`, then
`|log |ζ(σ + iT)|| ≤ C (log T)^{(1 − σ)/(1 − b)} / log log T` and
`|ζ′/ζ(σ + iT)| ≤ C (log T)^{(1 − σ)/(1 − b)}` for `T ≥ T₀`. At `b = 1/2` (RH) the exponent is
`2 − 2σ`, the shape of `LogZetaSigmaRH`.

Proof. `LogZetaSigmaRH` with `1/2` replaced by `b`. Hadamard's real part
`P(s) = ∑_ρ m_ρ (σ − Re ρ)/|s − ρ|²` holds with no hypothesis (`hasSum_P_gen`); every strip zero has
`Re ρ ≤ b`, so `1/|s − ρ|² ≤ (σ − Re ρ)/((σ − b)|s − ρ|²)` and the zero sum of the differenced
explicit formula is at most `4 y^{b − σ}/(σ − b) · P(s)`, absorbed once `8 y^{b − σ} ≤ σ − b`.
Then `y = (log T)^{1/(1 − b)}`, which balances `x^{1 − σ}` against `y^{b − σ} log T`.
-/

open Complex Set MeasureTheory Filter Topology
open scoped Interval

noncomputable section

namespace LeanClassics.LogZetaSigmaB

open LeanClassics.SBound LeanClassics.ZeroSum LeanClassics.LogZetaRH LeanClassics.LogZetaInvRH
  LeanClassics.LogZetaSigmaRH
open LeanClassics.SBMGen (ZeroFreeRight zeta_ne_zero)

lemma re_le {b : ℝ} (hH : ZeroFreeRight b) (ρ : StripZero) : ρ.1.re ≤ b := hH ρ.1 ρ.2.1

/-- **Hadamard's real part, with no hypothesis on the zeros**:
`Re(ζ′/ζ(s) + 1/s + 1/(s − 1) + Γℝ′/Γℝ(s)) = ∑_ρ m_ρ (Re s − Re ρ)/|s − ρ|²`. -/
theorem hasSum_P_gen {s : ℂ} (h0 : s ≠ 0) (hs1 : s ≠ 1) (hζ : riemannZeta s ≠ 0) :
    HasSum (fun ρ : StripZero => ‖mult ρ‖ * ((s.re - ρ.1.re) / ‖s - ρ.1‖ ^ 2))
      (logDeriv riemannZeta s + 1 / s + 1 / (s - 1) + logDeriv Gammaℝ s).re := by
  have h := Complex.reCLM.hasSum (hasSum_logDeriv_riemannZeta h0 hs1 hζ)
  have h3 := h.sub hasSum_re_inv_zeros
  have hv : (logDeriv riemannZeta s + 1 / s + 1 / (s - 1) + logDeriv Gammaℝ s).re
      = Complex.reCLM (logDeriv riemannZeta s + 1 / s + 1 / (s - 1) + logDeriv Gammaℝ s
        + ((1 + Real.eulerMascheroniConstant / 2 - Real.log (4 * Real.pi) / 2 : ℝ) : ℂ))
        - (1 + Real.eulerMascheroniConstant / 2 - Real.log (4 * Real.pi) / 2) := by
    simp only [Complex.reCLM_apply, Complex.add_re, Complex.ofReal_re]; ring
  have hf : (fun ρ : StripZero => ‖mult ρ‖ * ((s.re - ρ.1.re) / ‖s - ρ.1‖ ^ 2))
      = fun ρ : StripZero => Complex.reCLM (((analyticOrderAt riemannZeta ρ.1).toNat : ℂ)
          * (1 / (s - ρ.1) + 1 / ρ.1))
        - ((analyticOrderAt riemannZeta ρ.1).toNat : ℝ) * (1 / ρ.1).re := by
    funext ρ
    have e : (((analyticOrderAt riemannZeta ρ.1).toNat : ℂ)) =
        (((analyticOrderAt riemannZeta ρ.1).toNat : ℝ) : ℂ) := by simp
    rw [Complex.reCLM_apply, e, Complex.re_ofReal_mul, norm_mult, Complex.add_re, mul_add,
      add_sub_cancel_right]
    congr 1
    rw [one_div, Complex.inv_re, Complex.normSq_eq_norm_sq, Complex.sub_re]
  rw [hf, hv]; exact h3

lemma P_nonneg_b {b : ℝ} (hH : ZeroFreeRight b) {s : ℂ} (hs : b < s.re) (h0 : s ≠ 0)
    (hs1 : s ≠ 1) :
    0 ≤ (logDeriv riemannZeta s + 1 / s + 1 / (s - 1) + logDeriv Gammaℝ s).re :=
  (hasSum_P_gen h0 hs1 (zeta_ne_zero hH hs)).nonneg fun ρ => by
    have : 0 ≤ s.re - ρ.1.re := by linarith [re_le hH ρ]
    positivity

lemma norm_zero_term_le_b {b : ℝ} (hH : ZeroFreeRight b) {s : ℂ} (hs : b < s.re) {x y : ℝ}
    (hy : 1 ≤ y) (hxy : y ≤ x) (ρ : StripZero) :
    ‖mult ρ * ((kk x (s - ρ.1) - kk x (s + 2 - ρ.1)) - (kk y (s - ρ.1) - kk y (s + 2 - ρ.1)))‖
      ≤ 4 * y ^ (b - s.re) / (s.re - b) * (‖mult ρ‖ * ((s.re - ρ.1.re) / ‖s - ρ.1‖ ^ 2)) := by
  have hβ := re_le hH ρ
  have hd : 0 < s.re - b := by linarith
  have hre : (s - ρ.1).re = s.re - ρ.1.re := by simp
  have hre2 : (s + 2 - ρ.1).re = s.re - ρ.1.re + 2 := by simp; ring
  have hne : s - ρ.1 ≠ 0 := fun h0 => by
    have := congrArg Complex.re h0; simp at this; linarith
  have hpos : 0 < ‖s - ρ.1‖ := norm_pos_iff.mpr hne
  have hle : ‖s - ρ.1‖ ≤ ‖s + 2 - ρ.1‖ := by
    have := norm_le_norm_add_two (w := s - ρ.1) (by rw [hre]; linarith)
    rwa [show s - ρ.1 + 2 = s + 2 - ρ.1 by ring] at this
  have h1 := norm_kk_sub_le hy hxy (a := s - ρ.1) (by rw [hre]; linarith)
  have h2 := norm_kk_sub_le hy hxy (a := s + 2 - ρ.1) (by rw [hre2]; linarith)
  rw [hre] at h1; rw [hre2] at h2
  have hp1 : y ^ (-(s.re - ρ.1.re)) ≤ y ^ (b - s.re) :=
    Real.rpow_le_rpow_of_exponent_le hy (by linarith)
  have hp2 : y ^ (-(s.re - ρ.1.re + 2)) ≤ y ^ (b - s.re) :=
    Real.rpow_le_rpow_of_exponent_le hy (by linarith)
  have h1' : 2 * y ^ (-(s.re - ρ.1.re)) / ‖s - ρ.1‖ ^ 2 ≤ 2 * y ^ (b - s.re) / ‖s - ρ.1‖ ^ 2 := by
    gcongr
  have h2' : 2 * y ^ (-(s.re - ρ.1.re + 2)) / ‖s + 2 - ρ.1‖ ^ 2
      ≤ 2 * y ^ (b - s.re) / ‖s - ρ.1‖ ^ 2 := by
    calc _ ≤ 2 * y ^ (b - s.re) / ‖s + 2 - ρ.1‖ ^ 2 := by gcongr
      _ ≤ _ := by gcongr
  have e : (kk x (s - ρ.1) - kk x (s + 2 - ρ.1)) - (kk y (s - ρ.1) - kk y (s + 2 - ρ.1))
      = (kk x (s - ρ.1) - kk y (s - ρ.1)) - (kk x (s + 2 - ρ.1) - kk y (s + 2 - ρ.1)) := by ring
  have hk : ‖(kk x (s - ρ.1) - kk x (s + 2 - ρ.1)) - (kk y (s - ρ.1) - kk y (s + 2 - ρ.1))‖
      ≤ 4 * y ^ (b - s.re) / ‖s - ρ.1‖ ^ 2 := by
    rw [e]
    have e4 : 4 * y ^ (b - s.re) / ‖s - ρ.1‖ ^ 2
        = 2 * y ^ (b - s.re) / ‖s - ρ.1‖ ^ 2 + 2 * y ^ (b - s.re) / ‖s - ρ.1‖ ^ 2 := by ring
    rw [e4]
    exact (norm_sub_le _ _).trans (add_le_add (h1.trans h1') (h2.trans h2'))
  have hY : 0 ≤ y ^ (b - s.re) := Real.rpow_nonneg (by linarith) _
  have hk' : 4 * y ^ (b - s.re) / ‖s - ρ.1‖ ^ 2
      ≤ 4 * y ^ (b - s.re) / (s.re - b) * ((s.re - ρ.1.re) / ‖s - ρ.1‖ ^ 2) := by
    have e1 : 4 * y ^ (b - s.re) / ‖s - ρ.1‖ ^ 2
        = 4 * y ^ (b - s.re) / (s.re - b) * ((s.re - b) / ‖s - ρ.1‖ ^ 2) := by
      field_simp
    rw [e1]
    gcongr
  rw [norm_mul, mul_left_comm]
  exact mul_le_mul_of_nonneg_left (hk.trans hk') (norm_nonneg _)

lemma norm_zero_sum_le_b {b : ℝ} (hH : ZeroFreeRight b) {s : ℂ} (hs : b < s.re) (h0 : s ≠ 0)
    (hs1 : s ≠ 1) {x y : ℝ} (hy : 1 ≤ y) (hxy : y ≤ x) :
    ‖∑' ρ : StripZero, mult ρ *
        ((kk x (s - ρ.1) - kk x (s + 2 - ρ.1)) - (kk y (s - ρ.1) - kk y (s + 2 - ρ.1)))‖
      ≤ 4 * y ^ (b - s.re) / (s.re - b)
        * (logDeriv riemannZeta s + 1 / s + 1 / (s - 1) + logDeriv Gammaℝ s).re :=
  tsum_of_norm_bounded ((hasSum_P_gen h0 hs1 (zeta_ne_zero hH hs)).mul_left _)
    (norm_zero_term_le_b hH hs hy hxy)

/-- **Pointwise `ζ′/ζ` under `Θ ≤ b`**: for `0 ≤ b < σ ≤ 4`, `y > 1`, `e y ≤ T` and
`8 y^{b − σ} ≤ σ − b`,
`|ζ′/ζ(σ + iT)| ≤ 2(M + 6 + 2 ∑_{n ≤ e y} Λ(n) n^{−σ}) + 8 y^{b−σ}/(σ − b) (log(T + 3) + 6)`. -/
theorem norm_logDeriv_le_b {b : ℝ} (hH : ZeroFreeRight b) (hb : 0 ≤ b) {M : ℝ}
    (hM : ∀ z : ℂ, 2 ≤ z.re → ‖logDeriv riemannZeta z‖ ≤ M) {y T σ : ℝ} (hy : 1 < y)
    (hxT : Real.exp 1 * y ≤ T) (hσ : b < σ) (hσ4 : σ ≤ 4)
    (hq : 8 * y ^ (b - σ) ≤ σ - b) :
    ‖logDeriv riemannZeta (pt T σ)‖
      ≤ 2 * (M + 6 + 2 * g (Real.exp 1 * y) σ)
        + 8 * y ^ (b - σ) / (σ - b) * (Real.log (T + 3) + 6) := by
  have hyx := one_lt_exp_mul hy
  have hT : 2 ≤ T := by have := Real.add_one_le_exp (1 : ℝ); nlinarith
  set s := pt T σ with hsdef
  have hsre : s.re = σ := by simp [hsdef]
  have hsim : |s.im| = T := by simp [hsdef, abs_of_pos (show 0 < T by linarith)]
  have hT0 : T ≠ 0 := by linarith
  have hs1 : s ≠ 1 := pt_ne_one hT0 σ
  have hs0 : s ≠ 0 := pt_ne_zero hT0 σ
  have hs : b < s.re := by rw [hsre]; exact hσ
  have hζ := zeta_ne_zero hH hs
  have hH' := hasSum_diff (by linarith : 0 < s.re) hs1 hζ hy
  have hZs := norm_zero_sum_le_b hH hs hs0 hs1 hy.le hyx
  rw [hH'.tsum_eq, hsre] at hZs
  have hid : logDeriv riemannZeta s = logDeriv riemannZeta (s + 2)
      + (Ax (Real.exp 1 * y) s - Ax y s) - Rr s
      - (Ax (Real.exp 1 * y) s - Ax y s - Rr s + Dd s) := by unfold Dd; ring
  have hTa : 2 ≤ |s.im| := by rw [hsim]; exact hT
  have n1 := norm_one_div_le (w := s) hTa
  have n2 := norm_one_div_le (w := s - 1) (by simpa using hTa)
  have hΓ := norm_logDeriv_Gammaℝ_le (s := s) (by linarith) (by rw [hsre]; exact hσ4) hTa
  rw [hsim] at hΓ
  have hP := P_le s
  have hP0 := P_nonneg_b hH hs hs0 hs1
  have hR := norm_Rr_le hTa
  have hM2 := hM (s + 2) (by rw [Complex.add_re, hsre]; norm_num; linarith)
  have hA := norm_Ax_sub_le hy hxT (s := s) (by linarith) hsim
  rw [hsre] at hA
  have key : ‖logDeriv riemannZeta s‖ ≤ ‖logDeriv riemannZeta (s + 2)‖
      + ‖Ax (Real.exp 1 * y) s - Ax y s‖ + ‖Rr s‖
      + ‖Ax (Real.exp 1 * y) s - Ax y s - Rr s + Dd s‖ := by
    conv_lhs => rw [hid]
    have := norm_sub_le (logDeriv riemannZeta (s + 2) + (Ax (Real.exp 1 * y) s - Ax y s) - Rr s)
      (Ax (Real.exp 1 * y) s - Ax y s - Rr s + Dd s)
    have := norm_sub_le (logDeriv riemannZeta (s + 2) + (Ax (Real.exp 1 * y) s - Ax y s)) (Rr s)
    have := norm_add_le (logDeriv riemannZeta (s + 2)) (Ax (Real.exp 1 * y) s - Ax y s)
    linarith
  set q := 4 * y ^ (b - σ) / (σ - b) with hqdef
  have hd : 0 < σ - b := by linarith
  have hq0 : 0 ≤ q := by positivity
  have hq' : q ≤ 1 / 2 := by rw [hqdef, div_le_iff₀ hd]; linarith
  set Z := ‖logDeriv riemannZeta s‖ with hZ
  set E := Real.log (T + 3) + 6 with hE
  have hPZ : (logDeriv riemannZeta s + 1 / s + 1 / (s - 1) + logDeriv Gammaℝ s).re ≤ Z + E := by
    rw [hE]; linarith
  have h1 := mul_le_mul_of_nonneg_left hPZ hq0
  have hZ0 : 0 ≤ Z := norm_nonneg _
  have h2 : q * Z ≤ Z / 2 := by nlinarith
  have e8 : 8 * y ^ (b - σ) / (σ - b) = 2 * q := by rw [hqdef]; ring
  rw [e8]
  nlinarith

/-- **Explicit `σ`-uniform form under `Θ ≤ b`.** -/
theorem abs_log_norm_le_b {b : ℝ} (hH : ZeroFreeRight b) (hb : 0 ≤ b) {M : ℝ}
    (hM : ∀ z : ℂ, 2 ≤ z.re → ‖logDeriv riemannZeta z‖ ≤ M) {y T σ : ℝ} (hy : 1 < y)
    (hxT : Real.exp 1 * y ≤ T) (hσ : b < σ) (hq : 8 * y ^ (b - σ) ≤ σ - b) :
    |Real.log ‖riemannZeta (pt T σ)‖|
      ≤ 2 + 4 * (M + 6) + 4 * h (Real.exp 1 * y) σ
        + 8 * (Real.log (T + 3) + 6) / (σ - b) * (y ^ (b - σ) / Real.log y) := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 2 (by norm_num))
  have hT : 2 ≤ T := by have := Real.add_one_le_exp (1 : ℝ); nlinarith
  have hT0 : T ≠ 0 := by linarith
  have hy0 : 0 < y := by linarith
  have hly : 0 < Real.log y := Real.log_pos hy
  have hd : 0 < σ - b := by linarith
  have hE0 : 0 ≤ Real.log (T + 3) + 6 := by
    have := Real.log_nonneg (show (1 : ℝ) ≤ T + 3 by linarith); linarith
  have hK : 0 ≤ 8 * (Real.log (T + 3) + 6) / (σ - b) := by positivity
  have hR0 : 0 ≤ 4 * (M + 6) + 4 * h (Real.exp 1 * y) σ
      + 8 * (Real.log (T + 3) + 6) / (σ - b) * (y ^ (b - σ) / Real.log y) := by
    have := h_nonneg (Real.exp 1 * y) σ
    have : 0 ≤ y ^ (b - σ) / Real.log y := by positivity
    positivity
  rcases le_or_gt 2 σ with h2 | h2
  · have := abs_log_norm_le_two (s := pt T σ) (by simpa using h2)
    linarith
  have hζ : ∀ u ∈ Icc σ 2, riemannZeta (pt T u) ≠ 0 := fun u hu =>
    zeta_ne_zero hH (by simp; linarith [hu.1])
  have hc : ContinuousOn (fun u : ℝ => logDeriv riemannZeta (pt T u)) (Icc σ 2) := by
    have := continuousOn_logDeriv_line (T := T) (S := Icc σ 2) (c := 0)
      (fun u hu => by rw [add_zero]; exact hζ u hu)
      (fun u _ => by rw [add_zero]; exact pt_ne_one hT0 u)
    simpa using this
  have hcr : ContinuousOn (fun u : ℝ => (logDeriv riemannZeta (pt T u)).re) (Icc σ 2) :=
    Complex.continuous_re.comp_continuousOn hc
  have hftc : Real.log ‖riemannZeta (pt T 2)‖ - Real.log ‖riemannZeta (pt T σ)‖
      = (∫ u in σ..2, logDeriv riemannZeta (pt T u)).re := by
    have hd : ∀ u ∈ uIcc σ 2, HasDerivAt (fun u : ℝ => Real.log ‖riemannZeta (pt T u)‖)
        (logDeriv riemannZeta (pt T u)).re u := fun u hu => by
      rw [Set.uIcc_of_le h2.le] at hu
      exact hasDerivAt_log_norm hT0 (hζ u hu)
    rw [← Complex.reCLM_apply, ← ContinuousLinearMap.intervalIntegral_comp_comm _
      ((hc.mono (by rw [Set.uIcc_of_le h2.le])).intervalIntegrable)]
    exact (intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((hcr.mono (by rw [Set.uIcc_of_le h2.le])).intervalIntegrable)).symm
  have hGc : Continuous fun u : ℝ => 2 * (M + 6) + 4 * g (Real.exp 1 * y) u
      + 8 * (Real.log (T + 3) + 6) / (σ - b) * y ^ (b - u) :=
    (continuous_const.add (continuous_const.mul (continuous_g _))).add
      (continuous_const.mul (continuous_rpow_sub hy0 _))
  have hbound : ∀ᵐ u ∂volume, u ∈ Ioc σ 2 → ‖logDeriv riemannZeta (pt T u)‖
      ≤ 2 * (M + 6) + 4 * g (Real.exp 1 * y) u
        + 8 * (Real.log (T + 3) + 6) / (σ - b) * y ^ (b - u) := by
    refine Eventually.of_forall fun u hu => ?_
    have hu1 : b < u := by linarith [hu.1]
    have hpow : y ^ (b - u) ≤ y ^ (b - σ) :=
      Real.rpow_le_rpow_of_exponent_le hy.le (by linarith [hu.1])
    have hp := norm_logDeriv_le_b hH hb hM hy hxT hu1 (by linarith [hu.2]) (by linarith [hu.1])
    have hy' : 0 ≤ y ^ (b - u) := Real.rpow_nonneg hy0.le _
    have hk : 8 * y ^ (b - u) / (u - b) * (Real.log (T + 3) + 6)
        ≤ 8 * (Real.log (T + 3) + 6) / (σ - b) * y ^ (b - u) := by
      calc 8 * y ^ (b - u) / (u - b) * (Real.log (T + 3) + 6)
          ≤ 8 * y ^ (b - u) / (σ - b) * (Real.log (T + 3) + 6) := by
            gcongr; linarith [hu.1]
        _ = _ := by ring
    linarith
  have hI := intervalIntegral.norm_integral_le_of_norm_le h2.le hbound
    (hGc.intervalIntegrable _ _)
  have i1 : IntervalIntegrable (fun _ : ℝ => 2 * (M + 6)) volume σ 2 := intervalIntegrable_const
  have i2 : IntervalIntegrable (fun u => 4 * g (Real.exp 1 * y) u) volume σ 2 :=
    ((continuous_g _).const_mul _).intervalIntegrable _ _
  have i3 : IntervalIntegrable
      (fun u => 8 * (Real.log (T + 3) + 6) / (σ - b) * y ^ (b - u)) volume σ 2 :=
    ((continuous_rpow_sub hy0 _).const_mul _).intervalIntegrable _ _
  rw [intervalIntegral.integral_add (i1.add i2) i3, intervalIntegral.integral_add i1 i2,
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, smul_eq_mul] at hI
  have hg := integral_g_le (Real.exp 1 * y) σ
  have hy2 := integral_rpow_sub_le hy b σ 2
  have h3 : (2 - σ) * (2 * (M + 6)) ≤ 4 * (M + 6) := by nlinarith
  have h4 := mul_le_mul_of_nonneg_left hy2 hK
  have hre := Complex.abs_re_le_norm (∫ u in σ..2, logDeriv riemannZeta (pt T u))
  have h2b := abs_log_norm_le_two (s := pt T 2) (by simp)
  rw [← hftc] at hre
  have := abs_sub_abs_le_abs_sub (Real.log ‖riemannZeta (pt T σ)‖)
    (Real.log ‖riemannZeta (pt T 2)‖)
  rw [abs_sub_comm] at this
  linarith

/-! ### `y = (log T)^{1/(1 − b)}` -/

lemma eventually_facts_b {b σ : ℝ} (hb : 0 < b) (hbσ : b < σ) (hσ1 : σ < 1) :
    ∀ᶠ T : ℝ in atTop, Real.exp 1 * Real.log T ^ (1 / (1 - b)) ≤ T ∧
      8 * Real.log T ^ (-((σ - b) / (1 - b))) ≤ σ - b ∧
      Real.log (Real.log T) ≤ Real.log T ^ ((1 - σ) / (1 - b) - (1 - σ)) ∧
      Real.exp 1 ≤ Real.log (Real.log T) ∧ 16 ≤ Real.log T := by
  have hL := Real.tendsto_log_atTop
  have h1b : 0 < 1 - b := by linarith
  have e1 : ∀ᶠ T : ℝ in atTop, Real.exp 1 * Real.log T ^ (1 / (1 - b)) ≤ T := by
    have hb' := (isLittleO_log_rpow_rpow_atTop (1 / (1 - b)) one_pos).bound
      (inv_pos.mpr (Real.exp_pos 1))
    filter_upwards [hb', eventually_ge_atTop 1] with T hT hT1
    have hL0 : 0 ≤ Real.log T := Real.log_nonneg hT1
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hL0 _), Real.rpow_one,
      Real.norm_of_nonneg (by linarith)] at hT
    have := Real.exp_pos 1
    calc _ ≤ Real.exp 1 * ((Real.exp 1)⁻¹ * T) := by gcongr
      _ = T := by field_simp
  have e2 : ∀ᶠ T : ℝ in atTop, 8 * Real.log T ^ (-((σ - b) / (1 - b))) ≤ σ - b := by
    have ht := (tendsto_rpow_neg_atTop (show 0 < (σ - b) / (1 - b) by
      apply div_pos <;> linarith)).comp hL
    filter_upwards [ht.eventually_lt_const (show (0 : ℝ) < (σ - b) / 8 by linarith)] with T hT
    simp only [Function.comp] at hT
    linarith
  have e3 : ∀ᶠ T : ℝ in atTop,
      Real.log (Real.log T) ≤ Real.log T ^ ((1 - σ) / (1 - b) - (1 - σ)) := by
    have hr : 0 < (1 - σ) / (1 - b) - (1 - σ) := by
      have : (1 - σ) / (1 - b) - (1 - σ) = (1 - σ) * b / (1 - b) := by field_simp; ring
      rw [this]; apply div_pos (mul_pos (by linarith) hb) h1b
    have hb' := (isLittleO_log_rpow_atTop hr).bound one_pos
    filter_upwards [hL.eventually (hb'.and (eventually_ge_atTop 0))] with T hT
    obtain ⟨hT, hT0⟩ := hT
    rw [one_mul, Real.norm_of_nonneg (Real.rpow_nonneg hT0 _), Real.norm_eq_abs] at hT
    exact (le_abs_self _).trans hT
  have e4 : ∀ᶠ T : ℝ in atTop, Real.exp 1 ≤ Real.log (Real.log T) :=
    hL.eventually (hL.eventually_ge_atTop (Real.exp 1))
  filter_upwards [e1, e2, e3, e4, hL.eventually_ge_atTop 16] with T h1 h2 h3 h4 h5
    using ⟨h1, h2, h3, h4, h5⟩

set_option maxHeartbeats 800000 in
/-- **The `σ`-dependent bound under `Θ ≤ b`**: if `ζ` has no zeros with `Re s > b`, `0 < b < σ < 1`,
then `|log |ζ(σ + iT)|| ≤ C (log T)^{(1 − σ)/(1 − b)} / log log T` for `T ≥ T₀`. -/
theorem abs_log_norm_zeta_le_b {b : ℝ} (hH : ZeroFreeRight b) (hb : 0 < b) {σ : ℝ}
    (hbσ : b < σ) (hσ1 : σ < 1) : ∃ C T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T →
      |Real.log ‖riemannZeta (σ + T * I)‖|
        ≤ C * (Real.log T ^ ((1 - σ) / (1 - b)) / Real.log (Real.log T)) := by
  obtain ⟨M, hM0, hM⟩ := exists_logDeriv_bound_two
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.mp (eventually_facts_b hb hbσ hσ1)
  have hd : 0 < σ - b := by linarith
  have he : 0 < 1 - σ := by linarith
  have h1b : 0 < 1 - b := by linarith
  have hc0 : 0 < Real.log 4 + 4 := by
    have := Real.log_nonneg (show (1 : ℝ) ≤ 4 by norm_num); linarith
  set c := Real.log 4 + 4 with hc
  refine ⟨2 + 4 * (M + 6) + 8 * c / (1 - σ) + 4 * (c * Real.exp 1 / (1 - σ))
    + 16 * (1 - b) / (σ - b), T₀, fun T hT => ?_⟩
  obtain ⟨h1, h2, h3, h4, h5⟩ := hT₀ T hT
  set L := Real.log T with hLdef
  set lam := Real.log L with hlam
  have hL0 : 0 < L := by linarith
  have hlam0 : 0 < lam := by linarith [Real.exp_pos 1]
  have hy : 1 < L ^ (1 / (1 - b)) := Real.one_lt_rpow (by linarith) (by positivity)
  have hyR : (L ^ (1 / (1 - b))) ^ (b - σ) = L ^ (-((σ - b) / (1 - b))) := by
    rw [← Real.rpow_mul hL0.le]; congr 1; field_simp; ring
  have hq : 8 * (L ^ (1 / (1 - b))) ^ (b - σ) ≤ σ - b := by rw [hyR]; exact h2
  have hmain := abs_log_norm_le_b hH hb.le hM hy h1 hbσ hq
  have e : pt T σ = (σ : ℂ) + T * I := rfl
  have hlogy : Real.log (L ^ (1 / (1 - b))) = lam / (1 - b) := by
    rw [Real.log_rpow hL0]; ring
  rw [e, hyR, hlogy] at hmain
  set P := L ^ (1 - σ) with hP
  set Q := L ^ ((1 - σ) / (1 - b)) with hQ
  set R := L ^ (-((σ - b) / (1 - b))) with hR
  set D := L ^ ((1 - σ) / (1 - b) - (1 - σ)) with hD
  have hQPD : Q = P * D := by rw [hQ, hP, hD, ← Real.rpow_add hL0]; congr 1; ring
  have hLR : L * R = Q := by
    rw [hQ, hR, show (1 - σ) / (1 - b) = 1 + -((σ - b) / (1 - b)) by field_simp; ring,
      Real.rpow_add hL0, Real.rpow_one]
  have hP1 : 1 ≤ P := Real.one_le_rpow (by linarith) he.le
  have hD0 : 0 ≤ D := Real.rpow_nonneg hL0.le _
  have hR0 : 0 ≤ R := Real.rpow_nonneg hL0.le _
  have hPF : P ≤ Q / lam := by
    rw [le_div_iff₀ hlam0, hQPD]; exact mul_le_mul_of_nonneg_left h3 (by linarith)
  have hF1 : 1 ≤ Q / lam := by
    rw [le_div_iff₀ hlam0, hQPD, one_mul]
    exact h3.trans (le_mul_of_one_le_left hD0 hP1)
  have hhl := h_le (Real.exp 1 * L ^ (1 / (1 - b))) (show 1 < L by linarith) σ
  have hgL := g_le (show 1 ≤ L by linarith) (by linarith) hσ1
  have hx1 : 1 ≤ Real.exp 1 * L ^ (1 / (1 - b)) := by
    nlinarith [Real.add_one_le_exp (1 : ℝ)]
  have hgx := g_le hx1 (by linarith) hσ1
  have hxpow : (Real.exp 1 * L ^ (1 / (1 - b))) ^ (1 - σ) ≤ Real.exp 1 * Q := by
    rw [Real.mul_rpow (Real.exp_pos 1).le (by positivity), ← Real.rpow_mul hL0.le,
      show 1 / (1 - b) * (1 - σ) = (1 - σ) / (1 - b) by ring]
    have : Real.exp 1 ^ (1 - σ) ≤ Real.exp 1 := by
      calc Real.exp 1 ^ (1 - σ) ≤ Real.exp 1 ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith [Real.add_one_le_exp (1 : ℝ)])
              (by linarith)
        _ = Real.exp 1 := Real.rpow_one _
    exact mul_le_mul_of_nonneg_right this (Real.rpow_nonneg hL0.le _)
  have t2 : 4 * (2 * g L σ) ≤ 8 * c / (1 - σ) * (Q / lam) := by
    have : c * L ^ (1 - σ) / (1 - σ) ≤ c * (Q / lam) / (1 - σ) := by
      rw [← hP]; gcongr
    have e8 : 8 * c / (1 - σ) * (Q / lam) = 8 * (c * (Q / lam) / (1 - σ)) := by ring
    linarith
  have t3 : 4 * (g (Real.exp 1 * L ^ (1 / (1 - b))) σ / lam)
      ≤ 4 * (c * Real.exp 1 / (1 - σ)) * (Q / lam) := by
    have : g (Real.exp 1 * L ^ (1 / (1 - b))) σ ≤ c * Real.exp 1 / (1 - σ) * Q := by
      calc _ ≤ c * (Real.exp 1 * L ^ (1 / (1 - b))) ^ (1 - σ) / (1 - σ) := hgx
        _ ≤ c * (Real.exp 1 * Q) / (1 - σ) := by gcongr
        _ = _ := by ring
    have := div_le_div_of_nonneg_right this hlam0.le
    have e4 : 4 * (c * Real.exp 1 / (1 - σ)) * (Q / lam)
        = 4 * (c * Real.exp 1 / (1 - σ) * Q / lam) := by ring
    linarith
  have t4 : 8 * (Real.log (T + 3) + 6) / (σ - b) * (R / (lam / (1 - b)))
      ≤ 16 * (1 - b) / (σ - b) * (Q / lam) := by
    have hE := log_add_three_le (by nlinarith [Real.exp_pos 1, Real.rpow_nonneg hL0.le (1 / (1 - b))]) h5
    rw [← hLdef] at hE
    calc 8 * (Real.log (T + 3) + 6) / (σ - b) * (R / (lam / (1 - b)))
        ≤ 8 * (2 * L) / (σ - b) * (R / (lam / (1 - b))) := by gcongr
      _ = 16 * (1 - b) / (σ - b) * (L * R / lam) := by field_simp; ring
      _ = _ := by rw [hLR]
  have t1 : 2 + 4 * (M + 6) ≤ (2 + 4 * (M + 6)) * (Q / lam) :=
    le_mul_of_one_le_right (by linarith) hF1
  have hfin : (2 + 4 * (M + 6) + 8 * c / (1 - σ) + 4 * (c * Real.exp 1 / (1 - σ))
      + 16 * (1 - b) / (σ - b)) * (Q / lam) = (2 + 4 * (M + 6)) * (Q / lam)
        + 8 * c / (1 - σ) * (Q / lam) + 4 * (c * Real.exp 1 / (1 - σ)) * (Q / lam)
        + 16 * (1 - b) / (σ - b) * (Q / lam) := by ring
  rw [hfin]
  linarith

theorem log_norm_zeta_isBigO_b {b : ℝ} (hH : ZeroFreeRight b) (hb : 0 < b) {σ : ℝ}
    (hbσ : b < σ) (hσ1 : σ < 1) :
    (fun T : ℝ => Real.log ‖riemannZeta (σ + T * I)‖) =O[atTop]
      fun T => Real.log T ^ ((1 - σ) / (1 - b)) / Real.log (Real.log T) := by
  obtain ⟨C, T₀, h⟩ := abs_log_norm_zeta_le_b hH hb hbσ hσ1
  refine Asymptotics.IsBigO.of_bound (max C 0) ?_
  filter_upwards [eventually_ge_atTop T₀, eventually_ge_atTop (Real.exp 1)] with T hT he
  have hL : 1 ≤ Real.log T := by
    rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos _) he
  have hq : 0 ≤ Real.log T ^ ((1 - σ) / (1 - b)) / Real.log (Real.log T) :=
    div_nonneg (Real.rpow_nonneg (by linarith) _) (Real.log_nonneg hL)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hq]
  exact (h T hT).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hq)

theorem log_norm_inv_zeta_isBigO_b {b : ℝ} (hH : ZeroFreeRight b) (hb : 0 < b) {σ : ℝ}
    (hbσ : b < σ) (hσ1 : σ < 1) :
    (fun T : ℝ => Real.log ‖(riemannZeta (σ + T * I))⁻¹‖) =O[atTop]
      fun T => Real.log T ^ ((1 - σ) / (1 - b)) / Real.log (Real.log T) := by
  refine (log_norm_zeta_isBigO_b hH hb hbσ hσ1).neg_left.congr_left fun T => ?_
  rw [norm_inv, Real.log_inv]

/-- **`ζ′/ζ` under `Θ ≤ b`**: `|ζ′/ζ(σ + iT)| ≤ C (log T)^{(1 − σ)/(1 − b)}` for `T ≥ T₀`. -/
theorem norm_logDeriv_zeta_le_b {b : ℝ} (hH : ZeroFreeRight b) (hb : 0 < b) {σ : ℝ}
    (hbσ : b < σ) (hσ1 : σ < 1) : ∃ C T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T →
      ‖logDeriv riemannZeta (σ + T * I)‖ ≤ C * Real.log T ^ ((1 - σ) / (1 - b)) := by
  obtain ⟨M, hM0, hM⟩ := exists_logDeriv_bound_two
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.mp (eventually_facts_b hb hbσ hσ1)
  have hd : 0 < σ - b := by linarith
  have he : 0 < 1 - σ := by linarith
  have h1b : 0 < 1 - b := by linarith
  have hc0 : 0 < Real.log 4 + 4 := by
    have := Real.log_nonneg (show (1 : ℝ) ≤ 4 by norm_num); linarith
  set c := Real.log 4 + 4 with hc
  refine ⟨2 * (M + 6) + 4 * (c * Real.exp 1 / (1 - σ)) + 16 / (σ - b), T₀, fun T hT => ?_⟩
  obtain ⟨h1, h2, h3, h4, h5⟩ := hT₀ T hT
  set L := Real.log T with hLdef
  have hL0 : 0 < L := by linarith
  have hy : 1 < L ^ (1 / (1 - b)) := Real.one_lt_rpow (by linarith) (by positivity)
  have hyR : (L ^ (1 / (1 - b))) ^ (b - σ) = L ^ (-((σ - b) / (1 - b))) := by
    rw [← Real.rpow_mul hL0.le]; congr 1; field_simp; ring
  have hq : 8 * (L ^ (1 / (1 - b))) ^ (b - σ) ≤ σ - b := by rw [hyR]; exact h2
  have hp := norm_logDeriv_le_b hH hb.le hM hy h1 hbσ (by linarith) hq
  have e : pt T σ = (σ : ℂ) + T * I := rfl
  rw [e, hyR] at hp
  set Q := L ^ ((1 - σ) / (1 - b)) with hQ
  set R := L ^ (-((σ - b) / (1 - b))) with hR
  have hLR : L * R = Q := by
    rw [hQ, hR, show (1 - σ) / (1 - b) = 1 + -((σ - b) / (1 - b)) by field_simp; ring,
      Real.rpow_add hL0, Real.rpow_one]
  have hQ1 : 1 ≤ Q := Real.one_le_rpow (by linarith) (div_nonneg he.le h1b.le)
  have hR0 : 0 ≤ R := Real.rpow_nonneg hL0.le _
  have hx1 : 1 ≤ Real.exp 1 * L ^ (1 / (1 - b)) := by
    nlinarith [Real.add_one_le_exp (1 : ℝ)]
  have hgx := g_le hx1 (by linarith) hσ1
  have hxpow : (Real.exp 1 * L ^ (1 / (1 - b))) ^ (1 - σ) ≤ Real.exp 1 * Q := by
    rw [Real.mul_rpow (Real.exp_pos 1).le (by positivity), ← Real.rpow_mul hL0.le,
      show 1 / (1 - b) * (1 - σ) = (1 - σ) / (1 - b) by ring]
    have : Real.exp 1 ^ (1 - σ) ≤ Real.exp 1 := by
      calc Real.exp 1 ^ (1 - σ) ≤ Real.exp 1 ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith [Real.add_one_le_exp (1 : ℝ)])
              (by linarith)
        _ = Real.exp 1 := Real.rpow_one _
    exact mul_le_mul_of_nonneg_right this (Real.rpow_nonneg hL0.le _)
  have t2 : g (Real.exp 1 * L ^ (1 / (1 - b))) σ ≤ c * Real.exp 1 / (1 - σ) * Q := by
    calc _ ≤ c * (Real.exp 1 * L ^ (1 / (1 - b))) ^ (1 - σ) / (1 - σ) := hgx
      _ ≤ c * (Real.exp 1 * Q) / (1 - σ) := by gcongr
      _ = _ := by ring
  have t4 : 8 * R / (σ - b) * (Real.log (T + 3) + 6) ≤ 16 / (σ - b) * Q := by
    have hE := log_add_three_le (by nlinarith [Real.exp_pos 1, Real.rpow_nonneg hL0.le (1 / (1 - b))]) h5
    rw [← hLdef] at hE
    calc 8 * R / (σ - b) * (Real.log (T + 3) + 6) ≤ 8 * R / (σ - b) * (2 * L) := by gcongr
      _ = 16 / (σ - b) * (L * R) := by ring
      _ = _ := by rw [hLR]
  have t1 : 2 * (M + 6) ≤ 2 * (M + 6) * Q := le_mul_of_one_le_right (by linarith) hQ1
  have hfin : (2 * (M + 6) + 4 * (c * Real.exp 1 / (1 - σ)) + 16 / (σ - b)) * Q
      = 2 * (M + 6) * Q + 4 * (c * Real.exp 1 / (1 - σ) * Q) + 16 / (σ - b) * Q := by ring
  rw [hfin]
  linarith

theorem logDeriv_zeta_isBigO_b {b : ℝ} (hH : ZeroFreeRight b) (hb : 0 < b) {σ : ℝ}
    (hbσ : b < σ) (hσ1 : σ < 1) :
    (fun T : ℝ => logDeriv riemannZeta (σ + T * I)) =O[atTop]
      fun T => Real.log T ^ ((1 - σ) / (1 - b)) := by
  obtain ⟨C, T₀, h⟩ := norm_logDeriv_zeta_le_b hH hb hbσ hσ1
  refine Asymptotics.IsBigO.of_bound (max C 0) ?_
  filter_upwards [eventually_ge_atTop T₀, eventually_ge_atTop 1] with T hT h1
  have hq : 0 ≤ Real.log T ^ ((1 - σ) / (1 - b)) := Real.rpow_nonneg (Real.log_nonneg h1) _
  rw [Real.norm_eq_abs, abs_of_nonneg hq]
  exact (h T hT).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hq)

end LeanClassics.LogZetaSigmaB
