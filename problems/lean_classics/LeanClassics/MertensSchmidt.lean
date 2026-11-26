import LeanClassics.MertensOmegaPM
import LeanClassics.PsiSchmidt

/-!
# `M(x) = Ω±(√x)`

`mertens_omega_pm_sqrt`: for some `c > 0`, `M(n) > c √n` for infinitely many `n` and
`M(n) < −c √n` for infinitely many `n`. `mertens_omega_pm_sqrt_of_simple_zero` gives every `c ≥ 0`
with `c |ρ| |ζ'(ρ)| < 1`, `ρ` any simple zero of ζ on the critical line (they exist by
`Hardy.riemannZeta_simple_zeros_on_critical_line_infinite`).

Proof, as in `PsiSchmidt`. Suppose `b(n) = c √n + ε M(n) ≥ 0` for `n ≥ N₀` (`MertensOmegaPM` with
`θ = 1/2`). On `Re s > 1/2`, ζ has no zeros, `h(s) g(s) = s − 1` (`h = riemannZeta₁`), and
  `ε⁻¹ L(b, s + 1) = Q(s) + (s − 1)/(s h(s)) + ε⁻¹ c ζ(s + 1/2)`, `Q(s) = −E(s)/s − L(P, s + 1)`.
At a simple zero `ρ`, `ζ(s) = (s − ρ)v(s)` with `v(ρ) = ζ'(ρ) ≠ 0`, so
`(s − ρ)ε⁻¹ L(b, s + 1) → 1/(ρ ζ'(ρ))`; at `1/2` it tends to `ε⁻¹ c`. Comparing on the lines
`σ + iγ` and `σ` as `σ → 1/2` gives `|ε| ≤ |c| |ρ| |ζ'(ρ)|` (`abs_le_of_bound`).
-/

open Complex Filter Topology LSeries
open scoped ArithmeticFunction.Moebius

noncomputable section

namespace LeanClassics.MertensSchmidt

open LeanClassics.MertensOmegaPM (b B P g g_eq g_differentiableAt abscissa_B_le_one_add
  P_differentiable)
open LeanClassics.MertensSign (E E_differentiableOn LSeries_a_mul)
open LeanClassics.PsiSchmidt (tendsto_zeta_term_zero tendsto_zeta_term_half tendsto_path)

variable (c : ℝ) (N₀ : ℕ) (ε : ℝ)

lemma riemannZeta₁_ne_zero (hε : ε ≠ 0) (hb : ∀ n, 0 ≤ b (1 / 2) c N₀ ε n) {s : ℂ}
    (hs : 1 / 2 < s.re) : riemannZeta₁ s ≠ 0 := by
  rcases eq_or_ne s 1 with rfl | hs1
  · simp
  rw [ZetaContinuation.riemannZeta₁_eq hs1]
  exact mul_ne_zero (sub_ne_zero.mpr hs1)
    (MertensOmegaPM.riemannZeta_ne_zero (1 / 2) c N₀ ε hε (by norm_num) (by norm_num) hb hs hs1)

/-- On `Re s > 1/2`, `h(s) g(s) = s − 1`. -/
lemma hg_eq (hε : ε ≠ 0) (hb : ∀ n, 0 ≤ b (1 / 2) c N₀ ε n) {s : ℂ} (hs : 1 / 2 < s.re) :
    riemannZeta₁ s * g (1 / 2) c N₀ ε s = s - 1 := by
  have habs := abscissa_B_le_one_add (1 / 2) c N₀ ε hε (by norm_num) (by norm_num) hb
  set U : Set ℂ := {z | (1 / 2 : ℝ) < z.re} with hU
  have hUo : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hUc : Convex ℝ U := convex_halfSpace_re_gt _
  set Ψ : ℂ → ℂ := fun z => riemannZeta₁ z * g (1 / 2) c N₀ ε z - (z - 1) with hΨ
  have hΨd : DifferentiableOn ℂ Ψ U := fun z hz =>
    ((differentiable_riemannZeta₁ z).mul (g_differentiableAt (1 / 2) c N₀ ε (by norm_num) habs hz)
      |>.sub (differentiableAt_id.sub_const 1)).differentiableWithinAt
  have hΨ0 : Ψ =ᶠ[nhds 2] 0 := by
    have : {z : ℂ | 1 < z.re} ∈ nhds (2 : ℂ) :=
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by simp)
    filter_upwards [this] with z hz
    simp only [hΨ, Pi.zero_apply, g_eq (1 / 2) c N₀ ε hε (by norm_num) hz]
    linear_combination LSeries_a_mul hz
  have hEq := (hΨd.analyticOnNhd hUo).eqOn_zero_of_preconnected_of_eventuallyEq_zero
    hUc.isPreconnected (show (2:ℂ) ∈ U by simp [hU]; norm_num) hΨ0
  have := hEq (show s ∈ U from hs)
  simp only [hΨ, Pi.zero_apply] at this
  linear_combination this

/-- `K(z₀, s) = (s − z₀) ε⁻¹ L(B, s + 1)`. -/
def Kf (z₀ s : ℂ) : ℂ := (s - z₀) * ((ε : ℂ)⁻¹ * LSeries (B (1 / 2) c N₀ ε) (s + 1))

/-- `Q(s) = −E(s)/s − L(P, s + 1)`. -/
def Qf (s : ℂ) : ℂ := -E s / s - LSeries (P (1 / 2) c N₀ ε) (s + 1)

lemma Kf_eq (hε : ε ≠ 0) (hb : ∀ n, 0 ≤ b (1 / 2) c N₀ ε n) (z₀ : ℂ) {s : ℂ}
    (hs : 1 / 2 < s.re) :
    Kf c N₀ ε z₀ s = (s - z₀) * Qf c N₀ ε s + (s - z₀) * ((s - 1) / riemannZeta₁ s) / s +
      (ε : ℂ)⁻¹ * c * ((s - z₀) * riemannZeta (s + 1 - ((1 / 2 : ℝ) : ℂ))) := by
  have hh := riemannZeta₁_ne_zero c N₀ ε hε hb hs
  have hs0 : s ≠ 0 := by rintro rfl; simp at hs; linarith
  have hg : g (1 / 2) c N₀ ε s = (s - 1) / riemannZeta₁ s := by
    field_simp; linear_combination hg_eq c N₀ ε hε hb hs
  rw [Kf, Qf, ← hg, g]
  field_simp
  ring

lemma Qf_continuousAt {z₀ : ℂ} (h0 : 0 < z₀.re) : ContinuousAt (Qf c N₀ ε) z₀ := by
  have hz0 : z₀ ≠ 0 := by rintro rfl; simp at h0
  have hE : ContinuousAt E z₀ :=
    (E_differentiableOn.differentiableAt
      ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds h0)).continuousAt
  have hP : ContinuousAt (fun s => LSeries (P (1 / 2) c N₀ ε) (s + 1)) z₀ :=
    ((P_differentiable (1 / 2) c N₀ ε).continuous.comp
      (continuous_id.add continuous_const)).continuousAt
  exact (hE.neg.div continuousAt_id hz0).sub hP

lemma Kf_tendsto (hε : ε ≠ 0) (hb : ∀ n, 0 ≤ b (1 / 2) c N₀ ε n) {z₀ : ℂ}
    (hz₀ : z₀.re = 1 / 2) {A L₀ : ℂ}
    (hA : Tendsto (fun s => (s - z₀) * ((s - 1) / riemannZeta₁ s) / s)
      (𝓝[{s | 1 / 2 < s.re}] z₀) (𝓝 A))
    (hL : Tendsto (fun s => (s - z₀) * riemannZeta (s + 1 - ((1 / 2 : ℝ) : ℂ)))
      (𝓝[{s | 1 / 2 < s.re}] z₀) (𝓝 L₀)) :
    Tendsto (Kf c N₀ ε z₀) (𝓝[{s | 1 / 2 < s.re}] z₀) (𝓝 (0 + A + (ε : ℂ)⁻¹ * c * L₀)) := by
  have h1 : Tendsto (fun s => (s - z₀) * Qf c N₀ ε s) (𝓝[{s | 1 / 2 < s.re}] z₀) (𝓝 0) := by
    have hc : ContinuousAt (fun s => (s - z₀) * Qf c N₀ ε s) z₀ :=
      (continuousAt_id.sub (continuousAt_const (y := z₀))).mul
        (Qf_continuousAt c N₀ ε (by rw [hz₀]; norm_num))
    have := hc.tendsto
    simp only [sub_self, zero_mul] at this
    exact this.mono_left nhdsWithin_le_nhds
  refine ((h1.add hA).add (hL.const_mul ((ε : ℂ)⁻¹ * c))).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  rw [Kf_eq c N₀ ε hε hb z₀ hs]

lemma tendsto_A_half :
    Tendsto (fun s => (s - 1 / 2) * ((s - 1) / riemannZeta₁ s) / s)
      (𝓝[{s | 1 / 2 < s.re}] (1 / 2 : ℂ)) (𝓝 0) := by
  have hhalf : riemannZeta₁ (1 / 2 : ℂ) ≠ 0 := by
    have := PsiSign.riemannZeta₁_ne_zero_of_real (x := 1 / 2) (by norm_num) (by norm_num)
    simpa using this
  have hc : ContinuousAt (fun s => (s - 1 / 2) * ((s - 1) / riemannZeta₁ s) / s) (1 / 2 : ℂ) :=
    (((continuousAt_id.sub continuousAt_const).mul ((continuousAt_id.sub continuousAt_const).div
      differentiable_riemannZeta₁.continuous.continuousAt hhalf)).div continuousAt_id
        (by norm_num))
  have := hc.tendsto
  simp only [sub_self, zero_mul, zero_div] at this
  exact this.mono_left nhdsWithin_le_nhds

lemma tendsto_A_zero {ρ : ℂ} (hρre : ρ.re = 1 / 2) {v : ℂ → ℂ} (hva : AnalyticAt ℂ v ρ)
    (hv0 : v ρ ≠ 0) (hζv : ∀ᶠ z in 𝓝 ρ, riemannZeta z = (z - ρ) ^ 1 • v z) :
    Tendsto (fun s => (s - ρ) * ((s - 1) / riemannZeta₁ s) / s)
      (𝓝[{s | 1 / 2 < s.re}] ρ) (𝓝 (1 / (ρ * v ρ))) := by
  have hρ0 : ρ ≠ 0 := by rintro rfl; simp at hρre
  have hρ1 : ρ ≠ 1 := by rintro rfl; norm_num at hρre
  have hc : ContinuousAt (fun s => 1 / (s * v s)) ρ :=
    continuousAt_const.div (continuousAt_id.mul hva.continuousAt) (mul_ne_zero hρ0 hv0)
  refine (hc.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
  have hW : 𝓝[{s : ℂ | 1 / 2 < s.re}] ρ ≤ 𝓝[≠] ρ :=
    nhdsWithin_mono _ fun s hs hsz => by
      simp only [Set.mem_singleton_iff] at hsz
      simp only [Set.mem_ofPred_eq, hsz, hρre, lt_self_iff_false] at hs
  filter_upwards [hW self_mem_nhdsWithin, nhdsWithin_le_nhds (hζv.and
    ((eventually_ne_nhds hρ1).and ((eventually_ne_nhds hρ0).and
      (hva.continuousAt.eventually_ne hv0))))] with s hsρ hs
  obtain ⟨h1, hs1, hs0, hvs⟩ := hs
  have hsρ' : s - ρ ≠ 0 := sub_ne_zero.mpr hsρ
  have hs1' : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
  rw [ZetaContinuation.riemannZeta₁_eq hs1, h1, pow_one, smul_eq_mul]
  field_simp

/-- `|L(B, x + it)| ≤ L(B, x)` for `x > 3/2`: the coefficients are nonnegative. -/
lemma norm_LSeries_B_le (hε : ε ≠ 0) (hb : ∀ n, 0 ≤ b (1 / 2) c N₀ ε n) {x : ℝ}
    (hx : 3 / 2 < x) (t : ℝ) :
    ‖LSeries (B (1 / 2) c N₀ ε) ((x : ℂ) + t * I)‖ ≤ ‖LSeries (B (1 / 2) c N₀ ε) x‖ := by
  have habs := abscissa_B_le_one_add (1 / 2) c N₀ ε hε (by norm_num) (by norm_num) hb
  have hS : LSeriesSummable (fun k => ((b (1 / 2) c N₀ ε k : ℝ) : ℂ)) (x : ℂ) :=
    LSeriesSummable_of_abscissaOfAbsConv_lt_re (habs.trans_lt (by
      simp only [ofReal_re]; exact_mod_cast (show (1 : ℝ) + 1 / 2 < x by linarith)))
  have hr := LandauNonneg.summable_of_LSeriesSummable hS
  have hnorm : ∀ n, ‖term (B (1 / 2) c N₀ ε) ((x : ℂ) + t * I) n‖ =
      if n = 0 then 0 else b (1 / 2) c N₀ ε n * (n : ℝ) ^ (-x) := by
    intro n
    rw [norm_term_eq]
    split_ifs with hn
    · rfl
    · simp only [B, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hb n), add_re, ofReal_re,
        mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self, add_zero]
      rw [Real.rpow_neg (Nat.cast_nonneg n), div_eq_mul_inv]
  have hL := LandauNonneg.LSeries_ofReal (b (1 / 2) c N₀ ε) x
  have hB : B (1 / 2) c N₀ ε = fun k => ((b (1 / 2) c N₀ ε k : ℝ) : ℂ) := rfl
  rw [← hB] at hL
  rw [hL, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (tsum_nonneg fun n => by
    split_ifs
    · exact le_rfl
    · exact mul_nonneg (hb n) (Real.rpow_nonneg (Nat.cast_nonneg n) _))]
  rw [LSeries]
  refine (norm_tsum_le_tsum_norm (hr.congr fun n => (hnorm n).symm)).trans (le_of_eq ?_)
  exact tsum_congr hnorm

lemma norm_Kf_path {z₀ : ℂ} (hz : z₀.re = 1 / 2) (σ : ℝ) :
    ‖Kf c N₀ ε z₀ ((σ : ℂ) + z₀.im * I)‖ =
      |σ - 1 / 2| * ‖(ε : ℂ)⁻¹‖ * ‖LSeries (B (1 / 2) c N₀ ε) (((σ + 1 : ℝ) : ℂ) + z₀.im * I)‖ := by
  have e1 : (σ : ℂ) + z₀.im * I - z₀ = ((σ - 1 / 2 : ℝ) : ℂ) := by
    apply Complex.ext <;> simp [hz]
  have e2 : (σ : ℂ) + z₀.im * I + 1 = ((σ + 1 : ℝ) : ℂ) + z₀.im * I := by push_cast; ring
  rw [Kf, norm_mul, norm_mul, e1, e2, Complex.norm_real, Real.norm_eq_abs]
  ring

/-- At a simple zero `ρ`, `ζ(z) = (z − ρ) v(z)` near `ρ` with `v` analytic and
`v(ρ) = ζ'(ρ) ≠ 0`. -/
lemma simple_zero_factor {ρ : ℂ} (hρ1 : ρ ≠ 1) (hord : analyticOrderAt riemannZeta ρ = 1) :
    ∃ v : ℂ → ℂ, AnalyticAt ℂ v ρ ∧ v ρ ≠ 0 ∧ v ρ = deriv riemannZeta ρ ∧
      ∀ᶠ z in 𝓝 ρ, riemannZeta z = (z - ρ) ^ 1 • v z := by
  have hdiff : DifferentiableOn ℂ riemannZeta {1}ᶜ := fun z hz =>
    (differentiableAt_riemannZeta hz).differentiableWithinAt
  have han : AnalyticAt ℂ riemannZeta ρ :=
    hdiff.analyticAt (isOpen_compl_singleton.mem_nhds hρ1)
  obtain ⟨v, hva, hv0, hζv⟩ := (han.analyticOrderAt_eq_natCast (n := 1)).mp (by
    rw [hord]; rfl)
  refine ⟨v, hva, hv0, ?_, hζv⟩
  have hd : HasDerivAt (fun z => (z - ρ) * v z) (1 * v ρ + (ρ - ρ) * deriv v ρ) ρ :=
    ((hasDerivAt_id ρ).sub_const ρ).mul hva.differentiableAt.hasDerivAt
  rw [sub_self, zero_mul, add_zero, one_mul] at hd
  refine (hd.congr_of_eventuallyEq ?_).deriv.symm
  filter_upwards [hζv] with z hz
  rw [hz, pow_one, smul_eq_mul]

/-- **The constant**: if `c √n + ε M(n) ≥ 0` for all `n ≥ N₀`, then `|ε| ≤ |c| |ρ| |ζ'(ρ)|` for
every simple zero `ρ` of ζ on the critical line. -/
theorem abs_le_of_bound (hε : ε ≠ 0) (hb : ∀ n, 0 ≤ b (1 / 2) c N₀ ε n) {ρ : ℂ}
    (hord : analyticOrderAt riemannZeta ρ = 1) (hρre : ρ.re = 1 / 2) :
    |ε| ≤ |c| * ‖ρ‖ * ‖deriv riemannZeta ρ‖ := by
  have hρ1 : ρ ≠ 1 := by rintro rfl; norm_num at hρre
  have hρ0 : ρ ≠ 0 := by rintro rfl; simp at hρre
  obtain ⟨v, hva, hv0, hvd, hζv⟩ := simple_zero_factor hρ1 hord
  have hρ : riemannZeta ρ = 0 := by
    rw [hζv.self_of_nhds, sub_self, pow_one, zero_smul]
  have hhalf : riemannZeta₁ (1 / 2 : ℂ) ≠ 0 := by
    have := PsiSign.riemannZeta₁_ne_zero_of_real (x := 1 / 2) (by norm_num) (by norm_num)
    simpa using this
  have hρh : ρ ≠ 1 / 2 := by
    rintro rfl
    apply hhalf
    rw [ZetaContinuation.riemannZeta₁_eq (by norm_num), hρ, mul_zero]
  have T1 := (Kf_tendsto c N₀ ε hε hb hρre (tendsto_A_zero hρre hva hv0 hζv)
    (tendsto_zeta_term_zero hρh)).comp (tendsto_path hρre)
  have hre : (1 / 2 : ℂ).re = 1 / 2 := by norm_num
  have T2 := (Kf_tendsto c N₀ ε hε hb hre tendsto_A_half tendsto_zeta_term_half).comp
    (tendsto_path hre)
  have hle := le_of_tendsto_of_tendsto T1.norm T2.norm (by
    filter_upwards [self_mem_nhdsWithin] with σ hσ
    have hσ' : (1 : ℝ) / 2 < σ := hσ
    simp only [Function.comp]
    rw [norm_Kf_path c N₀ ε hρre, norm_Kf_path c N₀ ε hre]
    have him : (1 / 2 : ℂ).im = 0 := by norm_num
    rw [him, ofReal_zero, zero_mul, add_zero]
    gcongr
    exact norm_LSeries_B_le c N₀ ε hε hb (by linarith) _)
  have hε' : (0 : ℝ) < |ε| := abs_pos.mpr hε
  have hX : (0 : ℝ) < ‖ρ‖ * ‖v ρ‖ := mul_pos (norm_pos_iff.mpr hρ0) (norm_pos_iff.mpr hv0)
  simp only [mul_zero, add_zero, zero_add, mul_one, norm_div, norm_one, norm_mul, norm_inv,
    Complex.norm_real, Real.norm_eq_abs] at hle
  rw [← hvd, mul_assoc]
  rw [div_le_iff₀ hX, inv_mul_eq_div, div_mul_eq_mul_div, le_div_iff₀ hε', one_mul] at hle
  exact hle

/-! ### The theorems -/

/-- A simple zero `ρ` on the critical line rules out `c √n + ε M(n) ≥ 0` for all `n ≥ N₀` when
`|c| |ρ| |ζ'(ρ)| < |ε|`. -/
theorem not_eventually_bound {ρ : ℂ} (hord : analyticOrderAt riemannZeta ρ = 1)
    (hρre : ρ.re = 1 / 2) {c : ℝ} {N₀ : ℕ} {ε : ℝ} (hε : ε ≠ 0)
    (hc : |c| * ‖ρ‖ * ‖deriv riemannZeta ρ‖ < |ε|)
    (h : ∀ n, N₀ ≤ n → 0 ≤ c * (n : ℝ) ^ (1 / 2 : ℝ) + ε * ∑ k ∈ Finset.Icc 1 n, (μ k : ℝ)) :
    False := by
  have hb : ∀ n, 0 ≤ b (1 / 2) c N₀ ε n := by
    intro n
    simp only [b]
    split_ifs with hn
    · exact le_rfl
    · exact h n (not_lt.mp hn)
  exact absurd (abs_le_of_bound c N₀ ε hε hb hord hρre) (not_le.mpr hc)

/-- **`M(x) = Ω±(√x)` with an explicit constant**: if `ρ` is a simple zero of ζ on the critical
line and `0 ≤ c` with `c |ρ| |ζ'(ρ)| < 1`, then `M(n) > c √n` for infinitely many `n` and
`M(n) < −c √n` for infinitely many `n`. -/
theorem mertens_omega_pm_sqrt_of_simple_zero {ρ : ℂ} (hord : analyticOrderAt riemannZeta ρ = 1)
    (hρre : ρ.re = 1 / 2) {c : ℝ} (hc0 : 0 ≤ c) (hc : c * ‖ρ‖ * ‖deriv riemannZeta ρ‖ < 1) :
    (∃ᶠ n : ℕ in atTop, c * (n : ℝ) ^ (1 / 2 : ℝ) < ∑ k ∈ Finset.Icc 1 n, (μ k : ℝ)) ∧
      (∃ᶠ n : ℕ in atTop, ∑ k ∈ Finset.Icc 1 n, (μ k : ℝ) < -(c * (n : ℝ) ^ (1 / 2 : ℝ))) := by
  have hc' : |c| * ‖ρ‖ * ‖deriv riemannZeta ρ‖ < 1 := by rwa [abs_of_nonneg hc0]
  constructor
  · rw [Nat.frequently_atTop_iff_infinite]
    intro hfin
    obtain ⟨N₀, hN₀⟩ := hfin.bddAbove
    refine not_eventually_bound hord hρre (c := c) (N₀ := N₀ + 1) (ε := -1) (by norm_num)
      (by simpa using hc') fun n hn => ?_
    have : ¬ c * (n : ℝ) ^ (1 / 2 : ℝ) < ∑ k ∈ Finset.Icc 1 n, (μ k : ℝ) := fun hlt => by
      have := hN₀ (show n ∈ {n : ℕ | c * (n : ℝ) ^ (1 / 2 : ℝ) <
        ∑ k ∈ Finset.Icc 1 n, (μ k : ℝ)} from hlt)
      omega
    linarith [not_lt.mp this]
  · rw [Nat.frequently_atTop_iff_infinite]
    intro hfin
    obtain ⟨N₀, hN₀⟩ := hfin.bddAbove
    refine not_eventually_bound hord hρre (c := c) (N₀ := N₀ + 1) (ε := 1) one_ne_zero
      (by simpa using hc') fun n hn => ?_
    have : ¬ ∑ k ∈ Finset.Icc 1 n, (μ k : ℝ) < -(c * (n : ℝ) ^ (1 / 2 : ℝ)) := fun hlt => by
      have := hN₀ (show n ∈ {n : ℕ | ∑ k ∈ Finset.Icc 1 n, (μ k : ℝ) <
        -(c * (n : ℝ) ^ (1 / 2 : ℝ))} from hlt)
      omega
    linarith [not_lt.mp this]

/-- **`M(x) = Ω±(√x)`**: for some `c > 0`, `M(n) > c √n` for infinitely many `n` and
`M(n) < −c √n` for infinitely many `n`. -/
theorem mertens_omega_pm_sqrt : ∃ c : ℝ, 0 < c ∧
    (∃ᶠ n : ℕ in atTop, c * (n : ℝ) ^ (1 / 2 : ℝ) < ∑ k ∈ Finset.Icc 1 n, (μ k : ℝ)) ∧
      (∃ᶠ n : ℕ in atTop, ∑ k ∈ Finset.Icc 1 n, (μ k : ℝ) < -(c * (n : ℝ) ^ (1 / 2 : ℝ))) := by
  obtain ⟨ρ, -, hρre, hord⟩ := riemannZeta_simple_zeros_on_critical_line_infinite.nonempty
  set X := ‖ρ‖ * ‖deriv riemannZeta ρ‖ with hX
  have hX0 : 0 ≤ X := by positivity
  refine ⟨1 / (2 * (X + 1)), by positivity,
    mertens_omega_pm_sqrt_of_simple_zero hord hρre (by positivity) ?_⟩
  rw [mul_assoc, ← hX, div_mul_eq_mul_div, one_mul, div_lt_one (by positivity)]
  linarith

end LeanClassics.MertensSchmidt
