import LeanClassics.PsiOmegaPM

/-!
# E. Schmidt's theorem: `ψ(x) − x = Ω±(√x)`

`psi_sub_omega_pm_sqrt`: for some `c > 0`, `ψ(n) − n > c √n` for infinitely many `n` and
`ψ(n) − n < −c √n` for infinitely many `n`. `psi_sub_omega_pm_sqrt_of_zero` gives every
`c < 1/|ρ|`, `ρ` any zero of ζ on the critical line (one exists by `Hardy`).

Proof. Suppose `b(n) = c √n + ε(ψ(n) − n) ≥ 0` for `n ≥ N₀` (`PsiOmegaPM` with `θ = 1/2`). Landau's
theorem puts the abscissa of `b` at most `3/2`, ζ has no zeros on `Re s > 1/2`
(`PsiOmegaPM.riemannZeta_ne_zero`), and on `Re s > 1/2`, with `h = riemannZeta₁`,
  `ε⁻¹ L(b, s + 1) = Q(s) − h'(s)/(s h(s)) + ε⁻¹ c ζ(s + 1/2)`, `Q` continuous on `Re s = 1/2`.
Let `K(z₀, s) = (s − z₀) ε⁻¹ L(b, s + 1)`. If `h` has a zero of order `m ≥ 1` at `ρ`,
`(s − ρ)h'(s)/h(s) → m` (`tendsto_mul_logDeriv`), so `K(ρ, s) → −m/ρ` as `s → ρ` from the right; at
`1/2`, `h(1/2) ≠ 0` and `(s − 1/2)ζ(s + 1/2) → h(1) = 1`, so `K(1/2, s) → ε⁻¹ c`. The
coefficients of `L(b, ·)` are nonnegative, so `|L(b, σ + 1 + iγ)| ≤ L(b, σ + 1)`, hence
`|K(ρ, σ + iγ)| ≤ |K(1/2, σ)|` for `σ > 1/2`. In the limit `σ → 1/2`, `m/|ρ| ≤ |c|/|ε|`, so
`|ε| ≤ |c| |ρ|` (`abs_le_of_bound`). With `ε = ±1` and `c |ρ| < 1` this is false.
-/

open Complex Filter Topology LSeries

noncomputable section

namespace LeanClassics.PsiSchmidt

open LeanClassics.PsiOmegaPM (b B P g g_eq g_differentiableAt abscissa_B_le_one_add
  P_differentiable)
open LeanClassics.PsiSign (E E_differentiableOn)

/-- Near a zero of order `m`, `(s − z₀) f'(s)/f(s) → m`. -/
lemma tendsto_mul_logDeriv {f : ℂ → ℂ} {z₀ : ℂ} (hf : AnalyticAt ℂ f z₀) {m : ℕ}
    (hm : analyticOrderAt f z₀ = m) :
    Tendsto (fun s => (s - z₀) * (deriv f s / f s)) (𝓝[≠] z₀) (𝓝 (m : ℂ)) := by
  obtain ⟨F, hFa, hF0, hfF⟩ := hf.analyticOrderAt_eq_natCast.mp hm
  obtain ⟨U, hUf, hUo, hUz⟩ := eventually_nhds_iff.mp
    (hfF.and (hFa.eventually_analyticAt.and (hFa.continuousAt.eventually_ne hF0)))
  have hderiv : ∀ y ∈ U, deriv f y =
      (m : ℂ) * (y - z₀) ^ (m - 1) * F y + (y - z₀) ^ m * deriv F y := by
    intro y hy
    have hd : HasDerivAt (fun u => (u - z₀) ^ m * F u)
        ((m : ℂ) * (y - z₀) ^ (m - 1) * 1 * F y + (y - z₀) ^ m * deriv F y) y :=
      (((hasDerivAt_id y).sub_const z₀).pow m).mul (hUf y hy).2.1.differentiableAt.hasDerivAt
    rw [mul_one] at hd
    refine (hd.congr_of_eventuallyEq ?_).deriv
    filter_upwards [hUo.mem_nhds hy] with u hu
    simpa [smul_eq_mul] using (hUf u hu).1
  set G : ℂ → ℂ := fun y => (m : ℂ) + (y - z₀) * (deriv F y / F y) with hG
  have hGc : ContinuousAt G z₀ :=
    continuousAt_const.add ((continuousAt_id.sub continuousAt_const).mul
      (hFa.deriv.continuousAt.div hFa.continuousAt hF0))
  have hGz : G z₀ = m := by simp [hG]
  rw [← hGz]
  refine (hGc.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [nhdsWithin_le_nhds (hUo.mem_nhds hUz), self_mem_nhdsWithin] with y hy hyz
  have hyz' : y - z₀ ≠ 0 := sub_ne_zero.mpr hyz
  obtain ⟨h1, -, h3⟩ := hUf y hy
  rw [hderiv y hy, h1, smul_eq_mul, hG]
  have key : (m : ℂ) * (y - z₀) ^ (m - 1) * (y - z₀) = m * (y - z₀) ^ m := by
    rcases m with _ | m
    · simp
    · simp [pow_succ]; ring
  have hp : (y - z₀) ^ m ≠ 0 := pow_ne_zero _ hyz'
  field_simp
  linear_combination -F y * key

variable (c : ℝ) (N₀ : ℕ) (ε : ℝ)

/-- On `Re s > 1/2`, `(s − 1)h'(s) − h(s) + (s − 1)h(s)g(s) + h(s)² = 0`. -/
lemma Ψ_eq (hε : ε ≠ 0) (hb : ∀ n, 0 ≤ b (1 / 2) c N₀ ε n) {s : ℂ} (hs : 1 / 2 < s.re) :
    (s - 1) * deriv riemannZeta₁ s - riemannZeta₁ s +
      (s - 1) * riemannZeta₁ s * g (1 / 2) c N₀ ε s + riemannZeta₁ s ^ 2 = 0 := by
  have habs := abscissa_B_le_one_add (1 / 2) c N₀ ε hε (by norm_num) (by norm_num) hb
  set h := riemannZeta₁ with hh
  set U : Set ℂ := {z | (1 / 2 : ℝ) < z.re} with hU
  have hUo : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hUc : Convex ℝ U := convex_halfSpace_re_gt _
  have hgA : AnalyticOnNhd ℂ (g (1 / 2) c N₀ ε) U :=
    DifferentiableOn.analyticOnNhd (f := g (1 / 2) c N₀ ε)
      (fun z hz => (g_differentiableAt (1 / 2) c N₀ ε (by norm_num) habs hz).differentiableWithinAt)
      hUo
  have hhA : ∀ z, AnalyticAt ℂ h z := fun z => differentiable_riemannZeta₁.analyticAt z
  have hh'A : ∀ z, AnalyticAt ℂ (deriv h) z := fun z => (hhA z).deriv
  set Ψ : ℂ → ℂ := fun z =>
    (z - 1) * deriv h z - h z + (z - 1) * h z * g (1 / 2) c N₀ ε z + h z ^ 2 with hΨ
  have hΨA : AnalyticOnNhd ℂ Ψ U := fun z hz =>
    ((((analyticAt_id.sub analyticAt_const).mul (hh'A z)).sub (hhA z)).add
      (((analyticAt_id.sub analyticAt_const).mul (hhA z)).mul (hgA z hz))).add ((hhA z).pow 2)
  have hΨ0 : Ψ =ᶠ[nhds 2] 0 := by
    have : {z : ℂ | 1 < z.re} ∈ nhds (2 : ℂ) :=
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by simp)
    filter_upwards [this] with z hz
    have hz1 : z ≠ 1 := by rintro rfl; simp at hz
    have hζ : riemannZeta z ≠ 0 := riemannZeta_ne_zero_of_one_lt_re hz
    have hg := g_eq (1 / 2) c N₀ ε hε (by norm_num) hz
    rw [Psi.LSeries_a hz] at hg
    have hhz : h z = (z - 1) * riemannZeta z := by
      show riemannZeta₁ z = _
      rw [riemannZeta_eq_inv_sub_mul hz1]; field_simp [sub_ne_zero.mpr hz1]
    have hd := Psi.deriv_riemannZeta_eq hz1
    have hz1' : z - 1 ≠ 0 := sub_ne_zero.mpr hz1
    have key1 : (z - 1) * deriv h z - h z = (z - 1) ^ 2 * deriv riemannZeta z := by
      rw [hd]; field_simp; rfl
    have key2 : riemannZeta z * g (1 / 2) c N₀ ε z =
        -deriv riemannZeta z - riemannZeta z ^ 2 := by
      rw [hg]; field_simp
    simp only [hΨ, Pi.zero_apply]
    linear_combination key1 + (z - 1) ^ 2 * key2 +
      ((z - 1) * g (1 / 2) c N₀ ε z + h z + (z - 1) * riemannZeta z) * hhz
  have hEq := hΨA.eqOn_zero_of_preconnected_of_eventuallyEq_zero
    hUc.isPreconnected (show (2:ℂ) ∈ U by simp [hU]; norm_num) hΨ0
  have := hEq (show s ∈ U from hs)
  simpa [hΨ] using this

lemma riemannZeta₁_ne_zero (hε : ε ≠ 0) (hb : ∀ n, 0 ≤ b (1 / 2) c N₀ ε n) {s : ℂ}
    (hs : 1 / 2 < s.re) : riemannZeta₁ s ≠ 0 := by
  rcases eq_or_ne s 1 with rfl | hs1
  · simp
  rw [ZetaContinuation.riemannZeta₁_eq hs1]
  exact mul_ne_zero (sub_ne_zero.mpr hs1)
    (PsiOmegaPM.riemannZeta_ne_zero (1 / 2) c N₀ ε hε (by norm_num) (by norm_num) hb hs hs1)

/-- `ε⁻¹ L(B, s + 1)` in terms of `h = riemannZeta₁`, for `Re s > 1/2`, `s ≠ 1`. -/
lemma LB_eq (hε : ε ≠ 0) (hb : ∀ n, 0 ≤ b (1 / 2) c N₀ ε n) {s : ℂ} (hs : 1 / 2 < s.re)
    (hs1 : s ≠ 1) :
    (ε : ℂ)⁻¹ * LSeries (B (1 / 2) c N₀ ε) (s + 1) =
      ((1 - riemannZeta₁ s) / (s - 1) - deriv riemannZeta₁ s / riemannZeta₁ s - E s) / s -
        LSeries (P (1 / 2) c N₀ ε) (s + 1) +
          (ε : ℂ)⁻¹ * c * riemannZeta (s + 1 - ((1 / 2 : ℝ) : ℂ)) := by
  have hΨ := Ψ_eq c N₀ ε hε hb hs
  have hh := riemannZeta₁_ne_zero c N₀ ε hε hb hs
  have hs0 : s ≠ 0 := by rintro rfl; simp at hs; linarith
  have hs1' : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
  have hg : g (1 / 2) c N₀ ε s = (1 - riemannZeta₁ s) / (s - 1) -
      deriv riemannZeta₁ s / riemannZeta₁ s := by
    field_simp
    linear_combination hΨ
  rw [← hg, g]
  field_simp
  ring

/-- `K(z₀, s) = (s − z₀) ε⁻¹ L(B, s + 1)`. -/
def Kf (z₀ s : ℂ) : ℂ := (s - z₀) * ((ε : ℂ)⁻¹ * LSeries (B (1 / 2) c N₀ ε) (s + 1))

/-- The part of `ε⁻¹ L(B, s + 1)` that is continuous across `Re s = 1/2`. -/
def Qf (s : ℂ) : ℂ :=
  ((1 - riemannZeta₁ s) / (s - 1) - E s) / s - LSeries (P (1 / 2) c N₀ ε) (s + 1)

lemma Kf_eq (hε : ε ≠ 0) (hb : ∀ n, 0 ≤ b (1 / 2) c N₀ ε n) (z₀ : ℂ) {s : ℂ}
    (hs : 1 / 2 < s.re) (hs1 : s ≠ 1) :
    Kf c N₀ ε z₀ s =
      (s - z₀) * Qf c N₀ ε s - (s - z₀) * (deriv riemannZeta₁ s / riemannZeta₁ s) / s +
      (ε : ℂ)⁻¹ * c * ((s - z₀) * riemannZeta (s + 1 - ((1 / 2 : ℝ) : ℂ))) := by
  rw [Kf, LB_eq c N₀ ε hε hb hs hs1, Qf]
  ring

lemma Qf_continuousAt {z₀ : ℂ} (h0 : 0 < z₀.re) (h1 : z₀ ≠ 1) : ContinuousAt (Qf c N₀ ε) z₀ := by
  have hz0 : z₀ ≠ 0 := by rintro rfl; simp at h0
  have hE : ContinuousAt E z₀ :=
    (E_differentiableOn.differentiableAt
      ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds h0)).continuousAt
  have hP : ContinuousAt (fun s => LSeries (P (1 / 2) c N₀ ε) (s + 1)) z₀ :=
    ((P_differentiable (1 / 2) c N₀ ε).continuous.comp
      (continuous_id.add continuous_const)).continuousAt
  exact ((((continuousAt_const.sub differentiable_riemannZeta₁.continuous.continuousAt).div
    (continuousAt_id.sub continuousAt_const) (sub_ne_zero.mpr h1)).sub hE).div continuousAt_id
      hz0).sub hP

lemma Kf_tendsto (hε : ε ≠ 0) (hb : ∀ n, 0 ≤ b (1 / 2) c N₀ ε n) {z₀ : ℂ}
    (hz₀ : z₀.re = 1 / 2) {m : ℕ} (hm : analyticOrderAt riemannZeta₁ z₀ = m) {L₀ : ℂ}
    (hL : Tendsto (fun s => (s - z₀) * riemannZeta (s + 1 - ((1 / 2 : ℝ) : ℂ)))
      (𝓝[{s | 1 / 2 < s.re}] z₀) (𝓝 L₀)) :
    Tendsto (Kf c N₀ ε z₀) (𝓝[{s | 1 / 2 < s.re}] z₀)
      (𝓝 (0 - (m : ℂ) / z₀ + (ε : ℂ)⁻¹ * c * L₀)) := by
  have hz0 : z₀ ≠ 0 := by rintro rfl; simp at hz₀
  have hz1 : z₀ ≠ 1 := by rintro rfl; norm_num at hz₀
  have hW : 𝓝[{s : ℂ | 1 / 2 < s.re}] z₀ ≤ 𝓝[≠] z₀ :=
    nhdsWithin_mono _ fun s hs hsz => by
      simp only [Set.mem_singleton_iff] at hsz
      simp only [Set.mem_ofPred_eq, hsz, hz₀, lt_self_iff_false] at hs
  have h1 : Tendsto (fun s => (s - z₀) * Qf c N₀ ε s) (𝓝[{s | 1 / 2 < s.re}] z₀) (𝓝 0) := by
    have hc : ContinuousAt (fun s => (s - z₀) * Qf c N₀ ε s) z₀ :=
      (continuousAt_id.sub (continuousAt_const (y := z₀))).mul
        (Qf_continuousAt c N₀ ε (by rw [hz₀]; norm_num) hz1)
    have := hc.tendsto
    simp only [sub_self, zero_mul] at this
    exact this.mono_left nhdsWithin_le_nhds
  have h2 : Tendsto (fun s => (s - z₀) * (deriv riemannZeta₁ s / riemannZeta₁ s) / s)
      (𝓝[{s | 1 / 2 < s.re}] z₀) (𝓝 ((m : ℂ) / z₀)) :=
    ((tendsto_mul_logDeriv (differentiable_riemannZeta₁.analyticAt z₀) hm).mono_left hW).div
      (tendsto_id.mono_left nhdsWithin_le_nhds) hz0
  refine ((h1.sub h2).add (hL.const_mul ((ε : ℂ)⁻¹ * c))).congr' ?_
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (isOpen_ne.mem_nhds hz1)]
    with s hs hs1
  rw [Kf_eq c N₀ ε hε hb z₀ hs hs1]

lemma tendsto_zeta_term_zero {ρ : ℂ} (hρ : ρ ≠ 1 / 2) :
    Tendsto (fun s => (s - ρ) * riemannZeta (s + 1 - ((1 / 2 : ℝ) : ℂ)))
      (𝓝[{s | 1 / 2 < s.re}] ρ) (𝓝 0) := by
  have hne : ρ + 1 - ((1 / 2 : ℝ) : ℂ) ≠ 1 := fun h => hρ (by
    push_cast at h; linear_combination h)
  have hc : ContinuousAt (fun s => (s - ρ) * riemannZeta (s + 1 - ((1 / 2 : ℝ) : ℂ))) ρ :=
    (continuousAt_id.sub (continuousAt_const (y := ρ))).mul
      ((differentiableAt_riemannZeta hne).continuousAt.comp
        (f := fun s : ℂ => s + 1 - ((1 / 2 : ℝ) : ℂ)) (by fun_prop))
  have := hc.tendsto
  simp only [sub_self, zero_mul] at this
  exact this.mono_left nhdsWithin_le_nhds

lemma tendsto_zeta_term_half :
    Tendsto (fun s => (s - 1 / 2) * riemannZeta (s + 1 - ((1 / 2 : ℝ) : ℂ)))
      (𝓝[{s | 1 / 2 < s.re}] (1 / 2)) (𝓝 1) := by
  have hc : ContinuousAt (fun s => riemannZeta₁ (s + 1 - ((1 / 2 : ℝ) : ℂ))) (1 / 2) :=
    differentiable_riemannZeta₁.continuous.continuousAt.comp
      (f := fun s : ℂ => s + 1 - ((1 / 2 : ℝ) : ℂ)) (by fun_prop)
  have h1 : riemannZeta₁ ((1 / 2 : ℂ) + 1 - ((1 / 2 : ℝ) : ℂ)) = 1 := by
    rw [show (1 / 2 : ℂ) + 1 - ((1 / 2 : ℝ) : ℂ) = 1 by push_cast; ring, riemannZeta₁_one]
  have := hc.tendsto
  rw [h1] at this
  refine (this.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hs' : (1 : ℝ) / 2 < s.re := hs
  have hne : s + 1 - ((1 / 2 : ℝ) : ℂ) ≠ 1 := fun h => by
    have := congrArg Complex.re h; simp at this; linarith
  rw [ZetaContinuation.riemannZeta₁_eq hne]
  push_cast; ring_nf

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

lemma tendsto_path {z₀ : ℂ} (hz : z₀.re = 1 / 2) :
    Tendsto (fun σ : ℝ => (σ : ℂ) + z₀.im * I) (𝓝[>] (1 / 2)) (𝓝[{s | 1 / 2 < s.re}] z₀) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · have hc : Continuous fun σ : ℝ => (σ : ℂ) + z₀.im * I := by fun_prop
    have h := hc.tendsto (1 / 2)
    have e : ((1 / 2 : ℝ) : ℂ) + z₀.im * I = z₀ := by
      apply Complex.ext <;> simp [hz]
    rw [e] at h
    exact h.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with σ hσ
    simpa using hσ

lemma norm_Kf_path {z₀ : ℂ} (hz : z₀.re = 1 / 2) (σ : ℝ) :
    ‖Kf c N₀ ε z₀ ((σ : ℂ) + z₀.im * I)‖ =
      |σ - 1 / 2| * ‖(ε : ℂ)⁻¹‖ * ‖LSeries (B (1 / 2) c N₀ ε) (((σ + 1 : ℝ) : ℂ) + z₀.im * I)‖ := by
  have e1 : (σ : ℂ) + z₀.im * I - z₀ = ((σ - 1 / 2 : ℝ) : ℂ) := by
    apply Complex.ext <;> simp [hz]
  have e2 : (σ : ℂ) + z₀.im * I + 1 = ((σ + 1 : ℝ) : ℂ) + z₀.im * I := by push_cast; ring
  rw [Kf, norm_mul, norm_mul, e1, e2, Complex.norm_real, Real.norm_eq_abs]
  ring

/-- **The constant in Schmidt's theorem**: if `c √n + ε (ψ(n) − n) ≥ 0` for all `n ≥ N₀`, then
`|ε| ≤ |c| |ρ|` for every zero `ρ` of ζ on the critical line. -/
theorem abs_le_of_bound (hε : ε ≠ 0) (hb : ∀ n, 0 ≤ b (1 / 2) c N₀ ε n) {ρ : ℂ}
    (hρ : riemannZeta ρ = 0) (hρre : ρ.re = 1 / 2) : |ε| ≤ |c| * ‖ρ‖ := by
  have hhA : ∀ z, AnalyticAt ℂ riemannZeta₁ z := fun z => differentiable_riemannZeta₁.analyticAt z
  have hρ1 : ρ ≠ 1 := by rintro rfl; norm_num at hρre
  have hρ0 : ρ ≠ 0 := by rintro rfl; simp at hρre
  have hhalf : riemannZeta₁ (1 / 2 : ℂ) ≠ 0 := by
    have := PsiSign.riemannZeta₁_ne_zero_of_real (x := 1 / 2) (by norm_num) (by norm_num)
    simpa using this
  have hρh : ρ ≠ 1 / 2 := by
    rintro rfl
    apply hhalf
    rw [ZetaContinuation.riemannZeta₁_eq (by norm_num), hρ, mul_zero]
  have hhρ : riemannZeta₁ ρ = 0 := by
    rw [ZetaContinuation.riemannZeta₁_eq hρ1, hρ, mul_zero]
  have hfin : analyticOrderAt riemannZeta₁ ρ ≠ ⊤ := by
    refine AnalyticOnNhd.analyticOrderAt_ne_top_of_isPreconnected (x := 1) (U := Set.univ)
      (fun z _ => hhA z) isPreconnected_univ trivial trivial ?_
    rw [(hhA 1).analyticOrderAt_eq_zero.mpr (by simp)]
    simp
  obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp hfin
  have hm0 : m ≠ 0 := by
    rintro rfl
    exact (hhA ρ).analyticOrderAt_ne_zero.mpr hhρ (by rw [← hm]; rfl)
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hm0
  have T1 := (Kf_tendsto c N₀ ε hε hb hρre hm.symm (tendsto_zeta_term_zero hρh)).comp
    (tendsto_path hρre)
  have hh0 : analyticOrderAt riemannZeta₁ (1 / 2 : ℂ) = ((0 : ℕ) : ℕ∞) := by
    rw [(hhA _).analyticOrderAt_eq_zero.mpr hhalf]; rfl
  have hre : (1 / 2 : ℂ).re = 1 / 2 := by norm_num
  have T2 := (Kf_tendsto c N₀ ε hε hb hre hh0 tendsto_zeta_term_half).comp (tendsto_path hre)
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
  have hρn : (0 : ℝ) < ‖ρ‖ := norm_pos_iff.mpr hρ0
  simp only [mul_zero, add_zero, zero_sub, norm_neg, norm_div, Complex.norm_natCast, mul_one,
    Nat.cast_zero, zero_div] at hle
  have hn : ‖-0 + (ε : ℂ)⁻¹ * (c : ℂ)‖ = |c| / |ε| := by
    rw [neg_zero, zero_add, norm_mul, norm_inv, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, inv_mul_eq_div]
  rw [hn, div_le_iff₀ hρn] at hle
  have h2 : |ε| * (m : ℝ) ≤ |c| * ‖ρ‖ := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hε'] at hle
    linarith
  nlinarith

/-! ### The theorems -/

/-- A zero `ρ` on the critical line rules out `c √n + ε (ψ(n) − n) ≥ 0` for all `n ≥ N₀` when
`|c| |ρ| < |ε|`. -/
theorem not_eventually_bound {ρ : ℂ} (hρ : riemannZeta ρ = 0) (hρre : ρ.re = 1 / 2) {c : ℝ}
    {N₀ : ℕ} {ε : ℝ} (hε : ε ≠ 0) (hc : |c| * ‖ρ‖ < |ε|)
    (h : ∀ n, N₀ ≤ n → 0 ≤ c * (n : ℝ) ^ (1 / 2 : ℝ) + ε * (Chebyshev.psi n - n)) : False := by
  have hb : ∀ n, 0 ≤ b (1 / 2) c N₀ ε n := by
    intro n
    simp only [b]
    split_ifs with hn
    · exact le_rfl
    · exact h n (not_lt.mp hn)
  exact absurd (abs_le_of_bound c N₀ ε hε hb hρ hρre) (not_le.mpr hc)

/-- **`ψ(x) − x = Ω±(√x)` with an explicit constant**: if `ρ` is a zero of ζ on the critical line
and `0 ≤ c < 1/|ρ|`, then `ψ(n) − n > c √n` for infinitely many `n` and `ψ(n) − n < −c √n` for
infinitely many `n`. -/
theorem psi_sub_omega_pm_sqrt_of_zero {ρ : ℂ} (hρ : riemannZeta ρ = 0) (hρre : ρ.re = 1 / 2)
    {c : ℝ} (hc0 : 0 ≤ c) (hc : c * ‖ρ‖ < 1) :
    (∃ᶠ n : ℕ in atTop, c * (n : ℝ) ^ (1 / 2 : ℝ) < Chebyshev.psi n - n) ∧
      (∃ᶠ n : ℕ in atTop, Chebyshev.psi n - n < -(c * (n : ℝ) ^ (1 / 2 : ℝ))) := by
  have hc' : |c| * ‖ρ‖ < 1 := by rwa [abs_of_nonneg hc0]
  constructor
  · rw [Nat.frequently_atTop_iff_infinite]
    intro hfin
    obtain ⟨N₀, hN₀⟩ := hfin.bddAbove
    refine not_eventually_bound hρ hρre (c := c) (N₀ := N₀ + 1) (ε := -1) (by norm_num)
      (by simpa using hc') fun n hn => ?_
    have : ¬ c * (n : ℝ) ^ (1 / 2 : ℝ) < Chebyshev.psi n - n := fun hlt => by
      have := hN₀ (show n ∈ {n : ℕ | c * (n : ℝ) ^ (1 / 2 : ℝ) < Chebyshev.psi n - n} from hlt)
      omega
    linarith [not_lt.mp this]
  · rw [Nat.frequently_atTop_iff_infinite]
    intro hfin
    obtain ⟨N₀, hN₀⟩ := hfin.bddAbove
    refine not_eventually_bound hρ hρre (c := c) (N₀ := N₀ + 1) (ε := 1) one_ne_zero
      (by simpa using hc') fun n hn => ?_
    have : ¬ Chebyshev.psi n - n < -(c * (n : ℝ) ^ (1 / 2 : ℝ)) := fun hlt => by
      have := hN₀ (show n ∈ {n : ℕ | Chebyshev.psi n - n < -(c * (n : ℝ) ^ (1 / 2 : ℝ))} from hlt)
      omega
    linarith [not_lt.mp this]

/-- **E. Schmidt's theorem, `ψ(x) − x = Ω±(√x)`**: for some `c > 0`, `ψ(n) − n > c √n` for
infinitely many `n` and `ψ(n) − n < −c √n` for infinitely many `n`. -/
theorem psi_sub_omega_pm_sqrt : ∃ c : ℝ, 0 < c ∧
    (∃ᶠ n : ℕ in atTop, c * (n : ℝ) ^ (1 / 2 : ℝ) < Chebyshev.psi n - n) ∧
      (∃ᶠ n : ℕ in atTop, Chebyshev.psi n - n < -(c * (n : ℝ) ^ (1 / 2 : ℝ))) := by
  obtain ⟨ρ, hρ0, hρre⟩ := riemannZeta_zeros_on_critical_line_infinite.nonempty
  have hρ : ρ ≠ 0 := by rintro rfl; simp at hρre
  have hn : 0 < ‖ρ‖ := norm_pos_iff.mpr hρ
  refine ⟨1 / (2 * ‖ρ‖), by positivity,
    psi_sub_omega_pm_sqrt_of_zero hρ0 hρre (by positivity) ?_⟩
  rw [div_mul_eq_mul_div, one_mul, div_lt_one (by positivity)]
  linarith

end LeanClassics.PsiSchmidt
