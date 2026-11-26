/-
**Weighted Nyman–Beurling rate with exponent `2(σ − b) − η`.** For `1/2 ≤ b < 1`, if ζ has no zero with
`Re s > b`, then for every `b < σ < 1` and every `η > 0` there is `C` such that for every `M ≥ 1` some Nyman
function with `M` dilations `θ_k = 1/(k+1)`, `k < M`, and `∑ c_k θ_k = 0` satisfies

    ∫₀¹ |1 − ∑_{k<M} c_k {θ_k/x}|² x^{2σ−1} dx ≤ C M^{−(2(σ−b) − η)}            (`nymanWeighted_rate_sharp`).

This doubles the exponent of `NymanRate.nymanWeighted_rate` (`σ − b`), which in turn improved the exponent
`(σ − b)/3` of Balazard–Saias (Adv. Math. 139 (1998), Lemmes 4 et 5).

Where the factor 2 was lost. `NymanB.smoothed_G_b` moves the Perron contour only to `Re z = −ε/2`, half way to the
edge `Re(w + z) = b` of the zero-free region, so it gives `N^{−ε/2}`. Here the contour goes to `Re z = −(ε − η')`
for any `0 < η' < ε` (`smoothed_G_eta`), using `NymanB.G_bound_ext` with `δ = η'/2` (the bound on `1/ζ` holds on
`Re ≥ b + η'`). So `|D(w) − 1/ζ(w)| ≪ N^{−(ε − η')}` on `Re w = b + ε` and `|D(1)| ≪ N^{−(1 − b − η')}`.
Everything else is `NymanRate.nymanWeighted_rate_N` unchanged: same coefficients `NymanB`/`Converse.cN ν 0 N`,
same Plancherel, same line bound on ζ. Squaring gives `N^{−2(σ − b) + 2η'}`.

`2(σ − b)` is the limit of this method: the contour cannot pass `Re(w + z) = b`. Whether it is the true exponent
of the minimum over all coefficients is open (no lower bound with a rate is known for `σ > b`).
-/
import LeanClassics.NymanRate

open Complex Real Set Filter Topology MeasureTheory
open scoped ArithmeticFunction.Moebius

noncomputable section

namespace LeanClassics.NymanExponent

open LeanClassics.SBMGen (ZeroFreeRight)
open LeanClassics.NymanB LeanClassics.Nyman.Converse LeanClassics.NymanRate

local notation "𝓜" => mellin

variable {ν : ℝ → ℝ}

/-- `NymanB.H_div_bound_b` on the wider strip `−(ε − η) ≤ Re z ≤ 5/4`, for `0 < η ≤ (1 − b)/2`. -/
lemma H_div_bound_eta {b : ℝ} (hH : ZeroFreeRight b) (hb₀ : 1 / 2 ≤ b) (hb₁ : b < 1)
    (diffν : ContDiff ℝ 1 ν) (suppν : ν.support ⊆ Icc (1 / 2) 2) {κ : ℝ} (hκ : 0 < κ) (hκ1 : κ < 1)
    {ε η : ℝ} (hη : 0 < η) (hηb : η ≤ (1 - b) / 2) (hε1 : ε ≤ 1 - b) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ N : ℝ, 0 < N → ∀ τ : ℝ, ∀ z : ℂ, -(ε - η) ≤ z.re → z.re ≤ 5 / 4 →
      z ≠ 0 → ‖Nyman.Smooth.H ν κ N (wB b ε τ) z / z‖ ≤
        K * N ^ z.re * (1 + |τ|) ^ (1 / 8 : ℝ) * ((1 + |z.im|) ^ (1 / 8 : ℝ) / ‖z‖ ^ 2) := by
  obtain ⟨C, hC0, hC⟩ := Nyman.Smooth.mellin_nu_bounds diffν suppν
  obtain ⟨CG, hCG0, hG⟩ := G_bound_ext hH hb₀ hb₁ (δ := η / 2) (by positivity) (by linarith)
    (η := 1 / 8) (by norm_num)
  refine ⟨C / κ * CG, by positivity, fun N hN τ z h1 h2 hz => ?_⟩
  have hzn : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hre : ((κ : ℂ) * z).re = κ * z.re := by simp
  have hε2 : ε ≤ 1 / 2 := by linarith
  have hz1 : -(1 / 2 : ℝ) ≤ z.re := by linarith
  have hlo : -1 ≤ κ * z.re := by nlinarith [mul_nonneg hκ.le (by linarith : (0 : ℝ) ≤ z.re + 1 / 2)]
  have hhi : κ * z.re ≤ 2 := by
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 1 - κ) (by linarith : (0 : ℝ) ≤ z.re + 1 / 2)]
  obtain ⟨-, hM⟩ := hC ((κ : ℂ) * z) (by rw [hre]; exact hlo) (by rw [hre]; exact hhi)
  have hκz : ‖(κ : ℂ) * z‖ = κ * ‖z‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hκ]
  rw [hκz] at hM
  have hM' : ‖𝓜 (fun x ↦ (ν x : ℂ)) (κ * z)‖ ≤ C / κ / ‖z‖ := by
    rw [div_div, le_div_iff₀ (by positivity)]; linarith
  have hwz : wB b ε τ + z = ((b + ε + z.re : ℝ) : ℂ) + ((τ + z.im : ℝ) : ℂ) * I := by
    apply Complex.ext <;> simp
  have hGb := hG (b + ε + z.re) (τ + z.im) (by linarith)
  rw [← hwz] at hGb
  have hsplit := Nyman.Smooth.one_add_abs_add_rpow_le (p := 1 / 8) (by norm_num) τ z.im
  have hNz : ‖(N : ℂ) ^ z‖ = N ^ z.re := Complex.norm_cpow_eq_rpow_re_of_pos hN z
  unfold Nyman.Smooth.H
  rw [norm_div, norm_mul, norm_mul, hNz]
  have hG' : ‖MertensRH.G (wB b ε τ + z)‖ ≤
      CG * ((1 + |τ|) ^ (1 / 8 : ℝ) * (1 + |z.im|) ^ (1 / 8 : ℝ)) :=
    hGb.trans (mul_le_mul_of_nonneg_left hsplit hCG0)
  calc ‖𝓜 (fun x ↦ (ν x : ℂ)) (κ * z)‖ * N ^ z.re * ‖MertensRH.G (wB b ε τ + z)‖ / ‖z‖
      ≤ C / κ / ‖z‖ * N ^ z.re *
          (CG * ((1 + |τ|) ^ (1 / 8 : ℝ) * (1 + |z.im|) ^ (1 / 8 : ℝ))) / ‖z‖ := by
        gcongr
    _ = _ := by field_simp

/-- **Smoothed Möbius sums approximate `G = 1/ζ` on `Re w = b + ε` with loss `N^{−(ε − η)}`**, for any
`0 < η < ε`, `η ≤ (1 − b)/2`: the Perron contour is moved to `Re z = −(ε − η)`, a distance `η` from the edge of
the zero-free region (`NymanB.smoothed_G_b` stops at `−ε/2`). -/
theorem smoothed_G_eta {b : ℝ} (hH : ZeroFreeRight b) (hb₀ : 1 / 2 ≤ b) (hb₁ : b < 1)
    (diffν : ContDiff ℝ 1 ν) (νpos : ∀ x > 0, 0 ≤ ν x) (suppν : ν.support ⊆ Icc (1 / 2) 2)
    (mass_one : ∫ x in Ioi (0 : ℝ), ν x / x = 1) {κ : ℝ} (hκ : 0 < κ) (hκ1 : κ < 1)
    {ε η : ℝ} (hη : 0 < η) (hηε : η < ε) (hηb : η ≤ (1 - b) / 2) (hε1 : ε ≤ 1 - b) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℝ, 1 ≤ N → ∀ τ : ℝ,
      ‖(∑' n : ℕ, (μ n : ℂ) * (n : ℂ) ^ (-wB b ε τ) * (Smooth1 ν κ (n / N) : ℂ)) -
        MertensRH.G (wB b ε τ)‖ ≤ C * N ^ (-(ε - η)) * (1 + |τ|) ^ (1 / 8 : ℝ) := by
  obtain ⟨K, hK0, hK⟩ := H_div_bound_eta hH hb₀ hb₁ diffν suppν hκ hκ1 hη hηb hε1
  set a : ℝ := -(ε - η) with ha
  have ha0 : a < 0 := by rw [ha]; linarith
  have haε : -ε < a := by rw [ha]; linarith
  set m : ℝ := min |a| 1 with hm
  have hm0 : 0 < m := lt_min (abs_pos.mpr ha0.ne) one_pos
  have hJint : Integrable (fun y : ℝ => (1 + |y|) ^ (-(15 / 8 : ℝ))) := by
    have : Integrable (fun x : ℝ => (1 + ‖x‖) ^ (-(15 / 8 : ℝ))) :=
      integrable_one_add_norm (by simp; norm_num)
    simpa [Real.norm_eq_abs] using this
  set J : ℝ := ∫ y : ℝ, (1 + |y|) ^ (-(15 / 8 : ℝ)) with hJ
  have hJ0 : 0 ≤ J := integral_nonneg fun y => by positivity
  refine ⟨K * (4 / m ^ 2) * J / (2 * π), by positivity, fun N hN τ => ?_⟩
  have hN0 : 0 < N := by linarith
  set w : ℂ := wB b ε τ with hw
  have hwre : w.re = b + ε := by simp [hw]
  set f : ℂ → ℂ := fun z => Nyman.Smooth.H ν κ N w z / z with hf
  have hHd : ∀ z : ℂ, -ε < z.re → DifferentiableAt ℂ (Nyman.Smooth.H ν κ N w) z :=
    fun z hz => H_differentiableAt_b hH hb₀ hb₁ diffν.continuous suppν hN0
      (by simp [hwre]; linarith)
  have hline : ∀ σ₀ : ℝ, σ₀ ≠ 0 → a ≤ σ₀ → σ₀ ≤ 5 / 4 → ∀ y : ℝ,
      ‖f (σ₀ + y * I)‖ ≤ K * N ^ σ₀ * (1 + |τ|) ^ (1 / 8 : ℝ) * (4 / (min |σ₀| 1) ^ 2) *
        (1 + |y|) ^ (-(15 / 8 : ℝ)) := by
    intro σ₀ hσ₀ h1 h2 y
    have hz : (σ₀ : ℂ) + y * I ≠ 0 := by
      intro h; apply hσ₀; simpa using congrArg Complex.re h
    have hb := hK N hN0 τ (σ₀ + y * I) (by simpa using h1) (by simpa using h2) hz
    simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
      add_zero, add_im, mul_im, zero_add] at hb
    calc ‖f (σ₀ + y * I)‖ ≤ K * N ^ σ₀ * (1 + |τ|) ^ (1 / 8 : ℝ) *
          ((1 + |y|) ^ (1 / 8 : ℝ) / ‖(σ₀ : ℂ) + y * I‖ ^ 2) := hb
      _ ≤ K * N ^ σ₀ * (1 + |τ|) ^ (1 / 8 : ℝ) *
          (4 / (min |σ₀| 1) ^ 2 * (1 + |y|) ^ (-(15 / 8 : ℝ))) :=
          mul_le_mul_of_nonneg_left (Nyman.Smooth.line_weight hσ₀ y) (by positivity)
      _ = _ := by ring
  have hcont : ∀ σ₀ : ℝ, σ₀ ≠ 0 → a ≤ σ₀ → Continuous (fun y : ℝ => f (σ₀ + y * I)) := by
    intro σ₀ hσ₀ h1
    refine continuous_iff_continuousAt.mpr fun y => ?_
    have hz : (σ₀ : ℂ) + y * I ≠ 0 := by
      intro h; apply hσ₀; simpa using congrArg Complex.re h
    have hc : ContinuousAt (fun y : ℝ => (σ₀ : ℂ) + y * I) y := by fun_prop
    refine ContinuousAt.comp (f := fun y : ℝ => (σ₀ : ℂ) + y * I) (g := f) ?_ hc
    exact ((hHd _ (by simp; linarith)).div differentiableAt_id hz).continuousAt
  have hint : ∀ σ₀ : ℝ, σ₀ ≠ 0 → a ≤ σ₀ → σ₀ ≤ 5 / 4 →
      Integrable (fun y : ℝ => f (σ₀ + y * I)) := fun σ₀ hσ₀ h1 h2 =>
    (hJint.const_mul _).mono' (hcont σ₀ hσ₀ h1).aestronglyMeasurable
      (ae_of_all _ (hline σ₀ hσ₀ h1 h2))
  set U : Set ℂ := {z : ℂ | -ε < z.re} with hU
  have hUo : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hU0 : (0 : ℂ) ∈ U := by simp [hU]; linarith
  have hdsl : DifferentiableOn ℂ (dslope (Nyman.Smooth.H ν κ N w) 0) U :=
    (differentiableOn_dslope (hUo.mem_nhds hU0)).mpr fun z hz =>
      (hHd z hz).differentiableWithinAt
  have hshift := Nyman.Smooth.vertical_shift_pole (f := f) (g := dslope (Nyman.Smooth.H ν κ N w) 0)
    (a := a) (b := 5 / 4) (R := Nyman.Smooth.H ν κ N w 0) ha0 (by norm_num)
    (fun s h1 _ => hdsl.differentiableAt (hUo.mem_nhds (by simp [hU]; linarith)))
    (fun s hs _ _ => by
      rw [hf, dslope_of_ne _ hs, slope_def_field, sub_zero]
      field_simp; ring)
    (hint a ha0.ne le_rfl (by linarith)) (hint (5 / 4) (by norm_num) (by linarith) le_rfl)
    (by
      intro η' hη'
      set B : ℝ := K * N ^ (5 / 4 : ℝ) * (1 + |τ|) ^ (1 / 8 : ℝ) with hB
      have hB0 : 0 ≤ B := by positivity
      refine ⟨max 1 (2 * B / η'), fun T hT σ hσ => ?_⟩
      have hT1 : 1 ≤ |T| := (le_max_left _ _).trans hT
      have hz : (σ : ℂ) + T * I ≠ 0 := by
        intro h; have := congrArg Complex.im h; simp at this; rw [this] at hT1; norm_num at hT1
      have hb := hK N hN0 τ (σ + T * I) (by simpa using hσ.1) (by simpa using hσ.2) hz
      simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
        add_zero, add_im, mul_im, zero_add] at hb
      have hzT : |T| ≤ ‖(σ : ℂ) + T * I‖ := by
        have := Complex.abs_im_le_norm ((σ : ℂ) + T * I); simpa using this
      have hNσ : N ^ σ ≤ N ^ (5 / 4 : ℝ) := Real.rpow_le_rpow_of_exponent_le hN hσ.2
      have hT0 : 0 < |T| := by linarith
      calc ‖f (σ + T * I)‖ ≤ K * N ^ σ * (1 + |τ|) ^ (1 / 8 : ℝ) *
            ((1 + |T|) ^ (1 / 8 : ℝ) / ‖(σ : ℂ) + T * I‖ ^ 2) := hb
        _ ≤ B * ((1 + |T|) ^ (1 / 8 : ℝ) / ‖(σ : ℂ) + T * I‖ ^ 2) := by
            rw [hB]; gcongr
        _ ≤ 2 * B / |T| := Nyman.Smooth.decay_aux hB0 hT1 hzT
        _ ≤ η' := by
            rw [div_le_iff₀ hT0]
            have := (le_max_right _ _).trans hT
            rw [div_le_iff₀ hη'] at this
            linarith)
  have hper := Nyman.Smooth.perron_bounded diffν νpos suppν mass_one hκ hκ1 hN0 (σ := 5 / 4)
    (by norm_num) (by norm_num) (a := Nyman.Smooth.tw w) (Nyman.Smooth.tw_zero w)
    (Nyman.Smooth.norm_tw_le (by rw [hwre]; linarith))
  have hright : (∫ t : ℝ, f ((5 / 4 : ℝ) + t * I)) =
      2 * π * ∑' n : ℕ, Nyman.Smooth.tw w n * (Smooth1 ν κ (n / N) : ℂ) := by
    rw [← hper]
    refine integral_congr_ae (ae_of_all _ fun t => ?_)
    have hre : 0 < ((5 / 4 : ℝ) + t * I : ℂ).re := by simp
    have hwz : 1 < (w + ((5 / 4 : ℝ) + t * I)).re := by simp [hwre]; linarith
    simp only [hf]
    rw [Nyman.Smooth.H_div_eq diffν suppν hκ hre hwz, Nyman.Smooth.tsum_tw hwz]
  have hH0 : Nyman.Smooth.H ν κ N w 0 = MertensRH.G w := by
    simp [Nyman.Smooth.H, Nyman.Smooth.mellin_nu_zero mass_one]
  rw [hright, hH0] at hshift
  have hsum : (∑' n : ℕ, (μ n : ℂ) * (n : ℂ) ^ (-w) * (Smooth1 ν κ (n / N) : ℂ)) =
      ∑' n : ℕ, Nyman.Smooth.tw w n * (Smooth1 ν κ (n / N) : ℂ) := rfl
  have hpi : (2 * π : ℂ) ≠ 0 := by
    have := Real.pi_pos; exact mul_ne_zero two_ne_zero (by exact_mod_cast this.ne')
  have key : (∑' n : ℕ, Nyman.Smooth.tw w n * (Smooth1 ν κ (n / N) : ℂ)) - MertensRH.G w =
      (∫ t : ℝ, f (a + t * I)) / (2 * π) := by
    rw [eq_div_iff hpi]; linear_combination hshift
  have hleft : ‖∫ t : ℝ, f (a + t * I)‖ ≤
      K * N ^ a * (1 + |τ|) ^ (1 / 8 : ℝ) * (4 / m ^ 2) * J := by
    rw [hJ, ← integral_const_mul]
    exact norm_integral_le_of_norm_le (hJint.const_mul _)
      (ae_of_all _ (hline a ha0.ne le_rfl (by linarith)))
  have hpin : ‖(2 * π : ℂ)‖ = 2 * π := by
    rw [norm_mul, Complex.norm_two, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
  rw [hsum, key, norm_div, hpin, div_le_iff₀ (by positivity)]
  calc ‖∫ t : ℝ, f (a + t * I)‖ ≤ K * N ^ a * (1 + |τ|) ^ (1 / 8 : ℝ) * (4 / m ^ 2) * J := hleft
    _ = K * (4 / m ^ 2) * J / (2 * π) * N ^ a * (1 + |τ|) ^ (1 / 8 : ℝ) * (2 * π) := by
        field_simp

/-- `smoothed_G_eta` with `1/ζ` in place of `G`, on a line `Re w = b + ε < 1`. -/
theorem smoothed_inv_zeta_eta {b : ℝ} (hH : ZeroFreeRight b) (hb₀ : 1 / 2 ≤ b) (hb₁ : b < 1)
    (diffν : ContDiff ℝ 1 ν) (νpos : ∀ x > 0, 0 ≤ ν x) (suppν : ν.support ⊆ Icc (1 / 2) 2)
    (mass_one : ∫ x in Ioi (0 : ℝ), ν x / x = 1) {κ : ℝ} (hκ : 0 < κ) (hκ1 : κ < 1)
    {ε η : ℝ} (hη : 0 < η) (hηε : η < ε) (hηb : η ≤ (1 - b) / 2) (hε1 : ε < 1 - b) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℝ, 1 ≤ N → ∀ τ : ℝ,
      ‖(∑' n : ℕ, (μ n : ℂ) * (n : ℂ) ^ (-wB b ε τ) * (Smooth1 ν κ (n / N) : ℂ)) -
        (riemannZeta (wB b ε τ))⁻¹‖ ≤ C * N ^ (-(ε - η)) * (1 + |τ|) ^ (1 / 8 : ℝ) := by
  obtain ⟨C, hC0, hC⟩ := smoothed_G_eta hH hb₀ hb₁ diffν νpos suppν mass_one hκ hκ1 hη hηε hηb
    hε1.le
  refine ⟨C, hC0, fun N hN τ => ?_⟩
  have hw1 : wB b ε τ ≠ 1 := by
    intro h; have := congrArg Complex.re h; simp at this; linarith
  rw [← MertensRH.G_eq hw1]
  exact hC N hN τ

/-- **`∑ μ(n) n^{−1} S(n/N) = O(N^{−(1 − b − η)})`** for `0 < η ≤ (1 − b)/2` (`smoothed_G_eta` at `w = 1`).
`NymanB.smoothed_mobius_one_b` has `(1 − b)/2`. -/
theorem smoothed_mobius_one_eta {b : ℝ} (hH : ZeroFreeRight b) (hb₀ : 1 / 2 ≤ b) (hb₁ : b < 1)
    (diffν : ContDiff ℝ 1 ν) (νpos : ∀ x > 0, 0 ≤ ν x) (suppν : ν.support ⊆ Icc (1 / 2) 2)
    (mass_one : ∫ x in Ioi (0 : ℝ), ν x / x = 1) {κ : ℝ} (hκ : 0 < κ) (hκ1 : κ < 1)
    {η : ℝ} (hη : 0 < η) (hηb : η ≤ (1 - b) / 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℝ, 1 ≤ N →
      ‖∑' n : ℕ, (μ n : ℂ) * (n : ℂ) ^ (-(1 : ℂ)) * (Smooth1 ν κ (n / N) : ℂ)‖ ≤
        C * N ^ (-(1 - b - η)) := by
  obtain ⟨C, hC0, hC⟩ := smoothed_G_eta hH hb₀ hb₁ diffν νpos suppν mass_one hκ hκ1
    (ε := 1 - b) hη (by linarith) hηb le_rfl
  refine ⟨C, hC0, fun N hN => ?_⟩
  have hw : wB b (1 - b) 0 = 1 := by apply Complex.ext <;> simp
  have hG1 : MertensRH.G 1 = 0 := by simp [MertensRH.G]
  have h := hC N hN 0
  rw [hw, hG1, sub_zero] at h
  simpa using h

lemma sq_rpow_neg {N : ℝ} (hN : 0 < N) (a : ℝ) : (N ^ (-a)) ^ 2 = N ^ (-(2 * a)) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hN.le]
  congr 1; push_cast; ring

/-- **The sharp rate with `N` as parameter**: `Mn N = ⌈3N⌉` terms, squared distance `≤ C N^{−(2(σ−b) − η)}`. -/
theorem nymanWeighted_rate_sharp_N {b : ℝ} (hH : ZeroFreeRight b) (hb₀ : 1 / 2 ≤ b) (hb₁ : b < 1)
    {σ : ℝ} (hbσ : b < σ) (hσ1 : σ < 1) {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℝ, 1 ≤ N → ∃ (n : ℕ) (c : Fin n → ℂ), n = Mn N ∧
      ∑ k : Fin n, c k * ((1 / ((k : ℝ) + 1) : ℝ) : ℂ) = 0 ∧
      ∫ x in Ioc (0 : ℝ) 1,
        ‖1 - ∑ k : Fin n, c k * ((Int.fract ((1 / ((k : ℝ) + 1)) / x) : ℝ) : ℂ)‖ ^ 2 *
          x ^ (2 * σ - 1) ≤ C * N ^ (-(2 * (σ - b) - η)) := by
  have hσ0 : 0 < σ := by linarith
  set η' : ℝ := min (η / 4) ((σ - b) / 2) with hη'
  have hη'0 : 0 < η' := lt_min (by linarith) (by linarith)
  have hη'η : η' ≤ η / 4 := min_le_left _ _
  have hη'σ : η' ≤ (σ - b) / 2 := min_le_right _ _
  have hη'b : η' ≤ (1 - b) / 2 := by linarith
  have ⟨ν, ContDiffν, ν_nonneg', suppν, ν_massOne'⟩ := SmoothExistence
  have diffν : ContDiff ℝ 1 ν := ContDiffν.of_le (by simp)
  have νpos : ∀ x > 0, 0 ≤ ν x := fun x _ ↦ ν_nonneg' x
  have mass_one : ∫ x in Ioi 0, ν x / x = 1 := by
    rwa [← MeasureTheory.integral_Ici_eq_integral_Ioi]
  set A₀ : ℝ := 4 / (min σ 1) ^ 2 with hA₀
  have hA₀0 : 0 ≤ A₀ := by positivity
  obtain ⟨C₁, hC₁, hζ⟩ := zeta_line_bound_b hH (by linarith) hbσ hσ1
  have hζξ : ∀ ξ : ℝ, ‖riemannZeta (sB σ ξ)‖ ≤ C₁ * (1 + |2 * π * ξ|) ^ (1 / 16 : ℝ) :=
    fun ξ => by rw [sB_eq]; exact hζ _
  have hz0 : ∀ ξ : ℝ, riemannZeta (sB σ ξ) ≠ 0 := fun ξ =>
    SBMGen.zeta_ne_zero hH (by rw [sB_re]; exact hbσ)
  obtain ⟨C₂, hC₂, hsm⟩ := smoothed_inv_zeta_eta hH hb₀ hb₁ diffν νpos suppν mass_one
    (κ := 1 / 2) (by norm_num) (by norm_num) (ε := σ - b) hη'0 (by linarith) hη'b (by linarith)
  obtain ⟨C₃, hC₃, hone⟩ := smoothed_mobius_one_eta hH hb₀ hb₁ diffν νpos suppν mass_one
    (κ := 1 / 2) (by norm_num) (by norm_num) hη'0 hη'b
  set J₂ : ℝ := ∫ ξ : ℝ, (1 + |2 * π * ξ|) ^ (-(13 / 8 : ℝ)) with hJ₂
  set J₃ : ℝ := ∫ ξ : ℝ, (1 + |2 * π * ξ|) ^ (-(15 / 8 : ℝ)) with hJ₃
  have hJ₂0 : 0 ≤ J₂ := integral_nonneg fun ξ => by positivity
  have hJ₃0 : 0 ≤ J₃ := integral_nonneg fun ξ => by positivity
  refine ⟨2 * (A₀ * (C₁ * C₂) ^ 2 * J₂ + A₀ * (C₁ * C₃) ^ 2 * J₃), by positivity, fun N hN1 => ?_⟩
  have hN0 : 0 < N := by linarith
  have hM : 0 < Mn N := Nat.ceil_pos.mpr (by linarith)
  set e₂ : ℝ := σ - b - η' with he₂
  set e₃ : ℝ := 1 - b - η' with he₃
  have hD1 : ‖D ν N 1‖ ≤ C₃ * N ^ (-e₃) := hone N hN1
  refine ⟨Mn N, cN ν 0 N, rfl, sum_cN_θN ν 0 N hM, ?_⟩
  set g : ℝ → ℂ := fun x => 1 - ∑ k, cN ν 0 N k * ((Int.fract (θN N k / x) : ℝ) : ℂ) with hg
  have hfm : ∀ k, Measurable (fun x : ℝ => ((Int.fract (θN N k / x) : ℝ) : ℂ)) := fun k =>
    Complex.measurable_ofReal.comp (measurable_fract.comp (measurable_const.div measurable_id))
  have hgm : Measurable g :=
    measurable_const.sub (Finset.measurable_fun_sum _ fun k _ => measurable_const.mul (hfm k))
  have hgb : ∀ x ∈ Ioc (0 : ℝ) 1, ‖g x‖ ≤ 1 + ∑ k, ‖cN ν 0 N k‖ := fun x _ => by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_one]
    refine add_le_add le_rfl ((norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_))
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (Nyman.norm_fract_le _)
  show ∫ x in Ioc (0 : ℝ) 1, ‖g x‖ ^ 2 * x ^ (2 * σ - 1) ≤ _
  rw [integral_norm_sq_mellin_weighted hgm hgb (by linarith)]
  set mf : ℝ → ℝ := fun ξ => 2 * (
    A₀ * (C₁ * C₂ * N ^ (-e₂)) ^ 2 * (1 + |2 * π * ξ|) ^ (-(13 / 8 : ℝ)) +
    A₀ * (C₁ * (C₃ * N ^ (-e₃))) ^ 2 * (1 + |2 * π * ξ|) ^ (-(15 / 8 : ℝ))) with hmf
  have hpt : ∀ ξ : ℝ, ‖∫ x in Ioc (0 : ℝ) 1, g x * (x : ℂ) ^ (sB σ ξ - 1)‖ ^ 2 ≤ mf ξ := by
    intro ξ
    rw [mellin_nyman (cN ν 0 N) (θN N) (θN_mem N) (sum_cN_θN ν 0 N hM)
      (by rw [sB_re]; exact hσ0) (by rw [sB_re]; exact hσ1), sum_cN_cpow ν suppν hN0 hM]
    simp only [ofReal_zero, add_zero]
    have hzξ := hz0 ξ
    set s := sB σ ξ
    set z := riemannZeta s
    set X₂ : ℂ := z * (D ν N s - z⁻¹)
    set X₃ : ℂ := z * D ν N 1
    have halg : (1 + z * (D ν N 1 - D ν N s)) / s = X₃ / s - X₂ / s := by
      rw [div_sub_div_same]
      congr 1
      simp only [X₂, X₃]
      rw [mul_sub z (D ν N s), mul_inv_cancel₀ hzξ]
      ring
    have hwB : s = wB b (σ - b) (2 * π * ξ) := by
      apply Complex.ext
      · simp [s, sB, wB]
      · simp [s, sB, wB]
    have h2 : ‖D ν N s - z⁻¹‖ ≤ C₂ * N ^ (-e₂) * (1 + |2 * π * ξ|) ^ (1 / 8 : ℝ) := by
      simp only [z]; rw [hwB]; exact hsm N hN1 (2 * π * ξ)
    have hu : 0 < 1 + |2 * π * ξ| := by positivity
    have hX₂ : ‖X₂‖ ≤ C₁ * C₂ * N ^ (-e₂) * (1 + |2 * π * ξ|) ^ (3 / 16 : ℝ) := by
      rw [norm_mul]
      calc ‖z‖ * ‖D ν N s - z⁻¹‖ ≤
            (C₁ * (1 + |2 * π * ξ|) ^ (1 / 16 : ℝ)) *
              (C₂ * N ^ (-e₂) * (1 + |2 * π * ξ|) ^ (1 / 8 : ℝ)) :=
            mul_le_mul (hζξ ξ) h2 (norm_nonneg _) (by positivity)
        _ = C₁ * C₂ * N ^ (-e₂) *
              ((1 + |2 * π * ξ|) ^ (1 / 16 : ℝ) * (1 + |2 * π * ξ|) ^ (1 / 8 : ℝ)) := by ring
        _ = _ := by rw [← Real.rpow_add hu]; norm_num
    have hX₃ : ‖X₃‖ ≤ C₁ * (C₃ * N ^ (-e₃)) * (1 + |2 * π * ξ|) ^ (1 / 16 : ℝ) := by
      rw [norm_mul]
      calc ‖z‖ * ‖D ν N 1‖ ≤ (C₁ * (1 + |2 * π * ξ|) ^ (1 / 16 : ℝ)) * (C₃ * N ^ (-e₃)) :=
            mul_le_mul (hζξ ξ) hD1 (norm_nonneg _) (by positivity)
        _ = _ := by ring
    have b₂ := sq_div_le_B hσ0 hX₂
    have b₃ := sq_div_le_B hσ0 hX₃
    rw [show 2 * (3 / 16 : ℝ) - 2 = -(13 / 8) by norm_num] at b₂
    rw [show 2 * (1 / 16 : ℝ) - 2 = -(15 / 8) by norm_num] at b₃
    rw [halg]
    have hsq : ‖X₃ / s - X₂ / s‖ ^ 2 ≤ 2 * (‖X₂ / s‖ ^ 2 + ‖X₃ / s‖ ^ 2) := by
      have h := norm_sub_le (X₃ / s) (X₂ / s)
      have h0 := norm_nonneg (X₃ / s - X₂ / s)
      nlinarith [sq_nonneg (‖X₃ / s‖ - ‖X₂ / s‖)]
    refine hsq.trans ?_
    simp only [hmf]
    gcongr
  have hw₂ := (integrable_weight (r := 13 / 8) (by norm_num)).const_mul
    (A₀ * (C₁ * C₂ * N ^ (-e₂)) ^ 2)
  have hw₃ := (integrable_weight (r := 15 / 8) (by norm_num)).const_mul
    (A₀ * (C₁ * (C₃ * N ^ (-e₃))) ^ 2)
  have hmint : Integrable mf := (hw₂.add hw₃).const_mul 2
  have hint_m : ∫ ξ, mf ξ = 2 * (A₀ * (C₁ * C₂ * N ^ (-e₂)) ^ 2 * J₂ +
      A₀ * (C₁ * (C₃ * N ^ (-e₃))) ^ 2 * J₃) := by
    have e1 := integral_add hw₂ hw₃
    simp only [hmf]
    rw [integral_const_mul, e1, integral_const_mul, integral_const_mul]
  have hp₂ : (N ^ (-e₂)) ^ 2 = N ^ (-(2 * e₂)) := sq_rpow_neg hN0 _
  have hp₃ : (N ^ (-e₃)) ^ 2 = N ^ (-(2 * e₃)) := sq_rpow_neg hN0 _
  have hp₂' : N ^ (-(2 * e₂)) ≤ N ^ (-(2 * (σ - b) - η)) :=
    Real.rpow_le_rpow_of_exponent_le hN1 (by rw [he₂]; linarith)
  have hp₃' : N ^ (-(2 * e₃)) ≤ N ^ (-(2 * (σ - b) - η)) :=
    Real.rpow_le_rpow_of_exponent_le hN1 (by rw [he₃]; linarith)
  calc (∫ ξ : ℝ, ‖∫ x in Ioc (0 : ℝ) 1, g x * (x : ℂ) ^ (sB σ ξ - 1)‖ ^ 2) ≤ ∫ ξ, mf ξ :=
        integral_mono_of_nonneg (ae_of_all _ fun ξ => by positivity) hmint (ae_of_all _ hpt)
    _ = 2 * (A₀ * (C₁ * C₂) ^ 2 * J₂ * (N ^ (-e₂)) ^ 2 +
          A₀ * (C₁ * C₃) ^ 2 * J₃ * (N ^ (-e₃)) ^ 2) := by rw [hint_m]; ring
    _ ≤ 2 * (A₀ * (C₁ * C₂) ^ 2 * J₂ * N ^ (-(2 * (σ - b) - η)) +
          A₀ * (C₁ * C₃) ^ 2 * J₃ * N ^ (-(2 * (σ - b) - η))) := by
        rw [hp₂, hp₃]; gcongr
    _ = _ := by ring

/-- **Weighted Nyman–Beurling rate with exponent `2(σ − b) − η`.** Given no zeros of ζ right of `b`
(`1/2 ≤ b < 1`), `b < σ < 1` and `η > 0`: for every `M ≥ 1` there are `c : Fin M → ℂ` with `∑ c_k/(k+1) = 0` and
`∫₀¹ |1 − ∑_{k<M} c_k {1/((k+1)x)}|² x^{2σ−1} dx ≤ C M^{−(2(σ−b) − η)}`. -/
theorem nymanWeighted_rate_sharp {b : ℝ} (hH : ZeroFreeRight b) (hb₀ : 1 / 2 ≤ b) (hb₁ : b < 1)
    {σ : ℝ} (hbσ : b < σ) (hσ1 : σ < 1) {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ M : ℕ, 1 ≤ M → ∃ c : Fin M → ℂ,
      ∑ k : Fin M, c k * ((1 / ((k : ℝ) + 1) : ℝ) : ℂ) = 0 ∧
      ∫ x in Ioc (0 : ℝ) 1,
        ‖1 - ∑ k : Fin M, c k * ((Int.fract ((1 / ((k : ℝ) + 1)) / x) : ℝ) : ℂ)‖ ^ 2 *
          x ^ (2 * σ - 1) ≤ C * (M : ℝ) ^ (-(2 * (σ - b) - η)) := by
  obtain ⟨C, hC0, hC⟩ := nymanWeighted_rate_sharp_N hH hb₀ hb₁ hbσ hσ1 hη
  have hσ0 : 0 < σ := by linarith
  set e : ℝ := 2 * (σ - b) - η with he
  have he2 : e ≤ 2 := by rw [he]; linarith
  refine ⟨max (C * 3 ^ e) (4 / σ), le_max_of_le_right (by positivity), fun M hM => ?_⟩
  have hM0 : (0 : ℝ) < M := by exact_mod_cast hM
  rcases le_or_gt 3 M with h3 | h3
  · have hN1 : (1 : ℝ) ≤ M / 3 := by
      rw [le_div_iff₀ (by norm_num)]; exact_mod_cast (by omega : 1 * 3 ≤ M)
    obtain ⟨n, c, hn, hsum, hint⟩ := hC (M / 3) hN1
    have hnM : n = M := by
      rw [hn, Mn, show 3 * ((M : ℝ) / 3) = M by ring, Nat.ceil_natCast]
    subst hnM
    refine ⟨c, hsum, hint.trans ?_⟩
    rw [Real.div_rpow hM0.le (by norm_num), Real.rpow_neg (by positivity),
      Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 3)]
    have hn0 : 0 < (n : ℝ) ^ e := by positivity
    have h3p : 0 < (3 : ℝ) ^ e := by positivity
    have heq : C * (((n : ℝ) ^ e)⁻¹ / ((3 : ℝ) ^ e)⁻¹) = C * 3 ^ e * ((n : ℝ) ^ e)⁻¹ := by
      field_simp
    rw [heq]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  · refine ⟨0, by simp, ?_⟩
    have hint : ∫ x in Ioc (0 : ℝ) 1, ‖1 - ∑ k : Fin M, (0 : Fin M → ℂ) k *
        ((Int.fract ((1 / ((k : ℝ) + 1)) / x) : ℝ) : ℂ)‖ ^ 2 * x ^ (2 * σ - 1) = 1 / (2 * σ) := by
      simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, sub_zero, norm_one, one_pow,
        one_mul]
      rw [← intervalIntegral.integral_of_le zero_le_one,
        integral_rpow (Or.inl (by linarith))]
      rw [show 2 * σ - 1 + 1 = 2 * σ by ring, Real.one_rpow,
        Real.zero_rpow (by linarith)]
      ring
    rw [hint]
    have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
    have hMle : (M : ℝ) ≤ 2 := by exact_mod_cast (by omega : M ≤ 2)
    have hMp : (M : ℝ) ^ (-e) ≥ 1 / 4 := by
      have h1 : (M : ℝ) ^ (-(2 : ℝ)) ≤ (M : ℝ) ^ (-e) :=
        Real.rpow_le_rpow_of_exponent_le hM1 (by linarith)
      have h2 : (2 : ℝ) ^ (-(2 : ℝ)) ≤ (M : ℝ) ^ (-(2 : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos hM0 hMle (by norm_num)
      have h3 : (2 : ℝ) ^ (-(2 : ℝ)) = 1 / 4 := by
        rw [Real.rpow_neg (by norm_num), Real.rpow_two]; norm_num
      rw [h3] at h2
      linarith
    calc 1 / (2 * σ) = (4 / σ) * (1 / 8) := by field_simp <;> ring
      _ ≤ (4 / σ) * (1 / 4) := mul_le_mul_of_nonneg_left (by norm_num) (by positivity)
      _ ≤ max (C * 3 ^ e) (4 / σ) * (M : ℝ) ^ (-e) :=
          mul_le_mul (le_max_right _ _) hMp (by norm_num) (by positivity)

/-- **Sharp rate on every line `bLiu < σ < 1`**, given Liu's half-plane: exponent `2(σ − bLiu) − η`. -/
theorem nymanWeighted_rate_sharp_of_liu (H : QuasiRH.LiuHalfPlane) {σ : ℝ}
    (hbσ : QuasiRH.bLiu < σ) (hσ1 : σ < 1) {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ M : ℕ, 1 ≤ M → ∃ c : Fin M → ℂ,
      ∑ k : Fin M, c k * ((1 / ((k : ℝ) + 1) : ℝ) : ℂ) = 0 ∧
      ∫ x in Ioc (0 : ℝ) 1,
        ‖1 - ∑ k : Fin M, c k * ((Int.fract ((1 / ((k : ℝ) + 1)) / x) : ℝ) : ℂ)‖ ^ 2 *
          x ^ (2 * σ - 1) ≤ C * (M : ℝ) ^ (-(2 * (σ - QuasiRH.bLiu) - η)) :=
  nymanWeighted_rate_sharp (QuasiRH.zeroFreeRight_of_liu H) (by norm_num [QuasiRH.bLiu])
    (by norm_num [QuasiRH.bLiu]) hbσ hσ1 hη

/-- **Sharp rate on every line `7/8 < σ < 1`**, given the OpenAI quasi-RH half-plane. -/
theorem nymanWeighted_rate_sharp_of_oai (H : QuasiRH.OAIQuasiRH) {σ : ℝ} (hbσ : 7 / 8 < σ)
    (hσ1 : σ < 1) {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ M : ℕ, 1 ≤ M → ∃ c : Fin M → ℂ,
      ∑ k : Fin M, c k * ((1 / ((k : ℝ) + 1) : ℝ) : ℂ) = 0 ∧
      ∫ x in Ioc (0 : ℝ) 1,
        ‖1 - ∑ k : Fin M, c k * ((Int.fract ((1 / ((k : ℝ) + 1)) / x) : ℝ) : ℂ)‖ ^ 2 *
          x ^ (2 * σ - 1) ≤ C * (M : ℝ) ^ (-(2 * (σ - 7 / 8) - η)) :=
  nymanWeighted_rate_sharp (QuasiRH.zeroFreeRight_of_oai H) (by norm_num) (by norm_num) hbσ hσ1 hη

end LeanClassics.NymanExponent
