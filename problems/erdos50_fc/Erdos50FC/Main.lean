import Erdos50FC.AtE

/-!
# Erdős #50 holds at every point of `E = {φ(m)/m}` (rung R1)

`Erdos50.AtE.no_deriv_at_totient_ratio`: for every `f` with `IsDistributionOfPhiRatio f` and every `m ≥ 1`,
there is no `y` (positive or not) with `HasDerivWithinAt f y (Icc 0 1) (φ m / m)`.

`Erdos50.AtE.erdos_50_on_E` restates it in the shape of formal-conjectures' open `erdos_50`, restricted to
`x ∈ E`.
-/

open Filter Set Finset Real Topology
open scoped Nat

namespace Erdos50
namespace AtE

/-- Mertens' third theorem in the form used here: eventually `∏_{p ≤ x} (1 − 1/p) ≥ 1/(C log x)`. -/
lemma eventually_rho_ge :
    ∀ᶠ x : ℝ in atTop, 1 / ((Real.exp Real.eulerMascheroniConstant + 1) * Real.log x) ≤
      rho ⌊x⌋₊ := by
  have hM := LeanClassics.MertensThird.tendsto_prod_div_log
  have h1 := hM.eventually (gt_mem_nhds (lt_add_one (Real.exp Real.eulerMascheroniConstant)))
  filter_upwards [h1, eventually_gt_atTop (Real.exp 1)] with x hx hxe
  have hlog : 0 < Real.log x := Real.log_pos (by linarith [Real.add_one_le_exp (1 : ℝ)])
  set Q := ∏ p ∈ Finset.Icc 0 ⌊x⌋₊ with p.Prime, (1 - 1 / (p : ℝ))⁻¹
  have hQ0 : 0 < Q := Finset.prod_pos fun p hp => by
    have := (Finset.mem_filter.mp hp).2.one_lt
    have : (1 : ℝ) / p < 1 := by rw [div_lt_one (by positivity)]; exact_mod_cast this
    exact inv_pos.mpr (by linarith)
  have hrho : rho ⌊x⌋₊ = Q⁻¹ := by
    rw [rho, primesTo, ← Finset.prod_inv_distrib]
    simp only [inv_inv]
  rw [hrho, one_div]
  apply inv_anti₀ hQ0
  rw [div_lt_iff₀ hlog] at hx
  linarith

/-- **R1.** `f` has no derivative within `Icc 0 1` at any `t = φ(m)/m`, `m ≥ 1`. -/
theorem no_deriv_at_totient_ratio (f : ℝ → ℝ) (hf : IsDistributionOfPhiRatio f) {m : ℕ} (hm : 0 < m) :
    ¬ ∃ y : ℝ, HasDerivWithinAt f y (Set.Icc 0 1) ((φ m : ℝ) / m) := by
  rintro ⟨y, hy⟩
  set t : ℝ := (φ m : ℝ) / m with ht_def
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have ht0 : 0 ≤ t := by positivity
  have ht1 : t ≤ 1 := by rw [div_le_one hm']; exact_mod_cast Nat.totient_le m
  set Cm := Real.exp Real.eulerMascheroniConstant + 1 with hCm
  have hCm0 : 0 < Cm := by positivity
  set B := 2 * Cm * (m * (|y| + 1) + 4) with hB
  have hB0 : 0 < B := by positivity
  -- (1) the derivative bounds the left increment: f t − f(t(1 − ε)) ≤ ε(|y| + 1)
  have hderiv : ∀ᶠ ε in 𝓝[>] (0 : ℝ), f t - f (t * (1 - ε)) ≤ ε * (|y| + 1) := by
    have ho := (hasDerivWithinAt_iff_isLittleO.mp hy).def (zero_lt_one' ℝ)
    have hmap : Tendsto (fun ε : ℝ => t * (1 - ε)) (𝓝[>] 0) (𝓝[Set.Icc 0 1] t) := by
      apply tendsto_nhdsWithin_iff.mpr
      constructor
      · have : Tendsto (fun ε : ℝ => t * (1 - ε)) (𝓝 0) (𝓝 (t * (1 - 0))) :=
          (continuous_const.mul (continuous_const.sub continuous_id)).tendsto 0
        simpa using this.mono_left nhdsWithin_le_nhds
      · filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with ε hε
        exact ⟨mul_nonneg ht0 (by linarith [hε.2]), by nlinarith [hε.1, hε.2]⟩
    filter_upwards [hmap.eventually ho, Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with ε hε hε01
    simp only [one_mul, Real.norm_eq_abs, smul_eq_mul] at hε
    have hd : t * (1 - ε) - t = -(t * ε) := by ring
    rw [hd, abs_neg, abs_of_nonneg (mul_nonneg ht0 hε01.1.le)] at hε
    have h1 := (abs_le.mp hε).1
    have h2 : t * ε * y ≤ t * ε * |y| :=
      mul_le_mul_of_nonneg_left (le_abs_self y) (mul_nonneg ht0 hε01.1.le)
    have h3 : t * ε * (|y| + 1) ≤ ε * (|y| + 1) := by
      have hprod : 0 ≤ ε * (|y| + 1) * (1 - t) :=
        mul_nonneg (mul_nonneg hε01.1.le (by positivity)) (sub_nonneg.mpr ht1)
      nlinarith [hprod]
    have h1' : f t - f (t * (1 - ε)) ≤ t * ε + t * ε * y := by
      have : f (t * (1 - ε)) - f t - -(t * ε) * y = f (t * (1 - ε)) - f t + t * ε * y := by ring
      rw [this] at h1
      linarith
    nlinarith
  -- (2) ε log(1/ε) → 0
  have hg : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε * Real.log ε⁻¹ * B < 1 := by
    have hc : Tendsto (fun ε : ℝ => ε * Real.log ε) (𝓝[>] 0) (𝓝 0) := by
      have := Real.continuous_mul_log.tendsto 0
      simpa using this.mono_left nhdsWithin_le_nhds
    have : Tendsto (fun ε : ℝ => ε * Real.log ε⁻¹ * B) (𝓝[>] 0) (𝓝 0) := by
      have h := (hc.neg).mul_const B
      simp only [neg_zero, zero_mul] at h
      refine h.congr fun ε => ?_
      rw [Real.log_inv]; ring
    exact this.eventually (gt_mem_nhds one_pos)
  -- (3) x = ε⁻² → ∞
  have hx : Tendsto (fun ε : ℝ => ε⁻¹ ^ 2) (𝓝[>] 0) atTop :=
    (tendsto_pow_atTop two_ne_zero).comp tendsto_inv_nhdsGT_zero
  have hmert := hx.eventually eventually_rho_ge
  have hbig := hx.eventually (eventually_ge_atTop ((m : ℝ) + 2))
  -- combine and pick one ε
  obtain ⟨ε, hdε, hgε, hmε, hbε, hε01⟩ :=
    (hderiv.and (hg.and (hmert.and (hbig.and (Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)))))).exists
  set x := ε⁻¹ ^ 2 with hxdef
  set Y := ⌊x⌋₊
  have hε0 := hε01.1
  have hε1 := hε01.2
  have hx2 : 2 ≤ x := by
    have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    linarith
  have hYx : x - 1 ≤ (Y : ℝ) := by
    have := Nat.lt_floor_add_one x; linarith
  have hmY : m ≤ Y := by
    apply Nat.le_floor
    linarith
  have hY1 : 1 ≤ Y := by
    apply Nat.le_floor; push_cast; linarith
  have hYpos : (0 : ℝ) < Y := by exact_mod_cast hY1
  have hεx : ε * x = ε⁻¹ := by
    simp only [hxdef]; field_simp
  -- 2/(εY) ≤ 4ε
  have hsmall : 2 / (ε * Y) ≤ 4 * ε := by
    rw [div_le_iff₀ (by positivity)]
    have hY2 : x / 2 ≤ (Y : ℝ) := by linarith
    have : ε * (x / 2) ≤ ε * Y := mul_le_mul_of_nonneg_left hY2 hε0.le
    have hεx' : ε * ε * x = 1 := by
      rw [mul_assoc, hεx, mul_inv_cancel₀ hε0.ne']
    nlinarith
  -- log x = 2 log ε⁻¹ > 0
  have hL : Real.log x = 2 * Real.log ε⁻¹ := by
    simp only [hxdef]; rw [Real.log_pow]; push_cast; ring
  have hL0 : 0 < Real.log ε⁻¹ := Real.log_pos (one_lt_inv_iff₀.mpr ⟨hε0, hε1⟩)
  have hρ : 1 / (Cm * (2 * Real.log ε⁻¹)) ≤ rho Y := by
    rw [← hL]; exact hmε
  have hρ' : 1 ≤ rho Y * (2 * Cm * Real.log ε⁻¹) := by
    rw [div_le_iff₀ (by positivity)] at hρ
    linarith
  -- the spike hypothesis 2/(εY) ≤ ρ
  have hg' : ε * Real.log ε⁻¹ * (8 * Cm) < 1 := by
    have : 8 * Cm ≤ B := by
      simp only [hB]
      have : (0 : ℝ) ≤ m * (|y| + 1) := by positivity
      nlinarith
    have hpos : 0 ≤ ε * Real.log ε⁻¹ := by positivity
    nlinarith
  have ha : 2 / (ε * Y) ≤ rho Y := by
    refine hsmall.trans ?_
    -- 4ε ≤ ρ since 4ε · 2 Cm log ε⁻¹ < 1 ≤ ρ · 2 Cm log ε⁻¹
    have hK : 0 < 2 * Cm * Real.log ε⁻¹ := by positivity
    by_contra hlt
    push_neg at hlt
    have : rho Y * (2 * Cm * Real.log ε⁻¹) < 4 * ε * (2 * Cm * Real.log ε⁻¹) :=
      mul_lt_mul_of_pos_right hlt hK
    nlinarith
  -- the spike
  have hsp := spike f hf hm hε0 hε1.le hmY hY1 ha
  -- contradiction
  have hchain : rho Y ≤ m * (ε * (|y| + 1)) + 4 * ε := by
    have h := hsp.trans hdε
    rw [div_le_iff₀ hm'] at h
    nlinarith
  have hK : 0 < 2 * Cm * Real.log ε⁻¹ := by positivity
  have : 1 ≤ (m * (ε * (|y| + 1)) + 4 * ε) * (2 * Cm * Real.log ε⁻¹) :=
    hρ'.trans (mul_le_mul_of_nonneg_right hchain hK.le)
  have heq : (m * (ε * (|y| + 1)) + 4 * ε) * (2 * Cm * Real.log ε⁻¹) = ε * Real.log ε⁻¹ * B := by
    simp only [hB]; ring
  linarith

/-- **R1, in the shape of formal-conjectures' `erdos_50`**, for `x` in `E = {φ(m)/m : m ≥ 1}`. -/
theorem erdos_50_on_E : ∀ᵉ (f : ℝ → ℝ) (hf : IsDistributionOfPhiRatio f),
    ¬∃ x ∈ Set.Icc (0 : ℝ) 1, (∃ m : ℕ, 0 < m ∧ x = (φ m : ℝ) / m) ∧
      ∃ y > 0, HasDerivWithinAt f y (Set.Icc 0 1) x := by
  intro f hf
  rintro ⟨x, -, ⟨m, hm, rfl⟩, y, -, hy⟩
  exact no_deriv_at_totient_ratio f hf hm ⟨y, hy⟩

end AtE
end Erdos50
