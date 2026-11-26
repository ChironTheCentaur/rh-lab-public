/-
**The Nyman exponent on one line determines Θ, unconditionally.** Let `Θ = zeroAbscissa` be the supremum of the
real parts of the zeros of ζ (`Abscissa.zeroAbscissa`). For EVERY line `Θ < σ < 1`, with no hypothesis:

* `nymanWeighted_exponent_exact_zeroAbscissa`: for every `η > 0` the best weighted Nyman distance with `M`
  dilations lies between `κ M^{−(2(σ − Θ) + η)}` (every admissible `c`) and `C M^{−(2(σ − Θ) − η)}` (some `c`);
* `tendsto_log_nymanMin`: `log d_M(σ)² / log M → −2(σ − Θ)` as `M → ∞`, where `d_M(σ)² = nymanMin σ M` is the
  infimum of the weighted distance over admissible coefficient vectors;
* `zeroAbscissa_eq_of_tendsto`: so the limit on any one line `σ ∈ (Θ, 1)` determines `Θ = σ + L/2`.

This is `NymanLower.nymanWeighted_exponent_exact` at `b := Θ`. Its hypotheses are discharged here:
`ZeroFreeRight Θ` (`Abscissa.zeroFreeRight_zeroAbscissa`), `1/2 ≤ Θ` (`Abscissa.half_le_zeroAbscissa`), `Θ < 1`
(from `Θ < σ < 1`), and the sup property `hsup` (`exists_zero_re_gt_zeroAbscissa_sub`: if no zero had real part in
`(Θ − δ, 1)`, ζ would be zero-free right of `Θ − δ`, against the definition of Θ as an infimum).

Scope. The statements quantify over `σ ∈ (Θ, 1)`; if `Θ = 1` that range is empty and they say nothing. Any proved
zero-free half-plane `Re s > b₀` with `b₀ < 1` makes the range contain `(b₀, 1)`; no such input is used or assumed
in this file. No named Prop hypothesis is needed and none is used.
-/
import LeanClassics.Abscissa
import LeanClassics.NymanLower

open Complex Real Set Filter Topology MeasureTheory

noncomputable section

namespace LeanClassics.NymanTheta

open LeanClassics.SBMGen (ZeroFreeRight)
open LeanClassics.Abscissa (zeroAbscissa zeroFreeRight_iff_zeroAbscissa_le zeroFreeRight_zeroAbscissa
  half_le_zeroAbscissa)

/-! ### 1. The sup property of Θ -/

/-- **Zeros come arbitrarily close to Θ from the left**: for every `δ > 0` there is a zero `ρ` of ζ with
`Θ − δ < Re ρ < 1`. -/
theorem exists_zero_re_gt_zeroAbscissa_sub {δ : ℝ} (hδ : 0 < δ) :
    ∃ ρ : ℂ, riemannZeta ρ = 0 ∧ zeroAbscissa - δ < ρ.re ∧ ρ.re < 1 := by
  by_contra h
  push Not at h
  have hz : ZeroFreeRight (zeroAbscissa - δ) := by
    intro s hs
    by_contra hlt
    push Not at hlt
    exact riemannZeta_ne_zero_of_one_le_re (h s hs hlt) hs
  have := (zeroFreeRight_iff_zeroAbscissa_le _).mp hz
  linarith

/-! ### 2. The exact exponent at b = Θ, unconditional -/

/-- **The exact Nyman exponent at Θ, with no hypothesis.** For every `σ` with `Θ < σ < 1` and every `η > 0` there
are `κ > 0` and `C ≥ 0` such that for every `M ≥ 1`: SOME admissible `c` has weighted distance at most
`C M^{−(2(σ − Θ) − η)}`, and EVERY admissible `c` has weighted distance at least `κ M^{−(2(σ − Θ) + η)}`. -/
theorem nymanWeighted_exponent_exact_zeroAbscissa {σ : ℝ} (hΘσ : zeroAbscissa < σ) (hσ1 : σ < 1)
    {η : ℝ} (hη : 0 < η) :
    ∃ κ : ℝ, 0 < κ ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ M : ℕ, 1 ≤ M →
      (∃ c : Fin M → ℂ, ∑ k : Fin M, c k * ((1 / ((k : ℝ) + 1) : ℝ) : ℂ) = 0 ∧
        ∫ x in Ioc (0 : ℝ) 1,
          ‖1 - ∑ k : Fin M, c k * ((Int.fract ((1 / ((k : ℝ) + 1)) / x) : ℝ) : ℂ)‖ ^ 2 *
            x ^ (2 * σ - 1) ≤ C * (M : ℝ) ^ (-(2 * (σ - zeroAbscissa) - η))) ∧
      (∀ c : Fin M → ℂ, ∑ k : Fin M, c k * ((1 / ((k : ℝ) + 1) : ℝ) : ℂ) = 0 →
        κ * (M : ℝ) ^ (-(2 * (σ - zeroAbscissa) + η)) ≤
          ∫ x in Ioc (0 : ℝ) 1,
            ‖1 - ∑ k : Fin M, c k * ((Int.fract ((1 / ((k : ℝ) + 1)) / x) : ℝ) : ℂ)‖ ^ 2 *
              x ^ (2 * σ - 1)) :=
  NymanLower.nymanWeighted_exponent_exact zeroFreeRight_zeroAbscissa half_le_zeroAbscissa
    (hΘσ.trans hσ1) (fun _ hδ => exists_zero_re_gt_zeroAbscissa_sub hδ) hΘσ hσ1 hη

/-! ### 3. The best distance and its limit exponent -/

/-- The weighted Nyman distance `∫₀¹ |1 − ∑_{k<M} c_k {1/((k+1)x)}|² x^{2σ−1} dx` of a coefficient vector. -/
def nymanDist (σ : ℝ) {M : ℕ} (c : Fin M → ℂ) : ℝ :=
  ∫ x in Ioc (0 : ℝ) 1,
    ‖1 - ∑ k : Fin M, c k * ((Int.fract ((1 / ((k : ℝ) + 1)) / x) : ℝ) : ℂ)‖ ^ 2 * x ^ (2 * σ - 1)

/-- The best weighted Nyman distance `d_M(σ)²`: the infimum of `nymanDist σ c` over coefficient vectors
`c : Fin M → ℂ` with `∑ c_k/(k+1) = 0`. -/
def nymanMin (σ : ℝ) (M : ℕ) : ℝ :=
  sInf {d : ℝ | ∃ c : Fin M → ℂ, ∑ k : Fin M, c k * ((1 / ((k : ℝ) + 1) : ℝ) : ℂ) = 0 ∧ nymanDist σ c = d}

/-- **Two-sided bounds for the best distance.** For `Θ < σ < 1` and `η > 0`:
`κ M^{−(2(σ − Θ) + η)} ≤ d_M(σ)² ≤ C M^{−(2(σ − Θ) − η)}` for every `M ≥ 1`. -/
theorem nymanMin_bounds {σ : ℝ} (hΘσ : zeroAbscissa < σ) (hσ1 : σ < 1) {η : ℝ} (hη : 0 < η) :
    ∃ κ : ℝ, 0 < κ ∧ ∃ C : ℝ, ∀ M : ℕ, 1 ≤ M →
      κ * (M : ℝ) ^ (-(2 * (σ - zeroAbscissa) + η)) ≤ nymanMin σ M ∧
        nymanMin σ M ≤ C * (M : ℝ) ^ (-(2 * (σ - zeroAbscissa) - η)) := by
  obtain ⟨κ, hκ, C, -, h⟩ := nymanWeighted_exponent_exact_zeroAbscissa hΘσ hσ1 hη
  refine ⟨κ, hκ, C, fun M hM => ?_⟩
  obtain ⟨⟨c, hc, hcC⟩, hlow⟩ := h M hM
  have hne : {d : ℝ | ∃ c : Fin M → ℂ, ∑ k : Fin M, c k * ((1 / ((k : ℝ) + 1) : ℝ) : ℂ) = 0 ∧
      nymanDist σ c = d}.Nonempty := ⟨_, c, hc, rfl⟩
  have hlb : ∀ d ∈ {d : ℝ | ∃ c : Fin M → ℂ, ∑ k : Fin M, c k * ((1 / ((k : ℝ) + 1) : ℝ) : ℂ) = 0 ∧
      nymanDist σ c = d}, κ * (M : ℝ) ^ (-(2 * (σ - zeroAbscissa) + η)) ≤ d := by
    rintro _ ⟨c', hc', rfl⟩
    exact hlow c' hc'
  exact ⟨le_csInf hne hlb, (csInf_le ⟨_, hlb⟩ ⟨c, hc, rfl⟩).trans hcC⟩

/-- **The limit exponent on one line is `−2(σ − Θ)`, unconditionally**: for every `Θ < σ < 1`,
`log d_M(σ)² / log M → −2(σ − Θ)` as `M → ∞`. -/
theorem tendsto_log_nymanMin {σ : ℝ} (hΘσ : zeroAbscissa < σ) (hσ1 : σ < 1) :
    Tendsto (fun M : ℕ => Real.log (nymanMin σ M) / Real.log M) atTop
      (𝓝 (-(2 * (σ - zeroAbscissa)))) := by
  set a : ℝ := 2 * (σ - zeroAbscissa) with ha
  have hlog : Tendsto (fun M : ℕ => Real.log (M : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hsmall : ∀ K : ℝ, ∀ η : ℝ, 0 < η → ∀ᶠ M : ℕ in atTop,
      1 ≤ M ∧ 0 < Real.log (M : ℝ) ∧ |K| < η * Real.log (M : ℝ) := by
    intro K η hη
    have h0 : Tendsto (fun M : ℕ => |K| / Real.log (M : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hlog
    filter_upwards [eventually_ge_atTop 1, hlog.eventually_gt_atTop 0,
      h0.eventually (gt_mem_nhds hη)] with M hM hpos hK
    exact ⟨hM, hpos, (div_lt_iff₀ hpos).mp hK⟩
  rw [tendsto_order]
  constructor
  · intro a' ha'
    set η : ℝ := (-a - a') / 3 with hηdef
    have hη : 0 < η := by rw [hηdef]; linarith
    obtain ⟨κ, hκ, C, hb⟩ := nymanMin_bounds hΘσ hσ1 hη
    simp only [← ha] at hb
    filter_upwards [hsmall (Real.log κ) η hη] with M ⟨hM, hpos, hK⟩
    have hM0 : (0 : ℝ) < M := by exact_mod_cast hM
    have hlow := (hb M hM).1
    have hp : 0 < κ * (M : ℝ) ^ (-(a + η)) := mul_pos hκ (Real.rpow_pos_of_pos hM0 _)
    have hl : Real.log κ - (a + η) * Real.log M ≤ Real.log (nymanMin σ M) := by
      have := Real.log_le_log hp hlow
      rwa [Real.log_mul hκ.ne' (Real.rpow_pos_of_pos hM0 _).ne', Real.log_rpow hM0, neg_mul,
        ← sub_eq_add_neg] at this
    have hK' : -(η * Real.log M) < Real.log κ := by
      have := neg_abs_le (Real.log κ); linarith
    rw [lt_div_iff₀ hpos]
    have : 0 < (-a - 2 * η - a') * Real.log M := mul_pos (by rw [hηdef]; linarith) hpos
    nlinarith
  · intro a' ha'
    set η : ℝ := (a' + a) / 3 with hηdef
    have hη : 0 < η := by rw [hηdef]; linarith
    obtain ⟨κ, hκ, C, hb⟩ := nymanMin_bounds hΘσ hσ1 hη
    simp only [← ha] at hb
    have hκ' : (0 : ℝ) < κ := hκ
    filter_upwards [hsmall (Real.log C) η hη] with M ⟨hM, hpos, hK⟩
    have hM0 : (0 : ℝ) < M := by exact_mod_cast hM
    obtain ⟨hlow, hup⟩ := hb M hM
    have hmin : 0 < nymanMin σ M :=
      lt_of_lt_of_le (mul_pos hκ' (Real.rpow_pos_of_pos hM0 _)) hlow
    have hCp : 0 < C := by
      have h1 := lt_of_lt_of_le hmin hup
      by_contra hC
      push Not at hC
      have : C * (M : ℝ) ^ (-(a - η)) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg hC (Real.rpow_nonneg hM0.le _)
      linarith
    have hu : Real.log (nymanMin σ M) ≤ Real.log C - (a - η) * Real.log M := by
      have := Real.log_le_log hmin hup
      rwa [Real.log_mul hCp.ne' (Real.rpow_pos_of_pos hM0 _).ne', Real.log_rpow hM0, neg_mul,
        ← sub_eq_add_neg] at this
    have hK' : Real.log C < η * Real.log M := by
      have := le_abs_self (Real.log C); linarith
    rw [div_lt_iff₀ hpos]
    have : 0 < (a' + a - 2 * η) * Real.log M := mul_pos (by rw [hηdef]; linarith) hpos
    nlinarith

/-- **The exponent on any one line determines Θ.** If `Θ < σ < 1` and `log d_M(σ)² / log M → L`, then
`Θ = σ + L/2`. -/
theorem zeroAbscissa_eq_of_tendsto {σ L : ℝ} (hΘσ : zeroAbscissa < σ) (hσ1 : σ < 1)
    (hL : Tendsto (fun M : ℕ => Real.log (nymanMin σ M) / Real.log M) atTop (𝓝 L)) :
    zeroAbscissa = σ + L / 2 := by
  have := tendsto_nhds_unique hL (tendsto_log_nymanMin hΘσ hσ1)
  rw [this]; ring

end LeanClassics.NymanTheta
