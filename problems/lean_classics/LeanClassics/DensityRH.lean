import LeanClassics.ZeroDensity
import LeanClassics.Corollaries

/-!
# RH implies the density hypothesis

`Density.Nsigma σ T₁ T₂` counts, with multiplicity, the nontrivial zeros `ρ` of `ζ` with
`T₁ < Im ρ ≤ T₂` and `Re ρ ≥ σ` (zeta23's `zerosIn` and `zeroMult`, i.e. Mathlib's `riemannZeta`
and `analyticOrderAt`).

* `re_eq_half_of_mem_zerosIn`: under RH every nontrivial zero has real part `1/2`.
* `Nsigma_eq_zero_of_riemannHypothesis`: under RH, `N(σ; T₁, T₂) = 0` for every `σ > 1/2`.
* `Nsigma_half_eq_Ncount_of_riemannHypothesis`: under RH, `N(1/2; T₁, T₂) = N(T₁, T₂)`.
* `densityHypothesis_of_riemannHypothesis`: **RH ⇒ the density hypothesis** in the form
  `N(σ; 0, T) = O(T^{2(1−σ)+ε})` as `T → ∞`, for every `σ ≥ 1/2` and every `ε > 0`. For `σ > 1/2` the
  count is identically zero; at `σ = 1/2` it is `N(0, T) ~ (T/2π) log T` (`RvM.zeroCount_isEquivalent`),
  which is `O(T^{1+ε})`.

This is the trivial direction. The Lindelöf ⇒ density hypothesis implication is not in this file.
-/

open Filter Asymptotics
open Zeta23

noncomputable section

namespace LeanClassics.Density

/-- Under RH every nontrivial zero `ρ` (`ζ(ρ) = 0`, `0 < Re ρ < 1`) has `Re ρ = 1/2`. -/
lemma re_eq_half_of_isNontrivialZero (hRH : RiemannHypothesis) {ρ : ℂ} (hρ : IsNontrivialZero ρ) :
    ρ.re = 1 / 2 := by
  refine hRH ρ hρ.1 ?_ ?_
  · rintro ⟨n, hn⟩
    have := congrArg Complex.re hn
    simp at this
    have := hρ.2.1
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  · intro h; have := hρ.2.2; rw [h] at this; simp at this

/-- **Under RH, `N(σ; T₁, T₂) = 0` for every `σ > 1/2`.** -/
theorem Nsigma_eq_zero_of_riemannHypothesis (hRH : RiemannHypothesis) {σ : ℝ} (hσ : 1 / 2 < σ)
    (T₁ T₂ : ℝ) : Nsigma σ T₁ T₂ = 0 := by
  have hempty : zerosIn T₁ T₂ ∩ {ρ | σ ≤ ρ.re} = ∅ := by
    ext ρ
    simp only [Set.mem_inter_iff, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_and,
      not_le]
    intro hρ
    rw [re_eq_half_of_isNontrivialZero hRH hρ.1]
    exact hσ
  unfold Nsigma
  rw [hempty, finsum_mem_empty]

/-- Under RH, `N(1/2; T₁, T₂) = N(T₁, T₂)`: every zero in the window has `Re ρ ≥ 1/2`. -/
theorem Nsigma_half_eq_Ncount_of_riemannHypothesis (hRH : RiemannHypothesis) (T₁ T₂ : ℝ) :
    Nsigma (1 / 2) T₁ T₂ = Ncount T₁ T₂ := by
  have hset : zerosIn T₁ T₂ ∩ {ρ | (1 / 2 : ℝ) ≤ ρ.re} = zerosIn T₁ T₂ := by
    refine Set.inter_eq_left.mpr fun ρ hρ => ?_
    show (1 / 2 : ℝ) ≤ ρ.re
    rw [re_eq_half_of_isNontrivialZero hRH hρ.1]
  unfold Nsigma
  rw [hset]
  rfl

/-- `N(0, T) = O(T^{1+ε})` for every `ε > 0` (unconditional, from `N(0,T) ~ (T/2π) log T`). -/
lemma Ncount_isBigO_rpow {ε : ℝ} (hε : 0 < ε) :
    (fun T : ℝ => (Ncount 0 T : ℝ)) =O[atTop] fun T : ℝ => T ^ (1 + ε) := by
  have hset : ∀ T : ℝ, (∑ᶠ ρ ∈ {ρ : ℂ | riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ 0 < ρ.im ∧ ρ.im ≤ T},
      (analyticOrderAt riemannZeta ρ).toNat) = Ncount 0 T := by
    intro T
    have : {ρ : ℂ | riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ 0 < ρ.im ∧ ρ.im ≤ T} = zerosIn 0 T := by
      ext ρ; simp only [zerosIn, IsNontrivialZero, Set.mem_ofPred_eq, and_assoc]
    rw [this]; rfl
  have hN := RvM.zeroCount_isEquivalent.isBigO
  simp only [hset] at hN
  refine hN.trans ?_
  have hlog : Real.log =O[atTop] fun T : ℝ => T ^ ε := (isLittleO_log_rpow_atTop hε).isBigO
  have hprod := (isBigO_refl (fun T : ℝ => T / (2 * Real.pi)) atTop).mul hlog
  refine hprod.trans ?_
  have hT : (fun T : ℝ => T / (2 * Real.pi)) =O[atTop] fun T : ℝ => T :=
    (isBigO_refl (fun T : ℝ => T) atTop).const_mul_left (1 / (2 * Real.pi)) |>.congr_left
      fun T => by ring
  refine (hT.mul (isBigO_refl (fun T : ℝ => T ^ ε) atTop)).trans ?_
  refine (isBigO_refl (fun T : ℝ => T ^ (1 + ε)) atTop).congr' ?_ (Eventually.of_forall fun _ => rfl)
  filter_upwards [eventually_gt_atTop 0] with T hT0
  rw [Real.rpow_add hT0, Real.rpow_one]

/-- **RH ⇒ the density hypothesis**: for every `σ ≥ 1/2` and `ε > 0`,
`N(σ; 0, T) = O(T^{2(1−σ)+ε})` as `T → ∞`. -/
theorem densityHypothesis_of_riemannHypothesis (hRH : RiemannHypothesis) {σ : ℝ} (hσ : 1 / 2 ≤ σ)
    {ε : ℝ} (hε : 0 < ε) :
    (fun T : ℝ => (Nsigma σ 0 T : ℝ)) =O[atTop] fun T : ℝ => T ^ (2 * (1 - σ) + ε) := by
  rcases hσ.lt_or_eq with hσ | rfl
  · have : (fun T : ℝ => (Nsigma σ 0 T : ℝ)) = fun _ => 0 := by
      funext T; rw [Nsigma_eq_zero_of_riemannHypothesis hRH hσ]; simp
    rw [this]
    exact isBigO_zero _ _
  · have e : (2 * (1 - 1 / 2) + ε : ℝ) = 1 + ε := by ring
    rw [e]
    refine (Ncount_isBigO_rpow hε).congr_left fun T => ?_
    rw [Nsigma_half_eq_Ncount_of_riemannHypothesis hRH]

end LeanClassics.Density
