import LeanClassics.SBound
import LeanClassics.S1Count
import Zeta23.GammaFacts.Complete

/-!
# Under RH, gaps between zeta zeros are `O(1 / log log T)`

Littlewood (1924), Titchmarsh §14.13: under RH there is `A` such that every window
`(T, T + A / log log T]` with `T` large contains the ordinate of a nontrivial zero.

Proof. `S(T₂) − S(T₁) = N(T₁, T₂) − ∫_{T₁}^{T₂} μ` at zero-free ordinates (the difference form of
`N(T) = θ(T)/π + 1 + S(T)`, `LeanClassics.S1.S_sub_S_eq`; our `S` is `S1.S` by definition), with `μ(t) = θ′(t)/π ≥ (1/2π) log(t/2π) − O(1/t²)` (zeta23's
`mu_stirling`). If the window `(T, T + h]` is zero-free, then on its upper half
`∫ μ ≥ (h/2) log T / (4π)` while `|S(T₂) − S(T₁)| ≤ 4C log T / log log T` (`SBound.S_bound`), so
`h ≤ 32πC / log log T`.
-/

open Complex Real Set MeasureTheory
open Zeta23 Zeta23.RvM

noncomputable section

namespace LeanClassics.SBound

/-- `SBound.S` is `S1.S` (the same definition). -/
lemma S_eq_S1 (T : ℝ) : S T = LeanClassics.S1.S T := rfl

/-- `S(T₂) − S(T₁) = N(T₁, T₂) − ∫_{T₁}^{T₂} μ` at zero-free ordinates `1 ≤ T₁ < T₂`
(`LeanClassics.S1.S_sub_S_eq`). -/
theorem S_sub_S_eq {T₁ T₂ : ℝ} (h1 : 1 ≤ T₁) (h12 : T₁ < T₂) (hg1 : GoodHeight T₁)
    (hg2 : GoodHeight T₂) :
    S T₂ - S T₁ = (Ncount T₁ T₂ : ℝ) - ∫ t in T₁..T₂, mu t :=
  LeanClassics.S1.S_sub_S_eq h1 h12 hg1 hg2

lemma zeta_ne_of_goodHeight {T : ℝ} (hg : GoodHeight T) : riemannZeta (1 / 2 + T * I) ≠ 0 := by
  intro h
  exact hg (1 / 2 + T * I) ⟨h, by norm_num, by norm_num⟩ (by simp)

/-- The ratio `log t / log log t` is at most `2 log T / log log T` on `[T, T + 1]`, `T ≥ e^e`. -/
lemma ratio_le {T t : ℝ} (hT : Real.exp (Real.exp 1) ≤ T) (ht : T ≤ t) (ht1 : t ≤ T + 1) :
    Real.log t / Real.log (Real.log t) ≤ 2 * (Real.log T / Real.log (Real.log T)) := by
  have hTpos : 0 < T := lt_of_lt_of_le (Real.exp_pos _) hT
  have hL : Real.exp 1 ≤ Real.log T := by
    rw [← Real.log_exp (Real.exp 1)]; exact Real.log_le_log (Real.exp_pos _) hT
  have hL0 : 0 < Real.log T := lt_of_lt_of_le (Real.exp_pos _) hL
  have hlam : 1 ≤ Real.log (Real.log T) := by
    rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos _) hL
  have hlt : Real.log T ≤ Real.log t := Real.log_le_log hTpos ht
  have hlam' : Real.log (Real.log T) ≤ Real.log (Real.log t) := Real.log_le_log hL0 hlt
  have hT1 : 1 ≤ T := le_trans (Real.one_le_exp (Real.exp_pos 1).le) hT
  have hup : Real.log t ≤ 2 * Real.log T := by
    have h1 : Real.log t ≤ Real.log (2 * T) := Real.log_le_log (by linarith) (by linarith)
    rw [Real.log_mul (by norm_num) hTpos.ne'] at h1
    have := Real.log_two_lt_d9
    have : (1 : ℝ) ≤ Real.exp 1 := Real.one_le_exp zero_le_one
    linarith
  have h0 : 0 ≤ Real.log t := by linarith
  calc Real.log t / Real.log (Real.log t) ≤ Real.log t / Real.log (Real.log T) :=
        div_le_div_of_nonneg_left h0 (by linarith) hlam'
    _ ≤ 2 * Real.log T / Real.log (Real.log T) := div_le_div_of_nonneg_right hup (by linarith)
    _ = _ := by ring

/-- `μ(t) ≥ log T / (4π)` for `t ≥ T ≥ 1` once `log T ≥ 2 log 2π + 4π|Cμ|`. -/
lemma mu_lower {Cμ : ℝ}
    (hCμ : ∀ τ : ℝ, 1 ≤ |τ| → |mu τ - 1 / (2 * Real.pi) * Real.log (|τ| / (2 * Real.pi))| ≤ Cμ / τ ^ 2)
    {T t : ℝ} (hT1 : 1 ≤ T) (hTt : T ≤ t)
    (hK : 2 * Real.log (2 * Real.pi) + 4 * Real.pi * |Cμ| ≤ Real.log T) :
    Real.log T / (4 * Real.pi) ≤ mu t := by
  have hTpos : 0 < T := by linarith
  have ht1 : 1 ≤ |t| := by rw [abs_of_pos (by linarith)]; linarith
  have h := hCμ t ht1
  rw [abs_of_pos (by linarith : (0 : ℝ) < t)] at h
  have hlt : Real.log T ≤ Real.log t := Real.log_le_log hTpos hTt
  have hlogdiv : Real.log (t / (2 * Real.pi)) = Real.log t - Real.log (2 * Real.pi) :=
    Real.log_div (by linarith) (by positivity)
  have ht2 : 1 ≤ t ^ 2 := by nlinarith
  have hCt : Cμ / t ^ 2 ≤ |Cμ| := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [le_abs_self Cμ, abs_nonneg Cμ]
  have habs := neg_abs_le (mu t - 1 / (2 * Real.pi) * Real.log (t / (2 * Real.pi)))
  rw [hlogdiv] at habs h
  have hpi := Real.pi_pos
  have key : Real.log T / (4 * Real.pi)
      ≤ 1 / (2 * Real.pi) * (Real.log t - Real.log (2 * Real.pi)) - |Cμ| := by
    rw [div_le_iff₀ (by positivity)]
    have e : (1 / (2 * Real.pi) * (Real.log t - Real.log (2 * Real.pi)) - |Cμ|) * (4 * Real.pi)
        = 2 * (Real.log t - Real.log (2 * Real.pi)) - 4 * Real.pi * |Cμ| := by
      field_simp; ring
    rw [e]
    nlinarith [abs_nonneg Cμ]
  linarith

/-- **Littlewood (1924): under RH, gaps between zeta zeros are `O(1/log log T)`.** There are
`A > 0` and `T₀` such that for every `T ≥ T₀` some nontrivial zero `ρ` of `ζ` has
`T < Im ρ ≤ T + A / log log T`. -/
theorem zero_gap (hRH : RiemannHypothesis) : ∃ A T₀ : ℝ, 0 < A ∧ ∀ T : ℝ, T₀ ≤ T →
    ∃ ρ : ℂ, riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ T < ρ.im ∧
      ρ.im ≤ T + A / Real.log (Real.log T) := by
  obtain ⟨C, T₁, hS⟩ := S_bound hRH
  obtain ⟨Cμ, hCμ⟩ := Zeta23.StirlingVert.mu_stirling
  have hμc : Continuous mu := mu_continuous gammaFacts
  set A : ℝ := 32 * Real.pi * (|C| + 1) with hA
  have hA0 : 0 < A := by positivity
  set K : ℝ := 2 * Real.log (2 * Real.pi) + 4 * Real.pi * |Cμ| + Real.exp A + Real.exp 1 + 1
    with hK
  refine ⟨A, max T₁ (Real.exp K), hA0, fun T hT => ?_⟩
  by_contra hno
  push Not at hno
  have hTT₁ : T₁ ≤ T := le_of_max_le_left hT
  have hTK : Real.exp K ≤ T := le_of_max_le_right hT
  have hTpos : 0 < T := lt_of_lt_of_le (Real.exp_pos _) hTK
  set L := Real.log T with hLdef
  have hLK : K ≤ L := by
    rw [hLdef, ← Real.log_exp K]; exact Real.log_le_log (Real.exp_pos _) hTK
  have hexpA : 0 < Real.exp A := Real.exp_pos _
  have hlog2pi : 0 ≤ Real.log (2 * Real.pi) := Real.log_nonneg (by nlinarith [Real.pi_gt_three])
  have hCμ0 : 0 ≤ 4 * Real.pi * |Cμ| := by positivity
  have hK1 : 1 + Real.exp A + Real.exp 1 ≤ K := by rw [hK]; linarith
  have he1 := Real.exp_pos 1
  have hL1 : 1 ≤ L := by linarith
  have hLe : Real.exp 1 ≤ L := by linarith
  have hTee : Real.exp (Real.exp 1) ≤ T := by
    rw [← Real.exp_log hTpos]; exact Real.exp_le_exp.mpr hLe
  set lam := Real.log L with hlam
  have hlamA : A ≤ lam := by
    rw [hlam, ← Real.log_exp A]
    exact Real.log_le_log (Real.exp_pos _) (by linarith)
  have hlam0 : 0 < lam := lt_of_lt_of_le hA0 hlamA
  set h := A / lam with hh
  have hh0 : 0 < h := by positivity
  have hh1 : h ≤ 1 := (div_le_one hlam0).mpr hlamA
  set T₂ := T + h with hT₂
  set T₃ := T + h / 2 with hT₃
  have hT1 : 1 ≤ T := by
    have := Real.add_one_le_exp K; linarith
  -- the window `(T, T + h]` is zero-free
  have hgood : ∀ t, T < t → t ≤ T + h → GoodHeight t := by
    intro t ht1 ht2 ρ hρ him
    have := hno ρ hρ.1 hρ.2.1 hρ.2.2 (by rw [him]; exact ht1)
    rw [him] at this
    linarith
  have hg2 : GoodHeight T₂ := hgood T₂ (by linarith) le_rfl
  have hg3 : GoodHeight T₃ := hgood T₃ (by linarith) (by linarith)
  have hN : Ncount T₃ T₂ = 0 := by
    have he : zerosIn T₃ T₂ = ∅ := by
      ext ρ
      simp only [zerosIn, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨hρ, h1, h2⟩
      have := hno ρ hρ.1 hρ.2.1 hρ.2.2 (by linarith)
      linarith
    unfold Ncount
    rw [he, finsum_mem_empty]
  have hdiff := S_sub_S_eq (T₁ := T₃) (T₂ := T₂) (by linarith) (by linarith) hg3 hg2
  rw [hN, Nat.cast_zero, zero_sub] at hdiff
  -- lower bound for `∫ μ`
  have hμlow : ∀ t ∈ uIcc T₃ T₂, L / (4 * Real.pi) ≤ mu t := by
    intro t ht
    rw [uIcc_of_le (by linarith)] at ht
    exact mu_lower hCμ hT1 (by linarith [ht.1]) (by rw [hK] at hLK; linarith)
  have hint : h / 2 * (L / (4 * Real.pi)) ≤ ∫ t in T₃..T₂, mu t := by
    have := intervalIntegral.integral_mono_on (μ := volume) (f := fun _ => L / (4 * Real.pi))
      (by linarith) intervalIntegrable_const
      (hμc.intervalIntegrable T₃ T₂) (fun t ht => hμlow t (by rwa [uIcc_of_le (by linarith)]))
    rw [intervalIntegral.integral_const, smul_eq_mul] at this
    have e : T₂ - T₃ = h / 2 := by rw [hT₂, hT₃]; ring
    rw [e] at this
    exact this
  -- upper bound for `|S(T₂) − S(T₃)|`
  have hS2 := hS T₂ (by linarith) (zeta_ne_of_goodHeight hg2)
  have hS3 := hS T₃ (by linarith) (zeta_ne_of_goodHeight hg3)
  have hr2 := ratio_le hTee (show T ≤ T₂ by linarith) (by linarith)
  have hr3 := ratio_le hTee (show T ≤ T₃ by linarith) (by linarith)
  set q := L / lam with hq
  have hq0 : 0 ≤ q := div_nonneg (by linarith) hlam0.le
  have hq2 : 0 ≤ Real.log T₂ / Real.log (Real.log T₂) := by
    have : 1 ≤ Real.log T₂ := by linarith [Real.log_le_log hTpos (show T ≤ T₂ by linarith)]
    exact div_nonneg (by linarith) (Real.log_nonneg this)
  have hq3 : 0 ≤ Real.log T₃ / Real.log (Real.log T₃) := by
    have : 1 ≤ Real.log T₃ := by linarith [Real.log_le_log hTpos (show T ≤ T₃ by linarith)]
    exact div_nonneg (by linarith) (Real.log_nonneg this)
  have hb2 : |S T₂| ≤ |C| * (2 * q) := by
    refine hS2.trans ?_
    calc C * (Real.log T₂ / Real.log (Real.log T₂))
        ≤ |C| * (Real.log T₂ / Real.log (Real.log T₂)) :=
          mul_le_mul_of_nonneg_right (le_abs_self C) hq2
      _ ≤ |C| * (2 * q) := mul_le_mul_of_nonneg_left hr2 (abs_nonneg C)
  have hb3 : |S T₃| ≤ |C| * (2 * q) := by
    refine hS3.trans ?_
    calc C * (Real.log T₃ / Real.log (Real.log T₃))
        ≤ |C| * (Real.log T₃ / Real.log (Real.log T₃)) :=
          mul_le_mul_of_nonneg_right (le_abs_self C) hq3
      _ ≤ |C| * (2 * q) := mul_le_mul_of_nonneg_left hr3 (abs_nonneg C)
  have hsum : ∫ t in T₃..T₂, mu t ≤ 4 * |C| * q := by
    have e : ∫ t in T₃..T₂, mu t = S T₃ - S T₂ := by linarith
    rw [e]
    have := le_abs_self (S T₃)
    have := neg_abs_le (S T₂)
    linarith
  -- contradiction: `(A/λ)(L/8π) ≤ 4|C| L/λ` forces `A ≤ 32π|C|`
  have hfin : h / 2 * (L / (4 * Real.pi)) = A / (8 * Real.pi) * q := by
    rw [hh, hq]; field_simp; ring
  have hlt : A / (8 * Real.pi) * q ≤ 4 * |C| * q := by linarith
  have hqpos : 0 < q := div_pos (by linarith) hlam0
  have : A / (8 * Real.pi) ≤ 4 * |C| := le_of_mul_le_mul_right hlt hqpos
  rw [div_le_iff₀ (by positivity), hA] at this
  nlinarith [Real.pi_pos, abs_nonneg C]
