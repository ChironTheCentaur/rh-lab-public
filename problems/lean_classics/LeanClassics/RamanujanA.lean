/-
**The a-function on all of `x ≥ 2`** (Ramanujan's inequality, rung L3).

`Ramanujan.pi_upper` / `pi_lower` (vendored from PNT+ in `RamanujanCalc`) take a function `a` with
`∀ x ≥ 2, |θ x − x| · log⁵ x ≤ x · a x` and `IntegrableOn (a t / log⁷ t) (Icc 2 x)`; the criterion step (L4) needs
`a` antitone above `x_a`. This file builds such an `a` from three pieces:

* `log⁵ x` on `[2, e^{16.12})`: `0 ≤ θ x ≤ log 4 · x < 2x`, so `|θ x − x| ≤ x`;
* `7.2 log³ x` on `[e^{16.12}, e^{L1})`: `ThetaDusart 7.2 e^{16.12}` (`ThetaBudgetS.thetaDusart_S`);
* `aL (log x)` from `e^{L1}`: any large-x a-form bound.

The assembly (`aPw`, `theta_aPw`, `integrableOn_aPw`, `aPw_antitoneOn`) is generic in `(L1, aL)`, so a sharper
large-x θ bound (e.g. the banded pipeline) plugs in by supplying its own `L1`, `aL`, the bound, continuity of `aL` on
`[L1, ∞)` and antitonicity above `La`; nothing else here changes. The instance used now is `aL = ThetaBudgetR.aR`,
`L1 = 200` (`aRam`).

Threshold: `La = 535`, `x_a = e^{La}`, `x₀ = e · x_a = e^{536}`. Float model (the PNT+ criterion `ε Mₐ x − εlower mₐ xₐ x < log x`
with this `a`, `C₁` by quadrature, `C₃`, `B`) puts the least admissible `La` at 532.42; at `La = 535` the slack at
`x₀` is about 45 (on a `log x` of 536), which L4's crude bounds on `C₁`, `C₃`, `B` must fit inside.
-/
import LeanClassics.ThetaBudgetR
import LeanClassics.RamanujanCalc

open Real MeasureTheory Set

noncomputable section

namespace LeanClassics.RamanujanA

/-! ### The generic assembly -/

/-- The lower cut, `e^{16.12}`, where `ThetaDusart 7.2` starts. -/
def cD : ℝ := Real.exp (1612 / 100)

/-- The piecewise a-function, generic in the large-x piece `aL` (applied to `log x`) and its start `e^{L1}`. -/
def aPw (L1 : ℝ) (aL : ℝ → ℝ) (x : ℝ) : ℝ :=
  if x < cD then Real.log x ^ 5
  else if x < Real.exp L1 then 72 / 10 * Real.log x ^ 3
  else aL (Real.log x)

lemma aPw_of_lt_cD {L1 : ℝ} {aL : ℝ → ℝ} {x : ℝ} (h : x < cD) : aPw L1 aL x = Real.log x ^ 5 := by
  unfold aPw; simp [h]

lemma aPw_of_mid {L1 : ℝ} {aL : ℝ → ℝ} {x : ℝ} (h1 : cD ≤ x) (h2 : x < Real.exp L1) :
    aPw L1 aL x = 72 / 10 * Real.log x ^ 3 := by
  unfold aPw; simp [not_lt.mpr h1, h2]

lemma aPw_of_ge {L1 : ℝ} {aL : ℝ → ℝ} {x : ℝ} (h1 : cD ≤ x) (h2 : Real.exp L1 ≤ x) :
    aPw L1 aL x = aL (Real.log x) := by
  unfold aPw; simp [not_lt.mpr h1, not_lt.mpr h2]

/-- **θ in the a-form on all `x ≥ 2`**, from `ThetaDusart 7.2 e^{16.12}` and a large-x bound `hL`. -/
theorem theta_aPw {L1 : ℝ} {aL : ℝ → ℝ}
    (hD : MertensThirdTheta.ThetaDusart (72 / 10) cD)
    (hL : ∀ x : ℝ, Real.exp L1 ≤ x → |Chebyshev.theta x - x| * Real.log x ^ 5 ≤ x * aL (Real.log x)) :
    ∀ x ≥ 2, |Chebyshev.theta x - x| * Real.log x ^ 5 ≤ x * aPw L1 aL x := by
  intro x hx
  have hx0 : 0 < x := by linarith
  have hl0 : 0 < Real.log x := Real.log_pos (by linarith)
  by_cases h1 : x < cD
  · rw [aPw_of_lt_cD h1]
    have ht0 := Chebyshev.theta_nonneg x
    have ht4 := Chebyshev.theta_le_log4_mul_x hx0.le
    have hlog4 : Real.log 4 < 2 := by
      have : Real.log 4 < 4 - 1 := Real.log_lt_sub_one_of_pos (by norm_num) (by norm_num)
      have h4 : Real.log 4 = 2 * Real.log 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
      have h2 : Real.log 2 < 2 - 1 := Real.log_lt_sub_one_of_pos (by norm_num) (by norm_num)
      linarith
    have habs : |Chebyshev.theta x - x| ≤ x := by
      rw [abs_le]; constructor <;> nlinarith
    exact mul_le_mul_of_nonneg_right habs (pow_nonneg hl0.le 5)
  · have h1' : cD ≤ x := not_lt.mp h1
    by_cases h2 : x < Real.exp L1
    · rw [aPw_of_mid h1' h2]
      have hd := hD x h1'
      have hl2 : 0 < Real.log x ^ 2 := by positivity
      calc |Chebyshev.theta x - x| * Real.log x ^ 5
          ≤ 72 / 10 * x / Real.log x ^ 2 * Real.log x ^ 5 :=
            mul_le_mul_of_nonneg_right hd (pow_nonneg hl0.le 5)
        _ = x * (72 / 10 * Real.log x ^ 3) := by field_simp
    · rw [aPw_of_ge h1' (not_lt.mp h2)]
      exact hL x (not_lt.mp h2)

/-- **Integrability** of `a t / log⁷ t` on `[2, x]`, for any `aL` continuous on `[L1, ∞)`. -/
theorem integrableOn_aPw {L1 : ℝ} {aL : ℝ → ℝ} (hc : ContinuousOn aL (Ici L1)) (x : ℝ) :
    IntegrableOn (fun t ↦ aPw L1 aL t / Real.log t ^ 7) (Icc 2 x) volume := by
  set I : Set ℝ := Icc 2 x with hI
  set f : ℝ → ℝ := fun t ↦ aPw L1 aL t / Real.log t ^ 7 with hf
  set S1 : Set ℝ := I ∩ Iio cD
  set S2 : Set ℝ := I ∩ Ici cD ∩ Iio (Real.exp L1)
  set S3 : Set ℝ := I ∩ Ici cD ∩ Ici (Real.exp L1)
  set g1 : ℝ → ℝ := fun t ↦ Real.log t ^ 5 / Real.log t ^ 7
  set g2 : ℝ → ℝ := fun t ↦ 72 / 10 * Real.log t ^ 3 / Real.log t ^ 7
  set g3 : ℝ → ℝ := fun t ↦ aL (Real.log t) / Real.log t ^ 7
  have hlogc : ∀ s : Set ℝ, (∀ t ∈ s, 2 ≤ t) → ContinuousOn Real.log s := fun s hs ↦
    Real.continuousOn_log.mono (fun t ht ↦ ne_of_gt (by linarith [hs t ht]))
  have hne : ∀ t : ℝ, 2 ≤ t → Real.log t ^ 7 ≠ 0 := fun t ht ↦
    pow_ne_zero _ (ne_of_gt (Real.log_pos (by linarith)))
  have hI2 : ∀ t ∈ I, 2 ≤ t := fun t ht ↦ ht.1
  have hg1 : IntegrableOn g1 I volume :=
    ContinuousOn.integrableOn_Icc (((hlogc I hI2).pow 5).div ((hlogc I hI2).pow 7)
      (fun t ht ↦ hne t ht.1))
  have hg2 : IntegrableOn g2 I volume :=
    ContinuousOn.integrableOn_Icc ((continuousOn_const.mul ((hlogc I hI2).pow 3)).div
      ((hlogc I hI2).pow 7) (fun t ht ↦ hne t ht.1))
  -- the top piece lives on `[max 2 (e^{L1}), x]`
  set J : Set ℝ := Icc (max 2 (Real.exp L1)) x
  have hJ2 : ∀ t ∈ J, 2 ≤ t := fun t ht ↦ le_trans (le_max_left _ _) ht.1
  have hg3 : IntegrableOn g3 J volume := by
    refine ContinuousOn.integrableOn_Icc (ContinuousOn.div ?_ ((hlogc J hJ2).pow 7)
      (fun t ht ↦ hne t (hJ2 t ht)))
    refine hc.comp (hlogc J hJ2) ?_
    intro t ht
    have h0 : 0 < Real.exp L1 := Real.exp_pos _
    have hte : Real.exp L1 ≤ t := le_trans (le_max_right _ _) ht.1
    show L1 ≤ Real.log t
    rw [← Real.log_exp L1]; exact Real.log_le_log h0 hte
  have hS1m : MeasurableSet S1 := measurableSet_Icc.inter measurableSet_Iio
  have hS2m : MeasurableSet S2 := (measurableSet_Icc.inter measurableSet_Ici).inter measurableSet_Iio
  have hS3m : MeasurableSet S3 := (measurableSet_Icc.inter measurableSet_Ici).inter measurableSet_Ici
  have hE1 : EqOn f g1 S1 := by
    intro t ht; simp only [f, g1]; rw [aPw_of_lt_cD ht.2]
  have hE2 : EqOn f g2 S2 := by
    intro t ht; simp only [f, g2]; rw [aPw_of_mid ht.1.2 ht.2]
  have hE3 : EqOn f g3 S3 := by
    intro t ht; simp only [f, g3]; rw [aPw_of_ge ht.1.2 ht.2]
  have hf1 : IntegrableOn f S1 volume :=
    (integrableOn_congr_fun hE1 hS1m).2 (hg1.mono_set inter_subset_left)
  have hf2 : IntegrableOn f S2 volume :=
    (integrableOn_congr_fun hE2 hS2m).2 (hg2.mono_set (fun t ht ↦ ht.1.1))
  have hf3 : IntegrableOn f S3 volume :=
    (integrableOn_congr_fun hE3 hS3m).2 (hg3.mono_set (fun t ht ↦
      ⟨max_le ht.1.1.1 ht.2, ht.1.1.2⟩))
  have hU : I ⊆ S1 ∪ (S2 ∪ S3) := by
    intro t ht
    by_cases h1 : t < cD
    · exact Or.inl ⟨ht, h1⟩
    · by_cases h2 : t < Real.exp L1
      · exact Or.inr (Or.inl ⟨⟨ht, not_lt.mp h1⟩, h2⟩)
      · exact Or.inr (Or.inr ⟨⟨ht, not_lt.mp h1⟩, not_lt.mp h2⟩)
  exact (hf1.union (hf2.union hf3)).mono_set hU

/-- **Antitone above `x_a = e^{La}`**, given `aL` antitone on `[La, ∞)` with `La ≥ L1` and `La ≥ 16.12`. -/
theorem aPw_antitoneOn {L1 La : ℝ} {aL : ℝ → ℝ} (hLa : L1 ≤ La) (h16 : 1612 / 100 ≤ La)
    (hA : AntitoneOn aL (Ici La)) : AntitoneOn (aPw L1 aL) (Ici (Real.exp La)) := by
  have hcut : ∀ t ∈ Ici (Real.exp La), aPw L1 aL t = aL (Real.log t) ∧ La ≤ Real.log t := by
    intro t ht
    have ht' : Real.exp La ≤ t := ht
    refine ⟨aPw_of_ge ((Real.exp_le_exp.mpr h16).trans ht') ((Real.exp_le_exp.mpr hLa).trans ht'), ?_⟩
    rw [← Real.log_exp La]; exact Real.log_le_log (Real.exp_pos _) ht'
  intro s hs t ht hst
  obtain ⟨hs1, hs2⟩ := hcut s hs
  obtain ⟨ht1, ht2⟩ := hcut t ht
  rw [hs1, ht1]
  have hs0 : 0 < s := lt_of_lt_of_le (Real.exp_pos _) hs
  exact hA hs2 ht2 (Real.log_le_log hs0 hst)

/-! ### The instance: `aL = ThetaBudgetR.aR`, `L1 = 200` -/

open LeanClassics.ThetaBudgetR (aR)

lemma aR_continuous : Continuous aR := by unfold aR; fun_prop

/-- `aR ℓ = (9/500) ℓ⁵ e^{−ℓ/24}` is antitone from `ℓ = 120`: for `120 ≤ a ≤ b`,
`5 log(b/a) ≤ 5 (b − a)/a ≤ (b − a)/24`. -/
theorem aR_antitoneOn : AntitoneOn aR (Ici 120) := by
  intro a ha b hb hab
  have ha' : (120 : ℝ) ≤ a := ha
  have ha0 : 0 < a := by linarith
  have hb0 : 0 < b := by linarith
  have hlog : Real.log (b / a) ≤ b / a - 1 := Real.log_le_sub_one_of_pos (div_pos hb0 ha0)
  have hq : b / a - 1 = (b - a) / a := by field_simp
  have hq2 : (b - a) / a ≤ (b - a) / 120 :=
    div_le_div_of_nonneg_left (by linarith) (by norm_num) ha'
  have h5 : (b / a) ^ 5 ≤ Real.exp ((b - a) / 24) := by
    have hpow : (b / a) ^ 5 = Real.exp (5 * Real.log (b / a)) := by
      rw [show (5 : ℝ) * Real.log (b / a) = ((5 : ℕ) : ℝ) * Real.log (b / a) by norm_num, ← Real.log_pow,
        Real.exp_log (pow_pos (div_pos hb0 ha0) 5)]
    rw [hpow]; apply Real.exp_le_exp.mpr; linarith
  have hb5 : b ^ 5 = a ^ 5 * (b / a) ^ 5 := by field_simp
  have hexp : Real.exp ((b - a) / 24) * Real.exp (-b / 24) = Real.exp (-a / 24) := by
    rw [← Real.exp_add]; congr 1; ring
  show 9 / 500 * b ^ 5 * Real.exp (-b / 24) ≤ 9 / 500 * a ^ 5 * Real.exp (-a / 24)
  rw [hb5, ← hexp]
  have : 0 ≤ a ^ 5 := by positivity
  have he : 0 < Real.exp (-b / 24) := Real.exp_pos _
  have := mul_le_mul_of_nonneg_left h5 this
  nlinarith

/-- The a-function used for Ramanujan's inequality now. -/
def aRam : ℝ → ℝ := aPw 200 aR

/-- The threshold exponent `La = 535` (model minimum 532.42), `x_a = e^{La}`, `x₀ = e · x_a`. -/
def La : ℝ := 535
def xa : ℝ := Real.exp La
def x0 : ℝ := Real.exp 1 * xa

lemma x0_eq : x0 = Real.exp 536 := by
  unfold x0 xa La; rw [← Real.exp_add]; norm_num

lemma one_lt_xa : 1 < xa := by unfold xa La; exact Real.one_lt_exp_iff.mpr (by norm_num)

lemma two_le_xa : 2 ≤ xa := by
  unfold xa La; linarith [Real.add_one_le_exp (535 : ℝ)]

lemma log_xa : Real.log xa = 535 := by unfold xa La; exact Real.log_exp _

theorem theta_aRam (H : QuasiRH.LiuHalfPlane) (hT : PsiLowSum.RHUpTo 12800) (hC : RHUpToTable.CertLowTable) :
    ∀ x ≥ 2, |Chebyshev.theta x - x| * Real.log x ^ 5 ≤ x * aRam x :=
  theta_aPw (ThetaBudgetS.thetaDusart_S H hT hC)
    (fun _ hx ↦ ThetaBudgetR.theta_aform H hT hC hx)

theorem integrableOn_aRam (x : ℝ) :
    IntegrableOn (fun t ↦ aRam t / Real.log t ^ 7) (Icc 2 x) volume :=
  integrableOn_aPw aR_continuous.continuousOn x

theorem aRam_antitoneOn : AntitoneOn aRam (Ici xa) :=
  aPw_antitoneOn (by unfold La; norm_num) (by unfold La; norm_num)
    (aR_antitoneOn.mono (Ici_subset_Ici.mpr (by unfold La; norm_num)))

lemma aRam_of_ge {x : ℝ} (hx : Real.exp 200 ≤ x) : aRam x = aR (Real.log x) :=
  aPw_of_ge ((Real.exp_le_exp.mpr (by norm_num)).trans hx) hx

/-- `π` bounds in the a-form with `aRam`, for every `x ≥ 2` (L3 output; L4 bounds the integrals). -/
theorem pi_upper_aRam (H : QuasiRH.LiuHalfPlane) (hT : PsiLowSum.RHUpTo 12800) (hC : RHUpToTable.CertLowTable)
    (x : ℝ) (hx : 2 ≤ x) :
    Ramanujan.pi x ≤ x / Real.log x + aRam x * x / Real.log x ^ 6 + (∫ t in Icc 2 x, 1 / Real.log t ^ 2)
      + ∫ t in Icc 2 x, aRam t / Real.log t ^ 7 :=
  Ramanujan.pi_upper aRam (theta_aRam H hT hC) x (integrableOn_aRam x) hx

theorem pi_lower_aRam (H : QuasiRH.LiuHalfPlane) (hT : PsiLowSum.RHUpTo 12800) (hC : RHUpToTable.CertLowTable)
    (x : ℝ) (hx : 2 ≤ x) :
    Ramanujan.pi x ≥ x / Real.log x - aRam x * x / Real.log x ^ 6 + (∫ t in Icc 2 x, 1 / Real.log t ^ 2)
      - ∫ t in Icc 2 x, aRam t / Real.log t ^ 7 :=
  Ramanujan.pi_lower aRam (theta_aRam H hT hC) x (integrableOn_aRam x) hx

end LeanClassics.RamanujanA
