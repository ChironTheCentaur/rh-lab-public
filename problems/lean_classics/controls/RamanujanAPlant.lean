import LeanClassics.RamanujanA
open Real Set LeanClassics LeanClassics.RamanujanA LeanClassics.ThetaBudgetR
-- ok1: the shipped statement, restated (must build)
theorem ok1 (H : QuasiRH.LiuHalfPlane) (hT : PsiLowSum.RHUpTo 12800) (hC : RHUpToTable.CertLowTable) :
    ∀ x ≥ 2, |Chebyshev.theta x - x| * Real.log x ^ 5 ≤ x * aRam x := theta_aRam H hT hC
-- bad1: aR antitone from 110 (false: d/dl log aR = 5/l - 1/24 > 0 below 120); the shipped proof with 110 for 120
theorem bad1 : AntitoneOn aR (Ici 110) := by
  intro a ha b hb hab
  have ha' : (110 : ℝ) ≤ a := ha
  have ha0 : 0 < a := by linarith
  have hb0 : 0 < b := by linarith
  have hlog : Real.log (b / a) ≤ b / a - 1 := Real.log_le_sub_one_of_pos (div_pos hb0 ha0)
  have hq : b / a - 1 = (b - a) / a := by field_simp
  have hq2 : (b - a) / a ≤ (b - a) / 110 :=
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
-- bad2: aRam antitone from e^199, across the 200 cut (false: 7.2 l^3 rises on [199, 200))
theorem bad2 : AntitoneOn aRam (Ici (Real.exp 199)) :=
  aPw_antitoneOn (by norm_num) (by norm_num) (aR_antitoneOn.mono (Ici_subset_Ici.mpr (by norm_num)))
-- bad3: the middle piece with 7.1 for 7.2 (ThetaDusart_S gives 7.2 only)
theorem bad3 (H : QuasiRH.LiuHalfPlane) (hT : PsiLowSum.RHUpTo 12800) (hC : RHUpToTable.CertLowTable) :
    MertensThirdTheta.ThetaDusart (71 / 10) cD := ThetaBudgetS.thetaDusart_S H hT hC
