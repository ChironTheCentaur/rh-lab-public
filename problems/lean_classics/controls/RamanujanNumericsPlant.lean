import LeanClassics.RamanujanNumerics
set_option leancert.trust "kernel"
open Real MeasureTheory Set LeanClassics LeanClassics.RamanujanA LeanClassics.Ramanujan LeanClassics.RamanujanNum
open LeanClassics.ThetaBudgetR (aR)
noncomputable section
-- ok1: the shipped statement, restated (must build)
theorem ok1 (H : QuasiRH.LiuHalfPlane) (hT : PsiLowSum.RHUpTo 12800) (hC : RHUpToTable.CertLowTable) :
    ∀ x > Real.exp 536, Ramanujan.pi x ^ 2 < Real.exp 1 * x / Real.log x * Ramanujan.pi (x / Real.exp 1) :=
  ramanujan_aRam H hT hC
-- bad1: the shipped criterion proof at e^490 (false with these constants)
theorem bad1 (H : QuasiRH.LiuHalfPlane) (hT : PsiLowSum.RHUpTo 12800) (hC : RHUpToTable.CertLowTable) :
    ∀ ⦃x : ℝ⦄, x > Real.exp 490 → ε (Mₐ aRam xa) x - εlower (mₐ aRam xa) xa x < Real.log x := by
  intro x hx
  have hlog : (490 : ℝ) < Real.log x := by
    simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos _) hx
  set M := Mₐ aRam xa with hMdef
  set m := mₐ aRam xa with hmdef
  have hM0 : 0 ≤ M := Ma_nonneg H hT hC
  have hM1 : M ≤ (290 : ℝ) := Ma_le
  have hm1 : (-48 : ℝ) ≤ m := ma_ge
  have hl0 : 0 < Real.log x := by linarith
  have k1 : (2 * M + 132) / Real.log x ≤ (2 * (290 : ℝ) + 132) / (490 : ℝ) :=
    le_trans (div_le_div_of_nonneg_left (by nlinarith) (by norm_num) hlog.le)
      (div_le_div_of_nonneg_right (by nlinarith) (by norm_num))
  have p2 : (490 : ℝ) ^ 2 ≤ Real.log x ^ 2 := pow_le_pow_left₀ (by norm_num) hlog.le 2
  have p3 : (490 : ℝ) ^ 3 ≤ Real.log x ^ 3 := pow_le_pow_left₀ (by norm_num) hlog.le 3
  have p4 : (490 : ℝ) ^ 4 ≤ Real.log x ^ 4 := pow_le_pow_left₀ (by norm_num) hlog.le 4
  have p5 : (490 : ℝ) ^ 5 ≤ Real.log x ^ 5 := pow_le_pow_left₀ (by norm_num) hlog.le 5
  have k2 : (4 * M + 288) / Real.log x ^ 2 ≤ (4 * (290 : ℝ) + 288) / (490 : ℝ) ^ 2 :=
    le_trans (div_le_div_of_nonneg_left (by nlinarith) (by norm_num) p2)
      (div_le_div_of_nonneg_right (by nlinarith) (by norm_num))
  have k3 : (12 * M + 576) / Real.log x ^ 3 ≤ (12 * (290 : ℝ) + 576) / (490 : ℝ) ^ 3 :=
    le_trans (div_le_div_of_nonneg_left (by nlinarith) (by norm_num) p3)
      (div_le_div_of_nonneg_right (by nlinarith) (by norm_num))
  have k4 : (48 * M) / Real.log x ^ 4 ≤ (48 * (290 : ℝ)) / (490 : ℝ) ^ 4 :=
    le_trans (div_le_div_of_nonneg_left (by nlinarith) (by norm_num) p4)
      (div_le_div_of_nonneg_right (by nlinarith) (by norm_num))
  have k5 : M ^ 2 / Real.log x ^ 5 ≤ (290 : ℝ) ^ 2 / (490 : ℝ) ^ 5 :=
    le_trans (div_le_div_of_nonneg_left (sq_nonneg _) (by norm_num) p5)
      (div_le_div_of_nonneg_right (by nlinarith) (by norm_num))
  have z1 : 0 ≤ 364 / Real.log x := by positivity
  have z2 : 0 ≤ 381 / Real.log x ^ 2 := by positivity
  have z3 : 0 ≤ 238 / Real.log x ^ 3 := by positivity
  have z4 : 0 ≤ 97 / Real.log x ^ 4 := by positivity
  have z5 : 0 ≤ 30 / Real.log x ^ 5 := by positivity
  have z6 : 0 ≤ 8 / Real.log x ^ 6 := by positivity
  by_cases hm : 0 ≤ m
  · rw [εlower, if_pos hm]
    unfold ε ε'
    norm_num at k1 k2 k3 k4 k5 ⊢
    linarith
  · rw [εlower, if_neg hm]
    have halpha : (1 + 1 / Real.log xa) ^ 6 ≤ (10113 / 10000 : ℝ) := by rw [log_xa]; norm_num
    have hneg : m ≤ 0 := by linarith
    have hprod : (10113 / 10000 : ℝ) * m ≤ (1 + 1 / Real.log xa) ^ 6 * m := mul_le_mul_of_nonpos_right halpha hneg
    unfold ε εneg
    norm_num at k1 k2 k3 k4 k5 hprod ⊢
    nlinarith
-- bad2: the shipped C1 proof claiming C1 <= 3/2
theorem bad2 : C₁ aRam xa ≤ (3 / 2 : ℝ) := by
  have hxa : xa = Real.exp 535 := by unfold xa La; norm_num
  have hI : ∫ t in Icc 2 (Real.exp 535), (720 + aRam t) / Real.log t ^ 7 ≤ SR_8 := chain_8
  have hsum : (535 : ℝ) ^ 6 * SR_8 ≤ ((1 / 1000000 : ℝ) + ((160011 / 100000000000000 : ℝ) + (56187 / 50000000000 : ℝ) + (754089 / 1000000000 : ℝ) + (7753 / 625000 : ℝ) + (211051 / 10000000 : ℝ) + (562373 / 10000000 : ℝ) + (149881 / 1000000 : ℝ) + (399531 / 1000000 : ℝ) + (106521 / 100000 : ℝ))) * Real.exp 535 := by
    have h0 := cellR_bottom
    have h1 := cellR_0
    have h2 := cellR_1
    have h3 := cellR_2
    have h4 := cellR_3
    have h5 := cellR_4
    have h6 := cellR_5
    have h7 := cellR_6
    have h8 := cellR_7
    have h9 := cellR_8
    simp only [SR_0, SR_1, SR_2, SR_3, SR_4, SR_5, SR_6, SR_7, SR_8]
    nlinarith
  have he := Real.exp_pos (535 : ℝ)
  unfold C₁
  rw [log_xa, hxa, div_mul_eq_mul_div, div_le_iff₀ he]
  calc (535 : ℝ) ^ 6 * ∫ t in Icc 2 (Real.exp 535), (720 + aRam t) / Real.log t ^ 7
      ≤ (535 : ℝ) ^ 6 * SR_8 := mul_le_mul_of_nonneg_left hI (by positivity)
    _ ≤ ((1 / 1000000 : ℝ) + ((160011 / 100000000000000 : ℝ) + (56187 / 50000000000 : ℝ) + (754089 / 1000000000 : ℝ) + (7753 / 625000 : ℝ) + (211051 / 10000000 : ℝ) + (562373 / 10000000 : ℝ) + (149881 / 1000000 : ℝ) + (399531 / 1000000 : ℝ) + (106521 / 100000 : ℝ))) * Real.exp 535 := hsum
    _ ≤ (3 / 2 : ℝ) * Real.exp 535 := by gcongr; norm_num
-- bad3: the last cell's aR bound below aR(534) = 169.8
theorem bad3 : aR 534 ≤ (169 : ℝ) := by unfold aR; leancert
