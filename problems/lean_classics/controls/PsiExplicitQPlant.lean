import LeanClassics.PsiExplicitQ
open LeanClassics.PsiExplicitQ LeanClassics
-- Planted control for LeanClassics.PsiExplicitQ: errors expected at exactly lines 9 and 14.
-- P1: the e^{1/2} lower-end term dropped; P2: the Liu exponent replaced by RH's 1/2. Neither follows.
theorem p1 {x η R : ℝ} (H : QuasiRH.LiuHalfPlane) (hT : PsiLowSum.RHUpTo 12800) (hC : RHUpToTable.CertLowTable)
    (hx : 16 ≤ x) (hη0 : 0 < η) (hη1 : η ≤ 1) (hR : 1 ≤ R) :
    |Chebyshev.psi x - x| ≤ x * (Real.exp η - 1) + errQ QuasiRH.bLiu (Real.log x) η R := by
  have := psi_explicit_Q_liu H hT hC hx hη0 hη1 hR
  linarith
theorem p2 {x η R : ℝ} (H : QuasiRH.LiuHalfPlane) (hT : PsiLowSum.RHUpTo 12800) (hC : RHUpToTable.CertLowTable)
    (hx : 16 ≤ x) (hη0 : 0 < η) (hη1 : η ≤ 1) (hR : 1 ≤ R) :
    |Chebyshev.psi x - x| ≤ x * (Real.exp η - 1) + Real.exp (1 / 2) + errQ (1 / 2) (Real.log x) η R := by
  have := psi_explicit_Q_liu H hT hC hx hη0 hη1 hR
  linarith
-- Controls (must be accepted): the proved bound plus 1, and the bound itself.
theorem ok1 {x η R : ℝ} (H : QuasiRH.LiuHalfPlane) (hT : PsiLowSum.RHUpTo 12800) (hC : RHUpToTable.CertLowTable)
    (hx : 16 ≤ x) (hη0 : 0 < η) (hη1 : η ≤ 1) (hR : 1 ≤ R) :
    |Chebyshev.psi x - x| ≤ x * (Real.exp η - 1) + Real.exp (1 / 2) + errQ QuasiRH.bLiu (Real.log x) η R + 1 := by
  have := psi_explicit_Q_liu H hT hC hx hη0 hη1 hR
  linarith
