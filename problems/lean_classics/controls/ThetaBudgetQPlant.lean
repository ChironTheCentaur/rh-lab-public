import LeanClassics.ThetaBudgetQ
open LeanClassics.ThetaBudgetQ
-- Planted control for ThetaBudgetQ: errors expected at exactly lines { 8 11 }; ok1, ok2 must be accepted.
-- ok1: Gq at the start point (inside the binding block) is <= 1.
example : Gq (1612 / 100) ≤ 1 := Gq_le_one le_rfl
-- PLANT (line 8, the checker call): the first block's true max of Gq is 0.789, so <= 3/4 must be rejected by the checker.
set_option maxHeartbeats 400000000 in example : ∀ l ∈ Set.Icc (403 / 25 : ℝ) (831 / 50), Gq l ≤ 3 / 4 := by
  unfold Gq; certify_bound 20 (trust := kernel)
-- PLANT (line 11): Hmono 32 = 0.7736, so <= 3/4 must fail with the same per-exponential bounds.
example : Hmono 32 ≤ 3 / 4 := by
  have h := Hmono_32; unfold Hmono at h ⊢; norm_num at h ⊢; linarith
-- ok2: the end theorem has the Dusart form with a = 16.2 from e^{16.12}.
example (H : LeanClassics.QuasiRH.LiuHalfPlane) (hT : LeanClassics.PsiLowSum.RHUpTo 12800)
    (hC : LeanClassics.RHUpToTable.CertLowTable) :
    LeanClassics.MertensThirdTheta.ThetaDusart (162 / 10) (Real.exp (1612 / 100)) := thetaDusart_Q H hT hC
