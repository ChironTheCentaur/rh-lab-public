import LeanClassics.RamanujanSharp
set_option leancert.trust "kernel"
open Real LeanClassics LeanClassics.Ramanujan LeanClassics.RamanujanSharp
noncomputable section
-- ok1: the shipped statement, restated (must build)
theorem ok1 (H : QuasiRH.OAIQuasiRH) (hlow : PsiSharpConst.NoLowZeros) :
    ∀ x > Real.exp 521, Ramanujan.pi x ^ 2 < Real.exp 1 * x / Real.log x * Ramanujan.pi (x / Real.exp 1) :=
  ramanujan_oai H hlow
-- bad1: aS xa below its true value (104.997) with the shipped proof steps (must FAIL)
lemma bad1 : aS xa ≤ (104 : ℝ) := by
  unfold aS g; rw [log_xa, ThetaPiNamed.Ctheta_eq]
  have h := exp_neg_le
  have h0 := Real.exp_pos (-(520 : ℝ) / 8)
  nlinarith
-- bad2: the threshold lowered to e^400 with the shipped criterion (must FAIL)
theorem bad2 (hθ : Theta78) : ∀ x > Real.exp 400,
    Ramanujan.pi x ^ 2 < Real.exp 1 * x / Real.log x * Ramanujan.pi (x / Real.exp 1) :=
  ramanujan_of_RamHyp (ramHyp_aS hθ) (Real.exp 400) (by rw [exa_eq]) (hcrit_aS hθ)
-- bad3: the theta input at exponent 1/2 (RH strength) is not what the 7/8 bound gives (must FAIL)
theorem bad3 (H : QuasiRH.OAIQuasiRH) (hlow : PsiSharpConst.NoLowZeros) :
    ∀ t : ℝ, 2 ≤ t → |Chebyshev.theta t - t| ≤ ThetaPiNamed.Ctheta * (t ^ (1 / 2 : ℝ) * Real.log t ^ 2) :=
  ThetaPiNamed.theta_explicit_sharp_oai H hlow
-- bad4: C1 below the proved bound (must FAIL)
theorem bad4 : C₁ aS xa ≤ (6 : ℝ) := C1_le.trans (by norm_num)
