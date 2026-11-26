import Speiser.LowZeros

/-! SELF-PLANT for `LowZerosPlant.lean`: the same proof terms on the true statements. MUST compile. -/

open Complex Speiser Speiser.LowZeros

namespace LowZerosPlantTrue

theorem window {ρ : ℂ} (hρ : riemannXi ρ = 0) :
    ¬ |ρ.im - ((3 : ℕ) + ((3 : ℝ) : ℂ) * I).im| ≤ 341 / 100 :=
  no_zero_window _ 3 (by norm_num) (re_three 3) (341 / 2500) (341 / 100)
    (by norm_num) (by simpa [Speiser.D.P_3_3] using Speiser.D.ext_3_3)
    (by norm_num) (by norm_num) hρ

theorem twelve {ρ : ℂ} (hρ : riemannXi ρ = 0) : 12 < |ρ.im| := by
  have := twelve_lt_abs_im hρ
  linarith

end LowZerosPlantTrue
