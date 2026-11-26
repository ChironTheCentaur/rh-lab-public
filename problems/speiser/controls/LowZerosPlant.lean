import Speiser.LowZeros

/-! PLANTED CONTROL: the low-zero proofs on wrong statements. Lean MUST report an error inside each
planted declaration (checked as a set by controls/plants.sh); `LowZerosPlantTrue.lean` has the true forms. -/

open Complex Speiser Speiser.LowZeros

namespace LowZerosPlant

-- window at 3 + 3i widened from 341/100 to 7/2 (past the certified bound)
theorem wide_window {ρ : ℂ} (hρ : riemannXi ρ = 0) :
    ¬ |ρ.im - ((3 : ℕ) + ((3 : ℝ) : ℂ) * I).im| ≤ 7 / 2 :=
  no_zero_window _ 3 (by norm_num) (re_three 3) (341 / 2500) (7 / 2)
    (by norm_num) (by simpa [Speiser.D.P_3_3] using Speiser.D.ext_3_3)
    (by norm_num) (by norm_num) hρ

-- exterior bound lowered from 341/2500 to 1/10
theorem low_bound {ρ : ℂ} (hρ : riemannXi ρ = 0) :
    ¬ |ρ.im - ((3 : ℕ) + ((3 : ℝ) : ℂ) * I).im| ≤ 341 / 100 :=
  no_zero_window _ 3 (by norm_num) (re_three 3) (1 / 10) (341 / 100)
    (by norm_num) (by simpa [Speiser.D.P_3_3] using Speiser.D.ext_3_3)
    (by norm_num) (by norm_num) hρ

-- height 15 (false: the first zero has γ ≈ 14.13)
theorem past_first_zero {ρ : ℂ} (hρ : riemannXi ρ = 0) : 15 < |ρ.im| := by
  have := twelve_lt_abs_im hρ
  linarith

end LowZerosPlant
