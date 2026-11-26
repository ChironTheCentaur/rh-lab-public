import XiJensenLarge

/-! SELF-PLANT (must be GREEN): `herm` is GORZ's normalisation, eq. (3) of arXiv:1902.07321v2:
`exp(−t² + X t) = 1 + X t + (X² − 2) t²/2! + (X³ − 6X) t³/3! + ⋯`; and `H_4 = X⁴ − 12X² + 12`
(`∑_k (−1)^k d!/(k!(d−2k)!) X^(d−2k)`). The limit coefficients `hc` are `H_m(0)`. -/

open Polynomial XiJensenLarge

namespace StatementPlantTrue

theorem herm_two : herm 2 = X ^ 2 - C 2 := by
  simp only [herm]; rw [show ((0 : ℕ) : ℝ) = 0 by simp]; simp [C_ofNat]; ring

theorem herm_three : herm 3 = X ^ 3 - C 6 * X := by
  simp only [herm]; push_cast
  simp only [map_mul, map_add, map_one, map_zero, C_ofNat]; ring

theorem herm_four : herm 4 = X ^ 4 - C 12 * X ^ 2 + C 12 := by
  simp only [herm]; push_cast
  simp only [map_mul, map_add, map_one, map_zero, C_ofNat]; ring

theorem hc_four : hc 4 = 12 := by norm_num [hc, Nat.factorial]

theorem hc_three : hc 3 = 0 := by simp [hc, Nat.even_iff]

end StatementPlantTrue
