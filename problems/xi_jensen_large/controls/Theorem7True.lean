import XiJensenLarge

/-! SELF-PLANT (must compile with no error): the definitions behind the Theorem 7 route agree with
hand values: `c(2)/c(1) = (4²·2!/4!)/(4·1!/2!) = 2/3`, both from the definition and from the product
formula `combFactor_add`; `δ(2)² = 1/4`; `∑_{i<3}(i+1/2) = 9/2`. -/

open XiJensenLarge

example : combFactor 2 / combFactor 1 = 2 / 3 := by
  simp [combFactor, Nat.factorial]; norm_num

example : combFactor 2 / combFactor 1 = 2 / 3 := by
  have h := combFactor_add 1 1
  norm_num at h
  exact h

example : δX 2 ^ 2 = 1 / 4 := by rw [δX_sq (by norm_num)]; norm_num

example : ∑ i ∈ Finset.range 3, ((i : ℝ) + 1 / 2) = 9 / 2 := by
  rw [sum_range_half]; norm_num
