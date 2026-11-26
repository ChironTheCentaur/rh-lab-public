import XiJensen3

/-! SELF-PLANT (must be GREEN): the criterion decides two concrete cubics correctly, both ways; a polynomial outside the sector fails the inequality.
`(1 + X)³` (sequence `1, 1, 1, 1`, `higherTuran = 0`) is hyperbolic; `X³ + 1` (sequence `1, 0, 0, 1`,
`higherTuran = −1`) is not. -/

open JensenPolya XiJensen3

namespace StatementPlantTrue

noncomputable def cubeOne : ℕ → ℝ := fun k => if k = 0 ∨ k = 3 then 1 else 0

theorem onePlusXCubed : IsHyperbolic (jensenPoly (fun _ => (1 : ℝ)) 3 0) :=
  (isHyperbolic_jensenPoly_three_iff (by norm_num)).mpr (by norm_num [higherTuran])

theorem cubeOneNotHyperbolic : ¬ IsHyperbolic (jensenPoly cubeOne 3 0) := fun h =>
  absurd ((isHyperbolic_jensenPoly_three_iff (by norm_num [cubeOne])).mp h)
    (by norm_num [higherTuran, cubeOne])

/-- The sector is needed: `X² + 2X + 2` has zeros `−1 ± i` (left half-plane, `sin² δ = 1/2 > 1/3`) and
its jets `2, 2, 2, 0` violate the higher-order Turán inequality. -/
theorem outsideSector : HT (Polynomial.X ^ 2 + Polynomial.C 2 * Polynomial.X + Polynomial.C 2) < 0 := by
  rw [HT_eq]
  simp [Polynomial.coeff_X_pow, Polynomial.coeff_C, Polynomial.coeff_X, H4]
  norm_num

/-- The zero-free lemma applies at `s = 1/2 + i`. -/
theorem zetaHalfPlusI : riemannZeta (1 / 2 + Complex.I) ≠ 0 :=
  riemannZeta_ne_zero_of_small (by simp) (by norm_num) (by simp; norm_num)

end StatementPlantTrue
