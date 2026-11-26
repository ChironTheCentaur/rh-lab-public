import LeanClassics.LiFormula
-- Run: lake env lean controls/LiFormulaPlant.lean ; it MUST fail (ring cannot close the goal).
-- control: Li's formula with n! in place of (n − 1)!, proved by the same steps as
-- `iteratedDeriv_pow_mul_log_ξ`; the factor is wrong unless λ_{m+1} = 0, so the proof must break.
open LeanClassics.Li
theorem plant_li_formula_wrong_factorial (m : ℕ) :
    iteratedDeriv (m + 1) (fun s => s ^ m * Complex.log (LeanClassics.Lagarias.ξ s)) 1
      = ((m + 1).factorial : ℂ) * (liCoeff (m + 1) : ℂ) := by
  have := iteratedDeriv_eq_tsum_liFormulaSummand m
  rw [show (fun s => s ^ m * logXi s) = fun s => s ^ m * Complex.log (LeanClassics.Lagarias.ξ s)
    from rfl] at this
  rw [this, tsum_liFormulaSummand _ (summable_liFormulaSummand m)]
  push_cast
  ring
