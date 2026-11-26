import LeanClassics.UnifySharp
-- Control for UnifySharp: every example before "Positive controls" MUST fail (lines are pinned in
-- controls/plant_unifysharp.sh); the positive controls after it MUST NOT.
open Real Filter Asymptotics LeanClassics.SBMGen LeanClassics.UnifySharp

-- 1. sharp ψ with log x instead of log² x
example (b : ℝ) : ZeroFreeRight b ↔
    (fun x : ℝ => Chebyshev.psi x - x) =O[atTop] fun x : ℝ => x ^ b * Real.log x := zeroFreeRight_iff_psi_sharp b
-- 2. sharp θ with no log factor
example (b : ℝ) : ZeroFreeRight b ↔
    (fun x : ℝ => Chebyshev.theta x - x) =O[atTop] fun x : ℝ => x ^ b := zeroFreeRight_iff_theta_sharp b
-- 3. the log² absorption with ε = 0
example (b : ℝ) : (fun x : ℝ => x ^ b * Real.log x ^ 2) =O[atTop] fun x : ℝ => x ^ (b + 0) :=
  rpow_mul_log_sq_isBigO b (lt_irrefl 0)
-- 4. the 32-way list has 31 rows
example (b : ℝ) : (LeanClassics.UnifyLiu.masterRows b ++
    [(fun x : ℝ => Chebyshev.psi x - x) =O[atTop] fun x : ℝ => x ^ b * Real.log x ^ 2,
     (fun x : ℝ => Chebyshev.theta x - x) =O[atTop] fun x : ℝ => x ^ b * Real.log x ^ 2]).length = 31 := rfl

-- Positive controls: the true statements, retyped, are accepted.
example (b : ℝ) : ZeroFreeRight b ↔
    (fun x : ℝ => Chebyshev.psi x - x) =O[atTop] fun x : ℝ => x ^ b * Real.log x ^ 2 := zeroFreeRight_iff_psi_sharp b
example (b : ℝ) : ZeroFreeRight b ↔
    (fun x : ℝ => Chebyshev.theta x - x) =O[atTop] fun x : ℝ => x ^ b * Real.log x ^ 2 :=
  zeroFreeRight_iff_theta_sharp b
example (b : ℝ) : List.TFAE (LeanClassics.UnifyLiu.masterRows b ++
    [(fun x : ℝ => Chebyshev.psi x - x) =O[atTop] fun x : ℝ => x ^ b * Real.log x ^ 2,
     (fun x : ℝ => Chebyshev.theta x - x) =O[atTop] fun x : ℝ => x ^ b * Real.log x ^ 2]) := master_tfae_sharp b
