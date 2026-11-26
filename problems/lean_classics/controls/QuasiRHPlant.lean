import LeanClassics.QuasiRH
-- Control for QuasiRH: every example before "Positive controls" MUST fail
-- (lines pinned in controls/plant_quasi_rh.sh); the positive controls after it MUST NOT.
open Filter Asymptotics LeanClassics.QuasiRH LeanClassics.SBMGen LeanClassics.Abscissa
open scoped ArithmeticFunction.Moebius

-- 1. the hypothesis at 3/4 instead of OpenAI's 7/8 (the verbatim statement is pinned)
example (H : ∀ {s : ℂ} (hs : (3 / 4 : ℝ) < s.re), riemannZeta s ≠ 0) : ZeroFreeRight (7 / 8) :=
  zeroFreeRight_of_oai H
-- 2. ψ with exponent 13/16 + ε
example (H : OAIQuasiRH) :
    ∀ ε > (0 : ℝ), (fun x : ℝ => Chebyshev.psi x - x) =O[atTop] fun x : ℝ => x ^ (13 / 16 + ε) :=
  psi_of_oai H
-- 3. no hypothesis
example : ∀ ε > (0 : ℝ), (fun x : ℝ => Chebyshev.psi x - x) =O[atTop] fun x : ℝ => x ^ (7 / 8 + ε) :=
  psi_of_oai
-- 4. Θ ≤ 7/9
example (H : OAIQuasiRH) : zeroAbscissa ≤ 7 / 9 := zeroAbscissa_le_seven_eighths H
-- 5. M(N) with exponent 7/8 − 1 + ε
example (H : OAIQuasiRH) : ∀ ε > (0 : ℝ), (fun n : ℕ => ∑ k ∈ Finset.Icc 1 n, (μ k : ℂ)) =O[atTop]
    fun n : ℕ => (n : ℝ) ^ (7 / 8 - 1 + ε) :=
  mertens_of_oai H
-- 6. Liu's exponent rounded down (874957019420098946/10^18, below B_new)
example (H : LiuHalfPlane) : ∀ ε > (0 : ℝ), (fun x : ℝ => Chebyshev.psi x - x) =O[atTop]
    fun x : ℝ => x ^ ((874957019420098946 / 10 ^ 18 : ℝ) + ε) :=
  psi_of_liu H
-- 7. π − Li with the logarithmic integral from 0 instead of 2
example (H : OAIQuasiRH) :
    ∀ ε > (0 : ℝ), (fun x : ℝ => (Nat.primeCounting ⌊x⌋₊ : ℝ) - ∫ t in (0 : ℝ)..x, 1 / Real.log t)
      =O[atTop] fun x : ℝ => x ^ (7 / 8 + ε) :=
  primeCounting_of_oai H

-- Positive controls: the true statements, retyped, are accepted.
example (H : ∀ {s : ℂ} (hs : (7 / 8 : ℝ) < s.re), riemannZeta s ≠ 0) : ZeroFreeRight (7 / 8) :=
  zeroFreeRight_of_oai H
example (H : OAIQuasiRH) :
    ∀ ε > (0 : ℝ), (fun x : ℝ => Chebyshev.psi x - x) =O[atTop] fun x : ℝ => x ^ (7 / 8 + ε) :=
  psi_of_oai H
example (H : OAIQuasiRH) : zeroAbscissa ≤ 7 / 8 := zeroAbscissa_le_seven_eighths H
example (H : OAIQuasiRH) : ∀ ε > (0 : ℝ), (fun n : ℕ => ∑ k ∈ Finset.Icc 1 n, (μ k : ℂ)) =O[atTop]
    fun n : ℕ => (n : ℝ) ^ (7 / 8 + ε) :=
  mertens_of_oai H
example (H : LiuHalfPlane) : ∀ ε > (0 : ℝ), (fun x : ℝ => Chebyshev.psi x - x) =O[atTop]
    fun x : ℝ => x ^ ((874957019420098947 / 10 ^ 18 : ℝ) + ε) :=
  psi_of_liu H
example (H : OAIQuasiRH) :
    ∀ ε > (0 : ℝ), (fun x : ℝ => (Nat.primeCounting ⌊x⌋₊ : ℝ) - ∫ t in (2 : ℝ)..x, 1 / Real.log t)
      =O[atTop] fun x : ℝ => x ^ (7 / 8 + ε) :=
  primeCounting_of_oai H
