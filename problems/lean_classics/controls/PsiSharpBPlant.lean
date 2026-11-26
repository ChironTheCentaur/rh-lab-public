import LeanClassics.PsiSharpB
-- Control for PsiSharpB: every example before "Positive controls" MUST fail
-- (lines pinned in controls/plant_psi_sharp_b.sh); the positive controls after it MUST NOT.
open Filter Asymptotics LeanClassics.PsiSharpB LeanClassics.QuasiRH LeanClassics.SBMGen

-- 1. exponent b − 1/8
example {b : ℝ} (hb : ZeroFreeRight b) :
    (fun x : ℝ => Chebyshev.psi x - x) =O[atTop] fun x : ℝ => x ^ (b - 1 / 8) * Real.log x ^ 2 :=
  psi_sub_isBigO_of_zeroFreeRight hb
-- 2. log x instead of log² x
example {b : ℝ} (hb : ZeroFreeRight b) :
    (fun x : ℝ => Chebyshev.psi x - x) =O[atTop] fun x : ℝ => x ^ b * Real.log x :=
  psi_sub_isBigO_of_zeroFreeRight hb
-- 3. no zero-free hypothesis
example {b : ℝ} :
    (fun x : ℝ => Chebyshev.psi x - x) =O[atTop] fun x : ℝ => x ^ b * Real.log x ^ 2 :=
  psi_sub_isBigO_of_zeroFreeRight
-- 4. ψ sharp at 13/16 from OpenAI's 7/8
example (H : OAIQuasiRH) :
    (fun x : ℝ => Chebyshev.psi x - x) =O[atTop] fun x : ℝ => x ^ (13 / 16 : ℝ) * Real.log x ^ 2 :=
  psi_sharp_of_oai H
-- 5. explicit form for b > 1 (the lemma needs b ≤ 1)
example {b : ℝ} (hb : ZeroFreeRight b) :
    ∃ Cψ : ℝ, ∀ x : ℝ, 16 ≤ x → |Chebyshev.psi x - x| ≤ Cψ * (x ^ b * Real.log x ^ 2) :=
  psi_sharp_explicit_b hb
-- 6. the zero offset bound |Im γ| ≤ b − 3/4
example {b : ℝ} (hb : ZeroFreeRight b) (ρ : Zeta23.zetaZeroConfig.carrier) :
    |(Zeta23.gammaOf (ρ : ℂ)).im| ≤ b - 3 / 4 :=
  abs_im_gammaOf_le hb ρ

-- Positive controls: the true statements, retyped, are accepted.
example {b : ℝ} (hb : ZeroFreeRight b) :
    (fun x : ℝ => Chebyshev.psi x - x) =O[atTop] fun x : ℝ => x ^ b * Real.log x ^ 2 :=
  psi_sub_isBigO_of_zeroFreeRight hb
example (H : OAIQuasiRH) :
    (fun x : ℝ => Chebyshev.psi x - x) =O[atTop] fun x : ℝ => x ^ (7 / 8 : ℝ) * Real.log x ^ 2 :=
  psi_sharp_of_oai H
example {b : ℝ} (hb : ZeroFreeRight b) (ρ : Zeta23.zetaZeroConfig.carrier) :
    |(Zeta23.gammaOf (ρ : ℂ)).im| ≤ b - 1 / 2 :=
  abs_im_gammaOf_le hb ρ
