import LeanClassics.IdonealL1PartB
-- Control for IdonealL1PartB: every example before "Positive controls" MUST fail (lines are pinned in
-- controls/plant_idoneal_l1_partb.sh); the positive controls after it MUST NOT. Each is a near miss restated with the
-- same proof term.
open LeanClassics.IdonealL1 Zeta23.ThmE

variable {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} (hq : 1 < q) (hχ1 : χ ≠ 1) (hodd : χ.Odd)
  {t : ℝ} (ht : 1 ≤ t)

-- 1. ψ(t/2) (the even-character Γ-factor) instead of ψ((t+1)/2)
example : (logDeriv (completedLSym χ) (t : ℂ)).re = Real.log q / 2 - Real.log Real.pi / 2 + digamma (t / 2) / 2
    + (logDeriv (DirichletCharacter.LFunction χ) (t : ℂ)).re := re_logDeriv_completedLSym_ofReal hq hχ1 hodd ht
-- 2. +½ log π instead of −½ log π
example : (logDeriv (completedLSym χ) (t : ℂ)).re = Real.log q / 2 + Real.log Real.pi / 2
    + digamma ((t + 1) / 2) / 2 + (logDeriv (DirichletCharacter.LFunction χ) (t : ℂ)).re :=
  re_logDeriv_completedLSym_ofReal hq hχ1 hodd ht
-- 3. log q instead of ½ log q
example : (logDeriv (completedLSym χ) (t : ℂ)).re = Real.log q - Real.log Real.pi / 2
    + digamma ((t + 1) / 2) / 2 + (logDeriv (DirichletCharacter.LFunction χ) (t : ℂ)).re :=
  re_logDeriv_completedLSym_ofReal hq hχ1 hodd ht
-- 4. (H) for an even character from the same proof
example (hprim : χ.IsPrimitive) (heven : χ.Even) (H : ReLogDerivLSymTsum χ (LSeam_of hq hprim)) :
    HadamardReChi χ := hadamardReChi_of_tsum hq hprim heven H

-- Positive controls
example : (logDeriv (completedLSym χ) (t : ℂ)).re = Real.log q / 2 - Real.log Real.pi / 2
    + digamma ((t + 1) / 2) / 2 + (logDeriv (DirichletCharacter.LFunction χ) (t : ℂ)).re :=
  re_logDeriv_completedLSym_ofReal hq hχ1 hodd ht
example (hprim : χ.IsPrimitive) (H : ReLogDerivLSymTsum χ (LSeam_of hq hprim)) :
    HadamardReChi χ := hadamardReChi_of_tsum hq hprim hodd H
