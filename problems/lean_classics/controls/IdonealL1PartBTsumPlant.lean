import LeanClassics.IdonealL1PartBTsum
-- Control for IdonealL1PartBTsum: every example before "Positive controls" MUST fail (lines are pinned in
-- controls/plant_idoneal_l1_partb_tsum.sh); the positive controls after it MUST NOT. Each is a near miss restated
-- with the same proof term.
open LeanClassics.IdonealL1 Zeta23 Zeta23.ThmE

variable {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} (hq : 1 < q) (hprim : χ.IsPrimitive) (hodd : χ.Odd)
  (hχ2 : χ ^ 2 = 1) {δ : ℝ} (hδ : 0 < δ)

-- 1. (H) for an even primitive character
example (heven : χ.Even) : HadamardReChi χ := hadamardReChi_of_primitive_odd hq hprim heven
-- 2. the zero-sum identity with (β − σ) in place of (σ − β)
example {s : ℂ} (hΛs : completedLSym χ s ≠ 0) :
    (logDeriv (completedLSym χ) s).re = ∑' ρ : (LZeros (LSeam_of hq hprim)).carrier,
      (zeroMultL χ ρ : ℝ) * (((ρ : ℂ).re - s.re) / Complex.normSq (s - ρ)) :=
  re_logDeriv_completedLSym_eq_tsum hq hprim hodd hΛs
-- 3. the bound with 2g in place of 4g in the conductor term
example {g : ℝ} (hg : 0 < g) (hg1 : g ≤ 1)
    (hzf : ∀ s : ℂ, DirichletCharacter.LFunction χ s = 0 → 0 < s.re → s.re ≤ 1 - g) :
    Real.log ((riemannZeta ((2 * (1 + δ) : ℝ) : ℂ)).re / (riemannZeta ((1 + δ : ℝ) : ℂ)).re)
        - (δ + δ ^ 2 / (2 * g)) * (-(logDeriv riemannZeta ((1 + δ : ℝ) : ℂ)).re + digamma (1 + δ / 2) / 2)
        - Real.eulerMascheroniConstant * δ / 2 - δ ^ 2 * Real.log (q / Real.pi) / (2 * g)
      ≤ Real.log ‖DirichletCharacter.LFunction χ 1‖ := log_L_one_ge_of_primitive_odd hq hprim hodd hχ2 hg hg1 hzf hδ
-- 4. the OAI instance at g = 1/4
example (H : LeanClassics.SiegelExplicit.OAIDirichletSevenEighths) :
    Real.log ((riemannZeta ((2 * (1 + δ) : ℝ) : ℂ)).re / (riemannZeta ((1 + δ : ℝ) : ℂ)).re)
        - (δ + δ ^ 2 / (2 * (1 / 4))) * (-(logDeriv riemannZeta ((1 + δ : ℝ) : ℂ)).re + digamma (1 + δ / 2) / 2)
        - Real.eulerMascheroniConstant * δ / 2 - δ ^ 2 * Real.log (q / Real.pi) / (4 * (1 / 4))
      ≤ Real.log ‖DirichletCharacter.LFunction χ 1‖ := log_L_one_ge_of_oai_primitive_odd H hq hprim hodd hχ2 hδ

-- Positive controls
example : HadamardReChi χ := hadamardReChi_of_primitive_odd hq hprim hodd
example : ReLogDerivLSymTsum χ (LSeam_of hq hprim) := reLogDerivLSymTsum_holds hq hprim hodd
example (H : LeanClassics.SiegelExplicit.OAIDirichletSevenEighths) :
    Real.log ((riemannZeta ((2 * (1 + δ) : ℝ) : ℂ)).re / (riemannZeta ((1 + δ : ℝ) : ℂ)).re)
        - (δ + δ ^ 2 / (2 * (1 / 8))) * (-(logDeriv riemannZeta ((1 + δ : ℝ) : ℂ)).re + digamma (1 + δ / 2) / 2)
        - Real.eulerMascheroniConstant * δ / 2 - δ ^ 2 * Real.log (q / Real.pi) / (4 * (1 / 8))
      ≤ Real.log ‖DirichletCharacter.LFunction χ 1‖ := log_L_one_ge_of_oai_primitive_odd H hq hprim hodd hχ2 hδ
