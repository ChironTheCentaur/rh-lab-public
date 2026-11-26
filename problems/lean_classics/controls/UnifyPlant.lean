import LeanClassics.Unify
import LeanClassics.UnifyArith
-- Control for Abscissa/MertensB/Unify/UnifyArith: every example before "Positive controls" MUST fail (lines are pinned in
-- controls/plant_unify.sh); the positive controls after it MUST NOT. Each is a near miss.
open Complex Filter Asymptotics LeanClassics.SBMGen LeanClassics.Abscissa LeanClassics.Unify
open scoped ArithmeticFunction.Moebius

-- 1. Lagarias on the closed half-plane Re s ≥ b
example (b : ℝ) : ZeroFreeRight b ↔ ∀ s : ℂ, b ≤ s.re → LeanClassics.Lagarias.ξ s ≠ 0 → 0 < (logDeriv LeanClassics.Lagarias.ξ s).re :=
  zeroFreeRight_iff_re_logDeriv_xi_pos b
-- 2. Sondow–Dumitrescu on the closed ray [b, ∞)
example (b : ℝ) : ZeroFreeRight b ↔
    ∀ t : ℝ, StrictMonoOn (fun σ : ℝ => ‖LeanClassics.Lagarias.ξ ((σ : ℂ) + t * I)‖) (Set.Ici b) :=
  zeroFreeRight_iff_strictMonoOn_norm_xi b
-- 3. continuation to the closed half-plane
example (b : ℝ) : ZeroFreeRight b ↔ ∃ g : ℂ → ℂ, DifferentiableOn ℂ g {s | b ≤ s.re} ∧
    ∀ s : ℂ, 1 < s.re → g s = (riemannZeta s)⁻¹ := zeroFreeRight_iff_inv_zeta_continuation b
-- 4. Mertens with ε = 0
example (b : ℝ) : ZeroFreeRight b ↔ ∀ ε > (0 : ℝ), (fun n : ℕ => ∑ k ∈ Finset.Icc 1 n, (μ k : ℂ)) =O[atTop]
    fun n : ℕ => (n : ℝ) ^ b := zeroFreeRight_iff_mertens_bound b
-- 5. strict Θ < b
example (b : ℝ) : ZeroFreeRight b ↔ zeroAbscissa < b := zeroFreeRight_iff_zeroAbscissa_le b
-- 6. strict lower bound 1/2 < Θ
example : 1 / 2 < zeroAbscissa := half_le_zeroAbscissa
-- 7. strict upper bound Θ < 1
example : zeroAbscissa < 1 := zeroAbscissa_le_one
-- 8. Littlewood's bound on a line left of 1/2
example (b : ℝ) (h : ZeroFreeRight b) (hb1 : b < 1) : ∀ ε > 0,
    (fun n : ℕ => ∑ k ∈ Finset.Icc 1 n, (μ k : ℂ)) =O[atTop] fun n : ℕ => (n : ℝ) ^ (b + ε) :=
  LeanClassics.MertensB.mertens_bound_of_zeroFreeRight h (by linarith) hb1
-- 9. RH as Θ = 1
example : RiemannHypothesis ↔ zeroAbscissa = 1 := riemannHypothesis_iff_zeroAbscissa_eq_half
-- 10. Salem up to σ = 1
example (b : ℝ) : ZeroFreeRight b ↔ ∀ σ : ℝ, b < σ → 0 < σ → σ ≤ 1 → LeanClassics.Salem.SalemCondition σ :=
  zeroFreeRight_iff_salem b
-- 11. Liouville with ε = 0
example (b : ℝ) : ZeroFreeRight b ↔ ∀ ε : ℝ, 0 < ε →
    (fun N : ℕ => ∑ n ∈ Finset.Icc 1 N, (ArithmeticFunction.liouville n : ℝ)) =O[atTop]
      fun N : ℕ => (N : ℝ) ^ b := LeanClassics.UnifyArith.zeroFreeRight_iff_liouville_bound b
-- 12. Redheffer's determinant against n^{b−ε}
example (b : ℝ) : ZeroFreeRight b ↔ ∀ ε > (0 : ℝ),
    (fun n : ℕ => ((LeanClassics.Redheffer.redheffer n).det : ℂ)) =O[atTop]
      fun n : ℕ => (n : ℝ) ^ (b - ε) := LeanClassics.UnifyArith.zeroFreeRight_iff_det_redheffer_bound b

-- Positive controls: the true statements, retyped
example (b : ℝ) : (∃ s : ℂ, riemannZeta s = 0 ∧ b < s.re) ∨
    (∀ ε > (0 : ℝ), (fun n : ℕ => ∑ k ∈ Finset.Icc 1 n, (ArithmeticFunction.moebius k : ℂ)) =O[atTop]
      fun n : ℕ => (n : ℝ) ^ (b + ε)) := by
  by_cases h : ∀ s : ℂ, riemannZeta s = 0 → s.re ≤ b
  · exact Or.inr ((zeroFreeRight_iff_mertens_bound b).mp h)
  · push Not at h
    obtain ⟨s, hs, hlt⟩ := h
    exact Or.inl ⟨s, hs, hlt⟩
example : RiemannHypothesis ↔ sInf {b : ℝ | ∀ s : ℂ, riemannZeta s = 0 → s.re ≤ b} = 1 / 2 :=
  riemannHypothesis_iff_zeroAbscissa_eq_half
example (b : ℝ) : List.TFAE [ZeroFreeRight b, zeroAbscissa ≤ b,
    ∀ s : ℂ, b < s.re → LeanClassics.Lagarias.ξ s ≠ 0 → 0 < (logDeriv LeanClassics.Lagarias.ξ s).re] := by
  have h := master_tfae b
  tfae_have 1 ↔ 2 := h.out 1 2
  tfae_have 1 ↔ 3 := h.out 1 3
  tfae_finish
example : RiemannHypothesis ↔ ∀ ε : ℝ, 0 < ε →
    (fun N : ℕ => ∑ n ∈ Finset.Icc 1 N, (ArithmeticFunction.liouville n : ℝ)) =O[atTop]
      fun N : ℕ => (N : ℝ) ^ ((1 : ℝ) / 2 + ε) :=
  LeanClassics.UnifyArith.riemannHypothesis_iff_liouville_bound_of_master
