import LeanClassics.UnifyAll
-- Control for UnifySeries/UnifyRiesz/UnifyHL/UnifyAll: every example before "Positive controls" MUST fail (lines are
-- pinned in controls/plant_unify_b.sh); the positive controls after it MUST NOT. Each is a near miss.
open Complex Filter Topology Asymptotics LeanClassics.SBMGen LeanClassics.Abscissa
open scoped ArithmeticFunction.Moebius

-- 1. ζ'/ζ continuation to the closed half-plane Re s ≥ b
example (b : ℝ) : ZeroFreeRight b ↔ ∃ g : ℂ → ℂ, DifferentiableOn ℂ g {s | b ≤ s.re} ∧
    ∀ s : ℂ, 1 < s.re → g s = deriv riemannZeta s / riemannZeta s + (s - 1)⁻¹ :=
  LeanClassics.UnifySeries.zeroFreeRight_iff_logDeriv_continuation b
-- 2. ζ'/ζ continuation without the pole term 1/(s − 1)
example (b : ℝ) : ZeroFreeRight b ↔ ∃ g : ℂ → ℂ, DifferentiableOn ℂ g {s | b < s.re} ∧
    ∀ s : ℂ, 1 < s.re → g s = deriv riemannZeta s / riemannZeta s :=
  LeanClassics.UnifySeries.zeroFreeRight_iff_logDeriv_continuation b
-- 3. Möbius series converging on the closed ray σ ≥ b
example (b : ℝ) : ZeroFreeRight b ↔ ∀ σ : ℝ, b ≤ σ → ∃ L : ℝ,
    Tendsto (fun N : ℕ => ∑ n ∈ Finset.Icc 1 N, (μ n : ℝ) / (n : ℝ) ^ σ) atTop (𝓝 L) :=
  LeanClassics.UnifySeries.zeroFreeRight_iff_moebius_series_converges b
-- 4. Liouville series converging on the closed ray σ ≥ b
example (b : ℝ) : ZeroFreeRight b ↔ ∀ σ : ℝ, b ≤ σ → ∃ L : ℝ,
    Tendsto (fun N : ℕ => ∑ n ∈ Finset.Icc 1 N, (ArithmeticFunction.liouville n : ℝ) / (n : ℝ) ^ σ) atTop (𝓝 L) :=
  LeanClassics.UnifySeries.zeroFreeRight_iff_liouville_series_converges b
-- 5. ∑ μ(n)/n with exponent b − 1 and ε = 0
example (b : ℝ) : ZeroFreeRight b ↔ ∀ ε : ℝ, 0 < ε →
    (fun N : ℕ => ∑ n ∈ Finset.Icc 1 N, (μ n : ℝ) / n) =O[atTop] fun N : ℕ => (N : ℝ) ^ (b - 1) :=
  LeanClassics.UnifySeries.zeroFreeRight_iff_sum_moebius_div_isBigO b
-- 6. ∑ μ(n)/n with the Mertens exponent b + ε (the −1 shift dropped)
example (b : ℝ) : ZeroFreeRight b ↔ ∀ ε : ℝ, 0 < ε →
    (fun N : ℕ => ∑ n ∈ Finset.Icc 1 N, (μ n : ℝ) / n) =O[atTop] fun N : ℕ => (N : ℝ) ^ (b + ε) :=
  LeanClassics.UnifySeries.zeroFreeRight_iff_sum_moebius_div_isBigO b
-- 7. Riesz with exponent b + ε (the halving dropped)
example (b : ℝ) : ZeroFreeRight b ↔ ∀ ε > (0 : ℝ), LeanClassics.Riesz.riesz =O[atTop] fun x : ℝ => x ^ (b + ε) :=
  LeanClassics.UnifyRiesz.zeroFreeRight_iff_riesz_bound b
-- 8. Riesz with ε = 0
example (b : ℝ) : ZeroFreeRight b ↔ ∀ ε > (0 : ℝ), LeanClassics.Riesz.riesz =O[atTop] fun x : ℝ => x ^ (b / 2) :=
  LeanClassics.UnifyRiesz.zeroFreeRight_iff_riesz_bound b
-- 9. Báez-Duarte with exponent b/2 + ε (the −1 shift dropped)
example (b : ℝ) : ZeroFreeRight b ↔
    ∀ ε > (0 : ℝ), LeanClassics.BaezDuarte.c =O[atTop] fun k : ℕ => (k : ℝ) ^ (b / 2 + ε) :=
  LeanClassics.UnifyRiesz.zeroFreeRight_iff_c_bound b
-- 10. Hardy–Littlewood with exponent b/2 + ε (the −1/2 shift dropped)
example (b : ℝ) : ZeroFreeRight b ↔
    ∀ ε > (0 : ℝ), LeanClassics.HardyLittlewood.hl =O[atTop] fun x : ℝ => x ^ (b / 2 + ε) :=
  LeanClassics.UnifyHL.zeroFreeRight_iff_hl_bound b
-- 11. Hardy–Littlewood on a line b ≥ 1 with ε = 0
example (b : ℝ) (h : ZeroFreeRight b) : ∀ ε > (0 : ℝ),
    LeanClassics.HardyLittlewood.hl =O[atTop] fun x : ℝ => x ^ (b / 2 - 1 / 2) :=
  LeanClassics.UnifyHL.hl_bound_of_zeroFreeRight h
-- 12. RH as Riesz with the line exponent 1/2 + ε instead of 1/4 + ε
example : RiemannHypothesis ↔ ∀ ε > (0 : ℝ), LeanClassics.Riesz.riesz =O[atTop] fun x : ℝ => x ^ ((1 : ℝ) / 2 + ε) :=
  LeanClassics.UnifyAll.riemannHypothesis_iff_riesz_bound_of_master
-- 13. RH as Báez-Duarte with −1/2 + ε instead of −3/4 + ε
example : RiemannHypothesis ↔
    ∀ ε > (0 : ℝ), LeanClassics.BaezDuarte.c =O[atTop] fun k : ℕ => (k : ℝ) ^ (-(1 : ℝ) / 2 + ε) :=
  LeanClassics.UnifyAll.riemannHypothesis_iff_c_bound_of_master
-- 14. Báez-Duarte's converse step without b ≥ 0
example (b : ℝ) (hb1 : b < 1)
    (hc : ∀ ε > (0 : ℝ), LeanClassics.BaezDuarte.c =O[atTop] fun k : ℕ => (k : ℝ) ^ (b / 2 - 1 + ε)) :
    ∀ ε > (0 : ℝ), LeanClassics.Riesz.riesz =O[atTop] fun x : ℝ => x ^ (b / 2 + ε) :=
  LeanClassics.UnifyRiesz.riesz_bound_of_c_bound hb1 hc

-- 15. ∑ λ(n)/n with ε = 0
example (b : ℝ) : ZeroFreeRight b ↔ ∀ ε : ℝ, 0 < ε →
    (fun N : ℕ => ∑ n ∈ Finset.Icc 1 N, (ArithmeticFunction.liouville n : ℝ) / n) =O[atTop]
      fun N : ℕ => (N : ℝ) ^ (b - 1) :=
  LeanClassics.UnifyLiouvilleDiv.zeroFreeRight_iff_sum_liouville_div_isBigO b
-- 16. ∑ λ(n)/n → 1 instead of 0
example : Tendsto (fun N : ℕ => ∑ n ∈ Finset.Icc 1 N, (ArithmeticFunction.liouville n : ℝ) / n) atTop (𝓝 1) :=
  LeanClassics.UnifyLiouvilleDiv.tendsto_sum_liouville_div

-- Positive controls: the true statements, retyped
example (b : ℝ) : (∃ s : ℂ, riemannZeta s = 0 ∧ b < s.re) ∨
    (∀ ε > (0 : ℝ), LeanClassics.Riesz.riesz =O[atTop] fun x : ℝ => x ^ (b / 2 + ε)) := by
  by_cases h : ∀ s : ℂ, riemannZeta s = 0 → s.re ≤ b
  · exact Or.inr ((LeanClassics.UnifyRiesz.zeroFreeRight_iff_riesz_bound b).mp h)
  · push Not at h
    obtain ⟨s, hs, hlt⟩ := h
    exact Or.inl ⟨s, hs, hlt⟩
example : ∀ ε > (0 : ℝ),
    LeanClassics.HardyLittlewood.hl =O[atTop] fun x : ℝ => x ^ ((3 : ℝ) / 2 - 1 / 2 + ε) :=
  (LeanClassics.UnifyHL.zeroFreeRight_iff_hl_bound 3).mp (zeroFreeRight_of_one_le (by norm_num))
example : RiemannHypothesis ↔ ∀ ε > (0 : ℝ),
    LeanClassics.HardyLittlewood.hl =O[atTop] fun x : ℝ => x ^ (-(1 : ℝ) / 4 + ε) :=
  LeanClassics.UnifyAll.riemannHypothesis_iff_hl_bound_of_master
example (b : ℝ) : List.TFAE [ZeroFreeRight b, zeroAbscissa ≤ b,
    ∀ ε > (0 : ℝ), LeanClassics.Riesz.riesz =O[atTop] fun x : ℝ => x ^ (b / 2 + ε),
    ∀ ε : ℝ, 0 < ε → (fun N : ℕ => ∑ n ∈ Finset.Icc 1 N, (μ n : ℝ) / n) =O[atTop]
      fun N : ℕ => (N : ℝ) ^ (b - 1 + ε)] := by
  have h := LeanClassics.UnifyAll.master_tfae_all b
  tfae_have 1 ↔ 2 := h.out 1 2
  tfae_have 1 ↔ 3 := h.out 1 14
  tfae_have 1 ↔ 4 := h.out 1 13
  tfae_finish
example : RiemannHypothesis ↔ ∀ σ : ℝ, 1 / 2 < σ → ∃ L : ℝ,
    Tendsto (fun N : ℕ => ∑ n ∈ Finset.Icc 1 N, (ArithmeticFunction.liouville n : ℝ) / (n : ℝ) ^ σ) atTop (𝓝 L) :=
  LeanClassics.UnifyAll.riemannHypothesis_iff_liouville_series_converges_of_master
example : Tendsto (fun N : ℕ => ∑ n ∈ Finset.Icc 1 N, (ArithmeticFunction.liouville n : ℝ) / n) atTop (𝓝 0) :=
  LeanClassics.UnifyLiouvilleDiv.tendsto_sum_liouville_div
