import LeanClassics.MertensRH
import LeanClassics.RedhefferRH
import LeanClassics.Riesz
import LeanClassics.HardyLittlewood
import LeanClassics.BaezDuarte
-- Control for the Littlewood, Redheffer, Riesz, Hardy–Littlewood and Báez-Duarte criteria: lines 13, 18, 22, 26,
-- 30, 35 and 40 MUST each fail; the positive controls after line 41 MUST NOT. Each failing example states a near miss.
open Filter Asymptotics LeanClassics
open scoped ArithmeticFunction.Moebius

-- 1. Littlewood with exponent 1/4 + ε instead of 1/2 + ε
example : RiemannHypothesis ↔ ∀ ε > 0, (fun n : ℕ => ∑ k ∈ Finset.Icc 1 n, (μ k : ℂ)) =O[atTop] fun n : ℕ => (n : ℝ) ^ ((1 : ℝ) / 4 + ε) :=
  MertensRH.riemannHypothesis_iff_mertens_bound

-- 2. RH ⇒ M(n) = O(n^{1/2 + ε}) with ε = 0 allowed
example (h : RiemannHypothesis) : ∀ ε ≥ 0, (fun n : ℕ => ∑ k ∈ Finset.Icc 1 n, (μ k : ℂ)) =O[atTop]
    fun n : ℕ => (n : ℝ) ^ ((1 : ℝ) / 2 + ε) :=
  MertensRH.mertens_bound_of_riemannHypothesis h

-- 3. Redheffer: det R_{n+1} = M(n) instead of M(n + 1)
example (n : ℕ) : (Redheffer.redheffer (n + 1)).det = ∑ k ∈ Finset.Icc 1 n, (μ k : ℤ) :=
  Redheffer.det_redheffer n

-- 4. Redheffer's criterion with exponent 1/4 + ε
example : RiemannHypothesis ↔ ∀ ε > 0, (fun n : ℕ => ((Redheffer.redheffer n).det : ℂ)) =O[atTop] fun n : ℕ => (n : ℝ) ^ ((1 : ℝ) / 4 + ε) :=
  RedhefferRH.riemannHypothesis_iff_det_redheffer_bound

-- 5. Riesz with exponent 1/8 + ε instead of 1/4 + ε
example : RiemannHypothesis ↔ ∀ ε > 0, Riesz.riesz =O[atTop] fun x : ℝ => x ^ ((1 : ℝ) / 8 + ε) :=
  Riesz.riemannHypothesis_iff_riesz_bound

-- 6. Hardy–Littlewood with exponent −1/2 + ε instead of −1/4 + ε
example : RiemannHypothesis ↔ ∀ ε > 0, HardyLittlewood.hl =O[atTop]
    fun x : ℝ => x ^ (-(1 : ℝ) / 2 + ε) :=
  HardyLittlewood.riemannHypothesis_iff_hl_bound

-- 7. Báez-Duarte with exponent −1 + ε instead of −3/4 + ε
example : RiemannHypothesis ↔ ∀ ε > 0, BaezDuarte.c =O[atTop]
    fun k : ℕ => (k : ℝ) ^ (-(1 : ℝ) + ε) :=
  BaezDuarte.riemannHypothesis_iff_c_bound

-- Positive controls: the true statements, retyped, are accepted.
example : RiemannHypothesis ↔ ∀ ε > 0, (fun n : ℕ => ∑ k ∈ Finset.Icc 1 n, (μ k : ℂ)) =O[atTop] fun n : ℕ => (n : ℝ) ^ ((1 : ℝ) / 2 + ε) :=
  MertensRH.riemannHypothesis_iff_mertens_bound
example (n : ℕ) : (Redheffer.redheffer (n + 1)).det = ∑ k ∈ Finset.Icc 1 (n + 1), (μ k : ℤ) :=
  Redheffer.det_redheffer n
example : RiemannHypothesis ↔ ∀ ε > 0, (fun n : ℕ => ((Redheffer.redheffer n).det : ℂ)) =O[atTop] fun n : ℕ => (n : ℝ) ^ ((1 : ℝ) / 2 + ε) :=
  RedhefferRH.riemannHypothesis_iff_det_redheffer_bound
example : RiemannHypothesis ↔ ∀ ε > 0, Riesz.riesz =O[atTop] fun x : ℝ => x ^ ((1 : ℝ) / 4 + ε) :=
  Riesz.riemannHypothesis_iff_riesz_bound
example : RiemannHypothesis ↔ ∀ ε > 0, HardyLittlewood.hl =O[atTop]
    fun x : ℝ => x ^ (-(1 : ℝ) / 4 + ε) :=
  HardyLittlewood.riemannHypothesis_iff_hl_bound
example : RiemannHypothesis ↔ ∀ ε > 0, BaezDuarte.c =O[atTop]
    fun k : ℕ => (k : ℝ) ^ (-(3 : ℝ) / 4 + ε) :=
  BaezDuarte.riemannHypothesis_iff_c_bound
-- The definitions the criteria are stated with, unfolded (so a changed definition is caught here too).
example (x : ℝ) : Riesz.riesz x =
    ∑' k : ℕ, (-1 : ℂ) ^ k * (x : ℂ) ^ (k + 1) / ((Nat.factorial k : ℂ) * riemannZeta (2 * k + 2)) := rfl
example (x : ℝ) : HardyLittlewood.hl x =
    ∑' k : ℕ, (-(x : ℂ)) ^ (k + 1) / ((Nat.factorial (k + 1) : ℂ) * riemannZeta (2 * k + 3)) := rfl
example (k : ℕ) : BaezDuarte.c k =
    ∑ j ∈ Finset.range (k + 1), (-1 : ℂ) ^ j * (k.choose j : ℂ) / riemannZeta (2 * j + 2) := rfl
example (n : ℕ) (i j : Fin n) : Redheffer.redheffer n i j = if (j : ℕ) = 0 ∨ (i : ℕ) + 1 ∣ (j : ℕ) + 1 then 1 else 0 := rfl
