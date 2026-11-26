import LeanClassics.WeilLi
-- Control for WeilBombieri/WeilLi: every example in part A MUST fail (one error line each, checked as a set by
-- controls/plant_weil_bombieri.sh); every example in part B MUST be accepted.
open Complex Zeta23 Zeta23.EF LeanClassics.Weil
open scoped ComplexConjugate ComplexOrder ContDiff

-- A. Near misses (each is false or not what is proved).
-- A1. Bombieri's criterion without the support condition in (0, ∞).
example : RiemannHypothesis ↔ ∀ g : ℝ → ℂ, ContDiff ℝ ∞ g → HasCompactSupport g → 0 ≤ bombieriSum g :=
  riemannHypothesis_iff_bombieri
-- A2. Bombieri's criterion with strict positivity (false: g = 0).
example : RiemannHypothesis ↔ ∀ g : ℝ → ℂ, ContDiff ℝ ∞ g → HasCompactSupport g → tsupport g ⊆ Set.Ioi 0 →
    0 < bombieriSum g := riemannHypothesis_iff_bombieri
-- A3. The Mellin transport without the factor e^{u/2}.
example (g : ℝ → ℂ) (s : ℂ) : mellin g s = paperFT (fun u => g (Real.exp u)) (gammaOf s) := mellin_eq_paperFT g s
-- A4. ĝ_n(s) with (1 + 1/s)ⁿ.
example (n : ℕ) {s : ℂ} (hs : 0 < s.re) : mellin (liTest n) s = 1 - (1 + 1 / s) ^ n := mellin_liTest n hs
-- A5. Bombieri's sum at g_n is λ_n (the factor 2 dropped).
example (n : ℕ) : bombieriSum (liTest n) = (LeanClassics.Li.liCoeff n : ℂ) := bombieriSum_liTest n
-- A6. The moments with (k+1)! in the numerator.
example (k : ℕ) {s : ℂ} (hs : 0 < s.re) :
    ∫ t in Set.Ioi (0 : ℝ), (t : ℂ) ^ k * cexp (-s * t) = ((k + 1).factorial : ℂ) / s ^ (k + 1) := integral_pow_mul_cexp k hs
-- A7. Li's form strictly positive for every n, including n = 0 (false: g_0 = 0).
example : RiemannHypothesis ↔ ∀ n : ℕ, 0 < bombieriSum (liTest n) := riemannHypothesis_iff_bombieriSum_liTest_nonneg
-- A8. ĝ_n(s) without Re s > 0.
example (n : ℕ) (s : ℂ) : mellin (liTest n) s = 1 - (1 - 1 / s) ^ n := mellin_liTest n

-- B. Positive controls: the true statements and definitions, retyped, are accepted.
example : RiemannHypothesis ↔ ∀ g : ℝ → ℂ, ContDiff ℝ ∞ g → HasCompactSupport g → tsupport g ⊆ Set.Ioi 0 →
    0 ≤ bombieriSum g := riemannHypothesis_iff_bombieri
example (g : ℝ → ℂ) (s : ℂ) : mellin g s = paperFT (toAdd g) (gammaOf s) := mellin_eq_paperFT g s
example (g : ℝ → ℂ) (u : ℝ) : toAdd g u = g (Real.exp u) * ((Real.exp (u / 2) : ℝ) : ℂ) := rfl
example (g : ℝ → ℂ) : bombieriSum g =
    ∑' ρ : Z.carrier, (Z.mult ρ : ℂ) * mellin g ρ * conj (mellin g (1 - conj (ρ : ℂ))) := rfl
example (g : ℝ → ℂ) : bombieriSum g = Z.W (toAdd g) (toAdd g) := bombieriSum_eq_W g
example (n : ℕ) : liTest n = (Set.Ioo 0 1).indicator fun x => ∑ j ∈ Finset.range n,
    ((n.choose (j + 1) : ℕ) : ℂ) * ((Real.log x : ℝ) : ℂ) ^ j / (j.factorial : ℂ) := rfl
example (n : ℕ) {s : ℂ} (hs : 0 < s.re) : mellin (liTest n) s = 1 - (1 - 1 / s) ^ n := mellin_liTest n hs
example (n : ℕ) : bombieriSum (liTest n) = 2 * (LeanClassics.Li.liCoeff n : ℂ) := bombieriSum_liTest n
example (n : ℕ) : LeanClassics.Li.liCoeff n = ∑' ρ : LeanClassics.ZeroSum.StripZero,
    ((analyticOrderAt riemannZeta ρ.1).toNat : ℝ) * (1 - (1 - 1 / ρ.1) ^ n).re := rfl
example (k : ℕ) {s : ℂ} (hs : 0 < s.re) :
    ∫ t in Set.Ioi (0 : ℝ), (t : ℂ) ^ k * cexp (-s * t) = (k.factorial : ℂ) / s ^ (k + 1) := integral_pow_mul_cexp k hs
example : RiemannHypothesis ↔ ∀ n : ℕ, 1 ≤ n → 0 ≤ bombieriSum (liTest n) :=
  riemannHypothesis_iff_bombieriSum_liTest_nonneg
