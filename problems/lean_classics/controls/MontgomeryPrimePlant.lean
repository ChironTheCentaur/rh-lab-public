import LeanClassics.MontgomeryPrime
-- Control for MontgomeryPrime: every example before "Positive controls" MUST fail
-- (lines pinned in controls/plant_montgomery_prime.sh); the positive controls after it MUST NOT.
open Complex LeanClassics.MontgomeryEF LeanClassics.MontgomeryPrime
open scoped ArithmeticFunction

-- 1. the prime square sum without RH
example : ∃ K : ℝ, 0 ≤ K ∧ ∀ {φ : ℝ → ℂ} {a L : ℝ}, ContDiff ℝ 2 φ → 0 ≤ a → (∀ v, φ v ≠ 0 → |v| ≤ a) → a < L →
    ‖(∑' n : ℕ, ((ArithmeticFunction.vonMangoldt n * Real.log n / n : ℝ) : ℂ) * φ (Real.log n - L))
        - ((L : ℂ) * (∫ v : ℝ, φ v) + ∫ v : ℝ, (v : ℂ) * φ v)‖
      ≤ Ng (WL φ L) * (K + 2 * Real.exp a * Real.exp (-(L / 2))) :=
  prime_sq_sum_rh ‹_›
-- 2. the pole remainder 2 e^a e^{−L/2} with the factor 2 dropped
example (hRH : RiemannHypothesis) : ∃ K : ℝ, 0 ≤ K ∧ ∀ {φ : ℝ → ℂ} {a L : ℝ}, ContDiff ℝ 2 φ → 0 ≤ a →
    (∀ v, φ v ≠ 0 → |v| ≤ a) → a < L →
    ‖(∑' n : ℕ, ((ArithmeticFunction.vonMangoldt n * Real.log n / n : ℝ) : ℂ) * φ (Real.log n - L))
        - ((L : ℂ) * (∫ v : ℝ, φ v) + ∫ v : ℝ, (v : ℂ) * φ v)‖
      ≤ Ng (WL φ L) * (K + Real.exp a * Real.exp (-(L / 2))) :=
  prime_sq_sum_rh hRH
-- 3. the main term 2L ∫ φ instead of L ∫ φ
example (hRH : RiemannHypothesis) : ∃ K : ℝ, 0 ≤ K ∧ ∀ {φ : ℝ → ℂ} {a L : ℝ}, ContDiff ℝ 2 φ → 0 ≤ a →
    (∀ v, φ v ≠ 0 → |v| ≤ a) → a < L →
    ‖(∑' n : ℕ, ((ArithmeticFunction.vonMangoldt n * Real.log n / n : ℝ) : ℂ) * φ (Real.log n - L))
        - (2 * (L : ℂ) * (∫ v : ℝ, φ v) + ∫ v : ℝ, (v : ℂ) * φ v)‖
      ≤ Ng (WL φ L) * (K + 2 * Real.exp a * Real.exp (-(L / 2))) :=
  prime_sq_sum_rh hRH
-- 4. the mean value constant 13 instead of 26
example {ι : Type} [Fintype ι] [DecidableEq ι] (x : ι → ℂ) {freq δ : ι → ℝ} (hinj : Function.Injective freq)
    (hδ : ∀ r, 0 < δ r) (hsep : ∀ r s, r ≠ s → δ r ≤ |freq r - freq s|) {a b : ℝ} :
    |(∫ t in a..b, ‖∑ r, x r * cexp ((freq r : ℂ) * t * I)‖ ^ 2) - (b - a) * ∑ r, ‖x r‖ ^ 2| ≤
      13 * ∑ r, ‖x r‖ ^ 2 / δ r :=
  abs_integral_norm_sq_sum_sub_le x hinj hδ hsep
-- 5. the mean square of P with 26 instead of 52
example {g : ℝ → ℂ} {a L M : ℝ} (hsupp : ∀ v, g v ≠ 0 → |v| ≤ a) (hM : ∀ v, ‖g v‖ ≤ M) (ha : 0 ≤ a) (hL : a < L)
    (T₀ T₁ : ℝ) :
    |(∫ t in T₀..T₁, ‖Pm g L t‖ ^ 2)
        - (T₁ - T₀) * ∑' n : ℕ, ArithmeticFunction.vonMangoldt n ^ 2 / n * ‖g (Real.log n - L)‖ ^ 2|
      ≤ 26 * M ^ 2 * (L + a) ^ 2 * Real.exp (L + a) :=
  integral_norm_sq_Pm hsupp hM ha hL T₀ T₁
-- 6. the weight norm with e^{−L} instead of e^{−L/2}
example {φ : ℝ → ℂ} {a L : ℝ} (hφ : ContDiff ℝ 2 φ) (hsupp : ∀ v, φ v ≠ 0 → |v| ≤ a) (hL : 0 ≤ L) :
    Ng (WL φ L) ≤ Real.exp (-L) * (Ng (Aw φ) + L * Ng (Bw φ)) :=
  Ng_WL_le hφ hsupp hL

-- Positive controls: the true statements, retyped, are accepted.
example (hRH : RiemannHypothesis) : ∃ K : ℝ, 0 ≤ K ∧ ∀ {φ : ℝ → ℂ} {a L : ℝ}, ContDiff ℝ 2 φ → 0 ≤ a →
    (∀ v, φ v ≠ 0 → |v| ≤ a) → a < L →
    ‖(∑' n : ℕ, ((ArithmeticFunction.vonMangoldt n * Real.log n / n : ℝ) : ℂ) * φ (Real.log n - L))
        - ((L : ℂ) * (∫ v : ℝ, φ v) + ∫ v : ℝ, (v : ℂ) * φ v)‖
      ≤ Ng (WL φ L) * (K + 2 * Real.exp a * Real.exp (-(L / 2))) :=
  prime_sq_sum_rh hRH
example {g : ℝ → ℂ} {a L M : ℝ} (hsupp : ∀ v, g v ≠ 0 → |v| ≤ a) (hM : ∀ v, ‖g v‖ ≤ M) (ha : 0 ≤ a) (hL : a < L)
    (T₀ T₁ : ℝ) :
    |(∫ t in T₀..T₁, ‖Pm g L t‖ ^ 2)
        - (T₁ - T₀) * ∑' n : ℕ, ArithmeticFunction.vonMangoldt n ^ 2 / n * ‖g (Real.log n - L)‖ ^ 2|
      ≤ 52 * M ^ 2 * (L + a) ^ 2 * Real.exp (L + a) :=
  integral_norm_sq_Pm hsupp hM ha hL T₀ T₁
example (hRH : RiemannHypothesis) : ∃ K : ℝ, 0 ≤ K ∧ ∀ {g : ℝ → ℂ} {a L M : ℝ}, ContDiff ℝ 2 g → 0 ≤ a →
    (∀ v, g v ≠ 0 → |v| ≤ a) → (∀ v, ‖g v‖ ≤ M) → a < L →
    |(∑' n : ℕ, ArithmeticFunction.vonMangoldt n ^ 2 / n * ‖g (Real.log n - L)‖ ^ 2)
        - (L * (∫ v : ℝ, ‖g v‖ ^ 2) + ∫ v : ℝ, v * ‖g v‖ ^ 2)|
      ≤ Ng (WL (fun v => ((‖g v‖ ^ 2 : ℝ) : ℂ)) L) * (K + 2 * Real.exp a * Real.exp (-(L / 2)))
        + M ^ 2 * Real.exp (-(L - a)) * ((L + a) * (2 * Real.exp ((L + a) / 2) * (L + a))) :=
  diag_rh hRH
