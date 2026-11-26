import LeanClassics.PrimeGapsB
-- Control for PrimeGapsB: every example before "Positive controls" MUST fail (lines are pinned in
-- controls/plant_primegapsb.sh); the positive controls after it MUST NOT.
open Real Filter Asymptotics LeanClassics.SBMGen LeanClassics.PrimeGapsB

-- 1. Gap x^b with no log² factor
example {b : ℝ} (hb : ZeroFreeRight b) (hb1 : b < 1) :
    ∃ C : ℝ, ∀ᶠ x : ℝ in atTop, ∃ p : ℕ, p.Prime ∧ x < p ∧ (p : ℝ) ≤ x + C * x ^ b :=
  exists_prime_between_of_zeroFreeRight hb hb1
-- 2. Gap with the b < 1 hypothesis dropped
example {b : ℝ} (hb : ZeroFreeRight b) :
    ∃ C : ℝ, ∀ᶠ x : ℝ in atTop,
      ∃ p : ℕ, p.Prime ∧ x < p ∧ (p : ℝ) ≤ x + C * (x ^ b * Real.log x ^ 2) :=
  exists_prime_between_of_zeroFreeRight hb
-- 3. θ bound with no log² factor
example {b : ℝ} (hb : ZeroFreeRight b) :
    (fun x : ℝ => Chebyshev.theta x - x) =O[atTop] fun x : ℝ => x ^ b :=
  theta_sub_isBigO_of_zeroFreeRight hb
-- 4. The general step with C > |C₀| instead of C > (1 + K)|C₀|
example {g : ℝ → ℝ} {C₀ K X C : ℝ} (hK : 0 ≤ K)
    (hθ : ∀ x, X ≤ x → |Chebyshev.theta x - x| ≤ C₀ * g x)
    (hpos : ∀ x, X ≤ x → 0 < g x)
    (hdbl : ∀ᶠ x : ℝ in atTop, ∀ y, x ≤ y → y ≤ 2 * x → g y ≤ K * g x)
    (hCbig : |C₀| < C)
    (hsmall : ∀ᶠ x : ℝ in atTop, C * g x ≤ x) :
    ∀ᶠ x : ℝ in atTop, ∃ p : ℕ, p.Prime ∧ x < p ∧ (p : ℝ) ≤ x + C * g x :=
  exists_prime_of_theta_bound hK hθ hpos hdbl hCbig hsmall
-- 5. The b < 1 hypothesis "discharged" at b = 1
example (hb : ZeroFreeRight 1) :
    ∃ C : ℝ, ∀ᶠ x : ℝ in atTop,
      ∃ p : ℕ, p.Prime ∧ x < p ∧ (p : ℝ) ≤ x + C * (x ^ (1 : ℝ) * Real.log x ^ 2) :=
  exists_prime_between_of_zeroFreeRight hb (by norm_num)

-- Positive controls: the true statements, retyped, are accepted.
example {b : ℝ} (hb : ZeroFreeRight b) (hb1 : b < 1) :
    ∃ C : ℝ, ∀ᶠ x : ℝ in atTop,
      ∃ p : ℕ, p.Prime ∧ x < p ∧ (p : ℝ) ≤ x + C * (x ^ b * Real.log x ^ 2) :=
  exists_prime_between_of_zeroFreeRight hb hb1
example {b : ℝ} (hb : ZeroFreeRight b) :
    (fun x : ℝ => Chebyshev.theta x - x) =O[atTop] fun x : ℝ => x ^ b * Real.log x ^ 2 :=
  theta_sub_isBigO_of_zeroFreeRight hb
example {g : ℝ → ℝ} {C₀ K X C : ℝ} (hK : 0 ≤ K)
    (hθ : ∀ x, X ≤ x → |Chebyshev.theta x - x| ≤ C₀ * g x)
    (hpos : ∀ x, X ≤ x → 0 < g x)
    (hdbl : ∀ᶠ x : ℝ in atTop, ∀ y, x ≤ y → y ≤ 2 * x → g y ≤ K * g x)
    (hCbig : (1 + K) * |C₀| < C)
    (hsmall : ∀ᶠ x : ℝ in atTop, C * g x ≤ x) :
    ∀ᶠ x : ℝ in atTop, ∃ p : ℕ, p.Prime ∧ x < p ∧ (p : ℝ) ≤ x + C * g x :=
  exists_prime_of_theta_bound hK hθ hpos hdbl hCbig hsmall
