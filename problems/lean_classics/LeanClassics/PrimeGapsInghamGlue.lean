/-
**G2 rung 4: primes in (x, x + x^θ], θ > 2/3, at the project's half-planes.** `PrimeGapsIngham` instantiated at
Liu's exponent bLiu = 874957019420098947/10^18 (given `QuasiRH.LiuHalfPlane`), at 7/8 (given
`QuasiRH.OAIQuasiRH`), and, as a regression check, under RH (b = 1/2). The exponent 2/3 does not depend on b: any
half-plane b < 1 gives it, which is the point of the method.

The unconditional instance (Liu's half-plane proved in `problems/qrh1_liu_uncond`) is not stated here; that package is
owned by another package.
-/
import LeanClassics.PrimeGapsIngham
import LeanClassics.QuasiRH

open Filter LeanClassics.SBMGen LeanClassics.Abscissa

namespace LeanClassics.PrimeGapsInghamGlue

/-- Given Liu's half-plane: every large x has a prime in (x, x + x^θ], for every θ > 2/3. -/
theorem prime_two_thirds_of_liu (H : QuasiRH.LiuHalfPlane) {θ : ℝ} (hθ : 2 / 3 < θ) :
    ∀ᶠ x : ℝ in atTop, ∃ p : ℕ, p.Prime ∧ x < p ∧ (p : ℝ) ≤ x + x ^ θ :=
  PrimeGapsIngham.exists_prime_between_of_zeroFreeRight_density (QuasiRH.zeroFreeRight_of_liu H)
    (by norm_num [QuasiRH.bLiu]) hθ

/-- Given the 7/8 half-plane: every large x has a prime in (x, x + x^θ], for every θ > 2/3. -/
theorem prime_two_thirds_of_oai (H : QuasiRH.OAIQuasiRH) {θ : ℝ} (hθ : 2 / 3 < θ) :
    ∀ᶠ x : ℝ in atTop, ∃ p : ℕ, p.Prime ∧ x < p ∧ (p : ℝ) ≤ x + x ^ θ :=
  PrimeGapsIngham.exists_prime_between_of_zeroFreeRight_density (QuasiRH.zeroFreeRight_of_oai H)
    (by norm_num) hθ

/-- Regression: under RH the same statement (far weaker than Cramér's √x log x, `Cramer.lean`). -/
theorem prime_two_thirds_of_riemannHypothesis (hRH : RiemannHypothesis) {θ : ℝ} (hθ : 2 / 3 < θ) :
    ∀ᶠ x : ℝ in atTop, ∃ p : ℕ, p.Prime ∧ x < p ∧ (p : ℝ) ≤ x + x ^ θ :=
  PrimeGapsIngham.exists_prime_between_of_zeroFreeRight_density
    (riemannHypothesis_iff_zeroFreeRight_half.1 hRH) (by norm_num) hθ

end LeanClassics.PrimeGapsInghamGlue
