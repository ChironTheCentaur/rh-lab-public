import XiJensen3

/-!
PLANTED CONTROL: each theorem below reuses a real proof on a wrong statement (13 of them) and MUST fail to
elaborate. `controls/statement_plant.sh` checks that `lean` reports at least one error inside each
planted theorem (compared as a set of theorem names) and none outside them.
-/

open JensenPolya XiJensen3

namespace StatementPlant

/-- `X³ + 1` (sequence `1, 0, 0, 1`): `higherTuran = −1`, two non-real zeros. -/
noncomputable def cubeOne : ℕ → ℝ := fun k => if k = 0 ∨ k = 3 then 1 else 0

/-- The inequality direction reversed. -/
theorem iffReversed {α : ℕ → ℝ} {n : ℕ} (ha : α (n + 3) ≠ 0) :
    IsHyperbolic (jensenPoly α 3 n) ↔ higherTuran α n ≤ 0 :=
  isHyperbolic_jensenPoly_three_iff ha

/-- The theorem must refuse to make `X³ + 1` hyperbolic. -/
theorem cubeOneHyperbolic : IsHyperbolic (jensenPoly cubeOne 3 0) :=
  (isHyperbolic_jensenPoly_three_iff (by norm_num [cubeOne])).mpr (by norm_num [higherTuran, cubeOne])

/-- The discriminant with `9` in place of `27`. -/
theorem discrNine (α : ℕ → ℝ) (n : ℕ) : (jensenCubic α n).discr = 9 * higherTuran α n :=
  discr_jensenCubic α n

/-- The leading-coefficient hypothesis dropped. -/
theorem noLeading {α : ℕ → ℝ} {n : ℕ} :
    IsHyperbolic (jensenPoly α 3 n) ↔ 0 ≤ higherTuran α n :=
  isHyperbolic_jensenPoly_three_iff

/-- The gap bound `1/2` instead of `1`. -/
theorem gapHalf {α : ℕ → ℝ} {n : ℕ} (h0 : 0 < α n) (h1 : 0 < α (n + 1))
    (h2 : 0 < α (n + 2)) (h3 : 0 < α (n + 3))
    (hx : 0 < 1 - α n * α (n + 2) / α (n + 1) ^ 2)
    (hy : 0 < 1 - α (n + 1) * α (n + 3) / α (n + 2) ^ 2) :
    0 ≤ higherTuran α n ↔
      |1 / √(1 - α (n + 1) * α (n + 3) / α (n + 2) ^ 2) -
        1 / √(1 - α n * α (n + 2) / α (n + 1) ^ 2)| ≤ 1 / 2 :=
  higherTuran_nonneg_iff h0 h1 h2 h3 hx hy

/-- The gap condition without square roots. -/
theorem gapNoSqrt {α : ℕ → ℝ} {n : ℕ} (h0 : 0 < α n) (h1 : 0 < α (n + 1))
    (h2 : 0 < α (n + 2)) (h3 : 0 < α (n + 3))
    (hx : 0 < 1 - α n * α (n + 2) / α (n + 1) ^ 2)
    (hy : 0 < 1 - α (n + 1) * α (n + 3) / α (n + 2) ^ 2) :
    0 ≤ higherTuran α n ↔
      |1 / (1 - α (n + 1) * α (n + 3) / α (n + 2) ^ 2) -
        1 / (1 - α n * α (n + 2) / α (n + 1) ^ 2)| ≤ 1 :=
  higherTuran_nonneg_iff h0 h1 h2 h3 hx hy

/-- Degree four from the degree-three criterion. -/
theorem degreeFour (n : ℕ) :
    IsHyperbolic (jensenPoly xiGamma 4 n) ↔ 0 ≤ higherTuran xiGamma n :=
  isHyperbolic_jensenPoly_three_xi_iff n

/-- Index shifted by one. -/
theorem shifted (n : ℕ) :
    IsHyperbolic (jensenPoly xiGamma 3 (n + 1)) ↔ 0 ≤ higherTuran xiGamma n :=
  isHyperbolic_jensenPoly_three_xi_iff n

/-- `ζ` zero-free up to height 15: false (first zero at 14.13…); the lemma covers `|Im s| ≤ 8/5`. -/
theorem zetaTooHigh {s : ℂ} (h1 : 1 / 2 ≤ s.re) (h2 : s.re < 1) (ht : |s.im| ≤ 15) :
    riemannZeta s ≠ 0 :=
  riemannZeta_ne_zero_of_small h1 h2 ht

/-- The higher-order Turán inequality for `γ` with the sign reversed. -/
theorem turanReversed (n : ℕ) : higherTuran xiGamma n ≤ 0 :=
  higherTuran_xiGamma_nonneg n

/-- Degree four for every `n` from the degree-three theorem. -/
theorem degreeFourAll (n : ℕ) : IsHyperbolic (jensenPoly xiGamma 4 n) :=
  isHyperbolic_jensenPoly_three_xiGamma n

/-- The quadratic step with the sector condition weakened to `2c ≤ b²` (zeros in the left
half-plane only). -/
theorem quadWeak (p q b c : ℝ) (h : 0 ≤ 4 * p ^ 3 - q ^ 2) (hc : 0 ≤ c) (hb : 2 * c ≤ b ^ 2) :
    0 ≤ c ^ 4 * (4 * p ^ 3 - q ^ 2) + 12 * p * (b ^ 2 - 2 * c) ^ 2 +
      12 * c ^ 2 * p ^ 2 * (b ^ 2 - 2 * c) + 4 * (3 * (b ^ 2 - 2 * c) - 2 * c) +
      4 * b * c * (c - (b ^ 2 - 2 * c)) * q :=
  core_quad p q b c h hc hb

/-- The sector lemma with only `Re z < 0` assumed (false: `X² + 2X + 2`, see the self-plant). -/
theorem halfPlane {Q : Polynomial ℝ}
    (h : ∀ z : ℂ, Q ≠ 0 → Polynomial.aeval z Q = 0 → z.re < 0) (n : ℕ) :
    0 ≤ higherTuran (jet Q) n :=
  higherTuran_jet_nonneg h n

end StatementPlant
