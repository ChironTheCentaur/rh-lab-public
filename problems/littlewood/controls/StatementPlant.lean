import Littlewood

/-!
PLANTED CONTROL: each theorem below reuses a real proof on a wrong statement and MUST fail to
elaborate. `controls/statement_plant.sh` checks that `lean` reports at least one error inside each
planted theorem (compared as a set of theorem names) and none outside them.
`controls/StatementPlantTrue.lean` has the same proof terms on the true statements and must compile.
-/

open Complex Set

namespace StatementPlant

/-- Weight measured from the right edge `b` instead of the left edge `a`. -/
theorem weightFromRight {f : ℂ → ℂ} {a b c d : ℝ} (hab : a < b) (hcd : c < d)
    (hf : AnalyticOnNhd ℂ f (Icc a b ×ℂ Icc c d)) (hbd : ∀ z, Littlewood.OnEdge a b c d z → f z ≠ 0) :
    Littlewood.lhs f a b c d =
      2 * Real.pi * ∑ᶠ ρ, (MeromorphicOn.divisor f (Icc a b ×ℂ Icc c d) ρ : ℝ) * (b - ρ.re) :=
  Littlewood.littlewood hab hcd hf hbd

/-- The factor `2π` replaced by `π`. -/
theorem piNotTwoPi {f : ℂ → ℂ} {a b c d : ℝ} (hab : a < b) (hcd : c < d)
    (hf : AnalyticOnNhd ℂ f (Icc a b ×ℂ Icc c d)) (hbd : ∀ z, Littlewood.OnEdge a b c d z → f z ≠ 0) :
    Littlewood.lhs f a b c d =
      Real.pi * ∑ᶠ ρ, (MeromorphicOn.divisor f (Icc a b ×ℂ Icc c d) ρ : ℝ) * (ρ.re - a) :=
  Littlewood.littlewood hab hcd hf hbd

/-- Weight in the imaginary direction. -/
theorem imaginaryWeight (ρ : ℂ) {a b c d : ℝ} (ha : a < ρ.re) (hb : ρ.re < b) (hc : c < ρ.im)
    (hd : ρ.im < d) : Littlewood.lhs (fun z => z - ρ) a b c d = 2 * Real.pi * (ρ.im - c) :=
  Littlewood.lhs_sub_const ρ ha hb hc hd

/-- A zero to the left of the rectangle still counted. -/
theorem zeroOutside (ρ : ℂ) {a b c d : ℝ} (ha : ρ.re < a) (hb : ρ.re < b) (hc : c < ρ.im)
    (hd : ρ.im < d) : Littlewood.lhs (fun z => z - ρ) a b c d = 2 * Real.pi * (ρ.re - a) :=
  Littlewood.lhs_sub_const ρ ha hb hc hd

/-- The zero-free case with a nonzero right side. -/
theorem zeroFreeOne {g : ℂ → ℂ} {a b c d p q r s : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    (hsub : Icc a b ×ℂ Icc c d ⊆ Littlewood.box p q r s)
    (hg : DifferentiableOn ℂ g (Littlewood.box p q r s))
    (hg0 : ∀ z ∈ Littlewood.box p q r s, g z ≠ 0) : Littlewood.lhs g a b c d = 1 :=
  Littlewood.lhs_eq_zero_of_ne_zero hab hcd hsub hg hg0

end StatementPlant
