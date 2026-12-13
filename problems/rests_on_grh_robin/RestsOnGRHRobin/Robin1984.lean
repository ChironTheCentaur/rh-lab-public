import Robin1984.Lagarias.Forward
import Robin1984.NicolasLandau.XiZeroConstant
import Robin1984.NicolasLandau.XiDivisorCriticalLine
import OAI.NumberTheory.ExtendedRiemannHypothesis.FormalConjectures

/-!
# Robin1984's RH ⇒ X theorems, resting on grh-lean (label RESTS_ON_GRH)

Conditional theorems of kimihiro64/Robin1984 (ported in problems/robin1984_v435) applied to `riemannHypothesis` from
lsernau/grh-lean @ 72fead102f663d5c7a407964a13dc0cf9d977207 (grh-compact, module `Main`). Statements copied from the
sources with the `hRH` binder removed. NOT unconditional: each is true if grh-lean's proof is right.
-/

namespace RestsOnGRHRobin

/-- Lagarias's inequality for every `n > 5040`, resting on grh-lean.
Source `Robin1984.lagariasElementaryCriterion_of_riemannHypothesis_of_5040_lt` (Lagarias/Forward.lean). -/
theorem lagariasElementaryCriterion_of_5040_lt_onGRH {n : Nat} (hn : 5040 < n) :
    ((ArithmeticFunction.sigma 1 n : Nat) : Real) <=
      (harmonic n : Real) +
        Real.exp (harmonic n : Real) * Real.log (harmonic n : Real) :=
  Robin1984.lagariasElementaryCriterion_of_riemannHypothesis_of_5040_lt OAI.NumberTheory.ExtendedRiemannHypothesis.riemannHypothesis hn

/-- Robin's constant: `∑_ρ |ρ|⁻² = γ + 2 − log 4π` over the zeros of ξ with multiplicity, resting on grh-lean.
Source `Robin1984.robinXiZeroConstant_eq_of_riemannHypothesis` (NicolasLandau/XiZeroConstant.lean). -/
theorem robinXiZeroConstant_eq_onGRH :
    tsum (fun p : RiemannXiDivisorZeroIndex =>
        (Inv.inv (norm (riemannXiDivisorZeroValue p))) ^ (2 : Nat)) =
      Real.eulerMascheroniConstant + 2 -
        Real.log (4 * Real.pi) :=
  Robin1984.robinXiZeroConstant_eq_of_riemannHypothesis OAI.NumberTheory.ExtendedRiemannHypothesis.riemannHypothesis

/-- Every zero of ξ (in Robin1984's divisor indexing) has real part `1/2`, resting on grh-lean.
Source `Robin1984.riemannXiDivisorZeroValue_re_eq_half_of_riemannHypothesis` (NicolasLandau/XiDivisorCriticalLine.lean). -/
theorem riemannXiDivisorZeroValue_re_eq_half_onGRH (p : RiemannXiDivisorZeroIndex) :
    (riemannXiDivisorZeroValue p).re = (1 / 2 : Real) :=
  Robin1984.riemannXiDivisorZeroValue_re_eq_half_of_riemannHypothesis OAI.NumberTheory.ExtendedRiemannHypothesis.riemannHypothesis p

end RestsOnGRHRobin
