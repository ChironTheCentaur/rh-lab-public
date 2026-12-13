import LeanClassics
import RestsOnGRH.OAIProvider
open RestsOnGRH.OAIProvider

/-!
# Our RH ⇒ X theorems resting on grh-lean (label RESTS_ON_GRH, see rh/RESTS_ON_GRH.md)

Each theorem below is a LeanClassics theorem of the form `RiemannHypothesis → X`, applied to
`riemannHypothesis : RiemannHypothesis` from lsernau/grh-lean @ 72fead102f663d5c7a407964a13dc0cf9d977207
(grh-compact, module `Main`). The statement of each corollary is copied from the conditional theorem with the
`hRH` hypothesis removed, so a mismatch fails to elaborate. Nothing here is proved beyond the application: the
content is the conditional theorem plus GRH's proof, and `#print axioms` (AxiomAudit.lean) covers both.

The proof of `riemannHypothesis` is not reviewed by this project; see the replay record in README.md.
-/

open Filter Asymptotics

namespace RestsOnGRH

/-- von Koch (1901), sharp form, resting on grh-lean: ψ(x) − x = O(√x log² x). -/
theorem psi_sub_isBigO_onGRH :
    (fun x : ℝ => Chebyshev.psi x - x) =O[atTop] fun x : ℝ => Real.sqrt x * Real.log x ^ 2 :=
  LeanClassics.VonKochSharp.psi_sub_isBigO_of_riemannHypothesis riemannHypothesis

/-- Li's criterion, RH direction, resting on grh-lean: λₙ > 0 for n ≥ 1. -/
theorem liCoeff_pos_onGRH {n : ℕ} (hn : 1 ≤ n) : 0 < LeanClassics.Li.liCoeff n :=
  LeanClassics.Li.liCoeff_pos_of_RH riemannHypothesis hn

/-- The Lindelöf hypothesis, resting on grh-lean. -/
theorem lindelof_onGRH :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ t : ℝ, 3 ≤ |t| →
      ‖riemannZeta (1 / 2 + t * Complex.I)‖ ≤ C * |t| ^ ε :=
  LeanClassics.RHLindelof.lindelof_of_riemannHypothesis riemannHypothesis

/-- The density hypothesis, resting on grh-lean: N(σ, T) = O(T^{2(1−σ)+ε}) for σ ≥ 1/2. -/
theorem densityHypothesis_onGRH {σ : ℝ} (hσ : 1 / 2 ≤ σ) {ε : ℝ} (hε : 0 < ε) :
    (fun T : ℝ => (LeanClassics.Density.Nsigma σ 0 T : ℝ)) =O[atTop]
      fun T : ℝ => T ^ (2 * (1 - σ) + ε) :=
  LeanClassics.Density.densityHypothesis_of_riemannHypothesis riemannHypothesis hσ hε

/-- Mertens' function, resting on grh-lean: M(n) = O(n^{1/2+ε}) for every ε > 0. -/
theorem mertens_bound_onGRH :
    ∀ ε > 0, (fun n : ℕ => ∑ k ∈ Finset.Icc 1 n, (ArithmeticFunction.moebius k : ℂ)) =O[atTop]
      fun n : ℕ => (n : ℝ) ^ ((1 : ℝ) / 2 + ε) :=
  LeanClassics.MertensRH.mertens_bound_of_riemannHypothesis riemannHypothesis

end RestsOnGRH
