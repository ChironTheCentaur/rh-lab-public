import WashingtonYang
import OAI.NumberTheory.ExtendedRiemannHypothesis.FormalConjectures

/-!
# Washington–Yang's odd inequality, resting on grh-lean (label RESTS_ON_GRH, see rh/RESTS_ON_GRH.md)

`WashingtonYang.statement_of_riemannHypothesis : RiemannHypothesis → WashingtonYang.Statement`
(problems/washington_yang, W4) applied to `riemannHypothesis : RiemannHypothesis` from lsernau/grh-lean @
72fead102f663d5c7a407964a13dc0cf9d977207 (grh-compact, module `Main`). The statement is copied from the conditional
theorem with the `hRH` hypothesis removed, so a mismatch fails to elaborate. NOT unconditional: it is true if
grh-lean's proof is right; no human here has reviewed that proof.

Statement (Washington–Yang, arXiv:2008.04787, Theorem 1.2): σ(n) < (e^γ/2) n log log n for every odd
n ≥ c₀ = 3^4 · 5^3 · 7^2 · 11 · 13 ⋯ 67 = 18565284664427130919514350125.
-/

namespace RestsOnGRHRobin

/-- Washington–Yang's odd Robin inequality for every odd `n ≥ c₀`, resting on grh-lean. -/
theorem washingtonYang_onGRH : WashingtonYang.Statement :=
  WashingtonYang.statement_of_riemannHypothesis OAI.NumberTheory.ExtendedRiemannHypothesis.riemannHypothesis

/-- The same with `≤`, resting on grh-lean. -/
theorem washingtonYangWeak_onGRH : WashingtonYang.StatementWeak :=
  WashingtonYang.riemannHypothesis_iff_statementWeak.1 OAI.NumberTheory.ExtendedRiemannHypothesis.riemannHypothesis

end RestsOnGRHRobin
