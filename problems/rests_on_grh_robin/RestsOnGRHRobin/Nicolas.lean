import NicolasRH
import OAI.NumberTheory.ExtendedRiemannHypothesis.FormalConjectures

/-!
# Robin's, Nicolas's, Lagarias's and Solé–Planat's criteria, resting on grh-lean (label RESTS_ON_GRH)

Each theorem applies a conditional theorem of `problems/nicolas_rh` (forward direction of an RH equivalence, or a
theorem with an `hRH : RiemannHypothesis` binder) to `riemannHypothesis : RiemannHypothesis` from lsernau/grh-lean @
72fead102f663d5c7a407964a13dc0cf9d977207 (grh-compact, module `Main`; see rh/RESTS_ON_GRH.md). Each statement is copied
from its source theorem with the RH hypothesis removed, so a mismatch fails to elaborate. NOT unconditional: each is
true if grh-lean's proof is right; no human here has reviewed that proof. The conditional sources are unchanged.

`RobinStatement` and `LagariasStatement` exist twice in nicolas_rh (`NicolasRH.Criteria.*`, and
`LeanClassics.Robin.RobinStatement` / `NicolasRH.Hub.LagariasStatement`); each is stated here against the namespace its
source theorem uses. The two forms are equal by unfolding (`Iff.rfl` in the sources).
-/

open Real Filter
open ArithmeticFunction (sigma)

namespace RestsOnGRHRobin

/-- **Robin (1984)**: `σ(n) < e^γ n log log n` for every `n > 5040`, resting on grh-lean.
Source `NicolasRH.Criteria.riemannHypothesis_iff_robinStatement` (→). -/
theorem robinStatement_onGRH : NicolasRH.Criteria.RobinStatement :=
  NicolasRH.Criteria.riemannHypothesis_iff_robinStatement.1 OAI.NumberTheory.ExtendedRiemannHypothesis.riemannHypothesis

/-- Robin's inequality in `LeanClassics.Robin`'s statement, resting on grh-lean.
Source `NicolasRH.Extraordinary.riemannHypothesis_iff_robinStatement` (→). -/
theorem robinStatement_leanClassics_onGRH : LeanClassics.Robin.RobinStatement :=
  NicolasRH.Extraordinary.riemannHypothesis_iff_robinStatement.1 OAI.NumberTheory.ExtendedRiemannHypothesis.riemannHypothesis

/-- **Lagarias (2002), Thm 1.1**: `σ(n) ≤ H_n + exp(H_n) log H_n` for every `n ≥ 1`, resting on grh-lean.
Source `NicolasRH.Criteria.riemannHypothesis_iff_lagariasStatement` (→). -/
theorem lagariasStatement_onGRH : NicolasRH.Criteria.LagariasStatement :=
  NicolasRH.Criteria.riemannHypothesis_iff_lagariasStatement.1 OAI.NumberTheory.ExtendedRiemannHypothesis.riemannHypothesis

/-- **Nicolas (1983)**: `e^γ log log N_k < N_k / φ(N_k)` for every `k ≥ 1`, resting on grh-lean.
Source `NicolasRH.nicolasStatement_of_riemannHypothesis`. -/
theorem nicolasStatement_onGRH : NicolasRH.NicolasStatement :=
  NicolasRH.nicolasStatement_of_riemannHypothesis OAI.NumberTheory.ExtendedRiemannHypothesis.riemannHypothesis

/-- Under grh-lean, `log f(x) < 0` for every `x ≥ e⁷` (`f` Nicolas's function).
Source `NicolasRH.nicolasLogMertensOscillation_neg`. -/
theorem nicolasLogMertensOscillation_neg_onGRH {x : ℝ} (hx : exp 7 ≤ x) :
    Robin1984.nicolasLogMertensOscillation x < 0 :=
  NicolasRH.nicolasLogMertensOscillation_neg OAI.NumberTheory.ExtendedRiemannHypothesis.riemannHypothesis hx

/-- **Caveney–Nicolas–Sondow (2011), Thm 5**: `4` is the only extraordinary number, resting on grh-lean.
Source `NicolasRH.Extraordinary.riemannHypothesis_iff_forall_isExtraordinary_iff` (→). -/
theorem forall_isExtraordinary_iff_onGRH :
    ∀ N : ℕ, LeanClassics.Extraordinary.IsExtraordinary N ↔ N = 4 :=
  NicolasRH.Extraordinary.riemannHypothesis_iff_forall_isExtraordinary_iff.1 OAI.NumberTheory.ExtendedRiemannHypothesis.riemannHypothesis

/-- **Solé–Planat, Conjecture 1**: `e^γ / ζ(2) < ψ(N_k) / (N_k log log N_k)` for every `k ≥ 3`, resting on grh-lean.
Source `NicolasRH.SolePlanat.solePlanatStatement_of_riemannHypothesis`. -/
theorem solePlanatStatement_onGRH : NicolasRH.SolePlanat.SolePlanatStatement :=
  NicolasRH.SolePlanat.solePlanatStatement_of_riemannHypothesis OAI.NumberTheory.ExtendedRiemannHypothesis.riemannHypothesis

/-- Robin's exception list as a conclusion: for `n ≥ 3`, Robin's inequality fails exactly at the 26 listed numbers,
resting on grh-lean. Source `NicolasRH.Hub.zeroFreeRight_half_iff_robin_failure_set` (→), fed through
`NicolasRH.Hub.riemannHypothesis_iff_zeroFreeRight_half` (→). -/
theorem robin_failure_set_onGRH :
    ∀ n : ℕ, 3 ≤ n → (¬ LeanClassics.Robin.RobinIneq n ↔ n ∈ LeanClassics.Robin.exceptions) :=
  NicolasRH.Hub.zeroFreeRight_half_iff_robin_failure_set.1
    (NicolasRH.Hub.riemannHypothesis_iff_zeroFreeRight_half.1 OAI.NumberTheory.ExtendedRiemannHypothesis.riemannHypothesis)

/-- Lagarias's inequality in `NicolasRH.Hub`'s statement, resting on grh-lean.
Source `NicolasRH.Hub.zeroFreeRight_half_iff_lagariasStatement` (→). -/
theorem lagariasStatement_hub_onGRH : NicolasRH.Hub.LagariasStatement :=
  NicolasRH.Hub.zeroFreeRight_half_iff_lagariasStatement.1
    (NicolasRH.Hub.riemannHypothesis_iff_zeroFreeRight_half.1 OAI.NumberTheory.ExtendedRiemannHypothesis.riemannHypothesis)

end RestsOnGRHRobin
