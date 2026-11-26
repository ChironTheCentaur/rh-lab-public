import NicolasRH.Converse
import Robin1984.Equivalence.Equivalence
import Robin1984.Lagarias.Theorem

/-!
# Robin's and Lagarias's criteria in rh-lab's own statements, and the four-way equivalence

`RiemannHypothesis` is Mathlib's. `RobinIneq`, `RobinStatement` and `LagariasIneq` are copied
**verbatim** from `problems/lean_classics/LeanClassics/Robin.lean` ('s branch at 46983d22,
lines 39–50), which states them but proves neither criterion. `LagariasStatement` quantifies over
`n ≥ 1` as in Lagarias (2001), Theorem 1.1.

* `riemannHypothesis_iff_lagariasStatement`: **RH ↔ σ(n) ≤ H(n) + exp(H(n)) log H(n) for every
  n ≥ 1** (Lagarias, *An elementary problem equivalent to the Riemann hypothesis*, Amer. Math.
  Monthly 109 (2002) 534–543, Theorem 1.1).
* `riemannHypothesis_iff_robinStatement`: **RH ↔ σ(n) < e^γ n log log n for every n > 5040**
  (Robin, J. Math. Pures Appl. 63 (1984) 187–213, Théorème 1).
* `lagariasStatement_iff_nicolasStatement`, `robinStatement_iff_nicolasStatement`,
  `lagariasStatement_iff_robinStatement`: the three elementary criteria are equivalent to each
  other (through RH).

**Credit.** The analytic content of the Robin and Lagarias equivalences is kimihiro64/Robin1984
(pinned at `acab1a3`): `Robin1984.riemannHypothesis_iff_nativeRobinInequalityAll` and
`Robin1984.riemannHypothesis_iff_lagariasElementaryCriterion`. This file only identifies rh-lab's
definitions with Robin1984's (`robinStatement_iff_native`, `lagariasStatement_iff_elementary`,
both by unfolding) and composes them with rh-lab's own Nicolas criterion
(`NicolasRH.riemannHypothesis_iff_nicolasStatement`, `NicolasRH/Converse.lean`). It is not a new
proof of either criterion and not their first formalization.
-/

open Real
open ArithmeticFunction (sigma)

noncomputable section

namespace NicolasRH.Criteria

/-- Robin's inequality at `n`: `σ(n) < e^γ n log log n`. (Verbatim from `LeanClassics.Robin`.) -/
def RobinIneq (n : ℕ) : Prop :=
  (sigma 1 n : ℝ) < exp eulerMascheroniConstant * n * log (log n)

/-- Robin's inequality for every `n > 5040`. (Verbatim from `LeanClassics.Robin`.) -/
def RobinStatement : Prop := ∀ n : ℕ, 5040 < n → RobinIneq n

/-- Lagarias' inequality at `n`: `σ(n) ≤ H(n) + exp(H(n)) log H(n)`. (Verbatim from
`LeanClassics.Robin`.) -/
def LagariasIneq (n : ℕ) : Prop :=
  (sigma 1 n : ℝ) ≤ harmonic n + exp (harmonic n) * log (harmonic n)

/-- Lagarias' inequality for every `n ≥ 1`. -/
def LagariasStatement : Prop := ∀ n : ℕ, 1 ≤ n → LagariasIneq n

/-- rh-lab's `RobinStatement` is Robin1984's `NativeRobinInequalityAll`, by unfolding. -/
theorem robinStatement_iff_native : RobinStatement ↔ Robin1984.Core.NativeRobinInequalityAll :=
  Iff.rfl

/-- rh-lab's `LagariasStatement` is Robin1984's `LagariasElementaryCriterion`, by unfolding
(`1 ≤ n` and `0 < n` are the same proposition on `ℕ`). -/
theorem lagariasStatement_iff_elementary :
    LagariasStatement ↔ Robin1984.LagariasElementaryCriterion :=
  Iff.rfl

/-- **Robin's criterion.** -/
theorem riemannHypothesis_iff_robinStatement : RiemannHypothesis ↔ RobinStatement :=
  Robin1984.riemannHypothesis_iff_nativeRobinInequalityAll.trans robinStatement_iff_native.symm

/-- **Lagarias's criterion.** RH holds iff `σ(n) ≤ H(n) + exp(H(n)) log H(n)` for every `n ≥ 1`. -/
theorem riemannHypothesis_iff_lagariasStatement : RiemannHypothesis ↔ LagariasStatement :=
  Robin1984.riemannHypothesis_iff_lagariasElementaryCriterion.trans
    lagariasStatement_iff_elementary.symm

theorem lagariasStatement_iff_robinStatement : LagariasStatement ↔ RobinStatement :=
  riemannHypothesis_iff_lagariasStatement.symm.trans riemannHypothesis_iff_robinStatement

theorem lagariasStatement_iff_nicolasStatement : LagariasStatement ↔ NicolasStatement :=
  riemannHypothesis_iff_lagariasStatement.symm.trans riemannHypothesis_iff_nicolasStatement

theorem robinStatement_iff_nicolasStatement : RobinStatement ↔ NicolasStatement :=
  riemannHypothesis_iff_robinStatement.symm.trans riemannHypothesis_iff_nicolasStatement

/-- Lagarias's inequality fails somewhere if RH fails. -/
theorem exists_not_lagariasIneq_of_not_riemannHypothesis (h : ¬ RiemannHypothesis) :
    ∃ n : ℕ, 1 ≤ n ∧ ¬ LagariasIneq n := by
  have hL : ¬ LagariasStatement := fun hL => h (riemannHypothesis_iff_lagariasStatement.2 hL)
  simpa [LagariasStatement] using hL

end NicolasRH.Criteria
