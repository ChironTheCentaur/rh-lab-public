import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.NumberTheory.Divisors

/-!
# Dirichlet divisor problem: formal-conjectures' definitions

The namespace, the `open` line and the definitions `divisorSummatory` and `divisorError` below are copied
verbatim from google-deepmind/formal-conjectures, `FormalConjectures/Wikipedia/DirichletDivisorProblem.lean`
(commit `ea8e3e198ded6fc73efb7f5653b74b28ac4ae1a8`; Apache-2.0, Copyright 2026 The Formal Conjectures Authors).
formal-conjectures is on another Lean toolchain and cannot be imported, so the definitions are copied, and
`controls/hardy_omega_fc_fidelity.py` checks the copy token for token against the pinned commit.

FC's target `divisor_error_hardy` is added (with its proof) only at rung D4.
-/

open Filter Asymptotics Real

namespace DirichletDivisorProblem

/-- The divisor summatory function $D(x) = \sum_{n \le x} d(n)$, where $d(n)$ is the number of
divisors of $n$. -/
noncomputable def divisorSummatory (x : ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (n.divisors.card : ℝ)

/-- The error term $\Delta(x) = D(x) - x \log x - (2\gamma - 1) x$ in the divisor summatory
asymptotic, where $\gamma$ is the Euler–Mascheroni constant. -/
noncomputable def divisorError (x : ℝ) : ℝ :=
  divisorSummatory x - x * Real.log x - (2 * eulerMascheroniConstant - 1) * x

end DirichletDivisorProblem
