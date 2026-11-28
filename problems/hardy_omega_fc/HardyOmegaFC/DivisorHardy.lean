import HardyOmegaFC.Glue

/-!
# Hardy's Ω result for the Dirichlet divisor problem, in formal-conjectures' exact wording

The statement below is copied verbatim from google-deepmind/formal-conjectures,
`FormalConjectures/Wikipedia/DirichletDivisorProblem.lean` (commit `ea8e3e198ded6fc73efb7f5653b74b28ac4ae1a8`;
Apache-2.0, Copyright 2026 The Formal Conjectures Authors), under the same `open` line and namespace;
`divisorError` is FC's definition (copied in `HardyOmegaFC/Divisor.lean`).
`controls/hardy_omega_fc_fidelity.py` checks the statement, namespace and `open` line token for token.

Proof: D1 (`divisor_error_hardy_of_lowerBound`) applied to D4 (`HardyD4.lowerBoundD`). No hypothesis.
-/

open Filter Asymptotics Real

namespace DirichletDivisorProblem

/--
Hardy's lower bound [Ha16]: $\Delta(x)$ is not $o(x^{1/4})$, so the exponent $1/4$ in the
Dirichlet divisor problem cannot be improved.
-/
theorem divisor_error_hardy :
    ¬ (divisorError =o[atTop] fun x => x ^ ((1 : ℝ) / 4)) := by
  exact HardyD1.divisor_error_hardy_of_lowerBound HardyD4.lowerBoundD

end DirichletDivisorProblem
