import HardyOmegaFC.CircleVoronoi

/-!
# Hardy-Landau Ω result for the Gauss circle problem, in formal-conjectures' exact wording

The statement below is copied verbatim from google-deepmind/formal-conjectures,
`FormalConjectures/Wikipedia/GaussCircleProblem.lean` (commit `ea8e3e198ded6fc73efb7f5653b74b28ac4ae1a8`;
Apache-2.0, Copyright 2025 The Formal Conjectures Authors), under the same `open` lines and namespace;
`E` is FC's definition (copied in `HardyOmegaFC/Circle.lean`).
`controls/hardy_omega_fc_fidelity.py --only circle` checks the statement, namespace and `open` lines token for token.

Proof: C1 (`HardyC1.error_not_isLittleO_of_smoothedVoronoi`) applied to C5 (`HardyC5.smoothedVoronoiC`, which uses
C2 Poisson, C3 disc transform, C4 `J₁` asymptotic). No hypothesis.
-/

open Filter

open scoped EuclideanGeometry Real Topology

namespace GaussCircleProblem

/--
Hardy and Laundau independently found a lower bound by showing that
$$
  |E(r)| \neq o\left(r^{1/2}(\log r)^{1/4}\right)
$$
-/
theorem error_not_isLittleO : ¬E =o[atTop] (fun r => √r * √√r.log) := by
  exact HardyC1.error_not_isLittleO_of_smoothedVoronoi HardyC5.smoothedVoronoiC

end GaussCircleProblem
