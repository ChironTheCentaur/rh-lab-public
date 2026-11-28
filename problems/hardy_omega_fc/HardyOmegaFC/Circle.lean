import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Gauss circle problem: formal-conjectures' definitions

The namespace, the `open` lines and the definitions `N` and `E` below are copied verbatim from
google-deepmind/formal-conjectures, `FormalConjectures/Wikipedia/GaussCircleProblem.lean`
(commit `ea8e3e198ded6fc73efb7f5653b74b28ac4ae1a8`; Apache-2.0, Copyright 2025 The Formal Conjectures Authors),
and the `ℝ²` notation from `FormalConjecturesForMathlib/Geometry/2d.lean` at the same commit (FC's own notation,
not Mathlib's). formal-conjectures is on another Lean toolchain and cannot be imported, so the definitions are copied,
and `controls/hardy_omega_fc_fidelity.py --only circle` checks the copy token for token against the pinned commit.

FC's target `error_not_isLittleO` is added (with its proof) only at rung C6.
-/

scoped[EuclideanGeometry] notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

open Filter

open scoped EuclideanGeometry Real Topology

namespace GaussCircleProblem

/--
Let $N(r)$ be the number of points $(m, n)$ within a circle of radius $r$,
where $m$ and $n$ are both integers.
-/
noncomputable abbrev N (r : ℝ) : ℕ :=
  { (m, n) : ℤ × ℤ | !₂[↑m, ↑n] ∈ Metric.closedBall (0 : ℝ²) r }.ncard

/--
Let $E(r)$ be the error term between the number of integral points inside the circle and the
area of the circle; that is $N(r) = \pi r^2 + E(r)$.
-/
noncomputable abbrev E (r : ℝ) : ℝ := N r - π * r ^ 2

end GaussCircleProblem
