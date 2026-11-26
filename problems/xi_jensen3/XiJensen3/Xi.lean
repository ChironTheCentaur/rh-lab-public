import XiJensen3.Basic
import XiTaylor

/-!
# Degree-3 Jensen polynomials of Riemann's Ξ

For GORZ's Taylor coefficients `γ = JensenPolya.xiGamma` (arXiv:1902.07321v2 eq. (1)), which are
positive (`XiTaylor.xiGamma_pos`):

* **`XiJensen3.isHyperbolic_jensenPoly_three_xi_iff`**: `J^{3,n}_γ` is hyperbolic iff the
  higher-order Turán inequality `0 ≤ higherTuran γ n` holds. This reduces the degree-3 case of
  Pólya's criterion for `ξ` to an inequality between four consecutive `γ`'s.
* `XiJensen3.higherTuran_xi_nonneg_iff`: the same inequality as the gap condition
  `|1/√y − 1/√x| ≤ 1`, wherever the Turán inequalities for `γ` are strict at `n` and `n+1`.

The inequality itself for every `n` (Dimitrov–Lucas 2011) is NOT proved here.
-/

namespace XiJensen3

open JensenPolya

/-- **`J^{3,n}_γ` is hyperbolic iff the higher-order Turán inequality holds for `γ` at `n`.** -/
theorem isHyperbolic_jensenPoly_three_xi_iff (n : ℕ) :
    IsHyperbolic (jensenPoly xiGamma 3 n) ↔ 0 ≤ higherTuran xiGamma n :=
  isHyperbolic_jensenPoly_three_iff (XiTaylor.xiGamma_pos (n + 3)).ne'

/-- The higher-order Turán inequality for `γ` at `n` as the gap condition `|1/√y − 1/√x| ≤ 1`,
`x = 1 − γ(n)γ(n+2)/γ(n+1)²`, `y = 1 − γ(n+1)γ(n+3)/γ(n+2)²`, when both gaps are positive. -/
theorem higherTuran_xi_nonneg_iff (n : ℕ)
    (hx : 0 < 1 - xiGamma n * xiGamma (n + 2) / xiGamma (n + 1) ^ 2)
    (hy : 0 < 1 - xiGamma (n + 1) * xiGamma (n + 3) / xiGamma (n + 2) ^ 2) :
    0 ≤ higherTuran xiGamma n ↔
      |1 / √(1 - xiGamma (n + 1) * xiGamma (n + 3) / xiGamma (n + 2) ^ 2) -
        1 / √(1 - xiGamma n * xiGamma (n + 2) / xiGamma (n + 1) ^ 2)| ≤ 1 :=
  higherTuran_nonneg_iff (XiTaylor.xiGamma_pos n) (XiTaylor.xiGamma_pos _)
    (XiTaylor.xiGamma_pos _) (XiTaylor.xiGamma_pos _) hx hy

end XiJensen3
