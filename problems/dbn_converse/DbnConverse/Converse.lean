/-
**RH ⇔ Λ ≤ 0**, unconditionally: the de Bruijn–Newman reformulation of the Riemann hypothesis.

Three pieces, each proved elsewhere in rh-lab and only assembled here:

* `DeBruijnNewman.deBruijnNewmanConstant_le_zero` (problems/debruijn_newman, Constant.lean): RH ⇒ Λ ≤ 0.
* `DeBruijnNewman.isClosed_deBruijnNewmanSet` (problems/debruijn_newman, Closed.lean, via Hurwitz's
  theorem in problems/hurwitz): the set of `t` with only real zeros is closed.
* `LaguerrePolya.mem_deBruijnNewmanSet_of_le` (problems/laguerre_polya, Flow.lean): that set is an
  up-set (Pólya).

`Λ = deBruijnNewmanConstant` is the `EReal` infimum of the set, so the statement makes no claim that
`Λ` is finite.
-/
import LaguerrePolya

namespace DbnConverse

open DeBruijnNewman

/-- **`Λ ≤ 0 ⇒ RH`.** -/
theorem riemannHypothesis_of_deBruijnNewmanConstant_le_zero (hΛ : deBruijnNewmanConstant ≤ 0) :
    RiemannHypothesis :=
  riemannHypothesis_of_deBruijnNewmanConstant_le_zero_of_upSet
    (fun _ _ hs hst => LaguerrePolya.mem_deBruijnNewmanSet_of_le hs hst) hΛ

/-- **`RH ⇔ Λ ≤ 0`**, where `Λ` is the de Bruijn–Newman constant (as an extended real). -/
theorem riemannHypothesis_iff_deBruijnNewmanConstant_le_zero :
    RiemannHypothesis ↔ deBruijnNewmanConstant ≤ 0 :=
  ⟨deBruijnNewmanConstant_le_zero, riemannHypothesis_of_deBruijnNewmanConstant_le_zero⟩

end DbnConverse
