/-
**RH ⇔ Λ = 0**, unconditionally: "if RH is true, it is only barely so".

Assembled from two results proved elsewhere in this package, with nothing new:

* `DbnConverse.Dobner.newmanConjecture` (DobnerMain.lean): Newman's conjecture `Λ ≥ 0`
  (Rodgers–Tao 2020; proof here following Dobner 2020).
* `DbnConverse.RodgersTao.riemannHypothesis_iff_eq_zero_of_newman` (RTReduction.lean): given `Λ ≥ 0`,
  RH ⇔ `Λ = 0`, from `DbnConverse.riemannHypothesis_iff_deBruijnNewmanConstant_le_zero` (RH ⇔ Λ ≤ 0).

`Λ = deBruijnNewmanConstant` is the `EReal` infimum of `{t | every zero of H_t is real}`; both
theorems below are about that extended real.
-/
import DbnConverse.DobnerMain

namespace DbnConverse

open DeBruijnNewman

/-- **RH ⇔ `Λ = 0`**, where `Λ` is the de Bruijn–Newman constant (as an extended real). -/
theorem riemannHypothesis_iff_deBruijnNewmanConstant_eq_zero :
    RiemannHypothesis ↔ deBruijnNewmanConstant = 0 :=
  RodgersTao.riemannHypothesis_iff_eq_zero_of_newman Dobner.newmanConjecture

/-- **RH fails ⇔ `Λ > 0`.** -/
theorem not_riemannHypothesis_iff_deBruijnNewmanConstant_pos :
    ¬ RiemannHypothesis ↔ 0 < deBruijnNewmanConstant := by
  rw [riemannHypothesis_iff_deBruijnNewmanConstant_eq_zero]
  exact ⟨fun h => lt_of_le_of_ne Dobner.newmanConjecture (Ne.symm h), fun h => h.ne'⟩

end DbnConverse
