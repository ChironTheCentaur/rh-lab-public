import LeanClassics.Extraordinary
import Robin1984.Equivalence.Equivalence

/-!
# The Caveney–Nicolas–Sondow criterion: RH holds iff `4` is the only extraordinary number

`RiemannHypothesis` is Mathlib's. `G n = σ(n) / (n log log n)` and `IsExtraordinary` are
`LeanClassics.Extraordinary.G` / `IsExtraordinary` (`LeanClassics/ExtraordinaryDefs.lean`, a byte-identical
copy of `problems/lean_classics`'s file): `N` is extraordinary if it is composite, `G(N/p) ≤ G(N)` for every
prime `p ∣ N`, and `G(aN) ≤ G(N)` for every `a ≥ 1` (Definition 1 of G. Caveney, J.-L. Nicolas, J. Sondow,
*Robin's theorem, primes, and a new elementary reformulation of the Riemann Hypothesis*, Integers 11 (2011)
A33, arXiv:1110.5078v2).

* `riemannHypothesis_iff_robinStatement`: Robin's criterion for `LeanClassics.Robin.RobinStatement`, from
  kimihiro64/Robin1984's `riemannHypothesis_iff_nativeRobinInequalityAll` (the two statements agree by
  unfolding). Not a new proof.
* `riemannHypothesis_iff_forall_isExtraordinary_iff`: **their Theorem 5**, RH holds iff, for every `N`,
  `N` is extraordinary exactly when `N = 4`. Robin's criterion composed with
  `LeanClassics.Extraordinary.robinStatement_iff_forall_isExtraordinary_iff`.
* `exists_isExtraordinary_of_not_riemannHypothesis`: if RH fails, some `N > 5040` is extraordinary.
-/

namespace NicolasRH.Extraordinary

open LeanClassics.Extraordinary

/-- rh-lab's `RobinStatement` is Robin1984's `NativeRobinInequalityAll`, by unfolding. -/
theorem robinStatement_iff_native :
    LeanClassics.Robin.RobinStatement ↔ Robin1984.Core.NativeRobinInequalityAll :=
  Iff.rfl

/-- **Robin's criterion** for `LeanClassics.Robin.RobinStatement` (Robin1984's proof). -/
theorem riemannHypothesis_iff_robinStatement :
    RiemannHypothesis ↔ LeanClassics.Robin.RobinStatement :=
  Robin1984.riemannHypothesis_iff_nativeRobinInequalityAll.trans robinStatement_iff_native.symm

/-- **Caveney–Nicolas–Sondow, Theorem 5.** The Riemann hypothesis holds iff `4` is the only extraordinary
number. -/
theorem riemannHypothesis_iff_forall_isExtraordinary_iff :
    RiemannHypothesis ↔ ∀ N : ℕ, IsExtraordinary N ↔ N = 4 :=
  riemannHypothesis_iff_robinStatement.trans robinStatement_iff_forall_isExtraordinary_iff

/-- If RH fails, some `N > 5040` is extraordinary (Caveney–Nicolas–Sondow, Corollary 1). -/
theorem exists_isExtraordinary_of_not_riemannHypothesis (h : ¬ RiemannHypothesis) :
    ∃ N, 5040 < N ∧ IsExtraordinary N :=
  exists_isExtraordinary_of_not_robinStatement (mt riemannHypothesis_iff_robinStatement.mpr h)

end NicolasRH.Extraordinary
