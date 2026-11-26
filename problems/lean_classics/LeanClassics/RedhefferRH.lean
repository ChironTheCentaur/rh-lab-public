/-
Redheffer's criterion (1977), both ways. `Redheffer.det_redheffer` gives det R_n = M(n) for n ≥ 1
and `MertensRH.mertens_bound_of_riemannHypothesis` (Littlewood) gives M(n) = O(n^{1/2+ε}) under RH,
so det R_n = O(n^{1/2+ε}) for every ε > 0 under RH. With
`Redheffer.riemannHypothesis_of_det_redheffer_bound` this is an equivalence.
-/
import LeanClassics.Redheffer
import LeanClassics.MertensRH

open Filter Asymptotics
open scoped ArithmeticFunction.Moebius

namespace LeanClassics.RedhefferRH

open LeanClassics.Redheffer

/-- Under RH, det R_n = O(n^{1/2+ε}) for every ε > 0. -/
theorem det_redheffer_bound_of_riemannHypothesis (hRH : RiemannHypothesis) :
    ∀ ε > 0, (fun n : ℕ => ((redheffer n).det : ℂ)) =O[atTop]
      fun n : ℕ => (n : ℝ) ^ ((1 : ℝ) / 2 + ε) := by
  intro ε hε
  refine (MertensRH.mertens_bound_of_riemannHypothesis hRH ε hε).congr' ?_
    (Eventually.of_forall fun _ => rfl)
  filter_upwards [eventually_ge_atTop 1] with n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [det_redheffer]
  push_cast
  rfl

/-- **Redheffer's criterion, both ways.** RH holds iff det R_n = O(n^{1/2+ε}) for every ε > 0. -/
theorem riemannHypothesis_iff_det_redheffer_bound :
    RiemannHypothesis ↔ ∀ ε > 0, (fun n : ℕ => ((redheffer n).det : ℂ)) =O[atTop]
      fun n : ℕ => (n : ℝ) ^ ((1 : ℝ) / 2 + ε) :=
  ⟨det_redheffer_bound_of_riemannHypothesis, riemannHypothesis_of_det_redheffer_bound⟩

end LeanClassics.RedhefferRH
