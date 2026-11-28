import SumnerFC
/-! PLANTED CONTROL for the plant-audit step: every name printed here must FAIL the axiom check. -/
open Finset

/-- (M2) strengthened by one (false: a 3-cycle ordered `a, b, c` with `c → a` has `a` beating only one of `b, c`),
left as `sorry`. -/
theorem PlantedSorry.strictFeedback {V : Type} [Fintype V] [DecidableEq V] [Inhabited V] (G : Digraph V)
    [DecidableRel G.Adj] (hG : G.IsTournament) :
    ∃ σ : ℕ → V, ∀ i j, i < j → j < Fintype.card V →
      j - i + 1 ≤ 2 * #((Ioc i j).filter (fun k => G.Adj (σ i) (σ k))) := by
  sorry
#print axioms PlantedSorry.strictFeedback
