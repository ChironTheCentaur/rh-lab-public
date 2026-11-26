import GraphClassics.Graceful
import Mathlib.Combinatorics.SimpleGraph.CycleGraph

/-!
# Which cycles cannot be graceful

The cycle `C_n` (`n ≥ 3`, Mathlib's `cycleGraph n`) has `n` edges and every degree `2`, so by
Rosa's parity condition (`GraphClassics.Graceful.rosa`) it has no graceful labelling when
`n ≡ 1` or `2 (mod 4)`: `GraphClassics.GracefulCycle.not_graceful`. This is the "only if" half of
Rosa's statement that `C_n` is graceful if and only if `n ≡ 0` or `3 (mod 4)`, as given in the
Wikipedia article "Graceful labeling", read 2026-10-14 (Rosa 1967, not checked); the "if" half is
not proved here beyond `C_4`.

* `GraphClassics.GracefulCycle.card_edgeFinset`: `C_(n + 3)` has `n + 3` edges.
* `GraphClassics.GracefulCycle.five` and `GraphClassics.GracefulCycle.six`: `C_5` and `C_6` are not
  graceful.
* `GraphClassics.GracefulCycle.control`: `C_4` has the graceful labelling `0, 4, 1, 2`.
-/

namespace GraphClassics.GracefulCycle

open Finset SimpleGraph GraphClassics.Graceful

/-- **The cycle `C_(n + 3)` has `n + 3` edges.** -/
theorem card_edgeFinset (n : ℕ) : #(cycleGraph (n + 3)).edgeFinset = n + 3 := by
  have h := (cycleGraph (n + 3)).sum_degrees_eq_twice_card_edges
  simp only [cycleGraph_degree_three_le, sum_const, card_univ, Fintype.card_fin,
    smul_eq_mul] at h
  omega

/-- **Rosa: `C_n` is not graceful for `n ≡ 1, 2 (mod 4)`** (`n ≥ 3`). -/
theorem not_graceful {n : ℕ} (hn : 3 ≤ n) (hmod : n % 4 = 1 ∨ n % 4 = 2) (f : Fin n → ℕ) :
    ¬ IsGraceful (cycleGraph n) f := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
  intro hf
  have := rosa _ (fun v => by rw [cycleGraph_degree_three_le]; exact even_two) hf
  rw [card_edgeFinset] at this
  omega

/-- Example: `C_5` is not graceful. -/
theorem five (f : Fin 5 → ℕ) : ¬ IsGraceful (cycleGraph 5) f :=
  not_graceful (by decide) (by decide) f

/-- Example: `C_6` is not graceful. -/
theorem six (f : Fin 6 → ℕ) : ¬ IsGraceful (cycleGraph 6) f :=
  not_graceful (by decide) (by decide) f

/-- Control: `C_4` (with `4 ≡ 0 (mod 4)`) has the graceful labelling `0, 4, 1, 2`, so the
congruence condition in `not_graceful` cannot be dropped. -/
theorem control : IsGraceful (cycleGraph 4) (fun i => [0, 4, 1, 2].getD i.val 0) := by
  refine ⟨by decide, by decide, ?_⟩
  intro e he e' he' h
  rw [← coe_edgeFinset, mem_coe] at he he'
  revert e e' h
  decide

end GraphClassics.GracefulCycle
