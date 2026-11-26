import GraphClassics.Perfect
import GraphClassics.Mirsky

/-!
# Comparability graphs are perfect

The comparability graph of a finite partial order joins two distinct elements when they are
comparable. Its cliques are the chains and its independent sets the antichains, so:

* comparability graphs are perfect (`GraphClassics.Comparability.isPerfect`), by Mirsky's theorem
  applied inside each vertex set;
* their complements are perfect (`GraphClassics.Comparability.isPerfect_compl`), by the weak
  perfect graph theorem. Read back in order terms this is Dilworth's theorem: every set `S` is
  covered by `w` chains, `w` the largest antichain in `S`
  (`GraphClassics.Comparability.exists_chain_cover`).
-/

set_option linter.unusedSectionVars false

open Finset GraphClassics.Perfect

namespace GraphClassics.Comparability

variable {α : Type*} [Fintype α] [PartialOrder α] [DecidableEq α]

/-- The comparability graph: distinct comparable elements are adjacent. -/
def comparabilityGraph (α : Type*) [PartialOrder α] : SimpleGraph α where
  Adj x y := x ≠ y ∧ (x ≤ y ∨ y ≤ x)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

lemma isClique_iff {s : Set α} : (comparabilityGraph α).IsClique s ↔ IsChain (· ≤ ·) s := by
  constructor
  · intro h x hx y hy hxy
    exact (h hx hy hxy).2
  · intro h x hx y hy hxy
    exact ⟨hxy, h hx hy hxy⟩

/-- **Comparability graphs are perfect.** -/
theorem isPerfect : IsPerfect (comparabilityGraph α) := by
  classical
  intro S
  obtain ⟨f, hf⟩ := Order.exists_antichain_partition_of_chain_card_le (α := S)
    (h := cliqueNumOn (comparabilityGraph α) S) fun s hs => by
      have hc : (comparabilityGraph α).IsClique ((s.map (Function.Embedding.subtype _) :
          Finset α) : Set α) := by
        rw [isClique_iff]
        intro x hx y hy hxy
        simp only [coe_map, Function.Embedding.subtype_apply, Set.mem_image, mem_coe] at hx hy
        obtain ⟨x', hx', rfl⟩ := hx
        obtain ⟨y', hy', rfl⟩ := hy
        exact hs hx' hy' fun h => hxy (congrArg Subtype.val h)
      have := card_le_cliqueNumOn (G := comparabilityGraph α) (S := S) (fun x hx => by
        simp only [mem_map, Function.Embedding.subtype_apply] at hx
        obtain ⟨x', -, rfl⟩ := hx
        exact x'.2) hc
      rwa [card_map] at this
  refine ⟨fun x => if hx : x ∈ S then (f ⟨x, hx⟩).val else 0, fun x hx => ?_,
    fun x hx y hy hxy h => ?_⟩
  · simp only [hx, ↓reduceDIte]
    exact (f ⟨x, hx⟩).isLt
  · simp only [hx, hy, ↓reduceDIte] at h
    have hne : (⟨x, hx⟩ : S) ≠ ⟨y, hy⟩ := fun h' => hxy.1 (congrArg Subtype.val h')
    have hmem : (⟨y, hy⟩ : S) ∈ {z | f z = f ⟨x, hx⟩} := by
      simp only [Set.mem_ofPred_eq]
      exact (Fin.ext h).symm
    rcases hxy.2 with hle | hle
    · exact hf (f ⟨x, hx⟩) rfl hmem hne hle
    · exact hf (f ⟨x, hx⟩) hmem rfl hne.symm hle

/-- **Complements of comparability graphs are perfect** (via the weak perfect graph theorem). -/
theorem isPerfect_compl : IsPerfect (comparabilityGraph α)ᶜ :=
  isPerfect_compl_iff.2 isPerfect

/-- **Dilworth's theorem, from the weak perfect graph theorem**: every finite set `S` in a partial
order is covered by `w` chains, where `w` is the size of the largest antichain inside `S`. -/
theorem exists_chain_cover (S : Finset α) :
    ∃ c : α → ℕ, ∃ w, (∀ x ∈ S, c x < w) ∧
      (∀ x ∈ S, ∀ y ∈ S, c x = c y → x ≤ y ∨ y ≤ x) ∧
      (∃ A ⊆ S, IsAntichain (· ≤ ·) (A : Set α) ∧ #A = w) := by
  classical
  obtain ⟨c, hlt, hc⟩ := isPerfect_compl (α := α) S
  obtain ⟨A, hAS, hAc, hAw⟩ := exists_clique (G := (comparabilityGraph α)ᶜ) S
  refine ⟨c, _, hlt, fun x hx y hy hxy => ?_, A, hAS, ?_, hAw⟩
  · by_contra hn
    rw [not_or] at hn
    have hne : x ≠ y := fun h => hn.1 (h ▸ le_rfl)
    refine hc x hx y hy ⟨hne, fun h => ?_⟩ hxy
    rcases h.2 with h | h
    · exact hn.1 h
    · exact hn.2 h
  · intro x hx y hy hxy hle
    exact (hAc hx hy hxy).2 ⟨hxy, Or.inl hle⟩

end GraphClassics.Comparability
