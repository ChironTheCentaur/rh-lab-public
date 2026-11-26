import GraphClassics.Perfect
import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions

/-!
# Odd holes and odd antiholes are not perfect

The easy half of the strong perfect graph theorem (Berge 1961): a perfect graph contains no odd
hole (an induced cycle `C_n`, `n ≥ 5` odd) and no odd antihole (an induced complement of one).
`GraphClassics.OddHole.not_isPerfect_of_embedding` and
`GraphClassics.OddHole.not_isPerfect_of_embedding_compl` state this with Mathlib's
`cycleGraph n` and its induced embeddings `↪g`.

## Proof

On the vertices of an induced `C_n` with `n ≥ 4` the largest clique has two vertices (three
pairwise adjacent vertices `a, b, c` of `C_n` would differ by `± 1` and force `n ∣ 3`), while
`C_n` has chromatic number `3` for odd `n` (Mathlib's `chromaticNumber_cycleGraph_of_odd`). An
antihole in `G` is a hole in `Gᶜ`, and `G` is perfect iff `Gᶜ` is.
-/

set_option linter.unusedSectionVars false

open Finset GraphClassics.Perfect SimpleGraph

namespace GraphClassics.OddHole

lemma sub_val_eq_one {n x y : ℕ} (hx : x < n) (hy : y < n) (h : (n - y + x) % n = 1) :
    x = y + 1 ∨ (x = 0 ∧ y + 1 = n) := by
  rcases le_or_gt y x with hxy | hxy
  · rw [show n - y + x = (x - y) + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at h
    omega
  · rw [Nat.mod_eq_of_lt (by omega)] at h
    omega

lemma adj_val {n : ℕ} {a b : Fin n} (h : (cycleGraph n).Adj a b) :
    a.val = b.val + 1 ∨ (a.val = 0 ∧ b.val + 1 = n) ∨ b.val = a.val + 1 ∨
      (b.val = 0 ∧ a.val + 1 = n) := by
  rw [SimpleGraph.cycleGraph_adj', Fin.val_sub, Fin.val_sub] at h
  rcases h with h | h
  · rcases sub_val_eq_one a.isLt b.isLt h with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  · rcases sub_val_eq_one b.isLt a.isLt h with h | h
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr h))

/-- `C_n` has no triangle for `n ≥ 4`. -/
lemma not_triangle {n : ℕ} (hn : 4 ≤ n) {a b c : Fin n} (hab : (cycleGraph n).Adj a b)
    (hbc : (cycleGraph n).Adj b c) (hac : (cycleGraph n).Adj a c) : False := by
  have h1 := adj_val hab
  have h2 := adj_val hbc
  have h3 := adj_val hac
  omega

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

/-- **A graph with an odd hole is not perfect**: if `C_n` (`n ≥ 5` odd) is an induced subgraph of
`G`, then `G` is not perfect. -/
theorem not_isPerfect_of_embedding {n : ℕ} (f : cycleGraph n ↪g G) (hn : 5 ≤ n) (hodd : Odd n) :
    ¬ IsPerfect G := by
  classical
  intro hG
  let S : Finset V := univ.map f.toEmbedding
  obtain ⟨c, hlt, hc⟩ := hG S
  have hmem : ∀ x ∈ S, ∃ i, f i = x := fun x hx => by
    simp only [S, mem_map, mem_univ, true_and] at hx
    obtain ⟨i, rfl⟩ := hx
    exact ⟨i, rfl⟩
  have hω : cliqueNumOn G S ≤ 2 := by
    obtain ⟨t, htS, htc, ht⟩ := exists_clique (G := G) S
    rw [← ht]
    by_contra h3
    push Not at h3
    obtain ⟨x, hx, y, hy, z, hz, hxy, hxz, hyz⟩ := two_lt_card.1 h3
    obtain ⟨a, rfl⟩ := hmem x (htS hx)
    obtain ⟨b, rfl⟩ := hmem y (htS hy)
    obtain ⟨d, rfl⟩ := hmem z (htS hz)
    exact not_triangle (by omega) (f.map_adj_iff.1 (htc hx hy hxy))
      (f.map_adj_iff.1 (htc hy hz hyz)) (f.map_adj_iff.1 (htc hx hz hxz))
  have hS : ∀ i, f i ∈ S := fun i => mem_map_of_mem _ (mem_univ i)
  have hcol : (cycleGraph n).Colorable 2 :=
    ⟨SimpleGraph.Coloring.mk (fun i => (⟨c (f i), (hlt _ (hS i)).trans_le hω⟩ : Fin 2))
      fun {i j} hij h => hc _ (hS i) _ (hS j) (f.map_adj_iff.2 hij) (congrArg Fin.val h)⟩
  have h3 := SimpleGraph.chromaticNumber_cycleGraph_of_odd n (by omega) hodd
  have := hcol.chromaticNumber_le
  rw [h3] at this
  exact absurd this (by norm_num)

/-- **A graph with an odd antihole is not perfect**: if the complement of `C_n` (`n ≥ 5` odd) is
an induced subgraph of `G`, then `G` is not perfect. -/
theorem not_isPerfect_of_embedding_compl {n : ℕ} (f : (cycleGraph n)ᶜ ↪g G) (hn : 5 ≤ n)
    (hodd : Odd n) : ¬ IsPerfect G := by
  rw [← isPerfect_compl_iff]
  refine not_isPerfect_of_embedding ⟨f.toEmbedding, fun {a b} => ?_⟩ hn hodd
  simp only [SimpleGraph.compl_adj]
  have := f.map_adj_iff (v := a) (w := b)
  simp only [SimpleGraph.compl_adj] at this
  show f a ≠ f b ∧ ¬G.Adj (f a) (f b) ↔ _
  rw [this, f.injective.ne_iff]
  constructor
  · rintro ⟨hne, hn⟩
    by_contra h
    exact hn ⟨hne, h⟩
  · intro h
    exact ⟨h.ne, fun h' => h'.2 h⟩

/-- **Odd cycles of length at least `5` are not perfect** (so `IsPerfect` is not vacuous). -/
theorem not_isPerfect_cycleGraph {n : ℕ} (hn : 5 ≤ n) (hodd : Odd n) :
    ¬ IsPerfect (cycleGraph n) :=
  not_isPerfect_of_embedding (SimpleGraph.Embedding.refl) hn hodd

end GraphClassics.OddHole
