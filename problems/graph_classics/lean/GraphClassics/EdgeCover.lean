import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Data.Finset.Max

/-!
# Gallai's identity `ν + ρ = n`

In a finite graph without isolated vertices, a maximum matching and a minimum edge cover have
`n` edges between them (Gallai 1959): `SimpleGraph.card_matching_add_card_edgeCover`.

Matchings and edge covers are finite sets of edges of `G`:

* `IsMatchingSet G M`: `M ⊆ E(G)` and two edges of `M` sharing a vertex are equal;
* `IsEdgeCoverSet G C`: `C ⊆ E(G)` and every vertex lies on an edge of `C`.

## Proof

A matching `M` covers exactly `2 |M|` vertices.

* `ρ ≤ n - ν`: add to a maximum matching one edge at each of its `n - 2ν` uncovered vertices.
* `ν ≥ n - ρ`: inside a minimum cover `C` take a largest matching `M₀ ⊆ C`. Each vertex `u` that
  `M₀` misses lies on an edge `f u ∈ C \ M₀`, and `f` is injective (an edge of `C` joining two
  missed vertices could be added to `M₀`). So `n - 2 |M₀| ≤ |C| - |M₀|`.
-/

open Finset

namespace GraphClassics.EdgeCover

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- `M` is a matching of `G`: edges of `G`, pairwise vertex-disjoint. -/
def IsMatchingSet (M : Finset (Sym2 V)) : Prop :=
  M ⊆ G.edgeFinset ∧ ∀ e ∈ M, ∀ f ∈ M, ∀ v, v ∈ e → v ∈ f → e = f

/-- `C` is an edge cover of `G`: edges of `G` meeting every vertex. -/
def IsEdgeCoverSet (C : Finset (Sym2 V)) : Prop :=
  C ⊆ G.edgeFinset ∧ ∀ v, ∃ e ∈ C, v ∈ e

variable {G}

/-- The vertices a set of edges meets. -/
def covered (M : Finset (Sym2 V)) : Finset V := univ.filter fun v => ∃ e ∈ M, v ∈ e

omit [DecidableRel G.Adj] in
lemma mem_covered {M : Finset (Sym2 V)} {v : V} : v ∈ covered M ↔ ∃ e ∈ M, v ∈ e := by
  simp [covered]

/-- A matching meets `2 |M|` vertices. -/
lemma card_covered {M : Finset (Sym2 V)} (hM : IsMatchingSet G M) : #(covered M) = 2 * #M := by
  have hdc := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := covered M) (t := M)
    (r := fun v e => v ∈ e)
  have habove : ∀ v ∈ covered M, #(M.bipartiteAbove (fun v e => v ∈ e) v) = 1 := by
    intro v hv
    obtain ⟨e, he, hve⟩ := mem_covered.1 hv
    rw [card_eq_one]
    refine ⟨e, ?_⟩
    ext f
    simp only [bipartiteAbove, mem_filter, mem_singleton]
    exact ⟨fun h => hM.2 f h.1 e he v h.2 hve, fun h => h ▸ ⟨he, hve⟩⟩
  have hbelow : ∀ e ∈ M, #((covered M).bipartiteBelow (fun v e => v ∈ e) e) = 2 := by
    intro e he
    have heG := hM.1 he
    induction e using Sym2.ind with
    | _ a b =>
      have hab : a ≠ b := G.ne_of_adj (by simpa using heG)
      have : (covered M).bipartiteBelow (fun v e => v ∈ e) s(a, b) = {a, b} := by
        ext v
        simp only [bipartiteBelow, mem_filter, mem_insert, mem_singleton, Sym2.mem_iff]
        constructor
        · exact fun h => h.2
        · rintro (rfl | rfl)
          · exact ⟨mem_covered.2 ⟨_, he, Sym2.mem_mk_left _ _⟩, Or.inl rfl⟩
          · exact ⟨mem_covered.2 ⟨_, he, Sym2.mem_mk_right _ _⟩, Or.inr rfl⟩
      rw [this, card_pair hab]
  rw [sum_congr rfl habove, sum_congr rfl hbelow, sum_const, sum_const, smul_eq_mul,
    smul_eq_mul, mul_one, mul_comm] at hdc
  exact hdc

/-- Adding an edge whose ends are both missed keeps a matching. -/
lemma isMatchingSet_insert {M : Finset (Sym2 V)} (hM : IsMatchingSet G M) {e : Sym2 V}
    (heG : e ∈ G.edgeFinset) (he : ∀ v ∈ e, v ∉ covered M) : IsMatchingSet G (insert e M) := by
  refine ⟨insert_subset heG hM.1, fun f hf g hg v hvf hvg => ?_⟩
  rcases mem_insert.1 hf with hfe | hf <;> rcases mem_insert.1 hg with hge | hg
  · rw [hfe, hge]
  · rw [hfe] at hvf
    exact absurd (mem_covered.2 ⟨g, hg, hvg⟩) (he v hvf)
  · rw [hge] at hvg
    exact absurd (mem_covered.2 ⟨f, hf, hvf⟩) (he v hvg)
  · exact hM.2 f hf g hg v hvf hvg

/-- `ρ ≤ n - ν`: a matching extends to a cover with `n - |M|` edges. -/
lemma exists_cover (hiso : ∀ v, ∃ w, G.Adj v w) {M : Finset (Sym2 V)} (hM : IsMatchingSet G M) :
    ∃ C, IsEdgeCoverSet G C ∧ #C + #M ≤ Fintype.card V := by
  choose w hw using hiso
  let U := univ \ covered M
  let C := M ∪ U.image fun u => s(u, w u)
  refine ⟨C, ⟨union_subset hM.1 fun e he => ?_, fun v => ?_⟩, ?_⟩
  · obtain ⟨u, -, rfl⟩ := mem_image.1 he
    simpa using hw u
  · by_cases hv : v ∈ covered M
    · obtain ⟨e, he, hve⟩ := mem_covered.1 hv
      exact ⟨e, mem_union_left _ he, hve⟩
    · exact ⟨s(v, w v), mem_union_right _ (mem_image.2 ⟨v, by simp [U, hv], rfl⟩),
        Sym2.mem_mk_left _ _⟩
  · have h1 : #C ≤ #M + #U := (card_union_le _ _).trans (Nat.add_le_add_left card_image_le _)
    have h2 : #U = Fintype.card V - 2 * #M := by
      rw [card_sdiff_of_subset (subset_univ _), card_univ, card_covered hM]
    have h3 : 2 * #M ≤ Fintype.card V := card_covered hM ▸ card_le_univ _
    omega

/-- `ν ≥ n - ρ`: a cover contains a matching with at least `n - |C|` edges. -/
lemma exists_matching {C : Finset (Sym2 V)} (hC : IsEdgeCoverSet G C) :
    ∃ M, IsMatchingSet G M ∧ Fintype.card V ≤ #C + #M := by
  classical
  obtain ⟨M, hMmem, hMmax⟩ := exists_max_image (C.powerset.filter (IsMatchingSet G))
    (fun M => #M) ⟨∅, by simp [IsMatchingSet]⟩
  simp only [mem_filter, mem_powerset] at hMmem hMmax
  obtain ⟨hMC, hM⟩ := hMmem
  refine ⟨M, hM, ?_⟩
  choose f hfC hf using hC.2
  let U := univ \ covered M
  have hfU : ∀ u ∈ U, f u ∈ C \ M := by
    intro u hu
    refine mem_sdiff.2 ⟨hfC u, fun hfM => ?_⟩
    simp only [U, mem_sdiff, mem_univ, true_and] at hu
    exact hu (mem_covered.2 ⟨_, hfM, hf u⟩)
  have hinj : Set.InjOn f U := by
    intro u hu u' hu' hfuu
    by_contra hne
    have he : f u = s(u, u') := (Sym2.mem_and_mem_iff hne).1 ⟨hf u, hfuu ▸ hf u'⟩
    have hmiss : ∀ v ∈ f u, v ∉ covered M := by
      intro v hv
      rw [he, Sym2.mem_iff] at hv
      simp only [U, coe_sdiff, coe_univ, Set.mem_sdiff, Set.mem_univ, true_and,
        mem_coe] at hu hu'
      rcases hv with rfl | rfl
      · exact hu
      · exact hu'
    have hnew := isMatchingSet_insert hM (hC.1 (hfC u)) hmiss
    have hfuM : f u ∉ M := (mem_sdiff.1 (hfU u (by simpa using hu))).2
    have := hMmax (insert (f u) M) ⟨insert_subset (hfC u) hMC, hnew⟩
    rw [card_insert_of_notMem hfuM] at this
    omega
  have h1 : #U ≤ #(C \ M) := card_le_card_of_injOn f (fun u hu => hfU u hu) hinj
  have h2 : #(C \ M) = #C - #M := card_sdiff_of_subset hMC
  have h3 : #U = Fintype.card V - 2 * #M := by
    rw [card_sdiff_of_subset (subset_univ _), card_univ, card_covered hM]
  have h4 : 2 * #M ≤ Fintype.card V := card_covered hM ▸ card_le_univ _
  have h5 : #M ≤ #C := card_le_card hMC
  omega

end GraphClassics.EdgeCover

open GraphClassics.EdgeCover in
/-- **Gallai's identity**: in a finite graph without isolated vertices, a maximum matching and a
minimum edge cover together have `n` edges, `ν(G) + ρ(G) = n`. -/
theorem SimpleGraph.card_matching_add_card_edgeCover {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hiso : ∀ v, ∃ w, G.Adj v w)
    {M C : Finset (Sym2 V)} (hM : IsMatchingSet G M)
    (hMmax : ∀ M', IsMatchingSet G M' → M'.card ≤ M.card) (hC : IsEdgeCoverSet G C)
    (hCmin : ∀ C', IsEdgeCoverSet G C' → C.card ≤ C'.card) :
    M.card + C.card = Fintype.card V := by
  obtain ⟨C', hC', h1⟩ := exists_cover hiso hM
  obtain ⟨M', hM', h2⟩ := exists_matching hC
  have := hCmin C' hC'
  have := hMmax M' hM'
  omega
