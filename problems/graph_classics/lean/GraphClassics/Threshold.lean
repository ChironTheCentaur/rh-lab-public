import GraphClassics.Cograph
import GraphClassics.IntervalSplit
import Mathlib.Combinatorics.SimpleGraph.Hasse

/-!
# Threshold graphs

A threshold graph is built from nothing by repeatedly adding an isolated vertex or a dominating
vertex (`GraphClassics.Threshold.IsThresholdOn`). The Chvátal–Hammer theorem (1977) characterizes
them by forbidden induced subgraphs: a finite graph is threshold exactly when it has no
alternating 4-cycle, two edges `ab`, `cd` with `ac`, `bd` non-edges
(`GraphClassics.Threshold.isThreshold_iff_altFree`), that is, exactly when it has no induced
`2K₂`, `C₄` or `P₄` (`GraphClassics.Threshold.isThreshold_iff_forbidden`). Threshold graphs are
closed under complement, split and perfect.

## Proof

Adding an isolated (dominating) vertex creates no alternating 4-cycle, since every vertex of one
has a neighbour (a non-neighbour) in it. Conversely, without alternating 4-cycles the
neighbourhoods are nested: for any `u, v`, `N(u) - v ⊆ N(v)` or `N(v) - u ⊆ N(u)`. A vertex `w`
of least degree is then isolated, or any neighbour `x` of `w` is dominating: for `y ≠ x, w`,
either `x ∈ N(w) - y ⊆ N(y)`, or `N(y) - w ⊆ N(w) - y` with the degree of `y` at least that of `w`
forces equality, so again `x ∈ N(y)`.
-/

set_option linter.unusedSectionVars false

open Finset

namespace GraphClassics.Threshold

variable {V : Type*} [DecidableEq V] (G : SimpleGraph V)

/-- `S` is built from `∅` by adding vertices isolated from, or adjacent to all of, the vertices
already present. -/
inductive IsThresholdOn : Finset V → Prop
  | empty : IsThresholdOn ∅
  | isolated {S : Finset V} {v : V} : v ∉ S → IsThresholdOn S → (∀ u ∈ S, ¬ G.Adj v u) →
      IsThresholdOn (insert v S)
  | dominating {S : Finset V} {v : V} : v ∉ S → IsThresholdOn S → (∀ u ∈ S, G.Adj v u) →
      IsThresholdOn (insert v S)

/-- `G` is a threshold graph. -/
def IsThreshold [Fintype V] : Prop := IsThresholdOn G univ

/-- `S` holds no alternating 4-cycle: edges `ab`, `cd` with `ac`, `bd` non-edges, `a ≠ c`,
`b ≠ d`. -/
def AltFreeOn (S : Finset V) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ∀ d ∈ S, G.Adj a b → G.Adj c d → ¬ G.Adj a c → ¬ G.Adj b d →
    a ≠ c → b ≠ d → False

variable {G}

lemma AltFreeOn.mono {S T : Finset V} (h : AltFreeOn G T) (hST : S ⊆ T) : AltFreeOn G S :=
  fun a ha b hb c hc d hd => h a (hST ha) b (hST hb) c (hST hc) d (hST hd)

/-- Threshold vertex sets have no alternating 4-cycle. -/
theorem IsThresholdOn.altFreeOn {S : Finset V} (h : IsThresholdOn G S) : AltFreeOn G S := by
  induction h with
  | empty => intro a ha; simp at ha
  | @isolated S v hv _ hiso ih =>
    have hne : ∀ x ∈ insert v S, ∀ y ∈ insert v S, G.Adj x y → x ≠ v := by
      intro x _ y hy hxy hxv
      rw [hxv] at hxy
      exact hiso y ((mem_insert.1 hy).resolve_left hxy.ne.symm) hxy
    intro a ha b hb c hc d hd hab hcd hac hbd hac' hbd'
    exact ih a ((mem_insert.1 ha).resolve_left (hne a ha b hb hab)) b
      ((mem_insert.1 hb).resolve_left (hne b hb a ha hab.symm)) c
      ((mem_insert.1 hc).resolve_left (hne c hc d hd hcd)) d
      ((mem_insert.1 hd).resolve_left (hne d hd c hc hcd.symm)) hab hcd hac hbd hac' hbd'
  | @dominating S v hv _ hdom ih =>
    have hne : ∀ x ∈ insert v S, ∀ y ∈ insert v S, ¬ G.Adj x y → x ≠ y → x ≠ v := by
      intro x _ y hy hxy hxy' hxv
      rw [hxv] at hxy hxy'
      exact hxy (hdom y ((mem_insert.1 hy).resolve_left (Ne.symm hxy')))
    intro a ha b hb c hc d hd hab hcd hac hbd hac' hbd'
    exact ih a ((mem_insert.1 ha).resolve_left (hne a ha c hc hac hac')) b
      ((mem_insert.1 hb).resolve_left (hne b hb d hd hbd hbd')) c
      ((mem_insert.1 hc).resolve_left (hne c hc a ha (fun h => hac h.symm) (Ne.symm hac'))) d
      ((mem_insert.1 hd).resolve_left (hne d hd b hb (fun h => hbd h.symm) (Ne.symm hbd')))
      hab hcd hac hbd hac' hbd'

/-- Without alternating 4-cycles, neighbourhoods inside `S` are nested. -/
lemma nested {S : Finset V} (h : AltFreeOn G S) {u v : V} (hu : u ∈ S) (hv : v ∈ S) :
    (∀ x ∈ S, x ≠ v → G.Adj u x → G.Adj v x) ∨ (∀ x ∈ S, x ≠ u → G.Adj v x → G.Adj u x) := by
  by_contra hc
  push Not at hc
  obtain ⟨⟨a, ha, hav, hua, hva⟩, ⟨b, hb, hbu, hvb, hub⟩⟩ := hc
  exact h u hu a ha b hb v hv hua hvb.symm hub (fun h' => hva h'.symm) (Ne.symm hbu) hav

/-- Without alternating 4-cycles, a nonempty `S` has a vertex isolated in `S` or adjacent to all
of `S`. -/
lemma exists_isolated_or_dominating [DecidableRel G.Adj] {S : Finset V} (h : AltFreeOn G S)
    (hS : S.Nonempty) :
    ∃ v ∈ S, (∀ u ∈ S, ¬ G.Adj v u) ∨ (∀ u ∈ S, u ≠ v → G.Adj v u) := by
  obtain ⟨w, hw, hmin⟩ := exists_min_image S (fun w => #(S.filter (G.Adj w ·))) hS
  by_cases hiso : ∀ u ∈ S, ¬ G.Adj w u
  · exact ⟨w, hw, Or.inl hiso⟩
  push Not at hiso
  obtain ⟨x, hx, hwx⟩ := hiso
  refine ⟨x, hx, Or.inr fun y hy hyx => ?_⟩
  by_cases hyw : y = w
  · rw [hyw]
    exact hwx.symm
  rcases nested h hw hy with h1 | h1
  · exact (h1 x hx hyx.symm hwx).symm
  · by_contra hxy
    have hsub : (S.filter (G.Adj y ·)).erase w ⊆ (S.filter (G.Adj w ·)).erase y := by
      intro z hz
      rw [mem_erase, mem_filter] at hz
      rw [mem_erase, mem_filter]
      exact ⟨hz.2.2.ne.symm, hz.2.1, h1 z hz.2.1 hz.1 hz.2.2⟩
    have hss : (S.filter (G.Adj y ·)).erase w ⊂ (S.filter (G.Adj w ·)).erase y := by
      rw [ssubset_iff_of_subset hsub]
      refine ⟨x, mem_erase.2 ⟨hyx.symm, mem_filter.2 ⟨hx, hwx⟩⟩, fun hx' => ?_⟩
      exact hxy (mem_filter.1 (mem_of_mem_erase hx')).2.symm
    have hlt := card_lt_card hss
    have hm : #(S.filter (G.Adj w ·)) ≤ #(S.filter (G.Adj y ·)) := hmin y hy
    have hy0 : 0 < #(S.filter (G.Adj w ·)) := card_pos.2 ⟨x, mem_filter.2 ⟨hx, hwx⟩⟩
    by_cases hwy : G.Adj w y
    · rw [card_erase_of_mem (mem_filter.2 ⟨hw, hwy.symm⟩),
        card_erase_of_mem (mem_filter.2 ⟨hy, hwy⟩)] at hlt
      have h' : #(S.filter (G.Adj y ·)) - 1 < #(S.filter (G.Adj w ·)) - 1 := hlt
      omega
    · rw [erase_eq_of_notMem (fun h' => hwy (mem_filter.1 h').2.symm),
        erase_eq_of_notMem (fun h' => hwy (mem_filter.1 h').2)] at hlt
      have h' : #(S.filter (G.Adj y ·)) < #(S.filter (G.Adj w ·)) := hlt
      omega

/-- Vertex sets without alternating 4-cycles are threshold. -/
theorem isThresholdOn_of_altFreeOn [DecidableRel G.Adj] :
    ∀ (n : ℕ) (S : Finset V), #S = n → AltFreeOn G S → IsThresholdOn G S := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro S hn h
    rcases S.eq_empty_or_nonempty with rfl | hS
    · exact IsThresholdOn.empty
    obtain ⟨v, hv, hvS⟩ := exists_isolated_or_dominating h hS
    have hT : IsThresholdOn G (S.erase v) :=
      ih _ (by rw [← hn, card_erase_of_mem hv]; have := card_pos.2 hS; omega) _ rfl
        (h.mono (erase_subset v S))
    rw [← insert_erase hv]
    rcases hvS with hi | hd
    · exact IsThresholdOn.isolated (notMem_erase v S) hT fun u hu => hi u (mem_of_mem_erase hu)
    · exact IsThresholdOn.dominating (notMem_erase v S) hT fun u hu =>
        hd u (mem_of_mem_erase hu) (ne_of_mem_erase hu)

/-- **Chvátal–Hammer**: a vertex set is threshold exactly when it holds no alternating
4-cycle. -/
theorem isThresholdOn_iff_altFreeOn [DecidableRel G.Adj] {S : Finset V} :
    IsThresholdOn G S ↔ AltFreeOn G S :=
  ⟨IsThresholdOn.altFreeOn, isThresholdOn_of_altFreeOn _ S rfl⟩

variable [Fintype V]

/-- **Chvátal–Hammer**: a finite graph is threshold exactly when it has no alternating 4-cycle
(edges `ab`, `cd`, non-edges `ac`, `bd`). -/
theorem isThreshold_iff_altFree [DecidableRel G.Adj] :
    IsThreshold G ↔ ∀ a b c d : V, G.Adj a b → G.Adj c d → ¬ G.Adj a c → ¬ G.Adj b d →
      a ≠ c → b ≠ d → False := by
  unfold IsThreshold
  rw [isThresholdOn_iff_altFreeOn]
  exact ⟨fun h a b c d => h a (mem_univ a) b (mem_univ b) c (mem_univ c) d (mem_univ d),
    fun h a _ b _ c _ d _ => h a b c d⟩

/-- **Chvátal–Hammer, forbidden subgraph form**: a finite graph is threshold exactly when it has
no induced `2K₂`, no induced `C₄` and no induced `P₄`. -/
theorem isThreshold_iff_forbidden [DecidableRel G.Adj] :
    IsThreshold G ↔
      (∀ a b c d : V, G.Adj a b → G.Adj c d → ¬ G.Adj a c → ¬ G.Adj a d → ¬ G.Adj b c →
        ¬ G.Adj b d → False) ∧
      (∀ a b c d : V, G.Adj a b → G.Adj b c → G.Adj c d → G.Adj d a → ¬ G.Adj a c →
        ¬ G.Adj b d → a ≠ c → b ≠ d → False) ∧
      GraphClassics.Cograph.P4Free G := by
  rw [isThreshold_iff_altFree]
  constructor
  · intro h
    refine ⟨fun a b c d hab hcd hac had hbc hbd => ?_, fun a b c d hab hbc hcd hda hac hbd hac'
      hbd' => h a b c d hab hcd hac hbd hac' hbd', fun a b c d hab hbc hcd hac hbd had => ?_⟩
    · refine h a b c d hab hcd hac hbd (fun h' => ?_) (fun h' => ?_)
      · rw [h'] at had
        exact had hcd
      · rw [h'] at hbc
        exact hbc hcd.symm
    · refine h a b c d hab hcd hac hbd (fun h' => ?_) (fun h' => ?_)
      · rw [h'] at had
        exact had hcd
      · rw [← h'] at had
        exact had hab
  · rintro ⟨h2K2, hC4, hP4⟩ a b c d hab hcd hac hbd hac' hbd'
    by_cases had : G.Adj a d <;> by_cases hbc : G.Adj b c
    · exact hC4 a b c d hab hbc hcd had.symm hac hbd hac' hbd'
    · exact hP4 b a d c hab.symm had hcd.symm hbd hac hbc
    · exact hP4 a b c d hab hbc hcd hac hbd had
    · exact h2K2 a b c d hab hcd hac had hbc hbd

/-- **The complement of a threshold graph is threshold.** -/
theorem IsThreshold.compl [DecidableRel G.Adj] (h : IsThreshold G) : IsThreshold Gᶜ := by
  classical
  rw [isThreshold_iff_altFree] at h ⊢
  intro a b c d hab hcd hac hbd hac' hbd'
  simp only [SimpleGraph.compl_adj, not_and, not_not] at hab hcd hac hbd
  exact h a c b d (hac hac') (hbd hbd') hab.2 hcd.2 hab.1 hcd.1

/-- A threshold vertex set splits into a clique and an independent set. -/
lemma IsThresholdOn.split {S : Finset V} (h : IsThresholdOn G S) :
    ∃ K ⊆ S, G.IsClique (K : Set V) ∧ ∀ x ∈ S, ∀ y ∈ S, x ∉ K → y ∉ K → ¬ G.Adj x y := by
  induction h with
  | empty => exact ⟨∅, subset_refl _, by simp, fun x hx => by simp at hx⟩
  | @isolated S v hv _ hiso ih =>
    obtain ⟨K, hKS, hK, hI⟩ := ih
    refine ⟨K, hKS.trans (subset_insert v S), hK, fun x hx y hy hxK hyK hxy => ?_⟩
    rcases mem_insert.1 hx with hxv | hx
    · rw [hxv] at hxy
      rcases mem_insert.1 hy with hyv | hy
      · rw [hyv] at hxy
        exact hxy.ne rfl
      · exact hiso y hy hxy
    · rcases mem_insert.1 hy with hyv | hy
      · rw [hyv] at hxy
        exact hiso x hx hxy.symm
      · exact hI x hx y hy hxK hyK hxy
  | @dominating S v hv _ hdom ih =>
    obtain ⟨K, hKS, hK, hI⟩ := ih
    refine ⟨insert v K, insert_subset_insert v hKS, ?_, fun x hx y hy hxK hyK => ?_⟩
    · rw [coe_insert]
      exact hK.insert fun b hb _ => hdom b (hKS hb)
    · rw [mem_insert, not_or] at hxK hyK
      exact hI x ((mem_insert.1 hx).resolve_left hxK.1) y ((mem_insert.1 hy).resolve_left hyK.1)
        hxK.2 hyK.2

/-- **Threshold graphs are split.** -/
theorem IsThreshold.isSplit (h : IsThreshold G) : GraphClassics.IntervalSplit.IsSplit G := by
  obtain ⟨K, -, hK, hI⟩ := IsThresholdOn.split h
  exact ⟨K, hK, fun x hx y hy _ => hI x (mem_univ x) y (mem_univ y) hx hy⟩

/-- **Threshold graphs are `P₄`-free (cographs).** -/
theorem IsThreshold.p4Free [DecidableRel G.Adj] (h : IsThreshold G) :
    GraphClassics.Cograph.P4Free G :=
  (isThreshold_iff_forbidden.1 h).2.2

/-- **Threshold graphs are perfect.** -/
theorem IsThreshold.isPerfect (h : IsThreshold G) : GraphClassics.Perfect.IsPerfect G :=
  GraphClassics.IntervalSplit.isPerfect_of_isSplit h.isSplit

/-- Complete graphs are threshold (the definition is not empty). -/
theorem isThreshold_top : IsThreshold (⊤ : SimpleGraph V) := by
  classical
  rw [isThreshold_iff_altFree]
  intro a b c d _ _ hac _ hac' _
  exact hac hac'

/-- The path on four vertices is not threshold (the definition is not everything). -/
theorem not_isThreshold_pathGraph : ¬ IsThreshold (SimpleGraph.pathGraph 4) := by
  classical
  intro h
  refine IsThreshold.p4Free h 0 1 2 3 ?_ ?_ ?_ ?_ ?_ ?_ <;> simp [SimpleGraph.pathGraph_adj]

end GraphClassics.Threshold
