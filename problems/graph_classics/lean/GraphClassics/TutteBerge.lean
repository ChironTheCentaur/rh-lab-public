import Mathlib.Combinatorics.SimpleGraph.Tutte

/-!
# The Tutte–Berge formula

For a finite graph `G` and a vertex set `u`, write `odd(G - u)` for the number of odd components
of `G - u` (Mathlib's `((⊤ : G.Subgraph).deleteVerts u).coe.oddComponents.ncard`, the quantity in
`SimpleGraph.IsTutteViolator`).

* `SimpleGraph.Subgraph.IsMatching.ncard_verts_add_le`: every matching `M` and every `u` satisfy
  `|V(M)| + odd(G - u) ≤ |V| + |u|`.
* `SimpleGraph.exists_isMatching_ncard_verts_add_eq` (Tutte–Berge, Berge 1958): some matching
  `M` and some `u` attain equality, so the largest number of matched vertices equals
  `min_u (|V| + |u| - odd(G - u))`.

## Proof

Both directions reduce to Mathlib's `SimpleGraph.tutte` by adding `k` new vertices adjacent to
everything (the graph `aug G k` on `V ⊕ Fin k`). Deleting `u` together with all new vertices
leaves a copy of `G - u`. For the bound, a matching missing `k` vertices extends to a perfect
matching of `aug G k`, and Tutte's necessity applies. For equality, take `k` to be the largest
deficiency `odd(G - u) - |u|`: then `aug G k` has no Tutte violator (a set that misses a new
vertex leaves a connected graph), so it has a perfect matching, whose edges inside `V` miss at
most `k` vertices of `V`.
-/

set_option linter.unusedSectionVars false

namespace GraphClassics.TutteBerge

open Finset SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)

/-- Adjacency of `aug G k`. -/
def augAdj (k : ℕ) : V ⊕ Fin k → V ⊕ Fin k → Prop
  | .inl a, .inl b => G.Adj a b
  | .inr i, .inr j => i ≠ j
  | _, _ => True

/-- `G` with `k` new vertices adjacent to every other vertex. -/
def aug (k : ℕ) : SimpleGraph (V ⊕ Fin k) where
  Adj := augAdj G k
  symm := ⟨by
    rintro (a | i) (b | j) h <;> simp_all [augAdj, G.adj_comm, eq_comm]⟩
  loopless := ⟨by rintro (a | i) h <;> simp_all [augAdj]⟩

@[simp] lemma aug_inl_inl {k : ℕ} {a b : V} : (aug G k).Adj (.inl a) (.inl b) ↔ G.Adj a b :=
  Iff.rfl

@[simp] lemma aug_inl_inr {k : ℕ} {a : V} {i : Fin k} : (aug G k).Adj (.inl a) (.inr i) :=
  trivial

@[simp] lemma aug_inr_inl {k : ℕ} {a : V} {i : Fin k} : (aug G k).Adj (.inr i) (.inl a) :=
  trivial

@[simp] lemma aug_inr_inr {k : ℕ} {i j : Fin k} : (aug G k).Adj (.inr i) (.inr j) ↔ i ≠ j :=
  Iff.rfl

/-- The number of odd components of `G - u`. -/
noncomputable abbrev oddc (G : SimpleGraph V) (u : Set V) : ℕ :=
  ((⊤ : G.Subgraph).deleteVerts u).coe.oddComponents.ncard

lemma ncard_oddComponents_iso {W X : Type*} {H : SimpleGraph W} {K : SimpleGraph X}
    (φ : H ≃g K) : H.oddComponents.ncard = K.oddComponents.ncard := by
  refine Set.ncard_congr (fun c _ => φ.connectedComponentEquiv c) (fun c hc => ?_)
    (fun c d _ _ h => φ.connectedComponentEquiv.injective h) (fun c hc => ?_)
  · have : (φ.connectedComponentEquiv c).supp.ncard = c.supp.ncard := by
      rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
      exact (Nat.card_congr (ConnectedComponent.isoEquivSupp φ c)).symm
    show Odd _
    rw [this]
    exact hc
  · refine ⟨φ.connectedComponentEquiv.symm c, ?_, by simp⟩
    have : (φ.connectedComponentEquiv (φ.connectedComponentEquiv.symm c)).supp.ncard =
        (φ.connectedComponentEquiv.symm c).supp.ncard := by
      rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
      exact (Nat.card_congr (ConnectedComponent.isoEquivSupp φ _)).symm
    show Odd _
    rw [← this, Equiv.apply_symm_apply]
    exact hc

/-- Deleting `u` and every new vertex from `aug G k` leaves a copy of `G - u`. -/
lemma oddc_aug (k : ℕ) (u : Set V) :
    oddc (aug G k) (Sum.inl '' u ∪ Set.range Sum.inr) = oddc G u := by
  let f : ((⊤ : G.Subgraph).deleteVerts u).verts →
      ((⊤ : (aug G k).Subgraph).deleteVerts (Sum.inl '' u ∪ Set.range Sum.inr)).verts :=
    fun x => ⟨.inl x.1, by
      have := x.2
      simp only [Subgraph.deleteVerts_verts, Subgraph.verts_top, Set.mem_sdiff, Set.mem_univ,
        true_and] at this ⊢
      simpa using this⟩
  have hbij : Function.Bijective f := by
    refine ⟨fun x y h => Subtype.ext (Sum.inl_injective (congrArg Subtype.val h)), ?_⟩
    rintro ⟨x | i, hx⟩
    · refine ⟨⟨x, ?_⟩, rfl⟩
      simp only [Subgraph.deleteVerts_verts, Subgraph.verts_top, Set.mem_sdiff, Set.mem_univ,
        true_and] at hx ⊢
      simpa using hx
    · simp at hx
  let φ : ((⊤ : G.Subgraph).deleteVerts u).coe ≃g
      ((⊤ : (aug G k).Subgraph).deleteVerts (Sum.inl '' u ∪ Set.range Sum.inr)).coe :=
    ⟨Equiv.ofBijective f hbij, fun {x y} => by simp [f]⟩
  exact (ncard_oddComponents_iso φ).symm

/-- `odd(G - u)` has the parity of `|V| - |u|`. -/
lemma odd_oddc_iff (H : SimpleGraph V) (u : Set V) :
    Odd (oddc H u) ↔ Odd (Fintype.card V - u.ncard) := by
  rw [odd_ncard_oddComponents]
  simp only [Subgraph.deleteVerts_verts, Subgraph.verts_top]
  rw [Nat.card_coe_set_eq, Set.ncard_sdiff (Set.subset_univ _), Set.ncard_univ,
    Nat.card_eq_fintype_card]

lemma ncard_deleted (k : ℕ) (u : Set V) :
    (Sum.inl '' u ∪ Set.range (Sum.inr : Fin k → V ⊕ Fin k)).ncard = u.ncard + k := by
  rw [Set.ncard_union_eq, Set.ncard_image_of_injective _ Sum.inl_injective,
    Set.ncard_range_of_injective Sum.inr_injective, Nat.card_eq_fintype_card, Fintype.card_fin]
  rw [Set.disjoint_left]
  rintro _ ⟨a, -, rfl⟩ ⟨i, hi⟩
  cases hi

/-- The inclusion of `G` into `aug G k`. -/
def incl (k : ℕ) : G →g aug G k := ⟨Sum.inl, fun h => h⟩

/-- **Tutte–Berge, the bound.** -/
lemma ncard_verts_add_le {M : G.Subgraph} (hM : M.IsMatching) (u : Set V) :
    M.verts.ncard + oddc G u ≤ Fintype.card V + u.ncard := by
  classical
  set k := (M.vertsᶜ).ncard with hk
  let s : Set (V ⊕ Fin k) := Sum.inl '' M.vertsᶜ
  let t : Set (V ⊕ Fin k) := Set.range Sum.inr
  have hst : Disjoint s t := by
    rw [Set.disjoint_left]
    rintro _ ⟨a, -, rfl⟩ ⟨i, hi⟩
    cases hi
  have hcard : Nat.card s = Nat.card t := by
    rw [Nat.card_coe_set_eq, Nat.card_coe_set_eq, Set.ncard_image_of_injective _ Sum.inl_injective,
      Set.ncard_range_of_injective Sum.inr_injective, Nat.card_eq_fintype_card, Fintype.card_fin]
  obtain ⟨e⟩ := Finite.card_eq.1 hcard
  obtain ⟨M₂, hM₂v, hM₂⟩ :=
    Subgraph.IsMatching.exists_of_disjoint_sets_of_equiv (G := aug G k) hst e (by
    rintro ⟨_, a, -, rfl⟩
    obtain ⟨i, hi⟩ := (e ⟨_, ⟨a, ‹_›, rfl⟩⟩).2
    rw [← hi]
    exact aug_inl_inr G)
  have hM₁ : (M.map (incl G k)).IsMatching := hM.map _ Sum.inl_injective
  have hd : Disjoint (M.map (incl G k)).support M₂.support := by
    rw [hM₁.support_eq_verts, hM₂.support_eq_verts, hM₂v, Subgraph.map_verts,
      Set.disjoint_left]
    rintro _ ⟨a, ha, rfl⟩ (⟨b, hb, hab⟩ | ⟨i, hi⟩)
    · exact hb (Sum.inl_injective hab ▸ ha)
    · cases hi
  have hP : (M.map (incl G k) ⊔ M₂).IsPerfectMatching := by
    refine ⟨hM₁.sup hM₂ hd, fun x => ?_⟩
    rw [Subgraph.verts_sup, hM₂v, Subgraph.map_verts]
    rcases x with a | i
    · by_cases ha : a ∈ M.verts
      · exact Or.inl ⟨a, ha, rfl⟩
      · exact Or.inr (Or.inl ⟨a, ha, rfl⟩)
    · exact Or.inr (Or.inr ⟨i, rfl⟩)
  have := not_isTutteViolator_of_isPerfectMatching hP (Sum.inl '' u ∪ Set.range Sum.inr)
  rw [IsTutteViolator, not_lt, ncard_deleted] at this
  have h2 : oddc (aug G k) (Sum.inl '' u ∪ Set.range Sum.inr) = oddc G u := oddc_aug G k u
  have h4 : oddc G u ≤ u.ncard + k := by rw [← h2]; exact this
  have h3 := Set.ncard_add_ncard_compl M.verts
  rw [Nat.card_eq_fintype_card] at h3
  omega

/-- **Tutte–Berge, equality.** -/
lemma exists_eq : ∃ (M : G.Subgraph) (u : Set V), M.IsMatching ∧
    M.verts.ncard + oddc G u = Fintype.card V + u.ncard := by
  classical
  obtain ⟨u₀, -, hmax⟩ := Finset.exists_max_image (univ : Finset (Finset V))
    (fun u => (oddc G (u : Set V) : ℤ) - u.card) ⟨∅, mem_univ _⟩
  have hD0 : 0 ≤ (oddc G (u₀ : Set V) : ℤ) - u₀.card := by
    have := hmax ∅ (mem_univ _)
    simp only [coe_empty, card_empty, Nat.cast_zero, sub_zero] at this
    omega
  set d := ((oddc G (u₀ : Set V) : ℤ) - u₀.card).toNat with hd
  have hdu : oddc G (u₀ : Set V) = d + u₀.card := by omega
  have hu₀n : u₀.card ≤ Fintype.card V := card_le_univ u₀
  -- `|V| + d` is even
  have heven : (Fintype.card V + d) % 2 = 0 := by
    have hp := odd_oddc_iff G (u₀ : Set V)
    rw [Set.ncard_coe_finset, Nat.odd_iff, Nat.odd_iff, hdu] at hp
    omega
  -- `aug G d` has no Tutte violator
  have htutte : ∀ u', ¬ (aug G d).IsTutteViolator u' := by
    intro u' hv
    rw [IsTutteViolator] at hv
    by_cases hall : ∀ i, Sum.inr i ∈ u'
    · have hu' : u' = Sum.inl '' (Sum.inl ⁻¹' u') ∪ Set.range Sum.inr := by
        ext x
        rcases x with a | i
        · simp
        · simp [hall i]
      rw [hu', ncard_deleted] at hv
      have h1 : oddc (aug G d) (Sum.inl '' (Sum.inl ⁻¹' u') ∪ Set.range Sum.inr) =
          oddc G (Sum.inl ⁻¹' u') := oddc_aug G d _
      have h2 : (Sum.inl ⁻¹' u').ncard + d < oddc G (Sum.inl ⁻¹' u') := by
        rw [← h1]; exact hv
      have h3 := hmax (Sum.inl ⁻¹' u').toFinset (mem_univ _)
      rw [Set.coe_toFinset, ← Set.ncard_eq_toFinset_card'] at h3
      omega
    · push Not at hall
      obtain ⟨i, hi⟩ := hall
      set H := ((⊤ : (aug G d).Subgraph).deleteVerts u').coe
      have hz :
          (Sum.inr i : V ⊕ Fin d) ∈ ((⊤ : (aug G d).Subgraph).deleteVerts u').verts := by
        simp [hi]
      have hconn : H.Preconnected := by
        have key : ∀ x : ((⊤ : (aug G d).Subgraph).deleteVerts u').verts,
            H.Reachable x ⟨_, hz⟩ := by
          intro x
          by_cases hx : x = ⟨_, hz⟩
          · rw [hx]
          · refine SimpleGraph.Adj.reachable ?_
            have hx2 := x.2
            simp only [Subgraph.deleteVerts_verts, Subgraph.verts_top, Set.mem_sdiff,
              Set.mem_univ, true_and] at hx2
            simp only [H, Subgraph.coe_adj, Subgraph.deleteVerts_adj, Subgraph.verts_top,
              Set.mem_univ, true_and, Subgraph.top_adj]
            refine ⟨hx2, hi, ?_⟩
            obtain ⟨x, hx'⟩ := x
            rcases x with a | j
            · exact aug_inl_inr G
            · rw [aug_inr_inr]
              intro hji
              exact hx (Subtype.ext (by simp [hji]))
        exact fun x y => (key x).trans (key y).symm
      have hsub := hconn.subsingleton_connectedComponent
      have hle : H.oddComponents.ncard ≤ 1 :=
        (Set.ncard_le_one).2 fun a _ b _ => Subsingleton.elim a b
      have h0 : u'.ncard = 0 := by omega
      have h1 : H.oddComponents.ncard = 1 := by omega
      have hp := odd_oddc_iff (aug G d) u'
      have : oddc (aug G d) u' = 1 := h1
      rw [this, h0, Nat.sub_zero, Fintype.card_sum, Fintype.card_fin] at hp
      have := hp.1 odd_one
      rw [Nat.odd_iff] at this
      omega
  obtain ⟨M', hM'⟩ := tutte.2 htutte
  -- the edges of `M'` inside `V`
  let M : G.Subgraph :=
    { verts := {a | ∃ b, M'.Adj (.inl a) (.inl b)}
      Adj := fun a b => M'.Adj (.inl a) (.inl b)
      adj_sub := fun h => M'.adj_sub h
      edge_vert := fun h => ⟨_, h⟩
      symm := ⟨fun _ _ h => h.symm⟩ }
  have hM : M.IsMatching := by
    rintro a ⟨b, hb⟩
    refine ⟨b, hb, fun c hc => ?_⟩
    exact Sum.inl_injective (hM'.1.eq_of_adj_left hc hb)
  -- at most `d` vertices of `V` are left out
  have hout : ∀ a : (M.vertsᶜ : Set V), ∃ i : Fin d, M'.Adj (.inl a.1) (.inr i) := by
    rintro ⟨a, ha⟩
    obtain ⟨w, hw, -⟩ := hM'.1 (hM'.2 (.inl a))
    rcases w with b | i
    · exact (ha ⟨b, hw⟩).elim
    · exact ⟨i, hw⟩
  choose f hf using hout
  have hfinj : Function.Injective f := by
    intro a b hab
    have := hM'.1.eq_of_adj_right (hf a) (hab ▸ hf b)
    exact Subtype.ext (Sum.inl_injective this)
  have hcompl : (M.vertsᶜ : Set V).ncard ≤ d := by
    have := Nat.card_le_card_of_injective f hfinj
    rwa [Nat.card_coe_set_eq, Nat.card_eq_fintype_card, Fintype.card_fin] at this
  have h3 := Set.ncard_add_ncard_compl M.verts
  rw [Nat.card_eq_fintype_card] at h3
  have hle := ncard_verts_add_le G hM (u₀ : Set V)
  refine ⟨M, u₀, hM, ?_⟩
  rw [Set.ncard_coe_finset] at hle ⊢
  omega

end GraphClassics.TutteBerge

/-- **Tutte–Berge, the bound.** For every matching `M` of a finite graph and every vertex set
`u`, `|V(M)| + odd(G - u) ≤ |V| + |u|`, where `odd(G - u)` counts the odd components of
`G - u`. -/
theorem SimpleGraph.Subgraph.IsMatching.ncard_verts_add_le {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} {M : G.Subgraph} (hM : M.IsMatching) (u : Set V) :
    M.verts.ncard + ((⊤ : G.Subgraph).deleteVerts u).coe.oddComponents.ncard ≤
      Fintype.card V + u.ncard :=
  GraphClassics.TutteBerge.ncard_verts_add_le G hM u

/-- **The Tutte–Berge formula** (Berge 1958). Some matching `M` and some vertex set `u` of a
finite graph satisfy `|V(M)| + odd(G - u) = |V| + |u|`. With
`SimpleGraph.Subgraph.IsMatching.ncard_verts_add_le`, the largest number of vertices covered by
a matching is `min_u (|V| + |u| - odd(G - u))`. -/
theorem SimpleGraph.exists_isMatching_ncard_verts_add_eq {V : Type*} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) : ∃ (M : G.Subgraph) (u : Set V), M.IsMatching ∧
      M.verts.ncard + ((⊤ : G.Subgraph).deleteVerts u).coe.oddComponents.ncard =
        Fintype.card V + u.ncard :=
  GraphClassics.TutteBerge.exists_eq G
