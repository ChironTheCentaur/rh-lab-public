import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.Combinatorics.SimpleGraph.Operations

/-!
# The Hajós construction keeps a graph from being `n`-colourable

Given graphs `G₁`, `G₂` with vertices `x₁, y₁` and `x₂ ≠ y₂`, the Hajós join is formed by taking
their disjoint union, removing the edges `x₁y₁` and `x₂y₂`, identifying `x₁` with `x₂` and adding
the edge `y₁y₂`. If neither `G₁` nor `G₂` is `n`-colourable, neither is the join:
`GraphClassics.Hajos.hajos`. The construction and this argument are as described in the Wikipedia
article "Hajós construction", read 2026-10-14, which cites G. Hajós (1961) as listed by Jensen and
Toft (1994); neither of those was checked. Hajós's theorem that every graph of chromatic number at
least `k` contains a graph built from copies of `K_k` by such joins and identifications is not
proved here.

* `GraphClassics.Hajos.coloring_of_join`: the argument for any graph `H` receiving `G₁` and `G₂`
  this way, with any colour type.
* `GraphClassics.Hajos.card_vtx`: the join of graphs on `n₁` and `n₂` vertices has
  `n₁ + n₂ - 1` vertices.
* `GraphClassics.Hajos.triangles` and `GraphClassics.Hajos.control`: the join of two triangles is
  not 2-colourable, while the same graph without the added edge `y₁y₂` is.

## Proof

In a colouring of the join, `y₁` and `y₂` get different colours, so one of them, say `y₁`, has a
colour different from the merged vertex. Then the colouring restricted to `G₁` is proper on the
removed edge `x₁y₁` as well, so `G₁` is coloured.
-/

namespace GraphClassics.Hajos

open SimpleGraph

variable {V₁ V₂ W α : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}

/-- A colouring of a graph `H` receiving `G₁` and `G₂` as in the Hajós join gives a colouring of
`G₁` or of `G₂` with the same colours. -/
lemma coloring_of_join (H : SimpleGraph W) {x₁ y₁ : V₁} {x₂ y₂ : V₂} (f₁ : V₁ → W)
    (f₂ : V₂ → W) (hx : f₁ x₁ = f₂ x₂)
    (h₁ : ∀ a b, G₁.Adj a b → s(a, b) ≠ s(x₁, y₁) → H.Adj (f₁ a) (f₁ b))
    (h₂ : ∀ a b, G₂.Adj a b → s(a, b) ≠ s(x₂, y₂) → H.Adj (f₂ a) (f₂ b))
    (hy : H.Adj (f₁ y₁) (f₂ y₂)) (C : H.Coloring α) :
    Nonempty (G₁.Coloring α) ∨ Nonempty (G₂.Coloring α) := by
  by_cases h : C (f₁ y₁) = C (f₁ x₁)
  · right
    have hne : C (f₂ y₂) ≠ C (f₂ x₂) := by
      rw [← hx, ← h]; exact (C.valid hy).symm
    refine ⟨Coloring.mk (fun v => C (f₂ v)) fun {a b} hab => ?_⟩
    by_cases he : s(a, b) = s(x₂, y₂)
    · rcases Sym2.eq_iff.mp he with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · rw [ha, hb]; exact hne.symm
      · rw [ha, hb]; exact hne
    · exact C.valid (h₂ a b hab he)
  · left
    refine ⟨Coloring.mk (fun v => C (f₁ v)) fun {a b} hab => ?_⟩
    by_cases he : s(a, b) = s(x₁, y₁)
    · rcases Sym2.eq_iff.mp he with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · rw [ha, hb]; exact fun e => h e.symm
      · rw [ha, hb]; exact h
    · exact C.valid (h₁ a b hab he)

/-- The same for `n`-colourability. -/
lemma not_colorable_of_join (H : SimpleGraph W) {x₁ y₁ : V₁} {x₂ y₂ : V₂} (f₁ : V₁ → W)
    (f₂ : V₂ → W) (hx : f₁ x₁ = f₂ x₂)
    (h₁ : ∀ a b, G₁.Adj a b → s(a, b) ≠ s(x₁, y₁) → H.Adj (f₁ a) (f₁ b))
    (h₂ : ∀ a b, G₂.Adj a b → s(a, b) ≠ s(x₂, y₂) → H.Adj (f₂ a) (f₂ b))
    (hy : H.Adj (f₁ y₁) (f₂ y₂)) {n : ℕ} (hG₁ : ¬ G₁.Colorable n) (hG₂ : ¬ G₂.Colorable n) :
    ¬ H.Colorable n := by
  rintro ⟨C⟩
  rcases coloring_of_join H f₁ f₂ hx h₁ h₂ hy C with h | h
  exacts [hG₁ h, hG₂ h]

variable [DecidableEq V₂]

/-- Where a vertex of `G₂` goes in the join: `x₂` becomes `x₁`. -/
def emb₂ (x₁ : V₁) (x₂ : V₂) (v : V₂) : V₁ ⊕ {v : V₂ // v ≠ x₂} :=
  if h : v = x₂ then Sum.inl x₁ else Sum.inr ⟨v, h⟩

lemma emb₂_injective (x₁ : V₁) (x₂ : V₂) : Function.Injective (emb₂ x₁ x₂) := by
  intro a b h
  by_cases ha : a = x₂ <;> by_cases hb : b = x₂
  · rw [ha, hb]
  · simp [emb₂, ha, hb] at h
  · simp [emb₂, ha, hb] at h
  · simpa [emb₂, ha, hb] using h

/-- The disjoint union of `G₁` without `x₁y₁` and `G₂` without `x₂y₂`, with `x₂` identified with
`x₁`. -/
def union (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) (x₁ y₁ : V₁) (x₂ y₂ : V₂) :
    SimpleGraph (V₁ ⊕ {v : V₂ // v ≠ x₂}) :=
  fromRel fun a b =>
    (∃ u v, G₁.Adj u v ∧ s(u, v) ≠ s(x₁, y₁) ∧ a = Sum.inl u ∧ b = Sum.inl v) ∨
    (∃ u v, G₂.Adj u v ∧ s(u, v) ≠ s(x₂, y₂) ∧ a = emb₂ x₁ x₂ u ∧ b = emb₂ x₁ x₂ v)

/-- The Hajós join: `union` plus the edge `y₁y₂`. -/
def join (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) (x₁ y₁ : V₁) (x₂ y₂ : V₂) :
    SimpleGraph (V₁ ⊕ {v : V₂ // v ≠ x₂}) :=
  union G₁ G₂ x₁ y₁ x₂ y₂ ⊔ edge (Sum.inl y₁) (emb₂ x₁ x₂ y₂)

/-- **The Hajós construction**: if neither `G₁` nor `G₂` is `n`-colourable and `y₂ ≠ x₂`, the
Hajós join is not `n`-colourable. -/
theorem hajos {x₁ y₁ : V₁} {x₂ y₂ : V₂} (hxy : y₂ ≠ x₂) {n : ℕ} (hG₁ : ¬ G₁.Colorable n)
    (hG₂ : ¬ G₂.Colorable n) : ¬ (join G₁ G₂ x₁ y₁ x₂ y₂).Colorable n := by
  refine not_colorable_of_join (x₁ := x₁) (y₁ := y₁) (x₂ := x₂) (y₂ := y₂) _ Sum.inl
    (emb₂ x₁ x₂) ?_ ?_ ?_ ?_ hG₁ hG₂
  · simp [emb₂]
  · intro a b hab he
    refine (sup_adj _ _ _ _).mpr (Or.inl ?_)
    rw [union, fromRel_adj]
    exact ⟨fun e => hab.ne (Sum.inl_injective e), Or.inl (Or.inl ⟨a, b, hab, he, rfl, rfl⟩)⟩
  · intro a b hab he
    refine (sup_adj _ _ _ _).mpr (Or.inl ?_)
    rw [union, fromRel_adj]
    exact ⟨fun e => hab.ne (emb₂_injective x₁ x₂ e),
      Or.inl (Or.inr ⟨a, b, hab, he, rfl, rfl⟩)⟩
  · refine (sup_adj _ _ _ _).mpr (Or.inr ?_)
    rw [edge_adj]
    refine ⟨Or.inl ⟨rfl, rfl⟩, ?_⟩
    simp [emb₂, hxy]

/-- The join of graphs on `n₁` and `n₂` vertices has `n₁ + n₂ - 1` vertices. -/
theorem card_vtx [Fintype V₁] [Fintype V₂] (x₂ : V₂) :
    Fintype.card (V₁ ⊕ {v : V₂ // v ≠ x₂}) = Fintype.card V₁ + Fintype.card V₂ - 1 := by
  have h1 : 1 ≤ Fintype.card V₂ := Fintype.card_pos_iff.mpr ⟨x₂⟩
  rw [Fintype.card_sum, Fintype.card_subtype_compl, Fintype.card_subtype_eq]
  omega

/-- The triangle is not 2-colourable. -/
lemma top_three : ¬ (⊤ : SimpleGraph (Fin 3)).Colorable 2 := by
  intro h
  have := h.card_le_of_pairwise_adj id (fun _ _ h => h)
  simp at this

/-- Example: the Hajós join of two triangles is not 2-colourable. -/
theorem triangles :
    ¬ (join (⊤ : SimpleGraph (Fin 3)) (⊤ : SimpleGraph (Fin 3)) 0 1 0 1).Colorable 2 :=
  hajos (by decide) top_three top_three

/-- Control: the same graph without the added edge `y₁y₂` is 2-colourable, so that edge is
needed. -/
theorem control :
    (union (⊤ : SimpleGraph (Fin 3)) (⊤ : SimpleGraph (Fin 3)) 0 1 0 1).Colorable 2 := by
  refine ⟨Coloring.mk (Sum.elim (fun u => if u = 2 then 1 else 0)
    (fun v => if v.1 = 2 then 1 else 0)) fun {a b} hab => ?_⟩
  rw [union, fromRel_adj] at hab
  have k1 : ∀ u v : Fin 3, u ≠ v → s(u, v) ≠ s(0, 1) →
      (if u = 2 then (1 : Fin 2) else 0) ≠ if v = 2 then 1 else 0 := by decide
  have k2 : ∀ u v : Fin 3, u ≠ v → s(u, v) ≠ s(0, 1) →
      Sum.elim (fun u : Fin 3 => if u = 2 then (1 : Fin 2) else 0)
        (fun v : {v : Fin 3 // v ≠ 0} => if v.1 = 2 then 1 else 0) (emb₂ 0 0 u) ≠
      Sum.elim (fun u : Fin 3 => if u = 2 then (1 : Fin 2) else 0)
        (fun v : {v : Fin 3 // v ≠ 0} => if v.1 = 2 then 1 else 0) (emb₂ 0 0 v) := by
    unfold emb₂; decide
  obtain ⟨-, h | h⟩ := hab
  · rcases h with ⟨u, v, huv, he, rfl, rfl⟩ | ⟨u, v, huv, he, rfl, rfl⟩
    · exact k1 u v huv he
    · exact k2 u v huv he
  · rcases h with ⟨u, v, huv, he, rfl, rfl⟩ | ⟨u, v, huv, he, rfl, rfl⟩
    · exact (k1 u v huv he).symm
    · exact (k2 u v huv he).symm

end GraphClassics.Hajos
