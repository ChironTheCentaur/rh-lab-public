import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.Combinatorics.SimpleGraph.Clique

/-!
# Mycielski's construction: triangle-free graphs of large chromatic number

For every `k` there is a finite triangle-free graph that is not `k`-colourable (Mycielski 1955;
earlier Tutte and Zykov): `exists_cliqueFree_three_not_colorable`.

The Mycielskian `myc G` of `G` has vertices `u i` (a copy of `G`), `w i` (shadows) and one apex `z`;
`u i ~ u j` and `u i ~ w j` when `i ~ j` in `G`, and every `w i ~ z`.

* `cliqueFree_three_myc`: if `G` is triangle-free, so is `myc G`.
* `colorable_of_colorable_myc`: if `myc G` is `(k + 1)`-colourable then `G` is `k`-colourable.

## Proof

A triangle of `myc G` cannot use `z` (its neighbours are shadows, which are pairwise
non-adjacent) or two shadows, so it is `u i, u j, u k` or `u i, u j, w k`, both of which give the
triangle `i, j, k` in `G`. Given a colouring of `myc G` with `z` coloured `a`, recolour each `u i`
coloured `a` with the colour of `w i`; this is a proper colouring of `G` avoiding `a`.
-/

namespace GraphClassics.Mycielski

open SimpleGraph

variable {V : Type*}

/-- Adjacency of the Mycielskian; `none` is the apex, `inl i` is `u i`, `inr i` is `w i`. -/
def mycAdj (G : SimpleGraph V) : Option (V ⊕ V) → Option (V ⊕ V) → Prop
  | some (.inl i), some (.inl j) => G.Adj i j
  | some (.inl i), some (.inr j) => G.Adj i j
  | some (.inr i), some (.inl j) => G.Adj i j
  | some (.inr _), none => True
  | none, some (.inr _) => True
  | _, _ => False

/-- The Mycielskian of `G`. -/
def myc (G : SimpleGraph V) : SimpleGraph (Option (V ⊕ V)) where
  Adj := mycAdj G
  symm := ⟨by
    rintro (_ | (i | i)) (_ | (j | j)) h <;> simp only [mycAdj] at h ⊢ <;> exact h.symm⟩
  loopless := ⟨by rintro (_ | (i | i)) h <;> simp only [mycAdj] at h; exact G.loopless.irrefl i h⟩

lemma cliqueFree_three_myc [DecidableEq V] {G : SimpleGraph V} (hG : G.CliqueFree 3) :
    (myc G).CliqueFree 3 := by
  have tri : ∀ i j k, G.Adj i j → G.Adj i k → G.Adj j k → False := fun i j k h1 h2 h3 =>
    hG {i, j, k} (is3Clique_triple_iff.2 ⟨h1, h2, h3⟩)
  intro t ht
  obtain ⟨a, b, c, hab, hac, hbc, -⟩ := is3Clique_iff.1 ht
  change mycAdj G a b at hab
  change mycAdj G a c at hac
  change mycAdj G b c at hbc
  rcases a with _ | (i | i) <;> rcases b with _ | (j | j) <;> rcases c with _ | (k | k) <;>
    simp only [mycAdj] at hab hac hbc <;>
    first
      | exact hab
      | exact hac
      | exact hbc
      | exact tri _ _ _ hab hac hbc

lemma colorable_of_colorable_myc {G : SimpleGraph V} {k : ℕ} (h : (myc G).Colorable (k + 1)) :
    G.Colorable k := by
  classical
  obtain ⟨C⟩ := h
  let a := C none
  have hw : ∀ i, C (some (.inr i)) ≠ a := fun i =>
    C.valid (show (myc G).Adj (some (.inr i)) none from trivial)
  let c : V → {b : Fin (k + 1) // b ≠ a} := fun i =>
    if hi : C (some (.inl i)) = a then ⟨C (some (.inr i)), hw i⟩ else ⟨C (some (.inl i)), hi⟩
  have hc : ∀ {i j}, G.Adj i j → c i ≠ c j := by
    intro i j hij hcij
    have hv : ∀ {x y : Option (V ⊕ V)}, mycAdj G x y → C x ≠ C y := fun {x y} hxy =>
      C.valid (show (myc G).Adj x y from hxy)
    simp only [c] at hcij
    by_cases hi : C (some (.inl i)) = a <;> by_cases hj : C (some (.inl j)) = a <;>
      simp only [hi, hj, ↓reduceDIte, Subtype.mk.injEq] at hcij
    · exact hv (x := some (.inl i)) (y := some (.inl j)) hij (hi.trans hj.symm)
    · exact hv (x := some (.inr i)) (y := some (.inl j)) hij hcij
    · exact hv (x := some (.inl i)) (y := some (.inr j)) hij hcij
    · exact hv (x := some (.inl i)) (y := some (.inl j)) hij hcij
  have := (Coloring.mk c hc).colorable
  have hcard : Fintype.card {b : Fin (k + 1) // b ≠ a} = k := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
    rfl
  rwa [hcard] at this

end GraphClassics.Mycielski

open GraphClassics.Mycielski in
/-- **Mycielski**: for every `k` there is a finite triangle-free graph that is not `k`-colourable. -/
theorem exists_cliqueFree_three_not_colorable (k : ℕ) :
    ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V), G.CliqueFree 3 ∧ ¬ G.Colorable k := by
  induction k with
  | zero =>
    refine ⟨Unit, inferInstance, ⊥, ⟨SimpleGraph.cliqueFree_bot (by omega), fun ⟨C⟩ => ?_⟩⟩
    exact (C ()).elim0
  | succ k ih =>
    obtain ⟨V, hV, G, hG, hk⟩ := ih
    classical
    exact ⟨Option (V ⊕ V), inferInstance, myc G, cliqueFree_three_myc hG,
      fun h => hk (colorable_of_colorable_myc h)⟩
