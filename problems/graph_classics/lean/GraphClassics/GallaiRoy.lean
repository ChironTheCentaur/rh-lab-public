import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.Chain

/-!
# The Gallai–Hasse–Roy–Vitaver theorem

If every edge of a finite graph `G` is oriented (by a relation `R` with `R x y ∨ R y x` for
adjacent `x`, `y`) and every directed path (a duplicate-free list with `R` between consecutive
entries) has at most `k` vertices, then `G` is `k`-colourable:
`SimpleGraph.colorable_of_forall_isChain_length_le`. Equivalently, every orientation of `G` has a
directed path on at least `χ(G)` vertices.

## Proof

Take a maximal acyclic set `A` of arcs of `R`, and colour `v` by the number of vertices of a
longest `A`-path ending at `v` (`height`, defined by well-founded recursion). An arc `u → v` in
`A` gives `height u < height v`. An arc `u → v` of `R` outside `A` closes a cycle with `A` (by
maximality), so `A` has a path from `v` to `u` and `height v < height u`. Either way adjacent
vertices get different colours, and an `A`-path is an `R`-path, so heights are at most `k`.
-/

namespace GraphClassics.GallaiRoy

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The arcs of a set of ordered pairs, as a relation. -/
abbrev Arc (A : Finset (V × V)) (x y : V) : Prop := (x, y) ∈ A

/-- `A` has no directed cycle. -/
def Acyc (A : Finset (V × V)) : Prop := ∀ x, ¬ Relation.TransGen (Arc A) x x

omit [Fintype V] in
/-- A path using the new arc `u → v` passes through `u` and then `v`. -/
lemma transGen_insert {A : Finset (V × V)} {u v a b : V}
    (h : Relation.TransGen (Arc (insert (u, v) A)) a b) :
    Relation.TransGen (Arc A) a b ∨
      (Relation.ReflTransGen (Arc A) a u ∧ Relation.ReflTransGen (Arc A) v b) := by
  induction h with
  | single hab =>
    rcases mem_insert.mp hab with h | h
    · simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact Or.inr ⟨Relation.ReflTransGen.refl, Relation.ReflTransGen.refl⟩
    · exact Or.inl (Relation.TransGen.single h)
  | tail _ hbc ih =>
    rcases mem_insert.mp hbc with h | h
    · simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      rcases ih with ih | ⟨h1, -⟩
      · exact Or.inr ⟨ih.to_reflTransGen, Relation.ReflTransGen.refl⟩
      · exact Or.inr ⟨h1, Relation.ReflTransGen.refl⟩
    · rcases ih with ih | ⟨h1, h2⟩
      · exact Or.inl (ih.tail h)
      · exact Or.inr ⟨h1, h2.tail h⟩

omit [DecidableEq V] in
lemma wf (A : Finset (V × V)) (hA : Acyc A) : WellFounded (Relation.TransGen (Arc A)) := by
  have : IsTrans V (Relation.TransGen (Arc A)) := ⟨fun _ _ _ => Relation.TransGen.trans⟩
  have : Std.Irrefl (Relation.TransGen (Arc A)) := ⟨hA⟩
  exact Finite.wellFounded_of_trans_of_irrefl _

/-- The number of vertices of a longest `A`-path ending at `v`. -/
noncomputable def height (A : Finset (V × V)) (hA : Acyc A) : V → ℕ :=
  (wf A hA).fix fun v rec =>
    1 + (univ.filter (fun u => Arc A u v)).attach.sup
      fun u => rec u.1 (Relation.TransGen.single (mem_filter.mp u.2).2)

lemma height_eq (A : Finset (V × V)) (hA : Acyc A) (v : V) :
    height A hA v = 1 + (univ.filter (fun u => Arc A u v)).sup (height A hA) := by
  rw [height, WellFounded.fix_eq]
  congr 1
  exact Finset.sup_attach _ _

variable {A : Finset (V × V)} {hA : Acyc A}

lemma height_lt {u v : V} (h : Arc A u v) : height A hA u < height A hA v := by
  rw [height_eq A hA v]
  have := le_sup (f := height A hA)
    (mem_filter.mpr ⟨mem_univ u, h⟩ : u ∈ univ.filter (fun u => Arc A u v))
  omega

lemma height_lt_of_transGen {u v : V} (h : Relation.TransGen (Arc A) u v) :
    height A hA u < height A hA v := by
  induction h with
  | single h => exact height_lt h
  | tail _ h ih => exact ih.trans (height_lt h)

lemma one_le_height (v : V) : 1 ≤ height A hA v := by
  rw [height_eq A hA v]
  omega

/-- A duplicate-free `A`-path ending at `v` with `height v` vertices. -/
lemma exists_list (v : V) :
    ∃ l : List V, l.Nodup ∧ l.IsChain (Arc A) ∧ height A hA v ≤ l.length ∧
      l.getLast? = some v ∧ ∀ x ∈ l, Relation.ReflTransGen (Arc A) x v := by
  induction v using (wf A hA).induction with
  | _ v ih =>
  by_cases hne : (univ.filter fun u => Arc A u v).Nonempty
  · obtain ⟨u, hu, hmax⟩ := exists_max_image _ (height A hA) hne
    have huv : Arc A u v := (mem_filter.mp hu).2
    obtain ⟨l, hnd, hch, hlen, hlast, hall⟩ := ih u (Relation.TransGen.single huv)
    have hsup : (univ.filter fun u => Arc A u v).sup (height A hA) = height A hA u :=
      le_antisymm (Finset.sup_le hmax) (le_sup hu)
    have hvl : v ∉ l := fun hv => hA v (Relation.TransGen.tail' (hall v hv) huv)
    refine ⟨l ++ [v], ?_, ?_, ?_, ?_, ?_⟩
    · exact List.nodup_append.mpr ⟨hnd, List.nodup_singleton v,
        fun a ha b hb hab => hvl (by rw [List.mem_singleton] at hb; rw [hab, hb] at ha; exact ha)⟩
    · refine List.isChain_append.mpr ⟨hch, List.isChain_singleton v, ?_⟩
      intro x hx y hy
      rw [hlast, Option.mem_some_iff] at hx
      simp only [List.head?_cons, Option.mem_some_iff] at hy
      rw [← hx, ← hy]
      exact huv
    · rw [height_eq A hA v, hsup, List.length_append, List.length_singleton]
      omega
    · simp
    · intro x hx
      rcases List.mem_append.mp hx with hx | hx
      · exact (hall x hx).tail huv
      · rw [List.mem_singleton.mp hx]
  · refine ⟨[v], List.nodup_singleton v, List.isChain_singleton v, ?_, rfl, ?_⟩
    · rw [height_eq A hA v, not_nonempty_iff_eq_empty.mp hne, sup_empty]
      simp
    · intro x hx
      rw [List.mem_singleton.mp hx]

end GraphClassics.GallaiRoy

open GraphClassics.GallaiRoy Finset in
/-- **Gallai–Hasse–Roy–Vitaver theorem**: if `R` orients every edge of a finite graph `G` and every
directed path (a duplicate-free list with `R` between consecutive entries) has at most `k`
vertices, then `G` is `k`-colourable. -/
theorem SimpleGraph.colorable_of_forall_isChain_length_le {V : Type*} [Fintype V]
    (G : SimpleGraph V) (R : V → V → Prop) (hR : ∀ x y, G.Adj x y → R x y ∨ R y x) (k : ℕ)
    (hk : ∀ l : List V, l.Nodup → l.IsChain R → l.length ≤ k) : G.Colorable k := by
  classical
  set S := (univ : Finset (V × V)).filter (fun p => R p.1 p.2)
  set C := S.powerset.filter Acyc
  have hC : C.Nonempty := by
    refine ⟨∅, mem_filter.mpr ⟨empty_mem_powerset _, fun x h => ?_⟩⟩
    cases h with
    | single h => simp at h
    | tail _ h => simp at h
  obtain ⟨A, hAmax⟩ := C.exists_maximal hC
  have hAS : A ⊆ S := mem_powerset.mp (mem_filter.mp hAmax.1).1
  have hA : Acyc A := (mem_filter.mp hAmax.1).2
  -- an arc of `R` raises the height
  have key : ∀ u v, u ≠ v → R u v → height A hA u ≠ height A hA v := by
    intro u v huv hR
    by_cases hin : (u, v) ∈ A
    · exact (height_lt hin).ne
    · have hnot : ¬ Acyc (insert (u, v) A) := by
        intro hacyc
        have hmem : insert (u, v) A ∈ C := mem_filter.mpr
          ⟨mem_powerset.mpr (insert_subset (mem_filter.mpr ⟨mem_univ _, hR⟩) hAS), hacyc⟩
        exact hin (hAmax.2 hmem (subset_insert _ _) (mem_insert_self _ _))
      simp only [Acyc, not_forall, not_not] at hnot
      obtain ⟨x, hx⟩ := hnot
      rcases transGen_insert hx with h | ⟨h1, h2⟩
      · exact absurd h (hA x)
      · rcases Relation.reflTransGen_iff_eq_or_transGen.mp (h2.trans h1) with h | h
        · exact absurd h huv
        · exact (height_lt_of_transGen h).ne'
  -- heights are at most `k`
  have hle : ∀ v, height A hA v ≤ k := fun v => by
    obtain ⟨l, hnd, hch, hlen, -, -⟩ := exists_list (hA := hA) v
    refine hlen.trans (hk l hnd (hch.imp fun x y hxy => ?_))
    exact (mem_filter.mp (hAS hxy)).2
  refine ⟨Coloring.mk (fun v => ⟨height A hA v - 1, ?_⟩) fun {u v} huv heq => ?_⟩
  · have := one_le_height (hA := hA) v
    have := hle v
    omega
  · have h1 := one_le_height (hA := hA) u
    have h2 := one_le_height (hA := hA) v
    have heq' := congrArg Fin.val heq
    simp only at heq'
    rcases hR u v huv with h | h
    · have := key u v huv.ne h
      omega
    · have := key v u huv.ne.symm h
      omega

/-- **Gallai–Hasse–Roy–Vitaver theorem**, chromatic number form. -/
theorem SimpleGraph.chromaticNumber_le_of_forall_isChain_length_le {V : Type*} [Fintype V]
    (G : SimpleGraph V) (R : V → V → Prop) (hR : ∀ x y, G.Adj x y → R x y ∨ R y x) (k : ℕ)
    (hk : ∀ l : List V, l.Nodup → l.IsChain R → l.length ≤ k) : G.chromaticNumber ≤ k :=
  (G.colorable_of_forall_isChain_length_le R hR k hk).chromaticNumber_le
