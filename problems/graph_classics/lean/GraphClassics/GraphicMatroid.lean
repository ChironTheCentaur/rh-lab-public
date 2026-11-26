import Mathlib.Combinatorics.Matroid.IndepAxioms
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Trails
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.FiniteDimensional.Defs

/-!
# The graphic (cycle) matroid

For a finite simple graph `G`, the edge sets that contain no cycle are the independent sets of a
matroid on `G.edgeSet` (Whitney 1935):

* `GraphClassics.GraphicMatroid.graphicMatroid G : Matroid (Sym2 V)`, with ground set `G.edgeSet`;
* `GraphClassics.GraphicMatroid.indep_iff`: a set `S` is independent iff `S ⊆ G.edgeSet` and the
  graph `fromEdgeSet S` is acyclic;
* `GraphClassics.GraphicMatroid.ncard_eq_of_maximal_isAcyclic`: any two maximal acyclic sets of
  edges of `G` (spanning forests) have the same number of edges.

## Proof

Send an edge `uv` to its incidence vector `e_u + e_v` over `ZMod 2`. Linearly independent families
satisfy the augmentation axiom (if every vector of `J` lay in the span of `I`, then
`|J| = dim span J ≤ dim span I = |I|`), so the edge sets with independent incidence vectors form a
matroid. It remains to show that these are exactly the acyclic edge sets. The edges of a cycle meet
every vertex an even number of times, so their incidence vectors sum to zero. Conversely, a nonempty
acyclic edge set has a leaf `u` (an endpoint of a longest path), so its one edge at `u` has a
nonzero `u`-coordinate while every other edge has a zero one, and induction on the number of edges
finishes the proof.
-/

open Finset SimpleGraph Module Submodule

namespace GraphClassics.GraphicMatroid

section Linear

variable {ι K W : Type*} [Field K] [AddCommGroup W] [Module K W] [FiniteDimensional K W]

/-- **Augmentation for linear independence**: if `I` and `J` are independent and `|I| < |J|`, some
element of `J \ I` can be added to `I`. -/
lemma exists_insert_of_ncard_lt {f : ι → W} {I J : Set ι} (hI : LinearIndepOn K f I)
    (hJ : LinearIndepOn K f J) (hlt : I.ncard < J.ncard) :
    ∃ e ∈ J, e ∉ I ∧ LinearIndepOn K f (insert e I) := by
  by_contra h
  push Not at h
  have hsub : f '' J ⊆ span K (f '' I) := by
    rintro _ ⟨e, he, rfl⟩
    by_cases heI : e ∈ I
    · exact subset_span ⟨e, heI, rfl⟩
    · by_contra hn
      exact h e he heI ((linearIndepOn_insert heI).2 ⟨hI, hn⟩)
  have h1 : finrank K (span K (f '' J)) ≤ finrank K (span K (f '' I)) :=
    Submodule.finrank_mono (span_le.2 hsub)
  rw [finrank_span_set_eq_ncard hJ.id_image, finrank_span_set_eq_ncard hI.id_image,
    hJ.injOn.ncard_image, hI.injOn.ncard_image] at h1
  omega

end Linear

variable {V : Type*} [DecidableEq V]

/-- The incidence vector of an edge over `ZMod 2`. -/
def inc (e : Sym2 V) : V → ZMod 2 := fun v => if v ∈ e then 1 else 0

/-- A finite acyclic graph with an edge has a leaf: a vertex `u` with exactly one neighbour. -/
lemma exists_leaf {H : SimpleGraph V} [Finite H.edgeSet] (hH : H.IsAcyclic) {a b : V}
    (hab : H.Adj a b) : ∃ u x, H.Adj u x ∧ ∀ w, H.Adj u w → w = x := by
  have : Nonempty V := ⟨a⟩
  obtain ⟨u, v, p, hp, hmax⟩ := Walk.exists_isPath_forall_isPath_length_le_length H
  have hnil : ¬ p.Nil := by
    intro h
    have := hmax a b (Path.singleton hab) (Path.singleton hab).2
    rw [Walk.length_eq_zero_iff.2 h] at this
    simp at this
  refine ⟨u, p.snd, p.adj_snd hnil, fun w hw => ?_⟩
  apply hH.eq_snd_of_adj_start hp hw
  by_contra hns
  have := hmax w v (Walk.cons hw.symm p) (hp.cons hns)
  simp at this

lemma sum_map_ite (l : List (Sym2 V)) (w : V) :
    (l.map fun e => if w ∈ e then (1 : ZMod 2) else 0).sum = (l.countP fun e => w ∈ e : ℕ) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.map_cons, List.sum_cons, ih, List.countP_cons]
    by_cases h : w ∈ a <;> simp [h, add_comm]

/-- The incidence vectors of the edges of a cycle are linearly dependent. -/
lemma acyclic_of_indep {S : Set (Sym2 V)} (hS : LinearIndepOn (ZMod 2) inc S) :
    (fromEdgeSet S).IsAcyclic := by
  intro v c hc
  have hT : (c.edges.toFinset : Set (Sym2 V)) ⊆ S := by
    intro e he
    have := c.edges_subset_edgeSet (List.mem_toFinset.1 he)
    rw [edgeSet_fromEdgeSet] at this
    exact this.1
  have hlin := linearIndepOn_finset_iff.1 (hS.mono hT) (fun _ => 1) (by
    funext w
    simp only [one_smul, Finset.sum_apply, inc, Pi.zero_apply]
    rw [List.sum_toFinset _ hc.edges_nodup, sum_map_ite, ZMod.natCast_eq_zero_iff_even,
      hc.isTrail.even_countP_edges_iff]
    exact fun h => absurd rfl h)
  have hne : c.edges ≠ [] := by
    intro h
    exact hc.not_nil (Walk.edges_eq_nil.1 h)
  obtain ⟨e, he⟩ := List.exists_mem_of_ne_nil _ hne
  exact absurd (hlin e (List.mem_toFinset.2 he)) (by decide)

variable [Fintype V]

/-- The incidence vectors of the edges of an acyclic edge set are linearly independent. -/
lemma indep_of_acyclic (S : Finset (Sym2 V)) (hd : ∀ e ∈ S, ¬ e.IsDiag)
    (hac : (fromEdgeSet (S : Set (Sym2 V))).IsAcyclic) :
    LinearIndepOn (ZMod 2) inc (S : Set (Sym2 V)) := by
  induction S using Finset.strongInduction with
  | H S ih =>
  rcases S.eq_empty_or_nonempty with rfl | ⟨e, he⟩
  · simp [linearIndepOn_empty]
  induction e using Sym2.ind with
  | _ a b =>
  have hab : (fromEdgeSet (S : Set (Sym2 V))).Adj a b :=
    (fromEdgeSet_adj _).2 ⟨he, fun h => hd _ he (Sym2.mk_isDiag_iff.2 h)⟩
  obtain ⟨u, x, hux, huniq⟩ := exists_leaf hac hab
  have hf : s(u, x) ∈ S := ((fromEdgeSet_adj _).1 hux).1
  have hind := ih (S.erase s(u, x)) (erase_ssubset hf) (fun e he => hd e (mem_of_mem_erase he))
    (hac.anti (fromEdgeSet_mono (coe_subset.2 (erase_subset _ _))))
  have hins : (S : Set (Sym2 V)) = insert s(u, x) ((S.erase s(u, x) : Finset _) : Set _) := by
    rw [coe_erase, Set.insert_sdiff_singleton, Set.insert_eq_of_mem (mem_coe.2 hf)]
  rw [hins]
  refine (linearIndepOn_insert (by simp)).2 ⟨hind, fun hmem => ?_⟩
  have hle : span (ZMod 2) (inc '' ((S.erase s(u, x) : Finset _) : Set (Sym2 V))) ≤
      LinearMap.ker (LinearMap.proj u : (V → ZMod 2) →ₗ[ZMod 2] ZMod 2) := by
    rw [span_le]
    rintro _ ⟨g, hg, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.proj_apply]
    simp only [inc]
    split_ifs with hug
    swap
    · rfl
    exfalso
    obtain ⟨y, rfl⟩ := Sym2.mem_iff_exists.1 hug
    have hg' := mem_erase.1 hg
    have hy : (fromEdgeSet (S : Set (Sym2 V))).Adj u y :=
      (fromEdgeSet_adj _).2 ⟨hg'.2, fun h => hd _ hg'.2 (Sym2.mk_isDiag_iff.2 h)⟩
    exact hg'.1 (by rw [huniq y hy])
  have := hle hmem
  rw [LinearMap.mem_ker, LinearMap.proj_apply] at this
  simp [inc] at this

/-- **The graphic matroid** of a finite simple graph: ground set `G.edgeSet`, independent sets the
edge sets whose incidence vectors over `ZMod 2` are linearly independent (by `indep_iff`, the
acyclic ones). -/
def graphicMatroid (G : SimpleGraph V) : Matroid (Sym2 V) :=
  (IndepMatroid.ofFinite (E := G.edgeSet) (Set.toFinite _)
    (fun S => S ⊆ G.edgeSet ∧ LinearIndepOn (ZMod 2) inc S)
    ⟨Set.empty_subset _, linearIndepOn_empty _ _⟩
    (fun _ _ hJ hIJ => ⟨hIJ.trans hJ.1, hJ.2.mono hIJ⟩)
    (fun _ J hI hJ hlt => by
      obtain ⟨e, he, heI, h⟩ := exists_insert_of_ncard_lt hI.2 hJ.2 hlt
      exact ⟨e, he, heI, Set.insert_subset (hJ.1 he) hI.1, h⟩)
    (fun _ h => h.1)).matroid

@[simp] lemma graphicMatroid_E (G : SimpleGraph V) : (graphicMatroid G).E = G.edgeSet := rfl

/-- **Whitney (1935)**: the independent sets of the graphic matroid are the acyclic edge sets. -/
theorem indep_iff (G : SimpleGraph V) (S : Set (Sym2 V)) :
    (graphicMatroid G).Indep S ↔ S ⊆ G.edgeSet ∧ (fromEdgeSet S).IsAcyclic := by
  rw [graphicMatroid, IndepMatroid.matroid_indep_iff]
  refine and_congr_right fun hS => ⟨acyclic_of_indep, fun h => ?_⟩
  have hd : ∀ e ∈ S.toFinite.toFinset, ¬ e.IsDiag := fun e he =>
    G.not_isDiag_of_mem_edgeSet (hS ((Set.Finite.mem_toFinset _).1 he))
  have := indep_of_acyclic S.toFinite.toFinset hd (by simpa using h)
  simpa using this

/-- **All spanning forests have the same size**: any two maximal acyclic sets of edges of a finite
graph have the same number of edges. -/
theorem ncard_eq_of_maximal_isAcyclic (G : SimpleGraph V) {F₁ F₂ : Set (Sym2 V)}
    (h₁ : Maximal (fun S => S ⊆ G.edgeSet ∧ (fromEdgeSet S).IsAcyclic) F₁)
    (h₂ : Maximal (fun S => S ⊆ G.edgeSet ∧ (fromEdgeSet S).IsAcyclic) F₂) :
    F₁.ncard = F₂.ncard := by
  have hP : (fun S => S ⊆ G.edgeSet ∧ (fromEdgeSet S).IsAcyclic) = (graphicMatroid G).Indep :=
    funext fun S => propext (indep_iff G S).symm
  rw [hP] at h₁ h₂
  exact (Matroid.isBase_iff_maximal_indep.2 h₁).ncard_eq_ncard_of_isBase
    (Matroid.isBase_iff_maximal_indep.2 h₂)

end GraphClassics.GraphicMatroid
