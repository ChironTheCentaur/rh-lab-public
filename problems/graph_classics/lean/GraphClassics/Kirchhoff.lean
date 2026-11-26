import GraphClassics.CauchyBinet
import GraphClassics.Cayley

/-!
# Kirchhoff's matrix-tree theorem

For a finite simple graph `G` and any vertex `ρ`, deleting the row and column of `ρ` from the
Laplacian `L = D - A` (degrees on the diagonal, `-1` for each adjacent pair) leaves a matrix whose
determinant is the number of spanning trees of `G` (Kirchhoff 1847):
`SimpleGraph.det_lapMatrix_submatrix_eq_card_isTree`. The Laplacian is written out in the
statement; it is Mathlib's `SimpleGraph.lapMatrix` (`degMatrix - adjMatrix`), which this file does
not import.

## Proof

Orient each edge and let `N` be the signed vertex-edge incidence matrix, so that `L = N Nᵀ`.
Deleting the row of `ρ`, the Cauchy–Binet formula (`CauchyBinet.lean`) gives
`det L' = ∑_S det (N'_S) ^ 2` over the sets `S` of `n - 1` edges. If `S` is not a spanning tree, it
is not connected, and the rows of the vertices in a component missing `ρ` sum to zero, so
`det N'_S = 0`. If `S` is a spanning tree, matching each vertex `v ≠ ρ` with the edge to its parent
(`Cayley.lean`) and ordering the vertices by their distance from `ρ` makes `N'_S` triangular with
`±1` on the diagonal.
-/

set_option linter.unusedSectionVars false

open Finset Matrix SimpleGraph

namespace GraphClassics.Kirchhoff

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The signed incidence of a vertex and an edge: `1` at the first end of `e.out`, `-1` at the
second, `0` elsewhere. -/
noncomputable def inc (v : V) (e : Sym2 V) : ℤ :=
  if v = (Quot.out e).1 then 1 else if v = (Quot.out e).2 then -1 else 0

lemma out_cases {a b : V} : ((Quot.out s(a, b)).1 = a ∧ (Quot.out s(a, b)).2 = b) ∨
    ((Quot.out s(a, b)).1 = b ∧ (Quot.out s(a, b)).2 = a) := by
  have := Sym2.mk_fst_out_snd_out s(a, b)
  rw [Sym2.eq_iff] at this
  tauto

lemma inc_of_notMem {v : V} {e : Sym2 V} (h : v ∉ e) : inc v e = 0 := by
  unfold inc
  have h1 : v ≠ (Quot.out e).1 := fun h' => h (by rw [h']; exact Sym2.out_fst_mem e)
  have h2 : v ≠ (Quot.out e).2 := fun h' => h (by rw [h']; exact Sym2.out_snd_mem e)
  rw [ite_eq_right h1, ite_eq_right h2]

lemma inc_left {a b : V} (hab : a ≠ b) : inc a s(a, b) * inc b s(a, b) = -1 ∧
    inc a s(a, b) + inc b s(a, b) = 0 ∧ inc a s(a, b) ^ 2 = 1 := by
  unfold inc
  rcases out_cases (a := a) (b := b) with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
    simp [h1, h2, hab, Ne.symm hab]

lemma inc_sq {v : V} {e : Sym2 V} (hv : v ∈ e) (he : ¬e.IsDiag) : inc v e ^ 2 = 1 := by
  obtain ⟨w, rfl⟩ := Sym2.mem_iff_exists.1 hv
  exact (inc_left fun h => he (by simp [h])).2.2

/-- The Laplacian: degrees on the diagonal and `-1` for each adjacent pair. -/
def lap (G : SimpleGraph V) [DecidableRel G.Adj] : Matrix V V ℤ :=
  Matrix.of fun v w => if v = w then (G.degree v : ℤ) else if G.Adj v w then -1 else 0

/-- `L = N Nᵀ` for the signed incidence matrix `N`. -/
lemma lap_eq (G : SimpleGraph V) [DecidableRel G.Adj] (v w : V) :
    lap G v w = ∑ e ∈ G.edgeFinset, inc v e * inc w e := by
  unfold lap
  rw [Matrix.of_apply]
  by_cases hvw : v = w
  · subst hvw
    rw [ite_eq_left rfl, ← card_incidenceFinset_eq_degree]
    have : ∀ e ∈ G.edgeFinset, inc v e * inc v e = if v ∈ e then 1 else 0 := by
      intro e he
      split_ifs with hv
      · rw [← sq]
        exact inc_sq hv (G.not_isDiag_of_mem_edgeSet (mem_edgeFinset.1 he))
      · rw [inc_of_notMem hv, mul_zero]
    rw [sum_congr rfl this, ← sum_filter, sum_const, nsmul_eq_mul, mul_one]
    congr 2
    ext e
    simp [mem_incidenceFinset, incidenceSet]
  · rw [ite_eq_right hvw]
    by_cases hadj : G.Adj v w
    · rw [ite_eq_left hadj, sum_eq_single_of_mem s(v, w) (mem_edgeFinset.2 hadj)]
      · exact (inc_left hvw).1.symm
      · intro e _ hne
        by_cases hv : v ∈ e
        · by_cases hw : w ∈ e
          · exact absurd ((Sym2.mem_and_mem_iff hvw).1 ⟨hv, hw⟩) hne
          · rw [inc_of_notMem hw, mul_zero]
        · rw [inc_of_notMem hv, zero_mul]
    · rw [ite_eq_right hadj]
      refine (sum_eq_zero fun e he => ?_).symm
      by_cases hv : v ∈ e
      · by_cases hw : w ∈ e
        · rw [(Sym2.mem_and_mem_iff hvw).1 ⟨hv, hw⟩, mem_edgeFinset] at he
          exact absurd he hadj
        · rw [inc_of_notMem hw, mul_zero]
      · rw [inc_of_notMem hv, zero_mul]

/-- A determinant that is triangular for an injective key: the product of the diagonal. -/
lemma det_of_key {W : Type*} [Fintype W] [DecidableEq W] (Q : Matrix W W ℤ) (key : W → ℕ)
    (hkey : Function.Injective key) (h : ∀ v w, key w < key v → Q v w = 0) :
    Q.det = ∏ w, Q w w := by
  rw [det_apply', sum_eq_single 1]
  · simp
  · intro σ _ hσ
    obtain ⟨i, hi⟩ : ∃ i, key i < key (σ i) := by
      by_contra! hall
      have hF : (univ.filter fun i => σ i ≠ i).Nonempty := by
        by_contra hF
        apply hσ
        ext i
        by_contra hi
        exact hF ⟨i, by simpa using hi⟩
      obtain ⟨j, hj, hmin⟩ := exists_min_image _ key hF
      simp only [mem_filter, mem_univ, true_and] at hj
      have hlt : key (σ j) < key j :=
        lt_of_le_of_ne (hall j) fun h => hj (hkey h)
      have hfix : σ (σ j) = σ j := by
        by_contra hne
        have := hmin (σ j) (by simpa using hne)
        omega
      exact hj (σ.injective hfix)
    exact mul_eq_zero_of_right _ (prod_eq_zero (mem_univ i) (h _ _ hi))
  · simp

/-- Rows over a nonempty set summing to zero make the determinant vanish. -/
lemma det_eq_zero_of_sum_rows {W : Type*} [Fintype W] [DecidableEq W] (M : Matrix W W ℤ)
    (C : Finset W) {i₀ : W} (hi₀ : i₀ ∈ C) (hsum : ∀ k, ∑ i ∈ C, M i k = 0) : M.det = 0 := by
  have h := det_updateRow_sum M i₀ fun k => if k ∈ C then 1 else 0
  have hrow : (∑ k, (if k ∈ C then (1 : ℤ) else 0) • M k) = 0 := by
    funext k
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ite_mul, one_mul, zero_mul,
      sum_ite_mem, univ_inter, Pi.zero_apply]
    exact hsum k
  rw [hrow, ite_eq_left hi₀, one_smul] at h
  rw [← h]
  exact det_eq_zero_of_row_eq_zero i₀ fun j => by simp

/-- Reindexing rows and columns by two bijections keeps the square of the determinant. -/
lemma sq_det_submatrix {W X : Type*} [Fintype W] [DecidableEq W] [Fintype X] [DecidableEq X]
    (M : Matrix X X ℤ) (σ τ : W ≃ X) : (M.submatrix σ τ).det ^ 2 = M.det ^ 2 := by
  have : M.submatrix σ τ = (M.submatrix id (σ.symm.trans τ)).submatrix σ σ := by
    ext v w
    simp
  rw [this, det_submatrix_equiv_self, det_permute', mul_pow]
  have : ((Equiv.Perm.sign (σ.symm.trans τ) : ℤˣ) : ℤ) ^ 2 = 1 := by
    rw [← Units.val_pow_eq_pow_val, Int.units_sq, Units.val_one]
  simp only [Int.cast_id]
  rw [this, one_mul]


section Graph

variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The graph whose edges are the values of `g`. -/
def edgeGraph {m : ℕ} (g : Fin m → {e // e ∈ G.edgeFinset}) : SimpleGraph V :=
  SimpleGraph.fromEdgeSet (Set.range fun k => (g k).1)

variable {G}

lemma edgeGraph_adj {m : ℕ} {g : Fin m → {e // e ∈ G.edgeFinset}} {a b : V} :
    (edgeGraph G g).Adj a b ↔ ∃ k, (g k).1 = s(a, b) := by
  unfold edgeGraph
  rw [fromEdgeSet_adj, Set.mem_range]
  constructor
  · exact fun h => h.1
  · rintro ⟨k, hk⟩
    refine ⟨⟨k, hk⟩, fun hab => ?_⟩
    have := G.not_isDiag_of_mem_edgeSet (mem_edgeFinset.1 (g k).2)
    rw [hk, hab, Sym2.mk_isDiag_iff] at this
    exact this rfl

lemma edgeSet_edgeGraph {m : ℕ} (g : Fin m → {e // e ∈ G.edgeFinset}) :
    (edgeGraph G g).edgeSet = Set.range fun k => (g k).1 := by
  unfold edgeGraph
  rw [edgeSet_fromEdgeSet]
  ext e
  simp only [Set.mem_sdiff, Set.mem_range, and_iff_left_iff_imp]
  rintro ⟨k, rfl⟩
  exact G.not_isDiag_of_mem_edgeSet (mem_edgeFinset.1 (g k).2)

lemma edgeGraph_le {m : ℕ} (g : Fin m → {e // e ∈ G.edgeFinset}) : edgeGraph G g ≤ G := by
  intro a b h
  obtain ⟨k, hk⟩ := edgeGraph_adj.1 h
  have := mem_edgeFinset.1 (g k).2
  rwa [hk, mem_edgeSet] at this

lemma card_W (ρ : V) : Fintype.card {v // v ≠ ρ} + 1 = Fintype.card V := by
  rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
  have : 0 < Fintype.card V := Fintype.card_pos_iff.2 ⟨ρ⟩
  omega

/-- **The key lemma, trees.** For the edges of a spanning tree, the reduced incidence matrix has
determinant `±1`. -/
lemma sq_det_inc_of_isTree {ρ : V} {m : ℕ} (eW : Fin m ≃ {v // v ≠ ρ})
    {g : Fin m → {e // e ∈ G.edgeFinset}} (hT : (edgeGraph G g).IsTree) :
    (Matrix.of fun i k => inc (eW i).1 (g k).1).det ^ 2 = 1 := by
  let M : Matrix (Fin m) (Fin m) ℤ := Matrix.of fun i k => inc (eW i).1 (g k).1
  have hm : Fintype.card {v // v ≠ ρ} = m := by simpa using Fintype.card_congr eW.symm
  let p := Cayley.parent hT ρ
  let len : V → ℕ := fun w => (Cayley.treePath hT ρ w).length
  have hlen : ∀ w : V, w ≠ ρ → len (p w) + 1 = len w := fun w hw =>
    Cayley.length_treePath_parent hT hw
  have hk : ∀ w : {v // v ≠ ρ}, ∃ k, (g k).1 = s(w.1, p w.1) := fun w =>
    edgeGraph_adj.1 (Cayley.adj_parent hT w.2)
  choose κ' hκ' using hk
  have hinj : Function.Injective κ' := by
    intro w w' h
    have := (hκ' w).symm.trans ((congrArg (fun k => (g k).1) h).trans (hκ' w'))
    rcases Sym2.eq_iff.1 this with ⟨h1, -⟩ | ⟨h1, h2⟩
    · exact Subtype.ext h1
    · exfalso
      have a1 := hlen w.1 w.2
      have a2 := hlen w'.1 w'.2
      rw [← h1] at a2
      rw [h2] at a1
      omega
  let κ : {v // v ≠ ρ} ≃ Fin m := Equiv.ofBijective κ'
    ((Fintype.bijective_iff_injective_and_card κ').2 ⟨hinj, by simp [hm]⟩)
  let Q : Matrix {v // v ≠ ρ} {v // v ≠ ρ} ℤ := Matrix.of fun v w => inc v.1 s(w.1, p w.1)
  have hQ : M.submatrix eW.symm κ = Q := by
    ext v w
    simp [M, Q, κ, hκ']
  change M.det ^ 2 = 1
  rw [← sq_det_submatrix M eW.symm κ, hQ]
  let c := Fintype.card {v // v ≠ ρ}
  let key : {v // v ≠ ρ} → ℕ := fun w => (Fintype.equivFin _ w : ℕ) + c * len w.1
  have hmod : ∀ w, key w % c = Fintype.equivFin _ w := fun w => by
    simp only [key]
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (Fin.is_lt _)]
  have hkey : Function.Injective key := fun w w' h => by
    have := congrArg (· % c) h
    simp only [hmod] at this
    exact (Fintype.equivFin _).injective (Fin.ext this)
  rw [det_of_key Q key hkey]
  · rw [← prod_pow]
    refine prod_eq_one fun w _ => ?_
    have hne : w.1 ≠ p w.1 := (Cayley.adj_parent hT w.2).ne
    exact inc_sq (Sym2.mem_mk_left _ _) (by rwa [Sym2.mk_isDiag_iff])
  · intro v w hlt
    by_contra hQne
    have hmem : v.1 ∈ s(w.1, p w.1) := by
      by_contra hn
      exact hQne (inc_of_notMem hn)
    rcases Sym2.mem_iff.1 hmem with h | h
    · rw [Subtype.ext h] at hlt
      exact lt_irrefl _ hlt
    · have h1 := hlen w.1 w.2
      rw [← h] at h1
      have hv : (Fintype.equivFin _ v : ℕ) < c := Fin.is_lt _
      simp only [key] at hlt
      rw [← h1, mul_add, mul_one] at hlt
      omega

/-- **The key lemma, non-trees.** For `n - 1` distinct edges that do not form a spanning tree,
the reduced incidence matrix is singular. -/
lemma det_inc_of_not_isTree {ρ : V} {m : ℕ} (eW : Fin m ≃ {v // v ≠ ρ})
    {g : Fin m → {e // e ∈ G.edgeFinset}} (hg : Function.Injective g)
    (hT : ¬ (edgeGraph G g).IsTree) :
    (Matrix.of fun i k => inc (eW i).1 (g k).1).det = 0 := by
  classical
  have hm : Fintype.card {v // v ≠ ρ} = m := by simpa using Fintype.card_congr eW.symm
  set H := edgeGraph G g
  have hnc : ¬ H.Connected := by
    intro hc
    apply hT
    refine isTree_iff_connected_and_card.2 ⟨hc, ?_⟩
    rw [edgeSet_edgeGraph, Nat.card_range_of_injective (fun a b h => hg (Subtype.ext h)),
      Nat.card_eq_fintype_card, Fintype.card_fin, Nat.card_eq_fintype_card, ← hm]
    exact card_W ρ
  obtain ⟨u, hu⟩ : ∃ u, ¬ H.Reachable ρ u := by
    by_contra! hall
    have : Nonempty V := ⟨ρ⟩
    exact hnc (Connected.mk fun a b => (hall a).symm.trans (hall b))
  have huρ : u ≠ ρ := by
    rintro rfl
    exact hu (Reachable.refl _)
  let C := univ.filter fun i : Fin m => H.Reachable u (eW i).1
  refine det_eq_zero_of_sum_rows _ C (i₀ := eW.symm ⟨u, huρ⟩) (by simp [C]) fun k => ?_
  simp only [Matrix.of_apply]
  obtain ⟨a, b, hab⟩ : ∃ a b, (g k).1 = s(a, b) := ⟨_, _, (Sym2.mk_fst_out_snd_out _).symm⟩
  rw [hab]
  have hadj : H.Adj a b := edgeGraph_adj.2 ⟨k, hab⟩
  have hne : a ≠ b := hadj.ne
  by_cases ha : H.Reachable u a
  · have hb : H.Reachable u b := ha.trans hadj.reachable
    have haρ : a ≠ ρ := fun h => hu (h ▸ ha).symm
    have hbρ : b ≠ ρ := fun h => hu (h ▸ hb).symm
    have hia : (eW (eW.symm ⟨a, haρ⟩)).1 = a := by simp
    have hib : (eW (eW.symm ⟨b, hbρ⟩)).1 = b := by simp
    have hmemC : ∀ i, (eW i).1 = a ∨ (eW i).1 = b → i ∈ C := fun i h => by
      simp only [C, mem_filter, mem_univ, true_and]
      rcases h with h | h <;> rw [h] <;> assumption
    rw [sum_eq_add (eW.symm ⟨a, haρ⟩) (eW.symm ⟨b, hbρ⟩)
      (fun h => hne (by rw [← hia, ← hib, h])) ?_
      (fun h => absurd (hmemC _ (Or.inl hia)) h) (fun h => absurd (hmemC _ (Or.inr hib)) h)]
    · rw [hia, hib]
      exact (inc_left hne).2.1
    · intro c _ hc
      apply inc_of_notMem
      intro hmem
      rcases Sym2.mem_iff.1 hmem with h | h
      · exact hc.1 (eW.eq_symm_apply.2 (Subtype.ext h))
      · exact hc.2 (eW.eq_symm_apply.2 (Subtype.ext h))
  · have hb : ¬ H.Reachable u b := fun hb => ha (hb.trans hadj.symm.reachable)
    refine sum_eq_zero fun i hi => inc_of_notMem fun hmem => ?_
    simp only [C, mem_filter, mem_univ, true_and] at hi
    rcases Sym2.mem_iff.1 hmem with h | h
    · exact ha (h ▸ hi)
    · exact hb (h ▸ hi)

end Graph

lemma eq_of_range_eq {m : ℕ} {ι : Type*} [LinearOrder ι] {g g' : Fin m → ι} (hg : StrictMono g)
    (hg' : StrictMono g') (h : Set.range g = Set.range g') : g = g' := by
  have himage : univ.image g' = univ.image g := by
    ext y
    have := congrArg (y ∈ ·) h
    simp only [Set.mem_range, eq_iff_iff] at this
    simp [this]
  have hS : #(univ.image g) = m := by
    rw [card_image_of_injective _ hg.injective, card_univ, Fintype.card_fin]
  have h1 : g = ⇑((univ.image g).orderEmbOfFin hS) :=
    orderEmbOfFin_unique hS (fun x => mem_image_of_mem g (mem_univ x)) hg
  have h2 : g' = ⇑((univ.image g).orderEmbOfFin hS) :=
    orderEmbOfFin_unique hS (fun x => himage ▸ mem_image_of_mem g' (mem_univ x)) hg'
  exact h1.trans h2.symm

end GraphClassics.Kirchhoff

open GraphClassics.Kirchhoff in
/-- **Kirchhoff's matrix-tree theorem.** Deleting the row and column of any vertex `ρ` from the
Laplacian of a finite simple graph `G` (degrees on the diagonal, `-1` for adjacent pairs, `0`
elsewhere) leaves a matrix whose determinant is the number of spanning trees of `G`. -/
theorem SimpleGraph.det_lapMatrix_submatrix_eq_card_isTree {V : Type*} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (ρ : V) :
    ((Matrix.of fun v w : V => if v = w then (G.degree v : ℤ) else if G.Adj v w then -1 else 0
      ).submatrix (Subtype.val : {v // v ≠ ρ} → V) Subtype.val).det =
      Nat.card {T : SimpleGraph V // T ≤ G ∧ T.IsTree} := by
  classical
  set m := Fintype.card {v // v ≠ ρ}
  let eW : Fin m ≃ {v // v ≠ ρ} := (Fintype.equivFin _).symm
  let eE : Fin #G.edgeFinset ≃ {e // e ∈ G.edgeFinset} := G.edgeFinset.equivFin.symm
  have heE : Function.Injective fun j => (eE j).1 := fun a b h => eE.injective (Subtype.ext h)
  let A : Matrix (Fin m) (Fin #G.edgeFinset) ℤ := Matrix.of fun i j => inc (eW i).1 (eE j).1
  rw [← det_submatrix_equiv_self eW]
  have h2 : ((Matrix.of fun v w : V => if v = w then (G.degree v : ℤ) else if G.Adj v w then -1
      else 0).submatrix (Subtype.val : {v // v ≠ ρ} → V) Subtype.val).submatrix eW eW =
      A * A.transpose := by
    ext i j
    simp only [submatrix_apply, mul_apply, transpose_apply, A, Matrix.of_apply]
    rw [show (if (eW i).1 = (eW j).1 then (G.degree (eW i).1 : ℤ)
      else if G.Adj (eW i).1 (eW j).1 then -1 else 0) = lap G (eW i).1 (eW j).1 from rfl, lap_eq,
      ← sum_coe_sort G.edgeFinset]
    exact (Equiv.sum_comp eE fun e => inc (eW i).1 e.1 * inc (eW j).1 e.1).symm
  rw [h2, Matrix.det_mul_transpose_eq_sum_sq]
  have h3 : ∀ g ∈ univ.filter (fun g : Fin m → Fin #G.edgeFinset => StrictMono g),
      (A.submatrix id g).det ^ 2 = if (edgeGraph G (eE ∘ g)).IsTree then 1 else 0 := by
    intro g hg
    have hinj : Function.Injective (eE ∘ g) := eE.injective.comp (mem_filter.1 hg).2.injective
    split_ifs with hT
    · exact sq_det_inc_of_isTree eW hT
    · rw [show A.submatrix id g = Matrix.of fun i k => inc (eW i).1 ((eE ∘ g) k).1 from rfl,
        det_inc_of_not_isTree eW hinj hT]
      simp
  refine (Finset.sum_congr (s₂ := univ.filter fun g : Fin m → Fin #G.edgeFinset => StrictMono g)
    (by ext g; simp) h3).trans ?_
  rw [sum_boole, Nat.card_eq_fintype_card, Fintype.card_subtype, filter_filter]
  congr 1
  refine card_bij (fun g _ => edgeGraph G (eE ∘ g)) ?_ ?_ ?_
  · intro g hg
    simp only [mem_filter, mem_univ, true_and] at hg ⊢
    exact ⟨edgeGraph_le _, hg.2⟩
  · intro g hg g' hg' h
    simp only [mem_filter, mem_univ, true_and] at hg hg'
    have := congrArg SimpleGraph.edgeSet h
    rw [edgeSet_edgeGraph, edgeSet_edgeGraph] at this
    refine eq_of_range_eq hg.1 hg'.1 ?_
    ext j
    constructor
    · rintro ⟨k, rfl⟩
      obtain ⟨k', hk'⟩ : (eE (g k)).1 ∈ Set.range fun k => ((eE ∘ g') k).1 := this ▸ ⟨k, rfl⟩
      exact ⟨k', heE hk'⟩
    · rintro ⟨k, rfl⟩
      obtain ⟨k', hk'⟩ : (eE (g' k)).1 ∈ Set.range fun k => ((eE ∘ g) k).1 :=
        this.symm ▸ ⟨k, rfl⟩
      exact ⟨k', heE hk'⟩
  · intro T hT
    simp only [mem_filter, mem_univ, true_and] at hT
    obtain ⟨hle, htree⟩ := hT
    let S : Finset (Fin #G.edgeFinset) := univ.filter fun j => (eE j).1 ∈ T.edgeSet
    have hmap : S.map ⟨fun j => (eE j).1, heE⟩ = T.edgeFinset := by
      ext e
      simp only [mem_map, mem_filter, mem_univ, true_and, Function.Embedding.coeFn_mk,
        mem_edgeFinset, S]
      constructor
      · rintro ⟨j, hj, rfl⟩
        exact hj
      · intro he
        refine ⟨eE.symm ⟨e, mem_edgeFinset.2 (edgeSet_mono hle he)⟩, ?_, ?_⟩ <;> simp [he]
    have hS : #S = m := by
      have h1 := htree.card_edgeFinset
      have h2 := card_W (V := V) ρ
      rw [← hmap, card_map] at h1
      omega
    have heq : edgeGraph G (eE ∘ ⇑(S.orderEmbOfFin hS)) = T := by
      rw [← SimpleGraph.edgeSet_inj, edgeSet_edgeGraph]
      ext e
      constructor
      · rintro ⟨k, rfl⟩
        exact (mem_filter.1 (orderEmbOfFin_mem S hS k)).2
      · intro he
        have hj : eE.symm ⟨e, mem_edgeFinset.2 (edgeSet_mono hle he)⟩ ∈ S := by simp [S, he]
        rw [← mem_coe, ← range_orderEmbOfFin S hS] at hj
        obtain ⟨k, hk⟩ := hj
        exact ⟨k, by simp [hk]⟩
    refine ⟨S.orderEmbOfFin hS, ?_, heq⟩
    simp only [mem_filter, mem_univ, true_and]
    exact ⟨(S.orderEmbOfFin hS).strictMono, heq ▸ htree⟩
