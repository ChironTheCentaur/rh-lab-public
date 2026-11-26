import LeanClassics.AlonBoppanaNilli
import LeanClassics.AlonBoppanaSpectral

/-!
# The Alon–Boppana bound

For a finite `(q+1)`-regular graph `G`, `q ≥ 1`, write `μ` for the eigenvalues of its real adjacency
matrix (`Matrix.IsHermitian.eigenvalues`, with multiplicity, indexed by `V`).

* `alon_boppana_nilli` (Nilli 1991): if `G` has two edges at distance `≥ 2k + 2` (every endpoint of one at
  `edist ≥ 2k + 2` from every endpoint of the other; edges in different components qualify), then at least
  two eigenvalues, at distinct indices, are `≥ 2√q − (2√q − 1)/(k + 1)`; i.e. `λ₂(G) ≥ 2√q − (2√q − 1)/(k + 1)`.
* `alon_boppana_of_card`: the same conclusion as soon as `#V > 2 (q + 2)^(2k+2)`.
* `alon_boppana`: for every `ε > 0` there is `N` such that every `(q+1)`-regular graph on at least `N`
  vertices has two eigenvalues (distinct indices) `≥ 2√q − ε`. So no infinite family of `(q+1)`-regular
  graphs has `λ₂ ≤ 2√q − ε`, and the Ramanujan bound `2√q` (`IharaRamanujan.IsRamanujan`) is
  asymptotically optimal (Alon 1986, attributing Boppana; Nilli 1991; Hoory–Linial–Wigderson 2006, Thm 5.3).

The layers are `L x = min(dist(u, x), dist(v, x))`, cut off at `k + 1` (`edgeLevel`), built from
`SimpleGraph.edist` (so unreachable vertices sit at level `k + 1`).
-/

open Finset Matrix SimpleGraph

set_option linter.unusedSectionVars false

noncomputable section

namespace LeanClassics.AlonBoppana

open AlonBoppanaNilli AlonBoppanaSpectral

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

lemma adjMatrix_isHermitian : (G.adjMatrix ℝ).IsHermitian := by
  rw [IsHermitian, conjTranspose_eq_transpose_of_trivial]; exact G.isSymm_adjMatrix

variable {G}

/-! ### Distances -/

lemma edist_le_succ_of_adj {a x y : V} (h : G.Adj x y) : G.edist a y ≤ G.edist a x + 1 := by
  calc G.edist a y ≤ G.edist a x + G.edist x y := G.edist_triangle
    _ = G.edist a x + 1 := by rw [edist_eq_one_iff_adj.mpr h]

lemma eq_coe_succ {e : ℕ∞} {j : ℕ} (h1 : ¬e ≤ j) (h2 : e ≤ ((j + 1 : ℕ) : ℕ∞)) : e = ((j + 1 : ℕ) : ℕ∞) := by
  have hne : e ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top _) h2
  lift e to ℕ using hne
  norm_cast at h1 h2 ⊢
  omega

lemma exists_adj_of_edist_eq {a y : V} {j : ℕ} (h : G.edist a y = ((j + 1 : ℕ) : ℕ∞)) :
    ∃ x, G.Adj x y ∧ G.edist a x ≤ j := by
  obtain ⟨p, hp⟩ := exists_walk_of_edist_eq_coe h
  have hl : p.reverse.length = j + 1 := by rw [Walk.length_reverse, hp]
  generalize p.reverse = r at hl
  cases r with
  | nil => simp at hl
  | cons hadj q =>
    refine ⟨_, hadj.symm, ?_⟩
    rw [edist_comm]
    refine (edist_le q).trans ?_
    simp only [Walk.length_cons] at hl
    exact_mod_cast (show q.length ≤ j by omega)

/-! ### Edge-centred levels -/

/-- `x` is within distance `j` of the edge `{u, v}`. -/
def Near (G : SimpleGraph V) (u v x : V) (j : ℕ) : Prop := G.edist u x ≤ j ∨ G.edist v x ≤ j

lemma Near.mono {u v x : V} {i j : ℕ} (h : Near G u v x i) (hij : i ≤ j) : Near G u v x j := by
  have : (i : ℕ∞) ≤ j := by exact_mod_cast hij
  rcases h with h | h
  · exact Or.inl (h.trans this)
  · exact Or.inr (h.trans this)

lemma Near.succ_of_adj {u v x y : V} {j : ℕ} (h : Near G u v x j) (hxy : G.Adj x y) :
    Near G u v y (j + 1) := by
  have key : ∀ a, G.edist a x ≤ j → G.edist a y ≤ ((j + 1 : ℕ) : ℕ∞) := fun a ha => by
    push_cast
    exact (edist_le_succ_of_adj hxy).trans (add_le_add ha le_rfl)
  rcases h with h | h
  · exact Or.inl (key u h)
  · exact Or.inr (key v h)

open Classical in
/-- The level `min(dist(u, x), dist(v, x))`, cut off at `k + 1`. -/
def edgeLevel (G : SimpleGraph V) (u v : V) (k : ℕ) (x : V) : ℕ :=
  if h : ∃ j, j ≤ k ∧ Near G u v x j then Nat.find h else k + 1

lemma edgeLevel_le_iff {u v x : V} {k j : ℕ} (hj : j ≤ k) :
    edgeLevel G u v k x ≤ j ↔ Near G u v x j := by
  classical
  unfold edgeLevel
  constructor
  · intro hle
    split_ifs at hle with h
    · exact (Nat.find_spec h).2.mono hle
    · omega
  · intro hn
    have h : ∃ j, j ≤ k ∧ Near G u v x j := ⟨j, hj, hn⟩
    rw [dif_pos h]
    exact Nat.find_min' h ⟨hj, hn⟩

lemma edgeLevel_le_succ (u v x : V) (k : ℕ) : edgeLevel G u v k x ≤ k + 1 := by
  classical
  unfold edgeLevel
  split_ifs with h
  · exact (Nat.find_spec h).1.trans (Nat.le_succ k)
  · exact le_rfl

lemma isLayering_edgeLevel {u v : V} (huv : G.Adj u v) (k : ℕ) :
    IsLayering G (edgeLevel G u v k) k where
  adj_le x y hxy := by
    rcases Nat.lt_or_ge (edgeLevel G u v k x) k with hlt | hge
    · have hn := (edgeLevel_le_iff (x := x) hlt.le).mp le_rfl
      have hn' : Near G u v y (edgeLevel G u v k x + 1) := hn.succ_of_adj hxy
      exact (edgeLevel_le_iff (by omega)).mpr hn'
    · exact (edgeLevel_le_succ u v y k).trans (by omega)
  down y hpos hle := by
    obtain ⟨j, hj⟩ : ∃ j, edgeLevel G u v k y = j + 1 := ⟨_, (Nat.succ_pred_eq_of_pos hpos).symm⟩
    have hy1 : Near G u v y (j + 1) := (edgeLevel_le_iff (j := j + 1) (by omega)).mp hj.le
    have hy0 : ¬Near G u v y j := fun h => by
      have := (edgeLevel_le_iff (x := y) (j := j) (k := k) (by omega)).mpr h; omega
    obtain ⟨a, ha⟩ : ∃ a, G.edist a y = ((j + 1 : ℕ) : ℕ∞) ∧ (a = u ∨ a = v) := by
      rcases hy1 with h | h
      · exact ⟨u, eq_coe_succ (fun h' => hy0 (Or.inl h')) (by exact_mod_cast h), Or.inl rfl⟩
      · exact ⟨v, eq_coe_succ (fun h' => hy0 (Or.inr h')) (by exact_mod_cast h), Or.inr rfl⟩
    obtain ⟨x, hxy, hx⟩ := exists_adj_of_edist_eq ha.1
    have hxn : Near G u v x j := by
      rcases ha.2 with rfl | rfl
      · exact Or.inl hx
      · exact Or.inr hx
    have hxle := (edgeLevel_le_iff (x := x) (j := j) (k := k) (by omega)).mpr hxn
    refine ⟨x, hxy, ?_⟩
    -- the level of `y` is at most one more than that of `x`
    have hup : edgeLevel G u v k y ≤ edgeLevel G u v k x + 1 := by
      rcases Nat.lt_or_ge (edgeLevel G u v k x) k with hlt | hge
      · have hn := (edgeLevel_le_iff (x := x) hlt.le).mp le_rfl
        have hn' : Near G u v y (edgeLevel G u v k x + 1) := hn.succ_of_adj hxy
        exact (edgeLevel_le_iff (by omega)).mpr hn'
      · omega
    omega
  zero x hx := by
    have hn := (edgeLevel_le_iff (x := x) (Nat.zero_le k)).mp hx.le
    rcases hn with h | h
    · have : x = u := (edist_eq_zero_iff.mp (nonpos_iff_eq_zero.mp (by exact_mod_cast h))).symm
      subst this
      exact ⟨v, huv, Nat.le_zero.mp ((edgeLevel_le_iff (Nat.zero_le k)).mpr (Or.inr (by simp)))⟩
    · have : x = v := (edist_eq_zero_iff.mp (nonpos_iff_eq_zero.mp (by exact_mod_cast h))).symm
      subst this
      exact ⟨u, huv.symm, Nat.le_zero.mp ((edgeLevel_le_iff (Nat.zero_le k)).mpr (Or.inl (by simp)))⟩

lemma near_of_nilli_ne_zero {u v x : V} {q k : ℕ} (h : nilli (edgeLevel G u v k) q k x ≠ 0) :
    Near G u v x k := by
  unfold nilli at h
  split_ifs at h with hle
  · exact (edgeLevel_le_iff le_rfl).mp hle
  · exact absurd rfl h

/-! ### Two far-apart edges -/

/-- Every endpoint of `{u, v}` is at distance `≥ r` from every endpoint of `{u', v'}`. -/
def Far (G : SimpleGraph V) (u v u' v' : V) (r : ℕ) : Prop :=
  ∀ a b, (a = u ∨ a = v) → (b = u' ∨ b = v') → (r : ℕ∞) ≤ G.edist a b

lemma near_endpoint {u v x : V} {j : ℕ} (h : Near G u v x j) : ∃ a, (a = u ∨ a = v) ∧ G.edist a x ≤ j := by
  rcases h with h | h
  · exact ⟨u, Or.inl rfl, h⟩
  · exact ⟨v, Or.inr rfl, h⟩

lemma far_contra {u v u' v' x y : V} {k : ℕ} (hfar : Far G u v u' v' (2 * k + 2)) (hx : Near G u v x k)
    (hy : Near G u' v' y k) (hxy : G.edist x y ≤ 1) : False := by
  obtain ⟨a, ha, hax⟩ := near_endpoint hx
  obtain ⟨b, hb, hby⟩ := near_endpoint hy
  have h1 := hfar a b ha hb
  have h2 : G.edist a b ≤ ((2 * k + 1 : ℕ) : ℕ∞) := by
    calc G.edist a b ≤ G.edist a x + G.edist x b := G.edist_triangle
      _ ≤ G.edist a x + (G.edist x y + G.edist y b) := add_le_add le_rfl G.edist_triangle
      _ ≤ k + (1 + k) := by rw [edist_comm (u := y)]; gcongr
      _ = ((2 * k + 1 : ℕ) : ℕ∞) := by push_cast; ring
  have := h1.trans h2
  norm_cast at this
  omega

/-- **Nilli's Alon–Boppana bound.** -/
theorem alon_boppana_nilli {q k : ℕ} (hq : 1 ≤ q) (hreg : G.IsRegularOfDegree (q + 1)) {u v u' v' : V}
    (huv : G.Adj u v) (hu'v' : G.Adj u' v') (hfar : Far G u v u' v' (2 * k + 2)) :
    ∃ i j, i ≠ j ∧
      2 * Real.sqrt q - (2 * Real.sqrt q - 1) / (k + 1) ≤ (adjMatrix_isHermitian G).eigenvalues i ∧
      2 * Real.sqrt q - (2 * Real.sqrt q - 1) / (k + 1) ≤ (adjMatrix_isHermitian G).eigenvalues j := by
  set f := nilli (edgeLevel G u v k) q k
  set g := nilli (edgeLevel G u' v' k) q k
  have hLf := isLayering_edgeLevel huv k
  have hLg := isLayering_edgeLevel hu'v' k
  have hu0 : edgeLevel G u v k u = 0 :=
    Nat.le_zero.mp ((edgeLevel_le_iff (Nat.zero_le k)).mpr (Or.inl (by simp)))
  have hu0' : edgeLevel G u' v' k u' = 0 :=
    Nat.le_zero.mp ((edgeLevel_le_iff (Nat.zero_le k)).mpr (Or.inl (by simp)))
  have hdisj : ∀ x, f x * g x = 0 := by
    intro x
    by_contra h
    rcases mul_ne_zero_iff.mp h with ⟨hf, hg⟩
    exact far_contra hfar (near_of_nilli_ne_zero hf) (near_of_nilli_ne_zero hg) (by simp)
  have hfg : f ⬝ᵥ g = 0 := by simp only [dotProduct, hdisj, sum_const_zero]
  have hAfg : f ⬝ᵥ (G.adjMatrix ℝ *ᵥ g) = 0 := by
    simp only [dotProduct, adjMatrix_mulVec_apply, mul_sum]
    refine sum_eq_zero fun x _ => sum_eq_zero fun y hy => ?_
    by_contra h
    rcases mul_ne_zero_iff.mp h with ⟨hf, hg⟩
    exact far_contra hfar (near_of_nilli_ne_zero hf) (near_of_nilli_ne_zero hg)
      ((edist_eq_one_iff_adj.mpr ((mem_neighborFinset _ _ _).mp hy)).le)
  have hsq : ∀ h : V → ℝ, h ⬝ᵥ h = ∑ x, h x ^ 2 := fun h => by
    simp only [dotProduct, sq]
  refine two_eigenvalues_ge (adjMatrix_isHermitian G) (nilli_ne_zero q hu0) (nilli_ne_zero q hu0') hfg hAfg
    ?_ ?_
  · rw [hsq]; exact nilli_bound hq hreg hLf
  · rw [hsq]; exact nilli_bound hq hreg hLg

/-! ### Large graphs -/

/-- The closed ball of radius `r`. -/
def cball (G : SimpleGraph V) (a : V) (r : ℕ) : Finset V := {x | G.edist a x ≤ r}

lemma card_cball_le {d : ℕ} (hreg : G.IsRegularOfDegree d) (a : V) (r : ℕ) :
    #(cball G a r) ≤ (d + 1) ^ r := by
  induction r with
  | zero =>
    have : cball G a 0 = {a} := by
      ext x; simp only [cball, mem_filter, mem_univ, true_and, mem_singleton, Nat.cast_zero,
        nonpos_iff_eq_zero, edist_eq_zero_iff]
      exact eq_comm
    simp [this]
  | succ r ih =>
    have hsub : cball G a (r + 1) ⊆ cball G a r ∪ (cball G a r).biUnion (fun x => G.neighborFinset x) := by
      intro y hy
      simp only [cball, mem_filter, mem_univ, true_and] at hy
      by_cases hr : G.edist a y ≤ r
      · exact mem_union_left _ (by simp [cball, hr])
      · obtain ⟨x, hxy, hx⟩ := exists_adj_of_edist_eq (eq_coe_succ hr hy)
        refine mem_union_right _ (mem_biUnion.mpr ⟨x, by simp [cball, hx], ?_⟩)
        exact (mem_neighborFinset _ _ _).mpr hxy
    calc #(cball G a (r + 1)) ≤ #(cball G a r) + #((cball G a r).biUnion (fun x => G.neighborFinset x)) :=
          (card_le_card hsub).trans (card_union_le _ _)
      _ ≤ #(cball G a r) + #(cball G a r) * d := by
          gcongr
          refine card_biUnion_le.trans ?_
          rw [sum_congr rfl (g := fun _ => d) fun x _ => by
            rw [card_neighborFinset_eq_degree, hreg.degree_eq], sum_const, smul_eq_mul]
      _ = #(cball G a r) * (d + 1) := by ring
      _ ≤ (d + 1) ^ r * (d + 1) := by gcongr
      _ = (d + 1) ^ (r + 1) := by ring

/-- **Alon–Boppana for large graphs**: `#V > 2 (q + 2)^(2k+2)` forces two far-apart edges. -/
theorem alon_boppana_of_card {q k : ℕ} (hq : 1 ≤ q) (hreg : G.IsRegularOfDegree (q + 1))
    (hV : 2 * (q + 2) ^ (2 * k + 2) < Fintype.card V) :
    ∃ i j, i ≠ j ∧
      2 * Real.sqrt q - (2 * Real.sqrt q - 1) / (k + 1) ≤ (adjMatrix_isHermitian G).eigenvalues i ∧
      2 * Real.sqrt q - (2 * Real.sqrt q - 1) / (k + 1) ≤ (adjMatrix_isHermitian G).eigenvalues j := by
  have hne : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨u⟩ := hne
  have hnb : ∀ x : V, ∃ y, G.Adj x y := fun x => by
    have : 0 < #(G.neighborFinset x) := by rw [card_neighborFinset_eq_degree, hreg.degree_eq]; omega
    obtain ⟨y, hy⟩ := card_pos.mp this
    exact ⟨y, (mem_neighborFinset _ _ _).mp hy⟩
  obtain ⟨v, huv⟩ := hnb u
  have hcard : #(cball G u (2 * k + 2) ∪ cball G v (2 * k + 2)) < #(univ : Finset V) := by
    calc _ ≤ #(cball G u (2 * k + 2)) + #(cball G v (2 * k + 2)) := card_union_le _ _
      _ ≤ (q + 2) ^ (2 * k + 2) + (q + 2) ^ (2 * k + 2) := add_le_add (card_cball_le hreg u _)
          (card_cball_le hreg v _)
      _ < _ := by rw [card_univ]; omega
  obtain ⟨u', -, hu'⟩ := exists_mem_notMem_of_card_lt_card hcard
  simp only [cball, mem_union, mem_filter, mem_univ, true_and, not_or] at hu'
  obtain ⟨v', hu'v'⟩ := hnb u'
  refine alon_boppana_nilli hq hreg huv hu'v' fun a b ha hb => ?_
  have hfar_u' : ((2 * k + 2 : ℕ) : ℕ∞) < G.edist a u' := by
    rcases ha with rfl | rfl
    · exact not_le.mp hu'.1
    · exact not_le.mp hu'.2
  rcases hb with rfl | rfl
  · exact hfar_u'.le
  · by_contra hlt
    rw [not_le] at hlt
    have hne : G.edist a b ≠ ⊤ := ne_top_of_lt hlt
    have h1 : G.edist a u' ≤ G.edist a b + 1 := edist_le_succ_of_adj hu'v'.symm
    lift G.edist a b to ℕ using hne with e he
    have h2 : (e : ℕ∞) + 1 ≤ ((2 * k + 2 : ℕ) : ℕ∞) := by
      norm_cast at hlt ⊢
    exact absurd (h1.trans h2) (not_le.mpr hfar_u')

/-- **The Alon–Boppana theorem.** For `q ≥ 1` and `ε > 0` there is `N` such that every `(q+1)`-regular
graph on at least `N` vertices has two adjacency eigenvalues, at distinct indices (so `λ₂ ≥ 2√q − ε`), that
are `≥ 2√q − ε`. -/
theorem alon_boppana {q : ℕ} (hq : 1 ≤ q) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ (W : Type) [Fintype W] [DecidableEq W] (H : SimpleGraph W) [DecidableRel H.Adj],
      H.IsRegularOfDegree (q + 1) → N ≤ Fintype.card W →
        ∃ i j, i ≠ j ∧ 2 * Real.sqrt q - ε ≤ (adjMatrix_isHermitian H).eigenvalues i ∧
          2 * Real.sqrt q - ε ≤ (adjMatrix_isHermitian H).eigenvalues j := by
  obtain ⟨k, hk⟩ := exists_nat_gt ((2 * Real.sqrt q - 1) / ε)
  refine ⟨2 * (q + 2) ^ (2 * k + 2) + 1, fun W _ _ H _ hreg hW => ?_⟩
  obtain ⟨i, j, hij, hi, hj⟩ := alon_boppana_of_card (k := k) hq hreg (by omega)
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hs1 : 1 ≤ Real.sqrt q := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hq1
  have hk1 : (0 : ℝ) < k + 1 := by positivity
  have hbound : (2 * Real.sqrt q - 1) / (k + 1) ≤ ε := by
    rw [div_le_iff₀ hk1]
    rw [div_lt_iff₀ hε] at hk
    nlinarith
  exact ⟨i, j, hij, by linarith, by linarith⟩

end LeanClassics.AlonBoppana
