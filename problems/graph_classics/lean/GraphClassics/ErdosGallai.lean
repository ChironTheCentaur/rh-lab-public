import GraphClassics.Ore
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# The Erdős–Gallai theorem for paths

A finite graph on `n` vertices with no path of `k` edges has at most `(k - 1) n / 2` edges
(Erdős–Gallai 1959). Stated as `2 e ≤ (k - 1) n`, with "no path of `k` edges" meaning every
`Walk` that `IsPath` has length `< k`.

## Proof

Strong induction on the degree sum, for every graph `H` whose paths have at most `k` vertices,
of `∑_v deg v ≤ (k - 1) · #{v : deg v > 0}`.

* If some vertex `v` of positive degree has `2 deg v ≤ k - 1`, delete its edges: the degree sum
  drops by `2 deg v ≤ k - 1` and the number of non-isolated vertices drops by at least one.
* Otherwise every non-isolated vertex has `2 deg ≥ k`. Take a longest path (at most `k` vertices).
  All neighbours of its ends lie on it and their degrees add up to at least `k`, so the crossing
  argument from Ore's theorem closes it into a cycle on the same vertices. A neighbour off that
  cycle would give a longer path, so the cycle's vertex set `C` is closed under adjacency.
  Its vertices have degree at most `|C| - 1 ≤ k - 1`; delete the edges at `C` and recurse.
-/

set_option linter.unusedSectionVars false

namespace GraphClassics.ErdosGallai

open Finset SimpleGraph GraphClassics.Ore

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The degree sum counts ordered adjacent pairs. -/
lemma sum_degree_eq_card_pairs (H : SimpleGraph V) [DecidableRel H.Adj] :
    ∑ x, H.degree x = #((univ ×ˢ univ : Finset (V × V)).filter fun p => H.Adj p.1 p.2) := by
  rw [card_filter, sum_product]
  refine sum_congr rfl fun x _ => ?_
  rw [← card_filter, ← card_neighborFinset_eq_degree, neighborFinset_eq_filter]

/-- `H` with every edge touching `D` removed. -/
def restrict (H : SimpleGraph V) (D : Finset V) : SimpleGraph V where
  Adj x y := H.Adj x y ∧ x ∉ D ∧ y ∉ D
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun x h => H.loopless.irrefl x h.1⟩

instance (H : SimpleGraph V) [DecidableRel H.Adj] (D : Finset V) :
    DecidableRel (restrict H D).Adj :=
  fun x y => inferInstanceAs (Decidable (H.Adj x y ∧ x ∉ D ∧ y ∉ D))

/-- Removing the edges at `D` lowers the degree sum by the number of pairs touching `D`. -/
lemma sum_degree_restrict (H : SimpleGraph V) [DecidableRel H.Adj] (D : Finset V) :
    ∑ x, H.degree x = ∑ x, (restrict H D).degree x +
      #((univ ×ˢ univ : Finset (V × V)).filter fun p => H.Adj p.1 p.2 ∧ (p.1 ∈ D ∨ p.2 ∈ D)) := by
  rw [sum_degree_eq_card_pairs, sum_degree_eq_card_pairs,
    ← card_filter_add_card_filter_not (p := fun p : V × V => p.1 ∈ D ∨ p.2 ∈ D)]
  rw [add_comm]
  congr 1
  · congr 1
    ext p
    simp only [mem_filter]
    change _ ↔ _ ∧ (H.Adj p.1 p.2 ∧ p.1 ∉ D ∧ p.2 ∉ D)
    tauto
  · rw [filter_filter]

/-- Pairs touching `D` number at most `2 ∑_{x ∈ D} deg x`. -/
lemma card_pairs_touching_le (H : SimpleGraph V) [DecidableRel H.Adj] (D : Finset V) :
    #((univ ×ˢ univ : Finset (V × V)).filter fun p => H.Adj p.1 p.2 ∧ (p.1 ∈ D ∨ p.2 ∈ D)) ≤
      2 * ∑ x ∈ D, H.degree x := by
  have h1 : #((univ ×ˢ univ : Finset (V × V)).filter fun p => H.Adj p.1 p.2 ∧ p.1 ∈ D) =
      ∑ x ∈ D, H.degree x := by
    rw [card_filter, sum_product, ← sum_filter_add_sum_filter_not univ (· ∈ D)]
    rw [sum_eq_zero (s := univ.filter (· ∉ D)) (fun x hx => by
      simp only [mem_filter] at hx; simp [hx.2])]
    rw [add_zero, filter_mem_eq_inter, univ_inter]
    refine sum_congr rfl fun x hx => ?_
    rw [← card_neighborFinset_eq_degree, neighborFinset_eq_filter, card_filter]
    simp [hx]
  have h2 : #((univ ×ˢ univ : Finset (V × V)).filter fun p => H.Adj p.1 p.2 ∧ p.2 ∈ D) =
      ∑ x ∈ D, H.degree x := by
    rw [← h1]
    refine card_bij (fun p _ => p.swap) (fun p hp => ?_) (fun p _ q _ h => ?_) (fun p hp => ?_)
    · simp only [mem_filter, mem_product, mem_univ, true_and, Prod.fst_swap, Prod.snd_swap] at hp ⊢
      exact ⟨hp.1.symm, hp.2⟩
    · exact Prod.swap_injective h
    · refine ⟨p.swap, ?_, Prod.swap_swap _⟩
      simp only [mem_filter, mem_product, mem_univ, true_and, Prod.fst_swap, Prod.snd_swap] at hp ⊢
      exact ⟨hp.1.symm, hp.2⟩
  calc _ ≤ #(((univ ×ˢ univ : Finset (V × V)).filter fun p => H.Adj p.1 p.2 ∧ p.1 ∈ D) ∪
          ((univ ×ˢ univ : Finset (V × V)).filter fun p => H.Adj p.1 p.2 ∧ p.2 ∈ D)) := by
        refine card_le_card fun p hp => ?_
        simp only [mem_filter, mem_union] at hp ⊢
        tauto
    _ ≤ _ := card_union_le _ _
    _ = 2 * ∑ x ∈ D, H.degree x := by rw [h1, h2]; omega

/-- When `D` is closed under adjacency, pairs touching `D` number exactly `∑_{x ∈ D} deg x`. -/
lemma card_pairs_touching_closed (H : SimpleGraph V) [DecidableRel H.Adj] (D : Finset V)
    (hD : ∀ x ∈ D, ∀ y, H.Adj x y → y ∈ D) :
    #((univ ×ˢ univ : Finset (V × V)).filter fun p => H.Adj p.1 p.2 ∧ (p.1 ∈ D ∨ p.2 ∈ D)) =
      ∑ x ∈ D, H.degree x := by
  rw [card_filter, sum_product, ← sum_filter_add_sum_filter_not univ (· ∈ D)]
  rw [sum_eq_zero (s := univ.filter (· ∉ D)) (fun x hx => by
    simp only [mem_filter] at hx
    refine sum_eq_zero fun y _ => ?_
    rw [ite_eq_right_iff]
    rintro ⟨hxy, h | h⟩
    · exact absurd h hx.2
    · exact absurd (hD y h x hxy.symm) hx.2)]
  rw [add_zero, filter_mem_eq_inter, univ_inter]
  refine sum_congr rfl fun x hx => ?_
  rw [← card_neighborFinset_eq_degree, neighborFinset_eq_filter, card_filter]
  simp [hx]

/-- The non-isolated vertices. -/
noncomputable def support' (H : SimpleGraph V) [DecidableRel H.Adj] : Finset V :=
  univ.filter fun v => 0 < H.degree v

lemma pos_degree_of_adj (H : SimpleGraph V) [DecidableRel H.Adj] {x y : V} (h : H.Adj x y) :
    0 < H.degree x :=
  H.degree_pos_iff_exists_adj x |>.mpr ⟨y, h⟩

lemma support'_restrict_subset (H : SimpleGraph V) [DecidableRel H.Adj] (D : Finset V) :
    support' (restrict H D) ⊆ support' H \ D := by
  intro x hx
  simp only [support', mem_filter, mem_univ, true_and] at hx
  obtain ⟨y, hy⟩ := (restrict H D).degree_pos_iff_exists_adj x |>.mp hx
  simp only [support', mem_sdiff, mem_filter, mem_univ, true_and]
  exact ⟨pos_degree_of_adj H hy.1, hy.2.1⟩

lemma isPathList_mono {H H' : SimpleGraph V} (hle : ∀ x y, H'.Adj x y → H.Adj x y) {l : List V}
    (hl : IsPathList H' l) : IsPathList H l :=
  ⟨hl.1, hl.2.imp fun x y h => hle x y h⟩

/-- When every non-isolated vertex has degree at least `k / 2` and paths have at most `k`
vertices, some edge lies on a cycle list of length at most `k` whose vertex set is closed under
adjacency. -/
lemma exists_closed_cycle (H : SimpleGraph V) [DecidableRel H.Adj] (k : ℕ)
    (hk : ∀ l, IsPathList H l → l.length ≤ k) (a b : V) (hab : H.Adj a b)
    (hdeg : ∀ v, 0 < H.degree v → k ≤ 2 * H.degree v) :
    ∃ c : List V, IsCycleList H c ∧ 2 ≤ c.length ∧ c.length ≤ k ∧
      ∀ x ∈ c, ∀ y, H.Adj x y → y ∈ c := by
  classical
  let P : ℕ → Prop := fun n => ∃ l : List V, IsPathList H l ∧ l.length = n
  have hbound : ∀ l, IsPathList H l → l.length ≤ Fintype.card V := fun l hl => hl.length_le
  have hP2 : P 2 := ⟨[a, b], ⟨by simp [hab.ne], by simp [hab]⟩, rfl⟩
  have h2card : 2 ≤ Fintype.card V := hbound _ hP2.choose_spec.1 |>.trans' hP2.choose_spec.2.ge
  obtain ⟨l, hl, hlK⟩ : P (Nat.findGreatest P (Fintype.card V)) :=
    Nat.findGreatest_spec h2card hP2
  set K := Nat.findGreatest P (Fintype.card V)
  have hmax : ∀ l', IsPathList H l' → l'.length ≤ K :=
    fun l' hl' => Nat.le_findGreatest (hbound l' hl') ⟨l', hl', rfl⟩
  have hK2 : 2 ≤ K := Nat.le_findGreatest h2card hP2
  have hKk : K ≤ k := hlK ▸ hk l hl
  obtain ⟨u, m, rfl⟩ := List.exists_cons_of_ne_nil (by rintro rfl; simp at hlK; omega : l ≠ [])
  have hm : m ≠ [] := by rintro rfl; simp at hlK; omega
  set v := m.getLast hm
  have hnu : ∀ x, H.Adj u x → x ∈ u :: m := fun x hx => mem_of_adj_head hmax hl hlK hx
  have hrev' : (u :: m).reverse = v :: (u :: m).reverse.tail := by
    have hne : (u :: m).reverse ≠ [] := by simp
    conv_lhs => rw [← List.cons_head_tail hne]
    congr 1
    rw [List.head_reverse, List.getLast_cons hm]
  have hrev : IsPathList H (v :: (u :: m).reverse.tail) := hrev' ▸ hl.reverse
  have hrevlen : (v :: (u :: m).reverse.tail).length = K := by
    rw [← hrev', List.length_reverse, hlK]
  have hnv : ∀ x, H.Adj v x → x ∈ u :: m := by
    intro x hx
    have := mem_of_adj_head hmax hrev hrevlen hx
    rw [← hrev', List.mem_reverse] at this
    exact this
  -- both ends have positive degree
  have hu0 : 0 < H.degree u := by
    obtain ⟨b', m', rfl⟩ := List.exists_cons_of_ne_nil hm
    exact pos_degree_of_adj H (List.isChain_cons_cons.mp hl.2).1
  have hv0 : 0 < H.degree v := by
    have htail : (u :: m).reverse.tail ≠ [] := by
      rw [← List.length_pos_iff, List.length_tail, List.length_reverse, List.length_cons]
      have := List.length_pos_iff.mpr hm
      omega
    obtain ⟨b', m', hbm⟩ := List.exists_cons_of_ne_nil htail
    have := hrev.2
    rw [hbm] at this
    exact pos_degree_of_adj H (List.isChain_cons_cons.mp this).1
  obtain ⟨c, hc, hcperm⟩ : ∃ c : List V, IsCycleList H c ∧ c.Perm (u :: m) := by
    by_cases huv : H.Adj u v
    · refine ⟨u :: m, ⟨hl, List.cons_ne_nil _ _, ?_⟩, List.Perm.refl _⟩
      simpa [List.getLast_cons hm] using huv.symm
    · refine exists_cycle_of_crossing hm hl hnu hnv huv ?_
      have := hdeg u hu0
      have := hdeg v hv0
      change (u :: m).length ≤ H.degree u + H.degree v
      omega
  have hclen : c.length = K := hcperm.length_eq.trans hlK
  refine ⟨c, hc, by omega, by omega, fun x hx w hxw => ?_⟩
  by_contra hw
  obtain ⟨B, hB, hBperm⟩ := hc.open_at hx
  have hext : IsPathList H (w :: x :: B) :=
    ⟨List.nodup_cons.mpr ⟨fun h => hw (hBperm.mem_iff.mp h), hB.1⟩,
      List.isChain_cons_cons.mpr ⟨hxw.symm, hB.2⟩⟩
  have h1 := hmax _ hext
  have h2 := hBperm.length_eq
  simp only [List.length_cons] at h1 h2
  omega

/-- The main induction. -/
lemma sum_degree_le (k : ℕ) : ∀ (s : ℕ) (H : SimpleGraph V) [DecidableRel H.Adj],
    ∑ x, H.degree x = s → (∀ l, IsPathList H l → l.length ≤ k) →
      ∑ x, H.degree x ≤ (k - 1) * #(support' H) := by
  intro s
  induction s using Nat.strong_induction_on with
  | _ s ih =>
  intro H _ hs hk
  by_cases hedge : ∃ a b, H.Adj a b
  swap
  · push Not at hedge
    have : ∀ x, H.degree x = 0 := fun x => by
      rw [← card_neighborFinset_eq_degree, card_eq_zero]
      ext y
      simp [hedge x y]
    simp [this]
  obtain ⟨a, b, hab⟩ := hedge
  by_cases hlow : ∃ v, 0 < H.degree v ∧ 2 * H.degree v ≤ k - 1
  · -- delete the edges at a low-degree vertex
    obtain ⟨v, hv0, hv⟩ := hlow
    have hsplit := sum_degree_restrict H {v}
    have htouch := card_pairs_touching_le H {v}
    rw [sum_singleton] at htouch
    have hpos : 0 < #((univ ×ˢ univ : Finset (V × V)).filter
        fun p => H.Adj p.1 p.2 ∧ (p.1 ∈ ({v} : Finset V) ∨ p.2 ∈ ({v} : Finset V))) := by
      obtain ⟨w, hw⟩ := H.degree_pos_iff_exists_adj v |>.mp hv0
      exact card_pos.mpr ⟨(v, w), by simp [hw]⟩
    have hIH := ih _ (by omega) (restrict H {v}) rfl
      (fun l hl => hk l (isPathList_mono (H' := restrict H {v}) (fun x y h => h.1) hl))
    have hsupp := card_le_card (support'_restrict_subset H {v})
    have hvs : v ∈ support' H := by simp [support', hv0]
    rw [card_sdiff_of_subset (singleton_subset_iff.mpr hvs), card_singleton] at hsupp
    have : 1 ≤ #(support' H) := card_pos.mpr ⟨v, hvs⟩
    calc ∑ x, H.degree x
        ≤ (k - 1) * #(support' (restrict H {v})) + 2 * H.degree v := by omega
      _ ≤ (k - 1) * (#(support' H) - 1) + (k - 1) := by gcongr
      _ = (k - 1) * #(support' H) := by
          rw [Nat.mul_sub_one, Nat.sub_add_cancel (Nat.le_mul_of_pos_right _ this)]
  · -- every non-isolated vertex has degree at least `k / 2`
    push Not at hlow
    have hdeg : ∀ v, 0 < H.degree v → k ≤ 2 * H.degree v := fun v hv => by
      have := hlow v hv
      omega
    obtain ⟨c, hc, hc2, hck, hclosed⟩ := exists_closed_cycle H k hk a b hab hdeg
    set C := c.toFinset
    have hCcard : #C = c.length := List.toFinset_card_of_nodup hc.1.1
    have hCclosed : ∀ x ∈ C, ∀ y, H.Adj x y → y ∈ C := fun x hx y hxy => by
      rw [List.mem_toFinset] at hx ⊢
      exact hclosed x hx y hxy
    -- vertices of `C` have degree at most `|C| - 1`
    have hCdeg : ∀ x ∈ C, H.degree x ≤ #C - 1 := by
      intro x hx
      rw [← card_neighborFinset_eq_degree, ← card_erase_of_mem hx]
      refine card_le_card fun y hy => ?_
      rw [mem_neighborFinset] at hy
      exact mem_erase.mpr ⟨hy.ne.symm, hCclosed x hx y hy⟩
    -- vertices of `C` are non-isolated
    have hCsupp : C ⊆ support' H := by
      intro x hx
      obtain ⟨B, hB, hBperm⟩ := hc.open_at (List.mem_toFinset.mp hx)
      have : B ≠ [] := by
        rintro rfl
        have := hBperm.length_eq
        simp at this
        omega
      obtain ⟨y, B', rfl⟩ := List.exists_cons_of_ne_nil this
      simp only [support', mem_filter, mem_univ, true_and]
      exact pos_degree_of_adj H (List.isChain_cons_cons.mp hB.2).1
    have hsplit := sum_degree_restrict H C
    rw [card_pairs_touching_closed H C hCclosed] at hsplit
    have hsumC : ∑ x ∈ C, H.degree x ≤ #C * (k - 1) := by
      calc ∑ x ∈ C, H.degree x ≤ ∑ _x ∈ C, (k - 1) :=
            sum_le_sum fun x hx => (hCdeg x hx).trans (by omega)
        _ = #C * (k - 1) := by rw [sum_const, smul_eq_mul]
    have hposC : 0 < ∑ x ∈ C, H.degree x := by
      obtain ⟨x, hx⟩ : C.Nonempty := card_pos.mp (by omega)
      exact lt_of_lt_of_le (by simpa [support'] using hCsupp hx)
        (single_le_sum (fun _ _ => Nat.zero_le _) hx)
    have hIH := ih _ (by omega) (restrict H C) rfl
      (fun l hl => hk l (isPathList_mono (H' := restrict H C) (fun x y h => h.1) hl))
    have hsupp := card_le_card (support'_restrict_subset H C)
    rw [card_sdiff_of_subset hCsupp] at hsupp
    have hCle : #C ≤ #(support' H) := card_le_card hCsupp
    calc ∑ x, H.degree x
        ≤ (k - 1) * #(support' (restrict H C)) + #C * (k - 1) := by omega
      _ ≤ (k - 1) * (#(support' H) - #C) + #C * (k - 1) := by gcongr
      _ = (k - 1) * #(support' H) := by
          rw [Nat.mul_sub, mul_comm #C, Nat.sub_add_cancel (Nat.mul_le_mul_left _ hCle)]

end GraphClassics.ErdosGallai

open GraphClassics.ErdosGallai GraphClassics.Ore Finset in
/-- **Erdős–Gallai theorem** (1959): a finite graph with no path of `k` edges has at most
`(k - 1) n / 2` edges. -/
theorem SimpleGraph.two_mul_card_edgeFinset_le_of_forall_isPath_length_lt {V : Type*}
    [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ)
    (hk : ∀ (u v : V) (p : G.Walk u v), p.IsPath → p.length < k) :
    2 * #G.edgeFinset ≤ (k - 1) * Fintype.card V := by
  have hk' : ∀ l, IsPathList G l → l.length ≤ k := by
    intro l hl
    by_cases hne : l = []
    · simp [hne]
    have := hk _ _ (Walk.ofSupport l hne hl.2) (by
      rw [Walk.isPath_def, Walk.support_ofSupport]
      exact hl.1)
    rw [Walk.length_ofSupport] at this
    have : 0 < l.length := List.length_pos_iff.mpr hne
    omega
  rw [← G.sum_degrees_eq_twice_card_edges]
  exact (sum_degree_le k _ G rfl hk').trans
    (Nat.mul_le_mul_left _ (card_le_univ _))
