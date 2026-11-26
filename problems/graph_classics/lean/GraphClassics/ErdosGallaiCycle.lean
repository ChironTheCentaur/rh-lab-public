import GraphClassics.BridgeChain
import GraphClassics.ErdosGallai

/-!
# The Erdős–Gallai theorem for cycles

A finite graph on `n` vertices with no cycle of length at least `k` (`k ≥ 3`) has at most
`(k - 1)(n - 1) / 2` edges (Erdős–Gallai 1959). Stated as `2 e ≤ (k - 1)(n - 1)`, with "no cycle of
length at least `k`" meaning every `Walk` that `IsCycle` has length `< k`:
`SimpleGraph.two_mul_card_edgeFinset_le_of_forall_isCycle_length_lt`.

## Proof

Strong induction on the degree sum, for every graph `H` with no cycle of `k` or more vertices, of
`∑_v deg v ≤ (k - 1)(s - 1)` where `s` is the number of non-isolated vertices.

* A vertex `v` of positive degree with `2 deg v ≤ k - 1`: delete its edges. The degree sum drops by
  `2 deg v ≤ k - 1` and `s` by at least one (and `s ≥ 2` before).
* Otherwise every non-isolated vertex has `2 deg ≥ k`. Take a longest path `x 0, …, x m`; the
  neighbours of both ends lie on it, at least `k` of them in all.
  - If the end-neighbourhoods cross (`x m ~ x j`, `x 0 ~ x (j + 1)`), there is a cycle on the whole
    path. A neighbour off it would give a longer path, so its vertex set `C` is closed; it has
    fewer than `k` vertices, so deleting the edges at `C` costs at most `|C|(|C| - 1)`, within
    `(k - 1)` per vertex of `C` beyond the first.
  - If a neighbour of `x m` comes before a neighbour of `x 0`, the gap cycle
    (`GraphClassics.LongCycle.exists_cycleList_of_gap`) has at least `k` vertices.
  - Otherwise the neighbours of `x 0` all come by some position `a` and those of `x m` from some
    `b ≥ a`. If every inner `x w` has a bridge over it, the bridge chain
    (`GraphClassics.LongCycle.exists_cycleList_card_of_bridges`) gives more than `k` vertices.
    If some `x w` has none, the vertices left of `x w` form a set `L` closed under adjacency
    away from `x w`. Split the edges into those touching `L` (their ends lie in `L ∪ {x w}`) and
    the rest; both parts are smaller, and their bounds `(k - 1)|L|` and `(k - 1)(s - |L| - 1)`
    add up to `(k - 1)(s - 1)`.
-/

set_option linter.unusedSectionVars false

namespace GraphClassics.ErdosGallaiCycle

open Finset SimpleGraph GraphClassics.Ore GraphClassics.ErdosGallai GraphClassics.LongCycle

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- No cycle list with at least three and at least `k` vertices. -/
def NoLong (H : SimpleGraph V) (k : ℕ) : Prop :=
  ∀ c, IsCycleList H c → 3 ≤ c.length → c.length < k

lemma NoLong.mono {H H' : SimpleGraph V} {k : ℕ} (hle : ∀ x y, H'.Adj x y → H.Adj x y)
    (h : NoLong H k) : NoLong H' k := by
  intro c hc h3
  obtain ⟨hp, hne, hw⟩ := hc
  exact h c ⟨isPathList_mono hle hp, hne, hle _ _ hw⟩ h3

/-- The edges of `H` with at least one end in `D`. -/
def touch (H : SimpleGraph V) (D : Finset V) : SimpleGraph V where
  Adj x y := H.Adj x y ∧ (x ∈ D ∨ y ∈ D)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun x h => H.loopless.irrefl x h.1⟩

instance (H : SimpleGraph V) [DecidableRel H.Adj] (D : Finset V) :
    DecidableRel (touch H D).Adj :=
  fun x y => inferInstanceAs (Decidable (H.Adj x y ∧ (x ∈ D ∨ y ∈ D)))

lemma sum_degree_split (H : SimpleGraph V) [DecidableRel H.Adj] (D : Finset V) :
    ∑ x, H.degree x = ∑ x, (restrict H D).degree x + ∑ x, (touch H D).degree x := by
  rw [sum_degree_restrict H D, sum_degree_eq_card_pairs (touch H D)]
  congr 2

lemma pos_sum_degree {H : SimpleGraph V} [DecidableRel H.Adj] {a b : V} (h : H.Adj a b) :
    0 < ∑ x, H.degree x :=
  lt_of_lt_of_le (pos_degree_of_adj H h)
    (single_le_sum (f := fun x => H.degree x) (fun _ _ => Nat.zero_le _) (mem_univ a))

/-- A longest path list exists; it has at least two vertices when there is an edge. -/
lemma exists_longest {H : SimpleGraph V} {a b : V} (hab : H.Adj a b) :
    ∃ l : List V, IsPathList H l ∧ 2 ≤ l.length ∧ ∀ l', IsPathList H l' → l'.length ≤ l.length := by
  classical
  let P : ℕ → Prop := fun n => ∃ l : List V, IsPathList H l ∧ l.length = n
  have hbound : ∀ l, IsPathList H l → l.length ≤ Fintype.card V := fun l hl => hl.length_le
  have hP2 : P 2 := ⟨[a, b], ⟨by simp [hab.ne], by simp [hab]⟩, rfl⟩
  have h2card : 2 ≤ Fintype.card V := hbound _ hP2.choose_spec.1 |>.trans' hP2.choose_spec.2.ge
  obtain ⟨l, hl, hlK⟩ : P (Nat.findGreatest P (Fintype.card V)) :=
    Nat.findGreatest_spec h2card hP2
  refine ⟨l, hl, hlK ▸ Nat.le_findGreatest h2card hP2, fun l' hl' => ?_⟩
  rw [hlK]
  exact Nat.le_findGreatest (hbound l' hl') ⟨l', hl', rfl⟩

/-- In a longest path every neighbour of the last vertex is on the path. -/
lemma mem_of_adj_last {H : SimpleGraph V} {l : List V} (hl : IsPathList H l)
    (hmax : ∀ l', IsPathList H l' → l'.length ≤ l.length) (hne : l ≠ []) {y : V}
    (hy : H.Adj (l.getLast hne) y) : y ∈ l := by
  by_contra hyl
  have : IsPathList H (l ++ [y]) := by
    refine ⟨List.nodup_append.mpr ⟨hl.1, by simp, fun u hu w hw e => hyl (by simp at hw; exact
      hw ▸ e ▸ hu)⟩, List.isChain_append.mpr ⟨hl.2, by simp, fun u hu w hw => ?_⟩⟩
    rw [List.getLast?_eq_some_getLast hne, Option.mem_some_iff] at hu
    simp only [List.head?_cons, Option.mem_some_iff] at hw
    exact hu ▸ hw ▸ hy
  have := hmax _ this
  simp at this

/-- A path list read as an index path. -/
lemma isIdxPath_of_list {H : SimpleGraph V} {l : List V} (hl : IsPathList H l) (hne : l ≠ [])
    (d : V) : IsIdxPath H (fun i => l.getD i d) (l.length - 1) := by
  have hl0 : 0 < l.length := List.length_pos_iff.mpr hne
  refine ⟨fun i hi j hj e => ?_, fun i hi => ?_⟩
  · simp only [List.getD_eq_getElem _ _ (by omega : i < l.length),
      List.getD_eq_getElem _ _ (by omega : j < l.length)] at e
    exact (hl.1.getElem_inj_iff).mp e
  · simp only [List.getD_eq_getElem _ _ (by omega : i < l.length),
      List.getD_eq_getElem _ _ (by omega : i + 1 < l.length)]
    exact hl.2.getElem i (by omega)

/-- The main induction: `∑ deg ≤ (k - 1)(s - 1)` with `s` the number of non-isolated vertices. -/
lemma sum_degree_le (k : ℕ) (hk : 3 ≤ k) : ∀ (s : ℕ) (H : SimpleGraph V) [DecidableRel H.Adj],
    ∑ x, H.degree x = s → NoLong H k → ∑ x, H.degree x ≤ (k - 1) * (#(support' H) - 1) := by
  intro s
  induction s using Nat.strong_induction_on with
  | _ s ih =>
  intro H _ hs hNL
  classical
  by_cases hedge : ∃ a b, H.Adj a b
  swap
  · push Not at hedge
    have : ∀ x, H.degree x = 0 := fun x => by
      rw [← card_neighborFinset_eq_degree, card_eq_zero]
      ext y
      simp [hedge x y]
    simp [this]
  obtain ⟨a₀, b₀, hab₀⟩ := hedge
  by_cases hlow : ∃ v, 0 < H.degree v ∧ 2 * H.degree v ≤ k - 1
  · -- delete the edges at a low-degree vertex
    obtain ⟨v, hv0, hv⟩ := hlow
    have hsplit := sum_degree_restrict H {v}
    have htouch := card_pairs_touching_le H {v}
    rw [sum_singleton] at htouch
    obtain ⟨w, hw⟩ := H.degree_pos_iff_exists_adj v |>.mp hv0
    have hpos : 0 < #((univ ×ˢ univ : Finset (V × V)).filter
        fun p => H.Adj p.1 p.2 ∧ (p.1 ∈ ({v} : Finset V) ∨ p.2 ∈ ({v} : Finset V))) :=
      card_pos.mpr ⟨(v, w), by simp [hw]⟩
    have hIH := ih _ (by omega) (restrict H {v}) rfl (hNL.mono fun x y h => h.1)
    have hsupp := card_le_card (support'_restrict_subset H {v})
    have hvs : v ∈ support' H := by simp [support', hv0]
    have hws : w ∈ support' H := by simp [support', pos_degree_of_adj H hw.symm]
    rw [card_sdiff_of_subset (singleton_subset_iff.mpr hvs), card_singleton] at hsupp
    have h2 : 2 ≤ #(support' H) := by
      have := card_le_card (insert_subset hvs (singleton_subset_iff.mpr hws))
      rwa [card_pair hw.ne] at this
    have h3 : (k - 1) * (#(support' (restrict H {v})) - 1) ≤ (k - 1) * (#(support' H) - 2) :=
      Nat.mul_le_mul_left _ (by omega)
    calc ∑ x, H.degree x ≤ (k - 1) * (#(support' H) - 2) + (k - 1) := by omega
      _ = (k - 1) * (#(support' H) - 1) := by
        rw [← Nat.mul_succ]
        congr 1
        omega
  push Not at hlow
  have hdeg : ∀ v, 0 < H.degree v → k ≤ 2 * H.degree v := fun v hv => by
    have := hlow v hv
    omega
  -- a longest path `x 0, …, x m`
  obtain ⟨l, hl, hl2, hmax⟩ := exists_longest hab₀
  have hne : l ≠ [] := by rintro rfl; simp at hl2
  obtain ⟨u, rest, rfl⟩ := List.exists_cons_of_ne_nil hne
  set m := (u :: rest).length - 1 with hm
  set x : ℕ → V := fun i => (u :: rest).getD i u with hx
  have hP : IsIdxPath H x m := isIdxPath_of_list hl hne u
  have hlen : (u :: rest).length = m + 1 := by omega
  have hm1 : 1 ≤ m := by omega
  have hx0 : x 0 = u := by simp [hx]
  have hxm : x m = (u :: rest).getLast hne := by
    rw [List.getLast_eq_getElem]
    simp only [hx]
    rw [List.getD_eq_getElem _ _ (by omega)]
  have hon : ∀ v, v ∈ u :: rest → ∃ i ≤ m, x i = v := fun v hv => by
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hv
    exact ⟨i, by omega, by simp only [hx]; rw [List.getD_eq_getElem _ _ hi]⟩
  have hn0 : ∀ v, H.Adj (x 0) v → ∃ i ≤ m, x i = v := fun v hv =>
    hon v (mem_of_adj_head hmax hl rfl (hx0 ▸ hv))
  have hnm : ∀ v, H.Adj (x m) v → ∃ i ≤ m, x i = v := fun v hv =>
    hon v (mem_of_adj_last hl hmax hne (hxm ▸ hv))
  have hA : H.degree (x 0) ≤ #(nbrL H x m) := by
    rw [← card_neighborFinset_eq_degree]
    refine (card_le_card (t := (nbrL H x m).image x) fun v hv => ?_).trans card_image_le
    rw [mem_neighborFinset] at hv
    obtain ⟨i, hi, rfl⟩ := hn0 v hv
    exact mem_image.mpr ⟨i, by simp only [nbrL, mem_filter, mem_range]; exact ⟨by omega, hv⟩, rfl⟩
  have hB : H.degree (x m) ≤ #(nbrR H x m) := by
    rw [← card_neighborFinset_eq_degree]
    refine (card_le_card (t := (nbrR H x m).image x) fun v hv => ?_).trans card_image_le
    rw [mem_neighborFinset] at hv
    obtain ⟨i, hi, rfl⟩ := hnm v hv
    exact mem_image.mpr ⟨i, by simp only [nbrR, mem_filter, mem_range]; exact ⟨by omega, hv⟩, rfl⟩
  have hxm1 : H.Adj (x m) (x (m - 1)) := by
    have := hP.2 (m - 1) (by omega)
    rw [show m - 1 + 1 = m by omega] at this
    exact this.symm
  have hk0 := hdeg _ (pos_degree_of_adj H (hP.2 0 (by omega)))
  have hkm := hdeg _ (pos_degree_of_adj H hxm1)
  have hAm : #(nbrL H x m) ≤ m := by
    refine (card_le_card (t := Icc 1 m) fun i hi => ?_).trans (by simp)
    simp only [nbrL, mem_filter, mem_range] at hi
    have : i ≠ 0 := by rintro rfl; exact H.loopless.irrefl _ hi.2
    simp only [mem_Icc]
    omega
  have hm2 : 2 ≤ m := by omega
  by_cases hcross : ∃ j < m, H.Adj (x m) (x j) ∧ H.Adj (x 0) (x (j + 1))
  · -- a cycle on the whole path; its vertex set is closed
    obtain ⟨j, hjm, hj1, hj2⟩ := hcross
    have L1 := pathL_seg hP (Nat.zero_le j) hjm.le
    have L2 := (pathL_seg hP (s := j + 1) (t := m) (by omega) le_rfl).reverse
    have hc := L1.append L2 hj1.symm (fun v hv hv' => by
      obtain ⟨p, -, hp, rfl⟩ := mem_seg.mp hv
      obtain ⟨q, hq, hq', e⟩ := mem_seg.mp (List.mem_reverse.mp hv')
      have := hP.1 q (by omega) p (by omega) e
      omega)
    have hcyc := hc.isCycleList hj2.symm
    set c := seg x 0 (j + 1 - 0) ++ (seg x (j + 1) (m + 1 - (j + 1))).reverse with hcdef
    have hclen : c.length = m + 1 := by simp [c, length_seg]; omega
    have hclosed : ∀ v ∈ c, ∀ y, H.Adj v y → y ∈ c := by
      intro v hv y hvy
      by_contra hy
      obtain ⟨B, hB', hBperm⟩ := hcyc.open_at hv
      have hext : IsPathList H (y :: v :: B) :=
        ⟨List.nodup_cons.mpr ⟨fun h => hy (hBperm.mem_iff.mp h), hB'.1⟩,
          List.isChain_cons_cons.mpr ⟨hvy.symm, hB'.2⟩⟩
      have h1 := hmax _ hext
      have h2 : (v :: B).length = m + 1 := hBperm.length_eq.trans hclen
      have h3 := hlen
      simp only [List.length_cons] at h1 h2 h3
      omega
    have hck : c.length < k := hNL c hcyc (by omega)
    set C := c.toFinset
    have hCcard : #C = c.length := List.toFinset_card_of_nodup hcyc.1.1
    have hCclosed : ∀ v ∈ C, ∀ y, H.Adj v y → y ∈ C := fun v hv y hvy => by
      rw [List.mem_toFinset] at hv ⊢
      exact hclosed v hv y hvy
    have hCdeg : ∀ v ∈ C, H.degree v ≤ #C - 1 := by
      intro v hv
      rw [← card_neighborFinset_eq_degree, ← card_erase_of_mem hv]
      refine card_le_card fun y hy => ?_
      rw [mem_neighborFinset] at hy
      exact mem_erase.mpr ⟨hy.ne.symm, hCclosed v hv y hy⟩
    have hCsupp : C ⊆ support' H := by
      intro v hv
      obtain ⟨B, hB', hBperm⟩ := hcyc.open_at (List.mem_toFinset.mp hv)
      have : B ≠ [] := by
        rintro rfl
        have := hBperm.length_eq
        simp at this
        omega
      obtain ⟨y, B', rfl⟩ := List.exists_cons_of_ne_nil this
      simp only [support', mem_filter, mem_univ, true_and]
      exact pos_degree_of_adj H (List.isChain_cons_cons.mp hB'.2).1
    have hsplit := sum_degree_restrict H C
    rw [card_pairs_touching_closed H C hCclosed] at hsplit
    have hsumC : ∑ v ∈ C, H.degree v ≤ #C * (#C - 1) := by
      calc ∑ v ∈ C, H.degree v ≤ ∑ _v ∈ C, (#C - 1) := sum_le_sum hCdeg
        _ = #C * (#C - 1) := by rw [sum_const, smul_eq_mul]
    have hposC : 0 < ∑ v ∈ C, H.degree v := by
      obtain ⟨v, hv⟩ : C.Nonempty := card_pos.mp (by omega)
      exact lt_of_lt_of_le (by simpa [support'] using hCsupp hv)
        (single_le_sum (fun _ _ => Nat.zero_le _) hv)
    have hIH := ih _ (by omega) (restrict H C) rfl (hNL.mono fun x y h => h.1)
    have hsupp := card_le_card (support'_restrict_subset H C)
    rw [card_sdiff_of_subset hCsupp] at hsupp
    have hCle : #C ≤ #(support' H) := card_le_card hCsupp
    have h1 : (k - 1) * (#(support' (restrict H C)) - 1) ≤ (k - 1) * (#(support' H) - #C) :=
      Nat.mul_le_mul_left _ (by omega)
    have h2 : #C * (#C - 1) ≤ (k - 1) * (#C - 1) := Nat.mul_le_mul_right _ (by omega)
    calc ∑ x, H.degree x ≤ (k - 1) * (#(support' H) - #C) + (k - 1) * (#C - 1) := by omega
      _ = (k - 1) * (#(support' H) - 1) := by
        rw [← Nat.mul_add]
        congr 1
        omega
  push Not at hcross
  by_cases hgap : ∃ j i, j < i ∧ i ≤ m ∧ H.Adj (x 0) (x i) ∧ H.Adj (x m) (x j)
  · -- the gap cycle is too long
    obtain ⟨j, i, hji, him, hi, hj⟩ := hgap
    obtain ⟨c, hc, h3, hlenc⟩ := exists_cycleList_of_gap hP hcross hji him hi hj
    have := hNL c hc h3
    omega
  push Not at hgap
  -- the neighbours of `x 0` come before those of `x m`
  have hAne : (nbrL H x m).Nonempty := card_pos.mp (by omega)
  have hBne : (nbrR H x m).Nonempty := card_pos.mp (by omega)
  have ha := (nbrL H x m).max'_mem hAne
  have hb := (nbrR H x m).min'_mem hBne
  set a := (nbrL H x m).max' hAne
  set b := (nbrR H x m).min' hBne
  simp only [nbrL, nbrR, mem_filter, mem_range] at ha hb
  have hA' : ∀ i ≤ m, H.Adj (x 0) (x i) → i ≤ a := fun i hi h =>
    le_max' _ _ (by simp only [nbrL, mem_filter, mem_range]; exact ⟨by omega, h⟩)
  have hB' : ∀ j ≤ m, H.Adj (x m) (x j) → b ≤ j := fun j hj h =>
    min'_le _ _ (by simp only [nbrR, mem_filter, mem_range]; exact ⟨by omega, h⟩)
  have hab : a ≤ b := by
    by_contra h
    exact hgap b a (by omega) (by omega) ha.2 hb.2
  have ha0 : 0 < a := by
    rcases Nat.eq_zero_or_pos a with h | h
    · exact absurd (h ▸ ha.2) (H.loopless.irrefl _)
    · exact h
  have hbm : b < m := by
    rcases (show b ≤ m by omega).eq_or_lt with h | h
    · exact absurd (h ▸ hb.2) (H.loopless.irrefl _)
    · exact h
  by_cases hbr : ∀ w, 0 < w → w < m → ∃ s t, s < w ∧ w < t ∧ t ≤ m ∧ Bridge H x m s t
  · -- the bridge chain gives a cycle that is too long
    obtain ⟨c, hc, h3, hlenc⟩ :=
      exists_cycleList_card_of_bridges hP ha0 hab hbm hA' ha.2 hB' hb.2 hbr
    have := hNL c hc h3
    omega
  -- an inner vertex with no bridge over it: split there
  push Not at hbr
  obtain ⟨w, hw0, hwm, hno⟩ := hbr
  have hno' : ∀ s t, s < w → w < t → t ≤ m → ¬ Bridge H x m s t :=
    fun s t h1 h2 h3 => hno s t h1 h2 h3
  set L := univ.filter fun v => Left H x m w v
  have hmemL : ∀ v, v ∈ L ↔ Left H x m w v := fun v => by simp [L]
  have hLclosed : ∀ v ∈ L, ∀ y, H.Adj v y → y ∈ L ∨ y = x w := by
    intro v hv y h
    by_cases hy : y = x w
    · exact Or.inr hy
    · exact Or.inl ((hmemL y).mpr (Left.of_adj hwm.le hno' ((hmemL v).mp hv) h hy))
  have hnotL : ∀ i, w ≤ i → i ≤ m → x i ∉ L := by
    intro i h1 h2 h
    rcases (hmemL _).mp h with ⟨i', hi', e⟩ | ⟨s, -, hh⟩
    · have := hP.1 i' (by omega) i h2 e
      omega
    · exact hh.offP i h2 rfl
  have hLsupp : L ⊆ support' H := by
    intro v hv
    simp only [support', mem_filter, mem_univ, true_and]
    rcases (hmemL v).mp hv with ⟨i, hi, rfl⟩ | ⟨s, -, y, hy, -, hr⟩
    · exact pos_degree_of_adj H (hP.2 i (by omega))
    · obtain ⟨p⟩ := hr.symm
      cases p with
      | nil => exact pos_degree_of_adj H hy.symm
      | cons h _ => exact pos_degree_of_adj H h.1
  have hxwL : x w ∉ L := hnotL w le_rfl hwm.le
  have hxw : x w ∈ support' H := by
    simp only [support', mem_filter, mem_univ, true_and]
    exact pos_degree_of_adj H (hP.2 w hwm)
  have hsplit := sum_degree_split H L
  have hTpos : 0 < ∑ v, (touch H L).degree v := by
    have h := hP.2 (w - 1) (by omega)
    rw [show w - 1 + 1 = w by omega] at h
    exact pos_sum_degree (H := touch H L) ⟨h, Or.inl ((hmemL _).mpr (Or.inl ⟨w - 1, by omega, rfl⟩))⟩
  have hRpos : 0 < ∑ v, (restrict H L).degree v :=
    pos_sum_degree (H := restrict H L) ⟨hP.2 w hwm, hxwL, hnotL (w + 1) (by omega) (by omega)⟩
  have hIHT := ih _ (by omega) (touch H L) rfl (hNL.mono fun x y h => h.1)
  have hIHR := ih _ (by omega) (restrict H L) rfl (hNL.mono fun x y h => h.1)
  have hsuppT : support' (touch H L) ⊆ insert (x w) L := by
    intro v hv
    simp only [support', mem_filter, mem_univ, true_and] at hv
    obtain ⟨y, hy⟩ := (touch H L).degree_pos_iff_exists_adj v |>.mp hv
    rcases hy.2 with h | h
    · exact mem_insert_of_mem h
    · rcases hLclosed y h v hy.1.symm with h' | h'
      · exact mem_insert_of_mem h'
      · exact h' ▸ mem_insert_self _ _
  have hTcard : #(support' (touch H L)) ≤ #L + 1 :=
    (card_le_card hsuppT).trans (card_insert_le _ _)
  have hRcard := card_le_card (support'_restrict_subset H L)
  rw [card_sdiff_of_subset hLsupp] at hRcard
  have hLlt : #L + 1 ≤ #(support' H) := by
    have := card_le_card (insert_subset hxw hLsupp)
    rwa [card_insert_of_notMem hxwL] at this
  have h1 : (k - 1) * (#(support' (restrict H L)) - 1) ≤ (k - 1) * (#(support' H) - #L - 1) :=
    Nat.mul_le_mul_left _ (by omega)
  have h2 : (k - 1) * (#(support' (touch H L)) - 1) ≤ (k - 1) * #L :=
    Nat.mul_le_mul_left _ (by omega)
  calc ∑ x, H.degree x ≤ (k - 1) * (#(support' H) - #L - 1) + (k - 1) * #L := by omega
    _ = (k - 1) * (#(support' H) - 1) := by
      rw [← Nat.mul_add]
      congr 1
      omega

/-- A cycle has at most as many edges as there are vertices. -/
lemma length_le_of_isCycle {W : Type*} [Fintype W] {G : SimpleGraph W} {u : W} {p : G.Walk u u}
    (hp : p.IsCycle) : p.length ≤ Fintype.card W := by
  classical
  have h1 := hp.support_nodup.length_le_card
  have h2 := p.length_support
  rw [← Walk.cons_tail_support] at h2
  simp only [List.length_cons] at h2
  omega

end GraphClassics.ErdosGallaiCycle

open GraphClassics.ErdosGallaiCycle GraphClassics.ErdosGallai GraphClassics.Ore Finset in
/-- **Erdős–Gallai theorem for cycles** (1959): a finite graph on `n` vertices with no cycle of
length at least `k` (`k ≥ 3`) has at most `(k - 1)(n - 1) / 2` edges. -/
theorem SimpleGraph.two_mul_card_edgeFinset_le_of_forall_isCycle_length_lt {V : Type*}
    [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) (hk : 3 ≤ k)
    (h : ∀ (u : V) (p : G.Walk u u), p.IsCycle → p.length < k) :
    2 * #G.edgeFinset ≤ (k - 1) * (Fintype.card V - 1) := by
  have hNL : NoLong G k := fun c hc h3 => by
    obtain ⟨a, p, hp, hlen⟩ := GraphClassics.DiracCycle.exists_isCycle_of_cycleList hc h3
    have := h a p hp
    omega
  rw [← G.sum_degrees_eq_twice_card_edges]
  exact (sum_degree_le k hk _ G rfl hNL).trans
    (Nat.mul_le_mul_left _ (Nat.sub_le_sub_right (card_le_univ _) 1))

open GraphClassics.ErdosGallaiCycle Finset in
/-- Equality case control: the complete graph on `n ≥ 1` vertices has no cycle of length at least
`n + 1`, and attains `2 e = ((n + 1) - 1)(n - 1)`. -/
theorem GraphClassics.ErdosGallaiCycle.complete_attains (n : ℕ) :
    (∀ (u : Fin n) (p : (⊤ : SimpleGraph (Fin n)).Walk u u), p.IsCycle → p.length < n + 1) ∧
      2 * #(⊤ : SimpleGraph (Fin n)).edgeFinset = (n + 1 - 1) * (Fintype.card (Fin n) - 1) := by
  refine ⟨fun u p hp => by have := length_le_of_isCycle hp; simp at this; omega, ?_⟩
  rw [SimpleGraph.card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin, Nat.choose_two_right,
    Nat.mul_div_cancel' (Nat.even_mul_pred_self n).two_dvd, Nat.add_sub_cancel]
