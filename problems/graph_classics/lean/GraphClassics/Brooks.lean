import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-!
# Brooks' theorem

A finite connected graph that is not complete and has maximum degree `Δ ≥ 3` is `Δ`-colourable
(Brooks 1941). Stated as:

* `SimpleGraph.colorable_of_forall_degree_le_of_connected`: if `3 ≤ k`, every degree is `≤ k`,
  `G` is connected and some two distinct vertices are non-adjacent, then `G.Colorable k`.
* `SimpleGraph.colorable_maxDegree_of_connected`: the `maxDegree` form, for `G ≠ ⊤`.

(Odd cycles, the other exception in the usual statement, have `Δ = 2` and are excluded by
`3 ≤ k`.)

## Proof (Lovász 1975)

Connectivity of a vertex set `S` is used in the form `ConnOn S`: every nonempty proper subset
`T` of `S` has an edge to `S \ T`. The basic tool is greedy colouring along an order in which
every vertex sees fewer than `k` colours when it is coloured (`extend`).

* Some vertex has degree `< k`: colour greedily, finishing with that vertex.
* `G` is `k`-regular and has a cut vertex `c`: colour the two sides together with `c` separately
  (in each, `c` has degree `< k`), then swap two colours on one side so that `c` agrees.
* `G` is `k`-regular and 2-connected: find `u` with non-adjacent neighbours `v, w` such that
  `G - v - w` is connected. Give `v` and `w` the same colour and colour the rest greedily,
  finishing with `u`, which sees `v` and `w` with one colour. If `G` is 3-connected, any `u` with
  two non-adjacent neighbours works. Otherwise `G - u` has a cut vertex for some `u`; take `v`
  and `w` in two disjoint end pieces of `G - u` (pieces cut off by a cut vertex, of least size),
  which are adjacent to `u` by 2-connectivity and whose removal keeps `G - u` connected.
-/

set_option linter.unusedSectionVars false

namespace GraphClassics.Brooks

open Finset SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- `f` is a proper colouring of `G` on `S` with colours `< k`. -/
def ProperOn (G : SimpleGraph V) (S : Finset V) (k : ℕ) (f : V → ℕ) : Prop :=
  (∀ x ∈ S, f x < k) ∧ ∀ x ∈ S, ∀ y ∈ S, G.Adj x y → f x ≠ f y

/-- `S` is connected: every nonempty proper subset has an edge leaving it inside `S`. -/
def ConnOn (G : SimpleGraph V) (S : Finset V) : Prop :=
  ∀ T ⊆ S, T.Nonempty → T ≠ S → ∃ x ∈ T, ∃ y ∈ S, y ∉ T ∧ G.Adj x y

/-! ### Greedy colouring -/

/-- Greedy extension of a precolouring `f₀` of `P` to `S`, when every nonempty `T ⊆ S` has a
vertex that sees fewer than `k` colours (neighbours in `T`, plus colours on its neighbours in
`P`). -/
lemma extend {k : ℕ} {P : Finset V} {f₀ : V → ℕ} (hf₀ : ProperOn G P k f₀) :
    ∀ S : Finset V, Disjoint S P →
      (∀ T ⊆ S, T.Nonempty →
        ∃ x ∈ T, #(T.filter (G.Adj x)) + #((P.filter (G.Adj x)).image f₀) < k) →
      ∃ f, ProperOn G (S ∪ P) k f ∧ ∀ y ∈ P, f y = f₀ y := by
  intro S
  induction S using Finset.strongInduction with
  | H S ih =>
  intro hdisj hcond
  rcases S.eq_empty_or_nonempty with rfl | hS
  · exact ⟨f₀, by simpa using hf₀, fun _ _ => rfl⟩
  obtain ⟨x, hxS, hx⟩ := hcond S subset_rfl hS
  obtain ⟨f, hf, hfP⟩ := ih (S.erase x) (erase_ssubset hxS)
    (disjoint_of_subset_left (erase_subset _ _) hdisj)
    (fun T hT hTne => hcond T (hT.trans (erase_subset _ _)) hTne)
  have hxP : x ∉ P := Finset.disjoint_left.mp hdisj hxS
  set used := ((S.erase x).filter (G.Adj x)).image f ∪ (P.filter (G.Adj x)).image f₀
  have hused : #used < k := by
    refine (card_union_le _ _).trans_lt (lt_of_le_of_lt ?_ hx)
    exact Nat.add_le_add_right
      (card_image_le.trans (card_le_card (filter_subset_filter _ (erase_subset _ _)))) _
  obtain ⟨c, hck, hc⟩ : ∃ c < k, c ∉ used := by
    by_contra! hall
    have := card_le_card (fun c hc => hall c (mem_range.mp hc) : range k ⊆ used)
    rw [card_range] at this
    omega
  have hmem : ∀ t ∈ S ∪ P, t ≠ x → t ∈ S.erase x ∪ P := by
    intro t ht htx
    rcases mem_union.mp ht with h | h
    · exact mem_union_left _ (mem_erase.mpr ⟨htx, h⟩)
    · exact mem_union_right _ h
  have hcy : ∀ y ∈ S ∪ P, G.Adj x y → c ≠ f y := by
    intro y hy hxy hcy
    apply hc
    have hyx : y ≠ x := fun h => G.loopless.irrefl x (h ▸ hxy)
    rcases mem_union.mp hy with h | h
    · exact mem_union_left _
        (mem_image.mpr ⟨y, mem_filter.mpr ⟨mem_erase.mpr ⟨hyx, h⟩, hxy⟩, hcy.symm⟩)
    · exact mem_union_right _
        (mem_image.mpr ⟨y, mem_filter.mpr ⟨h, hxy⟩, (hfP y h).symm.trans hcy.symm⟩)
  refine ⟨Function.update f x c, ⟨fun z hz => ?_, fun z hz y hy hzy => ?_⟩, fun y hy => ?_⟩
  · by_cases hzx : z = x
    · subst hzx; simpa using hck
    · rw [Function.update_of_ne hzx]; exact hf.1 z (hmem z hz hzx)
  · by_cases hzx : z = x <;> by_cases hyx : y = x
    · subst hzx; subst hyx; exact absurd hzy (G.loopless.irrefl _)
    · subst hzx
      rw [Function.update_self, Function.update_of_ne hyx]
      exact hcy y hy hzy
    · subst hyx
      rw [Function.update_self, Function.update_of_ne hzx]
      exact (hcy z hz hzy.symm).symm
    · rw [Function.update_of_ne hzx, Function.update_of_ne hyx]
      exact hf.2 z (hmem z hz hzx) y (hmem y hy hyx) hzy
  · have hyx : y ≠ x := fun h => hxP (h ▸ hy)
    rw [Function.update_of_ne hyx]
    exact hfP y hy

/-- A connected set with a vertex of degree `< k` inside it is `k`-colourable. -/
lemma properOn_of_connOn {k : ℕ} (hdeg : ∀ v, G.degree v ≤ k) {S : Finset V}
    (hS : ConnOn G S) {r : V} (hr : r ∈ S) (hrk : #(S.filter (G.Adj r)) < k) :
    ∃ f, ProperOn G S k f := by
  have hf₀ : ProperOn G ∅ k (fun _ => 0) := ⟨by simp, by simp⟩
  have hcond : ∀ T ⊆ S, T.Nonempty →
      ∃ x ∈ T, #(T.filter (G.Adj x)) + #(((∅ : Finset V).filter (G.Adj x)).image
        (fun _ => (0 : ℕ))) < k := by
    intro T hT hTne
    simp only [filter_empty, image_empty, card_empty, add_zero]
    by_cases hTS : T = S
    · subst hTS; exact ⟨r, hr, hrk⟩
    · obtain ⟨x, hxT, y, hyS, hyT, hxy⟩ := hS T hT hTne hTS
      refine ⟨x, hxT, ?_⟩
      have hsub : T.filter (G.Adj x) ⊆ (G.neighborFinset x).erase y := fun z hz =>
        mem_erase.mpr ⟨fun h => hyT (h ▸ (mem_filter.mp hz).1),
          (G.mem_neighborFinset x z).mpr (mem_filter.mp hz).2⟩
      have h1 := card_le_card hsub
      rw [card_erase_of_mem ((G.mem_neighborFinset x y).mpr hxy),
        card_neighborFinset_eq_degree] at h1
      have h2 := hdeg x
      have h3 : 0 < G.degree x := (G.degree_pos_iff_exists_adj x).mpr ⟨y, hxy⟩
      omega
  obtain ⟨f, hf, -⟩ := extend hf₀ S (disjoint_empty_right _) hcond
  exact ⟨f, by simpa using hf⟩

/-- Two non-adjacent neighbours `v, w` of `u` whose removal leaves a connected graph give a
`k`-colouring. -/
lemma properOn_of_triple {k : ℕ} (hdeg : ∀ v, G.degree v ≤ k) {u v w : V}
    (huv : G.Adj u v) (huw : G.Adj u w) (hvw : v ≠ w) (hnvw : ¬ G.Adj v w)
    (hS : ConnOn G ((univ.erase v).erase w)) : ∃ f, ProperOn G univ k f := by
  set S := (univ.erase v).erase w with hSdef
  set P : Finset V := {v, w} with hPdef
  have hk : 1 ≤ k := (hdeg u).trans' ((G.degree_pos_iff_exists_adj u).mpr ⟨v, huv⟩)
  have hf₀ : ProperOn G P k (fun _ => 0) := ⟨fun _ _ => by show 0 < k; omega, fun x hx y hy hxy => by
      simp only [P, mem_insert, mem_singleton] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · exact absurd hxy (G.loopless.irrefl _)
      · exact absurd hxy hnvw
      · exact absurd hxy.symm hnvw
      · exact absurd hxy (G.loopless.irrefl _)⟩
  have hdisj : Disjoint S P := by
    rw [Finset.disjoint_left]
    intro z hz hzP
    simp only [S, P, mem_erase, mem_univ, and_true, mem_insert, mem_singleton] at hz hzP
    tauto
  have himg : ∀ x, #((P.filter (G.Adj x)).image (fun _ => (0 : ℕ))) ≤ 1 := fun x =>
    (card_le_card (image_subset_iff.mpr fun _ _ => mem_singleton_self 0)).trans
      (card_singleton 0).le
  have hcond : ∀ T ⊆ S, T.Nonempty →
      ∃ x ∈ T, #(T.filter (G.Adj x)) + #((P.filter (G.Adj x)).image (fun _ => (0 : ℕ))) < k := by
    intro T hT hTne
    by_cases hTS : T = S
    · subst hTS
      have huS : u ∈ S := by
        simp only [S, mem_erase, mem_univ, and_true]
        exact ⟨huw.ne, huv.ne⟩
      refine ⟨u, huS, ?_⟩
      have h1 : S.filter (G.Adj u) ⊆ ((G.neighborFinset u).erase v).erase w := by
        intro z hz
        simp only [S, mem_filter, mem_erase, mem_univ, and_true, mem_neighborFinset] at hz ⊢
        tauto
      have h2 := card_le_card h1
      rw [card_erase_of_mem (mem_erase.mpr ⟨hvw.symm, (G.mem_neighborFinset u w).mpr huw⟩),
        card_erase_of_mem ((G.mem_neighborFinset u v).mpr huv),
        card_neighborFinset_eq_degree] at h2
      have h3 : 2 ≤ G.degree u := by
        rw [← card_neighborFinset_eq_degree]
        have : ({v, w} : Finset V) ⊆ G.neighborFinset u := by
          intro z hz
          simp only [mem_insert, mem_singleton] at hz
          rcases hz with rfl | rfl
          · exact (G.mem_neighborFinset u z).mpr huv
          · exact (G.mem_neighborFinset u z).mpr huw
        have := card_le_card this
        rwa [card_pair hvw] at this
      have h4 := hdeg u
      have h5 := himg u
      omega
    · obtain ⟨x, hxT, y, hyS, hyT, hxy⟩ := hS T hT hTne hTS
      refine ⟨x, hxT, ?_⟩
      have hyP : y ∉ P := Finset.disjoint_left.mp hdisj hyS
      have hd1 : Disjoint (T.filter (G.Adj x)) (P.filter (G.Adj x)) :=
        disjoint_filter_filter (disjoint_of_subset_left hT hdisj)
      have hd2 : Disjoint (T.filter (G.Adj x) ∪ P.filter (G.Adj x)) {y} := by
        rw [disjoint_singleton_right, mem_union, not_or]
        exact ⟨fun h => hyT (mem_filter.mp h).1, fun h => hyP (mem_filter.mp h).1⟩
      have hsub : (T.filter (G.Adj x) ∪ P.filter (G.Adj x)) ∪ {y} ⊆ G.neighborFinset x := by
        intro z hz
        rw [mem_neighborFinset]
        rcases mem_union.mp hz with h | h
        · rcases mem_union.mp h with h | h
          · exact (mem_filter.mp h).2
          · exact (mem_filter.mp h).2
        · rw [mem_singleton] at h; exact h ▸ hxy
      have h1 := card_le_card hsub
      rw [card_union_of_disjoint hd2, card_union_of_disjoint hd1, card_singleton,
        card_neighborFinset_eq_degree] at h1
      have h2 := card_image_le (s := P.filter (G.Adj x)) (f := fun _ => (0 : ℕ))
      have h3 := hdeg x
      omega
  obtain ⟨f, hf, -⟩ := extend hf₀ S hdisj hcond
  have hSP : S ∪ P = univ := by
    ext z
    simp only [S, P, mem_union, mem_erase, mem_univ, and_true, mem_insert, mem_singleton,
      iff_true]
    tauto
  exact ⟨f, hSP ▸ hf⟩

/-! ### Connectivity lemmas -/

lemma connOn_univ_of_connected (h : G.Connected) : ConnOn G univ := by
  intro T _ hT hTU
  obtain ⟨x, hx⟩ := hT
  obtain ⟨y, hy⟩ : ∃ y, y ∉ T := by
    by_contra! h'
    exact hTU (eq_univ_of_forall h')
  obtain ⟨d, -, hd1, hd2⟩ :=
    (h.preconnected x y).some.exists_boundary_dart (T : Set V) (mem_coe.mpr hx)
      (fun h => hy (mem_coe.mp h))
  exact ⟨d.fst, mem_coe.mp hd1, d.snd, mem_univ _, fun h => hd2 (mem_coe.mpr h), d.adj⟩

/-- Adding to a connected set a vertex with a neighbour in it keeps it connected. -/
lemma connOn_insert {U : Finset V} (hU : ConnOn G U) {u z : V} (hu : u ∉ U) (hz : z ∈ U)
    (huz : G.Adj u z) : ConnOn G (insert u U) := by
  intro T hT hTne hTS
  by_cases huT : u ∈ T
  · by_cases hT' : (T.erase u).Nonempty
    · have hT'U : T.erase u ⊆ U := fun t ht => by
        rcases mem_insert.mp (hT (mem_of_mem_erase ht)) with h | h
        · exact absurd h (ne_of_mem_erase ht)
        · exact h
      have hT'ne : T.erase u ≠ U := by
        intro h
        apply hTS
        rw [← insert_erase huT, h]
      obtain ⟨x, hx, y, hy, hyT, hxy⟩ := hU _ hT'U hT' hT'ne
      refine ⟨x, mem_of_mem_erase hx, y, mem_insert_of_mem hy, fun h => hyT ?_, hxy⟩
      exact mem_erase.mpr ⟨fun e => hu (e ▸ hy), h⟩
    · have hTu : T = {u} := by
        rw [not_nonempty_iff_eq_empty] at hT'
        rw [← insert_erase huT, hT', insert_empty]
      refine ⟨u, huT, z, mem_insert_of_mem hz, ?_, huz⟩
      rw [hTu, mem_singleton]
      exact fun h => hu (h ▸ hz)
  · have hTU : T ⊆ U := fun t ht => by
      rcases mem_insert.mp (hT ht) with h | h
      · exact absurd (h ▸ ht) huT
      · exact h
    by_cases hTeq : T = U
    · subst hTeq
      exact ⟨z, hz, u, mem_insert_self _ _, huT, huz.symm⟩
    · obtain ⟨x, hx, y, hy, hyT, hxy⟩ := hU T hTU hTne hTeq
      exact ⟨x, hx, y, mem_insert_of_mem hy, hyT, hxy⟩

/-- A part `A` of a connected graph, all of whose neighbours lie in `A ∪ {c}`, is connected
together with `c`. -/
lemma connOn_insert_of_closed (hU : ConnOn G univ) {c : V} {A : Finset V} (_hcA : c ∉ A)
    (hclosed : ∀ x ∈ A, ∀ y, G.Adj x y → y ∈ insert c A) : ConnOn G (insert c A) := by
  intro T hT hTne hTS
  by_cases hcT : c ∈ T
  · set Q := insert c A \ T with hQ
    have hQne : Q.Nonempty := by
      rw [sdiff_nonempty]
      exact fun h => hTS (subset_antisymm hT h)
    have hQA : Q ⊆ A := fun z hz => by
      rcases mem_insert.mp (mem_sdiff.mp hz).1 with h | h
      · exact absurd (h ▸ hcT) (mem_sdiff.mp hz).2
      · exact h
    have hQU : Q ≠ univ := fun h => (mem_sdiff.mp (h ▸ mem_univ c : c ∈ Q)).2 hcT
    obtain ⟨x, hxQ, y, -, hyQ, hxy⟩ := hU Q (subset_univ _) hQne hQU
    have hy := hclosed x (hQA hxQ) y hxy
    refine ⟨y, ?_, x, (mem_sdiff.mp hxQ).1, (mem_sdiff.mp hxQ).2, hxy.symm⟩
    by_contra hyT
    exact hyQ (mem_sdiff.mpr ⟨hy, hyT⟩)
  · have hTA : T ⊆ A := fun z hz => by
      rcases mem_insert.mp (hT hz) with h | h
      · exact absurd (h ▸ hz) hcT
      · exact h
    have hTU : T ≠ univ := fun h => hcT (h ▸ mem_univ c)
    obtain ⟨x, hxT, y, -, hyT, hxy⟩ := hU T (subset_univ _) hTne hTU
    exact ⟨x, hxT, y, hclosed x (hTA hxT) y hxy, hyT, hxy⟩

/-- In a connected graph that is not complete, some vertex has two non-adjacent neighbours. -/
lemma exists_induced_path (hU : ConnOn G univ) (hnc : ∃ x y, x ≠ y ∧ ¬ G.Adj x y) :
    ∃ u v w, G.Adj u v ∧ G.Adj u w ∧ v ≠ w ∧ ¬ G.Adj v w := by
  by_contra h
  push Not at h
  obtain ⟨x, y, hxy, hnxy⟩ := hnc
  set T := insert x (G.neighborFinset x)
  have hcl : ∀ z ∈ T, ∀ t, G.Adj z t → t ∈ T := by
    intro z hz t hzt
    rcases mem_insert.mp hz with rfl | hz
    · exact mem_insert_of_mem ((G.mem_neighborFinset _ _).mpr hzt)
    · rw [mem_neighborFinset] at hz
      by_cases htx : t = x
      · exact htx ▸ mem_insert_self _ _
      · exact mem_insert_of_mem ((G.mem_neighborFinset _ _).mpr
          (h z x t hz.symm hzt (Ne.symm htx)))
  have hTU : T = univ := by
    by_contra hne
    obtain ⟨z, hz, t, -, htT, hzt⟩ := hU T (subset_univ _) ⟨x, mem_insert_self _ _⟩ hne
    exact htT (hcl z hz t hzt)
  have hy : y ∈ T := hTU ▸ mem_univ y
  rcases mem_insert.mp hy with h' | h'
  · exact hxy h'.symm
  · exact hnxy ((G.mem_neighborFinset _ _).mp h')

/-! ### End pieces of `G - u` -/

/-- `D` is cut off from the rest of `H` by `c`. -/
def Sep (G : SimpleGraph V) (H : Finset V) (c : V) (D : Finset V) : Prop :=
  c ∈ H ∧ D ⊆ H.erase c ∧ D.Nonempty ∧ D ≠ H.erase c ∧
    ∀ x ∈ D, ∀ y ∈ H.erase c, y ∉ D → ¬ G.Adj x y

lemma exists_sep {H : Finset V} {c : V} (hc : c ∈ H) (h : ¬ ConnOn G (H.erase c)) :
    ∃ D, Sep G H c D := by
  unfold ConnOn at h
  push Not at h
  obtain ⟨T, hT, hTne, hTS, hno⟩ := h
  exact ⟨T, hc, hT, hTne, hTS, fun x hx y hy hyT => hno x hx y hy hyT⟩

lemma exists_minimal_sep {H X : Finset V} (h : ∃ c D, Sep G H c D ∧ Disjoint D X) :
    ∃ c D, Sep G H c D ∧ Disjoint D X ∧
      ∀ c' D', Sep G H c' D' → Disjoint D' X → #D ≤ #D' := by
  classical
  let P : ℕ → Prop := fun n => ∃ c D, Sep G H c D ∧ Disjoint D X ∧ #D = n
  have hP : ∃ n, P n := by
    obtain ⟨c, D, hs, hd⟩ := h
    exact ⟨_, c, D, hs, hd, rfl⟩
  obtain ⟨c, D, hs, hd, hn⟩ := Nat.find_spec hP
  refine ⟨c, D, hs, hd, fun c' D' hs' hd' => ?_⟩
  rw [hn]
  exact Nat.find_min' hP ⟨c', D', hs', hd', rfl⟩

/-- Removing a vertex of a least end piece keeps a connected set connected. -/
lemma connOn_erase_of_minimal {H X : Finset V} (hH : ConnOn G H) {c : V} {D : Finset V}
    (hsep : Sep G H c D) (hX : Disjoint D X)
    (hmin : ∀ c' D', Sep G H c' D' → Disjoint D' X → #D ≤ #D') {v : V} (hv : v ∈ D) :
    ConnOn G (H.erase v) := by
  obtain ⟨hcH, hDH, hDne, hDne', hDcl⟩ := hsep
  have hvc : v ≠ c := (mem_erase.mp (hDH hv)).1
  have hvH : v ∈ H := (mem_erase.mp (hDH hv)).2
  have hcHv : c ∈ H.erase v := mem_erase.mpr ⟨hvc.symm, hcH⟩
  -- a closed nonempty part `Q` of `H - v` missing `c` is impossible
  have key : ∀ Q ⊆ H.erase v, Q.Nonempty → c ∉ Q →
      (∀ x ∈ Q, ∀ y ∈ H.erase v, y ∉ Q → ¬ G.Adj x y) → False := by
    intro Q hQ hQne hcQ hQcl
    -- `Q` avoids `W = H - c - D`
    have hQD : Q ⊆ D := by
      by_contra hsub
      set Y := Q.filter (· ∉ D)
      have hYne : Y.Nonempty := by
        rw [not_subset] at hsub
        obtain ⟨z, hzQ, hzD⟩ := hsub
        exact ⟨z, mem_filter.mpr ⟨hzQ, hzD⟩⟩
      have hYH : Y ⊆ H := fun z hz => mem_of_mem_erase (hQ (mem_filter.mp hz).1)
      have hYne' : Y ≠ H := fun h => hcQ (mem_filter.mp (h ▸ hcH : c ∈ Y)).1
      obtain ⟨x, hxY, y, hyH, hyY, hxy⟩ := hH Y hYH hYne hYne'
      obtain ⟨hxQ, hxD⟩ := mem_filter.mp hxY
      have hxc : x ≠ c := fun h => hcQ (h ▸ hxQ)
      have hyD : y ∉ D := fun hyD =>
        hDcl y hyD x (mem_erase.mpr ⟨hxc, mem_of_mem_erase (hQ hxQ)⟩) hxD hxy.symm
      have hyv : y ≠ v := fun h => hyD (h ▸ hv)
      have hyQ : y ∈ Q := by
        by_contra hyQ
        exact hQcl x hxQ y (mem_erase.mpr ⟨hyv, hyH⟩) hyQ hxy
      exact hyY (mem_filter.mpr ⟨hyQ, hyD⟩)
    have hvQ : v ∉ Q := fun h => (mem_erase.mp (hQ h)).1 rfl
    have hsep' : Sep G H v Q :=
      ⟨hvH, hQ, hQne, fun h => hcQ (h ▸ hcHv), fun x hx y hy hyQ => hQcl x hx y hy hyQ⟩
    have hlt : #Q < #D := card_lt_card ⟨hQD, fun h => hvQ (h hv)⟩
    have := hmin v Q hsep' (disjoint_of_subset_left hQD hX)
    omega
  intro T hT hTne hTS
  by_contra hno
  push Not at hno
  by_cases hcT : c ∈ T
  · refine key ((H.erase v) \ T) sdiff_subset ?_ (fun h => (mem_sdiff.mp h).2 hcT) ?_
    · rw [sdiff_nonempty]; exact fun h => hTS (subset_antisymm hT h)
    · intro x hx y hy hyR hxy
      have hyT : y ∈ T := by
        by_contra h
        exact hyR (mem_sdiff.mpr ⟨hy, h⟩)
      exact hno y hyT x (mem_sdiff.mp hx).1 (mem_sdiff.mp hx).2 hxy.symm
  · exact key T hT hTne hcT hno

/-- An end piece of `G - u` contains a neighbour of `u`, when `G` is 2-connected. -/
lemma exists_adj_of_sep (h2 : ∀ c, ConnOn G (univ.erase c)) {u c : V} {D : Finset V}
    (hsep : Sep G (univ.erase u) c D) : ∃ x ∈ D, G.Adj u x := by
  obtain ⟨hcH, hDH, hDne, -, hDcl⟩ := hsep
  have hcu : c ≠ u := (mem_erase.mp hcH).1
  have hDc : D ⊆ univ.erase c := fun z hz =>
    mem_erase.mpr ⟨(mem_erase.mp (hDH hz)).1, mem_univ _⟩
  have huD : u ∉ D := fun h => (mem_erase.mp (mem_of_mem_erase (hDH h))).1 rfl
  have hne : D ≠ univ.erase c := fun h => huD (h ▸ mem_erase.mpr ⟨hcu.symm, mem_univ u⟩)
  obtain ⟨x, hxD, y, hy, hyD, hxy⟩ := h2 c D hDc hDne hne
  by_cases hyu : y = u
  · exact ⟨x, hxD, hyu ▸ hxy.symm⟩
  · exact absurd hxy (hDcl x hxD y (mem_erase.mpr ⟨(mem_erase.mp hy).1,
      mem_erase.mpr ⟨hyu, mem_univ _⟩⟩) hyD)

/-- In a 2-connected graph where `G - u` has a cut vertex, `u` has two non-adjacent neighbours
whose removal leaves `G - u` connected. -/
lemma exists_triple_of_cut (h2 : ∀ c, ConnOn G (univ.erase c)) {u c₀ : V} (hc₀u : c₀ ≠ u)
    (hcut : ¬ ConnOn G ((univ.erase u).erase c₀)) :
    ∃ v w, G.Adj u v ∧ G.Adj u w ∧ v ≠ w ∧ ¬ G.Adj v w ∧
      ConnOn G (((univ.erase u).erase v).erase w) := by
  set H := univ.erase u with hHdef
  have hH : ConnOn G H := h2 u
  have hc₀H : c₀ ∈ H := mem_erase.mpr ⟨hc₀u, mem_univ _⟩
  -- first end piece
  obtain ⟨D₀, hD₀⟩ := exists_sep hc₀H hcut
  obtain ⟨c, D, hsep, -, hmin⟩ := exists_minimal_sep (G := G) (H := H) (X := ∅)
    ⟨c₀, D₀, hD₀, disjoint_empty_right _⟩
  obtain ⟨v, hvD, huv⟩ := exists_adj_of_sep h2 hsep
  have hHv : ConnOn G (H.erase v) :=
    connOn_erase_of_minimal hH hsep (disjoint_empty_right _) hmin hvD
  obtain ⟨hcH, hDH, hDne, hDne', hDcl⟩ := hsep
  -- second end piece, disjoint from `D ∪ {c}`
  set W := (H.erase c) \ D with hW
  have hsepW : Sep G H c W := by
    refine ⟨hcH, sdiff_subset, ?_, ?_, ?_⟩
    · rw [sdiff_nonempty]; exact fun h => hDne' (subset_antisymm hDH h)
    · intro h
      obtain ⟨z, hz⟩ := hDne
      have : z ∈ W := h ▸ hDH hz
      exact (mem_sdiff.mp this).2 hz
    · intro x hx y hy hyW hxy
      have hyD : y ∈ D := by
        by_contra h
        exact hyW (mem_sdiff.mpr ⟨hy, h⟩)
      exact hDcl y hyD x (mem_sdiff.mp hx).1 (mem_sdiff.mp hx).2 hxy.symm
  have hWX : Disjoint W (insert c D) := by
    rw [Finset.disjoint_left]
    intro z hz hzX
    rcases mem_insert.mp hzX with h | h
    · exact (mem_erase.mp (mem_sdiff.mp hz).1).1 h
    · exact (mem_sdiff.mp hz).2 h
  obtain ⟨c', D', hsep', hX', hmin'⟩ := exists_minimal_sep (G := G) (H := H) (X := insert c D)
    ⟨c, W, hsepW, hWX⟩
  obtain ⟨w, hwD', huw⟩ := exists_adj_of_sep h2 hsep'
  have hHw : ConnOn G (H.erase w) := connOn_erase_of_minimal hH hsep' hX' hmin' hwD'
  have hwX : w ∉ insert c D := Finset.disjoint_left.mp hX' hwD'
  have hwc : w ≠ c := fun h => hwX (h ▸ mem_insert_self _ _)
  have hwD : w ∉ D := fun h => hwX (mem_insert_of_mem h)
  have hwH : w ∈ H := mem_of_mem_erase (hsep'.2.1 hwD')
  have hwHc : w ∈ H.erase c := mem_erase.mpr ⟨hwc, hwH⟩
  have hvw : v ≠ w := fun h => hwD (h ▸ hvD)
  have hnvw : ¬ G.Adj v w := hDcl v hvD w hwHc hwD
  have hvc : v ≠ c := (mem_erase.mp (hDH hvD)).1
  refine ⟨v, w, huv, huw, hvw, hnvw, ?_⟩
  -- `H - v - w` is connected
  set U := (H.erase v).erase w with hU
  have hcU : c ∈ U := mem_erase.mpr ⟨hwc.symm, mem_erase.mpr ⟨hvc.symm, hcH⟩⟩
  -- a closed nonempty part `Q` of `U` missing `c` is impossible
  have key : ∀ Q ⊆ U, Q.Nonempty → c ∉ Q →
      (∀ x ∈ Q, ∀ y ∈ U, y ∉ Q → ¬ G.Adj x y) → False := by
    intro Q hQ hQne hcQ hQcl
    have hQH : ∀ z ∈ Q, z ∈ H := fun z hz => mem_of_mem_erase (mem_of_mem_erase (hQ hz))
    have hQv : ∀ z ∈ Q, z ≠ v := fun z hz => (mem_erase.mp (mem_of_mem_erase (hQ hz))).1
    have hQw : ∀ z ∈ Q, z ≠ w := fun z hz => (mem_erase.mp (hQ hz)).1
    obtain ⟨z, hz⟩ := hQne
    by_cases hzD : z ∈ D
    · -- the part of `Q` in `D` is closed in `H - v`
      set Q₁ := Q.filter (· ∈ D)
      have hQ₁ : Q₁ ⊆ H.erase v := fun t ht =>
        mem_erase.mpr ⟨hQv t (mem_filter.mp ht).1, hQH t (mem_filter.mp ht).1⟩
      have hne : Q₁ ≠ H.erase v := fun h => hcQ (mem_filter.mp (h ▸ mem_erase.mpr
        ⟨hvc.symm, hcH⟩ : c ∈ Q₁)).1
      obtain ⟨x, hxQ₁, y, hy, hyQ₁, hxy⟩ := hHv Q₁ hQ₁ ⟨z, mem_filter.mpr ⟨hz, hzD⟩⟩ hne
      obtain ⟨hxQ, hxD⟩ := mem_filter.mp hxQ₁
      have hyv : y ≠ v := (mem_erase.mp hy).1
      have hyH : y ∈ H := mem_of_mem_erase hy
      -- neighbours of `D` lie in `D ∪ {c}`
      have hyDc : y = c ∨ y ∈ D := by
        by_contra h
        push Not at h
        exact hDcl x hxD y (mem_erase.mpr ⟨h.1, hyH⟩) h.2 hxy
      have hyw : y ≠ w := by
        rintro rfl
        rcases hyDc with h | h
        · exact hwc h
        · exact hwD h
      have hyU : y ∈ U := mem_erase.mpr ⟨hyw, mem_erase.mpr ⟨hyv, hyH⟩⟩
      have hyQ : y ∈ Q := by
        by_contra h
        exact hQcl x hxQ y hyU h hxy
      rcases hyDc with h | h
      · exact hcQ (h ▸ hyQ)
      · exact hyQ₁ (mem_filter.mpr ⟨hyQ, h⟩)
    · -- the part of `Q` outside `D` is closed in `H - w`
      set Q₂ := Q.filter (· ∉ D)
      have hQ₂ : Q₂ ⊆ H.erase w := fun t ht =>
        mem_erase.mpr ⟨hQw t (mem_filter.mp ht).1, hQH t (mem_filter.mp ht).1⟩
      have hne : Q₂ ≠ H.erase w := fun h => hcQ (mem_filter.mp (h ▸ mem_erase.mpr
        ⟨hwc.symm, hcH⟩ : c ∈ Q₂)).1
      obtain ⟨x, hxQ₂, y, hy, hyQ₂, hxy⟩ := hHw Q₂ hQ₂ ⟨z, mem_filter.mpr ⟨hz, hzD⟩⟩ hne
      obtain ⟨hxQ, hxD⟩ := mem_filter.mp hxQ₂
      have hxc : x ≠ c := fun h => hcQ (h ▸ hxQ)
      have hyw : y ≠ w := (mem_erase.mp hy).1
      have hyH : y ∈ H := mem_of_mem_erase hy
      have hyD : y ∉ D := fun hyD =>
        hDcl y hyD x (mem_erase.mpr ⟨hxc, hQH x hxQ⟩) hxD hxy.symm
      have hyv : y ≠ v := fun h => hyD (h ▸ hvD)
      have hyU : y ∈ U := mem_erase.mpr ⟨hyw, mem_erase.mpr ⟨hyv, hyH⟩⟩
      have hyQ : y ∈ Q := by
        by_contra h
        exact hQcl x hxQ y hyU h hxy
      exact hyQ₂ (mem_filter.mpr ⟨hyQ, hyD⟩)
  intro T hT hTne hTS
  by_contra hno
  push Not at hno
  by_cases hcT : c ∈ T
  · refine key (U \ T) sdiff_subset ?_ (fun h => (mem_sdiff.mp h).2 hcT) ?_
    · rw [sdiff_nonempty]; exact fun h => hTS (subset_antisymm hT h)
    · intro x hx y hy hyR hxy
      have hyT : y ∈ T := by
        by_contra h
        exact hyR (mem_sdiff.mpr ⟨hy, h⟩)
      exact hno y hyT x (mem_sdiff.mp hx).1 (mem_sdiff.mp hx).2 hxy.symm
  · exact key T hT hTne hcT hno

lemma colorable_of_properOn {k : ℕ} {f : V → ℕ} (hf : ProperOn G univ k f) : G.Colorable k :=
  ⟨Coloring.mk (fun x => ⟨f x, hf.1 x (mem_univ _)⟩) fun {x y} h e =>
    hf.2 x (mem_univ _) y (mem_univ _) h (congrArg Fin.val e)⟩

theorem brooks {k : ℕ} (hk : 3 ≤ k) (hdeg : ∀ v, G.degree v ≤ k) (hconn : G.Connected)
    (hnc : ∃ x y, x ≠ y ∧ ¬ G.Adj x y) : ∃ f, ProperOn G univ k f := by
  have hU := connOn_univ_of_connected hconn
  -- a vertex of degree `< k`
  by_cases h1 : ∃ r, G.degree r < k
  · obtain ⟨r, hr⟩ := h1
    refine properOn_of_connOn hdeg hU (mem_univ r) ?_
    rwa [← neighborFinset_eq_filter, card_neighborFinset_eq_degree]
  push Not at h1
  have hreg : ∀ v, G.degree v = k := fun v => le_antisymm (hdeg v) (h1 v)
  -- a cut vertex
  by_cases h2 : ∃ c, ¬ ConnOn G (univ.erase c)
  · obtain ⟨c, hc⟩ := h2
    obtain ⟨A, hsep⟩ := exists_sep (mem_univ c) hc
    obtain ⟨-, hAH, hAne, hAne', hAcl⟩ := hsep
    set B := (univ.erase c) \ A with hB
    have hcA : c ∉ A := fun h => (mem_erase.mp (hAH h)).1 rfl
    have hcB : c ∉ B := fun h => (mem_erase.mp (mem_sdiff.mp h).1).1 rfl
    have hBne : B.Nonempty := by
      rw [sdiff_nonempty]; exact fun h => hAne' (subset_antisymm hAH h)
    have hAclosed : ∀ x ∈ A, ∀ y, G.Adj x y → y ∈ insert c A := by
      intro x hx y hxy
      by_cases hyc : y = c
      · exact hyc ▸ mem_insert_self _ _
      · by_contra hyA
        exact hAcl x hx y (mem_erase.mpr ⟨hyc, mem_univ _⟩)
          (fun h => hyA (mem_insert_of_mem h)) hxy
    have hBclosed : ∀ x ∈ B, ∀ y, G.Adj x y → y ∈ insert c B := by
      intro x hx y hxy
      by_cases hyc : y = c
      · exact hyc ▸ mem_insert_self _ _
      · by_cases hyA : y ∈ A
        · exact absurd hxy.symm (hAcl y hyA x (mem_sdiff.mp hx).1 (mem_sdiff.mp hx).2)
        · exact mem_insert_of_mem (mem_sdiff.mpr ⟨mem_erase.mpr ⟨hyc, mem_univ _⟩, hyA⟩)
    -- `c` has neighbours on both sides
    have hnb : ∀ S : Finset V, S.Nonempty → c ∉ S →
        (∀ x ∈ S, ∀ y, G.Adj x y → y ∈ insert c S) → ∃ x ∈ S, G.Adj c x := by
      intro S hS hcS hcl
      have hSU : S ≠ univ := fun h => hcS (h ▸ mem_univ c)
      obtain ⟨x, hx, y, -, hyS, hxy⟩ := hU S (subset_univ _) hS hSU
      rcases mem_insert.mp (hcl x hx y hxy) with h | h
      · exact ⟨x, hx, h ▸ hxy.symm⟩
      · exact absurd h hyS
    have hdegc : ∀ S T : Finset V, Disjoint S T → (∃ x ∈ T, G.Adj c x) →
        #((insert c S).filter (G.Adj c)) < k := by
      intro S T hST ⟨x, hxT, hcx⟩
      have hsub : (insert c S).filter (G.Adj c) ⊆ (G.neighborFinset c).erase x := by
        intro z hz
        obtain ⟨hzS, hcz⟩ := mem_filter.mp hz
        refine mem_erase.mpr ⟨?_, (G.mem_neighborFinset c z).mpr hcz⟩
        rintro rfl
        rcases mem_insert.mp hzS with h | h
        · exact G.loopless.irrefl _ (h ▸ hcx)
        · exact Finset.disjoint_left.mp hST h hxT
      have := card_le_card hsub
      rw [card_erase_of_mem ((G.mem_neighborFinset c x).mpr hcx),
        card_neighborFinset_eq_degree, hreg c] at this
      omega
    have hAB : Disjoint A B := disjoint_sdiff
    obtain ⟨f₁, hf₁⟩ := properOn_of_connOn hdeg (connOn_insert_of_closed hU hcA hAclosed)
      (mem_insert_self c A) (hdegc A B hAB (hnb B hBne hcB hBclosed))
    obtain ⟨f₂, hf₂⟩ := properOn_of_connOn hdeg (connOn_insert_of_closed hU hcB hBclosed)
      (mem_insert_self c B) (hdegc B A hAB.symm (hnb A hAne hcA hAclosed))
    set σ := Equiv.swap (f₁ c) (f₂ c)
    have hσk : ∀ n < k, σ n < k := by
      intro n hn
      have h₁ := hf₁.1 c (mem_insert_self _ _)
      have h₂ := hf₂.1 c (mem_insert_self _ _)
      rw [Equiv.swap_apply_def]
      split_ifs <;> omega
    have hσc : σ (f₁ c) = f₂ c := Equiv.swap_apply_left _ _
    have hnotA : ∀ z, z ∉ A → z ∈ insert c B := by
      intro z hz
      by_cases hzc : z = c
      · exact hzc ▸ mem_insert_self _ _
      · exact mem_insert_of_mem (mem_sdiff.mpr ⟨mem_erase.mpr ⟨hzc, mem_univ _⟩, hz⟩)
    refine ⟨fun z => if z ∈ A then σ (f₁ z) else f₂ z, fun z _ => ?_, fun x _ y _ hxy => ?_⟩
    · by_cases hz : z ∈ A
      · simp only [hz, ite_true]; exact hσk _ (hf₁.1 z (mem_insert_of_mem hz))
      · simp only [hz, ite_false]; exact hf₂.1 z (hnotA z hz)
    · by_cases hx : x ∈ A <;> by_cases hy : y ∈ A
      · simp only [hx, hy, ite_true]
        exact σ.injective.ne (hf₁.2 x (mem_insert_of_mem hx) y (mem_insert_of_mem hy) hxy)
      · simp only [hx, hy, ite_true, ite_false]
        have hyc : y = c := by
          rcases mem_insert.mp (hAclosed x hx y hxy) with h | h
          · exact h
          · exact absurd h hy
        subst hyc
        rw [← hσc]
        exact σ.injective.ne (hf₁.2 x (mem_insert_of_mem hx) _ (mem_insert_self _ _) hxy)
      · simp only [hx, hy, ite_true, ite_false]
        have hxc : x = c := by
          rcases mem_insert.mp (hAclosed y hy x hxy.symm) with h | h
          · exact h
          · exact absurd h hx
        subst hxc
        rw [← hσc]
        exact σ.injective.ne (hf₁.2 _ (mem_insert_self _ _) y (mem_insert_of_mem hy) hxy)
      · simp only [hx, hy, ite_false]
        exact hf₂.2 x (hnotA x hx) y (hnotA y hy) hxy
  push Not at h2
  -- `G` is 2-connected: find the triple
  by_cases h3 : ∃ u c, c ≠ u ∧ ¬ ConnOn G ((univ.erase u).erase c)
  · obtain ⟨u, c₀, hc₀u, hcut⟩ := h3
    obtain ⟨v, w, huv, huw, hvw, hnvw, hconnU⟩ := exists_triple_of_cut h2 hc₀u hcut
    -- `u` has a third neighbour
    obtain ⟨z, hz⟩ : (((G.neighborFinset u).erase v).erase w).Nonempty := by
      rw [← card_pos, card_erase_of_mem (mem_erase.mpr ⟨hvw.symm,
        (G.mem_neighborFinset u w).mpr huw⟩), card_erase_of_mem
        ((G.mem_neighborFinset u v).mpr huv), card_neighborFinset_eq_degree, hreg u]
      omega
    have hzw : z ≠ w := (mem_erase.mp hz).1
    have hzv : z ≠ v := (mem_erase.mp (mem_of_mem_erase hz)).1
    have huz : G.Adj u z := (G.mem_neighborFinset u z).mp (mem_of_mem_erase (mem_of_mem_erase hz))
    have hzU : z ∈ ((univ.erase u).erase v).erase w :=
      mem_erase.mpr ⟨hzw, mem_erase.mpr ⟨hzv, mem_erase.mpr ⟨huz.ne.symm, mem_univ _⟩⟩⟩
    have huU : u ∉ ((univ.erase u).erase v).erase w := fun h =>
      (mem_erase.mp (mem_of_mem_erase (mem_of_mem_erase h))).1 rfl
    have hconn' := connOn_insert hconnU huU hzU huz
    have heq : insert u (((univ.erase u).erase v).erase w) = (univ.erase v).erase w := by
      ext t
      simp only [mem_insert, mem_erase, mem_univ, and_true]
      constructor
      · rintro (rfl | ⟨htw, htv, -⟩)
        · exact ⟨huw.ne, huv.ne⟩
        · exact ⟨htw, htv⟩
      · rintro ⟨htw, htv⟩
        by_cases htu : t = u
        · exact Or.inl htu
        · exact Or.inr ⟨htw, htv, htu⟩
    rw [heq] at hconn'
    exact properOn_of_triple hdeg huv huw hvw hnvw hconn'
  · push Not at h3
    obtain ⟨u, v, w, huv, huw, hvw, hnvw⟩ := exists_induced_path hU hnc
    exact properOn_of_triple hdeg huv huw hvw hnvw (h3 v w hvw.symm)

end GraphClassics.Brooks

open GraphClassics.Brooks in
/-- **Brooks' theorem**: a finite connected graph with all degrees at most `k ≥ 3`, having two
distinct non-adjacent vertices (not complete), is `k`-colourable. -/
theorem SimpleGraph.colorable_of_forall_degree_le_of_connected {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ} (hk : 3 ≤ k)
    (hdeg : ∀ v, G.degree v ≤ k) (hconn : G.Connected) (hnc : ∃ x y, x ≠ y ∧ ¬ G.Adj x y) :
    G.Colorable k := by
  classical
  obtain ⟨f, hf⟩ := brooks hk hdeg hconn hnc
  exact colorable_of_properOn hf

/-- **Brooks' theorem**, `maxDegree` form: a finite connected graph that is not complete and has
maximum degree `Δ ≥ 3` is `Δ`-colourable. -/
theorem SimpleGraph.colorable_maxDegree_of_connected {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (h3 : 3 ≤ G.maxDegree) (hconn : G.Connected)
    (htop : G ≠ ⊤) : G.Colorable G.maxDegree := by
  refine G.colorable_of_forall_degree_le_of_connected h3 G.degree_le_maxDegree hconn ?_
  by_contra h
  push Not at h
  exact htop (SimpleGraph.ext (funext₂ fun x y => propext ⟨fun hxy => hxy.ne, h x y⟩))
