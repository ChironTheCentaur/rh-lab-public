import GraphClassics.KonigEdge

/-!
# Vizing's theorem

The edges of a finite simple graph with maximum degree `Δ` can be coloured with `Δ + 1` colours
so that edges sharing a vertex get different colours (Vizing 1964):

* `SimpleGraph.exists_edgeColoring_maxDegree_add_one`: the edge colouring, as a map
  `Sym2 V → ℕ` with values `≤ Δ` on edges.
* `SimpleGraph.lineGraph_colorable_maxDegree_add_one`: the line graph is `(Δ + 1)`-colourable.

## Proof

Colour the edges one at a time; with `Δ + 1` colours every vertex misses some colour. Fix a
missing colour `m y` at each vertex `y`. To colour `x y₀`, follow the fan `y₀, y₁, …`, where
`x yᵢ₊₁` is the edge at `x` coloured `m yᵢ`, until `m y_k` is missing at `x` or the next edge
is already in the fan, `x y_j` with `1 ≤ j < k`. Shifting the fan up to `yᵢ` (giving `x yₗ` the
colour of `x yₗ₊₁` for `l < i`) leaves `x yᵢ` uncoloured, with the same missing colours at all
other vertices. Let `α` be missing at `x` and `β = m y_k`.

* If `β` is missing at `x`, shift up to `y_k` and colour `x y_k` with `β`.
* Otherwise `β = m y_{j-1}`. Shift up to `y_{j-1}`. If the `α`/`β` component of `y_{j-1}` misses
  `x`, swap `α` and `β` on it and colour `x y_{j-1}` with `α`.
* If it contains `x`, the edge `x y_{j-1}` closes a cycle in the graph `H'` of `α`/`β` edges
  plus `x y_{j-1}`, which has maximum degree 2. Shifting up to `y_k` only moves the `β` edge at
  `x` to `x y_{j-1}`, so its `α`/`β` graph lies in `H'`; `y_k` has degree at most 1 there and
  cannot be reached from the cycle. So the `α`/`β` component of `y_k` misses `x`: swap on it
  and colour `x y_k` with `α`.
-/

set_option linter.unusedSectionVars false

namespace GraphClassics.Vizing

open Finset SimpleGraph GraphClassics.KonigEdge

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ### Graphs of maximum degree two -/

/-- A walk from outside `S` into `S` has an edge leaving `S`. -/
lemma exists_exit {G : SimpleGraph V} (S : Set V) :
    ∀ {a b : V} (_p : G.Walk a b), a ∉ S → b ∈ S → ∃ z ∈ S, ∃ z' ∉ S, G.Adj z z'
  | _, _, .nil, ha, hb => absurd hb ha
  | _, _, .cons (v := c) h q, ha, hb => by
    by_cases hc : c ∈ S
    · exact ⟨c, hc, _, ha, h.symm⟩
    · exact exists_exit S q hc hb

/-- If no vertex has three distinct neighbours, no vertex with at most one neighbour is
reachable from a cycle. -/
lemma not_reachable_of_isCycle {G : SimpleGraph V} {x y : V} {C : G.Walk x x} (hC : C.IsCycle)
    (h3 : ∀ z a b c, G.Adj z a → G.Adj z b → G.Adj z c → a ≠ b → a ≠ c → b ≠ c → False)
    (h1 : ∀ a b, G.Adj y a → G.Adj y b → a = b) : ¬ G.Reachable y x := by
  -- every vertex of the cycle has two distinct neighbours on the cycle
  have two : ∀ z ∈ C.support, ∃ a b, a ≠ b ∧ G.Adj z a ∧ G.Adj z b ∧ a ∈ C.support ∧
      b ∈ C.support := by
    intro z hz
    obtain ⟨a, b, hab, hset⟩ := Set.ncard_eq_two.mp (hC.ncard_neighborSet_toSubgraph_eq_two hz)
    have ha : a ∈ C.toSubgraph.neighborSet z := by rw [hset]; exact Or.inl rfl
    have hb : b ∈ C.toSubgraph.neighborSet z := by rw [hset]; exact Or.inr rfl
    rw [Subgraph.mem_neighborSet] at ha hb
    exact ⟨a, b, hab, C.toSubgraph.adj_sub ha, C.toSubgraph.adj_sub hb,
      Walk.mem_support_of_adj_toSubgraph ha.symm, Walk.mem_support_of_adj_toSubgraph hb.symm⟩
  rintro ⟨p⟩
  by_cases hy : y ∈ C.support
  · obtain ⟨a, b, hab, ha, hb, -, -⟩ := two y hy
    exact hab (h1 a b ha hb)
  · obtain ⟨z, hz, z', hz', hzz'⟩ := exists_exit {w | w ∈ C.support} p hy C.start_mem_support
    obtain ⟨a, b, hab, ha, hb, haC, hbC⟩ := two z hz
    exact h3 z a b z' ha hb hzz' hab (fun h => hz' (h ▸ haC)) (fun h => hz' (h ▸ hbC))

/-! ### Basic facts about partial colourings -/

variable {k : ℕ}

lemma proper_mono {E E' : Finset (Sym2 V)} {f : Sym2 V → ℕ} (h : E' ⊆ E) (hf : Proper E k f) :
    Proper E' k f :=
  ⟨fun e he => hf.1 e (h he), fun e he e' he' => hf.2 e (h he) e' (h he')⟩

lemma missing_mono {E E' : Finset (Sym2 V)} {f : Sym2 V → ℕ} {w : V} {c : ℕ} (h : E' ⊆ E)
    (hm : Missing E f w c) : Missing E' f w c :=
  fun e he => hm e (h he)

/-! ### Shifting one edge of a fan -/

/-- Uncolour `xb` and give `xa` its colour. -/
def shiftE (E : Finset (Sym2 V)) (x a b : V) : Finset (Sym2 V) := insert s(x, a) (E.erase s(x, b))

/-- Uncolour `xb` and give `xa` its colour. -/
def shiftF (f : Sym2 V → ℕ) (x a b : V) : Sym2 V → ℕ := Function.update f s(x, a) (f s(x, b))

variable {E : Finset (Sym2 V)} {f : Sym2 V → ℕ} {x a b : V}

lemma shift_proper (hf : Proper E k f) (ha : s(x, a) ∉ E) (hb : s(x, b) ∈ E)
    (hm : Missing E f a (f s(x, b))) : Proper (shiftE E x a b) k (shiftF f x a b) := by
  have hx : Missing (E.erase s(x, b)) f x (f s(x, b)) := by
    intro e he hxe hfe
    obtain ⟨hne, heE⟩ := mem_erase.mp he
    exact hf.2 e heE _ hb hne x hxe (Sym2.mem_mk_left _ _) hfe
  exact proper_insert (proper_mono (erase_subset _ _) hf) (hf.1 _ hb) hx
    (missing_mono (erase_subset _ _) hm) (fun h => ha (mem_of_mem_erase h))

lemma shift_mem_of_not_mem {e : Sym2 V} (he : x ∉ e) : e ∈ shiftE E x a b ↔ e ∈ E := by
  have h1 : e ≠ s(x, a) := fun h => he (h ▸ Sym2.mem_mk_left _ _)
  have h2 : e ≠ s(x, b) := fun h => he (h ▸ Sym2.mem_mk_left _ _)
  simp [shiftE, h1, h2]

lemma shiftF_of_ne {e : Sym2 V} (he : e ≠ s(x, a)) : shiftF f x a b e = f e :=
  Function.update_of_ne he _ _

lemma shift_missing_x (ha : s(x, a) ∉ E) (hb : s(x, b) ∈ E) {c : ℕ} :
    Missing (shiftE E x a b) (shiftF f x a b) x c ↔ Missing E f x c := by
  constructor
  · intro hm e he hxe
    by_cases heb : e = s(x, b)
    · subst heb
      have := hm s(x, a) (mem_insert_self _ _) (Sym2.mem_mk_left _ _)
      rwa [shiftF, Function.update_self] at this
    · have hea : e ≠ s(x, a) := fun h => ha (h ▸ he)
      have := hm e (mem_insert_of_mem (mem_erase.mpr ⟨heb, he⟩)) hxe
      rwa [shiftF_of_ne hea] at this
  · intro hm e he hxe
    rcases mem_insert.mp he with rfl | he
    · rw [shiftF, Function.update_self]
      exact hm _ hb (Sym2.mem_mk_left _ _)
    · obtain ⟨-, heE⟩ := mem_erase.mp he
      rw [shiftF_of_ne (fun h => ha (h ▸ heE))]
      exact hm e heE hxe

lemma shift_missing_of_ne {w : V} (hwx : w ≠ x) (hwa : w ≠ a) (hwb : w ≠ b) {c : ℕ} :
    Missing (shiftE E x a b) (shiftF f x a b) w c ↔ Missing E f w c := by
  have hna : ∀ e, w ∈ e → e ≠ s(x, a) := fun e hwe h => by
    rw [h, Sym2.mem_iff] at hwe; tauto
  have hnb : ∀ e, w ∈ e → e ≠ s(x, b) := fun e hwe h => by
    rw [h, Sym2.mem_iff] at hwe; tauto
  constructor
  · intro hm e he hwe
    have := hm e (mem_insert_of_mem (mem_erase.mpr ⟨hnb e hwe, he⟩)) hwe
    rwa [shiftF_of_ne (hna e hwe)] at this
  · intro hm e he hwe
    rcases mem_insert.mp he with rfl | he
    · exact absurd rfl (hna _ hwe)
    · rw [shiftF_of_ne (hna e hwe)]
      exact hm e (mem_erase.mp he).2 hwe

lemma shift_missing_b (hbx : b ≠ x) (hba : b ≠ a) {c : ℕ} (hm : Missing E f b c) :
    Missing (shiftE E x a b) (shiftF f x a b) b c := by
  intro e he hbe
  have hna : e ≠ s(x, a) := fun h => by rw [h, Sym2.mem_iff] at hbe; tauto
  rcases mem_insert.mp he with rfl | he
  · exact absurd rfl hna
  · rw [shiftF_of_ne hna]
    exact hm e (mem_erase.mp he).2 hbe

/-! ### Shifting a fan -/

/-- The colourings obtained by shifting the fan `seq 0, seq 1, …` up to `seq i`. -/
noncomputable def sh (E : Finset (Sym2 V)) (f : Sym2 V → ℕ) (x : V) (seq : ℕ → V) :
    ℕ → Finset (Sym2 V) × (Sym2 V → ℕ)
  | 0 => (E, f)
  | i + 1 => (shiftE (sh E f x seq i).1 x (seq i) (seq (i + 1)),
      shiftF (sh E f x seq i).2 x (seq i) (seq (i + 1)))

/-- What shifting the fan up to `seq i` does. -/
def Inv (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) (E : Finset (Sym2 V))
    (f : Sym2 V → ℕ) (x : V) (seq : ℕ → V) (K i : ℕ) (Ei : Finset (Sym2 V))
    (fi : Sym2 V → ℕ) : Prop :=
  Proper Ei k fi ∧ s(x, seq i) ∉ Ei ∧ Ei ⊆ G.edgeFinset ∧
  insert s(x, seq i) Ei = insert s(x, seq 0) E ∧
  (∀ e, x ∉ e → (e ∈ Ei ↔ e ∈ E) ∧ fi e = f e) ∧
  (∀ l, i < l → l ≤ K → s(x, seq l) ∈ Ei ∧ fi s(x, seq l) = f s(x, seq l)) ∧
  (∀ l < i, s(x, seq l) ∈ Ei ∧ fi s(x, seq l) = f s(x, seq (l + 1))) ∧
  (∀ c, Missing Ei fi x c ↔ Missing E f x c) ∧
  (∀ w c, (∀ l ≤ i, w ≠ seq l) → w ≠ x → (Missing Ei fi w c ↔ Missing E f w c)) ∧
  (∀ c, Missing E f (seq i) c → Missing Ei fi (seq i) c)

lemma inv_sh (G : SimpleGraph V) [DecidableRel G.Adj] {E : Finset (Sym2 V)} {f : Sym2 V → ℕ}
    {x : V} {seq : ℕ → V} {K : ℕ} (m : V → ℕ) (hf : Proper E k f) (hE : E ⊆ G.edgeFinset)
    (hm : ∀ w, Missing E f w (m w)) (h0 : s(x, seq 0) ∉ E)
    (hstep : ∀ i < K, s(x, seq (i + 1)) ∈ E ∧ f s(x, seq (i + 1)) = m (seq i))
    (hdist : ∀ i j, i < j → j ≤ K → seq i ≠ seq j) (hx : ∀ i ≤ K, seq i ≠ x)
    (hG : ∀ i ≤ K, s(x, seq i) ∈ G.edgeFinset) :
    ∀ i ≤ K, Inv G k E f x seq K i (sh E f x seq i).1 (sh E f x seq i).2 := by
  intro i
  induction i with
  | zero =>
    intro _
    refine ⟨hf, h0, hE, rfl, fun e _ => ⟨Iff.rfl, rfl⟩, fun l hl hlK => ?_, fun l hl => absurd hl
      (Nat.not_lt_zero _), fun c => Iff.rfl, fun w c _ _ => Iff.rfl, fun c h => h⟩
    obtain ⟨hl1, -⟩ := hstep (l - 1) (by omega)
    rw [Nat.sub_add_cancel hl] at hl1
    exact ⟨hl1, rfl⟩
  | succ i ih =>
    intro hiK
    obtain ⟨hp, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := ih (by omega)
    set Ei := (sh E f x seq i).1
    set fi := (sh E f x seq i).2
    change Inv G k E f x seq K (i + 1) (shiftE Ei x (seq i) (seq (i + 1)))
      (shiftF fi x (seq i) (seq (i + 1)))
    set a := seq i
    set b := seq (i + 1)
    have hab : a ≠ b := hdist i (i + 1) (by omega) hiK
    have hax : a ≠ x := hx i (by omega)
    have hbx : b ≠ x := hx (i + 1) hiK
    have hsab : s(x, a) ≠ s(x, b) := fun h => hab (Sym2.congr_right.mp h)
    obtain ⟨hbE, hfb⟩ := h6 (i + 1) (by omega) hiK
    have hmb : fi s(x, b) = m a := by rw [hfb]; exact (hstep i (by omega)).2
    have hmiss : Missing Ei fi a (fi s(x, b)) := by rw [hmb]; exact h10 _ (hm a)
    refine ⟨shift_proper hp h2 hbE hmiss, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro h
      rcases mem_insert.mp h with h | h
      · exact hsab h.symm
      · exact (mem_erase.mp h).1 rfl
    · exact insert_subset (hG i (by omega)) ((erase_subset _ _).trans h3)
    · rw [shiftE, insert_comm, insert_erase hbE, h4]
    · intro e hxe
      have hea : e ≠ s(x, a) := fun h => hxe (h ▸ Sym2.mem_mk_left _ _)
      rw [shift_mem_of_not_mem hxe, shiftF_of_ne hea]
      exact h5 e hxe
    · intro l hl hlK
      have hla : seq l ≠ a := (hdist i l (by omega) hlK).symm
      have hlb : seq l ≠ b := (hdist (i + 1) l hl hlK).symm
      have hne_a : s(x, seq l) ≠ s(x, a) := fun h => hla (Sym2.congr_right.mp h)
      have hne_b : s(x, seq l) ≠ s(x, b) := fun h => hlb (Sym2.congr_right.mp h)
      obtain ⟨hmem, hval⟩ := h6 l (by omega) hlK
      exact ⟨mem_insert_of_mem (mem_erase.mpr ⟨hne_b, hmem⟩), by rw [shiftF_of_ne hne_a, hval]⟩
    · intro l hl
      rcases Nat.lt_succ_iff_lt_or_eq.mp hl with hl | rfl
      · have hla : seq l ≠ a := hdist l i hl (by omega)
        have hlb : seq l ≠ b := hdist l (i + 1) (by omega) hiK
        have hne_a : s(x, seq l) ≠ s(x, a) := fun h => hla (Sym2.congr_right.mp h)
        have hne_b : s(x, seq l) ≠ s(x, b) := fun h => hlb (Sym2.congr_right.mp h)
        obtain ⟨hmem, hval⟩ := h7 l hl
        exact ⟨mem_insert_of_mem (mem_erase.mpr ⟨hne_b, hmem⟩), by rw [shiftF_of_ne hne_a, hval]⟩
      · exact ⟨mem_insert_self _ _, by rw [shiftF, Function.update_self, hfb]⟩
    · intro c
      rw [shift_missing_x h2 hbE, h8]
    · intro w c hw hwx
      rw [shift_missing_of_ne hwx (hw i (by omega)) (hw (i + 1) le_rfl)]
      exact h9 w c (fun l hl => hw l (by omega)) hwx
    · intro c hc
      refine shift_missing_b hbx hab.symm ?_
      exact (h9 b c (fun l hl => (hdist l (i + 1) (by omega) hiK).symm) hbx).mpr hc

/-! ### One more edge -/

lemma reachable_of_mem_comp {E : Finset (Sym2 V)} {f : Sym2 V → ℕ} {α β : ℕ} {v u : V}
    (h : u ∈ Comp E f α β v) : (H E f α β).Reachable v u := by
  induction h with
  | refl => exact Reachable.refl _
  | tail _ hst ih =>
    rename_i y z _
    by_cases hyz : y = z
    · exact hyz ▸ ih
    · exact ih.trans (Adj.reachable ⟨hyz, hst⟩)

lemma card_filter_le_degree {G : SimpleGraph V} [DecidableRel G.Adj] {E : Finset (Sym2 V)}
    (hE : E ⊆ G.edgeFinset) (w : V) : #(E.filter (w ∈ ·)) ≤ G.degree w := by
  rw [← card_incidenceFinset_eq_degree]
  refine card_le_card fun e he => ?_
  obtain ⟨heE, hwe⟩ := mem_filter.mp he
  exact mem_incidenceFinset.mpr ⟨mem_edgeFinset.mp (hE heE), hwe⟩

/-- If every vertex has fewer than `k` coloured edges, a proper colouring extends to one more
edge (the fan argument). -/
lemma extend (G : SimpleGraph V) [DecidableRel G.Adj] {E : Finset (Sym2 V)} {f : Sym2 V → ℕ}
    (hf : Proper E k f) (hE : E ⊆ G.edgeFinset) (hk : ∀ w, #(E.filter (w ∈ ·)) < k) {x y₀ : V}
    (hxy : G.Adj x y₀) (hnot : s(x, y₀) ∉ E) : ∃ f', Proper (insert s(x, y₀) E) k f' := by
  classical
  choose m hmk hm using fun w => exists_missing (E := E) (f := f) (hk w)
  obtain ⟨α, hαk, hα⟩ := exists_missing (E := E) (f := f) (hk x)
  -- the fan
  let next : V → V := fun y => if h : ∃ z, s(x, z) ∈ E ∧ f s(x, z) = m y then h.choose else y
  have next_spec : ∀ y, ¬ Missing E f x (m y) → s(x, next y) ∈ E ∧ f s(x, next y) = m y := by
    intro y hy
    have h : ∃ z, s(x, z) ∈ E ∧ f s(x, z) = m y := by
      simp only [Missing, not_forall, not_not] at hy
      obtain ⟨e, he, hxe, hfe⟩ := hy
      obtain ⟨z, rfl⟩ := Sym2.mem_iff_exists.mp hxe
      exact ⟨z, he, hfe⟩
    simp only [next]
    split_ifs
    exact h.choose_spec
  let seq : ℕ → V := fun i => next^[i] y₀
  have seq_succ : ∀ i, seq (i + 1) = next (seq i) := fun i => Function.iterate_succ_apply' _ _ _
  let P : ℕ → Prop := fun i => Missing E f x (m (seq i)) ∨ ∃ j ≤ i, next (seq i) = seq j
  have dist : ∀ n, (∀ i < n, ¬ P i) → ∀ i j, i < j → j ≤ n → seq i ≠ seq j := by
    intro n hn i j hij hjn h
    apply hn (j - 1) (by omega)
    right
    refine ⟨i, by omega, ?_⟩
    rw [← seq_succ, Nat.sub_add_cancel (by omega)]
    exact h.symm
  have hex : ∃ i, P i := by
    by_contra hno
    push Not at hno
    have hd := dist (Fintype.card V) (fun i _ => hno i)
    have hinj : Set.InjOn seq (range (Fintype.card V + 1)) := by
      intro i hi j hj hij
      simp only [coe_range, Set.mem_Iio] at hi hj
      by_contra hne
      rcases lt_or_gt_of_ne hne with h | h
      · exact hd i j h (by omega) hij
      · exact hd j i h (by omega) hij.symm
    have h1 := card_image_of_injOn hinj
    have h2 := card_le_univ ((range (Fintype.card V + 1)).image seq)
    rw [h1, card_range] at h2
    omega
  set K := Nat.find hex
  have hK : P K := Nat.find_spec hex
  have hlt : ∀ i < K, ¬ P i := fun i hi => Nat.find_min hex hi
  have hstep : ∀ i < K, s(x, seq (i + 1)) ∈ E ∧ f s(x, seq (i + 1)) = m (seq i) := fun i hi => by
    rw [seq_succ]
    exact next_spec _ (fun h => hlt i hi (Or.inl h))
  have hdist := dist K hlt
  have hG : ∀ i ≤ K, s(x, seq i) ∈ G.edgeFinset := by
    intro i hi
    rcases Nat.eq_zero_or_pos i with rfl | hi0
    · exact mem_edgeFinset.mpr hxy
    · have := (hstep (i - 1) (by omega)).1
      rw [Nat.sub_add_cancel hi0] at this
      exact hE this
  have hx : ∀ i ≤ K, seq i ≠ x := fun i hi h => by
    have := hG i hi
    rw [h, mem_edgeFinset, mem_edgeSet] at this
    exact G.loopless.irrefl x this
  have hinv := inv_sh G m hf hE hm hnot hstep hdist hx hG
  -- colouring the uncoloured edge of a shifted fan
  have finish : ∀ i ≤ K, ∀ (g : Sym2 V → ℕ) (γ : ℕ), γ < k → Proper (sh E f x seq i).1 k g →
      Missing (sh E f x seq i).1 g x γ → Missing (sh E f x seq i).1 g (seq i) γ →
      ∃ f', Proper (insert s(x, y₀) E) k f' := by
    intro i hi g γ hγ hg h1 h2
    obtain ⟨-, h2', -, h4, -⟩ := hinv i hi
    have := proper_insert hg hγ h1 h2 h2'
    rw [h4] at this
    exact ⟨_, this⟩
  set β := m (seq K)
  obtain ⟨hpK, h2K, h3K, h4K, h5K, h6K, h7K, h8K, h9K, h10K⟩ := hinv K le_rfl
  have hβK : Missing (sh E f x seq K).1 (sh E f x seq K).2 (seq K) β := h10K β (hm _)
  have hαK : Missing (sh E f x seq K).1 (sh E f x seq K).2 x α := (h8K α).mpr hα
  by_cases hβx : Missing E f x β
  · exact finish K le_rfl _ β (hmk _) hpK ((h8K β).mpr hβx) hβK
  obtain ⟨j, hjK, hj⟩ := hK.resolve_left hβx
  have hnext := next_spec (seq K) hβx
  rw [hj] at hnext
  have hj0 : j ≠ 0 := by rintro rfl; exact hnot hnext.1
  have hjK' : j ≠ K := by
    rintro rfl
    exact hm (seq K) _ hnext.1 (Sym2.mem_mk_right _ _) hnext.2
  set i₀ := j - 1
  have hi₀ : i₀ + 1 = j := by omega
  have hmi₀ : m (seq i₀) = β := by
    have := (hstep i₀ (by omega)).2
    rw [hi₀, hnext.2] at this
    exact this.symm
  have hαβ : α ≠ β := fun h => hα _ hnext.1 (Sym2.mem_mk_left _ _) (hnext.2.trans h.symm)
  obtain ⟨hp0, h20, h30, h40, h50, h60, h70, h80, h90, h100⟩ := hinv i₀ (by omega)
  set E₀ := (sh E f x seq i₀).1
  set f₀ := (sh E f x seq i₀).2
  have hβ0 : Missing E₀ f₀ (seq i₀) β := h100 β (hmi₀ ▸ hm _)
  have hα0 : Missing E₀ f₀ x α := (h80 α).mpr hα
  by_cases hC : x ∈ Comp E₀ f₀ α β (seq i₀)
  swap
  · exact finish i₀ (by omega) _ α hαk (swapF_proper hp0 hαk (hmk (seq K)))
      (swapF_missing_other hC hα0) (swapF_missing_self hαβ hβ0)
  -- the `α`/`β` component of `seq K` after the full shift misses `x`
  set EK := (sh E f x seq K).1
  set fK := (sh E f x seq K).2
  have hβk : β < k := hmk _
  have hnC : x ∉ Comp EK fK α β (seq K) := by
    intro hxC
    set s₀ := seq i₀
    have hs₀x : s₀ ≠ x := hx i₀ (by omega)
    have hsK : seq K ≠ s₀ := (hdist i₀ K (by omega) le_rfl).symm
    have hsKx : seq K ≠ x := hx K le_rfl
    let H' := H E₀ f₀ α β ⊔ edge x s₀
    -- the `α`/`β` graph after the full shift lies in `H'`
    have hle : H EK fK α β ≤ H' := by
      intro u w huw
      obtain ⟨huw0, hmem, hcol⟩ := huw
      by_cases hxe : x ∈ s(u, w)
      · have hcolβ : fK s(u, w) = β := hcol.resolve_left (fun h => hαK _ hmem hxe h)
        obtain ⟨hsmem, hsval⟩ := h7K i₀ (by omega)
        rw [hi₀, hnext.2] at hsval
        have heq : s(u, w) = s(x, s₀) := by
          by_contra hne
          exact hpK.2 _ hmem _ hsmem hne x hxe (Sym2.mem_mk_left _ _) (hcolβ.trans hsval.symm)
        right
        rw [edge_adj]
        refine ⟨?_, huw0⟩
        rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl ⟨h1, h2⟩
        · exact Or.inr ⟨h1, h2⟩
      · left
        refine ⟨huw0, (h50 _ hxe).1.mpr ((h5K _ hxe).1.mp hmem), ?_⟩
        rw [(h50 _ hxe).2, ← (h5K _ hxe).2]
        exact hcol
    have hR' : H'.Reachable (seq K) x := (reachable_of_mem_comp hxC).mono hle
    -- a cycle through `x` in `H'`
    obtain ⟨p⟩ := reachable_of_mem_comp hC
    have hq : p.bypass.IsPath := p.bypass_isPath
    have hadj' : H'.Adj x s₀ := by
      rw [sup_adj, edge_adj]
      exact Or.inr ⟨Or.inl ⟨rfl, rfl⟩, hs₀x.symm⟩
    have hCyc : (Walk.cons hadj' (p.bypass.mapLe le_sup_left)).IsCycle := by
      refine (Walk.cons_isCycle_iff _ _).mpr ⟨hq.mapLe _, ?_⟩
      rw [Walk.edges_mapLe_eq_edges]
      intro hmem
      exact h20 (p.bypass.adj_of_mem_edges hmem).2.1
    -- degree bounds in `H'`
    have hcases : ∀ z n, H'.Adj z n → (edge x s₀).Adj z n ∨
        ((H E₀ f₀ α β).Adj z n ∧ f₀ s(z, n) = α) ∨ ((H E₀ f₀ α β).Adj z n ∧ f₀ s(z, n) = β) := by
      intro z n hzn
      rcases (sup_adj _ _ _ _).mp hzn with h | h
      · rcases h.2.2 with hc | hc
        · exact Or.inr (Or.inl ⟨h, hc⟩)
        · exact Or.inr (Or.inr ⟨h, hc⟩)
      · exact Or.inl h
    have sp_sp : ∀ z a b, (edge x s₀).Adj z a → (edge x s₀).Adj z b → a = b := by
      intro z a b ha hb
      rw [edge_adj] at ha hb
      rcases ha with ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, -⟩ <;> rcases hb with ⟨⟨h, rfl⟩ | ⟨h, rfl⟩, -⟩
      · rfl
      · exact absurd h.symm hs₀x
      · exact absurd h hs₀x
      · rfl
    have col_col : ∀ z a b c, a ≠ b → ((H E₀ f₀ α β).Adj z a ∧ f₀ s(z, a) = c) →
        ((H E₀ f₀ α β).Adj z b ∧ f₀ s(z, b) = c) → False := by
      intro z a b c hab ha hb
      exact hp0.2 _ ha.1.2.1 _ hb.1.2.1 (fun h => hab (Sym2.congr_right.mp h)) z
        (Sym2.mem_mk_left _ _) (Sym2.mem_mk_left _ _) (ha.2.trans hb.2.symm)
    have mixed : ∀ z a b c, (edge x s₀).Adj z a → ((H E₀ f₀ α β).Adj z b ∧ f₀ s(z, b) = α) →
        ((H E₀ f₀ α β).Adj z c ∧ f₀ s(z, c) = β) → False := by
      intro z a b c ha hb hc
      rw [edge_adj] at ha
      rcases ha with ⟨⟨rfl, -⟩ | ⟨rfl, -⟩, -⟩
      · exact hα0 _ hb.1.2.1 (Sym2.mem_mk_left _ _) hb.2
      · exact hβ0 _ hc.1.2.1 (Sym2.mem_mk_left _ _) hc.2
    have h3 : ∀ z a b c, H'.Adj z a → H'.Adj z b → H'.Adj z c → a ≠ b → a ≠ c → b ≠ c →
        False := by
      intro z a b c ha hb hc hab hac hbc
      rcases hcases z a ha with h1 | h1 | h1 <;> rcases hcases z b hb with h2 | h2 | h2 <;>
        rcases hcases z c hc with h3 | h3 | h3 <;>
        first
        | exact hab (sp_sp z a b h1 h2)
        | exact hac (sp_sp z a c h1 h3)
        | exact hbc (sp_sp z b c h2 h3)
        | exact col_col z a b _ hab h1 h2
        | exact col_col z a c _ hac h1 h3
        | exact col_col z b c _ hbc h2 h3
        | exact mixed z a b c h1 h2 h3
        | exact mixed z a c b h1 h3 h2
        | exact mixed z b a c h2 h1 h3
        | exact mixed z b c a h2 h3 h1
        | exact mixed z c a b h3 h1 h2
        | exact mixed z c b a h3 h2 h1
    have hβsK : Missing E₀ f₀ (seq K) β :=
      (h90 (seq K) β (fun l hl => (hdist l K (by omega) le_rfl).symm) hsKx).mpr (hm _)
    have h1 : ∀ a b, H'.Adj (seq K) a → H'.Adj (seq K) b → a = b := by
      have hα' : ∀ n, H'.Adj (seq K) n → (H E₀ f₀ α β).Adj (seq K) n ∧ f₀ s(seq K, n) = α := by
        intro n hn
        rcases hcases _ n hn with h | h | h
        · rw [edge_adj] at h
          rcases h with ⟨⟨h, -⟩ | ⟨h, -⟩, -⟩
          · exact absurd h hsKx
          · exact absurd h hsK
        · exact h
        · exact absurd h.2 (hβsK _ h.1.2.1 (Sym2.mem_mk_left _ _))
      intro a b ha hb
      by_contra hab
      exact col_col _ a b α hab (hα' a ha) (hα' b hb)
    exact not_reachable_of_isCycle hCyc h3 h1 hR'
  exact finish K le_rfl _ α hαk (swapF_proper hpK hαk hβk) (swapF_missing_other hnC hαK)
    (swapF_missing_self hαβ hβK)

end GraphClassics.Vizing

open GraphClassics.KonigEdge GraphClassics.Vizing Finset in
/-- **Vizing's theorem**: a finite simple graph has a proper edge colouring with
`Δ + 1 = G.maxDegree + 1` colours. -/
theorem SimpleGraph.exists_edgeColoring_maxDegree_add_one {V : Type*} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∃ f : Sym2 V → ℕ, (∀ e ∈ G.edgeSet, f e < G.maxDegree + 1) ∧
      ∀ e ∈ G.edgeSet, ∀ e' ∈ G.edgeSet, e ≠ e' → ∀ x, x ∈ e → x ∈ e' → f e ≠ f e' := by
  have key : ∀ E ⊆ G.edgeFinset, ∃ f, Proper E (G.maxDegree + 1) f := by
    intro E
    induction E using Finset.induction_on with
    | empty => exact fun _ => ⟨fun _ => 0, by simp [Proper]⟩
    | @insert e E heE ih =>
      intro hsub
      have hE : E ⊆ G.edgeFinset := (subset_insert _ _).trans hsub
      obtain ⟨f, hf⟩ := ih hE
      have he := hsub (mem_insert_self e E)
      obtain ⟨⟨u, v⟩, rfl⟩ := Sym2.mk_surjective e
      change s(u, v) ∈ G.edgeFinset at he
      change s(u, v) ∉ E at heE
      change ∃ f, Proper (insert s(u, v) E) _ f
      have huv : G.Adj u v := by rwa [mem_edgeFinset, mem_edgeSet] at he
      have hk : ∀ w, #(E.filter (w ∈ ·)) < G.maxDegree + 1 := fun w =>
        Nat.lt_succ_of_le ((card_filter_le_degree hE w).trans (G.degree_le_maxDegree w))
      exact extend G hf hE hk huv heE
  obtain ⟨f, hf⟩ := key G.edgeFinset subset_rfl
  refine ⟨f, fun e he => hf.1 e (mem_edgeFinset.mpr he), fun e he e' he' => ?_⟩
  exact hf.2 e (mem_edgeFinset.mpr he) e' (mem_edgeFinset.mpr he')

/-- **Vizing's theorem**, line graph form: the line graph of a finite simple graph is
`(Δ + 1)`-colourable, i.e. its chromatic index is at most `Δ + 1`. -/
theorem SimpleGraph.lineGraph_colorable_maxDegree_add_one {V : Type*} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.lineGraph.Colorable (G.maxDegree + 1) := by
  obtain ⟨f, hlt, hne⟩ := G.exists_edgeColoring_maxDegree_add_one
  refine ⟨Coloring.mk (fun e => ⟨f e.1, hlt e.1 e.2⟩) fun {e e'} hadj heq => ?_⟩
  rw [lineGraph_adj_iff_exists] at hadj
  obtain ⟨hee', x, hx, hx'⟩ := hadj
  exact hne e.1 e.2 e'.1 e'.2 (fun h => hee' (Subtype.ext h)) x hx hx' (congrArg Fin.val heq)
