import GraphClassics.DiracCycle
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Operations

/-!
# Pósa's theorem on linear forests in Hamiltonian cycles

* `SimpleGraph.exists_isHamiltonianCycle_forest_le_of_ore` (Pósa 1963): if `G` has `n ≥ 3`
  vertices and `deg u + deg v ≥ n + k` for every two distinct non-adjacent vertices, then every
  linear forest `F ≤ G` (acyclic, every degree at most 2) with at most `k` edges lies on a
  Hamiltonian cycle of `G`: some Hamiltonian cycle uses every edge of `F`.
* `SimpleGraph.exists_isHamiltonianCycle_forest_le_of_dirac`: the same under
  `n + k ≤ 2 * minDegree`.

`k = 0` is Ore's theorem; `k = 1` says every edge lies on a Hamiltonian cycle.

## Proof

Hamiltonian cycles are handled as enumerations `f 0, …, f (n - 1)` of the vertices, cyclically
consecutive entries adjacent (the successor of index `i` is `sc n i`), and turned into a Mathlib
`Walk` at the end.

*Complete graph.* By induction on a vertex set `S` with `|S| ≥ 3`, there is a cyclic order of `S`
in which every edge of `F` inside `S` joins consecutive vertices. Three vertices: every pair is
consecutive. Otherwise acyclicity gives `w ∈ S` with at most one `F`-neighbour in `S` (else the
induced subgraph has minimum degree 2 and so a cycle). Order `S - w`, then insert `w` into a gap
`xy` with `xy ∉ F`: next to its `F`-neighbour `z` if it has one (one of the two gaps at `z` is
free, since `z` already has `w` as an `F`-neighbour and degree at most 2), and anywhere otherwise
(some gap is free, else every vertex of `S - w` would have two `F`-neighbours in `S - w`).

*Closure step.* Adding edges to `G` keeps the hypotheses, so by induction on the number of
non-edges it suffices to pass from `G + uv` to `G` for non-adjacent `u, v`. If the Hamiltonian
cycle of `G + uv` does not use `uv` it lies in `G`. Otherwise it is a Hamiltonian path
`u = x₀, …, x_{n-1} = v` of `G` through every edge of `F`. Among the `n - 1` gaps `i`, at least
`deg u` have `u ~ x_{i+1}` and at least `deg v` have `v ~ x_i`, so at least `k + 1` have both,
while at most `k` gaps are edges of `F`. A gap with both and `x_i x_{i+1} ∉ F` gives the cycle
`x₀, …, x_i, x_{n-1}, …, x_{i+1}`, which keeps every path edge except `x_i x_{i+1}`.
-/

set_option linter.unusedSectionVars false

namespace GraphClassics.PosaForest

open Finset SimpleGraph

/-! ### Index arithmetic on `0, …, m - 1` -/

/-- Cyclic successor of an index. -/
def sc (m i : ℕ) : ℕ := if i + 1 < m then i + 1 else 0

/-- Cyclic predecessor of an index. -/
def pd (m i : ℕ) : ℕ := if i = 0 then m - 1 else i - 1

/-- Rotation of indices by `r ≤ m`. -/
def rix (m r i : ℕ) : ℕ := if i + r < m then i + r else i + r - m

lemma sc_lt {m i : ℕ} (hm : 0 < m) : sc m i < m := by unfold sc; split_ifs <;> omega

lemma pd_lt {m i : ℕ} (hi : i < m) : pd m i < m := by unfold pd; split_ifs <;> omega

lemma sc_pd {m i : ℕ} (hi : i < m) : sc m (pd m i) = i := by
  unfold sc pd; split_ifs <;> omega

lemma sc_ne_pd {m i : ℕ} (hm : 3 ≤ m) (hi : i < m) : sc m i ≠ pd m i := by
  unfold sc pd; split_ifs <;> omega

lemma sc_ne_self {m i : ℕ} (hm : 2 ≤ m) (hi : i < m) : sc m i ≠ i := by
  unfold sc; split_ifs <;> omega

lemma rix_lt {m r i : ℕ} (hr : r ≤ m) (hi : i < m) : rix m r i < m := by
  unfold rix; split_ifs <;> omega

lemma rix_inj {m r i j : ℕ} (hi : i < m) (hj : j < m) (h : rix m r i = rix m r j) :
    i = j := by
  unfold rix at h; split_ifs at h <;> omega

lemma rix_surj {m r j : ℕ} (_hr : r ≤ m) (hj : j < m) : ∃ i < m, rix m r i = j := by
  by_cases h : r ≤ j
  · exact ⟨j - r, by omega, by unfold rix; split_ifs <;> omega⟩
  · exact ⟨j + m - r, by omega, by unfold rix; split_ifs <;> omega⟩

lemma rix_sc {m r i : ℕ} (hr : r ≤ m) (hi : i < m) : rix m r (sc m i) = sc m (rix m r i) := by
  unfold rix sc; split_ifs <;> omega

lemma rix_last {m p : ℕ} (hp : p < m) : rix m (sc m p) (m - 1) = p := by
  unfold rix sc; split_ifs <;> omega

lemma rix_zero {m p : ℕ} (hp : p < m) : rix m (sc m p) 0 = sc m p := by
  unfold rix sc; split_ifs <;> omega

lemma sc_le {m p : ℕ} (hm : 0 < m) : sc m p ≤ m := (sc_lt hm).le

/-! ### Cyclic enumerations -/

variable {V : Type*} [DecidableEq V]

/-- `f 0, …, f (m - 1)` lists the finite set `S` without repetition. -/
def IsEnum (S : Finset V) (m : ℕ) (f : ℕ → V) : Prop :=
  #S = m ∧ (∀ i < m, f i ∈ S) ∧ ∀ i < m, ∀ j < m, f i = f j → i = j

/-- The pair `ab` is cyclically consecutive in `f 0, …, f (m - 1)`. -/
def OnCyc (f : ℕ → V) (m : ℕ) (a b : V) : Prop :=
  ∃ i < m, s(a, b) = s(f i, f (sc m i))

lemma IsEnum.surj {S : Finset V} {m : ℕ} {f : ℕ → V} (hf : IsEnum S m f) {v : V} (hv : v ∈ S) :
    ∃ i < m, f i = v := by
  obtain ⟨hc, hmem, hinj⟩ := hf
  have hsub : (range m).image f ⊆ S := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
    exact hmem i (mem_range.mp hi)
  have hcard : #((range m).image f) = #S := by
    rw [card_image_of_injOn (fun i hi j hj h => hinj i (mem_range.mp hi) j (mem_range.mp hj) h),
      card_range, hc]
  have := eq_of_subset_of_card_le hsub hcard.ge
  rw [← this] at hv
  obtain ⟨i, hi, rfl⟩ := mem_image.mp hv
  exact ⟨i, mem_range.mp hi, rfl⟩

/-- Rotation of an enumeration. -/
def rot (f : ℕ → V) (m r : ℕ) (i : ℕ) : V := f (rix m r i)

lemma IsEnum.rot {S : Finset V} {m : ℕ} {f : ℕ → V} (hf : IsEnum S m f) {r : ℕ} (hr : r ≤ m) :
    IsEnum S m (PosaForest.rot f m r) :=
  ⟨hf.1, fun _ hi => hf.2.1 _ (rix_lt hr hi),
    fun _ hi _ hj h => rix_inj hi hj (hf.2.2 _ (rix_lt hr hi) _ (rix_lt hr hj) h)⟩

lemma onCyc_rot {f : ℕ → V} {m r : ℕ} (hr : r ≤ m) {a b : V} (h : OnCyc f m a b) :
    OnCyc (rot f m r) m a b := by
  obtain ⟨j, hj, he⟩ := h
  obtain ⟨i, hi, rfl⟩ := rix_surj hr hj
  exact ⟨i, hi, by simp only [rot, rix_sc hr hi, he]⟩

/-- Append `w` after the last entry. -/
def app (f : ℕ → V) (m : ℕ) (w : V) (i : ℕ) : V := if i < m then f i else w

lemma IsEnum.app {S : Finset V} {m : ℕ} {f : ℕ → V} (hf : IsEnum S m f) {w : V} (hw : w ∉ S) :
    IsEnum (insert w S) (m + 1) (PosaForest.app f m w) := by
  obtain ⟨hc, hmem, hinj⟩ := hf
  refine ⟨by rw [card_insert_of_notMem hw, hc], fun i hi => ?_, fun i hi j hj h => ?_⟩
  · unfold PosaForest.app; split_ifs with h
    · exact mem_insert_of_mem (hmem i h)
    · exact mem_insert_self _ _
  · unfold PosaForest.app at h
    split_ifs at h with h1 h2 h2
    · exact hinj i h1 j h2 h
    · exact absurd (h ▸ hmem i h1) hw
    · exact absurd (h ▸ hmem j h2) hw
    · omega

lemma app_lt {f : ℕ → V} {m i : ℕ} {w : V} (h : i < m) : app f m w i = f i := by
  simp [app, h]

lemma app_self {f : ℕ → V} {m : ℕ} {w : V} : app f m w m = w := by simp [app]

lemma sc_of_lt {m i : ℕ} (h : i + 1 < m) : sc m i = i + 1 := by simp [sc, h]

lemma sc_of_not_lt {m i : ℕ} (h : ¬ i + 1 < m) : sc m i = 0 := by simp [sc, h]

/-- After appending, a pair that was consecutive and is not the closing pair stays consecutive. -/
lemma onCyc_app {f : ℕ → V} {m : ℕ} (hm : 0 < m) {w a b : V} (h : OnCyc f m a b)
    (hne : s(a, b) ≠ s(f (m - 1), f 0)) : OnCyc (app f m w) (m + 1) a b := by
  obtain ⟨i, hi, he⟩ := h
  have hi' : i + 1 < m := by
    by_contra hc
    have : i = m - 1 := by omega
    subst this
    apply hne
    rw [he, sc_of_not_lt hc]
  refine ⟨i, by omega, ?_⟩
  rw [he, sc_of_lt hi', sc_of_lt (by omega), app_lt hi, app_lt hi']

lemma onCyc_app_last {f : ℕ → V} {m : ℕ} (hm : 0 < m) (w : V) :
    OnCyc (app f m w) (m + 1) (f (m - 1)) w := by
  refine ⟨m - 1, by omega, ?_⟩
  rw [sc_of_lt (by omega), Nat.sub_add_cancel hm, app_lt (by omega), app_self]

lemma onCyc_app_first {f : ℕ → V} {m : ℕ} (hm : 0 < m) (w : V) :
    OnCyc (app f m w) (m + 1) w (f 0) := by
  refine ⟨m, by omega, ?_⟩
  rw [sc_of_not_lt (by omega), app_self, app_lt hm]

/-! ### The complete graph -/

/-- An acyclic graph has, in every nonempty vertex set `S`, a vertex with at most one neighbour
in `S`. -/
lemma exists_le_one {F : SimpleGraph V} [DecidableRel F.Adj] (hF : F.IsAcyclic) {S : Finset V}
    (hS : S.Nonempty) :
    ∃ w ∈ S, #{z ∈ S | F.Adj w z} ≤ 1 := by
  classical
  by_contra! h
  let H := F.induce (S : Set V)
  have : Nonempty (S : Set V) := ⟨⟨hS.choose, hS.choose_spec⟩⟩
  have hdeg : ∀ x : (S : Set V), 2 ≤ H.degree x := by
    intro x
    have h1 := h x.1 x.2
    rw [← card_neighborFinset_eq_degree]
    refine le_trans h1 (le_trans (card_le_card (t := (H.neighborFinset x).map
      (Function.Embedding.subtype _)) ?_) (card_map _).le)
    intro y hy
    rw [mem_filter] at hy
    rw [mem_map]
    refine ⟨⟨y, hy.1⟩, ?_, rfl⟩
    rw [mem_neighborFinset]
    simpa [H] using hy.2
  have h2 : 2 ≤ H.minDegree := H.le_minDegree_of_forall_le_degree 2 hdeg
  obtain ⟨a, p, hp, -⟩ := H.exists_isCycle_minDegree_lt_length h2
  exact hF _ (hp.map (f := (Embedding.induce (G := F) (S : Set V)).toHom)
    (Embedding.induce (G := F) (S : Set V)).injective)

/-- In a complete graph, every vertex set `S` with `|S| ≥ 3` has a cyclic order in which every
edge of the linear forest `F` inside `S` joins consecutive vertices. -/
lemma exists_enum_complete [Fintype V] {F : SimpleGraph V} [DecidableRel F.Adj] (hF : F.IsAcyclic)
    (hdeg : ∀ v, #{z | F.Adj v z} ≤ 2) :
    ∀ (m : ℕ) (S : Finset V), #S = m → 3 ≤ m →
      ∃ f, IsEnum S m f ∧ ∀ a ∈ S, ∀ b ∈ S, F.Adj a b → OnCyc f m a b := by
  classical
  intro m
  induction m with
  | zero => intro S _ h; omega
  | succ m ih =>
    intro S hS hm
    by_cases h3 : m = 2
    · -- three vertices: every pair is consecutive
      subst h3
      obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := card_eq_three.mp hS
      let f : ℕ → V := fun i => if i = 0 then a else if i = 1 then b else c
      refine ⟨f, ⟨by simp [card_eq_three.mpr ⟨a, b, c, hab, hac, hbc, rfl⟩], ?_, ?_⟩, ?_⟩
      · intro i hi
        simp only [f]; split_ifs <;> simp
      · intro i hi j hj h
        simp only [f] at h
        split_ifs at h <;> first | omega | (subst_vars; simp_all)
      · intro x hx y hy hxy
        have hne : x ≠ y := hxy.ne
        simp only [mem_insert, mem_singleton] at hx hy
        rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
          first
          | exact absurd rfl hne
          | (refine ⟨0, by omega, ?_⟩; simp [f, sc]; done)
          | (refine ⟨1, by omega, ?_⟩; simp [f, sc]; done)
          | (refine ⟨2, by omega, ?_⟩; simp [f, sc])
    have hm3 : 3 ≤ m := by omega
    obtain ⟨w, hwS, hw1⟩ := exists_le_one hF (S := S) (card_pos.mp (by omega))
    set S' := S.erase w with hS'
    have hS'card : #S' = m := by rw [card_erase_of_mem hwS, hS]; rfl
    have hwS' : w ∉ S' := notMem_erase w S
    obtain ⟨f, hf, hcov⟩ := ih S' hS'card hm3
    have hm0 : 0 < m := by omega
    -- a gap `p` of `f` that is not an `F`-edge and contains every `F`-neighbour of `w` in `S`
    obtain ⟨p, hp, hpF, hpw⟩ : ∃ p < m, ¬ F.Adj (f p) (f (sc m p)) ∧
        ∀ b ∈ S, F.Adj w b → b = f p ∨ b = f (sc m p) := by
      by_cases hz : ∃ z ∈ S, F.Adj w z
      · obtain ⟨z, hzS, hwz⟩ := hz
        have hzS' : z ∈ S' := mem_erase.mpr ⟨hwz.ne.symm, hzS⟩
        obtain ⟨j, hj, rfl⟩ := hf.surj hzS'
        have huniq : ∀ b ∈ S, F.Adj w b → b = f j := by
          intro b hb hwb
          by_contra hbz
          have : ({b, f j} : Finset V) ⊆ {z ∈ S | F.Adj w z} := by
            intro x hx
            simp only [mem_insert, mem_singleton] at hx
            rcases hx with rfl | rfl <;> simp_all
          have := card_le_card this
          rw [card_pair hbz] at this
          omega
        -- one of the two gaps at `f j` is free
        by_cases h1 : F.Adj (f j) (f (sc m j))
        · refine ⟨pd m j, pd_lt hj, ?_, ?_⟩
          · rw [sc_pd hj]
            intro h2
            have hsub : ({w, f (sc m j), f (pd m j)} : Finset V) ⊆ ({z | F.Adj (f j) z} : Finset V) := by
              intro x hx
              simp only [mem_insert, mem_singleton] at hx
              rcases hx with rfl | rfl | rfl
              · simpa using hwz.symm
              · simpa using h1
              · simpa using h2.symm
            have hne1 : w ≠ f (sc m j) := fun h => hwS' (h ▸ hf.2.1 _ (sc_lt hm0))
            have hne2 : w ≠ f (pd m j) := fun h => hwS' (h ▸ hf.2.1 _ (pd_lt hj))
            have hne3 : f (sc m j) ≠ f (pd m j) := fun h =>
              sc_ne_pd hm3 hj (hf.2.2 _ (sc_lt hm0) _ (pd_lt hj) h)
            have := card_le_card hsub
            rw [card_insert_of_notMem (by simp [hne1, hne2]), card_pair hne3] at this
            have := hdeg (f j)
            omega
          · intro b hb hwb
            right; rw [sc_pd hj]; exact huniq b hb hwb
        · exact ⟨j, hj, h1, fun b hb hwb => Or.inl (huniq b hb hwb)⟩
      · push Not at hz
        by_contra! hall
        have hall' : ∀ p < m, F.Adj (f p) (f (sc m p)) := by
          intro p hp
          by_contra hc
          obtain ⟨b, hb, hwb, -⟩ := hall p hp hc
          exact hz b hb hwb
        obtain ⟨x, hxS', hx1⟩ := exists_le_one hF (S := S') (card_pos.mp (by omega))
        obtain ⟨i, hi, rfl⟩ := hf.surj hxS'
        have hsub : ({f (sc m i), f (pd m i)} : Finset V) ⊆ {z ∈ S' | F.Adj (f i) z} := by
          intro y hy
          simp only [mem_insert, mem_singleton] at hy
          rcases hy with rfl | rfl
          · simp only [mem_filter]
            exact ⟨hf.2.1 _ (sc_lt hm0), hall' i hi⟩
          · simp only [mem_filter]
            refine ⟨hf.2.1 _ (pd_lt hi), ?_⟩
            have := hall' (pd m i) (pd_lt hi)
            rw [sc_pd hi] at this
            exact this.symm
        have hne : f (sc m i) ≠ f (pd m i) := fun h =>
          sc_ne_pd hm3 hi (hf.2.2 _ (sc_lt hm0) _ (pd_lt hi) h)
        have := card_le_card hsub
        rw [card_pair hne] at this
        omega
    -- rotate so that the gap `p` closes the cycle, then append `w`
    set r := sc m p
    have hr : r ≤ m := sc_le hm0
    set g := rot f m r
    have hg : IsEnum S' m g := hf.rot hr
    have hlast : g (m - 1) = f p := by simp only [g, rot, r, rix_last hp]
    have hfirst : g 0 = f (sc m p) := by simp only [g, rot, r, rix_zero hp]
    have hS'' : insert w S' = S := insert_erase hwS
    refine ⟨app g m w, hS'' ▸ hg.app hwS', ?_⟩
    intro a ha b hb hab
    by_cases haw : a = w
    · subst haw
      rcases hpw b hb hab with rfl | rfl
      · rw [← hlast, OnCyc, Sym2.eq_swap]; exact onCyc_app_last hm0 _
      · rw [← hfirst]; exact onCyc_app_first hm0 _
    by_cases hbw : b = w
    · subst hbw
      rcases hpw a ha hab.symm with rfl | rfl
      · rw [← hlast]; exact onCyc_app_last hm0 _
      · rw [← hfirst, OnCyc, Sym2.eq_swap]; exact onCyc_app_first hm0 _
    have haS' : a ∈ S' := mem_erase.mpr ⟨haw, ha⟩
    have hbS' : b ∈ S' := mem_erase.mpr ⟨hbw, hb⟩
    refine onCyc_app hm0 (onCyc_rot hr (hcov a haS' b hbS' hab)) ?_
    rw [hlast, hfirst]
    intro he
    rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hpF hab
    · exact hpF hab.symm

/-! ### Hamiltonian cycles as enumerations -/

variable [Fintype V]

/-- `f 0, …, f (n - 1)` is a Hamiltonian cycle of `G`. -/
def IsHam (G : SimpleGraph V) (f : ℕ → V) : Prop :=
  IsEnum univ (Fintype.card V) f ∧
    ∀ i < Fintype.card V, G.Adj (f i) (f (sc (Fintype.card V) i))

lemma adj_of_sym2_eq {F : SimpleGraph V} {a b c d : V} (h : s(a, b) = s(c, d)) (hab : F.Adj a b) :
    F.Adj c d := by
  rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact hab
  · exact hab.symm

/-- The crossing step: a Hamiltonian path `x 0, …, x (n - 1)` of `G` through every edge of `F`,
with ends of degree sum at least `n + k`, closes into a Hamiltonian cycle of `G`
through every edge of `F`, provided `F` has at most `k` edges. -/
lemma exists_isHam_of_path {G F : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel F.Adj]
    {k : ℕ} (hk : #F.edgeFinset ≤ k) {x : ℕ → V}
    (hx : IsEnum univ (Fintype.card V) x) (hn : 3 ≤ Fintype.card V)
    (hpath : ∀ i, i + 1 < Fintype.card V → G.Adj (x i) (x (i + 1)))
    (hdeg : Fintype.card V + k ≤ G.degree (x 0) + G.degree (x (Fintype.card V - 1)))
    (hcov : ∀ a b, F.Adj a b → ∃ i, i + 1 < Fintype.card V ∧ s(a, b) = s(x i, x (i + 1))) :
    ∃ g, IsHam G g ∧ ∀ a b, F.Adj a b → OnCyc g (Fintype.card V) a b := by
  set n := Fintype.card V with hn_def
  set A := (range (n - 1)).filter fun i => G.Adj (x 0) (x (i + 1))
  set B := (range (n - 1)).filter fun i => G.Adj (x (n - 1)) (x i)
  set Bad := (range (n - 1)).filter fun i => F.Adj (x i) (x (i + 1))
  have hA : G.degree (x 0) ≤ #A := by
    rw [← card_neighborFinset_eq_degree]
    refine (card_le_card (t := A.image fun i => x (i + 1)) fun y hy => ?_).trans card_image_le
    rw [mem_neighborFinset] at hy
    obtain ⟨j, hj, rfl⟩ := hx.surj (mem_univ y)
    have hj0 : j ≠ 0 := by rintro rfl; exact G.loopless.irrefl _ hy
    refine mem_image.mpr ⟨j - 1, ?_, by rw [Nat.sub_add_cancel (by omega)]⟩
    simp only [A, mem_filter, mem_range]
    exact ⟨by omega, by rwa [Nat.sub_add_cancel (by omega)]⟩
  have hB : G.degree (x (n - 1)) ≤ #B := by
    rw [← card_neighborFinset_eq_degree]
    refine (card_le_card (t := B.image fun i => x i) fun y hy => ?_).trans card_image_le
    rw [mem_neighborFinset] at hy
    obtain ⟨j, hj, rfl⟩ := hx.surj (mem_univ y)
    have hj0 : j ≠ n - 1 := by rintro rfl; exact G.loopless.irrefl _ hy
    refine mem_image.mpr ⟨j, ?_, rfl⟩
    simp only [B, mem_filter, mem_range]
    exact ⟨by omega, hy⟩
  have hBad : #Bad ≤ k := by
    have hinj : Set.InjOn (fun i => s(x i, x (i + 1))) Bad := by
      intro i hi j hj h
      simp only [Bad, coe_filter, mem_range, Set.mem_ofPred_eq] at hi hj
      rcases Sym2.eq_iff.mp h with ⟨h1, -⟩ | ⟨h1, h2⟩
      · exact hx.2.2 i (by omega) j (by omega) h1
      · have := hx.2.2 i (by omega) (j + 1) (by omega) h1
        have := hx.2.2 (i + 1) (by omega) j (by omega) h2
        omega
    rw [← card_image_of_injOn hinj]
    refine le_trans (card_le_card fun e he => ?_) hk
    obtain ⟨i, hi, rfl⟩ := mem_image.mp he
    rw [mem_edgeFinset, mem_edgeSet]
    exact (mem_filter.mp hi).2
  have hnsub : ¬ A ∩ B ⊆ Bad := by
    intro hsub
    have h1 := card_le_card hsub
    have h2 := card_union_add_card_inter A B
    have h3 : #(A ∪ B) ≤ n - 1 :=
      (card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))).trans (by simp)
    omega
  obtain ⟨i, hi, hiBad⟩ := not_subset.mp hnsub
  simp only [A, B, Bad, mem_inter, mem_filter, mem_range, not_and] at hi hiBad
  obtain ⟨⟨hin, hxi⟩, -, hvi⟩ := hi
  have hFi : ¬ F.Adj (x i) (x (i + 1)) := hiBad hin
  -- the cycle `x 0, …, x i, x (n - 1), …, x (i + 1)`
  let y : ℕ → V := fun j => if j ≤ i then x j else x (n + i - j)
  have hy1 : ∀ j, j ≤ i → y j = x j := fun j hj => by simp [y, hj]
  have hy2 : ∀ j, i < j → y j = x (n + i - j) := fun j hj => by
    simp [y, show ¬ j ≤ i by omega]
  have hyenum : IsEnum univ n y := by
    refine ⟨card_univ, fun _ _ => mem_univ _, fun j hj j' hj' h => ?_⟩
    by_cases h1 : j ≤ i <;> by_cases h2 : j' ≤ i
    · rw [hy1 j h1, hy1 j' h2] at h; exact hx.2.2 j (by omega) j' (by omega) h
    · rw [hy1 j h1, hy2 j' (by omega)] at h
      have := hx.2.2 j (by omega) _ (by omega) h; omega
    · rw [hy2 j (by omega), hy1 j' h2] at h
      have := hx.2.2 _ (by omega) j' (by omega) h; omega
    · rw [hy2 j (by omega), hy2 j' (by omega)] at h
      have := hx.2.2 _ (by omega) _ (by omega) h; omega
  refine ⟨y, ⟨hyenum, fun j hj => ?_⟩, fun a b hab => ?_⟩
  · by_cases hj1 : j + 1 < n
    · rw [sc_of_lt hj1]
      rcases lt_trichotomy j i with h | rfl | h
      · rw [hy1 j h.le, hy1 (j + 1) h]; exact hpath j hj1
      · rw [hy1 j le_rfl, hy2 (j + 1) (by omega), show n + j - (j + 1) = n - 1 by omega]
        exact hvi.symm
      · rw [hy2 j h, hy2 (j + 1) (by omega)]
        have := hpath (n + i - (j + 1)) (by omega)
        rw [show n + i - (j + 1) + 1 = n + i - j by omega] at this
        exact this.symm
    · rw [sc_of_not_lt hj1, hy2 j (by omega), hy1 0 (Nat.zero_le _),
        show n + i - j = i + 1 by omega]
      exact hxi.symm
  · obtain ⟨t, ht, he⟩ := hcov a b hab
    have hti : t ≠ i := by
      rintro rfl; exact hFi (adj_of_sym2_eq he hab)
    rcases lt_or_gt_of_ne hti with h | h
    · refine ⟨t, by omega, ?_⟩
      rw [sc_of_lt (by omega), hy1 t h.le, hy1 (t + 1) h, he]
    · refine ⟨n + i - t - 1, by omega, ?_⟩
      rw [sc_of_lt (by omega), hy2 _ (by omega), hy2 _ (by omega),
        show n + i - (n + i - t - 1) = t + 1 by omega,
        show n + i - (n + i - t - 1 + 1) = t by omega, he, Sym2.eq_swap]

/-- The closure step: from a Hamiltonian cycle of `G + uv` through every edge of `F` to one of
`G`, when `u, v` are non-adjacent with degree sum at least `n + k`. -/
lemma exists_isHam_of_sup {G F : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel F.Adj]
    (hFG : F ≤ G) {k : ℕ} (hk : #F.edgeFinset ≤ k) (hn : 3 ≤ Fintype.card V) {u v : V}
    (huv : u ≠ v) (hna : ¬ G.Adj u v) (hdeg : Fintype.card V + k ≤ G.degree u + G.degree v)
    {f : ℕ → V} (hf : IsHam (G ⊔ edge u v) f)
    (hcov : ∀ a b, F.Adj a b → OnCyc f (Fintype.card V) a b) :
    ∃ g, IsHam G g ∧ ∀ a b, F.Adj a b → OnCyc g (Fintype.card V) a b := by
  set n := Fintype.card V with hn_def
  have hn0 : 0 < n := by omega
  have hadj : ∀ a b, (G ⊔ edge u v).Adj a b → s(a, b) ≠ s(u, v) → G.Adj a b := by
    intro a b h hne
    rcases (sup_adj _ _ _ _).mp h with h | h
    · exact h
    · rw [edge_adj] at h
      rcases h.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact absurd rfl hne
      · exact absurd Sym2.eq_swap hne
  by_cases hp : ∃ p < n, s(u, v) = s(f p, f (sc n p))
  · obtain ⟨p, hp, huvp⟩ := hp
    set r := sc n p
    have hr : r ≤ n := sc_le hn0
    set x := rot f n r
    have hx : IsEnum univ n x := hf.1.rot hr
    have hlast : x (n - 1) = f p := by simp only [x, rot, r, rix_last hp]
    have hfirst : x 0 = f (sc n p) := by simp only [x, rot, r, rix_zero hp]
    have huvx : s(u, v) = s(x (n - 1), x 0) := by rw [hlast, hfirst, huvp]
    have hxadj : ∀ i < n, (G ⊔ edge u v).Adj (x i) (x (sc n i)) := by
      intro i hi
      have := hf.2 (rix n r i) (rix_lt hr hi)
      simp only [x, rot, rix_sc hr hi]
      exact this
    have hpath : ∀ i, i + 1 < n → G.Adj (x i) (x (i + 1)) := by
      intro i hi
      have h := hxadj i (by omega)
      rw [sc_of_lt hi] at h
      refine hadj _ _ h fun he => ?_
      rw [huvx] at he
      rcases Sym2.eq_iff.mp he with ⟨h1, -⟩ | ⟨h1, h2⟩
      · have := hx.2.2 i (by omega) (n - 1) (by omega) h1; omega
      · have := hx.2.2 i (by omega) 0 hn0 h1
        have := hx.2.2 (i + 1) hi (n - 1) (by omega) h2
        omega
    have hends : (x 0 = u ∧ x (n - 1) = v) ∨ (x 0 = v ∧ x (n - 1) = u) := by
      rcases Sym2.eq_iff.mp huvx with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inr ⟨h2.symm, h1.symm⟩
      · exact Or.inl ⟨h1.symm, h2.symm⟩
    refine exists_isHam_of_path hk hx hn hpath ?_ ?_
    · rcases hends with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2] <;> omega
    · intro a b hab
      obtain ⟨i, hi, he⟩ := onCyc_rot (r := r) hr (hcov a b hab)
      have hi1 : i + 1 < n := by
        by_contra hc
        rw [show i = n - 1 by omega, sc_of_not_lt (by omega), ← huvx] at he
        exact hna (hFG (adj_of_sym2_eq he hab))
      exact ⟨i, hi1, by rw [he, sc_of_lt hi1]⟩
  · push Not at hp
    refine ⟨f, ⟨hf.1, fun i hi => hadj _ _ (hf.2 i hi) (hp i hi).symm⟩, hcov⟩

/-- A Hamiltonian cycle given as an enumeration is a Mathlib Hamiltonian cycle with the same
edges. -/
lemma exists_walk_of_isHam {G : SimpleGraph V} {f : ℕ → V} (hf : IsHam G f)
    (hn : 3 ≤ Fintype.card V) :
    ∃ a, ∃ p : G.Walk a a, p.IsHamiltonianCycle ∧
      ∀ i < Fintype.card V, s(f i, f (sc (Fintype.card V) i)) ∈ p.edges := by
  set n := Fintype.card V with hn_def
  let h : ℕ → V := fun i => if i < n then f i else f 0
  have hh : ∀ m < n, h (m + 1) = f (sc n m) := by
    intro m hm
    by_cases h1 : m + 1 < n
    · simp [h, h1, sc_of_lt h1]
    · simp [h, h1, sc_of_not_lt h1]
  have hh0 : ∀ m < n, h m = f m := fun m hm => by simp [h, hm]
  set L := (List.range (n + 1)).map h with hL
  have hne : L ≠ [] := by simp [L]
  have hchain : L.IsChain G.Adj := by
    rw [hL, List.isChain_map, List.isChain_range_succ]
    intro m hm
    rw [Nat.succ_eq_add_one, hh m hm, hh0 m hm]
    exact hf.2 m hm
  have hhead : L.head hne = f 0 := by simp [L, h, show 0 < n by omega]
  have hlast : L.getLast hne = f 0 := by simp [L, h, List.getLast_map]
  let p : G.Walk (f 0) (f 0) := (Walk.ofSupport L hne hchain).copy hhead hlast
  have hsupp : p.support = L := by simp [p, Walk.support_ofSupport]
  have hlen : p.length = n := by simp [p, Walk.length_ofSupport, L]
  have hget : ∀ j ≤ n, p.getVert j = h j := by
    intro j hj
    rw [p.getVert_eq_support_getElem (by omega), List.getElem_of_eq hsupp]
    simp [L]
  refine ⟨f 0, p, ?_, fun i hi => ?_⟩
  · rw [Walk.isHamiltonianCycle_iff_isCycle_and_length_eq, Walk.isCycle_iff_isPath_tail_and_le_length]
    refine ⟨⟨?_, by omega⟩, hlen⟩
    have hnil : ¬ p.Nil := by
      rw [← Walk.length_eq_zero_iff, hlen]; omega
    rw [Walk.isPath_def, Walk.support_tail_of_not_nil _ hnil, hsupp, hL, List.range_succ_eq_map,
      List.map_cons, List.tail_cons, List.map_map]
    refine List.Nodup.map_on (fun a ha b hb hab => ?_) List.nodup_range
    rw [List.mem_range] at ha hb
    simp only [Function.comp_apply, Nat.succ_eq_add_one, hh a ha, hh b hb] at hab
    have := hf.1.2.2 _ (sc_lt (by omega)) _ (sc_lt (by omega)) hab
    unfold sc at this; split_ifs at this <;> omega
  · rw [Walk.mk_mem_edges_iff_exists]
    refine ⟨i, by omega, ?_⟩
    rw [hget i hi.le, hget (i + 1) hi, hh0 i hi, hh i hi]

/-- Main induction, on the number of non-adjacent pairs. -/
lemma exists_isHam_forest {F : SimpleGraph V} [DecidableRel F.Adj] (hF : F.IsAcyclic)
    (hdeg2 : ∀ v, #{z | F.Adj v z} ≤ 2) {k : ℕ} (hk : #F.edgeFinset ≤ k)
    (hn : 3 ≤ Fintype.card V) :
    ∀ (N : ℕ) (G : SimpleGraph V) [DecidableRel G.Adj],
      #{p : V × V | p.1 ≠ p.2 ∧ ¬ G.Adj p.1 p.2} = N → F ≤ G →
      (∀ u v, u ≠ v → ¬ G.Adj u v → Fintype.card V + k ≤ G.degree u + G.degree v) →
      ∃ f, IsHam G f ∧ ∀ a b, F.Adj a b → OnCyc f (Fintype.card V) a b := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro G _ hN hFG hore
  by_cases hc : ∃ u v, u ≠ v ∧ ¬ G.Adj u v
  · obtain ⟨u, v, huv, hna⟩ := hc
    classical
    set G' := G ⊔ edge u v
    have hle : G ≤ G' := le_sup_left
    have hG'uv : G'.Adj u v := (sup_adj _ _ _ _).mpr (Or.inr (by simp [edge_adj, huv]))
    have hlt : #{p : V × V | p.1 ≠ p.2 ∧ ¬ G'.Adj p.1 p.2} < N := by
      rw [← hN]
      refine card_lt_card ⟨fun p hp => ?_, fun hsub => ?_⟩
      · simp only [mem_filter, mem_univ, true_and] at hp ⊢
        exact ⟨hp.1, fun h => hp.2 (hle h)⟩
      · have : (u, v) ∈ ({p : V × V | p.1 ≠ p.2 ∧ ¬ G.Adj p.1 p.2} : Finset _) := by
          simp [huv, hna]
        have := hsub this
        simp only [mem_filter, mem_univ, true_and] at this
        exact this.2 hG'uv
    have hdegle : ∀ w, G.degree w ≤ G'.degree w := fun w => by
      rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
      exact card_le_card fun y hy => by
        rw [mem_neighborFinset] at hy ⊢; exact hle hy
    obtain ⟨f, hf, hcov⟩ := ih _ hlt G' rfl (hFG.trans hle) fun a b hab hna' => by
      have := hore a b hab fun h => hna' (hle h)
      have := hdegle a
      have := hdegle b
      omega
    exact exists_isHam_of_sup hFG hk hn huv hna (hore u v huv hna)
      (by convert hf) hcov
  · push Not at hc
    obtain ⟨f, hf, hcov⟩ := exists_enum_complete hF hdeg2 _ univ card_univ hn
    refine ⟨f, ⟨hf, fun i hi => hc _ _ fun h => ?_⟩, fun a b hab => hcov a (mem_univ _) b
      (mem_univ _) hab⟩
    exact sc_ne_self (by omega) hi (hf.2.2 _ hi _ (sc_lt (by omega)) h).symm

end GraphClassics.PosaForest

open GraphClassics.PosaForest Finset in
/-- **Pósa's theorem** (1963): if `G` has `n ≥ 3` vertices and `deg u + deg v ≥ n + k` for every
two distinct non-adjacent vertices, then every linear forest `F ≤ G` (acyclic, every degree at
most 2) with at most `k` edges lies on a Hamiltonian cycle of `G`. -/
theorem SimpleGraph.exists_isHamiltonianCycle_forest_le_of_ore {V : Type*} [Fintype V]
    [DecidableEq V] (G F : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel F.Adj]
    (hn : 3 ≤ Fintype.card V) (k : ℕ)
    (hore : ∀ u v, u ≠ v → ¬ G.Adj u v → Fintype.card V + k ≤ G.degree u + G.degree v)
    (hFG : F ≤ G) (hF : F.IsAcyclic) (hF2 : ∀ v, F.degree v ≤ 2) (hk : #F.edgeFinset ≤ k) :
    ∃ a, ∃ p : G.Walk a a, p.IsHamiltonianCycle ∧ ∀ e ∈ F.edgeSet, e ∈ p.edges := by
  have hdeg2 : ∀ v, #{z | F.Adj v z} ≤ 2 := fun v => by
    rw [← neighborFinset_eq_filter, card_neighborFinset_eq_degree]; exact hF2 v
  obtain ⟨f, hf, hcov⟩ := exists_isHam_forest hF hdeg2 hk hn _ G rfl hFG hore
  obtain ⟨a, p, hp, hedges⟩ := exists_walk_of_isHam hf hn
  refine ⟨a, p, hp, fun e he => ?_⟩
  induction e using Sym2.ind with
  | _ x y =>
  obtain ⟨i, hi, he'⟩ := hcov x y he
  rw [he']
  exact hedges i hi

/-- **Pósa's theorem, Dirac form**: if `G` has `n ≥ 3` vertices and minimum degree at least
`(n + k) / 2`, then every linear forest `F ≤ G` with at most `k` edges lies on a Hamiltonian
cycle of `G`. -/
theorem SimpleGraph.exists_isHamiltonianCycle_forest_le_of_dirac {V : Type*} [Fintype V]
    [DecidableEq V] (G F : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel F.Adj]
    (hn : 3 ≤ Fintype.card V) (k : ℕ) (hdeg : Fintype.card V + k ≤ 2 * G.minDegree)
    (hFG : F ≤ G) (hF : F.IsAcyclic) (hF2 : ∀ v, F.degree v ≤ 2)
    (hk : Finset.card F.edgeFinset ≤ k) :
    ∃ a, ∃ p : G.Walk a a, p.IsHamiltonianCycle ∧ ∀ e ∈ F.edgeSet, e ∈ p.edges :=
  G.exists_isHamiltonianCycle_forest_le_of_ore F hn k (fun u v _ _ => by
    have := G.minDegree_le_degree u
    have := G.minDegree_le_degree v
    omega) hFG hF hF2 hk
