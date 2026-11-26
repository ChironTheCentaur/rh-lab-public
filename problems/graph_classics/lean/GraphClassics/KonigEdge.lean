import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
import Mathlib.Combinatorics.SimpleGraph.LineGraph
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Logic.Relation

/-!
# Kőnig's edge-colouring theorem

The edges of a finite bipartite graph with maximum degree `Δ` can be coloured with `Δ` colours
so that edges sharing a vertex get different colours (Kőnig 1916):

* `SimpleGraph.exists_edgeColoring_of_colorable_two`: the edge colouring, as a map
  `Sym2 V → ℕ` with values `< Δ` on edges.
* `SimpleGraph.lineGraph_colorable_maxDegree_of_colorable_two`: the line graph is
  `Δ`-colourable.

## Proof

Colour the edges one at a time. To colour `uv`, pick a colour `α` missing at `u` and `β` missing
at `v` (each has fewer than `Δ` coloured edges). If `α` is missing at `v` too, use it. Otherwise
swap `α` and `β` on the `α`/`β` component of `v` (Kempe change). That component is a path from
`v` starting with an `α` edge, alternating in colour; it cannot reach `u`, because it would
arrive at `u` by a `β` edge after an even number of steps, while `u` and `v` are on different
sides. After the swap `α` is missing at both `u` and `v`.
-/

set_option linter.unusedSectionVars false

namespace GraphClassics.KonigEdge

open Finset SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- `f` colours the edges in `E` properly with colours `< k`. -/
def Proper (E : Finset (Sym2 V)) (k : ℕ) (f : Sym2 V → ℕ) : Prop :=
  (∀ e ∈ E, f e < k) ∧ ∀ e ∈ E, ∀ e' ∈ E, e ≠ e' → ∀ x, x ∈ e → x ∈ e' → f e ≠ f e'

/-- Colour `c` is not used on the edges of `E` at `x`. -/
def Missing (E : Finset (Sym2 V)) (f : Sym2 V → ℕ) (x : V) (c : ℕ) : Prop :=
  ∀ e ∈ E, x ∈ e → f e ≠ c

variable {E : Finset (Sym2 V)} {f : Sym2 V → ℕ} {k : ℕ}

lemma exists_missing {x : V} (h : #(E.filter (x ∈ ·)) < k) : ∃ c < k, Missing E f x c := by
  obtain ⟨c, hck, hc⟩ : ∃ c < k, c ∉ (E.filter (x ∈ ·)).image f := by
    by_contra! hall
    have := card_le_card (fun c hc => hall c (mem_range.mp hc) : range k ⊆ _)
    rw [card_range] at this
    exact absurd (this.trans card_image_le) (not_le.mpr h)
  exact ⟨c, hck, fun e he hxe hfe => hc (mem_image.mpr ⟨e, mem_filter.mpr ⟨he, hxe⟩, hfe⟩)⟩

lemma card_filter_lt {G : SimpleGraph V} [DecidableRel G.Adj] (hE : E ⊆ G.edgeFinset)
    {e : Sym2 V} (he : e ∈ G.edgeFinset) (heE : e ∉ E) {x : V} (hx : x ∈ e)
    (hdeg : G.degree x ≤ k) : #(E.filter (x ∈ ·)) < k := by
  have hmem : e ∈ G.incidenceFinset x := mem_incidenceFinset.mpr ⟨mem_edgeFinset.mp he, hx⟩
  have hsub : E.filter (x ∈ ·) ⊆ (G.incidenceFinset x).erase e := by
    intro e' he'
    obtain ⟨he'E, hxe'⟩ := mem_filter.mp he'
    refine mem_erase.mpr ⟨fun h => heE (h ▸ he'E), ?_⟩
    exact mem_incidenceFinset.mpr ⟨mem_edgeFinset.mp (hE he'E), hxe'⟩
  have h1 := card_le_card hsub
  rw [card_erase_of_mem hmem, card_incidenceFinset_eq_degree] at h1
  have h2 : 0 < G.degree x := by
    rw [← card_incidenceFinset_eq_degree]; exact card_pos.mpr ⟨e, hmem⟩
  omega

/-- Colouring a new edge `uv` with a colour missing at both ends. -/
lemma proper_insert {u v : V} {γ : ℕ} (hf : Proper E k f) (hγ : γ < k) (hu : Missing E f u γ)
    (hv : Missing E f v γ) (hnot : s(u, v) ∉ E) :
    Proper (insert s(u, v) E) k (Function.update f s(u, v) γ) := by
  have key : ∀ e ∈ E, ∀ x, x ∈ s(u, v) → x ∈ e → f e ≠ γ := by
    intro e he x hx hxe
    rcases Sym2.mem_iff.mp hx with rfl | rfl
    · exact hu e he hxe
    · exact hv e he hxe
  have hne' : ∀ e ∈ E, e ≠ s(u, v) := by rintro e he rfl; exact hnot he
  refine ⟨fun e he => ?_, fun e he e' he' hne x hx hx' => ?_⟩
  · rcases mem_insert.mp he with rfl | he
    · simpa using hγ
    · rw [Function.update_of_ne (hne' e he)]; exact hf.1 e he
  · rcases mem_insert.mp he with rfl | he <;> rcases mem_insert.mp he' with rfl | he'
    · exact absurd rfl hne
    · rw [Function.update_self, Function.update_of_ne (hne' e' he')]
      exact (key e' he' x hx hx').symm
    · rw [Function.update_self, Function.update_of_ne (hne' e he)]
      exact key e he x hx' hx
    · rw [Function.update_of_ne (hne' e he), Function.update_of_ne (hne' e' he')]
      exact hf.2 e he e' he' hne x hx hx'

/-! ### Kempe changes -/

/-- An edge of `E` coloured `α` or `β` joins `x` and `y`. -/
def Step (E : Finset (Sym2 V)) (f : Sym2 V → ℕ) (α β : ℕ) (x y : V) : Prop :=
  s(x, y) ∈ E ∧ (f s(x, y) = α ∨ f s(x, y) = β)

/-- The `α`/`β` component of `v`. -/
def Comp (E : Finset (Sym2 V)) (f : Sym2 V → ℕ) (α β : ℕ) (v : V) : Set V :=
  {y | Relation.ReflTransGen (Step E f α β) v y}

variable {α β : ℕ} {v : V}

lemma mem_comp_of_mem {e : Sym2 V} (he : e ∈ E) (hc : f e = α ∨ f e = β) {x y : V}
    (hx : x ∈ e) (hxC : x ∈ Comp E f α β v) (hy : y ∈ e) : y ∈ Comp E f α β v := by
  obtain ⟨z, rfl⟩ := Sym2.mem_iff_exists.mp hx
  rcases Sym2.mem_iff.mp hy with rfl | rfl
  · exact hxC
  · exact Relation.ReflTransGen.tail hxC ⟨he, hc⟩

open Classical in
/-- Swap `α` and `β` on the edges of the `α`/`β` component of `v`. -/
noncomputable def swapF (E : Finset (Sym2 V)) (f : Sym2 V → ℕ) (α β : ℕ) (v : V) :
    Sym2 V → ℕ := fun e =>
  if e ∈ E ∧ (f e = α ∨ f e = β) ∧ ∃ y ∈ e, y ∈ Comp E f α β v then Equiv.swap α β (f e)
  else f e

lemma swapF_proper (hf : Proper E k f) (hα : α < k) (hβ : β < k) :
    Proper E k (swapF E f α β v) := by
  classical
  have hsw : ∀ n < k, Equiv.swap α β n < k := by
    intro n hn
    rw [Equiv.swap_apply_def]
    split_ifs <;> omega
  have hsw_mem : ∀ n, (n = α ∨ n = β) → (Equiv.swap α β n = α ∨ Equiv.swap α β n = β) := by
    rintro n (rfl | rfl)
    · right; exact Equiv.swap_apply_left _ _
    · left; exact Equiv.swap_apply_right _ _
  refine ⟨fun e he => ?_, fun e he e' he' hne x hx hx' => ?_⟩
  · unfold swapF
    split_ifs
    · exact hsw _ (hf.1 e he)
    · exact hf.1 e he
  · have hdiff := hf.2 e he e' he' hne x hx hx'
    unfold swapF
    split_ifs with h1 h2 h2
    · exact (Equiv.swap α β).injective.ne hdiff
    · -- `e` swapped, `e'` not: then `e'` is not coloured `α`/`β`
      obtain ⟨-, hc1, y, hy, hyC⟩ := h1
      have hxC := mem_comp_of_mem he hc1 hy hyC hx
      have hc2 : ¬ (f e' = α ∨ f e' = β) := fun hc2 => h2 ⟨he', hc2, x, hx', hxC⟩
      intro h
      exact hc2 (h ▸ hsw_mem _ hc1)
    · obtain ⟨-, hc2, y, hy, hyC⟩ := h2
      have hxC := mem_comp_of_mem he' hc2 hy hyC hx'
      have hc1 : ¬ (f e = α ∨ f e = β) := fun hc1 => h1 ⟨he, hc1, x, hx, hxC⟩
      intro h
      exact hc1 (h.symm ▸ hsw_mem _ hc2)
    · exact hdiff

lemma swapF_missing_self (hαβ : α ≠ β) (hβ : Missing E f v β) :
    Missing E (swapF E f α β v) v α := by
  classical
  intro e he hve
  unfold swapF
  split_ifs with h
  · obtain ⟨-, hc, -⟩ := h
    rcases hc with hc | hc
    · rw [hc, Equiv.swap_apply_left]; exact hαβ.symm
    · exact absurd hc (hβ e he hve)
  · intro hfe
    exact h ⟨he, Or.inl hfe, v, hve, Relation.ReflTransGen.refl⟩

lemma swapF_missing_other {u : V} (hu : u ∉ Comp E f α β v) (hα : Missing E f u α) :
    Missing E (swapF E f α β v) u α := by
  classical
  intro e he hue
  unfold swapF
  split_ifs with h
  · obtain ⟨-, hc, y, hy, hyC⟩ := h
    exact absurd (mem_comp_of_mem he hc hy hyC hue) hu
  · exact hα e he hue

/-! ### The parity argument -/

/-- The graph of edges coloured `α` or `β`. -/
def H (E : Finset (Sym2 V)) (f : Sym2 V → ℕ) (α β : ℕ) : SimpleGraph V where
  Adj x y := x ≠ y ∧ Step E f α β x y
  symm := ⟨fun x y h => ⟨h.1.symm, by rw [Step, Sym2.eq_swap]; exact h.2⟩⟩
  loopless := ⟨fun x h => h.1 rfl⟩

/-- Colour of the last edge of a walk, or `d` for the empty walk. -/
def lastC : ∀ {a b : V}, (H E f α β).Walk a b → ℕ → ℕ
  | _, _, .nil, d => d
  | a, _, .cons (v := c) _ q, _ => lastC q (f s(a, c))

lemma lastC_mem : ∀ {c b : V} (q : (H E f α β).Walk c b) (a : V) (_h : (H E f α β).Adj a c),
    ∃ e ∈ E, b ∈ e ∧ f e = lastC q (f s(a, c))
  | _, _, .nil, _a, h => ⟨_, h.2.1, Sym2.mem_mk_right _ _, rfl⟩
  | _, _, .cons h' q, _, _ => lastC_mem q _ h'

/-- Along a path the colours alternate. -/
lemma lastC_alt (hf : Proper E k f) (hαβ : α ≠ β) :
    ∀ {c b : V} (q : (H E f α β).Walk c b) (a : V) (h : (H E f α β).Adj a c),
      (Walk.cons h q).IsPath →
      lastC q (f s(a, c)) = if Even q.length then f s(a, c)
        else (if f s(a, c) = α then β else α)
  | _, _, .nil, a, h, _ => by simp [lastC]
  | c, b, .cons (v := c') h' q, a, h, hp => by
    have hp' : (Walk.cons h' q).IsPath := ((Walk.cons_isPath_iff _ _).mp hp).1
    have hac' : a ≠ c' := by
      intro hac
      have := ((Walk.cons_isPath_iff _ _).mp hp).2
      subst hac
      exact this (by simp)
    have ih := lastC_alt hf hαβ q c h' hp'
    -- consecutive edges have different colours, both `α` or `β`
    have hne : s(a, c) ≠ s(c, c') := by
      intro heq
      rcases Sym2.eq_iff.mp heq with ⟨h1, -⟩ | ⟨h1, -⟩
      · exact h.1 h1
      · exact hac' h1
    have hdiff : f s(a, c) ≠ f s(c, c') :=
      hf.2 _ h.2.1 _ h'.2.1 hne c (Sym2.mem_mk_right _ _) (Sym2.mem_mk_left _ _)
    have hother : f s(c, c') = if f s(a, c) = α then β else α := by
      rcases h.2.2 with h1 | h1 <;> rcases h'.2.2 with h2 | h2
      · exact absurd (h1.trans h2.symm) hdiff
      · simp [h1, h2]
      · simp [h1, h2, hαβ.symm]
      · exact absurd (h1.trans h2.symm) hdiff
    have hback : (if f s(c, c') = α then β else α) = f s(a, c) := by
      rcases h.2.2 with h1 | h1 <;> simp [hother, h1, hαβ.symm]
    show lastC q (f s(c, c')) = _
    rw [ih, Walk.length_cons]
    by_cases hev : Even q.length
    · have h1 : ¬Even (q.length + 1) := by rw [Nat.even_add_one]; exact not_not.mpr hev
      simp only [hev, h1, ite_true, ite_false, hother]
    · have h1 : Even (q.length + 1) := Nat.even_add_one.mpr hev
      simp only [hev, h1, ite_true, ite_false, hback]

/-- In a bipartite graph the `α`/`β` component of `v` (where `β` is missing) does not reach a
neighbour `u` of `v` where `α` is missing. -/
lemma not_mem_comp {G : SimpleGraph V} [DecidableRel G.Adj] (c₂ : G.Coloring Bool) (hE : E ⊆ G.edgeFinset)
    (hf : Proper E k f) (hαβ : α ≠ β) (hvβ : Missing E f v β) {u : V}
    (huα : Missing E f u α) (huv : G.Adj u v) : u ∉ Comp E f α β v := by
  intro huC
  have hle : H E f α β ≤ G := fun x y h => by
    have := hE h.2.1
    rwa [mem_edgeFinset, mem_edgeSet] at this
  -- `u` is reachable from `v` in `H`
  have hreach' : ∀ y, Relation.ReflTransGen (Step E f α β) v y → (H E f α β).Reachable v y := by
    intro y hy
    induction hy with
    | refl => exact Reachable.refl _
    | tail _ hst ih =>
      rename_i y z _
      by_cases hyz : y = z
      · exact hyz ▸ ih
      · exact ih.trans (Adj.reachable ⟨hyz, hst⟩)
  have hreach : (H E f α β).Reachable v u := hreach' u huC
  obtain ⟨w⟩ := hreach
  set p := w.bypass with hpdef
  have hp : p.IsPath := w.bypass_isPath
  cases hcase : p with
  | nil => exact huv.ne rfl
  | cons h q =>
    rw [hcase] at hp
    rename_i c
    have halt := lastC_alt hf hαβ q v h hp
    obtain ⟨e, he, hue, hfe⟩ := lastC_mem q v h
    -- the first edge has colour `α`
    have hfirst : f s(v, c) = α := by
      rcases h.2.2 with h1 | h1
      · exact h1
      · exact absurd h1 (hvβ _ h.2.1 (Sym2.mem_mk_left _ _))
    simp only [hfirst, ↓reduceIte] at halt
    -- the last edge, at `u`, is not coloured `α`
    have hlast : lastC q α ≠ α := by
      rw [hfirst] at hfe
      rw [← hfe]
      exact huα e he hue
    rw [halt] at hlast
    have hodd : ¬ Even q.length := fun hev => hlast (by simp [hev])
    -- so the path has even length, and `u`, `v` would be on the same side
    have heven : Even (Walk.cons h q).length := by
      rw [Walk.length_cons]
      exact Nat.even_add_one.mpr hodd
    have hside := (c₂.even_length_iff_congr ((Walk.cons h q).mapLe hle)).mp
      (by rwa [Walk.length_mapLe])
    have hadj := c₂.valid huv
    cases hu : c₂ u <;> cases hv : c₂ v <;> simp_all

/-! ### The induction -/

lemma exists_proper {G : SimpleGraph V} [DecidableRel G.Adj] (c₂ : G.Coloring Bool)
    (hdeg : ∀ v, G.degree v ≤ k) :
    ∀ E ⊆ G.edgeFinset, ∃ f, Proper E k f := by
  intro E
  induction E using Finset.induction_on with
  | empty => exact fun _ => ⟨fun _ => 0, by simp [Proper]⟩
  | @insert e E heE ih =>
    intro hsub
    obtain ⟨f, hf⟩ := ih ((subset_insert _ _).trans hsub)
    have he := hsub (mem_insert_self e E)
    have hE : E ⊆ G.edgeFinset := (subset_insert _ _).trans hsub
    obtain ⟨⟨u, v⟩, rfl⟩ := Sym2.mk_surjective e
    change s(u, v) ∈ G.edgeFinset at he
    change s(u, v) ∉ E at heE
    change ∃ f, Proper (insert s(u, v) E) k f
    have huv : G.Adj u v := by rwa [mem_edgeFinset, mem_edgeSet] at he
    obtain ⟨α, hαk, hα⟩ := exists_missing (f := f)
      (card_filter_lt hE he heE (Sym2.mem_mk_left u v) (hdeg u))
    obtain ⟨β, hβk, hβ⟩ := exists_missing (f := f)
      (card_filter_lt hE he heE (Sym2.mem_mk_right u v) (hdeg v))
    by_cases hαv : Missing E f v α
    · exact ⟨_, proper_insert hf hαk hα hαv heE⟩
    have hαβ : α ≠ β := fun h => hαv (h ▸ hβ)
    have huC := not_mem_comp c₂ hE hf hαβ hβ hα huv
    exact ⟨_, proper_insert (swapF_proper (v := v) hf hαk hβk) hαk
      (swapF_missing_other huC hα) (swapF_missing_self hαβ hβ) heE⟩

end GraphClassics.KonigEdge

open GraphClassics.KonigEdge Finset in
/-- **Kőnig's edge-colouring theorem**: a finite bipartite graph (`G.Colorable 2`) has a proper
edge colouring with `Δ = G.maxDegree` colours. -/
theorem SimpleGraph.exists_edgeColoring_of_colorable_two {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (h2 : G.Colorable 2) :
    ∃ f : Sym2 V → ℕ, (∀ e ∈ G.edgeSet, f e < G.maxDegree) ∧
      ∀ e ∈ G.edgeSet, ∀ e' ∈ G.edgeSet, e ≠ e' → ∀ x, x ∈ e → x ∈ e' → f e ≠ f e' := by
  obtain ⟨c⟩ := h2
  let c₂ : G.Coloring Bool :=
    Coloring.mk (fun x => finTwoEquiv (c x)) fun h e => c.valid h (finTwoEquiv.injective e)
  obtain ⟨f, hf⟩ := exists_proper c₂ G.degree_le_maxDegree G.edgeFinset subset_rfl
  refine ⟨f, fun e he => hf.1 e (mem_edgeFinset.mpr he), fun e he e' he' => ?_⟩
  exact hf.2 e (mem_edgeFinset.mpr he) e' (mem_edgeFinset.mpr he')

/-- **Kőnig's edge-colouring theorem**, line graph form: the line graph of a finite bipartite
graph is `Δ`-colourable, i.e. its chromatic index is `Δ`. -/
theorem SimpleGraph.lineGraph_colorable_maxDegree_of_colorable_two {V : Type*} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (h2 : G.Colorable 2) :
    G.lineGraph.Colorable G.maxDegree := by
  obtain ⟨f, hlt, hne⟩ := G.exists_edgeColoring_of_colorable_two h2
  refine ⟨Coloring.mk (fun e => ⟨f e.1, hlt e.1 e.2⟩) fun {e e'} hadj heq => ?_⟩
  rw [lineGraph_adj_iff_exists] at hadj
  obtain ⟨hee', x, hx, hx'⟩ := hadj
  exact hne e.1 e.2 e'.1 e'.2 (fun h => hee' (Subtype.ext h)) x hx hx' (congrArg Fin.val heq)
