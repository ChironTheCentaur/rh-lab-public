import GraphClassics.Moore
import GraphClassics.MooreSearch
import Mathlib.Data.Fin.VecNotation

/-!
# Relabelling a cubic graph of girth at least 7 on 22 vertices along its breadth-first tree

`exists_relabel`: if `G` on `Fin 22` is cubic and every cycle is longer than `6`, then some bijection
`σ : Fin 22 → Fin 22` carries every edge `treePar t — t` (`t ≥ 1`) of the fixed depth-3 cubic tree to an
edge of `G`. So `G.comap σ ≅ G` contains the tree `stateGraph 22 (treeMask 22)`.

## Proof

Name the vertices from `r = 0`: its three neighbours `a i`, their two other neighbours `b i j`, and theirs
`c i j k`. Each name `t` comes with a walk `W t` from `r` of length at most `3` along the names, and each
walk is a path (its only possible repeat, `c = r`, would make `r a b r` a triangle). If two names hit the
same vertex, their walks are two paths with the same ends and total length at most `6 < 7`, so they are
equal (`Moore.eq_of_isPath_of_length_add_le`), so are their vertex lists, and the lists differ at the first
branch where the names differ (siblings are distinct). So the 22 names are distinct, hence all of `Fin 22`.
-/

namespace GraphClassics.MooreTree22

open SimpleGraph GraphClassics.MooreSearch

variable {G : SimpleGraph (Fin 22)} [DecidableRel G.Adj]

/-- Two neighbours of `x` other than `p` (chosen when they exist). -/
noncomputable def others (G : SimpleGraph (Fin 22)) (x p : Fin 22) : Fin 22 × Fin 22 :=
  open Classical in
  if h : ∃ q : Fin 22 × Fin 22, q.1 ≠ q.2 ∧ G.Adj x q.1 ∧ G.Adj x q.2 ∧ q.1 ≠ p ∧ q.2 ≠ p
  then h.choose else (x, x)

/-- Three distinct neighbours of `x` (chosen when they exist). -/
noncomputable def three (G : SimpleGraph (Fin 22)) (x : Fin 22) : Fin 22 × Fin 22 × Fin 22 :=
  open Classical in
  if h : ∃ q : Fin 22 × Fin 22 × Fin 22, q.1 ≠ q.2.1 ∧ q.1 ≠ q.2.2 ∧ q.2.1 ≠ q.2.2 ∧
      G.Adj x q.1 ∧ G.Adj x q.2.1 ∧ G.Adj x q.2.2
  then h.choose else (x, x, x)

section spec

variable (hdeg : ∀ x, G.degree x = 3)
include hdeg

lemma others_spec {x p : Fin 22} (h : G.Adj x p) :
    (others G x p).1 ≠ (others G x p).2 ∧ G.Adj x (others G x p).1 ∧ G.Adj x (others G x p).2 ∧
      (others G x p).1 ≠ p ∧ (others G x p).2 ≠ p := by
  have hex : ∃ q : Fin 22 × Fin 22, q.1 ≠ q.2 ∧ G.Adj x q.1 ∧ G.Adj x q.2 ∧ q.1 ≠ p ∧ q.2 ≠ p := by
    have hc : ((G.neighborFinset x).erase p).card = 2 := by
      rw [Finset.card_erase_of_mem ((mem_neighborFinset _ _ _).mpr h), card_neighborFinset_eq_degree,
        hdeg]
    obtain ⟨y, z, hyz, hs⟩ := Finset.card_eq_two.mp hc
    have hy : y ∈ (G.neighborFinset x).erase p := by rw [hs]; simp
    have hz : z ∈ (G.neighborFinset x).erase p := by rw [hs]; simp
    rw [Finset.mem_erase, mem_neighborFinset] at hy hz
    exact ⟨(y, z), hyz, hy.2, hz.2, hy.1, hz.1⟩
  unfold others
  rw [dite_eq_left_of_eq_true (eq_true hex)]
  exact hex.choose_spec

lemma three_spec (x : Fin 22) :
    (three G x).1 ≠ (three G x).2.1 ∧ (three G x).1 ≠ (three G x).2.2 ∧
      (three G x).2.1 ≠ (three G x).2.2 ∧
      G.Adj x (three G x).1 ∧ G.Adj x (three G x).2.1 ∧ G.Adj x (three G x).2.2 := by
  have hex : ∃ q : Fin 22 × Fin 22 × Fin 22, q.1 ≠ q.2.1 ∧ q.1 ≠ q.2.2 ∧ q.2.1 ≠ q.2.2 ∧
      G.Adj x q.1 ∧ G.Adj x q.2.1 ∧ G.Adj x q.2.2 := by
    have hc : (G.neighborFinset x).card = 3 := by rw [card_neighborFinset_eq_degree, hdeg]
    obtain ⟨y, z, w, hyz, hyw, hzw, hs⟩ := Finset.card_eq_three.mp hc
    have hy : y ∈ G.neighborFinset x := by rw [hs]; simp
    have hz : z ∈ G.neighborFinset x := by rw [hs]; simp
    have hw : w ∈ G.neighborFinset x := by rw [hs]; simp
    rw [mem_neighborFinset] at hy hz hw
    exact ⟨(y, z, w), hyz, hyw, hzw, hy, hz, hw⟩
  unfold three
  rw [dite_eq_left_of_eq_true (eq_true hex)]
  exact hex.choose_spec

end spec

/-! ### The names -/

/-- The root. -/
abbrev r : Fin 22 := 0

/-- The neighbours of the root. -/
noncomputable def a (G : SimpleGraph (Fin 22)) (i : Fin 3) : Fin 22 :=
  ![(three G r).1, (three G r).2.1, (three G r).2.2] i

/-- The two further neighbours of `a i`. -/
noncomputable def b (G : SimpleGraph (Fin 22)) (i : Fin 3) (j : Fin 2) : Fin 22 :=
  ![(others G (a G i) r).1, (others G (a G i) r).2] j

/-- The two further neighbours of `b i j`. -/
noncomputable def c (G : SimpleGraph (Fin 22)) (i : Fin 3) (j k : Fin 2) : Fin 22 :=
  ![(others G (b G i j) (a G i)).1, (others G (b G i j) (a G i)).2] k

section names

variable (hdeg : ∀ x, G.degree x = 3)
include hdeg

lemma a_adj (i : Fin 3) : G.Adj r (a G i) := by
  have := three_spec hdeg r
  fin_cases i
  · exact this.2.2.2.1
  · exact this.2.2.2.2.1
  · exact this.2.2.2.2.2

lemma a_inj : Function.Injective (a G) := by
  have := three_spec hdeg r
  intro i i' h
  fin_cases i <;> fin_cases i' <;> simp_all [a]

lemma b_adj (i : Fin 3) (j : Fin 2) : G.Adj (a G i) (b G i j) := by
  have := others_spec hdeg (a_adj hdeg i).symm
  fin_cases j
  · exact this.2.1
  · exact this.2.2.1

lemma b_ne_r (i : Fin 3) (j : Fin 2) : b G i j ≠ r := by
  have := others_spec hdeg (a_adj hdeg i).symm
  fin_cases j
  · exact this.2.2.2.1
  · exact this.2.2.2.2

lemma b_inj (i : Fin 3) : Function.Injective (b G i) := by
  have := others_spec hdeg (a_adj hdeg i).symm
  intro j j' h
  fin_cases j <;> fin_cases j' <;> simp_all [b]

lemma c_adj (i : Fin 3) (j k : Fin 2) : G.Adj (b G i j) (c G i j k) := by
  have := others_spec hdeg (b_adj hdeg i j).symm
  fin_cases k
  · exact this.2.1
  · exact this.2.2.1

lemma c_ne_a (i : Fin 3) (j k : Fin 2) : c G i j k ≠ a G i := by
  have := others_spec hdeg (b_adj hdeg i j).symm
  fin_cases k
  · exact this.2.2.2.1
  · exact this.2.2.2.2

lemma c_inj (i : Fin 3) (j : Fin 2) : Function.Injective (c G i j) := by
  have := others_spec hdeg (b_adj hdeg i j).symm
  intro k k' h
  fin_cases k <;> fin_cases k' <;> simp_all [c]

/-- The walk `r, a i`. -/
noncomputable def W1 (i : Fin 3) : G.Walk r (a G i) := Walk.cons (a_adj hdeg i) Walk.nil

/-- The walk `r, a i, b i j`. -/
noncomputable def W2 (i : Fin 3) (j : Fin 2) : G.Walk r (b G i j) :=
  (W1 hdeg i).concat (b_adj hdeg i j)

/-- The walk `r, a i, b i j, c i j k`. -/
noncomputable def W3 (i : Fin 3) (j k : Fin 2) : G.Walk r (c G i j k) :=
  (W2 hdeg i j).concat (c_adj hdeg i j k)

lemma W1_support (i : Fin 3) : (W1 hdeg i).support = [r, a G i] := by simp [W1]

lemma W2_support (i : Fin 3) (j : Fin 2) : (W2 hdeg i j).support = [r, a G i, b G i j] := by
  simp [W2, W1, Walk.support_concat]

lemma W3_support (i : Fin 3) (j k : Fin 2) :
    (W3 hdeg i j k).support = [r, a G i, b G i j, c G i j k] := by
  simp [W3, W2, W1, Walk.support_concat]

lemma W1_isPath (i : Fin 3) : (W1 hdeg i).IsPath := by
  rw [Walk.isPath_def, W1_support]
  simpa using (a_adj hdeg i).ne

lemma W2_isPath (i : Fin 3) (j : Fin 2) : (W2 hdeg i j).IsPath := by
  rw [Walk.isPath_def, W2_support]
  simp [(a_adj hdeg i).ne, (b_ne_r hdeg i j).symm, (b_adj hdeg i j).ne]

lemma W1_length (i : Fin 3) : (W1 hdeg i).length ≤ 3 := by simp [W1]

lemma W2_length (i : Fin 3) (j : Fin 2) : (W2 hdeg i j).length ≤ 3 := by simp [W2, W1]

lemma W3_length (i : Fin 3) (j k : Fin 2) : (W3 hdeg i j k).length ≤ 3 := by simp [W3, W2, W1]

variable (hg : ∀ (x : Fin 22) (w : G.Walk x x), w.IsCycle → 6 < w.length)
include hg

omit hdeg in
/-- Two paths from `r` with the same end and total length at most `6` visit the same vertices. -/
lemma support_eq {x y : Fin 22} (p : G.Walk r x) (q : G.Walk r y) (hp : p.IsPath) (hq : q.IsPath)
    (h : x = y) (hl : p.length + q.length ≤ 6) : p.support = q.support := by
  subst h
  rw [Moore.eq_of_isPath_of_length_add_le hg hp hq hl]

lemma c_ne_r (i : Fin 3) (j k : Fin 2) : c G i j k ≠ r := by
  intro h
  have hadj : G.Adj r (b G i j) := by
    have := c_adj hdeg i j k
    rw [h] at this
    exact this.symm
  have hp1 : (Walk.cons hadj Walk.nil).IsPath := by
    rw [Walk.isPath_def]
    simpa using hadj.ne
  have := support_eq hg (W2 hdeg i j) (Walk.cons hadj Walk.nil) (W2_isPath hdeg i j) hp1 rfl
    (by simp [W2, W1])
  rw [W2_support] at this
  simp at this

lemma W3_isPath (i : Fin 3) (j k : Fin 2) : (W3 hdeg i j k).IsPath := by
  rw [Walk.isPath_def, W3_support]
  simp [(a_adj hdeg i).ne, (b_ne_r hdeg i j).symm, (c_ne_r hdeg hg i j k).symm, (b_adj hdeg i j).ne,
    (c_ne_a hdeg i j k).symm, (c_adj hdeg i j k).ne]

end names

/-! ### The labelling -/

/-- Label `t` of the breadth-first tree (`treePar` gives its parent) named in `G`. -/
noncomputable def σ (G : SimpleGraph (Fin 22)) (t : Fin 22) : Fin 22 :=
  match t with
  | ⟨0, _⟩ => r
  | ⟨1, _⟩ => a G 0
  | ⟨2, _⟩ => a G 1
  | ⟨3, _⟩ => a G 2
  | ⟨4, _⟩ => b G 0 0
  | ⟨5, _⟩ => b G 0 1
  | ⟨6, _⟩ => b G 1 0
  | ⟨7, _⟩ => b G 1 1
  | ⟨8, _⟩ => b G 2 0
  | ⟨9, _⟩ => b G 2 1
  | ⟨10, _⟩ => c G 0 0 0
  | ⟨11, _⟩ => c G 0 0 1
  | ⟨12, _⟩ => c G 0 1 0
  | ⟨13, _⟩ => c G 0 1 1
  | ⟨14, _⟩ => c G 1 0 0
  | ⟨15, _⟩ => c G 1 0 1
  | ⟨16, _⟩ => c G 1 1 0
  | ⟨17, _⟩ => c G 1 1 1
  | ⟨18, _⟩ => c G 2 0 0
  | ⟨19, _⟩ => c G 2 0 1
  | ⟨20, _⟩ => c G 2 1 0
  | ⟨21, _⟩ => c G 2 1 1
  | ⟨_ + 22, h⟩ => absurd h (by omega)

/-- The walk from the root along the names to label `t`. -/
noncomputable def W (hdeg : ∀ x, G.degree x = 3) (t : Fin 22) : G.Walk r (σ G t) :=
  match t with
  | ⟨0, _⟩ => Walk.nil
  | ⟨1, _⟩ => W1 hdeg 0
  | ⟨2, _⟩ => W1 hdeg 1
  | ⟨3, _⟩ => W1 hdeg 2
  | ⟨4, _⟩ => W2 hdeg 0 0
  | ⟨5, _⟩ => W2 hdeg 0 1
  | ⟨6, _⟩ => W2 hdeg 1 0
  | ⟨7, _⟩ => W2 hdeg 1 1
  | ⟨8, _⟩ => W2 hdeg 2 0
  | ⟨9, _⟩ => W2 hdeg 2 1
  | ⟨10, _⟩ => W3 hdeg 0 0 0
  | ⟨11, _⟩ => W3 hdeg 0 0 1
  | ⟨12, _⟩ => W3 hdeg 0 1 0
  | ⟨13, _⟩ => W3 hdeg 0 1 1
  | ⟨14, _⟩ => W3 hdeg 1 0 0
  | ⟨15, _⟩ => W3 hdeg 1 0 1
  | ⟨16, _⟩ => W3 hdeg 1 1 0
  | ⟨17, _⟩ => W3 hdeg 1 1 1
  | ⟨18, _⟩ => W3 hdeg 2 0 0
  | ⟨19, _⟩ => W3 hdeg 2 0 1
  | ⟨20, _⟩ => W3 hdeg 2 1 0
  | ⟨21, _⟩ => W3 hdeg 2 1 1
  | ⟨_ + 22, h⟩ => absurd h (by omega)

/-- The vertices of `W t`, without the dependent type. -/
noncomputable def SL (G : SimpleGraph (Fin 22)) (t : Fin 22) : List (Fin 22) :=
  match t with
  | ⟨0, _⟩ => [r]
  | ⟨1, _⟩ => [r, a G 0]
  | ⟨2, _⟩ => [r, a G 1]
  | ⟨3, _⟩ => [r, a G 2]
  | ⟨4, _⟩ => [r, a G 0, b G 0 0]
  | ⟨5, _⟩ => [r, a G 0, b G 0 1]
  | ⟨6, _⟩ => [r, a G 1, b G 1 0]
  | ⟨7, _⟩ => [r, a G 1, b G 1 1]
  | ⟨8, _⟩ => [r, a G 2, b G 2 0]
  | ⟨9, _⟩ => [r, a G 2, b G 2 1]
  | ⟨10, _⟩ => [r, a G 0, b G 0 0, c G 0 0 0]
  | ⟨11, _⟩ => [r, a G 0, b G 0 0, c G 0 0 1]
  | ⟨12, _⟩ => [r, a G 0, b G 0 1, c G 0 1 0]
  | ⟨13, _⟩ => [r, a G 0, b G 0 1, c G 0 1 1]
  | ⟨14, _⟩ => [r, a G 1, b G 1 0, c G 1 0 0]
  | ⟨15, _⟩ => [r, a G 1, b G 1 0, c G 1 0 1]
  | ⟨16, _⟩ => [r, a G 1, b G 1 1, c G 1 1 0]
  | ⟨17, _⟩ => [r, a G 1, b G 1 1, c G 1 1 1]
  | ⟨18, _⟩ => [r, a G 2, b G 2 0, c G 2 0 0]
  | ⟨19, _⟩ => [r, a G 2, b G 2 0, c G 2 0 1]
  | ⟨20, _⟩ => [r, a G 2, b G 2 1, c G 2 1 0]
  | ⟨21, _⟩ => [r, a G 2, b G 2 1, c G 2 1 1]
  | ⟨_ + 22, h⟩ => absurd h (by omega)

section labelling

variable (hdeg : ∀ x, G.degree x = 3)
  (hg : ∀ (x : Fin 22) (w : G.Walk x x), w.IsCycle → 6 < w.length)

include hdeg in
lemma W_length (t : Fin 22) : (W hdeg t).length ≤ 3 := by
  fin_cases t
  · exact Nat.zero_le _
  all_goals first
    | exact W1_length hdeg _
    | exact W2_length hdeg _ _
    | exact W3_length hdeg _ _ _

include hdeg hg in
lemma W_isPath (t : Fin 22) : (W hdeg t).IsPath := by
  fin_cases t
  · exact Walk.IsPath.nil
  all_goals first
    | exact W1_isPath hdeg _
    | exact W2_isPath hdeg _ _
    | exact W3_isPath hdeg hg _ _ _

include hdeg in
lemma W_support (t : Fin 22) : (W hdeg t).support = SL G t := by
  fin_cases t
  · rfl
  all_goals first
    | exact W1_support hdeg _
    | exact W2_support hdeg _ _
    | exact W3_support hdeg _ _ _

include hdeg hg in
theorem σ_injective : Function.Injective (σ G) := by
  intro s t hst
  have hs := support_eq hg (W hdeg s) (W hdeg t) (W_isPath hdeg hg s) (W_isPath hdeg hg t) hst
    (by have := W_length hdeg s; have := W_length hdeg t; omega)
  have ha : ∀ i i', a G i = a G i' ↔ i = i' := fun _ _ => (a_inj hdeg).eq_iff
  have hb : ∀ i j j', b G i j = b G i j' ↔ j = j' := fun i _ _ => (b_inj hdeg i).eq_iff
  have hc : ∀ i j k k', c G i j k = c G i j k' ↔ k = k' := fun i j _ _ => (c_inj hdeg i j).eq_iff
  rw [W_support, W_support] at hs
  fin_cases s <;> fin_cases t <;>
    first
    | rfl
    | (exfalso
       simp [SL, ha, hb, hc] at hs)

/-- The parent label. -/
def parF (t : Fin 22) : Fin 22 := ⟨treePar t, by unfold treePar; split <;> omega⟩

include hdeg in
/-- Every tree edge `treePar t — t` is named by an edge of `G`. -/
lemma tree_adj (t : Fin 22) (ht : t ≠ 0) : G.Adj (σ G (parF t)) (σ G t) := by
  fin_cases t
  · exact absurd rfl ht
  · exact a_adj hdeg 0
  · exact a_adj hdeg 1
  · exact a_adj hdeg 2
  · exact b_adj hdeg 0 0
  · exact b_adj hdeg 0 1
  · exact b_adj hdeg 1 0
  · exact b_adj hdeg 1 1
  · exact b_adj hdeg 2 0
  · exact b_adj hdeg 2 1
  · exact c_adj hdeg 0 0 0
  · exact c_adj hdeg 0 0 1
  · exact c_adj hdeg 0 1 0
  · exact c_adj hdeg 0 1 1
  · exact c_adj hdeg 1 0 0
  · exact c_adj hdeg 1 0 1
  · exact c_adj hdeg 1 1 0
  · exact c_adj hdeg 1 1 1
  · exact c_adj hdeg 2 0 0
  · exact c_adj hdeg 2 0 1
  · exact c_adj hdeg 2 1 0
  · exact c_adj hdeg 2 1 1

end labelling

/-- The tree table lists exactly the tree edges. -/
lemma treeMask_adj : ∀ x y : Fin 22, (stateGraph 22 (treeMask 22)).Adj x y →
    ((y : ℕ) ≠ 0 ∧ (x : ℕ) = treePar y) ∨ ((x : ℕ) ≠ 0 ∧ (y : ℕ) = treePar x) := by
  decide +kernel

/-- **Rung 1.** A cubic graph on `Fin 22` with every cycle longer than `6`, relabelled along its
breadth-first tree from `0`, contains the fixed depth-3 cubic tree. -/
theorem exists_relabel (hdeg : ∀ x, G.degree x = 3)
    (hg : ∀ (x : Fin 22) (w : G.Walk x x), w.IsCycle → 6 < w.length) :
    ∃ σ : Fin 22 ≃ Fin 22, stateGraph 22 (treeMask 22) ≤ G.comap σ := by
  have hinj := σ_injective hdeg hg
  let e : Fin 22 ≃ Fin 22 := Equiv.ofBijective (σ G) hinj.bijective_of_finite
  refine ⟨e, fun x y hxy => ?_⟩
  change G.Adj (σ G x) (σ G y)
  rcases treeMask_adj x y hxy with ⟨hy, hx⟩ | ⟨hx, hy⟩
  · have : x = parF y := Fin.ext hx
    subst this
    exact tree_adj hdeg y fun h => hy (by simp [h])
  · have : y = parF x := Fin.ext hy
    subst this
    exact (tree_adj hdeg x fun h => hx (by simp [h])).symm

end GraphClassics.MooreTree22
