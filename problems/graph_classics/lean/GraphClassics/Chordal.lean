import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex

/-!
# Chordal graphs

A graph is chordal when every cycle of length at least `4` has a chord: an edge of `G` joining
two vertices of the cycle that is not an edge of the cycle (`GraphClassics.Chordal.IsChordal`).

* **Dirac (1961)**: a finite chordal graph that is not complete has two non-adjacent simplicial
  vertices (vertices whose neighbourhood is a clique):
  `SimpleGraph.exists_two_simplicial_of_isChordal`; so every nonempty finite chordal graph has a
  simplicial vertex (`SimpleGraph.exists_simplicial_of_isChordal`).
* Chordal graphs have chromatic number equal to clique number (Berge 1960, Hajnal–Surányi 1958):
  `SimpleGraph.colorable_of_isChordal_of_cliqueFree`.
* Fulkerson–Gross (1965): `G` is chordal exactly when every nonempty finite vertex set has a
  vertex whose neighbours inside it are pairwise adjacent (the existence of perfect elimination
  orderings): `SimpleGraph.isChordal_iff_forall_exists_simplicial`.

## Proof

Work inside a vertex set `U`. For non-adjacent `a, b ∈ U`, take a smallest set `S ⊆ U` meeting
every `a`–`b` walk inside `U`. Every `x ∈ S` has a neighbour in the part `A` of `U \ S` reachable
from `a` and in the part `B` reachable from `b`, or `S \ {x}` would separate too. If `x, y ∈ S`
were non-adjacent, shortest `x`–`y` walks through `A` and through `B` would form a cycle of
length at least `4` with no chord, so `S` is a clique. By induction `A ∪ S` is a clique or has two
non-adjacent simplicial vertices, not both in the clique `S`, so `A` holds a vertex simplicial in
`A ∪ S`, hence in `U` (its neighbours in `U` lie in `A ∪ S`); likewise `B`. Colouring removes a
simplicial vertex, whose neighbours with it form a clique, so a colour is left for it.
Conversely, on a chordless cycle of length at least `4` every vertex has two non-adjacent
neighbours, so the cycle's vertex set has no simplicial vertex.
-/

set_option linter.unusedSectionVars false

open Finset

namespace GraphClassics.Chordal

variable {V : Type*} {G : SimpleGraph V}

/-- `G` is chordal: every cycle of length at least `4` has a chord. -/
def IsChordal (G : SimpleGraph V) : Prop :=
  ∀ (u : V) (c : G.Walk u u), c.IsCycle → 4 ≤ c.length →
    ∃ x ∈ c.support, ∃ y ∈ c.support, G.Adj x y ∧ s(x, y) ∉ c.edges

/-- A walk with every vertex in `W`. -/
def Within (W : Set V) {a b : V} (p : G.Walk a b) : Prop := ∀ v ∈ p.support, v ∈ W

/-- `b` is reachable from `a` inside `W`. -/
def Reach (G : SimpleGraph V) (W : Set V) (a b : V) : Prop := ∃ p : G.Walk a b, Within W p

lemma Reach.symm {W : Set V} {a b : V} (h : Reach G W a b) : Reach G W b a := by
  obtain ⟨p, hp⟩ := h
  exact ⟨p.reverse, fun v hv => hp v (by simpa using hv)⟩

lemma Reach.trans {W : Set V} {a b c : V} (h : Reach G W a b) (h' : Reach G W b c) :
    Reach G W a c := by
  obtain ⟨p, hp⟩ := h
  obtain ⟨q, hq⟩ := h'
  refine ⟨p.append q, fun v hv => ?_⟩
  rw [SimpleGraph.Walk.mem_support_append_iff] at hv
  rcases hv with hv | hv
  · exact hp v hv
  · exact hq v hv

lemma Reach.mono {W W' : Set V} {a b : V} (h : Reach G W a b) (hW : W ⊆ W') : Reach G W' a b := by
  obtain ⟨p, hp⟩ := h
  exact ⟨p, fun v hv => hW (hp v hv)⟩

lemma Reach.mem_right {W : Set V} {a b : V} (h : Reach G W a b) : b ∈ W := by
  obtain ⟨p, hp⟩ := h
  exact hp b p.end_mem_support

lemma Reach.mem_left {W : Set V} {a b : V} (h : Reach G W a b) : a ∈ W := by
  obtain ⟨p, hp⟩ := h
  exact hp a p.start_mem_support

lemma Reach.step {W : Set V} {a b c : V} (h : Reach G W a b) (hbc : G.Adj b c) (hc : c ∈ W) :
    Reach G W a c :=
  h.trans ⟨.cons hbc .nil, fun v hv => by
    simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.mem_cons,
      List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl
    · exact h.mem_right
    · exact hc⟩

lemma Reach.of_mem {W : Set V} {a b : V} (p : G.Walk a b) (hp : Within W p) {v : V}
    (hv : v ∈ p.support) : Reach G W a v := by
  classical
  refine ⟨p.takeUntil v hv, fun w hw => hp w ?_⟩
  exact p.support_takeUntil_subset_support hv hw

/-- A shortest walk inside `W` has no chord inside `W`. -/
lemma mem_edges_of_min {W : Set V} {x y : V} (p : G.Walk x y) (hpW : Within W p)
    (hmin : ∀ q : G.Walk x y, Within W q → p.length ≤ q.length) {u v : V}
    (hu : u ∈ p.support) (hv : v ∈ p.support) (huv : G.Adj u v) : s(u, v) ∈ p.edges := by
  obtain ⟨i, hi, hil⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.1 hu
  obtain ⟨j, hj, hjl⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.1 hv
  wlog hij : i < j generalizing u v i j
  · have hne : i ≠ j := by
      rintro rfl
      exact huv.ne (hi.symm.trans hj)
    rw [Sym2.eq_swap]
    exact this hv hu huv.symm j hj hjl i hi hil (by omega)
  by_contra hnot
  by_cases hj1 : j = i + 1
  · subst hj1
    exact hnot (SimpleGraph.Walk.mk_mem_edges_iff_exists p |>.2 ⟨i, by omega, by rw [hi, hj]⟩)
  · let q : G.Walk x y := ((p.take i).copy rfl hi).append
      (.cons huv ((p.drop j).copy hj rfl))
    have hql : q.length = i + (1 + (p.length - j)) := by
      simp [q, SimpleGraph.Walk.take_length, SimpleGraph.Walk.drop_length]
      omega
    have hq : Within W q := by
      intro w hw
      simp only [q, SimpleGraph.Walk.mem_support_append_iff, SimpleGraph.Walk.support_copy,
        SimpleGraph.Walk.support_cons, List.mem_cons] at hw
      apply hpW
      rcases hw with hw | rfl | hw
      · rw [SimpleGraph.Walk.support_take] at hw
        exact List.mem_of_mem_take hw
      · exact hu
      · rw [SimpleGraph.Walk.drop_support_eq_support_drop_min] at hw
        exact List.mem_of_mem_drop hw
    have := hmin q hq
    omega

/-- A shortest walk inside `W` between two vertices that can be joined inside `W`, as a path. -/
lemma exists_min {W : Set V} {x y : V} (h : Reach G W x y) :
    ∃ p : G.Walk x y, p.IsPath ∧ Within W p ∧
      ∀ q : G.Walk x y, Within W q → p.length ≤ q.length := by
  classical
  let P : ℕ → Prop := fun n => ∃ p : G.Walk x y, Within W p ∧ p.length = n
  have hP : ∃ n, P n := by
    obtain ⟨p, hp⟩ := h
    exact ⟨_, p, hp, rfl⟩
  obtain ⟨p, hp, hpl⟩ := Nat.find_spec hP
  have hmin : ∀ q : G.Walk x y, Within W q → p.length ≤ q.length := fun q hq => by
    rw [hpl]
    exact Nat.find_min' hP ⟨q, hq, rfl⟩
  refine ⟨p.bypass, p.bypass_isPath, fun v hv => hp v (p.support_bypass_subset_support hv),
    fun q hq => (p.length_bypass_le_length).trans (hmin q hq)⟩

lemma Reach.refl {W : Set V} {a : V} (h : a ∈ W) : Reach G W a a :=
  ⟨.nil, fun v hv => by
    simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hv
    exact hv ▸ h⟩

/-- Reachability inside `W` stays inside the part of `W` reachable from the start. -/
lemma Reach.lift {W : Set V} {a b : V} (h : Reach G W a b) :
    Reach G {v | Reach G W a v} a b := by
  obtain ⟨p, hp⟩ := h
  exact ⟨p, fun v hv => Reach.of_mem p hp hv⟩

/-- If a walk from `a` stays in `W` apart from visits to `x ≠ a`, then `x` has a neighbour
reachable from `a` inside `W`. -/
lemma exists_nbr {W : Set V} {a b x : V} (p : G.Walk a b) (hp : Within (insert x W) p)
    (hx : x ∈ p.support) (hxa : x ≠ a) : ∃ w, G.Adj w x ∧ Reach G W a w := by
  classical
  have key : ∀ r : G.Walk x a, r.support.count x = 1 → Within (insert x W) r →
      ∃ w, G.Adj w x ∧ Reach G W a w := by
    intro r
    cases r with
    | nil => exact absurd rfl hxa
    | cons h r' =>
      intro hc hr
      rw [SimpleGraph.Walk.support_cons, List.count_cons_self] at hc
      have hxr : x ∉ r'.support := fun hm => by
        have := List.count_pos_iff.2 hm
        omega
      refine ⟨_, h.symm, Reach.symm ⟨r', fun v hv => ?_⟩⟩
      rcases hr v (by simp [hv]) with rfl | hvW
      · exact absurd hv hxr
      · exact hvW
  refine key (p.takeUntil x hx).reverse ?_ fun v hv => hp v ?_
  · rw [SimpleGraph.Walk.support_reverse, List.count_reverse]
    exact p.count_support_takeUntil_eq_one hx
  · rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hv
    exact p.support_takeUntil_subset_support hx hv

/-- In a chordal graph, a minimal `a`–`b` separator inside `U` is a clique. -/
lemma adj_of_minimal (hG : IsChordal G) {U S : Set V} {a b : V} (ha : a ∉ S) (hb : b ∉ S)
    (hsep : ¬ Reach G (U \ S) a b) (hmin : ∀ x ∈ S, Reach G (U \ (S \ {x})) a b)
    {x y : V} (hx : x ∈ S) (hy : y ∈ S) (hxy : x ≠ y) : G.Adj x y := by
  classical
  by_contra hnadj
  have hdisj : ∀ v, Reach G (U \ S) a v → Reach G (U \ S) b v → False :=
    fun v h1 h2 => hsep (h1.trans h2.symm)
  -- every vertex of `S` has neighbours on both sides
  have nbr : ∀ z ∈ S, (∃ w, G.Adj w z ∧ Reach G (U \ S) a w) ∧
      (∃ w, G.Adj w z ∧ Reach G (U \ S) b w) := by
    intro z hz
    obtain ⟨p, hp⟩ := hmin z hz
    have hW : Within (insert z (U \ S)) p := by
      intro v hv
      obtain ⟨hvU, hvS⟩ := hp v hv
      by_cases hvz : v = z
      · exact Or.inl hvz
      · exact Or.inr ⟨hvU, fun h => hvS ⟨h, hvz⟩⟩
    have hzp : z ∈ p.support := by
      by_contra hzp
      refine hsep ⟨p, fun v hv => ?_⟩
      rcases hW v hv with rfl | h
      · exact absurd hv hzp
      · exact h
    refine ⟨exists_nbr p hW hzp fun h => ha (h ▸ hz), exists_nbr p.reverse (fun v hv => hW v
      (by simpa using hv)) (by simpa using hzp) fun h => hb (h ▸ hz)⟩
  -- a shortest `x`–`y` walk through each side
  have side : ∀ c, c ∉ S → (∃ w, G.Adj w x ∧ Reach G (U \ S) c w) →
      (∃ w, G.Adj w y ∧ Reach G (U \ S) c w) →
      ∃ P : G.Walk x y, P.IsPath ∧ Within (insert x (insert y {v | Reach G (U \ S) c v})) P ∧
        ∀ q : G.Walk x y, Within (insert x (insert y {v | Reach G (U \ S) c v})) q →
          P.length ≤ q.length := by
    rintro c - ⟨w, hwx, hw⟩ ⟨w', hwy, hw'⟩
    apply exists_min
    have hsub : {v | Reach G (U \ S) c v} ⊆ insert x (insert y {v | Reach G (U \ S) c v}) :=
      fun v hv => Or.inr (Or.inr hv)
    exact ((((Reach.refl (Set.mem_insert x _)).step hwx.symm (Or.inr (Or.inr hw))).trans
      (hw.lift.symm.mono hsub)).trans (hw'.lift.mono hsub)).step hwy (Or.inr (Or.inl rfl))
  obtain ⟨P, hP, hPW, hPmin⟩ := side a ha (nbr x hx).1 (nbr y hy).1
  obtain ⟨Q, hQ, hQW, hQmin⟩ := side b hb (nbr x hx).2 (nbr y hy).2
  have hlen : ∀ R : G.Walk x y, 2 ≤ R.length := by
    intro R
    by_contra h
    rcases (by omega : R.length = 0 ∨ R.length = 1) with hR | hR
    · exact hxy (SimpleGraph.Walk.eq_of_length_eq_zero hR)
    · exact hnadj (SimpleGraph.Walk.adj_of_length_eq_one hR)
  -- a vertex of `P` other than `x`, `y` is on the `a` side
  have onP : ∀ v ∈ P.support, v ≠ x → v ≠ y → Reach G (U \ S) a v := by
    intro v hv hvx hvy
    rcases hPW v hv with h | h | h
    · exact absurd h hvx
    · exact absurd h hvy
    · exact h
  have onQ : ∀ v ∈ Q.support, v ≠ x → v ≠ y → Reach G (U \ S) b v := by
    intro v hv hvx hvy
    rcases hQW v hv with h | h | h
    · exact absurd h hvx
    · exact absurd h hvy
    · exact h
  have hdis : P.support.tail.Disjoint Q.reverse.support.tail := by
    intro v hvP hvQ
    have hPn := hP.support_nodup
    have hQn := hQ.reverse.support_nodup
    rw [← SimpleGraph.Walk.cons_tail_support] at hPn hQn
    have hvx : v ≠ x := fun h => (List.nodup_cons.1 hPn).1 (h ▸ hvP)
    have hvy : v ≠ y := fun h => (List.nodup_cons.1 hQn).1 (h ▸ hvQ)
    have hvQ' : v ∈ Q.support := by
      have := List.mem_of_mem_tail hvQ
      simpa using this
    exact hdisj v (onP v (List.mem_of_mem_tail hvP) hvx hvy) (onQ v hvQ' hvx hvy)
  have hC := hP.isCycle_append hQ.reverse hdis (Or.inl (by have := hlen P; omega))
  have h4 : 4 ≤ (P.append Q.reverse).length := by
    rw [SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_reverse]
    have := hlen P
    have := hlen Q
    omega
  obtain ⟨u, hu, v, hv, huv, hne⟩ := hG x _ hC h4
  rw [SimpleGraph.Walk.edges_append, SimpleGraph.Walk.edges_reverse, List.mem_append,
    List.mem_reverse] at hne
  simp only [SimpleGraph.Walk.mem_support_append_iff, SimpleGraph.Walk.support_reverse,
    List.mem_reverse] at hu hv
  have caseP : u ∈ P.support → v ∈ P.support → False := fun h1 h2 =>
    hne (Or.inl (mem_edges_of_min P hPW hPmin h1 h2 huv))
  have caseQ : u ∈ Q.support → v ∈ Q.support → False := fun h1 h2 =>
    hne (Or.inr (mem_edges_of_min Q hQW hQmin h1 h2 huv))
  have mixed : ∀ u' v', u' ∈ P.support → u' ∉ Q.support → v' ∈ Q.support → v' ∉ P.support →
      G.Adj u' v' → False := by
    intro u' v' h1 h2 h3 h4 hadj
    have hu' := onP u' h1 (fun h => h2 (h ▸ Q.start_mem_support))
      (fun h => h2 (h ▸ Q.end_mem_support))
    have hv' := onQ v' h3 (fun h => h4 (h ▸ P.start_mem_support))
      (fun h => h4 (h ▸ P.end_mem_support))
    exact hdisj v' (hu'.step hadj hv'.mem_right) hv'
  rcases hu with huP | huQ <;> rcases hv with hvP | hvQ
  · exact caseP huP hvP
  · by_cases huQ : u ∈ Q.support
    · exact caseQ huQ hvQ
    · by_cases hvP : v ∈ P.support
      · exact caseP huP hvP
      · exact mixed u v huP huQ hvQ hvP huv
  · by_cases hvQ : v ∈ Q.support
    · exact caseQ huQ hvQ
    · by_cases huP : u ∈ P.support
      · exact caseP huP hvP
      · exact mixed v u hvP hvQ huQ huP huv.symm
  · exact caseQ huQ hvQ

/-- `v ∈ U` is simplicial in `U`: its neighbours in `U` are pairwise adjacent. -/
def Simp (G : SimpleGraph V) (U : Set V) (v : V) : Prop :=
  v ∈ U ∧ ∀ x ∈ U, ∀ y ∈ U, G.Adj v x → G.Adj v y → x ≠ y → G.Adj x y

/-- `U` is a clique of `G`. -/
def Complete (G : SimpleGraph V) (U : Set V) : Prop := ∀ x ∈ U, ∀ y ∈ U, x ≠ y → G.Adj x y

lemma simp_of_complete {U : Set V} {v : V} (h : Complete G U) (hv : v ∈ U) : Simp G U v :=
  ⟨hv, fun x hx y hy _ _ hxy => h x hx y hy hxy⟩

variable [DecidableEq V]

/-- A vertex simplicial in `U₁ ⊇ S`, reachable from `c` in `U \ S`, is simplicial in `U` when
`U₁` holds every vertex of `U \ S` reachable from `c`. -/
lemma simp_lift {U U₁ S : Set V} {c s : V} (hU₁ : ∀ v ∈ U, v ∈ S ∨ Reach G (U \ S) c v → v ∈ U₁)
    (hsU : s ∈ U) (hs : Reach G (U \ S) c s) (hsim : Simp G U₁ s) : Simp G U s := by
  refine ⟨hsU, fun x hx y hy hsx hsy hxy => hsim.2 x ?_ y ?_ hsx hsy hxy⟩
  · refine hU₁ x hx ?_
    by_cases hxS : x ∈ S
    · exact Or.inl hxS
    · exact Or.inr (hs.step hsx ⟨hx, hxS⟩)
  · refine hU₁ y hy ?_
    by_cases hyS : y ∈ S
    · exact Or.inl hyS
    · exact Or.inr (hs.step hsy ⟨hy, hyS⟩)

/-- **Dirac's lemma**, inside a vertex set `U`: a clique, or two non-adjacent simplicial
vertices. -/
lemma dirac (hG : IsChordal G) : ∀ (n : ℕ) (U : Finset V), #U = n →
    Complete G U ∨ ∃ u v, u ≠ v ∧ ¬ G.Adj u v ∧ Simp G U u ∧ Simp G U v := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro U hUn
  by_cases hc : Complete G U
  · exact Or.inl hc
  right
  simp only [Complete, not_forall] at hc
  obtain ⟨a, haU, b, hbU, hab, hnadj⟩ := hc
  -- a smallest separator
  let T : Finset V := (U.erase a).erase b
  let C : Finset (Finset V) := T.powerset.filter fun S => ¬ Reach G (↑U \ ↑S) a b
  have hT : T ∈ C := by
    refine mem_filter.2 ⟨mem_powerset_self _, ?_⟩
    rintro ⟨p, hp⟩
    cases p with
    | nil => exact hab rfl
    | cons h p' =>
      rename_i w
      obtain ⟨hwU, hwT⟩ := hp w (by simp)
      have : w = a ∨ w = b := by
        by_contra h'
        push Not at h'
        exact hwT (by simp [T, h'.1, h'.2, hwU])
      rcases this with rfl | rfl
      · exact h.ne rfl
      · exact hnadj h
  obtain ⟨S, hSC, hSmin⟩ := C.exists_min_image card ⟨T, hT⟩
  obtain ⟨hST, hsep⟩ := mem_filter.1 hSC
  have hST' : S ⊆ T := mem_powerset.1 hST
  have haS : a ∉ S := fun h => by simpa [T] using hST' h
  have hbS : b ∉ S := fun h => by simpa [T] using hST' h
  have hSU : ∀ x ∈ S, x ∈ U := fun x hx => by
    have := hST' hx
    simp only [T, mem_erase] at this
    exact this.2.2
  have hmin : ∀ x ∈ (S : Set V), Reach G (↑U \ ((S : Set V) \ {x})) a b := by
    intro x hx
    by_contra h
    have hmem : S.erase x ∈ C := mem_filter.2 ⟨mem_powerset.2 ((erase_subset _ _).trans hST'),
      by rwa [coe_erase]⟩
    have := hSmin _ hmem
    have := card_erase_lt_of_mem (s := S) hx
    omega
  have hS : ∀ x ∈ (S : Set V), ∀ y ∈ (S : Set V), x ≠ y → G.Adj x y :=
    fun x hx y hy hxy => adj_of_minimal hG haS hbS hsep hmin hx hy hxy
  -- a simplicial vertex on each side
  have side : ∀ c d, c ∈ U → c ∉ S → d ∈ U → d ∉ S → ¬ Reach G (↑U \ ↑S) c d →
      ∃ s, s ∈ U ∧ Reach G (↑U \ ↑S) c s ∧ Simp G U s := by
    intro c d hcU hcS hdU hdS hcd
    let U₁ : Finset V := S ∪ U.filter fun v => Reach G (↑U \ ↑S) c v
    have hU₁U : U₁ ⊆ U := union_subset (fun x hx => hSU x hx) (filter_subset _ _)
    have hdU₁ : d ∉ U₁ := by
      simp only [U₁, mem_union, mem_filter, not_or, not_and]
      exact ⟨hdS, fun _ => hcd⟩
    have hlt : #U₁ < n := hUn ▸ card_lt_card ((ssubset_iff_of_subset hU₁U).2 ⟨d, hdU, hdU₁⟩)
    have hlift : ∀ v ∈ (U : Set V), v ∈ (S : Set V) ∨ Reach G (↑U \ ↑S) c v →
        v ∈ (U₁ : Set V) := by
      intro v hv h
      simp only [U₁, coe_union, coe_filter, Set.mem_union, Set.mem_ofPred_eq] at h ⊢
      rcases h with h | h
      · exact Or.inl h
      · exact Or.inr ⟨hv, h⟩
    have hcc : Reach G (↑U \ ↑S) c c := Reach.refl ⟨hcU, hcS⟩
    rcases ih _ hlt U₁ rfl with hcomp | ⟨u, v, huv, hnuv, hu, hv⟩
    · refine ⟨c, hcU, hcc, simp_lift hlift hcU hcc (simp_of_complete hcomp ?_)⟩
      exact hlift c hcU (Or.inr hcc)
    · have : u ∉ S ∨ v ∉ S := by
        by_contra h
        push Not at h
        exact hnuv (hS u h.1 v h.2 huv)
      have key : ∀ s, Simp G U₁ s → s ∉ S →
          ∃ s, s ∈ U ∧ Reach G (↑U \ ↑S) c s ∧ Simp G U s := by
        intro s hs hsS
        have hs1 := hs.1
        simp only [U₁, coe_union, coe_filter, Set.mem_union, Set.mem_ofPred_eq] at hs1
        rcases hs1 with h | ⟨hsU, hreach⟩
        · exact absurd h hsS
        · exact ⟨s, hsU, hreach, simp_lift hlift hsU hreach hs⟩
      rcases this with h | h
      · exact key u hu h
      · exact key v hv h
  obtain ⟨s₁, -, h₁, hs₁⟩ := side a b haU haS hbU hbS hsep
  obtain ⟨s₂, -, h₂, hs₂⟩ := side b a hbU hbS haU haS fun h => hsep h.symm
  refine ⟨s₁, s₂, ?_, ?_, hs₁, hs₂⟩
  · rintro rfl
    exact hsep (h₁.trans h₂.symm)
  · intro h
    exact hsep ((h₁.step h h₂.mem_right).trans h₂.symm)

/-- Every nonempty vertex set of a chordal graph has a simplicial vertex. -/
lemma exists_simp (hG : IsChordal G) (U : Finset V) (hU : U.Nonempty) : ∃ v, Simp G U v := by
  rcases dirac hG _ U rfl with h | ⟨u, -, -, -, hu, -⟩
  · obtain ⟨v, hv⟩ := hU
    exact ⟨v, simp_of_complete h hv⟩
  · exact ⟨u, hu⟩

/-- A proper colouring of `U` with colours below `k`, when `G` has no `(k + 1)`-clique. -/
lemma exists_coloring (hG : IsChordal G) {k : ℕ} (hk : G.CliqueFree (k + 1)) :
    ∀ (n : ℕ) (U : Finset V), #U = n →
      ∃ f : V → ℕ, (∀ x ∈ U, f x < k) ∧ ∀ x ∈ U, ∀ y ∈ U, G.Adj x y → f x ≠ f y := by
  classical
  intro n
  induction n with
  | zero =>
    intro U hU
    rw [card_eq_zero] at hU
    subst hU
    exact ⟨fun _ => 0, by simp, by simp⟩
  | succ n ih =>
  intro U hU
  obtain ⟨v, hvU, hv⟩ := exists_simp hG U (card_pos.1 (by omega))
  obtain ⟨f, hf, hfp⟩ := ih (U.erase v) (by rw [card_erase_of_mem hvU]; omega)
  let N : Finset V := U.filter (G.Adj v)
  have hvN : v ∉ N := by simp [N]
  -- `N` and `v` form a clique, so `N` has fewer than `k` vertices
  have hNk : #N < k := by
    by_contra h
    push Not at h
    obtain ⟨t, ht, htc⟩ := exists_subset_card_eq (show k + 1 ≤ #(insert v N) by
      rw [card_insert_of_notMem hvN]
      omega)
    refine hk t ⟨fun x hx y hy hxy => ?_, htc⟩
    have hx' := ht hx
    have hy' := ht hy
    simp only [N, mem_insert, mem_filter] at hx' hy'
    rcases hx' with rfl | ⟨hxU, hvx⟩ <;> rcases hy' with rfl | ⟨hyU, hvy⟩
    · exact absurd rfl hxy
    · exact hvy
    · exact hvx.symm
    · exact hv x hxU y hyU hvx hvy hxy
  obtain ⟨c, hc, hcN⟩ := exists_mem_notMem_of_card_lt_card (s := N.image f) (t := range k)
    (by rw [card_range]; exact card_image_le.trans_lt hNk)
  have hck : c < k := mem_range.1 hc
  refine ⟨Function.update f v c, fun x hx => ?_, fun x hx y hy hxy => ?_⟩
  · by_cases hxv : x = v
    · subst hxv
      simpa using hck
    · rw [Function.update_of_ne hxv]
      exact hf x (mem_erase.2 ⟨hxv, hx⟩)
  · have hfree : ∀ y ∈ U, G.Adj v y → f y ≠ c := fun y hy hvy h =>
      hcN (mem_image.2 ⟨y, mem_filter.2 ⟨hy, hvy⟩, h⟩)
    by_cases hxv : x = v
    · subst hxv
      have hyv : y ≠ x := hxy.ne.symm
      rw [Function.update_self, Function.update_of_ne hyv]
      exact (hfree y hy hxy).symm
    · by_cases hyv : y = v
      · subst hyv
        rw [Function.update_self, Function.update_of_ne hxv]
        exact hfree x hx hxy.symm
      · rw [Function.update_of_ne hxv, Function.update_of_ne hyv]
        exact hfp x (mem_erase.2 ⟨hxv, hx⟩) y (mem_erase.2 ⟨hyv, hy⟩) hxy

/-- In a cycle of length at least `4` with no chord, the start has two non-adjacent neighbours on
the cycle. -/
lemma exists_of_chordless {v : V} (c : G.Walk v v) (hc : c.IsCycle) (h4 : 4 ≤ c.length)
    (hno : ∀ x ∈ c.support, ∀ y ∈ c.support, G.Adj x y → s(x, y) ∈ c.edges) :
    ∃ w ∈ c.support, ∃ z ∈ c.support, G.Adj v w ∧ G.Adj v z ∧ w ≠ z ∧ ¬ G.Adj w z := by
  cases c with
  | nil => simp at h4
  | cons h p =>
  rename_i w
  obtain ⟨hp, -⟩ := (SimpleGraph.Walk.cons_isCycle_iff p h).1 hc
  obtain ⟨z, h', q, hq⟩ : ∃ z, ∃ (h' : G.Adj v z) (q : G.Walk z w), p.reverse = .cons h' q := by
    cases hr : p.reverse with
    | nil => exact absurd rfl h.ne
    | cons h' q => exact ⟨_, h', q, rfl⟩
  have hrp : (SimpleGraph.Walk.cons h' q).IsPath := hq ▸ hp.reverse
  have hqp : q.IsPath := (SimpleGraph.Walk.cons_isPath_iff h' q).1 hrp |>.1
  have hlen : 2 ≤ q.length := by
    have h1 : p.reverse.length = p.length := SimpleGraph.Walk.length_reverse p
    rw [hq, SimpleGraph.Walk.length_cons] at h1
    rw [SimpleGraph.Walk.length_cons] at h4
    omega
  have hzp : z ∈ p.support := by
    have : z ∈ p.reverse.support := by rw [hq]; simp
    simpa using this
  have hwz : w ≠ z := by
    rintro rfl
    have := SimpleGraph.Walk.isPath_iff_nil.1 hqp
    rw [← SimpleGraph.Walk.length_eq_zero_iff] at this
    omega
  refine ⟨w, by simp, z, by simp [hzp], h, h', hwz, fun hadj => ?_⟩
  have he := hno w (by simp) z (by simp [hzp]) hadj
  rw [SimpleGraph.Walk.edges_cons, List.mem_cons] at he
  rcases he with he | he
  · rcases Sym2.eq_iff.1 he with ⟨h1, -⟩ | ⟨-, h2⟩
    · exact h.ne h1.symm
    · exact h'.ne h2.symm
  · have he' : s(w, z) ∈ p.reverse.edges := by
      rw [SimpleGraph.Walk.edges_reverse]
      exact List.mem_reverse.2 he
    rw [hq, SimpleGraph.Walk.edges_cons, List.mem_cons] at he'
    rcases he' with he' | he'
    · rcases Sym2.eq_iff.1 he' with ⟨h1, -⟩ | ⟨h1, h2⟩
      · exact h.ne h1.symm
      · exact h'.ne h2.symm
    · rw [Sym2.eq_swap] at he'
      have := hqp.length_eq_one_of_mem_edges he'
      omega

/-- A closed walk that is not `nil` visits each of its vertices after the start. -/
lemma mem_support_iff_mem_tail {v x : V} (c : G.Walk v v) (hc : ¬ c.Nil) :
    x ∈ c.support ↔ x ∈ c.support.tail := by
  refine ⟨fun hx => ?_, List.mem_of_mem_tail⟩
  rw [SimpleGraph.Walk.mem_support_iff] at hx
  rcases hx with rfl | hx
  · exact c.end_mem_tail_support hc
  · exact hx

/-- If every nonempty finite vertex set has a simplicial vertex, `G` is chordal. -/
lemma isChordal_of_simp (h : ∀ U : Finset V, U.Nonempty → ∃ v, Simp G U v) : IsChordal G := by
  classical
  intro u c hc h4
  by_contra hno
  push Not at hno
  obtain ⟨v, hvU, hv⟩ := h c.support.toFinset ⟨u, by simp⟩
  have hvc : v ∈ c.support := by simpa using hvU
  let c' := c.rotate v hvc
  have hcn : ¬ c.Nil := fun hn => by
    rw [← SimpleGraph.Walk.length_eq_zero_iff] at hn
    omega
  have hc'n : ¬ c'.Nil := fun hn => by
    rw [← SimpleGraph.Walk.length_eq_zero_iff, SimpleGraph.Walk.length_rotate] at hn
    omega
  have hsupp : ∀ x, x ∈ c'.support ↔ x ∈ c.support := fun x => by
    rw [mem_support_iff_mem_tail c' hc'n, mem_support_iff_mem_tail c hcn]
    exact (SimpleGraph.Walk.support_rotate c v hvc).mem_iff
  have hedges : ∀ e, e ∈ c'.edges ↔ e ∈ c.edges := fun e =>
    (SimpleGraph.Walk.rotate_edges c v hvc).mem_iff
  obtain ⟨w, hw, z, hz, hvw, hvz, hwz, hnwz⟩ := exists_of_chordless c' (hc.rotate hvc)
    (by rw [SimpleGraph.Walk.length_rotate]; exact h4) fun x hx y hy hxy => (hedges _).2
      (hno x ((hsupp x).1 hx) y ((hsupp y).1 hy) hxy)
  exact hnwz (hv w (by simpa using (hsupp w).1 hw) z (by simpa using (hsupp z).1 hz) hvw hvz hwz)

end GraphClassics.Chordal

open GraphClassics.Chordal in
/-- **Dirac (1961)**: a finite chordal graph that is not complete has two non-adjacent
simplicial vertices (vertices whose neighbourhood is a clique). -/
theorem SimpleGraph.exists_two_simplicial_of_isChordal {V : Type*} [Fintype V]
    (G : SimpleGraph V) (hG : IsChordal G) {a b : V} (hab : a ≠ b) (hnadj : ¬ G.Adj a b) :
    ∃ u v, u ≠ v ∧ ¬ G.Adj u v ∧ G.IsClique (G.neighborSet u) ∧ G.IsClique (G.neighborSet v) := by
  classical
  have hsimp : ∀ v, Simp G (univ : Finset V) v → G.IsClique (G.neighborSet v) :=
    fun v hv x hx y hy hxy => hv.2 x (by simp) y (by simp) hx hy hxy
  rcases dirac hG _ (univ : Finset V) rfl with h | ⟨u, v, huv, hnuv, hu, hv⟩
  · exact absurd (h a (by simp) b (by simp) hab) hnadj
  · exact ⟨u, v, huv, hnuv, hsimp u hu, hsimp v hv⟩

open GraphClassics.Chordal in
/-- **Every nonempty finite chordal graph has a simplicial vertex** (Dirac 1961). -/
theorem SimpleGraph.exists_simplicial_of_isChordal {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) (hG : IsChordal G) : ∃ v, G.IsClique (G.neighborSet v) := by
  classical
  obtain ⟨v, hv⟩ := exists_simp hG (univ : Finset V) univ_nonempty
  exact ⟨v, fun x hx y hy hxy => hv.2 x (by simp) y (by simp) hx hy hxy⟩

open GraphClassics.Chordal in
/-- **Chordal graphs have chromatic number equal to clique number** (Hajnal–Surányi 1958,
Berge 1960): a finite chordal graph with no `(k + 1)`-clique is `k`-colourable. -/
theorem SimpleGraph.colorable_of_isChordal_of_cliqueFree {V : Type*} [Fintype V]
    (G : SimpleGraph V) (hG : IsChordal G) {k : ℕ} (hk : G.CliqueFree (k + 1)) :
    G.Colorable k := by
  classical
  obtain ⟨f, hf, hfp⟩ := exists_coloring hG hk _ (univ : Finset V) rfl
  exact ⟨SimpleGraph.Coloring.mk (fun x => (⟨f x, hf x (mem_univ x)⟩ : Fin k))
    fun {x y} hxy h => hfp x (mem_univ x) y (mem_univ y) hxy (congrArg Fin.val h)⟩

open GraphClassics.Chordal in
/-- **Chordal graphs are those with simplicial vertices everywhere** (Fulkerson–Gross 1965,
perfect elimination orderings): `G` is chordal exactly when every nonempty finite vertex set `U`
has a vertex whose neighbours in `U` are pairwise adjacent. -/
theorem SimpleGraph.isChordal_iff_forall_exists_simplicial {V : Type*} (G : SimpleGraph V) :
    IsChordal G ↔ ∀ U : Finset V, U.Nonempty → ∃ v ∈ U, ∀ x ∈ U, ∀ y ∈ U,
      G.Adj v x → G.Adj v y → x ≠ y → G.Adj x y := by
  classical
  constructor
  · intro hG U hU
    obtain ⟨v, hv, hv'⟩ := exists_simp hG U hU
    exact ⟨v, hv, hv'⟩
  · intro h
    exact isChordal_of_simp fun U hU => by
      obtain ⟨v, hv, hv'⟩ := h U hU
      exact ⟨v, hv, hv'⟩
