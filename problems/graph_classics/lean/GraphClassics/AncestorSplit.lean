import GraphClassics.LongCycleGap
import GraphClassics.DiracCycle

/-!
# Splitting a layer of a rooted tree by ancestors, and closing cycles through the tree

This is the tree step of the Bondy–Simonovits theorem on even cycles in Verstraëte's form (2000).
Let `par : V → V` and a depth `d : V → ℕ` describe a rooted spanning tree of `G` (for instance a
breadth-first search tree): every vertex of positive depth is adjacent to `par v`, of depth one less,
and there is one vertex of depth `0`.

* `GraphClassics.AncestorSplit.exists_ancestor_split`: a set `S` of at least two vertices of one
  depth `i` splits into nonempty parts `A` and `S \ A` and a height `1 ≤ t ≤ i` such that, for
  `a ∈ A` and `b ∈ S \ A`, the ancestors `par^[t] a` and `par^[t] b` coincide while the tree paths
  `a, par a, …, par^[t] a` and `b, …, par^[t] b` meet nowhere else.
* `GraphClassics.AncestorSplit.exists_isCycle_of_split`: for such `a`, `b` and `t`, a path from `a`
  to `b` of length `ℓ` avoiding the two tree paths (except at `a` and `b`) closes into a cycle of
  length `ℓ + 2t`.

## Proof

`t` is the least height at which all of `S` has one ancestor (height `i` works, since there is one
vertex of depth `0`); at height `t - 1` the ancestor of a fixed `x ∈ S` defines `A`. Two tree paths
can only meet at equal depths, that is at equal heights, and a meeting below `t` would persist up to
height `t - 1`. The cycle is the path, then `par b, …, par^[t] b`, then `par^[t - 1] a, …, par a`.
-/

set_option linter.unusedSectionVars false

namespace GraphClassics.AncestorSplit

open Finset SimpleGraph GraphClassics.Ore GraphClassics.LongCycle

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

/-- Depth drops by one along `par` above depth `0`. -/
lemma depth_iterate {par : V → V} {d : V → ℕ} (hpar : ∀ v, 0 < d v → d (par v) + 1 = d v)
    (v : V) : ∀ s ≤ d v, d (par^[s] v) + s = d v := by
  intro s
  induction s with
  | zero => intro _; simp
  | succ s ih =>
    intro hs
    have h := ih (by omega)
    rw [Function.iterate_succ_apply']
    have := hpar (par^[s] v) (by omega)
    omega

/-- **Ancestor split.** A set of at least two vertices of depth `i` splits into two nonempty parts
whose tree paths up to height `t` meet only at the top. -/
theorem exists_ancestor_split {par : V → V} {d : V → ℕ}
    (hpar : ∀ v, 0 < d v → d (par v) + 1 = d v) (hroot : ∀ u v, d u = 0 → d v = 0 → u = v)
    (S : Finset V) {i : ℕ} (hS : ∀ s ∈ S, d s = i) {x y : V} (hx : x ∈ S) (hy : y ∈ S)
    (hxy : x ≠ y) :
    ∃ t, 1 ≤ t ∧ t ≤ i ∧ ∃ A ⊆ S, A.Nonempty ∧ (S \ A).Nonempty ∧
      ∀ a ∈ A, ∀ b ∈ S \ A, par^[t] a = par^[t] b ∧
        ∀ s ≤ t, ∀ s' ≤ t, par^[s] a = par^[s'] b → s = t ∧ s' = t := by
  classical
  have hex : ∃ t, ∀ u ∈ S, par^[t] u = par^[t] x := ⟨i, fun u hu => by
    have h1 := depth_iterate hpar u i (hS u hu).ge
    have h2 := depth_iterate hpar x i (hS x hx).ge
    exact hroot _ _ (by rw [hS u hu] at h1; omega) (by rw [hS x hx] at h2; omega)⟩
  have hspec := Nat.find_spec hex
  set t := Nat.find hex with ht
  have ht0 : 1 ≤ t := by
    rcases Nat.eq_zero_or_pos t with h | h
    · exact absurd (by simpa [h] using hspec y hy) (Ne.symm hxy)
    · exact h
  have hti : t ≤ i := Nat.find_min' hex fun u hu => by
    have h1 := depth_iterate hpar u i (hS u hu).ge
    have h2 := depth_iterate hpar x i (hS x hx).ge
    exact hroot _ _ (by rw [hS u hu] at h1; omega) (by rw [hS x hx] at h2; omega)
  have hnot : ¬ ∀ u ∈ S, par^[t - 1] u = par^[t - 1] x := Nat.find_min hex (by omega)
  push Not at hnot
  obtain ⟨u, huS, hu⟩ := hnot
  refine ⟨t, ht0, hti, S.filter (fun v => par^[t - 1] v = par^[t - 1] x), filter_subset _ _,
    ⟨x, by simp [hx]⟩, ⟨u, by simp [huS, hu]⟩, fun a ha b hb => ?_⟩
  simp only [mem_filter, mem_sdiff] at ha hb
  have hbx : par^[t - 1] b ≠ par^[t - 1] x := fun h => hb.2 ⟨hb.1, h⟩
  refine ⟨(hspec a ha.1).trans (hspec b hb.1).symm, fun s hs s' hs' e => ?_⟩
  have h1 := depth_iterate hpar a s (by rw [hS a ha.1]; omega)
  have h2 := depth_iterate hpar b s' (by rw [hS b hb.1]; omega)
  rw [e, hS a ha.1] at h1
  rw [hS b hb.1] at h2
  have hss : s = s' := by omega
  subst hss
  by_contra hne
  have hlt : s ≤ t - 1 := by omega
  apply hbx
  rw [← ha.2, show t - 1 = (t - 1 - s) + s by omega, Function.iterate_add_apply,
    Function.iterate_add_apply, e]

/-- The tree path `v, par v, …, par^[t] v` read as an index path. -/
lemma isIdxPath_iterate {par : V → V} {d : V → ℕ}
    (hpar : ∀ v, 0 < d v → d (par v) + 1 = d v ∧ G.Adj v (par v)) {v : V} {t : ℕ}
    (ht : t ≤ d v) : IsIdxPath G (fun s => par^[s] v) t := by
  have hd := depth_iterate (fun v h => (hpar v h).1) v
  refine ⟨fun s hs s' hs' e => ?_, fun s hs => ?_⟩
  · have h1 := hd s (by omega)
    have h2 := hd s' (by omega)
    dsimp only at e
    rw [e] at h1
    omega
  · dsimp only
    rw [Function.iterate_succ_apply']
    have h1 := hd s (by omega)
    exact (hpar _ (by omega)).2

/-- The support of a path as a path list. -/
lemma pathL_support {a b : V} (p : G.Walk a b) (hp : p.IsPath) : PathL G a b p.support := by
  refine ⟨⟨hp.support_nodup, p.isChain_adj_support⟩, ?_, ?_⟩
  · rw [← Walk.cons_tail_support]
    rfl
  · rw [List.getLast?_eq_some_getLast p.support_ne_nil, Walk.getLast_support]

/-- **Cycle through the tree.** For `a` and `b` as in the ancestor split, a path from `a` to `b`
avoiding the two tree paths closes into a cycle of length `ℓ + 2t`. -/
theorem exists_isCycle_of_split [DecidableRel G.Adj] {par : V → V} {d : V → ℕ}
    (hpar : ∀ v, 0 < d v → d (par v) + 1 = d v ∧ G.Adj v (par v)) {a b : V} {t : ℕ}
    (ht : 1 ≤ t) (hta : t ≤ d a) (htb : t ≤ d b) (htop : par^[t] a = par^[t] b)
    (hsep : ∀ s ≤ t, ∀ s' ≤ t, par^[s] a = par^[s'] b → s = t ∧ s' = t)
    (p : G.Walk a b) (hp : p.IsPath)
    (havoid : ∀ s, 1 ≤ s → s ≤ t → par^[s] a ∉ p.support ∧ par^[s] b ∉ p.support) :
    ∃ c, ∃ q : G.Walk c c, q.IsCycle ∧ q.length = p.length + 2 * t := by
  have hPa := isIdxPath_iterate hpar hta
  have hPb := isIdxPath_iterate hpar htb
  have hab : a ≠ b := fun e => by
    have := hsep 0 (by omega) 0 (by omega) (by simpa using e)
    omega
  have hlen : 1 ≤ p.length := by
    rcases Nat.eq_zero_or_pos p.length with h | h
    · exact absurd (Walk.eq_of_length_eq_zero h) hab
    · exact h
  have L1 := pathL_support p hp
  have L2 := pathL_seg hPb (s := 1) (t := t) ht le_rfl
  have hL2len : (seg (fun s => par^[s] b) 1 (t + 1 - 1)).length = t := by
    rw [length_seg]; omega
  have hL1len : p.support.length = p.length + 1 := Walk.length_support p
  have h12 : ∀ v ∈ p.support, v ∉ seg (fun s => par^[s] b) 1 (t + 1 - 1) := by
    intro v hv hv'
    obtain ⟨s, h1, h2, rfl⟩ := mem_seg.mp hv'
    exact (havoid s h1 (by omega)).2 hv
  have L12 := L1.append L2 (by simpa using hPb.2 0 (by omega)) h12
  rcases Nat.lt_or_ge 1 t with ht2 | ht1
  · have L3 := (pathL_seg hPa (s := 1) (t := t - 1) (by omega) (by omega)).reverse
    have hL3len : (seg (fun s => par^[s] a) 1 (t - 1 + 1 - 1)).reverse.length = t - 1 := by
      rw [List.length_reverse, length_seg]; omega
    have hadj : G.Adj ((fun s => par^[s] b) t) ((fun s => par^[s] a) (t - 1)) := by
      have := hPa.2 (t - 1) (by omega)
      rw [show t - 1 + 1 = t by omega] at this
      dsimp only at this ⊢
      rw [← htop]
      exact this.symm
    have h3 : ∀ v ∈ p.support ++ seg (fun s => par^[s] b) 1 (t + 1 - 1),
        v ∉ (seg (fun s => par^[s] a) 1 (t - 1 + 1 - 1)).reverse := by
      intro v hv hv'
      rw [List.mem_reverse] at hv'
      obtain ⟨s, h1, h2, rfl⟩ := mem_seg.mp hv'
      rcases List.mem_append.mp hv with hv | hv
      · exact (havoid s h1 (by omega)).1 hv
      · obtain ⟨s', h1', h2', e⟩ := mem_seg.mp hv
        have := hsep s (by omega) s' (by omega) e.symm
        omega
    have L := L12.append L3 hadj h3
    have hclose : G.Adj ((fun s => par^[s] a) 1) a := by
      simpa using (hPa.2 0 (by omega)).symm
    obtain ⟨c, q, hq, hql⟩ := GraphClassics.DiracCycle.exists_isCycle_of_cycleList
      (L.isCycleList hclose) (by simp only [List.length_append]; omega)
    refine ⟨c, q, hq, ?_⟩
    rw [hql]
    simp only [List.length_append] at hL1len hL2len hL3len ⊢
    omega
  · have htt : t = 1 := by omega
    have hclose : G.Adj ((fun s => par^[s] b) t) a := by
      have := (hPa.2 0 (by omega)).symm
      dsimp only at this ⊢
      rw [← htop, htt]
      simpa using this
    obtain ⟨c, q, hq, hql⟩ := GraphClassics.DiracCycle.exists_isCycle_of_cycleList
      (L12.isCycleList hclose) (by simp only [List.length_append]; omega)
    refine ⟨c, q, hq, ?_⟩
    rw [hql]
    simp only [List.length_append]
    omega

end GraphClassics.AncestorSplit
