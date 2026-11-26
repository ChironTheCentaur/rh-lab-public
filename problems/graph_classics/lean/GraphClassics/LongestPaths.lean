import Mathlib.Combinatorics.SimpleGraph.Metric

/-!
# Two longest paths share a vertex

In a finite connected graph, any two longest paths have a common vertex:
`SimpleGraph.Connected.exists_mem_support_of_forall_length_le`. (This is the classical
observation behind Gallai's 1966 question whether all longest paths share a vertex.)

## Proof

Suppose longest paths `p` and `q` (of length `L`) are disjoint. Take `x` on `p` and `y` on `q`
at least distance and a shortest walk `w` from `x` to `y`; it meets `p` only in `x` and `q` only
in `y`. The longer of the two pieces of `p` at `x`, then `w`, then the longer piece of `q` at
`y`, is a path of length at least `L/2 + 1 + L/2 > L`.
-/

set_option linter.unusedSectionVars false

namespace GraphClassics.LongestPaths

open Finset SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

/-- The longer piece of a path at one of its vertices. -/
lemma exists_half {a b : V} {p : G.Walk a b} (hp : p.IsPath) {x : V} (hx : x ∈ p.support) :
    ∃ (e : V) (R : G.Walk x e), R.IsPath ∧ p.length ≤ 2 * R.length ∧
      ∀ z ∈ R.support, z ∈ p.support := by
  have hsum : (p.takeUntil x hx).length + (p.dropUntil x hx).length = p.length := by
    rw [← Walk.length_append, p.take_spec hx]
  by_cases h : p.length ≤ 2 * (p.dropUntil x hx).length
  · exact ⟨b, p.dropUntil x hx, hp.dropUntil hx, h,
      fun z hz => p.support_dropUntil_subset_support hx hz⟩
  · refine ⟨a, (p.takeUntil x hx).reverse, (hp.takeUntil hx).reverse, ?_, fun z hz => ?_⟩
    · rw [Walk.length_reverse]
      omega
    · rw [Walk.support_reverse, List.mem_reverse] at hz
      exact p.support_takeUntil_subset_support hx hz

lemma not_mem_tail {u v : V} {r : G.Walk u v} (hr : r.IsPath) : u ∉ r.support.tail := by
  have := (Walk.isPath_def r).1 hr
  rw [← Walk.cons_tail_support, List.nodup_cons] at this
  exact this.1

lemma exists_common (hc : G.Connected) {a b c d : V} (p : G.Walk a b) (q : G.Walk c d)
    (hp : p.IsPath) (hq : q.IsPath)
    (hpmax : ∀ (u v : V) (r : G.Walk u v), r.IsPath → r.length ≤ p.length)
    (hqmax : ∀ (u v : V) (r : G.Walk u v), r.IsPath → r.length ≤ q.length) :
    ∃ x, x ∈ p.support ∧ x ∈ q.support := by
  by_contra hdis
  push Not at hdis
  have hL : q.length = p.length := le_antisymm (hpmax _ _ q hq) (hqmax _ _ p hp)
  obtain ⟨⟨x, y⟩, hxy, hmin⟩ := (p.support.toFinset ×ˢ q.support.toFinset).exists_min_image
    (fun z => G.dist z.1 z.2) ⟨(a, c), by simp⟩
  simp only [mem_product, List.mem_toFinset] at hxy
  obtain ⟨hx, hy⟩ := hxy
  have hmin' : ∀ x' ∈ p.support, ∀ y' ∈ q.support, G.dist x y ≤ G.dist x' y' :=
    fun x' hx' y' hy' => hmin (x', y') (by simp [hx', hy'])
  obtain ⟨w, hw⟩ := hc.exists_walk_length_eq_dist x y
  have hne : x ≠ y := fun h => hdis x hx (h ▸ hy)
  have hwpos : 0 < w.length := by
    rcases Nat.eq_zero_or_pos w.length with h | h
    · exact (hne (Walk.eq_of_length_eq_zero h)).elim
    · exact h
  have hwP : w.IsPath := w.isPath_of_length_eq_dist hw
  -- `w` meets `p` only in `x` and `q` only in `y`
  have hinP : ∀ z ∈ w.support, z ∈ p.support → z = x := by
    intro z hz hzp
    obtain ⟨k, rfl, hk⟩ := Walk.mem_support_iff_exists_getVert.1 hz
    by_contra hk0
    have hk0' : k ≠ 0 := fun h => hk0 (by rw [h, Walk.getVert_zero])
    have h1 := hmin' _ hzp y hy
    have h2 := dist_le (w.drop k)
    rw [Walk.drop_length] at h2
    omega
  have hinQ : ∀ z ∈ w.support, z ∈ q.support → z = y := by
    intro z hz hzq
    obtain ⟨k, rfl, hk⟩ := Walk.mem_support_iff_exists_getVert.1 hz
    rcases hk.lt_or_eq with hk | rfl
    · have h1 := hmin' x hx _ hzq
      have h2 := dist_le (w.take k)
      rw [Walk.take_length] at h2
      have : k ⊓ w.length = k := min_eq_left hk.le
      omega
    · exact Walk.getVert_length w
  obtain ⟨e, R, hR, hRlen, hRsub⟩ := exists_half hp hx
  obtain ⟨f, S, hS, hSlen, hSsub⟩ := exists_half hq hy
  -- `w` followed by `S`
  have hT : (w.append S).IsPath := by
    refine (Walk.isPath_append w S).2 ⟨hwP, hS.tail, fun z hz₁ hz₂ => ?_⟩
    have hzS : z ∈ S.support := List.mem_of_mem_tail hz₂
    have := hinQ z hz₁ (hSsub z hzS)
    subst this
    exact not_mem_tail hS hz₂
  have htail : (w.append S).support.tail = w.support.tail ++ S.support.tail := by
    rw [Walk.support_append, List.tail_append_of_ne_nil (Walk.support_ne_nil w)]
  have hU : (R.reverse.append (w.append S)).IsPath := by
    refine (Walk.isPath_append _ _).2 ⟨hR.reverse, hT.tail, fun z hz₁ hz₂ => ?_⟩
    rw [Walk.support_reverse, List.mem_reverse] at hz₁
    have hzp := hRsub z hz₁
    rw [htail, List.mem_append] at hz₂
    rcases hz₂ with hz₂ | hz₂
    · have := hinP z (List.mem_of_mem_tail hz₂) hzp
      subst this
      exact not_mem_tail hwP hz₂
    · exact hdis z hzp (hSsub z (List.mem_of_mem_tail hz₂))
  have := hpmax _ _ _ hU
  rw [Walk.length_append, Walk.length_append, Walk.length_reverse] at this
  omega

end GraphClassics.LongestPaths

/-- **Two longest paths meet.** In a finite connected graph, two paths of the largest possible
length have a common vertex. -/
theorem SimpleGraph.Connected.exists_mem_support_of_forall_length_le {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} (hc : G.Connected) {a b c d : V} (p : G.Walk a b)
    (q : G.Walk c d) (hp : p.IsPath) (hq : q.IsPath)
    (hpmax : ∀ (u v : V) (r : G.Walk u v), r.IsPath → r.length ≤ p.length)
    (hqmax : ∀ (u v : V) (r : G.Walk u v), r.IsPath → r.length ≤ q.length) :
    ∃ x, x ∈ p.support ∧ x ∈ q.support :=
  GraphClassics.LongestPaths.exists_common hc p q hp hq hpmax hqmax
