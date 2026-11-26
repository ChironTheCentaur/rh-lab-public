import GraphClassics.ThetaSubgraph
import GraphClassics.AncestorSplit

/-!
# No long cycle with a chord between two consecutive layers of a `C₂ₖ`-free graph

This is the layer step of the Bondy–Simonovits theorem on even cycles, in the form of Pikhurko's
note (2012, Claim 3.1), which follows Verstraëte (2000). Let `par : V → V` and `d : V → ℕ` describe
a rooted spanning tree of `G` (for instance a breadth-first search tree; one vertex has depth `0`
and `v ~ par v`, of depth one less, whenever `d v > 0`).

* `GraphClassics.LayerTheta.exists_isCycle_of_theta`: if a copy of the cycle `ℤ / n` with the chord
  `{0, r}`, `n ≥ 2k`, has all its vertices at depths `i` or `i + 1`, `i + 1 ≤ k`, and every edge of
  the copy joins the two depths, then `G` has a cycle of length exactly `2k`.
* `GraphClassics.LayerTheta.exists_isCycle_of_layer_subgraph`: the same conclusion when some graph
  `H` whose edges are edges of `G` between depths `i` and `i + 1` has minimum degree at least
  `k ≥ 3`. So in a graph with no cycle of length `2k`, for `i ≤ k - 1` no subgraph between layers
  `i` and `i + 1` has minimum degree `k` or more.

## Proof

Let `S` be the vertices of the copy at depth `i`; there are at least two. Split `S` by tree ancestors
(`AncestorSplit`) into `A` and `S \ A` with common ancestors at height `t ≤ i ≤ k - 1`, and colour the
copy by membership in `A`. The colouring is not proper on the copy (a vertex of `S \ A` and its
neighbour at depth `i + 1` share a colour), so the path lemma (`ThetaPaths`) gives a path of length
`ℓ = 2k - 2t ≥ 2` from `A` to `S \ A`: its ends have the same depth because `ℓ` is even. The path
stays at depths `i` and `i + 1` while the tree paths above its ends lie at depths below `i`, so they
close into a cycle of length `ℓ + 2t = 2k`.
-/

set_option linter.unusedSectionVars false

namespace GraphClassics.LayerTheta

open Finset SimpleGraph GraphClassics.ThetaPaths GraphClassics.ThetaSubgraph
  GraphClassics.AncestorSplit

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

/-- Along a walk whose edges change depth between `i` and `i + 1`, the ends have the same depth
exactly when the length is even. -/
lemma depth_eq_iff_even {W : Type*} {H : SimpleGraph W} (g : W → V) {d : V → ℕ} {i : ℕ}
    (hdepth : ∀ w, d (g w) = i ∨ d (g w) = i + 1)
    (hflip : ∀ x y, H.Adj x y → d (g x) ≠ d (g y)) :
    ∀ {x y : W} (p : H.Walk x y), d (g x) = d (g y) ↔ p.length % 2 = 0 := by
  intro x y p
  induction p with
  | nil => simp
  | @cons u v w h q ih =>
    rw [Walk.length_cons]
    have h1 := hflip _ _ h
    have hu := hdepth u
    have hv := hdepth v
    have hw := hdepth w
    constructor
    · intro e
      have : ¬ (d (g v) = d (g w)) := by omega
      have : ¬ (q.length % 2 = 0) := fun h' => this (ih.mpr h')
      omega
    · intro e
      have : q.length % 2 ≠ 0 := by omega
      have : d (g v) ≠ d (g w) := fun h' => this (ih.mp h')
      omega

/-- **No long cycle with a chord between two layers.** A copy of the cycle `ℤ / n` with a chord,
`n ≥ 2k`, at depths `i` and `i + 1` (`i + 1 ≤ k`) whose edges all join the two depths gives a cycle
of length `2k`. -/
theorem exists_isCycle_of_theta [DecidableRel G.Adj] {par : V → V} {d : V → ℕ}
    (hpar : ∀ v, 0 < d v → d (par v) + 1 = d v ∧ G.Adj v (par v))
    (hroot : ∀ u v, d u = 0 → d v = 0 → u = v) {n r : ℕ} [NeZero n] (hr2 : 2 ≤ r)
    (hrn : r + 2 ≤ n) (f : thetaGraph n r →g G) (hf : Function.Injective f) {i k : ℕ}
    (hdepth : ∀ v, d (f v) = i ∨ d (f v) = i + 1)
    (hflip : ∀ x y, (thetaGraph n r).Adj x y → d (f x) ≠ d (f y)) (hik : i + 1 ≤ k)
    (hkn : 2 * k ≤ n) :
    ∃ c, ∃ q : G.Walk c c, q.IsCycle ∧ q.length = 2 * k := by
  classical
  have hpar1 : ∀ v, 0 < d v → d (par v) + 1 = d v := fun v h => (hpar v h).1
  -- consecutive vertices of the cycle are adjacent
  have hadj : ∀ x : ZMod n, (thetaGraph n r).Adj x (x + 1) := fun x => by
    have : Fact (1 < n) := ⟨by omega⟩
    rw [thetaGraph, fromRel_adj]
    exact ⟨by simp, Or.inl (Or.inl rfl)⟩
  set S : Finset V := (univ.image f).filter (fun v => d v = i) with hSdef
  have hmemS : ∀ v, v ∈ S ↔ (∃ w, f w = v) ∧ d v = i := fun v => by simp [hSdef]
  have hS : ∀ s ∈ S, d s = i := fun s hs => ((hmemS s).mp hs).2
  -- two vertices at depth `i`
  have hval : ∀ j : ℕ, j < n → ((j : ℕ) : ZMod n).val = j := fun j hj => by
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt hj]
  have hstep : ∀ j : ℕ, d (f ((j : ℕ) : ZMod n)) = i → d (f ((j + 2 : ℕ) : ZMod n)) = i := by
    intro j hj
    have h1 := hflip _ _ (hadj ((j : ℕ) : ZMod n))
    have h2 := hflip _ _ (hadj ((j + 1 : ℕ) : ZMod n))
    rw [show ((j : ℕ) : ZMod n) + 1 = ((j + 1 : ℕ) : ZMod n) by push_cast; ring] at h1
    rw [show ((j + 1 : ℕ) : ZMod n) + 1 = ((j + 2 : ℕ) : ZMod n) by push_cast; ring] at h2
    rcases hdepth ((j + 1 : ℕ) : ZMod n) with h | h <;>
      rcases hdepth ((j + 2 : ℕ) : ZMod n) with h' | h' <;> omega
  obtain ⟨j, hj1, hj⟩ : ∃ j : ℕ, j ≤ 1 ∧ d (f ((j : ℕ) : ZMod n)) = i := by
    rcases hdepth ((0 : ℕ) : ZMod n) with h | h
    · exact ⟨0, by omega, h⟩
    · refine ⟨1, le_rfl, ?_⟩
      have h1 := hflip _ _ (hadj ((0 : ℕ) : ZMod n))
      rw [show ((0 : ℕ) : ZMod n) + 1 = ((1 : ℕ) : ZMod n) by push_cast; ring] at h1
      rcases hdepth ((1 : ℕ) : ZMod n) with h' | h' <;> omega
  have hx : f ((j : ℕ) : ZMod n) ∈ S := (hmemS _).mpr ⟨⟨_, rfl⟩, hj⟩
  have hy : f ((j + 2 : ℕ) : ZMod n) ∈ S := (hmemS _).mpr ⟨⟨_, rfl⟩, hstep j hj⟩
  have hxy : f ((j : ℕ) : ZMod n) ≠ f ((j + 2 : ℕ) : ZMod n) := fun e => by
    have := congrArg ZMod.val (hf e)
    rw [hval j (by omega), hval (j + 2) (by omega)] at this
    omega
  obtain ⟨t, ht1, hti, A, hAS, ⟨a0, ha0⟩, ⟨b0, hb0⟩, hsplit⟩ :=
    exists_ancestor_split hpar1 hroot S hS hx hy hxy
  set ψ : ZMod n → Bool := fun v => decide (f v ∈ A) with hψ
  have hA : ∃ v, ψ v = true := by
    obtain ⟨⟨w, rfl⟩, -⟩ := (hmemS a0).mp (hAS ha0)
    exact ⟨w, by simp [hψ, ha0]⟩
  have hb0' := mem_sdiff.mp hb0
  obtain ⟨⟨wb, hwb⟩, hdb⟩ := (hmemS b0).mp hb0'.1
  have hB : ∃ v, ψ v = false := ⟨wb, by simp [hψ, hwb, hb0'.2]⟩
  -- a path between the two parts closes into a `2k`-cycle
  have key : ∀ x y (p : (thetaGraph n r).Walk x y), p.IsPath → p.length = 2 * k - 2 * t →
      ψ x = true → ψ y = false → ∃ c, ∃ q : G.Walk c c, q.IsCycle ∧ q.length = 2 * k := by
    intro x y p hp hpl hx hy
    have hxA : f x ∈ A := by simpa [hψ] using hx
    have hyA : f y ∉ A := by simpa [hψ] using hy
    have hdx : d (f x) = i := hS _ (hAS hxA)
    have hdy : d (f y) = i := by
      have := (depth_eq_iff_even f hdepth hflip p).mpr (by omega)
      omega
    have hyS : f y ∈ S \ A := mem_sdiff.mpr ⟨(hmemS _).mpr ⟨⟨y, rfl⟩, hdy⟩, hyA⟩
    obtain ⟨htop, hsep⟩ := hsplit (f x) hxA (f y) hyS
    have havoid : ∀ s, 1 ≤ s → s ≤ t →
        par^[s] (f x) ∉ (p.map f).support ∧ par^[s] (f y) ∉ (p.map f).support := by
      intro s hs1 hst
      have h1 := depth_iterate hpar1 (f x) s (by omega)
      have h2 := depth_iterate hpar1 (f y) s (by omega)
      refine ⟨fun hm => ?_, fun hm => ?_⟩ <;>
      · rw [Walk.support_map, List.mem_map] at hm
        obtain ⟨w, -, hw⟩ := hm
        rcases hdepth w with h | h <;> rw [hw] at h <;> omega
    obtain ⟨c, q, hq, hql⟩ := exists_isCycle_of_split hpar ht1 (by omega) (by omega) htop hsep
      (p.map f) (hp.map hf) havoid
    exact ⟨c, q, hq, by rw [hql, Walk.length_map, hpl]; omega⟩
  rcases exists_path_or_bipartite n r hr2 hrn ψ hA hB with hbip | hpath
  · exfalso
    have h1 := hflip _ _ (hadj wb)
    have hw1 : f (wb + 1) ∉ A := fun h => by
      have := hS _ (hAS h)
      rw [← hwb] at hdb
      omega
    apply hbip wb (wb + 1) (hadj wb)
    simp [hψ, hwb, hb0'.2, hw1]
  · obtain ⟨x, y, p, hp, hpl, hxy⟩ := hpath (2 * k - 2 * t) (by omega) (by omega)
    cases hψx : ψ x
    · have hψy : ψ y = true := by
        rw [hψx] at hxy
        cases h : ψ y
        · exact absurd h.symm hxy
        · rfl
      exact key y x p.reverse hp.reverse (by rw [Walk.length_reverse, hpl]) hψy hψx
    · have hψy : ψ y = false := by
        rw [hψx] at hxy
        cases h : ψ y
        · rfl
        · exact absurd h.symm hxy
      exact key x y p hp hpl hψx hψy

/-- **Layer step.** If a graph `H` whose edges are edges of `G` between depths `i` and `i + 1`
(`i + 1 ≤ k`) has minimum degree at least `k ≥ 3`, then `G` has a cycle of length `2k`. -/
theorem exists_isCycle_of_layer_subgraph [DecidableRel G.Adj] {par : V → V} {d : V → ℕ}
    (hpar : ∀ v, 0 < d v → d (par v) + 1 = d v ∧ G.Adj v (par v))
    (hroot : ∀ u v, d u = 0 → d v = 0 → u = v) {W : Type*} [Fintype W] [DecidableEq W]
    [Nonempty W] (H : SimpleGraph W) [DecidableRel H.Adj] (g : W → V)
    (hg : Function.Injective g) (hHG : ∀ x y, H.Adj x y → G.Adj (g x) (g y)) {i k : ℕ}
    (hdepth : ∀ w, d (g w) = i ∨ d (g w) = i + 1)
    (hflipH : ∀ x y, H.Adj x y → d (g x) ≠ d (g y)) (hk : 3 ≤ k) (hik : i + 1 ≤ k)
    (hdeg : ∀ w, k ≤ H.degree w) :
    ∃ c, ∃ q : G.Walk c c, q.IsCycle ∧ q.length = 2 * k := by
  have hbip : ∀ x y, H.Adj x y → decide (d (g x) = i) ≠ decide (d (g y) = i) := by
    intro x y h
    have := hflipH x y h
    rcases hdepth x with hx | hx <;> rcases hdepth y with hy | hy <;> simp [hx, hy] at this ⊢
  obtain ⟨n, r, hkn, hr2, hrn, f, hf⟩ := exists_theta_hom H _ hbip k hk hdeg
  have : NeZero n := ⟨by omega⟩
  let F : thetaGraph n r →g G := ⟨fun v => g (f v), fun h => hHG _ _ (f.map_rel h)⟩
  exact exists_isCycle_of_theta hpar hroot hr2 hrn F (hg.comp hf) (fun v => hdepth (f v))
    (fun x y h => hflipH _ _ (f.map_rel h)) hik hkn

end GraphClassics.LayerTheta
