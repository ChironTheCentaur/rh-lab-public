import GraphClassics.LayerTheta

/-!
# No long bipartite cycle with a chord inside a layer of a `C₂ₖ`-free graph

The in-layer half of the layer step of the Bondy–Simonovits theorem on even cycles, in the form of
Pikhurko's note (2012, Claim 3.1: neither `H[V_i]` nor `H_i` contains a bipartite Θ-subgraph). The
tree data are as in `LayerTheta`: `par : V → V`, a depth `d : V → ℕ`, `v ~ par v` of depth one less
whenever `d v > 0`, and one vertex of depth `0`.

* `GraphClassics.InLayerTheta.exists_isCycle_of_theta_sides`: a copy of the cycle `ℤ / n` with the
  chord `{0, r}`, `n ≥ 2k`, properly two-coloured by `σ`, with every vertex at depth `i` or `i + 1`
  and the `σ`-true side at depth exactly `i` (`i + 1 ≤ k`), gives a cycle of length exactly `2k`.
  This covers both the copies between two layers (`σ` = "at depth `i`") and the bipartite copies
  inside layer `i`.
* `GraphClassics.InLayerTheta.exists_isCycle_of_in_layer_subgraph`: a bipartite graph `H` whose
  edges are edges of `G` inside layer `i` (`i + 1 ≤ k`) with minimum degree at least `k ≥ 3` gives a
  cycle of length `2k`.

## Proof

As in `LayerTheta`, with the side `σ` in place of the depth: the `σ`-true vertices `S` of the copy
(all at depth `i`) are split by tree ancestors at height `t ≤ i ≤ k - 1`, the path lemma gives a path
of even length `2k - 2t` from `A` to `S \ A` (its far end is on the `σ`-true side by parity), and the
tree paths above its ends lie below depth `i`, away from the path.
-/

set_option linter.unusedSectionVars false

namespace GraphClassics.InLayerTheta

open Finset SimpleGraph GraphClassics.ThetaPaths GraphClassics.ThetaSubgraph
  GraphClassics.AncestorSplit

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

lemma bool_eq_iff_not {a b c : Bool} (h : a ≠ b) : a = c ↔ ¬ b = c := by
  cases a <;> cases b <;> cases c <;> simp_all

/-- Along a walk of a properly two-coloured graph, the ends get the same colour exactly when the
length is even. -/
lemma side_eq_iff_even {W : Type*} {H : SimpleGraph W} (σ : W → Bool)
    (hσ : ∀ x y, H.Adj x y → σ x ≠ σ y) :
    ∀ {x y : W} (p : H.Walk x y), σ x = σ y ↔ p.length % 2 = 0 := by
  intro x y p
  induction p with
  | nil => simp
  | @cons u v w h q ih =>
    rw [Walk.length_cons, bool_eq_iff_not (hσ _ _ h), ih]
    omega

/-- **No long bipartite cycle with a chord at depths `i`, `i + 1`.** A properly two-coloured copy of
the cycle `ℤ / n` with a chord (`n ≥ 2k`) at depths `i` and `i + 1`, whose `σ`-true side lies at
depth `i` (`i + 1 ≤ k`), gives a cycle of length `2k`. -/
theorem exists_isCycle_of_theta_sides [DecidableRel G.Adj] {par : V → V} {d : V → ℕ}
    (hpar : ∀ v, 0 < d v → d (par v) + 1 = d v ∧ G.Adj v (par v))
    (hroot : ∀ u v, d u = 0 → d v = 0 → u = v) {n r : ℕ} [NeZero n] (hr2 : 2 ≤ r)
    (hrn : r + 2 ≤ n) (f : thetaGraph n r →g G) (hf : Function.Injective f) (σ : ZMod n → Bool)
    (hσ : ∀ x y, (thetaGraph n r).Adj x y → σ x ≠ σ y) {i k : ℕ}
    (hdepth : ∀ v, d (f v) = i ∨ d (f v) = i + 1) (hσd : ∀ v, σ v = true → d (f v) = i)
    (hik : i + 1 ≤ k) (hkn : 2 * k ≤ n) :
    ∃ c, ∃ q : G.Walk c c, q.IsCycle ∧ q.length = 2 * k := by
  classical
  have hpar1 : ∀ v, 0 < d v → d (par v) + 1 = d v := fun v h => (hpar v h).1
  have hadj : ∀ x : ZMod n, (thetaGraph n r).Adj x (x + 1) := fun x => by
    have : Fact (1 < n) := ⟨by omega⟩
    rw [thetaGraph, fromRel_adj]
    exact ⟨by simp, Or.inl (Or.inl rfl)⟩
  set S : Finset V := (univ.filter (fun v => σ v = true)).image f with hSdef
  have hmemS : ∀ v, v ∈ S ↔ ∃ w, σ w = true ∧ f w = v := fun v => by simp [hSdef]
  have hS : ∀ s ∈ S, d s = i := fun s hs => by
    obtain ⟨w, hw, rfl⟩ := (hmemS s).mp hs
    exact hσd w hw
  have hσS : ∀ w, f w ∈ S → σ w = true := fun w hw => by
    obtain ⟨w', hw', e⟩ := (hmemS _).mp hw
    rwa [← hf e]
  -- two vertices on the `σ`-true side
  have hval : ∀ j : ℕ, j < n → ((j : ℕ) : ZMod n).val = j := fun j hj => by
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt hj]
  have hsucc : ∀ j : ℕ, ((j : ℕ) : ZMod n) + 1 = ((j + 1 : ℕ) : ZMod n) := fun j => by
    push_cast; ring
  have hstep : ∀ j : ℕ, σ ((j : ℕ) : ZMod n) = σ ((j + 2 : ℕ) : ZMod n) := by
    intro j
    have h1 := hσ _ _ (hadj ((j : ℕ) : ZMod n))
    have h2 := hσ _ _ (hadj ((j + 1 : ℕ) : ZMod n))
    rw [hsucc] at h1 h2
    exact (bool_eq_iff_not h1).mpr (Ne.symm h2 ∘ Eq.symm)
  obtain ⟨j, hj1, hj⟩ : ∃ j : ℕ, j ≤ 1 ∧ σ ((j : ℕ) : ZMod n) = true := by
    by_cases h : σ ((0 : ℕ) : ZMod n) = true
    · exact ⟨0, by omega, h⟩
    · refine ⟨1, le_rfl, ?_⟩
      have h1 := hσ _ _ (hadj ((0 : ℕ) : ZMod n))
      rw [hsucc] at h1
      rw [Bool.not_eq_true] at h
      rw [h] at h1
      cases h' : σ ((0 + 1 : ℕ) : ZMod n)
      · rw [h'] at h1
        exact absurd rfl h1
      · rfl
  have hx : f ((j : ℕ) : ZMod n) ∈ S := (hmemS _).mpr ⟨_, hj, rfl⟩
  have hy : f ((j + 2 : ℕ) : ZMod n) ∈ S := (hmemS _).mpr ⟨_, (hstep j) ▸ hj, rfl⟩
  have hxy : f ((j : ℕ) : ZMod n) ≠ f ((j + 2 : ℕ) : ZMod n) := fun e => by
    have := congrArg ZMod.val (hf e)
    rw [hval j (by omega), hval (j + 2) (by omega)] at this
    omega
  obtain ⟨t, ht1, hti, A, hAS, ⟨a0, ha0⟩, ⟨b0, hb0⟩, hsplit⟩ :=
    exists_ancestor_split hpar1 hroot S hS hx hy hxy
  set ψ : ZMod n → Bool := fun v => decide (f v ∈ A) with hψ
  have hA : ∃ v, ψ v = true := by
    obtain ⟨w, -, rfl⟩ := (hmemS a0).mp (hAS ha0)
    exact ⟨w, by simp [hψ, ha0]⟩
  have hb0' := mem_sdiff.mp hb0
  obtain ⟨wb, hσb, hwb⟩ := (hmemS b0).mp hb0'.1
  have hB : ∃ v, ψ v = false := ⟨wb, by simp [hψ, hwb, hb0'.2]⟩
  have key : ∀ x y (p : (thetaGraph n r).Walk x y), p.IsPath → p.length = 2 * k - 2 * t →
      ψ x = true → ψ y = false → ∃ c, ∃ q : G.Walk c c, q.IsCycle ∧ q.length = 2 * k := by
    intro x y p hp hpl hx hy
    have hxA : f x ∈ A := by simpa [hψ] using hx
    have hyA : f y ∉ A := by simpa [hψ] using hy
    have hσx := hσS x (hAS hxA)
    have hσy : σ y = true := by
      rw [← hσx]
      exact ((side_eq_iff_even σ hσ p).mpr (by omega)).symm
    have hdx : d (f x) = i := hσd x hσx
    have hdy : d (f y) = i := hσd y hσy
    have hyS : f y ∈ S \ A := mem_sdiff.mpr ⟨(hmemS _).mpr ⟨y, hσy, rfl⟩, hyA⟩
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
    have h1 := hσ _ _ (hadj wb)
    have hw1 : f (wb + 1) ∉ A := fun h => by
      have := hσS _ (hAS h)
      rw [hσb, this] at h1
      exact h1 rfl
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

/-- **In-layer step.** A bipartite graph `H` whose edges are edges of `G` inside layer `i`
(`i + 1 ≤ k`) with minimum degree at least `k ≥ 3` gives a cycle of length `2k` in `G`. -/
theorem exists_isCycle_of_in_layer_subgraph [DecidableRel G.Adj] {par : V → V} {d : V → ℕ}
    (hpar : ∀ v, 0 < d v → d (par v) + 1 = d v ∧ G.Adj v (par v))
    (hroot : ∀ u v, d u = 0 → d v = 0 → u = v) {W : Type*} [Fintype W] [DecidableEq W]
    [Nonempty W] (H : SimpleGraph W) [DecidableRel H.Adj] (g : W → V)
    (hg : Function.Injective g) (hHG : ∀ x y, H.Adj x y → G.Adj (g x) (g y)) (χ : W → Bool)
    (hbip : ∀ x y, H.Adj x y → χ x ≠ χ y) {i k : ℕ} (hdepth : ∀ w, d (g w) = i) (hk : 3 ≤ k)
    (hik : i + 1 ≤ k) (hdeg : ∀ w, k ≤ H.degree w) :
    ∃ c, ∃ q : G.Walk c c, q.IsCycle ∧ q.length = 2 * k := by
  obtain ⟨n, r, hkn, hr2, hrn, f, hf⟩ := exists_theta_hom H χ hbip k hk hdeg
  have : NeZero n := ⟨by omega⟩
  let F : thetaGraph n r →g G := ⟨fun v => g (f v), fun h => hHG _ _ (f.map_rel h)⟩
  exact exists_isCycle_of_theta_sides hpar hroot hr2 hrn F (hg.comp hf) (fun v => χ (f v))
    (fun x y h => hbip _ _ (f.map_rel h)) (fun v => Or.inl (hdepth (f v)))
    (fun v _ => hdepth (f v)) hik hkn

end GraphClassics.InLayerTheta
