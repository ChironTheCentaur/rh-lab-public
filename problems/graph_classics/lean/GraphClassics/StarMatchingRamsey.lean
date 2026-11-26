import GraphClassics.MatchingRamsey
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Nat.Find

/-!
# The Ramsey number of a star and a matching

For `n, t ≥ 1`, `R(K₁,ₜ, n K₂) = max (2n) (n + t)`: every red/blue colouring of the edges of `K_N`
with `N ≥ max (2n) (n + t)` has a vertex with `t` red edges or `n` pairwise disjoint blue edges,
and `K_(max (2n) (n + t) - 1)` has a colouring with neither. This is the case of one star of a
result of Cockayne and Lorimer, "On Ramsey graph numbers for stars and stripes", Canad. Math.
Bull. 18 (1975), 31–34, as stated in arXiv:1701.04191 (Omidi, Raeisi and Rahimi, Theorem 1.1 with
`s = 1`, where `S_t` is the star with `t` edges), read 2026-10-14; the 1975 paper itself was not
checked. The case of several stars is not proved here.

Red edges are a graph `G` and blue edges its complement `Gᶜ`; `HasMatching` is from
`GraphClassics.MatchingRamsey`.

* `GraphClassics.StarMatchingRamsey.hasMatching_of_degree`: a graph on `N ≥ 2k` vertices with all
  degrees at least `k` has `k` disjoint edges.
* `GraphClassics.StarMatchingRamsey.upper_bound`, `GraphClassics.StarMatchingRamsey.lower_bound`,
  `GraphClassics.StarMatchingRamsey.ramsey`.

## Proof

For `hasMatching_of_degree`, take a largest matching, of size `j < k`, and two vertices `u ≠ v` it
misses. All neighbours of `u` and of `v` are matched, and no matched edge `ab` has `u ~ a` and
`v ~ b`, since then `ua, vb` would replace `ab`. So sending a neighbour of `u` to its position and a
neighbour of `v` to its partner's position is injective into the `2j` positions, and
`2k ≤ deg u + deg v ≤ 2j`. With no red `K₁,ₜ` every blue degree is at least `N - t ≥ n`. For the
lower bound, colour everything blue on `2n - 1` vertices when `t ≤ n`, and otherwise red inside
`t` of `n + t - 1` vertices, so that every blue edge meets the other `n - 1`.
-/

set_option linter.unusedSectionVars false

namespace GraphClassics.StarMatchingRamsey

open Finset SimpleGraph GraphClassics.MatchingRamsey

variable {V : Type*}

/-- Replacing the matched edge `f i — g i` by `f i — u` and `g i — v`, for unmatched `u ≠ v`. -/
lemma hasMatching_swap [DecidableEq V] {G : SimpleGraph V} {j : ℕ} {f g : Fin j → V}
    (hi : Function.Injective (Sum.elim f g)) (ha : ∀ i, G.Adj (f i) (g i)) {u v : V}
    (hu : ∀ a, Sum.elim f g a ≠ u) (hv : ∀ a, Sum.elim f g a ≠ v) (huv : u ≠ v) (i : Fin j)
    (hfu : G.Adj u (f i)) (hgv : G.Adj v (g i)) : HasMatching G (j + 1) := by
  obtain ⟨f', hf'⟩ : ∃ f' : Fin (j + 1) → V, f' = Fin.cons (g i) f := ⟨_, rfl⟩
  obtain ⟨g', hg'⟩ : ∃ g' : Fin (j + 1) → V, g' = Fin.cons v (Function.update g i u) := ⟨_, rfl⟩
  refine ⟨f', g', ?_, ?_⟩
  · obtain ⟨e, he⟩ : ∃ e, e = Sum.elim f g := ⟨_, rfl⟩
    obtain ⟨e', he'⟩ : ∃ e', e' = Sum.elim f' g' := ⟨_, rfl⟩
    rw [← he] at hi hu hv
    rw [← he']
    have hsub : insert u (insert v (univ.image e)) ⊆ univ.image e' := by
      intro x hx
      rw [mem_insert, mem_insert, mem_image] at hx
      rw [mem_image]
      rcases hx with rfl | rfl | ⟨a, -, rfl⟩
      · exact ⟨Sum.inr i.succ, mem_univ _, by
          rw [he', Sum.elim_inr, hg', Fin.cons_succ, Function.update_self]⟩
      · exact ⟨Sum.inr 0, mem_univ _, by rw [he', Sum.elim_inr, hg', Fin.cons_zero]⟩
      · rcases a with a | a
        · exact ⟨Sum.inl a.succ, mem_univ _, by
            rw [he', he, Sum.elim_inl, Sum.elim_inl, hf', Fin.cons_succ]⟩
        · by_cases hai : a = i
          · subst hai
            exact ⟨Sum.inl 0, mem_univ _, by
              rw [he', he, Sum.elim_inl, Sum.elim_inr, hf', Fin.cons_zero]⟩
          · exact ⟨Sum.inr a.succ, mem_univ _, by
              rw [he', he, Sum.elim_inr, Sum.elim_inr, hg', Fin.cons_succ,
                Function.update_of_ne hai]⟩
    have hu' : u ∉ univ.image e := fun h => by
      obtain ⟨a, -, h⟩ := mem_image.mp h; exact hu a h
    have hv' : v ∉ univ.image e := fun h => by
      obtain ⟨a, -, h⟩ := mem_image.mp h; exact hv a h
    have huv' : u ∉ insert v (univ.image e) := by
      rw [mem_insert]; push Not; exact ⟨huv, hu'⟩
    have hcard : #(insert u (insert v (univ.image e))) = 2 * (j + 1) := by
      rw [card_insert_of_notMem huv', card_insert_of_notMem hv',
        card_image_of_injective _ hi, card_univ, Fintype.card_sum, Fintype.card_fin]
      omega
    have hle : #(univ.image e') ≤ #(univ : Finset (Fin (j + 1) ⊕ Fin (j + 1))) := card_image_le
    have heq : #(univ.image e') = #(univ : Finset (Fin (j + 1) ⊕ Fin (j + 1))) := by
      have := card_le_card hsub
      rw [card_univ, Fintype.card_sum, Fintype.card_fin] at hle ⊢
      omega
    have hinj := Finset.card_image_iff.mp heq
    exact fun a b h => hinj (mem_coe.mpr (mem_univ a)) (mem_coe.mpr (mem_univ b)) h
  · intro a
    cases a using Fin.cases with
    | zero => rw [hf', hg', Fin.cons_zero, Fin.cons_zero]; exact hgv.symm
    | succ a =>
      rw [hf', hg', Fin.cons_succ, Fin.cons_succ]
      by_cases hai : a = i
      · subst hai; rw [Function.update_self]; exact hfu.symm
      · rw [Function.update_of_ne hai]; exact ha a

/-- The same with the roles of `f i` and `g i` exchanged. -/
lemma hasMatching_swap_comm [DecidableEq V] {G : SimpleGraph V} {j : ℕ} {f g : Fin j → V}
    (hi : Function.Injective (Sum.elim f g)) (ha : ∀ i, G.Adj (f i) (g i)) {u v : V}
    (hu : ∀ a, Sum.elim f g a ≠ u) (hv : ∀ a, Sum.elim f g a ≠ v) (huv : u ≠ v) (i : Fin j)
    (hgu : G.Adj u (g i)) (hfv : G.Adj v (f i)) : HasMatching G (j + 1) :=
  hasMatching_swap (f := g) (g := f)
    (fun a b h => Function.LeftInverse.injective (g := Sum.swap) Sum.swap_swap (hi (by cases a <;> cases b <;> simpa using h)))
    (fun i => (ha i).symm) (fun a h => hu a.swap (by cases a <;> simpa using h))
    (fun a h => hv a.swap (by cases a <;> simpa using h)) huv i hgu hfv

/-- **Matchings from minimum degree**: a graph on at least `2k` vertices in which every vertex has
degree at least `k` has `k` pairwise disjoint edges. -/
theorem hasMatching_of_degree [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {k : ℕ} (hdeg : ∀ v, k ≤ G.degree v) (hN : 2 * k ≤ Fintype.card V) : HasMatching G k := by
  classical
  obtain ⟨j, hjdef⟩ : ∃ j, j = Nat.findGreatest (HasMatching G) k := ⟨_, rfl⟩
  have hj : HasMatching G j :=
    hjdef ▸ Nat.findGreatest_spec (Nat.zero_le k) (hasMatchingIn_zero G ∅).hasMatching
  have hjk : j ≤ k := hjdef ▸ Nat.findGreatest_le k
  by_contra hk
  have hjk' : j < k := lt_of_le_of_ne hjk (fun e => hk (e ▸ hj))
  have hnot : ¬ HasMatching G (j + 1) :=
    Nat.findGreatest_is_greatest (P := HasMatching G) (by rw [← hjdef]; omega) (by omega)
  obtain ⟨f, g, hi, ha⟩ := hj
  obtain ⟨T, hTdef⟩ : ∃ T, T = univ.image (Sum.elim f g) := ⟨_, rfl⟩
  have hT : #T = 2 * j := by
    rw [hTdef, card_image_of_injective _ hi, card_univ, Fintype.card_sum, Fintype.card_fin]; omega
  have hTc : 1 < #Tᶜ := by rw [card_compl]; omega
  obtain ⟨u, hu, v, hv, huv⟩ := one_lt_card.mp hTc
  have hmemT : ∀ a, Sum.elim f g a ∈ T := fun a => hTdef ▸ mem_image_of_mem _ (mem_univ a)
  have hTm : HasMatchingIn G T j :=
    ⟨f, g, hi, ha, fun i => ⟨hmemT (Sum.inl i), hmemT (Sum.inr i)⟩⟩
  have huT : u ∉ T := mem_compl.mp hu
  have hvT : v ∉ T := mem_compl.mp hv
  have hout : ∀ x, x ∉ T → ∀ a, Sum.elim f g a ≠ x := fun x hx a h => hx (h ▸ hmemT a)
  -- every neighbour of an unmatched vertex is matched
  have hmatched : ∀ w ∉ T, ∀ x, G.Adj w x → ∃ a, Sum.elim f g a = x := by
    intro w hw x hwx
    by_contra hx
    push Not at hx
    have hxT : x ∉ T := fun h => by
      rw [hTdef, mem_image] at h
      obtain ⟨a, -, ha⟩ := h
      exact hx a ha
    exact hnot (hTm.cons hwx hw hxT (mem_univ _) (mem_univ _) (subset_univ _)).hasMatching
  -- the positions of neighbours of `u`, and the partner positions of neighbours of `v`
  let φ : {x // x ∈ G.neighborFinset u} ⊕ {y // y ∈ G.neighborFinset v} → Fin j ⊕ Fin j :=
    Sum.elim (fun x => (hmatched u huT x.1 ((mem_neighborFinset _ _ _).mp x.2)).choose)
      (fun y => (hmatched v hvT y.1 ((mem_neighborFinset _ _ _).mp y.2)).choose.swap)
  -- no matched edge joins a neighbour of `u` to a neighbour of `v`
  have hcross : ∀ x y, G.Adj u x → G.Adj v y → ∀ a b : Fin j ⊕ Fin j,
      Sum.elim f g a = x → Sum.elim f g b = y → a ≠ b.swap := by
    intro x y hx hy a b sx sy h
    subst h
    rcases b with b | b
    · simp only [Sum.swap_inl, Sum.elim_inr, Sum.elim_inl] at sx sy
      subst sx sy
      exact hnot (hasMatching_swap_comm hi ha (hout u huT) (hout v hvT) huv b hx hy)
    · simp only [Sum.swap_inr, Sum.elim_inr, Sum.elim_inl] at sx sy
      subst sx sy
      exact hnot (hasMatching_swap hi ha (hout u huT) (hout v hvT) huv b hx hy)
  have hφ : Function.Injective φ := by
    rintro (⟨x, hx⟩ | ⟨x, hx⟩) (⟨y, hy⟩ | ⟨y, hy⟩) h <;>
      simp only [φ, Sum.elim_inl, Sum.elim_inr] at h
    · have sx := (hmatched u huT x ((mem_neighborFinset _ _ _).mp hx)).choose_spec
      have sy := (hmatched u huT y ((mem_neighborFinset _ _ _).mp hy)).choose_spec
      rw [h] at sx
      exact congrArg _ (Subtype.ext (sx.symm.trans sy))
    · exact absurd h (hcross x y ((mem_neighborFinset _ _ _).mp hx)
        ((mem_neighborFinset _ _ _).mp hy) _ _
        (hmatched u huT x ((mem_neighborFinset _ _ _).mp hx)).choose_spec
        (hmatched v hvT y ((mem_neighborFinset _ _ _).mp hy)).choose_spec)
    · exact absurd h.symm (hcross y x ((mem_neighborFinset _ _ _).mp hy)
        ((mem_neighborFinset _ _ _).mp hx) _ _
        (hmatched u huT y ((mem_neighborFinset _ _ _).mp hy)).choose_spec
        (hmatched v hvT x ((mem_neighborFinset _ _ _).mp hx)).choose_spec)
    · have sx := (hmatched v hvT x ((mem_neighborFinset _ _ _).mp hx)).choose_spec
      have sy := (hmatched v hvT y ((mem_neighborFinset _ _ _).mp hy)).choose_spec
      replace h := congrArg Sum.swap h
      rw [Sum.swap_swap, Sum.swap_swap] at h
      rw [h] at sx
      exact congrArg _ (Subtype.ext (sx.symm.trans sy))
  have := Fintype.card_le_of_injective φ hφ
  simp only [Fintype.card_sum, Fintype.card_coe, card_neighborFinset_eq_degree,
    Fintype.card_fin] at this
  have := hdeg u
  have := hdeg v
  omega

/-- **Upper bound for the Ramsey number of a star and a matching**: a graph on at least
`max (2n) (n + t)` vertices has a vertex of degree at least `t`, or its complement has `n` disjoint
edges. -/
theorem upper_bound [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {n t : ℕ} (hV : max (2 * n) (n + t) ≤ Fintype.card V) :
    (∃ v, t ≤ G.degree v) ∨ HasMatching Gᶜ n := by
  by_cases h : ∃ v, t ≤ G.degree v
  · exact Or.inl h
  push Not at h
  refine Or.inr (hasMatching_of_degree Gᶜ (fun v => ?_) (by omega))
  rw [degree_compl]
  have := h v
  omega

instance (a b : ℕ) : DecidableRel (red a b).Adj := fun u v =>
  inferInstanceAs (Decidable (u ≠ v ∧ u.isLeft ∧ v.isLeft))

/-- A graph with `k` disjoint edges has at least `2k` vertices. -/
lemma card_le_of_hasMatching [Fintype V] {G : SimpleGraph V} {k : ℕ} (h : HasMatching G k) :
    2 * k ≤ Fintype.card V := by
  obtain ⟨f, g, hi, -⟩ := h
  have := Fintype.card_le_of_injective _ hi
  simpa [Fintype.card_sum, two_mul] using this

/-- In `red a b` (red inside the left part `Fin a`), every blue edge meets the right part, so there
are at most `b` disjoint blue edges. -/
lemma not_hasMatching_compl_red (a b : ℕ) : ¬ HasMatching (red a b)ᶜ (b + 1) := by
  rintro ⟨f, g, hi, ha⟩
  have hr : ∀ i, (f i).isRight ∨ (g i).isRight := by
    intro i
    have h := ha i
    simp only [compl_adj, red, not_and] at h
    rcases hf : f i with u | u <;> rcases hg : g i with v | v <;> simp_all
  let ψ : Fin (b + 1) → Fin b := fun i =>
    if h : (f i).isRight then (f i).getRight (by simpa using h)
    else (g i).getRight (by simpa using (hr i).resolve_left h)
  have hψ : ∀ i, Sum.inr (ψ i) = f i ∨ Sum.inr (ψ i) = g i := by
    intro i
    simp only [ψ]
    split_ifs with h
    · left; simp
    · right; simp
  have hinj : Function.Injective ψ := by
    intro i j h
    have e : (Sum.inr (ψ i) : Fin a ⊕ Fin b) = Sum.inr (ψ j) := by rw [h]
    rcases hψ i with hi' | hi' <;> rcases hψ j with hj' | hj' <;> rw [hi', hj'] at e
    · exact Sum.inl_injective (hi (a₁ := Sum.inl i) (a₂ := Sum.inl j) e)
    · exact absurd (hi (a₁ := Sum.inl i) (a₂ := Sum.inr j) e) (by simp)
    · exact absurd (hi (a₁ := Sum.inr i) (a₂ := Sum.inl j) e) (by simp)
    · exact Sum.inr_injective (hi (a₁ := Sum.inr i) (a₂ := Sum.inr j) e)
  have := Fintype.card_le_of_injective _ hinj
  simp only [Fintype.card_fin] at this
  omega

/-- In `red a b` every vertex has degree at most `a - 1`. -/
lemma degree_red_le (a b : ℕ) (x : Fin a ⊕ Fin b) : (red a b).degree x ≤ a - 1 := by
  rw [← card_neighborFinset_eq_degree]
  rcases x with x | x
  · calc #((red a b).neighborFinset (Sum.inl x))
          ≤ #((univ.image (Sum.inl : Fin a → Fin a ⊕ Fin b)).erase (Sum.inl x)) := by
          apply card_le_card
          intro y hy
          rw [mem_neighborFinset] at hy
          obtain ⟨hxy, -, hy⟩ := hy
          obtain ⟨y', rfl⟩ := Sum.isLeft_iff.mp hy
          exact mem_erase.mpr ⟨hxy.symm, mem_image_of_mem _ (mem_univ _)⟩
      _ = a - 1 := by
          rw [card_erase_of_mem (mem_image_of_mem _ (mem_univ _)),
            card_image_of_injective _ Sum.inl_injective, card_univ, Fintype.card_fin]
  · have : (red a b).neighborFinset (Sum.inr x) = ∅ := by
      ext y; rw [mem_neighborFinset]; simp [red]
    rw [this, card_empty]; omega

/-- **Lower bound for the Ramsey number of a star and a matching**: for `n, t ≥ 1` there is a graph
on `max (2n) (n + t) - 1` vertices with all degrees below `t` whose complement has no `n` disjoint
edges. -/
theorem lower_bound {n t : ℕ} (hn : 1 ≤ n) (ht : 1 ≤ t) :
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W) (G : SimpleGraph W) (_ : DecidableRel G.Adj),
      Fintype.card W = max (2 * n) (n + t) - 1 ∧ (∀ v, G.degree v < t) ∧ ¬ HasMatching Gᶜ n := by
  by_cases htn : t ≤ n
  · refine ⟨Fin (2 * n - 1), inferInstance, inferInstance, ⊥, inferInstance, ?_, ?_, ?_⟩
    · simp only [Fintype.card_fin]; omega
    · intro v; simp; omega
    · intro h
      have := card_le_of_hasMatching h
      simp only [Fintype.card_fin] at this
      omega
  · obtain ⟨b, rfl⟩ : ∃ b, n = b + 1 := ⟨n - 1, by omega⟩
    refine ⟨Fin t ⊕ Fin b, inferInstance, inferInstance, red t b, inferInstance, ?_, ?_,
      not_hasMatching_compl_red t b⟩
    · simp only [Fintype.card_sum, Fintype.card_fin]; omega
    · intro v
      have := degree_red_le t b v
      omega

/-- **The Ramsey number of a star and a matching** (Cockayne–Lorimer, one star): for `n, t ≥ 1`,
`R(K₁,ₜ, n K₂) = max (2n) (n + t)`. -/
theorem ramsey {n t : ℕ} (hn : 1 ≤ n) (ht : 1 ≤ t) :
    (∀ (W : Type) [Fintype W] [DecidableEq W] (G : SimpleGraph W) [DecidableRel G.Adj],
      max (2 * n) (n + t) ≤ Fintype.card W → (∃ v, t ≤ G.degree v) ∨ HasMatching Gᶜ n) ∧
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W) (G : SimpleGraph W) (_ : DecidableRel G.Adj),
      Fintype.card W = max (2 * n) (n + t) - 1 ∧ (∀ v, G.degree v < t) ∧ ¬ HasMatching Gᶜ n :=
  ⟨fun _ _ _ G _ hW => upper_bound G hW, lower_bound hn ht⟩

end GraphClassics.StarMatchingRamsey
