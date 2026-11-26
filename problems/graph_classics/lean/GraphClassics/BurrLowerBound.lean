import Mathlib.Combinatorics.SimpleGraph.Copy
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-!
# Burr's lower bound for Ramsey numbers

For a connected graph `F` on `n` vertices and a graph `H` with chromatic number `k` in which every
proper `k`-colouring has all colour classes of size at least `s`, with `1 ≤ s ≤ n`, there is a
red/blue colouring of `K_N`, `N = (n - 1)(k - 1) + s - 1`, with no red `F` and no blue `H`, so
`R(F, H) ≥ (n - 1)(k - 1) + s`. With `s = σ(H)`, the smallest colour class over proper
`χ(H)`-colourings, this is the bound of S. Burr, "Ramsey numbers involving graphs with long
suspended paths", J. London Math. Soc. 24 (1981), 405–413, as stated in arXiv:2112.03893
(Haslegrave, Hyde, Kim and Liu, equation (1), for connected `F` with `|F| ≥ σ(H)`), read
2026-10-14; Burr's paper itself was not checked.

Red edges are a graph `R` and blue edges its complement; "no red `F`" is `¬ F ⊑ R` (no copy of `F`
in `R`, `SimpleGraph.IsContained`). The hypothesis on `H` is stated directly: every
`H.Coloring (Fin k)` has every colour class of size at least `s`. For `s ≥ 1` this already forces
`H` not to be `(k - 1)`-colourable (`GraphClassics.BurrLowerBound.not_colorable`).

* `GraphClassics.BurrLowerBound.lower_bound`
* `GraphClassics.BurrLowerBound.lower_bound_of_not_colorable`: the case `s = 1`, which needs only
  that `H` is not `(k - 1)`-colourable: `R(F, H) ≥ (n - 1)(k - 1) + 1`.

## Proof

Split the `N` vertices into `k - 1` parts of size `n - 1` and one of size `s - 1`, colour red the
edges inside parts and blue the edges between parts. A connected red subgraph lies in one part,
which has fewer than `n` vertices. A blue copy of `H` gives a proper `k`-colouring of `H` by parts,
whose last class has at most `s - 1` vertices.
-/

set_option linter.unusedSectionVars false

namespace GraphClassics.BurrLowerBound

open Finset SimpleGraph

/-- The vertex set: `k - 1` parts of size `n - 1` and one part of size `s - 1`. -/
abbrev Vtx (k n s : ℕ) := Fin (k - 1) × Fin (n - 1) ⊕ Fin (s - 1)

/-- The part of a vertex, the small part being the last. -/
def part {k n s : ℕ} (hk : 1 ≤ k) : Vtx k n s → Fin k
  | Sum.inl x => ⟨x.1, by omega⟩
  | Sum.inr _ => ⟨k - 1, by omega⟩

/-- Red edges join distinct vertices of the same part. -/
def red {k n s : ℕ} (hk : 1 ≤ k) : SimpleGraph (Vtx k n s) where
  Adj a b := a ≠ b ∧ part hk a = part hk b
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

lemma card_vtx (k n s : ℕ) : Fintype.card (Vtx k n s) = (n - 1) * (k - 1) + (s - 1) := by
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  rw [Nat.mul_comm]

/-- No connected graph on `n ≥ s` vertices is a red subgraph. -/
lemma not_isContained_red {W : Type*} [Fintype W] {F : SimpleGraph W} (hF : F.Connected)
    {k s : ℕ} (hk : 1 ≤ k) (hsn : s ≤ Fintype.card W) :
    ¬ F ⊑ red (n := Fintype.card W) (s := s) hk := by
  rintro ⟨f⟩
  have hsame : ∀ a b, F.Reachable a b → part hk (f a) = part hk (f b) := by
    rintro a b ⟨w⟩
    induction w with
    | nil => rfl
    | cons h _ ih => exact (f.toHom.map_adj h).2.trans ih
  obtain ⟨a₀⟩ := hF.nonempty
  have hpos : 0 < Fintype.card W := Fintype.card_pos_iff.mpr ⟨a₀⟩
  -- the position of a vertex inside its part
  let g : W → Fin (Fintype.card W - 1) := fun w =>
    match f w with
    | Sum.inl x => x.2
    | Sum.inr y => ⟨y, by omega⟩
  have hg : Function.Injective g := by
    intro a b hab
    apply f.injective
    have hp := (hsame a₀ a (hF.preconnected _ _)).symm.trans (hsame a₀ b (hF.preconnected _ _))
    simp only [g] at hab
    revert hp hab
    generalize f a = x
    generalize f b = y
    rcases x with ⟨i, x⟩ | x <;> rcases y with ⟨j, y⟩ | y <;>
      simp [part, Fin.ext_iff] <;> omega
  have := Fintype.card_le_of_injective g hg
  simp only [Fintype.card_fin] at this
  omega

/-- No graph all of whose proper `k`-colourings have classes of size `≥ s ≥ 1` is a blue
subgraph. -/
lemma not_isContained_compl_red {U : Type*} [Fintype U] [DecidableEq U] {H : SimpleGraph U}
    {k n s : ℕ} (hk : 1 ≤ k) (hs : 1 ≤ s)
    (hσ : ∀ (c : H.Coloring (Fin k)) (i : Fin k), s ≤ #{u | c u = i}) :
    ¬ H ⊑ (red (n := n) (s := s) hk)ᶜ := by
  rintro ⟨f⟩
  let c : H.Coloring (Fin k) := Coloring.mk (fun u => part hk (f u)) (fun {u v} huv => by
    have h := f.toHom.map_adj huv
    simp only [compl_adj, red, not_and] at h
    exact h.2 h.1)
  have h1 := hσ c ⟨k - 1, by omega⟩
  -- vertices of `H` in the last part map injectively into the last part
  have h2 : #({u | c u = ⟨k - 1, by omega⟩} : Finset U) ≤
      #(univ.image (Sum.inr : Fin (s - 1) → Vtx k n s)) := by
    apply card_le_card_of_injOn f
    · intro u hu
      simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hu
      simp only [coe_image, coe_univ, Set.image_univ, Set.mem_range]
      have hu' : part hk (f u) = ⟨k - 1, by omega⟩ := hu
      rcases hfu : f u with x | y
      · rw [hfu] at hu'
        simp only [part, Fin.ext_iff] at hu'
        omega
      · exact ⟨y, rfl⟩
    · exact f.injective.injOn
  rw [card_image_of_injective _ Sum.inr_injective, card_univ, Fintype.card_fin] at h2
  omega

/-- **Burr's lower bound**: for connected `F` on `n` vertices and `H` whose proper `k`-colourings all
have classes of size at least `s` (`1 ≤ s ≤ n`), the colouring of `K_N`, `N = (n - 1)(k - 1) + s - 1`,
by parts has no red `F` and no blue `H`; so `R(F, H) ≥ (n - 1)(k - 1) + s`. -/
theorem lower_bound {W U : Type*} [Fintype W] [Fintype U] [DecidableEq U] {F : SimpleGraph W}
    (hF : F.Connected) {H : SimpleGraph U} {k s : ℕ} (hk : 1 ≤ k) (hs : 1 ≤ s)
    (hsn : s ≤ Fintype.card W) (hσ : ∀ (c : H.Coloring (Fin k)) (i : Fin k), s ≤ #{u | c u = i}) :
    ∃ R : SimpleGraph (Vtx k (Fintype.card W) s),
      Fintype.card (Vtx k (Fintype.card W) s) = (Fintype.card W - 1) * (k - 1) + (s - 1) ∧
      ¬ F ⊑ R ∧ ¬ H ⊑ Rᶜ :=
  ⟨red hk, card_vtx _ _ _, not_isContained_red hF hk hsn, not_isContained_compl_red hk hs hσ⟩

/-- If every proper `k`-colouring of `H` has all classes nonempty, `H` is not
`(k - 1)`-colourable, and conversely. -/
lemma not_colorable {U : Type*} [Fintype U] [DecidableEq U] {H : SimpleGraph U} {k : ℕ}
    (hk : 1 ≤ k) : (∀ (c : H.Coloring (Fin k)) (i : Fin k), 1 ≤ #{u | c u = i}) ↔
      ¬ H.Colorable (k - 1) := by
  obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  constructor
  · rintro h ⟨c⟩
    -- `c` as a `(k + 1)`-colouring misses the last colour
    let c' : H.Coloring (Fin (k + 1)) := Coloring.mk (fun u => (c u).castSucc)
      (fun huv e => c.valid huv (Fin.castSucc_injective _ e))
    have := h c' (Fin.last k)
    obtain ⟨u, hu⟩ := card_pos.mp this
    simp only [mem_filter, mem_univ, true_and, c', Coloring.mk, RelHom.coeFn_mk] at hu
    exact Fin.castSucc_ne_last _ hu
  · intro h c i
    by_contra h0
    apply h
    have hne : ∀ u, c u ≠ i := by
      intro u hu
      apply h0
      exact card_pos.mpr ⟨u, by simp [hu]⟩
    refine ⟨Coloring.mk (fun u => (Fin.exists_succAbove_eq (hne u)).choose) ?_⟩
    intro u v huv e
    apply c.valid huv
    rw [← (Fin.exists_succAbove_eq (hne u)).choose_spec,
      ← (Fin.exists_succAbove_eq (hne v)).choose_spec, e]

/-- **The case `s = 1`**: for connected `F` on `n` vertices and `H` not `(k - 1)`-colourable,
`R(F, H) ≥ (n - 1)(k - 1) + 1`. -/
theorem lower_bound_of_not_colorable {W U : Type*} [Fintype W] [Fintype U] [DecidableEq U]
    {F : SimpleGraph W} (hF : F.Connected) {H : SimpleGraph U} {k : ℕ} (hk : 1 ≤ k)
    (hH : ¬ H.Colorable (k - 1)) :
    ∃ R : SimpleGraph (Vtx k (Fintype.card W) 1),
      Fintype.card (Vtx k (Fintype.card W) 1) = (Fintype.card W - 1) * (k - 1) ∧
      ¬ F ⊑ R ∧ ¬ H ⊑ Rᶜ := by
  have hpos : 1 ≤ Fintype.card W := by
    exact Fintype.card_pos_iff.mpr hF.nonempty
  obtain ⟨R, hR, h1, h2⟩ := lower_bound hF hk le_rfl hpos ((not_colorable hk).mpr hH)
  exact ⟨R, by rw [hR]; simp, h1, h2⟩

/-- Example: a triangle (`F`, `n = 3`) against `K₄` (`H`, `k = 4`), on `6` vertices; this gives only
`R(K₃, K₄) ≥ 7`. -/
theorem triangle_example :
    ∃ R : SimpleGraph (Vtx 4 3 1), Fintype.card (Vtx 4 3 1) = 6 ∧
      ¬ (⊤ : SimpleGraph (Fin 3)) ⊑ R ∧ ¬ (⊤ : SimpleGraph (Fin 4)) ⊑ Rᶜ := by
  have hF : (⊤ : SimpleGraph (Fin 3)).Connected := connected_top
  have hH : ¬ (⊤ : SimpleGraph (Fin 4)).Colorable 3 := by
    intro h
    have := h.card_le_of_pairwise_adj id (fun _ _ h => h)
    simp at this
  obtain ⟨R, -, h1, h2⟩ := lower_bound_of_not_colorable (k := 4) hF (by decide) hH
  exact ⟨R, by simp, h1, h2⟩

end GraphClassics.BurrLowerBound
