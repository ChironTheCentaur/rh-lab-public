import GraphClassics.MatchingRamsey
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Data.Sym.Sym2

/-!
# Ramsey numbers of matchings in many colours

For colours `ι` and sizes `n : ι → ℕ` with every `n i ≥ 1`,
`R(n₁ K₂, …, n_c K₂) = max nᵢ + 1 + ∑ (nᵢ - 1)`: every colouring of the edges of `K_N` with
`N ≥ max nᵢ + 1 + ∑ (nᵢ - 1)` has `nᵢ` pairwise disjoint edges of colour `i` for some `i`, and
`K_(N - 1)` has a colouring with none. This is the theorem of Cockayne and Lorimer, "The Ramsey number
for stripes", J. Austral. Math. Soc. 19 (1975), 252–256, as stated in arXiv:1905.08456 (Xu, Yang and
Zhang, Theorem 1, with Cockayne and Lorimer's critical colouring described after it), read 2026-10-22;
the 1975 paper itself was not checked. The two-colour case is `GraphClassics.MatchingRamsey.ramsey`.

An edge colouring is a map `col : Sym2 V → ι` (its values on the diagonal are never used), and
`colourGraph col i` is the graph of the edges of colour `i`. Matchings are `HasMatching` and
`HasMatchingIn` from `GraphClassics.MatchingRamsey`.

* `GraphClassics.MatchingRamseyColours.bound`: `max nᵢ + 1 + ∑ (nᵢ - 1)`.
* `GraphClassics.MatchingRamseyColours.pc_or_mono`: every colouring of a complete graph has a
  properly coloured triangle, a properly coloured 4-cycle, or a vertex all of whose edges have one
  colour.
* `GraphClassics.MatchingRamseyColours.upper_bound`
* `GraphClassics.MatchingRamseyColours.lower_bound`
* `GraphClassics.MatchingRamseyColours.ramsey`: both together.

## Proof

This is not Cockayne and Lorimer's proof, nor the Gallai–Edmonds proof of Xu, Yang and Zhang.
Induction on the number of vertices. By `pc_or_mono` there is a properly coloured triangle or 4-cycle
`R`, or a one-colour vertex. For a cycle `R`, its edges of each colour `i` form a matching of size
`mᵢ` with `∑ mᵢ = |R|`; lowering each `nᵢ` by `mᵢ` lowers the bound by at least `|R|`, so the rest of
the graph has a matching of colour `i` of size `nᵢ - mᵢ` for some `i`, which the cycle completes
(the idea of Claim 1 in Bialostocki and Gyárfás, arXiv:1506.04495). For a vertex `z` all of whose
edges have colour `α`, lower `n_α` by one; a matching of colour `α` of size `n_α - 1` in the rest
misses some vertex `w`, since there are at least `2 n_α - 1` other vertices, and `z w` completes it.

`pc_or_mono` is proved by induction too: remove a vertex `x`, take a one-colour vertex `z` of the
rest; if `z x` breaks its colour, remove `z` and take a one-colour vertex `w` of what is left, and a
short case analysis on `x, z, w` gives a one-colour vertex of the whole graph or a properly coloured
triangle or 4-cycle.
-/

set_option linter.unusedSectionVars false

namespace GraphClassics.MatchingRamseyColours

open Finset SimpleGraph GraphClassics.MatchingRamsey

variable {V ι : Type*}

/-- The graph of the edges of colour `i`. -/
def colourGraph (col : Sym2 V → ι) (i : ι) : SimpleGraph V where
  Adj a b := a ≠ b ∧ col s(a, b) = i
  symm := ⟨fun a b h => ⟨h.1.symm, by rw [Sym2.eq_swap]; exact h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- The Cockayne–Lorimer bound `max nᵢ + 1 + ∑ (nᵢ - 1)`. -/
def bound [Fintype ι] (n : ι → ℕ) : ℕ := univ.sup n + 1 + ∑ i, (n i - 1)

/-! ### Matchings -/

lemma HasMatchingIn.mono_set {G : SimpleGraph V} {T S : Finset V} {k : ℕ} (h : HasMatchingIn G T k)
    (hTS : T ⊆ S) : HasMatchingIn G S k :=
  let ⟨f, g, hi, ha, hm⟩ := h
  ⟨f, g, hi, ha, fun i => ⟨hTS (hm i).1, hTS (hm i).2⟩⟩

lemma HasMatchingIn.of_le {G : SimpleGraph V} {S : Finset V} {j k : ℕ} (h : HasMatchingIn G S k)
    (hjk : j ≤ k) : HasMatchingIn G S j := by
  obtain ⟨f, g, hi, ha, hm⟩ := h
  refine ⟨f ∘ Fin.castLE hjk, g ∘ Fin.castLE hjk, ?_, fun i => ha _, fun i => hm _⟩
  intro a b hab
  rcases a with a | a <;> rcases b with b | b <;>
    simp only [Sum.elim_inl, Sum.elim_inr, Function.comp_apply] at hab
  · have := hi (a₁ := Sum.inl _) (a₂ := Sum.inl _) hab
    simp only [Sum.inl.injEq] at this
    exact congrArg Sum.inl (Fin.castLE_injective hjk this)
  · exact absurd (hi (a₁ := Sum.inl _) (a₂ := Sum.inr _) hab) (by simp)
  · exact absurd (hi (a₁ := Sum.inr _) (a₂ := Sum.inl _) hab) (by simp)
  · have := hi (a₁ := Sum.inr _) (a₂ := Sum.inr _) hab
    simp only [Sum.inr.injEq] at this
    exact congrArg Sum.inr (Fin.castLE_injective hjk this)

/-- A matching of size `k + 1` is an edge `x y` plus a matching of size `k` avoiding `x` and `y`. -/
lemma HasMatchingIn.uncons [DecidableEq V] {G : SimpleGraph V} {S : Finset V} {k : ℕ}
    (h : HasMatchingIn G S (k + 1)) :
    ∃ x ∈ S, ∃ y ∈ S, G.Adj x y ∧ HasMatchingIn G ((S.erase x).erase y) k := by
  obtain ⟨f, g, hi, ha, hm⟩ := h
  refine ⟨f 0, (hm 0).1, g 0, (hm 0).2, ha 0, f ∘ Fin.succ, g ∘ Fin.succ, ?_, fun i => ha _, ?_⟩
  · intro a b hab
    rcases a with a | a <;> rcases b with b | b <;>
      simp only [Sum.elim_inl, Sum.elim_inr, Function.comp_apply] at hab
    · have := hi (a₁ := Sum.inl _) (a₂ := Sum.inl _) hab
      simp only [Sum.inl.injEq] at this
      exact congrArg Sum.inl (Fin.succ_injective _ this)
    · exact absurd (hi (a₁ := Sum.inl _) (a₂ := Sum.inr _) hab) (by simp)
    · exact absurd (hi (a₁ := Sum.inr _) (a₂ := Sum.inl _) hab) (by simp)
    · have := hi (a₁ := Sum.inr _) (a₂ := Sum.inr _) hab
      simp only [Sum.inr.injEq] at this
      exact congrArg Sum.inr (Fin.succ_injective _ this)
  · intro i
    have h1 : f i.succ ≠ f 0 := fun e =>
      Fin.succ_ne_zero i (Sum.inl_injective (hi (a₁ := Sum.inl _) (a₂ := Sum.inl _) e))
    have h2 : f i.succ ≠ g 0 := fun e => by
      simpa using hi (a₁ := Sum.inl i.succ) (a₂ := Sum.inr 0) e
    have h3 : g i.succ ≠ f 0 := fun e => by
      simpa using hi (a₁ := Sum.inr i.succ) (a₂ := Sum.inl 0) e
    have h4 : g i.succ ≠ g 0 := fun e =>
      Fin.succ_ne_zero i (Sum.inr_injective (hi (a₁ := Sum.inr _) (a₂ := Sum.inr _) e))
    simp only [Function.comp_apply, mem_erase]
    exact ⟨⟨h2, h1, (hm _).1⟩, ⟨h4, h3, (hm _).2⟩⟩

/-- Matchings in disjoint sets combine. -/
lemma HasMatchingIn.union [DecidableEq V] {G : SimpleGraph V} {T : Finset V} {a : ℕ}
    (hT : HasMatchingIn G T a) :
    ∀ (b : ℕ) (U : Finset V), Disjoint T U → HasMatchingIn G U b → HasMatchingIn G (T ∪ U) (a + b)
  | 0, U, _, _ => HasMatchingIn.mono_set hT subset_union_left
  | b + 1, U, hd, hU => by
    obtain ⟨x, hx, y, hy, hxy, h⟩ := HasMatchingIn.uncons hU
    have hd' : Disjoint T ((U.erase x).erase y) :=
      hd.mono_right ((erase_subset _ _).trans (erase_subset _ _))
    have ih := HasMatchingIn.union hT b _ hd' h
    have hxT : x ∉ T := fun h => disjoint_left.mp hd h hx
    have hyT : y ∉ T := fun h => disjoint_left.mp hd h hy
    have hne : x ≠ y := hxy.ne
    refine ih.cons hxy ?_ ?_ (mem_union_right _ hx) (mem_union_right _ hy) ?_
    · simp [hxT]
    · simp [hyT]
    · exact union_subset_union (subset_refl _) ((erase_subset _ _).trans (erase_subset _ _))

/-- One edge is a matching of size one. -/
lemma hasMatchingIn_one [DecidableEq V] {G : SimpleGraph V} {S : Finset V} {x y : V}
    (hxy : G.Adj x y) (hx : x ∈ S) (hy : y ∈ S) : HasMatchingIn G S 1 :=
  (hasMatchingIn_zero G ∅).cons hxy (by simp) (by simp) hx hy (empty_subset _)

/-- A matching of size `k` with `2k < |T|` misses some vertex `w` of `T`. -/
lemma HasMatchingIn.exists_erase [DecidableEq V] {G : SimpleGraph V} {T : Finset V} {k : ℕ}
    (h : HasMatchingIn G T k) (hk : 2 * k < #T) : ∃ w ∈ T, HasMatchingIn G (T.erase w) k := by
  obtain ⟨f, g, hi, ha, hm⟩ := h
  set A := (univ : Finset (Fin k ⊕ Fin k)).image (Sum.elim f g)
  have hA : #A = 2 * k := by
    rw [card_image_of_injective _ hi, card_univ, Fintype.card_sum, Fintype.card_fin]; omega
  have hAT : A ⊆ T := by
    intro v hv
    obtain ⟨a, -, rfl⟩ := mem_image.mp hv
    rcases a with a | a
    · exact (hm a).1
    · exact (hm a).2
  obtain ⟨w, hwT, hwA⟩ := exists_mem_notMem_of_card_lt_card (s := A) (t := T) (by omega)
  refine ⟨w, hwT, f, g, hi, ha, fun i => ⟨?_, ?_⟩⟩
  · refine mem_erase.mpr ⟨fun e => hwA ?_, (hm i).1⟩
    exact mem_image.mpr ⟨Sum.inl i, mem_univ _, by simpa using e⟩
  · refine mem_erase.mpr ⟨fun e => hwA ?_, (hm i).2⟩
    exact mem_image.mpr ⟨Sum.inr i, mem_univ _, by simpa using e⟩

/-- Two disjoint edges, each counted only when a condition holds. -/
lemma hasMatchingIn_two [DecidableEq V] {G : SimpleGraph V} {S : Finset V} {x y u v : V}
    (hxu : x ≠ u) (hxv : x ≠ v) (hyu : y ≠ u) (hyv : y ≠ v)
    (hx : x ∈ S) (hy : y ∈ S) (hu : u ∈ S) (hv : v ∈ S) (P Q : Prop) [Decidable P] [Decidable Q]
    (hP : P → G.Adj x y) (hQ : Q → G.Adj u v) :
    HasMatchingIn G S ((if P then 1 else 0) + (if Q then 1 else 0)) := by
  by_cases p : P <;> by_cases q : Q <;> simp only [p, q, ↓reduceIte]
  · have h1 : HasMatchingIn G {u, v} 1 := hasMatchingIn_one (hQ q) (by simp) (by simp)
    refine h1.cons (hP p) (by simp [hxu, hxv]) (by simp [hyu, hyv]) hx hy ?_
    intro w hw
    simp only [mem_insert, mem_singleton] at hw
    rcases hw with rfl | rfl <;> assumption
  · exact hasMatchingIn_one (hP p) hx hy
  · exact hasMatchingIn_one (hQ q) hu hv
  · exact hasMatchingIn_zero G S

/-! ### The structure lemma -/

/-- `z ∈ S` is a one-colour vertex of `S`: all its edges inside `S` have colour `α`. -/
def Mono (col : Sym2 V → ι) (S : Finset V) (z : V) (α : ι) : Prop :=
  ∀ y ∈ S, y ≠ z → col s(z, y) = α

/-- `a b c` is a properly coloured triangle: its three edges have three colours. -/
def PCTri (col : Sym2 V → ι) (a b c : V) : Prop :=
  col s(a, b) ≠ col s(b, c) ∧ col s(b, c) ≠ col s(c, a) ∧ col s(c, a) ≠ col s(a, b)

/-- `a b c d` (four distinct vertices) is a properly coloured 4-cycle: consecutive edges of the
cycle `a b c d a` have different colours. -/
def PCQuad (col : Sym2 V → ι) (a b c d : V) : Prop :=
  a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
  col s(a, b) ≠ col s(b, c) ∧ col s(b, c) ≠ col s(c, d) ∧ col s(c, d) ≠ col s(d, a) ∧
  col s(d, a) ≠ col s(a, b)

lemma PCTri.ne {col : Sym2 V → ι} {a b c : V} (h : PCTri col a b c) : a ≠ b ∧ b ≠ c ∧ c ≠ a := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨?_, ?_, ?_⟩ <;> rintro rfl
  · exact h2 (by rw [Sym2.eq_swap])
  · exact h3 (by rw [Sym2.eq_swap])
  · exact h1 (by rw [Sym2.eq_swap])

/-- **Structure lemma**: every colouring of the edges of the complete graph on a nonempty finite
set `S` has a one-colour vertex, a properly coloured triangle or a properly coloured 4-cycle. -/
theorem pc_or_mono [DecidableEq V] (col : Sym2 V → ι) :
    ∀ S : Finset V, S.Nonempty →
      (∃ z ∈ S, ∃ α, Mono col S z α) ∨
      (∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S, PCTri col a b c) ∨
      (∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S, ∃ d ∈ S, PCQuad col a b c d) := by
  intro S
  induction h : #S using Nat.strong_induction_on generalizing S with
  | _ N ih =>
  intro hS
  -- small sets: any vertex is a one-colour vertex
  by_cases hN : N ≤ 2
  · obtain ⟨z, hz⟩ := hS
    left
    by_cases hy : ∃ y ∈ S, y ≠ z
    · obtain ⟨y₀, hy₀, hy₀z⟩ := hy
      refine ⟨z, hz, col s(z, y₀), fun y hy hyz => ?_⟩
      by_contra hne
      have hyy : y ≠ y₀ := fun e => hne (e ▸ rfl)
      have : #({z, y, y₀} : Finset V) ≤ #S := card_le_card (by
        intro w hw; simp only [mem_insert, mem_singleton] at hw
        rcases hw with rfl | rfl | rfl <;> assumption)
      rw [card_insert_of_notMem (by simp [hyz.symm, hy₀z.symm]),
        card_insert_of_notMem (by simp [hyy]), card_singleton] at this
      omega
    · push Not at hy
      exact ⟨z, hz, col s(z, z), fun y hy' hyz => absurd (hy y hy') hyz⟩
  push Not at hN
  -- lifting the two cycle cases from a subset
  have lift : ∀ T ⊆ S, ((∃ a ∈ T, ∃ b ∈ T, ∃ c ∈ T, PCTri col a b c) ∨
      (∃ a ∈ T, ∃ b ∈ T, ∃ c ∈ T, ∃ d ∈ T, PCQuad col a b c d)) →
      (∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S, PCTri col a b c) ∨
      (∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S, ∃ d ∈ S, PCQuad col a b c d) := by
    rintro T hT (⟨a, ha, b, hb, c, hc, h⟩ | ⟨a, ha, b, hb, c, hc, d, hd, h⟩)
    · exact Or.inl ⟨a, hT ha, b, hT hb, c, hT hc, h⟩
    · exact Or.inr ⟨a, hT ha, b, hT hb, c, hT hc, d, hT hd, h⟩
  obtain ⟨x, hx⟩ := hS
  have hSx : #(S.erase x) = N - 1 := by rw [card_erase_of_mem hx, h]
  rcases ih _ (by omega) (S.erase x) hSx (card_pos.mp (by omega)) with
    ⟨z, hz, α, hzα⟩ | hc
  swap
  · exact Or.inr (lift _ (erase_subset _ _) hc)
  have hzx : z ≠ x := ne_of_mem_erase hz
  have hzS : z ∈ S := mem_of_mem_erase hz
  -- `hzα`: every edge `z y` with `y ∉ {x, z}` has colour `α`
  have hzα' : ∀ y ∈ S, y ≠ x → y ≠ z → col s(z, y) = α := fun y hy hyx hyz =>
    hzα y (mem_erase.mpr ⟨hyx, hy⟩) hyz
  by_cases hβ : col s(z, x) = α
  · refine Or.inl ⟨z, hzS, α, fun y hy hyz => ?_⟩
    by_cases hyx : y = x
    · rw [hyx, hβ]
    · exact hzα' y hy hyx hyz
  set β := col s(z, x) with hβdef
  have hSz : #(S.erase z) = N - 1 := by rw [card_erase_of_mem hzS, h]
  rcases ih _ (by omega) (S.erase z) hSz (card_pos.mp (by omega)) with
    ⟨w, hw, γ, hwγ⟩ | hc
  swap
  · exact Or.inr (lift _ (erase_subset _ _) hc)
  have hwz : w ≠ z := ne_of_mem_erase hw
  have hwS : w ∈ S := mem_of_mem_erase hw
  have hwγ' : ∀ y ∈ S, y ≠ z → y ≠ w → col s(w, y) = γ := fun y hy hyz hyw =>
    hwγ y (mem_erase.mpr ⟨hyz, hy⟩) hyw
  by_cases hγ : col s(w, z) = γ
  · refine Or.inl ⟨w, hwS, γ, fun y hy hyw => ?_⟩
    by_cases hyz : y = z
    · rw [hyz, hγ]
    · exact hwγ' y hy hyz hyw
  by_cases hwx : w = x
  · -- `x` is a one-colour vertex of `S - z`, of colour `γ ≠ β`
    subst hwx
    have hβγ : β ≠ γ := by
      intro e; apply hγ; rw [Sym2.eq_swap, ← hβdef, e]
    obtain ⟨y₂, hy₂, hy₂x, hy₂z⟩ : ∃ y ∈ S, y ≠ w ∧ y ≠ z := by
      by_contra hno
      push Not at hno
      have : S ⊆ {w, z} := fun y hy => by
        by_cases hyw : y = w
        · simp [hyw]
        · simp [hno y hy hyw]
      have := card_le_card this
      have := card_insert_le w ({z} : Finset V)
      simp only [card_singleton] at this
      omega
    by_cases hαγ : α = γ
    · -- every edge from `S' = S - {w, z}` to `w` or `z` has colour `α`
      by_cases hq : ∃ u ∈ S, ∃ y ∈ S, u ≠ w ∧ u ≠ z ∧ y ≠ w ∧ y ≠ z ∧ u ≠ y ∧ col s(u, y) ≠ α
      · obtain ⟨u, hu, y, hy, huw, huz, hyw, hyz, huy, hcol⟩ := hq
        refine Or.inr (Or.inr ⟨w, hwS, u, hu, y, hy, z, hzS, huw.symm, hyw.symm, hzx.symm, huy,
          huz, hyz, ?_, ?_, ?_, ?_⟩)
        · rw [hwγ' u hu huz huw, ← hαγ]; exact fun e => hcol e.symm
        · rw [Sym2.eq_swap (a := y), hzα' y hy hyw hyz]; exact hcol
        · rw [Sym2.eq_swap (a := y), hzα' y hy hyw hyz, ← hβdef]
          exact fun e => hβ e.symm
        · rw [← hβdef, hwγ' u hu huz huw, ← hαγ]; exact hβ
      · push Not at hq
        refine Or.inl ⟨y₂, hy₂, α, fun y hy hyy => ?_⟩
        by_cases hyw : y = w
        · rw [hyw, Sym2.eq_swap, hwγ' y₂ hy₂ hy₂z hy₂x, hαγ]
        by_cases hyz : y = z
        · rw [hyz, Sym2.eq_swap, hzα' y₂ hy₂ hy₂x hy₂z]
        exact hq y₂ hy₂ y hy hy₂x hy₂z hyw hyz (Ne.symm hyy)
    · refine Or.inr (Or.inl ⟨w, hwS, y₂, hy₂, z, hzS, ?_, ?_, ?_⟩)
      · rw [hwγ' y₂ hy₂ hy₂z hy₂x, Sym2.eq_swap, hzα' y₂ hy₂ hy₂x hy₂z]; exact Ne.symm hαγ
      · rw [Sym2.eq_swap, hzα' y₂ hy₂ hy₂x hy₂z, ← hβdef]; exact Ne.symm hβ
      · rw [← hβdef, hwγ' y₂ hy₂ hy₂z hy₂x]; exact hβγ
  · -- `w ≠ x`: the edge `w z` has colour `α`, `w x` has colour `γ`
    have hwzα : col s(w, z) = α := by rw [Sym2.eq_swap]; exact hzα' w hwS hwx hwz
    have hwxγ : col s(w, x) = γ := hwγ' x hx hzx.symm (Ne.symm hwx)
    have hαγ : α ≠ γ := by rw [← hwzα]; exact hγ
    by_cases hβγ : γ = β
    · by_cases hq : ∃ y ∈ S, y ≠ x ∧ y ≠ z ∧ y ≠ w ∧ col s(x, y) ≠ β
      · obtain ⟨y, hy, hyx, hyz, hyw, hcol⟩ := hq
        refine Or.inr (Or.inr ⟨x, hx, y, hy, w, hwS, z, hzS, Ne.symm hyx, fun e => hwx e.symm,
          hzx.symm, hyw, hyz, hwz, ?_, ?_, ?_, ?_⟩)
        · rw [Sym2.eq_swap (a := y), hwγ' y hy hyz hyw, hβγ]; exact hcol
        · rw [Sym2.eq_swap (a := y), hwγ' y hy hyz hyw, hwzα]; exact Ne.symm hαγ
        · rw [hwzα, ← hβdef]; exact fun e => hβ e.symm
        · rw [← hβdef]; exact fun e => hcol e.symm
      · push Not at hq
        refine Or.inl ⟨x, hx, β, fun y hy hyx => ?_⟩
        by_cases hyz : y = z
        · rw [hyz, Sym2.eq_swap]
        by_cases hyw : y = w
        · rw [hyw, Sym2.eq_swap, hwxγ, hβγ]
        exact hq y hy hyx hyz hyw
    · refine Or.inr (Or.inl ⟨z, hzS, w, hwS, x, hx, ?_, ?_, ?_⟩)
      · rw [Sym2.eq_swap, hwzα, hwxγ]; exact hαγ
      · rw [hwxγ, Sym2.eq_swap, ← hβdef]; exact hβγ
      · rw [Sym2.eq_swap, ← hβdef, Sym2.eq_swap, hwzα]; exact hβ

/-! ### The upper bound -/

lemma two_mul_le_bound [Fintype ι] (n : ι → ℕ) (i : ι) : 2 * n i ≤ bound n := by
  have h1 : n i ≤ univ.sup n := le_sup (mem_univ i)
  have h2 : n i - 1 ≤ ∑ j, (n j - 1) :=
    single_le_sum (f := fun j => n j - 1) (fun j _ => Nat.zero_le _) (mem_univ i)
  unfold bound
  omega

/-- Lowering every `nᵢ` by `mᵢ < nᵢ` lowers the bound by at least `∑ mᵢ`. -/
lemma bound_sub [Fintype ι] (n m : ι → ℕ) (h : ∀ i, m i < n i) :
    bound (fun i => n i - m i) + ∑ i, m i ≤ bound n := by
  have h1 : univ.sup (fun i => n i - m i) ≤ univ.sup n := sup_mono_fun (fun i _ => Nat.sub_le _ _)
  have h2 : ∑ i, (n i - m i - 1) + ∑ i, m i = ∑ i, (n i - 1) := by
    rw [← sum_add_distrib]
    exact sum_congr rfl (fun i _ => by have := h i; omega)
  simp only [bound]
  omega

/-- The reduction step: a set `R ⊆ S` carrying a matching of size `mᵢ` of every colour `i`, with
`∑ mᵢ ≥ |R| > 0`, can be removed. -/
lemma reduce [Fintype ι] [DecidableEq V] (col : Sym2 V → ι) {S : Finset V} {n : ι → ℕ}
    (ih : ∀ T : Finset V, #T < #S → ∀ n' : ι → ℕ, bound n' ≤ #T →
      ∃ i, HasMatchingIn (colourGraph col i) T (n' i))
    (hn : bound n ≤ #S) (R : Finset V) (hRS : R ⊆ S) (hR : 0 < #R) (m : ι → ℕ)
    (hm : ∀ i, HasMatchingIn (colourGraph col i) R (m i)) (hsum : #R ≤ ∑ i, m i) :
    ∃ i, HasMatchingIn (colourGraph col i) S (n i) := by
  by_cases hle : ∃ i, n i ≤ m i
  · obtain ⟨i, hi⟩ := hle
    exact ⟨i, HasMatchingIn.mono_set (HasMatchingIn.of_le (hm i) hi) hRS⟩
  push Not at hle
  have hb := bound_sub n m fun i => hle i
  have hcard : #(S \ R) = #S - #R := card_sdiff_of_subset hRS
  have hRS' := card_le_card hRS
  obtain ⟨i, hi⟩ := ih (S \ R) (by omega) (fun i => n i - m i) (by omega)
  have hu := HasMatchingIn.union (hm i) _ _ disjoint_sdiff hi
  rw [union_sdiff_of_subset hRS, show m i + (n i - m i) = n i by have := hle i; omega] at hu
  exact ⟨i, hu⟩

/-- The inductive statement: `bound n` vertices of `S` carry a matching of size `nᵢ` in some
colour `i`. -/
theorem main [Fintype ι] [DecidableEq V] (col : Sym2 V → ι) :
    ∀ (S : Finset V) (n : ι → ℕ), bound n ≤ #S → ∃ i, HasMatchingIn (colourGraph col i) S (n i) := by
  classical
  intro S
  induction h : #S using Nat.strong_induction_on generalizing S with
  | _ N ihN =>
  intro n hn
  rw [← h] at hn
  have ih : ∀ T : Finset V, #T < #S → ∀ n' : ι → ℕ, bound n' ≤ #T →
      ∃ i, HasMatchingIn (colourGraph col i) T (n' i) :=
    fun T hT n' h' => ihN _ (h ▸ hT) T rfl n' h'
  by_cases h0 : ∃ i, n i = 0
  · obtain ⟨i, hi⟩ := h0
    exact ⟨i, hi ▸ hasMatchingIn_zero _ _⟩
  push Not at h0
  have hS : S.Nonempty := card_pos.mp (by unfold bound at hn; omega)
  rcases pc_or_mono col S hS with ⟨z, hz, α, hzα⟩ | ⟨a, ha, b, hb, c, hc, htri⟩ |
    ⟨a, ha, b, hb, c, hc, d, hd, hq⟩
  · -- a one-colour vertex `z` of colour `α`
    have h2 : 2 * n α ≤ #S := (two_mul_le_bound n α).trans hn
    have hα0 := h0 α
    obtain ⟨y, hy, hyz⟩ : ∃ y ∈ S, y ≠ z := by
      by_contra hno
      push Not at hno
      have := card_le_card (show S ⊆ {z} from fun y hy => mem_singleton.mpr (hno y hy))
      rw [card_singleton] at this
      omega
    by_cases h1 : n α = 1
    · exact ⟨α, h1 ▸ hasMatchingIn_one (G := colourGraph col α) ⟨hyz.symm, hzα y hy hyz⟩ hz hy⟩
    have hlt : ∀ i, (Pi.single α 1 : ι → ℕ) i < n i := by
      intro i
      by_cases hi : i = α
      · subst hi; simp only [Pi.single_eq_same]; omega
      · rw [Pi.single_eq_of_ne hi]; exact Nat.pos_of_ne_zero (h0 i)
    have hb := bound_sub n (Pi.single α 1 : ι → ℕ) hlt
    rw [sum_pi_single' α 1 univ] at hb
    simp only [mem_univ, ↓reduceIte] at hb
    obtain ⟨j, hj⟩ := ih (S.erase z) (card_erase_lt_of_mem hz)
      (fun i => n i - (Pi.single α 1 : ι → ℕ) i)
      (by rw [card_erase_of_mem hz]; omega)
    by_cases hjα : j = α
    · subst hjα
      simp only [Pi.single_eq_same] at hj
      obtain ⟨w, hw, hmw⟩ := HasMatchingIn.exists_erase hj (by rw [card_erase_of_mem hz]; omega)
      have hwz : w ≠ z := ne_of_mem_erase hw
      have hwS : w ∈ S := mem_of_mem_erase hw
      have := hmw.cons (G := colourGraph col j) (x := z) (y := w) (S := S)
        ⟨hwz.symm, hzα w hwS hwz⟩ (by simp) (by simp) hz hwS
        ((erase_subset _ _).trans (erase_subset _ _))
      rw [show n j - 1 + 1 = n j by omega] at this
      exact ⟨j, this⟩
    · rw [Pi.single_eq_of_ne hjα, Nat.sub_zero] at hj
      exact ⟨j, HasMatchingIn.mono_set hj (erase_subset z S)⟩
  · -- a properly coloured triangle
    obtain ⟨hab, hbc, hca⟩ := htri.ne
    obtain ⟨h12, h23, h31⟩ := htri
    refine reduce col ih hn {a, b, c} ?_ (by simp) (fun i =>
      (if col s(a, b) = i then 1 else 0) + (if col s(b, c) = i then 1 else 0) +
        (if col s(c, a) = i then 1 else 0)) (fun i => ?_) ?_
    · intro v hv
      simp only [mem_insert, mem_singleton] at hv
      rcases hv with rfl | rfl | rfl <;> assumption
    · have ma : a ∈ ({a, b, c} : Finset V) := by simp
      have mb : b ∈ ({a, b, c} : Finset V) := by simp
      have mc : c ∈ ({a, b, c} : Finset V) := by simp
      by_cases p : col s(a, b) = i
      · have q : col s(b, c) ≠ i := p ▸ Ne.symm h12
        have r : col s(c, a) ≠ i := p ▸ h31
        simp only [p, q, r, ↓reduceIte]
        exact hasMatchingIn_one ⟨hab, p⟩ ma mb
      by_cases q : col s(b, c) = i
      · have r : col s(c, a) ≠ i := q ▸ Ne.symm h23
        simp only [p, q, r, ↓reduceIte]
        exact hasMatchingIn_one ⟨hbc, q⟩ mb mc
      by_cases r : col s(c, a) = i
      · simp only [p, q, r, ↓reduceIte]
        exact hasMatchingIn_one ⟨hca, r⟩ mc ma
      simp only [p, q, r, ↓reduceIte]
      exact hasMatchingIn_zero _ _
    · rw [card_eq_three.mpr ⟨a, b, c, hab, Ne.symm hca, hbc, rfl⟩]
      simp [sum_add_distrib]
  · -- a properly coloured 4-cycle
    obtain ⟨hab, hac, had, hbc, hbd, hcd, h12, h23, h34, h41⟩ := hq
    have hR : #({a, b, c, d} : Finset V) = 4 := by
      rw [card_insert_of_notMem (by simp [hab, hac, had]),
        card_insert_of_notMem (by simp [hbc, hbd]), card_pair hcd]
    refine reduce col ih hn {a, b, c, d} ?_ (by omega) (fun i =>
      ((if col s(a, b) = i then 1 else 0) + (if col s(c, d) = i then 1 else 0)) +
        ((if col s(b, c) = i then 1 else 0) + (if col s(d, a) = i then 1 else 0))) (fun i => ?_) ?_
    · intro v hv
      simp only [mem_insert, mem_singleton] at hv
      rcases hv with rfl | rfl | rfl | rfl <;> assumption
    · have ma : a ∈ ({a, b, c, d} : Finset V) := by simp
      have mb : b ∈ ({a, b, c, d} : Finset V) := by simp
      have mc : c ∈ ({a, b, c, d} : Finset V) := by simp
      have md : d ∈ ({a, b, c, d} : Finset V) := by simp
      by_cases hi : col s(a, b) = i ∨ col s(c, d) = i
      · have q : col s(b, c) ≠ i := by
          rcases hi with hi | hi
          · exact hi ▸ Ne.symm h12
          · exact hi ▸ h23
        have t : col s(d, a) ≠ i := by
          rcases hi with hi | hi
          · exact hi ▸ h41
          · exact hi ▸ Ne.symm h34
        simp only [q, t, ↓reduceIte, add_zero]
        exact hasMatchingIn_two hac had hbc hbd ma mb mc md _ _ (fun p => ⟨hab, p⟩)
          (fun r => ⟨hcd, r⟩)
      · push Not at hi
        simp only [hi.1, hi.2, ↓reduceIte, zero_add]
        exact hasMatchingIn_two hbd (Ne.symm hab) hcd (Ne.symm hac) mb mc md ma _ _
          (fun q => ⟨hbc, q⟩) (fun t => ⟨fun e => had e.symm, t⟩)
    · rw [hR]
      simp [sum_add_distrib]

/-- **Cockayne–Lorimer, upper bound**: every colouring of the edges of the complete graph on at
least `max nᵢ + 1 + ∑ (nᵢ - 1)` vertices has `nᵢ` disjoint edges of colour `i` for some `i`. -/
theorem upper_bound [Fintype ι] [Fintype V] [DecidableEq V] (col : Sym2 V → ι) (n : ι → ℕ)
    (hV : bound n ≤ Fintype.card V) : ∃ i, HasMatching (colourGraph col i) (n i) :=
  (main col univ n (by rwa [card_univ])).imp fun _ h => h.hasMatching

/-! ### The lower bound -/

section lower

variable [Fintype ι] [LinearOrder ι]

/-- The part sizes of Cockayne and Lorimer's colouring: `2 n i₀ - 1` for the colour `i₀`, `nᵢ - 1`
for every other colour `i`. -/
def partSize (n : ι → ℕ) (i₀ i : ι) : ℕ := if i = i₀ then 2 * n i - 1 else n i - 1

/-- The vertices of Cockayne and Lorimer's colouring: a part of size `partSize n i₀ i` for every
colour `i`. -/
abbrev Parts (n : ι → ℕ) (i₀ : ι) := Σ i, Fin (partSize n i₀ i)

/-- The colour of the edge `x y` in Cockayne and Lorimer's colouring: `i₀` inside part `i₀`, and
otherwise the larger of the part indices of `x` and `y` that differ from `i₀`. -/
def lbColour (n : ι → ℕ) (i₀ : ι) (x y : Parts n i₀) : ι :=
  if x.1 = i₀ then y.1 else if y.1 = i₀ then x.1 else max x.1 y.1

lemma lbColour_comm (n : ι → ℕ) (i₀ : ι) (x y : Parts n i₀) :
    lbColour n i₀ x y = lbColour n i₀ y x := by
  unfold lbColour
  by_cases hx : x.1 = i₀ <;> by_cases hy : y.1 = i₀ <;> simp [hx, hy, max_comm]

/-- Cockayne and Lorimer's colouring, as a map on `Sym2`. -/
def lbCol (n : ι → ℕ) (i₀ : ι) : Sym2 (Parts n i₀) → ι :=
  Sym2.lift ⟨lbColour n i₀, lbColour_comm n i₀⟩

/-- An edge of colour `j` has an endpoint in part `j`, and an edge of colour `i₀` lies inside
part `i₀`. -/
lemma lbCol_eq {n : ι → ℕ} {i₀ j : ι} {x y : Parts n i₀} (h : lbCol n i₀ s(x, y) = j) :
    (x.1 = j ∨ y.1 = j) ∧ (j = i₀ → x.1 = i₀ ∧ y.1 = i₀) := by
  simp only [lbCol, Sym2.lift_mk, lbColour] at h
  by_cases hx : x.1 = i₀
  · simp only [hx, ↓reduceIte] at h
    exact ⟨Or.inr h, fun hj => ⟨hx, h.trans hj⟩⟩
  by_cases hy : y.1 = i₀
  · simp only [hx, hy, ↓reduceIte] at h
    exact ⟨Or.inl h, fun hj => absurd (h.trans hj) hx⟩
  simp only [hx, hy, ↓reduceIte] at h
  have hc : x.1 = j ∨ y.1 = j := by
    rcases le_total x.1 y.1 with hle | hle
    · rw [max_eq_right hle] at h; exact Or.inr h
    · rw [max_eq_left hle] at h; exact Or.inl h
  refine ⟨hc, fun hj => ?_⟩
  rcases hc with hc | hc
  · exact absurd (hc.trans hj) hx
  · exact absurd (hc.trans hj) hy

lemma card_part (n : ι → ℕ) (i₀ j : ι) :
    #(univ.filter (fun w : Parts n i₀ => w.1 = j)) = partSize n i₀ j := by
  rw [card_filter, Fintype.sum_sigma]
  trans ∑ x : ι, if x = j then partSize n i₀ x else 0
  · refine sum_congr rfl fun x _ => ?_
    by_cases h : x = j <;> simp [h]
  · simp

lemma card_parts (n : ι → ℕ) (hn : ∀ i, 1 ≤ n i) (i₀ : ι) (hi₀ : ∀ i, n i ≤ n i₀) :
    Fintype.card (Parts n i₀) = bound n - 1 := by
  have hsup : univ.sup n = n i₀ := le_antisymm (Finset.sup_le fun i _ => hi₀ i) (le_sup (mem_univ _))
  have hs : ∀ i, partSize n i₀ i = (n i - 1) + if i = i₀ then n i else 0 := by
    intro i
    unfold partSize
    have := hn i
    split_ifs <;> omega
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin, hs, sum_add_distrib, sum_ite_eq', mem_univ, ↓reduceIte]
  unfold bound
  rw [hsup]
  omega

/-- **Cockayne–Lorimer, lower bound**: if every `nᵢ ≥ 1` and `n i₀` is the largest, Cockayne and
Lorimer's colouring of the complete graph on `max nᵢ + ∑ (nᵢ - 1)` vertices (`card_parts`) has no
`nᵢ` disjoint edges of colour `i` for any `i`. -/
theorem lower_bound (n : ι → ℕ) (hn : ∀ i, 1 ≤ n i) (i₀ : ι) (j : ι) :
    ¬ HasMatching (colourGraph (lbCol n i₀) j) (n j) := by
  classical
  rintro ⟨f, g, hi, ha⟩
  have hP := card_part n i₀ j
  have hj := hn j
  by_cases hji : j = i₀
  · -- all `2 n j` endpoints lie in part `i₀`, which has `2 n j - 1` vertices
    have hmem : ∀ a, Sum.elim f g a ∈ univ.filter (fun w : Parts n i₀ => w.1 = j) := by
      rintro (k | k)
      · have := ((lbCol_eq (ha k).2).2 hji).1
        simp [this, hji]
      · have := ((lbCol_eq (ha k).2).2 hji).2
        simp [this, hji]
    have := card_le_card_of_injOn (s := univ) (Sum.elim f g) (fun a _ => hmem a) hi.injOn
    have hps : partSize n i₀ j = 2 * n j - 1 := by simp [partSize, hji]
    rw [hP, hps, card_univ, Fintype.card_sum, Fintype.card_fin] at this
    omega
  · -- each edge has an endpoint in part `j`, which has `n j - 1` vertices
    let σ : Fin (n j) → Fin (n j) ⊕ Fin (n j) := fun k => if (f k).1 = j then Sum.inl k else Sum.inr k
    have hσ : Function.Injective σ := by
      intro k k' e
      simp only [σ] at e
      split_ifs at e <;> simp_all
    have hmem : ∀ k, Sum.elim f g (σ k) ∈ univ.filter (fun w : Parts n i₀ => w.1 = j) := by
      intro k
      simp only [σ]
      split_ifs with hk
      · simp [hk]
      · have := (lbCol_eq (ha k).2).1
        simp only [hk, false_or] at this
        simp [this]
    have := card_le_card_of_injOn (s := univ) (Sum.elim f g ∘ σ) (fun k _ => hmem k)
      (hi.comp hσ).injOn
    have hps : partSize n i₀ j = n j - 1 := by simp [partSize, hji]
    rw [hP, hps, card_univ, Fintype.card_fin] at this
    omega

end lower

/-- **The Cockayne–Lorimer theorem**: for colours `ι` and `n : ι → ℕ` with every `nᵢ ≥ 1`,
`R(n₁ K₂, …, n_c K₂) = max nᵢ + 1 + ∑ (nᵢ - 1)` (`bound n`): every colouring of the complete graph
on at least `bound n` vertices has `nᵢ` disjoint edges of colour `i` for some `i`, and, with
`n i₀` the largest, Cockayne and Lorimer's colouring on `bound n - 1` vertices has none. -/
theorem ramsey [Fintype ι] [LinearOrder ι] (n : ι → ℕ) (hn : ∀ i, 1 ≤ n i) (i₀ : ι)
    (hi₀ : ∀ i, n i ≤ n i₀) :
    (∀ (W : Type) [Fintype W] [DecidableEq W] (col : Sym2 W → ι),
      bound n ≤ Fintype.card W → ∃ i, HasMatching (colourGraph col i) (n i)) ∧
    Fintype.card (Parts n i₀) = bound n - 1 ∧
    ∀ i, ¬ HasMatching (colourGraph (lbCol n i₀) i) (n i) :=
  ⟨fun _ _ _ col hW => upper_bound col n hW, card_parts n hn i₀ hi₀,
    fun i => lower_bound n hn i₀ i⟩

/-- The two-colour case agrees with `GraphClassics.MatchingRamsey.ramsey`: for `m ≤ n`,
`bound ![n, m] = 2n + m - 1`. -/
theorem bound_two {n m : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) : bound ![n, m] = 2 * n + m - 1 := by
  have hsup : univ.sup ![n, m] = n := le_antisymm
    (Finset.sup_le fun i _ => by fin_cases i <;> simp [hmn]) (le_sup (f := ![n, m]) (mem_univ 0))
  unfold bound
  rw [hsup, Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  omega

/-- Control: `R(2K₂, 2K₂, 2K₂) = 6`, the bound for three colours of size two. -/
theorem bound_two_two_two : bound ![2, 2, 2] = 6 := by decide

end GraphClassics.MatchingRamseyColours
