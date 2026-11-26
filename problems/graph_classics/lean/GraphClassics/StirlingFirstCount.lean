import Mathlib.Combinatorics.Enumerative.Stirling
import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.GroupTheory.Perm.Option
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# The Stirling numbers of the first kind count permutations by cycles

The permutations of an `n`-element type with exactly `k` cycles (fixed points counted as cycles
of length one) number `Nat.stirlingFirst n k`:
`GraphClassics.StirlingFirstCount.card_perm_numCycles`. The number of cycles is the number of
orbits, `GraphClassics.StirlingFirstCount.numCycles σ`, the number of distinct sets
`{y | σ.SameCycle x y}`. Mathlib defines `Nat.stirlingFirst` by the recursion
`s (n + 1) (k + 1) = n s n (k + 1) + s n k` and describes it in its docstring as "the number of
permutations of `n` elements with exactly `k` disjoint cycles", without a theorem saying so.

## Proof

Mathlib's `Equiv.Perm.decomposeOption` writes a permutation of `Option α` as
`swap none o * optionCongr τ`. For `o = none` the new point is a fixed point, one more cycle.
For `o = some a` it is inserted into the cycle of `a`: projecting `none` to `a` and `some x` to
`x` sends the cycles onto the cycles of `τ` bijectively, so the count is unchanged.
-/

open Finset Equiv Equiv.Perm

namespace GraphClassics.StirlingFirstCount

open Classical in
/-- The number of cycles of `σ`, fixed points included: the number of distinct orbits. -/
noncomputable def numCycles {α : Type*} [Fintype α] (σ : Perm α) : ℕ :=
  #(univ.image fun x => univ.filter fun y => σ.SameCycle x y)

lemma sameCycle_iff_nat {α : Type*} [Finite α] {f : Perm α} {x y : α} :
    f.SameCycle x y ↔ ∃ n : ℕ, (f ^ n) x = y :=
  ⟨SameCycle.exists_nat_pow_eq, fun ⟨n, h⟩ => ⟨n, by simpa using h⟩⟩

/-- Cycle counts agree when a surjection matches the orbits. -/
lemma numCycles_eq_of_surjective {α β : Type*} [Fintype α] [Fintype β] (σ : Perm β)
    (τ : Perm α) (π : β → α) (hπ : Function.Surjective π)
    (h : ∀ p q, σ.SameCycle p q ↔ τ.SameCycle (π p) (π q)) : numCycles σ = numCycles τ := by
  classical
  unfold numCycles
  set F : Finset α → Finset β := fun O => univ.filter fun q => π q ∈ O
  have hF : Function.Injective F := by
    intro O O' hO
    ext x
    obtain ⟨p, rfl⟩ := hπ x
    have := congrArg (p ∈ ·) hO
    simpa [F] using this
  have himg : (univ.image fun p => univ.filter fun q => σ.SameCycle p q) =
      (univ.image fun x => univ.filter fun y => τ.SameCycle x y).image F := by
    rw [image_image]
    ext O
    simp only [mem_image, mem_univ, true_and, Function.comp]
    constructor
    · rintro ⟨p, rfl⟩
      exact ⟨π p, by ext q; simp [F, h]⟩
    · rintro ⟨x, rfl⟩
      obtain ⟨p, rfl⟩ := hπ x
      exact ⟨p, by ext q; simp [F, h]⟩
  rw [himg, card_image_of_injective _ hF]

lemma numCycles_permCongr {α β : Type*} [Fintype α] [Fintype β] (e : α ≃ β) (σ : Perm α) :
    numCycles (e.permCongr σ) = numCycles σ := by
  refine numCycles_eq_of_surjective _ _ e.symm e.symm.surjective fun p q => ?_
  have hpow : ∀ i : ℤ, (e.permCongr σ) ^ i = e.permCongr (σ ^ i) := fun i =>
    (map_zpow e.permCongrHom σ i).symm
  constructor
  · rintro ⟨i, hi⟩
    refine ⟨i, ?_⟩
    rw [hpow, permCongr_apply] at hi
    rw [← hi, symm_apply_apply]
  · rintro ⟨i, hi⟩
    refine ⟨i, ?_⟩
    rw [hpow, permCongr_apply, hi, apply_symm_apply]

lemma optionCongr_pow_apply {α : Type*} (τ : Perm α) (n : ℕ) (x : Option α) :
    ((optionCongr τ : Perm (Option α)) ^ n) x = x.map (τ ^ n) := by
  induction n generalizing x with
  | zero => cases x <;> simp
  | succ n ih =>
    rw [pow_succ, Perm.mul_apply, ih]
    cases x <;> simp [pow_succ]

lemma numCycles_optionCongr {α : Type*} [Fintype α] (τ : Perm α) :
    numCycles (optionCongr τ : Perm (Option α)) = numCycles τ + 1 := by
  classical
  set σ : Perm (Option α) := optionCongr τ
  have hsome : ∀ x y, σ.SameCycle (some x) (some y) ↔ τ.SameCycle x y := by
    intro x y
    simp only [sameCycle_iff_nat, σ, optionCongr_pow_apply, Option.map_some, Option.some.injEq]
  have hnone : ∀ q, σ.SameCycle none q ↔ q = none := by
    intro q
    simp only [sameCycle_iff_nat, σ, optionCongr_pow_apply, Option.map_none]
    exact ⟨fun ⟨_, h⟩ => h.symm, fun h => ⟨0, h.symm⟩⟩
  have hsn : ∀ x, ¬ σ.SameCycle (some x) none := fun x h => by
    simpa using (hnone _).1 h.symm
  have h1 : (univ.filter fun y => σ.SameCycle none y) = {none} := by
    ext q; simp [hnone]
  have h2 : ∀ x, (univ.filter fun y => σ.SameCycle (some x) y) =
      (univ.filter fun y => τ.SameCycle x y).map Function.Embedding.some := by
    intro x
    ext q
    cases q with
    | none => simp [hsn]
    | some y => simp [hsome]
  have himg : (univ.image fun p => univ.filter fun q => σ.SameCycle p q) =
      insert {none} ((univ.image fun x => univ.filter fun y => τ.SameCycle x y).image
        fun O => O.map Function.Embedding.some) := by
    ext O
    simp only [mem_image, mem_insert, mem_univ, true_and]
    constructor
    · rintro ⟨p, rfl⟩
      cases p with
      | none => exact Or.inl h1
      | some x => exact Or.inr ⟨_, ⟨x, rfl⟩, (h2 x).symm⟩
    · rintro (rfl | ⟨_, ⟨x, rfl⟩, rfl⟩)
      · exact ⟨none, h1⟩
      · exact ⟨some x, h2 x⟩
  have hcard := congrArg Finset.card himg
  rw [card_insert_of_notMem, card_image_of_injective _ (map_injective _)] at hcard
  · unfold numCycles
    convert hcard using 3
  · simp only [mem_image, mem_univ, true_and, not_exists]
    rintro O ⟨⟨x, rfl⟩, h⟩
    have : none ∈ (univ.filter fun y => τ.SameCycle x y).map Function.Embedding.some := by
      rw [h]; exact mem_singleton_self _
    simp at this

lemma numCycles_insert {α : Type*} [Fintype α] [DecidableEq α] (τ : Perm α) (a : α) :
    numCycles (swap none (some a) * optionCongr τ : Perm (Option α)) = numCycles τ := by
  set σ : Perm (Option α) := swap none (some a) * optionCongr τ
  let π : Option α → α := fun p => p.elim a id
  have hσ_none : σ none = some a := by simp [σ]
  have hσ_some : ∀ z, σ (some z) = if τ z = a then none else some (τ z) := by
    intro z
    simp only [σ, Perm.mul_apply, optionCongr_apply, Option.map_some]
    split_ifs with h
    · rw [h, swap_apply_right]
    · exact swap_apply_of_ne_of_ne (by simp) (by simpa using h)
  -- one step of `σ` stays in the `τ`-cycle of the projection
  have hstep : ∀ p, τ.SameCycle (π p) (π (σ p)) := by
    intro p
    cases p with
    | none => rw [hσ_none]; exact SameCycle.refl _ _
    | some z =>
      rw [hσ_some]
      split_ifs with h
      · simp only [π, Option.elim_none, Option.elim_some, id]
        rw [← h]; exact sameCycle_apply_right.2 (SameCycle.refl _ _)
      · exact sameCycle_apply_right.2 (SameCycle.refl _ _)
  have hiter : ∀ p (n : ℕ), τ.SameCycle (π p) (π ((σ ^ n) p)) := by
    intro p n
    induction n with
    | zero => exact SameCycle.refl _ _
    | succ n ih => rw [pow_succ', Perm.mul_apply]; exact ih.trans (hstep _)
  -- `σ` reaches `τ z` from `z`
  have hsucc : ∀ z, σ.SameCycle (some z) (some (τ z)) := by
    intro z
    by_cases h : τ z = a
    · have h1 : σ.SameCycle (some z) none := by
        have := sameCycle_apply_right.2 (SameCycle.refl σ (some z))
        rw [hσ_some] at this
        simpa [h] using this
      have h2 : σ.SameCycle none (some a) := by
        have := sameCycle_apply_right.2 (SameCycle.refl σ none)
        rwa [hσ_none] at this
      rw [h]; exact h1.trans h2
    · have := sameCycle_apply_right.2 (SameCycle.refl σ (some z))
      rw [hσ_some] at this
      simpa [h] using this
  have hlift : ∀ x y, τ.SameCycle x y → σ.SameCycle (some x) (some y) := by
    intro x y hxy
    obtain ⟨n, rfl⟩ := sameCycle_iff_nat.1 hxy
    clear hxy
    induction n with
    | zero => exact SameCycle.refl _ _
    | succ n ih => rw [pow_succ', Perm.mul_apply]; exact ih.trans (hsucc _)
  have hproj : ∀ p, σ.SameCycle p (some (π p)) := by
    intro p
    cases p with
    | none =>
      have := sameCycle_apply_right.2 (SameCycle.refl σ none)
      rwa [hσ_none] at this
    | some z => exact SameCycle.refl _ _
  refine numCycles_eq_of_surjective σ τ π (fun x => ⟨some x, rfl⟩) fun p q => ⟨?_, ?_⟩
  · intro hpq
    obtain ⟨n, rfl⟩ := sameCycle_iff_nat.1 hpq
    exact hiter p n
  · intro h
    exact (hproj p).trans ((hlift _ _ h).trans (hproj q).symm)

lemma count_congr {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (e : α ≃ β) (k : ℕ) :
    #(univ.filter fun σ : Perm α => numCycles σ = k) =
      #(univ.filter fun σ : Perm β => numCycles σ = k) :=
  card_equiv e.permCongr fun σ => by simp [numCycles_permCongr]

lemma count_option {α : Type*} [Fintype α] [DecidableEq α] (k : ℕ) :
    #(univ.filter fun σ : Perm (Option α) => numCycles σ = k) =
      #(univ.filter fun τ : Perm α => numCycles τ + 1 = k) +
        Fintype.card α * #(univ.filter fun τ : Perm α => numCycles τ = k) := by
  rw [card_equiv decomposeOption (s := univ.filter fun σ : Perm (Option α) => numCycles σ = k)
    (t := univ.filter fun p : Option α × Perm α =>
    numCycles (decomposeOption.symm p) = k) (fun σ => by simp)]
  rw [card_filter, Fintype.sum_prod_type, Fintype.sum_option]
  simp only [← card_filter]
  congr 1
  · congr 1
    ext τ
    simp only [decomposeOption, Equiv.coe_fn_symm_mk, swap_self, mem_filter, mem_univ, true_and]
    change numCycles (1 * optionCongr τ) = k ↔ _
    rw [one_mul, numCycles_optionCongr]
  · simp only [decomposeOption, Equiv.coe_fn_symm_mk, numCycles_insert, sum_const, card_univ,
      smul_eq_mul]

/-- **The Stirling numbers of the first kind count permutations by cycles**, for `Fin n`. -/
theorem card_perm_fin_numCycles (n k : ℕ) :
    #(univ.filter fun σ : Perm (Fin n) => numCycles σ = k) = n.stirlingFirst k := by
  induction n generalizing k with
  | zero =>
    have h0 : ∀ σ : Perm (Fin 0), numCycles σ = 0 := fun σ => by
      classical
      simp [numCycles]
    rcases k with - | k
    · rw [Nat.stirlingFirst_zero, filter_true_of_mem fun σ _ => h0 σ, card_univ,
        Fintype.card_perm]
      rfl
    · rw [Nat.stirlingFirst_zero_succ, card_eq_zero, filter_eq_empty_iff]
      intro σ _
      rw [h0 σ]
      omega
  | succ n ih =>
    rw [count_congr (finSuccEquiv n), count_option, Fintype.card_fin]
    rcases k with - | k
    · rw [ih 0, Nat.stirlingFirst_succ_zero, card_eq_zero.2 (filter_eq_empty_iff.2
        fun τ _ => by omega)]
      rcases n with - | n
      · simp
      · simp [Nat.stirlingFirst_succ_zero]
    · rw [Nat.stirlingFirst_succ_succ, ih (k + 1), ← ih k, add_comm]
      congr 2

/-- **The Stirling numbers of the first kind count permutations by cycles.** An `n`-element
type has `Nat.stirlingFirst n k` permutations with exactly `k` cycles, fixed points included. -/
theorem card_perm_numCycles (α : Type*) [Fintype α] [DecidableEq α] (k : ℕ) :
    #(univ.filter fun σ : Perm α => numCycles σ = k) =
      (Fintype.card α).stirlingFirst k := by
  rw [count_congr (Fintype.equivFin α), card_perm_fin_numCycles]

end GraphClassics.StirlingFirstCount
