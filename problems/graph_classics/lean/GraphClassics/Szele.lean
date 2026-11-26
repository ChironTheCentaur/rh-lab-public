import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Pi
import Mathlib.Order.Fin.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Szele's theorem

For every `n ≥ 1` some tournament on `n` vertices has at least `n! / 2^(n-1)` Hamiltonian paths
(Szele 1943): `GraphClassics.Szele.exists_tournament_factorial_le_two_pow_mul_card_hamiltonian`.

The vertices are `Fin (m + 1)`, and a Hamiltonian path is a permutation `σ` with
`R (σ i) (σ (i + 1))` for every `i < m`.

## Proof

Orient each pair `x < y` by a bit of `o : Fin (m+1) × Fin (m+1) → Bool` (only the bits at
`(x, y)` with `x < y` matter). A fixed permutation is a Hamiltonian path exactly when the `m`
distinct bits at its consecutive pairs take prescribed values, which holds for a `2^(-m)`
fraction of all `o`. Summing over permutations, the average number of Hamiltonian paths is
`(m+1)! / 2^m`, so some `o` reaches it.
-/

open Finset

namespace GraphClassics.Szele

/-- Assignments `o : α → Bool` with prescribed values on `K` make up a `2^(-|K|)` fraction. -/
lemma card_filter_mul_two_pow {α : Type*} [Fintype α] [DecidableEq α] (K : Finset α)
    (g : α → Bool) :
    #(univ.filter fun o : α → Bool => ∀ a ∈ K, o a = g a) * 2 ^ #K = 2 ^ Fintype.card α := by
  have e : {o : α → Bool // ∀ a ∈ K, o a = g a} ≃ ({a // a ∉ K} → Bool) :=
    { toFun := fun o a => o.1 a.1
      invFun := fun f => ⟨fun a => if h : a ∈ K then g a else f ⟨a, h⟩, fun a ha => by simp [ha]⟩
      left_inv := fun o => by
        ext a
        by_cases h : a ∈ K
        · simp [h, o.2 a h]
        · simp [h]
      right_inv := fun f => by
        funext ⟨a, h⟩
        simp [h] }
  rw [← Fintype.card_subtype, Fintype.card_congr e, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_subtype_compl, Fintype.card_coe, ← pow_add,
    Nat.sub_add_cancel (card_le_univ K)]

variable {m : ℕ}

/-- The pair `{x, y}` in increasing order. -/
def key (x y : Fin (m + 1)) : Fin (m + 1) × Fin (m + 1) := (min x y, max x y)

/-- The tournament given by the orientation bits `o`. -/
def T (o : Fin (m + 1) × Fin (m + 1) → Bool) (x y : Fin (m + 1)) : Prop :=
  x ≠ y ∧ o (key x y) = decide (x < y)

lemma key_comm (x y : Fin (m + 1)) : key x y = key y x := by
  simp [key, min_comm, max_comm]

lemma key_eq {x y x' y' : Fin (m + 1)} (h : key x y = key x' y') :
    (x = x' ∧ y = y') ∨ (x = y' ∧ y = x') := by
  simp only [key, Prod.mk.injEq] at h
  obtain ⟨h1, h2⟩ := h
  rcases le_total x y with hxy | hxy <;> rcases le_total x' y' with hxy' | hxy'
  · rw [min_eq_left hxy, min_eq_left hxy'] at h1
    rw [max_eq_right hxy, max_eq_right hxy'] at h2
    exact Or.inl ⟨h1, h2⟩
  · rw [min_eq_left hxy, min_eq_right hxy'] at h1
    rw [max_eq_right hxy, max_eq_left hxy'] at h2
    exact Or.inr ⟨h1, h2⟩
  · rw [min_eq_right hxy, min_eq_left hxy'] at h1
    rw [max_eq_left hxy, max_eq_right hxy'] at h2
    exact Or.inr ⟨h2, h1⟩
  · rw [min_eq_right hxy, min_eq_right hxy'] at h1
    rw [max_eq_left hxy, max_eq_left hxy'] at h2
    exact Or.inl ⟨h2, h1⟩

lemma T_tot (o : Fin (m + 1) × Fin (m + 1) → Bool) (x y : Fin (m + 1)) (hxy : x ≠ y) :
    T o x y ∨ T o y x := by
  unfold T
  rw [key_comm y x]
  rcases lt_or_gt_of_ne hxy with h | h
  · cases ho : o (key x y) <;> simp [hxy, hxy.symm, h, h.not_gt]
  · cases ho : o (key x y) <;> simp [hxy, hxy.symm, h, h.not_gt]

lemma T_asym (o : Fin (m + 1) × Fin (m + 1) → Bool) (x y : Fin (m + 1)) :
    T o x y → ¬ T o y x := by
  rintro ⟨hxy, h1⟩ ⟨-, h2⟩
  rw [key_comm y x, h1] at h2
  rcases lt_or_gt_of_ne hxy with h | h
  · simp [h, h.not_gt] at h2
  · simp [h, h.not_gt] at h2

/-- The bits a permutation needs, read off the positions of the two ends. -/
def need (σ : Equiv.Perm (Fin (m + 1))) (a : Fin (m + 1) × Fin (m + 1)) : Bool :=
  decide (σ.symm a.1 < σ.symm a.2)

/-- The keys of the consecutive pairs of `σ`. -/
def keys (σ : Equiv.Perm (Fin (m + 1))) : Finset (Fin (m + 1) × Fin (m + 1)) :=
  univ.image fun i : Fin m => key (σ i.castSucc) (σ i.succ)

lemma need_key (σ : Equiv.Perm (Fin (m + 1))) (i : Fin m) :
    need σ (key (σ i.castSucc) (σ i.succ)) = decide (σ i.castSucc < σ i.succ) := by
  unfold need key
  have hlt : i.castSucc < i.succ := i.castSucc_lt_succ
  rcases le_total (σ i.castSucc) (σ i.succ) with h | h
  · rw [min_eq_left h, max_eq_right h]
    simp only [Equiv.symm_apply_apply, hlt, decide_true]
    have hne : σ i.castSucc ≠ σ i.succ := fun he => hlt.ne (σ.injective he)
    simp [lt_of_le_of_ne h hne]
  · rw [min_eq_right h, max_eq_left h]
    simp only [Equiv.symm_apply_apply, hlt.not_gt, decide_false]
    simp [h.not_gt]

lemma card_keys (σ : Equiv.Perm (Fin (m + 1))) : #(keys σ) = m := by
  rw [keys, card_image_of_injective, card_univ, Fintype.card_fin]
  intro i j hij
  rcases key_eq hij with ⟨h1, -⟩ | ⟨h1, h2⟩
  · exact Fin.castSucc_injective _ (σ.injective h1)
  · have h1' := congrArg Fin.val (σ.injective h1)
    have h2' := congrArg Fin.val (σ.injective h2)
    simp only [Fin.val_castSucc, Fin.val_succ] at h1' h2'
    omega

lemma isPath_iff (σ : Equiv.Perm (Fin (m + 1))) (o : Fin (m + 1) × Fin (m + 1) → Bool) :
    (∀ i : Fin m, T o (σ i.castSucc) (σ i.succ)) ↔ ∀ a ∈ keys σ, o a = need σ a := by
  constructor
  · intro h a ha
    obtain ⟨i, -, rfl⟩ := mem_image.1 ha
    rw [need_key]
    exact (h i).2
  · intro h i
    refine ⟨fun he => (i.castSucc_lt_succ).ne (σ.injective he), ?_⟩
    rw [h _ (mem_image_of_mem _ (mem_univ i)), need_key]

/-- **Szele's theorem.** Some tournament on `m + 1` vertices has at least `(m + 1)! / 2^m`
Hamiltonian paths. -/
theorem exists_tournament_factorial_le_two_pow_mul_card_hamiltonian (m : ℕ) :
    ∃ R : Fin (m + 1) → Fin (m + 1) → Prop, (∀ x, ¬ R x x) ∧
      (∀ x y, x ≠ y → R x y ∨ R y x) ∧ (∀ x y, R x y → ¬ R y x) ∧
      (m + 1).factorial ≤
        2 ^ m *
          Nat.card {σ : Equiv.Perm (Fin (m + 1)) // ∀ i : Fin m, R (σ i.castSucc) (σ i.succ)} := by
  classical
  set N := Fintype.card (Fin (m + 1) × Fin (m + 1))
  -- each permutation is a path for the same number of orientations
  have hper : ∀ σ : Equiv.Perm (Fin (m + 1)),
      #(univ.filter fun o => ∀ i : Fin m, T o (σ i.castSucc) (σ i.succ)) * 2 ^ m = 2 ^ N := by
    intro σ
    simp_rw [isPath_iff]
    have := card_filter_mul_two_pow (keys σ) (need σ)
    rwa [card_keys] at this
  have hsum : ∑ o : Fin (m + 1) × Fin (m + 1) → Bool, (m + 1).factorial ≤
      ∑ o : Fin (m + 1) × Fin (m + 1) → Bool,
        #(univ.filter fun σ : Equiv.Perm (Fin (m + 1)) =>
          ∀ i : Fin m, T o (σ i.castSucc) (σ i.succ)) * 2 ^ m := by
    rw [← sum_mul]
    simp_rw [card_filter]
    rw [sum_comm, sum_mul]
    simp_rw [← card_filter, hper, sum_const, card_univ, Fintype.card_perm, Fintype.card_fin,
      Fintype.card_fun, Fintype.card_bool]
    change 2 ^ N * _ ≤ _ * 2 ^ N
    rw [mul_comm]
  obtain ⟨o, -, ho⟩ := exists_le_of_sum_le univ_nonempty hsum
  refine ⟨T o, fun x hx => hx.1 rfl, T_tot o, T_asym o, ?_⟩
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, mul_comm]
  exact ho

end GraphClassics.Szele
