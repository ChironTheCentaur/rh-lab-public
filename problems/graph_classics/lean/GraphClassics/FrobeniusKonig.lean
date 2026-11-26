import Mathlib.Combinatorics.Hall.Basic
import Mathlib.Data.Fintype.Perm
import Mathlib.Algebra.BigOperators.Fin

/-!
# The Frobenius–König theorem

An `n × n` matrix with entries in `ℕ` has permanent zero exactly when it has an all-zero `r × s`
submatrix with `r + s = n + 1` (Frobenius 1917, König 1915): `GraphClassics.frobenius_konig`.

The permanent is written out as `∑ σ : Equiv.Perm n, ∏ i, M (σ i) i`, which is the body of
Mathlib's `Matrix.permanent` (`Mathlib/LinearAlgebra/Matrix/Permanent.lean`) verbatim; that module
is not imported, so that no further Mathlib modules have to be built.

## Proof

Over `ℕ` the permanent vanishes iff every permutation meets a zero entry. If some permutation
`σ` meets none, the columns `J` of a zero block are sent by `σ` outside its rows `I`, so
`|J| ≤ n - |I|`. Otherwise Hall's theorem fails for columns against the rows where they are nonzero:
a set `J` of columns has fewer than `|J|` such rows, and the other rows, at least `n + 1 - |J|` of
them, are zero on `J`.
-/

open Finset

/-- **The Frobenius–König theorem**: an `n × n` matrix over `ℕ` has permanent zero iff it has an
all-zero `I × J` block with `|I| + |J| = n + 1`. -/
theorem GraphClassics.frobenius_konig {n : Type*} [Fintype n] [DecidableEq n] (M : n → n → ℕ) :
    ∑ σ : Equiv.Perm n, ∏ i, M (σ i) i = 0 ↔
      ∃ I J : Finset n, #I + #J = Fintype.card n + 1 ∧ ∀ i ∈ I, ∀ j ∈ J, M i j = 0 := by
  have hperm : ∑ σ : Equiv.Perm n, ∏ i, M (σ i) i = 0 ↔ ∀ σ : Equiv.Perm n, ∃ j, M (σ j) j = 0 := by
    simp [sum_eq_zero_iff, prod_eq_zero_iff]
  rw [hperm]
  constructor
  · intro h
    have hno : ¬ ∃ f : n → n, Function.Injective f ∧ ∀ j, M (f j) j ≠ 0 := by
      rintro ⟨f, hf, hfM⟩
      obtain ⟨j, hj⟩ := h (Equiv.ofBijective f hf.bijective_of_finite)
      exact hfM j hj
    rw [← Fintype.all_card_le_filter_rel_iff_exists_injective (fun j i => M i j ≠ 0)] at hno
    push Not at hno
    obtain ⟨J, hJ⟩ := hno
    set R := (univ : Finset n).filter (fun i => ∃ j ∈ J, M i j ≠ 0)
    have hRc : Fintype.card n + 1 - #J ≤ #Rᶜ := by
      rw [card_compl]; have := card_le_univ J; omega
    obtain ⟨I, hIR, hI⟩ := exists_subset_card_eq hRc
    refine ⟨I, J, ?_, fun i hi j hj => ?_⟩
    · have := card_le_univ J; have := card_le_univ R; rw [hI]; omega
    · by_contra hM
      exact (mem_compl.1 (hIR hi)) (mem_filter.2 ⟨mem_univ _, j, hj, hM⟩)
  · rintro ⟨I, J, hIJ, hzero⟩ σ
    by_contra hσ
    push Not at hσ
    have hsub : J.map σ.toEmbedding ⊆ Iᶜ := fun x hx => by
      obtain ⟨j, hj, rfl⟩ := mem_map.1 hx
      exact mem_compl.2 fun hi => hσ j (hzero _ hi j hj)
    have := card_le_card hsub
    rw [card_map, card_compl] at this
    have := card_le_univ I
    omega
