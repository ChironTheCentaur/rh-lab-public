import Mathlib.FieldTheory.ChevalleyWarning
import Mathlib.Algebra.Field.ZMod

/-!
# The Davenport constant of `(ℤ/p)^d` (Olson 1969, van Emde Boas–Kruyswijk 1967)

* `GraphClassics.OlsonDavenport.exists_ne_zero_common_zero`: Chevalley–Warning in the form used
  for combinatorics: polynomials over `ℤ/p` vanishing at `0`, with total degrees adding up to less
  than the number of variables, have a common nonzero zero.
* `GraphClassics.OlsonDavenport.exists_zero_sum`: any family of more than `d (p - 1)` vectors in
  `(ℤ/p)^d` has a nonempty subfamily summing to zero.
* `GraphClassics.OlsonDavenport.not_exists_zero_sum`: the `d (p - 1)` vectors made of `p - 1`
  copies of each unit vector have no nonempty zero-sum subfamily.
* `GraphClassics.OlsonDavenport.davenport_zmod_pow`: together, the Davenport constant of `(ℤ/p)^d`
  is `d (p - 1) + 1`.

## Proof

For vectors `a_i`, the `d` polynomials `Σ_i a_i j x_i ^ (p - 1)` have total degree at most
`p - 1` each and vanish at `0`; with more than `d (p - 1)` variables, Chevalley–Warning gives a
nonzero common zero `x`, and by Fermat the indices with `x_i ≠ 0` form a zero-sum subfamily.
-/

open Finset MvPolynomial

namespace GraphClassics.OlsonDavenport

variable {p : ℕ} [Fact p.Prime]

/-- **Chevalley–Warning**, nonzero-solution form over `ℤ/p`. -/
theorem exists_ne_zero_common_zero {σ ι : Type*} [Fintype σ] [DecidableEq σ] [Fintype ι]
    (f : ι → MvPolynomial σ (ZMod p)) (h0 : ∀ i, eval 0 (f i) = 0)
    (h : (∑ i, (f i).totalDegree) < Fintype.card σ) :
    ∃ x : σ → ZMod p, x ≠ 0 ∧ ∀ i, eval x (f i) = 0 := by
  classical
  have hdvd := char_dvd_card_solutions_of_fintype_sum_lt (K := ZMod p) p h
  by_contra! hcon
  have hle : Fintype.card {x : σ → ZMod p // ∀ i, eval x (f i) = 0} ≤ 1 := by
    rw [Fintype.card_le_one_iff]
    intro a b
    apply Subtype.ext
    by_cases ha : a.1 = 0
    · by_cases hb : b.1 = 0
      · rw [ha, hb]
      · obtain ⟨i, hi⟩ := hcon b.1 hb; exact absurd (b.2 i) hi
    · obtain ⟨i, hi⟩ := hcon a.1 ha; exact absurd (a.2 i) hi
  have hpos : 0 < Fintype.card {x : σ → ZMod p // ∀ i, eval x (f i) = 0} :=
    Fintype.card_pos_iff.2 ⟨⟨0, h0⟩⟩
  have := Nat.le_of_dvd hpos hdvd
  have := (Fact.out : p.Prime).two_le
  omega

/-- **Olson / van Emde Boas–Kruyswijk**: more than `d (p - 1)` vectors in `(ℤ/p)^d` have a
nonempty subfamily summing to zero. -/
theorem exists_zero_sum {ι : Type*} [Fintype ι] [DecidableEq ι] (d : ℕ)
    (a : ι → Fin d → ZMod p) (h : d * (p - 1) < Fintype.card ι) :
    ∃ s : Finset ι, s.Nonempty ∧ ∑ i ∈ s, a i = 0 := by
  classical
  have hp1 : p - 1 ≠ 0 := by have := (Fact.out : p.Prime).two_le; omega
  let f : Fin d → MvPolynomial ι (ZMod p) := fun j => ∑ i, C (a i j) * X i ^ (p - 1)
  have hdeg : ∀ j, (f j).totalDegree ≤ p - 1 := fun j =>
    totalDegree_finsetSum_le fun i _ =>
      (totalDegree_mul _ _).trans (by rw [totalDegree_C, totalDegree_X_pow, zero_add])
  have hsum : (∑ j, (f j).totalDegree) < Fintype.card ι := by
    calc (∑ j, (f j).totalDegree) ≤ ∑ _j : Fin d, (p - 1) := sum_le_sum fun j _ => hdeg j
      _ = d * (p - 1) := by simp
      _ < Fintype.card ι := h
  have heval : ∀ (x : ι → ZMod p) j,
      eval x (f j) = ∑ i ∈ univ.filter (fun i => x i ≠ 0), a i j := by
    intro x j
    simp only [f, map_sum, map_mul, eval_C, map_pow, eval_X]
    rw [sum_filter]
    refine sum_congr rfl fun i _ => ?_
    by_cases hx : x i = 0 <;> simp [hx, zero_pow hp1, ZMod.pow_card_sub_one_eq_one]
  obtain ⟨x, hx0, hx⟩ := exists_ne_zero_common_zero f
    (fun j => by rw [heval]; simp) hsum
  refine ⟨univ.filter fun i => x i ≠ 0, ?_, ?_⟩
  · obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := by
      by_contra! h; exact hx0 (funext h)
    exact ⟨i, mem_filter.2 ⟨mem_univ _, hi⟩⟩
  · funext j
    rw [Finset.sum_apply, ← heval]
    exact hx j

/-- The `d (p - 1)` vectors `e_j` (each unit vector `p - 1` times) have no nonempty zero-sum
subfamily. -/
theorem not_exists_zero_sum (d : ℕ) :
    ¬ ∃ s : Finset (Fin d × Fin (p - 1)), s.Nonempty ∧
      ∑ x ∈ s, (Pi.single x.1 1 : Fin d → ZMod p) = 0 := by
  classical
  rintro ⟨s, ⟨⟨j, k⟩, hjk⟩, hs⟩
  have h := congrFun hs j
  rw [Finset.sum_apply, Pi.zero_apply] at h
  have hcount : ∑ x ∈ s, (Pi.single x.1 1 : Fin d → ZMod p) j = (#{x ∈ s | x.1 = j} : ZMod p) := by
    rw [natCast_card_filter]
    refine sum_congr rfl fun x _ => ?_
    by_cases hx : x.1 = j
    · subst hx; simp
    · simp [Ne.symm hx, hx]
  rw [hcount, ZMod.natCast_eq_zero_iff] at h
  have hpos : 0 < #{x ∈ s | x.1 = j} := card_pos.2 ⟨(j, k), mem_filter.2 ⟨hjk, rfl⟩⟩
  have hle : #{x ∈ s | x.1 = j} ≤ p - 1 := by
    calc #{x ∈ s | x.1 = j} ≤ #((univ : Finset (Fin (p - 1))).image fun k => (j, k)) := by
          refine card_le_card fun x hx => ?_
          rw [mem_filter] at hx
          exact mem_image.2 ⟨x.2, mem_univ _, by rw [← hx.2]⟩
      _ ≤ p - 1 := card_image_le.trans (by simp)
  have := Nat.le_of_dvd hpos h
  omega

/-- **The Davenport constant of `(ℤ/p)^d` is `d (p - 1) + 1`.** -/
theorem davenport_zmod_pow (d : ℕ) :
    (∀ (ι : Type) [Fintype ι] [DecidableEq ι] (a : ι → Fin d → ZMod p),
      d * (p - 1) + 1 ≤ Fintype.card ι → ∃ s : Finset ι, s.Nonempty ∧ ∑ i ∈ s, a i = 0) ∧
    ∃ a : Fin d × Fin (p - 1) → Fin d → ZMod p, Fintype.card (Fin d × Fin (p - 1)) = d * (p - 1) ∧
      ¬ ∃ s : Finset (Fin d × Fin (p - 1)), s.Nonempty ∧ ∑ i ∈ s, a i = 0 :=
  ⟨fun ι _ _ a h => exists_zero_sum d a h,
    ⟨fun x => Pi.single x.1 1, by simp, not_exists_zero_sum d⟩⟩

end GraphClassics.OlsonDavenport
