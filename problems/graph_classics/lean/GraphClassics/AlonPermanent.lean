import Mathlib.Combinatorics.Nullstellensatz
import Mathlib.LinearAlgebra.Matrix.Permanent
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.NormNum.Prime

/-!
# Alon's permanent lemma

**Alon (1999), the permanent lemma**: let `A` be an `n × n` matrix over a field `F` with
`per A ≠ 0`. Then for every `b ∈ F^n` and all sets `S_1, …, S_n ⊆ F` with `|S_i| ≥ 2` there is
`x ∈ S_1 × ⋯ × S_n` such that `(A x)_i ≠ b_i` for every `i`.

* `GraphClassics.AlonPermanent.exists_mulVec_ne`: the lemma.
* `GraphClassics.AlonPermanent.coeff_prod_linear`: the coefficient of `x_1 ⋯ x_n` in
  `∏_i ((A x)_i − b_i)` is `per A`.

## Proof

By Alon's Combinatorial Nullstellensatz (Mathlib's `combinatorial_nullstellensatz_exists_eval_nonzero`)
applied to `f = ∏_i (∑_j A_ij X_j − b_i)`, of total degree `n`, at the monomial `X_1 ⋯ X_n`. Its
coefficient there is that of the top homogeneous part `∏_i ∑_j A_ij X_j`, which expands as
`∑_φ ∏_i A_{i φ(i)} X_{φ(i)}` over all maps `φ : [n] → [n]`; the monomial is `X_1 ⋯ X_n` exactly
when `φ` is a bijection, so the coefficient is `per A`.
-/

open Finset MvPolynomial

namespace GraphClassics.AlonPermanent

variable {F : Type*} [Field F] {n : ℕ}

/-- The linear form `∑_j A_ij X_j`. -/
noncomputable def L (A : Matrix (Fin n) (Fin n) F) (i : Fin n) : MvPolynomial (Fin n) F :=
  ∑ j, C (A i j) * X j

/-- The all-ones exponent `X_1 ⋯ X_n`. -/
noncomputable def one : Fin n →₀ ℕ := Finsupp.equivFunOnFinite.symm fun _ => 1

lemma one_apply (i : Fin n) : (one : Fin n →₀ ℕ) i = 1 := rfl

lemma degree_one : (one : Fin n →₀ ℕ).degree = n := by
  rw [Finsupp.degree_eq_sum]
  simp [one_apply]

lemma isHomogeneous_L (A : Matrix (Fin n) (Fin n) F) (i : Fin n) : (L A i).IsHomogeneous 1 :=
  IsHomogeneous.sum _ _ 1 fun j _ => by
    simpa using (isHomogeneous_C (Fin n) (A i j)).mul (isHomogeneous_X F j)

/-- The exponent of `∏_i X_{φ(i)}` is all-ones iff `φ` is a bijection. -/
lemma sum_single_eq_one_iff (φ : Fin n → Fin n) :
    ∑ i, Finsupp.single (φ i) 1 = (one : Fin n →₀ ℕ) ↔ Function.Bijective φ := by
  have happ : ∀ j, (∑ i, Finsupp.single (φ i) 1 : Fin n →₀ ℕ) j = #(univ.filter fun i => φ i = j) := by
    intro j
    rw [Finsupp.finsetSum_apply, card_filter]
    exact sum_congr rfl fun i _ => by rw [Finsupp.single_apply]
  constructor
  · intro h
    have hsurj : Function.Surjective φ := by
      intro j
      have hj := happ j
      rw [h, one_apply] at hj
      obtain ⟨i, hi⟩ := card_pos.1 (by omega : 0 < #(univ.filter fun i => φ i = j))
      exact ⟨i, (mem_filter.1 hi).2⟩
    exact ⟨Finite.injective_iff_surjective.2 hsurj, hsurj⟩
  · intro h
    ext j
    rw [happ, one_apply, card_eq_one]
    obtain ⟨i, hi⟩ := h.2 j
    refine ⟨i, ?_⟩
    ext k
    simp only [mem_filter, mem_univ, true_and, mem_singleton]
    exact ⟨fun hk => h.1 (hk.trans hi.symm), fun hk => hk ▸ hi⟩

/-- The coefficient of `X_1 ⋯ X_n` in `∏_i ∑_j A_ij X_j` is `per A`. -/
lemma coeff_prod_L (A : Matrix (Fin n) (Fin n) F) :
    (∏ i, L A i).coeff one = A.permanent := by
  classical
  have hterm : ∀ φ : Fin n → Fin n, ∏ i, C (A i (φ i)) * (X (φ i) : MvPolynomial (Fin n) F) =
      C (∏ i, A i (φ i)) * monomial (∑ i, Finsupp.single (φ i) 1) 1 := by
    intro φ
    rw [prod_mul_distrib, map_prod, monomial_sum_one]
    rfl
  unfold L
  rw [prod_univ_sum, Fintype.piFinset_univ, ← Matrix.permanent_transpose]
  simp_rw [hterm, coeff_sum, coeff_C_mul, coeff_monomial, sum_single_eq_one_iff, mul_ite, mul_one, mul_zero]
  rw [← sum_filter, Matrix.permanent]
  symm
  refine sum_bij (fun σ _ => ⇑σ) (fun σ _ => mem_filter.2 ⟨mem_univ _, σ.bijective⟩)
    (fun σ _ τ _ h => Equiv.ext (congrFun h)) (fun φ hφ => ?_) (fun σ _ => rfl)
  exact ⟨Equiv.ofBijective φ (mem_filter.1 hφ).2, mem_univ _, rfl⟩

/-- **The top coefficient**: the coefficient of `X_1 ⋯ X_n` in `∏_i (∑_j A_ij X_j − b_i)` is
`per A`. -/
theorem coeff_prod_linear (A : Matrix (Fin n) (Fin n) F) (b : Fin n → F) :
    (∏ i, (L A i - C (b i))).coeff one = A.permanent := by
  classical
  simp_rw [sub_eq_add_neg, ← map_neg]
  rw [prod_add, ← coeff_prod_L A]
  rw [coeff_sum]
  rw [sum_eq_single univ]
  · simp
  · intro T _ hT
    rw [← map_prod, mul_comm, coeff_C_mul]
    have hhom : (∏ i ∈ T, L A i).IsHomogeneous #T := by
      simpa using IsHomogeneous.prod T (fun i => L A i) (fun _ => 1)
        fun i _ => isHomogeneous_L A i
    rw [hhom.coeff_eq_zero, mul_zero]
    rw [degree_one]
    intro h
    exact hT (eq_univ_of_card T (by rw [Fintype.card_fin]; exact h.symm))
  · intro h
    exact absurd (mem_powerset.2 (subset_univ _)) h

lemma totalDegree_L_sub (A : Matrix (Fin n) (Fin n) F) (c : F) (i : Fin n) :
    (L A i - C c).totalDegree ≤ 1 := by
  refine (totalDegree_sub _ _).trans (max_le ?_ (by rw [totalDegree_C]; omega))
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun j _ => ?_)
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, totalDegree_X]

/-- **Alon's permanent lemma** (1999): if `per A ≠ 0`, then for every `b` and all `S_i` with
`|S_i| ≥ 2` there is `x` with `x_i ∈ S_i` and `(A x)_i ≠ b_i` for every `i`. -/
theorem exists_mulVec_ne (A : Matrix (Fin n) (Fin n) F) (hA : A.permanent ≠ 0) (b : Fin n → F)
    (S : Fin n → Finset F) (hS : ∀ i, 2 ≤ #(S i)) :
    ∃ x : Fin n → F, (∀ i, x i ∈ S i) ∧ ∀ i, A.mulVec x i ≠ b i := by
  classical
  set f : MvPolynomial (Fin n) F := ∏ i, (L A i - C (b i)) with hf
  have hcoeff : f.coeff one ≠ 0 := by rw [hf, coeff_prod_linear]; exact hA
  have htot : f.totalDegree = (one : Fin n →₀ ℕ).degree := by
    apply le_antisymm
    · rw [degree_one, hf]
      refine (totalDegree_finsetProd _ _).trans ?_
      have hsum : ∑ i, (L A i - C (b i)).totalDegree ≤ ∑ _i : Fin n, 1 :=
        sum_le_sum fun i _ => totalDegree_L_sub A (b i) i
      simpa using hsum
    · rw [Finsupp.degree_apply]
      exact le_totalDegree (mem_support_iff.2 hcoeff)
  obtain ⟨x, hx, hne⟩ := combinatorial_nullstellensatz_exists_eval_nonzero f one hcoeff htot S
    (fun i => by rw [one_apply]; have := hS i; omega)
  refine ⟨x, hx, fun i => ?_⟩
  rw [hf, eval_prod, prod_ne_zero_iff] at hne
  have := hne i (mem_univ _)
  intro h
  apply this
  simp [L, eval_sub, Matrix.mulVec, dotProduct, ← h]

instance fact_prime_five : Fact (Nat.Prime 5) := ⟨by norm_num⟩

/-- Non-vacuity: `A = J − I` of order 3 over `ZMod 5` has `per A = 2` (the derangements of three
points), so for every `b` some `x ∈ {0, 1}³` has `(A x)_i ≠ b_i` for all `i`. -/
theorem derangement_example (b : Fin 3 → ZMod 5) :
    (Matrix.of ![![0, 1, 1], ![1, 0, 1], ![1, 1, 0]] : Matrix (Fin 3) (Fin 3) (ZMod 5)).permanent = 2 ∧
    ∃ x : Fin 3 → ZMod 5, (∀ i, x i ∈ ({0, 1} : Finset (ZMod 5))) ∧
      ∀ i, (Matrix.of ![![0, 1, 1], ![1, 0, 1], ![1, 1, 0]]).mulVec x i ≠ b i := by
  have hper : (Matrix.of ![![0, 1, 1], ![1, 0, 1], ![1, 1, 0]] :
      Matrix (Fin 3) (Fin 3) (ZMod 5)).permanent = 2 := by
    rw [Matrix.permanent]
    decide +kernel
  have h2 : (2 : ZMod 5) ≠ 0 := by decide
  have hS : ∀ _i : Fin 3, 2 ≤ #({0, 1} : Finset (ZMod 5)) := fun _ => by decide
  obtain ⟨x, hx, hne⟩ := exists_mulVec_ne _ (hper ▸ h2) b (fun _ => {0, 1}) hS
  exact ⟨hper, x, hx, hne⟩

/-- Control: `per A ≠ 0` cannot be dropped. Over `ZMod 2` the all-ones `2 × 2` matrix has
permanent `2 = 0`, and for `b = (0, 1)` every `x ∈ {0, 1}²` has `(A x)_i = b_i` for some `i`. -/
theorem permanent_control :
    (Matrix.of ![![1, 1], ![1, 1]] : Matrix (Fin 2) (Fin 2) (ZMod 2)).permanent = 0 ∧
    ∀ x : Fin 2 → ZMod 2, ∃ i, (Matrix.of ![![1, 1], ![1, 1]]).mulVec x i = ![0, 1] i := by
  refine ⟨by rw [Matrix.permanent]; decide +kernel, fun x => ?_⟩
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply]
  have : ∀ a b : ZMod 2, ∃ i : Fin 2,
      ![![(1 : ZMod 2), 1], ![1, 1]] i 0 * a + ![![(1 : ZMod 2), 1], ![1, 1]] i 1 * b = ![0, 1] i := by
    decide
  exact this (x 0) (x 1)

end GraphClassics.AlonPermanent
