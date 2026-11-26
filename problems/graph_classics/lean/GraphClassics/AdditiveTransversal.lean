import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Combinatorics.Nullstellensatz
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.NormNum.Prime

/-!
# Alon's theorem on additive Latin transversals

**Alon (2000)**: let `p` be a prime, `k < p`, `A ⊆ ℤ/p` a set of `k` residues and `b_1, …, b_k`
any residues (repetitions allowed). Then `A` can be numbered `a_1, …, a_k` so that the sums
`a_1 + b_1, …, a_k + b_k` are pairwise distinct. (This is the case of Snevily's conjecture for
prime cyclic groups with one of the two sets allowed to be a sequence.)

* `GraphClassics.AdditiveTransversal.exists_numbering`: the theorem.
* `GraphClassics.AdditiveTransversal.coeff_sq_det`: over any commutative ring, the coefficient of
  `∏_i X_i^(k−1)` in `∏_{i<j} (X_i − X_j)²` (the squared Vandermonde determinant) is
  `± k!` (`k! · sign(rev)`).

## Proof

By Alon's Combinatorial Nullstellensatz (Mathlib's `combinatorial_nullstellensatz_exists_eval_nonzero`)
applied to `f = ∏_{i<j} (X_i − X_j)(X_i + b_i − X_j − b_j)` with all `S_i = A` and the monomial
`∏_i X_i^(k−1)`, of degree `k(k−1) = deg f`. Each factor is `(X_i − X_j)² + (b_i − b_j)(X_i − X_j)`,
so that coefficient of `f` is that of `∏_{i<j} (X_i − X_j)² = (det V)²`, `V` the Vandermonde matrix
of the variables. Expanding `det V = ∑_σ sign σ ∏_i X_{σ(i)}^i`, the product of the `σ` and `τ` terms
gives the monomial `∏ X_m^(σ⁻¹ m + τ⁻¹ m)`, which is `∏ X_m^(k−1)` iff `τ = σ ∘ rev`; each of the
`k!` such pairs contributes `sign(rev)`. As `k < p`, `k! ≠ 0` in `ℤ/p`.
-/

open Finset MvPolynomial

namespace GraphClassics.AdditiveTransversal

set_option linter.unusedSectionVars false

variable {R : Type*} [CommRing R] [Nontrivial R] {k : ℕ}

/-- The exponent of `∏_i X_{σ(i)}^i`. -/
noncomputable def e (σ : Equiv.Perm (Fin k)) : Fin k →₀ ℕ := ∑ i, Finsupp.single (σ i) (i : ℕ)

/-- The exponent of `∏_i X_i^(k−1)`. -/
noncomputable def top : Fin k →₀ ℕ := Finsupp.equivFunOnFinite.symm fun _ => k - 1

lemma top_apply (m : Fin k) : (top : Fin k →₀ ℕ) m = k - 1 := rfl

lemma e_apply (σ : Equiv.Perm (Fin k)) (m : Fin k) : e σ m = (σ.symm m : ℕ) := by
  rw [e, Finsupp.finsetSum_apply]
  rw [sum_eq_single (σ.symm m)]
  · simp
  · intro i _ hi
    have : σ i ≠ m := fun h => hi (by rw [← h, Equiv.symm_apply_apply])
    simp [this]
  · simp

lemma e_add_e_eq_top_iff (σ τ : Equiv.Perm (Fin k)) :
    e σ + e τ = top ↔ τ = σ * Fin.revPerm := by
  constructor
  · intro h
    ext i
    have hm := congrArg (· (τ i)) h
    simp only [Finsupp.add_apply, e_apply, top_apply, Equiv.symm_apply_apply] at hm
    have hσ : σ.symm (τ i) = Fin.rev i := by
      ext
      rw [Fin.val_rev]
      have := (σ.symm (τ i)).isLt
      omega
    have h2 : σ (Fin.rev i) = τ i := by rw [← hσ, Equiv.apply_symm_apply]
    exact congrArg Fin.val h2.symm
  · rintro rfl
    ext m
    simp only [Finsupp.add_apply, e_apply, top_apply, Equiv.Perm.mul_def, Equiv.symm_trans_apply]
    have hrev : (Fin.revPerm : Equiv.Perm (Fin k)).symm (σ.symm m) = Fin.rev (σ.symm m) := by
      rw [Fin.revPerm_symm]; rfl
    rw [hrev, Fin.val_rev]
    have := (σ.symm m).isLt
    omega

/-- The Vandermonde determinant of the variables as a signed sum of monomials. -/
lemma det_vandermonde_X :
    (Matrix.vandermonde (fun i => (X i : MvPolynomial (Fin k) R))).det =
      ∑ σ : Equiv.Perm (Fin k), C (((Equiv.Perm.sign σ : ℤ) : R)) * monomial (e σ) 1 := by
  rw [Matrix.det_apply']
  refine sum_congr rfl fun σ _ => ?_
  rw [map_intCast]
  congr 1
  simp only [Matrix.vandermonde_apply, X_pow_eq_monomial]
  rw [e, monomial_sum_one]

/-- **The squared Vandermonde coefficient**: the coefficient of `∏_i X_i^(k−1)` in `(det V)²` is
`k! · sign(rev)`. -/
theorem coeff_sq_det :
    ((Matrix.vandermonde (fun i => (X i : MvPolynomial (Fin k) R))).det ^ 2).coeff top =
      (k.factorial : R) * ((Equiv.Perm.sign (Fin.revPerm : Equiv.Perm (Fin k)) : ℤ) : R) := by
  classical
  rw [det_vandermonde_X, sq, sum_mul_sum, coeff_sum]
  simp_rw [coeff_sum]
  have hterm : ∀ σ τ : Equiv.Perm (Fin k),
      (C (((Equiv.Perm.sign σ : ℤ) : R)) * monomial (e σ) 1 *
        (C (((Equiv.Perm.sign τ : ℤ) : R)) * monomial (e τ) 1)).coeff top =
      if τ = σ * Fin.revPerm then
        ((Equiv.Perm.sign σ : ℤ) : R) * ((Equiv.Perm.sign τ : ℤ) : R) else 0 := by
    intro σ τ
    rw [show C (((Equiv.Perm.sign σ : ℤ) : R)) * monomial (e σ) 1 *
        (C (((Equiv.Perm.sign τ : ℤ) : R)) * monomial (e τ) 1) =
        monomial (e σ + e τ) (((Equiv.Perm.sign σ : ℤ) : R) * ((Equiv.Perm.sign τ : ℤ) : R)) by
      rw [C_mul_monomial, C_mul_monomial, monomial_mul_monomial]; simp]
    rw [coeff_monomial]
    simp only [e_add_e_eq_top_iff]
  simp only [hterm, sum_ite_eq', mem_univ, ↓reduceIte]
  have hs : ∀ σ : Equiv.Perm (Fin k), ((Equiv.Perm.sign σ : ℤ) : R) *
      ((Equiv.Perm.sign (σ * Fin.revPerm) : ℤ) : R) =
      ((Equiv.Perm.sign (Fin.revPerm : Equiv.Perm (Fin k)) : ℤ) : R) := by
    intro σ
    rw [← Int.cast_mul, ← Units.val_mul, Equiv.Perm.sign_mul, ← mul_assoc, Int.units_mul_self,
      one_mul]
  simp_rw [hs, sum_const, card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]

/-- The ordered pairs `i < j`. -/
def pairs (k : ℕ) : Finset (Σ _ : Fin k, Fin k) := univ.sigma fun i => Ioi i

lemma two_mul_card_pairs : 2 * #(pairs k) = k * (k - 1) := by
  rw [pairs, card_sigma]
  simp_rw [Fin.card_Ioi]
  rw [Fin.sum_univ_eq_sum_range (fun i => k - 1 - i) k]
  have h := sum_range_reflect (fun i => i) k
  rw [h, mul_comm, sum_range_id_mul_two]

/-- `(det V)² = ∏_{i<j} (X_i − X_j)²`. -/
lemma sq_det_eq_prod :
    (Matrix.vandermonde (fun i => (X i : MvPolynomial (Fin k) R))).det ^ 2 =
      ∏ q ∈ pairs k, (X q.1 - X q.2) ^ 2 := by
  rw [Matrix.det_vandermonde, pairs, prod_sigma, ← prod_pow]
  refine prod_congr rfl fun i _ => ?_
  rw [← prod_pow]
  exact prod_congr rfl fun j _ => by ring

/-- Lower-order perturbations: if each `u_q` has total degree at most 2 and each `v_q` at most 1,
then `∏ (u_q + v_q) − ∏ u_q` has total degree below `2 |s|` (for nonempty `s`). -/
lemma totalDegree_prod_sub {ι σ : Type*} [DecidableEq ι] (s : Finset ι)
    (u v : ι → MvPolynomial σ R) (hu : ∀ q, (u q).totalDegree ≤ 2)
    (hv : ∀ q, (v q).totalDegree ≤ 1) :
    (∏ q ∈ s, (u q + v q)).totalDegree ≤ 2 * #s ∧
      (s.Nonempty → (∏ q ∈ s, (u q + v q) - ∏ q ∈ s, u q).totalDegree < 2 * #s) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    obtain ⟨ih1, ih2⟩ := ih
    have huv : (u a + v a).totalDegree ≤ 2 :=
      (totalDegree_add _ _).trans (max_le (hu a) ((hv a).trans (by omega)))
    rw [prod_insert ha, prod_insert ha, card_insert_of_notMem ha]
    refine ⟨(totalDegree_mul _ _).trans (by omega), fun _ => ?_⟩
    rw [show (u a + v a) * ∏ q ∈ s, (u q + v q) - u a * ∏ q ∈ s, u q =
      u a * (∏ q ∈ s, (u q + v q) - ∏ q ∈ s, u q) + v a * ∏ q ∈ s, (u q + v q) by ring]
    refine lt_of_le_of_lt (totalDegree_add _ _) (max_lt ?_ ?_)
    · rcases s.eq_empty_or_nonempty with rfl | hs
      · simp
      · exact lt_of_le_of_lt (totalDegree_mul _ _) (by have := ih2 hs; have := hu a; omega)
    · exact lt_of_le_of_lt (totalDegree_mul _ _) (by have := hv a; omega)

lemma coeff_prod_add {ι σ : Type*} [DecidableEq ι] (s : Finset ι)
    (u v : ι → MvPolynomial σ R) (hu : ∀ q, (u q).totalDegree ≤ 2)
    (hv : ∀ q, (v q).totalDegree ≤ 1) (t : σ →₀ ℕ) (ht : t.degree = 2 * #s) :
    (∏ q ∈ s, (u q + v q)).coeff t = (∏ q ∈ s, u q).coeff t := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp
  · have h := (totalDegree_prod_sub s u v hu hv).2 hs
    rw [← sub_eq_zero, ← coeff_sub, coeff_eq_zero_of_totalDegree_lt]
    rw [← Finsupp.degree_apply, ht]
    exact h

/-- The square part of a factor. -/
noncomputable def u (q : Σ _ : Fin k, Fin k) : MvPolynomial (Fin k) R := (X q.1 - X q.2) ^ 2

/-- The lower-order part of a factor. -/
noncomputable def v (b : Fin k → R) (q : Σ _ : Fin k, Fin k) : MvPolynomial (Fin k) R :=
  C (b q.1 - b q.2) * (X q.1 - X q.2)

lemma totalDegree_X_sub_X (i j : Fin k) : (X i - X j : MvPolynomial (Fin k) R).totalDegree ≤ 1 :=
  (totalDegree_sub _ _).trans (by rw [totalDegree_X, totalDegree_X, max_self])

lemma totalDegree_u (q : Σ _ : Fin k, Fin k) : (u (R := R) q).totalDegree ≤ 2 :=
  (totalDegree_pow _ _).trans (by have := totalDegree_X_sub_X (R := R) q.1 q.2; omega)

lemma totalDegree_v (b : Fin k → R) (q : Σ _ : Fin k, Fin k) : (v b q).totalDegree ≤ 1 :=
  (totalDegree_mul _ _).trans (by rw [totalDegree_C]; have := totalDegree_X_sub_X (R := R) q.1 q.2; omega)

/-- **The coefficient**: in `f = ∏_{i<j} (X_i − X_j)(X_i + b_i − X_j − b_j)` the monomial
`∏ X_i^(k−1)` has coefficient `k! · sign(rev)`. -/
theorem coeff_f (b : Fin k → R) :
    (∏ q ∈ pairs k, (u q + v b q)).coeff top =
      (k.factorial : R) * ((Equiv.Perm.sign (Fin.revPerm : Equiv.Perm (Fin k)) : ℤ) : R) := by
  classical
  have ht : (top : Fin k →₀ ℕ).degree = 2 * #(pairs k) := by
    rw [two_mul_card_pairs, Finsupp.degree_eq_sum]
    simp [top_apply]
  rw [coeff_prod_add _ _ _ totalDegree_u (totalDegree_v b) _ ht, ← coeff_sq_det, sq_det_eq_prod]
  rfl

/-- **Alon's theorem** (2000): for a prime `p`, `k < p`, a set `A` of `k` residues mod `p` and any
`b_1, …, b_k`, there is a numbering `a_1, …, a_k` of `A` (an injective `a` with values in `A`) with
the sums `a_i + b_i` pairwise distinct. -/
theorem exists_numbering {p : ℕ} [Fact p.Prime] (hk : k < p) (A : Finset (ZMod p)) (hA : #A = k)
    (b : Fin k → ZMod p) :
    ∃ a : Fin k → ZMod p, (∀ i, a i ∈ A) ∧ Function.Injective a ∧
      Function.Injective fun i => a i + b i := by
  classical
  set f : MvPolynomial (Fin k) (ZMod p) := ∏ q ∈ pairs k, (u q + v b q) with hf
  have hcoeff : f.coeff top ≠ 0 := by
    rw [hf, coeff_f]
    refine mul_ne_zero ?_ ?_
    · rw [Ne, ZMod.natCast_eq_zero_iff, (Fact.out : p.Prime).dvd_factorial]
      omega
    · rcases Int.units_eq_one_or (Equiv.Perm.sign (Fin.revPerm : Equiv.Perm (Fin k))) with h | h <;>
        rw [h] <;> simp
  have hdeg : (top : Fin k →₀ ℕ).degree = 2 * #(pairs k) := by
    rw [two_mul_card_pairs, Finsupp.degree_eq_sum]
    simp [top_apply]
  have htot : f.totalDegree = (top : Fin k →₀ ℕ).degree := by
    apply le_antisymm
    · rw [hdeg]
      exact ((totalDegree_prod_sub (pairs k) u (v b) totalDegree_u (totalDegree_v b)).1)
    · rw [Finsupp.degree_apply]
      exact le_totalDegree (mem_support_iff.2 hcoeff)
  obtain ⟨x, hx, hne⟩ := combinatorial_nullstellensatz_exists_eval_nonzero f top hcoeff htot
    (fun _ => A) (fun i => by rw [top_apply, hA]; have := i.isLt; omega)
  rw [hf, eval_prod, prod_ne_zero_iff] at hne
  have hpair : ∀ i j : Fin k, i < j → x i ≠ x j ∧ x i + b i ≠ x j + b j := by
    intro i j hij
    have h := hne ⟨i, j⟩ (by simp [pairs, hij])
    have he : eval x (u ⟨i, j⟩ + v b ⟨i, j⟩) = (x i - x j) * (x i + b i - (x j + b j)) := by
      simp [u, v]; ring
    rw [he, mul_ne_zero_iff, sub_ne_zero, sub_ne_zero] at h
    exact h
  refine ⟨x, hx, fun i j hij => ?_, fun i j hij => ?_⟩
  · by_contra hne'
    rcases lt_or_gt_of_ne hne' with h | h
    · exact (hpair i j h).1 hij
    · exact (hpair j i h).1 hij.symm
  · by_contra hne'
    rcases lt_or_gt_of_ne hne' with h | h
    · exact (hpair i j h).2 hij
    · exact (hpair j i h).2 hij.symm

instance fact_prime_three : Fact (Nat.Prime 3) := ⟨by norm_num⟩

/-- Non-vacuity: in `ℤ/3` with `A = {0, 1}` and `b = (1, 0)`, the numbering `(0, 1)` gives equal
sums `1, 1`, while a good numbering exists (it is `(1, 0)`, with sums `2, 0`). -/
theorem example_three :
    ¬ Function.Injective (fun i => (![0, 1] : Fin 2 → ZMod 3) i + ![1, 0] i) ∧
    ∃ a : Fin 2 → ZMod 3, (∀ i, a i ∈ ({0, 1} : Finset (ZMod 3))) ∧ Function.Injective a ∧
      Function.Injective fun i => a i + (![1, 0] : Fin 2 → ZMod 3) i :=
  ⟨by decide, exists_numbering (by norm_num) _ (by decide) _⟩

/-- Control: `k < p` cannot be dropped. In `ℤ/2` with `A = {0, 1}` (`k = p = 2`) and `b = (1, 0)`,
no numbering of `A` has distinct sums. -/
theorem prime_control :
    ∀ a : Fin 2 → ZMod 2, (∀ i, a i ∈ ({0, 1} : Finset (ZMod 2))) → Function.Injective a →
      ¬ Function.Injective fun i => a i + (![1, 0] : Fin 2 → ZMod 2) i := by
  decide

end GraphClassics.AdditiveTransversal
