import Mathlib

/-!
# `det (gcd(i, j))_{1 ≤ i, j ≤ n} = φ(1) φ(2) ⋯ φ(n)`

`det_gcd_matrix`: for every natural `n`, the `n × n` integer matrix with entries `gcd(i, j)`,
`1 ≤ i, j ≤ n` (indexed by `Fin n` as `i + 1`, `j + 1`), has determinant `∏_{k = 1}^{n} φ(k)`.

Proof. `gcd(a, b) = ∑_{k ∣ a, k ∣ b} φ(k)` (Mathlib's `Nat.sum_totient`), so the matrix is
`E D Eᵀ` with `E_{ik} = [k ∣ i]` and `D = diag(φ(k))`. `E` is lower triangular with ones on the
diagonal (Mathlib's `Matrix.det_of_isLowerTriangular`), so `det E = 1`.
-/

open Finset Matrix

namespace LeanClassics.GcdMatrixDet

/-- `E_{ik} = 1` if `k + 1 ∣ i + 1`, else `0`. -/
def E (n : ℕ) : Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun i k => if (k : ℕ) + 1 ∣ (i : ℕ) + 1 then 1 else 0

lemma det_E (n : ℕ) : (E n).det = 1 := by
  rw [det_of_isLowerTriangular (E n) fun i j hij => ?_]
  · refine prod_eq_one fun i _ => ?_
    simp [E]
  · have hij' : i < j := hij
    simp only [E, of_apply, ite_eq_right_iff, one_ne_zero, imp_false]
    intro h
    have := Nat.le_of_dvd (Nat.succ_pos _) h
    have : (i : ℕ) < j := hij'
    omega

lemma gcd_eq_sum (n : ℕ) (i j : Fin n) :
    (((i : ℕ) + 1).gcd ((j : ℕ) + 1) : ℤ) =
      ∑ k : Fin n, (if (k : ℕ) + 1 ∣ (i : ℕ) + 1 then (1 : ℤ) else 0) *
        (((k : ℕ) + 1).totient : ℤ) * (if (k : ℕ) + 1 ∣ (j : ℕ) + 1 then 1 else 0) := by
  set a := (i : ℕ) + 1
  set b := (j : ℕ) + 1
  have ha : a ≤ n := i.isLt
  have hg : a.gcd b ≠ 0 := Nat.gcd_ne_zero_left (Nat.succ_ne_zero _)
  rw [← Nat.sum_totient (a.gcd b), Fin.sum_univ_eq_sum_range
    (fun k => (if k + 1 ∣ a then (1 : ℤ) else 0) * ((k + 1).totient : ℤ) *
      (if k + 1 ∣ b then 1 else 0)) n]
  push_cast
  have e := sum_Ico_add' (fun m => (if m ∣ a then (1 : ℤ) else 0) * (m.totient : ℤ) *
      (if m ∣ b then 1 else 0)) 0 n 1
  beta_reduce at e
  rw [range_eq_Ico, e, zero_add]
  symm
  rw [← sum_filter_add_sum_filter_not (Ico 1 (n + 1)) fun m => m ∣ a ∧ m ∣ b]
  rw [sum_eq_zero (s := filter (fun m => ¬(m ∣ a ∧ m ∣ b)) (Ico 1 (n + 1))) fun m hm => by
    have := (mem_filter.mp hm).2
    by_cases h1 : m ∣ a <;> by_cases h2 : m ∣ b <;> simp_all]
  rw [add_zero]
  have hf : filter (fun m => m ∣ a ∧ m ∣ b) (Ico 1 (n + 1)) = (a.gcd b).divisors := by
    ext m
    simp only [mem_filter, mem_Ico, Nat.mem_divisors, Nat.dvd_gcd_iff]
    constructor
    · rintro ⟨-, h⟩
      exact ⟨h, hg⟩
    · rintro ⟨h, -⟩
      have hm := Nat.le_of_dvd (Nat.succ_pos _) h.1
      exact ⟨⟨Nat.pos_of_dvd_of_pos h.1 (Nat.succ_pos _), by omega⟩, h⟩
  rw [hf]
  refine sum_congr rfl fun m hm => ?_
  have h := Nat.dvd_gcd_iff.mp (Nat.dvd_of_mem_divisors hm)
  simp [h.1, h.2]

/-- `det (gcd(i, j))_{1 ≤ i, j ≤ n} = ∏_{k ≤ n} φ(k)`. -/
theorem det_gcd_matrix (n : ℕ) :
    (Matrix.of fun i j : Fin n => ((((i : ℕ) + 1).gcd ((j : ℕ) + 1) : ℕ) : ℤ)).det =
      ∏ k : Fin n, (((k : ℕ) + 1).totient : ℤ) := by
  have h : (Matrix.of fun i j : Fin n => ((((i : ℕ) + 1).gcd ((j : ℕ) + 1) : ℕ) : ℤ)) =
      E n * diagonal (fun k : Fin n => (((k : ℕ) + 1).totient : ℤ)) * (E n)ᵀ := by
    ext i j
    rw [of_apply, gcd_eq_sum, mul_apply]
    refine sum_congr rfl fun k _ => ?_
    rw [mul_diagonal, transpose_apply]
    rfl
  rw [h, det_mul, det_mul, det_transpose, det_E, det_diagonal, one_mul, mul_one]

end LeanClassics.GcdMatrixDet
