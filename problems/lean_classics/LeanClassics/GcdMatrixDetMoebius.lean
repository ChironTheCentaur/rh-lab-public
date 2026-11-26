import LeanClassics.GcdMatrixDet

/-!
# `det (F(gcd(i, j)))_{1 ≤ i, j ≤ n} = ∏_{k ≤ n} (μ * F)(k)`

`det_matrix_gcd`: for every arithmetic function `F : ℕ → ℤ` (Mathlib's `ArithmeticFunction ℤ`)
and every natural `n`, the `n × n` matrix with entries `F(gcd(i, j))`, `1 ≤ i, j ≤ n` (indexed by
`Fin n` as `i + 1`, `j + 1`), has determinant `∏_{k = 1}^{n} (μ * F)(k)`, where
`(μ * F)(k) = ∑_{d ∣ k} μ(d) F(k/d)` is the Dirichlet convolution.

Proof. `F(m) = ∑_{d ∣ m} (μ * F)(d)` for `m ≥ 1` (Mathlib's `coe_zeta_mul_moebius`), so the matrix
is `E D Eᵀ` with `E = GcdMatrixDet.E` and `D = diag((μ * F)(k))`, and `det E = 1`
(`GcdMatrixDet.det_E`).
-/

open Finset Matrix ArithmeticFunction
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta

namespace LeanClassics.GcdMatrixDetMoebius

open LeanClassics.GcdMatrixDet (E det_E)

lemma sum_divisors_eq (F : ArithmeticFunction ℤ) (m : ℕ) :
    ∑ d ∈ m.divisors, ((μ : ArithmeticFunction ℤ) * F) d = F m := by
  have h := congrArg (fun G : ArithmeticFunction ℤ => G m)
    (show (ζ : ArithmeticFunction ℤ) * ((μ : ArithmeticFunction ℤ) * F) = F by
      rw [← mul_assoc, coe_zeta_mul_moebius, one_mul])
  simp only [coe_zeta_mul_apply] at h
  exact h

lemma entry_eq_sum (F : ArithmeticFunction ℤ) (n : ℕ) (i j : Fin n) :
    F (((i : ℕ) + 1).gcd ((j : ℕ) + 1)) =
      ∑ k : Fin n, (if (k : ℕ) + 1 ∣ (i : ℕ) + 1 then (1 : ℤ) else 0) *
        (((μ : ArithmeticFunction ℤ) * F) ((k : ℕ) + 1)) *
          (if (k : ℕ) + 1 ∣ (j : ℕ) + 1 then 1 else 0) := by
  set a := (i : ℕ) + 1
  set b := (j : ℕ) + 1
  set g := (μ : ArithmeticFunction ℤ) * F
  have ha : a ≤ n := i.isLt
  have hg : a.gcd b ≠ 0 := Nat.gcd_ne_zero_left (Nat.succ_ne_zero _)
  rw [← sum_divisors_eq F, Fin.sum_univ_eq_sum_range
    (fun k => (if k + 1 ∣ a then (1 : ℤ) else 0) * g (k + 1) * (if k + 1 ∣ b then 1 else 0)) n]
  have e := sum_Ico_add' (fun m => (if m ∣ a then (1 : ℤ) else 0) * g m *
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
  simp only [h.1, h.2, if_true, one_mul, mul_one]
  rfl

/-- `det (F(gcd(i, j)))_{1 ≤ i, j ≤ n} = ∏_{k ≤ n} (μ * F)(k)`. -/
theorem det_matrix_gcd (F : ArithmeticFunction ℤ) (n : ℕ) :
    (Matrix.of fun i j : Fin n => F (((i : ℕ) + 1).gcd ((j : ℕ) + 1))).det =
      ∏ k : Fin n, ((μ : ArithmeticFunction ℤ) * F) ((k : ℕ) + 1) := by
  have h : (Matrix.of fun i j : Fin n => F (((i : ℕ) + 1).gcd ((j : ℕ) + 1))) =
      E n * diagonal (fun k : Fin n => ((μ : ArithmeticFunction ℤ) * F) ((k : ℕ) + 1)) *
        (E n)ᵀ := by
    ext i j
    rw [of_apply, entry_eq_sum, Matrix.mul_apply]
    refine sum_congr rfl fun k _ => ?_
    rw [mul_diagonal, transpose_apply]
    rfl
  rw [h, det_mul, det_mul, det_transpose, det_E, det_diagonal, one_mul, mul_one]

end LeanClassics.GcdMatrixDetMoebius
