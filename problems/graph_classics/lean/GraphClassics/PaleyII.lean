import GraphClassics.PaleyGraph
import Mathlib.LinearAlgebra.Matrix.Kronecker

/-!
# Paley's construction II of Hadamard matrices

For a finite field `F` with `q ≡ 1 (mod 4)` elements and quadratic character `χ`, the symmetric
conference matrix `C` on `Option F` has `0` on the diagonal, `1` along the rest of the `none` row and
column, and `χ(a − b)` in position `(a, b)`; it satisfies `C = Cᵀ` and `C Cᵀ = q I`. With
`A = [[1, 1], [1, −1]]` and `B = [[1, −1], [−1, −1]]`, the matrix `C ⊗ A + I ⊗ B` is a Hadamard matrix
of order `2(q + 1)`.

* `GraphClassics.PaleyII.paley2_isHadamard` (Paley 1933, construction II), in the sense of Mathlib's
  `Matrix.IsHadamard`;
* `GraphClassics.PaleyII.exists_isHadamard_of_prime_pow`: for every prime power `q = p ^ k ≡ 1
  (mod 4)` there is an integer Hadamard matrix of order `2(q + 1)` (so of orders 12, 20, 28, 36, …);
* `GraphClassics.PaleyII.conf_mul_transpose`: the conference matrix identity `C Cᵀ = q I`.

## Proof

Since `−1` is a square, `χ(b − a) = χ(a − b)` and `C` is symmetric. Rows of `C` are orthogonal by
the same character sums as in construction I (`∑ χ = 0`, and `∑_b χ(a − b) χ(c − b) = −1` for
`a ≠ c`), now with `1 · 1` in the `none` column, and each row has `q` entries `±1`. Then
`(C ⊗ A + I ⊗ B)(C ⊗ A + I ⊗ B)ᵀ = C Cᵀ ⊗ A Aᵀ + C ⊗ (A Bᵀ + B Aᵀ) + I ⊗ B Bᵀ = 2q I + 0 + 2 I`,
because `A Aᵀ = B Bᵀ = 2 I` and `A Bᵀ = −B Aᵀ`. Entries are `±1`: off the diagonal blocks they are
`C x y · A i j`, on them `B i j`.
-/

namespace GraphClassics.PaleyII

open Finset Matrix GraphClassics.Paley GraphClassics.PaleyGraph
open scoped Kronecker

variable (F : Type*) [Field F] [Fintype F] [DecidableEq F]

/-- The symmetric conference matrix of `F`. -/
def conf : Matrix (Option F) (Option F) ℤ
  | none, none => 0
  | none, some _ => 1
  | some _, none => 1
  | some a, some b => quadraticChar F (a - b)

/-- `A = [[1, 1], [1, −1]]`. -/
def matA : Matrix (Fin 2) (Fin 2) ℤ := !![1, 1; 1, -1]

/-- `B = [[1, −1], [−1, −1]]`. -/
def matB : Matrix (Fin 2) (Fin 2) ℤ := !![1, -1; -1, -1]

/-- Paley's construction II: `C ⊗ A + I ⊗ B`. -/
def paley2 : Matrix (Option F × Fin 2) (Option F × Fin 2) ℤ :=
  conf F ⊗ₖ matA + (1 : Matrix (Option F) (Option F) ℤ) ⊗ₖ matB

variable {F}

theorem matA_mul : matA * matAᵀ = (2 : ℤ) • (1 : Matrix (Fin 2) (Fin 2) ℤ) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [matA, mul_apply, Fin.sum_univ_two]

theorem matB_mul : matB * matBᵀ = (2 : ℤ) • (1 : Matrix (Fin 2) (Fin 2) ℤ) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [matB, mul_apply, Fin.sum_univ_two]

theorem matAB : matA * matBᵀ + matB * matAᵀ = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [matA, matB, Fin.sum_univ_two, vecMul, dotProduct]

/-- `C` is symmetric when `q ≡ 1 (mod 4)`. -/
theorem conf_transpose (hF : Fintype.card F % 4 = 1) : (conf F)ᵀ = conf F := by
  ext x y
  rw [transpose_apply]
  cases x <;> cases y <;> simp [conf, chi_sub_comm hF]

/-- **The conference matrix identity** `C Cᵀ = q I`. -/
theorem conf_mul_transpose (hF : Fintype.card F % 4 = 1) :
    conf F * (conf F)ᵀ = (Fintype.card F : ℤ) • (1 : Matrix (Option F) (Option F) ℤ) := by
  have h2 := ringChar_ne_two' hF
  ext x y
  rw [mul_apply, Fintype.sum_option, Matrix.smul_apply, smul_eq_mul]
  simp only [transpose_apply]
  cases x with
  | none =>
    cases y with
    | none => simp [conf]
    | some c =>
      simp only [conf, zero_mul, one_mul, zero_add,
        one_apply_ne (by simp : (none : Option F) ≠ some c)]
      exact sum_chi_sub h2 c
  | some a =>
    cases y with
    | none =>
      simp only [conf, mul_zero, mul_one, zero_add,
        one_apply_ne (by simp : (some a : Option F) ≠ none)]
      exact sum_chi_sub h2 a
    | some c =>
      simp only [conf, one_mul]
      by_cases h : a = c
      · subst h
        rw [sum_chi_sub_sq, one_apply_eq]
        ring
      · rw [sum_chi_sub_mul h2 h, one_apply_ne (fun h' => h (Option.some_injective _ h'))]
        ring

theorem conf_diag (x : Option F) : conf F x x = 0 := by
  cases x <;> simp [conf]

theorem conf_offdiag {x y : Option F} (h : x ≠ y) : conf F x y = 1 ∨ conf F x y = -1 := by
  cases x with
  | none => cases y with
    | none => exact absurd rfl h
    | some c => left; rfl
  | some a => cases y with
    | none => left; rfl
    | some c =>
      have hac : a - c ≠ 0 := sub_ne_zero.mpr fun h' => h (by rw [h'])
      exact quadraticChar_dichotomy hac

/-- `(C ⊗ A + I ⊗ B)(C ⊗ A + I ⊗ B)ᵀ = 2(q + 1) I`. -/
theorem paley2_mul_transpose (hF : Fintype.card F % 4 = 1) :
    paley2 F * (paley2 F)ᵀ =
      (2 * (Fintype.card F + 1) : ℤ) • (1 : Matrix (Option F × Fin 2) (Option F × Fin 2) ℤ) := by
  have hT : (paley2 F)ᵀ = conf F ⊗ₖ matAᵀ + (1 : Matrix (Option F) (Option F) ℤ) ⊗ₖ matBᵀ := by
    rw [paley2, transpose_add, ← kroneckerMap_transpose, ← kroneckerMap_transpose,
      conf_transpose hF, transpose_one]
  have hCC : conf F * conf F = (Fintype.card F : ℤ) • (1 : Matrix (Option F) (Option F) ℤ) := by
    conv_lhs => rhs; rw [← conf_transpose hF]
    exact conf_mul_transpose hF
  rw [hT, paley2, add_mul, mul_add, mul_add, ← mul_kronecker_mul, ← mul_kronecker_mul,
    ← mul_kronecker_mul, ← mul_kronecker_mul, hCC, mul_one, one_mul, mul_one, matA_mul, matB_mul]
  rw [show ∀ X Y Z W : Matrix (Option F × Fin 2) (Option F × Fin 2) ℤ,
      X + Y + (Z + W) = X + W + (Y + Z) from fun X Y Z W => by abel]
  rw [← kronecker_add, matAB, kronecker_zero, add_zero, smul_kronecker, kronecker_smul,
    one_kronecker_one, smul_smul, ← add_smul]
  congr 1
  ring

/-- **Paley's construction II**: for a finite field with `q ≡ 1 (mod 4)` elements, `C ⊗ A + I ⊗ B`
is an integer Hadamard matrix of order `2(q + 1)`. -/
theorem paley2_isHadamard (hF : Fintype.card F % 4 = 1) : (paley2 F).IsHadamard := by
  refine IsHadamard.of_mul_conjTranspose ?_ ?_ ?_
  · rintro ⟨x, i⟩ ⟨y, j⟩
    rw [Unitary.mem_iff_eq_one_or_eq_neg_one]
    simp only [paley2, Matrix.add_apply, kronecker_apply]
    by_cases h : x = y
    · subst h
      rw [conf_diag, one_apply_eq, zero_mul, zero_add, one_mul]
      fin_cases i <;> fin_cases j <;> simp [matB]
    · rw [one_apply_ne h, zero_mul, add_zero]
      rcases conf_offdiag (F := F) h with e | e <;> rw [e] <;>
        fin_cases i <;> fin_cases j <;> simp [matA]
  · rw [conjTranspose_eq_transpose_of_trivial, paley2_mul_transpose hF, Fintype.card_prod,
      Fintype.card_option, Fintype.card_fin]
    congr 1
    push_cast
    ring
  · exact IsRegular.of_ne_zero (by positivity)

/-- **Hadamard matrices from Paley II**: for every prime power `q = p ^ k ≡ 1 (mod 4)` there is an
integer Hadamard matrix of order `2(q + 1)`. -/
theorem exists_isHadamard_of_prime_pow {p k : ℕ} [Fact p.Prime] (hk : k ≠ 0)
    (hq : p ^ k % 4 = 1) :
    ∃ H : Matrix (Fin (2 * (p ^ k + 1))) (Fin (2 * (p ^ k + 1))) ℤ, H.IsHadamard := by
  classical
  let _ : Fintype (GaloisField p k) := Fintype.ofFinite _
  have hcard : Fintype.card (GaloisField p k) = p ^ k := by
    rw [Fintype.card_eq_nat_card, GaloisField.card p k hk]
  have hopt : Fintype.card (Option (GaloisField p k) × Fin 2) = 2 * (p ^ k + 1) := by
    rw [Fintype.card_prod, Fintype.card_option, hcard, Fintype.card_fin, mul_comm]
  let e := Fintype.equivFinOfCardEq hopt
  exact ⟨_, (paley2_isHadamard (hcard ▸ hq)).reindex e e⟩

/-- Example: an integer Hadamard matrix of order 36, from the field with 17 elements. -/
theorem exists_isHadamard_thirtysix : ∃ H : Matrix (Fin 36) (Fin 36) ℤ, H.IsHadamard := by
  have : Fact (Nat.Prime 17) := ⟨by norm_num⟩
  exact exists_isHadamard_of_prime_pow (p := 17) (k := 1) one_ne_zero (by norm_num)

/-- Control: for `q = 3 ≡ 3 (mod 4)` the conference core is not symmetric, so the hypothesis
`q ≡ 1 (mod 4)` is used. -/
theorem conf_three_not_symm : (conf (ZMod 3))ᵀ ≠ conf (ZMod 3) := by
  intro h
  have h1 := congrFun (congrFun h (some 0)) (some 1)
  simp only [transpose_apply, conf] at h1
  have e1 : quadraticChar (ZMod 3) (1 - 0) = 1 := by simp
  have e2 : quadraticChar (ZMod 3) (0 - 1) = -1 := by
    rw [zero_sub]
    exact chi_neg_one (by simp)
  rw [e1, e2] at h1
  norm_num at h1

end GraphClassics.PaleyII
