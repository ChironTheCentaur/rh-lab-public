import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import Mathlib.LinearAlgebra.Matrix.HadamardMatrix
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.Tactic.NormNum.Prime

/-!
# Paley's construction of Hadamard matrices

For a finite field `F` with `q ≡ 3 (mod 4)` elements and quadratic character `χ`, index rows and
columns by `Option F` (the point `none` plus the field) and let `S` be the skew matrix with `0` on
the diagonal, `1` along the rest of the `none` row, `−1` down the rest of the `none` column and
`χ(a − b)` in position `(a, b)`. Then `I + S` is a Hadamard matrix of order `q + 1`.

* `GraphClassics.Paley.paley_isHadamard` (Paley 1933, construction I): `I + S` is a Hadamard matrix
  in the sense of Mathlib's `Matrix.IsHadamard`;
* `GraphClassics.Paley.exists_isHadamard_of_prime_pow`: for every prime power `q = p ^ k ≡ 3
  (mod 4)` there is an integer Hadamard matrix of order `q + 1` (so of orders 4, 8, 12, 20, 24, 28,
  32, 44, …);
* `GraphClassics.Paley.sum_mul_shift`: the correlation `∑ b, χ(b) χ(b + c) = −1` for `c ≠ 0` that
  drives it.

## Proof

Since `q ≡ 3 (mod 4)`, `−1` is not a square, so `χ(b − a) = −χ(a − b)` and `S` is skew. For `c ≠ 0`,
`χ(b) χ(b + c) = χ(1 + c / b)` when `b ≠ 0`, and `b ↦ 1 + c / b` permutes `F` (with `1 / 0 = 0`),
so the correlation is `∑ χ − χ(1) = −1`. Hence two distinct rows of `S` indexed by field elements
have inner product `1 + (−1) = 0`, the `none` row is orthogonal to the others because `∑ χ = 0`, and
every row has `q` nonzero entries: `S Sᵀ = q I`. Then `(I + S)(I + S)ᵀ = I + S + Sᵀ + S Sᵀ =
(q + 1) I`.
-/

namespace GraphClassics.Paley

open Finset Matrix

variable (F : Type*) [Field F] [Fintype F] [DecidableEq F]

/-- The Paley skew matrix: `0` on the diagonal, `1` along the `none` row, `−1` down the `none`
column, and `χ(a − b)` in position `(a, b)`. -/
def skew : Matrix (Option F) (Option F) ℤ
  | none, none => 0
  | none, some _ => 1
  | some _, none => -1
  | some a, some b => quadraticChar F (a - b)

/-- Paley's matrix `I + S`. -/
def paley : Matrix (Option F) (Option F) ℤ := 1 + skew F

variable {F}

omit [DecidableEq F] in
theorem ringChar_ne_two (hF : Fintype.card F % 4 = 3) : ringChar F ≠ 2 := by
  intro h
  have := FiniteField.even_card_iff_char_two.mp h
  omega

theorem chi_neg_one (hF : Fintype.card F % 4 = 3) : quadraticChar F (-1) = -1 :=
  quadraticChar_neg_one_iff_not_isSquare.mpr (by rw [FiniteField.isSquare_neg_one_iff]; omega)

theorem chi_sub_swap (hF : Fintype.card F % 4 = 3) (a b : F) :
    quadraticChar F (b - a) = -quadraticChar F (a - b) := by
  rw [show b - a = -1 * (a - b) by ring, map_mul, chi_neg_one hF]
  ring

/-- `S` is skew-symmetric. -/
theorem skew_swap (hF : Fintype.card F % 4 = 3) (x y : Option F) : skew F y x = -skew F x y := by
  cases x with
  | none => cases y with
    | none => show (0 : ℤ) = -0; simp
    | some b => show (-1 : ℤ) = -1; rfl
  | some a => cases y with
    | none => show (1 : ℤ) = -(-1); simp
    | some b => exact chi_sub_swap hF a b

theorem sum_chi_sub (hF : ringChar F ≠ 2) (c : F) :
    ∑ b : F, quadraticChar F (c - b) = 0 := by
  rw [← quadraticChar_sum_zero hF]
  exact Fintype.sum_equiv (Equiv.subLeft c) _ _ fun b => rfl

theorem chi_mul_self (a : F) :
    quadraticChar F a * quadraticChar F a = if a = 0 then 0 else 1 := by
  split_ifs with h
  · simp [h]
  · rw [← sq, quadraticChar_sq_one h]

/-- The correlation of the quadratic character: `∑ b, χ(b) χ(b + c) = −1` for `c ≠ 0`. -/
theorem sum_mul_shift (hF : ringChar F ≠ 2) {c : F} (hc : c ≠ 0) :
    ∑ b : F, quadraticChar F b * quadraticChar F (b + c) = -1 := by
  have key : ∀ b : F, quadraticChar F b * quadraticChar F (b + c) + (if b = 0 then 1 else 0) =
      quadraticChar F (1 + c * b⁻¹) := by
    intro b
    by_cases hb : b = 0
    · simp [hb]
    · rw [ite_eq_right hb, add_zero]
      have : b + c = b * (1 + c * b⁻¹) := by field_simp
      rw [this, map_mul, ← mul_assoc, chi_mul_self, ite_eq_right hb, one_mul]
  have hinj : Function.Injective fun b : F => 1 + c * b⁻¹ := by
    intro b b' h
    simp only [add_right_inj] at h
    exact inv_injective (mul_left_cancel₀ hc h)
  have hsum : ∑ b : F, quadraticChar F (1 + c * b⁻¹) = 0 := by
    rw [← quadraticChar_sum_zero hF]
    exact Fintype.sum_bijective _ (Finite.injective_iff_bijective.mp hinj) _ _ fun b => rfl
  have h := Finset.sum_congr rfl fun b (_ : b ∈ univ) => key b
  rw [sum_add_distrib, hsum, sum_ite_eq' univ (0 : F) (fun _ => (1 : ℤ))] at h
  simp only [mem_univ, ite_true] at h
  linarith

theorem sum_chi_sub_mul (hF : ringChar F ≠ 2) {a c : F} (hac : a ≠ c) :
    ∑ b : F, quadraticChar F (a - b) * quadraticChar F (c - b) = -1 := by
  rw [← sum_mul_shift hF (sub_ne_zero.mpr (Ne.symm hac) : c - a ≠ 0)]
  refine Fintype.sum_equiv (Equiv.subLeft a) _ _ fun b => ?_
  simp only [Equiv.subLeft_apply]
  congr 2
  ring

theorem sum_chi_sub_sq (a : F) :
    ∑ b : F, quadraticChar F (a - b) * quadraticChar F (a - b) = Fintype.card F - 1 := by
  simp_rw [chi_mul_self, sub_eq_zero]
  rw [sum_ite, sum_const_zero, zero_add, sum_const, nsmul_eq_mul, mul_one]
  have : (univ.filter fun b : F => ¬ a = b) = univ.erase a := by
    ext b
    simp [eq_comm]
  rw [this, card_erase_of_mem (mem_univ a), card_univ, Nat.cast_sub Fintype.card_pos]
  simp

/-- `S Sᵀ = q I`. -/
theorem sum_skew_mul (hF : Fintype.card F % 4 = 3) (x y : Option F) :
    ∑ z, skew F x z * skew F y z = if x = y then (Fintype.card F : ℤ) else 0 := by
  rw [Fintype.sum_option]
  cases x with
  | none =>
    cases y with
    | none => simp [skew]
    | some c =>
      simp only [skew, zero_mul, one_mul, zero_add, reduceCtorEq, ite_false]
      exact sum_chi_sub (ringChar_ne_two hF) c
  | some a =>
    cases y with
    | none =>
      simp only [skew, mul_zero, mul_one, zero_add, reduceCtorEq, ite_false]
      exact sum_chi_sub (ringChar_ne_two hF) a
    | some c =>
      simp only [skew, Option.some.injEq]
      split_ifs with h
      · subst h
        rw [sum_chi_sub_sq]
        ring
      · rw [sum_chi_sub_mul (ringChar_ne_two hF) h]
        ring

/-- **Paley (1933)**: `(I + S)(I + S)ᵀ = (q + 1) I`. -/
theorem paley_mul_transpose (hF : Fintype.card F % 4 = 3) :
    paley F * (paley F)ᵀ = (Fintype.card (Option F) : ℤ) • (1 : Matrix (Option F) (Option F) ℤ) := by
  ext x y
  simp only [paley, mul_apply, transpose_apply, Matrix.add_apply, add_mul, mul_add, sum_add_distrib,
    Matrix.smul_apply, smul_eq_mul, one_apply, ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero]
  rw [sum_skew_mul hF, Fintype.card_option]
  simp only [sum_ite_eq, mem_univ, ite_true]
  rw [skew_swap hF x y]
  split_ifs with h
  · subst h
    push_cast
    ring
  · ring

/-- **Paley's construction I**: for a finite field with `q ≡ 3 (mod 4)` elements, `I + S` is an
integer Hadamard matrix of order `q + 1`. -/
theorem paley_isHadamard (hF : Fintype.card F % 4 = 3) : (paley F).IsHadamard := by
  refine IsHadamard.of_mul_conjTranspose ?_ ?_ ?_
  · intro x y
    rw [Unitary.mem_iff_eq_one_or_eq_neg_one]
    by_cases h : x = y
    · subst h
      left
      cases x <;> simp [paley, skew]
    · simp only [paley, Matrix.add_apply, one_apply_ne h, zero_add]
      cases x with
      | none => cases y with
        | none => exact absurd rfl h
        | some c => simp [skew]
      | some a => cases y with
        | none => simp [skew]
        | some c =>
          have hac : a - c ≠ 0 := sub_ne_zero.mpr fun h' => h (by rw [h'])
          exact quadraticChar_dichotomy hac
  · rw [conjTranspose_eq_transpose_of_trivial]
    exact paley_mul_transpose hF
  · rw [Fintype.card_option]
    exact IsRegular.of_ne_zero (by positivity)

/-- **Hadamard matrices from Paley**: for every prime power `q = p ^ k ≡ 3 (mod 4)` there is an
integer Hadamard matrix of order `q + 1`. -/
theorem exists_isHadamard_of_prime_pow {p k : ℕ} [Fact p.Prime] (hk : k ≠ 0)
    (hq : p ^ k % 4 = 3) : ∃ H : Matrix (Fin (p ^ k + 1)) (Fin (p ^ k + 1)) ℤ, H.IsHadamard := by
  classical
  let _ : Fintype (GaloisField p k) := Fintype.ofFinite _
  have hcard : Fintype.card (GaloisField p k) = p ^ k := by
    rw [Fintype.card_eq_nat_card, GaloisField.card p k hk]
  have hopt : Fintype.card (Option (GaloisField p k)) = p ^ k + 1 := by
    rw [Fintype.card_option, hcard]
  let e := Fintype.equivFinOfCardEq hopt
  exact ⟨_, (paley_isHadamard (hcard ▸ hq)).reindex e e⟩

/-- Example: an integer Hadamard matrix of order 12, from the field with 11 elements. -/
theorem exists_isHadamard_twelve : ∃ H : Matrix (Fin 12) (Fin 12) ℤ, H.IsHadamard := by
  have : Fact (Nat.Prime 11) := ⟨by norm_num⟩
  exact exists_isHadamard_of_prime_pow (p := 11) (k := 1) one_ne_zero (by norm_num)

instance fact_prime_five : Fact (Nat.Prime 5) := ⟨by norm_num⟩

/-- Control: for `q = 5 ≡ 1 (mod 4)` the same recipe does not give a Hadamard matrix (its order 6
is not divisible by 4). -/
theorem not_paley_isHadamard_five : ¬ (paley (ZMod 5)).IsHadamard := by
  intro h
  have := h.four_dvd_card (by simp)
  simp at this

end GraphClassics.Paley
