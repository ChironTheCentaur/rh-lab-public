import GraphClassics.Schutzenberger
import Mathlib.NumberTheory.SumTwoSquares
import Mathlib.NumberTheory.SumFourSquares
import Mathlib.Tactic.FinCases
import Mathlib.Combinatorics.Configuration

/-!
# The Bruck–Ryser–Chowla theorem (odd case) and the Bruck–Ryser theorem

**Bruck–Ryser–Chowla** (Bruck and Ryser 1949, Chowla and Ryser 1950): if a symmetric
2-`(v, k, λ)` design exists with `v` odd, then `z² = (k − λ) x² + (−1)^((v−1)/2) λ y²` has an
integer solution with `x, y, z` not all zero. The even case (`k − λ` is a square) is
`GraphClassics.Schutzenberger.isSquare_sub`. Designs are stated with the definitions of
`GraphClassics.SymmetricDesign` (`pts`, `blks2`), as there.

* `GraphClassics.BruckRyserChowla.brc`: the theorem.
* `GraphClassics.BruckRyserChowla.bruck_ryser`: a projective plane of order `n ≡ 1, 2 (mod 4)`
  (a symmetric 2-`(n² + n + 1, n + 1, 1)` design) has `n` a sum of two squares;
  `bruck_ryser_plane` states it for Mathlib's `Configuration.ProjectivePlane` and its `order`.
* `GraphClassics.BruckRyserChowla.no_plane_six`: there is no projective plane of order `6`.
* `GraphClassics.BruckRyserChowla.plane_three_control`: the plane of order `3` exists although
  `3` is not a sum of two squares, so the congruence condition cannot be dropped.
* `GraphClassics.BruckRyserChowla.exists_sign_det_ne_zero`, `exists_elim`: the elimination step.

## Proof

With `N` the incidence matrix, `∑_b (∑_{p ∈ b} x_p)² = (k − λ) ∑ x_p² + λ (∑ x_p)²`. Write
`k − λ = a² + b² + c² + d²` (Lagrange) and let `T` be the block-diagonal matrix of Euler's
four-square matrices, so `‖T y‖² = (k − λ) ‖y‖²`. If `v = 4m + 1`, apply `T` to all coordinates
but one, `x₀`; if `v = 4m + 3`, add a coordinate `w` with `(k − λ) w²` on both sides and apply `T`
to all `4m + 4` coordinates. The classical proof then sets the new coordinates equal to `±` the
block sums one at a time; here the signs are chosen at once: the determinant of
`T − diag(ε) B` is affine in each `εᵢ` and equals `det T ≠ 0` at `ε = 0`, so it is nonzero at some
`ε ∈ {±1}ⁿ`, and solving that one linear system cancels all the paired squares. What remains is
`Z² = (k − λ) + λ S²` (with `x₀ = 1`) or `(k − λ) W² = 1 + λ S²`; clear denominators. For
Bruck–Ryser, `λ = 1` and `(v − 1)/2` is odd, so `n x² = y² + z²` with `x ≠ 0`, and the prime
factorization criterion for sums of two squares (Mathlib's `Nat.eq_sq_add_sq_iff`) passes from
`n x²` to `n`.
-/

open Finset Matrix

namespace GraphClassics.BruckRyserChowla

section Elimination

variable {n : Type*} [Fintype n] [DecidableEq n]

lemma sub_diagonal_mul_eq_updateRow (T B : Matrix n n ℚ) (ε : n → ℚ) (i : n) (t : ℚ) :
    T - diagonal (Function.update ε i t) * B =
      updateRow (T - diagonal ε * B) i (T i - t • B i) := by
  ext a b
  by_cases ha : a = i
  · subst ha; simp [diagonal_mul]
  · simp [updateRow_ne ha, diagonal_mul, Function.update_of_ne ha]

/-- The determinant is affine in each sign: its value at `εᵢ = 0` is the mean of its values at
`εᵢ = 1` and `εᵢ = -1`. -/
lemma det_update_zero (T B : Matrix n n ℚ) (ε : n → ℚ) (i : n) :
    det (T - diagonal (Function.update ε i 0) * B) =
      (det (T - diagonal (Function.update ε i 1) * B) +
        det (T - diagonal (Function.update ε i (-1)) * B)) / 2 := by
  rw [sub_diagonal_mul_eq_updateRow, sub_diagonal_mul_eq_updateRow,
    sub_diagonal_mul_eq_updateRow]
  have : T i - (0 : ℚ) • B i =
      (1 / 2 : ℚ) • (T i - (1 : ℚ) • B i) + (1 / 2 : ℚ) • (T i - (-1 : ℚ) • B i) := by
    ext j; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  rw [this, det_updateRow_add, det_updateRow_smul, det_updateRow_smul]; ring

/-- **Choice of signs.** If `T` is invertible, then for any `B` some signs `εᵢ = ±1` make
`T - diag(ε) B` invertible. -/
theorem exists_sign_det_ne_zero (T B : Matrix n n ℚ) (hT : det T ≠ 0) :
    ∃ ε : n → ℚ, (∀ i, ε i = 1 ∨ ε i = -1) ∧ det (T - diagonal ε * B) ≠ 0 := by
  by_contra hcon
  push Not at hcon
  have key : ∀ s : Finset n, ∀ ε : n → ℚ, (∀ i, i ∉ s → ε i = 1 ∨ ε i = -1) →
      (∀ i ∈ s, ε i = 0) → det (T - diagonal ε * B) = 0 := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact fun ε h _ => hcon ε fun i => h i (Finset.notMem_empty i)
    | insert a s ha ih =>
      intro ε h1 h0
      have e0 : Function.update ε a 0 = ε := by
        rw [← h0 a (mem_insert_self a s)]; exact Function.update_eq_self a ε
      have hp : ∀ t : ℚ, (t = 1 ∨ t = -1) →
          det (T - diagonal (Function.update ε a t) * B) = 0 := by
        intro t ht
        apply ih
        · intro i hi
          by_cases hia : i = a
          · subst hia; simpa using ht
          · rw [Function.update_of_ne hia]; exact h1 i (by simp [hia, hi])
        · intro i hi
          have hia : i ≠ a := fun e => ha (e ▸ hi)
          rw [Function.update_of_ne hia]; exact h0 i (mem_insert_of_mem hi)
      calc det (T - diagonal ε * B) = det (T - diagonal (Function.update ε a 0) * B) := by
            rw [e0]
        _ = 0 := by rw [det_update_zero, hp 1 (Or.inl rfl), hp (-1) (Or.inr rfl)]; norm_num
  have := key univ 0 (fun i hi => absurd (mem_univ i) hi) (fun _ _ => rfl)
  have hz : diagonal (0 : n → ℚ) = 0 := by ext i j; simp [diagonal_apply]
  rw [hz, zero_mul, sub_zero] at this
  exact hT this

/-- **Elimination.** Suppose `∑_{i ≠ i₀} (L x)ᵢ² + A(x) = ∑_{i ≠ i₀} (Y x)ᵢ² + B(x)` for all `x`,
with `Y` invertible. Then some `x` has `(Y x)_{i₀} = 1` and `A(x) = B(x)`: choose `x` with
`(Y x)ᵢ = ± (L x)ᵢ` for `i ≠ i₀`, which cancels the two sums. -/
theorem exists_elim (Y L : Matrix n n ℚ) (hY : det Y ≠ 0) (i₀ : n) (A Bq : (n → ℚ) → ℚ)
    (h : ∀ x, ∑ i ∈ univ.erase i₀, ((L *ᵥ x) i) ^ 2 + A x =
      ∑ i ∈ univ.erase i₀, ((Y *ᵥ x) i) ^ 2 + Bq x) :
    ∃ x, (Y *ᵥ x) i₀ = 1 ∧ A x = Bq x := by
  set L' := updateRow L i₀ 0
  obtain ⟨ε, hε, hdet⟩ := exists_sign_det_ne_zero Y L' hY
  set M := Y - diagonal ε * L'
  have hu : IsUnit M.det := isUnit_iff_ne_zero.2 hdet
  set x := M⁻¹ *ᵥ Pi.single i₀ 1
  have hMx : M *ᵥ x = Pi.single i₀ 1 := by
    simp only [x, mulVec_mulVec, mul_nonsing_inv _ hu, one_mulVec]
  have hrow : ∀ i, (M *ᵥ x) i = (Y *ᵥ x) i - ε i * (L' *ᵥ x) i := by
    intro i
    simp only [M, sub_mulVec, ← mulVec_mulVec, mulVec_diagonal, Pi.sub_apply]
  have hL'0 : (L' *ᵥ x) i₀ = 0 := by
    simp [L', mulVec, updateRow_self]
  have hL' : ∀ i, i ≠ i₀ → (L' *ᵥ x) i = (L *ᵥ x) i := by
    intro i hi; simp [L', mulVec, updateRow_ne hi]
  refine ⟨x, ?_, ?_⟩
  · have := hrow i₀
    rw [hMx, hL'0, mul_zero, sub_zero] at this
    simpa using this.symm
  · have hsq : ∀ i ∈ univ.erase i₀, ((Y *ᵥ x) i) ^ 2 = ((L *ᵥ x) i) ^ 2 := by
      intro i hi
      have hi' := ne_of_mem_erase hi
      have := hrow i
      rw [hMx, Pi.single_eq_of_ne hi', hL' i hi'] at this
      have hy : (Y *ᵥ x) i = ε i * (L *ᵥ x) i := by linarith
      rw [hy, mul_pow]
      rcases hε i with e | e <;> rw [e] <;> ring
    have := h x
    rw [sum_congr rfl hsq] at this
    linarith

end Elimination

section FourSquares

/-- `∑ᵢ ((A y)ᵢ)² = y · (Aᵀ A y)`. -/
lemma sum_sq_mulVec {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℚ) (y : n → ℚ) :
    ∑ i, ((A *ᵥ y) i) ^ 2 = y ⬝ᵥ ((Aᵀ * A) *ᵥ y) := by
  rw [← mulVec_mulVec, mulVec_transpose, dotProduct_comm, ← dotProduct_mulVec]
  simp [dotProduct, sq]

/-- If `Aᵀ A = s I` then `‖A y‖² = s ‖y‖²`. -/
lemma sum_sq_mulVec_of_transpose_mul {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℚ)
    (s : ℚ) (hA : Aᵀ * A = s • 1) (y : n → ℚ) :
    ∑ i, ((A *ᵥ y) i) ^ 2 = s * ∑ i, y i ^ 2 := by
  rw [sum_sq_mulVec, hA, smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul]
  simp [dotProduct, sq]

/-- Euler's four-square matrix: `Qᵀ Q = (a² + b² + c² + d²) I`. -/
def Q (a b c d : ℚ) : Matrix (Fin 4) (Fin 4) ℚ :=
  !![a, b, c, d; -b, a, -d, c; -c, d, a, -b; -d, -c, b, a]

lemma transpose_mul_Q (a b c d : ℚ) :
    (Q a b c d)ᵀ * Q a b c d = (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) • 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Q, mul_apply, Fin.sum_univ_four, one_apply] <;> ring

/-- The block-diagonal matrix with `m` copies of `Q`. -/
def T (m : ℕ) (a b c d : ℚ) : Matrix (Fin 4 × Fin m) (Fin 4 × Fin m) ℚ :=
  blockDiagonal fun _ => Q a b c d

lemma transpose_mul_T (m : ℕ) (a b c d : ℚ) :
    (T m a b c d)ᵀ * T m a b c d = (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) • 1 := by
  rw [T, blockDiagonal_transpose, ← blockDiagonal_mul]
  simp only [transpose_mul_Q]
  rw [← blockDiagonal_one, ← blockDiagonal_smul]
  rfl

lemma det_T_ne_zero (m : ℕ) (a b c d : ℚ) (h : a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 ≠ 0) :
    det (T m a b c d) ≠ 0 := by
  have hQ : det (Q a b c d) ≠ 0 := by
    intro h0
    have := congrArg det (transpose_mul_Q a b c d)
    rw [det_mul, det_transpose, h0, mul_zero, det_smul, det_one, mul_one,
      Fintype.card_fin] at this
    exact h (pow_eq_zero_iff (by norm_num) |>.1 this.symm)
  rw [T, det_blockDiagonal]
  exact Finset.prod_ne_zero_iff.2 fun _ _ => hQ

end FourSquares

section Design

open GraphClassics.SymmetricDesign

variable {P B : Type*} [Fintype P] [Fintype B] [DecidableEq P] [DecidableEq B]
  {inc : P → B → Prop} [DecidableRel inc]

/-- The incidence matrix over `ℚ`. -/
def Nq (inc : P → B → Prop) [DecidableRel inc] (e : P ≃ B) : Matrix P P ℚ :=
  (Schutzenberger.N inc e).map (Int.cast : ℤ → ℚ)

lemma Nq_mul_transpose (hcard : Fintype.card P = Fintype.card B) {k lam : ℕ} (hk2 : 2 ≤ k)
    (hk : ∀ b, #(pts inc b) = k) (hl : ∀ p q, p ≠ q → #(blks2 inc p q) = lam) (e : P ≃ B) :
    Nq inc e * (Nq inc e)ᵀ = ((k : ℚ) - lam) • 1 + (lam : ℚ) • of (fun _ _ => (1 : ℚ)) := by
  ext p q
  have h := Schutzenberger.mul_transpose_apply (inc := inc) e p q
  have h' : (Nq inc e * (Nq inc e)ᵀ) p q = ((Schutzenberger.N inc e * (Schutzenberger.N inc e)ᵀ)
      p q : ℚ) := by
    simp [Nq, mul_apply, transpose_apply]
  rw [h', h]
  by_cases hpq : p = q
  · subst hpq
    rw [card_blks2_self, card_blks hcard hk2 hk hl p]
    simp
  · rw [hl p q hpq]
    simp [one_apply_ne hpq]

/-- The quadratic form of a symmetric design: `∑_b (Σ_{p ∈ b} x_p)² = (k − λ) ∑ x_p² + λ (∑ x_p)²`. -/
lemma sum_sq_Nq (hcard : Fintype.card P = Fintype.card B) {k lam : ℕ} (hk2 : 2 ≤ k)
    (hk : ∀ b, #(pts inc b) = k) (hl : ∀ p q, p ≠ q → #(blks2 inc p q) = lam) (e : P ≃ B)
    (x : P → ℚ) :
    ∑ j, (((Nq inc e)ᵀ *ᵥ x) j) ^ 2 = ((k : ℚ) - lam) * ∑ p, x p ^ 2 + lam * (∑ p, x p) ^ 2 := by
  rw [sum_sq_mulVec, transpose_transpose, Nq_mul_transpose hcard hk2 hk hl e, add_mulVec,
    smul_mulVec, smul_mulVec, one_mulVec, dotProduct_add, dotProduct_smul, dotProduct_smul]
  simp only [smul_eq_mul, dotProduct, mulVec, of_apply, one_mul, sq, Finset.sum_mul]

end Design

section Cases

variable {P : Type*} [Fintype P] [DecidableEq P]

/-- `T` extended by `1` on one extra coordinate. -/
def T1 (m : ℕ) (a b c d : ℚ) : Matrix (Option (Fin 4 × Fin m)) (Option (Fin 4 × Fin m)) ℚ :=
  (fromBlocks (T m a b c d) 0 0 (1 : Matrix PUnit.{1} PUnit.{1} ℚ)).submatrix
    (Equiv.optionEquivSumPUnit _) (Equiv.optionEquivSumPUnit _)

lemma T1_mulVec_none (m : ℕ) (a b c d : ℚ) (y : Option (Fin 4 × Fin m) → ℚ) :
    (T1 m a b c d *ᵥ y) none = y none := by
  simp [T1, mulVec, dotProduct, Fintype.sum_option, Equiv.optionEquivSumPUnit, fromBlocks]

lemma T1_mulVec_some (m : ℕ) (a b c d : ℚ) (y : Option (Fin 4 × Fin m) → ℚ) (i : Fin 4 × Fin m) :
    (T1 m a b c d *ᵥ y) (some i) = (T m a b c d *ᵥ fun j => y (some j)) i := by
  simp [T1, mulVec, dotProduct, Fintype.sum_option, Equiv.optionEquivSumPUnit, fromBlocks]

lemma det_T1_ne_zero (m : ℕ) (a b c d : ℚ) (h : a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 ≠ 0) :
    det (T1 m a b c d) ≠ 0 := by
  rw [T1, det_submatrix_equiv_self, det_fromBlocks_zero₂₁, det_one, mul_one]
  exact det_T_ne_zero m a b c d h

/-- **The case `v ≡ 1 (mod 4)`.** If `∑_j ((L x)_j)² = s ∑ x_p² + λ (∑ x_p)²` on `v = 4m + 1`
coordinates, with `s` a nonzero sum of four squares, then `Z² = s + λ S²` has a rational
solution. -/
theorem caseA (m : ℕ) (a b c d lam : ℚ) (hs : a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 ≠ 0)
    (σ : Option (Fin 4 × Fin m) ≃ P) (L : Matrix P P ℚ)
    (hN : ∀ x, ∑ j, ((L *ᵥ x) j) ^ 2 =
      (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) * ∑ p, x p ^ 2 + lam * (∑ p, x p) ^ 2) :
    ∃ Z S : ℚ, Z ^ 2 = (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) + lam * S ^ 2 := by
  set s := a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 with hs_def
  set Y := (T1 m a b c d).submatrix σ.symm σ.symm
  have hY : det Y ≠ 0 := by
    rw [det_submatrix_equiv_self]; exact det_T1_ne_zero m a b c d hs
  have hYx : ∀ (x : P → ℚ) (o : Option (Fin 4 × Fin m)),
      (Y *ᵥ x) (σ o) = (T1 m a b c d *ᵥ fun o' => x (σ o')) o := by
    intro x o
    simp [Y, submatrix_mulVec_equiv, Function.comp_def]
  have hsum : ∀ f : P → ℚ, ∑ p, f p = f (σ none) + ∑ i, f (σ (some i)) := by
    intro f; rw [← σ.sum_comp, Fintype.sum_option]
  have hsplit : ∀ f : P → ℚ, ∑ p ∈ univ.erase (σ none), f p = ∑ i, f (σ (some i)) := by
    intro f
    have h1 := Finset.add_sum_erase univ f (mem_univ (σ none))
    have h2 := hsum f
    linarith
  obtain ⟨x, hx1, hx2⟩ := exists_elim Y L hY (σ none)
    (fun x => ((L *ᵥ x) (σ none)) ^ 2) (fun x => s * (x (σ none)) ^ 2 + lam * (∑ p, x p) ^ 2)
    (by
      intro x
      rw [hsplit, hsplit]
      simp only [hYx, T1_mulVec_some]
      have hT := sum_sq_mulVec_of_transpose_mul (T m a b c d) s (transpose_mul_T m a b c d)
        (fun j => x (σ (some j)))
      have hL := hN x
      rw [hsum (fun j => ((L *ᵥ x) j) ^ 2), hsum (fun p => x p ^ 2)] at hL
      rw [hT]
      linarith)
  refine ⟨(L *ᵥ x) (σ none), ∑ p, x p, ?_⟩
  have h1 : x (σ none) = 1 := by
    rw [hYx, T1_mulVec_none] at hx1; exact hx1
  rw [hx2, h1]; ring

/-- **The case `v ≡ 3 (mod 4)`.** If `∑_j ((L x)_j)² = s ∑ x_p² + λ (∑ x_p)²` on `v = 4m − 1`
coordinates, with `s` a nonzero sum of four squares, then `s W² = 1 + λ S²` has a rational
solution. -/
theorem caseB (m : ℕ) (a b c d lam : ℚ) (hs : a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 ≠ 0)
    (σ : Option P ≃ Fin 4 × Fin m) (L : Matrix P P ℚ)
    (hN : ∀ x, ∑ j, ((L *ᵥ x) j) ^ 2 =
      (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) * ∑ p, x p ^ 2 + lam * (∑ p, x p) ^ 2) :
    ∃ W S : ℚ, (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) * W ^ 2 = 1 + lam * S ^ 2 := by
  set s := a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 with hs_def
  set Y := (T m a b c d).submatrix σ σ
  have hY : det Y ≠ 0 := by
    rw [det_submatrix_equiv_self]; exact det_T_ne_zero m a b c d hs
  have hYY : Yᵀ * Y = s • 1 := by
    rw [transpose_submatrix, submatrix_mul_equiv, transpose_mul_T]
    ext i j
    simp [one_apply, σ.injective.eq_iff, s]
  set L' : Matrix (Option P) (Option P) ℚ :=
    fun i j => Option.elim i 0 (fun b => Option.elim j 0 (fun p => L b p))
  have hL'some : ∀ (X : Option P → ℚ) (b : P), (L' *ᵥ X) (some b) = (L *ᵥ fun p => X (some p)) b := by
    intro X b; simp [L', mulVec, dotProduct, Fintype.sum_option]
  have hsplit : ∀ f : Option P → ℚ, ∑ i ∈ univ.erase none, f i = ∑ p, f (some p) := by
    intro f
    have h1 := Finset.add_sum_erase univ f (mem_univ none)
    rw [Fintype.sum_option] at h1
    linarith
  obtain ⟨X, hX1, hX2⟩ := exists_elim Y L' hY none
    (fun X => s * (X none) ^ 2) (fun X => ((Y *ᵥ X) none) ^ 2 + lam * (∑ p, X (some p)) ^ 2)
    (by
      intro X
      rw [hsplit, hsplit]
      simp only [hL'some]
      have hYs := sum_sq_mulVec_of_transpose_mul Y s hYY X
      rw [Fintype.sum_option, Fintype.sum_option] at hYs
      have hL := hN fun p => X (some p)
      linarith)
  refine ⟨X none, ∑ p, X (some p), ?_⟩
  rw [hX2, hX1]; ring

end Cases

section Main

open GraphClassics.SymmetricDesign

/-- Clearing denominators: a rational solution with `X ≠ 0` or `Z ≠ 0` gives a nontrivial integer
one. -/
lemma exists_int_of_rat (n μ : ℤ) (X Y Z : ℚ) (hne : X ≠ 0 ∨ Z ≠ 0)
    (h : Z ^ 2 = n * X ^ 2 + μ * Y ^ 2) :
    ∃ x y z : ℤ, (x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) ∧ z ^ 2 = n * x ^ 2 + μ * y ^ 2 := by
  set D : ℚ := (X.den : ℚ) * Y.den * Z.den
  have hD : D ≠ 0 := by positivity
  refine ⟨X.num * Y.den * Z.den, Y.num * X.den * Z.den, Z.num * X.den * Y.den, ?_, ?_⟩
  · have hx : ((X.num * Y.den * Z.den : ℤ) : ℚ) = X * D := by
      push_cast; rw [← Rat.mul_den_eq_num X]; ring
    have hz : ((Z.num * X.den * Y.den : ℤ) : ℚ) = Z * D := by
      push_cast; rw [← Rat.mul_den_eq_num Z]; ring
    rcases hne with h0 | h0
    · left; intro hc
      have : X * D = 0 := by rw [← hx, hc]; simp
      exact h0 ((mul_eq_zero.1 this).resolve_right hD)
    · right; right; intro hc
      have : Z * D = 0 := by rw [← hz, hc]; simp
      exact h0 ((mul_eq_zero.1 this).resolve_right hD)
  · have hx : ((X.num * Y.den * Z.den : ℤ) : ℚ) = X * D := by
      push_cast; rw [← Rat.mul_den_eq_num X]; ring
    have hy : ((Y.num * X.den * Z.den : ℤ) : ℚ) = Y * D := by
      push_cast; rw [← Rat.mul_den_eq_num Y]; ring
    have hz : ((Z.num * X.den * Y.den : ℤ) : ℚ) = Z * D := by
      push_cast; rw [← Rat.mul_den_eq_num Z]; ring
    have : ((Z.num * X.den * Y.den : ℤ) : ℚ) ^ 2 = n * ((X.num * Y.den * Z.den : ℤ) : ℚ) ^ 2 +
        μ * ((Y.num * X.den * Z.den : ℤ) : ℚ) ^ 2 := by
      rw [hx, hy, hz, mul_pow, h]; ring
    exact_mod_cast this

variable {P B : Type*} [Fintype P] [Fintype B] [DecidableEq P] [DecidableEq B]
  {inc : P → B → Prop} [DecidableRel inc]

/-- **Bruck–Ryser–Chowla (1949–50), odd case.** If a symmetric 2-`(v, k, λ)` design exists with
`v` odd, then `z² = (k − λ) x² + (−1)^((v−1)/2) λ y²` has a solution in integers, not all zero. -/
theorem brc (hcard : Fintype.card P = Fintype.card B) {k lam : ℕ} (hk2 : 2 ≤ k)
    (hk : ∀ b, #(pts inc b) = k) (hl : ∀ p q, p ≠ q → #(blks2 inc p q) = lam)
    (hv : Odd (Fintype.card P)) :
    ∃ x y z : ℤ, (x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) ∧
      z ^ 2 = ((k : ℤ) - lam) * x ^ 2 + (-1) ^ ((Fintype.card P - 1) / 2) * lam * y ^ 2 := by
  classical
  have hr := card_blks hcard hk2 hk hl
  obtain ⟨b₀⟩ : Nonempty B := by
    rw [← Fintype.card_pos_iff, ← hcard]; exact hv.pos
  have hv2 : 2 ≤ Fintype.card P := by
    have : #(pts inc b₀) ≤ Fintype.card P := card_le_univ _
    rw [hk b₀] at this; omega
  obtain ⟨p₀, q₀, hpq⟩ : ∃ p q : P, p ≠ q := Fintype.one_lt_card_iff.1 (by omega)
  have hlk : lam ≤ k := by
    rw [← hl p₀ q₀ hpq, ← hr p₀]
    refine card_le_card fun b hb => ?_
    simp only [blks2, blks, mem_filter, mem_univ, true_and] at hb ⊢
    exact hb.1
  by_cases hkl : k = lam
  · exact ⟨1, 0, 0, Or.inl one_ne_zero, by subst hkl; ring⟩
  obtain ⟨a, b, c, d, habcd⟩ := Nat.sum_four_squares (k - lam)
  have hs : ((a : ℚ) ^ 2 + (b : ℚ) ^ 2 + (c : ℚ) ^ 2 + (d : ℚ) ^ 2) = (k : ℚ) - lam := by
    rw [← Nat.cast_sub hlk, ← habcd]; push_cast; ring
  have hs0 : ((a : ℚ) ^ 2 + (b : ℚ) ^ 2 + (c : ℚ) ^ 2 + (d : ℚ) ^ 2) ≠ 0 := by
    rw [hs]; intro h0
    exact hkl (by exact_mod_cast (sub_eq_zero.1 h0))
  set e := Fintype.equivOfCardEq hcard
  have hN : ∀ x : P → ℚ, ∑ j, (((Nq inc e)ᵀ *ᵥ x) j) ^ 2 =
      ((a : ℚ) ^ 2 + (b : ℚ) ^ 2 + (c : ℚ) ^ 2 + (d : ℚ) ^ 2) * ∑ p, x p ^ 2 +
        (lam : ℚ) * (∑ p, x p) ^ 2 := by
    intro x; rw [hs]; exact sum_sq_Nq hcard hk2 hk hl e x
  obtain ⟨t, ht⟩ := hv
  rcases Nat.even_or_odd t with ⟨m, hm⟩ | ⟨m, hm⟩
  · -- `v = 4m + 1`
    have hcardσ : Fintype.card (Option (Fin 4 × Fin m)) = Fintype.card P := by
      simp; omega
    obtain ⟨Z, S, hZS⟩ := caseA m a b c d lam hs0 (Fintype.equivOfCardEq hcardσ) _ hN
    have hsign : ((-1 : ℤ)) ^ ((Fintype.card P - 1) / 2) = 1 :=
      Even.neg_one_pow ⟨m, by omega⟩
    obtain ⟨x, y, z, hne, hxyz⟩ := exists_int_of_rat ((k : ℤ) - lam) lam 1 S Z
      (Or.inl one_ne_zero) (by rw [hZS, hs]; push_cast; ring)
    exact ⟨x, y, z, hne, by rw [hsign, hxyz]; ring⟩
  · -- `v = 4m + 3`
    have hcardσ : Fintype.card (Option P) = Fintype.card (Fin 4 × Fin (m + 1)) := by
      simp; omega
    obtain ⟨W, S, hWS⟩ := caseB (m + 1) a b c d lam hs0 (Fintype.equivOfCardEq hcardσ) _ hN
    have hsign : ((-1 : ℤ)) ^ ((Fintype.card P - 1) / 2) = -1 :=
      Odd.neg_one_pow ⟨m, by omega⟩
    obtain ⟨x, y, z, hne, hxyz⟩ := exists_int_of_rat ((k : ℤ) - lam) (-lam) W S 1
      (Or.inr one_ne_zero) (by
        rw [hs] at hWS; push_cast; linear_combination -hWS)
    exact ⟨x, y, z, hne, by rw [hsign, hxyz]; ring⟩

end Main

section BruckRyser

open GraphClassics.SymmetricDesign

/-- If `n X² = A² + B²` with `X ≠ 0`, then `n` is a sum of two squares. -/
lemma sum_two_sq_of_mul_sq {n X A B : ℕ} (hX : X ≠ 0) (h : n * X ^ 2 = A ^ 2 + B ^ 2) :
    ∃ a b : ℕ, n = a ^ 2 + b ^ 2 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨0, 0, rfl⟩
  have hN : ∃ a b : ℕ, n * X ^ 2 = a ^ 2 + b ^ 2 := ⟨A, B, h⟩
  rw [Nat.eq_sq_add_sq_iff] at hN ⊢
  intro q hq hq3
  have hqp : q.Prime := Nat.prime_of_mem_primeFactors hq
  have : Fact q.Prime := ⟨hqp⟩
  have hX2 : X ^ 2 ≠ 0 := pow_ne_zero 2 hX
  have hq' : q ∈ (n * X ^ 2).primeFactors := by
    rw [Nat.mem_primeFactors] at hq ⊢
    exact ⟨hqp, dvd_mul_of_dvd_left hq.2.1 _, mul_ne_zero hn.ne' hX2⟩
  have := hN q hq' hq3
  rw [padicValNat.mul hn.ne' hX2, padicValNat.pow X 2] at this
  exact (Nat.even_add.1 this).2 (even_two_mul _)

variable {P B : Type*} [Fintype P] [Fintype B] [DecidableEq P] [DecidableEq B]
  {inc : P → B → Prop} [DecidableRel inc]

/-- `(n² + n)/2` is odd when `n ≡ 1, 2 (mod 4)`. -/
lemma odd_half (n : ℕ) (hn : n % 4 = 1 ∨ n % 4 = 2) : Odd ((n ^ 2 + n + 1 - 1) / 2) := by
  rw [Nat.add_sub_cancel]
  obtain ⟨t, rfl | rfl⟩ : ∃ t, n = 4 * t + 1 ∨ n = 4 * t + 2 :=
    ⟨n / 4, by omega⟩
  · refine ⟨4 * t ^ 2 + 3 * t, ?_⟩
    rw [show (4 * t + 1) ^ 2 + (4 * t + 1) = 2 * (2 * (4 * t ^ 2 + 3 * t) + 1) by ring,
      Nat.mul_div_cancel_left _ (by norm_num)]
  · refine ⟨4 * t ^ 2 + 5 * t + 1, ?_⟩
    rw [show (4 * t + 2) ^ 2 + (4 * t + 2) = 2 * (2 * (4 * t ^ 2 + 5 * t + 1) + 1) by ring,
      Nat.mul_div_cancel_left _ (by norm_num)]

/-- **Bruck–Ryser (1949).** If a projective plane of order `n` exists, as a symmetric
2-`(n² + n + 1, n + 1, 1)` design, and `n ≡ 1` or `2 (mod 4)`, then `n` is a sum of two
squares. -/
theorem bruck_ryser (hcard : Fintype.card P = Fintype.card B) {n : ℕ}
    (hn : n % 4 = 1 ∨ n % 4 = 2) (hv : Fintype.card P = n ^ 2 + n + 1)
    (hk : ∀ b, #(pts inc b) = n + 1) (hl : ∀ p q, p ≠ q → #(blks2 inc p q) = 1) :
    ∃ a b : ℕ, n = a ^ 2 + b ^ 2 := by
  have hodd : Odd (Fintype.card P) := by
    have he : Even (n ^ 2 + n) := by
      have := Nat.even_mul_succ_self n
      rwa [show n * (n + 1) = n ^ 2 + n by ring] at this
    rw [hv]; exact he.add_one
  obtain ⟨x, y, z, hne, h⟩ := brc hcard (by omega) hk hl hodd
  rw [hv, (odd_half n hn).neg_one_pow] at h
  push_cast at h
  simp only [add_sub_cancel_right, neg_one_mul] at h
  have hx : x ≠ 0 := by
    intro hx0
    rw [hx0] at h
    have hz : z = 0 := by nlinarith [sq_nonneg z, sq_nonneg y]
    have hy : y = 0 := by nlinarith [sq_nonneg z, sq_nonneg y]
    rcases hne with h1 | h1 | h1 <;> contradiction
  refine sum_two_sq_of_mul_sq (X := x.natAbs) (A := z.natAbs) (B := y.natAbs)
    (Int.natAbs_ne_zero.2 hx) ?_
  have : ((n * x.natAbs ^ 2 : ℕ) : ℤ) = ((z.natAbs ^ 2 + y.natAbs ^ 2 : ℕ) : ℤ) := by
    push_cast; simp only [sq_abs]; linarith
  exact_mod_cast this

open Configuration Configuration.ProjectivePlane in
/-- **Bruck–Ryser for Mathlib's projective planes.** A finite projective plane
(`Configuration.ProjectivePlane`) whose order is `≡ 1` or `2 (mod 4)` has order a sum of two
squares. -/
theorem bruck_ryser_plane {Pt Ln : Type*} [Membership Pt Ln] [ProjectivePlane Pt Ln] [Fintype Pt]
    [Fintype Ln] (hn : order Pt Ln % 4 = 1 ∨ order Pt Ln % 4 = 2) :
    ∃ a b : ℕ, order Pt Ln = a ^ 2 + b ^ 2 := by
  classical
  refine bruck_ryser (inc := fun p l => p ∈ l) (card_points_eq_card_lines Pt Ln) hn
    (card_points Pt Ln) (fun l => ?_) (fun p q hpq => ?_)
  · rw [← pointCount_eq Pt l, pointCount, Nat.card_eq_fintype_card, Fintype.card_subtype]
    rfl
  · rw [card_eq_one]
    refine ⟨HasLines.mkLine hpq, ?_⟩
    ext l
    simp only [blks2, mem_filter, mem_univ, true_and, mem_singleton]
    constructor
    · rintro ⟨hp, hq⟩
      rcases Nondegenerate.eq_or_eq hp hq (HasLines.mkLine_ax hpq).1 (HasLines.mkLine_ax hpq).2
        with h | h
      · exact absurd h hpq
      · exact h
    · rintro rfl; exact HasLines.mkLine_ax hpq

/-- **No projective plane of order 6** (Tarry's 1900 result on Euler's 36 officers gives this
too): there is no symmetric 2-`(43, 7, 1)` design, since `6 ≡ 2 (mod 4)` is not a sum of two
squares. -/
theorem no_plane_six (inc : Fin 43 → Fin 43 → Prop) [DecidableRel inc]
    (hk : ∀ b, #(pts inc b) = 7) (hl : ∀ p q, p ≠ q → #(blks2 inc p q) = 1) : False := by
  obtain ⟨a, b, h⟩ := bruck_ryser (n := 6) rfl (Or.inr rfl) (by simp) hk hl
  have ha : a < 3 := by nlinarith
  have hb : b < 3 := by nlinarith
  have key : ∀ a < 3, ∀ b < 3, 6 ≠ a ^ 2 + b ^ 2 := by decide
  exact key a ha b hb h

/-- Control: the congruence condition is needed. The planar difference set `{0, 1, 3, 9}` in
`ℤ/13` gives a projective plane of order `3` (a symmetric 2-`(13, 4, 1)` design), and `3` is not a
sum of two squares. -/
theorem plane_three_control :
    (∀ b : Fin 13, #(pts (fun p b : Fin 13 => p - b ∈ ({0, 1, 3, 9} : Finset (Fin 13))) b) = 4) ∧
    (∀ p q : Fin 13, p ≠ q →
      #(blks2 (fun p b : Fin 13 => p - b ∈ ({0, 1, 3, 9} : Finset (Fin 13))) p q) = 1) ∧
    ¬ ∃ a b : ℕ, 3 = a ^ 2 + b ^ 2 := by
  refine ⟨by decide, by decide, ?_⟩
  rintro ⟨a, b, h⟩
  have ha : a < 2 := by nlinarith
  have hb : b < 2 := by nlinarith
  have key : ∀ a < 2, ∀ b < 2, 3 ≠ a ^ 2 + b ^ 2 := by decide
  exact key a ha b hb h

end BruckRyser

end GraphClassics.BruckRyserChowla
