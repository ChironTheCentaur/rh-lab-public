import Mathlib

/-!
# Two test vectors give two large eigenvalues

For a real symmetric matrix `A`, if two nonzero vectors `f, g` are orthogonal, `A`-orthogonal
(`f ⬝ᵥ A g = 0`), and both have Rayleigh quotient `≥ θ`, then at least two eigenvalues of `A`
(counted with multiplicity, i.e. two distinct indices of `IsHermitian.eigenvalues`) are `≥ θ`. This is
the min–max step of Nilli's proof of the Alon–Boppana bound: `λ₂(A) ≥ θ`.

* `quad_eq_sum`: `h ⬝ᵥ A h = ∑ⱼ μⱼ wⱼ²` and `h ⬝ᵥ h = ∑ⱼ wⱼ²` for `w = Uᵀ h`, `U` the eigenvector
  matrix.
* `two_eigenvalues_ge`: the statement above.
-/

open Finset Matrix

set_option linter.unusedSectionVars false

noncomputable section

namespace LeanClassics.AlonBoppanaSpectral

variable {n : Type*} [Fintype n] [DecidableEq n] {A : Matrix n n ℝ} (hA : A.IsHermitian)

/-- The orthogonal matrix of eigenvectors (columns). -/
def U : Matrix n n ℝ := (hA.eigenvectorUnitary : Matrix n n ℝ)

lemma U_transpose_mul : (U hA)ᵀ * U hA = 1 := by
  have := Unitary.coe_star_mul_self hA.eigenvectorUnitary
  rwa [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] at this

lemma U_mul_transpose : U hA * (U hA)ᵀ = 1 := by
  have := Unitary.coe_mul_star_self hA.eigenvectorUnitary
  simp only [Unitary.coe_star, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] at this
  exact this

lemma mul_U : A * U hA = U hA * diagonal hA.eigenvalues := by
  ext i j
  rw [mul_diagonal, mul_apply]
  have h := congrFun (hA.mulVec_eigenvectorBasis j) i
  simp only [mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at h
  simp only [U, IsHermitian.eigenvectorUnitary_apply]
  rw [h, mul_comm]

/-- Coordinates in the eigenbasis. -/
def coord (h : n → ℝ) : n → ℝ := (U hA)ᵀ *ᵥ h

lemma eq_U_coord (h : n → ℝ) : h = U hA *ᵥ coord hA h := by
  rw [coord, mulVec_mulVec, U_mul_transpose, one_mulVec]

theorem quad_eq_sum (h : n → ℝ) :
    h ⬝ᵥ (A *ᵥ h) = ∑ j, hA.eigenvalues j * coord hA h j ^ 2 ∧
      h ⬝ᵥ h = ∑ j, coord hA h j ^ 2 := by
  have key : ∀ v : n → ℝ, h ⬝ᵥ (U hA *ᵥ v) = coord hA h ⬝ᵥ v := by
    intro v; rw [dotProduct_mulVec, coord, mulVec_transpose]
  constructor
  · conv_lhs => rw [eq_U_coord hA h]
    rw [mulVec_mulVec, mul_U, ← mulVec_mulVec, ← eq_U_coord hA h, key]
    simp only [dotProduct, mulVec_diagonal]
    exact sum_congr rfl fun j _ => by ring
  · nth_rewrite 2 [eq_U_coord hA h]
    rw [key]
    simp only [dotProduct]
    exact sum_congr rfl fun j _ => by ring

lemma coord_add (f g : n → ℝ) (a b : ℝ) :
    coord hA (a • f + b • g) = a • coord hA f + b • coord hA g := by
  simp [coord, mulVec_add, mulVec_smul]

lemma coord_ne_zero {h : n → ℝ} (hh : h ≠ 0) : ∃ j, coord hA h j ≠ 0 := by
  by_contra hc
  push Not at hc
  have : coord hA h = 0 := funext hc
  exact hh (by rw [eq_U_coord hA h, this, mulVec_zero])

/-- If every coordinate of `h ≠ 0` with nonzero weight sits on an eigenvalue `< θ`, the Rayleigh quotient
of `h` is `< θ`. -/
lemma quad_lt {θ : ℝ} {h : n → ℝ} (hh : h ≠ 0)
    (hsmall : ∀ j, coord hA h j ≠ 0 → hA.eigenvalues j < θ) :
    h ⬝ᵥ (A *ᵥ h) < θ * (h ⬝ᵥ h) := by
  obtain ⟨h1, h2⟩ := quad_eq_sum hA h
  rw [h1, h2, mul_sum]
  obtain ⟨j₀, hj₀⟩ := coord_ne_zero hA hh
  refine sum_lt_sum (fun j _ => ?_) ⟨j₀, mem_univ _, ?_⟩
  · by_cases hj : coord hA h j = 0
    · simp [hj]
    · exact mul_le_mul_of_nonneg_right (hsmall j hj).le (sq_nonneg _)
  · exact mul_lt_mul_of_pos_right (hsmall j₀ hj₀) (by positivity)

include hA in
lemma dot_mulVec_comm (f g : n → ℝ) : g ⬝ᵥ (A *ᵥ f) = f ⬝ᵥ (A *ᵥ g) := by
  rw [dotProduct_mulVec, ← mulVec_transpose, dotProduct_comm]
  have hT : Aᵀ = A := by
    have : Aᴴ = A := hA
    rwa [conjTranspose_eq_transpose_of_trivial] at this
  rw [hT]

/-- **Two test vectors, two eigenvalues.** -/
theorem two_eigenvalues_ge {θ : ℝ} {f g : n → ℝ} (hf : f ≠ 0) (hg : g ≠ 0) (hfg : f ⬝ᵥ g = 0)
    (hAfg : f ⬝ᵥ (A *ᵥ g) = 0) (hθf : θ * (f ⬝ᵥ f) ≤ f ⬝ᵥ (A *ᵥ f))
    (hθg : θ * (g ⬝ᵥ g) ≤ g ⬝ᵥ (A *ᵥ g)) :
    ∃ i j, i ≠ j ∧ θ ≤ hA.eigenvalues i ∧ θ ≤ hA.eigenvalues j := by
  by_contra hcon
  push Not at hcon
  by_cases hex : ∃ i₀, θ ≤ hA.eigenvalues i₀
  · obtain ⟨i₀, hi₀⟩ := hex
    have hlt : ∀ j, j ≠ i₀ → hA.eigenvalues j < θ := fun j hj => hcon i₀ j (Ne.symm hj) hi₀
    set a := coord hA g i₀
    set b := -coord hA f i₀
    by_cases hab : a = 0 ∧ b = 0
    · have hf0 : coord hA f i₀ = 0 := by have := hab.2; simp only [b, neg_eq_zero] at this; exact this
      have := quad_lt hA hf (θ := θ) fun j hj => hlt j (by rintro rfl; exact hj hf0)
      linarith
    · set h := a • f + b • g
      have hgf : g ⬝ᵥ f = 0 := by rw [dotProduct_comm]; exact hfg
      have hgAf : g ⬝ᵥ (A *ᵥ f) = 0 := by rw [dot_mulVec_comm hA]; exact hAfg
      have hhh : h ⬝ᵥ h = a ^ 2 * (f ⬝ᵥ f) + b ^ 2 * (g ⬝ᵥ g) := by
        simp only [h, add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul,
          hfg, hgf]
        ring
      have hhAh : h ⬝ᵥ (A *ᵥ h) = a ^ 2 * (f ⬝ᵥ (A *ᵥ f)) + b ^ 2 * (g ⬝ᵥ (A *ᵥ g)) := by
        simp only [h, mulVec_add, mulVec_smul, add_dotProduct, dotProduct_add, smul_dotProduct,
          dotProduct_smul, smul_eq_mul, hAfg, hgAf]
        ring
      have hff : 0 < f ⬝ᵥ f := by
        rcases (dotProduct_self_star_pos_iff (v := f)).mpr hf with h'
        simpa using h'
      have hgg : 0 < g ⬝ᵥ g := by
        rcases (dotProduct_self_star_pos_iff (v := g)).mpr hg with h'
        simpa using h'
      have hh : h ≠ 0 := by
        intro h0
        have : h ⬝ᵥ h = 0 := by rw [h0, zero_dotProduct]
        rw [hhh] at this
        have hpa := mul_nonneg (sq_nonneg a) hff.le
        have hpb := mul_nonneg (sq_nonneg b) hgg.le
        have ha2 : a ^ 2 * (f ⬝ᵥ f) = 0 := by linarith
        have hb2 : b ^ 2 * (g ⬝ᵥ g) = 0 := by linarith
        have ha : a = 0 := by
          rcases mul_eq_zero.mp ha2 with h' | h'
          · exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h'
          · linarith
        have hb : b = 0 := by
          rcases mul_eq_zero.mp hb2 with h' | h'
          · exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h'
          · linarith
        exact hab ⟨ha, hb⟩
      have hc0 : coord hA h i₀ = 0 := by
        rw [coord_add]
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, a, b]
        ring
      have := quad_lt hA hh (θ := θ) fun j hj => hlt j (by rintro rfl; exact hj hc0)
      rw [hhh, hhAh] at this
      nlinarith [mul_le_mul_of_nonneg_left hθf (sq_nonneg a),
        mul_le_mul_of_nonneg_left hθg (sq_nonneg b)]
  · push Not at hex
    have := quad_lt hA hf (θ := θ) fun j _ => hex j
    linarith

end LeanClassics.AlonBoppanaSpectral
