import ConnesCvS.PsdCert

/-!
# Chain step L2d, part a: certificate tools with a rounding residual

`PsdCert.certOK` needs `M − σI = L D Lᵀ` exactly. With rounded factors the identity holds only up to a residual, so
`certOKr` checks `|M_ij − [i=j]σ − (L D Lᵀ)_ij| ≤ ρ` (kernel `decide` on `ℤ`), and `quad_ge_of_certr` gives
`xᵀBx ≥ ((σ − nρ)/S − nδ)|x|²` for every real `B` with `|B_ij − M_ij/S| ≤ δ`. The matrix `M` is a function, so it can
be computed inside the check from a stored centre (shift by a diagonal, add a rank-one term) instead of stored.
`quad_abs_err` and `isum2_cast` turn a real quadratic form at an integer vector into an integer computation.
-/

open Finset

namespace ConnesCvS.CertTools

open PsdCert

/-- The residual-tolerant certificate check. -/
def certOKr (n : ℕ) (M : ℕ → ℕ → ℤ) (Lr : List (List ℤ)) (D : List ℤ) (σ ρ : ℤ) : Bool :=
  (List.range n).all (fun k => decide (0 ≤ D.getD k 0)) &&
  (List.range n).all fun i => (List.range n).all fun j =>
    decide (|M i j - (if i = j then σ else 0) - lsum n (fun k => ent Lr i k * D.getD k 0 * ent Lr j k)| ≤ ρ)

lemma certOKr_sound {n : ℕ} {M : ℕ → ℕ → ℤ} {Lr : List (List ℤ)} {D : List ℤ} {σ ρ : ℤ}
    (h : certOKr n M Lr D σ ρ = true) :
    (∀ k < n, 0 ≤ D.getD k 0) ∧ ∀ i < n, ∀ j < n,
      |M i j - (if i = j then σ else 0) - ∑ k ∈ range n, ent Lr i k * D.getD k 0 * ent Lr j k| ≤ ρ := by
  unfold certOKr at h
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq] at h
  refine ⟨h.1, fun i hi j hj => ?_⟩
  rw [← lsum_eq]; exact h.2 i hi j hj

/-- `|xᵀEx| ≤ δ (Σ|x_i|)²` when `|E_ij| ≤ δ`. -/
lemma quad_abs_err {n : ℕ} (x : Fin n → ℝ) (E : Fin n → Fin n → ℝ) {δ : ℝ} (hE : ∀ i j, |E i j| ≤ δ) :
    |∑ i, ∑ j, x i * E i j * x j| ≤ δ * (∑ i, |x i|) ^ 2 := by
  have h2 : ∑ i, ∑ j, |x i| * δ * |x j| = δ * (∑ i, |x i|) ^ 2 := by
    rw [sq, sum_mul_sum, mul_sum]
    exact sum_congr rfl fun i _ => by rw [mul_sum]; exact sum_congr rfl fun j _ => by ring
  rw [← h2]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => (abs_sum_le_sum_abs _ _).trans
    (sum_le_sum fun j _ => ?_))
  rw [abs_mul, abs_mul]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hE i j) (abs_nonneg _)) (abs_nonneg _)

/-- **Robust PSD with a rounding residual.** -/
theorem quad_ge_of_certr {n : ℕ} {M : ℕ → ℕ → ℤ} {Lr : List (List ℤ)} {D : List ℤ} {σ ρ : ℤ}
    (hc : certOKr n M Lr D σ ρ = true) {S : ℝ} (hS : 0 < S) {δ : ℝ} (B : Fin n → Fin n → ℝ)
    (hB : ∀ i j : Fin n, |B i j - M i j / S| ≤ δ) (x : Fin n → ℝ) :
    ((σ - n * ρ) / S - n * δ) * ∑ i, x i ^ 2 ≤ ∑ i, ∑ j, x i * B i j * x j := by
  obtain ⟨hD, hM⟩ := certOKr_sound hc
  set P : Fin n → Fin n → ℝ := fun i j => ∑ k : Fin n, (ent Lr i k : ℝ) * D.getD k 0 * ent Lr j k
  set E : Fin n → Fin n → ℝ := fun i j => B i j - (if (i : ℕ) = j then (σ : ℝ) / S else 0) - P i j / S
  have hE : ∀ i j, |E i j| ≤ ρ / S + δ := by
    intro i j
    have h1 := hM i i.2 j j.2
    rw [← Fin.sum_univ_eq_sum_range (fun k => ent Lr i k * D.getD k 0 * ent Lr j k)] at h1
    have h1' : |((M i j : ℝ) - (if (i : ℕ) = j then (σ : ℝ) else 0) - P i j)| ≤ ρ := by
      have h1r : ((|M i j - (if (i : ℕ) = j then σ else 0) - ∑ k : Fin n, ent Lr i k * D.getD k 0 * ent Lr j k| : ℤ) : ℝ)
          ≤ ρ := by exact_mod_cast h1
      push_cast at h1r
      split_ifs at h1r ⊢ <;> simpa [P] using h1r
    have : E i j = (B i j - M i j / S) + ((M i j : ℝ) - (if (i : ℕ) = j then (σ : ℝ) else 0) - P i j) / S := by
      simp only [E]; split_ifs <;> field_simp <;> ring
    rw [this]
    refine (abs_add_le _ _).trans ?_
    rw [abs_div, abs_of_pos hS]
    have := div_le_div_of_nonneg_right h1' hS.le
    linarith [hB i j]
  have hsplit : ∑ i, ∑ j, x i * B i j * x j = ∑ i : Fin n, ∑ j : Fin n, x i * (if (i : ℕ) = j then (σ : ℝ) / S else 0) * x j +
      (1 / S) * ∑ i, ∑ j, x i * P i j * x j + ∑ i, ∑ j, x i * E i j * x j := by
    rw [mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun j _ => by simp only [E]; field_simp; ring
  have hpsd : 0 ≤ ∑ i, ∑ j, x i * P i j * x j := by
    rw [quad_ldl x (fun k => (D.getD k 0 : ℝ)) (fun i k => (ent Lr i k : ℝ))]
    exact sum_nonneg fun k _ => mul_nonneg (by exact_mod_cast hD k k.2) (sq_nonneg _)
  rw [hsplit, quad_diag]
  have herr := quad_err x E hE
  have h1S : 0 ≤ (1 / S) * ∑ i, ∑ j, x i * P i j * x j := mul_nonneg (by positivity) hpsd
  have : ((σ - n * ρ) / S - n * δ) * ∑ i, x i ^ 2 = (σ : ℝ) / S * ∑ i, x i ^ 2 - n * (ρ / S + δ) * ∑ i, x i ^ 2 := by
    field_simp; ring
  rw [this]; linarith

/-- A double sum of integers, cast to `ℝ`, as an integer `lsum` (kernel-computable). -/
lemma isum2_cast {n : ℕ} (f : ℕ → ℕ → ℤ) :
    ∑ i : Fin n, ∑ j : Fin n, (f i j : ℝ) = (lsum n (fun i => lsum n (fun j => f i j)) : ℤ) := by
  rw [lsum_eq]; push_cast
  rw [← Fin.sum_univ_eq_sum_range]
  exact sum_congr rfl fun i _ => by rw [lsum_eq]; push_cast; rw [← Fin.sum_univ_eq_sum_range]

lemma isum_cast {n : ℕ} (f : ℕ → ℤ) : ∑ i : Fin n, (f i : ℝ) = (lsum n f : ℤ) := by
  rw [lsum_eq]; push_cast; rw [← Fin.sum_univ_eq_sum_range]

/-- Satisfiability witness: an exact certificate passes with residual `0`. -/
example : certOKr 2 (ent [[2, 1], [1, 2]]) [[1, 0], [1, 1]] [1, 0] 1 0 = true := by decide

end ConnesCvS.CertTools
