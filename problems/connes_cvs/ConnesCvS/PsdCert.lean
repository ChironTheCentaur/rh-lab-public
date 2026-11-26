import Mathlib

/-!
# Chain step L2a: positive definiteness from an exact integer certificate, robust to interval entries

A real `n × n` matrix `B` is known only up to `|B_ij − M_ij/S| ≤ δ` (`M` integer, `S > 0`). An integer certificate
`M − σ I = L D Lᵀ` with `D ≥ 0`, checked by `decide` on lists (`certOK`), gives

    xᵀ B x ≥ (σ/S − n δ) |x|²      for every x.

The check is a `Bool` computation on `List ℤ` (kernel `decide`; no `native_decide`); `certOK_sound` turns it into
the real identity.
-/

open Finset

namespace ConnesCvS.PsdCert

/-- Entry `(i, j)` of a list-of-rows matrix (0 outside). -/
def ent (M : List (List ℤ)) (i j : ℕ) : ℤ := (M.getD i []).getD j 0

/-- `Σ_{k<n} f k` as a list sum (kernel-friendly). -/
def lsum (n : ℕ) (f : ℕ → ℤ) : ℤ := ((List.range n).map f).sum

lemma lsum_eq (n : ℕ) (f : ℕ → ℤ) : lsum n f = ∑ k ∈ range n, f k := by
  unfold lsum; rw [Finset.sum_eq_multiset_sum]; rfl

/-- The certificate check: `D ≥ 0` and `M − σ I = L D Lᵀ` entrywise. -/
def certOK (n : ℕ) (M Lr : List (List ℤ)) (D : List ℤ) (σ : ℤ) : Bool :=
  (List.range n).all (fun k => decide (0 ≤ D.getD k 0)) &&
  (List.range n).all fun i => (List.range n).all fun j =>
    ent M i j - (if i = j then σ else 0) == lsum n (fun k => ent Lr i k * D.getD k 0 * ent Lr j k)

lemma certOK_sound {n : ℕ} {M Lr : List (List ℤ)} {D : List ℤ} {σ : ℤ} (h : certOK n M Lr D σ = true) :
    (∀ k < n, 0 ≤ D.getD k 0) ∧ ∀ i < n, ∀ j < n,
      ent M i j - (if i = j then σ else 0) = ∑ k ∈ range n, ent Lr i k * D.getD k 0 * ent Lr j k := by
  unfold certOK at h
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq, beq_iff_eq] at h
  refine ⟨h.1, fun i hi j hj => ?_⟩
  rw [h.2 i hi j hj, lsum_eq]

/-- `(Σ |x_i|)² ≤ n Σ x_i²`. -/
lemma sq_sum_abs_le {n : ℕ} (x : Fin n → ℝ) : (∑ i, |x i|) ^ 2 ≤ n * ∑ i, x i ^ 2 := by
  have := Finset.sum_mul_sq_le_sq_mul_sq univ (fun _ => (1 : ℝ)) (fun i => |x i|)
  simp only [one_mul, one_pow, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, sq_abs] at this
  exact this

lemma quad_ldl {n : ℕ} (x D : Fin n → ℝ) (L : Fin n → Fin n → ℝ) :
    ∑ i, ∑ j, x i * (∑ k, L i k * D k * L j k) * x j = ∑ k, D k * (∑ i, L i k * x i) ^ 2 := by
  simp_rw [sq, sum_mul_sum, mul_sum, sum_mul]
  conv_lhs => enter [2, i]; rw [sum_comm]
  rw [sum_comm]
  refine sum_congr rfl fun k _ => sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  ring

lemma quad_diag {n : ℕ} (x : Fin n → ℝ) (c : ℝ) :
    ∑ i : Fin n, ∑ j : Fin n, x i * (if (i : ℕ) = j then c else 0) * x j = c * ∑ i, x i ^ 2 := by
  simp_rw [Fin.val_inj, mul_ite, mul_zero, ite_mul, zero_mul, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_ite_eq]; simp only [mem_univ, ite_true]; ring

/-- `|Σ_ij x_i E_ij x_j| ≤ n δ |x|²` when `|E_ij| ≤ δ`. -/
lemma quad_err {n : ℕ} (x : Fin n → ℝ) (E : Fin n → Fin n → ℝ) {δ : ℝ} (hE : ∀ i j, |E i j| ≤ δ) :
    -(n * δ * ∑ i, x i ^ 2) ≤ ∑ i, ∑ j, x i * E i j * x j := by
  rcases Nat.eq_zero_or_pos n with h | h
  · subst h; simp
  have hδ : 0 ≤ δ := (abs_nonneg _).trans (hE ⟨0, h⟩ ⟨0, h⟩)
  have h1 : ∀ i j, -(|x i| * δ * |x j|) ≤ x i * E i j * x j := by
    intro i j
    have : |x i * E i j * x j| ≤ |x i| * δ * |x j| := by
      rw [abs_mul, abs_mul]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hE i j) (abs_nonneg _)) (abs_nonneg _)
    exact (neg_le_neg this).trans (neg_abs_le _)
  have h2 : ∑ i, ∑ j, |x i| * δ * |x j| = δ * (∑ i, |x i|) ^ 2 := by
    rw [sq, sum_mul_sum, mul_sum]
    exact sum_congr rfl fun i _ => by rw [mul_sum]; exact sum_congr rfl fun j _ => by ring
  have h3 := sq_sum_abs_le x
  calc -(n * δ * ∑ i, x i ^ 2) ≤ -(δ * (∑ i, |x i|) ^ 2) := by nlinarith
    _ = ∑ i, -∑ j, |x i| * δ * |x j| := by rw [← h2, sum_neg_distrib]
    _ ≤ ∑ i, ∑ j, x i * E i j * x j := by
      refine sum_le_sum fun i _ => ?_
      rw [← sum_neg_distrib]
      exact sum_le_sum fun j _ => h1 i j

/-- **Robust PSD.** `|B_ij − M_ij/S| ≤ δ` and a certificate for `M − σ I` give `xᵀBx ≥ (σ/S − nδ)|x|²`. -/
theorem quad_ge_of_cert {n : ℕ} {M Lr : List (List ℤ)} {D : List ℤ} {σ : ℤ} (hc : certOK n M Lr D σ = true)
    {S : ℝ} (hS : 0 < S) {δ : ℝ} (B : Fin n → Fin n → ℝ) (hB : ∀ i j : Fin n, |B i j - ent M i j / S| ≤ δ)
    (x : Fin n → ℝ) :
    (σ / S - n * δ) * ∑ i, x i ^ 2 ≤ ∑ i, ∑ j, x i * B i j * x j := by
  obtain ⟨hD, hM⟩ := certOK_sound hc
  have e : ∀ i j : Fin n, (ent M i j : ℝ) / S = (if (i : ℕ) = j then (σ : ℝ) / S else 0) +
      ∑ k : Fin n, ((ent Lr i k : ℝ) / S) * D.getD k 0 * ent Lr j k := by
    intro i j
    have := hM i i.2 j j.2
    rw [← Fin.sum_univ_eq_sum_range (fun k => ent Lr i k * D.getD k 0 * ent Lr j k)] at this
    have h3 : (ent M i j : ℝ) = (if (i : ℕ) = j then (σ : ℝ) else 0) +
        ∑ k : Fin n, (ent Lr i k : ℝ) * D.getD k 0 * ent Lr j k := by
      have h4 := congrArg (fun z : ℤ => (z : ℝ)) this
      push_cast at h4
      split_ifs at h4 ⊢ <;> linarith
    rw [h3, add_div, sum_div]
    congr 1
    · split_ifs <;> simp
    · exact sum_congr rfl fun k _ => by ring
  have hexp : ∑ i, ∑ j, x i * B i j * x j =
      ∑ i : Fin n, ∑ j : Fin n, x i * (if (i : ℕ) = j then (σ : ℝ) / S else 0) * x j +
      ∑ i : Fin n, ∑ j : Fin n, x i * (∑ k : Fin n, ((ent Lr i k : ℝ) / S) * D.getD k 0 * ent Lr j k) * x j +
      ∑ i : Fin n, ∑ j : Fin n, x i * (B i j - ent M i j / S) * x j := by
    rw [← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [← sum_add_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun j _ => by rw [e i j]; ring
  have hpsd : 0 ≤ ∑ i : Fin n, ∑ j : Fin n,
      x i * (∑ k : Fin n, ((ent Lr i k : ℝ) / S) * D.getD k 0 * ent Lr j k) * x j := by
    have := quad_ldl x (fun k => (D.getD k 0 : ℝ)) (fun i k => (ent Lr i k : ℝ))
    have h' : ∀ i j : Fin n, (∑ k : Fin n, ((ent Lr i k : ℝ) / S) * D.getD k 0 * ent Lr j k) =
        (1 / S) * ∑ k : Fin n, (ent Lr i k : ℝ) * D.getD k 0 * ent Lr j k := by
      intro i j; rw [mul_sum]; exact sum_congr rfl fun k _ => by ring
    simp_rw [h']
    have h'' : ∑ i : Fin n, ∑ j : Fin n, x i * ((1 / S) * ∑ k : Fin n, (ent Lr i k : ℝ) * D.getD k 0 *
        ent Lr j k) * x j = (1 / S) * ∑ i : Fin n, ∑ j : Fin n, x i * (∑ k : Fin n, (ent Lr i k : ℝ) *
        D.getD k 0 * ent Lr j k) * x j := by
      rw [mul_sum]; refine sum_congr rfl fun i _ => ?_; rw [mul_sum]
      exact sum_congr rfl fun j _ => by ring
    rw [h'', this]
    apply mul_nonneg (by positivity)
    exact sum_nonneg fun k _ => mul_nonneg (by exact_mod_cast hD k k.2) (sq_nonneg _)
  rw [hexp, quad_diag]
  have := quad_err x (fun i j => B i j - ent M i j / S) hB
  nlinarith

/-- Satisfiability witness: `[[2,1],[1,2]] − 1·I = [[1,0],[1,1]]·diag(1,0)·[[1,0],[1,1]]ᵀ`. -/
example : certOK 2 [[2, 1], [1, 2]] [[1, 0], [1, 1]] [1, 0] 1 = true := by decide

end ConnesCvS.PsdCert
