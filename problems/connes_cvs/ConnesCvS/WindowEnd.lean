import ConnesCvS.WindowSign

/-!
# Rung E0: the window-end value `e_N ≠ 0` from H3 alone (any cutoff `x`) section 1. Theorem K2b (`WindowSign.window_sign`) needs H1-H3
for the SIGN of `e_N`. The fact that `e_N ≠ 0` needs only H3, the positive definiteness of `O_N − μ` (`OddPD`). H1 and H2
fail at the cutoff x = 3, because there the prime terms make `b_n` oscillate, but H3 holds there in float with margin
about 1.5e-5. Mathlib only, over `cvsMatrix a b` with `b` odd: nothing here depends on `x`.

| Lean name | statement |
|---|---|
| `oddPD_quad` | under H3, `Σ_j Σ_k (O_jk − μ δ_jk) x_j x_k > 0` for `x ≠ 0` on `1..N`, with `A = O_N − μ` written out |
| `sN_ne_zero` | **E0**: `ξ ≠ 0` an even eigenvector (`Q ξ = μ ξ`), `b` odd, H3 ⇒ `s = Σ_{|m| ≤ N} ξ_m ≠ 0` |
| `eN_ne_zero` | the same for the window-end value: `e_N = s/2 ≠ 0` |
| `end_identity` | under the same hypotheses, `w = −(j ξ_j)/s` solves `(O_N − μ) w = b` and `s (1 + 2 Σ_j w_j/j) = ξ_0` |
| `end_hyps_satisfiable_not_H2` | the hypotheses hold at an instance where H2 fails (`b_1 < 0`), so E0 really drops H2 |
-/

open Finset

noncomputable section

namespace ConnesCvS.WindowEnd

open ConnesCvS.WindowSign

/-- H3 as positivity of the quadratic form of `A = O_N − μ`. -/
theorem oddPD_quad {N : ℕ} {a b : ℤ → ℝ} {μ : ℝ} (H3 : OddPD N a b μ) (x : ℤ → ℝ)
    (hx : ∃ j ∈ pos N, x j ≠ 0) :
    0 < ∑ j ∈ pos N, ∑ k ∈ pos N, (oddM a b j k - if j = k then μ else 0) * x j * x k := by
  have h := H3 x hx
  have hrow : ∀ j ∈ pos N, ∑ k ∈ pos N, (oddM a b j k - if j = k then μ else 0) * x j * x k
      = ∑ k ∈ pos N, oddM a b j k * x j * x k - μ * x j ^ 2 := by
    intro j hj
    simp only [sub_mul, Finset.sum_sub_distrib, ite_mul, zero_mul, Finset.sum_ite_eq, if_pos hj]
    ring
  rw [Finset.sum_congr rfl hrow, Finset.sum_sub_distrib, ← Finset.mul_sum]
  linarith

/-- **Rung E0.** For `b` odd and `ξ ≠ 0` an even eigenvector of `cvsMatrix a b` on `{−N, …, N}` with eigenvalue `μ`,
H3 alone gives `s = Σ ξ_m ≠ 0`. Proof: if `s = 0`, CvS (16) (`displacement`) gives `(O_N − μ)(j ξ_j) = 0`, so H3 forces
`ξ_j = 0` for `j ≥ 1`, and then `ξ_0 = s = 0`. -/
theorem sN_ne_zero {N : ℕ} {a b ξ : ℤ → ℝ} {μ : ℝ}
    (hb : ∀ i ∈ idx N, b (-i) = -b i) (hξ : ∀ i ∈ idx N, ξ (-i) = ξ i)
    (heig : ∀ i ∈ idx N, qapply N a b ξ i = μ * ξ i)
    (hne : ∃ i ∈ idx N, ξ i ≠ 0) (H3 : OddPD N a b μ) :
    sN N ξ ≠ 0 := by
  have hdisp := displacement hb hξ heig
  have hseq := sN_eq hξ
  intro hs
  set x : ℤ → ℝ := fun k => k * ξ k with hx
  have hx0 : ∀ j ∈ pos N, x j = 0 := by
    by_contra hcon
    push Not at hcon
    have hpd := oddPD_quad H3 x hcon
    have : ∑ j ∈ pos N, ∑ k ∈ pos N, (oddM a b j k - if j = k then μ else 0) * x j * x k = 0 := by
      refine Finset.sum_eq_zero fun j hj => ?_
      have hd := hdisp j hj
      have hr : ∑ k ∈ pos N, (oddM a b j k - if j = k then μ else 0) * x k
          = ∑ k ∈ pos N, oddM a b j k * x k - μ * x j := by
        simp only [sub_mul, Finset.sum_sub_distrib, ite_mul, zero_mul, Finset.sum_ite_eq, if_pos hj]
      calc ∑ k ∈ pos N, (oddM a b j k - if j = k then μ else 0) * x j * x k
            = x j * ∑ k ∈ pos N, (oddM a b j k - if j = k then μ else 0) * x k := by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring
        _ = 0 := by rw [hr]; simp only [hx] at hd ⊢; rw [hd, hs]; ring
    linarith
  have hjpos : ∀ j ∈ pos N, (0 : ℝ) < j := by
    intro j hj; simp only [pos, Finset.mem_Icc] at hj; exact_mod_cast (show (0 : ℤ) < j by omega)
  have hξj : ∀ j ∈ pos N, ξ j = 0 := by
    intro j hj
    have := hx0 j hj
    simp only [hx] at this
    rcases mul_eq_zero.mp this with h | h
    · exact absurd h (hjpos j hj).ne'
    · exact h
  have hξ0 : ξ 0 = 0 := by
    have := hseq
    rw [hs, Finset.sum_eq_zero hξj] at this
    linarith
  obtain ⟨i, hi, hne⟩ := hne
  apply hne
  rcases lt_trichotomy i 0 with h | h | h
  · have hmi : -i ∈ pos N := by simp only [pos, idx, Finset.mem_Icc] at hi ⊢; omega
    rw [← hξ i hi]; exact hξj _ hmi
  · subst h; exact hξ0
  · exact hξj i (by simp only [pos, idx, Finset.mem_Icc] at hi ⊢; omega)

/-- The window-end value `e_N = H_N(L/2) = ξ_0/2 + Σ_j ξ_j` is `s/2`, hence nonzero under H3 alone. -/
theorem eN_ne_zero {N : ℕ} {a b ξ : ℤ → ℝ} {μ : ℝ}
    (hb : ∀ i ∈ idx N, b (-i) = -b i) (hξ : ∀ i ∈ idx N, ξ (-i) = ξ i)
    (heig : ∀ i ∈ idx N, qapply N a b ξ i = μ * ξ i)
    (hne : ∃ i ∈ idx N, ξ i ≠ 0) (H3 : OddPD N a b μ) :
    eN N ξ = sN N ξ / 2 ∧ eN N ξ ≠ 0 := by
  have hseq := sN_eq hξ
  have heN : eN N ξ = sN N ξ / 2 := by unfold eN; linarith [hseq]
  refine ⟨heN, ?_⟩
  rw [heN]
  exact div_ne_zero (sN_ne_zero hb hξ heig hne H3) two_ne_zero

/-- Under H3 alone: `w = −(j ξ_j)/s` solves `(O_N − μ) w = b`, and `s (1 + β) = ξ_0` with `β = 2 Σ_j w_j/j`.
(The sign of `1 + β`, hence of `e_N` relative to `ξ_0`, is NOT claimed; X3_END.md section 2.) -/
theorem end_identity {N : ℕ} {a b ξ : ℤ → ℝ} {μ : ℝ}
    (hb : ∀ i ∈ idx N, b (-i) = -b i) (hξ : ∀ i ∈ idx N, ξ (-i) = ξ i)
    (heig : ∀ i ∈ idx N, qapply N a b ξ i = μ * ξ i)
    (hne : ∃ i ∈ idx N, ξ i ≠ 0) (H3 : OddPD N a b μ) :
    (∀ j ∈ pos N, ∑ k ∈ pos N, oddM a b j k * (-(k * ξ k) / sN N ξ) - μ * (-(j * ξ j) / sN N ξ) = b j) ∧
      sN N ξ * (1 + 2 * ∑ j ∈ pos N, (-(j * ξ j) / sN N ξ) / j) = ξ 0 := by
  have hdisp := displacement hb hξ heig
  have hseq := sN_eq hξ
  have hs0 := sN_ne_zero hb hξ heig hne H3
  set s := sN N ξ with hs_def
  have hjpos : ∀ j ∈ pos N, (0 : ℝ) < j := by
    intro j hj; simp only [pos, Finset.mem_Icc] at hj; exact_mod_cast (show (0 : ℤ) < j by omega)
  refine ⟨fun j hj => ?_, ?_⟩
  · have hd := hdisp j hj
    have : ∑ k ∈ pos N, oddM a b j k * (-(k * ξ k) / s) - μ * (-(j * ξ j) / s)
        = -(∑ k ∈ pos N, oddM a b j k * (k * ξ k) - μ * (j * ξ j)) / s := by
      have e : ∀ k, oddM a b j k * (-(k * ξ k) / s) = (oddM a b j k * (k * ξ k)) * (-1 / s) :=
        fun k => by ring
      simp_rw [e]
      rw [← Finset.sum_mul]
      ring
    rw [this, hd]; field_simp
  · have hsum : s * ∑ j ∈ pos N, (-(j * ξ j) / s) / j = -∑ j ∈ pos N, ξ j := by
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j hj => ?_
      have := (hjpos j hj).ne'
      field_simp
    rw [mul_add, mul_one, ← mul_assoc, mul_comm s 2, mul_assoc, hsum]
    linarith

/-- Non-vacuity, and H2 really is dropped: `N = 1`, `a = 0`, `b(n) = −n`, `ξ = (1, 1, 1)`, `μ = −2`. Then `b` is odd,
`ξ` is an even eigenvector, H3 holds (`O_11 = 1 > −2`), and H2 fails (`b_1 = −1`). -/
theorem end_hyps_satisfiable_not_H2 :
    ∃ (N : ℕ) (a b ξ : ℤ → ℝ) (μ : ℝ),
      (∀ i ∈ idx N, b (-i) = -b i) ∧ (∀ i ∈ idx N, ξ (-i) = ξ i) ∧
      (∀ i ∈ idx N, qapply N a b ξ i = μ * ξ i) ∧ (∃ i ∈ idx N, ξ i ≠ 0) ∧ OddPD N a b μ ∧
      ¬ (∀ j ∈ pos N, 0 < b j) := by
  refine ⟨1, fun _ => 0, fun n => -n, fun _ => 1, -2, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i _; push_cast; ring
  · intro i _; rfl
  · intro i hi
    have : idx 1 = {-1, 0, 1} := by decide
    rw [this] at hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    unfold qapply cvsMatrix
    rw [this]
    rcases hi with rfl | rfl | rfl <;> norm_num [Finset.sum_insert, Finset.sum_singleton]
  · exact ⟨0, by simp [idx], by norm_num⟩
  · intro x hx
    have hp : pos 1 = {1} := by decide
    rw [hp] at hx ⊢
    simp only [Finset.mem_singleton, exists_eq_left] at hx
    simp only [Finset.sum_singleton, oddM, cvsMatrix]
    norm_num
    have := mul_self_pos.mpr hx
    linarith
  · intro h
    have := h 1 (by decide)
    norm_num at this

end ConnesCvS.WindowEnd
