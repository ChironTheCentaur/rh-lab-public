import ConnesCvS.Theorem56

/-!
# Rung K2b in Lean: the window-end value `e_N > 0` and `ξ_j < 0` (x = 2 chain, Lean rung K-L1)

Lean version of Theorem K2b of `problems/connes_approximants/AUTOCORR_K2B.md`. Mathlib only, over
`ConnesCvS.cvsMatrix` (CvS (11)) and CvS (16) (`cvsMatrix_mul_sub`).

Setting: `q = cvsMatrix a b` on `{−N, …, N}`, `b` odd, `ξ` an even eigenvector, `Q ξ = μ ξ`. The odd block in the
coordinates `g_j = (e_j − e_{−j})/√2` is `O_jk = q(j, k) − q(j, −k)` (`oddM`), `1 ≤ j, k ≤ N`.

Hypotheses of the report, here as hypotheses of the theorem (their Arb certificates are AUTOCORR_K2B.md section 2):
* H1 `b_{j+1}/(j+1) < b_j/j` for `1 ≤ j < N`;  * H2 `b_j > 0` for `1 ≤ j ≤ N`;
* H3 `O_N − μ` positive definite (`OddPD`: `μ |x|² < xᵀ O_N x` for every `x ≠ 0` on `1..N`).

| Lean name | statement |
|---|---|
| `oddM_nonpos` | H1 (chained) makes every off-diagonal entry of `O_N` `≤ 0` (`O_N` is a Z-matrix) |
| `pos_of_zmatrix` | a positive definite Z-matrix `A` and `A w = r` with `r > 0` give `w > 0` (negative-part argument; no inverse, no Neumann series) |
| `displacement` | CvS (16) on the odd block: `(O_N − μ)(j ξ_j) = −s b`, `s = Σ_{|m| ≤ N} ξ_m` |
| `window_sign` | **Theorem K2b**: under H1–H3, `ξ ≠ 0`, `ξ_0 ≥ 0`: `s > 0`, `ξ_0 > 0`, `ξ_j < 0` for `1 ≤ j ≤ N`, `e_N = ξ_0/2 + Σ_j ξ_j > 0`, `w = −(j ξ_j)/s > 0` solves `(O_N − μ) w = b`, and `s (1 + 2 Σ w_j/j) = ξ_0` |
| `H1_of_lemmaA`, `H2_of_lemmaA` | H1, H2 from Lemma A of EVERYN_REPORT.md: `|b_n − 1/4| ≤ C_b/n` for every `n ≥ 1` and `1/4 − (5/2) C_b > 0` |
| `window_sign_hyps_satisfiable` | non-vacuity: `N = 1`, `a = (1/2 at 0, 3 elsewhere)`, `b(n) = n`, `ξ = (−1, 4, −1)`, `μ = 0` |
-/

open Finset

noncomputable section

namespace ConnesCvS.WindowSign

/-- The positive indices `{1, …, N}`. -/
abbrev pos (N : ℕ) : Finset ℤ := Finset.Icc 1 (N : ℤ)

/-- The odd block of CvS's matrix: `O_jk = q(j, k) − q(j, −k)`. -/
def oddM (a b : ℤ → ℝ) (j k : ℤ) : ℝ := cvsMatrix a b j k - cvsMatrix a b j (-k)

/-- H3: `O_N − μ` is positive definite on `{1, …, N}`. -/
def OddPD (N : ℕ) (a b : ℤ → ℝ) (μ : ℝ) : Prop :=
  ∀ x : ℤ → ℝ, (∃ j ∈ pos N, x j ≠ 0) →
    μ * ∑ j ∈ pos N, x j ^ 2 < ∑ j ∈ pos N, ∑ k ∈ pos N, oddM a b j k * x j * x k

/-- `s = Σ_{|m| ≤ N} ξ_m` (twice the window-end value `e_N`). -/
def sN (N : ℕ) (ξ : ℤ → ℝ) : ℝ := ∑ m ∈ idx N, ξ m

/-- The window-end value `e_N = H_N(L/2) = ξ_0/2 + Σ_{j=1}^N ξ_j`. -/
def eN (N : ℕ) (ξ : ℤ → ℝ) : ℝ := ξ 0 / 2 + ∑ j ∈ pos N, ξ j

/-! ## Splitting a sum over `{−N, …, N}` -/

theorem idx_succ (N : ℕ) : idx (N + 1) = insert (-((N : ℤ) + 1)) (insert ((N : ℤ) + 1) (idx N)) := by
  ext m; simp only [idx, Finset.mem_insert, Finset.mem_Icc]; push_cast; omega

theorem pos_succ (N : ℕ) : pos (N + 1) = insert ((N : ℤ) + 1) (pos N) := by
  ext m; simp only [pos, Finset.mem_insert, Finset.mem_Icc]; push_cast; omega

/-- `Σ_{|m| ≤ N} g m = g 0 + Σ_{j=1}^N (g j + g (−j))`. -/
theorem sum_idx_split (N : ℕ) (g : ℤ → ℝ) :
    ∑ m ∈ idx N, g m = g 0 + ∑ j ∈ pos N, (g j + g (-j)) := by
  induction N with
  | zero => simp [idx, pos]
  | succ N ih =>
    rw [idx_succ, pos_succ, Finset.sum_insert, Finset.sum_insert, Finset.sum_insert, ih]
    · ring
    · simp [pos]
    · simp [idx]
    · simp only [idx, Finset.mem_insert, Finset.mem_Icc]; omega

/-! ## The odd block is a Z-matrix under H1 -/

theorem chain_of_H1 {N : ℕ} {b : ℤ → ℝ}
    (H1 : ∀ j : ℤ, 1 ≤ j → j + 1 ≤ N → b (j + 1) / ((j : ℝ) + 1) < b j / j) :
    ∀ d : ℕ, ∀ j : ℤ, 1 ≤ j → j + d + 1 ≤ N → b (j + d + 1) / ((j : ℝ) + d + 1) < b j / j := by
  intro d
  induction d with
  | zero => intro j hj hN; simpa using H1 j hj (by simpa using hN)
  | succ d ih =>
    intro j hj hN
    have h1 := ih j hj (by push_cast at hN ⊢; omega)
    have h2 := H1 (j + d + 1) (by omega) (by push_cast at hN ⊢; omega)
    push_cast at h1 h2 ⊢
    have e1 : j + ((d : ℤ) + 1) + 1 = j + d + 1 + 1 := by ring
    have e2 : (j : ℝ) + ((d : ℝ) + 1) + 1 = (j : ℝ) + d + 1 + 1 := by ring
    rw [e1, e2]
    linarith

theorem lt_of_H1 {N : ℕ} {b : ℤ → ℝ}
    (H1 : ∀ j : ℤ, 1 ≤ j → j + 1 ≤ N → b (j + 1) / ((j : ℝ) + 1) < b j / j)
    {j k : ℤ} (hj : 1 ≤ j) (hjk : j < k) (hk : k ≤ N) : b k / k < b j / j := by
  obtain ⟨d, hd⟩ : ∃ d : ℕ, k = j + d + 1 := ⟨(k - j - 1).toNat, by omega⟩
  have := chain_of_H1 H1 d j hj (by omega)
  subst hd
  push_cast at this ⊢
  exact this

/-- The off-diagonal entries of the odd block in closed form. -/
theorem oddM_eq {a b : ℤ → ℝ} {j k : ℤ} (hj : 1 ≤ j) (hk : 1 ≤ k) (hjk : j ≠ k) (hbk : b (-k) = -b k) :
    oddM a b j k = 2 * j * k * (b j / j - b k / k) / (((j : ℝ) - k) * ((j : ℝ) + k)) := by
  have hj0 : (j : ℝ) ≠ 0 := by exact_mod_cast (show j ≠ 0 by omega)
  have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
  have hd : (j : ℝ) - k ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hjk)
  have hs : (j : ℝ) + k ≠ 0 := by
    have : (0 : ℝ) < j + k := by
      have : (2 : ℤ) ≤ j + k := by omega
      exact_mod_cast (show (0 : ℤ) < j + k by omega)
    exact this.ne'
  have hne : j ≠ -k := by omega
  unfold oddM cvsMatrix
  rw [if_neg hjk, if_neg hne, hbk]
  push_cast
  rw [sub_neg_eq_add, sub_neg_eq_add, div_sub_div _ _ hd hs, div_eq_div_iff (mul_ne_zero hd hs) (mul_ne_zero hd hs)]
  field_simp
  ring

/-- **Step 3, sign pattern.** Under H1 every off-diagonal entry of `O_N` is `≤ 0`. -/
theorem oddM_nonpos {N : ℕ} {a b : ℤ → ℝ} (hb : ∀ i ∈ idx N, b (-i) = -b i)
    (H1 : ∀ j : ℤ, 1 ≤ j → j + 1 ≤ N → b (j + 1) / ((j : ℝ) + 1) < b j / j)
    {j k : ℤ} (hj : j ∈ pos N) (hk : k ∈ pos N) (hjk : j ≠ k) : oddM a b j k ≤ 0 := by
  simp only [pos, Finset.mem_Icc] at hj hk
  have hbk : b (-k) = -b k := hb k (by simp only [idx, Finset.mem_Icc]; omega)
  rw [oddM_eq hj.1 hk.1 hjk hbk]
  have hjr : (0 : ℝ) < j := by exact_mod_cast (show (0 : ℤ) < j by omega)
  have hkr : (0 : ℝ) < k := by exact_mod_cast (show (0 : ℤ) < k by omega)
  have hsum : (0 : ℝ) < (j : ℝ) + k := by linarith
  rcases lt_or_gt_of_ne hjk with h | h
  · have hl := lt_of_H1 H1 hj.1 h hk.2
    have hdiff : (j : ℝ) - k < 0 := by have : (j : ℝ) < k := by exact_mod_cast h
                                       linarith
    apply div_nonpos_of_nonneg_of_nonpos
    · have : 0 < b j / j - b k / k := by linarith
      positivity
    · nlinarith
  · have hl := lt_of_H1 H1 hk.1 h hj.2
    have hdiff : (0 : ℝ) < (j : ℝ) - k := by have : (k : ℝ) < j := by exact_mod_cast h
                                             linarith
    apply div_nonpos_of_nonpos_of_nonneg
    · have h2 : b j / j - b k / k < 0 := by linarith
      have : (0 : ℝ) < 2 * j * k := by positivity
      nlinarith
    · positivity

/-! ## Inverse positivity of a positive definite Z-matrix -/

/-- A positive definite Z-matrix `A` on `S` (`A_jk ≤ 0` off the diagonal) and `A w = r` with `r > 0` on `S` give
`w > 0` on `S`. Proof: with `v = max(−w, 0)`, `p = max(w, 0)`, `w = p − v`:
`0 ≤ Σ v_j r_j = Σ A_jk v_j p_k − vᵀAv ≤ −vᵀAv`, so `v = 0`; then `w_j = 0` would give `r_j = Σ_{k≠j} A_jk w_k ≤ 0`. -/
theorem pos_of_zmatrix {S : Finset ℤ} {A : ℤ → ℤ → ℝ}
    (hZ : ∀ j ∈ S, ∀ k ∈ S, j ≠ k → A j k ≤ 0)
    (hPD : ∀ x : ℤ → ℝ, (∃ j ∈ S, x j ≠ 0) → 0 < ∑ j ∈ S, ∑ k ∈ S, A j k * x j * x k)
    {w r : ℤ → ℝ} (hr : ∀ j ∈ S, 0 < r j) (hw : ∀ j ∈ S, ∑ k ∈ S, A j k * w k = r j) :
    ∀ j ∈ S, 0 < w j := by
  set v : ℤ → ℝ := fun j => max (-w j) 0 with hv
  set p : ℤ → ℝ := fun j => max (w j) 0 with hp
  have hwpv : ∀ k, w k = p k - v k := by
    intro k; simp only [hv, hp]
    rcases le_total 0 (w k) with h | h
    · rw [max_eq_left h, max_eq_right (by linarith)]; ring
    · rw [max_eq_right h, max_eq_left (by linarith)]; ring
  have hv0 : ∀ k, 0 ≤ v k := fun k => le_max_right _ _
  have hp0 : ∀ k, 0 ≤ p k := fun k => le_max_right _ _
  have hvp : ∀ k, v k * p k = 0 := by
    intro k; simp only [hv, hp]
    rcases le_total 0 (w k) with h | h
    · rw [max_eq_right (by linarith : -w k ≤ 0)]; ring
    · rw [max_eq_right h]; ring
  -- Σ_j v_j r_j = Σ_j Σ_k A_jk v_j p_k − Σ_j Σ_k A_jk v_j v_k
  have hid : ∑ j ∈ S, v j * r j
      = ∑ j ∈ S, ∑ k ∈ S, A j k * v j * p k - ∑ j ∈ S, ∑ k ∈ S, A j k * v j * v k := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [← hw j hj, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hwpv k]; ring
  have hcross : ∑ j ∈ S, ∑ k ∈ S, A j k * v j * p k ≤ 0 := by
    refine Finset.sum_nonpos fun j hj => Finset.sum_nonpos fun k hk => ?_
    by_cases hjk : j = k
    · subst hjk; rw [mul_assoc, hvp]; simp
    · have := hZ j hj k hk hjk
      have : 0 ≤ v j * p k := mul_nonneg (hv0 j) (hp0 k)
      nlinarith
  have hlhs : 0 ≤ ∑ j ∈ S, v j * r j :=
    Finset.sum_nonneg fun j hj => mul_nonneg (hv0 j) (hr j hj).le
  have hvzero : ∀ j ∈ S, v j = 0 := by
    by_contra hcon
    push Not at hcon
    have := hPD v hcon
    linarith
  have hwnn : ∀ j ∈ S, 0 ≤ w j := by
    intro j hj
    have := hvzero j hj
    simp only [hv] at this
    have : -w j ≤ 0 := by rw [← this]; exact le_max_left _ _
    linarith
  intro j hj
  rcases (hwnn j hj).lt_or_eq with h | h
  · exact h
  · exfalso
    have hrj := hw j hj
    have hle : ∑ k ∈ S, A j k * w k ≤ 0 := by
      refine Finset.sum_nonpos fun k hk => ?_
      by_cases hjk : j = k
      · subst hjk; rw [← h]; simp
      · have := hZ j hj k hk hjk
        have := hwnn k hk
        nlinarith
    linarith [hr j hj]

/-! ## The displacement identity on the odd block (CvS (16)) -/

/-- `Σ_{|m| ≤ N} b_m ξ_m = 0` for `b` odd and `ξ` even. -/
theorem sum_odd_even {N : ℕ} {b ξ : ℤ → ℝ} (hb : ∀ i ∈ idx N, b (-i) = -b i)
    (hξ : ∀ i ∈ idx N, ξ (-i) = ξ i) : ∑ m ∈ idx N, b m * ξ m = 0 := by
  rw [sum_idx_split]
  have hb0 : b 0 = 0 := by
    have := hb 0 (by simp [idx]); simp at this; linarith
  rw [hb0, zero_mul, zero_add]
  refine Finset.sum_eq_zero fun j hj => ?_
  have hji : j ∈ idx N := by simp only [pos, idx, Finset.mem_Icc] at hj ⊢; omega
  rw [hb j hji, hξ j hji]; ring

/-- `s = ξ_0 + 2 Σ_{j=1}^N ξ_j` for even `ξ`. -/
theorem sN_eq {N : ℕ} {ξ : ℤ → ℝ} (hξ : ∀ i ∈ idx N, ξ (-i) = ξ i) :
    sN N ξ = ξ 0 + 2 * ∑ j ∈ pos N, ξ j := by
  unfold sN
  rw [sum_idx_split, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun j hj => ?_
  have hji : j ∈ idx N := by simp only [pos, idx, Finset.mem_Icc] at hj ⊢; omega
  rw [hξ j hji]; ring

/-- **Steps 1–2.** For an even eigenvector (`Q ξ = μ ξ` on `{−N, …, N}`) and odd `b`:
`Σ_k O_jk (k ξ_k) − μ (j ξ_j) = −s b_j` for `1 ≤ j ≤ N`. -/
theorem displacement {N : ℕ} {a b ξ : ℤ → ℝ} {μ : ℝ} (hb : ∀ i ∈ idx N, b (-i) = -b i)
    (hξ : ∀ i ∈ idx N, ξ (-i) = ξ i) (heig : ∀ i ∈ idx N, qapply N a b ξ i = μ * ξ i) :
    ∀ j ∈ pos N, ∑ k ∈ pos N, oddM a b j k * (k * ξ k) - μ * (j * ξ j) = -(sN N ξ * b j) := by
  intro j hj
  have hji : j ∈ idx N := by simp only [pos, idx, Finset.mem_Icc] at hj ⊢; omega
  -- Σ_m q(j,m) (m ξ_m) = Σ_m (b_m − b_j) ξ_m + j Σ_m q(j,m) ξ_m
  have h1 : ∑ m ∈ idx N, cvsMatrix a b j m * (m * ξ m)
      = ∑ m ∈ idx N, (b m - b j) * ξ m + j * qapply N a b ξ j := by
    unfold qapply
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    have := cvsMatrix_mul_sub a b j m
    rw [← this]; ring
  have h2 : ∑ m ∈ idx N, (b m - b j) * ξ m = -(sN N ξ * b j) := by
    have : ∑ m ∈ idx N, (b m - b j) * ξ m = ∑ m ∈ idx N, b m * ξ m - b j * ∑ m ∈ idx N, ξ m := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun m _ => by ring
    rw [this, sum_odd_even hb hξ]; unfold sN; ring
  -- the left side of h1 is the odd-block sum
  have h3 : ∑ m ∈ idx N, cvsMatrix a b j m * (m * ξ m) = ∑ k ∈ pos N, oddM a b j k * (k * ξ k) := by
    rw [sum_idx_split]
    simp only [Int.cast_zero, zero_mul, mul_zero, zero_add]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hki : k ∈ idx N := by simp only [pos, idx, Finset.mem_Icc] at hk ⊢; omega
    rw [hξ k hki]; unfold oddM; push_cast; ring
  rw [← h3, h1, h2, heig j hji]; ring

/-! ## Theorem K2b -/

/-- **Theorem K2b** (AUTOCORR_K2B.md section 1). `q = cvsMatrix a b` with `b` odd, `ξ ≠ 0` an even eigenvector,
`Q ξ = μ ξ` on `{−N, …, N}`, `ξ_0 ≥ 0`, and H1–H3. Then `s = Σ ξ_m > 0`, `ξ_0 > 0`, `ξ_j < 0` (`1 ≤ j ≤ N`), the
window-end value `e_N > 0` (indeed `e_N = s/2`), `w_j = −(j ξ_j)/s > 0` solves `(O_N − μ) w = b`, and
`s (1 + β) = ξ_0` with `β = 2 Σ w_j/j`. Simplicity of the ground state is not used. -/
theorem window_sign {N : ℕ} {a b ξ : ℤ → ℝ} {μ : ℝ}
    (hb : ∀ i ∈ idx N, b (-i) = -b i) (hξ : ∀ i ∈ idx N, ξ (-i) = ξ i)
    (heig : ∀ i ∈ idx N, qapply N a b ξ i = μ * ξ i)
    (hne : ∃ i ∈ idx N, ξ i ≠ 0) (h0 : 0 ≤ ξ 0)
    (H1 : ∀ j : ℤ, 1 ≤ j → j + 1 ≤ N → b (j + 1) / ((j : ℝ) + 1) < b j / j)
    (H2 : ∀ j ∈ pos N, 0 < b j) (H3 : OddPD N a b μ) :
    0 < sN N ξ ∧ 0 < ξ 0 ∧ (∀ j ∈ pos N, ξ j < 0) ∧ eN N ξ = sN N ξ / 2 ∧ 0 < eN N ξ ∧
      (∀ j ∈ pos N, 0 < -(j * ξ j) / sN N ξ ∧
        ∑ k ∈ pos N, oddM a b j k * (-(k * ξ k) / sN N ξ) - μ * (-(j * ξ j) / sN N ξ) = b j) ∧
      sN N ξ * (1 + 2 * ∑ j ∈ pos N, (-(j * ξ j) / sN N ξ) / j) = ξ 0 := by
  have hdisp := displacement hb hξ heig
  have hseq := sN_eq hξ
  set s := sN N ξ with hs_def
  have hjpos : ∀ j ∈ pos N, (0 : ℝ) < j := by
    intro j hj; simp only [pos, Finset.mem_Icc] at hj; exact_mod_cast (show (0 : ℤ) < j by omega)
  have heN : eN N ξ = s / 2 := by unfold eN; linarith [hseq]
  -- the matrix O_N − μ
  set A : ℤ → ℤ → ℝ := fun j k => oddM a b j k - if j = k then μ else 0 with hA
  have hAsum : ∀ (x : ℤ → ℝ) (j : ℤ), j ∈ pos N →
      ∑ k ∈ pos N, A j k * x k = ∑ k ∈ pos N, oddM a b j k * x k - μ * x j := by
    intro x j hj
    simp only [hA, sub_mul, Finset.sum_sub_distrib, ite_mul, zero_mul, Finset.sum_ite_eq, if_pos hj]
  have hAPD : ∀ x : ℤ → ℝ, (∃ j ∈ pos N, x j ≠ 0) →
      0 < ∑ j ∈ pos N, ∑ k ∈ pos N, A j k * x j * x k := by
    intro x hx
    have h := H3 x hx
    have : ∑ j ∈ pos N, ∑ k ∈ pos N, A j k * x j * x k
        = ∑ j ∈ pos N, ∑ k ∈ pos N, oddM a b j k * x j * x k - μ * ∑ j ∈ pos N, x j ^ 2 := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j hj => ?_
      have := hAsum x j hj
      calc ∑ k ∈ pos N, A j k * x j * x k = x j * ∑ k ∈ pos N, A j k * x k := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring
        _ = _ := by
            rw [this, mul_sub, Finset.mul_sum]
            congr 1
            · exact Finset.sum_congr rfl fun k _ => by ring
            · ring
    linarith
  have hAZ : ∀ j ∈ pos N, ∀ k ∈ pos N, j ≠ k → A j k ≤ 0 := by
    intro j hj k hk hjk
    simp only [hA, if_neg hjk, sub_zero]
    exact oddM_nonpos hb H1 hj hk hjk
  -- s ≠ 0
  have hs0 : s ≠ 0 := by
    intro hs
    -- (O − μ) x = 0 with x_k = k ξ_k, so x = 0 by H3
    set x : ℤ → ℝ := fun k => k * ξ k with hx
    have hx0 : ∀ j ∈ pos N, x j = 0 := by
      by_contra hcon
      push Not at hcon
      have hpd := hAPD x hcon
      have : ∑ j ∈ pos N, ∑ k ∈ pos N, A j k * x j * x k = 0 := by
        refine Finset.sum_eq_zero fun j hj => ?_
        have hr := hAsum x j hj
        have hd := hdisp j hj
        calc ∑ k ∈ pos N, A j k * x j * x k = x j * ∑ k ∈ pos N, A j k * x k := by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring
          _ = 0 := by rw [hr]; simp only [hx] at hd ⊢; rw [hd, hs]; ring
      linarith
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
  -- w = −x/s solves (O − μ) w = b, hence w > 0
  set w : ℤ → ℝ := fun k => -(k * ξ k) / s with hw
  have hwsol : ∀ j ∈ pos N, ∑ k ∈ pos N, oddM a b j k * w k - μ * w j = b j := by
    intro j hj
    have hd := hdisp j hj
    simp only [hw]
    have : ∑ k ∈ pos N, oddM a b j k * (-(k * ξ k) / s) - μ * (-(j * ξ j) / s)
        = -(∑ k ∈ pos N, oddM a b j k * (k * ξ k) - μ * (j * ξ j)) / s := by
      have e : ∀ k, oddM a b j k * (-(k * ξ k) / s) = (oddM a b j k * (k * ξ k)) * (-1 / s) :=
        fun k => by ring
      simp_rw [e]
      rw [← Finset.sum_mul]
      ring
    rw [this, hd]; field_simp
  have hwpos : ∀ j ∈ pos N, 0 < w j :=
    pos_of_zmatrix hAZ hAPD H2 (fun j hj => by rw [hAsum w j hj]; exact hwsol j hj)
  -- s (1 + β) = ξ_0
  have hβ : 0 ≤ ∑ j ∈ pos N, w j / j :=
    Finset.sum_nonneg fun j hj => (div_pos (hwpos j hj) (hjpos j hj)).le
  have hkey : s * (1 + 2 * ∑ j ∈ pos N, w j / j) = ξ 0 := by
    have hsum : s * ∑ j ∈ pos N, w j / j = -∑ j ∈ pos N, ξ j := by
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j hj => ?_
      simp only [hw]
      have := (hjpos j hj).ne'
      field_simp
    have := hseq
    rw [mul_add, mul_one, ← mul_assoc, mul_comm s 2, mul_assoc, hsum]
    linarith
  have hspos : 0 < s := by
    rcases lt_or_gt_of_ne hs0 with h | h
    · exfalso
      have : s * (1 + 2 * ∑ j ∈ pos N, w j / j) < 0 := mul_neg_of_neg_of_pos h (by linarith)
      linarith
    · exact h
  have hξ0pos : 0 < ξ 0 := by rw [← hkey]; exact mul_pos hspos (by linarith)
  refine ⟨hspos, hξ0pos, ?_, heN, by rw [heN]; linarith, fun j hj => ⟨hwpos j hj, hwsol j hj⟩, hkey⟩
  intro j hj
  have hwj := hwpos j hj
  simp only [hw] at hwj
  have hjp := hjpos j hj
  have : 0 < -(j * ξ j) := by
    have := (div_pos_iff.mp hwj)
    rcases this with ⟨h, _⟩ | ⟨_, h⟩
    · exact h
    · linarith
  nlinarith

/-! ## H1 and H2 from Lemma A of EVERYN_REPORT.md -/

/-- Lemma A (`|b_n − 1/4| ≤ C_b/n` for every `n ≥ 1`) with `1/4 − (5/2) C_b > 0` gives H1:
`(n + 1) b_n − n b_{n+1} ≥ 1/4 − C_b ((n+1)/n + n/(n+1)) ≥ 1/4 − (5/2) C_b > 0`. -/
theorem H1_of_lemmaA {Cb : ℝ} (hm : 0 < 1 / 4 - 5 / 2 * Cb) {b : ℤ → ℝ}
    (hA : ∀ n : ℤ, 1 ≤ n → |b n - 1 / 4| ≤ Cb / n) :
    ∀ j : ℤ, 1 ≤ j → b (j + 1) / ((j : ℝ) + 1) < b j / j := by
  intro j hj
  have hn : (1 : ℝ) ≤ j := by exact_mod_cast hj
  have hn0 : (0 : ℝ) < j := by linarith
  have h1 := hA j hj
  have h2 := hA (j + 1) (by omega)
  push_cast at h2
  rw [abs_le] at h1 h2
  -- b_j ≥ 1/4 − Cb/j, b_{j+1} ≤ 1/4 + Cb/(j+1)
  have hbj : (j : ℝ) * (1 / 4) - Cb ≤ j * b j := by
    have := h1.1
    have e : Cb / (j : ℝ) * j = Cb := by field_simp
    nlinarith
  have hbj1 : ((j : ℝ) + 1) * b (j + 1) ≤ ((j : ℝ) + 1) * (1 / 4) + Cb := by
    have := h2.2
    have e : Cb / ((j : ℝ) + 1) * ((j : ℝ) + 1) = Cb := by field_simp
    nlinarith
  rw [div_lt_div_iff₀ (by linarith) hn0]
  -- want b_{j+1} j < b_j (j+1); multiply by j (j+1) > 0 and use the two bounds
  have hpos : (0 : ℝ) < (j : ℝ) * ((j : ℝ) + 1) := by positivity
  suffices h : b (j + 1) * j * (j * ((j : ℝ) + 1)) < b j * ((j : ℝ) + 1) * (j * ((j : ℝ) + 1)) by
    exact lt_of_mul_lt_mul_right h hpos.le
  -- j² ((j+1) b_{j+1}) ≤ j² ((j+1)/4 + Cb) and (j+1)² (j b_j) ≥ (j+1)² (j/4 − Cb)
  have e1 : b (j + 1) * j * (j * ((j : ℝ) + 1)) = (j : ℝ) ^ 2 * (((j : ℝ) + 1) * b (j + 1)) := by ring
  have e2 : b j * ((j : ℝ) + 1) * (j * ((j : ℝ) + 1)) = ((j : ℝ) + 1) ^ 2 * (j * b j) := by ring
  rw [e1, e2]
  have hA1 : (j : ℝ) ^ 2 * (((j : ℝ) + 1) * b (j + 1)) ≤ (j : ℝ) ^ 2 * (((j : ℝ) + 1) * (1 / 4) + Cb) :=
    mul_le_mul_of_nonneg_left hbj1 (by positivity)
  have hA2 : ((j : ℝ) + 1) ^ 2 * ((j : ℝ) * (1 / 4) - Cb) ≤ ((j : ℝ) + 1) ^ 2 * (j * b j) :=
    mul_le_mul_of_nonneg_left hbj (by positivity)
  -- (j+1)² (j/4 − Cb) − j² ((j+1)/4 + Cb) = j(j+1)/4 − Cb ((j+1)² + j²) ≥ j(j+1)(1/4 − (5/2) Cb) > 0
  have hq : (2 : ℝ) * (((j : ℝ) + 1) ^ 2 + (j : ℝ) ^ 2) ≤ 5 * ((j : ℝ) * ((j : ℝ) + 1)) := by nlinarith
  nlinarith

/-- Lemma A with `1/4 − C_b > 0` gives H2: `b_n ≥ 1/4 − C_b/n ≥ 1/4 − C_b > 0`. -/
theorem H2_of_lemmaA {Cb : ℝ} (hC : 0 ≤ Cb) (hm : 0 < 1 / 4 - Cb) {b : ℤ → ℝ}
    (hA : ∀ n : ℤ, 1 ≤ n → |b n - 1 / 4| ≤ Cb / n) : ∀ j : ℤ, 1 ≤ j → 0 < b j := by
  intro j hj
  have hn : (1 : ℝ) ≤ j := by exact_mod_cast hj
  have h := (abs_le.mp (hA j hj)).1
  have : Cb / (j : ℝ) ≤ Cb := div_le_self hC hn
  linarith

/-! ## Non-vacuity -/

/-- The hypotheses of `window_sign` hold together: `N = 1`, `a_0 = 1/2`, `a_{±1} = 3`, `b(n) = n`, `ξ = (−1, 4, −1)`,
`μ = 0` (the even block `[[4, 1], [2, 1/2]]` has `(−1, 4)` in its kernel; `O_11 = a_1 − b_1 = 2 > 0`). -/
theorem window_sign_hyps_satisfiable :
    ∃ (N : ℕ) (a b ξ : ℤ → ℝ) (μ : ℝ),
      (∀ i ∈ idx N, b (-i) = -b i) ∧ (∀ i ∈ idx N, ξ (-i) = ξ i) ∧
      (∀ i ∈ idx N, qapply N a b ξ i = μ * ξ i) ∧ (∃ i ∈ idx N, ξ i ≠ 0) ∧ 0 ≤ ξ 0 ∧
      (∀ j : ℤ, 1 ≤ j → j + 1 ≤ N → b (j + 1) / ((j : ℝ) + 1) < b j / j) ∧
      (∀ j ∈ pos N, 0 < b j) ∧ OddPD N a b μ := by
  refine ⟨1, fun n => if n = 0 then 1 / 2 else 3, fun n => n, fun n => if n = 0 then 4 else -1, 0,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i _; push_cast; ring
  · intro i _; simp
  · intro i hi
    have : idx 1 = {-1, 0, 1} := by decide
    rw [this] at hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    unfold qapply cvsMatrix
    rw [this]
    rcases hi with rfl | rfl | rfl <;> norm_num [Finset.sum_insert, Finset.sum_singleton]
  · exact ⟨0, by simp [idx], by norm_num⟩
  · norm_num
  · intro j hj hN; push_cast at hN; omega
  · intro j hj; simp only [pos, Finset.mem_Icc] at hj; push_cast at hj ⊢; exact_mod_cast (by omega : (0 : ℤ) < j)
  · intro x hx
    have hp : pos 1 = {1} := by decide
    rw [hp] at hx ⊢
    simp only [Finset.mem_singleton, exists_eq_left] at hx
    simp only [Finset.sum_singleton, oddM, cvsMatrix]
    norm_num
    have := mul_self_pos.mpr hx
    linarith

end ConnesCvS.WindowSign
