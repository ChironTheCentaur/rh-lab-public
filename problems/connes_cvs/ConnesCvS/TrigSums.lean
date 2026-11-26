import Mathlib

/-!
# Lean rung K-L2: the trigonometric sums of Theorem K2de, Steps 3-4

Pure trigonometric facts used by the x = 2, every-N antitonicity chain
(`problems/connes_approximants/AUTOCORR_K2DE.md` section 1, Steps 3-4, and `AUTOCORR_K2G.md` Step 5').
No hypothesis, no `sorry`; mathlib only.

* `fj_pos` — **Fejér–Jackson–Gronwall**: `∑_{j=1}^n sin (j θ) / j > 0` on `(0, π)` for every `n ≥ 1`
  (classical induction: at an interior minimum the derivative `∑ cos (j θ)` vanishes, which forces
  `sin (n θ) ≥ 0`).
* `abel_sum` — summation by parts, `∑_{j=1}^N a_j y_j = a_N Y_N + ∑_{j<N} (a_j - a_{j+1}) Y_j`.
* `P_nonneg` — Step 3: `∑_{j=1}^N (w_j^2 / j) sin (j θ) ≥ 0` on `[0, π]` when `w > 0` is nonincreasing.
* `sinSum_closed`, `tSum_closed`, `tSum_nonneg` — the conjugate Fejér sums `S~_j = ∑_{k≤j} sin k θ`,
  `T_j = ∑_{k≤j} S~_k`, with `4 sin²(θ/2) T_j = (j+1) sin θ - sin ((j+1) θ) ≥ 0` on `[0, π]`.
* `psiDeriv_eq` — Step 4's second-difference form of `ψ' = ∑ w_j sin (j θ)`; `pDeriv_nonneg` — its
  consequence `ψ' - w_N S~_N ≥ 0` on `[0, π]` for nonincreasing convex `w` (the `p' ≥ 0` of K2g Step 5').
* `hasDerivAt_psi`, `psi_zero`, `psi_nonneg` — `ψ(θ) = ∑ (w_j / j)(1 - cos j θ)` and its derivative.

Not here: K2de's `S~_N ≥ -tan(θ/4)/2` (only fed Step 5, which K2g's Step 5' replaces) and the closed form of
`σ_N'` (rung K-L4).
-/

open Real Finset

namespace ConnesCvS.TrigSums

/-- `FJ_n(θ) = ∑_{j=1}^n sin (j θ) / j`. -/
noncomputable def fj (n : ℕ) (θ : ℝ) : ℝ := ∑ j ∈ Icc 1 n, sin (j * θ) / j

/-- `∑_{j=1}^n cos (j θ)`, the derivative of `fj n`. -/
noncomputable def cosSum (n : ℕ) (θ : ℝ) : ℝ := ∑ j ∈ Icc 1 n, cos (j * θ)

/-- `S~_n(θ) = ∑_{j=1}^n sin (j θ)`. -/
noncomputable def sinSum (n : ℕ) (θ : ℝ) : ℝ := ∑ j ∈ Icc 1 n, sin (j * θ)

/-- `T_n(θ) = ∑_{j=1}^n S~_j(θ)`. -/
noncomputable def tSum (n : ℕ) (θ : ℝ) : ℝ := ∑ j ∈ Icc 1 n, sinSum j θ

/-- `ψ(θ) = ∑_{j=1}^N (w_j / j)(1 - cos j θ)` (K2de Step 1). -/
noncomputable def psi (w : ℕ → ℝ) (N : ℕ) (θ : ℝ) : ℝ := ∑ j ∈ Icc 1 N, w j / j * (1 - cos (j * θ))

/-! ## Two product-to-sum identities -/

lemma two_sin_mul_cos_add (a b : ℝ) : 2 * sin b * cos (a + b) = sin (a + 2 * b) - sin a := by
  rw [cos_add, sin_add, sin_two_mul, cos_two_mul]
  have := sin_sq_add_cos_sq b
  linear_combination (-2 * sin a) * this

lemma two_sin_mul_sin_add (a b : ℝ) : 2 * sin b * sin (a + b) = cos a - cos (a + 2 * b) := by
  rw [cos_add, sin_add, sin_two_mul, cos_two_mul]
  have := sin_sq_add_cos_sq b
  linear_combination (2 * cos a) * this

lemma sum_Icc_succ (f : ℕ → ℝ) (n : ℕ) : ∑ j ∈ Icc 1 (n + 1), f j = ∑ j ∈ Icc 1 n, f j + f (n + 1) :=
  Finset.sum_Icc_succ_top (by omega) f

/-! ## Closed forms -/

/-- `2 sin(θ/2) ∑_{j=1}^n cos j θ = sin (n θ + θ/2) - sin (θ/2)`. -/
theorem cosSum_closed (n : ℕ) (θ : ℝ) :
    2 * sin (θ / 2) * cosSum n θ = sin (n * θ + θ / 2) - sin (θ / 2) := by
  induction n with
  | zero => simp [cosSum]
  | succ n ih =>
    unfold cosSum at ih ⊢
    rw [sum_Icc_succ, mul_add, ih]
    have h := two_sin_mul_cos_add (n * θ + θ / 2) (θ / 2)
    rw [show n * θ + θ / 2 + θ / 2 = ((n + 1 : ℕ) : ℝ) * θ by push_cast; ring,
      show n * θ + θ / 2 + 2 * (θ / 2) = ((n + 1 : ℕ) : ℝ) * θ + θ / 2 by push_cast; ring] at h
    rw [h]; ring

/-- `2 sin(θ/2) S~_n(θ) = cos (θ/2) - cos (n θ + θ/2)`. -/
theorem sinSum_closed (n : ℕ) (θ : ℝ) :
    2 * sin (θ / 2) * sinSum n θ = cos (θ / 2) - cos (n * θ + θ / 2) := by
  induction n with
  | zero => simp [sinSum]
  | succ n ih =>
    unfold sinSum at ih ⊢
    rw [sum_Icc_succ, mul_add, ih]
    have h := two_sin_mul_sin_add (n * θ + θ / 2) (θ / 2)
    rw [show n * θ + θ / 2 + θ / 2 = ((n + 1 : ℕ) : ℝ) * θ by push_cast; ring,
      show n * θ + θ / 2 + 2 * (θ / 2) = ((n + 1 : ℕ) : ℝ) * θ + θ / 2 by push_cast; ring] at h
    rw [h]; ring

/-- Conjugate Fejér kernel: `4 sin²(θ/2) T_n(θ) = (n + 1) sin θ - sin ((n + 1) θ)`. -/
theorem tSum_closed (n : ℕ) (θ : ℝ) :
    4 * sin (θ / 2) ^ 2 * tSum n θ = (n + 1) * sin θ - sin ((n + 1) * θ) := by
  induction n with
  | zero => simp [tSum]
  | succ n ih =>
    unfold tSum at ih ⊢
    rw [sum_Icc_succ, mul_add, ih]
    have hS := sinSum_closed (n + 1) θ
    have h := two_sin_mul_cos_add ((n + 1 : ℕ) * θ) (θ / 2)
    have h2 : sin θ = 2 * sin (θ / 2) * cos (θ / 2) := by
      rw [← sin_two_mul]; ring_nf
    rw [show ((n + 1 : ℕ) : ℝ) * θ + 2 * (θ / 2) = ((n + 1 : ℕ) : ℝ) * θ + θ by ring] at h
    have e : 4 * sin (θ / 2) ^ 2 * sinSum (n + 1) θ
        = 2 * sin (θ / 2) * (2 * sin (θ / 2) * sinSum (n + 1) θ) := by ring
    rw [e, hS, mul_sub, ← h2, h,
      show ((n + 1 : ℕ) : ℝ) * θ + θ = (((n + 1 : ℕ) : ℝ) + 1) * θ by ring]
    push_cast; ring

/-- `|sin (n x)| ≤ n |sin x|`. -/
theorem abs_sin_nat_mul_le (n : ℕ) (x : ℝ) : |sin (n * x)| ≤ n * |sin x| := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show ((n + 1 : ℕ) : ℝ) * x = n * x + x by push_cast; ring, sin_add]
    have h1 : |sin (n * x) * cos x| ≤ |sin (n * x)| := by
      rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one x)
    have h2 : |cos (n * x) * sin x| ≤ |sin x| := by
      rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) (abs_cos_le_one _)
    calc |sin (n * x) * cos x + cos (n * x) * sin x|
        ≤ |sin (n * x) * cos x| + |cos (n * x) * sin x| := abs_add_le _ _
      _ ≤ n * |sin x| + |sin x| := by linarith
      _ = ((n + 1 : ℕ) : ℝ) * |sin x| := by push_cast; ring

/-- `T_n ≥ 0` on `[0, π]`. -/
theorem tSum_nonneg (n : ℕ) {θ : ℝ} (h0 : 0 ≤ θ) (hπ : θ ≤ π) : 0 ≤ tSum n θ := by
  rcases h0.eq_or_lt with h | h
  · subst h; simp [tSum, sinSum]
  have hs : 0 < sin (θ / 2) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [pi_pos])
  have hsin : 0 ≤ sin θ := sin_nonneg_of_nonneg_of_le_pi h0 hπ
  have hb := abs_sin_nat_mul_le (n + 1) θ
  rw [abs_of_nonneg hsin] at hb
  have hle : sin ((n + 1) * θ) ≤ (n + 1) * sin θ := by
    have := le_abs_self (sin (((n + 1 : ℕ) : ℝ) * θ)); push_cast at this hb; linarith
  have hc := tSum_closed n θ
  have h4 : 0 < 4 * sin (θ / 2) ^ 2 := by positivity
  by_contra hneg
  push Not at hneg
  have : 4 * sin (θ / 2) ^ 2 * tSum n θ < 0 := mul_neg_of_pos_of_neg h4 hneg
  linarith

/-! ## Fejér–Jackson–Gronwall -/

theorem hasDerivAt_fj (n : ℕ) (θ : ℝ) : HasDerivAt (fj n) (cosSum n θ) θ := by
  unfold fj cosSum
  have : ∀ j ∈ Icc 1 n, HasDerivAt (fun t : ℝ => sin (j * t) / j) (cos (j * θ)) θ := by
    intro j hj
    have hj0 : (j : ℝ) ≠ 0 := by
      have : 1 ≤ j := (Finset.mem_Icc.mp hj).1
      exact_mod_cast (show j ≠ 0 by omega)
    have h := ((hasDerivAt_id θ).const_mul (j : ℝ)).sin.div_const (j : ℝ)
    simp only [id, mul_one] at h
    convert h using 1
    field_simp
  have h := HasDerivAt.sum this
  convert h using 1
  ext t; simp

theorem continuous_fj (n : ℕ) : Continuous (fj n) := by
  unfold fj; fun_prop

lemma fj_zero_right (n : ℕ) : fj n 0 = 0 := by simp [fj]

lemma fj_pi (n : ℕ) : fj n π = 0 := by
  unfold fj
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [sin_nat_mul_pi]; simp

lemma fj_succ (n : ℕ) (θ : ℝ) : fj (n + 1) θ = fj n θ + sin ((n + 1 : ℕ) * θ) / (n + 1 : ℕ) :=
  sum_Icc_succ _ n

/-- At an interior critical point of `fj n` (i.e. `∑_{j≤n} cos j θ = 0`), `sin (n θ) ≥ 0`. -/
theorem sin_nonneg_of_cosSum_eq_zero (n : ℕ) {θ : ℝ} (h0 : 0 < θ) (hπ : θ < π)
    (hc : cosSum n θ = 0) : 0 ≤ sin (n * θ) := by
  set b := θ / 2 with hbdef
  set A := n * θ + θ / 2
  have hb : 0 < sin b := sin_pos_of_pos_of_lt_pi (by positivity) (by rw [hbdef]; linarith [pi_pos])
  have hcb : 0 < cos b := cos_pos_of_mem_Ioo ⟨by rw [hbdef]; linarith [pi_pos], by rw [hbdef]; linarith⟩
  have hA : sin A = sin b := by
    have := cosSum_closed n θ; rw [hc, mul_zero] at this; linarith
  have hsplit : sin (n * θ) = sin b * (cos b - cos A) := by
    rw [show (n : ℝ) * θ = A - b by simp only [A, b]; ring, sin_sub, hA]; ring
  have hsq : cos A ^ 2 = cos b ^ 2 := by
    have h1 := sin_sq_add_cos_sq A; have h2 := sin_sq_add_cos_sq b; rw [hA] at h1; linarith
  have hle : cos A ≤ cos b := by nlinarith
  rw [hsplit]; exact mul_nonneg hb.le (by linarith)

/-- **Fejér–Jackson–Gronwall.** `∑_{j=1}^n sin (j θ) / j > 0` for `0 < θ < π` and `n ≥ 1`. -/
theorem fj_pos : ∀ n : ℕ, 1 ≤ n → ∀ θ : ℝ, 0 < θ → θ < π → 0 < fj n θ := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base =>
    intro θ h0 hπ
    simp only [fj, Finset.Icc_self, Finset.sum_singleton, Nat.cast_one, one_mul, div_one]
    exact sin_pos_of_pos_of_lt_pi h0 hπ
  | succ n hn ih =>
    intro θ1 h10 h1π
    by_contra hneg
    push Not at hneg
    set f := fj (n + 1)
    obtain ⟨θ0, hθ0, hmin⟩ := isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.mpr pi_pos.le)
      (continuous_fj (n + 1)).continuousOn
    -- an interior minimiser with nonpositive value
    obtain ⟨t, ht0, htπ, htmin, htneg⟩ : ∃ t, 0 < t ∧ t < π ∧ IsMinOn f (Set.Icc 0 π) t ∧ f t ≤ 0 := by
      have hle : f θ0 ≤ f θ1 := hmin ⟨h10.le, h1π.le⟩
      rcases hθ0 with ⟨ha, hb⟩
      rcases ha.eq_or_lt with ha | ha
      · subst ha
        have hz : f 0 = 0 := fj_zero_right _
        refine ⟨θ1, h10, h1π, fun y hy => ?_, hneg⟩
        have := hmin hy; simp only [Set.mem_ofPred_eq] at this ⊢; linarith
      rcases hb.eq_or_lt with hb | hb
      · subst hb
        have hz : f π = 0 := fj_pi _
        refine ⟨θ1, h10, h1π, fun y hy => ?_, hneg⟩
        have := hmin hy; simp only [Set.mem_ofPred_eq] at this ⊢; linarith
      exact ⟨θ0, ha, hb, hmin, le_trans hle hneg⟩
    have hloc : IsLocalMin f t := htmin.isLocalMin (Icc_mem_nhds ht0 htπ)
    have hd : cosSum (n + 1) t = 0 := hloc.hasDerivAt_eq_zero (hasDerivAt_fj (n + 1) t)
    have hs := sin_nonneg_of_cosSum_eq_zero (n + 1) ht0 htπ hd
    have hprev := ih t ht0 htπ
    have : 0 < f t := by
      simp only [f]; rw [fj_succ]
      have : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
      have := div_nonneg hs this.le
      linarith
    linarith

/-- `FJ_n ≥ 0` on the closed interval `[0, π]`. -/
theorem fj_nonneg (n : ℕ) {θ : ℝ} (h0 : 0 ≤ θ) (hπ : θ ≤ π) : 0 ≤ fj n θ := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [fj]
  rcases h0.eq_or_lt with h | h
  · subst h; rw [fj_zero_right]
  rcases hπ.eq_or_lt with h' | h'
  · subst h'; rw [fj_pi]
  exact (fj_pos n hn θ h h').le

/-! ## Summation by parts -/

/-- Abel summation: `∑_{j=1}^N a_j y_j = a_N Y_N + ∑_{j<N} (a_j - a_{j+1}) Y_j`, `Y_n = ∑_{k=1}^n y_k`. -/
theorem abel_sum (a y : ℕ → ℝ) (N : ℕ) :
    ∑ j ∈ Icc 1 N, a j * y j
      = a N * ∑ k ∈ Icc 1 N, y k + ∑ j ∈ range N, (a j - a (j + 1)) * ∑ k ∈ Icc 1 j, y k := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_Icc_succ, ih, Finset.sum_range_succ, sum_Icc_succ]; ring

/-- **K2de Step 3.** `P(θ)/π = ∑_{j=1}^N (w_j^2 / j) sin (j θ) ≥ 0` on `[0, π]` for `w > 0` nonincreasing
(hypotheses W1, W2). -/
theorem P_nonneg (w : ℕ → ℝ) (N : ℕ) (W1 : ∀ j ∈ Icc 1 N, 0 < w j)
    (W2 : ∀ j : ℕ, 1 ≤ j → j + 1 ≤ N → w (j + 1) ≤ w j) {θ : ℝ} (h0 : 0 ≤ θ) (hπ : θ ≤ π) :
    0 ≤ ∑ j ∈ Icc 1 N, w j ^ 2 / j * sin (j * θ) := by
  have e : ∑ j ∈ Icc 1 N, w j ^ 2 / j * sin (j * θ) = ∑ j ∈ Icc 1 N, w j ^ 2 * (sin (j * θ) / j) :=
    Finset.sum_congr rfl fun j _ => by ring
  rw [e, abel_sum]
  have hfj : ∀ m : ℕ, ∑ k ∈ Icc 1 m, sin (k * θ) / k = fj m θ := fun (_ : ℕ) => rfl
  simp only [hfj]
  apply add_nonneg
  · exact mul_nonneg (sq_nonneg _) (fj_nonneg N h0 hπ)
  · refine Finset.sum_nonneg fun j hj => ?_
    rcases Nat.eq_zero_or_pos j with rfl | hj1
    · simp [fj]
    have hjN : j + 1 ≤ N := by have := Finset.mem_range.mp hj; omega
    have hw1 : 0 < w (j + 1) := W1 (j + 1) (Finset.mem_Icc.mpr ⟨by omega, hjN⟩)
    have hw := W2 j hj1 hjN
    exact mul_nonneg (by nlinarith) (fj_nonneg j h0 hπ)

/-! ## Step 4: the second-difference form of ψ' -/

/-- `∑_{j=1}^N w_j sin (j θ) = ∑_{j<N-1} (w_j - 2w_{j+1} + w_{j+2}) T_j + (w_{N-1} - w_N) T_{N-1} + w_N S~_N`
(the `j = 0` terms vanish since `T_0 = 0`). -/
theorem psiDeriv_eq (w : ℕ → ℝ) (N : ℕ) (θ : ℝ) :
    ∑ j ∈ Icc 1 N, w j * sin (j * θ)
      = ∑ j ∈ range (N - 1), (w j - 2 * w (j + 1) + w (j + 2)) * tSum j θ
        + (w (N - 1) - w N) * tSum (N - 1) θ + w N * sinSum N θ := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp [tSum, sinSum]
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  induction M with
  | zero => simp [tSum, sinSum]
  | succ M ih =>
    have hT : tSum (M + 1) θ = tSum M θ + sinSum (M + 1) θ := sum_Icc_succ _ M
    have hS : sinSum (M + 1 + 1) θ = sinSum (M + 1) θ + sin (((M + 1 + 1 : ℕ) : ℝ) * θ) :=
      sum_Icc_succ _ (M + 1)
    rw [sum_Icc_succ, ih (by omega), Finset.sum_range_succ, hT, hS]
    ring

/-- **K2de Step 4 / K2g Step 5'.** `p' = ψ' - w_N S~_N ≥ 0` on `[0, π]` when `w` is nonincreasing (W2) and convex
(W3). -/
theorem pDeriv_nonneg (w : ℕ → ℝ) (N : ℕ)
    (W2 : ∀ j : ℕ, 1 ≤ j → j + 1 ≤ N → w (j + 1) ≤ w j)
    (W3 : ∀ j : ℕ, 1 ≤ j → j + 2 ≤ N → 0 ≤ w j - 2 * w (j + 1) + w (j + 2))
    {θ : ℝ} (h0 : 0 ≤ θ) (hπ : θ ≤ π) :
    0 ≤ ∑ j ∈ Icc 1 N, w j * sin (j * θ) - w N * sinSum N θ := by
  rw [psiDeriv_eq]
  have hT0 : tSum 0 θ = 0 := by simp [tSum]
  have A : 0 ≤ ∑ j ∈ range (N - 1), (w j - 2 * w (j + 1) + w (j + 2)) * tSum j θ := by
    refine Finset.sum_nonneg fun j hj => ?_
    rcases Nat.eq_zero_or_pos j with rfl | hj1
    · rw [hT0, mul_zero]
    have := Finset.mem_range.mp hj
    exact mul_nonneg (W3 j hj1 (by omega)) (tSum_nonneg j h0 hπ)
  have B : 0 ≤ (w (N - 1) - w N) * tSum (N - 1) θ := by
    rcases Nat.lt_or_ge N 2 with hN | hN
    · rw [show N - 1 = 0 by omega, hT0, mul_zero]
    have := W2 (N - 1) (by omega) (by omega)
    rw [show N - 1 + 1 = N by omega] at this
    exact mul_nonneg (by linarith) (tSum_nonneg _ h0 hπ)
  linarith

/-! ## ψ -/

theorem psi_zero (w : ℕ → ℝ) (N : ℕ) : psi w N 0 = 0 := by simp [psi]

theorem psi_nonneg (w : ℕ → ℝ) (N : ℕ) (W1 : ∀ j ∈ Icc 1 N, 0 < w j) (θ : ℝ) : 0 ≤ psi w N θ := by
  refine Finset.sum_nonneg fun j hj => mul_nonneg (div_nonneg (W1 j hj).le (Nat.cast_nonneg _)) ?_
  linarith [cos_le_one (j * θ)]

theorem hasDerivAt_psi (w : ℕ → ℝ) (N : ℕ) (θ : ℝ) :
    HasDerivAt (psi w N) (∑ j ∈ Icc 1 N, w j * sin (j * θ)) θ := by
  unfold psi
  have : ∀ j ∈ Icc 1 N, HasDerivAt (fun t : ℝ => w j / j * (1 - cos (j * t))) (w j * sin (j * θ)) θ := by
    intro j hj
    have hj0 : (j : ℝ) ≠ 0 := by
      have : 1 ≤ j := (Finset.mem_Icc.mp hj).1
      exact_mod_cast (show j ≠ 0 by omega)
    have h := (((hasDerivAt_id θ).const_mul (j : ℝ)).cos.const_sub 1).const_mul (w j / j)
    simp only [id, mul_one] at h
    convert h using 1
    field_simp
  have h := HasDerivAt.sum this
  convert h using 1
  ext t; simp

end ConnesCvS.TrigSums
