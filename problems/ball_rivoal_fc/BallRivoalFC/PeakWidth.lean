import BallRivoalFC.Unimodal

/-!
# Rung R7c: the peak of `R_n^{(D)}` is `o(r_n^{(D,D)})`

Part of the formalisation of Sprang, arXiv:1802.09410v1, §2 Lemma 2.1 (ratio part), by the sandwich route of R7a/R7b.
Discharges the last hypothesis `hsmall` of R7b's `tendsto_sprangRn_ratio_of_peak_small`. Mathlib only, no new
hypotheses. The argument is PLAN_R7 §R7c with one simplification: no upper bound on the peak is needed.

* `sprangPhi_pos_lin`: `φ(n + c n) > 0` with `c = 3 e^{−(2(s+1)/D + 1)}`. The first sum of `φ` is
  `≥ D (log(x + 3n) − log x)` (telescoping `log(1 + h) ≤ h`), the second is `≤ 2(s+1)`.
  Hence `sprangPeak_ge`: the peak `p` satisfies `p ≥ n + c n`.
* `hasDerivAt_sprangPhi`, `abs_sprangDPhi_le`: `|φ'(t)| ≤ K/n` once `t − n ≥ c n/2`, `K = 16D/c² + 2(s+1)`.
* `sprangR_ge_peak`: for `0 ≤ M`, `M² ≤ n`, `M ≤ c n/2` and `p − M ≤ k ≤ p`, `R(k) ≥ e^{−K} R(p)` (mean value inequality
  twice, using `φ(p) = 0`).
* `sprangPeak_div_le`: `R(p)/r_n^{(D,D)} ≤ e^K / M` with `M = ⌊√n⌋` (the `M` lattice points `⌊p⌋ − l`, `l < M`).
* **`tendsto_sprangPeak_div` (R7c goal)** and **`tendsto_sprangRn_ratio`**: `r_n^{(D,j)} / r_n^{(D,D)} → 1` for
  every `j ≤ D`, `1 ≤ D`, `3D+1 ≤ s`, with no hypothesis left.
-/

namespace BallRivoalFC

open Finset Filter Topology Real

/-- The linear width constant `c = 3 e^{−(2(s+1)/D + 1)}` of the peak. -/
noncomputable def peakC (D s : ℕ) : ℝ := 3 * exp (-(2 * ((s : ℝ) + 1) / D + 1))

lemma peakC_pos (D s : ℕ) : 0 < peakC D s := by unfold peakC; positivity

/-! ## The peak is at least `c n` to the right of `n` -/

/-- Telescoping lower bound for the first sum of `φ`: `Σ_{i<N} 1/(x + i/D) ≥ D (log(x + N/D) − log x)`. -/
lemma sum_inv_ge_log {D : ℕ} (hD : 1 ≤ D) {x : ℝ} (hx : 0 < x) (N : ℕ) :
    (D : ℝ) * (log (x + N / D) - log x) ≤ ∑ i ∈ range N, 1 / (x + (i : ℝ) / D) := by
  have hDpos : (0 : ℝ) < D := by exact_mod_cast hD
  have htel := sum_range_sub (fun i : ℕ => (D : ℝ) * log (x + (i : ℝ) / D)) N
  simp only [Nat.cast_zero, zero_div, add_zero] at htel
  rw [mul_sub, ← htel]
  refine sum_le_sum fun i _ => ?_
  have ha : 0 < x + (i : ℝ) / D := by positivity
  have hb : x + ((i + 1 : ℕ) : ℝ) / D = (x + (i : ℝ) / D) + 1 / D := by push_cast; ring
  rw [hb, ← mul_sub, ← log_div (by positivity) ha.ne']
  have hlog := log_le_sub_one_of_pos (show 0 < (x + (i : ℝ) / D + 1 / D) / (x + (i : ℝ) / D) by positivity)
  have : (x + (i : ℝ) / D + 1 / D) / (x + (i : ℝ) / D) - 1 = 1 / (D * (x + (i : ℝ) / D)) := by
    field_simp; ring
  rw [this] at hlog
  calc (D : ℝ) * log ((x + (i : ℝ) / D + 1 / D) / (x + (i : ℝ) / D)) ≤ D * (1 / (D * (x + (i : ℝ) / D))) :=
        mul_le_mul_of_nonneg_left hlog hDpos.le
    _ = 1 / (x + (i : ℝ) / D) := by field_simp

/-- `φ(n + c n) > 0`. -/
theorem sprangPhi_pos_lin {D n s : ℕ} (hD : 1 ≤ D) (hn : 1 ≤ n) :
    0 < sprangPhi D n s ((n : ℝ) + peakC D s * n) := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hDpos : (0 : ℝ) < D := by exact_mod_cast hD
  set c := peakC D s
  have hc : 0 < c := peakC_pos D s
  set x := c * n
  have hx : 0 < x := by positivity
  set a : ℝ := 2 * ((s : ℝ) + 1) / D + 1 with ha
  -- first sum ≥ D (2(s+1)/D + 1)
  have h1 : (D : ℝ) * a ≤ ∑ i ∈ range (3 * D * n + 1), 1 / ((n : ℝ) + x - n + (i : ℝ) / D) := by
    have hsum := sum_inv_ge_log hD hx (3 * D * n + 1)
    simp only [show ∀ i : ℕ, (n : ℝ) + x - n + (i : ℝ) / D = x + (i : ℝ) / D from fun i => by ring]
    refine le_trans ?_ hsum
    refine mul_le_mul_of_nonneg_left ?_ hDpos.le
    have h3n : x + 3 * n ≤ x + ((3 * D * n + 1 : ℕ) : ℝ) / D := by
      have : (3 : ℝ) * n ≤ ((3 * D * n + 1 : ℕ) : ℝ) / D := by
        rw [le_div_iff₀ hDpos]; push_cast; nlinarith
      linarith
    have hlog1 : log (x + 3 * n) ≤ log (x + ((3 * D * n + 1 : ℕ) : ℝ) / D) := log_le_log (by positivity) h3n
    have hlog2 : log (3 * n) ≤ log (x + 3 * n) := log_le_log (by positivity) (by linarith)
    have hlog3 : log (3 * n) - log x = a := by
      rw [← log_div (by positivity) hx.ne']
      have : (3 : ℝ) * n / x = exp a := by
        simp only [x, c, peakC, a]
        rw [show -(2 * ((s : ℝ) + 1) / D + 1) = -a by simp [a]]
        rw [exp_neg]; field_simp
        congr 1; rw [ha]; field_simp
      rw [this, log_exp]
    linarith
  -- second sum ≤ 2(s+1)
  have h2 : ((s : ℝ) + 1) * ∑ j ∈ range (n + 1), 1 / ((n : ℝ) + x + j) ≤ 2 * ((s : ℝ) + 1) := by
    have hle : ∀ j ∈ range (n + 1), 1 / ((n : ℝ) + x + j) ≤ 1 / n := fun j _ => by
      have : (0 : ℝ) ≤ j := Nat.cast_nonneg j
      exact one_div_le_one_div_of_le (by linarith) (by linarith)
    have hs := sum_le_sum hle
    simp only [sum_const, card_range, nsmul_eq_mul] at hs
    have : ((n + 1 : ℕ) : ℝ) * (1 / n) ≤ 2 := by
      push_cast; rw [mul_one_div, div_le_iff₀ (by linarith)]; linarith
    calc ((s : ℝ) + 1) * ∑ j ∈ range (n + 1), 1 / ((n : ℝ) + x + j) ≤ ((s : ℝ) + 1) * 2 :=
          mul_le_mul_of_nonneg_left (hs.trans this) (by positivity)
      _ = 2 * ((s : ℝ) + 1) := by ring
  have hDa : (D : ℝ) * a = 2 * ((s : ℝ) + 1) + D := by simp only [a]; field_simp
  unfold sprangPhi
  linarith

/-- The chosen peak is at least `c n` to the right of `n`. -/
theorem sprangPeak_ge {D n s : ℕ} (hD : 1 ≤ D) (hn : 1 ≤ n) (hs : 3 * D + 1 ≤ s) :
    (n : ℝ) + peakC D s * n ≤ sprangPeak D n s := by
  by_contra h
  obtain ⟨-, -, hneg, -⟩ := sprangPeak_spec hD hn hs
  exact absurd (hneg _ (not_le.1 h)) (not_le.2 (sprangPhi_pos_lin hD hn))

/-! ## `φ'` is `O(1/n)` on `[n + c n/2, ∞)` -/

/-- `φ'(t) = −Σ_i 1/(t − n + i/D)² + (s+1) Σ_j 1/(t + j)²`. -/
noncomputable def sprangDPhi (D n s : ℕ) (t : ℝ) : ℝ :=
  -∑ i ∈ range (3 * D * n + 1), 1 / (t - n + (i : ℝ) / D) ^ 2 + ((s : ℝ) + 1) * ∑ j ∈ range (n + 1), 1 / (t + j) ^ 2

theorem hasDerivAt_sprangPhi {D n s : ℕ} {t : ℝ} (ht : (n : ℝ) < t) :
    HasDerivAt (sprangPhi D n s) (sprangDPhi D n s t) t := by
  unfold sprangPhi sprangDPhi
  have h1 : HasDerivAt (fun t : ℝ => ∑ i ∈ range (3 * D * n + 1), 1 / (t - n + (i : ℝ) / D))
      (∑ i ∈ range (3 * D * n + 1), -(1 / (t - n + (i : ℝ) / D) ^ 2)) t := by
    refine HasDerivAt.fun_sum fun i _ => ?_
    have hpos : t - n + (i : ℝ) / D ≠ 0 := by
      have : (0 : ℝ) ≤ (i : ℝ) / D := by positivity
      linarith
    have h := (((hasDerivAt_id' t).sub_const (n : ℝ)).add_const ((i : ℝ) / D)).inv hpos
    convert h using 1
    · funext u; rw [one_div, Pi.inv_apply]
    · ring
  have h2 : HasDerivAt (fun t : ℝ => ∑ j ∈ range (n + 1), 1 / (t + j))
      (∑ j ∈ range (n + 1), -(1 / (t + j) ^ 2)) t := by
    refine HasDerivAt.fun_sum fun j _ => ?_
    have hpos : t + j ≠ 0 := by
      have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      have : (0 : ℝ) ≤ j := Nat.cast_nonneg j
      linarith
    have h := ((hasDerivAt_id' t).add_const (j : ℝ)).inv hpos
    convert h using 1
    · funext u; rw [one_div, Pi.inv_apply]
    · ring
  have := h1.sub (h2.const_mul ((s : ℝ) + 1))
  convert this using 1
  rw [sum_neg_distrib, sum_neg_distrib]; ring

/-- The derivative constant `K = 16 D / c² + 2(s+1)`. -/
noncomputable def peakK (D s : ℕ) : ℝ := 16 * D / peakC D s ^ 2 + 2 * ((s : ℝ) + 1)

lemma peakK_nonneg (D s : ℕ) : 0 ≤ peakK D s := by unfold peakK; positivity

theorem abs_sprangDPhi_le {D n s : ℕ} (hD : 1 ≤ D) (hn : 1 ≤ n) {t : ℝ}
    (ht : (n : ℝ) + peakC D s * n / 2 ≤ t) : |sprangDPhi D n s t| ≤ peakK D s / n := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hD' : (1 : ℝ) ≤ D := by exact_mod_cast hD
  have hDpos : (0 : ℝ) < D := by linarith
  have hc := peakC_pos D s
  set c := peakC D s
  have hxn : c * n / 2 ≤ t - n := by linarith
  have hx : 0 < c * n / 2 := by positivity
  have htn : (n : ℝ) ≤ t := by linarith
  set A := ∑ i ∈ range (3 * D * n + 1), 1 / (t - n + (i : ℝ) / D) ^ 2
  set B := ∑ j ∈ range (n + 1), 1 / (t + j) ^ 2
  have hA0 : 0 ≤ A := sum_nonneg fun i _ => by positivity
  have hB0 : 0 ≤ B := sum_nonneg fun j _ => by positivity
  have hA : A ≤ 16 * D / c ^ 2 / n := by
    have hle : ∀ i ∈ range (3 * D * n + 1), 1 / (t - n + (i : ℝ) / D) ^ 2 ≤ 1 / (c * n / 2) ^ 2 := fun i _ => by
      have : (0 : ℝ) ≤ (i : ℝ) / D := by positivity
      exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ hx.le (by linarith) 2)
    have hs := sum_le_sum hle
    simp only [sum_const, card_range, nsmul_eq_mul] at hs
    refine hs.trans ?_
    have h4 : ((3 * D * n + 1 : ℕ) : ℝ) ≤ 4 * D * n := by push_cast; nlinarith
    calc ((3 * D * n + 1 : ℕ) : ℝ) * (1 / (c * n / 2) ^ 2) ≤ 4 * D * n * (1 / (c * n / 2) ^ 2) :=
          mul_le_mul_of_nonneg_right h4 (by positivity)
      _ = 16 * D / c ^ 2 / n := by field_simp; ring
  have hB : ((s : ℝ) + 1) * B ≤ 2 * ((s : ℝ) + 1) / n := by
    have hle : ∀ j ∈ range (n + 1), 1 / (t + j) ^ 2 ≤ 1 / (n : ℝ) ^ 2 := fun j _ => by
      have : (0 : ℝ) ≤ j := Nat.cast_nonneg j
      exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ (by linarith) (by linarith) 2)
    have hs := sum_le_sum hle
    simp only [sum_const, card_range, nsmul_eq_mul] at hs
    have : ((n + 1 : ℕ) : ℝ) * (1 / (n : ℝ) ^ 2) ≤ 2 / n := by
      push_cast
      rw [show ((n : ℝ) + 1) * (1 / (n : ℝ) ^ 2) = ((n : ℝ) + 1) / n / n by field_simp, div_le_div_iff_of_pos_right
        (by linarith), div_le_iff₀ (by linarith)]
      linarith
    calc ((s : ℝ) + 1) * B ≤ ((s : ℝ) + 1) * (2 / n) := mul_le_mul_of_nonneg_left (hs.trans this) (by positivity)
      _ = 2 * ((s : ℝ) + 1) / n := by ring
  have hK : peakK D s / n = 16 * D / c ^ 2 / n + 2 * ((s : ℝ) + 1) / n := by unfold peakK; ring
  unfold sprangDPhi
  rw [abs_le, hK]
  constructor <;> nlinarith [mul_nonneg (by positivity : (0 : ℝ) ≤ (s : ℝ) + 1) hB0]

/-! ## Near the peak, `R` stays within `e^{−K}` of its maximum -/

/-- For `M² ≤ n`, `M ≤ c n/2` and `p − M ≤ k ≤ p` (`p` the chosen peak): `e^{−K} R(p) ≤ R(k)`. -/
theorem sprangR_ge_peak {D n s : ℕ} (hD : 1 ≤ D) (hn : 1 ≤ n) (hs : 3 * D + 1 ≤ s) {M k : ℝ} (hM0 : 0 ≤ M)
    (hMn : M ^ 2 ≤ n) (hMc : M ≤ peakC D s * n / 2) (hk1 : sprangPeak D n s - M ≤ k)
    (hk2 : k ≤ sprangPeak D n s) :
    exp (-peakK D s) * sprangR D n s (sprangPeak D n s) ≤ sprangR D n s k := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  set p := sprangPeak D n s
  set c := peakC D s
  set K := peakK D s
  have hc := peakC_pos D s
  have hK0 := peakK_nonneg D s
  obtain ⟨-, -, -, hp0, -⟩ := sprangPeak_spec hD hn hs
  have hpge := sprangPeak_ge hD hn hs
  have hS : ∀ t ∈ Set.Icc k p, (n : ℝ) + c * n / 2 ≤ t := fun t ht => by
    have : (0 : ℝ) ≤ c * n := by positivity
    linarith [ht.1]
  have hSn : ∀ t ∈ Set.Icc k p, (n : ℝ) < t := fun t ht => by
    have : (0 : ℝ) < c * n / 2 := by positivity
    linarith [hS t ht]
  have hkp : k ∈ Set.Icc k p := ⟨le_rfl, hk2⟩
  have hpp : p ∈ Set.Icc k p := ⟨hk2, le_rfl⟩
  -- |φ| ≤ K M / n on [k, p]
  have hphi : ∀ t ∈ Set.Icc k p, ‖sprangPhi D n s t‖ ≤ K * M / n := fun t ht => by
    have := (convex_Icc k p).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := sprangPhi D n s) (f' := sprangDPhi D n s) (C := K / n)
      (fun u hu => (hasDerivAt_sprangPhi (hSn u hu)).hasDerivWithinAt)
      (fun u hu => by rw [Real.norm_eq_abs]; exact abs_sprangDPhi_le hD hn (hS u hu)) ht hpp
    rw [hp0, zero_sub, norm_neg, Real.norm_eq_abs, Real.norm_eq_abs] at this
    rw [Real.norm_eq_abs]
    have htp : |p - t| ≤ M := by rw [abs_le]; constructor <;> linarith [ht.1, ht.2]
    calc |sprangPhi D n s t| ≤ K / n * |p - t| := this
      _ ≤ K / n * M := mul_le_mul_of_nonneg_left htp (by positivity)
      _ = K * M / n := by ring
  -- |L p − L k| ≤ K
  have hL := (convex_Icc k p).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := sprangL D n s) (f' := sprangPhi D n s) (C := K * M / n)
    (fun u hu => (hasDerivAt_sprangL (hSn u hu)).hasDerivWithinAt) hphi hkp hpp
  rw [Real.norm_eq_abs, Real.norm_eq_abs] at hL
  have hpk : |p - k| ≤ M := by rw [abs_le]; constructor <;> linarith
  have hLK : sprangL D n s p - sprangL D n s k ≤ K := by
    have h1 := (le_abs_self _).trans hL
    have h2 : K * M / n * |p - k| ≤ K * M / n * M := mul_le_mul_of_nonneg_left hpk (by positivity)
    have h3 : K * M / n * M ≤ K := by
      rw [show K * M / n * M = K * (M ^ 2 / n) by ring]
      exact mul_le_of_le_one_right hK0 ((div_le_one (by linarith)).2 hMn)
    linarith
  rw [sprangR_eq_exp (hSn p hpp), sprangR_eq_exp (hSn k hkp)]
  rw [show exp (-K) * (sprangC D n s * exp (sprangL D n s p)) =
      sprangC D n s * exp (sprangL D n s p - K) by rw [exp_sub, exp_neg]; field_simp]
  exact mul_le_mul_of_nonneg_left (exp_le_exp.2 (by linarith)) (sprangC_pos hD n s).le

/-! ## Summing over `⌊√n⌋` lattice points -/

/-- `M R(p) e^{−K} ≤ r_n^{(D,D)}` for `M = ⌊√n⌋` once `2 ≤ M` and `M ≤ c n/2`. -/
theorem sprangPeak_mul_le {D n s : ℕ} (hD : 1 ≤ D) (hn : 1 ≤ n) (hs : 3 * D + 1 ≤ s)
    (hM2 : 2 ≤ Nat.sqrt n) (hMc : (Nat.sqrt n : ℝ) ≤ peakC D s * n / 2) :
    (Nat.sqrt n : ℝ) * (exp (-peakK D s) * sprangR D n s (sprangPeak D n s)) ≤ sprangRn D n s D := by
  set M := Nat.sqrt n
  set p := sprangPeak D n s
  have hDpos : (0 : ℝ) < D := by exact_mod_cast hD
  obtain ⟨hnp, -⟩ := sprangPeak_spec hD hn hs
  have hp0 : (0 : ℝ) ≤ p := (Nat.cast_nonneg n).trans hnp.le
  set a := ⌊p⌋₊
  have ha1 : (a : ℝ) ≤ p := Nat.floor_le hp0
  have ha2 : p < (a : ℝ) + 1 := Nat.lt_floor_add_one p
  have hna : n ≤ a := Nat.le_floor hnp.le
  have hMM : M * M ≤ n := Nat.sqrt_le' n |> fun h => by simpa [M, sq] using h
  have hMa : M + 1 ≤ a := by nlinarith
  have hterm : ∀ m ∈ Ico (a - M - 1) (a - 1),
      exp (-peakK D s) * sprangR D n s p ≤ sprangR D n s ((m : ℝ) + 1 + D / D) := fun m hm => by
    rw [mem_Ico] at hm
    have hk : ((m : ℝ) + 1 + D / D) = ((m + 2 : ℕ) : ℝ) := by rw [div_self hDpos.ne']; push_cast; ring
    rw [hk]
    have hm2 : m + 2 ≤ a := by omega
    have hm1 : a ≤ m + 2 + M - 1 := by omega
    have hk2 : ((m + 2 : ℕ) : ℝ) ≤ p := (Nat.cast_le.2 hm2).trans ha1
    have hk1 : p - M ≤ ((m + 2 : ℕ) : ℝ) := by
      have : (a : ℝ) + 1 ≤ ((m + 2 : ℕ) : ℝ) + M := by
        have : a + 1 ≤ m + 2 + M := by omega
        exact_mod_cast this
      linarith
    exact sprangR_ge_peak hD hn hs (Nat.cast_nonneg M) (by exact_mod_cast (show M ^ 2 ≤ n by simpa [sq] using hMM))
      hMc hk1 hk2
  have hsum := sum_le_sum hterm
  rw [sum_const, Nat.card_Ico, nsmul_eq_mul] at hsum
  have hcard : a - 1 - (a - M - 1) = M := by omega
  rw [hcard] at hsum
  have hb := sprangR_term_bound hD le_rfl hn hs
  refine hsum.trans ?_
  unfold sprangRn
  exact (summable_sprangR_lattice hD le_rfl hn hs).sum_le_tsum _ (fun m _ => (hb m).1)

/-- `R(p)/r_n^{(D,D)} ≤ e^K / ⌊√n⌋`. -/
theorem sprangPeak_div_le {D n s : ℕ} (hD : 1 ≤ D) (hn : 1 ≤ n) (hs : 3 * D + 1 ≤ s)
    (hM2 : 2 ≤ Nat.sqrt n) (hMc : (Nat.sqrt n : ℝ) ≤ peakC D s * n / 2) :
    sprangR D n s (sprangPeak D n s) / sprangRn D n s D ≤ exp (peakK D s) / Nat.sqrt n := by
  have hpos := sprangRn_pos hD hn hs
  have hM : (0 : ℝ) < Nat.sqrt n := by exact_mod_cast (show 0 < Nat.sqrt n by omega)
  have h := sprangPeak_mul_le hD hn hs hM2 hMc
  rw [div_le_div_iff₀ hpos hM]
  have he : exp (peakK D s) * exp (-peakK D s) = 1 := by rw [← exp_add]; simp
  have h' := mul_le_mul_of_nonneg_left h (exp_pos (peakK D s)).le
  have e : exp (peakK D s) * ((Nat.sqrt n : ℝ) * (exp (-peakK D s) * sprangR D n s (sprangPeak D n s))) =
      sprangR D n s (sprangPeak D n s) * Nat.sqrt n := by
    rw [show exp (peakK D s) * ((Nat.sqrt n : ℝ) * (exp (-peakK D s) * sprangR D n s (sprangPeak D n s))) =
      (exp (peakK D s) * exp (-peakK D s)) * (sprangR D n s (sprangPeak D n s) * Nat.sqrt n) by ring, he, one_mul]
  linarith

lemma tendsto_nat_sqrt : Tendsto (fun n : ℕ => Nat.sqrt n) atTop atTop :=
  tendsto_atTop_atTop.2 fun b => ⟨b * b, fun _ hn => Nat.le_sqrt.2 hn⟩

/-- **R7c.** The peak value is `o(r_n^{(D,D)})`. -/
theorem tendsto_sprangPeak_div {D s : ℕ} (hD : 1 ≤ D) (hs : 3 * D + 1 ≤ s) :
    Tendsto (fun n => sprangR D n s (sprangPeak D n s) / sprangRn D n s D) atTop (𝓝 0) := by
  have hc := peakC_pos D s
  have hsq : Tendsto (fun n : ℕ => (Nat.sqrt n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp tendsto_nat_sqrt
  have hlim : Tendsto (fun n : ℕ => exp (peakK D s) / (Nat.sqrt n : ℝ)) atTop (𝓝 0) :=
    hsq.const_div_atTop _
  refine squeeze_zero' ?_ ?_ hlim
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hpos := sprangRn_pos hD hn hs
    obtain ⟨hnp, -⟩ := sprangPeak_spec hD hn hs
    exact div_nonneg (sprangR_nonneg hn hnp.le) hpos.le
  · have h2 : ∀ᶠ n : ℕ in atTop, 2 ≤ Nat.sqrt n := tendsto_nat_sqrt.eventually_ge_atTop 2
    have hcM : ∀ᶠ n : ℕ in atTop, 2 / peakC D s ≤ (Nat.sqrt n : ℝ) := hsq.eventually_ge_atTop _
    filter_upwards [eventually_ge_atTop 1, h2, hcM] with n hn hM2 hcM'
    refine sprangPeak_div_le hD hn hs hM2 ?_
    -- M ≤ c M²/2 ≤ c n/2
    have hMM : ((Nat.sqrt n : ℕ) : ℝ) ^ 2 ≤ n := by
      exact_mod_cast (show Nat.sqrt n ^ 2 ≤ n by simpa [sq] using Nat.sqrt_le' n)
    have h1 : (2 : ℝ) ≤ peakC D s * Nat.sqrt n := by
      rw [div_le_iff₀ hc] at hcM'; linarith
    have hM0 : (0 : ℝ) ≤ Nat.sqrt n := Nat.cast_nonneg _
    nlinarith

/-- **R7 (all three sub-rungs).** For `1 ≤ D`, `j ≤ D`, `3D+1 ≤ s`: `r_n^{(D,j)} / r_n^{(D,D)} → 1`. -/
theorem tendsto_sprangRn_ratio {D s j : ℕ} (hD : 1 ≤ D) (hj : j ≤ D) (hs : 3 * D + 1 ≤ s) :
    Tendsto (fun n => sprangRn D n s j / sprangRn D n s D) atTop (𝓝 1) :=
  tendsto_sprangRn_ratio_of_peak_small hD hj hs (tendsto_sprangPeak_div hD hs)

end BallRivoalFC
