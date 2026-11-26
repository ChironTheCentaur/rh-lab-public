import Mathlib

/-!
# Lemma 4 of `problems/connes_approximants/UNIMODAL_REPORT.md` ( overnight 11-16)

The sine transform of a non-increasing function on `[0, L]` that vanishes at `L` is non-negative, and positive
unless the function is constant:

    k ∈ C¹[0, L],  k' ≤ 0,  k(L) = 0,  k(0) > 0,  t > 0   ⟹   0 < ∫₀ᴸ k(u) sin(t u) du.

In the report this is applied to `k = h ⋆ h`, the autocorrelation of the ground state's test function, which is `C¹`
on `[0, L]` and non-increasing when `h` is symmetric unimodal (Lemma 3, not formalised here). Together with the sine
form of `I(t)` (Lemma 2, not formalised here) it gives `I(t) < 0` at every zero.

Proof: integrate by parts against `G(u) = (1 − cos(t u))/t ≥ 0`, `G(0) = 0`, `G' = sin(t ·)`:
`∫ k sin(t·) = k(L) G(L) − k(0) G(0) − ∫ k' G = ∫ (−k') G ≥ 0`. Strictness: `−k'` is continuous, `≥ 0`, with
integral `k(0) − k(L) > 0`; `G` vanishes only on the countable set `{2πm/t}`, so `(−k') G` is positive on a set of
positive measure.
-/

open Real intervalIntegral MeasureTheory Set

namespace ConnesCvS.SineDecreasing

/-- `G(u) = (1 − cos(t u))/t`, the antiderivative of `sin(t u)` vanishing at `0`. -/
noncomputable def G (t u : ℝ) : ℝ := (1 - cos (t * u)) / t

lemma G_nonneg {t : ℝ} (ht : 0 < t) (u : ℝ) : 0 ≤ G t u :=
  div_nonneg (by linarith [cos_le_one (t * u)]) ht.le

lemma hasDerivAt_G (t u : ℝ) (ht : t ≠ 0) : HasDerivAt (G t) (sin (t * u)) u := by
  have h1 : HasDerivAt (fun u => t * u) t u := by simpa using (hasDerivAt_id u).const_mul t
  have h2 : HasDerivAt (fun u => cos (t * u)) (-sin (t * u) * t) u := (hasDerivAt_cos (t * u)).comp u h1
  have h3 : HasDerivAt (fun u => (1 - cos (t * u)) / t) ((0 - -sin (t * u) * t) / t) u :=
    ((hasDerivAt_const u (1 : ℝ)).sub h2).div_const t
  show HasDerivAt (fun u => (1 - cos (t * u)) / t) _ u
  convert h3 using 1
  field_simp
  ring

lemma G_zero (t : ℝ) : G t 0 = 0 := by simp [G]

/-- Integration by parts: `∫₀ᴸ k(u) sin(t u) du = −∫₀ᴸ k'(u) G(u) du` when `k(L) = 0`. -/
theorem integral_sin_eq {k k' : ℝ → ℝ} {L t : ℝ} (ht : 0 < t)
    (hk : ∀ x ∈ uIcc 0 L, HasDerivAt k (k' x) x) (hk' : ContinuousOn k' (uIcc 0 L)) (hkL : k L = 0) :
    ∫ u in (0 : ℝ)..L, k u * sin (t * u) = ∫ u in (0 : ℝ)..L, (-k' u) * G t u := by
  have hG : ∀ x ∈ uIcc 0 L, HasDerivAt (G t) (sin (t * x)) x := fun x _ => hasDerivAt_G t x ht.ne'
  have hk'i : IntervalIntegrable k' volume 0 L := hk'.intervalIntegrable
  have hsi : IntervalIntegrable (fun x => sin (t * x)) volume 0 L :=
    (continuous_sin.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 L
  have := integral_mul_deriv_eq_deriv_mul hk hG hk'i hsi
  rw [this, hkL, G_zero]
  simp only [zero_mul, mul_zero, sub_zero, zero_sub]
  rw [← intervalIntegral.integral_neg]
  congr 1
  ext u
  ring

/-- **Lemma 4, non-strict.** -/
theorem integral_sin_nonneg {k k' : ℝ → ℝ} {L t : ℝ} (hL : 0 ≤ L) (ht : 0 < t)
    (hk : ∀ x ∈ uIcc 0 L, HasDerivAt k (k' x) x) (hk' : ContinuousOn k' (uIcc 0 L))
    (hdec : ∀ x ∈ uIcc 0 L, k' x ≤ 0) (hkL : k L = 0) :
    0 ≤ ∫ u in (0 : ℝ)..L, k u * sin (t * u) := by
  rw [integral_sin_eq ht hk hk' hkL]
  refine intervalIntegral.integral_nonneg hL (fun u hu => ?_)
  have : u ∈ uIcc 0 L := by rw [uIcc_of_le hL]; exact hu
  exact mul_nonneg (by linarith [hdec u this]) (G_nonneg ht u)

/-- The zeros of `G t` (for `t ≠ 0`) form a countable set. -/
lemma countable_cos_eq_one (t : ℝ) (ht : t ≠ 0) : {u : ℝ | cos (t * u) = 1}.Countable := by
  refine (Set.countable_range (fun n : ℤ => (n : ℝ) * (2 * π) / t)).mono ?_
  intro u hu
  obtain ⟨n, hn⟩ := (cos_eq_one_iff (t * u)).mp hu
  exact ⟨n, by simp only; rw [hn]; field_simp⟩

/-- **Lemma 4 (strict).** A `C¹` function on `[0, L]` with `k' ≤ 0`, `k(L) = 0` and `k(0) > 0` has positive sine
transform at every frequency `t > 0`. -/
theorem integral_sin_pos {k k' : ℝ → ℝ} {L t : ℝ} (hL : 0 < L) (ht : 0 < t)
    (hk : ∀ x ∈ uIcc 0 L, HasDerivAt k (k' x) x) (hk' : ContinuousOn k' (uIcc 0 L))
    (hdec : ∀ x ∈ uIcc 0 L, k' x ≤ 0) (hkL : k L = 0) (hk0 : 0 < k 0) :
    0 < ∫ u in (0 : ℝ)..L, k u * sin (t * u) := by
  have hI : uIcc 0 L = Icc 0 L := uIcc_of_le hL.le
  rw [integral_sin_eq ht hk hk' hkL]
  have hGc : Continuous (G t) :=
    ((continuous_const.sub (continuous_cos.comp (continuous_const.mul continuous_id))).div_const t)
  refine intervalIntegral.integral_pos hL ?_ ?_ ?_
  · rw [← hI]; exact hk'.neg.mul hGc.continuousOn
  · intro x hx
    have : x ∈ uIcc 0 L := by rw [hI]; exact Ioc_subset_Icc_self hx
    exact mul_nonneg (by linarith [hdec x this]) (G_nonneg ht x)
  · by_contra hno
    push Not at hno
    -- off the countable set `cos(t u) = 1`, `G > 0` forces `k' = 0`
    have hz : ∀ x ∈ Icc 0 L, cos (t * x) ≠ 1 → k' x = 0 := by
      intro x hx hc
      have hGpos : 0 < G t x := div_pos (by
        have := cos_le_one (t * x); exact sub_pos.mpr (lt_of_le_of_ne this hc)) ht
      have h1 := hno x hx
      have h2 : -k' x ≤ 0 := by
        by_contra h; push Not at h; linarith [mul_pos h hGpos]
      have h3 := hdec x (by rw [hI]; exact hx)
      linarith
    have hint : ∫ u in (0 : ℝ)..L, k' u = k L - k 0 :=
      integral_eq_sub_of_hasDerivAt hk hk'.intervalIntegrable
    have hzero : ∫ u in (0 : ℝ)..L, k' u = ∫ u in (0 : ℝ)..L, (0 : ℝ) := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [(countable_cos_eq_one t ht.ne').ae_notMem volume] with x hx hxI
      rw [uIoc_of_le hL.le] at hxI
      exact hz x (Ioc_subset_Icc_self hxI) hx
    rw [hint, intervalIntegral.integral_zero, hkL] at hzero
    linarith

/-- Non-vacuity: the hypotheses of `integral_sin_pos` hold together for `k(u) = L − u` (any `L > 0`, `t > 0`). -/
theorem integral_sin_pos_hyps_satisfiable {L t : ℝ} (hL : 0 < L) (ht : 0 < t) :
    0 < ∫ u in (0 : ℝ)..L, (L - u) * sin (t * u) :=
  integral_sin_pos (k := fun u => L - u) (k' := fun _ => -1) hL ht
    (fun x _ => by simpa using (hasDerivAt_id x).const_sub L) continuousOn_const
    (fun _ _ => by norm_num) (by ring) (by simpa using hL)

end ConnesCvS.SineDecreasing
