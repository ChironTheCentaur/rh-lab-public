import Mathlib

/-!
# Lemma 4, derivative-free form: the sine transform of a continuous non-increasing function that vanishes from `L`
on is positive

    k continuous and non-increasing on [0, ∞),  k = 0 on [L, ∞),  k(0) > 0,  t > 0   ⟹   0 < ∫₀ᴸ k(u) sin(t u) du.

`SineDecreasing.integral_sin_pos` needs `k ∈ C¹`; the autocorrelation `k = h ⋆ h` of the ground state's test
function is only known to be continuous and non-increasing (`Autocorr.autocorr_antitone`), so this is the form used.

Proof (the half-period argument of UNIMODAL_REPORT.md, Lemma 4). Put `p = π/t` and take `M` even with `M p ≥ L`.
Cutting `[0, M p]` into half-periods and shifting each to `[0, p]` (`sin(t(v + j p)) = (−1)^j sin(t v)`),

    ∫₀ᴸ k(u) sin(t u) du = ∫₀ᵖ sin(t v) A(v) dv,     A(v) = Σ_{j<M} (−1)^j k(v + j p).

Grouping `A` in pairs `k(v + 2ip) − k(v + (2i+1)p) ≥ 0` gives `A ≥ 0` on `[0, p]`, and telescoping gives
`A(0) + A(p) = k(0) − k(M p) = k(0) > 0`. If the integral were `0`, then `A = 0` on `(0, p)` (where `sin(t ·) > 0`), so
by continuity `A(0) = A(p) = 0`, a contradiction.
-/

open Real intervalIntegral MeasureTheory Set Finset

namespace ConnesCvS.SineAntitone

/-- The alternating sum `A(v) = Σ_{j<M} (−1)^j k(v + j p)`. -/
noncomputable def altSum (k : ℝ → ℝ) (p : ℝ) (M : ℕ) (v : ℝ) : ℝ :=
  ∑ j ∈ range M, (-1 : ℝ) ^ j * k (v + j * p)

lemma altSum_pairs (k : ℝ → ℝ) (p : ℝ) (m : ℕ) (v : ℝ) :
    altSum k p (2 * m) v = ∑ i ∈ range m, (k (v + (2 * i : ℕ) * p) - k (v + (2 * i + 1 : ℕ) * p)) := by
  induction m with
  | zero => simp [altSum]
  | succ m ih =>
    rw [show 2 * (m + 1) = 2 * m + 1 + 1 by ring, altSum, sum_range_succ, sum_range_succ, ← altSum, ih,
      sum_range_succ]
    rw [pow_succ, pow_mul]
    simp only [neg_one_sq, one_pow, one_mul, mul_neg, mul_one, neg_mul]
    push_cast
    ring

lemma altSum_nonneg {k : ℝ → ℝ} {p : ℝ} (hp : 0 < p) (hanti : AntitoneOn k (Ici 0)) (m : ℕ) {v : ℝ}
    (hv : 0 ≤ v) : 0 ≤ altSum k p (2 * m) v := by
  rw [altSum_pairs]
  refine sum_nonneg fun i _ => sub_nonneg.mpr (hanti ?_ ?_ ?_)
  · simp only [Set.mem_Ici]; positivity
  · simp only [Set.mem_Ici]; positivity
  · push_cast; nlinarith

lemma altSum_zero_add_p (k : ℝ → ℝ) (p : ℝ) (M : ℕ) :
    altSum k p M 0 + altSum k p M p = k 0 - (-1 : ℝ) ^ M * k (M * p) := by
  induction M with
  | zero => simp [altSum]
  | succ M ih =>
    have h1 : altSum k p (M + 1) 0 = altSum k p M 0 + (-1) ^ M * k (M * p) := by
      simp [altSum, sum_range_succ]
    have h2 : altSum k p (M + 1) p = altSum k p M p + (-1) ^ M * k ((M + 1 : ℕ) * p) := by
      rw [altSum, sum_range_succ, ← altSum]; congr 2; push_cast; ring_nf
    rw [h1, h2]
    have : altSum k p M 0 + (-1) ^ M * k (↑M * p) + (altSum k p M p + (-1) ^ M * k (↑(M + 1) * p)) =
        (altSum k p M 0 + altSum k p M p) + (-1) ^ M * k (↑M * p) + (-1) ^ M * k (↑(M + 1) * p) := by ring
    rw [this, ih, pow_succ]
    ring

lemma altSum_continuousOn {k : ℝ → ℝ} {p : ℝ} (hp : 0 ≤ p) (hcont : ContinuousOn k (Ici 0)) (M : ℕ) :
    ContinuousOn (altSum k p M) (Icc 0 p) := by
  unfold altSum
  refine continuousOn_finsetSum _ fun j _ => continuousOn_const.mul ?_
  refine hcont.comp (continuousOn_id.add continuousOn_const) fun v hv => ?_
  simp only [Set.mem_Ici]
  have := hv.1
  positivity

/-- One half-period shift: `∫_{jp}^{(j+1)p} k(u) sin(t u) du = (−1)^j ∫₀ᵖ k(v + jp) sin(t v) dv`, `p = π/t`. -/
lemma integral_half_period (k : ℝ → ℝ) {t : ℝ} (ht : 0 < t) (j : ℕ) :
    ∫ u in (j * (π / t))..((j + 1 : ℕ) * (π / t)), k u * sin (t * u) =
      (-1 : ℝ) ^ j * ∫ v in (0 : ℝ)..(π / t), k (v + j * (π / t)) * sin (t * v) := by
  rw [← intervalIntegral.integral_const_mul]
  have := intervalIntegral.integral_comp_add_right (fun u => k u * sin (t * u)) (j * (π / t))
    (a := 0) (b := π / t)
  simp only [zero_add] at this
  rw [show ((j + 1 : ℕ) : ℝ) * (π / t) = π / t + j * (π / t) by push_cast; ring, ← this]
  congr 1
  ext v
  have hs : sin (t * (v + j * (π / t))) = (-1 : ℝ) ^ j * sin (t * v) := by
    rw [show t * (v + j * (π / t)) = t * v + j * π by field_simp, sin_add_nat_mul_pi]
  rw [hs]
  ring

/-- **Lemma 4 (derivative-free).** -/
theorem integral_sin_pos {k : ℝ → ℝ} {L t : ℝ} (hL : 0 < L) (ht : 0 < t)
    (hcont : ContinuousOn k (Ici 0)) (hanti : AntitoneOn k (Ici 0)) (hzero : ∀ u, L ≤ u → k u = 0)
    (hk0 : 0 < k 0) : 0 < ∫ u in (0 : ℝ)..L, k u * sin (t * u) := by
  set p := π / t with hp_def
  have hp : 0 < p := div_pos pi_pos ht
  -- an even number of half-periods covering [0, L]
  obtain ⟨m, hm⟩ := exists_nat_gt (L / p)
  set M := 2 * m with hM
  have hMp : L ≤ M * p := by
    have : L < m * p := by rwa [div_lt_iff₀ hp] at hm
    have : (m : ℝ) * p ≤ M * p := by
      rw [hM]; push_cast; nlinarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
    linarith
  -- integrability of the integrand on any [a, b] ⊆ [0, ∞)
  have hint : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → IntervalIntegrable (fun u => k u * sin (t * u)) volume a b := by
    intro a b ha hb
    refine ContinuousOn.intervalIntegrable ?_
    refine (hcont.mono fun x hx => ?_).mul (continuous_sin.comp (continuous_const.mul continuous_id)).continuousOn
    simp only [Set.mem_Ici]
    rcases le_total a b with h | h
    · rw [uIcc_of_le h] at hx; linarith [hx.1]
    · rw [uIcc_of_ge h] at hx; linarith [hx.1]
  -- extend to [0, M p]
  have hext : ∫ u in (0 : ℝ)..L, k u * sin (t * u) = ∫ u in (0 : ℝ)..(M * p), k u * sin (t * u) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (b := L) (c := M * p) (hint 0 L le_rfl hL.le)
      (hint L _ hL.le (by positivity))]
    have : ∫ u in L..(M * p), k u * sin (t * u) = 0 := by
      rw [← intervalIntegral.integral_zero (a := L) (b := M * p) (μ := volume)]
      refine intervalIntegral.integral_congr fun u hu => ?_
      rw [uIcc_of_le hMp] at hu
      simp [hzero u hu.1]
    rw [this, add_zero]
  -- cut into half-periods
  have hcut : ∫ u in (0 : ℝ)..(M * p), k u * sin (t * u) =
      ∫ v in (0 : ℝ)..p, sin (t * v) * altSum k p M v := by
    have hsum := intervalIntegral.sum_integral_adjacent_intervals (a := fun j : ℕ => (j : ℝ) * p)
      (f := fun u => k u * sin (t * u)) (μ := volume) (n := M)
      (fun j _ => hint _ _ (by positivity) (by positivity))
    simp only [Nat.cast_zero, zero_mul] at hsum
    rw [← hsum]
    rw [Finset.sum_congr rfl fun j _ => integral_half_period k ht j]
    rw [← hp_def]
    simp_rw [← intervalIntegral.integral_const_mul]
    rw [← intervalIntegral.integral_finsetSum]
    · refine intervalIntegral.integral_congr fun v _ => ?_
      simp only [altSum, mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    · intro j _
      refine ContinuousOn.intervalIntegrable ?_
      refine continuousOn_const.mul ((hcont.comp (continuousOn_id.add continuousOn_const) fun v hv => ?_).mul
        (continuous_sin.comp (continuous_const.mul continuous_id)).continuousOn)
      rw [uIcc_of_le hp.le] at hv
      simp only [Set.mem_Ici]
      exact add_nonneg hv.1 (by positivity)
  rw [hext, hcut]
  -- positivity on [0, p]
  have hA0 : ∀ v ∈ Icc 0 p, 0 ≤ altSum k p M v := fun v hv => altSum_nonneg hp hanti m hv.1
  have hAc := altSum_continuousOn hp.le hcont M
  have hsin_pos : ∀ v ∈ Ioo 0 p, 0 < sin (t * v) := by
    intro v hv
    refine sin_pos_of_pos_of_lt_pi (mul_pos ht hv.1) ?_
    have := hv.2
    rw [hp_def, lt_div_iff₀ ht] at this
    linarith
  refine intervalIntegral.integral_pos hp ?_ ?_ ?_
  · exact (continuous_sin.comp (continuous_const.mul continuous_id)).continuousOn.mul hAc
  · intro v hv
    refine mul_nonneg ?_ (hA0 v (Ioc_subset_Icc_self hv))
    exact sin_nonneg_of_nonneg_of_le_pi (by nlinarith [hv.1]) (by
      have := hv.2; rw [hp_def, le_div_iff₀ ht] at this; linarith)
  · by_contra hno
    push Not at hno
    have hz : EqOn (altSum k p M) (fun _ => 0) (Ioo 0 p) := by
      intro v hv
      have h1 := hno v (Ioo_subset_Icc_self hv)
      have h2 := hA0 v (Ioo_subset_Icc_self hv)
      have h3 := hsin_pos v hv
      by_contra hne
      have : 0 < altSum k p M v := lt_of_le_of_ne h2 (Ne.symm hne)
      linarith [mul_pos h3 this]
    have hz' : EqOn (altSum k p M) (fun _ => 0) (Icc 0 p) :=
      hz.of_subset_closure hAc continuousOn_const Ioo_subset_Icc_self
        (by rw [closure_Ioo hp.ne]) 
    have htel := altSum_zero_add_p k p M
    rw [hz' ⟨le_rfl, hp.le⟩, hz' ⟨hp.le, le_rfl⟩, hzero _ hMp] at htel
    simp at htel
    linarith

/-- Non-vacuity: `k(u) = max (1 − u) 0` meets every hypothesis with `L = 1`. -/
theorem integral_sin_pos_hyps_satisfiable {t : ℝ} (ht : 0 < t) :
    0 < ∫ u in (0 : ℝ)..1, max (1 - u) 0 * sin (t * u) :=
  integral_sin_pos one_pos ht (by fun_prop)
    (fun a _ b _ hab => max_le_max (by linarith) le_rfl)
    (fun u hu => max_eq_right (by linarith)) (by norm_num)

end ConnesCvS.SineAntitone
