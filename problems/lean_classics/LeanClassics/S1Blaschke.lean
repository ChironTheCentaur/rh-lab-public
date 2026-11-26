import Zeta23.FromPNTPlus.StrongPNTPrefix

/-!
# Littlewood's `S₁(T)`: a pointwise lower bound for `log ‖f‖` (Landau's lemma)

Let `f` be analytic on a neighbourhood of the closed unit disc with `f 0 = 1`, finitely many zeros
there, and `‖f‖ ≤ B` on `‖z‖ ≤ R`. For `0 < r' < r < R < 1` and `‖z‖ ≤ r'` with `f z ≠ 0`,

  `log ‖f z‖ ≥ ∑_{‖ρ‖ ≤ r} m_ρ (log ‖z − ρ‖ − log 2) − 2 (log B + 1) r' / (r − r')`.

Proof: zeta23's port of the PNT+ Blaschke factor `BlaschkeB r R f` is analytic and zero-free on
`‖z‖ ≤ r` with `‖BlaschkeB 0‖ ≥ 1` and `‖BlaschkeB‖ ≤ B`; take a logarithm `J`
(`LogOfAnalyticFunction'`) and apply Borel–Carathéodory (`borelCaratheodory'`) to it; then undo the
Blaschke factors, each of modulus at most `2` on the disc.
-/

open Complex Real Set Metric ComplexConjugate

noncomputable section

namespace LeanClassics.S1

theorem log_norm_ge_of_blaschke {f : ℂ → ℂ} {B r' r R : ℝ}
    (r'_pos : 0 < r') (r'_lt_r : r' < r) (r_lt_R : r < R) (R_lt_one : R < 1)
    (hfAnalytic : AnalyticOnNhd ℂ f (closedBall 0 1)) (hf0 : f 0 = 1)
    (hfin : (SetOfZeros 1 f).Finite) (hB : ∀ z : ℂ, ‖z‖ ≤ R → ‖f z‖ ≤ B)
    {z : ℂ} (hz : ‖z‖ ≤ r') (hfz : f z ≠ 0) :
    ∑ ρ ∈ (finiteSetOfZeros_mono (r_lt_R.trans R_lt_one) hfin).toFinset,
        (analyticOrderNatAt f ρ : ℝ) * (Real.log ‖z - ρ‖ - Real.log 2)
      - 2 * (Real.log B + 1) * r' / (r - r') ≤ Real.log ‖f z‖ := by
  have r_pos : 0 < r := r'_pos.trans r'_lt_r
  have R_pos : 0 < R := r_pos.trans r_lt_R
  have r_lt_one : r < 1 := r_lt_R.trans R_lt_one
  have hf0' : f 0 ≠ 0 := by rw [hf0]; exact one_ne_zero
  set hfr := finiteSetOfZeros_mono r_lt_one hfin with hfr_def
  set Z := hfr.toFinset with hZ
  set Bl := BlaschkeB r R f with hBl
  have hBan : AnalyticOnNhd ℂ Bl (closedBall 0 R) :=
    BlaschkeAnalytic r_pos r_lt_R R_lt_one hfin hfAnalytic hf0'
  have hBne : ∀ w ∈ closedBall (0 : ℂ) r, Bl w ≠ 0 :=
    BlaschkeNonzero r_pos r_lt_R R_lt_one hfin hfAnalytic hf0'
  have hB0 : 1 ≤ ‖Bl 0‖ := by
    have := norm_fOfZero_le_norm_BlaschkeOfZero r_pos r_lt_R R_lt_one hfin hf0'
    rwa [hf0, norm_one] at this
  have hBle : ∀ w ∈ closedBall (0 : ℂ) R, ‖Bl w‖ ≤ B := fun w hw =>
    DiskBound r_pos r_lt_R R_lt_one hfin hfAnalytic hf0' hB hw
  have hB1 : 1 ≤ B := by
    have := hB 0 (by simp; exact R_pos.le); rwa [hf0, norm_one] at this
  have hlogB : 0 ≤ Real.log B := Real.log_nonneg hB1
  obtain ⟨J, hJan, hJ0, -, hJre⟩ := LogOfAnalyticFunction' r'_pos r'_lt_r r_lt_R hBan hBne
  set M := Real.log B + 1 with hM
  have hMpos : 0 < M := by linarith
  have hJle : ∀ w ∈ ball (0 : ℂ) r, (J w).re ≤ M := by
    intro w hw
    rw [← hJre w hw]
    have hw' : w ∈ closedBall (0 : ℂ) R :=
      closedBall_subset_closedBall r_lt_R.le (ball_subset_closedBall hw)
    have h1 : Real.log ‖Bl w‖ ≤ Real.log B :=
      Real.log_le_log (norm_pos_iff.mpr (hBne w (ball_subset_closedBall hw))) (hBle w hw')
    have h2 : 0 ≤ Real.log ‖Bl 0‖ := Real.log_nonneg hB0
    linarith
  have hzc : z ∈ closedBall (0 : ℂ) r' := by simpa using hz
  have hBC := borelCaratheodory' hMpos r_pos r'_lt_r hJan.analyticOn hJ0 hJle hzc
  -- lower bound for log ‖Bl z‖
  have hzr : z ∈ ball (0 : ℂ) r := by simp; linarith
  have hBlz : -(2 * M * r' / (r - r')) ≤ Real.log ‖Bl z‖ := by
    have h1 := hJre z hzr
    have h2 : -‖J z‖ ≤ (J z).re := by
      have := abs_re_le_norm (J z); rw [abs_le] at this; linarith
    have h3 : 0 ≤ Real.log ‖Bl 0‖ := Real.log_nonneg hB0
    linarith
  -- the factorisation  Bl z = f z / ∏ (z - ρ)^m * ∏ (R - z ρ̄/R)^m
  have hzZ : z ∉ SetOfZeros r f := fun h => hfz h.2
  have hBlz_eq : Bl z = f z / (∏ ρ ∈ Z, (z - ρ) ^ analyticOrderNatAt f ρ) *
      ∏ ρ ∈ Z, (R - z * conj ρ / R) ^ analyticOrderNatAt f ρ := by
    simp only [hBl, BlaschkeB, Cf, dif_pos hfr, dif_neg hzZ, hZ]
  have hmemZ : ∀ ρ ∈ Z, ‖ρ‖ ≤ r ∧ f ρ = 0 := fun ρ hρ => hfr.mem_toFinset.mp hρ
  have hne1 : ∀ ρ ∈ Z, z - ρ ≠ 0 := by
    intro ρ hρ h
    rw [sub_eq_zero] at h
    exact hfz (h ▸ (hmemZ ρ hρ).2)
  have hfac_le : ∀ ρ ∈ Z, ‖(R : ℂ) - z * conj ρ / R‖ ≤ 2 := by
    intro ρ hρ
    have hρr := (hmemZ ρ hρ).1
    calc ‖(R : ℂ) - z * conj ρ / R‖ ≤ ‖(R : ℂ)‖ + ‖z * conj ρ / R‖ := norm_sub_le _ _
      _ = R + ‖z‖ * ‖ρ‖ / R := by
          rw [norm_div, norm_mul, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs,
            abs_of_pos R_pos]
      _ ≤ R + 1 := by
          have h : ‖z‖ * ‖ρ‖ ≤ 1 * R :=
            mul_le_mul (by linarith) (by linarith) (norm_nonneg _) zero_le_one
          have := (div_le_iff₀ R_pos).mpr h
          linarith
      _ ≤ 2 := by linarith
  have hne2 : ∀ ρ ∈ Z, (R : ℂ) - z * conj ρ / R ≠ 0 := by
    intro ρ hρ h
    have hρr := (hmemZ ρ hρ).1
    have h' : z * conj ρ / R = R := by rw [sub_eq_zero] at h; exact h.symm
    have hn := congrArg norm h'
    rw [norm_div, norm_mul, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos R_pos] at hn
    have : ‖z‖ * ‖ρ‖ ≤ r' * r := mul_le_mul hz hρr (norm_nonneg _) r'_pos.le
    have h4 : ‖z‖ * ‖ρ‖ = R * R := by field_simp at hn; linarith
    nlinarith
  -- logs
  have hP1 : (∏ ρ ∈ Z, (z - ρ) ^ analyticOrderNatAt f ρ) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun ρ hρ => pow_ne_zero _ (hne1 ρ hρ)
  have hP2 : (∏ ρ ∈ Z, ((R : ℂ) - z * conj ρ / R) ^ analyticOrderNatAt f ρ) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun ρ hρ => pow_ne_zero _ (hne2 ρ hρ)
  have hfz_eq : f z = Bl z * (∏ ρ ∈ Z, (z - ρ) ^ analyticOrderNatAt f ρ) /
      ∏ ρ ∈ Z, ((R : ℂ) - z * conj ρ / R) ^ analyticOrderNatAt f ρ := by
    rw [hBlz_eq]
    generalize (∏ ρ ∈ Z, (z - ρ) ^ analyticOrderNatAt f ρ) = A at hP1 ⊢
    generalize (∏ ρ ∈ Z, ((R : ℂ) - z * conj ρ / R) ^ analyticOrderNatAt f ρ) = C at hP2 ⊢
    field_simp
  have hlogprod : ∀ (g : ℂ → ℂ), (∀ ρ ∈ Z, g ρ ≠ 0) →
      Real.log ‖∏ ρ ∈ Z, g ρ ^ analyticOrderNatAt f ρ‖ =
        ∑ ρ ∈ Z, (analyticOrderNatAt f ρ : ℝ) * Real.log ‖g ρ‖ := by
    intro g hg
    rw [norm_prod, Real.log_prod (fun ρ hρ => by
      rw [norm_pow]; exact pow_ne_zero _ (norm_ne_zero_iff.mpr (hg ρ hρ)))]
    refine Finset.sum_congr rfl fun ρ _ => ?_
    rw [norm_pow, Real.log_pow]
  have hBlz0 : Bl z ≠ 0 := hBne z (ball_subset_closedBall hzr)
  have hlogf : Real.log ‖f z‖ = Real.log ‖Bl z‖ +
      ∑ ρ ∈ Z, (analyticOrderNatAt f ρ : ℝ) * Real.log ‖z - ρ‖ -
      ∑ ρ ∈ Z, (analyticOrderNatAt f ρ : ℝ) * Real.log ‖(R : ℂ) - z * conj ρ / R‖ := by
    rw [hfz_eq, norm_div, norm_mul,
      Real.log_div (mul_ne_zero (norm_ne_zero_iff.mpr hBlz0) (norm_ne_zero_iff.mpr hP1))
        (norm_ne_zero_iff.mpr hP2),
      Real.log_mul (norm_ne_zero_iff.mpr hBlz0) (norm_ne_zero_iff.mpr hP1),
      hlogprod (fun ρ => z - ρ) hne1, hlogprod (fun ρ => (R : ℂ) - z * conj ρ / R) hne2]
  have hsum2 : ∑ ρ ∈ Z, (analyticOrderNatAt f ρ : ℝ) * Real.log ‖(R : ℂ) - z * conj ρ / R‖ ≤
      ∑ ρ ∈ Z, (analyticOrderNatAt f ρ : ℝ) * Real.log 2 := by
    refine Finset.sum_le_sum fun ρ hρ => mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    exact Real.log_le_log (norm_pos_iff.mpr (hne2 ρ hρ)) (hfac_le ρ hρ)
  have hsplit : ∑ ρ ∈ Z, (analyticOrderNatAt f ρ : ℝ) * (Real.log ‖z - ρ‖ - Real.log 2) =
      ∑ ρ ∈ Z, (analyticOrderNatAt f ρ : ℝ) * Real.log ‖z - ρ‖ -
        ∑ ρ ∈ Z, (analyticOrderNatAt f ρ : ℝ) * Real.log 2 := by
    rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun ρ _ => by ring
  have hM' : 2 * (Real.log B + 1) * r' / (r - r') = 2 * M * r' / (r - r') := by rw [hM]
  rw [hsplit, hM', hlogf]
  linarith

end LeanClassics.S1
