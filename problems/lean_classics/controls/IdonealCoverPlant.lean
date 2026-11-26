import LeanClassics.IdonealCover
-- Control for IdonealCover (E4): every example before "Positive controls" MUST fail (lines pinned in
-- controls/plant_idoneal_cover.sh); the positive controls after it MUST NOT. Each near miss is FALSE as stated and
-- reuses the real proof's tactics, so a failure shows the numeric machinery can tell true from false.
open Real LeanClassics.IdonealCover LeanClassics.IdonealConsts LeanClassics.IdonealList

-- 1. a term enclosure 0.002 below the true 2^(-13/12) = 0.4719...
example : Real.exp (Real.log 2 * -(13 / 12)) ≤ 0.47 := by
  leancert (trust := kernel)
-- 2. the closed margin with log d0 lowered to 27.1 (true margin there is about -0.018)
example : 11 * Real.log 2 + Real.log (17017 / 3072) - (1 / 2 - 2 * (1 / 12) ^ 2) * (27.1 : ℝ) <
    Real.log 2 - Real.log Real.pi + coverK - 2 * (1 / 12) ^ 2 * (Real.log 4 - Real.log Real.pi) := by
  have h4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  obtain ⟨h2a, h2b⟩ := log_two_mem
  obtain ⟨hpa, hpb⟩ := log_pi_mem
  have hZ := log_Z_ge
  have hM := log_M7_le
  rw [h4, coverK, Atoms.ZDhi, Atoms.Z1lo]
  push_cast
  norm_num
  linarith
-- 3. psi(1 + 1/24) <= -0.51 (false: psi(25/24) = -0.5048...)
example : LeanClassics.IdonealL1.digamma (1 + 1 / 24) ≤ -0.51 := by
  have h := digamma_one_add_le (x := 1 / 24) (by norm_num) (by norm_num) 10
  have hg := LeanClassics.EulerGammaBounds.eulerMascheroniConstant_gt
  have hH : (harmonic 11 : ℝ) = 83711 / 27720 := by
    norm_num [harmonic, Finset.sum_range_succ]
  simp only [show (10 + 1 : ℕ) = 11 from rfl, hH] at h
  norm_num [Finset.sum_range_succ] at h
  linarith
-- 4. log(Z2lo/Z1hi) >= -2.1238 (false: it is -2.12382...)
example : -2.1238 ≤ Real.log ((Atoms.Z2lo : ℝ) / (Atoms.Z1hi : ℝ)) := by
  rw [Atoms.Z2lo, Atoms.Z1hi]; push_cast
  leancert (trust := kernel)

-- Positive controls
example : IdonealNumericCover := idonealNumericCover
example : Real.exp (Real.log 2 * -(13 / 12)) ≤ 0.472 := by
  leancert (trust := kernel)
