import ConnesCvS.EntryFreq

/-!
# Connes x = 3, rung X3-2: a sharper enclosure of `γ`

The x = 2 enclosure `EntryConst.gammaI` (from `gamma_approx` at `n = 512`) is too wide for x = 3: it would dominate the
width of every diagonal entry. `gammaX` is `gamma_approx` at `n = 4096`: `H_4096` summed with outward rounding to `3^-40` after each
term (`sumI`), `log(4097/4096)` by `logI`, `log 4096 = 12 log 2` by `l2I`, error `(1/4095³ + 1/4096³)/24`. -/

open Real Set LeanCert.Core LeanCert.Core.IntervalRat

namespace ConnesCvS.EntryFreqX3

open EntryInterval EntryConst EntryFreq

/-- `n = 2^12` for `gamma_approx`. -/
def gN : ℕ := 4096

/-- `H_n` with outward rounding to `3^-40` after each term. -/
def HI : IntervalRat := sumI 40 (fun j => singleton (1 / ((j : ℚ) + 1))) gN

lemma harmonic_mem : (((harmonic gN : ℚ)) : ℝ) ∈ HI := by
  have h := mem_sumI (g := fun j : ℕ => 1 / ((j : ℝ) + 1)) 40
    (fun j => by have := IntervalRat.mem_singleton (1 / ((j : ℚ) + 1)); push_cast at this; exact this) gN
  have e : (((harmonic gN : ℚ)) : ℝ) = ∑ j ∈ Finset.range gN, 1 / ((j : ℝ) + 1) := by
    unfold harmonic; push_cast; simp [one_div]
  rw [e]; exact h

/-- `γ` from `gamma_approx` at `n = 4096`. -/
def gammaX : IntervalRat :=
  add (sub (add (add (sub HI (singleton 1)) (singleton (1 / (2 * ((gN : ℚ) + 1)))))
      (scale ((gN : ℚ) - 1 / 2) (logI 4 (singleton (((gN : ℚ) + 1) / gN))))) (scale 12 l2I))
    (symI ((1 / ((gN : ℚ) - 1) ^ 3 + 1 / (gN : ℚ) ^ 3) / 24))

theorem gammaX_mem : eulerMascheroniConstant ∈ gammaX := by
  have hg := gamma_approx (n := gN) (by unfold gN; norm_num)
  have el : Real.log ((gN : ℝ) + 1) - Real.log (gN : ℝ) = Real.log ((((gN : ℚ) + 1) / gN : ℚ) : ℝ) := by
    rw [← Real.log_div (by unfold gN; norm_num) (by unfold gN; norm_num)]; push_cast; rfl
  have en : Real.log (gN : ℝ) = ((12 : ℚ) : ℝ) * Real.log 2 := by
    rw [show (gN : ℝ) = 2 ^ 12 by unfold gN; norm_num, Real.log_pow]; norm_num
  rw [el, en] at hg
  have hlog := log_mem (x := ((((gN : ℚ) + 1) / gN : ℚ) : ℝ)) 4 (mem_singleton _)
    (by simp only [IntervalRat.singleton]; unfold gN; norm_num)
  have hy := mem_sub (mem_add (mem_add (mem_sub harmonic_mem (mem_singleton 1))
      (mem_singleton (1 / (2 * ((gN : ℚ) + 1))))) (mem_scale ((gN : ℚ) - 1 / 2) hlog)) (mem_scale 12 l2I_mem)
  refine mem_of_abs_sub (E := (1 / ((gN : ℝ) - 1) ^ 3 + 1 / (gN : ℝ) ^ 3) / 24) hy ?_ (le_of_eq ?_)
  · convert hg using 3; push_cast; ring
  · push_cast; ring

end ConnesCvS.EntryFreqX3
