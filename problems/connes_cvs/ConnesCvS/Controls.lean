import ConnesCvS.Basic

/-!
# Sanity controls for `ConnesCvS.Basic` (proved)

* `groundState_trivial`: the `GroundState` hypothesis is satisfiable (`N = 0`, `Q = (0)`, `ξ = 1`), so
  `riemannHypothesis_of_cvs_convergence` does not hold for the vacuous reason of an empty hypothesis.
* `cvsHat_trivial_real_zeros`: at that instance the conclusion of `CvSTheorem56` is true (zeros of
  `(e^{−iz} − 1)/(−iz)` are `2πm`, `m ≠ 0`), so the named hypothesis is not refuted by its simplest case.
* `cvsHat_zero_vec`: for `ξ = 0` the transform vanishes identically, so the `ξ ≠ 0` field of
  `GroundState` cannot be dropped (CvS write "let `ξ ∈ ker Q`").
-/

open Complex

namespace ConnesCvS

theorem groundState_trivial :
    GroundState 0 (fun _ => 0) (fun _ => 0) (fun _ => 1) where
  a_even _ _ := rfl
  b_odd _ _ := by simp
  nonneg v := by simp [qform, cvsMatrix]
  ker_iff v := by
    constructor
    · intro _
      exact ⟨v 0, fun i hi => by
        have : i = 0 := by simp at hi; omega
        subst this; simp⟩
    · intro _ i hi
      have : i = 0 := by simp at hi; omega
      subst this
      simp [qapply, cvsMatrix]
  even i hi := rfl
  ne_zero := ⟨0, by simp, one_ne_zero⟩

theorem cvsHat_trivial (z : ℂ) : cvsHat 0 (fun _ => 1) z = dslope exp 0 (-I * z) := by
  rw [cvsHat_eq_sum]
  simp [idx]

theorem cvsHat_trivial_real_zeros (z : ℂ) (hz : cvsHat 0 (fun _ => 1) z = 0) : z.im = 0 := by
  rw [cvsHat_trivial] at hz
  rcases eq_or_ne (-I * z) 0 with h | h
  · rw [h, dslope_same, Complex.deriv_exp, Complex.exp_zero] at hz
    exact absurd hz one_ne_zero
  · rw [dslope_of_ne _ h, slope_def_field, Complex.exp_zero, div_eq_zero_iff] at hz
    rcases hz with hz | hz
    · obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp (sub_eq_zero.mp hz)
      have hz' : z = -(n * (2 * Real.pi)) := by
        have : z = I * (-I * z) := by ring_nf; simp [I_sq]
        rw [this, hn]; ring_nf; simp [I_sq]
      rw [hz']
      simp
    · exact absurd (sub_eq_zero.mp hz) (by simpa using h)

theorem cvsHat_zero_vec (N : ℕ) (z : ℂ) : cvsHat N (fun _ => 0) z = 0 := by
  simp [cvsHat, trigPoly]

end ConnesCvS
