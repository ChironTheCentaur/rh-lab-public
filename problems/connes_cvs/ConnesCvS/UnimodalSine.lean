import ConnesCvS.Autocorr
import ConnesCvS.SineAntitone

/-!
# Lemmas 3 + 4 composed: a symmetric decreasing test function has positive autocorrelation sine transform

For `H` symmetric decreasing (`Autocorr.SymmDecreasing`), integrable, bounded and zero outside `[-L/2, L/2]`, with
`k = autocorr H` continuous on `[0, ∞)` and `k(0) = ∫ H² > 0`:

    0 < ∫₀ᴸ k(u) sin(t u) du      for every t > 0.

This is the sign statement of UNIMODAL_REPORT.md's Theorem in sine form; by Lemma 2 (sine form, next step of the
chain,) it is `I(t) < 0` at every zero. Continuity of `k` is a hypothesis here; it is discharged for
the concrete test function (a trigonometric polynomial times the indicator of `[-L/2, L/2]`) in that step.
-/

open Real MeasureTheory Set

namespace ConnesCvS.UnimodalSine

open Autocorr

/-- The autocorrelation vanishes from `L` on when `H` vanishes outside `[-L/2, L/2]`. -/
lemma autocorr_eq_zero_of_ge {H : ℝ → ℝ} {L : ℝ} (hsupp : ∀ x, L / 2 < |x| → H x = 0) {u : ℝ} (hu : L < u) :
    autocorr H u = 0 := by
  unfold autocorr
  rw [← integral_zero ℝ ℝ]
  congr 1
  ext s
  by_cases hs : L / 2 < |s|
  · simp [hsupp s hs]
  · have : L / 2 < |s + u| := by
      push Not at hs
      rw [abs_le] at hs
      rw [lt_abs]; left; linarith
    simp [hsupp _ this]

/-- **Theorem (sine form).** -/
theorem integral_autocorr_sin_pos {H : ℝ → ℝ} {L t M : ℝ} (hL : 0 < L) (ht : 0 < t)
    (hH : SymmDecreasing H) (hint : Integrable H) (hb : ∀ x, |H x| ≤ M)
    (hsupp : ∀ x, L / 2 < |x| → H x = 0)
    (hcont : ContinuousOn (autocorr H) (Ici 0)) (h0 : 0 < autocorr H 0) :
    0 < ∫ u in (0 : ℝ)..L, autocorr H u * sin (t * u) := by
  refine SineAntitone.integral_sin_pos hL ht hcont ?_ ?_ h0
  · intro a ha b _ hab
    exact autocorr_antitone hH hint hb ha hab
  · intro u hu
    rcases hu.lt_or_eq with h | h
    · exact autocorr_eq_zero_of_ge hsupp h
    · -- `k(L) = 0` by continuity from the right, since `k = 0` on `(L, ∞)`
      subst h
      have hsub : Ioi L ⊆ Ici 0 := fun v hv => le_of_lt (lt_trans hL hv)
      have hcw : ContinuousWithinAt (autocorr H) (Ioi L) L :=
        (hcont L (mem_Ici.mpr hL.le)).mono hsub
      have h1 : Filter.Tendsto (fun _ : ℝ => (0 : ℝ)) (nhdsWithin L (Ioi L)) (nhds (autocorr H L)) :=
        hcw.tendsto.congr' (eventually_nhdsWithin_of_forall fun v hv => autocorr_eq_zero_of_ge hsupp hv)
      exact (tendsto_nhds_unique h1 tendsto_const_nhds)

end ConnesCvS.UnimodalSine
