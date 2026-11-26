import Mathlib

/-!
# Lemma 3 of `problems/connes_approximants/UNIMODAL_REPORT.md`: the autocorrelation of a symmetric decreasing
function is non-increasing on `[0, ∞)`

`H : ℝ → ℝ` is *symmetric decreasing* when `|a| ≤ |b| → H b ≤ H a` (so `H` is even and non-increasing in `|x|`;
a non-negative even function supported on `[-L/2, L/2]` and non-increasing on `[0, L/2]` is one, extended by `0`).

    k(u) = ∫ H(s) H(s + u) ds,      0 ≤ u ≤ v  ⟹  k(v) ≤ k(u).

Proof (a pairing argument, no layer cake): reflecting `s ↦ −s − u − v` and using evenness,

    2 (k(u) − k(v)) = ∫ (H(s) − H(s + u + v)) (H(s + u) − H(s + v)) ds,

and both factors have the sign of `2s + u + v` (`|s| ≤ |s+u+v|` and `|s+u| ≤ |s+v|` each reduce to
`2s + u + v ≥ 0` when `0 ≤ u ≤ v`), so the integrand is pointwise `≥ 0`.

No non-negativity of `H` is used. Integrability: `H` integrable and bounded.
-/

open MeasureTheory

namespace ConnesCvS.Autocorr

/-- `H` is symmetric decreasing: `|a| ≤ |b| → H b ≤ H a`. -/
def SymmDecreasing (H : ℝ → ℝ) : Prop := ∀ a b : ℝ, |a| ≤ |b| → H b ≤ H a

/-- The autocorrelation `k(u) = ∫ H(s) H(s + u) ds`. -/
noncomputable def autocorr (H : ℝ → ℝ) (u : ℝ) : ℝ := ∫ s, H s * H (s + u)

variable {H : ℝ → ℝ}

lemma SymmDecreasing.even (hH : SymmDecreasing H) (x : ℝ) : H (-x) = H x :=
  le_antisymm (hH x (-x) (by rw [abs_neg])) (hH (-x) x (by rw [abs_neg]))

/-- Pointwise sign of the paired integrand. -/
lemma product_nonneg (hH : SymmDecreasing H) {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) (s : ℝ) :
    0 ≤ (H s - H (s + u + v)) * (H (s + u) - H (s + v)) := by
  rcases le_total 0 (2 * s + u + v) with h | h
  · have h1 : |s| ≤ |s + u + v| := sq_le_sq.mp (by nlinarith)
    have h2 : |s + u| ≤ |s + v| := sq_le_sq.mp (by nlinarith)
    exact mul_nonneg (sub_nonneg.mpr (hH _ _ h1)) (sub_nonneg.mpr (hH _ _ h2))
  · have h1 : |s + u + v| ≤ |s| := sq_le_sq.mp (by nlinarith)
    have h2 : |s + v| ≤ |s + u| := sq_le_sq.mp (by nlinarith)
    exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (hH _ _ h1)) (sub_nonpos.mpr (hH _ _ h2))

/-- Reflection: `∫ H(s + u + v) H(s + u) ds = ∫ H(s) H(s + v) ds` for even `H` (substitute `s ↦ −(u+v) − s`). -/
lemma integral_reflect (hH : SymmDecreasing H) (u v : ℝ) :
    ∫ s, H (s + u + v) * H (s + u) = ∫ s, H s * H (s + v) := by
  rw [← integral_sub_left_eq_self (fun s => H (s + u + v) * H (s + u)) volume (-(u + v))]
  congr 1
  ext s
  rw [show -(u + v) - s + u + v = -s by ring, show -(u + v) - s + u = -(s + v) by ring, hH.even, hH.even]

/-- Integrability of the shifted products, for `H` integrable and bounded. -/
lemma integrable_shift_mul (hint : Integrable H) {M : ℝ} (hb : ∀ x, |H x| ≤ M) (a b : ℝ) :
    Integrable (fun s => H (s + a) * H (s + b)) := by
  have ha : Integrable (fun s => H (s + a)) := hint.comp_add_right a
  have hb' : Integrable (fun s => H (s + b)) := hint.comp_add_right b
  refine hb'.bdd_mul (c := M) ha.aestronglyMeasurable ?_
  exact Filter.Eventually.of_forall fun s => by simpa [Real.norm_eq_abs] using hb (s + a)

/-- **Lemma 3.** The autocorrelation of an integrable, bounded, symmetric decreasing function is non-increasing on
`[0, ∞)`. -/
theorem autocorr_antitone (hH : SymmDecreasing H) (hint : Integrable H) {M : ℝ} (hb : ∀ x, |H x| ≤ M)
    {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) : autocorr H v ≤ autocorr H u := by
  have i0u := integrable_shift_mul hint hb 0 u
  have i0v := integrable_shift_mul hint hb 0 v
  have iuu := integrable_shift_mul hint hb (u + v) u
  have iuv := integrable_shift_mul hint hb (u + v) v
  simp only [add_zero] at i0u i0v
  have hpair : 0 ≤ ∫ s, (H s - H (s + u + v)) * (H (s + u) - H (s + v)) :=
    integral_nonneg fun s => product_nonneg hH hu huv s
  have hexp : ∫ s, (H s - H (s + u + v)) * (H (s + u) - H (s + v)) =
      (∫ s, H s * H (s + u)) - (∫ s, H s * H (s + v)) - (∫ s, H (s + u + v) * H (s + u))
        + ∫ s, H (s + u + v) * H (s + v) := by
    have e : ∀ s, (H s - H (s + u + v)) * (H (s + u) - H (s + v)) =
        H s * H (s + u) - H s * H (s + v) - H (s + (u + v)) * H (s + u) + H (s + (u + v)) * H (s + v) := by
      intro s; rw [← add_assoc]; ring
    simp_rw [e]
    rw [integral_add, integral_sub, integral_sub]
    · simp_rw [← add_assoc]
    all_goals first
      | exact i0u | exact i0v | exact iuu | exact iuv
      | exact i0u.sub i0v | exact (i0u.sub i0v).sub iuu
  have hr1 := integral_reflect hH u v
  have hr2 : ∫ s, H (s + u + v) * H (s + v) = ∫ s, H s * H (s + u) := by
    have := integral_reflect hH v u
    rw [show (fun s => H (s + v + u) * H (s + v)) = fun s => H (s + u + v) * H (s + v) by
      ext s; ring_nf] at this
    exact this
  rw [hexp, hr1, hr2] at hpair
  unfold autocorr
  linarith

/-- Non-vacuity: the indicator of `[-1, 1]` is symmetric decreasing, integrable and bounded. -/
theorem symmDecreasing_indicator : SymmDecreasing (Set.indicator (Set.Icc (-1 : ℝ) 1) (fun _ => (1 : ℝ))) := by
  intro a b hab
  by_cases hb : b ∈ Set.Icc (-1 : ℝ) 1
  · have ha : a ∈ Set.Icc (-1 : ℝ) 1 := by
      rw [Set.mem_Icc, ← abs_le] at hb ⊢; exact hab.trans hb
    simp [Set.indicator_of_mem ha, Set.indicator_of_mem hb]
  · rw [Set.indicator_of_notMem hb]
    exact Set.indicator_nonneg (fun _ _ => zero_le_one) a

end ConnesCvS.Autocorr
