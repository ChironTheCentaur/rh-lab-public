import LeanClassics.Abscissa
import LeanClassics.XiMonotoneFull
import LeanClassics.BSYIff

/-
Two side conditions in the RH criteria that are artifacts of the way the statement is written, and the
exception-free forms that replace them, for every line Re s = b.

* **Horizontal monotonicity on the left (Matiyasevich–Saidak–Zvengrowski).** The |ζ| form, "|ζ(σ + it)| is
  strictly decreasing on σ < 1/2", needs |t| ≥ 8 (`problems/speiser`, `Speiser.Horizontal`, and the η form
  `Speiser.Eta`): near the real axis the Γ-factor of ζ(s) = ξ(s)/(s(s − 1)/2 · π^{−s/2} Γ(s/2)) is not
  monotone (the trivial zeros −2, −4, … sit there). Written with ξ the condition disappears and the
  statement holds for every b with no condition on t:
  `zeroFreeRight_iff_strictAntiOn_norm_xi_left`: ζ has no zero with Re s > b iff σ ↦ |ξ(σ + it)| is strictly
  decreasing on (−∞, 1 − b) for every t. At b = 1/2 this is Sondow–Dumitrescu's Corollary 1
  (`SondowDumitrescu.riemannHypothesis_iff_strictAntiOn_norm_xi`, re-derived, rfl-checked). The η form adds
  the zeros of 1 − 2^{1−s} (all on Re s = 1) and is absorbed by the same ξ statement.

* **Merlini / SBM Theorem 2 on the line Re s = b** (`SBMGen.zeroFreeRight_iff_sbm`) needs a + b ≠ 1: its right
  side contains the factor (a + b − 1) and Lean's log 0 = 0. Written with the entire function
  R(s) = (s − 1)ζ(s) (`riemannZeta₁`, R(1) = 1) the condition disappears:
  `zeroFreeRight_iff_sbm_zeta₁`: for a > 0 and 1/2 ≤ b < 1, ζ has no zero with Re s > b iff
  (a/π) ∫ log|ζ(b + it)| / (a² + t²) dt = log|R(a + b)| − log(a − b + 1).
  Off the diagonal a + b = 1 it is the library's Theorem 2 (`sbm_zeta₁_eq_sbm_of_ne`); at b = 1/2,
  a = 1/2 it is the Balazard–Saias–Yor criterion (`riemannHypothesis_iff_bsy_of_sbm_zeta₁`, the
  statement of `BSY.riemannHypothesis_iff_bsy`, rfl-checked).
-/

open Complex Real Set MeasureTheory

noncomputable section

namespace LeanClassics.UnifyArtifacts

open LeanClassics.SBMGen LeanClassics.Abscissa
open LeanClassics.Lagarias (ξ)

/-! ### |ξ| on the left of 1 − b -/

/-- **MSZ / Sondow–Dumitrescu on the left, every real b, no condition on t.** ζ has no zero with
Re s > b iff σ ↦ |ξ(σ + it)| is strictly decreasing on (−∞, 1 − b) for every t. -/
theorem zeroFreeRight_iff_strictAntiOn_norm_xi_left (b : ℝ) :
    ZeroFreeRight b ↔
      ∀ t : ℝ, StrictAntiOn (fun σ : ℝ => ‖ξ ((σ : ℂ) + t * I)‖) (Set.Iio (1 - b)) := by
  rw [zeroFreeRight_iff_strictMonoOn_norm_xi b]
  refine forall_congr' fun t => ⟨fun h => ?_, fun h => ?_⟩
  · intro x hx y hy hxy
    simp only [Set.mem_Iio] at hx hy
    have := h (show 1 - y ∈ Set.Ioi b by simp; linarith) (show 1 - x ∈ Set.Ioi b by simp; linarith)
      (by linarith)
    simp only at this
    show ‖ξ ((y : ℂ) + t * I)‖ < ‖ξ ((x : ℂ) + t * I)‖
    rw [SondowDumitrescu.norm_xi_reflect x t, SondowDumitrescu.norm_xi_reflect y t]
    exact this
  · intro x hx y hy hxy
    simp only [Set.mem_Ioi] at hx hy
    have := h (show 1 - y ∈ Set.Iio (1 - b) by simp; linarith)
      (show 1 - x ∈ Set.Iio (1 - b) by simp; linarith) (by linarith)
    simp only at this
    rw [SondowDumitrescu.norm_xi_reflect (1 - y) t, SondowDumitrescu.norm_xi_reflect (1 - x) t] at this
    show ‖ξ ((x : ℂ) + t * I)‖ < ‖ξ ((y : ℂ) + t * I)‖
    simpa using this

/-- In the Θ language. -/
theorem zeroAbscissa_le_iff_strictAntiOn_norm_xi_left (b : ℝ) :
    zeroAbscissa ≤ b ↔
      ∀ t : ℝ, StrictAntiOn (fun σ : ℝ => ‖ξ ((σ : ℂ) + t * I)‖) (Set.Iio (1 - b)) :=
  (zeroFreeRight_iff_zeroAbscissa_le b).symm.trans (zeroFreeRight_iff_strictAntiOn_norm_xi_left b)

/-- The b = 1/2 slice: Sondow–Dumitrescu, Corollary 1 (the left half-line form). -/
theorem riemannHypothesis_iff_strictAntiOn_norm_xi_of_left :
    RiemannHypothesis ↔
      ∀ t : ℝ, StrictAntiOn (fun σ : ℝ => ‖ξ ((σ : ℂ) + t * I)‖) (Set.Iio (1 / 2)) := by
  have h := zeroFreeRight_iff_strictAntiOn_norm_xi_left (1 / 2)
  rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at h
  exact riemannHypothesis_iff_zeroFreeRight_half.trans h

example : @riemannHypothesis_iff_strictAntiOn_norm_xi_of_left =
    @SondowDumitrescu.riemannHypothesis_iff_strictAntiOn_norm_xi := rfl

/-! ### SBM Theorem 2 with R(s) = (s − 1)ζ(s) -/

lemma log_norm_zeta_mul_eq (a b : ℝ) :
    Real.log ‖riemannZeta ((a : ℂ) + b) * ((a : ℂ) + b - 1)‖ = Real.log ‖riemannZeta₁ ((a : ℂ) + b)‖ := by
  have h := log_R_center_b a b
  rw [show ((b + 2 * a / 2 : ℝ) : ℂ) = (a : ℂ) + b by push_cast; ring] at h
  exact h.symm

/-- **SBM Theorem 2 (Merlini) on the line Re s = b, with no condition on a + b.** For a > 0 and
1/2 ≤ b < 1, ζ has no zero with Re s > b iff
(a/π) ∫ log|ζ(b + it)| / (a² + t²) dt = log|R(a + b)| − log(a − b + 1), R(s) = (s − 1)ζ(s). -/
theorem zeroFreeRight_iff_sbm_zeta₁ {a b : ℝ} (ha : 0 < a) (hb : 1 / 2 ≤ b) (hb1 : b < 1) :
    ZeroFreeRight b ↔
      a / π * ∫ t : ℝ, Real.log ‖riemannZeta ((b : ℂ) + (t : ℂ) * I)‖ / (a ^ 2 + t ^ 2)
        = Real.log ‖riemannZeta₁ ((a : ℂ) + b)‖ - Real.log (a - b + 1) := by
  rw [sbm_eq_sbm_mul_sub_b ha hb hb1, ← log_norm_zeta_mul_eq]
  exact (zeroFreeRight_iff_sbm_mul ha hb hb1).trans ⟨fun h => by linarith, fun h => by linarith⟩

/-- Off the diagonal a + b = 1 the right side is the library's Theorem 2 right side. -/
theorem sbm_zeta₁_eq_sbm_of_ne {a b : ℝ} (ha : 0 < a) (hb : 1 / 2 ≤ b) (hb1 : b < 1) (hab : a + b ≠ 1) :
    Real.log ‖riemannZeta₁ ((a : ℂ) + b)‖ - Real.log (a - b + 1)
      = Real.log ‖riemannZeta ((a : ℂ) + b) * ((a : ℂ) + b - 1) / ((a : ℂ) - b + 1)‖ := by
  rw [← log_norm_zeta_mul_eq, SBMGen.log_rhs_div_b ha hb hb1 hab]

/-- On the diagonal a + b = 1 the right side is −log(2 − 2b), not Lean's log 0 = 0: the value the
library's Theorem 2 has to exclude. -/
theorem sbm_zeta₁_rhs_diag {b : ℝ} :
    Real.log ‖riemannZeta₁ (((1 - b : ℝ) : ℂ) + b)‖ - Real.log ((1 - b) - b + 1)
      = -Real.log (2 - 2 * b) := by
  rw [show ((1 - b : ℝ) : ℂ) + b = 1 by push_cast; ring, riemannZeta₁_one]
  rw [show (1 - b) - b + 1 = 2 - 2 * b by ring]
  simp

/-- The b = a = 1/2 slice is the Balazard–Saias–Yor criterion. -/
theorem riemannHypothesis_iff_bsy_of_sbm_zeta₁ :
    RiemannHypothesis ↔ ∫ t : ℝ, Real.log ‖riemannZeta (1 / 2 + (t : ℂ) * I)‖ / (1 / 4 + t ^ 2) = 0 := by
  have h := zeroFreeRight_iff_sbm_zeta₁ (a := 1 / 2) (b := 1 / 2) (by norm_num) le_rfl (by norm_num)
  have e1 : ((1 / 2 : ℝ) : ℂ) + ((1 / 2 : ℝ) : ℂ) = 1 := by push_cast; ring
  rw [e1, riemannZeta₁_one, show (1 / 2 : ℝ) - 1 / 2 + 1 = 1 by norm_num] at h
  simp only [norm_one, Real.log_one, sub_zero] at h
  have e2 : (fun t : ℝ => Real.log ‖riemannZeta (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * I)‖
      / ((1 / 2 : ℝ) ^ 2 + t ^ 2))
      = fun t : ℝ => Real.log ‖riemannZeta (1 / 2 + (t : ℂ) * I)‖ / (1 / 4 + t ^ 2) := by
    funext t; push_cast; norm_num
  rw [e2] at h
  rw [riemannHypothesis_iff_zeroFreeRight_half, h]
  have hπ : (1 / 2 : ℝ) / π ≠ 0 := div_ne_zero (by norm_num) Real.pi_ne_zero
  constructor
  · intro h0; exact (mul_eq_zero.mp h0).resolve_left hπ
  · intro h0; rw [h0, mul_zero]

example : @riemannHypothesis_iff_bsy_of_sbm_zeta₁ = @BSY.riemannHypothesis_iff_bsy := rfl

end LeanClassics.UnifyArtifacts
