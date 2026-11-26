/-
**An effective lower bound for L(1, χ) from a zero-free half-plane.**

If L(s, χ) (χ a nonprincipal Dirichlet character mod q) has no zero with Re s > b, where 0 ≤ b < 1, then for every
0 < η ≤ 1/4

    ‖L(1, χ)‖ ≥ (1/3) · exp(−Ain(η)^{1−θ} · (Dout(b) · log(24 q))^θ),      θ = thetaE b η ∈ (0, 1),

with every constant a named closed-form term (no ∃):

* `Ain η  = 2 log(3 (Zt(1+η) + 1)) / η`, `Zt σ = ∑' n, ‖LSeries.term 1 σ n‖` (= ζ(σ));
* `Dout b = 8/(1−b) + 2`;
* `thetaE b η = (log 1 − log(1−2η)) / (log(1 + (1−b)/4) − log(1−2η))`.

Since θ < 1, this is better than any power of q: `norm_LFunction_one_ge_rpow` gives, for every ε > 0,
‖L(1, χ)‖ ≥ Csieg b η ε · q^{−ε} with `Csieg` a named closed form (weighted AM–GM on the exponent). And θ → 0 as
η → 0 (for fixed b), so log(1/‖L(1, χ)‖) = O_θ((log q)^θ) for every θ > 0.

Proof (Titchmarsh §14.2 / Davenport ch. 14 pattern, as in `RHLindelof.log_bound_on_line` with ζ(2 + it + z) replaced
by L(2 + z, χ)): B(z) = L(2 + z, χ) has no zero on |z| ≤ 1 + 3(1−b)/4, so it has a holomorphic logarithm J with
J(0) = 0 (`LogOfAnalyticFunction`, zeta23/PNT+). Inner circle: on |z| < 1 − η, Re(2+z) > 1 + η and ‖B‖ ≤ Zt(1+η);
Borel–Carathéodory gives |J| ≤ Ain η on |z| = 1 − 2η. Outer circle: on |z| < 1 + (1−b)/2, Re(2+z) ≥ 1/2 and
‖B‖ ≤ 8q (zeta23's ‖L(s,χ)‖ ≤ q‖s‖/Re s); Borel–Carathéodory gives |J| ≤ Dout b · log(24q) on |z| = 1 + (1−b)/4.
Hadamard's three circles at z = −1 (so 2 + z = 1), and |L(2, χ)| ≥ 1/3.

Hypotheses: the zero-free half-plane for the ONE character χ (`LZeroFreeRight χ b`). Primitivity, reality and the
modulus size are not needed. Instances: `norm_LFunction_one_ge_of_liu` (b = bLiuD, from
`SiegelExplicit.LiuDirichletHalfPlane`) and `norm_LFunction_one_ge_of_oai` (b = 7/8).
-/
import LeanClassics.RHLindelof
import LeanClassics.SiegelExplicit
import Zeta23.ThmE.LGrowth

open Complex

set_option linter.unusedVariables false

noncomputable section

namespace LeanClassics.SiegelEffective

open LeanClassics.RHLindelof (bc_bound three_circles)
open LeanClassics.SiegelExplicit

/-- L(s, χ) has no zero with Re s > b. -/
def LZeroFreeRight {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (b : ℝ) : Prop :=
  ∀ s : ℂ, b < s.re → χ.LFunction s ≠ 0

/-- Zt σ = ∑ n^{−σ} (the Dirichlet series of ζ, as a sum of norms of L-series terms). -/
def Zt (σ : ℝ) : ℝ := ∑' n : ℕ, ‖LSeries.term (1 : ℕ → ℂ) (σ : ℂ) n‖

/-- The inner-circle constant. -/
def Ain (η : ℝ) : ℝ := 2 * Real.log (3 * (Zt (1 + η) + 1)) / η

/-- The outer-circle constant. -/
def Dout (b : ℝ) : ℝ := 8 / (1 - b) + 2

/-- The three-circles exponent for the radii 1 − 2η < 1 < 1 + (1−b)/4. -/
def thetaE (b η : ℝ) : ℝ :=
  (Real.log 1 - Real.log (1 - 2 * η)) / (Real.log (1 + (1 - b) / 4) - Real.log (1 - 2 * η))

lemma Zt_nonneg (σ : ℝ) : 0 ≤ Zt σ := tsum_nonneg fun _ => norm_nonneg _

/-- ‖L(s, χ)‖ ≤ Zt σ₀ for Re s ≥ σ₀ > 1. -/
lemma norm_LFunction_le_Zt {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {σ₀ : ℝ} (hσ₀ : 1 < σ₀)
    {s : ℂ} (hs : σ₀ ≤ s.re) : ‖χ.LFunction s‖ ≤ Zt σ₀ := by
  have hs1 : 1 < s.re := by linarith
  rw [DirichletCharacter.LFunction_eq_LSeries χ hs1]
  have hsum : Summable (fun n => ‖LSeries.term (1 : ℕ → ℂ) (σ₀ : ℂ) n‖) :=
    (LSeriesSummable_one_iff.mpr (by simpa using hσ₀)).norm
  have hle : ∀ n : ℕ, ‖LSeries.term (fun n : ℕ => χ n) s n‖ ≤
      ‖LSeries.term (1 : ℕ → ℂ) (σ₀ : ℂ) n‖ := fun n =>
    (LSeries.norm_term_le s (by simpa using χ.norm_le_one (n : ZMod q))).trans
      (LSeries.norm_term_le_of_re_le_re _ (by simpa using hs) n)
  have hsum' := hsum.of_nonneg_of_le (fun _ => norm_nonneg _) hle
  calc ‖LSeries (fun n : ℕ => χ n) s‖ = ‖∑' n, LSeries.term (fun n : ℕ => χ n) s n‖ := rfl
    _ ≤ ∑' n, ‖LSeries.term (fun n : ℕ => χ n) s n‖ := norm_tsum_le_tsum_norm hsum'
    _ ≤ Zt σ₀ := Summable.tsum_le_tsum hle hsum' hsum

lemma thetaE_pos {b η : ℝ} (hb0 : 0 ≤ b) (hb1 : b < 1) (hη0 : 0 < η) (hη : η ≤ 1 / 4) :
    0 < thetaE b η := by
  unfold thetaE
  have h1 : Real.log (1 - 2 * η) < Real.log 1 := Real.log_lt_log (by linarith) (by linarith)
  have h2 : Real.log 1 < Real.log (1 + (1 - b) / 4) := Real.log_lt_log (by norm_num) (by linarith)
  exact div_pos (by linarith) (by linarith)

lemma thetaE_lt_one {b η : ℝ} (hb0 : 0 ≤ b) (hb1 : b < 1) (hη0 : 0 < η) (hη : η ≤ 1 / 4) :
    thetaE b η < 1 := by
  unfold thetaE
  have h1 : Real.log (1 - 2 * η) < Real.log 1 := Real.log_lt_log (by linarith) (by linarith)
  have h2 : Real.log 1 < Real.log (1 + (1 - b) / 4) := Real.log_lt_log (by norm_num) (by linarith)
  rw [div_lt_one (by linarith)]; linarith

lemma Ain_pos {η : ℝ} (hη0 : 0 < η) : 0 < Ain η := by
  unfold Ain
  have : 1 < 3 * (Zt (1 + η) + 1) := by linarith [Zt_nonneg (1 + η)]
  exact div_pos (mul_pos two_pos (Real.log_pos this)) hη0

lemma Dout_pos {b : ℝ} (hb1 : b < 1) : 0 < Dout b := by
  unfold Dout
  have : 0 < 8 / (1 - b) := div_pos (by norm_num) (by linarith)
  linarith

/-- **Effective lower bound for ‖L(1, χ)‖ from a zero-free half-plane.** -/
theorem norm_LFunction_one_ge {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1)
    {b : ℝ} (hb0 : 0 ≤ b) (hb1 : b < 1) (H : LZeroFreeRight χ b)
    {η : ℝ} (hη0 : 0 < η) (hη : η ≤ 1 / 4) :
    (1 / 3 : ℝ) * Real.exp (-(Ain η ^ (1 - thetaE b η) *
      (Dout b * Real.log (24 * q)) ^ thetaE b η)) ≤ ‖χ.LFunction 1‖ := by
  set d : ℝ := 1 - b with hd
  have hd0 : 0 < d := by linarith
  have hd1 : d ≤ 1 := by linarith
  set B : ℂ → ℂ := fun z => χ.LFunction (2 + z) with hB
  set R : ℝ := 1 + 3 * d / 4 with hR
  have hre : ∀ z : ℂ, (2 + z).re = 2 + z.re := fun z => by simp
  have hzre : ∀ z : ℂ, -‖z‖ ≤ z.re := fun z => by
    linarith [neg_abs_le z.re, Complex.abs_re_le_norm z]
  have hBan : AnalyticOnNhd ℂ B (Metric.closedBall 0 R) := by
    intro z _
    exact (Zeta23.ThmE.LFunction_analyticOnNhd hχ (2 + z) (Set.mem_univ _)).comp
      (analyticAt_const.add analyticAt_id)
  have hBne : ∀ z ∈ Metric.closedBall (0 : ℂ) R, B z ≠ 0 := by
    intro z hz
    have hzR : ‖z‖ ≤ R := mem_closedBall_zero_iff.mp hz
    refine H (2 + z) ?_
    rw [hre]; linarith [hzre z]
  obtain ⟨J, hJan, hJ0, -, hJre⟩ :=
    LogOfAnalyticFunction (r := 1) one_pos (by linarith) hBan hBne
  have hJd : DifferentiableOn ℂ J (Metric.ball 0 R) := hJan.differentiableOn
  have hB0re : (2 : ℝ) ≤ (2 + (0 : ℂ)).re := by rw [hre]; simp
  have hB0lo : 1 / 3 ≤ ‖B 0‖ := Zeta23.ThmE.LFunction_lower_bound_two (χ := χ) hB0re
  have hReJ : ∀ z ∈ Metric.ball (0 : ℂ) R, ∀ U : ℝ, 0 < U → ‖B z‖ ≤ U →
      (J z).re ≤ Real.log (3 * U) := by
    intro z hz U hU hBz
    rw [← hJre z hz]
    have hBz0 : 0 < ‖B z‖ := norm_pos_iff.mpr (hBne z (Metric.ball_subset_closedBall hz))
    have hB00 : 0 < ‖B 0‖ := by linarith
    rw [← Real.log_div hBz0.ne' hB00.ne']
    apply Real.log_le_log (div_pos hBz0 hB00)
    rw [div_le_iff₀ hB00]
    nlinarith [mul_le_mul_of_nonneg_left hB0lo (by linarith : (0 : ℝ) ≤ 3 * U)]
  -- inner circle, radius 1 − 2η, Borel–Carathéodory on radius 1 − η (Re (2 + z) > 1 + η)
  set M₁ : ℝ := Real.log (3 * (Zt (1 + η) + 1)) with hM₁
  have hM₁pos : 0 < M₁ := Real.log_pos (by linarith [Zt_nonneg (1 + η)])
  have hmaps₁ : ∀ w ∈ Metric.ball (0 : ℂ) (1 - η), (J w).re ≤ M₁ := by
    intro w hw
    have hw' : ‖w‖ < 1 - η := mem_ball_zero_iff.mp hw
    refine hReJ w (Metric.ball_subset_ball (by linarith) hw) (Zt (1 + η) + 1)
      (by linarith [Zt_nonneg (1 + η)]) ?_
    exact (norm_LFunction_le_Zt χ (σ₀ := 1 + η) (s := 2 + w) (by linarith)
      (by rw [hre]; linarith [hzre w])).trans (le_add_of_nonneg_right zero_le_one)
  have hinner : ∀ z : ℂ, ‖z‖ ≤ 1 - 2 * η → ‖J z‖ ≤ Ain η := by
    intro z hz
    have := bc_bound (J := J) (R := 1 - η) (r := 1 - 2 * η) hM₁pos
      (hJd.mono (Metric.ball_subset_ball (by linarith))) hmaps₁ hJ0 (by linarith) (by linarith) hz
    refine this.trans ?_
    have e : 1 - η - (1 - 2 * η) = η := by ring
    rw [e, Ain, ← hM₁, div_le_div_iff_of_pos_right hη0]
    nlinarith
  -- outer circle, radius 1 + d/4, Borel–Carathéodory on radius 1 + d/2 (Re (2 + z) ≥ 1/2, ‖B‖ ≤ 8q)
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast NeZero.one_le
  set M₃ : ℝ := Real.log (24 * q) with hM₃
  have hM₃pos : 0 < M₃ := Real.log_pos (by linarith)
  have hmaps₃ : ∀ w ∈ Metric.ball (0 : ℂ) (1 + d / 2), (J w).re ≤ M₃ := by
    intro w hw
    have hw' : ‖w‖ < 1 + d / 2 := mem_ball_zero_iff.mp hw
    have h24 : 24 * (q : ℝ) = 3 * (8 * q) := by ring
    rw [hM₃, h24]
    refine hReJ w (Metric.ball_subset_ball (by linarith) hw) _ (by positivity) ?_
    have hσ : 1 / 2 ≤ (2 + w).re := by rw [hre]; linarith [hzre w]
    have hσpos : 0 < (2 + w).re := by linarith
    have hn : ‖2 + w‖ ≤ 4 := by
      calc ‖2 + w‖ ≤ ‖(2 : ℂ)‖ + ‖w‖ := norm_add_le _ _
        _ ≤ 4 := by rw [Complex.norm_two]; linarith
    have hL := Zeta23.ThmE.norm_LFunction_le_of_re_pos hχ hσpos
    refine hL.trans ?_
    rw [div_le_iff₀ hσpos]
    have hq0 : (0 : ℝ) ≤ q := by linarith
    nlinarith [mul_le_mul_of_nonneg_left hn hq0, mul_le_mul_of_nonneg_left hσ hq0]
  have houter : ∀ z : ℂ, ‖z‖ ≤ 1 + d / 4 → ‖J z‖ ≤ Dout b * M₃ := by
    intro z hz
    have := bc_bound (J := J) (R := 1 + d / 2) (r := 1 + d / 4) hM₃pos
      (hJd.mono (Metric.ball_subset_ball (by linarith))) hmaps₃ hJ0 (by linarith) (by linarith) hz
    refine this.trans (le_of_eq ?_)
    rw [Dout, ← hd]
    have hdne : d ≠ 0 := hd0.ne'
    field_simp
    rw [div_eq_iff (by intro h; apply hdne; linarith)]
    ring
  -- three circles at z = −1
  set z₂ : ℂ := -1 with hz₂
  have hr2 : ‖z₂‖ = 1 := by rw [hz₂, norm_neg, norm_one]
  have h3c := three_circles (J := J) (R := R) (r₁ := 1 - 2 * η) (r₂ := 1) (r₃ := 1 + d / 4)
    (a := Ain η) (b := Dout b * M₃) (by linarith) (by linarith) (by linarith)
    (by linarith) (by linarith) hJd (fun z hz => hinner z hz.le) (fun z hz => houter z hz.le) hr2
  have hth : (Real.log 1 - Real.log (1 - 2 * η)) / (Real.log (1 + d / 4) - Real.log (1 - 2 * η))
      = thetaE b η := by rw [thetaE, ← hd]
  rw [hth] at h3c
  have hz2b : z₂ ∈ Metric.ball (0 : ℂ) R := mem_ball_zero_iff.mpr (by rw [hr2]; linarith)
  have hBz2 : 0 < ‖B z₂‖ := norm_pos_iff.mpr (hBne z₂ (Metric.ball_subset_closedBall hz2b))
  have hBz2' : B z₂ = χ.LFunction 1 := by simp only [hB, hz₂]; norm_num
  have hlog' : -‖J z₂‖ - Real.log 3 ≤ Real.log ‖B z₂‖ := by
    have h1 := hJre z₂ hz2b
    have h2 : -‖J z₂‖ ≤ (J z₂).re := by
      linarith [Complex.abs_re_le_norm (J z₂), neg_abs_le (J z₂).re]
    have h3 : Real.log (1 / 3) ≤ Real.log ‖B 0‖ := Real.log_le_log (by norm_num) hB0lo
    have h4 : Real.log (1 / 3) = -Real.log 3 := by rw [one_div, Real.log_inv]
    linarith
  rw [← hBz2']
  calc (1 / 3 : ℝ) * Real.exp (-(Ain η ^ (1 - thetaE b η) * (Dout b * M₃) ^ thetaE b η))
      ≤ (1 / 3 : ℝ) * Real.exp (-‖J z₂‖) := by
        gcongr
    _ = Real.exp (-‖J z₂‖ - Real.log 3) := by
        rw [Real.exp_sub, Real.exp_log (by norm_num)]; ring
    _ ≤ Real.exp (Real.log ‖B z₂‖) := Real.exp_le_exp.mpr hlog'
    _ = ‖B z₂‖ := Real.exp_log hBz2

/-! ### Better than any power of q -/

/-- K in the weighted AM–GM step. -/
def Ksieg (b η ε : ℝ) : ℝ :=
  Ain η * (Dout b * thetaE b η / ε) ^ (thetaE b η / (1 - thetaE b η))

/-- **The effective Siegel constant**: C(ε) = (1/3) exp(−((1 − θ) K + ε log 24)). -/
def Csieg (b η ε : ℝ) : ℝ :=
  (1 / 3) * Real.exp (-((1 - thetaE b η) * Ksieg b η ε + ε * Real.log 24))

/-- Weighted AM–GM: A^{1−θ} (D x)^θ ≤ (1 − θ) K + ε x, K = A (Dθ/ε)^{θ/(1−θ)}. -/
lemma young_step {A D θ ε x : ℝ} (hA : 0 < A) (hD : 0 < D) (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (hε : 0 < ε) (hx : 0 ≤ x) :
    A ^ (1 - θ) * (D * x) ^ θ ≤ (1 - θ) * (A * (D * θ / ε) ^ (θ / (1 - θ))) + ε * x := by
  have h1θ : 0 < 1 - θ := by linarith
  have hY : 0 < D * θ / ε := by positivity
  have hK : (A * (D * θ / ε) ^ (θ / (1 - θ))) ^ (1 - θ) = A ^ (1 - θ) * (D * θ / ε) ^ θ := by
    rw [Real.mul_rpow hA.le (Real.rpow_nonneg hY.le _), ← Real.rpow_mul hY.le,
      div_mul_cancel₀ θ h1θ.ne']
  have hp : (D * θ / ε) ^ θ * (ε * x / θ) ^ θ = (D * x) ^ θ := by
    rw [← Real.mul_rpow hY.le (by positivity)]
    congr 1
    field_simp
  have hgm := Real.geom_mean_le_arith_mean2_weighted (w₁ := 1 - θ) (w₂ := θ)
    (p₁ := A * (D * θ / ε) ^ (θ / (1 - θ))) (p₂ := ε * x / θ) h1θ.le hθ0.le
    (mul_nonneg hA.le (Real.rpow_nonneg hY.le _)) (by positivity) (by ring)
  have he : θ * (ε * x / θ) = ε * x := by field_simp
  calc A ^ (1 - θ) * (D * x) ^ θ
      = (A * (D * θ / ε) ^ (θ / (1 - θ))) ^ (1 - θ) * (ε * x / θ) ^ θ := by
        rw [hK, mul_assoc, hp]
    _ ≤ (1 - θ) * (A * (D * θ / ε) ^ (θ / (1 - θ))) + θ * (ε * x / θ) := hgm
    _ = _ := by rw [he]

/-- **Effective Siegel bound from a zero-free half-plane**: for every ε > 0,
‖L(1, χ)‖ ≥ Csieg b η ε · q^{−ε}, Csieg a named closed form. -/
theorem norm_LFunction_one_ge_rpow {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1)
    {b : ℝ} (hb0 : 0 ≤ b) (hb1 : b < 1) (H : LZeroFreeRight χ b)
    {η : ℝ} (hη0 : 0 < η) (hη : η ≤ 1 / 4) {ε : ℝ} (hε : 0 < ε) :
    Csieg b η ε * (q : ℝ) ^ (-ε) ≤ ‖χ.LFunction 1‖ := by
  have h := norm_LFunction_one_ge hχ hb0 hb1 H hη0 hη
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast NeZero.one_le
  have hx : 0 ≤ Real.log (24 * q) := Real.log_nonneg (by linarith)
  have hy := young_step (Ain_pos hη0) (Dout_pos hb1) (thetaE_pos hb0 hb1 hη0 hη)
    (thetaE_lt_one hb0 hb1 hη0 hη) hε hx
  have hlog : Real.log (24 * q) = Real.log 24 + Real.log q :=
    Real.log_mul (by norm_num) (by positivity)
  refine le_trans ?_ h
  rw [Real.rpow_def_of_pos (by linarith), Csieg, mul_assoc, ← Real.exp_add]
  have hεl : ε * Real.log (24 * q) = ε * Real.log 24 + ε * Real.log q := by rw [hlog]; ring
  gcongr
  unfold Ksieg
  linarith

/-! ### Instances: Liu's half-plane and openai/math's 7/8 -/

theorem lZeroFreeRight_of_liu (H : LiuDirichletHalfPlane) {q : ℕ} [NeZero q]
    {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) : LZeroFreeRight χ bLiuD :=
  fun s hs => halfPlane_of_liu H q χ s hs (fun h => hχ h.1)

theorem lZeroFreeRight_of_oai (H : OAIDirichletSevenEighths) {q : ℕ} [NeZero q]
    {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) : LZeroFreeRight χ (7 / 8) :=
  fun s hs => halfPlane_of_oai H q χ s hs (fun h => hχ h.1)

lemma bLiuD_nonneg : 0 ≤ bLiuD := by norm_num [bLiuD]

/-- **Effective Siegel, Liu.** Every nonprincipal χ mod q: ‖L(1, χ)‖ ≥ (1/3) exp(−Ain(η)^{1−θ}
(Dout(bLiuD) log 24q)^θ), θ = thetaE bLiuD η, for every 0 < η ≤ 1/4. -/
theorem norm_LFunction_one_ge_of_liu (H : LiuDirichletHalfPlane) {q : ℕ} [NeZero q]
    {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) {η : ℝ} (hη0 : 0 < η) (hη : η ≤ 1 / 4) :
    (1 / 3 : ℝ) * Real.exp (-(Ain η ^ (1 - thetaE bLiuD η) *
      (Dout bLiuD * Real.log (24 * q)) ^ thetaE bLiuD η)) ≤ ‖χ.LFunction 1‖ :=
  norm_LFunction_one_ge hχ bLiuD_nonneg bLiuD_lt_one (lZeroFreeRight_of_liu H hχ) hη0 hη

/-- **Effective Siegel, Liu, q^{−ε} form**: ‖L(1, χ)‖ ≥ Csieg bLiuD (1/4) ε · q^{−ε}. -/
theorem norm_LFunction_one_ge_rpow_of_liu (H : LiuDirichletHalfPlane) {q : ℕ} [NeZero q]
    {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) {ε : ℝ} (hε : 0 < ε) :
    Csieg bLiuD (1 / 4) ε * (q : ℝ) ^ (-ε) ≤ ‖χ.LFunction 1‖ :=
  norm_LFunction_one_ge_rpow hχ bLiuD_nonneg bLiuD_lt_one (lZeroFreeRight_of_liu H hχ)
    (by norm_num) le_rfl hε

/-- **Effective Siegel, 7/8, q^{−ε} form**: ‖L(1, χ)‖ ≥ Csieg (7/8) (1/4) ε · q^{−ε}. -/
theorem norm_LFunction_one_ge_rpow_of_oai (H : OAIDirichletSevenEighths) {q : ℕ} [NeZero q]
    {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) {ε : ℝ} (hε : 0 < ε) :
    Csieg (7 / 8) (1 / 4) ε * (q : ℝ) ^ (-ε) ≤ ‖χ.LFunction 1‖ :=
  norm_LFunction_one_ge_rpow hχ (by norm_num) (by norm_num) (lZeroFreeRight_of_oai H hχ)
    (by norm_num) le_rfl hε

lemma Csieg_pos (b η ε : ℝ) : 0 < Csieg b η ε := by unfold Csieg; positivity

/-- Siegel's ∃-form (as `RhSiegel.siegel_lower` states it, ineffectively) follows, witness Csieg. Kept in ∃ form as the
planted shape for the statement-shape control. -/
theorem exists_siegel_constant_of_liu (H : LiuDirichletHalfPlane) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ ≠ 1 →
      C * (q : ℝ) ^ (-ε) ≤ ‖χ.LFunction 1‖ :=
  ⟨Csieg bLiuD (1 / 4) ε, Csieg_pos _ _ _, fun _ _ _ hχ => norm_LFunction_one_ge_rpow_of_liu H hχ hε⟩

end LeanClassics.SiegelEffective
