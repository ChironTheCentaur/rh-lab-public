import Robin1984.NicolasLandau.NicolasLandauRightmostRay
import NicolasRH.Statement

/-!
# Nicolas's oscillation, the positive sign: a zero off the line forces `D(x) ≤ −½ x^{−b}` infinitely often

This is input (A) of the `¬RH ⇒ ¬NicolasStatement` route in `problems/lean_classics/NICOLAS.md`.
With `Q(x) = ∏_{p ≤ x} (1 − 1/p)⁻¹` and the Mertens error
`D(x) = log Q(x) − γ − log log x − (θ(x) − x)/(x log x)` (`mertensError`, copied verbatim from
`LeanClassics.NicolasOmega.mertensError`, with `Gronwall.mertensProd` replaced by its copy `mertensProd`):

* `frequently_rpow_le_nicolasJ_of_zero`: if `ζ(ρ) = 0`, `Re ρ > 1/2`, and `1 − Re ρ < b ≤ 1/2`, then
  `J(x) ≥ x^{−b}` for arbitrarily large `x`, where `J` is Nicolas's `ψ`-error tail
  `J(x) = ∫_x^∞ (ψ(t) − t)(1/log t + 1/log² t) t^{−2} dt` (`Robin1984.nicolasJ`);
* `mertensError_eq`: `D(x) = −K(x) − S(x)`, `K` Nicolas's `θ`-error tail, `|S(x)| ≤ 4/x` (`x ≥ 2`);
* `primePowerTail_le`: `0 ≤ J(x) − K(x) ≤ 8 x^{−1/2}` (`x ≥ 3`);
* `frequently_mertensError_le_of_zero` (**input (A)**): under the same hypotheses with `b < 1/2`,
  `D(x) ≤ −½ x^{−b}` for arbitrarily large `x`;
* `exists_frequently_mertensError_le_of_not_riemannHypothesis`: `¬RH` gives such a `b ∈ (0, 1/2)`.

The proof is Landau's oscillation argument in the form kimihiro64/Robin1984 (acab1a3) formalized for the
opposite sign (`J(x) ≤ −x^{−b}` infinitely often, `exists_nicolasJ_omegaMinus_of_riemannZeta_zero_re_gt_half`).
Every analytic input about the Mellin transform of `J` (its continuation to `Re z < 1/2` off the
zeros, the blow-up of the continuation along the horizontal ray to the right of `1 − ρ`) is Robin1984's
and is imported unchanged. What is redone here is the part that depends on the sign: the positive
measure is built from `x^{−b} − J(x)` instead of `J(x) + x^{−b}`, so its Mellin transform continues
as `−(Mellin of J) + (Mellin of x^{−b})`, and every statement mentioning the positive tail is restated
and reproved for that function. The proofs follow Robin1984's (Apache-2.0) line by line.
-/

open Filter MeasureTheory ProbabilityTheory Set Real
open scoped ENNReal Topology

noncomputable section

namespace NicolasRH.OmegaPlus

open Robin1984

/-! ## The positive tail `x^{−b} − J(x)` and its measure -/

/-- `x^{−b} − J(x)`, nonnegative beyond some `X` when `J(x) ≥ x^{−b}` fails eventually. -/
def negTail (b x : ℝ) : ℝ := x ^ (-b) - nicolasJ x

def negDensity (b x : ℝ) : ENNReal := ENNReal.ofReal (x ^ (-1 : ℝ) * negTail b x)

def negMeasure (X b : ℝ) : Measure ℝ := (volume.restrict (Ioi X)).withDensity (negDensity b)

def negMellin (X b a : ℝ) : ℝ :=
  integral (volume.restrict (Ioi X)) (fun x : ℝ => x ^ (a - 1) * negTail b x)

def negMellinContinuation (X b a : ℝ) : ℝ :=
  -(nicolasJShiftedRealContinuation a - nicolasJRealMellinStartup X a) +
    nicolasLandauRpowMellinContinuation X b a

def negMellinContinuationFilled (X b a : ℝ) : ℝ :=
  -(nicolasJShiftedRealContinuationFilled a -
      Complex.re (nicolasJComplexMellinStartup X (a : ℂ))) +
    nicolasLandauRpowMellinContinuation X b a

def negComplexContinuationFilled (X b : ℝ) (z : ℂ) : ℂ :=
  -(nicolasJShiftedComplexContinuationFilled z - nicolasJComplexMellinStartup X z) +
    nicolasLandauRpowComplexContinuation X b z

def negComplexMellin (X b : ℝ) (z : ℂ) : ℂ :=
  integral (volume.restrict (Ioi X)) (fun x : ℝ => (x : ℂ) ^ (z - 1) * (negTail b x : ℂ))

lemma rpow_integrableOn {X b a : ℝ} (hX : 0 < X) (hab : a < b) :
    IntegrableOn (fun x : ℝ => x ^ (a - 1) * x ^ (-b)) (Ioi X) := by
  have hBase : IntegrableOn (fun x : ℝ => x ^ (a - b - 1)) (Ioi X) := by
    rw [integrableOn_Ioi_rpow_iff hX]
    linarith
  apply hBase.congr_fun
  · intro x hx
    have hxPos : 0 < x := hX.trans hx
    change x ^ (a - b - 1) = x ^ (a - 1) * x ^ (-b)
    rw [← Real.rpow_add hxPos]
    congr 1
    ring
  · exact measurableSet_Ioi

theorem negMellin_eq_continuation_of_neg {X b a : ℝ} (hX : 3 ≤ X) (hb : 0 < b) (ha : a < 0) :
    negMellin X b a = negMellinContinuation X b a := by
  have hJThree := nicolasJ_realMellin_integrableOn_Ioi_three ha
  have hJX : IntegrableOn (fun x : ℝ => x ^ (a - 1) * nicolasJ x) (Ioi X) :=
    hJThree.mono_set (Ioi_subset_Ioi hX)
  have hJStartup : IntegrableOn (fun x : ℝ => x ^ (a - 1) * nicolasJ x) (Ioc 3 X) :=
    hJThree.mono_set Ioc_subset_Ioi_self
  have hJSplit :
      integral (volume.restrict (Ioi (3 : ℝ))) (fun x : ℝ => x ^ (a - 1) * nicolasJ x) =
        nicolasJRealMellinStartup X a +
          integral (volume.restrict (Ioi X)) (fun x : ℝ => x ^ (a - 1) * nicolasJ x) := by
    unfold nicolasJRealMellinStartup
    rw [← Ioc_union_Ioi_eq_Ioi hX, setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi]
    · exact hJStartup
    · exact hJX
  have hXPos : 0 < X := lt_of_lt_of_le (by norm_num) hX
  have haB : a < b := lt_trans ha hb
  have hRpow := rpow_integrableOn (b := b) hXPos haB
  unfold negMellin negTail negMellinContinuation
  have hDecomp :
      (fun x : ℝ => x ^ (a - 1) * (x ^ (-b) - nicolasJ x)) =
        fun x : ℝ => x ^ (a - 1) * x ^ (-b) - x ^ (a - 1) * nicolasJ x := by
    funext x
    ring
  rw [hDecomp, integral_sub hRpow hJX, nicolasLandauRpowTailMellin_eq_continuation hXPos haB]
  rw [nicolasJ_realMellin_eq_shiftedRealContinuation ha] at hJSplit
  linarith

theorem negTail_integrableOn_of_neg {X b a : ℝ} (hX : 3 ≤ X) (hb : 0 < b) (ha : a < 0) :
    IntegrableOn (fun x : ℝ => x ^ (a - 1) * negTail b x) (Ioi X) := by
  have hJ : IntegrableOn (fun x : ℝ => x ^ (a - 1) * nicolasJ x) (Ioi X) :=
    nicolasJ_realMellin_integrableOn_Ioi_three ha |>.mono_set (Ioi_subset_Ioi hX)
  have hXPos : 0 < X := lt_of_lt_of_le (by norm_num) hX
  have hRpow := rpow_integrableOn (b := b) hXPos (lt_trans ha hb)
  apply (hRpow.sub hJ).congr_fun
  · intro x hx
    unfold negTail
    change x ^ (a - 1) * x ^ (-b) - x ^ (a - 1) * nicolasJ x = x ^ (a - 1) * (x ^ (-b) - nicolasJ x)
    ring
  · exact measurableSet_Ioi

theorem negDensity_aemeasurable {X b : ℝ} (hX : 3 ≤ X) :
    AEMeasurable (negDensity b) (volume.restrict (Ioi X)) := by
  have hJ := nicolasJ_aemeasurable_restrict_Ioi hX
  have hInv : AEMeasurable (fun x : ℝ => x ^ (-1 : ℝ)) (volume.restrict (Ioi X)) :=
    measurable_id.aemeasurable.pow aemeasurable_const
  have hPower : AEMeasurable (fun x : ℝ => x ^ (-b)) (volume.restrict (Ioi X)) :=
    measurable_id.aemeasurable.pow aemeasurable_const
  exact (hInv.mul (hPower.sub hJ)).ennreal_ofReal

theorem ae_log_nonneg_negMeasure {X b : ℝ} (hX : 3 ≤ X) :
    ∀ᵐ x ∂(negMeasure X b), 0 ≤ Real.log x := by
  have hBase : ∀ᵐ x ∂(volume.restrict (Ioi X)), 0 ≤ Real.log x := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    exact Real.log_nonneg (le_trans (by norm_num) (hX.trans hx.le))
  exact (withDensity_absolutelyContinuous (volume.restrict (Ioi X)) (negDensity b)).ae_le hBase

theorem mgf_log_negMeasure_eq_mellin {X b a : ℝ} (hX : 3 ≤ X)
    (hPos : ∀ x : ℝ, X < x → 0 ≤ negTail b x) :
    mgf (fun x : ℝ => Real.log x) (negMeasure X b) a = negMellin X b a := by
  have hDensity := negDensity_aemeasurable (X := X) (b := b) hX
  let measurableDensity : ℝ → ENNReal := hDensity.mk (negDensity b)
  have hDensityEq : ∀ᵐ x ∂(volume.restrict (Ioi X)), negDensity b x = measurableDensity x :=
    hDensity.ae_eq_mk
  have hDensityTop : ∀ᵐ x ∂(volume.restrict (Ioi X)), measurableDensity x < ⊤ := by
    filter_upwards [hDensityEq] with x hx
    rw [← hx]
    exact ENNReal.ofReal_lt_top
  have hMeasureEq :
      (volume.restrict (Ioi X)).withDensity (negDensity b) =
        (volume.restrict (Ioi X)).withDensity measurableDensity :=
    withDensity_congr_ae hDensityEq
  unfold mgf negMeasure
  rw [hMeasureEq, integral_withDensity_eq_integral_toReal_smul hDensity.measurable_mk hDensityTop]
  unfold negMellin
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi, hDensityEq] with x hx hdx
  have hxPos : 0 < x := lt_of_lt_of_le (by norm_num) (hX.trans hx.le)
  have hWeighted : 0 ≤ x ^ (-1 : ℝ) * negTail b x :=
    mul_nonneg (Real.rpow_nonneg hxPos.le _) (hPos x hx)
  change (measurableDensity x).toReal * Real.exp (a * Real.log x) = x ^ (a - 1) * negTail b x
  rw [← hdx]
  unfold negDensity
  rw [ENNReal.toReal_ofReal hWeighted, Real.rpow_def_of_pos hxPos, Real.rpow_def_of_pos hxPos]
  calc
    Real.exp (Real.log x * -1) * negTail b x * Real.exp (a * Real.log x) =
        (Real.exp (Real.log x * -1) * Real.exp (a * Real.log x)) * negTail b x := by ring
    _ = Real.exp (Real.log x * -1 + a * Real.log x) * negTail b x := by rw [Real.exp_add]
    _ = Real.exp (Real.log x * (a - 1)) * negTail b x := by
      congr 2
      ring

theorem mem_integrableExpSet_log_neg_iff {X b a : ℝ} (hX : 3 ≤ X)
    (hPos : ∀ x : ℝ, X < x → 0 ≤ negTail b x) :
    a ∈ integrableExpSet (fun x : ℝ => Real.log x) (negMeasure X b) ↔
      IntegrableOn (fun x : ℝ => x ^ (a - 1) * negTail b x) (Ioi X) := by
  have hDensity := negDensity_aemeasurable (X := X) (b := b) hX
  let measurableDensity : ℝ → ENNReal := hDensity.mk (negDensity b)
  have hDensityEq : ∀ᵐ x ∂(volume.restrict (Ioi X)), negDensity b x = measurableDensity x :=
    hDensity.ae_eq_mk
  have hDensityTop : ∀ᵐ x ∂(volume.restrict (Ioi X)), measurableDensity x < ⊤ := by
    filter_upwards [hDensityEq] with x hx
    rw [← hx]
    exact ENNReal.ofReal_lt_top
  have hMeasureEq :
      (volume.restrict (Ioi X)).withDensity (negDensity b) =
        (volume.restrict (Ioi X)).withDensity measurableDensity :=
    withDensity_congr_ae hDensityEq
  change Integrable (fun x : ℝ => Real.exp (a * Real.log x)) (negMeasure X b) ↔
    Integrable (fun x : ℝ => x ^ (a - 1) * negTail b x) (volume.restrict (Ioi X))
  unfold negMeasure
  rw [hMeasureEq, integrable_withDensity_iff hDensity.measurable_mk hDensityTop]
  apply integrable_congr
  filter_upwards [ae_restrict_mem measurableSet_Ioi, hDensityEq] with x hx hdx
  have hxPos : 0 < x := lt_of_lt_of_le (by norm_num) (hX.trans hx.le)
  have hWeighted : 0 ≤ x ^ (-1 : ℝ) * negTail b x :=
    mul_nonneg (Real.rpow_nonneg hxPos.le _) (hPos x hx)
  change Real.exp (a * Real.log x) * (measurableDensity x).toReal = x ^ (a - 1) * negTail b x
  rw [← hdx]
  unfold negDensity
  rw [ENNReal.toReal_ofReal hWeighted, Real.rpow_def_of_pos hxPos, Real.rpow_def_of_pos hxPos]
  calc
    Real.exp (a * Real.log x) * (Real.exp (Real.log x * -1) * negTail b x) =
        (Real.exp (a * Real.log x) * Real.exp (Real.log x * -1)) * negTail b x := by ring
    _ = Real.exp (a * Real.log x + Real.log x * -1) * negTail b x := by rw [Real.exp_add]
    _ = Real.exp (Real.log x * (a - 1)) * negTail b x := by
      congr 2
      ring

theorem interior_integrableExpSet_log_neg_of_below {X b sigma : ℝ} (hX : 3 ≤ X)
    (hPos : ∀ x : ℝ, X < x → 0 ≤ negTail b x)
    (hBelow : ∀ a : ℝ, a < sigma → IntegrableOn (fun x : ℝ => x ^ (a - 1) * negTail b x) (Ioi X)) :
    ∀ a : ℝ, a < sigma →
      a ∈ interior (integrableExpSet (fun x : ℝ => Real.log x) (negMeasure X b)) := by
  intro a ha
  rw [mem_interior_iff_mem_nhds]
  let eps : ℝ := (sigma - a) / 2
  have hEps : 0 < eps := by
    dsimp [eps]
    linarith
  apply mem_of_superset (Metric.ball_mem_nhds a hEps)
  intro y hy
  rw [Metric.mem_ball, Real.dist_eq] at hy
  have hySigma : y < sigma := by
    have hAbs := (abs_lt.mp hy).2
    dsimp [eps] at hAbs
    linarith
  exact (mem_integrableExpSet_log_neg_iff hX hPos).2 (hBelow y hySigma)

/-! ## Real continuation along `(−∞, b)` and Landau's principle -/

theorem negMellinContinuationFilled_analyticAt_zero {X b : ℝ} (hX : 3 ≤ X) (hb : 0 < b) :
    AnalyticAt ℝ (negMellinContinuationFilled X b) 0 := by
  have hStartup : AnalyticAt ℝ
      (fun a : ℝ => Complex.re (nicolasJComplexMellinStartup X (a : ℂ))) 0 :=
    realAnalyticAt_re_comp_of_complexAnalyticAt (nicolasJComplexMellinStartup_analyticAt hX 0)
  have hRpow := nicolasLandauRpowMellinContinuation_analyticAt
    (X := X) (b := b) (sigma := (0 : ℝ)) (lt_of_lt_of_le (by norm_num) hX) hb
  unfold negMellinContinuationFilled
  exact (nicolasJShiftedRealContinuationFilled_analyticAt_zero.sub hStartup).neg.add hRpow

theorem negMellinContinuationFilled_eq_raw_of_neg {X b a : ℝ} (hX : 3 ≤ X) (ha : a < 0) :
    negMellinContinuationFilled X b a = negMellinContinuation X b a := by
  unfold negMellinContinuationFilled negMellinContinuation
  rw [nicolasJShiftedRealContinuationFilled_eq_raw ha,
    re_nicolasJComplexMellinStartup_eq_real_of_neg hX ha]

theorem negMellinContinuationFilled_analyticAt_pos {X b sigma : ℝ} (hX : 3 ≤ X)
    (hSigmaPos : 0 < sigma) (hSigmaHalf : sigma < 1 / 2) (hSigmaB : sigma < b) :
    AnalyticAt ℝ (negMellinContinuationFilled X b) sigma := by
  have hShift : AnalyticAt ℝ nicolasJShiftedRealContinuationFilled sigma :=
    nicolasJShiftedRealContinuationFilled_analyticAt_pos hSigmaPos hSigmaHalf
  have hStartup : AnalyticAt ℝ
      (fun a : ℝ => Complex.re (nicolasJComplexMellinStartup X (a : ℂ))) sigma :=
    realAnalyticAt_re_comp_of_complexAnalyticAt
      (nicolasJComplexMellinStartup_analyticAt hX (sigma : ℂ))
  have hRpow : AnalyticAt ℝ (nicolasLandauRpowMellinContinuation X b) sigma :=
    nicolasLandauRpowMellinContinuation_analyticAt (lt_of_lt_of_le (by norm_num) hX) hSigmaB
  unfold negMellinContinuationFilled
  exact (hShift.sub hStartup).neg.add hRpow

theorem negMellinContinuationFilled_analyticAt_neg {X b sigma : ℝ} (hX : 3 ≤ X) (hb : 0 < b)
    (hPos : ∀ x : ℝ, X < x → 0 ≤ negTail b x) (hSigma : sigma < 0) :
    AnalyticAt ℝ (negMellinContinuationFilled X b) sigma := by
  have hBelow : ∀ a : ℝ, a < 0 →
      IntegrableOn (fun x : ℝ => x ^ (a - 1) * negTail b x) (Ioi X) := fun a ha =>
    negTail_integrableOn_of_neg hX hb ha
  have hInterior : sigma ∈ interior
      (integrableExpSet (fun x : ℝ => Real.log x) (negMeasure X b)) :=
    interior_integrableExpSet_log_neg_of_below hX hPos hBelow sigma hSigma
  have hMgf : AnalyticAt ℝ (mgf (fun x : ℝ => Real.log x) (negMeasure X b)) sigma :=
    analyticAt_mgf hInterior
  have hEq : Filter.EventuallyEq (𝓝 sigma)
      (mgf (fun x : ℝ => Real.log x) (negMeasure X b)) (negMellinContinuationFilled X b) := by
    filter_upwards [Iio_mem_nhds hSigma] with a ha
    rw [mgf_log_negMeasure_eq_mellin hX hPos, negMellin_eq_continuation_of_neg hX hb ha,
      negMellinContinuationFilled_eq_raw_of_neg hX ha]
  exact (analyticAt_congr hEq).mp hMgf

theorem negMellinContinuationFilled_analyticAt_lt {X b sigma : ℝ} (hX : 3 ≤ X) (hb : 0 < b)
    (hbHalf : b ≤ 1 / 2) (hPos : ∀ x : ℝ, X < x → 0 ≤ negTail b x) (hSigma : sigma < b) :
    AnalyticAt ℝ (negMellinContinuationFilled X b) sigma := by
  rcases lt_trichotomy sigma 0 with hSigmaNeg | hSigmaZero | hSigmaPos
  · exact negMellinContinuationFilled_analyticAt_neg hX hb hPos hSigmaNeg
  · subst sigma
    exact negMellinContinuationFilled_analyticAt_zero hX hb
  · exact negMellinContinuationFilled_analyticAt_pos hX hSigmaPos
      (lt_of_lt_of_le hSigma hbHalf) hSigma

/-- Landau's principle for the measure with density `x^{−1}(x^{−b} − J(x))`: its moment generating
function in `log x` converges on the whole half-line `a < b`. -/
theorem Iio_subset_interior_integrableExpSet_neg {X b : ℝ} (hX : 3 ≤ X) (hb : 0 < b)
    (hbHalf : b ≤ 1 / 2) (hPos : ∀ x : ℝ, X < x → 0 ≤ negTail b x) :
    Iio b ⊆ interior (integrableExpSet (fun x : ℝ => Real.log x) (negMeasure X b)) := by
  have hBelow : ∀ a : ℝ, a < 0 →
      IntegrableOn (fun x : ℝ => x ^ (a - 1) * negTail b x) (Ioi X) := fun a ha =>
    negTail_integrableOn_of_neg hX hb ha
  have hNeg : ∀ a : ℝ, a < 0 →
      a ∈ interior (integrableExpSet (fun x : ℝ => Real.log x) (negMeasure X b)) :=
    interior_integrableExpSet_log_neg_of_below hX hPos hBelow
  have hAnalytic : ∀ sigma : ℝ, sigma < b →
      AnalyticAt ℝ (negMellinContinuationFilled X b) sigma := fun sigma hSigma =>
    negMellinContinuationFilled_analyticAt_lt hX hb hbHalf hPos hSigma
  have hEqNeg : ∀ a : ℝ, a < 0 →
      mgf (fun x : ℝ => Real.log x) (negMeasure X b) a = negMellinContinuationFilled X b a := by
    intro a ha
    rw [mgf_log_negMeasure_eq_mellin hX hPos, negMellin_eq_continuation_of_neg hX hb ha,
      negMellinContinuationFilled_eq_raw_of_neg hX ha]
  exact Iio_subset_interior_integrableExpSet_of_analyticContinuation
    (ae_log_nonneg_negMeasure hX) hNeg hAnalytic hEqNeg

theorem complexMGF_analyticAt_of_positive {X b : ℝ} (hX : 3 ≤ X) (hb : 0 < b)
    (hbHalf : b ≤ 1 / 2) (hPos : ∀ x : ℝ, X < x → 0 ≤ negTail b x) {z : ℂ} (hz : z.re < b) :
    AnalyticAt ℂ (complexMGF (fun x : ℝ => Real.log x) (negMeasure X b)) z := by
  apply analyticAt_complexMGF
  exact Iio_subset_interior_integrableExpSet_neg hX hb hbHalf hPos hz

/-! ## The complex transform and the rightmost-zero ray -/

theorem complexMGF_log_negMeasure_eq_complexMellin {X b : ℝ} (hX : 3 ≤ X)
    (hPos : ∀ x : ℝ, X < x → 0 ≤ negTail b x) {z : ℂ} :
    complexMGF (fun x : ℝ => Real.log x) (negMeasure X b) z = negComplexMellin X b z := by
  have hDensity := negDensity_aemeasurable (X := X) (b := b) hX
  let measurableDensity : ℝ → ENNReal := hDensity.mk (negDensity b)
  have hDensityEq : ∀ᵐ x ∂(volume.restrict (Ioi X)), negDensity b x = measurableDensity x :=
    hDensity.ae_eq_mk
  have hDensityTop : ∀ᵐ x ∂(volume.restrict (Ioi X)), measurableDensity x < ⊤ := by
    filter_upwards [hDensityEq] with x hx
    rw [← hx]
    exact ENNReal.ofReal_lt_top
  have hMeasureEq :
      (volume.restrict (Ioi X)).withDensity (negDensity b) =
        (volume.restrict (Ioi X)).withDensity measurableDensity :=
    withDensity_congr_ae hDensityEq
  unfold complexMGF negMeasure
  rw [hMeasureEq, integral_withDensity_eq_integral_toReal_smul hDensity.measurable_mk hDensityTop]
  unfold negComplexMellin
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi, hDensityEq] with x hx hdx
  have hxPos : 0 < x := lt_of_lt_of_le (by norm_num) (hX.trans hx.le)
  have hxNe : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hxPos.ne'
  have hWeighted : 0 ≤ x ^ (-1 : ℝ) * negTail b x :=
    mul_nonneg (Real.rpow_nonneg hxPos.le _) (hPos x hx)
  have hExp : Complex.exp (z * (Real.log x : ℂ)) = (x : ℂ) ^ z := by
    rw [Complex.cpow_def_of_ne_zero hxNe, ← Complex.ofReal_log hxPos.le]
    congr 1
    ring
  change SMul.smul (measurableDensity x).toReal (Complex.exp (z * (Real.log x : ℂ))) =
    (x : ℂ) ^ (z - 1) * (negTail b x : ℂ)
  rw [← hdx]
  unfold negDensity
  rw [ENNReal.toReal_ofReal hWeighted]
  change ((x ^ (-1 : ℝ) * negTail b x : ℝ) : ℂ) * Complex.exp (z * (Real.log x : ℂ)) =
    (x : ℂ) ^ (z - 1) * (negTail b x : ℂ)
  rw [hExp]
  push_cast
  calc
    ((x ^ (-1 : ℝ) : ℝ) : ℂ) * (negTail b x : ℂ) * (x : ℂ) ^ z =
        (((x ^ (-1 : ℝ) : ℝ) : ℂ) * (x : ℂ) ^ z) * (negTail b x : ℂ) := by ring
    _ = ((x : ℂ) ^ ((-1 : ℝ) : ℂ) * (x : ℂ) ^ z) * (negTail b x : ℂ) := by
      rw [Complex.ofReal_cpow hxPos.le]
    _ = (x : ℂ) ^ (((-1 : ℝ) : ℂ) + z) * (negTail b x : ℂ) := by
      rw [Complex.cpow_add _ _ hxNe]
    _ = (x : ℂ) ^ (z - 1) * (negTail b x : ℂ) := by
      congr 2
      norm_num [sub_eq_add_neg, add_comm]

theorem negComplexMellin_eq_continuation_of_re_neg {X b : ℝ} (hX : 3 ≤ X) (hb : 0 < b)
    {z : ℂ} (hz : z.re < 0) :
    negComplexMellin X b z = negComplexContinuationFilled X b z := by
  have hJThree := nicolasJ_complexMellin_integrableOn_Ioi_three hz
  have hJX : IntegrableOn (fun x : ℝ => (x : ℂ) ^ (z - 1) * (nicolasJ x : ℂ)) (Ioi X) :=
    hJThree.mono_set (Ioi_subset_Ioi hX)
  have hXPos : 0 < X := lt_of_lt_of_le (by norm_num) hX
  have hzB : z.re < b := lt_trans hz hb
  have hRpow := nicolasLandauRpowComplexTailMellin_integrableOn hXPos hzB
  have hDecomp : (fun x : ℝ => (x : ℂ) ^ (z - 1) * (negTail b x : ℂ)) =
      fun x : ℝ => (x : ℂ) ^ (z - 1) * ((x ^ (-b) : ℝ) : ℂ) -
        (x : ℂ) ^ (z - 1) * (nicolasJ x : ℂ) := by
    funext x
    unfold negTail
    push_cast
    ring
  unfold negComplexMellin negComplexContinuationFilled
  rw [hDecomp, integral_sub hRpow hJX, nicolasLandauRpowComplexTailMellin_eq_continuation hXPos hzB]
  have hSplit := nicolasJMellin_eq_startup_add_tail_of_re_neg hX hz
  rw [← nicolasJShiftedComplexContinuationFilled_eq_mellin_of_re_neg hz] at hSplit
  rw [hSplit]
  ring

theorem complexMGF_eq_continuationFilled_of_re_neg {X b : ℝ} (hX : 3 ≤ X) (hb : 0 < b)
    (hPos : ∀ x : ℝ, X < x → 0 ≤ negTail b x) {z : ℂ} (hz : z.re < 0) :
    complexMGF (fun x : ℝ => Real.log x) (negMeasure X b) z =
      negComplexContinuationFilled X b z := by
  rw [complexMGF_log_negMeasure_eq_complexMellin hX hPos]
  exact negComplexMellin_eq_continuation_of_re_neg hX hb hz

theorem negComplexContinuationFilled_analyticAt_rightmostRay {X b : ℝ} (hX : 3 ≤ X) {rho : ℂ}
    (hZero : riemannZeta rho = 0) (hHalf : (1 / 2 : ℝ) < rho.re) (hOne : rho.re < 1)
    (hRay : ∀ v : ℝ, 0 < v → riemannZeta (rho + (v : ℂ)) ≠ 0) {eps : ℝ} (hEps : 0 < eps) :
    AnalyticAt ℂ (negComplexContinuationFilled X b) (nicolasRightmostRayPoint rho eps) := by
  have hJ := nicolasJShiftedComplexContinuationFilled_analyticAt_rightmostRay
    hZero hHalf hOne hRay hEps
  have hStartup := nicolasJComplexMellinStartup_analyticAt hX (nicolasRightmostRayPoint rho eps)
  have hIm : rho.im ≠ 0 :=
    riemannZeta_zero_im_ne_zero_of_re_mem_Ioo hZero (lt_trans (by norm_num) hHalf) hOne
  have hPointIm : (nicolasRightmostRayPoint rho eps).im = -rho.im := by
    unfold nicolasRightmostRayPoint
    simp
  have hPointNeB : nicolasRightmostRayPoint rho eps ≠ (b : ℂ) := by
    intro hEq
    have hEqIm := congrArg Complex.im hEq
    rw [hPointIm, Complex.ofReal_im] at hEqIm
    exact hIm (neg_eq_zero.mp hEqIm)
  have hRpow := nicolasLandauRpowComplexContinuation_analyticAt
    (lt_of_lt_of_le (by norm_num) hX) hPointNeB
  unfold negComplexContinuationFilled
  exact (hJ.sub hStartup).neg.add hRpow

theorem complexMGF_rightmostRay_analyticAt_real {X b : ℝ} (hX : 3 ≤ X) (hb : 0 < b)
    (hbHalf : b ≤ 1 / 2) (hPos : ∀ x : ℝ, X < x → 0 ≤ negTail b x) {rho : ℂ}
    (hLower : 1 - rho.re < b) {eps : ℝ} (hEps : 0 ≤ eps) :
    AnalyticAt ℝ (fun e : ℝ =>
      complexMGF (fun x : ℝ => Real.log x) (negMeasure X b) (nicolasRightmostRayPoint rho e)) eps := by
  have hOuterComplex : AnalyticAt ℂ
      (complexMGF (fun x : ℝ => Real.log x) (negMeasure X b)) (nicolasRightmostRayPoint rho eps) := by
    apply complexMGF_analyticAt_of_positive hX hb hbHalf hPos
    unfold nicolasRightmostRayPoint
    simp only [Complex.sub_re, Complex.one_re, Complex.ofReal_re]
    linarith [hLower]
  have hOuterReal : AnalyticAt ℝ
      (complexMGF (fun x : ℝ => Real.log x) (negMeasure X b))
      (nicolasRightmostRayPoint rho eps) := hOuterComplex.restrictScalars
  have hInner : AnalyticAt ℝ (nicolasRightmostRayPoint rho) eps := by
    unfold nicolasRightmostRayPoint
    exact analyticAt_const.sub (Complex.ofRealCLM.analyticAt eps)
  exact hOuterReal.comp_of_eq hInner rfl

theorem negComplexContinuationFilled_rightmostRay_analyticAt_real {X b : ℝ} (hX : 3 ≤ X)
    {rho : ℂ} (hZero : riemannZeta rho = 0) (hHalf : (1 / 2 : ℝ) < rho.re) (hOne : rho.re < 1)
    (hRay : ∀ v : ℝ, 0 < v → riemannZeta (rho + (v : ℂ)) ≠ 0) {eps : ℝ} (hEps : 0 < eps) :
    AnalyticAt ℝ (fun e : ℝ => negComplexContinuationFilled X b (nicolasRightmostRayPoint rho e))
      eps := by
  have hOuterReal : AnalyticAt ℝ (negComplexContinuationFilled X b)
      (nicolasRightmostRayPoint rho eps) :=
    (negComplexContinuationFilled_analyticAt_rightmostRay (b := b) hX hZero hHalf hOne hRay
      hEps).restrictScalars
  have hInner : AnalyticAt ℝ (nicolasRightmostRayPoint rho) eps := by
    unfold nicolasRightmostRayPoint
    exact analyticAt_const.sub (Complex.ofRealCLM.analyticAt eps)
  exact hOuterReal.comp_of_eq hInner rfl

theorem complexMGF_eq_continuationFilled_rightmostRay {X b : ℝ} (hX : 3 ≤ X) (hb : 0 < b)
    (hbHalf : b ≤ 1 / 2) (hPos : ∀ x : ℝ, X < x → 0 ≤ negTail b x) {rho : ℂ}
    (hZero : riemannZeta rho = 0) (hHalf : (1 / 2 : ℝ) < rho.re) (hOne : rho.re < 1)
    (hLower : 1 - rho.re < b) (hRay : ∀ v : ℝ, 0 < v → riemannZeta (rho + (v : ℂ)) ≠ 0)
    {eps : ℝ} (hEps : 0 < eps) :
    complexMGF (fun x : ℝ => Real.log x) (negMeasure X b) (nicolasRightmostRayPoint rho eps) =
      negComplexContinuationFilled X b (nicolasRightmostRayPoint rho eps) := by
  let F : ℝ → ℂ := fun e : ℝ =>
    complexMGF (fun x : ℝ => Real.log x) (negMeasure X b) (nicolasRightmostRayPoint rho e)
  let G : ℝ → ℂ := fun e : ℝ => negComplexContinuationFilled X b (nicolasRightmostRayPoint rho e)
  have hF : AnalyticOnNhd ℝ F (Ioi (0 : ℝ)) := fun e he =>
    complexMGF_rightmostRay_analyticAt_real hX hb hbHalf hPos hLower (mem_Ioi.mp he).le
  have hG : AnalyticOnNhd ℝ G (Ioi (0 : ℝ)) := fun e he =>
    negComplexContinuationFilled_rightmostRay_analyticAt_real hX hZero hHalf hOne hRay
      (mem_Ioi.mp he)
  have hEqNhd : Filter.EventuallyEq (𝓝 (2 : ℝ)) F G := by
    filter_upwards [Ioi_mem_nhds (by norm_num : (1 : ℝ) < 2)] with e he
    dsimp [F, G]
    apply complexMGF_eq_continuationFilled_of_re_neg hX hb hPos
    unfold nicolasRightmostRayPoint
    simp only [Complex.sub_re, Complex.one_re, Complex.ofReal_re]
    linarith [mem_Ioi.mp he]
  have hEqOn : EqOn F G (Ioi (0 : ℝ)) :=
    hF.eqOn_of_preconnected_of_eventuallyEq hG (convex_Ioi (0 : ℝ)).isPreconnected
      (by norm_num) hEqNhd
  exact hEqOn hEps

/-- The continuation `−(Mellin of J) + (startup) + (Mellin of x^{−b})` blows up along the ray to the
right of `1 − ρ`, exactly as Robin1984's `J + x^{−b}` continuation does: the sign of the `J` part does
not matter for the norm. -/
theorem negComplexContinuationFilled_rightmostRay_norm_tendsto_atTop {X b : ℝ} (hX : 3 ≤ X)
    {rho : ℂ} (hZero : riemannZeta rho = 0) (hHalf : (1 / 2 : ℝ) < rho.re) (hOneRe : rho.re < 1)
    (hRay : ∀ v : ℝ, 0 < v → riemannZeta (rho + (v : ℂ)) ≠ 0) :
    Tendsto (fun eps : ℝ =>
        ‖negComplexContinuationFilled X b (nicolasRightmostRayPoint rho eps)‖)
      (𝓝[>] 0) atTop := by
  let l : Filter ℝ := 𝓝[>] 0
  let J : ℝ → ℂ := fun eps => nicolasJShiftedComplexContinuationFilled (nicolasRightmostRayPoint rho eps)
  let D : ℝ → ℂ := fun eps =>
    nicolasJComplexMellinStartup X (nicolasRightmostRayPoint rho eps) +
      nicolasLandauRpowComplexContinuation X b (nicolasRightmostRayPoint rho eps)
  let P : ℝ → ℂ := fun eps => negComplexContinuationFilled X b (nicolasRightmostRayPoint rho eps)
  have hJ : Tendsto (fun eps : ℝ => ‖J eps‖) l atTop := by
    simpa [l, J] using
      nicolasJShiftedComplexContinuationFilled_rightmostRay_norm_tendsto_atTop
        hZero hHalf hOneRe hRay
  have hIm : rho.im ≠ 0 :=
    riemannZeta_zero_im_ne_zero_of_re_mem_Ioo hZero (lt_trans (by norm_num) hHalf) hOneRe
  have hPointNeB : nicolasRightmostRayPoint rho 0 ≠ (b : ℂ) := by
    intro hEq
    have hEqIm := congrArg Complex.im hEq
    unfold nicolasRightmostRayPoint at hEqIm
    simp only [Complex.sub_im, Complex.one_im, Complex.ofReal_im] at hEqIm
    apply hIm
    linarith
  have hCorrectionAnalytic : AnalyticAt ℂ (fun z : ℂ =>
      nicolasJComplexMellinStartup X z + nicolasLandauRpowComplexContinuation X b z)
      (nicolasRightmostRayPoint rho 0) :=
    (nicolasJComplexMellinStartup_analyticAt hX _).add
      (nicolasLandauRpowComplexContinuation_analyticAt (lt_of_lt_of_le (by norm_num) hX) hPointNeB)
  let D0 : ℂ := nicolasJComplexMellinStartup X (nicolasRightmostRayPoint rho 0) +
    nicolasLandauRpowComplexContinuation X b (nicolasRightmostRayPoint rho 0)
  have hInner : Tendsto (nicolasRightmostRayPoint rho) l (𝓝 (nicolasRightmostRayPoint rho 0)) := by
    have hContinuous : ContinuousAt (nicolasRightmostRayPoint rho) 0 := by
      unfold nicolasRightmostRayPoint
      fun_prop
    exact hContinuous.tendsto.mono_left nhdsWithin_le_nhds
  have hD : Tendsto D l (𝓝 D0) := by
    have hComp := hCorrectionAnalytic.continuousAt.tendsto.comp hInner
    simpa [D, D0, Function.comp_def] using hComp
  have hDBound : ∀ᶠ eps in l, ‖D eps‖ ≤ ‖D0‖ + 1 := by
    have hBall := hD.eventually (Metric.ball_mem_nhds D0 (by norm_num : (0 : ℝ) < 1))
    filter_upwards [hBall] with eps hEps
    have hDist : ‖D eps - D0‖ < 1 := by
      simpa [Metric.mem_ball, dist_eq_norm] using hEps
    calc
      ‖D eps‖ = ‖(D eps - D0) + D0‖ := by ring_nf
      _ ≤ ‖D eps - D0‖ + ‖D0‖ := norm_add_le _ _
      _ ≤ ‖D0‖ + 1 := by linarith
  have hEq : ∀ eps : ℝ, P eps = -J eps + D eps := by
    intro eps
    simp only [P, J, D, negComplexContinuationFilled]
    ring
  have hLowerTendsto : Tendsto (fun eps : ℝ => ‖J eps‖ - (‖D0‖ + 1)) l atTop := by
    simpa [sub_eq_add_neg] using tendsto_atTop_add_const_right l (-(‖D0‖ + 1)) hJ
  have hEventualLower : ∀ᶠ eps in l, ‖J eps‖ - (‖D0‖ + 1) ≤ ‖P eps‖ := by
    filter_upwards [hDBound] with eps hBound
    have hTriangle : ‖J eps‖ ≤ ‖P eps‖ + ‖D eps‖ := by
      calc
        ‖J eps‖ = ‖-(P eps - D eps)‖ := by rw [hEq]; ring_nf
        _ = ‖P eps - D eps‖ := norm_neg _
        _ ≤ ‖P eps‖ + ‖D eps‖ := norm_sub_le _ _
    linarith
  exact tendsto_atTop_mono' l hEventualLower hLowerTendsto

/-! ## The oscillation theorem for `J` -/

/-- A zero `ρ` with `Re ρ > 1/2` has a zero `ρ'` on the same horizontal line, with `Re ρ' ≥ Re ρ`,
and no zero strictly to its right on that line. -/
theorem exists_rightmost_zero_re_ge {rho : ℂ} (hZero : riemannZeta rho = 0)
    (hHalf : (1 / 2 : ℝ) < rho.re) (hOne : rho.re < 1) :
    ∃ rhoMax : ℂ, riemannZeta rhoMax = 0 ∧ (1 / 2 : ℝ) < rhoMax.re ∧ rhoMax.re < 1 ∧
      rho.re ≤ rhoMax.re ∧ ∀ v : ℝ, 0 < v → riemannZeta (rhoMax + (v : ℂ)) ≠ 0 := by
  obtain ⟨rhoMax, hMaxZero, hMaxHalf, hMaxOne, hMaxIm, hRay⟩ :=
    exists_rightmost_horizontal_riemannZeta_zero hZero hHalf hOne
  refine ⟨rhoMax, hMaxZero, hMaxHalf, hMaxOne, ?_, hRay⟩
  by_contra hlt
  rw [not_le] at hlt
  apply hRay (rho.re - rhoMax.re) (by linarith)
  have : rhoMax + ((rho.re - rhoMax.re : ℝ) : ℂ) = rho := by
    apply Complex.ext
    · simp
    · simp [hMaxIm]
  rw [this]
  exact hZero

/-- **Ω₊ for Nicolas's `J`.** If `ζ(ρ) = 0` with `Re ρ > 1/2`, then for every `b` with
`1 − Re ρ < b ≤ 1/2`, `J(x) ≥ x^{−b}` for arbitrarily large `x`. -/
theorem frequently_rpow_le_nicolasJ_of_zero {rho : ℂ} (hZero : riemannZeta rho = 0)
    (hHalf : (1 / 2 : ℝ) < rho.re) {b : ℝ} (hLower : 1 - rho.re < b) (hbHalf : b ≤ 1 / 2) :
    ∃ᶠ x in atTop, x ^ (-b) ≤ nicolasJ x := by
  have hOne : rho.re < 1 := by
    by_contra h
    exact riemannZeta_ne_zero_of_one_le_re (not_lt.mp h) hZero
  obtain ⟨rhoMax, hMaxZero, hMaxHalf, hMaxOne, hMaxGe, hRay⟩ :=
    exists_rightmost_zero_re_ge hZero hHalf hOne
  have hbPos : 0 < b := by linarith
  have hbLower : 1 - rhoMax.re < b := by linarith
  by_contra hNot
  rw [Filter.not_frequently] at hNot
  obtain ⟨X0, hX0⟩ := eventually_atTop.1 hNot
  set X : ℝ := max 3 X0 with hXdef
  have hX : 3 ≤ X := le_max_left 3 X0
  have hPos : ∀ x : ℝ, X < x → 0 ≤ negTail b x := by
    intro x hx
    have := hX0 x ((le_max_right 3 X0).trans hx.le)
    unfold negTail
    linarith [not_le.mp this]
  let l : Filter ℝ := 𝓝[>] 0
  let MGF : ℝ → ℂ := fun eps =>
    complexMGF (fun x : ℝ => Real.log x) (negMeasure X b) (nicolasRightmostRayPoint rhoMax eps)
  let P : ℝ → ℂ := fun eps => negComplexContinuationFilled X b (nicolasRightmostRayPoint rhoMax eps)
  have hPointRe : (nicolasRightmostRayPoint rhoMax 0).re = 1 - rhoMax.re := by
    unfold nicolasRightmostRayPoint
    simp
  have hMGFAnalytic : AnalyticAt ℂ (complexMGF (fun x : ℝ => Real.log x) (negMeasure X b))
      (nicolasRightmostRayPoint rhoMax 0) := by
    apply complexMGF_analyticAt_of_positive hX hbPos hbHalf hPos
    rw [hPointRe]
    exact hbLower
  let MGF0 : ℂ := complexMGF (fun x : ℝ => Real.log x) (negMeasure X b)
    (nicolasRightmostRayPoint rhoMax 0)
  have hInner : Tendsto (nicolasRightmostRayPoint rhoMax) l
      (𝓝 (nicolasRightmostRayPoint rhoMax 0)) := by
    have hContinuous : ContinuousAt (nicolasRightmostRayPoint rhoMax) 0 := by
      unfold nicolasRightmostRayPoint
      fun_prop
    exact hContinuous.tendsto.mono_left nhdsWithin_le_nhds
  have hMGF : Tendsto MGF l (𝓝 MGF0) := by
    have hComp := hMGFAnalytic.continuousAt.tendsto.comp hInner
    simpa [MGF, MGF0, Function.comp_def] using hComp
  have hEq : ∀ᶠ eps in l, MGF eps = P eps := by
    filter_upwards [self_mem_nhdsWithin] with eps hEps
    exact complexMGF_eq_continuationFilled_rightmostRay hX hbPos hbHalf hPos hMaxZero hMaxHalf
      hMaxOne hbLower hRay (mem_Ioi.mp hEps)
  have hPNormFinite : Tendsto (fun eps : ℝ => ‖P eps‖) l (𝓝 ‖MGF0‖) := by
    apply hMGF.norm.congr'
    filter_upwards [hEq] with eps hAt
    rw [hAt]
  have hPNormTop : Tendsto (fun eps : ℝ => ‖P eps‖) l atTop :=
    negComplexContinuationFilled_rightmostRay_norm_tendsto_atTop hX hMaxZero hMaxHalf hMaxOne hRay
  exact not_tendsto_nhds_of_tendsto_atTop hPNormTop ‖MGF0‖ hPNormFinite

/-! ## From `J` to the Mertens error `D` -/

/-- The Mertens error `D(x) = log Q(x) − γ − log log x − (θ(x) − x)/(x log x)`,
`Q(x) = ∏_{p ≤ x} (1 − 1/p)⁻¹`; verbatim copy of `LeanClassics.NicolasOmega.mertensError`
with `Gronwall.mertensProd` replaced by its copy `NicolasRH.mertensProd`. -/
def mertensError (x : ℝ) : ℝ :=
  log (mertensProd x) - eulerMascheroniConstant - log (log x) -
    (Chebyshev.theta x - x) / (x * log x)

lemma mertensProd_eq_inv (x : ℝ) : mertensProd x = (nicolasMertensProduct x)⁻¹ := by
  rw [mertensProd, nicolasMertensProduct, Chebyshev.mertensProduct, filter_Icc_eq_primesLE,
    Finset.prod_inv_distrib]

/-- `D(x) = −K(x) − S(x)`, where `S(x)` is the Mertens summand remainder, `|S(x)| ≤ 4/x`. -/
theorem mertensError_eq {x : ℝ} (hx : 2 ≤ x) :
    mertensError x = -nicolasK x -
      (Finset.sum (Finset.Ioc 0 (Nat.floor x)) (fun n => Mertens.M_eq_summand n) -
        (Mertens.M - eulerMascheroniConstant)) := by
  have hP := nicolasMertensProduct_pos x
  rw [mertensError, mertensProd_eq_inv, Real.log_inv,
    nicolasLogMertensProduct_eq_summandPrefix_sub_primeReciprocal, nicolasPrimeReciprocalSum_eq hx]
  unfold nicolasThetaError
  ring

theorem mertensError_le {x : ℝ} (hx : 2 ≤ x) : mertensError x ≤ -nicolasK x + 4 / x := by
  rw [mertensError_eq hx]
  have := nicolasMertensSummandTail_le hx
  linarith [neg_abs_le (Finset.sum (Finset.Ioc 0 (Nat.floor x)) (fun n => Mertens.M_eq_summand n) -
        (Mertens.M - eulerMascheroniConstant))]

/-- `0 ≤ J(x) − K(x) ≤ 8 x^{−1/2}` for `x ≥ 3`. -/
theorem primePowerTail_le {x : ℝ} (hx : 3 ≤ x) :
    nicolasJ x - nicolasK x ≤ 8 * x ^ (-(1 / 2 : ℝ)) := by
  have hxPos : 0 < x := lt_of_lt_of_le (by norm_num) hx
  have hK := nicolasThetaTail_integrableOn_Ioi_two.mono_set
    (Ioi_subset_Ioi (le_trans (by norm_num : (2 : ℝ) ≤ 3) hx))
  have hJ := nicolasPsiTail_integrableOn_Ioi_three.mono_set (Ioi_subset_Ioi hx)
  rw [nicolasJ_eq_K_add_primePowerTail hK hJ, add_sub_cancel_left]
  have hGap := nicolasPrimePowerIntegrand_integrableOn_Ioi_three.mono_set (Ioi_subset_Ioi hx)
  have hMaj : IntegrableOn (fun t : ℝ => 4 * t ^ (-(3 / 2 : ℝ))) (Ioi x) :=
    (integrableOn_Ioi_rpow_of_lt (by norm_num) hxPos).const_mul 4
  calc
    nicolasPrimePowerTail x ≤ integral (volume.restrict (Ioi x)) (fun t : ℝ => 4 * t ^ (-(3 / 2 : ℝ))) := by
      unfold nicolasPrimePowerTail
      apply setIntegral_mono_on hGap hMaj measurableSet_Ioi
      intro t ht
      have h3 : (3 : ℝ) < t := lt_of_le_of_lt hx ht
      have h := nicolasPrimePowerIntegrand_norm_le h3
      rw [Real.norm_eq_abs] at h
      exact (le_abs_self _).trans h
    _ = 8 * x ^ (-(1 / 2 : ℝ)) := by
      rw [integral_const_mul, integral_Ioi_rpow_of_lt (by norm_num) hxPos]
      norm_num
      ring

/-- `12 x^{−1/2} ≤ ½ x^{−b}` eventually, for `b < 1/2`. -/
lemma eventually_twelve_rpow_le {b : ℝ} (hb : b < 1 / 2) :
    ∀ᶠ x : ℝ in atTop, 12 * x ^ (-(1 / 2 : ℝ)) ≤ (1 / 2) * x ^ (-b) := by
  have hDecay : Tendsto (fun x : ℝ => x ^ (-(1 / 2 - b))) atTop (𝓝 0) :=
    tendsto_rpow_neg_atTop (by linarith)
  filter_upwards [hDecay.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 24)),
    eventually_gt_atTop (0 : ℝ)] with x hSmall hxPos
  have hSplit : x ^ (-(1 / 2 : ℝ)) = x ^ (-b) * x ^ (-(1 / 2 - b)) := by
    rw [← Real.rpow_add hxPos]
    congr 1
    ring
  have hPow : 0 < x ^ (-b) := Real.rpow_pos_of_pos hxPos _
  rw [hSplit]
  nlinarith

/-- **Input (A).** If `ζ(ρ) = 0` with `Re ρ > 1/2` and `1 − Re ρ < b < 1/2`, then
`D(x) ≤ −½ x^{−b}` for arbitrarily large `x`. -/
theorem frequently_mertensError_le_of_zero {rho : ℂ} (hZero : riemannZeta rho = 0)
    (hHalf : (1 / 2 : ℝ) < rho.re) {b : ℝ} (hLower : 1 - rho.re < b) (hbHalf : b < 1 / 2) :
    ∃ᶠ x in atTop, mertensError x ≤ -((1 / 2) * x ^ (-b)) := by
  have hJ := frequently_rpow_le_nicolasJ_of_zero hZero hHalf hLower hbHalf.le
  have hEv : ∀ᶠ x : ℝ in atTop, 3 ≤ x ∧ 12 * x ^ (-(1 / 2 : ℝ)) ≤ (1 / 2) * x ^ (-b) :=
    (eventually_ge_atTop 3).and (eventually_twelve_rpow_le hbHalf)
  refine (hJ.and_eventually hEv).mono ?_
  rintro x ⟨hJx, hx3, hSmall⟩
  have hxPos : 0 < x := lt_of_lt_of_le (by norm_num) hx3
  have hD := mertensError_le (le_trans (by norm_num) hx3)
  have hT := primePowerTail_le hx3
  -- `4/x ≤ 4 x^{−1/2}` for `x ≥ 1`
  have hInv : 4 / x ≤ 4 * x ^ (-(1 / 2 : ℝ)) := by
    have h1 : x ^ (-(1 : ℝ)) ≤ x ^ (-(1 / 2 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    rw [Real.rpow_neg_one] at h1
    rw [div_eq_mul_inv]
    linarith
  linarith

/-- `¬RH` gives `b ∈ (0, 1/2)` with `D(x) ≤ −½ x^{−b}` for arbitrarily large `x`. -/
theorem exists_frequently_mertensError_le_of_not_riemannHypothesis (hNotRH : ¬ RiemannHypothesis) :
    ∃ b : ℝ, 0 < b ∧ b < 1 / 2 ∧ ∃ᶠ x in atTop, mertensError x ≤ -((1 / 2) * x ^ (-b)) := by
  obtain ⟨rho, hZero, hHalf, hOneRe⟩ :=
    exists_riemannZeta_zero_re_gt_half_of_not_riemannHypothesis hNotRH
  refine ⟨((1 - rho.re) + 1 / 2) / 2, by linarith, by linarith, ?_⟩
  exact frequently_mertensError_le_of_zero hZero hHalf (by linarith) (by linarith)

end NicolasRH.OmegaPlus
