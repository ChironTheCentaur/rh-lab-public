/-
Copy of `PsiExplicitS` at height 50000 (the T = 50000 certificate: `RHUpToTable50`, `RHUpToBands50`).
**An explicit ψ bound for the septic-ramp test function** (θ sharpening S1d, part 1).

`PsiExplicitQ` with the third-order zero sum: for `x ≥ 16`, `0 < η ≤ 1`, `R ≥ 1` and any `b` with `ZeroFreeRight b`,

    |ψ(x) − x| ≤ x (e^η − 1) + e^{1/2} + errSc c₁ c₀ b (log x) η R          (`psi_explicit_Sc`),

`errSc = (a + η) + Γ(M) + 2((2M + 2) S1 + I₂(M) S2 + I₃(M) S3) + e^{(b − 1/2)(a + η)} I₃(M) · 2 tailB3(50000)`,
with `I₂(M) = (3/2 + 35/(8η)) M + 39/2`, `I₃(M) = (1 + 105/(16η) + 30.06/η²) M + 268.23` (VonKochSSharp), the band
sums `S1, S2, S3` of the RHUPTO table (`RHUpToBands50.lowSumW_le`) and the γ⁻³ tail (`PsiHighTailS`).
Hypotheses as in `PsiExplicitQ`: `RHUpTo 50000`, `CertLowTable`, `ZeroFreeRight b` (Liu's `bLiu` in the `_liu` form).
-/
import LeanClassics.PsiGammaSharpS
import LeanClassics.PsiHighTailS
import LeanClassics.RHUpToBands50
import LeanClassics.PsiExplicitQ

open Complex Filter Topology MeasureTheory Set
open LeanClassics.VonKochS LeanClassics.Abscissa LeanClassics.SBMGen

noncomputable section

namespace LeanClassics.PsiExplicitS50

open LeanClassics.PsiGammaSharp LeanClassics.PsiGammaSharpS

/-- The `‖k''‖₁` bound as a function of `M` (septic ramp). -/
def I2f (M η : ℝ) : ℝ := (3 / 2 + 35 / 8 / η) * M + 39 / 2

/-- The `‖k‴‖₁` bound as a function of `M` (septic ramp). -/
def I3f (M η : ℝ) : ℝ := (1 + 105 / 16 / η + 3006 / 100 / η ^ 2) * M + 26823 / 100

/-- The Γ-term bound as a function of `M`, for the digamma bound `|gammaBracket r| ≤ c₁ log(2 + |r|) + c₀`. -/
def gammaFc (c₁ c₀ M η R : ℝ) : ℝ :=
  (1 / Real.pi) * (2 * M * L0 c₁ c₀ + (2 * M + 2) * (L0 c₁ c₀ * Real.log R + c₁ * Real.log R ^ 2 / 2)
    + I2f M η * ((L0 c₁ c₀ + c₁ * (Real.log R + 1)) / R))

/-- The low zero sum bound as a function of `M`. -/
def lowF (M η : ℝ) : ℝ :=
  2 * ((2 * M + 2) * (RHUpToBands50.S1 : ℝ) + I2f M η * (RHUpToBands50.S2 : ℝ) + I3f M η * (RHUpToBands50.S3 : ℝ))

/-- The whole error of the smoothed sum at parameter `a`. -/
def errSc (c₁ c₀ b a η R : ℝ) : ℝ :=
  (a + η) + gammaFc c₁ c₀ (M a η) η R + lowF (M a η) η
    + Real.exp ((b - 1 / 2) * (a + η)) * I3f (M a η) η * (2 * PsiHighTailS.tailB3 50000)

lemma S_nonneg : (0 : ℝ) ≤ (RHUpToBands50.S1 : ℝ) ∧ (0 : ℝ) ≤ (RHUpToBands50.S2 : ℝ) ∧ (0 : ℝ) ≤ (RHUpToBands50.S3 : ℝ) := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [RHUpToBands50.S1, RHUpToBands50.S2, RHUpToBands50.S3] <;> norm_num

lemma tailB3_nonneg : 0 ≤ PsiHighTailS.tailB3 50000 := by
  unfold PsiHighTailS.tailB3
  have h1 := PsiHighTail.ell1_nonneg (by norm_num : (12 : ℝ) ≤ 50000)
  have h2 := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 50000)
  have h3 := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)
  have := Real.pi_pos
  positivity

/-- `errSc` is monotone in `a`. -/
lemma errSc_mono {c₁ c₀ b a a' η R : ℝ} (hc₁ : 0 ≤ c₁) (hc₀ : 0 ≤ c₀) (hb : 1 / 2 ≤ b) (hη : 0 < η)
    (hR : 1 ≤ R) (haa : a ≤ a') :
    errSc c₁ c₀ b a η R ≤ errSc c₁ c₀ b a' η R := by
  have hM : M a η ≤ M a' η := by unfold M; gcongr
  have hM0 : 0 < M a η := Real.exp_pos _
  have hL := PsiExplicitQ.L0c_nonneg hc₁ hc₀
  have hlR := Real.log_nonneg hR
  have hT := tailB3_nonneg
  obtain ⟨hS1, hS2, hS3⟩ := S_nonneg
  have hI2 : I2f (M a η) η ≤ I2f (M a' η) η := by unfold I2f; gcongr
  have hI3 : I3f (M a η) η ≤ I3f (M a' η) η := by unfold I3f; gcongr
  have hI30 : 0 ≤ I3f (M a η) η := by unfold I3f; positivity
  have hW : Real.exp ((b - 1 / 2) * (a + η)) ≤ Real.exp ((b - 1 / 2) * (a' + η)) := by
    gcongr
  have hG : gammaFc c₁ c₀ (M a η) η R ≤ gammaFc c₁ c₀ (M a' η) η R := by
    unfold gammaFc
    have hpi := Real.pi_pos
    have hR0 : 0 < R := by linarith
    have : 0 ≤ (L0 c₁ c₀ + c₁ * (Real.log R + 1)) / R := by positivity
    have : 0 ≤ L0 c₁ c₀ * Real.log R + c₁ * Real.log R ^ 2 / 2 := by positivity
    have : I2f (M a η) η ≤ I2f (M a' η) η := hI2
    gcongr
  have hlow : lowF (M a η) η ≤ lowF (M a' η) η := by
    unfold lowF
    gcongr
  unfold errSc
  have h1 : Real.exp ((b - 1 / 2) * (a + η)) * I3f (M a η) η
      ≤ Real.exp ((b - 1 / 2) * (a' + η)) * I3f (M a' η) η :=
    mul_le_mul hW hI3 hI30 (Real.exp_pos _).le
  have h2 := mul_le_mul_of_nonneg_right h1 (by linarith : 0 ≤ 2 * PsiHighTailS.tailB3 50000)
  linarith

/-! ### The error of the smoothed prime sum -/

section err

open Zeta23 Zeta23.XiPrime Zeta23.XiPrime.ZeroFree

/-- **`|primeSum − main| ≤ errSc`**, for `1/2 ≤ a`, `0 < η`, `R ≥ 1` and a digamma bound `c₁ log(2+|r|) + c₀`. -/
theorem err_bound_Sc {c₁ c₀ b a η R : ℝ} (hc₁ : 0 ≤ c₁) (hc₀ : 0 ≤ c₀)
    (hγ : ∀ r : ℝ, |Zeta23.EF.gammaBracket r| ≤ c₁ * Real.log (2 + |r|) + c₀)
    (hb : ZeroFreeRight b) (hT : PsiLowSum.RHUpTo 50000)
    (hC : RHUpToTable50.CertLowTable) (hη : 0 < η) (ha : 1 / 2 ≤ a) (hR : 1 ≤ R) :
    |primeSum a η - ∫ u, F a η u * Real.exp (u / 2)| ≤ errSc c₁ c₀ b a η R := by
  have hb2 : 1 / 2 ≤ b := half_le_of_zeroFreeRight hb
  have ha0 : 0 ≤ a := by linarith
  have hid := ef_identity (a := a) hη
  rw [paperFT_neg_I_half] at hid
  have hw := norm_paperFT_I_half (a := a) hη ha0
  have hΓ := PsiGammaSharpS.gamma_term_sharp (a := a) hη hc₁ hc₀ hR hγ
  have hZ := PsiHeightSplitS.zero_sum_split_S hb (PsiLowSum.rhUpToC_of hT) (by norm_num : (0 : ℝ) ≤ 50000) hη ha0
  have hhigh := PsiHighTailS.tsum_highTerm3_le (by norm_num : (12 : ℝ) ≤ 50000)
  have hA := PsiGammaSharpS.integral_norm_k_sharp (a := a) hη ha0
  have hI1 := VonKochSSharp.I1_sharp (a := a) (η := η) hη ha
  have hI2 := VonKochSSharp.I2_sharp (a := a) (η := η) hη ha
  have hI3 := VonKochSSharp.I3_sharp' (a := a) (η := η) hη ha
  have hdiff : ((primeSum a η - ∫ u, F a η u * Real.exp (u / 2) : ℝ) : ℂ)
      = Zeta23.paperFT (k a η) (I / 2)
        + ((1 / (2 * Real.pi) : ℂ) *
          ∫ r : ℝ, Zeta23.paperFT (k a η) r * (Zeta23.EF.gammaBracket r : ℂ))
        - ∑' ρ : Zeta23.zetaZeroConfig.carrier,
          (Zeta23.zeroMult (ρ : ℂ) : ℂ) * Zeta23.paperFT (k a η) (Zeta23.gammaOf ρ) := by
    rw [Complex.ofReal_sub, hid]
    generalize (∫ r : ℝ, Zeta23.paperFT (k a η) r * (Zeta23.EF.gammaBracket r : ℂ)) = G
    generalize (∑' ρ : Zeta23.zetaZeroConfig.carrier,
      (Zeta23.zeroMult (ρ : ℂ) : ℂ) * Zeta23.paperFT (k a η) (Zeta23.gammaOf ρ)) = Z
    ring
  have hn : |primeSum a η - ∫ u, F a η u * Real.exp (u / 2)|
      = ‖((primeSum a η - ∫ u, F a η u * Real.exp (u / 2) : ℝ) : ℂ)‖ := by
    rw [Complex.norm_real, Real.norm_eq_abs]
  rw [hn, hdiff]
  have h1 := norm_sub_le (Zeta23.paperFT (k a η) (I / 2)
        + ((1 / (2 * Real.pi) : ℂ) *
          ∫ r : ℝ, Zeta23.paperFT (k a η) r * (Zeta23.EF.gammaBracket r : ℂ)))
      (∑' ρ : Zeta23.zetaZeroConfig.carrier,
        (Zeta23.zeroMult (ρ : ℂ) : ℂ) * Zeta23.paperFT (k a η) (Zeta23.gammaOf ρ))
  have h2 := norm_add_le (Zeta23.paperFT (k a η) (I / 2))
      ((1 / (2 * Real.pi) : ℂ) *
        ∫ r : ℝ, Zeta23.paperFT (k a η) r * (Zeta23.EF.gammaBracket r : ℂ))
  set A := ∫ u, ‖k a η u‖
  set I1 := ∫ u, ‖deriv (k a η) u‖
  set I2 := ∫ u, ‖deriv (deriv (k a η)) u‖
  set I3 := ∫ u, ‖deriv (deriv (deriv (k a η))) u‖
  have hA0 : 0 ≤ A := integral_nonneg fun _ => norm_nonneg _
  have hI10 : 0 ≤ I1 := integral_nonneg fun _ => norm_nonneg _
  have hI20 : 0 ≤ I2 := integral_nonneg fun _ => norm_nonneg _
  have hI30 : 0 ≤ I3 := integral_nonneg fun _ => norm_nonneg _
  have hL := PsiExplicitQ.L0c_nonneg hc₁ hc₀
  have hlR := Real.log_nonneg hR
  have hR0 : 0 < R := by linarith
  have hc2 : 0 ≤ (L0 c₁ c₀ + c₁ * (Real.log R + 1)) / R := by positivity
  have hpi := Real.pi_pos
  have hG : (1 / Real.pi) * (A * L0 c₁ c₀ + I1 * (L0 c₁ c₀ * Real.log R + c₁ * Real.log R ^ 2 / 2)
      + I2 * ((L0 c₁ c₀ + c₁ * (Real.log R + 1)) / R)) ≤ gammaFc c₁ c₀ (M a η) η R := by
    unfold gammaFc I2f
    have hc1 : 0 ≤ L0 c₁ c₀ * Real.log R + c₁ * Real.log R ^ 2 / 2 := by positivity
    gcongr
  -- the zero sum
  obtain ⟨hS1, hS2, hS3⟩ := S_nonneg
  have hW0 : 0 ≤ Real.exp ((b - 1 / 2) * (a + η)) := (Real.exp_pos _).le
  have hlow := RHUpToBands50.lowSumW_le hC hI10 hI20 hI30
  have hlowF : 2 * (I1 * (RHUpToBands50.S1 : ℝ) + I2 * (RHUpToBands50.S2 : ℝ) + I3 * (RHUpToBands50.S3 : ℝ))
      ≤ lowF (M a η) η := by
    unfold lowF I2f I3f
    have := mul_le_mul_of_nonneg_right hI1 hS1
    have := mul_le_mul_of_nonneg_right hI2 hS2
    have := mul_le_mul_of_nonneg_right hI3 hS3
    linarith
  have hhigh0 : 0 ≤ ∑' ρ : zetaZeroConfig.carrier, PsiHeightSplitS.highTerm3 50000 ρ :=
    tsum_nonneg (PsiHeightSplitS.highTerm3_nonneg 50000)
  have hZ' : Real.exp ((b - 1 / 2) * (a + η)) * I3 * ∑' ρ : zetaZeroConfig.carrier, PsiHeightSplitS.highTerm3 50000 ρ
      ≤ Real.exp ((b - 1 / 2) * (a + η)) * I3f (M a η) η * (2 * PsiHighTailS.tailB3 50000) := by
    have e2 : Real.exp ((b - 1 / 2) * (a + η)) * I3 ≤ Real.exp ((b - 1 / 2) * (a + η)) * I3f (M a η) η :=
      mul_le_mul_of_nonneg_left (by unfold I3f; exact hI3) hW0
    have hI3f0 : 0 ≤ Real.exp ((b - 1 / 2) * (a + η)) * I3f (M a η) η := by
      unfold I3f M; positivity
    exact mul_le_mul e2 hhigh hhigh0 hI3f0
  unfold errSc
  linarith

end err

/-! ### The ψ bound -/

/-- **The explicit ψ bound** for a digamma bound `c₁ log(2+|r|) + c₀`: for `x ≥ 16`, `0 < η ≤ 1`, `R ≥ 1`,
`|ψ(x) − x| ≤ x (e^η − 1) + e^{1/2} + errSc c₁ c₀ b (log x) η R`. -/
theorem psi_explicit_Sc {c₁ c₀ b x η R : ℝ} (hc₁ : 0 ≤ c₁) (hc₀ : 0 ≤ c₀)
    (hγ : ∀ r : ℝ, |Zeta23.EF.gammaBracket r| ≤ c₁ * Real.log (2 + |r|) + c₀)
    (hb : ZeroFreeRight b) (hT : PsiLowSum.RHUpTo 50000)
    (hC : RHUpToTable50.CertLowTable) (hx : 16 ≤ x) (hη0 : 0 < η) (hη1 : η ≤ 1) (hR : 1 ≤ R) :
    |Chebyshev.psi x - x|
      ≤ x * (Real.exp η - 1) + Real.exp (1 / 2) + errSc c₁ c₀ b (Real.log x) η R := by
  have hb2 : 1 / 2 ≤ b := half_le_of_zeroFreeRight hb
  have hx0 : 0 < x := by linarith
  have hx1 : 1 ≤ x := by linarith
  set ℓ := Real.log x with hℓ
  have hℓ32 : 3 / 2 ≤ ℓ := by rw [hℓ]; exact three_halves_le_log hx
  have hexp : Real.exp ℓ = x := Real.exp_log hx0
  have hE0 : 0 ≤ Real.exp η - 1 := by linarith [Real.add_one_le_exp η]
  have hs := Real.exp_pos (1 / 2 : ℝ)
  -- upper
  have hup : Chebyshev.psi x - x ≤ x * (Real.exp η - 1) + Real.exp (1 / 2) + errSc c₁ c₀ b ℓ η R := by
    have h1 := psi_le_primeSum hη0 hx1
    rw [← hℓ] at h1
    have h2 := (abs_le.mp (err_bound_Sc hc₁ hc₀ hγ hb hT hC hη0 (by linarith : 1 / 2 ≤ ℓ) hR)).2
    have h3 := main_upper hη0 (by linarith : (0 : ℝ) ≤ ℓ)
    have e : Real.exp (ℓ + η) = x * Real.exp η := by rw [Real.exp_add, hexp]
    rw [e] at h3
    nlinarith
  -- lower
  have hlo : x - Chebyshev.psi x ≤ x * (Real.exp η - 1) + Real.exp (1 / 2) + errSc c₁ c₀ b ℓ η R := by
    have h1 := primeSum_le_psi hη0 hx1
    rw [← hℓ] at h1
    have ha : 1 / 2 ≤ ℓ - η := by linarith
    have h2 := (abs_le.mp (err_bound_Sc hc₁ hc₀ hγ hb hT hC hη0 ha hR)).1
    have h3 := main_lower hη0 ha
    have hm := errSc_mono (b := b) (R := R) hc₁ hc₀ hb2 hη0 hR (by linarith : ℓ - η ≤ ℓ)
    have e : Real.exp (ℓ - η) = x * Real.exp (-η) := by rw [sub_eq_add_neg, Real.exp_add, hexp]
    rw [e] at h3
    -- 1 − e^{−η} ≤ e^η − 1
    have hneg : 1 - Real.exp (-η) ≤ Real.exp η - 1 := by
      have h := Real.add_one_le_exp (-η)
      have h' := Real.add_one_le_exp η
      linarith
    have hx' := mul_le_mul_of_nonneg_left hneg hx0.le
    nlinarith
  rw [abs_le]
  constructor <;> linarith

/-- The error with the sharp digamma constants `c₁ = 1`, `c₀ = 19/4` (`PsiDigammaSharp.gammaBracket_le_sharp`). -/
def errSs (b a η R : ℝ) : ℝ := errSc 1 (19 / 4) b a η R

/-- **The explicit ψ bound, septic ramp, sharp digamma bound, Liu's exponent**: for `x ≥ 16`, `0 < η ≤ 1`, `R ≥ 1`,
`|ψ(x) − x| ≤ x (e^η − 1) + e^{1/2} + errSs bLiu (log x) η R`. -/
theorem psi_explicit_Ss_liu {x η R : ℝ} (H : QuasiRH.LiuHalfPlane) (hT : PsiLowSum.RHUpTo 50000)
    (hC : RHUpToTable50.CertLowTable) (hx : 16 ≤ x) (hη0 : 0 < η) (hη1 : η ≤ 1) (hR : 1 ≤ R) :
    |Chebyshev.psi x - x|
      ≤ x * (Real.exp η - 1) + Real.exp (1 / 2) + errSs QuasiRH.bLiu (Real.log x) η R :=
  psi_explicit_Sc (by norm_num) (by norm_num) PsiDigammaSharp.gammaBracket_le_sharp
    (QuasiRH.zeroFreeRight_of_liu H) hT hC hx hη0 hη1 hR

end LeanClassics.PsiExplicitS50
