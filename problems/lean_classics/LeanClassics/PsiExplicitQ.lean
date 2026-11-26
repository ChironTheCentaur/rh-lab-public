/-
**An explicit ψ bound with every constant named** (explicit-PNT E3b S4b).

From the Weil explicit formula for the quintic-ramp test function `VonKochQ.k a η`, with

* the zero sum split at height 12800 (`PsiHeightSplit.zero_sum_split`), the low part from the RHUPTO certificate's
  count table (`RHUpToTable.lowSum_le`, `S0 = 4647/1000`) and the high part unconditional
  (`PsiHighTail.tsum_highTerm_le`, `2 tailB 12800`);
* the Γ-term in three ranges (`PsiGammaSharp.gamma_term_sharp`, digamma constant 13, free `R ≥ 1`);
* the sharp L1 norms `‖k‖₁ ≤ 2M`, `‖k'‖₁ ≤ 2M + 2`, `‖k''‖₁ ≤ (3/2 + 15/(4η)) M + 17` (VonKochQSharp, PsiGammaSharp),

for `x ≥ 16`, `0 < η ≤ 1`, `R ≥ 1` and any `b` with `ZeroFreeRight b`:

    |ψ(x) − x| ≤ x (e^η − 1) + e^{1/2} + errQ b (log x) η R          (`psi_explicit_Q`),

`errQ b a η R = (a + η) + Γ(M) + (2M + 2)·2 S0 + e^{(b − 1/2)(a + η)} I₂(M)·2 tailB(12800)`, `M = e^{(a+η)/2}`.
Hypotheses: `RHUpTo 12800` and `CertLowTable` (both the RHUPTO certificate's claims, problems/certb) and
`ZeroFreeRight b` (Liu's `bLiu` in `psi_explicit_Q_liu`). Evaluating `errQ` over ranges of `x` is E3c.

The digamma constants are parameters (`errQc c₁ c₀`, `psi_explicit_Qc`): `errQ = errQc 13 0` uses the repository's
`|gammaBracket r| ≤ 13 log(2 + |r|)`, and `errQs = errQc 1 (19/4)` (`psi_explicit_Qs_liu`) the sharp
`PsiDigammaSharp.gammaBracket_le_sharp`, which moves the analytic start from about 1e9 down to about 3e6 (float model
epnt e3/errQ_eval_c_1_4.75.out, not a proof).
-/
import LeanClassics.PsiGammaSharp
import LeanClassics.PsiDigammaSharp
import LeanClassics.PsiHighTail
import LeanClassics.RHUpToTable
import LeanClassics.QuasiRH

open Complex Filter Topology MeasureTheory Set
open LeanClassics.VonKochQ LeanClassics.Abscissa LeanClassics.SBMGen

noncomputable section

namespace LeanClassics.PsiExplicitQ

open LeanClassics.PsiGammaSharp

/-- The `‖k''‖₁` bound as a function of `M`. -/
def I2f (M η : ℝ) : ℝ := (3 / 2 + 15 / 4 / η) * M + 17

/-- The Γ-term bound as a function of `M`, for the digamma bound `|gammaBracket r| ≤ c₁ log(2 + |r|) + c₀`. -/
def gammaFc (c₁ c₀ M η R : ℝ) : ℝ :=
  (1 / Real.pi) * (2 * M * L0 c₁ c₀ + (2 * M + 2) * (L0 c₁ c₀ * Real.log R + c₁ * Real.log R ^ 2 / 2)
    + I2f M η * ((L0 c₁ c₀ + c₁ * (Real.log R + 1)) / R))

/-- The whole error of the smoothed sum at parameter `a`, for digamma constants `c₁, c₀`. -/
def errQc (c₁ c₀ b a η R : ℝ) : ℝ :=
  (a + η) + gammaFc c₁ c₀ (M a η) η R + (2 * M a η + 2) * (2 * (RHUpToTable.S0 : ℝ))
    + Real.exp ((b - 1 / 2) * (a + η)) * I2f (M a η) η * (2 * PsiHighTail.tailB 12800)

/-- The Γ-term bound as a function of `M` (digamma constant 13). -/
def gammaF (M η R : ℝ) : ℝ := gammaFc 13 0 M η R

/-- The whole error of the smoothed sum at parameter `a` (digamma constant 13). -/
def errQ (b a η R : ℝ) : ℝ := errQc 13 0 b a η R

lemma L0c_nonneg {c₁ c₀ : ℝ} (hc₁ : 0 ≤ c₁) (hc₀ : 0 ≤ c₀) : 0 ≤ L0 c₁ c₀ := by
  unfold L0; have := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 3); positivity

lemma L0_nonneg : 0 ≤ L0 13 0 := L0c_nonneg (by norm_num) le_rfl

lemma tailB_nonneg : 0 ≤ PsiHighTail.tailB 12800 := by
  unfold PsiHighTail.tailB
  have h1 := PsiHighTail.ell1_nonneg (by norm_num : (12 : ℝ) ≤ 12800)
  have h2 := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 12800)
  have h3 := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)
  have := Real.pi_pos
  positivity

lemma S0_nonneg : (0 : ℝ) ≤ (RHUpToTable.S0 : ℝ) := by
  unfold RHUpToTable.S0; norm_num

/-- `errQc` is monotone in `a`. -/
lemma errQc_mono {c₁ c₀ b a a' η R : ℝ} (hc₁ : 0 ≤ c₁) (hc₀ : 0 ≤ c₀) (hb : 1 / 2 ≤ b) (hη : 0 < η)
    (hR : 1 ≤ R) (haa : a ≤ a') :
    errQc c₁ c₀ b a η R ≤ errQc c₁ c₀ b a' η R := by
  have hM : M a η ≤ M a' η := by unfold M; gcongr
  have hM0 : 0 < M a η := Real.exp_pos _
  have hL := L0c_nonneg hc₁ hc₀
  have hlR := Real.log_nonneg hR
  have hT := tailB_nonneg
  have hS := S0_nonneg
  have hI : I2f (M a η) η ≤ I2f (M a' η) η := by unfold I2f; gcongr
  have hI0 : 0 ≤ I2f (M a η) η := by unfold I2f; positivity
  have hW : Real.exp ((b - 1 / 2) * (a + η)) ≤ Real.exp ((b - 1 / 2) * (a' + η)) := by
    gcongr
  have hG : gammaFc c₁ c₀ (M a η) η R ≤ gammaFc c₁ c₀ (M a' η) η R := by
    unfold gammaFc
    have hpi := Real.pi_pos
    have hR0 : 0 < R := by linarith
    have : 0 ≤ (L0 c₁ c₀ + c₁ * (Real.log R + 1)) / R := by positivity
    have : 0 ≤ L0 c₁ c₀ * Real.log R + c₁ * Real.log R ^ 2 / 2 := by positivity
    gcongr
  unfold errQc
  have h1 : Real.exp ((b - 1 / 2) * (a + η)) * I2f (M a η) η
      ≤ Real.exp ((b - 1 / 2) * (a' + η)) * I2f (M a' η) η :=
    mul_le_mul hW hI hI0 (Real.exp_pos _).le
  have h2 := mul_le_mul_of_nonneg_right h1 (by linarith : 0 ≤ 2 * PsiHighTail.tailB 12800)
  have h3 : (2 * M a η + 2) * (2 * (RHUpToTable.S0 : ℝ)) ≤ (2 * M a' η + 2) * (2 * (RHUpToTable.S0 : ℝ)) := by
    gcongr
  linarith

/-- `errQ` is monotone in `a`. -/
lemma errQ_mono {b a a' η R : ℝ} (hb : 1 / 2 ≤ b) (hη : 0 < η) (hR : 1 ≤ R) (haa : a ≤ a') :
    errQ b a η R ≤ errQ b a' η R :=
  errQc_mono (by norm_num) le_rfl hb hη hR haa

/-! ### The error of the smoothed prime sum -/

section err

open Zeta23 Zeta23.XiPrime Zeta23.XiPrime.ZeroFree

/-- **`|primeSum − main| ≤ errQc`**, for `1/2 ≤ a`, `0 < η`, `R ≥ 1` and a digamma bound `c₁ log(2+|r|) + c₀`. -/
theorem err_bound_Qc {c₁ c₀ b a η R : ℝ} (hc₁ : 0 ≤ c₁) (hc₀ : 0 ≤ c₀)
    (hγ : ∀ r : ℝ, |Zeta23.EF.gammaBracket r| ≤ c₁ * Real.log (2 + |r|) + c₀)
    (hb : ZeroFreeRight b) (hT : PsiLowSum.RHUpTo 12800)
    (hC : RHUpToTable.CertLowTable) (hη : 0 < η) (ha : 1 / 2 ≤ a) (hR : 1 ≤ R) :
    |primeSum a η - ∫ u, F a η u * Real.exp (u / 2)| ≤ errQc c₁ c₀ b a η R := by
  have hb2 : 1 / 2 ≤ b := half_le_of_zeroFreeRight hb
  have ha0 : 0 ≤ a := by linarith
  have hid := ef_identity (a := a) hη
  rw [paperFT_neg_I_half] at hid
  have hw := norm_paperFT_I_half (a := a) hη ha0
  have hΓ := gamma_term_sharp (a := a) hη hc₁ hc₀ hR hγ
  have hZ := PsiHeightSplit.zero_sum_split hb (PsiLowSum.rhUpToC_of hT) (by norm_num : (0 : ℝ) ≤ 12800) hη ha0
  have hlow := RHUpToTable.lowSum_le hC
  have hhigh := PsiHighTail.tsum_highTerm_le (by norm_num : (12 : ℝ) ≤ 12800)
  have hA := integral_norm_k_sharp (a := a) hη ha0
  have hI1 := VonKochQSharp.I1_sharp (a := a) (η := η) hη ha
  have hI2 := VonKochQSharp.I2_sharp (a := a) (η := η) hη ha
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
  -- the Γ-term
  set A := ∫ u, ‖k a η u‖
  set I1 := ∫ u, ‖deriv (k a η) u‖
  set I2 := ∫ u, ‖deriv (deriv (k a η)) u‖
  have hA0 : 0 ≤ A := integral_nonneg fun _ => norm_nonneg _
  have hI10 : 0 ≤ I1 := integral_nonneg fun _ => norm_nonneg _
  have hI20 : 0 ≤ I2 := integral_nonneg fun _ => norm_nonneg _
  have hL := L0c_nonneg hc₁ hc₀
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
  have hW0 : 0 ≤ Real.exp ((b - 1 / 2) * (a + η)) := (Real.exp_pos _).le
  have hlow0 : 0 ≤ ∑' ρ : zetaZeroConfig.carrier, PsiHeightSplit.lowTerm 12800 ρ :=
    tsum_nonneg (PsiHeightSplit.lowTerm_nonneg 12800)
  have hhigh0 : 0 ≤ ∑' ρ : zetaZeroConfig.carrier, PsiHeightSplit.highTerm 12800 ρ :=
    tsum_nonneg (PsiHeightSplit.highTerm_nonneg 12800)
  have hZ' : I1 * ∑' ρ : zetaZeroConfig.carrier, PsiHeightSplit.lowTerm 12800 ρ
      + Real.exp ((b - 1 / 2) * (a + η)) * I2 * ∑' ρ : zetaZeroConfig.carrier, PsiHeightSplit.highTerm 12800 ρ
      ≤ (2 * M a η + 2) * (2 * (RHUpToTable.S0 : ℝ))
        + Real.exp ((b - 1 / 2) * (a + η)) * I2f (M a η) η * (2 * PsiHighTail.tailB 12800) := by
    have e1 : I1 * ∑' ρ : zetaZeroConfig.carrier, PsiHeightSplit.lowTerm 12800 ρ
        ≤ (2 * M a η + 2) * (2 * (RHUpToTable.S0 : ℝ)) :=
      mul_le_mul hI1 hlow hlow0 (by linarith [Real.exp_pos ((a + η) / 2), show M a η = _ from rfl])
    have e2 : Real.exp ((b - 1 / 2) * (a + η)) * I2 ≤ Real.exp ((b - 1 / 2) * (a + η)) * I2f (M a η) η :=
      mul_le_mul_of_nonneg_left (by unfold I2f; exact hI2) hW0
    have hI2f0 : 0 ≤ Real.exp ((b - 1 / 2) * (a + η)) * I2f (M a η) η := by
      unfold I2f M; positivity
    have e3 := mul_le_mul e2 hhigh hhigh0 hI2f0
    linarith
  unfold errQc
  linarith

/-- **`|primeSum − main| ≤ errQ`** (digamma constant 13). -/
theorem err_bound_Q {b a η R : ℝ} (hb : ZeroFreeRight b) (hT : PsiLowSum.RHUpTo 12800)
    (hC : RHUpToTable.CertLowTable) (hη : 0 < η) (ha : 1 / 2 ≤ a) (hR : 1 ≤ R) :
    |primeSum a η - ∫ u, F a η u * Real.exp (u / 2)| ≤ errQ b a η R :=
  err_bound_Qc (by norm_num) le_rfl gammaBracket_le13 hb hT hC hη ha hR

end err

/-! ### The ψ bound -/

/-- **The explicit ψ bound** for a digamma bound `c₁ log(2+|r|) + c₀`: for `x ≥ 16`, `0 < η ≤ 1`, `R ≥ 1`,
`|ψ(x) − x| ≤ x (e^η − 1) + e^{1/2} + errQc c₁ c₀ b (log x) η R`. -/
theorem psi_explicit_Qc {c₁ c₀ b x η R : ℝ} (hc₁ : 0 ≤ c₁) (hc₀ : 0 ≤ c₀)
    (hγ : ∀ r : ℝ, |Zeta23.EF.gammaBracket r| ≤ c₁ * Real.log (2 + |r|) + c₀)
    (hb : ZeroFreeRight b) (hT : PsiLowSum.RHUpTo 12800)
    (hC : RHUpToTable.CertLowTable) (hx : 16 ≤ x) (hη0 : 0 < η) (hη1 : η ≤ 1) (hR : 1 ≤ R) :
    |Chebyshev.psi x - x|
      ≤ x * (Real.exp η - 1) + Real.exp (1 / 2) + errQc c₁ c₀ b (Real.log x) η R := by
  have hb2 : 1 / 2 ≤ b := half_le_of_zeroFreeRight hb
  have hx0 : 0 < x := by linarith
  have hx1 : 1 ≤ x := by linarith
  set ℓ := Real.log x with hℓ
  have hℓ32 : 3 / 2 ≤ ℓ := by rw [hℓ]; exact three_halves_le_log hx
  have hexp : Real.exp ℓ = x := Real.exp_log hx0
  have hE0 : 0 ≤ Real.exp η - 1 := by linarith [Real.add_one_le_exp η]
  have hs := Real.exp_pos (1 / 2 : ℝ)
  -- upper
  have hup : Chebyshev.psi x - x ≤ x * (Real.exp η - 1) + Real.exp (1 / 2) + errQc c₁ c₀ b ℓ η R := by
    have h1 := psi_le_primeSum hη0 hx1
    rw [← hℓ] at h1
    have h2 := (abs_le.mp (err_bound_Qc hc₁ hc₀ hγ hb hT hC hη0 (by linarith : 1 / 2 ≤ ℓ) hR)).2
    have h3 := main_upper hη0 (by linarith : (0 : ℝ) ≤ ℓ)
    have e : Real.exp (ℓ + η) = x * Real.exp η := by rw [Real.exp_add, hexp]
    rw [e] at h3
    nlinarith
  -- lower
  have hlo : x - Chebyshev.psi x ≤ x * (Real.exp η - 1) + Real.exp (1 / 2) + errQc c₁ c₀ b ℓ η R := by
    have h1 := primeSum_le_psi hη0 hx1
    rw [← hℓ] at h1
    have ha : 1 / 2 ≤ ℓ - η := by linarith
    have h2 := (abs_le.mp (err_bound_Qc hc₁ hc₀ hγ hb hT hC hη0 ha hR)).1
    have h3 := main_lower hη0 ha
    have hm := errQc_mono (b := b) (R := R) hc₁ hc₀ hb2 hη0 hR (by linarith : ℓ - η ≤ ℓ)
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

/-- **The explicit ψ bound** (digamma constant 13): for `x ≥ 16`, `0 < η ≤ 1`, `R ≥ 1`,
`|ψ(x) − x| ≤ x (e^η − 1) + e^{1/2} + errQ b (log x) η R`. -/
theorem psi_explicit_Q {b x η R : ℝ} (hb : ZeroFreeRight b) (hT : PsiLowSum.RHUpTo 12800)
    (hC : RHUpToTable.CertLowTable) (hx : 16 ≤ x) (hη0 : 0 < η) (hη1 : η ≤ 1) (hR : 1 ≤ R) :
    |Chebyshev.psi x - x| ≤ x * (Real.exp η - 1) + Real.exp (1 / 2) + errQ b (Real.log x) η R :=
  psi_explicit_Qc (by norm_num) le_rfl gammaBracket_le13 hb hT hC hx hη0 hη1 hR

/-- **At Liu's exponent** `bLiu = 0.874957019420098947`. -/
theorem psi_explicit_Q_liu {x η R : ℝ} (H : QuasiRH.LiuHalfPlane) (hT : PsiLowSum.RHUpTo 12800)
    (hC : RHUpToTable.CertLowTable) (hx : 16 ≤ x) (hη0 : 0 < η) (hη1 : η ≤ 1) (hR : 1 ≤ R) :
    |Chebyshev.psi x - x|
      ≤ x * (Real.exp η - 1) + Real.exp (1 / 2) + errQ QuasiRH.bLiu (Real.log x) η R :=
  psi_explicit_Q (QuasiRH.zeroFreeRight_of_liu H) hT hC hx hη0 hη1 hR

/-- The error with the sharp digamma constants `c₁ = 1`, `c₀ = 19/4` (`PsiDigammaSharp.gammaBracket_le_sharp`). -/
def errQs (b a η R : ℝ) : ℝ := errQc 1 (19 / 4) b a η R

/-- **The explicit ψ bound with the sharp digamma bound**, at Liu's exponent: for `x ≥ 16`, `0 < η ≤ 1`, `R ≥ 1`,
`|ψ(x) − x| ≤ x (e^η − 1) + e^{1/2} + errQs bLiu (log x) η R`. -/
theorem psi_explicit_Qs_liu {x η R : ℝ} (H : QuasiRH.LiuHalfPlane) (hT : PsiLowSum.RHUpTo 12800)
    (hC : RHUpToTable.CertLowTable) (hx : 16 ≤ x) (hη0 : 0 < η) (hη1 : η ≤ 1) (hR : 1 ≤ R) :
    |Chebyshev.psi x - x|
      ≤ x * (Real.exp η - 1) + Real.exp (1 / 2) + errQs QuasiRH.bLiu (Real.log x) η R :=
  psi_explicit_Qc (by norm_num) (by norm_num) PsiDigammaSharp.gammaBracket_le_sharp
    (QuasiRH.zeroFreeRight_of_liu H) hT hC hx hη0 hη1 hR

end LeanClassics.PsiExplicitQ
