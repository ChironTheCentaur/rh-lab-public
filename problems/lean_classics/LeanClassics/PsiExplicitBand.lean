/-
**The explicit ψ bound with a first-order band above the certificate height** (banded θ pipeline, rung B2 part 1).

`PsiExplicitS.psi_explicit_Sc` with `PsiBandSplit.zero_sum_band_bound` in place of `PsiHeightSplitS.zero_sum_split_S`:
for `x ≥ 16`, `0 < η ≤ 1`, `R ≥ 1`, any `n m : ℕ` and any `b` with `ZeroFreeRight b`,

    |ψ(x) − x| ≤ x (e^η − 1) + e^{1/2} + errB c₁ c₀ b (log x) η R n m          (`psi_explicit_band`),

`errB = (a + η) + Γ(M) + lowF(M) + highBand b a η n m`, the low part exactly as in `PsiExplicitS.errSc`, and

    highBand = e^{(b − 1/2)(a + η)} ((2M + 2) · 2 bandB1(12800, n) + I₂(M) · 2 tailB(U) + I₃(M) · 2 tailB3(V)),

`U = 12800 · 2^n`, `V = U · 2^m`. The zeros above 12800 are charged at first order up to `U` (counted by
`RvMExplicit.Ncount_sub_F`), second order on `(U, V]` and third order above `V`; `n = m = 0` gives back
`errSc`'s third-order tail plus a second-order term. Hypotheses as in `PsiExplicitS`: `RHUpTo 12800`,
`CertLowTable`, `ZeroFreeRight b` (Liu's `bLiu` in the `_liu` form).
-/
import LeanClassics.PsiExplicitS
import LeanClassics.PsiBandSplit

open Complex Filter Topology MeasureTheory Set
open LeanClassics.VonKochS LeanClassics.Abscissa LeanClassics.SBMGen

noncomputable section

namespace LeanClassics.PsiExplicitBand

open LeanClassics.PsiGammaSharp LeanClassics.PsiGammaSharpS
open LeanClassics.PsiExplicitS (I2f I3f gammaFc lowF S_nonneg)
open LeanClassics.PsiHighTail (Uj tailB)

/-- The band sum is nonnegative. -/
lemma bandB1_nonneg {T : ℝ} (hT : 12 ≤ T) (n : ℕ) : 0 ≤ PsiBandSplit.bandB1 T n := by
  unfold PsiBandSplit.bandB1
  have h1 := PsiHighTail.ell1_nonneg hT
  have h2 := Real.log_nonneg (by linarith : (1 : ℝ) ≤ T)
  have h3 := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)
  have hT0 : 0 < T := by linarith
  have := Real.pi_pos
  positivity

/-- The second-order tail bound is nonnegative. -/
lemma tailB_nonneg {T : ℝ} (hT : 12 ≤ T) : 0 ≤ tailB T := by
  unfold tailB
  have h1 := PsiHighTail.ell1_nonneg hT
  have h2 := Real.log_nonneg (by linarith : (1 : ℝ) ≤ T)
  have h3 := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)
  have hT0 : 0 < T := by linarith
  have := Real.pi_pos
  positivity

/-- The third-order tail bound is nonnegative. -/
lemma tailB3_nonneg' {T : ℝ} (hT : 12 ≤ T) : 0 ≤ PsiHighTailS.tailB3 T := by
  unfold PsiHighTailS.tailB3
  have h1 := PsiHighTail.ell1_nonneg hT
  have h2 := Real.log_nonneg (by linarith : (1 : ℝ) ≤ T)
  have h3 := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)
  have hT0 : 0 < T := by linarith
  have := Real.pi_pos
  positivity

lemma U_ge (n : ℕ) : (12 : ℝ) ≤ Uj 12800 n :=
  le_trans (by norm_num) (PsiHighTail.le_Uj (by norm_num : (0 : ℝ) ≤ 12800) n)

lemma V_ge (n m : ℕ) : (12 : ℝ) ≤ Uj (Uj 12800 n) m :=
  le_trans (U_ge n) (PsiHighTail.le_Uj (by linarith [U_ge n]) m)

/-- The high part with the band: first order on `(12800, U]`, second order on `(U, V]`, third order above `V`. -/
def highBand (b a η : ℝ) (n m : ℕ) : ℝ :=
  Real.exp ((b - 1 / 2) * (a + η)) *
    ((2 * M a η + 2) * (2 * PsiBandSplit.bandB1 12800 n) + I2f (M a η) η * (2 * tailB (Uj 12800 n))
      + I3f (M a η) η * (2 * PsiHighTailS.tailB3 (Uj (Uj 12800 n) m)))

/-- The whole error of the smoothed sum at parameter `a`, band form. -/
def errB (c₁ c₀ b a η R : ℝ) (n m : ℕ) : ℝ :=
  (a + η) + gammaFc c₁ c₀ (M a η) η R + lowF (M a η) η + highBand b a η n m

/-- `errB` is monotone in `a`. -/
lemma errB_mono {c₁ c₀ b a a' η R : ℝ} {n m : ℕ} (hc₁ : 0 ≤ c₁) (hc₀ : 0 ≤ c₀) (hb : 1 / 2 ≤ b)
    (hη : 0 < η) (hR : 1 ≤ R) (haa : a ≤ a') :
    errB c₁ c₀ b a η R n m ≤ errB c₁ c₀ b a' η R n m := by
  have hM : M a η ≤ M a' η := by unfold M; gcongr
  have hM0 : 0 < M a η := Real.exp_pos _
  have hL := PsiExplicitQ.L0c_nonneg hc₁ hc₀
  have hlR := Real.log_nonneg hR
  obtain ⟨hS1, hS2, hS3⟩ := S_nonneg
  have hX1 := bandB1_nonneg (by norm_num : (12 : ℝ) ≤ 12800) n
  have hX2 := tailB_nonneg (U_ge n)
  have hX3 := tailB3_nonneg' (V_ge n m)
  have hI2 : I2f (M a η) η ≤ I2f (M a' η) η := by unfold I2f; gcongr
  have hI3 : I3f (M a η) η ≤ I3f (M a' η) η := by unfold I3f; gcongr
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
  have hH : highBand b a η n m ≤ highBand b a' η n m := by
    unfold highBand
    have hI20 : 0 ≤ I2f (M a η) η := by unfold I2f; positivity
    have hI30 : 0 ≤ I3f (M a η) η := by unfold I3f; positivity
    have hin : (2 * M a η + 2) * (2 * PsiBandSplit.bandB1 12800 n) + I2f (M a η) η * (2 * tailB (Uj 12800 n))
          + I3f (M a η) η * (2 * PsiHighTailS.tailB3 (Uj (Uj 12800 n) m))
        ≤ (2 * M a' η + 2) * (2 * PsiBandSplit.bandB1 12800 n) + I2f (M a' η) η * (2 * tailB (Uj 12800 n))
          + I3f (M a' η) η * (2 * PsiHighTailS.tailB3 (Uj (Uj 12800 n) m)) := by
      gcongr
    have hin0 : 0 ≤ (2 * M a η + 2) * (2 * PsiBandSplit.bandB1 12800 n)
        + I2f (M a η) η * (2 * tailB (Uj 12800 n))
        + I3f (M a η) η * (2 * PsiHighTailS.tailB3 (Uj (Uj 12800 n) m)) := by positivity
    exact mul_le_mul hW hin hin0 (Real.exp_pos _).le
  unfold errB
  linarith

/-! ### The error of the smoothed prime sum -/

section err

open Zeta23 Zeta23.XiPrime Zeta23.XiPrime.ZeroFree

/-- **`|primeSum − main| ≤ errB`**, for `1/2 ≤ a`, `0 < η`, `R ≥ 1`, any `n m`, and a digamma bound
`c₁ log(2+|r|) + c₀`. -/
theorem err_bound_band {c₁ c₀ b a η R : ℝ} (n m : ℕ) (hc₁ : 0 ≤ c₁) (hc₀ : 0 ≤ c₀)
    (hγ : ∀ r : ℝ, |Zeta23.EF.gammaBracket r| ≤ c₁ * Real.log (2 + |r|) + c₀)
    (hb : ZeroFreeRight b) (hT : PsiLowSum.RHUpTo 12800)
    (hC : RHUpToTable.CertLowTable) (hη : 0 < η) (ha : 1 / 2 ≤ a) (hR : 1 ≤ R) :
    |primeSum a η - ∫ u, F a η u * Real.exp (u / 2)| ≤ errB c₁ c₀ b a η R n m := by
  have ha0 : 0 ≤ a := by linarith
  have hid := ef_identity (a := a) hη
  rw [paperFT_neg_I_half] at hid
  have hw := norm_paperFT_I_half (a := a) hη ha0
  have hΓ := PsiGammaSharpS.gamma_term_sharp (a := a) hη hc₁ hc₀ hR hγ
  have hZ := PsiBandSplit.zero_sum_band_bound hb (PsiLowSum.rhUpToC_of hT)
    (by norm_num : (12 : ℝ) ≤ 12800) hη ha0 n m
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
  -- the zero sum: low part
  obtain ⟨hS1, hS2, hS3⟩ := S_nonneg
  have hlow := RHUpToBands.lowSumW_le hC hI10 hI20 hI30
  have hlowF : 2 * (I1 * (RHUpToBands.S1 : ℝ) + I2 * (RHUpToBands.S2 : ℝ) + I3 * (RHUpToBands.S3 : ℝ))
      ≤ lowF (M a η) η := by
    unfold lowF I2f I3f
    have := mul_le_mul_of_nonneg_right hI1 hS1
    have := mul_le_mul_of_nonneg_right hI2 hS2
    have := mul_le_mul_of_nonneg_right hI3 hS3
    linarith
  -- the zero sum: high part with the band
  have hX1 := bandB1_nonneg (by norm_num : (12 : ℝ) ≤ 12800) n
  have hX2 := tailB_nonneg (U_ge n)
  have hX3 := tailB3_nonneg' (V_ge n m)
  have hW0 : 0 ≤ Real.exp ((b - 1 / 2) * (a + η)) := (Real.exp_pos _).le
  have hH : Real.exp ((b - 1 / 2) * (a + η)) *
        (I1 * (2 * PsiBandSplit.bandB1 12800 n) + I2 * (2 * tailB (Uj 12800 n))
          + I3 * (2 * PsiHighTailS.tailB3 (Uj (Uj 12800 n) m)))
      ≤ highBand b a η n m := by
    unfold highBand
    apply mul_le_mul_of_nonneg_left _ hW0
    have e1 := mul_le_mul_of_nonneg_right hI1 (by linarith : 0 ≤ 2 * PsiBandSplit.bandB1 12800 n)
    have e2 := mul_le_mul_of_nonneg_right hI2 (by linarith : 0 ≤ 2 * tailB (Uj 12800 n))
    have e3 := mul_le_mul_of_nonneg_right hI3
      (by linarith : 0 ≤ 2 * PsiHighTailS.tailB3 (Uj (Uj 12800 n) m))
    unfold I2f I3f
    linarith
  unfold errB
  linarith

end err

/-! ### The ψ bound -/

/-- **The explicit ψ bound with the band** for a digamma bound `c₁ log(2+|r|) + c₀`: for `x ≥ 16`, `0 < η ≤ 1`,
`R ≥ 1` and any `n m : ℕ`, `|ψ(x) − x| ≤ x (e^η − 1) + e^{1/2} + errB c₁ c₀ b (log x) η R n m`. -/
theorem psi_explicit_band {c₁ c₀ b x η R : ℝ} (n m : ℕ) (hc₁ : 0 ≤ c₁) (hc₀ : 0 ≤ c₀)
    (hγ : ∀ r : ℝ, |Zeta23.EF.gammaBracket r| ≤ c₁ * Real.log (2 + |r|) + c₀)
    (hb : ZeroFreeRight b) (hT : PsiLowSum.RHUpTo 12800)
    (hC : RHUpToTable.CertLowTable) (hx : 16 ≤ x) (hη0 : 0 < η) (hη1 : η ≤ 1) (hR : 1 ≤ R) :
    |Chebyshev.psi x - x|
      ≤ x * (Real.exp η - 1) + Real.exp (1 / 2) + errB c₁ c₀ b (Real.log x) η R n m := by
  have hb2 : 1 / 2 ≤ b := half_le_of_zeroFreeRight hb
  have hx0 : 0 < x := by linarith
  have hx1 : 1 ≤ x := by linarith
  set ℓ := Real.log x with hℓ
  have hℓ32 : 3 / 2 ≤ ℓ := by rw [hℓ]; exact three_halves_le_log hx
  have hexp : Real.exp ℓ = x := Real.exp_log hx0
  have hE0 : 0 ≤ Real.exp η - 1 := by linarith [Real.add_one_le_exp η]
  have hs := Real.exp_pos (1 / 2 : ℝ)
  -- upper
  have hup : Chebyshev.psi x - x ≤ x * (Real.exp η - 1) + Real.exp (1 / 2) + errB c₁ c₀ b ℓ η R n m := by
    have h1 := psi_le_primeSum hη0 hx1
    rw [← hℓ] at h1
    have h2 := (abs_le.mp (err_bound_band n m hc₁ hc₀ hγ hb hT hC hη0 (by linarith : 1 / 2 ≤ ℓ) hR)).2
    have h3 := main_upper hη0 (by linarith : (0 : ℝ) ≤ ℓ)
    have e : Real.exp (ℓ + η) = x * Real.exp η := by rw [Real.exp_add, hexp]
    rw [e] at h3
    nlinarith
  -- lower
  have hlo : x - Chebyshev.psi x ≤ x * (Real.exp η - 1) + Real.exp (1 / 2) + errB c₁ c₀ b ℓ η R n m := by
    have h1 := primeSum_le_psi hη0 hx1
    rw [← hℓ] at h1
    have ha : 1 / 2 ≤ ℓ - η := by linarith
    have h2 := (abs_le.mp (err_bound_band n m hc₁ hc₀ hγ hb hT hC hη0 ha hR)).1
    have h3 := main_lower hη0 ha
    have hm := errB_mono (b := b) (R := R) (n := n) (m := m) hc₁ hc₀ hb2 hη0 hR (by linarith : ℓ - η ≤ ℓ)
    have e : Real.exp (ℓ - η) = x * Real.exp (-η) := by rw [sub_eq_add_neg, Real.exp_add, hexp]
    rw [e] at h3
    have hneg : 1 - Real.exp (-η) ≤ Real.exp η - 1 := by
      have h := Real.add_one_le_exp (-η)
      have h' := Real.add_one_le_exp η
      linarith
    have hx' := mul_le_mul_of_nonneg_left hneg hx0.le
    nlinarith
  rw [abs_le]
  constructor <;> linarith

/-- The band error with the sharp digamma constants `c₁ = 1`, `c₀ = 19/4` (`PsiDigammaSharp.gammaBracket_le_sharp`). -/
def errBs (b a η R : ℝ) (n m : ℕ) : ℝ := errB 1 (19 / 4) b a η R n m

/-- **The explicit ψ bound with the band, sharp digamma bound, Liu's exponent**: for `x ≥ 16`, `0 < η ≤ 1`, `R ≥ 1`
and any `n m : ℕ`, `|ψ(x) − x| ≤ x (e^η − 1) + e^{1/2} + errBs bLiu (log x) η R n m`. -/
theorem psi_explicit_band_liu {x η R : ℝ} (n m : ℕ) (H : QuasiRH.LiuHalfPlane) (hT : PsiLowSum.RHUpTo 12800)
    (hC : RHUpToTable.CertLowTable) (hx : 16 ≤ x) (hη0 : 0 < η) (hη1 : η ≤ 1) (hR : 1 ≤ R) :
    |Chebyshev.psi x - x|
      ≤ x * (Real.exp η - 1) + Real.exp (1 / 2) + errBs QuasiRH.bLiu (Real.log x) η R n m :=
  psi_explicit_band n m (by norm_num) (by norm_num) PsiDigammaSharp.gammaBracket_le_sharp
    (QuasiRH.zeroFreeRight_of_liu H) hT hC hx hη0 hη1 hR

end LeanClassics.PsiExplicitBand
