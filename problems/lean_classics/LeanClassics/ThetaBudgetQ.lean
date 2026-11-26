/-
**The θ budget from the explicit ψ bound** (explicit-PNT E3c, part 1: the reduction).

With `ℓ = log x`, `η = 4/ℓ²` and `R = 8ℓ` in `PsiExplicitQ.psi_explicit_Qs_liu`, and `ψ − θ ≤ ψ(x^{1/2}) + ψ(x^{1/3})
+ ψ(x^{1/5})` with Mathlib's `ψ(y) ≤ log 4 · y + 2√y log y`, every term of the error divided by `x/ℓ²` is a closed
function `Gq ℓ` of `ℓ` alone (`theta_le_Gq`):

    |θ(x) − x| ≤ (16.2 x / log² x) · Gq(log x)      for x ≥ e^{16.12},

given `LiuHalfPlane`, `RHUpTo 12800` and `CertLowTable`. `Gq` is written with every exponential combined into one
exponent (`e^{-ℓ} M = e^{(η − ℓ)/2}` and so on), the form LeanCert's interval checker evaluates tightly; the
numeric constants are upper bounds of `1/π`, `log 3 + 19/4`, `2 S0` (exact), `2 tailB(12800)`, `bLiu − 1/2` and
`log 4`. Showing `Gq ℓ ≤ 1` for `ℓ ≥ 16.12` is the numeric part (E3c part 2).
-/
import LeanClassics.PsiExplicitQ
import LeanClassics.MertensThirdTheta
import LeanCert.Tactic

open Real

noncomputable section

namespace LeanClassics.ThetaBudgetQ

set_option leancert.trust "kernel"

/-- The θ budget function (`≤ 1` is what E3c part 2 checks). -/
def Gq (l : ℝ) : ℝ :=
  l ^ 2 / (162 / 10) * ((4 / l ^ 2 * Real.exp (4 / l ^ 2))
  + (Real.exp (1 / 2) + l + 4 / l ^ 2) * Real.exp (-l)
  + (1 / (314159 / 100000)) * (2 * Real.exp ((4 / l ^ 2 - l) / 2) * (5849 / 1000)
      + (2 * Real.exp ((4 / l ^ 2 - l) / 2) + 2 * Real.exp (-l)) * ((5849 / 1000) * Real.log (8 * l) + Real.log (8 * l) ^ 2 / 2)
      + ((3 / 2 + 15 / 16 * l ^ 2) * Real.exp ((4 / l ^ 2 - l) / 2) + 17 * Real.exp (-l)) * ((5849 / 1000) + Real.log (8 * l) + 1) / (8 * l))
  + (2 * Real.exp ((4 / l ^ 2 - l) / 2) + 2 * Real.exp (-l)) * (9294 / 1000)
  + ((3 / 2 + 15 / 16 * l ^ 2) * Real.exp ((375 / 1000) * (l + 4 / l ^ 2) + (4 / l ^ 2 - l) / 2)
      + 17 * Real.exp ((375 / 1000) * (l + 4 / l ^ 2) - l)) * (47 / 100000)
  + (13863 / 10000) * Real.exp (-l / 2) + l * Real.exp (-(3 / 4) * l)
  + (13863 / 10000) * Real.exp (-(2 / 3) * l) + (2 / 3) * l * Real.exp (-(5 / 6) * l)
  + (13863 / 10000) * Real.exp (-(4 / 5) * l) + (2 / 5) * l * Real.exp (-(9 / 10) * l))

/-! ### Constants -/

lemma tailB2_le : 2 * PsiHighTail.tailB 12800 ≤ 47 / 100000 := by
  unfold PsiHighTail.tailB Zeta23.ell1 Zeta23.l
  have h4 : (314159 / 100000 : ℝ) ≤ Real.pi := by leancert
  have h5 : (114472 / 100000 : ℝ) ≤ Real.log (314159 / 100000) := by leancert
  have h6 : (69314 / 100000 : ℝ) ≤ Real.log 2 := by leancert
  have h1 : Real.log (12800 / (2 * Real.pi)) ≤ 76195 / 10000 := by
    have hp : Real.log (314159 / 100000) ≤ Real.log Real.pi := Real.log_le_log (by norm_num) h4
    rw [Real.log_div (by norm_num) (by positivity), Real.log_mul (by norm_num) Real.pi_pos.ne']
    have : Real.log 12800 ≤ 94573 / 10000 := by leancert
    linarith
  have h2 : Real.log 2 ≤ 69315 / 100000 := by leancert
  have h3 : Real.log 12800 ≤ 94573 / 10000 := by leancert
  have h2' : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have e1 : (Real.log (12800 / (2 * Real.pi)) + 2 * Real.log 2 - 1 + Real.log 2) / (Real.pi * 12800)
      ≤ (76195 / 10000 + 3 * (69315 / 100000) - 1) / (314159 / 100000 * 12800) := by
    apply div_le_div₀ (by norm_num) (by linarith) (by norm_num) (by nlinarith)
  have e2 : (4 / 3 * (220 * Real.log 12800 + 110 * Real.log 2 + 2) + 880 / 9 * Real.log 2) / (12800 : ℝ) ^ 2
      ≤ (4 / 3 * (220 * (94573 / 10000) + 110 * (69315 / 100000) + 2) + 880 / 9 * (69315 / 100000))
        / (12800 : ℝ) ^ 2 := by
    apply div_le_div_of_nonneg_right _ (by norm_num); nlinarith
  have := add_le_add e1 e2
  norm_num at this ⊢
  linarith

lemma L0_le : PsiGammaSharp.L0 1 (19 / 4) ≤ 5849 / 1000 := by
  unfold PsiGammaSharp.L0
  have : Real.log 3 ≤ 10987 / 10000 := by leancert
  linarith

lemma inv_pi_le : 1 / Real.pi ≤ 1 / (314159 / 100000) := by
  have h4 : (314159 / 100000 : ℝ) ≤ Real.pi := by leancert
  exact one_div_le_one_div_of_le (by norm_num) h4

lemma log4_le : Real.log 4 ≤ 13863 / 10000 := by leancert

lemma bLiu_sub_le : QuasiRH.bLiu - 1 / 2 ≤ 375 / 1000 := by unfold QuasiRH.bLiu; norm_num

lemma sqrt_exp (a : ℝ) : Real.sqrt (Real.exp a) = Real.exp (a / 2) := by
  rw [Real.sqrt_eq_iff_mul_self_eq_of_pos (Real.exp_pos _), ← Real.exp_add]; congr 1; ring

/-- Mathlib's `ψ(y) ≤ log 4 · y + 2 √y log y` at `y = x^{1/k} = e^{ℓ/k}`. -/
lemma psi_root_le {ℓ k : ℝ} (hℓ : 0 ≤ ℓ) (hk : 0 < k) :
    Chebyshev.psi (Real.exp ℓ ^ k⁻¹)
      ≤ 13863 / 10000 * Real.exp (ℓ / k) + 2 * Real.exp (ℓ / k / 2) * (ℓ / k) := by
  have hy : Real.exp ℓ ^ k⁻¹ = Real.exp (ℓ / k) := by
    rw [← Real.exp_mul]; field_simp
  rw [hy]
  have h1 : (1 : ℝ) ≤ Real.exp (ℓ / k) := Real.one_le_exp (div_nonneg hℓ hk.le)
  have h := Chebyshev.psi_le h1
  rw [sqrt_exp, Real.log_exp] at h
  have h4 := log4_le
  have hpos := Real.exp_pos (ℓ / k)
  nlinarith

/-! ### The reduction -/

/-- **The θ budget as a function of `log x`**: for `x ≥ e^{16.12}`, `|θ(x) − x| ≤ (16.2 x / log² x) Gq(log x)`. -/
theorem theta_le_Gq {x : ℝ} (H : QuasiRH.LiuHalfPlane) (hT : PsiLowSum.RHUpTo 12800)
    (hC : RHUpToTable.CertLowTable) (hx : Real.exp (1612 / 100) ≤ x) :
    |Chebyshev.theta x - x| ≤ 162 / 10 * x / Real.log x ^ 2 * Gq (Real.log x) := by
  have hx0 : 0 < x := lt_of_lt_of_le (Real.exp_pos _) hx
  set ℓ := Real.log x with hℓdef
  have hxe : Real.exp ℓ = x := Real.exp_log hx0
  have hℓ : 1612 / 100 ≤ ℓ := by rw [hℓdef, ← Real.log_exp (1612 / 100)]; exact Real.log_le_log (Real.exp_pos _) hx
  have hℓ0 : 0 < ℓ := by linarith
  have hx16 : 16 ≤ x := by
    have := Real.add_one_le_exp (1612 / 100 : ℝ); linarith
  set η := 4 / ℓ ^ 2 with hηdef
  have hη0 : 0 < η := by positivity
  have hη1 : η ≤ 1 := by rw [hηdef, div_le_one (by positivity)]; nlinarith
  have hR : (1 : ℝ) ≤ 8 * ℓ := by linarith
  have hψ := PsiExplicitQ.psi_explicit_Qs_liu H hT hC hx16 hη0 hη1 hR
  rw [← hℓdef] at hψ
  -- ψ − θ
  have hPT := Chebyshev.psi_sub_theta_le_psi_add_psi_add_psi x
  have hθψ := Chebyshev.theta_le_psi x
  have p2 := psi_root_le hℓ0.le (by norm_num : (0 : ℝ) < 2)
  have p3 := psi_root_le hℓ0.le (by norm_num : (0 : ℝ) < 3)
  have p5 := psi_root_le hℓ0.le (by norm_num : (0 : ℝ) < 5)
  -- e^η − 1 ≤ η e^η
  have hE : Real.exp η - 1 ≤ η * Real.exp η := by
    have h := Real.add_one_le_exp (-η)
    have h' : Real.exp (-η) * Real.exp η = 1 := by rw [← Real.exp_add]; simp
    nlinarith [Real.exp_pos η]
  -- the error terms
  set M := Real.exp ((ℓ + η) / 2) with hM
  set W := Real.exp ((375 / 1000) * (ℓ + η)) with hW
  set lR := Real.log (8 * ℓ) with hlR
  have hlR0 : 0 ≤ lR := Real.log_nonneg hR
  have hM0 : 0 < M := Real.exp_pos _
  have hW0 : 0 < W := Real.exp_pos _
  have hI2 : PsiExplicitQ.I2f M η = (3 / 2 + 15 / 16 * ℓ ^ 2) * M + 17 := by
    unfold PsiExplicitQ.I2f; rw [hηdef]; field_simp; ring
  have hI20 : 0 ≤ (3 / 2 + 15 / 16 * ℓ ^ 2) * M + 17 := by positivity
  have hL := L0_le
  have hL0 : 0 ≤ PsiGammaSharp.L0 1 (19 / 4) := PsiExplicitQ.L0c_nonneg (by norm_num) (by norm_num)
  have hpi := inv_pi_le
  have hpi0 : 0 ≤ 1 / Real.pi := by positivity
  have hG : PsiExplicitQ.gammaFc 1 (19 / 4) M η (8 * ℓ)
      ≤ (1 / (314159 / 100000)) * (2 * M * (5849 / 1000)
        + (2 * M + 2) * ((5849 / 1000) * lR + lR ^ 2 / 2)
        + ((3 / 2 + 15 / 16 * ℓ ^ 2) * M + 17) * (((5849 / 1000) + 1 * (lR + 1)) / (8 * ℓ))) := by
    unfold PsiExplicitQ.gammaFc
    rw [hI2, ← hlR]
    have hA : 2 * M * PsiGammaSharp.L0 1 (19 / 4) + (2 * M + 2) * (PsiGammaSharp.L0 1 (19 / 4) * lR + 1 * lR ^ 2 / 2)
        + ((3 / 2 + 15 / 16 * ℓ ^ 2) * M + 17) * ((PsiGammaSharp.L0 1 (19 / 4) + 1 * (lR + 1)) / (8 * ℓ))
        ≤ 2 * M * (5849 / 1000) + (2 * M + 2) * ((5849 / 1000) * lR + lR ^ 2 / 2)
        + ((3 / 2 + 15 / 16 * ℓ ^ 2) * M + 17) * (((5849 / 1000) + 1 * (lR + 1)) / (8 * ℓ)) := by
      gcongr
      linarith
    have hA0 : 0 ≤ 2 * M * PsiGammaSharp.L0 1 (19 / 4) + (2 * M + 2) * (PsiGammaSharp.L0 1 (19 / 4) * lR + 1 * lR ^ 2 / 2)
        + ((3 / 2 + 15 / 16 * ℓ ^ 2) * M + 17) * ((PsiGammaSharp.L0 1 (19 / 4) + 1 * (lR + 1)) / (8 * ℓ)) := by
      positivity
    calc _ ≤ 1 / Real.pi * (2 * M * (5849 / 1000) + (2 * M + 2) * ((5849 / 1000) * lR + lR ^ 2 / 2)
            + ((3 / 2 + 15 / 16 * ℓ ^ 2) * M + 17) * (((5849 / 1000) + 1 * (lR + 1)) / (8 * ℓ))) :=
          mul_le_mul_of_nonneg_left hA hpi0
      _ ≤ _ := mul_le_mul_of_nonneg_right hpi (by positivity)
  have hS0 : (2 : ℝ) * (RHUpToTable.S0 : ℝ) = 9294 / 1000 := by unfold RHUpToTable.S0; norm_num
  have hTl : Real.exp ((QuasiRH.bLiu - 1 / 2) * (ℓ + η)) ≤ W :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right bLiu_sub_le (by positivity))
  have htail := tailB2_le
  have htail0 : 0 ≤ 2 * PsiHighTail.tailB 12800 := by have := PsiExplicitQ.tailB_nonneg; linarith
  have hQ : PsiExplicitQ.errQs QuasiRH.bLiu ℓ η (8 * ℓ)
      ≤ (ℓ + η) + (1 / (314159 / 100000)) * (2 * M * (5849 / 1000)
          + (2 * M + 2) * ((5849 / 1000) * lR + lR ^ 2 / 2)
          + ((3 / 2 + 15 / 16 * ℓ ^ 2) * M + 17) * (((5849 / 1000) + 1 * (lR + 1)) / (8 * ℓ)))
        + (2 * M + 2) * (9294 / 1000) + W * ((3 / 2 + 15 / 16 * ℓ ^ 2) * M + 17) * (47 / 100000) := by
    unfold PsiExplicitQ.errQs PsiExplicitQ.errQc
    simp only [VonKochQ.M, ← hM]
    rw [hS0, hI2]
    have : Real.exp ((QuasiRH.bLiu - 1 / 2) * (ℓ + η)) * ((3 / 2 + 15 / 16 * ℓ ^ 2) * M + 17)
        * (2 * PsiHighTail.tailB 12800) ≤ W * ((3 / 2 + 15 / 16 * ℓ ^ 2) * M + 17) * (47 / 100000) := by
      gcongr
    linarith
  -- assemble in x-scale
  have hB : |Chebyshev.theta x - x| ≤ x * (η * Real.exp η) + Real.exp (1 / 2)
      + ((ℓ + η) + (1 / (314159 / 100000)) * (2 * M * (5849 / 1000)
          + (2 * M + 2) * ((5849 / 1000) * lR + lR ^ 2 / 2)
          + ((3 / 2 + 15 / 16 * ℓ ^ 2) * M + 17) * (((5849 / 1000) + 1 * (lR + 1)) / (8 * ℓ)))
        + (2 * M + 2) * (9294 / 1000) + W * ((3 / 2 + 15 / 16 * ℓ ^ 2) * M + 17) * (47 / 100000))
      + ((13863 / 10000 * Real.exp (ℓ / 2) + 2 * Real.exp (ℓ / 2 / 2) * (ℓ / 2))
        + (13863 / 10000 * Real.exp (ℓ / 3) + 2 * Real.exp (ℓ / 3 / 2) * (ℓ / 3))
        + (13863 / 10000 * Real.exp (ℓ / 5) + 2 * Real.exp (ℓ / 5 / 2) * (ℓ / 5))) := by
    have h1 : |Chebyshev.theta x - x| ≤ |Chebyshev.psi x - x| + (Chebyshev.psi x - Chebyshev.theta x) := by
      have a1 := le_abs_self (Chebyshev.psi x - x)
      have a2 := neg_abs_le (Chebyshev.psi x - x)
      rw [abs_le]; constructor <;> linarith
    have h2 : x * (Real.exp η - 1) ≤ x * (η * Real.exp η) := mul_le_mul_of_nonneg_left hE hx0.le
    rw [hxe] at p2 p3 p5
    linarith
  -- the identity with Gq: every exponential of `Gq` is a quantity of `hB` divided by `x`
  have hx0' : x ≠ 0 := hx0.ne'
  have sh : ∀ a b : ℝ, b = a + ℓ → Real.exp a = Real.exp b / x := fun a b hab => by
    rw [eq_div_iff hx0', ← hxe, ← Real.exp_add, hab]
  have r1 : Real.exp (-ℓ) = 1 / x := by rw [sh (-ℓ) 0 (by ring), Real.exp_zero]
  have r2 : Real.exp ((4 / ℓ ^ 2 - ℓ) / 2) = M / x := sh _ _ (by rw [hηdef]; ring)
  have r3 : Real.exp ((375 / 1000) * (ℓ + 4 / ℓ ^ 2) + (4 / ℓ ^ 2 - ℓ) / 2) = W * M / x := by
    rw [hW, hM, ← Real.exp_add]; exact sh _ _ (by rw [hηdef]; ring)
  have r4 : Real.exp ((375 / 1000) * (ℓ + 4 / ℓ ^ 2) - ℓ) = W / x := sh _ _ (by rw [hηdef]; ring)
  have r5 : Real.exp (-ℓ / 2) = Real.exp (ℓ / 2) / x := sh _ _ (by ring)
  have r6 : Real.exp (-(3 / 4) * ℓ) = Real.exp (ℓ / 2 / 2) / x := sh _ _ (by ring)
  have r7 : Real.exp (-(2 / 3) * ℓ) = Real.exp (ℓ / 3) / x := sh _ _ (by ring)
  have r8 : Real.exp (-(5 / 6) * ℓ) = Real.exp (ℓ / 3 / 2) / x := sh _ _ (by ring)
  have r9 : Real.exp (-(4 / 5) * ℓ) = Real.exp (ℓ / 5) / x := sh _ _ (by ring)
  have r10 : Real.exp (-(9 / 10) * ℓ) = Real.exp (ℓ / 5 / 2) / x := sh _ _ (by ring)
  have hℓ2 : ℓ ≠ 0 := hℓ0.ne'
  refine hB.trans (le_of_eq ?_)
  unfold Gq
  rw [r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, ← hηdef, ← hlR]
  field_simp
  ring

/-! ### The tail `ℓ ≥ 32`: `Gq ≤ Hnested = Hmono ≤ Hmono 32 ≤ 1` -/

/-- `Gq` with every `η`-dependent factor frozen at `ℓ = 32` and `log(8ℓ) ≤ ℓ/4`. -/
def Hnested (l : ℝ) : ℝ :=
  l ^ 2 / (162 / 10) * ((4 / l ^ 2 * (1004 / 1000))
  + ((16488 / 10000) + l + (4 / 1024)) * Real.exp (-(1) * l)
  + (1 / (314159 / 100000)) * (2 * (1002 / 1000 * Real.exp (-(1 / 2) * l)) * (5849 / 1000)
      + (2 * (1002 / 1000 * Real.exp (-(1 / 2) * l)) + 2 * Real.exp (-(1) * l)) * ((5849 / 1000) * (l / 4) + (l / 4) ^ 2 / 2)
      + ((3 / 2 + 15 / 16 * l ^ 2) * (1002 / 1000 * Real.exp (-(1 / 2) * l)) + 17 * Real.exp (-(1) * l)) * ((5849 / 1000) + (l / 4) + 1) / (8 * l))
  + (2 * (1002 / 1000 * Real.exp (-(1 / 2) * l)) + 2 * Real.exp (-(1) * l)) * (9294 / 1000)
  + ((3 / 2 + 15 / 16 * l ^ 2) * (10035 / 10000 * Real.exp (-(1 / 8) * l))
      + 17 * (10015 / 10000 * Real.exp (-(5 / 8) * l))) * (47 / 100000)
  + (13863 / 10000) * Real.exp (-(1 / 2) * l) + l * Real.exp (-(3 / 4) * l)
  + (13863 / 10000) * Real.exp (-(2 / 3) * l) + (2 / 3) * l * Real.exp (-(5 / 6) * l)
  + (13863 / 10000) * Real.exp (-(4 / 5) * l) + (2 / 5) * l * Real.exp (-(9 / 10) * l))

/-- `Hnested` expanded into monomials `ℓ^k e^{-cℓ}` (generated; all coefficients positive). -/
def Hmono (l : ℝ) : ℝ :=
  (1617125 / 5654862) * (l ^ 1 * Real.exp (-(1) * l))
    + (341969335189 / 271433376000) * (l ^ 2 * Real.exp (-(1) * l))
    + (37445 / 314159) * (l ^ 3 * Real.exp (-(1) * l))
    + (31250 / 25446879) * (l ^ 4 * Real.exp (-(1) * l))
    + (127087 / 5026544) * (l ^ 1 * Real.exp (-(1 / 2) * l))
    + (23035869641 / 15707950000) * (l ^ 2 * Real.exp (-(1 / 2) * l))
    + (79670857 / 1085733504) * (l ^ 3 * Real.exp (-(1 / 2) * l))
    + (981125 / 542866752) * (l ^ 4 * Real.exp (-(1 / 2) * l))
    + (10481 / 240000000) * (l ^ 2 * Real.exp (-(1 / 8) * l))
    + (10481 / 384000000) * (l ^ 4 * Real.exp (-(1 / 8) * l))
    + (4621 / 54000) * (l ^ 2 * Real.exp (-(2 / 3) * l))
    + (5 / 81) * (l ^ 3 * Real.exp (-(3 / 4) * l))
    + (4621 / 54000) * (l ^ 2 * Real.exp (-(4 / 5) * l))
    + (10 / 243) * (l ^ 3 * Real.exp (-(5 / 6) * l))
    + (1600397 / 3240000000) * (l ^ 2 * Real.exp (-(5 / 8) * l))
    + (2 / 81) * (l ^ 3 * Real.exp (-(9 / 10) * l))
    + (502 / 2025) * l ^ 0

lemma log8_le {l : ℝ} (hl : 32 ≤ l) : Real.log (8 * l) ≤ l / 4 := by
  have h0 : (0 : ℝ) < l / 32 := by linarith
  have h1 := Real.log_le_sub_one_of_pos h0
  have e : Real.log (8 * l) = Real.log 256 + Real.log (l / 32) := by
    rw [← Real.log_mul (by norm_num) h0.ne']; congr 1; ring
  have h256 : Real.log 256 ≤ 5546 / 1000 := by leancert
  rw [e]; linarith

lemma Gq_le_Hnested {l : ℝ} (hl : 32 ≤ l) : Gq l ≤ Hnested l := by
  have hl0 : 0 < l := by linarith
  have hsq : 4 / l ^ 2 ≤ 4 / 1024 := by
    apply div_le_div_of_nonneg_left (by norm_num) (by norm_num); nlinarith
  have hsq0 : 0 ≤ 4 / l ^ 2 := by positivity
  have fr : ∀ d : ℝ, 0 ≤ d → Real.exp (d * (4 / l ^ 2)) ≤ Real.exp (d * (4 / 1024)) := fun d hd =>
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hsq hd)
  have eU : Real.exp ((375 / 1000) * (l + 4 / l ^ 2) + (4 / l ^ 2 - l) / 2)
      ≤ 10035 / 10000 * Real.exp (-(1 / 8) * l) := by
    rw [show (375 / 1000) * (l + 4 / l ^ 2) + (4 / l ^ 2 - l) / 2 = (7 / 8) * (4 / l ^ 2) + (-(1 / 8) * l) by ring,
      Real.exp_add]
    have : Real.exp ((7 / 8) * (4 / 1024)) ≤ 10035 / 10000 := by leancert
    gcongr; exact (fr _ (by norm_num)).trans this
  have eV : Real.exp ((375 / 1000) * (l + 4 / l ^ 2) - l) ≤ 10015 / 10000 * Real.exp (-(5 / 8) * l) := by
    rw [show (375 / 1000) * (l + 4 / l ^ 2) - l = (375 / 1000) * (4 / l ^ 2) + (-(5 / 8) * l) by ring, Real.exp_add]
    have : Real.exp ((375 / 1000) * (4 / 1024)) ≤ 10015 / 10000 := by leancert
    gcongr; exact (fr _ (by norm_num)).trans this
  have eP : Real.exp ((4 / l ^ 2 - l) / 2) ≤ 1002 / 1000 * Real.exp (-(1 / 2) * l) := by
    rw [show (4 / l ^ 2 - l) / 2 = (1 / 2) * (4 / l ^ 2) + (-(1 / 2) * l) by ring, Real.exp_add]
    have : Real.exp ((1 / 2) * (4 / 1024)) ≤ 1002 / 1000 := by leancert
    gcongr; exact (fr _ (by norm_num)).trans this
  have eη : Real.exp (4 / l ^ 2) ≤ 1004 / 1000 := by
    have : Real.exp (4 / 1024) ≤ 1004 / 1000 := by leancert
    exact (Real.exp_le_exp.mpr hsq).trans this
  have eh : Real.exp (1 / 2) ≤ 16488 / 10000 := by leancert
  have eQ : Real.exp (-l) ≤ Real.exp (-(1) * l) := le_of_eq (by ring_nf)
  have eQ2 : Real.exp (-l / 2) ≤ Real.exp (-(1 / 2) * l) := le_of_eq (by ring_nf)
  have hL := log8_le hl
  have hL0 : 0 ≤ Real.log (8 * l) := Real.log_nonneg (by linarith)
  unfold Gq Hnested
  gcongr

lemma Hnested_eq {l : ℝ} (hl : 0 < l) : Hnested l = Hmono l := by
  unfold Hnested Hmono
  field_simp
  ring

/-- `ℓ^k e^{-cℓ}` is antitone on `ℓ ≥ 32` when `k ≤ 32 c` (from `log y ≤ y − 1`). -/
lemma mono_le (k : ℕ) (c : ℝ) (_hc : 0 < c) (hk : (k : ℝ) ≤ 32 * c) {l : ℝ} (hl : 32 ≤ l) :
    l ^ k * Real.exp (-c * l) ≤ 32 ^ k * Real.exp (-c * 32) := by
  have hl0 : 0 < l := by linarith
  have h1 : l / 32 ≤ Real.exp (l / 32 - 1) := by linarith [Real.add_one_le_exp (l / 32 - 1)]
  have h2 : (l / 32) ^ k ≤ Real.exp (k * (l / 32 - 1)) := by
    rw [Real.exp_nat_mul]; exact pow_le_pow_left₀ (by positivity) h1 k
  have h3 : Real.exp (k * (l / 32 - 1)) * Real.exp (-c * (l - 32)) ≤ 1 := by
    rw [← Real.exp_add]; apply Real.exp_le_one_iff.mpr; nlinarith
  have eE : Real.exp (-c * l) = Real.exp (-c * 32) * Real.exp (-c * (l - 32)) := by
    rw [← Real.exp_add]; ring_nf
  have eP : l ^ k = 32 ^ k * (l / 32) ^ k := by rw [div_pow]; field_simp
  have h4 : (l / 32) ^ k * Real.exp (-c * (l - 32)) ≤ 1 :=
    (mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le).trans h3
  rw [eE, eP]
  calc 32 ^ k * (l / 32) ^ k * (Real.exp (-c * 32) * Real.exp (-c * (l - 32)))
      = 32 ^ k * Real.exp (-c * 32) * ((l / 32) ^ k * Real.exp (-c * (l - 32))) := by ring
    _ ≤ 32 ^ k * Real.exp (-c * 32) * 1 := mul_le_mul_of_nonneg_left h4 (by positivity)
    _ = _ := by ring

lemma Hmono_le {l : ℝ} (hl : 32 ≤ l) : Hmono l ≤ Hmono 32 := by
  unfold Hmono
  have m0 := mono_le 3 (9 / 10) (by norm_num) (by norm_num) hl
  have m1 := mono_le 3 (3 / 4) (by norm_num) (by norm_num) hl
  have m2 := mono_le 3 (5 / 6) (by norm_num) (by norm_num) hl
  have m3 := mono_le 2 (2 / 3) (by norm_num) (by norm_num) hl
  have m4 := mono_le 2 (4 / 5) (by norm_num) (by norm_num) hl
  have m5 := mono_le 2 (1 / 8) (by norm_num) (by norm_num) hl
  have m6 := mono_le 4 (1 / 8) (by norm_num) (by norm_num) hl
  have m7 := mono_le 4 (1) (by norm_num) (by norm_num) hl
  have m8 := mono_le 3 (1) (by norm_num) (by norm_num) hl
  have m9 := mono_le 1 (1 / 2) (by norm_num) (by norm_num) hl
  have m10 := mono_le 4 (1 / 2) (by norm_num) (by norm_num) hl
  have m11 := mono_le 2 (5 / 8) (by norm_num) (by norm_num) hl
  have m12 := mono_le 1 (1) (by norm_num) (by norm_num) hl
  have m13 := mono_le 3 (1 / 2) (by norm_num) (by norm_num) hl
  have m14 := mono_le 2 (1 / 2) (by norm_num) (by norm_num) hl
  have m15 := mono_le 2 (1) (by norm_num) (by norm_num) hl
  linear_combination (1617125 / 5654862) * m12 + (341969335189 / 271433376000) * m15 + (37445 / 314159) * m8 + (31250 / 25446879) * m7 + (127087 / 5026544) * m9 + (23035869641 / 15707950000) * m14 + (79670857 / 1085733504) * m13 + (981125 / 542866752) * m10 + (10481 / 240000000) * m5 + (10481 / 384000000) * m6 + (4621 / 54000) * m3 + (5 / 81) * m1 + (4621 / 54000) * m4 + (10 / 243) * m2 + (1600397 / 3240000000) * m11 + (2 / 81) * m0

lemma Hmono_32 : Hmono 32 ≤ 1 := by
  have e0 : Real.exp (-(1 / 8) * 32) ≤ 457937 / 25000000 := by leancert
  have e1 : Real.exp (-(1 / 2) * 32) ≤ 225093 / 2000000000000 := by leancert
  have e2 : Real.exp (-(5 / 8) * 32) ≤ 25767 / 12500000000000 := by leancert
  have e3 : Real.exp (-(2 / 3) * 32) ≤ 2716843 / 5000000000000000 := by leancert
  have e4 : Real.exp (-(3 / 4) * 32) ≤ 3775513 / 100000000000000000 := by leancert
  have e5 : Real.exp (-(4 / 5) * 32) ≤ 1905657 / 250000000000000000 := by leancert
  have e6 : Real.exp (-(5 / 6) * 32) ≤ 2623357 / 1000000000000000000 := by leancert
  have e7 : Real.exp (-(9 / 10) * 32) ≤ 3107151 / 10000000000000000000 := by leancert
  have e8 : Real.exp (-(1) * 32) ≤ 79159 / 6250000000000000000 := by leancert
  unfold Hmono
  norm_num at *
  linarith

/-- **The tail**: `Gq ℓ ≤ 1` for `ℓ ≥ 32`. -/
theorem Gq_le_one_tail {l : ℝ} (hl : 32 ≤ l) : Gq l ≤ 1 :=
  (Gq_le_Hnested hl).trans ((Hnested_eq (by linarith)).le.trans ((Hmono_le hl).trans Hmono_32))

/-! ### The range `16.12 ≤ ℓ ≤ 32`: LeanCert kernel-checked blocks (generated from e3c/blocks.txt) -/

theorem blk0 : ∀ l ∈ Set.Icc (403 / 25 : ℝ) (831 / 50),
    l ^ 2 / (162 / 10) * ((4 / l ^ 2 * Real.exp (4 / l ^ 2))
  + (Real.exp (1 / 2) + l + 4 / l ^ 2) * Real.exp (-l)
  + (1 / (314159 / 100000)) * (2 * Real.exp ((4 / l ^ 2 - l) / 2) * (5849 / 1000)
      + (2 * Real.exp ((4 / l ^ 2 - l) / 2) + 2 * Real.exp (-l)) * ((5849 / 1000) * Real.log (8 * l) + Real.log (8 * l) ^ 2 / 2)
      + ((3 / 2 + 15 / 16 * l ^ 2) * Real.exp ((4 / l ^ 2 - l) / 2) + 17 * Real.exp (-l)) * ((5849 / 1000) + Real.log (8 * l) + 1) / (8 * l))
  + (2 * Real.exp ((4 / l ^ 2 - l) / 2) + 2 * Real.exp (-l)) * (9294 / 1000)
  + ((3 / 2 + 15 / 16 * l ^ 2) * Real.exp ((375 / 1000) * (l + 4 / l ^ 2) + (4 / l ^ 2 - l) / 2)
      + 17 * Real.exp ((375 / 1000) * (l + 4 / l ^ 2) - l)) * (47 / 100000)
  + (13863 / 10000) * Real.exp (-l / 2) + l * Real.exp (-(3 / 4) * l)
  + (13863 / 10000) * Real.exp (-(2 / 3) * l) + (2 / 3) * l * Real.exp (-(5 / 6) * l)
  + (13863 / 10000) * Real.exp (-(4 / 5) * l) + (2 / 5) * l * Real.exp (-(9 / 10) * l)) ≤ 1 := by
  certify_bound 20 (trust := kernel)

theorem blk1 : ∀ l ∈ Set.Icc (831 / 50 : ℝ) (1737 / 100),
    l ^ 2 / (162 / 10) * ((4 / l ^ 2 * Real.exp (4 / l ^ 2))
  + (Real.exp (1 / 2) + l + 4 / l ^ 2) * Real.exp (-l)
  + (1 / (314159 / 100000)) * (2 * Real.exp ((4 / l ^ 2 - l) / 2) * (5849 / 1000)
      + (2 * Real.exp ((4 / l ^ 2 - l) / 2) + 2 * Real.exp (-l)) * ((5849 / 1000) * Real.log (8 * l) + Real.log (8 * l) ^ 2 / 2)
      + ((3 / 2 + 15 / 16 * l ^ 2) * Real.exp ((4 / l ^ 2 - l) / 2) + 17 * Real.exp (-l)) * ((5849 / 1000) + Real.log (8 * l) + 1) / (8 * l))
  + (2 * Real.exp ((4 / l ^ 2 - l) / 2) + 2 * Real.exp (-l)) * (9294 / 1000)
  + ((3 / 2 + 15 / 16 * l ^ 2) * Real.exp ((375 / 1000) * (l + 4 / l ^ 2) + (4 / l ^ 2 - l) / 2)
      + 17 * Real.exp ((375 / 1000) * (l + 4 / l ^ 2) - l)) * (47 / 100000)
  + (13863 / 10000) * Real.exp (-l / 2) + l * Real.exp (-(3 / 4) * l)
  + (13863 / 10000) * Real.exp (-(2 / 3) * l) + (2 / 3) * l * Real.exp (-(5 / 6) * l)
  + (13863 / 10000) * Real.exp (-(4 / 5) * l) + (2 / 5) * l * Real.exp (-(9 / 10) * l)) ≤ 1 := by
  certify_bound 20 (trust := kernel)

theorem blk2 : ∀ l ∈ Set.Icc (1737 / 100 : ℝ) (7173 / 400),
    l ^ 2 / (162 / 10) * ((4 / l ^ 2 * Real.exp (4 / l ^ 2))
  + (Real.exp (1 / 2) + l + 4 / l ^ 2) * Real.exp (-l)
  + (1 / (314159 / 100000)) * (2 * Real.exp ((4 / l ^ 2 - l) / 2) * (5849 / 1000)
      + (2 * Real.exp ((4 / l ^ 2 - l) / 2) + 2 * Real.exp (-l)) * ((5849 / 1000) * Real.log (8 * l) + Real.log (8 * l) ^ 2 / 2)
      + ((3 / 2 + 15 / 16 * l ^ 2) * Real.exp ((4 / l ^ 2 - l) / 2) + 17 * Real.exp (-l)) * ((5849 / 1000) + Real.log (8 * l) + 1) / (8 * l))
  + (2 * Real.exp ((4 / l ^ 2 - l) / 2) + 2 * Real.exp (-l)) * (9294 / 1000)
  + ((3 / 2 + 15 / 16 * l ^ 2) * Real.exp ((375 / 1000) * (l + 4 / l ^ 2) + (4 / l ^ 2 - l) / 2)
      + 17 * Real.exp ((375 / 1000) * (l + 4 / l ^ 2) - l)) * (47 / 100000)
  + (13863 / 10000) * Real.exp (-l / 2) + l * Real.exp (-(3 / 4) * l)
  + (13863 / 10000) * Real.exp (-(2 / 3) * l) + (2 / 3) * l * Real.exp (-(5 / 6) * l)
  + (13863 / 10000) * Real.exp (-(4 / 5) * l) + (2 / 5) * l * Real.exp (-(9 / 10) * l)) ≤ 1 := by
  certify_bound 20 (trust := kernel)

theorem blk3 : ∀ l ∈ Set.Icc (7173 / 400 : ℝ) (15021 / 800),
    l ^ 2 / (162 / 10) * ((4 / l ^ 2 * Real.exp (4 / l ^ 2))
  + (Real.exp (1 / 2) + l + 4 / l ^ 2) * Real.exp (-l)
  + (1 / (314159 / 100000)) * (2 * Real.exp ((4 / l ^ 2 - l) / 2) * (5849 / 1000)
      + (2 * Real.exp ((4 / l ^ 2 - l) / 2) + 2 * Real.exp (-l)) * ((5849 / 1000) * Real.log (8 * l) + Real.log (8 * l) ^ 2 / 2)
      + ((3 / 2 + 15 / 16 * l ^ 2) * Real.exp ((4 / l ^ 2 - l) / 2) + 17 * Real.exp (-l)) * ((5849 / 1000) + Real.log (8 * l) + 1) / (8 * l))
  + (2 * Real.exp ((4 / l ^ 2 - l) / 2) + 2 * Real.exp (-l)) * (9294 / 1000)
  + ((3 / 2 + 15 / 16 * l ^ 2) * Real.exp ((375 / 1000) * (l + 4 / l ^ 2) + (4 / l ^ 2 - l) / 2)
      + 17 * Real.exp ((375 / 1000) * (l + 4 / l ^ 2) - l)) * (47 / 100000)
  + (13863 / 10000) * Real.exp (-l / 2) + l * Real.exp (-(3 / 4) * l)
  + (13863 / 10000) * Real.exp (-(2 / 3) * l) + (2 / 3) * l * Real.exp (-(5 / 6) * l)
  + (13863 / 10000) * Real.exp (-(4 / 5) * l) + (2 / 5) * l * Real.exp (-(9 / 10) * l)) ≤ 1 := by
  certify_bound 20 (trust := kernel)

theorem blk4 : ∀ l ∈ Set.Icc (15021 / 800 : ℝ) (62109 / 3200),
    l ^ 2 / (162 / 10) * ((4 / l ^ 2 * Real.exp (4 / l ^ 2))
  + (Real.exp (1 / 2) + l + 4 / l ^ 2) * Real.exp (-l)
  + (1 / (314159 / 100000)) * (2 * Real.exp ((4 / l ^ 2 - l) / 2) * (5849 / 1000)
      + (2 * Real.exp ((4 / l ^ 2 - l) / 2) + 2 * Real.exp (-l)) * ((5849 / 1000) * Real.log (8 * l) + Real.log (8 * l) ^ 2 / 2)
      + ((3 / 2 + 15 / 16 * l ^ 2) * Real.exp ((4 / l ^ 2 - l) / 2) + 17 * Real.exp (-l)) * ((5849 / 1000) + Real.log (8 * l) + 1) / (8 * l))
  + (2 * Real.exp ((4 / l ^ 2 - l) / 2) + 2 * Real.exp (-l)) * (9294 / 1000)
  + ((3 / 2 + 15 / 16 * l ^ 2) * Real.exp ((375 / 1000) * (l + 4 / l ^ 2) + (4 / l ^ 2 - l) / 2)
      + 17 * Real.exp ((375 / 1000) * (l + 4 / l ^ 2) - l)) * (47 / 100000)
  + (13863 / 10000) * Real.exp (-l / 2) + l * Real.exp (-(3 / 4) * l)
  + (13863 / 10000) * Real.exp (-(2 / 3) * l) + (2 / 3) * l * Real.exp (-(5 / 6) * l)
  + (13863 / 10000) * Real.exp (-(4 / 5) * l) + (2 / 5) * l * Real.exp (-(9 / 10) * l)) ≤ 1 := by
  certify_bound 20 (trust := kernel)

theorem blk5 : ∀ l ∈ Set.Icc (62109 / 3200 : ℝ) (130293 / 6400),
    l ^ 2 / (162 / 10) * ((4 / l ^ 2 * Real.exp (4 / l ^ 2))
  + (Real.exp (1 / 2) + l + 4 / l ^ 2) * Real.exp (-l)
  + (1 / (314159 / 100000)) * (2 * Real.exp ((4 / l ^ 2 - l) / 2) * (5849 / 1000)
      + (2 * Real.exp ((4 / l ^ 2 - l) / 2) + 2 * Real.exp (-l)) * ((5849 / 1000) * Real.log (8 * l) + Real.log (8 * l) ^ 2 / 2)
      + ((3 / 2 + 15 / 16 * l ^ 2) * Real.exp ((4 / l ^ 2 - l) / 2) + 17 * Real.exp (-l)) * ((5849 / 1000) + Real.log (8 * l) + 1) / (8 * l))
  + (2 * Real.exp ((4 / l ^ 2 - l) / 2) + 2 * Real.exp (-l)) * (9294 / 1000)
  + ((3 / 2 + 15 / 16 * l ^ 2) * Real.exp ((375 / 1000) * (l + 4 / l ^ 2) + (4 / l ^ 2 - l) / 2)
      + 17 * Real.exp ((375 / 1000) * (l + 4 / l ^ 2) - l)) * (47 / 100000)
  + (13863 / 10000) * Real.exp (-l / 2) + l * Real.exp (-(3 / 4) * l)
  + (13863 / 10000) * Real.exp (-(2 / 3) * l) + (2 / 3) * l * Real.exp (-(5 / 6) * l)
  + (13863 / 10000) * Real.exp (-(4 / 5) * l) + (2 / 5) * l * Real.exp (-(9 / 10) * l)) ≤ 1 := by
  certify_bound 20 (trust := kernel)

theorem blk6 : ∀ l ∈ Set.Icc (130293 / 6400 : ℝ) (539397 / 25600),
    l ^ 2 / (162 / 10) * ((4 / l ^ 2 * Real.exp (4 / l ^ 2))
  + (Real.exp (1 / 2) + l + 4 / l ^ 2) * Real.exp (-l)
  + (1 / (314159 / 100000)) * (2 * Real.exp ((4 / l ^ 2 - l) / 2) * (5849 / 1000)
      + (2 * Real.exp ((4 / l ^ 2 - l) / 2) + 2 * Real.exp (-l)) * ((5849 / 1000) * Real.log (8 * l) + Real.log (8 * l) ^ 2 / 2)
      + ((3 / 2 + 15 / 16 * l ^ 2) * Real.exp ((4 / l ^ 2 - l) / 2) + 17 * Real.exp (-l)) * ((5849 / 1000) + Real.log (8 * l) + 1) / (8 * l))
  + (2 * Real.exp ((4 / l ^ 2 - l) / 2) + 2 * Real.exp (-l)) * (9294 / 1000)
  + ((3 / 2 + 15 / 16 * l ^ 2) * Real.exp ((375 / 1000) * (l + 4 / l ^ 2) + (4 / l ^ 2 - l) / 2)
      + 17 * Real.exp ((375 / 1000) * (l + 4 / l ^ 2) - l)) * (47 / 100000)
  + (13863 / 10000) * Real.exp (-l / 2) + l * Real.exp (-(3 / 4) * l)
  + (13863 / 10000) * Real.exp (-(2 / 3) * l) + (2 / 3) * l * Real.exp (-(5 / 6) * l)
  + (13863 / 10000) * Real.exp (-(4 / 5) * l) + (2 / 5) * l * Real.exp (-(9 / 10) * l)) ≤ 1 := by
  certify_bound 20 (trust := kernel)

theorem blk7 : ∀ l ∈ Set.Icc (539397 / 25600 : ℝ) (2212263 / 102400),
    l ^ 2 / (162 / 10) * ((4 / l ^ 2 * Real.exp (4 / l ^ 2))
  + (Real.exp (1 / 2) + l + 4 / l ^ 2) * Real.exp (-l)
  + (1 / (314159 / 100000)) * (2 * Real.exp ((4 / l ^ 2 - l) / 2) * (5849 / 1000)
      + (2 * Real.exp ((4 / l ^ 2 - l) / 2) + 2 * Real.exp (-l)) * ((5849 / 1000) * Real.log (8 * l) + Real.log (8 * l) ^ 2 / 2)
      + ((3 / 2 + 15 / 16 * l ^ 2) * Real.exp ((4 / l ^ 2 - l) / 2) + 17 * Real.exp (-l)) * ((5849 / 1000) + Real.log (8 * l) + 1) / (8 * l))
  + (2 * Real.exp ((4 / l ^ 2 - l) / 2) + 2 * Real.exp (-l)) * (9294 / 1000)
  + ((3 / 2 + 15 / 16 * l ^ 2) * Real.exp ((375 / 1000) * (l + 4 / l ^ 2) + (4 / l ^ 2 - l) / 2)
      + 17 * Real.exp ((375 / 1000) * (l + 4 / l ^ 2) - l)) * (47 / 100000)
  + (13863 / 10000) * Real.exp (-l / 2) + l * Real.exp (-(3 / 4) * l)
  + (13863 / 10000) * Real.exp (-(2 / 3) * l) + (2 / 3) * l * Real.exp (-(5 / 6) * l)
  + (13863 / 10000) * Real.exp (-(4 / 5) * l) + (2 / 5) * l * Real.exp (-(9 / 10) * l)) ≤ 1 := by
  certify_bound 20 (trust := kernel)

theorem blk8 : ∀ l ∈ Set.Icc (2212263 / 102400 : ℝ) (4588551 / 204800),
    l ^ 2 / (162 / 10) * ((4 / l ^ 2 * Real.exp (4 / l ^ 2))
  + (Real.exp (1 / 2) + l + 4 / l ^ 2) * Real.exp (-l)
  + (1 / (314159 / 100000)) * (2 * Real.exp ((4 / l ^ 2 - l) / 2) * (5849 / 1000)
      + (2 * Real.exp ((4 / l ^ 2 - l) / 2) + 2 * Real.exp (-l)) * ((5849 / 1000) * Real.log (8 * l) + Real.log (8 * l) ^ 2 / 2)
      + ((3 / 2 + 15 / 16 * l ^ 2) * Real.exp ((4 / l ^ 2 - l) / 2) + 17 * Real.exp (-l)) * ((5849 / 1000) + Real.log (8 * l) + 1) / (8 * l))
  + (2 * Real.exp ((4 / l ^ 2 - l) / 2) + 2 * Real.exp (-l)) * (9294 / 1000)
  + ((3 / 2 + 15 / 16 * l ^ 2) * Real.exp ((375 / 1000) * (l + 4 / l ^ 2) + (4 / l ^ 2 - l) / 2)
      + 17 * Real.exp ((375 / 1000) * (l + 4 / l ^ 2) - l)) * (47 / 100000)
  + (13863 / 10000) * Real.exp (-l / 2) + l * Real.exp (-(3 / 4) * l)
  + (13863 / 10000) * Real.exp (-(2 / 3) * l) + (2 / 3) * l * Real.exp (-(5 / 6) * l)
  + (13863 / 10000) * Real.exp (-(4 / 5) * l) + (2 / 5) * l * Real.exp (-(9 / 10) * l)) ≤ 1 := by
  certify_bound 20 (trust := kernel)

theorem blk9 : ∀ l ∈ Set.Icc (4588551 / 204800 : ℝ) (18846279 / 819200),
    l ^ 2 / (162 / 10) * ((4 / l ^ 2 * Real.exp (4 / l ^ 2))
  + (Real.exp (1 / 2) + l + 4 / l ^ 2) * Real.exp (-l)
  + (1 / (314159 / 100000)) * (2 * Real.exp ((4 / l ^ 2 - l) / 2) * (5849 / 1000)
      + (2 * Real.exp ((4 / l ^ 2 - l) / 2) + 2 * Real.exp (-l)) * ((5849 / 1000) * Real.log (8 * l) + Real.log (8 * l) ^ 2 / 2)
      + ((3 / 2 + 15 / 16 * l ^ 2) * Real.exp ((4 / l ^ 2 - l) / 2) + 17 * Real.exp (-l)) * ((5849 / 1000) + Real.log (8 * l) + 1) / (8 * l))
  + (2 * Real.exp ((4 / l ^ 2 - l) / 2) + 2 * Real.exp (-l)) * (9294 / 1000)
  + ((3 / 2 + 15 / 16 * l ^ 2) * Real.exp ((375 / 1000) * (l + 4 / l ^ 2) + (4 / l ^ 2 - l) / 2)
      + 17 * Real.exp ((375 / 1000) * (l + 4 / l ^ 2) - l)) * (47 / 100000)
  + (13863 / 10000) * Real.exp (-l / 2) + l * Real.exp (-(3 / 4) * l)
  + (13863 / 10000) * Real.exp (-(2 / 3) * l) + (2 / 3) * l * Real.exp (-(5 / 6) * l)
  + (13863 / 10000) * Real.exp (-(4 / 5) * l) + (2 / 5) * l * Real.exp (-(9 / 10) * l)) ≤ 1 := by
  certify_bound 20 (trust := kernel)

theorem blk10 : ∀ l ∈ Set.Icc (18846279 / 819200 : ℝ) (76861341 / 3276800),
    l ^ 2 / (162 / 10) * ((4 / l ^ 2 * Real.exp (4 / l ^ 2))
  + (Real.exp (1 / 2) + l + 4 / l ^ 2) * Real.exp (-l)
  + (1 / (314159 / 100000)) * (2 * Real.exp ((4 / l ^ 2 - l) / 2) * (5849 / 1000)
      + (2 * Real.exp ((4 / l ^ 2 - l) / 2) + 2 * Real.exp (-l)) * ((5849 / 1000) * Real.log (8 * l) + Real.log (8 * l) ^ 2 / 2)
      + ((3 / 2 + 15 / 16 * l ^ 2) * Real.exp ((4 / l ^ 2 - l) / 2) + 17 * Real.exp (-l)) * ((5849 / 1000) + Real.log (8 * l) + 1) / (8 * l))
  + (2 * Real.exp ((4 / l ^ 2 - l) / 2) + 2 * Real.exp (-l)) * (9294 / 1000)
  + ((3 / 2 + 15 / 16 * l ^ 2) * Real.exp ((375 / 1000) * (l + 4 / l ^ 2) + (4 / l ^ 2 - l) / 2)
      + 17 * Real.exp ((375 / 1000) * (l + 4 / l ^ 2) - l)) * (47 / 100000)
  + (13863 / 10000) * Real.exp (-l / 2) + l * Real.exp (-(3 / 4) * l)
  + (13863 / 10000) * Real.exp (-(2 / 3) * l) + (2 / 3) * l * Real.exp (-(5 / 6) * l)
  + (13863 / 10000) * Real.exp (-(4 / 5) * l) + (2 / 5) * l * Real.exp (-(9 / 10) * l)) ≤ 1 := by
  certify_bound 20 (trust := kernel)

theorem blk11 : ∀ l ∈ Set.Icc (76861341 / 3276800 : ℝ) (158151357 / 6553600),
    l ^ 2 / (162 / 10) * ((4 / l ^ 2 * Real.exp (4 / l ^ 2))
  + (Real.exp (1 / 2) + l + 4 / l ^ 2) * Real.exp (-l)
  + (1 / (314159 / 100000)) * (2 * Real.exp ((4 / l ^ 2 - l) / 2) * (5849 / 1000)
      + (2 * Real.exp ((4 / l ^ 2 - l) / 2) + 2 * Real.exp (-l)) * ((5849 / 1000) * Real.log (8 * l) + Real.log (8 * l) ^ 2 / 2)
      + ((3 / 2 + 15 / 16 * l ^ 2) * Real.exp ((4 / l ^ 2 - l) / 2) + 17 * Real.exp (-l)) * ((5849 / 1000) + Real.log (8 * l) + 1) / (8 * l))
  + (2 * Real.exp ((4 / l ^ 2 - l) / 2) + 2 * Real.exp (-l)) * (9294 / 1000)
  + ((3 / 2 + 15 / 16 * l ^ 2) * Real.exp ((375 / 1000) * (l + 4 / l ^ 2) + (4 / l ^ 2 - l) / 2)
      + 17 * Real.exp ((375 / 1000) * (l + 4 / l ^ 2) - l)) * (47 / 100000)
  + (13863 / 10000) * Real.exp (-l / 2) + l * Real.exp (-(3 / 4) * l)
  + (13863 / 10000) * Real.exp (-(2 / 3) * l) + (2 / 3) * l * Real.exp (-(5 / 6) * l)
  + (13863 / 10000) * Real.exp (-(4 / 5) * l) + (2 / 5) * l * Real.exp (-(9 / 10) * l)) ≤ 1 := by
  certify_bound 20 (trust := kernel)

theorem blk12 : ∀ l ∈ Set.Icc (158151357 / 6553600 : ℝ) (645891453 / 26214400),
    l ^ 2 / (162 / 10) * ((4 / l ^ 2 * Real.exp (4 / l ^ 2))
  + (Real.exp (1 / 2) + l + 4 / l ^ 2) * Real.exp (-l)
  + (1 / (314159 / 100000)) * (2 * Real.exp ((4 / l ^ 2 - l) / 2) * (5849 / 1000)
      + (2 * Real.exp ((4 / l ^ 2 - l) / 2) + 2 * Real.exp (-l)) * ((5849 / 1000) * Real.log (8 * l) + Real.log (8 * l) ^ 2 / 2)
      + ((3 / 2 + 15 / 16 * l ^ 2) * Real.exp ((4 / l ^ 2 - l) / 2) + 17 * Real.exp (-l)) * ((5849 / 1000) + Real.log (8 * l) + 1) / (8 * l))
  + (2 * Real.exp ((4 / l ^ 2 - l) / 2) + 2 * Real.exp (-l)) * (9294 / 1000)
  + ((3 / 2 + 15 / 16 * l ^ 2) * Real.exp ((375 / 1000) * (l + 4 / l ^ 2) + (4 / l ^ 2 - l) / 2)
      + 17 * Real.exp ((375 / 1000) * (l + 4 / l ^ 2) - l)) * (47 / 100000)
  + (13863 / 10000) * Real.exp (-l / 2) + l * Real.exp (-(3 / 4) * l)
  + (13863 / 10000) * Real.exp (-(2 / 3) * l) + (2 / 3) * l * Real.exp (-(5 / 6) * l)
  + (13863 / 10000) * Real.exp (-(4 / 5) * l) + (2 / 5) * l * Real.exp (-(9 / 10) * l)) ≤ 1 := by
  certify_bound 20 (trust := kernel)

theorem blk13 : ∀ l ∈ Set.Icc (645891453 / 26214400 : ℝ) (1331640981 / 52428800),
    l ^ 2 / (162 / 10) * ((4 / l ^ 2 * Real.exp (4 / l ^ 2))
  + (Real.exp (1 / 2) + l + 4 / l ^ 2) * Real.exp (-l)
  + (1 / (314159 / 100000)) * (2 * Real.exp ((4 / l ^ 2 - l) / 2) * (5849 / 1000)
      + (2 * Real.exp ((4 / l ^ 2 - l) / 2) + 2 * Real.exp (-l)) * ((5849 / 1000) * Real.log (8 * l) + Real.log (8 * l) ^ 2 / 2)
      + ((3 / 2 + 15 / 16 * l ^ 2) * Real.exp ((4 / l ^ 2 - l) / 2) + 17 * Real.exp (-l)) * ((5849 / 1000) + Real.log (8 * l) + 1) / (8 * l))
  + (2 * Real.exp ((4 / l ^ 2 - l) / 2) + 2 * Real.exp (-l)) * (9294 / 1000)
  + ((3 / 2 + 15 / 16 * l ^ 2) * Real.exp ((375 / 1000) * (l + 4 / l ^ 2) + (4 / l ^ 2 - l) / 2)
      + 17 * Real.exp ((375 / 1000) * (l + 4 / l ^ 2) - l)) * (47 / 100000)
  + (13863 / 10000) * Real.exp (-l / 2) + l * Real.exp (-(3 / 4) * l)
  + (13863 / 10000) * Real.exp (-(2 / 3) * l) + (2 / 3) * l * Real.exp (-(5 / 6) * l)
  + (13863 / 10000) * Real.exp (-(4 / 5) * l) + (2 / 5) * l * Real.exp (-(9 / 10) * l)) ≤ 1 := by
  certify_bound 20 (trust := kernel)

theorem blk14 : ∀ l ∈ Set.Icc (1331640981 / 52428800 : ℝ) (5446138149 / 209715200),
    l ^ 2 / (162 / 10) * ((4 / l ^ 2 * Real.exp (4 / l ^ 2))
  + (Real.exp (1 / 2) + l + 4 / l ^ 2) * Real.exp (-l)
  + (1 / (314159 / 100000)) * (2 * Real.exp ((4 / l ^ 2 - l) / 2) * (5849 / 1000)
      + (2 * Real.exp ((4 / l ^ 2 - l) / 2) + 2 * Real.exp (-l)) * ((5849 / 1000) * Real.log (8 * l) + Real.log (8 * l) ^ 2 / 2)
      + ((3 / 2 + 15 / 16 * l ^ 2) * Real.exp ((4 / l ^ 2 - l) / 2) + 17 * Real.exp (-l)) * ((5849 / 1000) + Real.log (8 * l) + 1) / (8 * l))
  + (2 * Real.exp ((4 / l ^ 2 - l) / 2) + 2 * Real.exp (-l)) * (9294 / 1000)
  + ((3 / 2 + 15 / 16 * l ^ 2) * Real.exp ((375 / 1000) * (l + 4 / l ^ 2) + (4 / l ^ 2 - l) / 2)
      + 17 * Real.exp ((375 / 1000) * (l + 4 / l ^ 2) - l)) * (47 / 100000)
  + (13863 / 10000) * Real.exp (-l / 2) + l * Real.exp (-(3 / 4) * l)
  + (13863 / 10000) * Real.exp (-(2 / 3) * l) + (2 / 3) * l * Real.exp (-(5 / 6) * l)
  + (13863 / 10000) * Real.exp (-(4 / 5) * l) + (2 / 5) * l * Real.exp (-(9 / 10) * l)) ≤ 1 := by
  certify_bound 20 (trust := kernel)

theorem blk15 : ∀ l ∈ Set.Icc (5446138149 / 209715200 : ℝ) (22143275271 / 838860800),
    l ^ 2 / (162 / 10) * ((4 / l ^ 2 * Real.exp (4 / l ^ 2))
  + (Real.exp (1 / 2) + l + 4 / l ^ 2) * Real.exp (-l)
  + (1 / (314159 / 100000)) * (2 * Real.exp ((4 / l ^ 2 - l) / 2) * (5849 / 1000)
      + (2 * Real.exp ((4 / l ^ 2 - l) / 2) + 2 * Real.exp (-l)) * ((5849 / 1000) * Real.log (8 * l) + Real.log (8 * l) ^ 2 / 2)
      + ((3 / 2 + 15 / 16 * l ^ 2) * Real.exp ((4 / l ^ 2 - l) / 2) + 17 * Real.exp (-l)) * ((5849 / 1000) + Real.log (8 * l) + 1) / (8 * l))
  + (2 * Real.exp ((4 / l ^ 2 - l) / 2) + 2 * Real.exp (-l)) * (9294 / 1000)
  + ((3 / 2 + 15 / 16 * l ^ 2) * Real.exp ((375 / 1000) * (l + 4 / l ^ 2) + (4 / l ^ 2 - l) / 2)
      + 17 * Real.exp ((375 / 1000) * (l + 4 / l ^ 2) - l)) * (47 / 100000)
  + (13863 / 10000) * Real.exp (-l / 2) + l * Real.exp (-(3 / 4) * l)
  + (13863 / 10000) * Real.exp (-(2 / 3) * l) + (2 / 3) * l * Real.exp (-(5 / 6) * l)
  + (13863 / 10000) * Real.exp (-(4 / 5) * l) + (2 / 5) * l * Real.exp (-(9 / 10) * l)) ≤ 1 := by
  certify_bound 20 (trust := kernel)

theorem blk16 : ∀ l ∈ Set.Icc (22143275271 / 838860800 : ℝ) (45362718567 / 1677721600),
    l ^ 2 / (162 / 10) * ((4 / l ^ 2 * Real.exp (4 / l ^ 2))
  + (Real.exp (1 / 2) + l + 4 / l ^ 2) * Real.exp (-l)
  + (1 / (314159 / 100000)) * (2 * Real.exp ((4 / l ^ 2 - l) / 2) * (5849 / 1000)
      + (2 * Real.exp ((4 / l ^ 2 - l) / 2) + 2 * Real.exp (-l)) * ((5849 / 1000) * Real.log (8 * l) + Real.log (8 * l) ^ 2 / 2)
      + ((3 / 2 + 15 / 16 * l ^ 2) * Real.exp ((4 / l ^ 2 - l) / 2) + 17 * Real.exp (-l)) * ((5849 / 1000) + Real.log (8 * l) + 1) / (8 * l))
  + (2 * Real.exp ((4 / l ^ 2 - l) / 2) + 2 * Real.exp (-l)) * (9294 / 1000)
  + ((3 / 2 + 15 / 16 * l ^ 2) * Real.exp ((375 / 1000) * (l + 4 / l ^ 2) + (4 / l ^ 2 - l) / 2)
      + 17 * Real.exp ((375 / 1000) * (l + 4 / l ^ 2) - l)) * (47 / 100000)
  + (13863 / 10000) * Real.exp (-l / 2) + l * Real.exp (-(3 / 4) * l)
  + (13863 / 10000) * Real.exp (-(2 / 3) * l) + (2 / 3) * l * Real.exp (-(5 / 6) * l)
  + (13863 / 10000) * Real.exp (-(4 / 5) * l) + (2 / 5) * l * Real.exp (-(9 / 10) * l)) ≤ 1 := by
  certify_bound 20 (trust := kernel)

theorem blk17 : ∀ l ∈ Set.Icc (45362718567 / 1677721600 : ℝ) (184679378343 / 6710886400),
    l ^ 2 / (162 / 10) * ((4 / l ^ 2 * Real.exp (4 / l ^ 2))
  + (Real.exp (1 / 2) + l + 4 / l ^ 2) * Real.exp (-l)
  + (1 / (314159 / 100000)) * (2 * Real.exp ((4 / l ^ 2 - l) / 2) * (5849 / 1000)
      + (2 * Real.exp ((4 / l ^ 2 - l) / 2) + 2 * Real.exp (-l)) * ((5849 / 1000) * Real.log (8 * l) + Real.log (8 * l) ^ 2 / 2)
      + ((3 / 2 + 15 / 16 * l ^ 2) * Real.exp ((4 / l ^ 2 - l) / 2) + 17 * Real.exp (-l)) * ((5849 / 1000) + Real.log (8 * l) + 1) / (8 * l))
  + (2 * Real.exp ((4 / l ^ 2 - l) / 2) + 2 * Real.exp (-l)) * (9294 / 1000)
  + ((3 / 2 + 15 / 16 * l ^ 2) * Real.exp ((375 / 1000) * (l + 4 / l ^ 2) + (4 / l ^ 2 - l) / 2)
      + 17 * Real.exp ((375 / 1000) * (l + 4 / l ^ 2) - l)) * (47 / 100000)
  + (13863 / 10000) * Real.exp (-l / 2) + l * Real.exp (-(3 / 4) * l)
  + (13863 / 10000) * Real.exp (-(2 / 3) * l) + (2 / 3) * l * Real.exp (-(5 / 6) * l)
  + (13863 / 10000) * Real.exp (-(4 / 5) * l) + (2 / 5) * l * Real.exp (-(9 / 10) * l)) ≤ 1 := by
  certify_bound 20 (trust := kernel)

theorem blk18 : ∀ l ∈ Set.Icc (184679378343 / 6710886400 : ℝ) (379044268911 / 13421772800),
    l ^ 2 / (162 / 10) * ((4 / l ^ 2 * Real.exp (4 / l ^ 2))
  + (Real.exp (1 / 2) + l + 4 / l ^ 2) * Real.exp (-l)
  + (1 / (314159 / 100000)) * (2 * Real.exp ((4 / l ^ 2 - l) / 2) * (5849 / 1000)
      + (2 * Real.exp ((4 / l ^ 2 - l) / 2) + 2 * Real.exp (-l)) * ((5849 / 1000) * Real.log (8 * l) + Real.log (8 * l) ^ 2 / 2)
      + ((3 / 2 + 15 / 16 * l ^ 2) * Real.exp ((4 / l ^ 2 - l) / 2) + 17 * Real.exp (-l)) * ((5849 / 1000) + Real.log (8 * l) + 1) / (8 * l))
  + (2 * Real.exp ((4 / l ^ 2 - l) / 2) + 2 * Real.exp (-l)) * (9294 / 1000)
  + ((3 / 2 + 15 / 16 * l ^ 2) * Real.exp ((375 / 1000) * (l + 4 / l ^ 2) + (4 / l ^ 2 - l) / 2)
      + 17 * Real.exp ((375 / 1000) * (l + 4 / l ^ 2) - l)) * (47 / 100000)
  + (13863 / 10000) * Real.exp (-l / 2) + l * Real.exp (-(3 / 4) * l)
  + (13863 / 10000) * Real.exp (-(2 / 3) * l) + (2 / 3) * l * Real.exp (-(5 / 6) * l)
  + (13863 / 10000) * Real.exp (-(4 / 5) * l) + (2 / 5) * l * Real.exp (-(9 / 10) * l)) ≤ 1 := by
  certify_bound 20 (trust := kernel)

theorem blk19 : ∀ l ∈ Set.Icc (379044268911 / 13421772800 : ℝ) (1545233612319 / 53687091200),
    l ^ 2 / (162 / 10) * ((4 / l ^ 2 * Real.exp (4 / l ^ 2))
  + (Real.exp (1 / 2) + l + 4 / l ^ 2) * Real.exp (-l)
  + (1 / (314159 / 100000)) * (2 * Real.exp ((4 / l ^ 2 - l) / 2) * (5849 / 1000)
      + (2 * Real.exp ((4 / l ^ 2 - l) / 2) + 2 * Real.exp (-l)) * ((5849 / 1000) * Real.log (8 * l) + Real.log (8 * l) ^ 2 / 2)
      + ((3 / 2 + 15 / 16 * l ^ 2) * Real.exp ((4 / l ^ 2 - l) / 2) + 17 * Real.exp (-l)) * ((5849 / 1000) + Real.log (8 * l) + 1) / (8 * l))
  + (2 * Real.exp ((4 / l ^ 2 - l) / 2) + 2 * Real.exp (-l)) * (9294 / 1000)
  + ((3 / 2 + 15 / 16 * l ^ 2) * Real.exp ((375 / 1000) * (l + 4 / l ^ 2) + (4 / l ^ 2 - l) / 2)
      + 17 * Real.exp ((375 / 1000) * (l + 4 / l ^ 2) - l)) * (47 / 100000)
  + (13863 / 10000) * Real.exp (-l / 2) + l * Real.exp (-(3 / 4) * l)
  + (13863 / 10000) * Real.exp (-(2 / 3) * l) + (2 / 3) * l * Real.exp (-(5 / 6) * l)
  + (13863 / 10000) * Real.exp (-(4 / 5) * l) + (2 / 5) * l * Real.exp (-(9 / 10) * l)) ≤ 1 := by
  certify_bound 20 (trust := kernel)

theorem blk20 : ∀ l ∈ Set.Icc (1545233612319 / 53687091200 : ℝ) (6268104059301 / 214748364800),
    l ^ 2 / (162 / 10) * ((4 / l ^ 2 * Real.exp (4 / l ^ 2))
  + (Real.exp (1 / 2) + l + 4 / l ^ 2) * Real.exp (-l)
  + (1 / (314159 / 100000)) * (2 * Real.exp ((4 / l ^ 2 - l) / 2) * (5849 / 1000)
      + (2 * Real.exp ((4 / l ^ 2 - l) / 2) + 2 * Real.exp (-l)) * ((5849 / 1000) * Real.log (8 * l) + Real.log (8 * l) ^ 2 / 2)
      + ((3 / 2 + 15 / 16 * l ^ 2) * Real.exp ((4 / l ^ 2 - l) / 2) + 17 * Real.exp (-l)) * ((5849 / 1000) + Real.log (8 * l) + 1) / (8 * l))
  + (2 * Real.exp ((4 / l ^ 2 - l) / 2) + 2 * Real.exp (-l)) * (9294 / 1000)
  + ((3 / 2 + 15 / 16 * l ^ 2) * Real.exp ((375 / 1000) * (l + 4 / l ^ 2) + (4 / l ^ 2 - l) / 2)
      + 17 * Real.exp ((375 / 1000) * (l + 4 / l ^ 2) - l)) * (47 / 100000)
  + (13863 / 10000) * Real.exp (-l / 2) + l * Real.exp (-(3 / 4) * l)
  + (13863 / 10000) * Real.exp (-(2 / 3) * l) + (2 / 3) * l * Real.exp (-(5 / 6) * l)
  + (13863 / 10000) * Real.exp (-(4 / 5) * l) + (2 / 5) * l * Real.exp (-(9 / 10) * l)) ≤ 1 := by
  certify_bound 20 (trust := kernel)

theorem blk21 : ∀ l ∈ Set.Icc (6268104059301 / 214748364800 : ℝ) (12797716948677 / 429496729600),
    l ^ 2 / (162 / 10) * ((4 / l ^ 2 * Real.exp (4 / l ^ 2))
  + (Real.exp (1 / 2) + l + 4 / l ^ 2) * Real.exp (-l)
  + (1 / (314159 / 100000)) * (2 * Real.exp ((4 / l ^ 2 - l) / 2) * (5849 / 1000)
      + (2 * Real.exp ((4 / l ^ 2 - l) / 2) + 2 * Real.exp (-l)) * ((5849 / 1000) * Real.log (8 * l) + Real.log (8 * l) ^ 2 / 2)
      + ((3 / 2 + 15 / 16 * l ^ 2) * Real.exp ((4 / l ^ 2 - l) / 2) + 17 * Real.exp (-l)) * ((5849 / 1000) + Real.log (8 * l) + 1) / (8 * l))
  + (2 * Real.exp ((4 / l ^ 2 - l) / 2) + 2 * Real.exp (-l)) * (9294 / 1000)
  + ((3 / 2 + 15 / 16 * l ^ 2) * Real.exp ((375 / 1000) * (l + 4 / l ^ 2) + (4 / l ^ 2 - l) / 2)
      + 17 * Real.exp ((375 / 1000) * (l + 4 / l ^ 2) - l)) * (47 / 100000)
  + (13863 / 10000) * Real.exp (-l / 2) + l * Real.exp (-(3 / 4) * l)
  + (13863 / 10000) * Real.exp (-(2 / 3) * l) + (2 / 3) * l * Real.exp (-(5 / 6) * l)
  + (13863 / 10000) * Real.exp (-(4 / 5) * l) + (2 / 5) * l * Real.exp (-(9 / 10) * l)) ≤ 1 := by
  certify_bound 20 (trust := kernel)

theorem blk22 : ∀ l ∈ Set.Icc (12797716948677 / 429496729600 : ℝ) (51975394284933 / 1717986918400),
    l ^ 2 / (162 / 10) * ((4 / l ^ 2 * Real.exp (4 / l ^ 2))
  + (Real.exp (1 / 2) + l + 4 / l ^ 2) * Real.exp (-l)
  + (1 / (314159 / 100000)) * (2 * Real.exp ((4 / l ^ 2 - l) / 2) * (5849 / 1000)
      + (2 * Real.exp ((4 / l ^ 2 - l) / 2) + 2 * Real.exp (-l)) * ((5849 / 1000) * Real.log (8 * l) + Real.log (8 * l) ^ 2 / 2)
      + ((3 / 2 + 15 / 16 * l ^ 2) * Real.exp ((4 / l ^ 2 - l) / 2) + 17 * Real.exp (-l)) * ((5849 / 1000) + Real.log (8 * l) + 1) / (8 * l))
  + (2 * Real.exp ((4 / l ^ 2 - l) / 2) + 2 * Real.exp (-l)) * (9294 / 1000)
  + ((3 / 2 + 15 / 16 * l ^ 2) * Real.exp ((375 / 1000) * (l + 4 / l ^ 2) + (4 / l ^ 2 - l) / 2)
      + 17 * Real.exp ((375 / 1000) * (l + 4 / l ^ 2) - l)) * (47 / 100000)
  + (13863 / 10000) * Real.exp (-l / 2) + l * Real.exp (-(3 / 4) * l)
  + (13863 / 10000) * Real.exp (-(2 / 3) * l) + (2 / 3) * l * Real.exp (-(5 / 6) * l)
  + (13863 / 10000) * Real.exp (-(4 / 5) * l) + (2 / 5) * l * Real.exp (-(9 / 10) * l)) ≤ 1 := by
  certify_bound 20 (trust := kernel)

theorem blk23 : ∀ l ∈ Set.Icc (51975394284933 / 1717986918400 : ℝ) (106304368040541 / 3435973836800),
    l ^ 2 / (162 / 10) * ((4 / l ^ 2 * Real.exp (4 / l ^ 2))
  + (Real.exp (1 / 2) + l + 4 / l ^ 2) * Real.exp (-l)
  + (1 / (314159 / 100000)) * (2 * Real.exp ((4 / l ^ 2 - l) / 2) * (5849 / 1000)
      + (2 * Real.exp ((4 / l ^ 2 - l) / 2) + 2 * Real.exp (-l)) * ((5849 / 1000) * Real.log (8 * l) + Real.log (8 * l) ^ 2 / 2)
      + ((3 / 2 + 15 / 16 * l ^ 2) * Real.exp ((4 / l ^ 2 - l) / 2) + 17 * Real.exp (-l)) * ((5849 / 1000) + Real.log (8 * l) + 1) / (8 * l))
  + (2 * Real.exp ((4 / l ^ 2 - l) / 2) + 2 * Real.exp (-l)) * (9294 / 1000)
  + ((3 / 2 + 15 / 16 * l ^ 2) * Real.exp ((375 / 1000) * (l + 4 / l ^ 2) + (4 / l ^ 2 - l) / 2)
      + 17 * Real.exp ((375 / 1000) * (l + 4 / l ^ 2) - l)) * (47 / 100000)
  + (13863 / 10000) * Real.exp (-l / 2) + l * Real.exp (-(3 / 4) * l)
  + (13863 / 10000) * Real.exp (-(2 / 3) * l) + (2 / 3) * l * Real.exp (-(5 / 6) * l)
  + (13863 / 10000) * Real.exp (-(4 / 5) * l) + (2 / 5) * l * Real.exp (-(9 / 10) * l)) ≤ 1 := by
  certify_bound 20 (trust := kernel)

theorem blk24 : ∀ l ∈ Set.Icc (106304368040541 / 3435973836800 : ℝ) (432278210574189 / 13743895347200),
    l ^ 2 / (162 / 10) * ((4 / l ^ 2 * Real.exp (4 / l ^ 2))
  + (Real.exp (1 / 2) + l + 4 / l ^ 2) * Real.exp (-l)
  + (1 / (314159 / 100000)) * (2 * Real.exp ((4 / l ^ 2 - l) / 2) * (5849 / 1000)
      + (2 * Real.exp ((4 / l ^ 2 - l) / 2) + 2 * Real.exp (-l)) * ((5849 / 1000) * Real.log (8 * l) + Real.log (8 * l) ^ 2 / 2)
      + ((3 / 2 + 15 / 16 * l ^ 2) * Real.exp ((4 / l ^ 2 - l) / 2) + 17 * Real.exp (-l)) * ((5849 / 1000) + Real.log (8 * l) + 1) / (8 * l))
  + (2 * Real.exp ((4 / l ^ 2 - l) / 2) + 2 * Real.exp (-l)) * (9294 / 1000)
  + ((3 / 2 + 15 / 16 * l ^ 2) * Real.exp ((375 / 1000) * (l + 4 / l ^ 2) + (4 / l ^ 2 - l) / 2)
      + 17 * Real.exp ((375 / 1000) * (l + 4 / l ^ 2) - l)) * (47 / 100000)
  + (13863 / 10000) * Real.exp (-l / 2) + l * Real.exp (-(3 / 4) * l)
  + (13863 / 10000) * Real.exp (-(2 / 3) * l) + (2 / 3) * l * Real.exp (-(5 / 6) * l)
  + (13863 / 10000) * Real.exp (-(4 / 5) * l) + (2 / 5) * l * Real.exp (-(9 / 10) * l)) ≤ 1 := by
  certify_bound 20 (trust := kernel)

theorem blk25 : ∀ l ∈ Set.Icc (432278210574189 / 13743895347200 : ℝ) (32),
    l ^ 2 / (162 / 10) * ((4 / l ^ 2 * Real.exp (4 / l ^ 2))
  + (Real.exp (1 / 2) + l + 4 / l ^ 2) * Real.exp (-l)
  + (1 / (314159 / 100000)) * (2 * Real.exp ((4 / l ^ 2 - l) / 2) * (5849 / 1000)
      + (2 * Real.exp ((4 / l ^ 2 - l) / 2) + 2 * Real.exp (-l)) * ((5849 / 1000) * Real.log (8 * l) + Real.log (8 * l) ^ 2 / 2)
      + ((3 / 2 + 15 / 16 * l ^ 2) * Real.exp ((4 / l ^ 2 - l) / 2) + 17 * Real.exp (-l)) * ((5849 / 1000) + Real.log (8 * l) + 1) / (8 * l))
  + (2 * Real.exp ((4 / l ^ 2 - l) / 2) + 2 * Real.exp (-l)) * (9294 / 1000)
  + ((3 / 2 + 15 / 16 * l ^ 2) * Real.exp ((375 / 1000) * (l + 4 / l ^ 2) + (4 / l ^ 2 - l) / 2)
      + 17 * Real.exp ((375 / 1000) * (l + 4 / l ^ 2) - l)) * (47 / 100000)
  + (13863 / 10000) * Real.exp (-l / 2) + l * Real.exp (-(3 / 4) * l)
  + (13863 / 10000) * Real.exp (-(2 / 3) * l) + (2 / 3) * l * Real.exp (-(5 / 6) * l)
  + (13863 / 10000) * Real.exp (-(4 / 5) * l) + (2 / 5) * l * Real.exp (-(9 / 10) * l)) ≤ 1 := by
  certify_bound 20 (trust := kernel)

/-- `Gq ℓ ≤ 1` on `[16.12, 32]`, block by block. -/
theorem Gq_le_one_mid {l : ℝ} (h0 : (1612 / 100 : ℝ) ≤ l) (h1 : l ≤ 32) : Gq l ≤ 1 := by
  unfold Gq
  have h0' : (403 / 25 : ℝ) ≤ l := by linarith
  rcases le_or_gt l (831 / 50 : ℝ) with g0 | g0
  · exact blk0 l ⟨h0', g0⟩
  rcases le_or_gt l (1737 / 100 : ℝ) with g1 | g1
  · exact blk1 l ⟨g0.le, g1⟩
  rcases le_or_gt l (7173 / 400 : ℝ) with g2 | g2
  · exact blk2 l ⟨g1.le, g2⟩
  rcases le_or_gt l (15021 / 800 : ℝ) with g3 | g3
  · exact blk3 l ⟨g2.le, g3⟩
  rcases le_or_gt l (62109 / 3200 : ℝ) with g4 | g4
  · exact blk4 l ⟨g3.le, g4⟩
  rcases le_or_gt l (130293 / 6400 : ℝ) with g5 | g5
  · exact blk5 l ⟨g4.le, g5⟩
  rcases le_or_gt l (539397 / 25600 : ℝ) with g6 | g6
  · exact blk6 l ⟨g5.le, g6⟩
  rcases le_or_gt l (2212263 / 102400 : ℝ) with g7 | g7
  · exact blk7 l ⟨g6.le, g7⟩
  rcases le_or_gt l (4588551 / 204800 : ℝ) with g8 | g8
  · exact blk8 l ⟨g7.le, g8⟩
  rcases le_or_gt l (18846279 / 819200 : ℝ) with g9 | g9
  · exact blk9 l ⟨g8.le, g9⟩
  rcases le_or_gt l (76861341 / 3276800 : ℝ) with g10 | g10
  · exact blk10 l ⟨g9.le, g10⟩
  rcases le_or_gt l (158151357 / 6553600 : ℝ) with g11 | g11
  · exact blk11 l ⟨g10.le, g11⟩
  rcases le_or_gt l (645891453 / 26214400 : ℝ) with g12 | g12
  · exact blk12 l ⟨g11.le, g12⟩
  rcases le_or_gt l (1331640981 / 52428800 : ℝ) with g13 | g13
  · exact blk13 l ⟨g12.le, g13⟩
  rcases le_or_gt l (5446138149 / 209715200 : ℝ) with g14 | g14
  · exact blk14 l ⟨g13.le, g14⟩
  rcases le_or_gt l (22143275271 / 838860800 : ℝ) with g15 | g15
  · exact blk15 l ⟨g14.le, g15⟩
  rcases le_or_gt l (45362718567 / 1677721600 : ℝ) with g16 | g16
  · exact blk16 l ⟨g15.le, g16⟩
  rcases le_or_gt l (184679378343 / 6710886400 : ℝ) with g17 | g17
  · exact blk17 l ⟨g16.le, g17⟩
  rcases le_or_gt l (379044268911 / 13421772800 : ℝ) with g18 | g18
  · exact blk18 l ⟨g17.le, g18⟩
  rcases le_or_gt l (1545233612319 / 53687091200 : ℝ) with g19 | g19
  · exact blk19 l ⟨g18.le, g19⟩
  rcases le_or_gt l (6268104059301 / 214748364800 : ℝ) with g20 | g20
  · exact blk20 l ⟨g19.le, g20⟩
  rcases le_or_gt l (12797716948677 / 429496729600 : ℝ) with g21 | g21
  · exact blk21 l ⟨g20.le, g21⟩
  rcases le_or_gt l (51975394284933 / 1717986918400 : ℝ) with g22 | g22
  · exact blk22 l ⟨g21.le, g22⟩
  rcases le_or_gt l (106304368040541 / 3435973836800 : ℝ) with g23 | g23
  · exact blk23 l ⟨g22.le, g23⟩
  rcases le_or_gt l (432278210574189 / 13743895347200 : ℝ) with g24 | g24
  · exact blk24 l ⟨g23.le, g24⟩
  exact blk25 l ⟨g24.le, h1⟩

/-- **`Gq ℓ ≤ 1` for every `ℓ ≥ 16.12`.** -/
theorem Gq_le_one {l : ℝ} (hl : 1612 / 100 ≤ l) : Gq l ≤ 1 := by
  rcases le_or_gt l 32 with h | h
  · exact Gq_le_one_mid hl h
  · exact Gq_le_one_tail h.le

/-- **The Dusart-form θ bound from `x ≥ e^{16.12}` (≈ 1.0e7)**, given Liu's half-plane, `RHUpTo 12800` and the
certificate's count table: `|θ(x) − x| ≤ 16.2 x / log² x`. -/
theorem thetaDusart_Q (H : QuasiRH.LiuHalfPlane) (hT : PsiLowSum.RHUpTo 12800)
    (hC : RHUpToTable.CertLowTable) :
    MertensThirdTheta.ThetaDusart (162 / 10) (Real.exp (1612 / 100)) := by
  intro x hx
  have h := theta_le_Gq H hT hC hx
  have hx0 : 0 < x := lt_of_lt_of_le (Real.exp_pos _) hx
  have hℓ : 1612 / 100 ≤ Real.log x := by
    rw [← Real.log_exp (1612 / 100)]; exact Real.log_le_log (Real.exp_pos _) hx
  have hc : 0 ≤ 162 / 10 * x / Real.log x ^ 2 := by positivity
  calc |Chebyshev.theta x - x| ≤ 162 / 10 * x / Real.log x ^ 2 * Gq (Real.log x) := h
    _ ≤ 162 / 10 * x / Real.log x ^ 2 * 1 := mul_le_mul_of_nonneg_left (Gq_le_one hℓ) hc
    _ = 162 / 10 * x / Real.log x ^ 2 := mul_one _

end LeanClassics.ThetaBudgetQ
