import LeanClassics.Hecke.CTheta
import LeanClassics.Hecke.CoeffExtract
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Ring.InfiniteSum

/-!
# H-23 rung 5c: the transformation law of the harmonic theta series of one grid cell

For `λ, μ > 0` and shifts `a, b`, a cell of OpenAI's period grid is the set of points
`z(m, n) = λ (m + a) + i μ (n + b)` (`(m, n) ∈ ℤ²`; in use `λ = N`, `μ = √3 N`), with dual points
`ζ(m, n) = m / λ + i n / μ` and phases `e(m a + n b)`. For every `ℓ ∈ ℕ` let

  `Θ_ℓ(x) = ∑ z^ℓ e^{-π x |z|²}`,  `Θ̂_ℓ(y) = ∑ ζ^ℓ e^{-π y |ζ|²} e(m a + n b)`.

**Theorem** (`cellTheta_feq`): for `x > 0`, `(-π x)^ℓ Θ_ℓ(x) = (x λ μ)⁻¹ (i π)^ℓ Θ̂_ℓ(1/x)`,
i.e. `Θ_ℓ(x) = (λ μ)⁻¹ (-i)^ℓ x^{-1-ℓ} Θ̂_ℓ(1/x)`: weight `1 + ℓ`.

Proof (plan in `SCOPE_RUNG5.md`): the generating function `G(t) = ∑ e^{-π x |z|²} e^{-π x z t}` is the product
of two one-dimensional series of rung 5a (`ctheta_feq`) with linear terms `c₁ = -π x λ t`, `c₂ = -π i x μ t`; the
two Gaussian factors `e^{c₁²/(4π x λ²)}`, `e^{c₂²/(4π x μ²)}` cancel, so
`G(t) = (x λ μ)⁻¹ ∑ e^{-π |ζ|²/x} e(m a + n b) e^{i π ζ t}` for every complex `t`; the `ℓ`-th derivative at `t = 0`
(rung 5b, `iteratedDeriv_tsum_coeff_zero`) of the two sides is the theorem.
-/

namespace HeckeInfType

open Complex

noncomputable section

/-- A point of the cell: `λ (m + a) + i μ (n + b)`. -/
def cellZ (lam mu a b : ℝ) (mn : ℤ × ℤ) : ℂ := lam * ((mn.1 : ℂ) + a) + I * (mu * ((mn.2 : ℂ) + b))

/-- A dual point: `m / λ + i n / μ`. -/
def cellZeta (lam mu : ℝ) (mn : ℤ × ℤ) : ℂ := (mn.1 : ℂ) / lam + I * ((mn.2 : ℂ) / mu)

/-- `e^{-π x |z|²}` (as `e^{-π x (λ² (m+a)² + μ² (n+b)²)}`). -/
def cellGauss (lam mu a b x : ℝ) (mn : ℤ × ℤ) : ℂ :=
  cexp (-Real.pi * x * ((lam : ℂ) ^ 2 * ((mn.1 : ℂ) + a) ^ 2 + (mu : ℂ) ^ 2 * ((mn.2 : ℂ) + b) ^ 2))

/-- `e^{-π y |ζ|²} e(m a + n b)`. -/
def cellDualGauss (lam mu a b y : ℝ) (mn : ℤ × ℤ) : ℂ :=
  cexp (-Real.pi * y * ((mn.1 : ℂ) ^ 2 / (lam : ℂ) ^ 2 + (mn.2 : ℂ) ^ 2 / (mu : ℂ) ^ 2) +
    2 * Real.pi * I * ((mn.1 : ℂ) * a + (mn.2 : ℂ) * b))

/-- `Θ_ℓ(x) = ∑ z^ℓ e^{-π x |z|²}`. -/
def cellTheta (lam mu a b : ℝ) (l : ℕ) (x : ℝ) : ℂ := ∑' mn, cellZ lam mu a b mn ^ l * cellGauss lam mu a b x mn

/-- `Θ̂_ℓ(y) = ∑ ζ^ℓ e^{-π y |ζ|²} e(m a + n b)`. -/
def cellThetaHat (lam mu a b : ℝ) (l : ℕ) (y : ℝ) : ℂ :=
  ∑' mn, cellZeta lam mu mn ^ l * cellDualGauss lam mu a b y mn

/-! ## One-dimensional norms -/

lemma norm_cthetaTerm_real (a u s : ℝ) (n : ℤ) :
    ‖cthetaTerm a u (s : ℂ) n‖ = Real.exp (-Real.pi * u * ((n : ℝ) + a) ^ 2 + s * ((n : ℝ) + a)) := by
  rw [cthetaTerm, Complex.norm_exp]
  congr 1
  have : (-Real.pi * u * ((n : ℂ) + a) ^ 2 + (s : ℂ) * ((n : ℂ) + a)) =
      ((-Real.pi * u * ((n : ℝ) + a) ^ 2 + s * ((n : ℝ) + a) : ℝ) : ℂ) := by push_cast; ring
  rw [this, Complex.ofReal_re]

lemma summable_norm_cthetaTerm (a : ℝ) {u : ℝ} (hu : 0 < u) (c : ℂ) :
    Summable fun n => ‖cthetaTerm a u c n‖ :=
  summable_norm_iff.mpr (summable_cthetaTerm a hu c)

lemma summable_norm_cthetaDualTerm (a : ℝ) {u : ℝ} (hu : 0 < u) (c : ℂ) :
    Summable fun n => ‖cthetaDualTerm a u c n‖ :=
  summable_norm_iff.mpr (summable_cthetaDualTerm a hu c)

/-- `e^{-π u t² + s |t|} ≤ e^{-π u t² + s t} + e^{-π u t² - s t}`. -/
lemma exp_abs_le (u s t : ℝ) :
    Real.exp (-Real.pi * u * t ^ 2 + s * |t|) ≤
      Real.exp (-Real.pi * u * t ^ 2 + s * t) + Real.exp (-Real.pi * u * t ^ 2 + (-s) * t) := by
  rcases le_total 0 t with ht | ht
  · rw [abs_of_nonneg ht]; linarith [Real.exp_pos (-Real.pi * u * t ^ 2 + (-s) * t)]
  · rw [abs_of_nonpos ht]
    have : s * -t = (-s) * t := by ring
    rw [this]; linarith [Real.exp_pos (-Real.pi * u * t ^ 2 + s * t)]

/-- The one-dimensional majorant `‖e^{-π u (n+a)² + s(n+a)}‖ + ‖e^{-π u (n+a)² - s(n+a)}‖`, summable. -/
def majo (a u s : ℝ) (n : ℤ) : ℝ := ‖cthetaTerm a u (s : ℂ) n‖ + ‖cthetaTerm a u ((-s : ℝ) : ℂ) n‖

lemma summable_majo (a : ℝ) {u : ℝ} (hu : 0 < u) (s : ℝ) : Summable (majo a u s) :=
  (summable_norm_cthetaTerm a hu _).add (summable_norm_cthetaTerm a hu _)

lemma majo_nonneg (a u s : ℝ) (n : ℤ) : 0 ≤ majo a u s n :=
  add_nonneg (norm_nonneg _) (norm_nonneg _)

lemma exp_abs_le_majo (a u s : ℝ) (n : ℤ) :
    Real.exp (-Real.pi * u * ((n : ℝ) + a) ^ 2 + s * |(n : ℝ) + a|) ≤ majo a u s n := by
  rw [majo, norm_cthetaTerm_real, norm_cthetaTerm_real]
  exact exp_abs_le u s _

/-! ## The generating function: both sides as products of one-dimensional series -/

lemma cell_term_factor (lam mu a b x : ℝ) (t : ℂ) (mn : ℤ × ℤ) :
    cthetaTerm a (x * lam ^ 2) (-Real.pi * x * lam * t) mn.1 *
        cthetaTerm b (x * mu ^ 2) (-Real.pi * I * x * mu * t) mn.2 =
      cellGauss lam mu a b x mn * cexp (-Real.pi * x * cellZ lam mu a b mn * t) := by
  rw [cthetaTerm, cthetaTerm, cellGauss, cellZ, ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  push_cast
  ring

lemma cell_dual_factor (lam mu a b x : ℝ) (hlam : 0 < lam) (hmu : 0 < mu) (hx : 0 < x) (t : ℂ)
    (mn : ℤ × ℤ) :
    cthetaDualTerm a (x * lam ^ 2) (-Real.pi * x * lam * t) mn.1 *
        cthetaDualTerm b (x * mu ^ 2) (-Real.pi * I * x * mu * t) mn.2 =
      cellDualGauss lam mu a b x⁻¹ mn * cexp (I * Real.pi * cellZeta lam mu mn * t) := by
  have hl : (lam : ℂ) ≠ 0 := ofReal_ne_zero.mpr hlam.ne'
  have hm : (mu : ℂ) ≠ 0 := ofReal_ne_zero.mpr hmu.ne'
  have hx' : (x : ℂ) ≠ 0 := ofReal_ne_zero.mpr hx.ne'
  rw [cthetaDualTerm, cthetaDualTerm, cellDualGauss, cellZeta, ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  push_cast
  field_simp
  ring_nf

lemma gauss_factor_cancel (lam mu x : ℝ) (hlam : 0 < lam) (hmu : 0 < mu) (hx : 0 < x) (t : ℂ) :
    cexp ((-Real.pi * x * lam * t) ^ 2 / (4 * Real.pi * ((x * lam ^ 2 : ℝ) : ℂ))) *
        cexp ((-Real.pi * I * x * mu * t) ^ 2 / (4 * Real.pi * ((x * mu ^ 2 : ℝ) : ℂ))) = 1 := by
  have hl : (lam : ℂ) ≠ 0 := ofReal_ne_zero.mpr hlam.ne'
  have hm : (mu : ℂ) ≠ 0 := ofReal_ne_zero.mpr hmu.ne'
  have hx' : (x : ℂ) ≠ 0 := ofReal_ne_zero.mpr hx.ne'
  have hπ : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [← Complex.exp_add, ← Complex.exp_zero]
  congr 1
  push_cast
  field_simp
  ring_nf
  rw [I_sq]
  ring

lemma sqrt_factor (lam mu x : ℝ) (hlam : 0 < lam) (hmu : 0 < mu) (hx : 0 < x) :
    1 / ((x * lam ^ 2 : ℝ) : ℂ) ^ (1 / 2 : ℂ) * (1 / ((x * mu ^ 2 : ℝ) : ℂ) ^ (1 / 2 : ℂ)) =
      ((x * lam * mu : ℝ) : ℂ)⁻¹ := by
  have h1 : ((x * lam ^ 2 : ℝ) : ℂ) ^ (1 / 2 : ℂ) = ((Real.sqrt x * lam : ℝ) : ℂ) := by
    rw [← Complex.ofReal_ofNat, ← Complex.ofReal_one, ← Complex.ofReal_div,
      ← Complex.ofReal_cpow (by positivity), ← Real.sqrt_eq_rpow, Real.sqrt_mul hx.le,
      Real.sqrt_sq hlam.le]
  have h2 : ((x * mu ^ 2 : ℝ) : ℂ) ^ (1 / 2 : ℂ) = ((Real.sqrt x * mu : ℝ) : ℂ) := by
    rw [← Complex.ofReal_ofNat, ← Complex.ofReal_one, ← Complex.ofReal_div,
      ← Complex.ofReal_cpow (by positivity), ← Real.sqrt_eq_rpow, Real.sqrt_mul hx.le,
      Real.sqrt_sq hmu.le]
  rw [h1, h2, one_div, one_div, ← mul_inv, ← Complex.ofReal_mul]
  congr 2
  have := Real.mul_self_sqrt hx.le
  calc Real.sqrt x * lam * (Real.sqrt x * mu) = (Real.sqrt x * Real.sqrt x) * lam * mu := by ring
    _ = x * lam * mu := by rw [this]

/-- **The generating function identity**, for every complex `t`. -/
theorem cell_generating (lam mu a b x : ℝ) (hlam : 0 < lam) (hmu : 0 < mu) (hx : 0 < x) (t : ℂ) :
    ∑' mn, cellGauss lam mu a b x mn * cexp (-Real.pi * x * cellZ lam mu a b mn * t) =
      ((x * lam * mu : ℝ) : ℂ)⁻¹ *
        ∑' mn, cellDualGauss lam mu a b x⁻¹ mn * cexp (I * Real.pi * cellZeta lam mu mn * t) := by
  have hu1 : 0 < x * lam ^ 2 := by positivity
  have hu2 : 0 < x * mu ^ 2 := by positivity
  have hL := tsum_mul_tsum_of_summable_norm (summable_norm_cthetaTerm a hu1 (-Real.pi * x * lam * t))
    (summable_norm_cthetaTerm b hu2 (-Real.pi * I * x * mu * t))
  have hR := tsum_mul_tsum_of_summable_norm (summable_norm_cthetaDualTerm a hu1 (-Real.pi * x * lam * t))
    (summable_norm_cthetaDualTerm b hu2 (-Real.pi * I * x * mu * t))
  simp_rw [cell_term_factor] at hL
  simp_rw [cell_dual_factor lam mu a b x hlam hmu hx] at hR
  rw [← hL, ← hR, ctheta_feq a hu1, ctheta_feq b hu2]
  have hg := gauss_factor_cancel lam mu x hlam hmu hx t
  have hs := sqrt_factor lam mu x hlam hmu hx
  rw [← hs]
  linear_combination (1 / ((x * lam ^ 2 : ℝ) : ℂ) ^ (1 / 2 : ℂ) * (∑' n : ℤ, cthetaDualTerm a (x * lam ^ 2) (-Real.pi * x * lam * t) n) *
    (1 / ((x * mu ^ 2 : ℝ) : ℂ) ^ (1 / 2 : ℂ)) *
    (∑' n : ℤ, cthetaDualTerm b (x * mu ^ 2) (-Real.pi * I * x * mu * t) n)) * hg

/-! ## Coefficient extraction -/

lemma norm_cellGauss (lam mu a b x : ℝ) (mn : ℤ × ℤ) :
    ‖cellGauss lam mu a b x mn‖ =
      Real.exp (-Real.pi * (x * lam ^ 2) * ((mn.1 : ℝ) + a) ^ 2) *
        Real.exp (-Real.pi * (x * mu ^ 2) * ((mn.2 : ℝ) + b) ^ 2) := by
  rw [cellGauss, Complex.norm_exp, ← Real.exp_add]
  congr 1
  have : (-Real.pi * x * ((lam : ℂ) ^ 2 * ((mn.1 : ℂ) + a) ^ 2 + (mu : ℂ) ^ 2 * ((mn.2 : ℂ) + b) ^ 2)) =
      ((-Real.pi * x * (lam ^ 2 * ((mn.1 : ℝ) + a) ^ 2 + mu ^ 2 * ((mn.2 : ℝ) + b) ^ 2) : ℝ) : ℂ) := by
    push_cast; ring
  rw [this, Complex.ofReal_re]
  ring

lemma norm_cellDualGauss (lam mu a b y : ℝ) (mn : ℤ × ℤ) :
    ‖cellDualGauss lam mu a b y mn‖ =
      Real.exp (-Real.pi * (y / lam ^ 2) * ((mn.1 : ℝ) + 0) ^ 2) *
        Real.exp (-Real.pi * (y / mu ^ 2) * ((mn.2 : ℝ) + 0) ^ 2) := by
  rw [cellDualGauss, Complex.norm_exp, ← Real.exp_add]
  congr 1
  have : (-Real.pi * y * ((mn.1 : ℂ) ^ 2 / (lam : ℂ) ^ 2 + (mn.2 : ℂ) ^ 2 / (mu : ℂ) ^ 2) +
      2 * Real.pi * I * ((mn.1 : ℂ) * a + (mn.2 : ℂ) * b)) =
      ((-Real.pi * y * ((mn.1 : ℝ) ^ 2 / lam ^ 2 + (mn.2 : ℝ) ^ 2 / mu ^ 2) : ℝ) : ℂ) +
        ((2 * Real.pi * ((mn.1 : ℝ) * a + (mn.2 : ℝ) * b) : ℝ) : ℂ) * I := by
    push_cast; ring
  rw [this, Complex.add_re, Complex.ofReal_re, Complex.re_ofReal_mul, Complex.I_re, mul_zero, add_zero]
  ring

lemma norm_cellZ_le (lam mu a b : ℝ) (hlam : 0 < lam) (hmu : 0 < mu) (mn : ℤ × ℤ) :
    ‖cellZ lam mu a b mn‖ ≤ lam * |(mn.1 : ℝ) + a| + mu * |(mn.2 : ℝ) + b| := by
  rw [cellZ]
  refine (norm_add_le _ _).trans (le_of_eq ?_)
  rw [norm_mul, norm_mul, Complex.norm_I, one_mul, norm_mul]
  have e1 : ((mn.1 : ℂ) + a) = (((mn.1 : ℝ) + a : ℝ) : ℂ) := by push_cast; ring
  have e2 : ((mn.2 : ℂ) + b) = (((mn.2 : ℝ) + b : ℝ) : ℂ) := by push_cast; ring
  rw [e1, e2, Complex.norm_real, Complex.norm_real, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hlam, abs_of_pos hmu]

lemma norm_cellZeta_le (lam mu : ℝ) (hlam : 0 < lam) (hmu : 0 < mu) (mn : ℤ × ℤ) :
    ‖cellZeta lam mu mn‖ ≤ lam⁻¹ * |(mn.1 : ℝ) + 0| + mu⁻¹ * |(mn.2 : ℝ) + 0| := by
  rw [cellZeta]
  refine (norm_add_le _ _).trans (le_of_eq ?_)
  rw [norm_mul, Complex.norm_I, one_mul, norm_div, norm_div]
  have e1 : ((mn.1 : ℂ)) = (((mn.1 : ℝ)) : ℂ) := by push_cast; ring
  have e2 : ((mn.2 : ℂ)) = (((mn.2 : ℝ)) : ℂ) := by push_cast; ring
  rw [e1, e2, Complex.norm_real, Complex.norm_real, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hlam, abs_of_pos hmu, add_zero, add_zero]
  ring

/-- A two-dimensional family dominated by products of one-dimensional majorants. -/
lemma summable_of_majo {f : ℤ × ℤ → ℝ} (a b u v s r : ℝ) (hu : 0 < u) (hv : 0 < v)
    (h : ∀ mn, 0 ≤ f mn ∧ f mn ≤ majo a u s mn.1 * majo b v r mn.2) : Summable f :=
  ((summable_majo a hu s).mul_of_nonneg (summable_majo b hv r) (majo_nonneg a u s) (majo_nonneg b v r)).of_nonneg_of_le
    (fun mn => (h mn).1) (fun mn => (h mn).2)

lemma exp_mul_le_majo {G P Q : ℝ} {a b u v s r : ℝ} {m n : ℤ}
    (hG : G = Real.exp (-Real.pi * u * ((m : ℝ) + a) ^ 2) * Real.exp (-Real.pi * v * ((n : ℝ) + b) ^ 2))
    (hB : P ≤ s * |(m : ℝ) + a| + r * |(n : ℝ) + b|) (hQ : Q = P) :
    G * Real.exp Q ≤ majo a u s m * majo b v r n := by
  subst hG
  rw [hQ]
  calc Real.exp (-Real.pi * u * ((m : ℝ) + a) ^ 2) * Real.exp (-Real.pi * v * ((n : ℝ) + b) ^ 2) * Real.exp P
      ≤ Real.exp (-Real.pi * u * ((m : ℝ) + a) ^ 2) * Real.exp (-Real.pi * v * ((n : ℝ) + b) ^ 2) *
          Real.exp (s * |(m : ℝ) + a| + r * |(n : ℝ) + b|) := by gcongr
    _ = Real.exp (-Real.pi * u * ((m : ℝ) + a) ^ 2 + s * |(m : ℝ) + a|) *
          Real.exp (-Real.pi * v * ((n : ℝ) + b) ^ 2 + r * |(n : ℝ) + b|) := by
        rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
    _ ≤ _ := mul_le_mul (exp_abs_le_majo a u s m) (exp_abs_le_majo b v r n) (Real.exp_pos _).le
          (majo_nonneg a u s m)

lemma summable_cell_coeff (lam mu a b x : ℝ) (hlam : 0 < lam) (hmu : 0 < mu) (hx : 0 < x) (R : ℝ) :
    Summable fun mn => ‖cellGauss lam mu a b x mn‖ *
      Real.exp (‖-Real.pi * x * cellZ lam mu a b mn‖ * R) := by
  have hu1 : 0 < x * lam ^ 2 := by positivity
  have hu2 : 0 < x * mu ^ 2 := by positivity
  refine summable_of_majo a b _ _ (Real.pi * x * |R| * lam) (Real.pi * x * |R| * mu) hu1 hu2 (fun mn => ⟨by positivity, ?_⟩)
  refine exp_mul_le_majo (norm_cellGauss lam mu a b x mn) ?_ rfl
  have hn : ‖-(Real.pi : ℂ) * x * cellZ lam mu a b mn‖ = Real.pi * x * ‖cellZ lam mu a b mn‖ := by
    rw [norm_mul, norm_mul, norm_neg, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos Real.pi_pos, abs_of_pos hx]
  rw [hn]
  have hz := norm_cellZ_le lam mu a b hlam hmu mn
  have hR : Real.pi * x * ‖cellZ lam mu a b mn‖ * R ≤ Real.pi * x * ‖cellZ lam mu a b mn‖ * |R| :=
    mul_le_mul_of_nonneg_left (le_abs_self R) (by positivity)
  have hpx : 0 ≤ Real.pi * x * |R| := by positivity
  nlinarith [mul_le_mul_of_nonneg_left hz hpx]

lemma summable_cell_dual_coeff (lam mu a b y : ℝ) (hlam : 0 < lam) (hmu : 0 < mu) (hy : 0 < y) (R : ℝ) :
    Summable fun mn => ‖cellDualGauss lam mu a b y mn‖ *
      Real.exp (‖I * Real.pi * cellZeta lam mu mn‖ * R) := by
  have hu1 : 0 < y / lam ^ 2 := by positivity
  have hu2 : 0 < y / mu ^ 2 := by positivity
  refine summable_of_majo 0 0 _ _ (Real.pi * |R| * lam⁻¹) (Real.pi * |R| * mu⁻¹) hu1 hu2
    (fun mn => ⟨by positivity, ?_⟩)
  refine exp_mul_le_majo (norm_cellDualGauss lam mu a b y mn) ?_ rfl
  have hn : ‖I * (Real.pi : ℂ) * cellZeta lam mu mn‖ = Real.pi * ‖cellZeta lam mu mn‖ := by
    rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
  rw [hn]
  have hz := norm_cellZeta_le lam mu hlam hmu mn
  have hR : Real.pi * ‖cellZeta lam mu mn‖ * R ≤ Real.pi * ‖cellZeta lam mu mn‖ * |R| :=
    mul_le_mul_of_nonneg_left (le_abs_self R) (by positivity)
  have hpx : 0 ≤ Real.pi * |R| := by positivity
  nlinarith [mul_le_mul_of_nonneg_left hz hpx]

/-- **The transformation law of the harmonic theta series of a cell** (weight `1 + ℓ`):
`(-π x)^ℓ Θ_ℓ(x) = (x λ μ)⁻¹ (i π)^ℓ Θ̂_ℓ(1/x)`. -/
theorem cellTheta_feq (lam mu a b : ℝ) (hlam : 0 < lam) (hmu : 0 < mu) (l : ℕ) {x : ℝ} (hx : 0 < x) :
    (-Real.pi * x : ℂ) ^ l * cellTheta lam mu a b l x =
      ((x * lam * mu : ℝ) : ℂ)⁻¹ * (I * Real.pi) ^ l * cellThetaHat lam mu a b l x⁻¹ := by
  have hgen := funext (cell_generating lam mu a b x hlam hmu hx)
  have hd := congrArg (fun F => iteratedDeriv l F 0) hgen
  rw [iteratedDeriv_const_mul_field] at hd
  rw [iteratedDeriv_tsum_coeff_zero _ (fun mn => -Real.pi * x * cellZ lam mu a b mn)
      (summable_cell_coeff lam mu a b x hlam hmu hx) l,
    iteratedDeriv_tsum_coeff_zero _ (fun mn => I * Real.pi * cellZeta lam mu mn)
      (summable_cell_dual_coeff lam mu a b x⁻¹ hlam hmu (inv_pos.mpr hx)) l] at hd
  have e1 : (-Real.pi * x : ℂ) ^ l * cellTheta lam mu a b l x =
      ∑' mn, cellGauss lam mu a b x mn * (-Real.pi * x * cellZ lam mu a b mn) ^ l := by
    rw [cellTheta, ← tsum_mul_left]
    congr 1; funext mn; rw [mul_pow]; ring
  have e2 : ((x * lam * mu : ℝ) : ℂ)⁻¹ * (I * Real.pi) ^ l * cellThetaHat lam mu a b l x⁻¹ =
      ((x * lam * mu : ℝ) : ℂ)⁻¹ *
        ∑' mn, cellDualGauss lam mu a b x⁻¹ mn * (I * Real.pi * cellZeta lam mu mn) ^ l := by
    rw [cellThetaHat, mul_assoc, ← tsum_mul_left]
    congr 2; funext mn; rw [mul_pow]; ring
  rw [e1, e2]
  exact hd

end

end HeckeInfType
