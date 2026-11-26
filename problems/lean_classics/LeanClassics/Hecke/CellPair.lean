import LeanClassics.Hecke.CellGen
import Mathlib.NumberTheory.LSeries.AbstractFuncEq
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# H-23 rung 5d: one grid cell as a weak FE-pair of weight `1 + ℓ`

Rung 5c (`CellGen.cellTheta_feq`) proved the transformation law of the harmonic theta series of one cell,
`(-π x)^ℓ Θ_ℓ(x) = (x λ μ)⁻¹ (i π)^ℓ Θ̂_ℓ(1/x)`. This file packages it, for `ℓ ≥ 1`, as a Mathlib `WeakFEPair ℂ`
with

  `f = Θ_ℓ`, `g = Θ̂_ℓ`, `k = 1 + ℓ`, `ε = (λ μ)⁻¹ (-i)^ℓ`, `f₀ = g₀ = 0`,

so its completed function `Λ` (the Mellin transform of `Θ_ℓ`) is entire (`differentiable_cellPair_Λ`).

* `cellTheta_inv`: `Θ_ℓ(1/x) = (λ μ)⁻¹ (-i)^ℓ x^{1+ℓ} Θ̂_ℓ(x)`, the FE in the form `WeakFEPair.h_feq` asks for;
* `continuousOn_cellTheta`, `continuousOn_cellThetaHat`: continuity on `(0, ∞)` (locally uniform convergence);
* `isBigO_cellTheta`, `isBigO_cellThetaHat`: `Θ_ℓ(x), Θ̂_ℓ(x) = O(x^r)` at `∞` for every `r` when `ℓ ≥ 1`
  (the point `z = 0`, if the cell has one, carries `0^ℓ = 0`; every other point has `|z|² ≥ D > 0`, so the series is
  `O(e^{-π D x})`).

The generic estimates (`continuousOn_tsum_gaussFamily`, `isBigO_tsum_gaussFamily`) are for any family with
`‖F x i‖ = A i e^{-π x Q i}`. Rung 5e assembles the cells over OpenAI's period grid. No claim about `L(E, s)`.
-/

namespace HeckeInfType

open Complex Set Filter Asymptotics

noncomputable section

/-! ## Generic estimates for Gaussian families -/

section Generic

variable {ι : Type*} (F : ℝ → ι → ℂ) (A Q : ι → ℝ)

lemma summable_norm_gaussFamily (hnorm : ∀ x i, ‖F x i‖ = A i * Real.exp (-Real.pi * x * Q i))
    (hsum : ∀ x, 0 < x → Summable fun i => A i * Real.exp (-Real.pi * x * Q i)) {x : ℝ} (hx : 0 < x) :
    Summable fun i => ‖F x i‖ :=
  (hsum x hx).congr (fun i => (hnorm x i).symm)

/-- A series `∑ F x i` with `‖F x i‖ = A i e^{-π x Q i}` (`A, Q ≥ 0`) is continuous on `(0, ∞)`. -/
lemma continuousOn_tsum_gaussFamily (hA : ∀ i, 0 ≤ A i) (hQ : ∀ i, 0 ≤ Q i)
    (hnorm : ∀ x i, ‖F x i‖ = A i * Real.exp (-Real.pi * x * Q i))
    (hsum : ∀ x, 0 < x → Summable fun i => A i * Real.exp (-Real.pi * x * Q i))
    (hcont : ∀ i, Continuous fun x => F x i) :
    ContinuousOn (fun x => ∑' i, F x i) (Ioi 0) := by
  intro x hx
  have hx : 0 < x := hx
  have hx2 : 0 < x / 2 := half_pos hx
  have hc : ContinuousOn (fun y => ∑' i, F y i) (Ioi (x / 2)) := by
    refine continuousOn_tsum (f := fun i y => F y i) (fun i => (hcont i).continuousOn) (hsum _ hx2) ?_
    intro i y hy
    have hy : x / 2 < y := hy
    rw [hnorm]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (hA i)
    nlinarith [mul_nonneg Real.pi_pos.le (hQ i)]
  exact (hc.continuousAt (Ioi_mem_nhds (by linarith : x / 2 < x))).continuousWithinAt

/-- If moreover `A i ≠ 0 → Q i ≥ D > 0`, the series is `O(x^r)` at `∞` for every `r`. -/
lemma isBigO_tsum_gaussFamily (hA : ∀ i, 0 ≤ A i)
    (hnorm : ∀ x i, ‖F x i‖ = A i * Real.exp (-Real.pi * x * Q i))
    (hsum : ∀ x, 0 < x → Summable fun i => A i * Real.exp (-Real.pi * x * Q i))
    {D : ℝ} (hD : 0 < D) (hgap : ∀ i, A i ≠ 0 → D ≤ Q i) (r : ℝ) :
    (fun x => ∑' i, F x i) =O[atTop] (· ^ r) := by
  set S := ∑' i, A i * Real.exp (-Real.pi * 1 * Q i)
  set E := fun x : ℝ => Real.exp (Real.pi * D) * Real.exp (-(Real.pi * D) * x)
  have hterm : ∀ x, 1 ≤ x → ∀ i, ‖F x i‖ ≤ E x * (A i * Real.exp (-Real.pi * 1 * Q i)) := by
    intro x hx i
    rw [hnorm]
    by_cases h : A i = 0
    · rw [h]; simp only [zero_mul, mul_zero, le_refl]
    have hq := hgap i h
    have he : Real.exp (-Real.pi * x * Q i) ≤ E x * Real.exp (-Real.pi * 1 * Q i) := by
      simp only [E]
      rw [← Real.exp_add, ← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have := mul_nonneg (mul_nonneg Real.pi_pos.le (sub_nonneg.mpr hx)) (sub_nonneg.mpr hq)
      nlinarith
    calc A i * Real.exp (-Real.pi * x * Q i) ≤ A i * (E x * Real.exp (-Real.pi * 1 * Q i)) :=
          mul_le_mul_of_nonneg_left he (hA i)
      _ = _ := by ring
  have hb : ∀ x, 1 ≤ x → ‖∑' i, F x i‖ ≤ S * Real.exp (Real.pi * D) * Real.exp (-(Real.pi * D) * x) := by
    intro x hx
    have hs1 := hsum 1 one_pos
    calc ‖∑' i, F x i‖ ≤ ∑' i, ‖F x i‖ :=
          norm_tsum_le_tsum_norm (summable_norm_gaussFamily F A Q hnorm hsum (by linarith))
      _ ≤ ∑' i, E x * (A i * Real.exp (-Real.pi * 1 * Q i)) :=
          Summable.tsum_le_tsum (hterm x hx) (summable_norm_gaussFamily F A Q hnorm hsum (by linarith))
            (hs1.mul_left _)
      _ = S * Real.exp (Real.pi * D) * Real.exp (-(Real.pi * D) * x) := by
          rw [tsum_mul_left]; simp only [E, S]; ring
  have hexp := (isLittleO_exp_neg_mul_rpow_atTop (mul_pos Real.pi_pos hD) r).isBigO
  refine IsBigO.trans ?_ hexp
  refine IsBigO.of_bound (S * Real.exp (Real.pi * D)) ?_
  filter_upwards [eventually_ge_atTop 1] with x hx
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  exact hb x hx

end Generic

/-! ## The gap: nonzero points of a shifted lattice stay away from `0` -/

lemma exists_int_gap (a : ℝ) : ∃ d : ℝ, 0 < d ∧ ∀ m : ℤ, (m : ℝ) + a ≠ 0 → d ≤ |(m : ℝ) + a| := by
  have hfa : ∀ m : ℤ, (m : ℝ) + a = ((m + ⌊a⌋ : ℤ) : ℝ) + Int.fract a := by
    intro m; rw [Int.fract]; push_cast; ring
  have h0 := Int.fract_nonneg a
  have h1 := Int.fract_lt_one a
  by_cases h : Int.fract a = 0
  · refine ⟨1, one_pos, fun m hm => ?_⟩
    have e : (m : ℝ) + a = ((m + ⌊a⌋ : ℤ) : ℝ) := by rw [hfa m, h, add_zero]
    rw [e] at hm ⊢
    have hk : m + ⌊a⌋ ≠ 0 := by exact_mod_cast hm
    have := Int.one_le_abs hk
    rw [← Int.cast_abs]
    exact_mod_cast this
  · have hpos : 0 < Int.fract a := lt_of_le_of_ne h0 (Ne.symm h)
    refine ⟨min (Int.fract a) (1 - Int.fract a), lt_min hpos (by linarith), fun m _ => ?_⟩
    rw [hfa m]
    rcases le_or_gt 0 (m + ⌊a⌋) with hk | hk
    · have : (0 : ℝ) ≤ ((m + ⌊a⌋ : ℤ) : ℝ) := by exact_mod_cast hk
      rw [abs_of_nonneg (by linarith)]
      exact (min_le_left _ _).trans (by linarith)
    · have : ((m + ⌊a⌋ : ℤ) : ℝ) ≤ -1 := by
        have : m + ⌊a⌋ ≤ -1 := by omega
        exact_mod_cast this
      rw [abs_of_neg (by linarith)]
      exact (min_le_right _ _).trans (by linarith)

/-- On a shifted rectangular lattice, `p² (m+a)² + q² (n+b)² ≥ D > 0` off the point `(m+a, n+b) = 0`. -/
lemma exists_cell_gap (p q a b : ℝ) (hp : 0 < p) (hq : 0 < q) :
    ∃ D : ℝ, 0 < D ∧ ∀ mn : ℤ × ℤ, ((mn.1 : ℝ) + a ≠ 0 ∨ (mn.2 : ℝ) + b ≠ 0) →
      D ≤ p ^ 2 * ((mn.1 : ℝ) + a) ^ 2 + q ^ 2 * ((mn.2 : ℝ) + b) ^ 2 := by
  obtain ⟨da, hda, hA⟩ := exists_int_gap a
  obtain ⟨db, hdb, hB⟩ := exists_int_gap b
  refine ⟨min (p ^ 2 * da ^ 2) (q ^ 2 * db ^ 2), lt_min (by positivity) (by positivity), fun mn h => ?_⟩
  have s1 : 0 ≤ p ^ 2 * ((mn.1 : ℝ) + a) ^ 2 := by positivity
  have s2 : 0 ≤ q ^ 2 * ((mn.2 : ℝ) + b) ^ 2 := by positivity
  rcases h with h | h
  · have h2 : da ^ 2 ≤ ((mn.1 : ℝ) + a) ^ 2 := by
      rw [← sq_abs ((mn.1 : ℝ) + a)]; exact pow_le_pow_left₀ hda.le (hA mn.1 h) 2
    have : p ^ 2 * da ^ 2 ≤ p ^ 2 * ((mn.1 : ℝ) + a) ^ 2 := mul_le_mul_of_nonneg_left h2 (by positivity)
    exact (min_le_left _ _).trans (by linarith)
  · have h2 : db ^ 2 ≤ ((mn.2 : ℝ) + b) ^ 2 := by
      rw [← sq_abs ((mn.2 : ℝ) + b)]; exact pow_le_pow_left₀ hdb.le (hB mn.2 h) 2
    have : q ^ 2 * db ^ 2 ≤ q ^ 2 * ((mn.2 : ℝ) + b) ^ 2 := mul_le_mul_of_nonneg_left h2 (by positivity)
    exact (min_le_right _ _).trans (by linarith)

/-! ## The cell series as Gaussian families -/

/-- `|z|²` of a cell point. -/
def cellQ (lam mu a b : ℝ) (mn : ℤ × ℤ) : ℝ := lam ^ 2 * ((mn.1 : ℝ) + a) ^ 2 + mu ^ 2 * ((mn.2 : ℝ) + b) ^ 2

/-- `|ζ|²` of a dual point. -/
def cellQHat (lam mu : ℝ) (mn : ℤ × ℤ) : ℝ := lam⁻¹ ^ 2 * ((mn.1 : ℝ) + 0) ^ 2 + mu⁻¹ ^ 2 * ((mn.2 : ℝ) + 0) ^ 2

lemma norm_cellTerm (lam mu a b : ℝ) (l : ℕ) (x : ℝ) (mn : ℤ × ℤ) :
    ‖cellZ lam mu a b mn ^ l * cellGauss lam mu a b x mn‖ =
      ‖cellZ lam mu a b mn‖ ^ l * Real.exp (-Real.pi * x * cellQ lam mu a b mn) := by
  rw [norm_mul, norm_pow, norm_cellGauss, ← Real.exp_add, cellQ]
  congr 2
  ring

lemma norm_cellDualTerm (lam mu a b : ℝ) (l : ℕ) (y : ℝ) (mn : ℤ × ℤ) :
    ‖cellZeta lam mu mn ^ l * cellDualGauss lam mu a b y mn‖ =
      ‖cellZeta lam mu mn‖ ^ l * Real.exp (-Real.pi * y * cellQHat lam mu mn) := by
  rw [norm_mul, norm_pow, norm_cellDualGauss, ← Real.exp_add, cellQHat]
  congr 2
  rw [inv_pow, inv_pow]
  ring

lemma cellQ_nonneg (lam mu a b : ℝ) (mn : ℤ × ℤ) : 0 ≤ cellQ lam mu a b mn := by
  rw [cellQ]; positivity

lemma cellQHat_nonneg (lam mu : ℝ) (mn : ℤ × ℤ) : 0 ≤ cellQHat lam mu mn := by
  rw [cellQHat]; positivity

lemma pow_le_factorial_mul_exp (t : ℝ) (ht : 0 ≤ t) (l : ℕ) : t ^ l ≤ l.factorial * Real.exp t := by
  have := Real.pow_div_factorial_le_exp (x := t) ht l
  rw [div_le_iff₀ (by exact_mod_cast l.factorial_pos : (0 : ℝ) < l.factorial)] at this
  linarith

lemma summable_cellTerm (lam mu a b : ℝ) (hlam : 0 < lam) (hmu : 0 < mu) (l : ℕ) {x : ℝ} (hx : 0 < x) :
    Summable fun mn => ‖cellZ lam mu a b mn‖ ^ l * Real.exp (-Real.pi * x * cellQ lam mu a b mn) := by
  have h := (summable_cell_coeff lam mu a b x hlam hmu hx (Real.pi * x)⁻¹).mul_left (l.factorial : ℝ)
  refine h.of_nonneg_of_le (fun mn => by positivity) (fun mn => ?_)
  rw [← norm_cellTerm, norm_mul, norm_pow]
  have hn : ‖-(Real.pi : ℂ) * x * cellZ lam mu a b mn‖ * (Real.pi * x)⁻¹ = ‖cellZ lam mu a b mn‖ := by
    rw [norm_mul, norm_mul, norm_neg, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos Real.pi_pos, abs_of_pos hx]
    field_simp
  rw [hn]
  have := pow_le_factorial_mul_exp _ (norm_nonneg (cellZ lam mu a b mn)) l
  calc ‖cellZ lam mu a b mn‖ ^ l * ‖cellGauss lam mu a b x mn‖
      ≤ (l.factorial * Real.exp ‖cellZ lam mu a b mn‖) * ‖cellGauss lam mu a b x mn‖ :=
        mul_le_mul_of_nonneg_right this (norm_nonneg _)
    _ = _ := by ring

lemma summable_cellDualTerm (lam mu a b : ℝ) (hlam : 0 < lam) (hmu : 0 < mu) (l : ℕ) {y : ℝ} (hy : 0 < y) :
    Summable fun mn => ‖cellZeta lam mu mn‖ ^ l * Real.exp (-Real.pi * y * cellQHat lam mu mn) := by
  have h := (summable_cell_dual_coeff lam mu a b y hlam hmu hy Real.pi⁻¹).mul_left (l.factorial : ℝ)
  refine h.of_nonneg_of_le (fun mn => by positivity) (fun mn => ?_)
  rw [← norm_cellDualTerm lam mu a b, norm_mul, norm_pow]
  have hn : ‖I * (Real.pi : ℂ) * cellZeta lam mu mn‖ * Real.pi⁻¹ = ‖cellZeta lam mu mn‖ := by
    rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
    field_simp
  rw [hn]
  have := pow_le_factorial_mul_exp _ (norm_nonneg (cellZeta lam mu mn)) l
  calc ‖cellZeta lam mu mn‖ ^ l * ‖cellDualGauss lam mu a b y mn‖
      ≤ (l.factorial * Real.exp ‖cellZeta lam mu mn‖) * ‖cellDualGauss lam mu a b y mn‖ :=
        mul_le_mul_of_nonneg_right this (norm_nonneg _)
    _ = _ := by ring

lemma continuous_cellTerm (lam mu a b : ℝ) (l : ℕ) (mn : ℤ × ℤ) :
    Continuous fun x : ℝ => cellZ lam mu a b mn ^ l * cellGauss lam mu a b x mn := by
  unfold cellGauss
  fun_prop

lemma continuous_cellDualTerm (lam mu a b : ℝ) (l : ℕ) (mn : ℤ × ℤ) :
    Continuous fun y : ℝ => cellZeta lam mu mn ^ l * cellDualGauss lam mu a b y mn := by
  unfold cellDualGauss
  fun_prop

/-- **`Θ_ℓ` is continuous on `(0, ∞)`.** -/
theorem continuousOn_cellTheta (lam mu a b : ℝ) (hlam : 0 < lam) (hmu : 0 < mu) (l : ℕ) :
    ContinuousOn (cellTheta lam mu a b l) (Ioi 0) :=
  continuousOn_tsum_gaussFamily (fun x mn => cellZ lam mu a b mn ^ l * cellGauss lam mu a b x mn)
    (fun mn => ‖cellZ lam mu a b mn‖ ^ l) (cellQ lam mu a b) (fun _ => by positivity) (cellQ_nonneg lam mu a b)
    (norm_cellTerm lam mu a b l) (fun _ hx => summable_cellTerm lam mu a b hlam hmu l hx)
    (continuous_cellTerm lam mu a b l)

/-- **`Θ̂_ℓ` is continuous on `(0, ∞)`.** -/
theorem continuousOn_cellThetaHat (lam mu a b : ℝ) (hlam : 0 < lam) (hmu : 0 < mu) (l : ℕ) :
    ContinuousOn (cellThetaHat lam mu a b l) (Ioi 0) :=
  continuousOn_tsum_gaussFamily (fun y mn => cellZeta lam mu mn ^ l * cellDualGauss lam mu a b y mn)
    (fun mn => ‖cellZeta lam mu mn‖ ^ l) (cellQHat lam mu) (fun _ => by positivity) (cellQHat_nonneg lam mu)
    (norm_cellDualTerm lam mu a b l) (fun _ hy => summable_cellDualTerm lam mu a b hlam hmu l hy)
    (continuous_cellDualTerm lam mu a b l)

lemma cellZ_eq_zero (lam mu a b : ℝ) (mn : ℤ × ℤ) (h1 : (mn.1 : ℝ) + a = 0) (h2 : (mn.2 : ℝ) + b = 0) :
    cellZ lam mu a b mn = 0 := by
  have e1 : ((mn.1 : ℂ) + a) = (((mn.1 : ℝ) + a : ℝ) : ℂ) := by push_cast; ring
  have e2 : ((mn.2 : ℂ) + b) = (((mn.2 : ℝ) + b : ℝ) : ℂ) := by push_cast; ring
  rw [cellZ, e1, e2, h1, h2]
  simp

lemma cellZeta_eq_zero (lam mu : ℝ) (mn : ℤ × ℤ) (h1 : (mn.1 : ℝ) + 0 = 0) (h2 : (mn.2 : ℝ) + 0 = 0) :
    cellZeta lam mu mn = 0 := by
  have e1 : (mn.1 : ℂ) = ((mn.1 : ℝ) : ℂ) := by push_cast; ring
  have e2 : (mn.2 : ℂ) = ((mn.2 : ℝ) : ℂ) := by push_cast; ring
  rw [add_zero] at h1 h2
  rw [cellZeta, e1, e2, h1, h2]
  simp

/-- **`Θ_ℓ(x) = O(x^r)` at `∞` for every `r`, when `ℓ ≥ 1`.** -/
theorem isBigO_cellTheta (lam mu a b : ℝ) (hlam : 0 < lam) (hmu : 0 < mu) {l : ℕ} (hl : 1 ≤ l) (r : ℝ) :
    cellTheta lam mu a b l =O[atTop] (· ^ r) := by
  obtain ⟨D, hD, hgap⟩ := exists_cell_gap lam mu a b hlam hmu
  refine isBigO_tsum_gaussFamily (fun x mn => cellZ lam mu a b mn ^ l * cellGauss lam mu a b x mn)
    (fun mn => ‖cellZ lam mu a b mn‖ ^ l) (cellQ lam mu a b) (fun _ => by positivity)
    (norm_cellTerm lam mu a b l) (fun _ hx => summable_cellTerm lam mu a b hlam hmu l hx) hD (fun mn hA => ?_) r
  refine hgap mn ?_
  by_contra hc
  push Not at hc
  apply hA
  rw [cellZ_eq_zero lam mu a b mn hc.1 hc.2, norm_zero, zero_pow (by omega)]

/-- **`Θ̂_ℓ(y) = O(y^r)` at `∞` for every `r`, when `ℓ ≥ 1`.** -/
theorem isBigO_cellThetaHat (lam mu a b : ℝ) (hlam : 0 < lam) (hmu : 0 < mu) {l : ℕ} (hl : 1 ≤ l) (r : ℝ) :
    cellThetaHat lam mu a b l =O[atTop] (· ^ r) := by
  obtain ⟨D, hD, hgap⟩ := exists_cell_gap lam⁻¹ mu⁻¹ 0 0 (inv_pos.mpr hlam) (inv_pos.mpr hmu)
  refine isBigO_tsum_gaussFamily (fun y mn => cellZeta lam mu mn ^ l * cellDualGauss lam mu a b y mn)
    (fun mn => ‖cellZeta lam mu mn‖ ^ l) (cellQHat lam mu) (fun _ => by positivity)
    (norm_cellDualTerm lam mu a b l) (fun _ hy => summable_cellDualTerm lam mu a b hlam hmu l hy) hD
    (fun mn hA => ?_) r
  refine hgap mn ?_
  by_contra hc
  push Not at hc
  apply hA
  rw [cellZeta_eq_zero lam mu mn hc.1 hc.2, norm_zero, zero_pow (by omega)]

/-! ## The functional equation in `WeakFEPair` form -/

/-- **`Θ_ℓ(1/x) = (λ μ)⁻¹ (-i)^ℓ x^{1+ℓ} Θ̂_ℓ(x)`** (from rung 5c at `1/x`). -/
theorem cellTheta_inv (lam mu a b : ℝ) (hlam : 0 < lam) (hmu : 0 < mu) (l : ℕ) {x : ℝ} (hx : 0 < x) :
    cellTheta lam mu a b l (1 / x) =
      (((lam * mu : ℝ) : ℂ)⁻¹ * (-I) ^ l * ((x ^ ((1 : ℝ) + l) : ℝ) : ℂ)) * cellThetaHat lam mu a b l x := by
  have h := cellTheta_feq lam mu a b hlam hmu l (one_div_pos.mpr hx)
  rw [one_div, inv_inv] at h
  have hx' : (x : ℂ) ≠ 0 := ofReal_ne_zero.mpr hx.ne'
  have hl : (lam : ℂ) ≠ 0 := ofReal_ne_zero.mpr hlam.ne'
  have hm : (mu : ℂ) ≠ 0 := ofReal_ne_zero.mpr hmu.ne'
  have hπ : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  have hc : (-Real.pi * ((x⁻¹ : ℝ) : ℂ) : ℂ) ^ l ≠ 0 := by
    apply pow_ne_zero; push_cast; simp [hπ, hx']
  have hr : ((x ^ ((1 : ℝ) + l) : ℝ) : ℂ) = (x : ℂ) * (x : ℂ) ^ l := by
    rw [Real.rpow_add hx, Real.rpow_one, Real.rpow_natCast]; push_cast; ring
  rw [one_div]
  apply mul_left_cancel₀ hc
  rw [h, hr]
  push_cast
  have key : (-(Real.pi : ℂ) * (x : ℂ)⁻¹) ^ l * ((-I) ^ l * (x : ℂ) ^ l) = (I * Real.pi) ^ l := by
    rw [← mul_pow, ← mul_pow]
    congr 1
    field_simp
  rw [mul_inv, mul_inv, inv_inv]
  linear_combination ((x : ℂ) * ((lam : ℂ) * mu)⁻¹ * cellThetaHat lam mu a b l x) * key.symm

/-! ## The pair -/

/-- **One grid cell as a weak FE-pair of weight `1 + ℓ`** (`ℓ ≥ 1`): `f = Θ_ℓ`, `g = Θ̂_ℓ`,
`ε = (λ μ)⁻¹ (-i)^ℓ`, `f₀ = g₀ = 0`. -/
def cellFEPair (lam mu a b : ℝ) (hlam : 0 < lam) (hmu : 0 < mu) (l : ℕ) (hl : 1 ≤ l) : WeakFEPair ℂ where
  f := cellTheta lam mu a b l
  g := cellThetaHat lam mu a b l
  k := 1 + l
  ε := ((lam * mu : ℝ) : ℂ)⁻¹ * (-I) ^ l
  f₀ := 0
  g₀ := 0
  hf_int := (continuousOn_cellTheta lam mu a b hlam hmu l).locallyIntegrableOn measurableSet_Ioi
  hg_int := (continuousOn_cellThetaHat lam mu a b hlam hmu l).locallyIntegrableOn measurableSet_Ioi
  hk := by positivity
  hε := by
    refine mul_ne_zero (inv_ne_zero ?_) (pow_ne_zero _ (neg_ne_zero.mpr I_ne_zero))
    exact ofReal_ne_zero.mpr (mul_pos hlam hmu).ne'
  h_feq x hx := by
    rw [cellTheta_inv lam mu a b hlam hmu l hx, smul_eq_mul]
  hf_top r := by simpa only [sub_zero] using isBigO_cellTheta lam mu a b hlam hmu hl r
  hg_top r := by simpa only [sub_zero] using isBigO_cellThetaHat lam mu a b hlam hmu hl r

@[simp] lemma cellFEPair_k (lam mu a b : ℝ) (hlam : 0 < lam) (hmu : 0 < mu) (l : ℕ) (hl : 1 ≤ l) :
    (cellFEPair lam mu a b hlam hmu l hl).k = 1 + l := rfl

@[simp] lemma cellFEPair_f₀ (lam mu a b : ℝ) (hlam : 0 < lam) (hmu : 0 < mu) (l : ℕ) (hl : 1 ≤ l) :
    (cellFEPair lam mu a b hlam hmu l hl).f₀ = 0 := rfl

@[simp] lemma cellFEPair_g₀ (lam mu a b : ℝ) (hlam : 0 < lam) (hmu : 0 < mu) (l : ℕ) (hl : 1 ≤ l) :
    (cellFEPair lam mu a b hlam hmu l hl).g₀ = 0 := rfl

lemma cellFEPair_f (lam mu a b : ℝ) (hlam : 0 < lam) (hmu : 0 < mu) (l : ℕ) (hl : 1 ≤ l) :
    (cellFEPair lam mu a b hlam hmu l hl).f = cellTheta lam mu a b l := rfl

/-- **`Λ` of a cell pair (the Mellin transform of `Θ_ℓ`) is entire.** -/
theorem differentiable_cellFEPair_Λ (lam mu a b : ℝ) (hlam : 0 < lam) (hmu : 0 < mu) (l : ℕ) (hl : 1 ≤ l) :
    Differentiable ℂ (cellFEPair lam mu a b hlam hmu l hl).Λ := fun _ =>
  (cellFEPair lam mu a b hlam hmu l hl).differentiableAt_Λ (Or.inr rfl) (Or.inr rfl)

end

end HeckeInfType
