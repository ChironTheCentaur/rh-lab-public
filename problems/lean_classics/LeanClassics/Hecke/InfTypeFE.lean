import LeanClassics.Hecke.CellCont

/-!
# H-23 rung 6c: the type-`ℓ` functional equation and strip bounds

Rung 5e (`CellCont`) built, for every angular character `χ` of type `ℓ ≥ 1`, the weak FE-pair
`pairL (gridWeight χ) σ ℓ` of weight `k = 1 + ℓ`, with `f₀ = g₀ = 0`, whose `Λ` is entire and equals
`6 Γ(s) π^(−s) series χ (s − ℓ/2)` for `Re s > 1 + ℓ`. This file adds:

* `isStrongFEPair_pairL` and `pairL_functional_equation`: `Λ(1 + ℓ − s) = Λ̂(s)`, where `Λ̂` is the `Λ` of the
  dual pair `(pairL …).symm` (Mathlib's `WeakFEPair.functional_equation`, `ε = 1` by construction);
* `hasSum_pairL_symm_Λ`: **the dual side stated explicitly**: for `Re s > 1 + ℓ`,
  `Λ̂(s) = ∑_{p, (m,n)} π^(−s) Γ(s) · w_p ε_p ζ^ℓ e(m a_p + n b_p) / |ζ|^(2s)`, `ζ = m/λ + i n/μ`, summed over the
  grid cells `p` and the dual lattice `ℤ²`. No root number is claimed: identifying this series with the
  conjugate character's `L` needs Gauss sums and is not done here;
* `IsStrongFEPair.norm_Λ_le`: `Λ` of a strong FE-pair is bounded on every vertical strip, hence so is `Λ` of
  `pairL`.

No claim about `L(E, s)`.
-/

namespace HeckeInfType

open OAI.SevenEighths OAI.SevenEighths.ThetaProduct OAI.SevenEighths.EisensteinTheta
  OAI.SevenEighths.HeckeTheta OAI.SevenEighths.HeckeFamily HeckeBridge
open Complex Set Filter MeasureTheory

noncomputable section

/-! ## The functional equation -/

lemma isStrongFEPair_pairL {N : ℕ} [NeZero N] (w : Fin N × Fin N → ℂ) (σ : ℤ) (l : ℕ) (hl : 1 ≤ l) :
    IsStrongFEPair (pairL w σ l hl) :=
  ⟨pairL_f₀ w σ l hl, pairL_g₀ w σ l hl⟩

lemma pairL_ε {N : ℕ} [NeZero N] (w : Fin N × Fin N → ℂ) (σ : ℤ) (l : ℕ) (hl : 1 ≤ l) :
    (pairL w σ l hl).ε = 1 := rfl

/-- **Functional equation of the type-`ℓ` pair**: `Λ(1 + ℓ − s) = Λ̂(s)` for every `s`. -/
theorem pairL_functional_equation {N : ℕ} [NeZero N] (w : Fin N × Fin N → ℂ) (σ : ℤ) (l : ℕ) (hl : 1 ≤ l)
    (s : ℂ) : (pairL w σ l hl).Λ (1 + l - s) = (pairL w σ l hl).symm.Λ s := by
  have h := (pairL w σ l hl).functional_equation s
  rw [pairL_k, pairL_ε, one_smul] at h
  simpa using h

/-! ## The dual theta as a Gaussian family -/

/-- The dual coefficient `ζ^ℓ e(m a + n b)`. -/
def dualCoeff (lam mu a b : ℝ) (l : ℕ) (mn : ℤ × ℤ) : ℂ :=
  cellZeta lam mu mn ^ l * cexp (2 * Real.pi * I * ((mn.1 : ℂ) * a + (mn.2 : ℂ) * b))

lemma cellDualGauss_eq (lam mu a b y : ℝ) (hlam : 0 < lam) (hmu : 0 < mu) (mn : ℤ × ℤ) :
    cellDualGauss lam mu a b y mn =
      cexp (2 * Real.pi * I * ((mn.1 : ℂ) * a + (mn.2 : ℂ) * b)) *
        (Real.exp (-Real.pi * cellQHat lam mu mn * y) : ℂ) := by
  rw [cellDualGauss, Complex.ofReal_exp, ← Complex.exp_add, cellQHat]
  congr 1
  have h1 : (lam : ℂ) ≠ 0 := by exact_mod_cast hlam.ne'
  have h2 : (mu : ℂ) ≠ 0 := by exact_mod_cast hmu.ne'
  push_cast
  field_simp
  ring

lemma norm_cellZeta_sq (lam mu : ℝ) (mn : ℤ × ℤ) : ‖cellZeta lam mu mn‖ ^ 2 = cellQHat lam mu mn := by
  rw [cellZeta, cellQHat, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp only [add_re, add_im, div_ofReal_re, div_ofReal_im, intCast_re, intCast_im, mul_re, mul_im, I_re, I_im]
  simp
  ring

lemma hasSum_cellThetaHat (lam mu a b : ℝ) (hlam : 0 < lam) (hmu : 0 < mu) (l : ℕ) {y : ℝ} (hy : 0 < y) :
    HasSum (fun mn : ℤ × ℤ => dualCoeff lam mu a b l mn * (Real.exp (-Real.pi * cellQHat lam mu mn * y) : ℂ))
      (cellThetaHat lam mu a b l y) := by
  have hs : Summable fun mn => cellZeta lam mu mn ^ l * cellDualGauss lam mu a b y mn :=
    Summable.of_norm ((summable_cellDualTerm lam mu a b hlam hmu l hy).congr
      (fun mn => (norm_cellDualTerm lam mu a b l y mn).symm))
  have h := hs.hasSum
  convert h using 1
  · funext mn
    rw [cellDualGauss_eq lam mu a b y hlam hmu, dualCoeff]
    ring
  · rfl

lemma cellQHat_pos_of_ne (lam mu : ℝ) {mn : ℤ × ℤ} (h : cellQHat lam mu mn ≠ 0) :
    0 < cellQHat lam mu mn :=
  lt_of_le_of_ne (cellQHat_nonneg lam mu mn) (Ne.symm h)

lemma cellZeta_eq_zero_of_cellQHat (lam mu : ℝ) {mn : ℤ × ℤ} (h : cellQHat lam mu mn = 0) :
    cellZeta lam mu mn = 0 := by
  rw [← norm_cellZeta_sq] at h
  exact norm_eq_zero.mp ((pow_eq_zero_iff two_ne_zero).mp h)

lemma norm_cellZeta_pow (lam mu : ℝ) (l : ℕ) (mn : ℤ × ℤ) :
    ‖cellZeta lam mu mn‖ ^ l = cellQHat lam mu mn ^ ((l : ℝ) / 2) := by
  rw [← norm_cellZeta_sq, ← Real.rpow_natCast_mul (norm_nonneg _)]
  push_cast
  rw [show (2 : ℝ) * (l / 2) = l by ring, Real.rpow_natCast]

/-- `∑_{(m,n)} |ζ|^ℓ / |ζ|^(2r)` converges for `r > 1 + ℓ/2`. -/
lemma summable_dual_rpow (lam mu : ℝ) (hlam : 0 < lam) (hmu : 0 < mu) (l : ℕ) {r : ℝ}
    (hr : 1 + (l : ℝ) / 2 < r) :
    Summable fun mn : ℤ × ℤ => ‖cellZeta lam mu mn‖ ^ l / cellQHat lam mu mn ^ r := by
  let v : ℤ × ℤ → (Fin 2 → ℤ) := fun z => ![z.1, z.2]
  have hv : Function.Injective v := by
    intro z z' h
    have h0 := congr_fun h 0
    have h1 := congr_fun h 1
    simp only [v, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
    exact Prod.ext h0 h1
  set t : ℝ := r - l / 2 with ht
  have ht1 : 1 < t := by rw [ht]; linarith
  set c : ℝ := min (lam⁻¹ ^ 2) (mu⁻¹ ^ 2) with hcdef
  have hc : 0 < c := lt_min (by positivity) (by positivity)
  have hsum := ((EisensteinSeries.summable_one_div_norm_rpow (k := 2 * t) (by linarith)).comp_injective
    hv).mul_left (c ^ (-t))
  have hr0 : r ≠ 0 := by
    have : (0 : ℝ) ≤ l / 2 := by positivity
    linarith
  refine hsum.of_nonneg_of_le (fun mn => div_nonneg (by positivity)
    (Real.rpow_nonneg (cellQHat_nonneg lam mu mn) _)) (fun mn => ?_)
  simp only [Function.comp_apply]
  by_cases hQ : cellQHat lam mu mn = 0
  · rw [hQ, Real.zero_rpow hr0, div_zero]
    positivity
  have hQp := cellQHat_pos_of_ne lam mu hQ
  have hmn : mn ≠ 0 := by
    rintro rfl
    exact hQ (by simp [cellQHat])
  have hnorm : ‖v mn‖ = max |(mn.1 : ℝ)| |(mn.2 : ℝ)| := by
    rw [EisensteinSeries.norm_eq_max_natAbs]
    simp [v, Nat.cast_max, Nat.cast_natAbs]
  have hvpos : 0 < ‖v mn‖ := norm_pos_iff.mpr
    (fun h => hmn (hv (h.trans (by ext i; fin_cases i <;> simp [v]))))
  have hlow : c * ‖v mn‖ ^ 2 ≤ cellQHat lam mu mn := by
    rw [hnorm, cellQHat]
    have h1 : c ≤ lam⁻¹ ^ 2 := min_le_left _ _
    have h2 : c ≤ mu⁻¹ ^ 2 := min_le_right _ _
    have hm2 : (0 : ℝ) ≤ ((mn.1 : ℝ) + 0) ^ 2 := sq_nonneg _
    have hn2 : (0 : ℝ) ≤ ((mn.2 : ℝ) + 0) ^ 2 := sq_nonneg _
    have hmax : max |(mn.1 : ℝ)| |(mn.2 : ℝ)| ^ 2 ≤ ((mn.1 : ℝ) + 0) ^ 2 + ((mn.2 : ℝ) + 0) ^ 2 := by
      rcases le_total |(mn.1 : ℝ)| |(mn.2 : ℝ)| with h | h
      · rw [max_eq_right h, sq_abs]; simp only [add_zero]; nlinarith [sq_nonneg (mn.1 : ℝ)]
      · rw [max_eq_left h, sq_abs]; simp only [add_zero]; nlinarith [sq_nonneg (mn.2 : ℝ)]
    nlinarith [mul_le_mul_of_nonneg_left hmax hc.le]
  rw [norm_cellZeta_pow, ← Real.rpow_sub hQp]
  have hexp : (l : ℝ) / 2 - r = -t := by rw [ht]; ring
  rw [hexp]
  have hcv : 0 < c * ‖v mn‖ ^ 2 := by positivity
  calc cellQHat lam mu mn ^ (-t) ≤ (c * ‖v mn‖ ^ 2) ^ (-t) :=
        Real.rpow_le_rpow_of_nonpos hcv hlow (by linarith)
    _ = c ^ (-t) * ‖v mn‖ ^ (-(2 * t)) := by
        rw [Real.mul_rpow hc.le (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]
        congr 2
        push_cast
        ring

/-! ## The dual side, explicitly -/

/-- The dual theta of `pairL`, cell by cell. -/
lemma pairL_g_apply {N : ℕ} [NeZero N] (w : Fin N × Fin N → ℂ) (σ : ℤ) (l : ℕ) (hl : 1 ≤ l) (y : ℝ) :
    (pairL w σ l hl).g y = ∑ p, w p.1 * (gridCellPair N σ l hl p).ε *
      cellThetaHat N (Real.sqrt 3 * N) (gxs N p) (gys N σ p) l y := by
  simp only [pairL, finitePairK, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rfl

/-- The dual coefficients are absolutely summable against `|ζ|^(−2r)` for `r > 1 + ℓ/2`. -/
lemma summable_pairL_dual {N : ℕ} [NeZero N] (w : Fin N × Fin N → ℂ) (σ : ℤ) (l : ℕ) (hl : 1 ≤ l) {r : ℝ}
    (hr : 1 + (l : ℝ) / 2 < r) :
    Summable fun q : ((Fin N × Fin N) × Fin 2) × (ℤ × ℤ) =>
      ‖w q.1.1 * (gridCellPair N σ l hl q.1).ε * dualCoeff N (Real.sqrt 3 * N) (gxs N q.1) (gys N σ q.1) l q.2‖ /
        cellQHat N (Real.sqrt 3 * N) q.2 ^ r := by
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have hM : (0 : ℝ) < Real.sqrt 3 * N := sqrt_three_mul_pos N
  have hsum := summable_dual_rpow N (Real.sqrt 3 * N) hN hM l hr
  have hfin : Summable fun p : (Fin N × Fin N) × Fin 2 => ‖w p.1 * (gridCellPair N σ l hl p).ε‖ :=
    (hasSum_fintype _).summable
  refine (hfin.mul_of_nonneg hsum (fun _ => norm_nonneg _) (fun mn => div_nonneg (by positivity)
    (Real.rpow_nonneg (cellQHat_nonneg _ _ mn) _))).congr (fun q => ?_)
  simp only [dualCoeff, norm_mul, norm_pow, Complex.norm_exp]
  have : (2 * Real.pi * I * ((q.2.1 : ℂ) * (gxs N q.1 : ℂ) + (q.2.2 : ℂ) * (gys N σ q.1 : ℂ))).re = 0 := by
    simp
  rw [this, Real.exp_zero, mul_one]
  ring

/-- **The dual Dirichlet series.** For `Re s > 1 + ℓ`, the dual `Λ̂(s)` of `pairL` is
`∑_{p, (m,n)} π^(−s) Γ(s) w_p ε_p ζ^ℓ e(m a_p + n b_p) / |ζ|^(2s)` over the grid cells `p` and `(m,n) ∈ ℤ²`,
`ζ = m/N + i n/(√3 N)`. -/
theorem hasSum_pairL_symm_Λ {N : ℕ} [NeZero N] (w : Fin N × Fin N → ℂ) (σ : ℤ) (l : ℕ) (hl : 1 ≤ l) {s : ℂ}
    (hs : 1 + l < s.re) :
    HasSum (fun q : ((Fin N × Fin N) × Fin 2) × (ℤ × ℤ) =>
        (Real.pi : ℂ) ^ (-s) * Complex.Gamma s *
          (w q.1.1 * (gridCellPair N σ l hl q.1).ε *
            dualCoeff N (Real.sqrt 3 * N) (gxs N q.1) (gys N σ q.1) l q.2) /
          ((cellQHat N (Real.sqrt 3 * N) q.2 : ℝ) : ℂ) ^ s)
      ((pairL w σ l hl).symm.Λ s) := by
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have hM : (0 : ℝ) < Real.sqrt 3 * N := sqrt_three_mul_pos N
  rw [(isStrongFEPair_pairL w σ l hl).symm_Λ_eq]
  have hl0 : (0 : ℝ) ≤ l := Nat.cast_nonneg l
  apply hasSum_mellin_pi_mul
  · intro q
    by_cases hQ : cellQHat N (Real.sqrt 3 * N) q.2 = 0
    · left
      rw [dualCoeff, cellZeta_eq_zero_of_cellQHat _ _ hQ, zero_pow (by omega)]
      ring
    · exact Or.inr (cellQHat_pos_of_ne _ _ hQ)
  · linarith
  · intro t ht
    rw [pairL_g_apply]
    apply hasSum_prod_finite
    intro p
    have h := (hasSum_cellThetaHat N (Real.sqrt 3 * N) (gxs N p) (gys N σ p) hN hM l (y := t) ht).mul_left
      (w p.1 * (gridCellPair N σ l hl p).ε)
    convert h using 1
    funext mn
    push_cast
    ring
  · exact summable_pairL_dual w σ l hl (by linarith)

/-- **Functional equation of the continuation.** For `ℓ ≥ 1`,
`contL(w) = π^(w+ℓ/2) Γ(w+ℓ/2)⁻¹ Λ̂(1 + ℓ/2 − w) / 6`, with `Λ̂` the dual of `pairL`, which for
`Re w < −ℓ/2` is the absolutely convergent dual series of `hasSum_pairL_symm_Λ`. -/
theorem contL_functional_equation (χ : AngChar) [NeZero (periodOf χ)] (σ : ℤ) (l : ℕ) (hl : 1 ≤ l) (w : ℂ) :
    contL χ σ l hl w = (Real.pi : ℂ) ^ (w + l / 2) * (Complex.Gamma (w + l / 2))⁻¹ *
      (pairL (gridWeight χ) σ l hl).symm.Λ (1 + l / 2 - w) / 6 := by
  unfold contL
  rw [← pairL_functional_equation]
  congr 3
  ring

/-! ## Bounded on vertical strips -/

/-- **`Λ` of a strong FE-pair is bounded on every vertical strip.** -/
theorem IsStrongFEPair.norm_Λ_le {P : WeakFEPair ℂ} (hP : IsStrongFEPair P) (a b : ℝ) :
    ∃ C : ℝ, ∀ s : ℂ, a ≤ s.re → s.re ≤ b → ‖P.Λ s‖ ≤ C := by
  have hc (x : ℝ) : MellinConvergent P.f (x : ℂ) := (hP.hasMellin (x : ℂ)).1
  set F : ℝ → ℝ := fun t => t ^ (a - 1) * ‖P.f t‖ + t ^ (b - 1) * ‖P.f t‖ with hF
  have hint (x : ℝ) : IntegrableOn (fun t : ℝ => t ^ (x - 1) * ‖P.f t‖) (Ioi 0) := by
    have h : IntegrableOn (fun t : ℝ => ‖(t : ℂ) ^ ((x : ℂ) - 1) • P.f t‖) (Ioi 0) := (hc x).norm
    refine IntegrableOn.congr_fun h (fun t ht => ?_) measurableSet_Ioi
    simp only [norm_smul, Complex.norm_cpow_eq_rpow_re_of_pos (show (0:ℝ) < t from ht)]
    simp
  refine ⟨∫ t in Ioi (0:ℝ), F t, fun s ha hb => ?_⟩
  rw [hP.Λ_eq, mellin]
  refine (norm_integral_le_integral_norm _).trans (integral_mono_of_nonneg ?_ ((hint a).add (hint b)) ?_)
  · exact Filter.Eventually.of_forall (fun _ => norm_nonneg _)
  · refine (ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall fun t (ht : 0 < t) => ?_)
    dsimp only
    rw [norm_smul, Complex.norm_cpow_eq_rpow_re_of_pos ht]
    simp only [sub_re, one_re, hF]
    have hn := norm_nonneg (P.f t)
    rcases le_total t 1 with h1 | h1
    · have : t ^ (s.re - 1) ≤ t ^ (a - 1) := Real.rpow_le_rpow_of_exponent_ge ht h1 (by linarith)
      nlinarith [Real.rpow_nonneg ht.le (b - 1)]
    · have : t ^ (s.re - 1) ≤ t ^ (b - 1) := Real.rpow_le_rpow_of_exponent_le h1 (by linarith)
      nlinarith [Real.rpow_nonneg ht.le (a - 1)]

/-- `Λ` and its dual `Λ̂` of the type-`ℓ` pair are bounded on every vertical strip. -/
theorem pairL_norm_Λ_le {N : ℕ} [NeZero N] (w : Fin N × Fin N → ℂ) (σ : ℤ) (l : ℕ) (hl : 1 ≤ l) (a b : ℝ) :
    (∃ C : ℝ, ∀ s : ℂ, a ≤ s.re → s.re ≤ b → ‖(pairL w σ l hl).Λ s‖ ≤ C) ∧
      ∃ C : ℝ, ∀ s : ℂ, a ≤ s.re → s.re ≤ b → ‖(pairL w σ l hl).symm.Λ s‖ ≤ C :=
  ⟨IsStrongFEPair.norm_Λ_le (isStrongFEPair_pairL w σ l hl) a b,
    IsStrongFEPair.norm_Λ_le (isStrongFEPair_pairL w σ l hl).symm a b⟩

end

end HeckeInfType
