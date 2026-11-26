import LeanClassics.Hecke.CellPair
import LeanClassics.Hecke.InfTypeOne

/-!
# H-23 rung 5e: Hecke's continuation for every infinity type

Rung 4 (`InfTypeOne`) closed gap G1 for infinity type `0, ±1`. This file closes it for every type `ℓ`, with no
hypothesis, by assembling rung 5d's cell pairs (`CellPair.cellFEPair`, weight `1 + ℓ`) over OpenAI's period grid.

For `c = φ ω` one has `(2c + 1)² = -3`, so `2c + 1 = σ i √3` with `σ = ±1` (`two_emb_omega_add_one`). On the grid
(`HeckeBridge.toXY`), `X − Y/2 = N(m + xShift)`, `Y/2 = N(n + yShift)`, hence

  `X + Y c = N (m + xShift) + i √3 N (σ n + σ yShift)`,

the point `(m, σ n)` of the cell with `λ = N`, `μ = √3 N`, shifts `(xShift, σ yShift)` (`emb_toXY`). So for `ℓ ≥ 1`:

* `pairL w σ ℓ`: the grid combination of the cell pairs, a `WeakFEPair ℂ` of weight `1 + ℓ` with `f₀ = g₀ = 0`,
  whose `Λ` is entire;
* `hasSum_thetaL_O`: its `f x` is `∑_{z ∈ O} χ_f(z) φ(z)^ℓ e^{−π x |φ z|²}` (weights `gridWeight χ`);
* `hasSum_pairL_Λ`: for `Re s > 1 + ℓ`, `Λ(s) = ∑ Γ(s) χ_f(z) φ(z)^ℓ (π |φ z|²)^(−s) = 6 Γ(s) π^(−s) series χ (s − ℓ/2)`;
* `hasContinuation_of_ell_pos`: `w ↦ π^(w+ℓ/2) Γ(w+ℓ/2)⁻¹ Λ(w+ℓ/2) / 6` is entire and equals `series χ` on
  `Re w > 1` (identity theorem);
* `hasContinuation_all`: **every** unitary Hecke character of `ℚ(ζ₃)` has a continuation (negative types by
  conjugation, type `0` and modulus `0` from rung 4a);
* `sevenEighths_of_parts`: the conditional 7/8 theorem with only rung 2's `GapPartI`, `GapPartII` as hypotheses.

No claim about `L(E, s)` (the CM character of `y² = x³ + D` has the exceptional type `±1`).
-/

namespace HeckeInfType

open OAI.SevenEighths OAI.SevenEighths.ThetaProduct OAI.SevenEighths.EisensteinTheta
  OAI.SevenEighths.HeckeTheta OAI.SevenEighths.HeckeFamily HeckeBridge
open Complex Set Filter

noncomputable section

/-! ## The root `c = φ ω` -/

/-- `2 φ(ω) + 1 = σ i √3` with `σ = ±1`. -/
lemma two_emb_omega_add_one (φ : K →+* ℂ) :
    ∃ σ : ℤ, (σ = 1 ∨ σ = -1) ∧ 2 * φ ((omega : O) : K) + 1 = σ * (I * Real.sqrt 3) := by
  have hc : φ ((omega : O) : K) ^ 2 + φ ((omega : O) : K) + 1 = 0 := by
    have := congr_arg φ omega_sq_add_omega_add_one
    simpa using this
  set c := φ ((omega : O) : K)
  have h3 : ((Real.sqrt 3 : ℝ) : ℂ) ^ 2 = 3 := by
    rw [← ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hprod : (2 * c + 1 - I * Real.sqrt 3) * (2 * c + 1 + I * Real.sqrt 3) = 0 := by
    linear_combination 4 * hc - I ^ 2 * h3 - 3 * I_sq
  rcases mul_eq_zero.mp hprod with h | h
  · exact ⟨1, Or.inl rfl, by push_cast; linear_combination h⟩
  · exact ⟨-1, Or.inr rfl, by push_cast; linear_combination h⟩

/-! ## A lattice point as a cell point -/

lemma sqrt_three_mul_pos (N : ℕ) [NeZero N] : 0 < Real.sqrt 3 * N :=
  mul_pos (Real.sqrt_pos.mpr (by norm_num)) (Nat.cast_pos.mpr (NeZero.pos N))

/-- The `x`-shift of a grid cell. -/
def gxs (N : ℕ) (p : (Fin N × Fin N) × Fin 2) : ℝ := xShift (p.1.1 : ℝ) (p.1.2 : ℝ) N p.2

/-- The `y`-shift of a grid cell, with the orientation `σ`. -/
def gys (N : ℕ) (σ : ℤ) (p : (Fin N × Fin N) × Fin 2) : ℝ := σ * yShift (p.1.2 : ℝ) N p.2

/-- **`φ(X + Y ω)` on the grid is a cell point**: `N (m + xShift) + i √3 N (σ n + σ yShift)`. -/
lemma emb_toXY (N : ℕ) [NeZero N] (φ : K →+* ℂ) {σ : ℤ}
    (hσc : 2 * φ ((omega : O) : K) + 1 = σ * (I * Real.sqrt 3))
    (q : ((Fin N × Fin N) × Fin 2) × (ℤ × ℤ)) :
    φ (coordinateElement (toXY N q).1 (toXY N q).2 : K) =
      cellZ N (Real.sqrt 3 * N) (gxs N q.1) (gys N σ q.1) (q.2.1, σ * q.2.2) := by
  have hL : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  obtain ⟨⟨⟨a, b⟩, e⟩, ⟨m, n⟩⟩ := q
  set xa := xShift (a : ℝ) (b : ℝ) N e with hxa
  set yb := yShift (b : ℝ) N e with hyb
  have hX : (((toXY N (((a, b), e), (m, n))).1 : ℤ) : ℝ) =
      (N : ℝ) * ((m : ℝ) + xa) + (N : ℝ) * ((n : ℝ) + yb) := by
    simp only [hxa, hyb, toXY, xShift, yShift]; push_cast; field_simp; ring
  have hY : (((toXY N (((a, b), e), (m, n))).2 : ℤ) : ℝ) = 2 * ((N : ℝ) * ((n : ℝ) + yb)) := by
    simp only [hyb, toXY, yShift]; push_cast; field_simp; ring
  have hX' : (((toXY N (((a, b), e), (m, n))).1 : ℤ) : ℂ) =
      ((((N : ℝ) * ((m : ℝ) + xa) + (N : ℝ) * ((n : ℝ) + yb)) : ℝ) : ℂ) := by
    rw [← hX]; push_cast; rfl
  have hY' : (((toXY N (((a, b), e), (m, n))).2 : ℤ) : ℂ) = (((2 * ((N : ℝ) * ((n : ℝ) + yb))) : ℝ) : ℂ) := by
    rw [← hY]; push_cast; rfl
  rw [emb_coordinateElement, hX', hY']
  simp only [cellZ, gxs, gys]
  rw [← hxa, ← hyb]
  push_cast
  linear_combination ((N : ℂ) * ((n : ℂ) + yb)) * hσc

lemma norm_sq_cellZ (lam mu a b : ℝ) (mn : ℤ × ℤ) : ‖cellZ lam mu a b mn‖ ^ 2 = cellQ lam mu a b mn := by
  have : cellZ lam mu a b mn = ((lam * ((mn.1 : ℝ) + a) : ℝ) : ℂ) + ((mu * ((mn.2 : ℝ) + b) : ℝ) : ℂ) * I := by
    rw [cellZ]; push_cast; ring
  rw [this, Complex.sq_norm, Complex.normSq_add_mul_I, cellQ]
  ring

lemma ofReal_exp_cellQ (lam mu a b x : ℝ) (mn : ℤ × ℤ) :
    ((Real.exp (-(Real.pi * cellQ lam mu a b mn) * x) : ℝ) : ℂ) = cellGauss lam mu a b x mn := by
  rw [cellGauss, Complex.ofReal_exp]
  congr 1
  rw [cellQ]
  push_cast
  ring

/-! ## The pair of weight `1 + ℓ` over the grid -/

/-- The cell pair of a grid cell. -/
def gridCellPair (N : ℕ) [NeZero N] (σ : ℤ) (l : ℕ) (hl : 1 ≤ l) (p : (Fin N × Fin N) × Fin 2) :
    WeakFEPair ℂ :=
  cellFEPair N (Real.sqrt 3 * N) (gxs N p) (gys N σ p) (Nat.cast_pos.mpr (NeZero.pos N))
    (sqrt_three_mul_pos N) l hl

/-- **The type-`ℓ` lattice theta as a weak FE-pair** (`k = 1 + ℓ`). -/
def pairL {N : ℕ} [NeZero N] (w : Fin N × Fin N → ℂ) (σ : ℤ) (l : ℕ) (hl : 1 ≤ l) : WeakFEPair ℂ :=
  finitePairK (gridCellPair N σ l hl) (1 + (l : ℝ)) (by positivity) (fun _ => rfl) (fun p => w p.1)

lemma pairL_k {N : ℕ} [NeZero N] (w : Fin N × Fin N → ℂ) (σ : ℤ) (l : ℕ) (hl : 1 ≤ l) :
    (pairL w σ l hl).k = 1 + l := rfl

lemma pairL_f₀ {N : ℕ} [NeZero N] (w : Fin N × Fin N → ℂ) (σ : ℤ) (l : ℕ) (hl : 1 ≤ l) :
    (pairL w σ l hl).f₀ = 0 := by
  simp [pairL, finitePairK, gridCellPair, cellFEPair_f₀]

lemma pairL_g₀ {N : ℕ} [NeZero N] (w : Fin N × Fin N → ℂ) (σ : ℤ) (l : ℕ) (hl : 1 ≤ l) :
    (pairL w σ l hl).g₀ = 0 := by
  simp [pairL, finitePairK, gridCellPair, cellFEPair_g₀]

/-- **`Λ` of the type-`ℓ` pair is entire.** -/
theorem differentiable_pairL_Λ {N : ℕ} [NeZero N] (w : Fin N × Fin N → ℂ) (σ : ℤ) (l : ℕ) (hl : 1 ≤ l) :
    Differentiable ℂ (pairL w σ l hl).Λ := fun _ =>
  (pairL w σ l hl).differentiableAt_Λ (Or.inr (pairL_f₀ w σ l hl)) (Or.inr (pairL_g₀ w σ l hl))

lemma pairL_f_apply {N : ℕ} [NeZero N] (w : Fin N × Fin N → ℂ) (σ : ℤ) (l : ℕ) (hl : 1 ≤ l) (x : ℝ) :
    (pairL w σ l hl).f x =
      ∑ p, w p.1 * cellTheta N (Real.sqrt 3 * N) (gxs N p) (gys N σ p) l x := by
  simp only [pairL, finitePairK, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rfl

/-- The cell series, reindexed by `(m, n) ↦ (m, σ n)`. -/
lemma hasSum_cellTheta_reindex (lam mu a b : ℝ) (hlam : 0 < lam) (hmu : 0 < mu) (l : ℕ) {x : ℝ} (hx : 0 < x)
    {σ : ℤ} (hσ : σ = 1 ∨ σ = -1) :
    HasSum (fun mn : ℤ × ℤ => cellZ lam mu a b (mn.1, σ * mn.2) ^ l * cellGauss lam mu a b x (mn.1, σ * mn.2))
      (cellTheta lam mu a b l x) := by
  have hs : Summable fun mn => cellZ lam mu a b mn ^ l * cellGauss lam mu a b x mn :=
    Summable.of_norm ((summable_cellTerm lam mu a b hlam hmu l hx).congr
      (fun mn => (norm_cellTerm lam mu a b l x mn).symm))
  have hσσ : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  let e : ℤ × ℤ ≃ ℤ × ℤ :=
    { toFun := fun mn => (mn.1, σ * mn.2)
      invFun := fun mn => (mn.1, σ * mn.2)
      left_inv := fun mn => Prod.ext rfl (by simp only; rw [← mul_assoc, hσσ, one_mul])
      right_inv := fun mn => Prod.ext rfl (by simp only; rw [← mul_assoc, hσσ, one_mul]) }
  exact (e.hasSum_iff (f := fun mn => cellZ lam mu a b mn ^ l * cellGauss lam mu a b x mn)).mpr hs.hasSum

/-- **The type-`ℓ` theta series on `ℤ²`.** If `F` is `w` read off the period grid, then
`(pairL w σ ℓ).f x = ∑_{(X,Y)} F(X,Y) φ(X + Y ω)^ℓ exp(−π |φ(X + Y ω)|² x)`. -/
theorem hasSum_pairL_f {N : ℕ} [NeZero N] (w : Fin N × Fin N → ℂ) (φ : K →+* ℂ) {σ : ℤ}
    (hσ : σ = 1 ∨ σ = -1) (hσc : 2 * φ ((omega : O) : K) + 1 = σ * (I * Real.sqrt 3)) (l : ℕ) (hl : 1 ≤ l)
    (F : ℤ × ℤ → ℂ) (hF : ∀ q, F (toXY N q) = w q.1.1) {x : ℝ} (hx : 0 < x) :
    HasSum (fun z : ℤ × ℤ => F z * φ (coordinateElement z.1 z.2 : K) ^ l *
        (Real.exp (-(Real.pi * ‖φ (coordinateElement z.1 z.2 : K)‖ ^ 2) * x) : ℂ))
      ((pairL w σ l hl).f x) := by
  rw [pairL_f_apply]
  have hcell : ∀ p : (Fin N × Fin N) × Fin 2, HasSum
      (fun mn : ℤ × ℤ => w p.1 * (cellZ N (Real.sqrt 3 * N) (gxs N p) (gys N σ p) (mn.1, σ * mn.2) ^ l *
        cellGauss N (Real.sqrt 3 * N) (gxs N p) (gys N σ p) x (mn.1, σ * mn.2)))
      (w p.1 * cellTheta N (Real.sqrt 3 * N) (gxs N p) (gys N σ p) l x) := fun p =>
    (hasSum_cellTheta_reindex _ _ _ _ (Nat.cast_pos.mpr (NeZero.pos N)) (sqrt_three_mul_pos N) l hx hσ).mul_left _
  have hT := hasSum_prod_finite (g := fun q : ((Fin N × Fin N) × Fin 2) × (ℤ × ℤ) =>
        w q.1.1 * (cellZ N (Real.sqrt 3 * N) (gxs N q.1) (gys N σ q.1) (q.2.1, σ * q.2.2) ^ l *
          cellGauss N (Real.sqrt 3 * N) (gxs N q.1) (gys N σ q.1) x (q.2.1, σ * q.2.2))) hcell
  let E := Equiv.ofBijective (toXY N) (toXY_bijective N)
  have key : (fun z : ℤ × ℤ => F z * φ (coordinateElement z.1 z.2 : K) ^ l *
      (Real.exp (-(Real.pi * ‖φ (coordinateElement z.1 z.2 : K)‖ ^ 2) * x) : ℂ)) ∘ E =
      fun q : ((Fin N × Fin N) × Fin 2) × (ℤ × ℤ) =>
        w q.1.1 * (cellZ N (Real.sqrt 3 * N) (gxs N q.1) (gys N σ q.1) (q.2.1, σ * q.2.2) ^ l *
          cellGauss N (Real.sqrt 3 * N) (gxs N q.1) (gys N σ q.1) x (q.2.1, σ * q.2.2)) := by
    funext q
    have hz := emb_toXY N φ hσc q
    simp only [Function.comp_apply, E, Equiv.ofBijective_apply]
    rw [hF, hz, norm_sq_cellZ, ofReal_exp_cellQ, mul_assoc]
  rw [← E.hasSum_iff, key]
  exact hT

/-- **The type-`ℓ` theta series over `O`.** -/
theorem hasSum_thetaL_O (χ : AngChar) [NeZero (periodOf χ)] {σ : ℤ} (hσ : σ = 1 ∨ σ = -1)
    (hσc : 2 * χ.emb ((omega : O) : K) + 1 = σ * (I * Real.sqrt 3)) (l : ℕ) (hl : 1 ≤ l) {x : ℝ} (hx : 0 < x) :
    HasSum (fun z : O => χ.residue (Ideal.Quotient.mk χ.modulus z) * χ.emb z ^ l *
        (Real.exp (-(Real.pi * ‖χ.emb z‖ ^ 2) * x) : ℂ))
      ((pairL (gridWeight χ) σ l hl).f x) := by
  have h := hasSum_pairL_f (gridWeight χ) χ.emb hσ hσc l hl (resLattice χ) (resLattice_toXY χ) hx
  rw [← (Equiv.ofBijective _ coordinateElement_bijective).hasSum_iff]
  convert h using 1
  funext z
  simp only [Function.comp_apply, Equiv.ofBijective_apply, resLattice]

/-! ## Mellin transform: `Re s > 1 + ℓ` -/

lemma summable_mellinCoeffL (χ : AngChar) (l : ℕ) {σ : ℝ} (hσ : 1 + l < σ) :
    Summable fun z : O => ‖χ.residue (Ideal.Quotient.mk χ.modulus z) * χ.emb z ^ l‖ /
      (Real.pi * ‖χ.emb z‖ ^ 2) ^ σ := by
  have hl0 : (0 : ℝ) ≤ l := Nat.cast_nonneg l
  have hs := (summable_normSq_rpow χ.emb (σ := σ - l / 2) (by linarith)).mul_left ((Real.pi ^ σ)⁻¹)
  refine hs.of_nonneg_of_le (fun z => by positivity) (fun z => ?_)
  by_cases hz : z = 0
  · simp [hz, Real.zero_rpow (show σ ≠ 0 by linarith)]
  have hr := one_le_normSq_emb χ.emb hz
  have hr0 : (0 : ℝ) < ‖χ.emb z‖ ^ 2 := by linarith
  simp only [hz, ite_false]
  rw [Real.mul_rpow Real.pi_pos.le hr0.le, norm_mul, norm_pow]
  have hpow : ‖χ.emb z‖ ^ l = (‖χ.emb z‖ ^ 2) ^ ((l : ℝ) / 2) := by
    rw [← Real.rpow_natCast_mul (norm_nonneg _)]
    push_cast
    rw [show (2 : ℝ) * (l / 2) = l by ring, Real.rpow_natCast]
  rw [hpow]
  have hpσ : 0 < Real.pi ^ σ := Real.rpow_pos_of_pos Real.pi_pos σ
  have hrσ : 0 < (‖χ.emb z‖ ^ 2) ^ σ := Real.rpow_pos_of_pos hr0 σ
  have hres := norm_residue_le_one χ (Ideal.Quotient.mk χ.modulus z)
  have hrl : 0 ≤ (‖χ.emb z‖ ^ 2) ^ ((l : ℝ) / 2) := by positivity
  rw [div_le_iff₀ (mul_pos hpσ hrσ)]
  have e : (Real.pi ^ σ)⁻¹ * (‖χ.emb z‖ ^ 2) ^ (-(σ - l / 2)) * (Real.pi ^ σ * (‖χ.emb z‖ ^ 2) ^ σ) =
      (‖χ.emb z‖ ^ 2) ^ ((l : ℝ) / 2) := by
    rw [show -(σ - l / 2) = (l : ℝ) / 2 - σ by ring, Real.rpow_sub hr0]
    field_simp
  rw [e]
  nlinarith

/-- **Mellin.** For `Re s > 1 + ℓ`, `Λ(s) = ∑_{z} Γ(s) χ_f(z) φ(z)^ℓ / (π |φ z|²)^s`. -/
theorem hasSum_pairL_Λ (χ : AngChar) [NeZero (periodOf χ)] {σ : ℤ} (hσ : σ = 1 ∨ σ = -1)
    (hσc : 2 * χ.emb ((omega : O) : K) + 1 = σ * (I * Real.sqrt 3)) (l : ℕ) (hl : 1 ≤ l) {s : ℂ}
    (hs : 1 + l < s.re) :
    HasSum (fun z : O => Complex.Gamma s * (χ.residue (Ideal.Quotient.mk χ.modulus z) * χ.emb z ^ l) /
        ((Real.pi * ‖χ.emb z‖ ^ 2 : ℝ) : ℂ) ^ s)
      ((pairL (gridWeight χ) σ l hl).Λ s) := by
  set P := pairL (gridWeight χ) σ l hl
  have hM := P.hasMellin (s := s) (by rw [pairL_k]; exact hs)
  have hp : ∀ z : O, χ.residue (Ideal.Quotient.mk χ.modulus z) * χ.emb z ^ l = 0 ∨
      0 < Real.pi * ‖χ.emb z‖ ^ 2 := by
    intro z
    by_cases hz : z = 0
    · left; simp [hz, zero_pow (show l ≠ 0 by omega)]
    · right; have := one_le_normSq_emb χ.emb hz; positivity
  have hF : ∀ t ∈ Ioi (0 : ℝ), HasSum (fun z : O => χ.residue (Ideal.Quotient.mk χ.modulus z) * χ.emb z ^ l *
      Real.exp (-(Real.pi * ‖χ.emb z‖ ^ 2) * t)) (P.f t - P.f₀) := by
    intro t ht
    rw [pairL_f₀, sub_zero]
    exact hasSum_thetaL_O χ hσ hσc l hl ht
  have hl0 : (0 : ℝ) ≤ l := Nat.cast_nonneg l
  have h := hasSum_mellin hp (by linarith) hF (summable_mellinCoeffL χ l hs)
  rw [hM.2] at h
  exact h

/-! ## The continuation for type `ℓ ≥ 1` -/

/-- For `z ≠ 0`, the Mellin summand is `6 Γ(s) π^(−s)` times the series term at `s − ℓ/2`. -/
lemma mellin_term_eqL (χ : AngChar) {l : ℕ} (hℓ : χ.ell = l) (s : ℂ) {z : O} (hz : z ≠ 0) :
    Complex.Gamma s * (χ.residue (Ideal.Quotient.mk χ.modulus z) * χ.emb z ^ l) /
        ((Real.pi * ‖χ.emb z‖ ^ 2 : ℝ) : ℂ) ^ s =
      6 * Complex.Gamma s * (Real.pi : ℂ) ^ (-s) * term χ (s - l / 2) z := by
  have hr := one_le_normSq_emb χ.emb hz
  have hn : 0 < ‖χ.emb z‖ := by nlinarith [norm_nonneg (χ.emb (z : K))]
  have hr0 : (0 : ℝ) < ‖χ.emb z‖ ^ 2 := by positivity
  have hrc : ((‖χ.emb z‖ ^ 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hr0.ne'
  have hπ : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hhalf : ((‖χ.emb z‖ ^ 2 : ℝ) : ℂ) ^ ((l : ℂ) / 2) = ((‖χ.emb z‖ : ℝ) : ℂ) ^ l := by
    rw [show ((l : ℂ) / 2) = (((l : ℝ) / 2 : ℝ) : ℂ) by push_cast; rfl, ← Complex.ofReal_cpow hr0.le,
      ← Complex.ofReal_pow]
    congr 1
    rw [← Real.rpow_natCast_mul (norm_nonneg _)]
    push_cast
    rw [show (2 : ℝ) * (l / 2) = l by ring, Real.rpow_natCast]
  unfold term coeff
  simp only [hz, ite_false, hℓ, zpow_natCast, angle]
  rw [Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg Real.pi_pos.le hr0.le,
    show -(s - l / 2) = -s + l / 2 by ring, Complex.cpow_add _ _ hrc, hhalf, Complex.cpow_neg,
    Complex.cpow_neg]
  have hnc : ((‖χ.emb z‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have hps : (Real.pi : ℂ) ^ s ≠ 0 := by
    rw [Complex.cpow_def_of_ne_zero hπ]; exact Complex.exp_ne_zero _
  rw [div_pow]
  field_simp

/-- The candidate continuation for type `ℓ`: `π^(w+ℓ/2) Γ(w+ℓ/2)⁻¹ Λ(w+ℓ/2) / 6`. -/
def contL (χ : AngChar) [NeZero (periodOf χ)] (σ : ℤ) (l : ℕ) (hl : 1 ≤ l) (w : ℂ) : ℂ :=
  (Real.pi : ℂ) ^ (w + l / 2) * (Complex.Gamma (w + l / 2))⁻¹ *
    (pairL (gridWeight χ) σ l hl).Λ (w + l / 2) / 6

lemma differentiable_contL (χ : AngChar) [NeZero (periodOf χ)] (σ : ℤ) (l : ℕ) (hl : 1 ≤ l) :
    Differentiable ℂ (contL χ σ l hl) := by
  intro w
  have h1 : DifferentiableAt ℂ (fun w : ℂ => (Real.pi : ℂ) ^ (w + l / 2)) w :=
    (differentiableAt_id.add_const _).const_cpow (Or.inl (by exact_mod_cast Real.pi_ne_zero))
  have h2 : DifferentiableAt ℂ (fun w : ℂ => (Complex.Gamma (w + l / 2))⁻¹) w :=
    (Complex.differentiable_one_div_Gamma (w + l / 2)).comp w (differentiableAt_id.add_const _)
      |>.congr_of_eventuallyEq (Filter.Eventually.of_forall (fun v => by simp))
  have h3 : DifferentiableAt ℂ (fun w : ℂ => (pairL (gridWeight χ) σ l hl).Λ (w + l / 2)) w :=
    (differentiable_pairL_Λ _ _ _ _ (w + l / 2)).comp w (differentiableAt_id.add_const _)
  exact ((h1.mul h2).mul h3).div_const 6

/-- On `Re w > 1 + ℓ/2` the candidate is the series. -/
lemma contL_eq_series (χ : AngChar) [NeZero (periodOf χ)] {σ : ℤ} (hσ : σ = 1 ∨ σ = -1)
    (hσc : 2 * χ.emb ((omega : O) : K) + 1 = σ * (I * Real.sqrt 3)) {l : ℕ} (hl : 1 ≤ l) (hℓ : χ.ell = l)
    {w : ℂ} (hw : 1 + (l : ℝ) / 2 < w.re) :
    contL χ σ l hl w = series χ w := by
  set s := w + l / 2 with hsdef
  have hsre : s.re = w.re + l / 2 := by simp [hsdef]
  have hs : 1 + l < s.re := by rw [hsre]; linarith
  have hl0 : (0 : ℝ) ≤ l := Nat.cast_nonneg l
  have hΓ : Complex.Gamma s ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by linarith)
  have hπ : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hπs : (Real.pi : ℂ) ^ s ≠ 0 := by
    rw [Complex.cpow_def_of_ne_zero hπ]; exact Complex.exp_ne_zero _
  have hw' : s - l / 2 = w := by simp [hsdef]
  have h := hasSum_pairL_Λ χ hσ hσc l hl hs
  have hser : HasSum (fun z : O => 6 * Complex.Gamma s * (Real.pi : ℂ) ^ (-s) * term χ (s - l / 2) z)
      (6 * Complex.Gamma s * (Real.pi : ℂ) ^ (-s) * series χ (s - l / 2)) :=
    (hasSum_series χ (by rw [hw']; linarith)).mul_left _
  have heq : (fun z : O => Complex.Gamma s * (χ.residue (Ideal.Quotient.mk χ.modulus z) * χ.emb z ^ l) /
        ((Real.pi * ‖χ.emb z‖ ^ 2 : ℝ) : ℂ) ^ s) =
      fun z : O => 6 * Complex.Gamma s * (Real.pi : ℂ) ^ (-s) * term χ (s - l / 2) z := by
    funext z
    by_cases hz : z = 0
    · simp [hz, term, zero_pow (show l ≠ 0 by omega)]
    · exact mellin_term_eqL χ hℓ s hz
  rw [heq] at h
  have hΛ := h.unique hser
  unfold contL
  rw [← hsdef, hΛ, hw', Complex.cpow_neg]
  field_simp

/-- **Type `ℓ ≥ 1`, modulus `≠ 0`: the continuation exists.** -/
theorem hasContinuation_of_ell_pos {χ : AngChar} {l : ℕ} (hl : 1 ≤ l) (hℓ : χ.ell = l)
    (hm : χ.modulus ≠ ⊥) : HasContinuation χ := by
  have : NeZero (periodOf χ) := ⟨(periodOf_pos hm).ne'⟩
  obtain ⟨σ, hσ, hσc⟩ := two_emb_omega_add_one χ.emb
  refine ⟨contL χ σ l hl, (differentiable_contL χ σ l hl).differentiableOn, ?_⟩
  have hU : IsOpen {w : ℂ | 1 < w.re} := isOpen_lt continuous_const Complex.continuous_re
  have hconn : IsPreconnected {w : ℂ | 1 < w.re} := (convex_halfSpace_re_gt 1).isPreconnected
  have hl0 : (0 : ℝ) ≤ l := Nat.cast_nonneg l
  have h2 : ((l : ℂ) + 2) ∈ {w : ℂ | 1 < w.re} := by simp; linarith
  have hA : AnalyticOnNhd ℂ (contL χ σ l hl) {w : ℂ | 1 < w.re} :=
    (differentiable_contL χ σ l hl).differentiableOn.analyticOnNhd hU
  have hB : AnalyticOnNhd ℂ (series χ) {w : ℂ | 1 < w.re} :=
    (differentiableOn_series χ).analyticOnNhd hU
  have hev : contL χ σ l hl =ᶠ[nhds ((l : ℂ) + 2)] series χ := by
    have hopen : IsOpen {w : ℂ | 1 + (l : ℝ) / 2 < w.re} := isOpen_lt continuous_const Complex.continuous_re
    have hmem : ((l : ℂ) + 2) ∈ {w : ℂ | 1 + (l : ℝ) / 2 < w.re} := by simp; linarith
    filter_upwards [hopen.mem_nhds hmem] with w hw
    exact contL_eq_series χ hσ hσc hl hℓ hw
  intro w hw
  exact hA.eqOn_of_preconnected_of_eventuallyEq hB hconn h2 hev hw

/-! ## Assembly: every infinity type -/

/-- Positive type, any modulus. -/
theorem hasContinuation_of_ell_pos' {χ : AngChar} (hℓ : 0 < χ.ell) : HasContinuation χ := by
  by_cases hm : χ.modulus = ⊥
  · exact hasContinuation_of_modulus_eq_bot hm
  · exact hasContinuation_of_ell_pos (l := χ.ell.toNat) (by omega) (by omega) hm

/-- **Gap G1 is closed.** Every unitary Hecke character of `ℚ(ζ₃)`, of any infinity type, has a continuation to
`ℂ ∖ {0, 1}`. -/
theorem hasContinuation_all (χ : AngChar) : HasContinuation χ := by
  rcases lt_trichotomy χ.ell 0 with h | h | h
  · exact hasContinuation_of_conj (hasContinuation_of_ell_pos' (show 0 < (conjChar χ).ell by
      simp only [conjChar]; omega))
  · exact hasContinuation_of_ell_eq_zero' h
  · exact hasContinuation_of_ell_pos' h

/-- **Conditional 7/8 for every infinity type, continuation proved.** Given only rung 2's `GapPartI` and
`GapPartII` for every `ℓ`, every unitary Hecke character of `ℚ(ζ₃)` has a continuation `L` to `ℂ ∖ {0, 1}`, equal
to the absolutely convergent series on `Re s > 1`, unique, and with no zero in `Re s > 7/8`, `s ≠ 1`. -/
theorem sevenEighths_of_parts (h1 : ∀ ℓ, GapPartI ℓ) (h2 : ∀ ℓ, GapPartII ℓ) (χ : AngChar) :
    ∃ L : ℂ → ℂ, IsContinuation χ L ∧
      (∀ s : ℂ, 1 < s.re → HasSum (term χ s) (L s)) ∧
      (∀ G, IsContinuation χ G → EqOn G L ({0, 1} : Set ℂ)ᶜ) ∧
      (∀ s : ℂ, (7 / 8 : ℝ) < s.re → s ≠ 1 → L s ≠ 0) :=
  sevenEighths_continuation hasContinuation_all h1 h2 χ

end

end HeckeInfType
