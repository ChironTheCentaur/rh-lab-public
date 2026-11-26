import LeanClassics.Hecke.Defs

/-!
# The Hecke L-function bridge

OpenAI's `OAI.SevenEighths.HeckeFamily.LFunction χ s` (restated verbatim in `HeckeBridge.Defs`) is
defined as `(1/6) · π^s · Γ(s)⁻¹ · Λ(s)`, where `Λ` is the completed function of a weighted sum of
products of Hurwitz theta kernels over a period grid. This file proves that for `Re s > 1` it is the
Hecke L-series of the character, summed over the nonzero elements of `O = 𝓞 ℚ(ζ₃)`:

* `hasSum_LFunction_int`: `LFunction χ s = (1/6) ∑_{(X,Y) ≠ 0} χ(X + Yω) (X² − XY + Y²)^(−s)`;
* `hasSum_LFunction`: for every embedding `φ : K →+* ℂ`,
  `LFunction χ s = (1/6) ∑_{z ∈ O, z ≠ 0} χ(z) |φ z|^(−2s)`;
* `differentiableAt_LFunction`: `LFunction χ` is complex differentiable at every `s ≠ 0, 1`;
* `eqOn_LFunction_of_differentiableOn`: any function differentiable on `ℂ ∖ {0, 1}` that agrees
  with the Dirichlet series on `Re s > 1` equals `LFunction χ` on `ℂ ∖ {0, 1}`.
-/

namespace HeckeBridge

open OAI.SevenEighths OAI.SevenEighths.ThetaProduct OAI.SevenEighths.EisensteinTheta
  OAI.SevenEighths.HeckeTheta OAI.SevenEighths.HeckeFamily
open Set Filter

noncomputable section

/-! ## The norm form -/

/-- The norm form `X² − XY + Y²` of `ℤ[ω]`. -/
def normForm (z : ℤ × ℤ) : ℤ := z.1 ^ 2 - z.1 * z.2 + z.2 ^ 2

lemma normForm_pos {z : ℤ × ℤ} (hz : z ≠ 0) : 0 < normForm z := by
  obtain ⟨X, Y⟩ := z
  by_contra h
  rw [not_lt] at h
  simp only [normForm] at h
  have hY2 : Y ^ 2 = 0 := le_antisymm (by nlinarith [sq_nonneg (2 * X - Y)]) (sq_nonneg _)
  have hY : Y = 0 := pow_eq_zero_iff (two_ne_zero) |>.mp hY2
  subst hY
  have hX : X = 0 := pow_eq_zero_iff (two_ne_zero) |>.mp (le_antisymm (by nlinarith) (sq_nonneg _))
  exact hz (by simp [hX])

lemma normForm_nonneg (z : ℤ × ℤ) : 0 ≤ normForm z := by
  by_cases hz : z = 0
  · simp [hz, normForm]
  · exact (normForm_pos hz).le

/-- `max(|X|,|Y|)² ≤ 2 (X² − XY + Y²)`. -/
lemma sq_max_le_two_mul_normForm (z : ℤ × ℤ) :
    (max |(z.1 : ℝ)| |(z.2 : ℝ)|) ^ 2 ≤ 2 * (normForm z : ℝ) := by
  obtain ⟨X, Y⟩ := z
  simp only [normForm]
  push_cast
  have h : (X : ℝ) ^ 2 + (Y : ℝ) ^ 2 ≤ 2 * ((X : ℝ) ^ 2 - X * Y + (Y : ℝ) ^ 2) := by
    nlinarith [sq_nonneg ((X : ℝ) - Y)]
  rcases le_total |(X : ℝ)| |(Y : ℝ)| with hxy | hxy
  · rw [max_eq_right hxy, sq_abs]; nlinarith [sq_nonneg (X : ℝ)]
  · rw [max_eq_left hxy, sq_abs]; nlinarith [sq_nonneg (Y : ℝ)]

/-! ## One term of the finite pair: a product of two one-dimensional theta series -/

lemma parityPair_f (a b L : ℝ) (hL : 0 < L) (e : Fin 2) (x : ℝ) :
    (parityPair a b L hL e).f x =
      ((HurwitzZeta.evenKernel (xShift a b L e) (L ^ 2 * x) *
        HurwitzZeta.evenKernel (yShift b L e) (3 * L ^ 2 * x) : ℝ) : ℂ) := by
  rw [Complex.ofReal_mul]
  rfl

lemma hasSum_parityPair_f (a b L : ℝ) (hL : 0 < L) (e : Fin 2) {x : ℝ} (hx : 0 < x) :
    HasSum (fun mn : ℤ × ℤ =>
      ((Real.exp (-Real.pi * (mn.1 + xShift a b L e) ^ 2 * (L ^ 2 * x)) *
        Real.exp (-Real.pi * (mn.2 + yShift b L e) ^ 2 * (3 * L ^ 2 * x)) : ℝ) : ℂ))
      ((parityPair a b L hL e).f x) := by
  have h1 := HurwitzZeta.hasSum_int_evenKernel (xShift a b L e) (mul_pos (pow_pos hL 2) hx)
  have h2 := HurwitzZeta.hasSum_int_evenKernel (yShift b L e)
    (mul_pos (mul_pos (by norm_num : (0:ℝ) < 3) (pow_pos hL 2)) hx)
  have h := h1.mul h2 (Summable.mul_of_nonneg h1.summable h2.summable
    (fun _ => (Real.exp_pos _).le) (fun _ => (Real.exp_pos _).le))
  rw [parityPair_f]
  exact Complex.hasSum_ofReal.mpr h

/-! ## The period grid parametrises `ℤ²` -/

/-- The point `(X, Y) = (a + N(m+n), b + N(2n+e))` of `ℤ²` attached to a grid point `(a, b)`, a parity
`e` and a lattice point `(m, n)` of the `(a, b, e)` theta product. -/
def toXY (N : ℕ) (q : ((Fin N × Fin N) × Fin 2) × (ℤ × ℤ)) : ℤ × ℤ :=
  (((q.1.1.1 : ℕ) : ℤ) + N * (q.2.1 + q.2.2),
    ((q.1.1.2 : ℕ) : ℤ) + N * (2 * q.2.2 + ((q.1.2 : ℕ) : ℤ)))

lemma eq_of_add_mul_eq {N a a' k k' : ℤ} (hN : 0 < N) (ha : 0 ≤ a) (ha' : a < N) (hb : 0 ≤ a')
    (hb' : a' < N) (h : a + N * k = a' + N * k') : a = a' ∧ k = k' := by
  have hk : k = k' := by
    rcases lt_trichotomy k k' with hlt | heq | hgt
    · have : N * k + N ≤ N * k' := by nlinarith
      linarith
    · exact heq
    · have : N * k' + N ≤ N * k := by nlinarith
      linarith
  subst hk
  exact ⟨by linarith, rfl⟩

lemma toXY_bijective (N : ℕ) [NeZero N] : Function.Bijective (toXY N) := by
  have hN : (0 : ℤ) < N := by exact_mod_cast NeZero.pos N
  constructor
  · rintro ⟨⟨⟨a, b⟩, e⟩, ⟨m, n⟩⟩ ⟨⟨⟨a', b'⟩, e'⟩, ⟨m', n'⟩⟩ h
    simp only [toXY, Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    have ha := a.isLt; have ha' := a'.isLt; have hb := b.isLt; have hb' := b'.isLt
    have he := e.isLt; have he' := e'.isLt
    obtain ⟨hbb, ht⟩ := eq_of_add_mul_eq hN (by positivity) (by exact_mod_cast hb) (by positivity)
      (by exact_mod_cast hb') h2
    have hee : (e : ℕ) = e' := by omega
    have hnn : n = n' := by omega
    subst hnn
    obtain ⟨haa, hmm⟩ := eq_of_add_mul_eq hN (by positivity) (by exact_mod_cast ha) (by positivity)
      (by exact_mod_cast ha') h1
    have hmm' : m = m' := by linarith
    subst hmm'
    simp only [Prod.mk.injEq, and_true]
    refine ⟨⟨Fin.ext (by exact_mod_cast haa), Fin.ext (by exact_mod_cast hbb)⟩, Fin.ext hee⟩
  · rintro ⟨X, Y⟩
    have hXr := Int.emod_nonneg X hN.ne'
    have hXr' := Int.emod_lt_of_pos X hN
    have hYr := Int.emod_nonneg Y hN.ne'
    have hYr' := Int.emod_lt_of_pos Y hN
    have hX := Int.emod_add_mul_ediv X N
    have hY := Int.emod_add_mul_ediv Y N
    have ht := Int.emod_add_mul_ediv (Y / N) 2
    have htr := Int.emod_nonneg (Y / N) (two_ne_zero)
    have htr' := Int.emod_lt_of_pos (Y / N) (two_pos)
    refine ⟨⟨⟨⟨⟨(X % N).toNat, by omega⟩, ⟨(Y % N).toNat, by omega⟩⟩, ⟨(Y / N % 2).toNat, by omega⟩⟩,
      (X / N - Y / N / 2, Y / N / 2)⟩, ?_⟩
    simp only [toXY, Prod.mk.injEq]
    rw [Int.toNat_of_nonneg hXr, Int.toNat_of_nonneg hYr, Int.toNat_of_nonneg htr]
    constructor
    · linear_combination hX
    · linear_combination hY + (N : ℤ) * ht

/-! ## Coefficients are periodic -/

lemma elementCoeff_add (χ : Character) (x y k l : ℤ) :
    elementCoeff χ (coordinateElement (x + χ.period * k) (y + χ.period * l)) =
      elementCoeff χ (coordinateElement x y) := by
  unfold elementCoeff
  congr 1
  rw [Ideal.Quotient.eq]
  have : coordinateElement (x + χ.period * k) (y + χ.period * l) - coordinateElement x y =
      (χ.period : O) * ((k : O) + (l : O) * omega) := by
    simp only [coordinateElement]
    push_cast
    ring
  rw [this]
  exact Ideal.mul_mem_right _ _ χ.period_mem

lemma coeff_toXY (χ : Character) (q : ((Fin χ.period × Fin χ.period) × Fin 2) × (ℤ × ℤ)) :
    elementCoeff χ (coordinateElement (toXY χ.period q).1 (toXY χ.period q).2) =
      coefficients χ q.1.1 := by
  simp only [toXY]
  rw [elementCoeff_add]
  rfl

/-- The coefficients are bounded (they take finitely many values). -/
lemma norm_elementCoeff_le (χ : Character) (z : ℤ × ℤ) :
    ‖elementCoeff χ (coordinateElement z.1 z.2)‖ ≤ ∑ ab, ‖coefficients χ ab‖ := by
  obtain ⟨q, hq⟩ := (toXY_bijective χ.period).2 z
  rw [← hq, coeff_toXY]
  exact Finset.single_le_sum (f := fun ab => ‖coefficients χ ab‖) (fun _ _ => norm_nonneg _)
    (Finset.mem_univ _)

/-! ## The theta function of the finite pair is the lattice theta series -/

lemma hasSum_prod_finite {ι β : Type*} [Fintype ι] {g : ι × β → ℂ} {S : ι → ℂ}
    (h : ∀ i, HasSum (fun b => g (i, b)) (S i)) : HasSum g (∑ i, S i) := by
  classical
  have h' : ∀ i, HasSum (fun q : ι × β => if q.1 = i then g q else 0) (S i) := by
    intro i
    rw [← (Prod.mk_right_injective i).hasSum_iff]
    · simpa [Function.comp_def] using h i
    · intro q hq
      rw [if_neg]
      rintro rfl
      exact hq ⟨q.2, rfl⟩
  convert hasSum_sum (fun i (_ : i ∈ Finset.univ) => h' i) using 1
  funext q
  simp

lemma pair_f_apply {N : ℕ} [NeZero N] (w : Fin N × Fin N → ℂ) (x : ℝ) :
    (pair w).f x = ∑ p : (Fin N × Fin N) × Fin 2,
      w p.1 * (parityPair p.1.1 p.1.2 N (Nat.cast_pos.mpr (NeZero.pos N)) p.2).f x := by
  simp only [pair, finitePair, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]

theorem hasSum_pair_f (χ : Character) {x : ℝ} (hx : 0 < x) :
    HasSum (fun z : ℤ × ℤ => elementCoeff χ (coordinateElement z.1 z.2) *
      (Real.exp (-(Real.pi * normForm z) * x) : ℂ)) ((pair (coefficients χ)).f x) := by
  rw [pair_f_apply]
  have hT := hasSum_prod_finite (ι := (Fin χ.period × Fin χ.period) × Fin 2) (β := ℤ × ℤ)
    (g := fun q => coefficients χ q.1.1 *
        ((Real.exp (-Real.pi * (q.2.1 + xShift (q.1.1.1 : ℝ) (q.1.1.2 : ℝ) χ.period q.1.2) ^ 2 *
          ((χ.period : ℝ) ^ 2 * x)) *
        Real.exp (-Real.pi * (q.2.2 + yShift (q.1.1.2 : ℝ) χ.period q.1.2) ^ 2 *
          (3 * (χ.period : ℝ) ^ 2 * x)) : ℝ) : ℂ))
    (fun p => (hasSum_parityPair_f (p.1.1 : ℝ) (p.1.2 : ℝ) χ.period
      (Nat.cast_pos.mpr (NeZero.pos χ.period)) p.2 hx).mul_left (coefficients χ p.1))
  let E := Equiv.ofBijective (toXY χ.period) (toXY_bijective χ.period)
  have key : (fun z : ℤ × ℤ => elementCoeff χ (coordinateElement z.1 z.2) *
      (Real.exp (-(Real.pi * normForm z) * x) : ℂ)) ∘ E =
      fun q => coefficients χ q.1.1 *
        ((Real.exp (-Real.pi * (q.2.1 + xShift (q.1.1.1 : ℝ) (q.1.1.2 : ℝ) χ.period q.1.2) ^ 2 *
          ((χ.period : ℝ) ^ 2 * x)) *
        Real.exp (-Real.pi * (q.2.2 + yShift (q.1.1.2 : ℝ) χ.period q.1.2) ^ 2 *
          (3 * (χ.period : ℝ) ^ 2 * x)) : ℝ) : ℂ) := by
    funext q
    simp only [Function.comp_apply, E, Equiv.ofBijective_apply]
    rw [coeff_toXY]
    congr 2
    rw [← Real.exp_add]
    congr 1
    obtain ⟨⟨⟨a, b⟩, e⟩, ⟨m, n⟩⟩ := q
    have hL : (χ.period : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne χ.period)
    simp only [toXY, normForm, xShift, yShift]
    push_cast
    field_simp
    ring
  rw [← E.hasSum_iff, key]
  exact hT

/-! ## The constant term `f₀` -/

lemma parityPair_f₀ (a b L : ℝ) (hL : 0 < L) (e : Fin 2) :
    (parityPair a b L hL e).f₀ =
      (if ((xShift a b L e : ℝ) : UnitAddCircle) = 0 then 1 else 0) *
        (if ((yShift b L e : ℝ) : UnitAddCircle) = 0 then 1 else 0) := rfl

lemma grid_f₀ (N : ℕ) [NeZero N] (p : (Fin N × Fin N) × Fin 2) :
    (parityPair p.1.1 p.1.2 N (Nat.cast_pos.mpr (NeZero.pos N)) p.2).f₀ =
      if p = ((0, 0), 0) then 1 else 0 := by
  obtain ⟨⟨a, b⟩, e⟩ := p
  rw [parityPair_f₀]
  have hL : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have ha : ((a : ℕ) : ℝ) + 1 ≤ N := by exact_mod_cast a.isLt
  have hb : ((b : ℕ) : ℝ) + 1 ≤ N := by exact_mod_cast b.isLt
  have he : ((e : ℕ) : ℝ) ≤ 1 := by exact_mod_cast Nat.lt_succ_iff.mp e.isLt
  have hy : yShift ((b : ℕ) : ℝ) N e ∈ Ico (0 : ℝ) 1 := by
    unfold yShift
    refine ⟨by positivity, ?_⟩
    rw [div_lt_one (by positivity)]
    nlinarith
  dsimp only
  simp only [AddCircle.coe_eq_zero_iff_of_mem_Ico hy]
  by_cases hys : yShift ((b : ℕ) : ℝ) N e = 0
  · have hbe : ((b : ℕ) : ℝ) + N * ((e : ℕ) : ℝ) = 0 := by
      unfold yShift at hys
      rcases div_eq_zero_iff.mp hys with h | h
      · exact h
      · exact absurd h (by positivity)
    have hb0 : (b : ℕ) = 0 := by
      have : ((b : ℕ) : ℝ) = 0 := by nlinarith [(Nat.cast_nonneg (e : ℕ) : (0 : ℝ) ≤ _)]
      exact_mod_cast this
    have he0 : (e : ℕ) = 0 := by
      have : ((e : ℕ) : ℝ) = 0 := by
        have h1 : N * ((e : ℕ) : ℝ) = 0 := by rw [hb0] at hbe; simpa using hbe
        rcases mul_eq_zero.mp h1 with h | h
        · exact absurd h hL.ne'
        · exact h
      exact_mod_cast this
    have hx : xShift ((a : ℕ) : ℝ) ((b : ℕ) : ℝ) N e ∈ Ico (0 : ℝ) 1 := by
      unfold xShift
      rw [hb0, he0]
      simp only [Nat.cast_zero, sub_zero, mul_zero]
      refine ⟨by positivity, ?_⟩
      rw [div_lt_one (by positivity)]
      nlinarith
    simp only [hys, if_true, mul_one, AddCircle.coe_eq_zero_iff_of_mem_Ico hx]
    have key : xShift ((a : ℕ) : ℝ) ((b : ℕ) : ℝ) N e = 0 ↔ ((a, b), e) = ((0, 0), (0 : Fin 2)) := by
      unfold xShift
      rw [hb0, he0]
      simp only [Prod.mk.injEq, Fin.ext_iff, Fin.val_zero, hb0, he0, and_true]
      push_cast
      constructor
      · intro h
        rcases div_eq_zero_iff.mp h with h | h
        · exact_mod_cast (by linarith : ((a : ℕ) : ℝ) = 0)
        · exact absurd h (by positivity)
      · intro h; rw [h]; simp
    simp only [key]
  · simp only [hys, if_false, mul_zero]
    symm
    apply if_neg
    intro hp
    apply hys
    simp only [Prod.mk.injEq] at hp
    obtain ⟨⟨-, rfl⟩, rfl⟩ := hp
    simp [yShift]

lemma pair_f₀_eq {N : ℕ} [NeZero N] (w : Fin N × Fin N → ℂ) : (pair w).f₀ = w (0, 0) := by
  change ∑ p : (Fin N × Fin N) × Fin 2,
      w p.1 * (parityPair p.1.1 p.1.2 N (Nat.cast_pos.mpr (NeZero.pos N)) p.2).f₀ = _
  simp only [grid_f₀, mul_ite, mul_one, mul_zero]
  simp

/-- The coefficient of the lattice Dirichlet series: `χ(X + Yω)`, and `0` at the origin. -/
def coeffA (χ : Character) (z : ℤ × ℤ) : ℂ :=
  if z = 0 then 0 else elementCoeff χ (coordinateElement z.1 z.2)

theorem hasSum_pair_f_sub (χ : Character) {x : ℝ} (hx : 0 < x) :
    HasSum (fun z : ℤ × ℤ => coeffA χ z * (Real.exp (-(Real.pi * normForm z) * x) : ℂ))
      ((pair (coefficients χ)).f x - (pair (coefficients χ)).f₀) := by
  classical
  have h := (hasSum_pair_f χ hx).update 0 0
  rw [pair_f₀_eq]
  convert h using 1
  try any_goals with_reducible_and_instances rfl
  · funext z
    by_cases hz : z = 0
    · simp [coeffA, hz]
    · simp [coeffA, hz, Function.update]
  · simp only [normForm, Prod.fst_zero, Prod.snd_zero]
    simp only [coefficients]
    simp
    ring

/-! ## Mellin transform: the Dirichlet series for `Re s > 1` -/

lemma summable_coeffA (χ : Character) {σ : ℝ} (hσ : 1 < σ) :
    Summable fun z : ℤ × ℤ => ‖coeffA χ z‖ / (Real.pi * normForm z) ^ σ := by
  set B := ∑ ab, ‖coefficients χ ab‖
  have hB : 0 ≤ B := Finset.sum_nonneg (fun _ _ => norm_nonneg _)
  let v : ℤ × ℤ → (Fin 2 → ℤ) := fun z => ![z.1, z.2]
  have hv : Function.Injective v := by
    intro z z' h
    have h0 := congr_fun h 0
    have h1 := congr_fun h 1
    simp only [v, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
    exact Prod.ext h0 h1
  have hsum := ((EisensteinSeries.summable_one_div_norm_rpow (k := 2 * σ) (by linarith)).comp_injective
    hv).mul_left (B * 2 ^ σ)
  refine hsum.of_nonneg_of_le (fun z => div_nonneg (norm_nonneg _) (Real.rpow_nonneg
    (mul_nonneg Real.pi_pos.le (by exact_mod_cast normForm_nonneg z)) _)) (fun z => ?_)
  by_cases hz : z = 0
  · simp only [coeffA, hz, if_true, norm_zero, zero_div, Function.comp_apply]
    positivity
  have hQ : (0 : ℝ) < normForm z := by exact_mod_cast normForm_pos hz
  have hnorm : ‖v z‖ = max |(z.1 : ℝ)| |(z.2 : ℝ)| := by
    rw [EisensteinSeries.norm_eq_max_natAbs]
    simp [v, Nat.cast_max, Nat.cast_natAbs]
  have hm : 0 < ‖v z‖ := norm_pos_iff.mpr
    (fun h => hz (hv (h.trans (by ext i; fin_cases i <;> simp [v]))))
  have hA : ‖coeffA χ z‖ ≤ B := by
    simp only [coeffA, hz, if_false]
    exact norm_elementCoeff_le χ z
  simp only [Function.comp_apply]
  have hle : (‖v z‖ ^ 2) ^ σ ≤ (2 * (normForm z : ℝ)) ^ σ := by
    apply Real.rpow_le_rpow (by positivity) _ (by linarith)
    rw [hnorm]; exact sq_max_le_two_mul_normForm z
  have hpow : ‖v z‖ ^ (2 * σ) = (‖v z‖ ^ 2) ^ σ := by
    rw [Real.rpow_mul (norm_nonneg _)]; norm_cast
  have hπQ : (normForm z : ℝ) ^ σ ≤ (Real.pi * normForm z) ^ σ := by
    apply Real.rpow_le_rpow hQ.le _ (by linarith)
    nlinarith [Real.pi_gt_three]
  rw [div_le_iff₀ (by positivity), Real.rpow_neg (norm_nonneg _), hpow]
  have h2 : (2 * (normForm z : ℝ)) ^ σ = 2 ^ σ * (normForm z : ℝ) ^ σ :=
    Real.mul_rpow (by norm_num) hQ.le
  have hpos : 0 < (‖v z‖ ^ 2) ^ σ := by positivity
  calc ‖coeffA χ z‖ ≤ B := hA
    _ = B * ((‖v z‖ ^ 2) ^ σ)⁻¹ * (‖v z‖ ^ 2) ^ σ := by field_simp
    _ ≤ B * ((‖v z‖ ^ 2) ^ σ)⁻¹ * (2 ^ σ * (Real.pi * normForm z) ^ σ) := by
        gcongr
        calc (‖v z‖ ^ 2) ^ σ ≤ 2 ^ σ * (normForm z : ℝ) ^ σ := h2 ▸ hle
          _ ≤ 2 ^ σ * (Real.pi * normForm z) ^ σ := by gcongr
    _ = B * 2 ^ σ * ((‖v z‖ ^ 2) ^ σ)⁻¹ * (Real.pi * normForm z) ^ σ := by ring

/-- For `Re s > 1`, the continued lattice function is the lattice Dirichlet series
`∑_{(X,Y) ≠ 0} χ(X + Yω) / (X² − XY + Y²)^s`. -/
theorem hasSum_continuedLattice (χ : Character) {s : ℂ} (hs : 1 < s.re) :
    HasSum (fun z : ℤ × ℤ => coeffA χ z / (normForm z : ℂ) ^ s) (continuedLattice χ s) := by
  have hp : ∀ z, coeffA χ z = 0 ∨ 0 < Real.pi * (normForm z : ℝ) := by
    intro z
    by_cases hz : z = 0
    · left; simp [coeffA, hz]
    · right; exact mul_pos Real.pi_pos (by exact_mod_cast normForm_pos hz)
  have hm := hasSum_mellin (a := coeffA χ) (p := fun z => Real.pi * normForm z)
    (F := fun x => (pair (coefficients χ)).f x - (pair (coefficients χ)).f₀) hp (by linarith)
    (fun t ht => hasSum_pair_f_sub χ ht) (summable_coeffA χ hs)
  have hM := ((pair (coefficients χ)).hasMellin (s := s) (by exact hs)).2
  rw [hM] at hm
  have hΓ : Complex.Gamma s ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by linarith)
  have hπ : (Real.pi : ℂ) ^ s ≠ 0 :=
    Complex.cpow_ne_zero_iff_of_exponent_ne_zero (by rintro rfl; norm_num at hs) |>.mpr
      (by exact_mod_cast Real.pi_ne_zero)
  have h := hm.mul_left ((Real.pi : ℂ) ^ s * (Complex.Gamma s)⁻¹)
  unfold continuedLattice latticeL completed
  convert h using 1
  try any_goals with_reducible_and_instances rfl
  funext z
  by_cases hz : z = 0
  · simp [coeffA, hz]
  have hQ : (0 : ℝ) < normForm z := by exact_mod_cast normForm_pos hz
  have hQs : ((normForm z : ℝ) : ℂ) ^ s ≠ 0 :=
    Complex.cpow_ne_zero_iff_of_exponent_ne_zero (by rintro rfl; norm_num at hs) |>.mpr
      (by exact_mod_cast hQ.ne')
  rw [Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg Real.pi_pos.le hQ.le]
  push_cast at hQs ⊢
  field_simp

/-- **The bridge, lattice form.** For `Re s > 1`, OpenAI's `LFunction χ s` is
`(1/6) ∑_{(X,Y) ∈ ℤ², (X,Y) ≠ 0} χ(X + Yω) · (X² − XY + Y²)^(−s)`. -/
theorem hasSum_LFunction_int (χ : Character) {s : ℂ} (hs : 1 < s.re) :
    HasSum (fun z : ℤ × ℤ =>
      (if z = 0 then 0 else
        elementCoeff χ (coordinateElement z.1 z.2) * ((z.1 ^ 2 - z.1 * z.2 + z.2 ^ 2 : ℤ) : ℂ) ^ (-s)) / 6)
      (LFunction χ s) := by
  have h := (hasSum_continuedLattice χ hs).div_const 6
  unfold LFunction
  convert h using 1
  try any_goals with_reducible_and_instances rfl
  funext z
  by_cases hz : z = 0
  · simp [coeffA, hz]
  · simp only [coeffA, hz, if_false, normForm, Complex.cpow_neg, div_eq_mul_inv]

/-! ## From `ℤ²` to `O = ℤ[ω]` -/

/-- `ω² + ω + 1 = 0` in `K`. -/
lemma omega_sq_add_omega_add_one : ((omega : O) : K) ^ 2 + (omega : O) + 1 = 0 := by
  have hζ := IsCyclotomicExtension.zeta_spec 3 ℚ K
  have hω : ((omega : O) : K) = IsCyclotomicExtension.zeta 3 ℚ K := rfl
  rw [hω]
  have h : (IsCyclotomicExtension.zeta 3 ℚ K - 1) *
      (IsCyclotomicExtension.zeta 3 ℚ K ^ 2 + IsCyclotomicExtension.zeta 3 ℚ K + 1) = 0 := by
    have : (IsCyclotomicExtension.zeta 3 ℚ K - 1) *
        (IsCyclotomicExtension.zeta 3 ℚ K ^ 2 + IsCyclotomicExtension.zeta 3 ℚ K + 1) =
        IsCyclotomicExtension.zeta 3 ℚ K ^ 3 - 1 := by ring
    rw [this, hζ.pow_eq_one, sub_self]
  exact (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr (hζ.ne_one (by norm_num)))

/-- If `c² + c + 1 = 0` in `ℂ` then `|X + Yc|² = X² − XY + Y²`. -/
lemma normSq_add_mul_root {c : ℂ} (hc : c ^ 2 + c + 1 = 0) (X Y : ℤ) :
    Complex.normSq ((X : ℂ) + Y * c) = (X : ℝ) ^ 2 - X * Y + (Y : ℝ) ^ 2 := by
  have hre := congr_arg Complex.re hc
  have him := congr_arg Complex.im hc
  simp only [sq, Complex.add_re, Complex.mul_re, Complex.one_re, Complex.zero_re, Complex.add_im,
    Complex.mul_im, Complex.one_im, Complex.zero_im] at hre him
  have hv : c.im ≠ 0 := by
    intro hv
    rw [hv] at hre
    nlinarith [sq_nonneg (c.re + 1 / 2)]
  have hu : c.re = -1 / 2 := by
    have : c.im * (2 * c.re + 1) = 0 := by linarith
    rcases mul_eq_zero.mp this with h | h
    · exact absurd h hv
    · linarith
  have hv2 : c.im ^ 2 = 3 / 4 := by rw [hu] at hre; nlinarith
  rw [Complex.normSq_apply]
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.intCast_re,
    Complex.intCast_im, hu]
  linear_combination (Y : ℝ) ^ 2 * hv2

lemma norm_sq_coordinateElement (φ : K →+* ℂ) (X Y : ℤ) :
    ‖φ (coordinateElement X Y : K)‖ ^ 2 = (normForm (X, Y) : ℝ) := by
  have hc : φ ((omega : O) : K) ^ 2 + φ ((omega : O) : K) + 1 = 0 := by
    have := congr_arg φ omega_sq_add_omega_add_one
    simpa using this
  have : φ (coordinateElement X Y : K) = (X : ℂ) + Y * φ ((omega : O) : K) := by
    simp [coordinateElement]
  rw [this, Complex.sq_norm, normSq_add_mul_root hc]
  simp [normForm]

/-- The integral power basis `{1, ω}` of `O`, indexed by `Fin 2`. -/
def basisO : Module.Basis (Fin 2) ℤ O :=
  have hζ := IsCyclotomicExtension.zeta_spec 3 ℚ K
  hζ.integralPowerBasis.basis.reindex (finCongr (by
    rw [IsPrimitiveRoot.integralPowerBasis_dim, Nat.totient_prime Nat.prime_three]))

lemma coordinateElement_eq (X Y : ℤ) : coordinateElement X Y = basisO.equivFun.symm ![X, Y] := by
  rw [Module.Basis.equivFun_symm_apply, Fin.sum_univ_two]
  simp only [basisO, Module.Basis.reindex_apply, PowerBasis.coe_basis,
    IsPrimitiveRoot.integralPowerBasis_gen, Matrix.cons_val_zero, Matrix.cons_val_one,
    zsmul_eq_mul, coordinateElement, omega]
  simp

lemma coordinateElement_bijective :
    Function.Bijective (fun z : ℤ × ℤ => coordinateElement z.1 z.2) := by
  constructor
  · intro z z' h
    simp only [coordinateElement_eq] at h
    have h' := basisO.equivFun.symm.injective h
    exact Prod.ext (by simpa using congr_fun h' 0) (by simpa using congr_fun h' 1)
  · intro z
    refine ⟨(basisO.equivFun z 0, basisO.equivFun z 1), ?_⟩
    simp only [coordinateElement_eq]
    rw [show ![basisO.equivFun z 0, basisO.equivFun z 1] = basisO.equivFun z by
      ext i; fin_cases i <;> rfl]
    exact basisO.equivFun.symm_apply_apply z

lemma coordinateElement_eq_zero_iff (z : ℤ × ℤ) : coordinateElement z.1 z.2 = 0 ↔ z = 0 := by
  constructor
  · intro h
    apply coordinateElement_bijective.1
    simp only [h, Prod.fst_zero, Prod.snd_zero]
    simp [coordinateElement]
  · rintro rfl
    simp [coordinateElement]

open scoped Classical in
/-- **The bridge.** For `Re s > 1` and any complex embedding `φ` of `K = ℚ(ζ₃)`, OpenAI's
`LFunction χ s` is the Hecke L-series `(1/6) ∑_{z ∈ O, z ≠ 0} χ(z mod 𝔪) · |φ z|^(−2s)`. -/
theorem hasSum_LFunction (χ : Character) (φ : K →+* ℂ) {s : ℂ} (hs : 1 < s.re) :
    HasSum (fun z : O =>
      (if z = 0 then 0 else elementCoeff χ z * ((‖φ z‖ ^ 2 : ℝ) : ℂ) ^ (-s)) / 6)
      (LFunction χ s) := by
  rw [← (Equiv.ofBijective _ coordinateElement_bijective).hasSum_iff]
  convert hasSum_LFunction_int χ hs using 1
  funext z
  simp only [Function.comp_apply, Equiv.ofBijective_apply, coordinateElement_eq_zero_iff,
    norm_sq_coordinateElement]
  simp only [normForm]
  push_cast
  rfl

open scoped Classical in
theorem LFunction_eq_tsum (χ : Character) (φ : K →+* ℂ) {s : ℂ} (hs : 1 < s.re) :
    LFunction χ s =
      (∑' z : O, if z = 0 then 0 else elementCoeff χ z * ((‖φ z‖ ^ 2 : ℝ) : ℂ) ^ (-s)) / 6 := by
  rw [(hasSum_LFunction χ φ hs).tsum_eq.symm, tsum_div_const]

/-! ## Analytic continuation -/

theorem differentiableAt_LFunction (χ : Character) {s : ℂ} (h0 : s ≠ 0) (h1 : s ≠ 1) :
    DifferentiableAt ℂ (LFunction χ) s := by
  have hΛ : DifferentiableAt ℂ (pair (coefficients χ)).Λ s :=
    (pair (coefficients χ)).differentiableAt_Λ (Or.inl h0)
      (Or.inl (by change s ≠ ((1 : ℝ) : ℂ); simpa using h1))
  have hπ : DifferentiableAt ℂ (fun s : ℂ => (Real.pi : ℂ) ^ s) s :=
    differentiableAt_id.const_cpow (Or.inl (by exact_mod_cast Real.pi_ne_zero))
  have hΓ : DifferentiableAt ℂ (fun s : ℂ => (Complex.Gamma s)⁻¹) s :=
    Complex.differentiable_one_div_Gamma s
  exact ((hπ.mul hΓ).mul hΛ).div_const 6

open scoped Classical in
/-- **Uniqueness of the continuation.** A function differentiable on `ℂ ∖ {0, 1}` that equals the
Hecke L-series on `Re s > 1` is `LFunction χ` on all of `ℂ ∖ {0, 1}`. -/
theorem eqOn_LFunction_of_differentiableOn (χ : Character) (φ : K →+* ℂ) {G : ℂ → ℂ}
    (hG : DifferentiableOn ℂ G ({0, 1} : Set ℂ)ᶜ)
    (hD : ∀ s : ℂ, 1 < s.re → HasSum (fun z : O =>
      (if z = 0 then 0 else elementCoeff χ z * ((‖φ z‖ ^ 2 : ℝ) : ℂ) ^ (-s)) / 6) (G s)) :
    EqOn G (LFunction χ) ({0, 1} : Set ℂ)ᶜ := by
  have hU : IsOpen (({0, 1} : Set ℂ)ᶜ) := (Set.toFinite _).isClosed.isOpen_compl
  have hL : DifferentiableOn ℂ (LFunction χ) ({0, 1} : Set ℂ)ᶜ := fun s hs => by
    simp only [mem_compl_iff, mem_insert_iff, mem_singleton_iff, not_or] at hs
    exact (differentiableAt_LFunction χ hs.1 hs.2).differentiableWithinAt
  have hconn : IsPreconnected (({0, 1} : Set ℂ)ᶜ) :=
    ((Set.toFinite _).countable.isConnected_compl_of_one_lt_rank
      (by rw [Complex.rank_real_complex]; norm_num)).isPreconnected
  have h2 : (2 : ℂ) ∈ ({0, 1} : Set ℂ)ᶜ := by norm_num
  refine (hG.analyticOnNhd hU).eqOn_of_preconnected_of_eventuallyEq (hL.analyticOnNhd hU) hconn h2 ?_
  have hopen : IsOpen {s : ℂ | 1 < s.re} := isOpen_lt continuous_const Complex.continuous_re
  filter_upwards [hopen.mem_nhds (by norm_num : (1 : ℝ) < (2 : ℂ).re)] with s hs
  exact (hD s hs).unique (hasSum_LFunction χ φ hs)

open scoped Classical in
/-- **Composition with OpenAI's theorem.** Assuming OpenAI's statement
`LFunction_ne_zero_of_seven_eighths_lt_re` (taken here as the hypothesis `H`, verbatim), every
function that is differentiable on `ℂ ∖ {0, 1}` and equals the Hecke L-series
`(1/6) ∑_{z ≠ 0} χ(z) |φ z|^(−2s)` on `Re s > 1` has no zero in `Re s > 7/8`, `s ≠ 1`. -/
theorem continuation_ne_zero_of_oai
    (H : ∀ (χ : Character) {s : ℂ}, (7 / 8 : ℝ) < s.re → ¬ (χ.residue = 1 ∧ s = 1) →
      LFunction χ s ≠ 0)
    (χ : Character) (φ : K →+* ℂ) {G : ℂ → ℂ}
    (hG : DifferentiableOn ℂ G ({0, 1} : Set ℂ)ᶜ)
    (hD : ∀ s : ℂ, 1 < s.re → HasSum (fun z : O =>
      (if z = 0 then 0 else elementCoeff χ z * ((‖φ z‖ ^ 2 : ℝ) : ℂ) ^ (-s)) / 6) (G s))
    {s : ℂ} (hs : (7 / 8 : ℝ) < s.re) (hs1 : s ≠ 1) : G s ≠ 0 := by
  have hs0 : s ≠ 0 := by rintro rfl; norm_num at hs
  rw [eqOn_LFunction_of_differentiableOn χ φ hG hD (by simp [hs0, hs1])]
  exact H χ hs (fun h => hs1 h.2)

end

end HeckeBridge
