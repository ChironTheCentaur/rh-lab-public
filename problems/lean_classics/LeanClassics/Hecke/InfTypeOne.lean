import LeanClassics.Hecke.InfTypeCont

/-!
# H-23 rung 4b-4d: Hecke's continuation for infinity type `±1`, and 7/8 for the class `C_1`

Rung 3 named the remaining part of gap G1 as `HasContinuation χ`; rung 4a (`InfTypeCont`) proved it for type `0`,
for modulus `0` and under conjugation. This file proves it for type `1` (hence `-1`), with no hypothesis.

For a period `N`, weights `w : Fin N × Fin N → ℂ` and `c ∈ ℂ` (in use `c = φ ω`), the theta series
`∑_{(X,Y) ∈ ℤ²} w(X mod N, Y mod N) · (X + Y c) · exp(−π x (X² − XY + Y²))` is a finite sum of products of
one-dimensional Hurwitz kernels on OpenAI's period grid (`HeckeBridge.toXY`): with `X − Y/2 = N(m + xShift)` and
`Y/2 = N(n + yShift)`, `X + Yc = N(m + xShift) + N(2c + 1)(n + yShift)`, so each grid cell contributes
`oddKernel ⊗ evenKernel + (2c + 1) · evenKernel ⊗ oddKernel`. Mathlib's `hurwitzOddFEPair` has `k = 3/2` and
`f₀ = g₀ = 0`; with the even pair (`k = 1/2`) every product has `k = 2` and `f₀ = g₀ = 0`.

* `pairOne w c`: that combination, a `WeakFEPair ℂ` with `k = 2`, `f₀ = g₀ = 0`; `differentiable_pairOne_Λ`: its
  completed function is entire; `hasSum_pairOne_f`: its `f` is the lattice theta series above;
* `hasSum_theta_O`, `hasSum_pairOne_Λ`: for a type-1 character, `f x = ∑_{z ∈ O} χ_f(z) φ(z) e^{−π x |φ z|²}` and,
  for `Re s > 2`, `Λ(s) = ∑ Γ(s) χ_f(z) φ(z) (π |φ z|²)^(−s) = 6 Γ(s) π^(−s) series χ (s − 1/2)`;
* `hasContinuation_of_ell_eq_one`: `w ↦ π^(w+1/2) Γ(w+1/2)⁻¹ Λ(w+1/2) / 6` is entire and equals `series χ` on
  `Re w > 3/2`, hence (identity theorem with rung 3's `differentiableOn_series`) on `Re w > 1`;
* `hasContinuation_of_natAbs_le_one`: gap G1 is closed for every character of infinity type `0, ±1`;
* `sevenEighths_classOne`: with only rung 2's `GapPartI 1` and `GapPartII 1`, every member of `C_1` has a unique
  continuation, equal to the convergent series on `Re s > 1` and zero-free on `Re s > 7/8`, `s ≠ 1`.

`|ℓ| ≥ 2` is not covered (it needs higher-moment theta kernels). No claim about `L(E, s)`.
-/

namespace HeckeInfType

open OAI.SevenEighths OAI.SevenEighths.ThetaProduct OAI.SevenEighths.EisensteinTheta
  OAI.SevenEighths.HeckeTheta OAI.SevenEighths.HeckeFamily HeckeBridge
open Set Filter

noncomputable section

/-! ## Finite combinations of weak FE-pairs of one weight -/

/-- A finite linear combination of weak FE-pairs of the same weight `k` (OpenAI's `finitePair`, any `k`). -/
def finitePairK {ι : Type*} [Fintype ι] (P : ι → WeakFEPair ℂ) (k : ℝ) (hk0 : 0 < k)
    (hk : ∀ i, (P i).k = k) (w : ι → ℂ) : WeakFEPair ℂ where
  f := ∑ i, w i • (P i).f
  g := ∑ i, (w i * (P i).ε) • (P i).g
  k := k
  ε := 1
  f₀ := ∑ i, w i * (P i).f₀
  g₀ := ∑ i, w i * (P i).ε * (P i).g₀
  hf_int := locallyIntegrableOn_sum Finset.univ _ (fun i _ => (P i).hf_int.smul (w i))
  hg_int := locallyIntegrableOn_sum Finset.univ _ (fun i _ => (P i).hg_int.smul (w i * (P i).ε))
  hk := hk0
  hε := one_ne_zero
  h_feq x hx := by
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, one_mul]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [(P i).h_feq x hx, hk i]
    simp only [smul_eq_mul]
    ring
  hf_top r := by
    have h := Asymptotics.IsBigO.fun_sum (s := Finset.univ)
      (fun i _ => ((P i).hf_top r).const_mul_left (w i))
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ← Finset.sum_sub_distrib, mul_sub] using h
  hg_top r := by
    have h := Asymptotics.IsBigO.fun_sum (s := Finset.univ)
      (fun i _ => ((P i).hg_top r).const_mul_left (w i * (P i).ε))
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ← Finset.sum_sub_distrib, mul_sub] using h

/-! ## The odd building block -/

/-- Mathlib's odd Hurwitz pair, rescaled: `f x = oddKernel a (u x)`. -/
def scaledOddPair (a : ℝ) (u : ℝ) (hu : 0 < u) : WeakFEPair ℂ :=
  rescale (HurwitzZeta.hurwitzOddFEPair a)
    (Complex.continuous_ofReal.comp_continuousOn (HurwitzZeta.continuousOn_oddKernel a))
    (Complex.continuous_ofReal.comp_continuousOn (HurwitzZeta.continuousOn_sinKernel a)) u hu

lemma scaledOddPair_f_continuous (a : ℝ) (u : ℝ) (hu : 0 < u) :
    ContinuousOn (scaledOddPair a u hu).f (Ioi 0) :=
  (Complex.continuous_ofReal.comp_continuousOn
    (HurwitzZeta.continuousOn_oddKernel a)).comp (by fun_prop) (fun x hx => mul_pos hu hx)

lemma scaledOddPair_g_continuous (a : ℝ) (u : ℝ) (hu : 0 < u) :
    ContinuousOn (scaledOddPair a u hu).g (Ioi 0) :=
  (Complex.continuous_ofReal.comp_continuousOn
    (HurwitzZeta.continuousOn_sinKernel a)).comp (by fun_prop) (fun x hx => mul_pos (inv_pos.mpr hu) hx)

/-- `oddKernel ⊗ evenKernel` on the rectangle with scales `u, v`. -/
def oddEvenPair (a b u v : ℝ) (hu : 0 < u) (hv : 0 < v) : WeakFEPair ℂ :=
  product (scaledOddPair a u hu) (scaledEvenPair b v hv)
    (scaledOddPair_f_continuous a u hu) (scaledOddPair_g_continuous a u hu)
    (scaledEvenPair_f_continuous b v hv) (scaledEvenPair_g_continuous b v hv)

/-- `evenKernel ⊗ oddKernel` on the rectangle with scales `u, v`. -/
def evenOddPair (a b u v : ℝ) (hu : 0 < u) (hv : 0 < v) : WeakFEPair ℂ :=
  product (scaledEvenPair a u hu) (scaledOddPair b v hv)
    (scaledEvenPair_f_continuous a u hu) (scaledEvenPair_g_continuous a u hu)
    (scaledOddPair_f_continuous b v hv) (scaledOddPair_g_continuous b v hv)

@[simp] lemma oddEvenPair_k (a b u v : ℝ) (hu : 0 < u) (hv : 0 < v) : (oddEvenPair a b u v hu hv).k = 2 := by
  norm_num [oddEvenPair, scaledOddPair, scaledEvenPair, rescale, product, HurwitzZeta.hurwitzOddFEPair,
    HurwitzZeta.hurwitzEvenFEPair]

@[simp] lemma evenOddPair_k (a b u v : ℝ) (hu : 0 < u) (hv : 0 < v) : (evenOddPair a b u v hu hv).k = 2 := by
  norm_num [evenOddPair, scaledOddPair, scaledEvenPair, rescale, product, HurwitzZeta.hurwitzOddFEPair,
    HurwitzZeta.hurwitzEvenFEPair]

@[simp] lemma oddEvenPair_f₀ (a b u v : ℝ) (hu : 0 < u) (hv : 0 < v) : (oddEvenPair a b u v hu hv).f₀ = 0 := by
  simp [oddEvenPair, scaledOddPair, rescale, product, HurwitzZeta.hurwitzOddFEPair]

@[simp] lemma evenOddPair_f₀ (a b u v : ℝ) (hu : 0 < u) (hv : 0 < v) : (evenOddPair a b u v hu hv).f₀ = 0 := by
  simp [evenOddPair, scaledOddPair, rescale, product, HurwitzZeta.hurwitzOddFEPair]

@[simp] lemma oddEvenPair_g₀ (a b u v : ℝ) (hu : 0 < u) (hv : 0 < v) : (oddEvenPair a b u v hu hv).g₀ = 0 := by
  simp [oddEvenPair, scaledOddPair, rescale, product, HurwitzZeta.hurwitzOddFEPair]

@[simp] lemma evenOddPair_g₀ (a b u v : ℝ) (hu : 0 < u) (hv : 0 < v) : (evenOddPair a b u v hu hv).g₀ = 0 := by
  simp [evenOddPair, scaledOddPair, rescale, product, HurwitzZeta.hurwitzOddFEPair]

/-! ## Norm summability of the odd kernel's terms -/

lemma abs_mul_exp_le (t x : ℝ) (hx : 0 < x) :
    |t| * Real.exp (-Real.pi * t ^ 2 * x) ≤
      Real.exp (-Real.pi * t ^ 2 * x) + 2 / (Real.pi * x) * Real.exp (-Real.pi * t ^ 2 * (x / 2)) := by
  have hpx : 0 < Real.pi * x := mul_pos Real.pi_pos hx
  have ht : |t| ≤ 1 + t ^ 2 := by nlinarith [abs_nonneg t, sq_abs t, sq_nonneg (|t| - 1)]
  have hy : Real.pi * t ^ 2 * x / 2 ≤ Real.exp (Real.pi * t ^ 2 * x / 2) := by
    have := Real.add_one_le_exp (Real.pi * t ^ 2 * x / 2); linarith
  have ht2 : t ^ 2 ≤ 2 / (Real.pi * x) * Real.exp (Real.pi * t ^ 2 * x / 2) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hpx]
    nlinarith
  have hprod : Real.exp (Real.pi * t ^ 2 * x / 2) * Real.exp (-Real.pi * t ^ 2 * x) =
      Real.exp (-Real.pi * t ^ 2 * (x / 2)) := by
    rw [← Real.exp_add]; congr 1; ring
  have he := Real.exp_pos (-Real.pi * t ^ 2 * x)
  calc |t| * Real.exp (-Real.pi * t ^ 2 * x) ≤ (1 + t ^ 2) * Real.exp (-Real.pi * t ^ 2 * x) := by gcongr
    _ = Real.exp (-Real.pi * t ^ 2 * x) + t ^ 2 * Real.exp (-Real.pi * t ^ 2 * x) := by ring
    _ ≤ Real.exp (-Real.pi * t ^ 2 * x) +
        2 / (Real.pi * x) * Real.exp (Real.pi * t ^ 2 * x / 2) * Real.exp (-Real.pi * t ^ 2 * x) := by
        gcongr
    _ = _ := by rw [mul_assoc (2 / (Real.pi * x)), hprod]

lemma summable_norm_oddTerm (a : ℝ) {x : ℝ} (hx : 0 < x) :
    Summable fun n : ℤ => ‖((n : ℝ) + a) * Real.exp (-Real.pi * ((n : ℝ) + a) ^ 2 * x)‖ := by
  have h1 := (HurwitzZeta.hasSum_int_evenKernel a hx).summable
  have h2 := ((HurwitzZeta.hasSum_int_evenKernel a (half_pos hx)).summable).mul_left (2 / (Real.pi * x))
  refine (h1.add h2).of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  exact abs_mul_exp_le _ x hx

lemma summable_norm_evenTerm (a : ℝ) {x : ℝ} (hx : 0 < x) :
    Summable fun n : ℤ => ‖Real.exp (-Real.pi * ((n : ℝ) + a) ^ 2 * x)‖ := by
  simpa [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] using
    (HurwitzZeta.hasSum_int_evenKernel a hx).summable

/-! ## One cell: the theta series of each product -/

/-- The term `(m + a) e^{-π(m+a)² u x} e^{-π(n+b)² v x}` of the odd-even product. -/
def oeTerm (a b u v x : ℝ) (mn : ℤ × ℤ) : ℂ :=
  ((((mn.1 : ℝ) + a) * Real.exp (-Real.pi * ((mn.1 : ℝ) + a) ^ 2 * (u * x)) *
    Real.exp (-Real.pi * ((mn.2 : ℝ) + b) ^ 2 * (v * x)) : ℝ) : ℂ)

/-- The term `e^{-π(m+a)² u x} (n + b) e^{-π(n+b)² v x}` of the even-odd product. -/
def eoTerm (a b u v x : ℝ) (mn : ℤ × ℤ) : ℂ :=
  ((Real.exp (-Real.pi * ((mn.1 : ℝ) + a) ^ 2 * (u * x)) *
    (((mn.2 : ℝ) + b) * Real.exp (-Real.pi * ((mn.2 : ℝ) + b) ^ 2 * (v * x))) : ℝ) : ℂ)


lemma hasSum_oddEvenPair_f (a b u v : ℝ) (hu : 0 < u) (hv : 0 < v) {x : ℝ} (hx : 0 < x) :
    HasSum (oeTerm a b u v x) ((oddEvenPair a b u v hu hv).f x) := by
  have h1 := HurwitzZeta.hasSum_int_oddKernel a (mul_pos hu hx)
  have h2 := HurwitzZeta.hasSum_int_evenKernel b (mul_pos hv hx)
  have h := h1.mul h2 (summable_mul_of_summable_norm (summable_norm_oddTerm a (mul_pos hu hx))
    (summable_norm_evenTerm b (mul_pos hv hx)))
  have hf : (oddEvenPair a b u v hu hv).f x =
      ((HurwitzZeta.oddKernel a (u * x) * HurwitzZeta.evenKernel b (v * x) : ℝ) : ℂ) := by
    rw [Complex.ofReal_mul]; rfl
  rw [hf]
  exact Complex.hasSum_ofReal.mpr h

lemma hasSum_evenOddPair_f (a b u v : ℝ) (hu : 0 < u) (hv : 0 < v) {x : ℝ} (hx : 0 < x) :
    HasSum (eoTerm a b u v x) ((evenOddPair a b u v hu hv).f x) := by
  have h1 := HurwitzZeta.hasSum_int_evenKernel a (mul_pos hu hx)
  have h2 := HurwitzZeta.hasSum_int_oddKernel b (mul_pos hv hx)
  have h := h1.mul h2 (summable_mul_of_summable_norm (summable_norm_evenTerm a (mul_pos hu hx))
    (summable_norm_oddTerm b (mul_pos hv hx)))
  have hf : (evenOddPair a b u v hu hv).f x =
      ((HurwitzZeta.evenKernel a (u * x) * HurwitzZeta.oddKernel b (v * x) : ℝ) : ℂ) := by
    rw [Complex.ofReal_mul]; rfl
  rw [hf]
  exact Complex.hasSum_ofReal.mpr h

/-! ## The type-1 pair over the period grid -/

/-- The cell pair: `oddEvenPair` for `false`, `evenOddPair` for `true`, at the shifts of OpenAI's grid. -/
def cellPair (N : ℕ) [NeZero N] (q : ((Fin N × Fin N) × Fin 2) × Bool) : WeakFEPair ℂ :=
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  bif q.2 then
    evenOddPair (xShift q.1.1.1 q.1.1.2 N q.1.2) (yShift q.1.1.2 N q.1.2) ((N : ℝ) ^ 2) (3 * (N : ℝ) ^ 2)
      (pow_pos hN 2) (mul_pos (by norm_num) (pow_pos hN 2))
  else
    oddEvenPair (xShift q.1.1.1 q.1.1.2 N q.1.2) (yShift q.1.1.2 N q.1.2) ((N : ℝ) ^ 2) (3 * (N : ℝ) ^ 2)
      (pow_pos hN 2) (mul_pos (by norm_num) (pow_pos hN 2))

lemma cellPair_k (N : ℕ) [NeZero N] (q : ((Fin N × Fin N) × Fin 2) × Bool) : (cellPair N q).k = 2 := by
  cases h : q.2 <;> simp [cellPair, h]

lemma cellPair_f₀ (N : ℕ) [NeZero N] (q : ((Fin N × Fin N) × Fin 2) × Bool) : (cellPair N q).f₀ = 0 := by
  cases h : q.2 <;> simp [cellPair, h]

lemma cellPair_g₀ (N : ℕ) [NeZero N] (q : ((Fin N × Fin N) × Fin 2) × Bool) : (cellPair N q).g₀ = 0 := by
  cases h : q.2 <;> simp [cellPair, h]

/-- The weight of a cell: `N w` for the odd-even product, `N (2c + 1) w` for the even-odd product. -/
def cellWeight {N : ℕ} (w : Fin N × Fin N → ℂ) (c : ℂ) (q : ((Fin N × Fin N) × Fin 2) × Bool) : ℂ :=
  bif q.2 then (N : ℂ) * (2 * c + 1) * w q.1.1 else (N : ℂ) * w q.1.1

/-- **The type-1 lattice theta as a weak FE-pair** (`k = 2`). -/
def pairOne {N : ℕ} [NeZero N] (w : Fin N × Fin N → ℂ) (c : ℂ) : WeakFEPair ℂ :=
  finitePairK (cellPair N) 2 two_pos (cellPair_k N) (cellWeight w c)

lemma pairOne_f₀ {N : ℕ} [NeZero N] (w : Fin N × Fin N → ℂ) (c : ℂ) : (pairOne w c).f₀ = 0 := by
  simp [pairOne, finitePairK, cellPair_f₀]

lemma pairOne_g₀ {N : ℕ} [NeZero N] (w : Fin N × Fin N → ℂ) (c : ℂ) : (pairOne w c).g₀ = 0 := by
  simp [pairOne, finitePairK, cellPair_g₀]

/-- **`Λ` of the type-1 pair is entire.** -/
theorem differentiable_pairOne_Λ {N : ℕ} [NeZero N] (w : Fin N × Fin N → ℂ) (c : ℂ) :
    Differentiable ℂ (pairOne w c).Λ := fun s =>
  (pairOne w c).differentiableAt_Λ (Or.inr (pairOne_f₀ w c)) (Or.inr (pairOne_g₀ w c))


/-! ## The theta function of the type-1 pair is the lattice theta series -/

lemma pairOne_f_apply {N : ℕ} [NeZero N] (w : Fin N × Fin N → ℂ) (c : ℂ) (x : ℝ) :
    (pairOne w c).f x = ∑ p : (Fin N × Fin N) × Fin 2,
      ((N : ℂ) * w p.1 * (cellPair N (p, false)).f x +
        (N : ℂ) * (2 * c + 1) * w p.1 * (cellPair N (p, true)).f x) := by
  simp only [pairOne, finitePairK, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro p _
  simp [cellWeight, Fintype.sum_bool]
  ring

lemma cell_identity (N : ℕ) [NeZero N] (w : Fin N × Fin N → ℂ) (c : ℂ) (x : ℝ)
    (q : ((Fin N × Fin N) × Fin 2) × (ℤ × ℤ)) :
    w q.1.1 * (((toXY N q).1 : ℂ) + (toXY N q).2 * c) *
        (Real.exp (-(Real.pi * normForm (toXY N q)) * x) : ℂ) =
      (N : ℂ) * w q.1.1 * oeTerm (xShift (q.1.1.1 : ℝ) (q.1.1.2 : ℝ) N q.1.2) (yShift (q.1.1.2 : ℝ) N q.1.2)
          ((N : ℝ) ^ 2) (3 * (N : ℝ) ^ 2) x q.2 +
        (N : ℂ) * (2 * c + 1) * w q.1.1 * eoTerm (xShift (q.1.1.1 : ℝ) (q.1.1.2 : ℝ) N q.1.2)
          (yShift (q.1.1.2 : ℝ) N q.1.2) ((N : ℝ) ^ 2) (3 * (N : ℝ) ^ 2) x q.2 := by
  have hL : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  obtain ⟨⟨⟨a, b⟩, e⟩, ⟨m, n⟩⟩ := q
  set xa := xShift (a : ℝ) (b : ℝ) N e with hxa
  set yb := yShift (b : ℝ) N e with hyb
  set A := Real.exp (-Real.pi * ((m : ℝ) + xa) ^ 2 * ((N : ℝ) ^ 2 * x))
  set B := Real.exp (-Real.pi * ((n : ℝ) + yb) ^ 2 * (3 * (N : ℝ) ^ 2 * x))
  have hexp : Real.exp (-(Real.pi * (normForm (toXY N (((a, b), e), (m, n))) : ℝ)) * x) = A * B := by
    rw [← Real.exp_add]
    congr 1
    simp only [hxa, hyb, toXY, normForm, xShift, yShift]
    push_cast
    field_simp
    ring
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
  rw [hexp, hX', hY']
  change _ = (N : ℂ) * w (a, b) * ((((m : ℝ) + xa) * A * B : ℝ) : ℂ) +
    (N : ℂ) * (2 * c + 1) * w (a, b) * ((A * (((n : ℝ) + yb) * B) : ℝ) : ℂ)
  simp only [Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_ofNat, Complex.ofReal_natCast,
    Complex.ofReal_intCast]
  ring

/-- **The type-1 theta series.** If `F` is `w` read off the period grid, then
`(pairOne w c).f x = ∑_{(X,Y)} F(X,Y) (X + Y c) exp(−π (X² − XY + Y²) x)`. -/
theorem hasSum_pairOne_f {N : ℕ} [NeZero N] (w : Fin N × Fin N → ℂ) (c : ℂ) (F : ℤ × ℤ → ℂ)
    (hF : ∀ q, F (toXY N q) = w q.1.1) {x : ℝ} (hx : 0 < x) :
    HasSum (fun z : ℤ × ℤ => F z * ((z.1 : ℂ) + z.2 * c) * (Real.exp (-(Real.pi * normForm z) * x) : ℂ))
      ((pairOne w c).f x) := by
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have hL : (N : ℝ) ≠ 0 := hN.ne'
  rw [pairOne_f_apply]
  set xs : (Fin N × Fin N) × Fin 2 → ℝ := fun p => xShift (p.1.1 : ℝ) (p.1.2 : ℝ) N p.2 with hxs
  set ys : (Fin N × Fin N) × Fin 2 → ℝ := fun p => yShift (p.1.2 : ℝ) N p.2 with hys
  have hu : (0 : ℝ) < (N : ℝ) ^ 2 := pow_pos hN 2
  have hv : (0 : ℝ) < 3 * (N : ℝ) ^ 2 := mul_pos (by norm_num) (pow_pos hN 2)
  have hcell : ∀ p : (Fin N × Fin N) × Fin 2, HasSum
      (fun mn : ℤ × ℤ => (N : ℂ) * w p.1 * oeTerm (xs p) (ys p) ((N : ℝ) ^ 2) (3 * (N : ℝ) ^ 2) x mn +
        (N : ℂ) * (2 * c + 1) * w p.1 * eoTerm (xs p) (ys p) ((N : ℝ) ^ 2) (3 * (N : ℝ) ^ 2) x mn)
      ((N : ℂ) * w p.1 * (cellPair N (p, false)).f x +
        (N : ℂ) * (2 * c + 1) * w p.1 * (cellPair N (p, true)).f x) := fun p =>
    ((hasSum_oddEvenPair_f (xs p) (ys p) _ _ hu hv hx).mul_left ((N : ℂ) * w p.1)).add
      ((hasSum_evenOddPair_f (xs p) (ys p) _ _ hu hv hx).mul_left ((N : ℂ) * (2 * c + 1) * w p.1))
  have hT := hasSum_prod_finite (g := fun q : ((Fin N × Fin N) × Fin 2) × (ℤ × ℤ) =>
    (N : ℂ) * w q.1.1 * oeTerm (xs q.1) (ys q.1) ((N : ℝ) ^ 2) (3 * (N : ℝ) ^ 2) x q.2 +
      (N : ℂ) * (2 * c + 1) * w q.1.1 * eoTerm (xs q.1) (ys q.1) ((N : ℝ) ^ 2) (3 * (N : ℝ) ^ 2) x q.2) hcell
  let E := Equiv.ofBijective (toXY N) (toXY_bijective N)
  have key : (fun z : ℤ × ℤ => F z * ((z.1 : ℂ) + z.2 * c) *
      (Real.exp (-(Real.pi * normForm z) * x) : ℂ)) ∘ E = fun q : ((Fin N × Fin N) × Fin 2) × (ℤ × ℤ) =>
      (N : ℂ) * w q.1.1 * oeTerm (xs q.1) (ys q.1) ((N : ℝ) ^ 2) (3 * (N : ℝ) ^ 2) x q.2 +
        (N : ℂ) * (2 * c + 1) * w q.1.1 * eoTerm (xs q.1) (ys q.1) ((N : ℝ) ^ 2) (3 * (N : ℝ) ^ 2) x q.2 := by
    funext q
    simp only [Function.comp_apply, E, Equiv.ofBijective_apply]
    rw [hF]
    exact cell_identity N w c x q
  rw [← E.hasSum_iff, key]
  exact hT


/-! ## Type-1 characters: the theta series over `O` -/

/-- The period of a character with modulus `𝔪 ≠ 0`: `N(𝔪)`, which lies in `𝔪`. -/
def periodOf (χ : AngChar) : ℕ := Ideal.absNorm χ.modulus

lemma periodOf_pos {χ : AngChar} (hm : χ.modulus ≠ ⊥) : 0 < periodOf χ :=
  Nat.pos_of_ne_zero (fun h => hm (Ideal.absNorm_eq_zero_iff.mp h))

/-- The residue character on lattice coordinates. -/
def resLattice (χ : AngChar) (z : ℤ × ℤ) : ℂ :=
  χ.residue (Ideal.Quotient.mk χ.modulus (coordinateElement z.1 z.2))

/-- The grid weights `w(a, b) = χ_f(a + bω)`. -/
def gridWeight (χ : AngChar) (ab : Fin (periodOf χ) × Fin (periodOf χ)) : ℂ :=
  resLattice χ ((ab.1 : ℤ), (ab.2 : ℤ))

lemma resLattice_toXY (χ : AngChar) [NeZero (periodOf χ)]
    (q : ((Fin (periodOf χ) × Fin (periodOf χ)) × Fin 2) × (ℤ × ℤ)) :
    resLattice χ (toXY (periodOf χ) q) = gridWeight χ q.1.1 := by
  unfold resLattice gridWeight
  congr 1
  rw [Ideal.Quotient.eq]
  have : coordinateElement (toXY (periodOf χ) q).1 (toXY (periodOf χ) q).2 -
      coordinateElement ((q.1.1.1 : ℕ) : ℤ) ((q.1.1.2 : ℕ) : ℤ) =
      ((periodOf χ : ℕ) : O) * (((q.2.1 + q.2.2 : ℤ) : O) + ((2 * q.2.2 + ((q.1.2 : ℕ) : ℤ) : ℤ) : O) * omega) := by
    simp only [toXY, coordinateElement]
    push_cast
    ring
  rw [this]
  exact Ideal.mul_mem_right _ _ (Ideal.absNorm_mem χ.modulus)

lemma emb_coordinateElement (φ : K →+* ℂ) (X Y : ℤ) :
    φ (coordinateElement X Y : K) = (X : ℂ) + Y * φ ((omega : O) : K) := by
  simp [coordinateElement]

/-- **The type-1 theta series over `O`**: `(pairOne w (φ ω)).f x = ∑_{z ∈ O} χ_f(z) φ(z) e^{−π x |φ z|²}`. -/
theorem hasSum_theta_O (χ : AngChar) [NeZero (periodOf χ)] {x : ℝ} (hx : 0 < x) :
    HasSum (fun z : O => χ.residue (Ideal.Quotient.mk χ.modulus z) * χ.emb z *
        (Real.exp (-(Real.pi * ‖χ.emb z‖ ^ 2) * x) : ℂ))
      ((pairOne (gridWeight χ) (χ.emb ((omega : O) : K))).f x) := by
  have h := hasSum_pairOne_f (gridWeight χ) (χ.emb ((omega : O) : K)) (resLattice χ)
    (resLattice_toXY χ) hx
  rw [← (Equiv.ofBijective _ coordinateElement_bijective).hasSum_iff]
  convert h using 1
  funext z
  simp only [Function.comp_apply, Equiv.ofBijective_apply, resLattice]
  rw [norm_sq_coordinateElement, emb_coordinateElement]


/-! ## Mellin transform: the completed function on `Re s > 2` -/

instance countableO : Countable O := coordinateElement_bijective.2.countable

lemma pairOne_k {N : ℕ} [NeZero N] (w : Fin N × Fin N → ℂ) (c : ℂ) : (pairOne w c).k = 2 := rfl

/-- `‖χ_f(z) φ(z)‖ / (π |φ z|²)^σ` is summable for `σ > 2`. -/
lemma summable_mellinCoeff (χ : AngChar) {σ : ℝ} (hσ : 2 < σ) :
    Summable fun z : O => ‖χ.residue (Ideal.Quotient.mk χ.modulus z) * χ.emb z‖ /
      (Real.pi * ‖χ.emb z‖ ^ 2) ^ σ := by
  have hs := (summable_normSq_rpow χ.emb (σ := σ - 1) (by linarith)).mul_left ((Real.pi ^ σ)⁻¹)
  refine hs.of_nonneg_of_le (fun z => by positivity) (fun z => ?_)
  by_cases hz : z = 0
  · simp [hz]
  have hr := one_le_normSq_emb χ.emb hz
  have hr0 : (0 : ℝ) < ‖χ.emb z‖ ^ 2 := by linarith
  simp only [hz, if_false]
  rw [Real.mul_rpow Real.pi_pos.le hr0.le, norm_mul]
  have h1 : ‖χ.residue (Ideal.Quotient.mk χ.modulus z)‖ * ‖χ.emb z‖ ≤ ‖χ.emb z‖ ^ 2 := by
    have := norm_residue_le_one χ (Ideal.Quotient.mk χ.modulus z)
    have hn : 1 ≤ ‖χ.emb z‖ := by nlinarith [norm_nonneg (χ.emb (z : K))]
    nlinarith [norm_nonneg (χ.emb (z : K)), norm_nonneg (χ.residue (Ideal.Quotient.mk χ.modulus z))]
  have hpσ : 0 < Real.pi ^ σ := Real.rpow_pos_of_pos Real.pi_pos σ
  have hrσ : 0 < (‖χ.emb z‖ ^ 2) ^ σ := Real.rpow_pos_of_pos hr0 σ
  rw [div_le_iff₀ (mul_pos hpσ hrσ)]
  calc ‖χ.residue (Ideal.Quotient.mk χ.modulus z)‖ * ‖χ.emb z‖ ≤ ‖χ.emb z‖ ^ 2 := h1
    _ = (‖χ.emb z‖ ^ 2) ^ (-(σ - 1)) * (‖χ.emb z‖ ^ 2) ^ σ := by
        rw [← Real.rpow_add hr0]; simp
    _ = (Real.pi ^ σ)⁻¹ * (‖χ.emb z‖ ^ 2) ^ (-(σ - 1)) * (Real.pi ^ σ * (‖χ.emb z‖ ^ 2) ^ σ) := by
        field_simp

/-- **Mellin.** For `Re s > 2`, `Λ(s) = ∑_{z} Γ(s) χ_f(z) φ(z) / (π |φ z|²)^s`. -/
theorem hasSum_pairOne_Λ (χ : AngChar) [NeZero (periodOf χ)] {s : ℂ} (hs : 2 < s.re) :
    HasSum (fun z : O => Complex.Gamma s * (χ.residue (Ideal.Quotient.mk χ.modulus z) * χ.emb z) /
        ((Real.pi * ‖χ.emb z‖ ^ 2 : ℝ) : ℂ) ^ s)
      ((pairOne (gridWeight χ) (χ.emb ((omega : O) : K))).Λ s) := by
  set P := pairOne (gridWeight χ) (χ.emb ((omega : O) : K))
  have hM := P.hasMellin (s := s) (by rw [pairOne_k]; exact_mod_cast hs)
  have hp : ∀ z : O, χ.residue (Ideal.Quotient.mk χ.modulus z) * χ.emb z = 0 ∨
      0 < Real.pi * ‖χ.emb z‖ ^ 2 := by
    intro z
    by_cases hz : z = 0
    · left; simp [hz]
    · right; have := one_le_normSq_emb χ.emb hz; positivity
  have hF : ∀ t ∈ Ioi (0 : ℝ), HasSum (fun z : O => χ.residue (Ideal.Quotient.mk χ.modulus z) * χ.emb z *
      Real.exp (-(Real.pi * ‖χ.emb z‖ ^ 2) * t)) (P.f t - P.f₀) := by
    intro t ht
    rw [pairOne_f₀, sub_zero]
    exact hasSum_theta_O χ ht
  have h := hasSum_mellin hp (by linarith) hF (summable_mellinCoeff χ hs)
  rw [hM.2] at h
  exact h

/-! ## The continuation for type `1` -/

/-- For `z ≠ 0`, the Mellin summand is `6 Γ(s) π^(−s)` times the series term at `s − 1/2`. -/
lemma mellin_term_eq (χ : AngChar) (hℓ : χ.ell = 1) (s : ℂ) {z : O} (hz : z ≠ 0) :
    Complex.Gamma s * (χ.residue (Ideal.Quotient.mk χ.modulus z) * χ.emb z) /
        ((Real.pi * ‖χ.emb z‖ ^ 2 : ℝ) : ℂ) ^ s =
      6 * Complex.Gamma s * (Real.pi : ℂ) ^ (-s) * term χ (s - 1 / 2) z := by
  have hr := one_le_normSq_emb χ.emb hz
  have hn : 0 < ‖χ.emb z‖ := by nlinarith [norm_nonneg (χ.emb (z : K))]
  have hr0 : (0 : ℝ) < ‖χ.emb z‖ ^ 2 := by positivity
  have hrc : ((‖χ.emb z‖ ^ 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hr0.ne'
  have hπ : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hsqrt : ((‖χ.emb z‖ ^ 2 : ℝ) : ℂ) ^ ((1 : ℂ) / 2) = ((‖χ.emb z‖ : ℝ) : ℂ) := by
    rw [show ((1 : ℂ) / 2) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl, ← Complex.ofReal_cpow hr0.le]
    congr 1
    rw [← Real.sqrt_eq_rpow, Real.sqrt_sq hn.le]
  unfold term coeff
  simp only [hz, if_false, hℓ, zpow_one, angle]
  rw [Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg Real.pi_pos.le hr0.le,
    show -(s - 1 / 2) = -s + 1 / 2 by ring, Complex.cpow_add _ _ hrc, hsqrt, Complex.cpow_neg,
    Complex.cpow_neg]
  have hnc : ((‖χ.emb z‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have hps : (Real.pi : ℂ) ^ s ≠ 0 := by
    rw [Complex.cpow_def_of_ne_zero hπ]; exact Complex.exp_ne_zero _
  field_simp

/-- The candidate continuation for type `1`: `π^(w+1/2) Γ(w+1/2)⁻¹ Λ(w+1/2) / 6`. -/
def contOne (χ : AngChar) [NeZero (periodOf χ)] (w : ℂ) : ℂ :=
  (Real.pi : ℂ) ^ (w + 1 / 2) * (Complex.Gamma (w + 1 / 2))⁻¹ *
    (pairOne (gridWeight χ) (χ.emb ((omega : O) : K))).Λ (w + 1 / 2) / 6

lemma differentiable_contOne (χ : AngChar) [NeZero (periodOf χ)] : Differentiable ℂ (contOne χ) := by
  intro w
  have h1 : DifferentiableAt ℂ (fun w : ℂ => (Real.pi : ℂ) ^ (w + 1 / 2)) w :=
    (differentiableAt_id.add_const _).const_cpow (Or.inl (by exact_mod_cast Real.pi_ne_zero))
  have h2 : DifferentiableAt ℂ (fun w : ℂ => (Complex.Gamma (w + 1 / 2))⁻¹) w :=
    (Complex.differentiable_one_div_Gamma (w + 1 / 2)).comp w (differentiableAt_id.add_const _) |>.congr_of_eventuallyEq
      (Filter.Eventually.of_forall (fun v => by simp [one_div]))
  have h3 : DifferentiableAt ℂ (fun w : ℂ => (pairOne (gridWeight χ) (χ.emb ((omega : O) : K))).Λ (w + 1 / 2)) w :=
    (differentiable_pairOne_Λ _ _ (w + 1 / 2)).comp w (differentiableAt_id.add_const _)
  exact ((h1.mul h2).mul h3).div_const 6

/-- On `Re w > 3/2` the candidate is the series. -/
lemma contOne_eq_series (χ : AngChar) (hℓ : χ.ell = 1) [NeZero (periodOf χ)] {w : ℂ} (hw : 3 / 2 < w.re) :
    contOne χ w = series χ w := by
  set s := w + 1 / 2 with hsdef
  have hs : 2 < s.re := by simp [hsdef]; norm_num at hw ⊢; linarith
  have hΓ : Complex.Gamma s ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by linarith)
  have hπ : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hπs : (Real.pi : ℂ) ^ s ≠ 0 := by
    rw [Complex.cpow_def_of_ne_zero hπ]; exact Complex.exp_ne_zero _
  have h := hasSum_pairOne_Λ χ hs
  have hser : HasSum (fun z : O => 6 * Complex.Gamma s * (Real.pi : ℂ) ^ (-s) * term χ (s - 1 / 2) z)
      (6 * Complex.Gamma s * (Real.pi : ℂ) ^ (-s) * series χ (s - 1 / 2)) :=
    (hasSum_series χ (by simp [hsdef]; norm_num at hw ⊢; linarith)).mul_left _
  have heq : (fun z : O => Complex.Gamma s * (χ.residue (Ideal.Quotient.mk χ.modulus z) * χ.emb z) /
        ((Real.pi * ‖χ.emb z‖ ^ 2 : ℝ) : ℂ) ^ s) =
      fun z : O => 6 * Complex.Gamma s * (Real.pi : ℂ) ^ (-s) * term χ (s - 1 / 2) z := by
    funext z
    by_cases hz : z = 0
    · simp [hz, term]
    · exact mellin_term_eq χ hℓ s hz
  rw [heq] at h
  have hΛ := h.unique hser
  have hw' : s - 1 / 2 = w := by simp [hsdef]
  unfold contOne
  rw [← hsdef, hΛ, hw', Complex.cpow_neg]
  field_simp

/-- **Type `1`, modulus `≠ 0`: the continuation exists.** -/
theorem hasContinuation_of_ell_eq_one {χ : AngChar} (hℓ : χ.ell = 1) (hm : χ.modulus ≠ ⊥) :
    HasContinuation χ := by
  have : NeZero (periodOf χ) := ⟨(periodOf_pos hm).ne'⟩
  refine ⟨contOne χ, (differentiable_contOne χ).differentiableOn, ?_⟩
  -- the identity theorem on the connected half-plane `Re w > 1`
  have hU : IsOpen {w : ℂ | 1 < w.re} := isOpen_lt continuous_const Complex.continuous_re
  have hconn : IsPreconnected {w : ℂ | 1 < w.re} :=
    (convex_halfSpace_re_gt 1).isPreconnected
  have h2 : (2 : ℂ) ∈ {w : ℂ | 1 < w.re} := by simp
  have hA : AnalyticOnNhd ℂ (contOne χ) {w : ℂ | 1 < w.re} :=
    (differentiable_contOne χ).differentiableOn.analyticOnNhd hU
  have hB : AnalyticOnNhd ℂ (series χ) {w : ℂ | 1 < w.re} :=
    (differentiableOn_series χ).analyticOnNhd hU
  have hev : contOne χ =ᶠ[nhds (2 : ℂ)] series χ := by
    have hopen : IsOpen {w : ℂ | 3 / 2 < w.re} := isOpen_lt continuous_const Complex.continuous_re
    filter_upwards [hopen.mem_nhds (by norm_num : (3 / 2 : ℝ) < (2 : ℂ).re)] with w hw
    exact contOne_eq_series χ hℓ hw
  intro w hw
  exact hA.eqOn_of_preconnected_of_eventuallyEq hB hconn h2 hev hw


/-! ## Assembly: every character of infinity type `0`, `1` or `-1` -/

/-- Type `1`, any modulus. -/
theorem hasContinuation_of_ell_eq_one' {χ : AngChar} (hℓ : χ.ell = 1) : HasContinuation χ := by
  by_cases hm : χ.modulus = ⊥
  · exact hasContinuation_of_modulus_eq_bot hm
  · exact hasContinuation_of_ell_eq_one hℓ hm

/-- Type `-1`, by conjugation from type `1`. -/
theorem hasContinuation_of_ell_eq_neg_one {χ : AngChar} (hℓ : χ.ell = -1) : HasContinuation χ :=
  hasContinuation_of_conj (hasContinuation_of_ell_eq_one' (show -χ.ell = 1 by omega))

/-- **Gap G1 is closed for `|ℓ| ≤ 1`.** Every unitary Hecke character of `ℚ(ζ₃)` of infinity type `0`, `1` or
`-1` has a continuation to `ℂ ∖ {0, 1}`. -/
theorem hasContinuation_of_natAbs_le_one {χ : AngChar} (hℓ : χ.ell.natAbs ≤ 1) : HasContinuation χ := by
  rcases (show χ.ell = 0 ∨ χ.ell = 1 ∨ χ.ell = -1 by omega) with h | h | h
  · exact hasContinuation_of_ell_eq_zero' h
  · exact hasContinuation_of_ell_eq_one' h
  · exact hasContinuation_of_ell_eq_neg_one h

/-- Every member of the class `C_1` (types `0, ±1`) has a continuation. -/
theorem hasContinuation_of_inClass_one {χ : AngChar} (h : InClass 1 χ) : HasContinuation χ :=
  hasContinuation_of_natAbs_le_one (by unfold InClass at h; omega)

/-- **Conditional 7/8 for the class `C_1`, continuation proved.** Given only rung 2's `GapPartI 1` and
`GapPartII 1`, every unitary Hecke character of `ℚ(ζ₃)` of infinity type `0` or `±1` has a continuation `L` to
`ℂ ∖ {0, 1}`, equal to the absolutely convergent series on `Re s > 1`, unique, and with no zero in
`Re s > 7/8`, `s ≠ 1`. -/
theorem sevenEighths_classOne (h1 : GapPartI 1) (h2 : GapPartII 1) {χ : AngChar} (hχ : InClass 1 χ) :
    ∃ L : ℂ → ℂ, IsContinuation χ L ∧
      (∀ s : ℂ, 1 < s.re → HasSum (term χ s) (L s)) ∧
      (∀ G, IsContinuation χ G → EqOn G L ({0, 1} : Set ℂ)ᶜ) ∧
      (∀ s : ℂ, (7 / 8 : ℝ) < s.re → s ≠ 1 → L s ≠ 0) := by
  obtain ⟨L, hL⟩ := hasContinuation_of_inClass_one hχ
  refine ⟨L, hL, fun s hs => hL.2 s hs ▸ hasSum_series χ hs, fun G hG => eqOn_of_continuations hG hL, ?_⟩
  exact (zeroFreeAbove_iff hL (by norm_num)).mp (sevenEighths_class h1 h2 χ hχ)

end

end HeckeInfType
