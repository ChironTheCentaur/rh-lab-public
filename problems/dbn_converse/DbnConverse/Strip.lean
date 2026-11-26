/-
De Bruijn's strip lemma: averaging the shifts `z ± ia` narrows the zero strip.

`strip_step`: let `f` be entire, even, real (`f(z̄) = conj f(z)`), of order `< 2` in the form
`‖f z‖ ≤ exp(K (1+‖z‖²)^ρ)` with `ρ < 1`, with `f(0) ≠ 0`, and suppose every non-real zero `w` of `f`
has `(Im w)² ≤ D`. Then for `a > 0` every non-real zero `z` of `f(z + ia) + f(z − ia)` has
`(Im z)² ≤ D − a²` (de Bruijn 1950).

Proof. `f(z) = G(z²)` and PNT+'s Hadamard theorem give `f(z) = f(0) ∏ (1 − z²/α)` as a limit of
partial products (`exists_prod_rep`, the same route as `LaguerrePolya.isLaguerrePolya_of_even`). As
`f` is real, `|f(Z)|⁴ = |f(0)|⁴ ∏ F(α, Z)` with `F(α, Z) = |1 − Z²/α|² |1 − Z̄²/α|²`, and for
`w² = α`, `F(α, Z) |α|⁴` is a product over the two conjugate pairs `w, w̄` and `−w, −w̄`. For one pair,
`P(x + i(y+a)) − P(x + i(y−a)) = 8ya(y² + a² + (x − Re w)² − (Im w)²)` (`pair_identity`), which is
positive when `y, a > 0` and `(Im w)² < y² + a²`. So `|f(z − ia)| < |f(z + ia)|` or `f(z − ia) = 0`, and
the sum cannot vanish.
-/
import LaguerrePolya

open Polynomial Complex Filter Topology Set Complex.Hadamard
open scoped NNReal ComplexConjugate

namespace DbnConverse

/-- **Product representation** of an even entire function of order `< 2` with `f(0) ≠ 0`:
`f(z) = lim f(0) ∏_{i ∈ s} (1 − z²/α i)` over finite sets `s`, where every square root of each `α i`
is a zero of `f`. -/
theorem exists_prod_rep {f : ℂ → ℂ} (hf : Differentiable ℂ f) (he : ∀ z, f (-z) = f z)
    {K ρ : ℝ} (hK : 0 < K) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hb : ∀ z, ‖f z‖ ≤ Real.exp (K * (1 + ‖z‖ ^ 2) ^ ρ)) (h0 : f 0 ≠ 0) :
    ∃ (ι : Type) (α : ι → ℂ), (∀ i, α i ≠ 0) ∧ (∀ i w, w ^ 2 = α i → f w = 0) ∧
      ∀ z, Tendsto (fun s : Finset ι => f 0 * ∏ i ∈ s, (1 - z ^ 2 / α i)) atTop (𝓝 (f z)) := by
  obtain ⟨G, hG, hGf⟩ := LaguerrePolya.exists_comp_sq_of_even hf he
  have hG0 : G 0 = f 0 := by simpa using hGf 0
  have hord := LaguerrePolya.entireOfOrderAtMost_of_comp_sq hG hGf hK hρ0 hb
  have hfl : Nat.floor ρ = 0 := Nat.floor_eq_zero.mpr hρ1
  have hnot : ∃ w, G w ≠ 0 := ⟨0, hG0 ▸ h0⟩
  have hsum : Summable (fun p : divisorZeroIndex₀ G (univ : Set ℂ) =>
      ‖divisorZeroIndex₀_val p‖⁻¹ ^ (0 + 1)) := by
    have h := EntireOfOrderAtMost.summable_norm_inv_pow_divisorZeroIndex₀ hord hρ0 hnot
    rwa [hfl] at h
  have hfac : ∀ w, G w = G 0 * divisorCanonicalProduct 0 G univ w := by
    obtain ⟨Pz, hP, hfac⟩ := hadamard_factorization_of_order hρ0 hnot hord
    rw [hfl] at hP hfac
    have hord0 : analyticOrderNatAt G 0 = 0 := by
      by_contra h
      exact (hG0 ▸ h0) (apply_eq_zero_of_analyticOrderNatAt_ne_zero h)
    have hPc : ∀ z, Polynomial.eval z Pz = Pz.coeff 0 := by
      intro z
      rw [eq_C_of_degree_le_zero (p := Pz) (by exact_mod_cast hP), eval_C, coeff_C_zero]
    have hcp0 : divisorCanonicalProduct 0 G univ 0 = 1 := by simp [divisorCanonicalProduct]
    have hG00 := hfac 0
    rw [hord0, pow_zero, mul_one, hPc, hcp0, mul_one] at hG00
    intro w
    rw [hfac w, hord0, pow_zero, mul_one, hPc, hG00]
  refine ⟨divisorZeroIndex₀ G (univ : Set ℂ), divisorZeroIndex₀_val, divisorZeroIndex₀_val_ne_zero,
    fun p w hw => ?_, fun z => ?_⟩
  · have hGa : G (divisorZeroIndex₀_val p) = 0 := by
      rw [hfac, divisorCanonicalProduct_eq_zero_at_index 0 G hsum p, mul_zero]
    rw [← hGf, hw, hGa]
  · have hloc : TendstoLocallyUniformlyOn
        (fun s w => ∏ q ∈ s, weierstrassFactor 0 (w / divisorZeroIndex₀_val q))
        (divisorCanonicalProduct 0 G univ) atTop univ :=
      hasProdLocallyUniformlyOn_divisorCanonicalProduct_univ 0 G hsum
    have ht := (hloc.tendsto_at (mem_univ (z ^ 2))).const_mul (G 0)
    rw [← hfac, hGf, hG0] at ht
    refine ht.congr fun s => ?_
    simp only [weierstrassFactor_zero]

/-- **The conjugate-pair identity.** -/
lemma pair_identity (z w : ℂ) (a : ℝ) :
    normSq (z + a * I - w) * normSq (z + a * I - conj w) -
      normSq (z - a * I - w) * normSq (z - a * I - conj w) =
    8 * z.im * a * (z.im ^ 2 + a ^ 2 + (z.re - w.re) ^ 2 - w.im ^ 2) := by
  simp only [normSq_apply, sub_re, add_re, sub_im, add_im, mul_re, mul_im, ofReal_re, ofReal_im,
    I_re, I_im, conj_re, conj_im]
  ring

lemma pair_lt {z w : ℂ} {a : ℝ} (hy : 0 < z.im) (ha : 0 < a) (hv : w.im ^ 2 < z.im ^ 2 + a ^ 2) :
    normSq (z - a * I - w) * normSq (z - a * I - conj w) <
      normSq (z + a * I - w) * normSq (z + a * I - conj w) := by
  have h := pair_identity z w a
  have : 0 < 8 * z.im * a * (z.im ^ 2 + a ^ 2 + (z.re - w.re) ^ 2 - w.im ^ 2) := by
    have : 0 < z.im ^ 2 + a ^ 2 + (z.re - w.re) ^ 2 - w.im ^ 2 := by nlinarith [sq_nonneg (z.re - w.re)]
    positivity
  linarith

/-- The factor of `|f(Z)|⁴` belonging to one zero `α` of `G`. -/
noncomputable def F (α Z : ℂ) : ℝ := normSq (1 - Z ^ 2 / α) * normSq (1 - conj Z ^ 2 / α)

lemma F_nonneg (α Z : ℂ) : 0 ≤ F α Z := mul_nonneg (normSq_nonneg _) (normSq_nonneg _)

lemma F_mul {w : ℂ} (hw : w ≠ 0) (Z : ℂ) :
    F (w ^ 2) Z * normSq (w ^ 2) ^ 2 =
      (normSq (Z - w) * normSq (Z - conj w)) * (normSq (Z - -w) * normSq (Z - conj (-w))) := by
  have hw2 : w ^ 2 ≠ 0 := pow_ne_zero 2 hw
  have h1 : normSq (1 - Z ^ 2 / w ^ 2) * normSq (w ^ 2) = normSq (Z - w) * normSq (Z - -w) := by
    rw [← normSq_mul, ← normSq_mul]
    have : (1 - Z ^ 2 / w ^ 2) * w ^ 2 = -((Z - w) * (Z - -w)) := by field_simp; ring
    rw [this, normSq_neg]
  have h2 : normSq (1 - conj Z ^ 2 / w ^ 2) * normSq (w ^ 2) =
      normSq (Z - conj w) * normSq (Z - conj (-w)) := by
    rw [← normSq_mul, ← normSq_conj (Z - conj w), ← normSq_conj (Z - conj (-w)), ← normSq_mul]
    have : (1 - conj Z ^ 2 / w ^ 2) * w ^ 2 = -(conj (Z - conj w) * conj (Z - conj (-w))) := by
      simp only [map_sub, map_neg, Complex.conj_conj]
      field_simp; ring
    rw [this, normSq_neg]
  unfold F
  calc normSq (1 - Z ^ 2 / w ^ 2) * normSq (1 - conj Z ^ 2 / w ^ 2) * normSq (w ^ 2) ^ 2
      = (normSq (1 - Z ^ 2 / w ^ 2) * normSq (w ^ 2)) *
          (normSq (1 - conj Z ^ 2 / w ^ 2) * normSq (w ^ 2)) := by ring
    _ = _ := by rw [h1, h2]; ring

lemma F_lt {w z : ℂ} {a : ℝ} (hw : w ≠ 0) (hy : 0 < z.im) (ha : 0 < a)
    (hv : w.im ^ 2 < z.im ^ 2 + a ^ 2) : F (w ^ 2) (z - a * I) < F (w ^ 2) (z + a * I) := by
  have hn : 0 < normSq (w ^ 2) ^ 2 := by
    have := normSq_pos.mpr (pow_ne_zero 2 hw); positivity
  refine lt_of_mul_lt_mul_right ?_ hn.le
  rw [F_mul hw, F_mul hw]
  have h1 := pair_lt (w := w) hy ha hv
  have h2 := pair_lt (w := -w) hy ha (by simpa using hv)
  exact mul_lt_mul'' h1 h2 (mul_nonneg (normSq_nonneg _) (normSq_nonneg _))
    (mul_nonneg (normSq_nonneg _) (normSq_nonneg _))

/-- Under the strip hypothesis, `f(z + ia) + f(z − ia) ≠ 0` when `Im z > 0` and `D < (Im z)² + a²`. -/
theorem add_shift_ne_zero {f : ℂ → ℂ} (hf : Differentiable ℂ f) (he : ∀ z, f (-z) = f z)
    (hr : ∀ z, f (conj z) = conj (f z))
    {K ρ : ℝ} (hK : 0 < K) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hb : ∀ z, ‖f z‖ ≤ Real.exp (K * (1 + ‖z‖ ^ 2) ^ ρ)) (h0 : f 0 ≠ 0)
    {D a : ℝ} (ha : 0 < a) (hz : ∀ w, f w = 0 → w.im = 0 ∨ w.im ^ 2 ≤ D)
    {z : ℂ} (hy : 0 < z.im) (hD : D < z.im ^ 2 + a ^ 2) :
    f (z + a * I) + f (z - a * I) ≠ 0 := by
  classical
  have hplus : f (z + a * I) ≠ 0 := by
    intro h
    rcases hz _ h with h' | h' <;> simp at h'
    · linarith
    · nlinarith
  obtain ⟨ι, α, hα0, hαz, ht⟩ := exists_prod_rep hf he hK hρ0 hρ1 hb h0
  have hpos : 0 < z.im ^ 2 + a ^ 2 := by positivity
  choose w hw using fun i => IsAlgClosed.exists_pow_nat_eq (α i) two_pos
  have hw0 : ∀ i, w i ≠ 0 := fun i h => hα0 i (by rw [← hw i, h]; ring)
  have hwim : ∀ i, (w i).im ^ 2 < z.im ^ 2 + a ^ 2 := by
    intro i
    rcases hz _ (hαz i (w i) (hw i)) with h | h
    · rw [h]; simpa using hpos
    · linarith
  -- `|f(Z)|⁴` as a limit of products
  set N : Finset ι → ℂ → ℝ := fun s Z => normSq (f 0) ^ 2 * ∏ i ∈ s, F (α i) Z with hNdef
  have hN : ∀ Z, Tendsto (fun s => N s Z) atTop (𝓝 (normSq (f Z) ^ 2)) := by
    intro Z
    have h := ((continuous_normSq.tendsto _).comp (ht Z)).mul
      ((continuous_normSq.tendsto _).comp (ht (conj Z)))
    rw [hr, normSq_conj, ← sq] at h
    refine h.congr fun s => ?_
    simp only [Function.comp_apply, hNdef, F, map_mul, map_prod, Finset.prod_mul_distrib]
    ring
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨i0⟩⟩
  · -- no zeros: `f` is the constant `f 0`
    have hconst : ∀ Z, f Z = f 0 := by
      intro Z
      have := ht Z
      simp only [Finset.eq_empty_of_isEmpty, Finset.prod_empty,
        mul_one] at this
      exact tendsto_nhds_unique this tendsto_const_nhds
    rw [hconst (z + a * I), hconst (z - a * I), ← two_mul]
    exact mul_ne_zero two_ne_zero h0
  · have hF := F_lt (hw0 i0) hy ha (hwim i0)
    rw [hw i0] at hF
    have key : ∀ᶠ s in atTop, N s (z - a * I) * F (α i0) (z + a * I) ≤
        N s (z + a * I) * F (α i0) (z - a * I) := by
      filter_upwards [eventually_ge_atTop {i0}] with s hs
      have hi0 : i0 ∈ s := hs (Finset.mem_singleton_self _)
      simp only [hNdef]
      rw [← Finset.mul_prod_erase s _ hi0, ← Finset.mul_prod_erase s _ hi0]
      have hle : ∏ i ∈ s.erase i0, F (α i) (z - a * I) ≤ ∏ i ∈ s.erase i0, F (α i) (z + a * I) :=
        Finset.prod_le_prod₀ (fun i _ => F_nonneg _ _) fun i _ => by
          have := F_lt (hw0 i) hy ha (hwim i); rw [hw i] at this; exact this.le
      have hc : 0 ≤ normSq (f 0) ^ 2 * F (α i0) (z - a * I) * F (α i0) (z + a * I) := by
        have := F_nonneg (α i0) (z - a * I); have := F_nonneg (α i0) (z + a * I); positivity
      calc normSq (f 0) ^ 2 * (F (α i0) (z - a * I) * ∏ i ∈ s.erase i0, F (α i) (z - a * I)) *
            F (α i0) (z + a * I)
          = (normSq (f 0) ^ 2 * F (α i0) (z - a * I) * F (α i0) (z + a * I)) *
              ∏ i ∈ s.erase i0, F (α i) (z - a * I) := by ring
        _ ≤ (normSq (f 0) ^ 2 * F (α i0) (z - a * I) * F (α i0) (z + a * I)) *
              ∏ i ∈ s.erase i0, F (α i) (z + a * I) := mul_le_mul_of_nonneg_left hle hc
        _ = _ := by ring
    have hlim := le_of_tendsto_of_tendsto ((hN _).mul_const _) ((hN _).mul_const _) key
    intro hsum
    by_cases hm : f (z - a * I) = 0
    · rw [hm, add_zero] at hsum; exact hplus hsum
    · have hn : 0 < normSq (f (z - a * I)) := normSq_pos.mpr hm
      have hF0 := F_nonneg (α i0) (z - a * I)
      have heq : f (z + a * I) = -f (z - a * I) := eq_neg_of_add_eq_zero_left hsum
      have hns : normSq (f (z + a * I)) = normSq (f (z - a * I)) := by rw [heq, normSq_neg]
      rw [hns] at hlim
      have : normSq (f (z - a * I)) ^ 2 * F (α i0) (z - a * I) <
          normSq (f (z - a * I)) ^ 2 * F (α i0) (z + a * I) :=
        mul_lt_mul_of_pos_left hF (by positivity)
      linarith

/-- **De Bruijn's strip lemma.** -/
theorem strip_step {f : ℂ → ℂ} (hf : Differentiable ℂ f) (he : ∀ z, f (-z) = f z)
    (hr : ∀ z, f (conj z) = conj (f z))
    {K ρ : ℝ} (hK : 0 < K) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hb : ∀ z, ‖f z‖ ≤ Real.exp (K * (1 + ‖z‖ ^ 2) ^ ρ)) (h0 : f 0 ≠ 0)
    {D a : ℝ} (ha : 0 < a) (hz : ∀ w, f w = 0 → w.im = 0 ∨ w.im ^ 2 ≤ D) (z : ℂ)
    (hz0 : f (z + a * I) + f (z - a * I) = 0) : z.im = 0 ∨ z.im ^ 2 ≤ D - a ^ 2 := by
  by_contra hcon
  push Not at hcon
  obtain ⟨hne, hlt⟩ := hcon
  rcases lt_or_gt_of_ne hne with hneg | hpos
  · refine add_shift_ne_zero hf he hr hK hρ0 hρ1 hb h0 ha hz (z := -z) (by simpa using hneg)
      (by simp; linarith) ?_
    rw [show -z + a * I = -(z - a * I) by ring, show -z - a * I = -(z + a * I) by ring, he, he,
      add_comm, hz0]
  · exact add_shift_ne_zero hf he hr hK hρ0 hρ1 hb h0 ha hz hpos (by linarith) hz0

end DbnConverse
