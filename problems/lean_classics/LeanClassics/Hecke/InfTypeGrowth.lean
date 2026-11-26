import LeanClassics.Hecke.InfTypeFE

/-!
# H-23 rung 6c-3: polynomial growth of the type-`ℓ` continuation in vertical strips

For an angular character `χ` of type `ℓ ≥ 1`, rung 5e's continuation `contL χ` (which is `series χ` on
`Re w > 1 + ℓ/2`, `contL_eq_series`) satisfies `|contL(w)| ≤ C (1 + |Im w|)^A` on every strip `α ≤ Re w ≤ β`
(`contL_poly_growth`). With `s = w + ℓ/2` and `F = Λ Γ⁻¹` (entire):

* right line `Re s = b₀ ≥ 2 + ℓ`: `F = 6 π^(−s) series`, bounded by the absolutely convergent majorant (`norm_F_right`);
* left line `Re s = 1/2 − m`: `Λ(s) = Λ̂(1 + ℓ − s)` (rung 6c-2), the dual series bounds `|Λ̂| ≤ π^(−σ) |Γ| Ŝ`, and
  the Gamma ratio `|Γ(1 + ℓ − s)/Γ(s)|` is polynomial on a half-integer line (`norm_Gamma_ratio_le`: shifts
  `Γ(z+1) = zΓ(z)` and `|Γ(1/2 − it)| = |Γ(1/2 + it)|`) (`norm_F_left`);
* inside: `Λ` bounded (rung 6c-1) and `|1/Γ| ≤ M e^{π|t|}` (`norm_inv_Gamma_le`: reflection, shifts, convexity of
  `Γ` on `[1, X]`);
* `strip_poly_of_lines`: Phragmén–Lindelöf (Mathlib `PhragmenLindelof.vertical_strip`) applied to
  `F(s) e^{(s − it₀)²}`, which turns the polynomial line bounds into the same polynomial bound inside.

The exponent `A` is not optimised (no convexity exponent is claimed). No claim about `L(E, s)`.
-/

namespace HeckeInfType

open OAI.SevenEighths OAI.SevenEighths.ThetaProduct OAI.SevenEighths.EisensteinTheta
  OAI.SevenEighths.HeckeTheta OAI.SevenEighths.HeckeFamily HeckeBridge
open Complex Set Filter

noncomputable section

/-! ## Gamma shifts -/

lemma norm_Gamma_add_nat_le (z : ℂ) (n : ℕ) (h : ∀ j : ℕ, j < n → z + j ≠ 0) :
    ‖Complex.Gamma (z + n)‖ ≤ (‖z‖ + n) ^ n * ‖Complex.Gamma z‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hn : z + n ≠ 0 := h n (Nat.lt_succ_self n)
    have ih' := ih (fun j hj => h j (Nat.lt_succ_of_lt hj))
    have e : z + ((n + 1 : ℕ) : ℂ) = (z + n) + 1 := by push_cast; ring
    rw [e, Complex.Gamma_add_one _ hn, norm_mul]
    have h1 : ‖z + n‖ ≤ ‖z‖ + (n + 1 : ℕ) := by
      calc ‖z + n‖ ≤ ‖z‖ + ‖(n : ℂ)‖ := norm_add_le _ _
        _ = ‖z‖ + n := by rw [Complex.norm_natCast]
        _ ≤ ‖z‖ + (n + 1 : ℕ) := by push_cast; linarith
    have h2 : (‖z‖ + n) ^ n ≤ (‖z‖ + (n + 1 : ℕ)) ^ n := by
      gcongr
      push_cast; linarith
    calc ‖z + n‖ * ‖Complex.Gamma (z + n)‖
        ≤ (‖z‖ + (n + 1 : ℕ)) * ((‖z‖ + n) ^ n * ‖Complex.Gamma z‖) := by gcongr
      _ ≤ (‖z‖ + (n + 1 : ℕ)) * ((‖z‖ + (n + 1 : ℕ)) ^ n * ‖Complex.Gamma z‖) := by gcongr
      _ = (‖z‖ + (n + 1 : ℕ)) ^ (n + 1) * ‖Complex.Gamma z‖ := by ring

lemma le_norm_Gamma_add_nat (z : ℂ) (n : ℕ) (h : z.im ≠ 0) :
    |z.im| ^ n * ‖Complex.Gamma z‖ ≤ ‖Complex.Gamma (z + n)‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hn : z + n ≠ 0 := by
      intro h0
      apply h
      have := congrArg Complex.im h0
      simpa using this
    have e : z + ((n + 1 : ℕ) : ℂ) = (z + n) + 1 := by push_cast; ring
    rw [e, Complex.Gamma_add_one _ hn, norm_mul]
    have h1 : |z.im| ≤ ‖z + n‖ := by
      calc |z.im| = |(z + n).im| := by simp
        _ ≤ ‖z + n‖ := Complex.abs_im_le_norm _
    calc |z.im| ^ (n + 1) * ‖Complex.Gamma z‖ = |z.im| * (|z.im| ^ n * ‖Complex.Gamma z‖) := by ring
      _ ≤ ‖z + n‖ * ‖Complex.Gamma (z + n)‖ := by gcongr

lemma norm_Gamma_conj (z : ℂ) : ‖Complex.Gamma ((starRingEnd ℂ) z)‖ = ‖Complex.Gamma z‖ := by
  rw [Complex.Gamma_conj, Complex.norm_conj]

/-- **The Gamma ratio on a half-integer line.** For `s = 1/2 − m + it` and an integer `k ≥ 1`,
`|Γ(k − s)| ≤ (1/2 + |t| + k + m)^(k−1+m) (|s| + m)^m |Γ(s)|`. -/
lemma norm_Gamma_ratio_le (k m : ℕ) (hk : 1 ≤ k) (t : ℝ) :
    ‖Complex.Gamma (k - (((1 / 2 : ℝ) - m : ℝ) + t * I))‖ ≤
      (1 / 2 + |t| + k + m) ^ (k - 1 + m) * (‖(((1 / 2 : ℝ) - m : ℝ) : ℂ) + t * I‖ + m) ^ m *
        ‖Complex.Gamma (((1 / 2 : ℝ) - m : ℝ) + t * I)‖ := by
  set s : ℂ := (((1 / 2 : ℝ) - m : ℝ) : ℂ) + t * I with hs
  set z1 : ℂ := (1 / 2 : ℂ) - t * I with hz1
  have e1 : (k : ℂ) - s = z1 + ((k - 1 + m : ℕ) : ℂ) := by
    rw [hs, hz1]
    have : ((k - 1 + m : ℕ) : ℂ) = (k : ℂ) - 1 + m := by
      rw [Nat.cast_add, Nat.cast_sub hk]; push_cast; ring
    rw [this]; push_cast; ring
  have hz1ne : ∀ j : ℕ, j < k - 1 + m → z1 + j ≠ 0 := by
    intro j _ h0
    have := congrArg Complex.re h0
    simp [hz1] at this
    linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
  have h1 := norm_Gamma_add_nat_le z1 (k - 1 + m) hz1ne
  have hconj : (starRingEnd ℂ) z1 = s + m := by
    rw [hz1, hs]
    apply Complex.ext <;> simp
  have h2 : ‖Complex.Gamma z1‖ = ‖Complex.Gamma (s + m)‖ := by
    rw [← norm_Gamma_conj z1, hconj]
  have hsne : ∀ j : ℕ, j < m → s + j ≠ 0 := by
    intro j _ h0
    have := congrArg Complex.re h0
    simp [hs] at this
    have h2 : ((2 * (j : ℤ) - 2 * m : ℤ) : ℝ) = -1 := by push_cast; linarith
    have h3 : (2 * (j : ℤ) - 2 * m : ℤ) = -1 := by exact_mod_cast h2
    omega
  have h3 := norm_Gamma_add_nat_le s m hsne
  have hz1n : ‖z1‖ ≤ 1 / 2 + |t| := by
    calc ‖z1‖ ≤ ‖(1 / 2 : ℂ)‖ + ‖(t : ℂ) * I‖ := norm_sub_le _ _
      _ = 1 / 2 + |t| := by
        rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
        norm_num
  have h4 : (‖z1‖ + ((k - 1 + m : ℕ) : ℝ)) ^ (k - 1 + m) ≤ (1 / 2 + |t| + k + m) ^ (k - 1 + m) := by
    have hc : ((k - 1 + m : ℕ) : ℝ) ≤ k + m := by
      rw [Nat.cast_add, Nat.cast_sub hk]; push_cast; linarith
    exact pow_le_pow_left₀ (by positivity) (by linarith) _
  rw [e1]
  calc ‖Complex.Gamma (z1 + ((k - 1 + m : ℕ) : ℂ))‖
      ≤ (‖z1‖ + ((k - 1 + m : ℕ) : ℝ)) ^ (k - 1 + m) * ‖Complex.Gamma z1‖ := h1
    _ ≤ (1 / 2 + |t| + k + m) ^ (k - 1 + m) * ‖Complex.Gamma (s + m)‖ := by
        rw [h2]; gcongr
    _ ≤ (1 / 2 + |t| + k + m) ^ (k - 1 + m) * ((‖s‖ + m) ^ m * ‖Complex.Gamma s‖) := by
        gcongr
    _ = _ := by ring

/-! ## `1/Γ` on a vertical strip -/

/-- (As `LeanClassics.Lindelof.norm_Gamma_le_Gamma_re`, restated here to keep this module's closure small.) -/
lemma norm_Gamma_le_Gamma_re {s : ℂ} (hs : 0 < s.re) : ‖Complex.Gamma s‖ ≤ Real.Gamma s.re := by
  rw [Complex.Gamma_eq_integral hs, Complex.GammaIntegral, Real.Gamma_eq_integral hs]
  refine (MeasureTheory.norm_integral_le_integral_norm _).trans (le_of_eq ?_)
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi (fun x hx => ?_)
  simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  rw [Complex.norm_cpow_eq_rpow_re_of_pos hx]
  simp

/-- (As `LeanClassics.Lindelof.norm_cos_le_exp`.) -/
lemma norm_cos_le_exp (z : ℂ) : ‖Complex.cos z‖ ≤ Real.exp |z.im| := by
  rw [Complex.cos]
  have h1 : ‖Complex.exp (z * I)‖ = Real.exp (-z.im) := by rw [Complex.norm_exp]; simp
  have h2 : ‖Complex.exp (-z * I)‖ = Real.exp z.im := by rw [Complex.norm_exp]; simp
  rw [norm_div, Complex.norm_two]
  calc ‖Complex.exp (z * I) + Complex.exp (-z * I)‖ / 2
      ≤ (‖Complex.exp (z * I)‖ + ‖Complex.exp (-z * I)‖) / 2 := by gcongr; exact norm_add_le _ _
    _ = (Real.exp (-z.im) + Real.exp z.im) / 2 := by rw [h1, h2]
    _ ≤ Real.exp |z.im| := by
        have := Real.exp_le_exp.mpr (neg_le_abs z.im)
        have := Real.exp_le_exp.mpr (le_abs_self z.im)
        linarith

lemma norm_sin_le_exp (z : ℂ) : ‖Complex.sin z‖ ≤ Real.exp |z.im| := by
  rw [← Complex.cos_sub_pi_div_two]
  have := norm_cos_le_exp (z - Real.pi / 2)
  have hi : (z - (Real.pi : ℂ) / 2).im = z.im := by simp
  rwa [hi] at this

/-- **`1/Γ` grows at most like `e^{π|t|}` on a vertical strip** (`|t| ≥ 1`). -/
lemma norm_inv_Gamma_le (a b : ℝ) : ∃ M : ℝ, 0 ≤ M ∧ ∀ s : ℂ, a ≤ s.re → s.re ≤ b → 1 ≤ |s.im| →
    ‖(Complex.Gamma s)⁻¹‖ ≤ M * Real.exp (Real.pi * |s.im|) := by
  set n : ℕ := ⌈b⌉₊ with hn
  have hbn : b ≤ n := Nat.le_ceil b
  set X : ℝ := max 1 (1 - a + n) with hX
  refine ⟨max (Real.Gamma 1) (Real.Gamma X) / Real.pi, by
    have := Real.Gamma_pos_of_pos (show (0 : ℝ) < 1 by norm_num); positivity, fun s ha hb ht => ?_⟩
  have ht0 : s.im ≠ 0 := by intro h; rw [h, abs_zero] at ht; linarith
  have hsin : Complex.sin (Real.pi * s) ≠ 0 := by
    rw [Ne, Complex.sin_eq_zero_iff]
    rintro ⟨k, hk⟩
    have h2 : ((Real.pi : ℂ) * s).im = ((k : ℂ) * Real.pi).im := by rw [hk]
    simp only [mul_im, ofReal_re, ofReal_im, intCast_re, intCast_im, zero_mul, add_zero, mul_zero] at h2
    rcases mul_eq_zero.mp h2 with h | h
    · exact Real.pi_ne_zero h
    · exact ht0 h
  have hrefl := Complex.Gamma_mul_Gamma_one_sub s
  have hG : Complex.Gamma s ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hrefl
    exact (div_ne_zero (by exact_mod_cast Real.pi_ne_zero) hsin) hrefl.symm
  have hinv : (Complex.Gamma s)⁻¹ = Complex.Gamma (1 - s) * Complex.sin (Real.pi * s) / Real.pi := by
    have hπ : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    have key : Complex.Gamma s * Complex.Gamma (1 - s) * Complex.sin (Real.pi * s) = Real.pi := by
      rw [hrefl, div_mul_cancel₀ _ hsin]
    field_simp
    rw [show s * (Real.pi : ℂ) = Real.pi * s by ring]
    linear_combination -key
  -- shift `1 − s` right by `n`
  have h1s : (1 - s).im ≠ 0 := by simpa using ht0
  have hshift := le_norm_Gamma_add_nat (1 - s) n h1s
  have him : |(1 - s).im| = |s.im| := by simp
  rw [him] at hshift
  have hone : 1 ≤ |s.im| ^ n := one_le_pow₀ ht
  have hre : ((1 - s) + n).re = 1 - s.re + n := by simp
  have hre1 : 1 ≤ ((1 - s) + n).re := by rw [hre]; linarith
  have hreX : ((1 - s) + n).re ≤ X := by rw [hre]; exact le_max_of_le_right (by linarith)
  have hGam : ‖Complex.Gamma ((1 - s) + n)‖ ≤ max (Real.Gamma 1) (Real.Gamma X) := by
    refine (norm_Gamma_le_Gamma_re (by linarith)).trans ?_
    have hX1 : (1 : ℝ) ≤ X := le_max_left _ _
    have hseg : ((1 - s) + n).re ∈ segment ℝ (1 : ℝ) X := by
      rw [segment_eq_Icc hX1]; exact ⟨hre1, hreX⟩
    exact Real.convexOn_Gamma.le_on_segment (by norm_num : (1 : ℝ) ∈ Ioi 0)
      (show X ∈ Ioi (0 : ℝ) from lt_of_lt_of_le one_pos hX1) hseg
  have hG1 : ‖Complex.Gamma (1 - s)‖ ≤ max (Real.Gamma 1) (Real.Gamma X) := by
    have h0 := norm_nonneg (Complex.Gamma (1 - s))
    nlinarith
  have hsinb : ‖Complex.sin (Real.pi * s)‖ ≤ Real.exp (Real.pi * |s.im|) := by
    have := norm_sin_le_exp (Real.pi * s)
    have hi : ((Real.pi : ℂ) * s).im = Real.pi * s.im := by simp
    rwa [hi, abs_mul, abs_of_pos Real.pi_pos] at this
  rw [hinv, norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
  rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right Real.pi_pos]
  gcongr

/-! ## Phragmén–Lindelöf with a polynomial weight -/

lemma one_add_rpow_le_exp {x A : ℝ} (hx : 0 ≤ x) (hA : 0 ≤ A) : (1 + x) ^ A ≤ Real.exp (A * x) := by
  rw [Real.rpow_def_of_pos (by linarith), mul_comm]
  apply Real.exp_le_exp.mpr
  have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 + x by linarith)
  nlinarith

lemma one_add_abs_le_mul (t t₀ : ℝ) : 1 + |t| ≤ (1 + |t₀|) * (1 + |t - t₀|) := by
  have h := abs_sub_abs_le_abs_sub t t₀
  nlinarith [abs_nonneg t₀, abs_nonneg (t - t₀)]

lemma norm_cexp_sq (z : ℂ) (t₀ : ℝ) :
    ‖Complex.exp ((z - t₀ * I) ^ 2)‖ = Real.exp (z.re ^ 2 - (z.im - t₀) ^ 2) := by
  rw [Complex.norm_exp]
  congr 1
  simp [sq]

/-- **Phragmén–Lindelöf, polynomial form.** An entire `F` with `|F| ≤ K (1 + |t|)^A` on both lines `Re s = a, b`
and at most double-exponential growth inside satisfies `|F| ≤ K e^{a² + b² + A²/4} (1 + |t|)^A` on the strip. -/
theorem strip_poly_of_lines {F : ℂ → ℂ} (hF : Differentiable ℂ F) {a b A K B c : ℝ}
    (hA : 0 ≤ A) (hK : 0 ≤ K) (hc0 : 0 ≤ c) (hc : c < Real.pi / (b - a))
    (hgrowth : ∀ z : ℂ, a < z.re → z.re < b → 1 ≤ |z.im| → ‖F z‖ ≤ Real.exp (B * Real.exp (c * |z.im|)))
    (ha : ∀ t : ℝ, ‖F (a + t * I)‖ ≤ K * (1 + |t|) ^ A)
    (hb : ∀ t : ℝ, ‖F (b + t * I)‖ ≤ K * (1 + |t|) ^ A)
    {σ t₀ : ℝ} (hσa : a ≤ σ) (hσb : σ ≤ b) :
    ‖F (σ + t₀ * I)‖ ≤ K * Real.exp (a ^ 2 + b ^ 2 + A ^ 2 / 4) * (1 + |t₀|) ^ A := by
  set g : ℂ → ℂ := fun z => F z * Complex.exp ((z - t₀ * I) ^ 2) with hg
  have hgd : Differentiable ℂ g := hF.mul (by fun_prop)
  have hnorm : ∀ z, ‖g z‖ = ‖F z‖ * Real.exp (z.re ^ 2 - (z.im - t₀) ^ 2) := fun z => by
    rw [hg, norm_mul, norm_cexp_sq]
  set C := K * Real.exp (a ^ 2 + b ^ 2 + A ^ 2 / 4) * (1 + |t₀|) ^ A with hC
  -- the line bound, for either line
  have hline : ∀ x : ℝ, (x = a ∨ x = b) → ∀ t : ℝ, ‖F (x + t * I)‖ ≤ K * (1 + |t|) ^ A →
      ‖g (x + t * I)‖ ≤ C := by
    intro x hx t hFt
    rw [hnorm]
    have hre : ((x : ℂ) + t * I).re = x := by simp
    have him : ((x : ℂ) + t * I).im = t := by simp
    rw [hre, him]
    set u := t - t₀
    have hx2 : x ^ 2 ≤ a ^ 2 + b ^ 2 := by rcases hx with h | h <;> rw [h] <;> nlinarith [sq_nonneg a, sq_nonneg b]
    have h1 : (1 + |t|) ^ A ≤ (1 + |t₀|) ^ A * Real.exp (A * |u|) := by
      calc (1 + |t|) ^ A ≤ ((1 + |t₀|) * (1 + |u|)) ^ A :=
            Real.rpow_le_rpow (by positivity) (one_add_abs_le_mul t t₀) hA
        _ = (1 + |t₀|) ^ A * (1 + |u|) ^ A := Real.mul_rpow (by positivity) (by positivity)
        _ ≤ (1 + |t₀|) ^ A * Real.exp (A * |u|) := by
            gcongr; exact one_add_rpow_le_exp (abs_nonneg u) hA
    have h2 : Real.exp (A * |u|) * Real.exp (x ^ 2 - u ^ 2) ≤ Real.exp (a ^ 2 + b ^ 2 + A ^ 2 / 4) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have : u ^ 2 = |u| ^ 2 := (sq_abs u).symm
      nlinarith [sq_nonneg (|u| - A / 2)]
    calc ‖F (x + t * I)‖ * Real.exp (x ^ 2 - u ^ 2)
        ≤ K * (1 + |t|) ^ A * Real.exp (x ^ 2 - u ^ 2) := by gcongr
      _ ≤ K * ((1 + |t₀|) ^ A * Real.exp (A * |u|)) * Real.exp (x ^ 2 - u ^ 2) := by gcongr
      _ = K * (1 + |t₀|) ^ A * (Real.exp (A * |u|) * Real.exp (x ^ 2 - u ^ 2)) := by ring
      _ ≤ K * (1 + |t₀|) ^ A * Real.exp (a ^ 2 + b ^ 2 + A ^ 2 / 4) := by gcongr
      _ = C := by rw [hC]; ring
  have hPL := PhragmenLindelof.vertical_strip (f := g) (a := a) (b := b) (C := C)
    (z := (σ : ℂ) + t₀ * I) hgd.diffContOnCl
    ⟨c, hc, |B| + (a ^ 2 + b ^ 2), by
      refine Asymptotics.IsBigO.of_bound 1 ?_
      have h1 : ∀ᶠ z in comap (_root_.abs ∘ Complex.im) atTop ⊓ 𝓟 (Complex.re ⁻¹' Ioo a b),
          1 ≤ |z.im| :=
        (tendsto_comap.eventually (eventually_ge_atTop 1)).filter_mono inf_le_left
      have h2 : ∀ᶠ z in comap (_root_.abs ∘ Complex.im) atTop ⊓ 𝓟 (Complex.re ⁻¹' Ioo a b),
          z ∈ Complex.re ⁻¹' Ioo a b :=
        (eventually_principal.mpr fun z hz => hz).filter_mono inf_le_right
      filter_upwards [h1, h2] with z hz hU
      obtain ⟨hza, hzb⟩ := hU
      rw [one_mul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), hnorm]
      have hx2 : z.re ^ 2 ≤ a ^ 2 + b ^ 2 := by
        rcases le_total 0 z.re with h | h <;> nlinarith [sq_nonneg a, sq_nonneg b]
      have hE1 : 1 ≤ Real.exp (c * |z.im|) := Real.one_le_exp (by positivity)
      have hF := hgrowth z hza hzb hz
      have hE2 : Real.exp (z.re ^ 2 - (z.im - t₀) ^ 2) ≤ Real.exp (a ^ 2 + b ^ 2) :=
        Real.exp_le_exp.mpr (by nlinarith [sq_nonneg (z.im - t₀)])
      calc ‖F z‖ * Real.exp (z.re ^ 2 - (z.im - t₀) ^ 2)
          ≤ Real.exp (B * Real.exp (c * |z.im|)) * Real.exp (a ^ 2 + b ^ 2) := by gcongr
        _ = Real.exp (B * Real.exp (c * |z.im|) + (a ^ 2 + b ^ 2)) := (Real.exp_add _ _).symm
        _ ≤ Real.exp ((|B| + (a ^ 2 + b ^ 2)) * Real.exp (c * |z.im|)) := by
            apply Real.exp_le_exp.mpr
            have hS : (0 : ℝ) ≤ a ^ 2 + b ^ 2 := by positivity
            have hBE : B * Real.exp (c * |z.im|) ≤ |B| * Real.exp (c * |z.im|) :=
              mul_le_mul_of_nonneg_right (le_abs_self B) (Real.exp_pos _).le
            nlinarith⟩
    (fun z hz => by
      have hz' : z = ((a : ℝ) : ℂ) + z.im * I := by apply Complex.ext <;> simp [hz]
      rw [hz']; exact hline a (Or.inl rfl) z.im (ha z.im))
    (fun z hz => by
      have hz' : z = ((b : ℝ) : ℂ) + z.im * I := by apply Complex.ext <;> simp [hz]
      rw [hz']; exact hline b (Or.inr rfl) z.im (hb z.im))
    (by simpa using hσa) (by simpa using hσb)
  rw [hnorm] at hPL
  have hre : ((σ : ℂ) + t₀ * I).re = σ := by simp
  have him : ((σ : ℂ) + t₀ * I).im = t₀ := by simp
  rw [hre, him, sub_self] at hPL
  have hexp : 1 ≤ Real.exp (σ ^ 2 - 0 ^ 2) := Real.one_le_exp (by nlinarith)
  have hF0 : 0 ≤ ‖F (σ + t₀ * I)‖ := norm_nonneg _
  nlinarith

/-! ## The two lines for `F = Λ Γ⁻¹` -/

/-- The dual `Λ̂` on `Re s > 1 + ℓ`: `|Λ̂(s)| ≤ π^(−σ) |Γ(s)| Ŝ(σ)`. -/
lemma norm_pairL_symm_Λ_le {N : ℕ} [NeZero N] (w : Fin N × Fin N → ℂ) (σ : ℤ) (l : ℕ) (hl : 1 ≤ l) {s : ℂ}
    (hs : 1 + l < s.re) :
    ‖(pairL w σ l hl).symm.Λ s‖ ≤ Real.pi ^ (-s.re) * ‖Complex.Gamma s‖ *
      ∑' q : ((Fin N × Fin N) × Fin 2) × (ℤ × ℤ),
        ‖w q.1.1 * (gridCellPair N σ l hl q.1).ε * dualCoeff N (Real.sqrt 3 * N) (gxs N q.1) (gys N σ q.1) l q.2‖ /
          cellQHat N (Real.sqrt 3 * N) q.2 ^ s.re := by
  have h := hasSum_pairL_symm_Λ w σ l hl hs
  have hl0 : (0 : ℝ) ≤ l := Nat.cast_nonneg l
  have hsum := summable_pairL_dual w σ l hl (r := s.re) (by linarith)
  have hπ : (0 : ℝ) < Real.pi := Real.pi_pos
  have hterm : ∀ q : ((Fin N × Fin N) × Fin 2) × (ℤ × ℤ),
      ‖(Real.pi : ℂ) ^ (-s) * Complex.Gamma s *
          (w q.1.1 * (gridCellPair N σ l hl q.1).ε *
            dualCoeff N (Real.sqrt 3 * N) (gxs N q.1) (gys N σ q.1) l q.2) /
          ((cellQHat N (Real.sqrt 3 * N) q.2 : ℝ) : ℂ) ^ s‖ =
        Real.pi ^ (-s.re) * ‖Complex.Gamma s‖ *
          (‖w q.1.1 * (gridCellPair N σ l hl q.1).ε *
            dualCoeff N (Real.sqrt 3 * N) (gxs N q.1) (gys N σ q.1) l q.2‖ /
            cellQHat N (Real.sqrt 3 * N) q.2 ^ s.re) := by
    intro q
    by_cases hQ : cellQHat N (Real.sqrt 3 * N) q.2 = 0
    · have h0 : dualCoeff N (Real.sqrt 3 * N) (gxs N q.1) (gys N σ q.1) l q.2 = 0 := by
        rw [dualCoeff, cellZeta_eq_zero_of_cellQHat _ _ hQ, zero_pow (by omega), zero_mul]
      simp [h0]
    have hQp := cellQHat_pos_of_ne _ _ hQ
    rw [norm_div, norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hπ,
      Complex.norm_cpow_eq_rpow_re_of_pos hQp, Complex.neg_re]
    ring
  have hsn : Summable fun q : ((Fin N × Fin N) × Fin 2) × (ℤ × ℤ) => ‖(Real.pi : ℂ) ^ (-s) * Complex.Gamma s *
          (w q.1.1 * (gridCellPair N σ l hl q.1).ε *
            dualCoeff N (Real.sqrt 3 * N) (gxs N q.1) (gys N σ q.1) l q.2) /
          ((cellQHat N (Real.sqrt 3 * N) q.2 : ℝ) : ℂ) ^ s‖ := by
    simp_rw [hterm]; exact hsum.mul_left _
  rw [← h.tsum_eq]
  refine (norm_tsum_le_tsum_norm hsn).trans (le_of_eq ?_)
  simp_rw [hterm]
  rw [tsum_mul_left]

/-! ## Assembly -/

/-- `contL(w) = π^s F(s) / 6` with `s = w + ℓ/2` and `F = Λ Γ⁻¹`. -/
lemma contL_eq_F (χ : AngChar) [NeZero (periodOf χ)] (σ : ℤ) (l : ℕ) (hl : 1 ≤ l) (w : ℂ) :
    contL χ σ l hl w = (Real.pi : ℂ) ^ (w + l / 2) *
      ((pairL (gridWeight χ) σ l hl).Λ (w + l / 2) * (Complex.Gamma (w + l / 2))⁻¹) / 6 := by
  unfold contL; ring

open scoped Classical in
/-- The right line: `|F(s)| ≤ 6 T` for `Re s ≥ 2 + ℓ`, with `T` the majorant series at `σ = 2`. -/
lemma norm_F_right (χ : AngChar) [NeZero (periodOf χ)] {σ : ℤ} (hσ : σ = 1 ∨ σ = -1)
    (hσc : 2 * χ.emb ((omega : O) : K) + 1 = σ * (I * Real.sqrt 3)) {l : ℕ} (hl : 1 ≤ l) (hℓ : χ.ell = l)
    {s : ℂ} (hs : 2 + (l : ℝ) ≤ s.re) :
    ‖(pairL (gridWeight χ) σ l hl).Λ s * (Complex.Gamma s)⁻¹‖ ≤
      6 * ∑' z : O, (if z = 0 then (0 : ℝ) else (‖χ.emb z‖ ^ 2) ^ (-(2 : ℝ))) / 6 := by
  classical
  have hl0 : (0 : ℝ) ≤ l := Nat.cast_nonneg l
  set w := s - l / 2 with hw
  have hwre : w.re = s.re - l / 2 := by simp [hw]
  have hsw : w + l / 2 = s := by simp [hw]
  have hser := contL_eq_series χ hσ hσc hl hℓ (w := w) (by rw [hwre]; linarith)
  rw [contL_eq_F, hsw] at hser
  have hπ : (Real.pi : ℂ) ^ s ≠ 0 := by
    rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast Real.pi_ne_zero)]; exact Complex.exp_ne_zero _
  have hF : (pairL (gridWeight χ) σ l hl).Λ s * (Complex.Gamma s)⁻¹ =
      6 * ((Real.pi : ℂ) ^ s)⁻¹ * series χ w := by
    rw [← hser]; field_simp
  rw [hF, norm_mul, norm_mul, norm_inv, Complex.norm_cpow_eq_rpow_re_of_pos Real.pi_pos]
  have hπs : 1 ≤ Real.pi ^ s.re := Real.one_le_rpow (by linarith [Real.pi_gt_three]) (by linarith)
  have hinv : (Real.pi ^ s.re)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hπs
  have hw1 : (2 : ℝ) ≤ w.re := by rw [hwre]; linarith
  have hmaj := (summable_normSq_rpow χ.emb (σ := 2) (by norm_num)).div_const 6
  have hseries : ‖series χ w‖ ≤ ∑' z : O, (if z = 0 then (0 : ℝ) else (‖χ.emb z‖ ^ 2) ^ (-(2 : ℝ))) / 6 := by
    refine (norm_tsum_le_tsum_norm (summable_norm_term χ (by linarith))).trans ?_
    exact Summable.tsum_le_tsum (fun z => norm_term_le χ hw1 z) (summable_norm_term χ (by linarith)) hmaj
  have h6 : ‖(6 : ℂ)‖ = 6 := by norm_num
  rw [h6]
  have hS0 : 0 ≤ ‖series χ w‖ := norm_nonneg _
  calc 6 * (Real.pi ^ s.re)⁻¹ * ‖series χ w‖ ≤ 6 * 1 * ‖series χ w‖ := by gcongr
    _ ≤ 6 * ∑' z : O, (if z = 0 then (0 : ℝ) else (‖χ.emb z‖ ^ 2) ^ (-(2 : ℝ))) / 6 := by
        rw [mul_one]; gcongr

/-- The left line `Re s = 1/2 − m` (`m ≥ 1`): `|F(s)| ≤ π^(−(1/2+ℓ+m)) Ŝ (1/2+|t|+ℓ+1+m)^(ℓ+m) (|s|+m)^m`. -/
lemma norm_F_left {N : ℕ} [NeZero N] (w : Fin N × Fin N → ℂ) (σ : ℤ) (l : ℕ) (hl : 1 ≤ l) (m : ℕ) (hm : 1 ≤ m)
    (t : ℝ) :
    ‖(pairL w σ l hl).Λ (((1 / 2 : ℝ) - m : ℝ) + t * I) * (Complex.Gamma (((1 / 2 : ℝ) - m : ℝ) + t * I))⁻¹‖ ≤
      Real.pi ^ (-((1 / 2 : ℝ) + l + m)) *
        (∑' q : ((Fin N × Fin N) × Fin 2) × (ℤ × ℤ),
          ‖w q.1.1 * (gridCellPair N σ l hl q.1).ε * dualCoeff N (Real.sqrt 3 * N) (gxs N q.1) (gys N σ q.1) l q.2‖ /
            cellQHat N (Real.sqrt 3 * N) q.2 ^ ((1 / 2 : ℝ) + l + m)) *
        ((1 / 2 + |t| + (l + 1 : ℕ) + m) ^ (l + 1 - 1 + m) *
          (‖(((1 / 2 : ℝ) - m : ℝ) : ℂ) + t * I‖ + m) ^ m) := by
  set s : ℂ := (((1 / 2 : ℝ) - m : ℝ) : ℂ) + t * I with hs
  have hsre : s.re = 1 / 2 - m := by simp [hs]
  set s' : ℂ := 1 + l - s with hs'
  have hs're : s'.re = 1 / 2 + l + m := by simp [hs', hsre]; ring
  have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hFE : (pairL w σ l hl).Λ s = (pairL w σ l hl).symm.Λ s' := by
    rw [← pairL_functional_equation]; congr 1; rw [hs']; ring
  have hΛ := norm_pairL_symm_Λ_le w σ l hl (s := s') (by rw [hs're]; linarith)
  rw [hs're] at hΛ
  have hk : s' = ((l + 1 : ℕ) : ℂ) - s := by rw [hs']; push_cast; ring
  have hratio := norm_Gamma_ratio_le (l + 1) m (by omega) t
  rw [← hs, ← hk] at hratio
  have hG : Complex.Gamma s ≠ 0 := by
    apply Complex.Gamma_ne_zero
    intro j hj
    have := congrArg Complex.re hj
    simp [hs] at this
    have h2 : ((2 * (j : ℤ) - 2 * m : ℤ) : ℝ) = -1 := by push_cast; linarith
    have h3 : (2 * (j : ℤ) - 2 * m : ℤ) = -1 := by exact_mod_cast h2
    omega
  have hGp : 0 < ‖Complex.Gamma s‖ := norm_pos_iff.mpr hG
  rw [hFE, norm_mul, norm_inv]
  set S := ∑' q : ((Fin N × Fin N) × Fin 2) × (ℤ × ℤ),
          ‖w q.1.1 * (gridCellPair N σ l hl q.1).ε * dualCoeff N (Real.sqrt 3 * N) (gxs N q.1) (gys N σ q.1) l q.2‖ /
            cellQHat N (Real.sqrt 3 * N) q.2 ^ ((1 / 2 : ℝ) + l + m)
  have hS : 0 ≤ S := tsum_nonneg (fun q => div_nonneg (norm_nonneg _)
    (Real.rpow_nonneg (cellQHat_nonneg _ _ _) _))
  rw [← div_eq_mul_inv, div_le_iff₀ hGp]
  calc ‖(pairL w σ l hl).symm.Λ s'‖ ≤ Real.pi ^ (-((1 / 2 : ℝ) + l + m)) * ‖Complex.Gamma s'‖ * S := hΛ
    _ ≤ Real.pi ^ (-((1 / 2 : ℝ) + l + m)) *
          ((1 / 2 + |t| + (l + 1 : ℕ) + m) ^ (l + 1 - 1 + m) * (‖s‖ + m) ^ m * ‖Complex.Gamma s‖) * S := by
        gcongr
    _ = _ := by ring

/-- **Polynomial growth of the type-`ℓ` continuation in vertical strips.** For every angular character of
type `ℓ ≥ 1` and every strip `α ≤ Re w ≤ β`, `|contL(w)| ≤ C (1 + |Im w|)^A`. -/
theorem contL_poly_growth (χ : AngChar) [NeZero (periodOf χ)] {σ : ℤ} (hσ : σ = 1 ∨ σ = -1)
    (hσc : 2 * χ.emb ((omega : O) : K) + 1 = σ * (I * Real.sqrt 3)) {l : ℕ} (hl : 1 ≤ l) (hℓ : χ.ell = l)
    (α β : ℝ) :
    ∃ C A : ℝ, 0 ≤ A ∧ ∀ w : ℂ, α ≤ w.re → w.re ≤ β → ‖contL χ σ l hl w‖ ≤ C * (1 + |w.im|) ^ A := by
  classical
  set P := pairL (gridWeight χ) σ l hl with hP
  set F : ℂ → ℂ := fun s => P.Λ s * (Complex.Gamma s)⁻¹ with hFdef
  have hFd : Differentiable ℂ F :=
    (differentiable_pairL_Λ _ _ _ _).mul Complex.differentiable_one_div_Gamma
  have hl0 : (0 : ℝ) ≤ l := Nat.cast_nonneg l
  set m : ℕ := ⌈(1 / 2 : ℝ) - α - l / 2⌉₊ + 1 with hmdef
  have hm : 1 ≤ m := by omega
  have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hmα : (1 / 2 : ℝ) - m ≤ α + l / 2 := by
    have := Nat.le_ceil ((1 / 2 : ℝ) - α - l / 2)
    have hm' : (m : ℝ) = ⌈(1 / 2 : ℝ) - α - l / 2⌉₊ + 1 := by rw [hmdef]; push_cast; ring
    linarith
  set a0 : ℝ := 1 / 2 - m with ha0def
  set b0 : ℝ := max (β + l / 2) (2 + l) with hb0def
  have hb0 : 2 + (l : ℝ) ≤ b0 := le_max_right _ _
  have hβ : β + l / 2 ≤ b0 := le_max_left _ _
  have ha0 : a0 < 0 := by rw [ha0def]; linarith
  have hab : a0 < b0 := by linarith
  set T := ∑' z : O, (if z = 0 then (0 : ℝ) else (‖χ.emb z‖ ^ 2) ^ (-(2 : ℝ))) / 6 with hTdef
  have hT : 0 ≤ T := tsum_nonneg (fun z => by split_ifs <;> positivity)
  obtain ⟨KL, hKL0, hleft0⟩ : ∃ KL : ℝ, 0 ≤ KL ∧ ∀ t : ℝ,
      ‖F ((a0 : ℂ) + t * I)‖ ≤ KL * (1 + |t|) ^ (l + 2 * m) := by
    set S := ∑' q : ((Fin (periodOf χ) × Fin (periodOf χ)) × Fin 2) × (ℤ × ℤ),
          ‖gridWeight χ q.1.1 * (gridCellPair (periodOf χ) σ l hl q.1).ε *
            dualCoeff (periodOf χ) (Real.sqrt 3 * (periodOf χ)) (gxs (periodOf χ) q.1)
              (gys (periodOf χ) σ q.1) l q.2‖ /
            cellQHat (periodOf χ) (Real.sqrt 3 * (periodOf χ)) q.2 ^ ((1 / 2 : ℝ) + l + m) with hSdef
    have hS : 0 ≤ S := tsum_nonneg (fun q => div_nonneg (norm_nonneg _)
      (Real.rpow_nonneg (cellQHat_nonneg _ _ _) _))
    set D : ℝ := l + 2 + 2 * m with hD
    have hD1 : 1 ≤ D := by rw [hD]; linarith
    refine ⟨Real.pi ^ (-((1 / 2 : ℝ) + l + m)) * S * D ^ (l + 2 * m), by positivity, fun t => ?_⟩
    have h := norm_F_left (gridWeight χ) σ l hl m hm t
    have hsn : ‖(((1 / 2 : ℝ) - m : ℝ) : ℂ) + t * I‖ ≤ m - 1 / 2 + |t| := by
      refine (Complex.norm_le_abs_re_add_abs_im _).trans (le_of_eq ?_)
      simp only [add_re, ofReal_re, mul_re, ofReal_im, I_re, I_im, mul_zero, mul_one, sub_zero, add_im,
        zero_add, add_zero]
      rw [abs_of_neg (by linarith)]
      simp
    have ht0 := abs_nonneg t
    have p1 : 1 / 2 + |t| + ((l + 1 : ℕ) : ℝ) + m ≤ D * (1 + |t|) := by
      push_cast; rw [hD]; nlinarith
    have p2 : ‖(((1 / 2 : ℝ) - m : ℝ) : ℂ) + t * I‖ + m ≤ D * (1 + |t|) := by
      rw [hD]; nlinarith
    have hpoly : (1 / 2 + |t| + ((l + 1 : ℕ) : ℝ) + m) ^ (l + 1 - 1 + m) *
        (‖(((1 / 2 : ℝ) - m : ℝ) : ℂ) + t * I‖ + m) ^ m ≤ D ^ (l + 2 * m) * (1 + |t|) ^ (l + 2 * m) := by
      have e : l + 1 - 1 + m = l + m := by omega
      rw [e]
      calc (1 / 2 + |t| + ((l + 1 : ℕ) : ℝ) + m) ^ (l + m) *
            (‖(((1 / 2 : ℝ) - m : ℝ) : ℂ) + t * I‖ + m) ^ m
          ≤ (D * (1 + |t|)) ^ (l + m) * (D * (1 + |t|)) ^ m := by
            gcongr
          _ = D ^ (l + 2 * m) * (1 + |t|) ^ (l + 2 * m) := by
            rw [← pow_add, mul_pow]; congr 2 <;> omega
    have hS' := h
    rw [← hSdef] at hS'
    simp only [hFdef]
    rw [ha0def]
    calc _ ≤ _ := hS'
      _ ≤ Real.pi ^ (-((1 / 2 : ℝ) + l + m)) * S * (D ^ (l + 2 * m) * (1 + |t|) ^ (l + 2 * m)) := by
          gcongr
      _ = _ := by ring
  set K := max (6 * T) KL with hKdef
  have hK : 0 ≤ K := le_max_of_le_left (by positivity)
  set A : ℝ := ((l + 2 * m : ℕ) : ℝ) with hAdef
  have hA : 0 ≤ A := Nat.cast_nonneg _
  have hpowA : ∀ t : ℝ, (1 + |t|) ^ (l + 2 * m) = (1 + |t|) ^ A := fun t => by
    rw [hAdef, Real.rpow_natCast]
  have hright : ∀ t : ℝ, ‖F ((b0 : ℂ) + t * I)‖ ≤ K * (1 + |t|) ^ A := by
    intro t
    have h := norm_F_right χ hσ hσc hl hℓ (s := (b0 : ℂ) + t * I) (by simp; linarith)
    calc ‖F ((b0 : ℂ) + t * I)‖ ≤ 6 * T := h
      _ ≤ K := le_max_left _ _
      _ ≤ K * (1 + |t|) ^ A :=
          le_mul_of_one_le_right hK (Real.one_le_rpow (by linarith [abs_nonneg t]) hA)
  have hleft : ∀ t : ℝ, ‖F ((a0 : ℂ) + t * I)‖ ≤ K * (1 + |t|) ^ A := by
    intro t
    calc ‖F ((a0 : ℂ) + t * I)‖ ≤ KL * (1 + |t|) ^ (l + 2 * m) := hleft0 t
      _ ≤ K * (1 + |t|) ^ (l + 2 * m) := by gcongr; exact le_max_right _ _
      _ = K * (1 + |t|) ^ A := by rw [hpowA]
  obtain ⟨CΛ, hCΛ⟩ := (pairL_norm_Λ_le (gridWeight χ) σ l hl a0 b0).1
  obtain ⟨M, hM0, hM⟩ := norm_inv_Gamma_le a0 b0
  set d : ℝ := b0 - a0 with hd
  have hd0 : 0 < d := by rw [hd]; linarith
  set c : ℝ := Real.pi / (2 * d) with hc
  have hc0 : 0 ≤ c := by positivity
  have hcl : c < Real.pi / d := by
    rw [hc]; exact div_lt_div_of_pos_left Real.pi_pos hd0 (by linarith)
  set L : ℝ := max CΛ 0 * M with hL
  have hL0 : 0 ≤ L := mul_nonneg (le_max_right _ _) hM0
  have hgrowth : ∀ z : ℂ, a0 < z.re → z.re < b0 → 1 ≤ |z.im| →
      ‖F z‖ ≤ Real.exp ((L + 2 * d) * Real.exp (c * |z.im|)) := by
    intro z hza hzb hz
    have hF1 : ‖F z‖ ≤ L * Real.exp (Real.pi * |z.im|) := by
      simp only [hFdef, norm_mul]
      have h1 : ‖P.Λ z‖ ≤ max CΛ 0 := (hCΛ z hza.le hzb.le).trans (le_max_left _ _)
      have h2 := hM z hza.le hzb.le hz
      calc ‖P.Λ z‖ * ‖(Complex.Gamma z)⁻¹‖ ≤ max CΛ 0 * (M * Real.exp (Real.pi * |z.im|)) := by
            gcongr
        _ = L * Real.exp (Real.pi * |z.im|) := by rw [hL]; ring
    have hE := Real.add_one_le_exp (c * |z.im|)
    have hE1 : 1 ≤ Real.exp (c * |z.im|) := Real.one_le_exp (by positivity)
    have hLe : L ≤ Real.exp L := by linarith [Real.add_one_le_exp L]
    have hπy : Real.pi * |z.im| = 2 * d * (c * |z.im|) := by
      rw [hc]; field_simp
    calc ‖F z‖ ≤ L * Real.exp (Real.pi * |z.im|) := hF1
      _ ≤ Real.exp L * Real.exp (Real.pi * |z.im|) := by gcongr
      _ = Real.exp (L + Real.pi * |z.im|) := (Real.exp_add _ _).symm
      _ ≤ Real.exp ((L + 2 * d) * Real.exp (c * |z.im|)) := by
          apply Real.exp_le_exp.mpr
          rw [hπy]
          nlinarith
  refine ⟨Real.pi ^ b0 * (K * Real.exp (a0 ^ 2 + b0 ^ 2 + A ^ 2 / 4)) / 6, A, hA, fun w hwα hwβ => ?_⟩
  set s : ℂ := w + l / 2 with hsdef
  have hsre : s.re = w.re + l / 2 := by simp [hsdef]
  have hsim : s.im = w.im := by simp [hsdef]
  have hs_eq : (s.re : ℂ) + s.im * I = s := Complex.re_add_im s
  have hPL := strip_poly_of_lines hFd hA hK hc0 hcl hgrowth hleft hright (σ := s.re) (t₀ := s.im)
    (by rw [hsre]; linarith) (by rw [hsre]; linarith)
  rw [hs_eq, hsim] at hPL
  rw [contL_eq_F, ← hsdef, norm_div, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos Real.pi_pos]
  have h6 : ‖(6 : ℂ)‖ = 6 := by norm_num
  rw [h6]
  have hπb : Real.pi ^ s.re ≤ Real.pi ^ b0 :=
    Real.rpow_le_rpow_of_exponent_le (by linarith [Real.pi_gt_three]) (by rw [hsre]; linarith)
  have hFs : ‖P.Λ s * (Complex.Gamma s)⁻¹‖ ≤
      K * Real.exp (a0 ^ 2 + b0 ^ 2 + A ^ 2 / 4) * (1 + |w.im|) ^ A := hPL
  have hF0 := norm_nonneg (P.Λ s * (Complex.Gamma s)⁻¹)
  calc Real.pi ^ s.re * ‖P.Λ s * (Complex.Gamma s)⁻¹‖ / 6
      ≤ Real.pi ^ b0 * (K * Real.exp (a0 ^ 2 + b0 ^ 2 + A ^ 2 / 4) * (1 + |w.im|) ^ A) / 6 := by
        gcongr
    _ = _ := by ring

end

end HeckeInfType
