/-
**`Re F > 0` on the vertical sides** (piece 2 of `problems/speiser/LM_PLAN.md`).

`F = ξ′/ξ + Γℝ′/Γℝ(1 − s) − 1/s − 1/(s − 1)` (`SpeiserLM.F_eq_logDeriv_xi`). Shifting `Γℝ′/Γℝ(u) = Γℝ′/Γℝ(u+2) − 1/u`
once, the rational terms collapse to `−1/s`, and zeta23's digamma bound gives
`Re F(s) ≥ Re ξ′/ξ(s) + 1` for `0 < Re s ≤ 2`, `|Im s| ≥ 2e¹⁰`, `ζ(s) ≠ 0` (`re_F_ge`).

* `1 ≤ Re s ≤ 2`: `Re ξ′/ξ > 0` (zeta23 `re_logDeriv_xi_pos`), so `Re F > 1` (`one_lt_re_F`).
* `Re s = 1/2 + ε`: zeta23's zero sum `Re ξ′/ξ(s) = Σ' m_ρ (σ − β)/|s − ρ|²`, paired with the reflection
  `ρ ↦ 1 − ρ̄`, has every pair term `≥ 0` except for zeros whose disc `|s − (1/2 + iγ)| < |β − 1/2|` contains `s`
  (`pair_nonneg`), and those are `≥ −32 ε m_ρ/(β − 1/2)²` once `2ε ≤ |β − 1/2|` (`pair_ge`). Only the finitely many
  off-line zeros with `T₁ − 1 < γ ≤ T₂ + 1` can be bad, so for `ε ≤ ε₀(T₁, T₂)` one gets `Re ξ′/ξ ≥ −1/2` on the
  segment (`re_logDeriv_xi_left_ge`) and `Re F ≥ 1/2` there.
-/
import SpeiserLM.Basic

open Complex Set Filter Topology
open scoped ComplexConjugate

noncomputable section

namespace SpeiserLM

open Zeta23 Zeta23.XiPrime Zeta23.XiPrime.Hardy Zeta23.XiPrime.ZeroCount

/-! ### The Γ-part -/

/-- `Re (Γℝ′/Γℝ(1 − s) − 1/s − 1/(s − 1)) ≥ ½ log(|t|/2) − 7/2` for `0 < Re s ≤ 2`, `|Im s| ≥ 2`. -/
theorem re_gammaPart_ge {s : ℂ} (h0 : 0 < s.re) (h2 : s.re ≤ 2) (him : 2 ≤ |s.im|) :
    (1 / 2) * Real.log (|s.im| / 2) - 7 / 2
      ≤ (logDeriv Gammaℝ (1 - s) - 1 / s - 1 / (s - 1)).re := by
  have hs : s.im ≠ 0 := by intro h; rw [h] at him; norm_num at him
  have hu : (1 - s).im ≠ 0 := im_one_sub_ne_zero hs
  have hshift := logDeriv_Gammaℝ_shift hu
  have e3 : (1 : ℂ) - s + 2 = 3 - s := by ring
  rw [e3] at hshift
  have hs1 : s - 1 ≠ 0 := sub_ne_zero.mpr (ne_one_of_im_ne_zero hs)
  have hs1' : (1 : ℂ) - s ≠ 0 := sub_ne_zero.mpr (ne_one_of_im_ne_zero hs).symm
  have hcollapse : logDeriv Gammaℝ (1 - s) - 1 / s - 1 / (s - 1) = logDeriv Gammaℝ (3 - s) - 1 / s := by
    rw [hshift]
    have : (1 : ℂ) / (1 - s) + 1 / (s - 1) = 0 := by
      rw [show (1 : ℂ) - s = -(s - 1) by ring, div_neg]; ring
    linear_combination -this
  rw [hcollapse, Complex.sub_re]
  have hA := re_logDeriv_Gammaℝ_ge (s := 3 - s) (by simp; linarith) (by simpa [abs_neg] using him)
  have him3 : |(3 - s).im| = |s.im| := by simp [abs_neg]
  rw [him3] at hA
  -- Re (1/s) = σ/|s|² ≤ 2/4
  have hinv : (1 / s).re ≤ 1 / 2 := by
    rw [one_div, Complex.inv_re]
    have hn : s.im ^ 2 ≤ Complex.normSq s := by
      rw [Complex.normSq_apply]; nlinarith [sq_nonneg s.re]
    have h4 : 4 ≤ s.im ^ 2 := by nlinarith [sq_abs s.im, abs_nonneg s.im]
    rw [div_le_iff₀ (by linarith)]
    linarith
  linarith

/-- **`Re F(s) ≥ Re ξ′/ξ(s) + 1`** for `0 < Re s ≤ 2`, `|Im s| ≥ 2e¹⁰`, `ζ(s) ≠ 0`. -/
theorem re_F_ge {s : ℂ} (h0 : 0 < s.re) (h2 : s.re ≤ 2) (him : 2 * Real.exp 10 ≤ |s.im|)
    (hζ : riemannZeta s ≠ 0) : (logDeriv xi s).re + 1 ≤ (F s).re := by
  have hexp : 1 ≤ Real.exp 10 := Real.one_le_exp (by norm_num)
  have him2 : 2 ≤ |s.im| := by linarith
  have hs : s.im ≠ 0 := by intro h; rw [h] at him2; norm_num at him2
  have hlog : 10 ≤ Real.log (|s.im| / 2) := by
    rw [Real.le_log_iff_exp_le (by positivity)]; linarith
  have hg := re_gammaPart_ge h0 h2 him2
  rw [F_eq_logDeriv_xi hs h0 hζ]
  have e : logDeriv xi s + logDeriv Gammaℝ (1 - s) - 1 / s - 1 / (s - 1)
      = logDeriv xi s + (logDeriv Gammaℝ (1 - s) - 1 / s - 1 / (s - 1)) := by ring
  rw [e, Complex.add_re]
  linarith

/-- the height threshold. -/
def t₀ : ℝ := 2 * Real.exp 10

theorem two_le_t₀ : 2 ≤ t₀ := by
  have : 1 ≤ Real.exp 10 := Real.one_le_exp (by norm_num); unfold t₀; linarith

/-- **`Re F > 1` on `1 ≤ Re s ≤ 2`**, `|Im s| ≥ t₀`. -/
theorem one_lt_re_F {s : ℂ} (h1 : 1 ≤ s.re) (h2 : s.re ≤ 2) (him : t₀ ≤ |s.im|) : 1 < (F s).re := by
  have hζ : riemannZeta s ≠ 0 := by
    rcases eq_or_lt_of_le h1 with h | h
    · exact riemannZeta_ne_zero_of_one_le_re h1
    · exact riemannZeta_ne_zero_of_one_lt_re h
  have := re_F_ge (by linarith) h2 him hζ
  have hpos := Zeta23.XiPrime.re_logDeriv_xi_pos h1
  linarith

/-! ### The pair lemma -/

/-- the pair term with the point outside the disc is `≥ 0`. -/
theorem pair_nonneg (x y h : ℝ) (hx : 0 < x) (hc : h ^ 2 ≤ x ^ 2 + y ^ 2)
    (hA : 0 < (x - h) ^ 2 + y ^ 2) (hB : 0 < (x + h) ^ 2 + y ^ 2) :
    0 ≤ (x - h) / ((x - h) ^ 2 + y ^ 2) + (x + h) / ((x + h) ^ 2 + y ^ 2) := by
  rw [div_add_div _ _ hA.ne' hB.ne']
  apply div_nonneg _ (by positivity)
  have : (x - h) * ((x + h) ^ 2 + y ^ 2) + ((x - h) ^ 2 + y ^ 2) * (x + h)
      = 2 * x * (x ^ 2 + y ^ 2 - h ^ 2) := by ring
  rw [this]
  have : 0 ≤ x ^ 2 + y ^ 2 - h ^ 2 := by linarith
  positivity

/-- the pair term is `≥ −32x/h²` once `2x ≤ |h|`. -/
theorem pair_ge (x y h : ℝ) (hx : 0 < x) (hxh : 2 * x ≤ |h|) :
    -(32 * x / h ^ 2) ≤ (x - h) / ((x - h) ^ 2 + y ^ 2) + (x + h) / ((x + h) ^ 2 + y ^ 2) := by
  have hh : 0 < |h| := by linarith
  have hh2 : 0 < h ^ 2 := by rw [← sq_abs]; positivity
  have hA4 : h ^ 2 / 4 ≤ (x - h) ^ 2 + y ^ 2 := by
    have : |h| / 2 ≤ |x - h| := by
      have := abs_sub_abs_le_abs_sub h x
      rw [abs_sub_comm h x, abs_of_pos hx] at this; linarith
    have : (|h| / 2) ^ 2 ≤ (x - h) ^ 2 := by
      rw [← sq_abs (x - h)]; exact pow_le_pow_left₀ (by positivity) this 2
    rw [div_pow, sq_abs] at this
    nlinarith [sq_nonneg y]
  have hB4 : h ^ 2 / 4 ≤ (x + h) ^ 2 + y ^ 2 := by
    have : |h| / 2 ≤ |x + h| := by
      have := abs_sub_abs_le_abs_sub h (-x)
      rw [sub_neg_eq_add, abs_neg, abs_of_pos hx, add_comm h x] at this; linarith
    have : (|h| / 2) ^ 2 ≤ (x + h) ^ 2 := by
      rw [← sq_abs (x + h)]; exact pow_le_pow_left₀ (by positivity) this 2
    rw [div_pow, sq_abs] at this
    nlinarith [sq_nonneg y]
  have hA : 0 < (x - h) ^ 2 + y ^ 2 := lt_of_lt_of_le (by positivity) hA4
  have hB : 0 < (x + h) ^ 2 + y ^ 2 := lt_of_lt_of_le (by positivity) hB4
  set A := (x - h) ^ 2 + y ^ 2
  set B := (x + h) ^ 2 + y ^ 2
  rw [div_add_div _ _ hA.ne' hB.ne']
  have hnum : (x - h) * B + A * (x + h) = 2 * x * (x ^ 2 + y ^ 2 - h ^ 2) := by
    simp only [A, B]; ring
  rw [hnum]
  have hAB : h ^ 2 / 4 * (h ^ 2 / 4) ≤ A * B := mul_le_mul hA4 hB4 (by positivity) hA.le
  have hAB0 : 0 < A * B := by positivity
  -- 2x(x²+y²−h²) ≥ −2x h²  and  AB ≥ h⁴/16
  have h1 : -(2 * x * h ^ 2) ≤ 2 * x * (x ^ 2 + y ^ 2 - h ^ 2) := by nlinarith [sq_nonneg x, sq_nonneg y]
  have h2 : -(32 * x / h ^ 2) ≤ -(2 * x * h ^ 2) / (A * B) := by
    rw [neg_div, neg_le_neg_iff, div_le_div_iff₀ hAB0 hh2]
    nlinarith
  exact h2.trans (div_le_div_of_nonneg_right h1 hAB0.le)

/-! ### The left side `Re s = 1/2 + ε` -/

/-- the off-line zeros with ordinate in `(T₁ − 1, T₂ + 1]`. -/
def badSet (T₁ T₂ : ℝ) : Set ℂ :=
  {ρ | IsNontrivialZero ρ ∧ (T₁ - 1 < ρ.im ∧ ρ.im ≤ T₂ + 1) ∧ ρ.re ≠ 1 / 2}

theorem badSet_finite (T₁ T₂ : ℝ) : (badSet T₁ T₂).Finite := by
  refine (zetaZeroConfig.finite_window (T₁ - 1) (T₂ + 1)).subset ?_
  rintro ρ ⟨hρ, hw, -⟩
  exact ⟨by rw [zetaZeroConfig_carrier]; exact hρ, hw⟩

/-- `badSet` as a finset of the zero subtype. -/
def badFin (T₁ T₂ : ℝ) : Finset zetaZeroConfig.carrier :=
  ((badSet_finite T₁ T₂).preimage Subtype.val_injective.injOn).toFinset

theorem mem_badFin {T₁ T₂ : ℝ} {b : zetaZeroConfig.carrier} : b ∈ badFin T₁ T₂ ↔ (b : ℂ) ∈ badSet T₁ T₂ := by
  simp only [badFin, Set.Finite.mem_toFinset, Set.mem_preimage]

/-- for `t ∈ [T₁, T₂]`, `ρ` a nontrivial zero outside `badSet`: the point `1/2 + ε + it` is outside its disc. -/
theorem not_bad_disc {T₁ T₂ t : ℝ} (ht1 : T₁ ≤ t) (ht2 : t ≤ T₂) {ρ : ℂ} (hρ : IsNontrivialZero ρ)
    (hb : ρ ∉ badSet T₁ T₂) (x : ℝ) :
    (ρ.re - 1 / 2) ^ 2 ≤ x ^ 2 + (t - ρ.im) ^ 2 ∧
      (ρ.re = 1 / 2 ∨ 1 ≤ (t - ρ.im) ^ 2) := by
  have hβ0 := hρ.2.1; have hβ1 := hρ.2.2
  by_cases hh : ρ.re = 1 / 2
  · refine ⟨by rw [hh]; simp; positivity, Or.inl hh⟩
  · have hw : ¬ (T₁ - 1 < ρ.im ∧ ρ.im ≤ T₂ + 1) := fun hw => hb ⟨hρ, hw, hh⟩
    have hy : 1 ≤ (t - ρ.im) ^ 2 := by
      rcases not_and_or.mp hw with h | h
      · push Not at h; nlinarith
      · push Not at h; nlinarith
    refine ⟨?_, Or.inr hy⟩
    have : (ρ.re - 1 / 2) ^ 2 ≤ 1 / 4 := by nlinarith
    nlinarith [sq_nonneg x]

/-- **`Re ξ′/ξ ≥ −1/2` on the segment `1/2 + ε + i[T₁, T₂]`** for all small `ε > 0`. -/
theorem re_logDeriv_xi_left_ge (T₁ T₂ : ℝ) : ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
    (∀ ρ ∈ badSet T₁ T₂, 2 * ε ≤ |ρ.re - 1 / 2|) ∧
    ∀ t : ℝ, T₁ ≤ t → t ≤ T₂ → xi ((1 / 2 + ε : ℝ) + t * I) ≠ 0 →
    -(1 / 2) ≤ (logDeriv xi ((1 / 2 + ε : ℝ) + t * I)).re := by
  classical
  set B := badFin T₁ T₂ with hB
  set hb : zetaZeroConfig.carrier → ℝ := fun b => (b : ℂ).re - 1 / 2 with hhb
  have hbpos : ∀ b ∈ B, 0 < |hb b| := by
    intro b hbB
    have := (mem_badFin.mp hbB).2.2
    exact abs_pos.mpr (sub_ne_zero.mpr this)
  set S : ℝ := ∑ b ∈ B, (zeroMult (b : ℂ) : ℝ) / hb b ^ 2 with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun b _ => by positivity
  set R : ℝ := ∑ b ∈ B, 1 / |hb b| with hR
  have hR0 : 0 ≤ R := Finset.sum_nonneg fun b _ => by positivity
  set δ : ℝ := 1 / (1 + R) with hδ
  have hδpos : 0 < δ := by positivity
  have hδle : ∀ b ∈ B, δ ≤ |hb b| := by
    intro b hbB
    have h1 : 1 / |hb b| ≤ R := Finset.single_le_sum (f := fun b => 1 / |hb b|)
      (fun b _ => by positivity) hbB
    have hp := hbpos b hbB
    rw [hδ, div_le_iff₀ (by positivity)]
    rw [div_le_iff₀ hp] at h1
    nlinarith
  refine ⟨min (δ / 2) (1 / (32 * S + 1)), lt_min (by positivity) (by positivity),
    fun ε hε hεle => ?_⟩
  have hεδ : 2 * ε ≤ δ := by have := min_le_left (δ / 2) (1 / (32 * S + 1)); linarith
  refine ⟨fun ρ hρ => ?_, fun t ht1 ht2 hxi => ?_⟩
  · have hρc : ρ ∈ zetaZeroConfig.carrier := by rw [zetaZeroConfig_carrier]; exact hρ.1
    exact hεδ.trans (hδle ⟨ρ, hρc⟩ (mem_badFin.mpr hρ))
  have hεS : ε ≤ 1 / (32 * S + 1) := hεle.trans (min_le_right _ _)
  set s : ℂ := ((1 / 2 + ε : ℝ) : ℂ) + t * I with hs
  have hsre : s.re = 1 / 2 + ε := by simp [hs]
  have hsim : s.im = t := by simp [hs]
  rw [ZeroFree.re_logDeriv_xi_eq_tsum hxi]
  set f : zetaZeroConfig.carrier → ℝ := fun ρ =>
    (zeroMult (ρ : ℂ) : ℝ) * ((s.re - (ρ : ℂ).re) / Complex.normSq (s - ρ)) with hf
  have hfs : Summable f := ZeroFree.summable_re_one_div hxi
  set g : zetaZeroConfig.carrier → ℝ := fun ρ => f (ZeroFree.reflectEquiv ρ) with hg
  have hgs : Summable g := (Equiv.summable_iff ZeroFree.reflectEquiv).mpr hfs
  have hfg : ∑' ρ, f ρ = ∑' ρ, g ρ := (Equiv.tsum_eq ZeroFree.reflectEquiv f).symm
  -- the paired term
  have hpair : ∀ ρ : zetaZeroConfig.carrier, f ρ + g ρ = (zeroMult (ρ : ℂ) : ℝ) *
      ((ε - hb ρ) / ((ε - hb ρ) ^ 2 + (t - (ρ : ℂ).im) ^ 2)
        + (ε + hb ρ) / ((ε + hb ρ) ^ 2 + (t - (ρ : ℂ).im) ^ 2)) := by
    intro ρ
    have hm : zeroMult (reflect (ρ : ℂ)) = zeroMult (ρ : ℂ) := zetaZeroConfig.mult_reflect ρ ρ.2
    simp only [hf, hg, ZeroFree.reflectEquiv, Equiv.coe_fn_mk, hm, hhb]
    rw [Complex.normSq_apply, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, hsre, hsim, reflect, Complex.one_re, Complex.one_im,
      Complex.conj_re, Complex.conj_im]
    ring_nf
  -- lower bound by the bad terms
  set q : zetaZeroConfig.carrier → ℝ := fun ρ =>
    if ρ ∈ B then -((zeroMult (ρ : ℂ) : ℝ) * (32 * ε / hb ρ ^ 2)) else 0 with hq
  have hqle : ∀ ρ, q ρ ≤ f ρ + g ρ := by
    intro ρ
    have hρ : IsNontrivialZero (ρ : ℂ) := ρ.2
    rw [hpair ρ]
    have hm0 : (0 : ℝ) ≤ zeroMult (ρ : ℂ) := Nat.cast_nonneg _
    by_cases hρB : ρ ∈ B
    · simp only [hq, if_pos hρB]
      rw [← mul_neg]
      exact mul_le_mul_of_nonneg_left (pair_ge ε _ _ hε (hεδ.trans (hδle ρ hρB))) hm0
    · simp only [hq, if_neg hρB]
      have hnb : (ρ : ℂ) ∉ badSet T₁ T₂ := fun h => hρB (mem_badFin.mpr h)
      obtain ⟨hdisc, hor⟩ := not_bad_disc ht1 ht2 hρ hnb ε
      apply mul_nonneg hm0
      have hA : 0 < (ε - hb ρ) ^ 2 + (t - (ρ : ℂ).im) ^ 2 := by
        rcases hor with h | h
        · simp only [hhb, h, sub_self, sub_zero]; positivity
        · nlinarith [sq_nonneg (ε - hb ρ)]
      have hB' : 0 < (ε + hb ρ) ^ 2 + (t - (ρ : ℂ).im) ^ 2 := by
        rcases hor with h | h
        · simp only [hhb, h, sub_self, add_zero]; positivity
        · nlinarith [sq_nonneg (ε + hb ρ)]
      exact pair_nonneg ε _ _ hε hdisc hA hB'
  have hqs : Summable q := summable_of_ne_finset_zero (s := B) (fun ρ hρ => by simp only [hq, if_neg hρ])
  have hqsum : ∑' ρ, q ρ = -(32 * ε * S) := by
    rw [tsum_eq_sum (s := B) (fun ρ hρ => by simp only [hq, if_neg hρ]), hS, Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun ρ hρ => ?_
    simp only [hq, if_pos hρ]
    ring
  have hle : ∑' ρ, q ρ ≤ ∑' ρ, (f ρ + g ρ) := Summable.tsum_le_tsum hqle hqs (hfs.add hgs)
  rw [hfs.tsum_add hgs, ← hfg, hqsum] at hle
  -- ε · 32 S ≤ 1
  have h32 : 32 * ε * S ≤ 1 := by
    rw [le_div_iff₀ (by positivity)] at hεS
    nlinarith
  show -(1 / 2) ≤ ∑' ρ, f ρ
  linarith

end SpeiserLM
