import LeanClassics.DHEMZetaTail
import Mathlib.NumberTheory.Harmonic.ZetaAsymp

/-!
# Partial sums of `n^{-s}` against `ζ(s)` in the strip, second order (rung BG0)

For `Re s > 0`, `s ≠ 1` and real `z ≥ 1`,

  `∑_{1 ≤ n ≤ z} n^{-s} = ζ(s) + z^{1-s}/(1-s) − ψ(z) z^{-s} + R`,   `ψ(z) = {z} − 1/2`,
  `‖R‖ ≤ (7‖s‖/12 + ‖s(s+1)‖/(12(Re s + 1))) z^{-Re s - 1}`,

with `ζ` Mathlib's `riemannZeta` (analytic continuation). For real `σ` the bound is `(2σ/3) z^{-σ-1}`
and `ζ(σ)` is real. At `σ = 2/3` this identifies Bateman–Grosswald's second constant: `ζ(2/3)` is the
constant term of `∑_{a ≤ z} a^{-2/3} − 3 z^{1/3}` (`sum_two_thirds`); at `σ = 3/2` it gives
`∑_{b ≤ z} b^{-3/2} = ζ(3/2) − 2 z^{-1/2} − ψ(z) z^{-3/2} + O(z^{-5/2})` (`sum_three_halves`).

Proof. With `M = ⌊z⌋ + 1`: Euler–Maclaurin on `[1, M]` (`em_cpow_partial`), `ζ(s) = 1/(s−1) + 1/2 +
∫_1^∞ saw₁ (−s x^{−s−1})` (`em_zeta_strip`, continuation by the identity theorem), and one more
integration by parts on `[M, ∞)` (`em_tail2_step`) give the identity at the integer `M` with remainder
`O(M^{−σ−1})`. The function `G(t) = t^{1−s}/(1−s) − (t − M + 1/2) t^{−s}` has `G'(t) = s (t − M + 1/2)
t^{−s−1}`, so moving from `M` down to `z ∈ [M − 1, M)` costs at most `(‖s‖/2) z^{−σ−1}` (mean value
theorem). The second order (the `ψ(z) z^{-s}` term) is what Bateman–Grosswald needs: a first-order
`O(z^{-σ})` would leave an `O(y^{1/5})` error in each hyperbola count.
-/

open Complex MeasureTheory Set Filter
open LeanClassics.DavenportHeilbronn.EM

noncomputable section

namespace PowerfulFC.ZetaPartial

/-- `ζ(σ)` is real for real `σ`. -/
theorem riemannZeta_ofReal_im (σ : ℝ) : (riemannZeta σ).im = 0 := by
  have h := riemannZeta_conj (σ : ℂ)
  rw [Complex.conj_ofReal] at h
  exact Complex.conj_eq_iff_im.mp h.symm

theorem riemannZeta_ofReal_eq (σ : ℝ) : riemannZeta σ = ((riemannZeta σ).re : ℂ) := by
  apply Complex.ext <;> simp [riemannZeta_ofReal_im]

/-- The identity at an integer `M ≥ 1`: `∑_{n < M} n^{-s} = ζ(s) + M^{1−s}/(1−s) − M^{−s}/2 − T(M)`,
`T(M) = ∫_M^∞ saw₁ · (−s x^{−s−1})`. -/
theorem partial_eq_integer {s : ℂ} (hs : 0 < s.re) (hs1 : s ≠ 1) {M : ℕ} (hM : 1 ≤ M) :
    (∑ n ∈ Finset.Ico 1 M, (n : ℂ) ^ (-s))
      = riemannZeta s + ((M : ℝ) : ℂ) ^ (1 - s) / (1 - s) - ((M : ℝ) : ℂ) ^ (-s) / 2
        - ∫ x in Ioi (M : ℝ), (sawBernoulli 1 x : ℂ) * (-s * (x : ℂ) ^ (-s - 1)) := by
  have hs0 : s ≠ 0 := by rintro rfl; simp at hs
  have hP := em_cpow_partial hs0 hM
  have hZ := em_zeta_strip hs hs1
  have h1M : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have hI1_Ioi : IntegrableOn (fun x : ℝ => (sawBernoulli 1 x : ℂ) * (-s * (x : ℂ) ^ (-s - 1))) (Ioi 1) :=
    em_cpow_remainder_integrableOn_strip hs
  have hsplit : (∫ x in Ioi (1 : ℝ), (sawBernoulli 1 x : ℂ) * (-s * (x : ℂ) ^ (-s - 1)))
      = (∫ x in (1 : ℝ)..(M : ℝ), (sawBernoulli 1 x : ℂ) * (-s * (x : ℂ) ^ (-s - 1)))
        + ∫ x in Ioi (M : ℝ), (sawBernoulli 1 x : ℂ) * (-s * (x : ℂ) ^ (-s - 1)) := by
    have hIcc : IntegrableOn (fun x : ℝ => (sawBernoulli 1 x : ℂ) * (-s * (x : ℂ) ^ (-s - 1)))
        (Ioc 1 M) := hI1_Ioi.mono_set Ioc_subset_Ioi_self
    have hIoiM : IntegrableOn (fun x : ℝ => (sawBernoulli 1 x : ℂ) * (-s * (x : ℂ) ^ (-s - 1)))
        (Ioi M) := hI1_Ioi.mono_set (Ioi_subset_Ioi h1M)
    rw [← Set.Ioc_union_Ioi_eq_Ioi h1M,
      setIntegral_union (Set.Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi hIcc hIoiM,
      intervalIntegral.integral_of_le h1M]
  have hpow : (∫ x in (1 : ℝ)..(M : ℝ), (x : ℂ) ^ (-s))
      = (((M : ℝ) : ℂ) ^ (1 - s) - 1) / (1 - s) := by
    have hr : (-s) ≠ -1 := by intro h; exact hs1 (by linear_combination -h)
    have h0 : (0 : ℝ) ∉ Set.uIcc (1 : ℝ) (M : ℝ) := by
      rw [uIcc_of_le h1M]; intro h; linarith [h.1]
    rw [integral_cpow (Or.inr ⟨hr, h0⟩)]
    have e : -s + 1 = 1 - s := by ring
    rw [e]; simp
  have hsm1 : (1 : ℂ) - s ≠ 0 := sub_ne_zero.mpr (Ne.symm hs1)
  have hsm1' : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
  rw [hP, hpow, hZ, hsplit]
  simp only [Complex.ofReal_one, Complex.one_cpow]
  field_simp
  ring

/-- `‖T(M)‖ ≤ (‖s‖/12 + ‖s(s+1)‖/(12(σ+1))) M^{−σ−1}` (one more integration by parts). -/
theorem norm_tail_le {s : ℂ} (hs : 0 < s.re) {M : ℕ} (hM : 1 ≤ M) :
    ‖∫ x in Ioi (M : ℝ), (sawBernoulli 1 x : ℂ) * (-s * (x : ℂ) ^ (-s - 1))‖
      ≤ (‖s‖ / 12 + ‖s * (s + 1)‖ / (12 * (s.re + 1))) * (M : ℝ) ^ (-s.re - 1) := by
  have hs1 : s ≠ -1 := by rintro rfl; norm_num at hs
  have hMpos : (0 : ℝ) < M := by exact_mod_cast hM
  rw [em_tail2_step hM hs hs1]
  have hB := em_tail_integral_bound (k := 2) (s := s) (c := s * (s + 1)) (B := 1 / 6) hM
    (by push_cast; linarith) (by norm_num) abs_sawBernoulli_two_le
  have e2 : ((2 : ℕ) : ℂ) = 2 := by norm_num
  simp only [e2, Nat.cast_ofNat] at hB
  have hpowM : ‖((M : ℝ) : ℂ) ^ (-s - 1)‖ = (M : ℝ) ^ (-s.re - 1) := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hMpos]; simp
  have hexp : -(s.re + 2 - 1) = -s.re - 1 := by ring
  rw [hexp] at hB
  have hb2 : (bernoulli 2 : ℂ) = 6⁻¹ := by norm_num
  calc ‖(bernoulli 2 : ℂ) * (s * ((M : ℝ) : ℂ) ^ (-s - 1)) / 2
          - (∫ x in Ioi (M : ℝ), (sawBernoulli 2 x : ℂ) * (s * (s + 1) * (x : ℂ) ^ (-s - 2))) / 2‖
        ≤ ‖(bernoulli 2 : ℂ) * (s * ((M : ℝ) : ℂ) ^ (-s - 1)) / 2‖
          + ‖(∫ x in Ioi (M : ℝ), (sawBernoulli 2 x : ℂ) * (s * (s + 1) * (x : ℂ) ^ (-s - 2))) / 2‖ :=
          norm_sub_le _ _
    _ ≤ ‖s‖ / 12 * (M : ℝ) ^ (-s.re - 1)
          + (1 / 6 * ‖s * (s + 1)‖ * (M : ℝ) ^ (-s.re - 1) / (s.re + 2 - 1)) / 2 := by
          gcongr
          · rw [hb2, norm_div, norm_mul, norm_mul, hpowM]; simp; ring_nf; rfl
          · rw [norm_div]; simp only [Complex.norm_ofNat]; gcongr
    _ = (‖s‖ / 12 + ‖s * (s + 1)‖ / (12 * (s.re + 1))) * (M : ℝ) ^ (-s.re - 1) := by
          have : s.re + 1 ≠ 0 := by linarith
          rw [show s.re + 2 - 1 = s.re + 1 by ring]
          generalize ‖s * (s + 1)‖ = C
          generalize (M : ℝ) ^ (-s.re - 1) = P
          field_simp
          ring

/-- The interpolation function `G(t) = t^{1−s}/(1−s) − (t − M + 1/2) t^{−s}`. -/
def G (s : ℂ) (M : ℝ) (t : ℝ) : ℂ :=
  (t : ℂ) ^ (1 - s) / (1 - s) - ((t : ℂ) - M + 1 / 2) * (t : ℂ) ^ (-s)

theorem hasDerivAt_G {s : ℂ} (hs1 : s ≠ 1) (M : ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (G s M) (s * ((t : ℂ) - M + 1 / 2) * (t : ℂ) ^ (-s - 1)) t := by
  have hsm1 : (1 : ℂ) - s ≠ 0 := sub_ne_zero.mpr (Ne.symm hs1)
  have ht0 : t ≠ 0 := ht.ne'
  have h1 := hasDerivAt_ofReal_cpow_const (x := t) ht0 (r := 1 - s) hsm1
  have h2 : HasDerivAt (fun x : ℝ => (x : ℂ) ^ (-s)) (-s * (t : ℂ) ^ (-s - 1)) t := by
    by_cases hs0 : s = 0
    · subst hs0; simpa using hasDerivAt_const t (1 : ℂ)
    · exact hasDerivAt_cpow_neg hs0 ht
  have h3 : HasDerivAt (fun x : ℝ => (x : ℂ) - M + 1 / 2) 1 t := by
    simpa using ((Complex.ofRealCLM.hasDerivAt (x := t)).sub_const (M : ℂ)).add_const (1 / 2 : ℂ)
  have h : HasDerivAt (G s M) _ t := (h1.div_const (1 - s)).sub (h3.mul h2)
  convert h using 1
  have e : (1 - s - 1) = -s := by ring
  rw [e]
  field_simp
  ring

/-- Moving from the integer `M` down to `z ∈ [M − 1, M]`. -/
theorem norm_G_sub_le {s : ℂ} (hs : 0 < s.re) (hs1 : s ≠ 1) {M z : ℝ} (hz0 : 0 < z)
    (hzM : z ≤ M) (hMz : M - 1 ≤ z) :
    ‖G s M M - G s M z‖ ≤ ‖s‖ / 2 * z ^ (-s.re - 1) := by
  have hderiv : ∀ x ∈ Icc z M, HasDerivWithinAt (G s M)
      (s * ((x : ℂ) - M + 1 / 2) * (x : ℂ) ^ (-s - 1)) (Icc z M) x :=
    fun x hx => (hasDerivAt_G hs1 M (lt_of_lt_of_le hz0 hx.1)).hasDerivWithinAt
  have hbound : ∀ x ∈ Ico z M, ‖s * ((x : ℂ) - M + 1 / 2) * (x : ℂ) ^ (-s - 1)‖
      ≤ ‖s‖ / 2 * z ^ (-s.re - 1) := by
    intro x hx
    have hx0 : 0 < x := lt_of_lt_of_le hz0 hx.1
    rw [norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx0]
    have hre : (-s - 1).re = -s.re - 1 := by simp
    rw [hre]
    have hmid : ‖(x : ℂ) - M + 1 / 2‖ ≤ 1 / 2 := by
      have : (x : ℂ) - M + 1 / 2 = ((x - M + 1 / 2 : ℝ) : ℂ) := by push_cast; ring
      rw [this, Complex.norm_real, Real.norm_eq_abs, abs_le]
      constructor <;> linarith [hx.1, hx.2]
    have hpow : x ^ (-s.re - 1) ≤ z ^ (-s.re - 1) :=
      Real.rpow_le_rpow_of_nonpos hz0 hx.1 (by linarith)
    calc ‖s‖ * ‖(x : ℂ) - M + 1 / 2‖ * x ^ (-s.re - 1)
        ≤ ‖s‖ * (1 / 2) * z ^ (-s.re - 1) := by gcongr
      _ = ‖s‖ / 2 * z ^ (-s.re - 1) := by ring
  have h := norm_image_sub_le_of_norm_deriv_le_segment' hderiv hbound M ⟨hzM, le_rfl⟩
  calc ‖G s M M - G s M z‖ ≤ ‖s‖ / 2 * z ^ (-s.re - 1) * (M - z) := h
    _ ≤ ‖s‖ / 2 * z ^ (-s.re - 1) * 1 := by
        gcongr
        linarith
    _ = ‖s‖ / 2 * z ^ (-s.re - 1) := mul_one _

/-- **BG0, complex form.** For `Re s > 0`, `s ≠ 1`, real `z ≥ 1`:
`‖∑_{1 ≤ n ≤ z} n^{-s} − (ζ(s) + z^{1−s}/(1−s) − ({z} − 1/2) z^{−s})‖
  ≤ (7‖s‖/12 + ‖s(s+1)‖/(12(Re s + 1))) z^{−Re s − 1}`. -/
theorem norm_sum_sub_le {s : ℂ} (hs : 0 < s.re) (hs1 : s ≠ 1) {z : ℝ} (hz : 1 ≤ z) :
    ‖(∑ n ∈ Finset.Icc 1 ⌊z⌋₊, (n : ℂ) ^ (-s))
        - (riemannZeta s + (z : ℂ) ^ (1 - s) / (1 - s) - ((Int.fract z : ℝ) - 1 / 2 : ℂ) * (z : ℂ) ^ (-s))‖
      ≤ (7 * ‖s‖ / 12 + ‖s * (s + 1)‖ / (12 * (s.re + 1))) * z ^ (-s.re - 1) := by
  set N := ⌊z⌋₊ with hN
  have hz0 : 0 < z := by linarith
  have hN1 : 1 ≤ N := Nat.le_floor (by simpa using hz)
  have hNz : (N : ℝ) ≤ z := Nat.floor_le hz0.le
  have hzN : z < (N : ℝ) + 1 := Nat.lt_floor_add_one z
  have hM : 1 ≤ N + 1 := by omega
  have hId := partial_eq_integer hs hs1 hM
  have hIco : Finset.Ico 1 (N + 1) = Finset.Icc 1 N := rfl
  rw [hIco] at hId
  have hfract : Int.fract z = z - N := by
    rw [Int.fract, show (⌊z⌋ : ℝ) = (N : ℝ) by rw [hN, ← Int.natCast_floor_eq_floor hz0.le]; rfl]
  have hGM : G s ((N + 1 : ℕ) : ℝ) ((N + 1 : ℕ) : ℝ)
      = (((N + 1 : ℕ) : ℝ) : ℂ) ^ (1 - s) / (1 - s) - (((N + 1 : ℕ) : ℝ) : ℂ) ^ (-s) / 2 := by
    unfold G; ring
  have hGz : G s ((N + 1 : ℕ) : ℝ) z
      = (z : ℂ) ^ (1 - s) / (1 - s) - ((Int.fract z : ℝ) - 1 / 2 : ℂ) * (z : ℂ) ^ (-s) := by
    unfold G; rw [hfract]; push_cast; ring
  have hkey : (∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-s))
      - (riemannZeta s + (z : ℂ) ^ (1 - s) / (1 - s) - ((Int.fract z : ℝ) - 1 / 2 : ℂ) * (z : ℂ) ^ (-s))
      = (G s ((N + 1 : ℕ) : ℝ) ((N + 1 : ℕ) : ℝ) - G s ((N + 1 : ℕ) : ℝ) z)
        - ∫ x in Ioi ((N + 1 : ℕ) : ℝ), (sawBernoulli 1 x : ℂ) * (-s * (x : ℂ) ^ (-s - 1)) := by
    rw [hId, hGM, hGz]; ring
  rw [hkey]
  have hMz : ((N + 1 : ℕ) : ℝ) - 1 ≤ z := by push_cast; linarith
  have hzM : z ≤ ((N + 1 : ℕ) : ℝ) := by push_cast; linarith
  have h1 := norm_G_sub_le hs hs1 hz0 hzM hMz
  have h2 := norm_tail_le hs hM
  have hpow : ((N + 1 : ℕ) : ℝ) ^ (-s.re - 1) ≤ z ^ (-s.re - 1) :=
    Real.rpow_le_rpow_of_nonpos hz0 hzM (by linarith)
  have hc : 0 ≤ ‖s‖ / 12 + ‖s * (s + 1)‖ / (12 * (s.re + 1)) := by
    have : 0 < s.re + 1 := by linarith
    positivity
  calc _ ≤ ‖G s ((N + 1 : ℕ) : ℝ) ((N + 1 : ℕ) : ℝ) - G s ((N + 1 : ℕ) : ℝ) z‖
          + ‖∫ x in Ioi ((N + 1 : ℕ) : ℝ), (sawBernoulli 1 x : ℂ) * (-s * (x : ℂ) ^ (-s - 1))‖ :=
        norm_sub_le _ _
    _ ≤ ‖s‖ / 2 * z ^ (-s.re - 1)
          + (‖s‖ / 12 + ‖s * (s + 1)‖ / (12 * (s.re + 1))) * z ^ (-s.re - 1) := by
        gcongr
        exact h2.trans (mul_le_mul_of_nonneg_left hpow hc)
    _ = (7 * ‖s‖ / 12 + ‖s * (s + 1)‖ / (12 * (s.re + 1))) * z ^ (-s.re - 1) := by ring

/-- **BG0, real form.** For real `σ > 0`, `σ ≠ 1`, real `z ≥ 1`:
`|∑_{1 ≤ n ≤ z} n^{-σ} − (ζ(σ) + z^{1−σ}/(1−σ) − ({z} − 1/2) z^{−σ})| ≤ (2σ/3) z^{−σ−1}`. -/
theorem abs_sum_sub_le {σ : ℝ} (hσ : 0 < σ) (hσ1 : σ ≠ 1) {z : ℝ} (hz : 1 ≤ z) :
    |(∑ n ∈ Finset.Icc 1 ⌊z⌋₊, (n : ℝ) ^ (-σ))
        - ((riemannZeta σ).re + z ^ (1 - σ) / (1 - σ) - (Int.fract z - 1 / 2) * z ^ (-σ))|
      ≤ 2 * σ / 3 * z ^ (-σ - 1) := by
  have hz0 : 0 < z := by linarith
  have hs : 0 < (σ : ℂ).re := by simpa using hσ
  have hs1 : (σ : ℂ) ≠ 1 := by exact_mod_cast hσ1
  have h := norm_sum_sub_le hs hs1 hz
  have hcast : (∑ n ∈ Finset.Icc 1 ⌊z⌋₊, (n : ℂ) ^ (-(σ : ℂ)))
      - (riemannZeta σ + (z : ℂ) ^ (1 - (σ : ℂ)) / (1 - σ)
          - ((Int.fract z : ℝ) - 1 / 2 : ℂ) * (z : ℂ) ^ (-(σ : ℂ)))
      = (((∑ n ∈ Finset.Icc 1 ⌊z⌋₊, (n : ℝ) ^ (-σ))
        - ((riemannZeta σ).re + z ^ (1 - σ) / (1 - σ) - (Int.fract z - 1 / 2) * z ^ (-σ)) : ℝ) : ℂ) := by
    rw [riemannZeta_ofReal_eq σ]
    push_cast
    congr 1
    · refine Finset.sum_congr rfl fun n _ => ?_
      rw [Complex.ofReal_cpow (Nat.cast_nonneg n)]; push_cast; rfl
    · rw [Complex.ofReal_cpow hz0.le, Complex.ofReal_cpow hz0.le]; push_cast; rfl
  rw [hcast, Complex.norm_real, Real.norm_eq_abs] at h
  refine h.trans (le_of_eq ?_)
  have hn : ‖(σ : ℂ)‖ = σ := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hσ]
  have hn2 : ‖(σ : ℂ) * ((σ : ℂ) + 1)‖ = σ * (σ + 1) := by
    rw [show (σ : ℂ) * ((σ : ℂ) + 1) = ((σ * (σ + 1) : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
  rw [hn, hn2]
  simp only [Complex.ofReal_re]
  have : σ + 1 ≠ 0 := by linarith
  field_simp
  ring

/-- **ζ(2/3) identification** (Bateman–Grosswald's second constant): for real `z ≥ 1`,
`|∑_{1 ≤ a ≤ z} a^{-2/3} − (3 z^{1/3} + ζ(2/3) − ({z} − 1/2) z^{-2/3})| ≤ (4/9) z^{-5/3}`. -/
theorem sum_two_thirds {z : ℝ} (hz : 1 ≤ z) :
    |(∑ n ∈ Finset.Icc 1 ⌊z⌋₊, (n : ℝ) ^ (-(2 / 3 : ℝ)))
        - (3 * z ^ ((1 : ℝ) / 3) + (riemannZeta (2 / 3)).re - (Int.fract z - 1 / 2) * z ^ (-(2 / 3 : ℝ)))|
      ≤ 4 / 9 * z ^ (-(5 / 3 : ℝ)) := by
  have h := abs_sum_sub_le (σ := 2 / 3) (by norm_num) (by norm_num) hz
  rw [show ((2 / 3 : ℝ) : ℂ) = 2 / 3 by push_cast; ring] at h
  rw [show (1 : ℝ) - 2 / 3 = 1 / 3 by norm_num, show -(2 / 3 : ℝ) - 1 = -(5 / 3) by norm_num] at h
  convert h using 2
  · ring
  · norm_num

/-- `∑_{1 ≤ b ≤ z} b^{-3/2} = ζ(3/2) − 2 z^{-1/2} − ({z} − 1/2) z^{-3/2} + O(z^{-5/2})`, constant 1. -/
theorem sum_three_halves {z : ℝ} (hz : 1 ≤ z) :
    |(∑ n ∈ Finset.Icc 1 ⌊z⌋₊, (n : ℝ) ^ (-(3 / 2 : ℝ)))
        - ((riemannZeta (3 / 2)).re - 2 * z ^ (-(1 / 2 : ℝ)) - (Int.fract z - 1 / 2) * z ^ (-(3 / 2 : ℝ)))|
      ≤ z ^ (-(5 / 2 : ℝ)) := by
  have h := abs_sum_sub_le (σ := 3 / 2) (by norm_num) (by norm_num) hz
  rw [show ((3 / 2 : ℝ) : ℂ) = 3 / 2 by push_cast; ring] at h
  rw [show (1 : ℝ) - 3 / 2 = -(1 / 2) by norm_num, show -(3 / 2 : ℝ) - 1 = -(5 / 2) by norm_num] at h
  refine le_trans (le_of_eq ?_) (h.trans (le_of_eq ?_))
  · congr 2; ring
  · norm_num

/-- `ζ(2/3)` is real, and `−19/6 ≤ ζ(2/3) ≤ −11/6` (so `B = ζ(2/3)/ζ(2) < 0`): `sum_two_thirds` at `z = 1`. -/
theorem zeta_two_thirds_bounds :
    (riemannZeta (2 / 3)).im = 0 ∧ -19 / 6 ≤ (riemannZeta (2 / 3)).re ∧ (riemannZeta (2 / 3)).re ≤ -11 / 6 := by
  have him : (riemannZeta (2 / 3)).im = 0 := by
    have := riemannZeta_ofReal_im (2 / 3)
    push_cast at this; exact this
  have h := sum_two_thirds (z := 1) le_rfl
  simp at h
  rw [abs_le] at h
  refine ⟨him, by linarith [h.1, h.2], by linarith [h.1, h.2]⟩

end PowerfulFC.ZetaPartial
