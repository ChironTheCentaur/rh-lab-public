/-
**Newman's bound `Λ > −∞`** (Newman 1976): some `H_t` has a non-real zero, so the de Bruijn–Newman
constant is a real number, and (with de Bruijn's `Λ ≤ 1/2`, Pólya's up-set and closedness)
`H_t` has only real zeros **iff** `t ≥ Λ`.

Route (not Newman's classification theorem; specific to Riemann's `Φ`):

1. `f(X) = ∑ (2n⁴X² − 3n²X)e^{−n²X}` has a zero `X₀` with `Re X₀ > 0`, `Im X₀ > 4`
   (`exists_zero_fX`, interval-certified). So `Φ(w) = e^w f(πe^{4w})` has the zero
   `w₀ = log(X₀/π)/4` in the strip `|Im w| < π/8`, with `Re w₀ > 0` (`|X₀| > π`): a zero **off the
   imaginary axis**.
2. `F ε → √π Φ` locally uniformly on the strip (`tendstoLocallyUniformlyOn_F`), so by Hurwitz
   (`Hurwitz.eventually_exists_zero`) some `F ε` has a zero `w` with `Re w > 0`.
3. `H_{−1/ε²}(z) = (ε/2) e^{−ε²z²/4} F ε (iε²z/2)` (`H_eq_F`), so `z = −2iw/ε²` is a zero of
   `H_{−1/ε²}` with `Im z = −2 Re w / ε² ≠ 0`.
-/
import DbnConverse.NewmanSmooth
import DbnConverse.NewmanCert
import DbnConverse.Bound

open Complex Set Metric Filter Topology
open scoped Real

noncomputable section

namespace DbnConverse.Newman

open DeBruijnNewman

/-- **`Φ` has a zero off the imaginary axis in its strip of holomorphy.** -/
theorem exists_zero_Φc : ∃ w₀ : ℂ, Φc w₀ = 0 ∧ 0 < w₀.re ∧ |w₀.im| < π / 8 := by
  obtain ⟨X₀, hf, hre, him⟩ := exists_zero_fX
  have hπ : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hY : X₀ / π ≠ 0 := div_ne_zero (fun h => by simp [h] at hre) hπ
  refine ⟨Complex.log (X₀ / π) / 4, ?_, ?_, ?_⟩
  · unfold Φc
    rw [show 4 * (Complex.log (X₀ / π) / 4) = Complex.log (X₀ / π) by ring, Complex.exp_log hY,
      mul_div_cancel₀ _ hπ, hf, mul_zero]
  · have hre' : (Complex.log (X₀ / π) / 4).re = Real.log ‖X₀ / π‖ / 4 := by
      rw [Complex.div_ofNat_re, Complex.log_re]
    rw [hre']
    apply div_pos _ (by norm_num)
    apply Real.log_pos
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos,
      one_lt_div Real.pi_pos]
    have h1 := Complex.abs_im_le_norm X₀
    have h2 := Real.pi_lt_four
    rw [abs_of_pos (by linarith)] at h1
    linarith
  · have him' : (Complex.log (X₀ / π) / 4).im = Complex.arg (X₀ / π) / 4 := by
      rw [Complex.div_ofNat_im, Complex.log_im]
    rw [him', abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    have hpos : 0 < (X₀ / π).re := by
      rw [Complex.div_ofReal_re]; exact div_pos hre Real.pi_pos
    have := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hpos)
    linarith

/-- **Newman (1976): some `H_t` has a non-real zero.** -/
theorem exists_not_mem_deBruijnNewmanSet : ∃ t : ℝ, t ∉ deBruijnNewmanSet := by
  obtain ⟨w₀, hΦ, hre, him⟩ := exists_zero_Φc
  set c' := (|w₀.im| + π / 8) / 2
  have hc' : c' < π / 8 := by simp only [c']; linarith
  have hc'0 : 0 < c' := by simp only [c']; have := abs_nonneg w₀.im; positivity
  have hw₀ : w₀ ∈ S c' := by rw [mem_S]; simp only [c']; linarith
  have h0 : (0 : ℂ) ∈ S c' := by rw [mem_S]; simpa using hc'0
  have hsq : (Real.sqrt π : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hev := Hurwitz.eventually_exists_zero (l := 𝓝[>] (0 : ℝ)) (isOpen_S c')
    (convex_S c').isPreconnected (Eventually.of_forall fun ε => differentiableOn_F hc' ε)
    (tendstoLocallyUniformlyOn_F hc')
    (fun h => mul_ne_zero hsq Φc_zero_ne (h 0 h0)) hw₀ (by simp [hΦ])
    (half_pos hre)
  obtain ⟨ε, ⟨w, ⟨hwS, hwb⟩, hFw⟩, hε⟩ := (hev.and self_mem_nhdsWithin).exists
  have hε : 0 < ε := hε
  have hwre : 0 < w.re := by
    rw [mem_ball, dist_eq_norm] at hwb
    have := Complex.abs_re_le_norm (w - w₀)
    simp only [Complex.sub_re] at this
    linarith [neg_abs_le (w.re - w₀.re)]
  have hε' : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hε.ne'
  set z : ℂ := -2 * I * w / (ε : ℂ) ^ 2
  have hz : I * (ε ^ 2 : ℂ) / 2 * z = w := by
    simp only [z]; field_simp; ring_nf; rw [Complex.I_sq]; ring
  have hzD : z ∈ D ε c' := by
    show I * (ε ^ 2 : ℂ) / 2 * z ∈ S c'
    rw [hz]; exact hwS
  have hH := H_eq_F hε hc' hc'0 hzD
  rw [hz, hFw, mul_zero] at hH
  refine ⟨-1 / ε ^ 2, fun hmem => ?_⟩
  have himz := hmem z hH
  have : z.im = -2 * w.re / ε ^ 2 := by
    have e : z = ((-2 / ε ^ 2 : ℝ) : ℂ) * (I * w) := by simp only [z]; push_cast; ring
    rw [e, Complex.im_ofReal_mul, Complex.I_mul_im]; ring
  rw [this] at himz
  have : -2 * w.re / ε ^ 2 < 0 := by
    apply div_neg_of_neg_of_pos (by linarith) (by positivity)
  linarith

/-- Every member of the set exceeds `t₀` when `t₀` is not in it (Pólya's up-set). -/
lemma lt_of_mem_of_not_mem {t₀ t : ℝ} (h₀ : t₀ ∉ deBruijnNewmanSet) (ht : t ∈ deBruijnNewmanSet) :
    t₀ < t := by
  by_contra h
  exact h₀ (LaguerrePolya.mem_deBruijnNewmanSet_of_le ht (not_lt.mp h))

/-- **`Λ > −∞`** (as an extended real). -/
theorem deBruijnNewmanConstant_ne_bot : deBruijnNewmanConstant ≠ ⊥ := by
  obtain ⟨t₀, h₀⟩ := exists_not_mem_deBruijnNewmanSet
  have : ((t₀ : ℝ) : EReal) ≤ deBruijnNewmanConstant := by
    apply le_sInf
    rintro b ⟨t, ht, rfl⟩
    exact EReal.coe_le_coe_iff.mpr (lt_of_mem_of_not_mem h₀ ht).le
  intro h
  rw [h] at this
  exact EReal.coe_ne_bot _ (le_bot_iff.mp this)

/-- **The de Bruijn–Newman theorem in full** (de Bruijn 1950, Newman 1976): there is a real
`Λ ≤ 1/2` with `Λ = deBruijnNewmanConstant` such that `H_t` has only real zeros **iff** `t ≥ Λ`. -/
theorem exists_deBruijnNewmanConstant_real :
    ∃ Λ : ℝ, deBruijnNewmanConstant = Λ ∧ Λ ≤ 1 / 2 ∧
      ∀ t : ℝ, t ∈ deBruijnNewmanSet ↔ Λ ≤ t := by
  obtain ⟨t₀, h₀⟩ := exists_not_mem_deBruijnNewmanSet
  have hne : deBruijnNewmanSet.Nonempty := ⟨1 / 2, half_mem_deBruijnNewmanSet⟩
  have hbdd : BddBelow deBruijnNewmanSet := ⟨t₀, fun t ht => (lt_of_mem_of_not_mem h₀ ht).le⟩
  set L := sInf deBruijnNewmanSet
  have hL : L ∈ deBruijnNewmanSet := csInf_mem_deBruijnNewmanSet hne hbdd
  refine ⟨L, ?_, csInf_le hbdd half_mem_deBruijnNewmanSet, fun t => ⟨fun ht => csInf_le hbdd ht,
    fun ht => LaguerrePolya.mem_deBruijnNewmanSet_of_le hL ht⟩⟩
  apply le_antisymm
  · exact sInf_le ⟨L, hL, rfl⟩
  · apply le_sInf
    rintro b ⟨t, ht, rfl⟩
    exact EReal.coe_le_coe_iff.mpr (csInf_le hbdd ht)

end DbnConverse.Newman
