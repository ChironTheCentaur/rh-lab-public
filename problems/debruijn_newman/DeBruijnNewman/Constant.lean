/-
Riemann's ξ, the identity H_0(z) = ξ((1 + iz)/2)/8 on all of ℂ, and the de Bruijn–Newman constant.

* `xi s = s(s−1)/2 · Λ₀(s) + 1/2` is Riemann's ξ written with Mathlib's entire
  `completedRiemannZeta₀`; it equals s(s−1)/2 · Λ(s) off s = 0, 1.
* `H_zero_eq`: H_0(z) = ξ((1 + iz)/2)/8 for every z ∈ ℂ (identity theorem from Im z < −1).
* `riemannHypothesis_iff_xi_zeros`: RH ↔ every zero of ξ has real part 1/2 (Mathlib only).
* `riemannHypothesis_iff_H_zero_real_zeros`: RH ↔ every zero of H_0 is real.
* `deBruijnNewmanConstant`: Λ = inf {t ∈ ℝ | every zero of H_t is real}, taken in `EReal` so
  that no junk value is used; `deBruijnNewmanConstant_le_zero` : RH → Λ ≤ 0.
-/
import DeBruijnNewman.Entire

open Real Complex MeasureTheory Set Filter Topology

noncomputable section

namespace DeBruijnNewman

/-- Riemann's `ξ(s) = s(s−1)/2 · π^{−s/2} Γ(s/2) ζ(s)`, entire. -/
def xi (s : ℂ) : ℂ := s * (s - 1) / 2 * completedRiemannZeta₀ s + 1 / 2

lemma xi_eq_completed {s : ℂ} (hs0 : s ≠ 0) (hs1 : s ≠ 1) :
    s * (s - 1) / 2 * completedRiemannZeta s = xi s := by
  have h1 : (1 : ℂ) - s ≠ 0 := sub_ne_zero.mpr (Ne.symm hs1)
  have h2 : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
  rw [completedRiemannZeta_eq, xi]
  field_simp
  ring

lemma differentiable_xi : Differentiable ℂ xi := by
  unfold xi
  have := differentiable_completedZeta₀
  fun_prop

lemma xi_one_sub (s : ℂ) : xi (1 - s) = xi s := by
  unfold xi; rw [completedRiemannZeta₀_one_sub]; ring

lemma xi_one : xi 1 = 1 / 2 := by simp [xi]

/-- **`H_0(z) = ξ((1 + iz)/2)/8` for every `z ∈ ℂ`.** -/
theorem H_zero_eq (z : ℂ) : H 0 z = xi ((1 + I * z) / 2) / 8 := by
  have hf : AnalyticOnNhd ℂ (H 0) univ :=
    (differentiable_H 0).differentiableOn.analyticOnNhd isOpen_univ
  have hg : AnalyticOnNhd ℂ (fun z => xi ((1 + I * z) / 2) / 8) univ := by
    have : Differentiable ℂ (fun z => xi ((1 + I * z) / 2) / 8) := by
      have := differentiable_xi; fun_prop
    exact this.differentiableOn.analyticOnNhd isOpen_univ
  have hev : H 0 =ᶠ[𝓝 (-2 * I)] fun z => xi ((1 + I * z) / 2) / 8 := by
    have hopen : IsOpen {z : ℂ | z.im < -1} := isOpen_lt continuous_im continuous_const
    have hmem : (-2 * I) ∈ {z : ℂ | z.im < -1} := by simp
    filter_upwards [hopen.mem_nhds hmem] with w hw
    have hre : 1 < ((1 + I * w) / 2).re := by simp at hw ⊢; linarith
    have h0 : (1 + I * w) / 2 ≠ 0 := fun h => by rw [h] at hre; simp at hre; linarith
    have h1 : (1 + I * w) / 2 ≠ 1 := fun h => by rw [h] at hre; simp at hre
    rw [H_zero_eq_of_im_lt hw, ← xi_eq_completed h0 h1]
  exact hf.eqOn_of_preconnected_of_eventuallyEq hg isPreconnected_univ (mem_univ _) hev (mem_univ z)

/-- `ξ` has no zeros with `1 ≤ Re s`. -/
lemma xi_ne_zero_of_one_le_re {s : ℂ} (hs : 1 ≤ s.re) : xi s ≠ 0 := by
  rcases eq_or_ne s 1 with rfl | hs1
  · rw [xi_one]; norm_num
  have hs0 : s ≠ 0 := fun h => by rw [h] at hs; simp at hs; linarith
  rw [← xi_eq_completed hs0 hs1]
  have hG : Gammaℝ s ≠ 0 := Gammaℝ_ne_zero_of_re_pos (by linarith)
  have hζ := riemannZeta_ne_zero_of_one_le_re hs
  have hΛ : completedRiemannZeta s = Gammaℝ s * riemannZeta s := by
    rw [riemannZeta_def_of_ne_zero hs0]; field_simp
  rw [hΛ]
  have h2 : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
  exact mul_ne_zero (div_ne_zero (mul_ne_zero hs0 h2) two_ne_zero) (mul_ne_zero hG hζ)

/-- Every zero of `ξ` lies in the open strip `0 < Re s < 1`. -/
lemma re_mem_Ioo_of_xi_eq_zero {s : ℂ} (h : xi s = 0) : 0 < s.re ∧ s.re < 1 := by
  constructor
  · by_contra hle; push Not at hle
    have := xi_ne_zero_of_one_le_re (s := 1 - s) (by simp; linarith)
    rw [xi_one_sub] at this; exact this h
  · by_contra hle; push Not at hle
    exact xi_ne_zero_of_one_le_re hle h

/-- **RH ↔ every zero of ξ has real part 1/2** (Mathlib's `RiemannHypothesis`). -/
theorem riemannHypothesis_iff_xi_zeros :
    RiemannHypothesis ↔ ∀ s : ℂ, xi s = 0 → s.re = 1 / 2 := by
  constructor
  · intro hRH s hs
    obtain ⟨h0, h1⟩ := re_mem_Ioo_of_xi_eq_zero hs
    have hs0 : s ≠ 0 := fun h => by rw [h] at h0; simp at h0
    have hs1 : s ≠ 1 := fun h => by rw [h] at h1; simp at h1
    have hG : Gammaℝ s ≠ 0 := Gammaℝ_ne_zero_of_re_pos h0
    refine hRH s ?_ ?_ hs1
    · rw [riemannZeta_def_of_ne_zero hs0]
      have : completedRiemannZeta s = 0 := by
        rw [← xi_eq_completed hs0 hs1] at hs
        have h2 : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
        have : s * (s - 1) / 2 ≠ 0 := div_ne_zero (mul_ne_zero hs0 h2) two_ne_zero
        exact (mul_eq_zero.mp hs).resolve_left this
      rw [this, zero_div]
    · rintro ⟨n, rfl⟩
      simp at h0
      have := n.cast_nonneg (α := ℝ)
      linarith
  · intro hxi s hζ htriv hs1
    have hs0 : s ≠ 0 := fun h => by
      rw [h, riemannZeta_zero] at hζ; norm_num at hζ
    have hG : Gammaℝ s ≠ 0 := by
      intro hG
      obtain ⟨n, hn⟩ := Gammaℝ_eq_zero_iff.mp hG
      rcases n with _ | m
      · exact hs0 (by simpa using hn)
      · exact htriv ⟨m, by rw [hn]; push_cast; ring⟩
    apply hxi
    rw [← xi_eq_completed hs0 hs1]
    have : completedRiemannZeta s = Gammaℝ s * riemannZeta s := by
      rw [riemannZeta_def_of_ne_zero hs0]; field_simp
    rw [this, hζ, mul_zero, mul_zero]

/-- **RH ↔ every zero of `H_0` is real.** -/
theorem riemannHypothesis_iff_H_zero_real_zeros :
    RiemannHypothesis ↔ ∀ z : ℂ, H 0 z = 0 → z.im = 0 := by
  rw [riemannHypothesis_iff_xi_zeros]
  constructor
  · intro h z hz
    rw [H_zero_eq, div_eq_zero_iff] at hz
    have := h _ (hz.resolve_right (by norm_num))
    simp at this
    linarith
  · intro h s hs
    set z : ℂ := -I * (2 * s - 1)
    have hzs : (1 + I * z) / 2 = s := by
      simp only [z]; rw [← mul_assoc, mul_neg, I_mul_I]; ring
    have hz := h z (by rw [H_zero_eq, hzs, hs, zero_div])
    simp [z] at hz
    linarith

/-- The set of `t` for which every zero of `H_t` is real. -/
def deBruijnNewmanSet : Set ℝ := {t | ∀ z : ℂ, H t z = 0 → z.im = 0}

/-- **The de Bruijn–Newman constant** `Λ = inf {t ∈ ℝ | every zero of H_t is real}`, as an
extended real (so `⊤` if the set is empty and `⊥` if it is unbounded below; de Bruijn (1950) and
Newman (1976) show it is a real number, which is not proved here). -/
def deBruijnNewmanConstant : EReal := sInf ((fun t : ℝ => (t : EReal)) '' deBruijnNewmanSet)

theorem riemannHypothesis_iff_zero_mem_deBruijnNewmanSet :
    RiemannHypothesis ↔ (0 : ℝ) ∈ deBruijnNewmanSet :=
  riemannHypothesis_iff_H_zero_real_zeros

/-- **RH ⇒ Λ ≤ 0.** -/
theorem deBruijnNewmanConstant_le_zero (h : RiemannHypothesis) : deBruijnNewmanConstant ≤ 0 := by
  have hmem := riemannHypothesis_iff_zero_mem_deBruijnNewmanSet.mp h
  have : ((0 : ℝ) : EReal) ∈ (fun t : ℝ => (t : EReal)) '' deBruijnNewmanSet := ⟨0, hmem, rfl⟩
  have := sInf_le this
  exact this

/-- `H_t` is even in `z`. -/
theorem H_neg (t : ℝ) (z : ℂ) : H t (-z) = H t z := by
  unfold H; congr 1 with u; rw [neg_mul, Complex.cos_neg]

end DeBruijnNewman
