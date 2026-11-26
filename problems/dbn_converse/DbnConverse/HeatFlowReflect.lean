import DbnConverse.HeatFlowNormalizer

/-
**Heat-flow rung D4c-4d-1: the reflected normalizer `γ = M_t(v)/M_t(w)` and `|γ| ≤ e^{−m·y}`.**

HB arXiv:2610.12803 (not refereed), main.tex sha256 143b57ba, main.tex:215-226 and 328-343 ("integrate the real
part of `α + (t/2)αα'` between the two real parts to obtain the bound for `γ`").

* `norm_growth`: `F' = bF` with `Re b ≥ m` on `[0, h]` gives `|F(0)| e^{mh} ≤ |F(h)|`;
* `hasDerivAt_α_im`, `hasDerivAt_M0_im`, `hasDerivAt_Mt_im`: the D4c-3 derivative formulas off the real axis
  (`Im s ≠ 0` in place of `Re s > 1`), needed because the segment from `v̄` to `w` has `Re s` down to `(1−y)/2`;
* `α_conj`, `M0_conj`, `Mt_conj`: reflection symmetry `M_t(s̄) = conj M_t(s)` for `Im s ≠ 0`;
* `vOf`, `gam`, `conj_vOf` (`v̄ = w − y`), `im_vOf`;
* `norm_gam_le`: for `Re z ≠ 0`, `y = Im z ≥ 0`, if `Re β(w − y + τ) ≥ m` for `τ ∈ [0, y]` then `|γ| ≤ e^{−my}`.

No `sorry`. The lower bound `m = L/2 − 10⁻⁸` for `Re β` on the segment (HB's `|γ| ≤ e^{10⁻⁸y} Q^{−y/2}`) is numeric
and comes in D4c-5; `s_A`, `κ`, `γ'/γ` and the reflected sum `R` come in D4c-4d-2.
-/

open Complex Set ComplexConjugate

noncomputable section

namespace DbnConverse.HeatFlow.Normalizer

/-- **Growth of `|F|` from `F' = bF`**: if `Re b ≥ m` on `[0, h]` then `|F(0)| e^{mh} ≤ |F(h)|`. -/
theorem norm_growth {F b : ℝ → ℂ} {m h : ℝ} (hh : 0 ≤ h)
    (hF : ∀ τ, HasDerivAt F (b τ * F τ) τ) (hb : ∀ τ ∈ Icc 0 h, m ≤ (b τ).re) :
    ‖F 0‖ * Real.exp (m * h) ≤ ‖F h‖ := by
  set ψ : ℝ → ℝ := fun τ => Complex.normSq (F τ) * Real.exp (-(2 * m) * τ) with hψ
  have hns : ∀ τ, HasDerivAt (fun τ => Complex.normSq (F τ))
      (2 * ((b τ).re * Complex.normSq (F τ))) τ := by
    intro τ
    have h1 : HasDerivAt (fun τ => F τ * star (F τ))
        (b τ * F τ * star (F τ) + F τ * star (b τ * F τ)) τ := (hF τ).mul (hF τ).star
    have h2 := (Complex.reCLM.hasFDerivAt (x := F τ * star (F τ))).comp_hasDerivAt τ h1
    have e : (fun τ => Complex.normSq (F τ)) = fun τ => Complex.reCLM (F τ * star (F τ)) := by
      funext τ; simp [Complex.mul_conj]
    rw [e]
    refine h2.congr_deriv ?_
    simp only [Complex.reCLM_apply, star_mul', Complex.star_def]
    have : b τ * F τ * conj (F τ) + F τ * (conj (b τ) * conj (F τ)) =
        (b τ + conj (b τ)) * (F τ * conj (F τ)) := by ring
    rw [this, Complex.mul_conj, Complex.add_conj]
    simp
    ring
  have hd : ∀ τ, HasDerivAt ψ (2 * ((b τ).re - m) * Complex.normSq (F τ) * Real.exp (-(2 * m) * τ)) τ := by
    intro τ
    have he : HasDerivAt (fun τ => Real.exp (-(2 * m) * τ)) (Real.exp (-(2 * m) * τ) * (-(2 * m))) τ := by
      simpa using ((hasDerivAt_id τ).const_mul (-(2 * m))).exp
    convert (hns τ).mul he using 1; ring
  have mono : MonotoneOn ψ (Icc 0 h) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 h)
    · exact fun τ _ => (hd τ).continuousAt.continuousWithinAt
    · exact fun τ _ => (hd τ).differentiableAt.differentiableWithinAt
    · intro τ hτ
      rw [interior_Icc] at hτ
      rw [(hd τ).deriv]
      have := hb τ (Ioo_subset_Icc_self hτ)
      have h1 : 0 ≤ (b τ).re - m := by linarith
      have h2 := Complex.normSq_nonneg (F τ)
      have h3 := (Real.exp_pos (-(2 * m) * τ)).le
      have h4 : 0 ≤ 2 * ((b τ).re - m) := by linarith
      exact mul_nonneg (mul_nonneg h4 h2) h3
  have h0h := mono (left_mem_Icc.mpr hh) (right_mem_Icc.mpr hh) hh
  simp only [hψ, mul_zero, Real.exp_zero, mul_one] at h0h
  -- ‖F 0‖² ≤ ‖F h‖² e^{-2mh}
  have hsq : (‖F 0‖ * Real.exp (m * h)) ^ 2 ≤ ‖F h‖ ^ 2 := by
    rw [mul_pow, ← Real.exp_nat_mul, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
    have e2 : Real.exp (-(2 * m) * h) * Real.exp ((2 : ℕ) * (m * h)) = 1 := by
      rw [← Real.exp_add]; push_cast; ring_nf; exact Real.exp_zero
    have hpos : 0 < Real.exp ((2 : ℕ) * (m * h)) := Real.exp_pos _
    calc Complex.normSq (F 0) * Real.exp ((2 : ℕ) * (m * h))
        ≤ Complex.normSq (F h) * Real.exp (-(2 * m) * h) * Real.exp ((2 : ℕ) * (m * h)) := by gcongr
      _ = Complex.normSq (F h) := by rw [mul_assoc, e2, mul_one]
  exact (pow_le_pow_iff_left₀ (by positivity) (norm_nonneg _) two_ne_zero).mp hsq

/-! ### Off the real axis: `Im s ≠ 0` replaces `Re s > 1` -/

lemma ne_zero_of_im {s : ℂ} (h : s.im ≠ 0) : s ≠ 0 := by rintro rfl; simp at h

lemma sub_one_ne_zero_of_im {s : ℂ} (h : s.im ≠ 0) : s - 1 ≠ 0 := by
  intro e; apply h; have := congrArg Complex.im e; simpa using this

lemma div_real_mem_slit {s : ℂ} (h : s.im ≠ 0) {c : ℝ} (hc : 0 < c) : s / (c : ℂ) ∈ slitPlane := by
  rw [mem_slitPlane_iff]; right
  rw [div_ofReal_im]; exact div_ne_zero h hc.ne'

lemma arg_div_real_ne_pi {s : ℂ} (h : s.im ≠ 0) {c : ℝ} (hc : 0 < c) : (s / (c : ℂ)).arg ≠ Real.pi := by
  rw [Ne, arg_eq_pi_iff]; rintro ⟨-, h2⟩; rw [div_ofReal_im] at h2
  exact div_ne_zero h hc.ne' h2

lemma log_div_two_pi_im {s : ℂ} (h : s.im ≠ 0) :
    log (s / (2 * Real.pi)) = log (s / 2) - (Real.log Real.pi : ℂ) := by
  have hs2 : s / 2 ≠ 0 := div_ne_zero (ne_zero_of_im h) two_ne_zero
  have e : s / (2 * Real.pi) = s / 2 * ((1 / Real.pi : ℝ) : ℂ) := by
    push_cast; field_simp
  rw [e, log_mul_ofReal _ (by positivity) _ hs2, one_div, Real.log_inv]
  push_cast; ring

lemma hasDerivAt_α_im {s : ℂ} (h : s.im ≠ 0) : HasDerivAt α (α₁ s) s := by
  have h0 := ne_zero_of_im h
  have h1 := sub_one_ne_zero_of_im h
  have hsl : s / (2 * Real.pi) ∈ slitPlane := by
    have := div_real_mem_slit h (c := 2 * Real.pi) (by positivity); push_cast at this; exact this
  have d1 := (hasDerivAt_const s (1 : ℂ)).div ((hasDerivAt_id' s).const_mul (2 : ℂ))
    (mul_ne_zero two_ne_zero h0)
  have d2 := (hasDerivAt_const s (1 : ℂ)).div ((hasDerivAt_id' s).sub_const (1 : ℂ)) h1
  have d3 : HasDerivAt (fun s : ℂ => log (s / (2 * Real.pi)))
      ((s / (2 * Real.pi))⁻¹ * (1 / (2 * Real.pi))) s := by
    have := (hasDerivAt_log hsl).comp s ((hasDerivAt_id' s).div_const (2 * (Real.pi : ℂ)))
    exact this
  have := (d1.add d2).add (d3.const_mul (1 / 2 : ℂ))
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  refine this.congr_deriv ?_
  unfold α₁
  field_simp
  ring

lemma hasDerivAt_M0_im {s : ℂ} (h : s.im ≠ 0) : HasDerivAt M0 (α s * M0 s) s := by
  have h0 := ne_zero_of_im h
  have h1 := sub_one_ne_zero_of_im h
  have hsl : s / 2 ∈ slitPlane := by
    have := div_real_mem_slit h (c := 2) two_pos; push_cast at this; exact this
  set c : ℂ := (Real.sqrt (2 * Real.pi) : ℂ)
  set E : ℂ → ℂ := fun s => -(s / 2) * (Real.log Real.pi : ℂ) + (s / 2 - 1 / 2) * log (s / 2) - s / 2
  have dE : HasDerivAt E (-(1 / 2) * (Real.log Real.pi : ℂ) + (1 / 2 * log (s / 2) +
      (s / 2 - 1 / 2) * ((s / 2)⁻¹ * (1 / 2))) - 1 / 2) s := by
    have a := ((hasDerivAt_id' s).div_const (2 : ℂ)).neg.mul_const (Real.log Real.pi : ℂ)
    have b := (((hasDerivAt_id' s).div_const (2 : ℂ)).sub_const (1 / 2 : ℂ)).mul
      ((hasDerivAt_log hsl).comp s ((hasDerivAt_id' s).div_const (2 : ℂ)))
    have c' := (hasDerivAt_id' s).div_const (2 : ℂ)
    convert (a.add b).sub c' using 1
    · funext y; simp [E]
    · simp
  have dP : HasDerivAt (fun s : ℂ => s * (s - 1) / 16 * c) ((1 * (s - 1) + s * 1) / 16 * c) s :=
    (((hasDerivAt_id' s).mul ((hasDerivAt_id' s).sub_const 1)).div_const 16).mul_const c
  have := dP.mul (dE.cexp)
  have e : M0 = fun s => s * (s - 1) / 16 * c * exp (E s) := rfl
  rw [e]
  convert this using 1
  unfold α
  rw [log_div_two_pi_im h]
  field_simp
  ring

lemma hasDerivAt_Mt_im (t : ℝ) {s : ℂ} (h : s.im ≠ 0) : HasDerivAt (Mt t) (β t s * Mt t s) s := by
  have dexp : HasDerivAt (fun s => exp (t * α s ^ 2 / 4))
      (exp (t * α s ^ 2 / 4) * (t * (2 * α s * α₁ s) / 4)) s := by
    have := (((hasDerivAt_α_im h).pow 2).const_mul (t : ℂ)).div_const 4
    convert this.cexp using 1
    simp
  exact ((hasDerivAt_M0_im h).mul dexp).congr_deriv (by simp only [Mt, β]; ring)

/-! ### Reflection symmetry -/

lemma conj_two : (starRingEnd ℂ) (2 : ℂ) = 2 := Complex.ext (by simp) (by simp)
lemma conj_four : (starRingEnd ℂ) (4 : ℂ) = 4 := Complex.ext (by simp) (by simp)
lemma conj_sixteen : (starRingEnd ℂ) (16 : ℂ) = 16 := Complex.ext (by simp) (by simp)

lemma α_conj {s : ℂ} (h : s.im ≠ 0) : α (conj s) = conj (α s) := by
  have hc : conj s / (2 * Real.pi) = conj (s / (2 * Real.pi)) := by
    rw [map_div₀, map_mul, conj_two, conj_ofReal]
  have ha : (s / (2 * Real.pi)).arg ≠ Real.pi := by
    have := arg_div_real_ne_pi h (c := 2 * Real.pi) (by positivity); push_cast at this; exact this
  unfold α
  rw [hc, log_conj _ ha]
  simp only [map_add, map_mul, map_div₀, map_one, map_sub, conj_two]

lemma M0_conj {s : ℂ} (h : s.im ≠ 0) : M0 (conj s) = conj (M0 s) := by
  have hc : conj s / 2 = conj (s / 2) := by rw [map_div₀, conj_two]
  have ha : (s / 2).arg ≠ Real.pi := by
    have := arg_div_real_ne_pi h (c := 2) two_pos; push_cast at this; exact this
  unfold M0
  rw [hc, log_conj _ ha]
  simp only [map_mul, map_div₀, map_sub, map_one, map_neg, map_add, conj_two, conj_sixteen,
    conj_ofReal, ← exp_conj]

lemma Mt_conj (t : ℝ) {s : ℂ} (h : s.im ≠ 0) : Mt t (conj s) = conj (Mt t s) := by
  unfold Mt
  rw [M0_conj h, α_conj h, map_mul, ← exp_conj]
  simp only [map_mul, map_div₀, map_pow, conj_ofReal, conj_four]

/-! ### The reflected normalizer -/

/-- `v = 1 − w` (HB main.tex:217). -/
def vOf (z : ℂ) : ℂ := 1 - wOf z

/-- `γ = M_t(v)/M_t(w)` (HB main.tex:224). -/
def gam (t : ℝ) (z : ℂ) : ℂ := Mt t (vOf z) / Mt t (wOf z)

lemma conj_vOf (z : ℂ) : conj (vOf z) = wOf z - z.im := by
  apply Complex.ext
  · simp only [conj_re, vOf, sub_re, one_re, re_wOf, ofReal_re]; ring
  · simp only [conj_im, vOf, sub_im, one_im, im_wOf, ofReal_im]; ring

lemma im_vOf (z : ℂ) : (vOf z).im = z.re / 2 := by
  simp only [vOf, sub_im, one_im, im_wOf]; ring

/-- **`|γ| ≤ e^{−m·y}`** (HB main.tex:333-339, "integrate the real part of `α + (t/2)αα'` between the two
real parts"): for `Re z ≠ 0`, `y = Im z ≥ 0`, if `Re β(w − y + τ) ≥ m` for `τ ∈ [0, y]`. -/
theorem norm_gam_le (t : ℝ) {z : ℂ} {m : ℝ} (hx : z.re ≠ 0) (hy : 0 ≤ z.im)
    (hb : ∀ τ ∈ Icc 0 z.im, m ≤ (β t (wOf z - z.im + τ)).re) :
    ‖gam t z‖ ≤ Real.exp (-(m * z.im)) := by
  set c : ℂ := wOf z - z.im with hc
  have him : ∀ τ : ℝ, (c + τ).im ≠ 0 := by
    intro τ; simp [hc, im_wOf]; exact hx
  set F : ℝ → ℂ := fun τ => Mt t (c + τ) with hF
  have hd : ∀ τ : ℝ, HasDerivAt F (β t (c + τ) * F τ) τ := by
    intro τ
    have h1 := hasDerivAt_Mt_im t (him τ)
    have h2 : HasDerivAt (fun w : ℂ => Mt t (c + w)) (β t (c + τ) * Mt t (c + τ) * 1) (τ : ℂ) :=
      h1.comp (τ : ℂ) ((hasDerivAt_id' (τ : ℂ)).const_add c)
    simpa using h2.comp_ofReal
  have hg := norm_growth hy hd (fun τ hτ => by simpa [hc] using hb τ hτ)
  have F0 : ‖F 0‖ = ‖Mt t (vOf z)‖ := by
    simp only [hF, ofReal_zero, add_zero, hc]
    rw [← conj_vOf, Mt_conj t (by rw [im_vOf]; exact div_ne_zero hx two_ne_zero), RCLike.norm_conj]
  have Fy : F z.im = Mt t (wOf z) := by simp [hF, hc]
  rw [F0, Fy] at hg
  unfold gam
  rw [norm_div]
  rcases (norm_nonneg (Mt t (wOf z))).eq_or_lt with h0 | hpos
  · rw [← h0, div_zero]; exact (Real.exp_pos _).le
  · rw [div_le_iff₀ hpos, Real.exp_neg, ← div_eq_inv_mul, le_div_iff₀ (Real.exp_pos _)]
    exact hg

end DbnConverse.HeatFlow.Normalizer
