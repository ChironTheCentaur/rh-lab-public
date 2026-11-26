import LeanClassics.SelbergZero
import LeanClassics.SelbergGamma

/-!
# Selberg's mean square under RH: the window kernels

For `p ≤ q` and `η > 0` the window `B(v) = s((v − p)/η) − s((v − q)/η)` (`s` = `smoothTransition`)
lies between the indicators of `[p + η, q]` and `[p, q + η]`. With `g(v) = e^{v/2} B(v)` and
`ĝ = paperFT g`:

* `‖ĝ(r)‖ ≤ 2 (q + η − p)` and `|r| ‖ĝ(r)‖ ≤ (q + η − p) + 4c`, so (`norm_sq_ghat_le`)
  `‖ĝ(r)‖² ≤ (9 + 36c²) δ²/(1 + δ² r²)` when `q + η − p ≤ 3δ/2`;
* `‖ĝ(i/2)‖ ≤ q + η − p` and `ĝ(−i/2) = ∫ e^v B(v) dv ∈ [e^q − e^{p+η}, e^{q+η} − e^p]`.

The kernel of the explicit formula is `kW P Q = k_Q − k_P` (VonKoch's `k`), whose prime side is
`∑ Λ(n) (Q_Q − Q_P)(log n)` = `primeSum Q η − primeSum P η`. For `P = L + p`, `Q = L + q` with
`L + p ≥ 1/2`, `kW(u) = e^{L/2} g(u − L)` (`kW_eq`), so `paperFT kW z = e^{L/2} e^{izL} ĝ(z)`
(`paperFT_kW`). `ef_identity_W` is zeta23's Weil explicit formula for `kW`.
-/

open Complex Filter Topology MeasureTheory Set
open LeanClassics.VonKoch

noncomputable section

namespace LeanClassics.Selberg

local notation "sT" => Real.smoothTransition

/-! ### The window `B` and `g(v) = e^{v/2} B(v)` -/

section window

/-- The window `B(v) = s((v − p)/η) − s((v − q)/η)`. -/
def Bw (p q η v : ℝ) : ℝ := sT ((v - p) / η) - sT ((v - q) / η)

/-- `g(v) = e^{v/2} B(v)`. -/
def gw (p q η v : ℝ) : ℝ := Real.exp (v / 2) * Bw p q η v

/-- `g` as a complex function. -/
def gC (p q η : ℝ) (v : ℝ) : ℂ := (gw p q η v : ℂ)

variable {p q η : ℝ}

lemma Bw_le_one (v : ℝ) : Bw p q η v ≤ 1 := by
  unfold Bw
  linarith [Real.smoothTransition.le_one ((v - p) / η), Real.smoothTransition.nonneg ((v - q) / η)]

lemma continuous_Bw : Continuous (Bw p q η) := by
  unfold Bw
  have := Real.smoothTransition.continuous
  fun_prop

lemma contDiff_gC : ContDiff ℝ 2 (gC p q η) := by
  have h : ContDiff ℝ 2 sT := sT_contDiff.of_le (by norm_num)
  have hg : ContDiff ℝ 2 (gw p q η) := by
    unfold gw Bw
    exact (Real.contDiff_exp.comp (contDiff_id.div_const 2)).mul
      ((h.comp ((contDiff_id.sub contDiff_const).div_const η)).sub
        (h.comp ((contDiff_id.sub contDiff_const).div_const η)))
  exact ofRealCLM.contDiff.comp hg

variable (hη : 0 < η) (hpq : p ≤ q)
include hη hpq

lemma Bw_nonneg (v : ℝ) : 0 ≤ Bw p q η v := by
  unfold Bw
  have : (v - q) / η ≤ (v - p) / η := div_le_div_of_nonneg_right (by linarith) hη.le
  linarith [Real.smoothTransition.monotone this]

lemma Bw_eq_zero {v : ℝ} (hv : v ∉ Ioo p (q + η)) : Bw p q η v = 0 := by
  unfold Bw
  rcases not_and_or.mp hv with h | h
  · push Not at h
    rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hη.le),
      Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hη.le),
      sub_zero]
  · push Not at h
    rw [Real.smoothTransition.one_of_one_le ((le_div_iff₀ hη).mpr (by linarith)),
      Real.smoothTransition.one_of_one_le ((le_div_iff₀ hη).mpr (by linarith)), sub_self]

lemma Bw_le_indicator (v : ℝ) : Bw p q η v ≤ (Icc p (q + η)).indicator (fun _ => (1 : ℝ)) v := by
  by_cases hv : v ∈ Icc p (q + η)
  · rw [indicator_of_mem hv]; exact Bw_le_one v
  · rw [indicator_of_notMem hv, Bw_eq_zero hη hpq (fun h => hv ⟨h.1.le, h.2.le⟩)]

lemma indicator_le_Bw (v : ℝ) : (Icc (p + η) q).indicator (fun _ => (1 : ℝ)) v ≤ Bw p q η v := by
  by_cases hv : v ∈ Icc (p + η) q
  · rw [indicator_of_mem hv]
    unfold Bw
    rw [Real.smoothTransition.one_of_one_le ((le_div_iff₀ hη).mpr (by linarith [hv.1])),
      Real.smoothTransition.zero_of_nonpos
        (div_nonpos_of_nonpos_of_nonneg (by linarith [hv.2]) hη.le)]
    norm_num
  · rw [indicator_of_notMem hv]; exact Bw_nonneg hη hpq v

lemma gC_supp (v : ℝ) (hv : gC p q η v ≠ 0) : |v| ≤ |p| + |q| + η := by
  have hB : Bw p q η v ≠ 0 := fun h => hv (by simp [gC, gw, h])
  have hm : v ∈ Ioo p (q + η) := by
    by_contra h; exact hB (Bw_eq_zero hη hpq h)
  rw [abs_le]
  constructor <;> linarith [hm.1, hm.2, neg_abs_le p, le_abs_self q, abs_nonneg p, abs_nonneg q]

lemma hasCompactSupport_gC : HasCompactSupport (gC p q η) :=
  Zeta23.hasCompactSupport_of_support_subset_abs (gC_supp hη hpq)

lemma hasCompactSupport_Bw : HasCompactSupport (Bw p q η) :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := p) (b := q + η))
    (fun v hv => by
      by_contra h
      exact hv (Bw_eq_zero hη hpq (fun h' => h ⟨h'.1.le, h'.2.le⟩)))

/-! #### The value at `−i/2`: the main term -/

omit hη hpq in
lemma paperFT_gC_neg_I_half :
    Zeta23.paperFT (gC p q η) (-I / 2) = ((∫ v, Real.exp v * Bw p q η v : ℝ) : ℂ) := by
  rw [Zeta23.paperFT_def, ← integral_complex_ofReal]
  refine integral_congr_ae (Eventually.of_forall fun v => ?_)
  simp only [gC, gw]
  rw [show I * (-I / 2) * (v : ℂ) = ((v / 2 : ℝ) : ℂ) by
    push_cast; ring_nf; rw [I_sq]; ring, ← Complex.ofReal_exp]
  push_cast
  rw [show Complex.exp (v : ℂ) = Complex.exp ((v : ℂ) / 2) * Complex.exp ((v : ℂ) / 2) by
    rw [← Complex.exp_add]; ring_nf]
  ring

lemma integrable_exp_mul_Bw : Integrable fun v => Real.exp v * Bw p q η v :=
  (Real.continuous_exp.mul continuous_Bw).integrable_of_hasCompactSupport
    (hasCompactSupport_Bw hη hpq).mul_left

/-- `e^q − e^{p+η} ≤ ∫ e^v B(v) dv ≤ e^{q+η} − e^p`. -/
lemma main_bounds (hpq' : p + η ≤ q) :
    Real.exp q - Real.exp (p + η) ≤ ∫ v, Real.exp v * Bw p q η v ∧
      ∫ v, Real.exp v * Bw p q η v ≤ Real.exp (q + η) - Real.exp p := by
  have hi := integrable_exp_mul_Bw hη hpq
  constructor
  · rw [← integral_indicator_exp hpq']
    refine integral_mono (Real.continuous_exp.integrableOn_Icc.integrable_indicator measurableSet_Icc)
      hi (fun v => ?_)
    have h1 := indicator_le_Bw hη hpq v
    by_cases hv : v ∈ Icc (p + η) q
    · rw [indicator_of_mem hv]; rw [indicator_of_mem hv] at h1
      nlinarith [Real.exp_pos v]
    · rw [indicator_of_notMem hv]
      exact mul_nonneg (Real.exp_pos v).le (Bw_nonneg hη hpq v)
  · rw [← integral_indicator_exp (show p ≤ q + η by linarith)]
    refine integral_mono hi
      (Real.continuous_exp.integrableOn_Icc.integrable_indicator measurableSet_Icc) (fun v => ?_)
    have h1 := Bw_le_indicator hη hpq v
    by_cases hv : v ∈ Icc p (q + η)
    · rw [indicator_of_mem hv]; rw [indicator_of_mem hv] at h1
      nlinarith [Real.exp_pos v]
    · rw [indicator_of_notMem hv, Bw_eq_zero hη hpq (fun h => hv ⟨h.1.le, h.2.le⟩), mul_zero]

/-- `‖ĝ(i/2)‖ ≤ q + η − p`. -/
lemma norm_paperFT_gC_I_half : ‖Zeta23.paperFT (gC p q η) (I / 2)‖ ≤ q + η - p := by
  rw [Zeta23.paperFT_def]
  have hint : Integrable ((Icc p (q + η)).indicator (fun _ : ℝ => (1 : ℝ))) :=
    integrable_indicator_Icc _ _ _
  refine (norm_integral_le_of_norm_le hint (Eventually.of_forall fun v => ?_)).trans
    (by rw [integral_indicator_Icc _ _ _ (by linarith)]; linarith)
  rw [norm_mul, show I * (I / 2) * (v : ℂ) = ((-(v / 2) : ℝ) : ℂ) by
    push_cast; ring_nf; rw [I_sq]; ring, ← Complex.ofReal_exp, Complex.norm_real,
    Real.norm_eq_abs, Real.abs_exp, gC, Complex.norm_real, Real.norm_eq_abs, gw,
    abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (Bw_nonneg hη hpq v)),
    mul_comm (Real.exp (v / 2)), mul_assoc, ← Real.exp_add, show v / 2 + -(v / 2) = 0 by ring,
    Real.exp_zero, mul_one]
  exact Bw_le_indicator hη hpq v

/-! #### Fourier bounds for `ĝ` on the real line -/

variable (hq1 : q + η ≤ 1)
include hq1

omit hη hpq hq1 in
lemma exp_half_le_of_le {v : ℝ} (hv : v ≤ 1) : Real.exp (v / 2) ≤ 2 :=
  (Real.exp_le_exp.mpr (by linarith)).trans exp_half_le_two

lemma norm_gC_le (v : ℝ) : ‖gC p q η v‖ ≤ (Icc p (q + η)).indicator (fun _ => (2 : ℝ)) v := by
  rw [gC, Complex.norm_real, Real.norm_eq_abs, gw]
  by_cases hv : v ∈ Icc p (q + η)
  · rw [indicator_of_mem hv, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (Bw_nonneg hη hpq v))]
    have h1 := exp_half_le_of_le (v := v) (by linarith [hv.2])
    have h2 := Bw_le_one (p := p) (q := q) (η := η) v
    nlinarith [Bw_nonneg hη hpq v, Real.exp_pos (v / 2)]
  · rw [indicator_of_notMem hv, Bw_eq_zero hη hpq (fun h => hv ⟨h.1.le, h.2.le⟩)]; simp

lemma integral_norm_gC_le : ∫ v, ‖gC p q η v‖ ≤ 2 * (q + η - p) := by
  refine (integral_mono_of_nonneg (Eventually.of_forall fun v => norm_nonneg _)
    (integrable_indicator_Icc _ _ _) (Eventually.of_forall (norm_gC_le hη hpq hq1))).trans ?_
  rw [integral_indicator_Icc _ _ _ (by linarith)]

lemma norm_ghat_le (r : ℝ) : ‖Zeta23.paperFT (gC p q η) r‖ ≤ 2 * (q + η - p) := by
  have h := Zeta23.norm_paperFT_le (contDiff_gC.continuous.integrable_of_hasCompactSupport
    (hasCompactSupport_gC hη hpq)) (gC_supp hη hpq) (r : ℂ)
  rw [Complex.ofReal_im, abs_zero, zero_mul, Real.exp_zero, one_mul] at h
  exact h.trans (integral_norm_gC_le hη hpq hq1)

omit hη hpq hq1 in
lemma hasDerivAt_gw (v : ℝ) : HasDerivAt (gw p q η)
    (Real.exp (v / 2) * (1 / 2) * Bw p q η v + Real.exp (v / 2) *
      (deriv sT ((v - p) / η) * (1 / η) - deriv sT ((v - q) / η) * (1 / η))) v := by
  have hl : ∀ c : ℝ, HasDerivAt (fun v : ℝ => (v - c) / η) (1 / η) v := fun c => by
    simpa using ((hasDerivAt_id v).sub_const c).div_const η
  have hs : ∀ c : ℝ, HasDerivAt (fun v : ℝ => sT ((v - c) / η)) (deriv sT ((v - c) / η) * (1 / η)) v :=
    fun c => (sT_differentiable _).hasDerivAt.comp v (hl c)
  have he : HasDerivAt (fun v : ℝ => Real.exp (v / 2)) (Real.exp (v / 2) * (1 / 2)) v := by
    simpa using ((hasDerivAt_id v).div_const 2).exp
  exact he.mul ((hs p).sub (hs q))

lemma norm_deriv_gC_le {c : ℝ} (hc : ∀ u, |deriv sT u| ≤ c ∧ |deriv (deriv sT) u| ≤ c) (v : ℝ) :
    ‖deriv (gC p q η) v‖ ≤ (Icc p (q + η)).indicator (fun _ => (1 : ℝ)) v
      + (Icc p (p + η)).indicator (fun _ => 2 * c / η) v
      + (Icc q (q + η)).indicator (fun _ => 2 * c / η) v := by
  have hd : deriv (gC p q η) v = ((Real.exp (v / 2) * (1 / 2) * Bw p q η v + Real.exp (v / 2) *
      (deriv sT ((v - p) / η) * (1 / η) - deriv sT ((v - q) / η) * (1 / η)) : ℝ) : ℂ) :=
    (hasDerivAt_gw v).ofReal_comp.deriv
  rw [hd, Complex.norm_real, Real.norm_eq_abs]
  have hE0 := Real.exp_pos (v / 2)
  have hc0 : 0 ≤ c := (abs_nonneg _).trans (hc 0).1
  -- the three pieces
  have t1 : |Real.exp (v / 2) * (1 / 2) * Bw p q η v|
      ≤ (Icc p (q + η)).indicator (fun _ => (1 : ℝ)) v := by
    by_cases hv : v ∈ Icc p (q + η)
    · rw [indicator_of_mem hv, abs_of_nonneg (by have := Bw_nonneg hη hpq v; positivity)]
      have h1 := exp_half_le_of_le (v := v) (by linarith [hv.2])
      nlinarith [Bw_nonneg hη hpq v, Bw_le_one (p := p) (q := q) (η := η) v]
    · rw [indicator_of_notMem hv, Bw_eq_zero hη hpq (fun h => hv ⟨h.1.le, h.2.le⟩)]; simp
  have t2 : ∀ a : ℝ, a ≤ q → |Real.exp (v / 2) * (deriv sT ((v - a) / η) * (1 / η))|
      ≤ (Icc a (a + η)).indicator (fun _ => 2 * c / η) v := by
    intro a ha
    by_cases hv : v ∈ Icc a (a + η)
    · rw [indicator_of_mem hv, abs_mul, abs_mul, abs_of_pos hE0, abs_of_pos (by positivity : 0 < 1 / η)]
      have h1 := exp_half_le_of_le (v := v) (by linarith [hv.2])
      have h2 := (hc ((v - a) / η)).1
      calc Real.exp (v / 2) * (|deriv sT ((v - a) / η)| * (1 / η)) ≤ 2 * (c * (1 / η)) := by
            gcongr
        _ = 2 * c / η := by ring
    · rw [indicator_of_notMem hv]
      have : (v - a) / η ∉ Icc (0 : ℝ) 1 := by
        intro h
        apply hv
        constructor
        · have := h.1; rw [le_div_iff₀ hη] at this; linarith
        · have := h.2; rw [div_le_iff₀ hη] at this; linarith
      rw [s1_eq_zero this]; simp
  calc |Real.exp (v / 2) * (1 / 2) * Bw p q η v + Real.exp (v / 2) *
        (deriv sT ((v - p) / η) * (1 / η) - deriv sT ((v - q) / η) * (1 / η))|
      ≤ |Real.exp (v / 2) * (1 / 2) * Bw p q η v|
        + |Real.exp (v / 2) * (deriv sT ((v - p) / η) * (1 / η))|
        + |Real.exp (v / 2) * (deriv sT ((v - q) / η) * (1 / η))| := by
        rw [mul_sub]
        refine (abs_add_le _ _).trans ?_
        rw [add_assoc]
        exact add_le_add le_rfl (abs_sub _ _)
    _ ≤ _ := add_le_add (add_le_add t1 (t2 p hpq)) (t2 q le_rfl)

lemma norm_ghat_mul_le {c : ℝ} (hc : ∀ u, |deriv sT u| ≤ c ∧ |deriv (deriv sT) u| ≤ c) (r : ℝ) :
    ‖Zeta23.paperFT (gC p q η) r‖ * |r| ≤ (q + η - p) + 4 * c := by
  have hc0 : 0 ≤ c := (abs_nonneg _).trans (hc 0).1
  have h := Zeta23.Taper.norm_paperFT_mul_le (contDiff_gC.of_le (by norm_num))
    (gC_supp hη hpq) (r : ℂ)
  rw [Complex.ofReal_im, abs_zero, zero_mul, Real.exp_zero, one_mul, Complex.norm_real,
    Real.norm_eq_abs] at h
  refine h.trans ?_
  have hi1 := integrable_indicator_Icc p (q + η) 1
  have hi2 := integrable_indicator_Icc p (p + η) (2 * c / η)
  have hi3 := integrable_indicator_Icc q (q + η) (2 * c / η)
  refine (integral_mono_of_nonneg (Eventually.of_forall fun v => norm_nonneg _)
    ((hi1.add hi2).add hi3) (Eventually.of_forall (norm_deriv_gC_le hη hpq hq1 hc))).trans ?_
  rw [integral_add' (hi1.add hi2) hi3, integral_add' hi1 hi2,
    integral_indicator_Icc _ _ _ (by linarith), integral_indicator_Icc _ _ _ (by linarith),
    integral_indicator_Icc _ _ _ (by linarith)]
  have e : 2 * c / η * (p + η - p) = 2 * c := by field_simp; ring
  have e' : 2 * c / η * (q + η - q) = 2 * c := by field_simp; ring
  rw [e, e']; linarith

/-- `‖ĝ(r)‖² ≤ (9 + 36c²) δ²/(1 + δ²r²)` when the window has length `q + η − p ≤ 3δ/2`. -/
lemma norm_sq_ghat_le {c : ℝ} (hc1 : 1 ≤ c)
    (hc : ∀ u, |deriv sT u| ≤ c ∧ |deriv (deriv sT) u| ≤ c)
    {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hw : q + η - p ≤ 3 / 2 * δ) (r : ℝ) :
    ‖Zeta23.paperFT (gC p q η) r‖ ^ 2 ≤ (9 + 36 * c ^ 2) * (δ ^ 2 / (1 + δ ^ 2 * r ^ 2)) := by
  set G := ‖Zeta23.paperFT (gC p q η) r‖ with hG
  have hG0 : 0 ≤ G := norm_nonneg _
  have hA : G ≤ 3 * δ := (norm_ghat_le hη hpq hq1 r).trans (by linarith)
  have hB : G * |r| ≤ 6 * c := (norm_ghat_mul_le hη hpq hq1 hc r).trans (by nlinarith)
  have hB0 : 0 ≤ G * |r| := by positivity
  have hden : 0 < 1 + δ ^ 2 * r ^ 2 := by positivity
  rw [mul_div_assoc', le_div_iff₀ hden]
  have e : G ^ 2 * (1 + δ ^ 2 * r ^ 2) = G ^ 2 + δ ^ 2 * (G * |r|) ^ 2 := by
    rw [mul_pow, sq_abs]; ring
  rw [e]
  have h1 : G ^ 2 ≤ (3 * δ) ^ 2 := pow_le_pow_left₀ hG0 hA 2
  have h2 : (G * |r|) ^ 2 ≤ (6 * c) ^ 2 := pow_le_pow_left₀ hB0 hB 2
  have h3 : δ ^ 2 * (G * |r|) ^ 2 ≤ δ ^ 2 * (6 * c) ^ 2 := mul_le_mul_of_nonneg_left h2 (by positivity)
  nlinarith

omit hq1 in
/-- `ĝ` decays like `1/(1 + r²)`. -/
lemma norm_ghat_le_inv :
    ∃ M' : ℝ, ∀ r : ℝ, ‖Zeta23.paperFT (gC p q η) r‖ ≤ M' / (1 + r ^ 2) := by
  refine ⟨(∫ u, ‖gC p q η u‖) + ∫ u, ‖deriv (deriv (gC p q η)) u‖, fun r => ?_⟩
  rw [le_div_iff₀ (by positivity)]
  exact Zeta23.EF.norm_paperFT_mul_one_add_sq_le contDiff_gC (gC_supp hη hpq) r

omit hq1 in
lemma continuous_ghat : Continuous fun r : ℝ => Zeta23.paperFT (gC p q η) r :=
  Zeta23.Taper.continuous_paperFT_ofReal
    (contDiff_gC.continuous.integrable_of_hasCompactSupport (hasCompactSupport_gC hη hpq))

end window

/-! ### Translation -/

lemma paperFT_shift (f : ℝ → ℂ) (c : ℂ) (L : ℝ) (z : ℂ) :
    Zeta23.paperFT (fun u => c * f (u - L)) z = c * cexp (I * z * L) * Zeta23.paperFT f z := by
  rw [Zeta23.paperFT_def, Zeta23.paperFT_def, ← integral_const_mul]
  have e : (fun u : ℝ => c * f (u - L) * cexp (I * z * u))
      = fun u : ℝ => (fun v : ℝ => c * cexp (I * z * L) * (f v * cexp (I * z * v))) (u - L) := by
    funext u
    simp only
    rw [show cexp (I * z * u) = cexp (I * z * L) * cexp (I * z * ((u - L : ℝ) : ℂ)) by
      rw [← Complex.exp_add]; push_cast; ring_nf]
    ring
  rw [e, integral_sub_right_eq_self (fun v : ℝ => c * cexp (I * z * L) * (f v * cexp (I * z * v))) L]

/-! ### The explicit-formula kernel `kW = k_Q − k_P` -/

section kernel

open Zeta23 Zeta23.XiPrime Zeta23.XiPrime.ZeroFree

local notation "C" => zetaZeroConfig.carrier

/-- The explicit-formula kernel with prime side `∑ Λ(n)(Q_Q − Q_P)(log n)`. -/
def kW (P Q η : ℝ) (u : ℝ) : ℂ := k Q η u - k P η u

variable {P Q η : ℝ}

lemma contDiff_kW : ContDiff ℝ 2 (kW P Q η) :=
  (contDiff_k (a := Q) (η := η)).sub (contDiff_k (a := P) (η := η))

lemma hasCompactSupport_kW (hη : 0 < η) : HasCompactSupport (kW P Q η) :=
  (hasCompactSupport_k (a := Q) hη).sub (hasCompactSupport_k (a := P) hη)

open ArithmeticFunction in
lemma ef_identity_W (hη : 0 < η) :
    ((primeSum Q η - primeSum P η : ℝ) : ℂ) = paperFT (kW P Q η) (I / 2)
      + paperFT (kW P Q η) (-I / 2)
      + ((1 / (2 * Real.pi) : ℂ) * ∫ r : ℝ, paperFT (kW P Q η) r * (Zeta23.EF.gammaBracket r : ℂ))
      - ∑' ρ : C, (zeroMult (ρ : ℂ) : ℂ) * paperFT (kW P Q η) (gammaOf ρ) := by
  have hEF := (Zeta23.WeilEF.EF_lit_zeta zetaSeam (kW P Q η) contDiff_kW
    (hasCompactSupport_kW hη)).2
  have hterm : ∀ n : ℕ, ((Λ n / Real.sqrt n : ℝ) : ℂ) * (kW P Q η (Real.log n) + kW P Q η (-Real.log n))
      = ((Λ n * VonKoch.Q Q η (Real.log n) : ℝ) : ℂ) - ((Λ n * VonKoch.Q P η (Real.log n) : ℝ) : ℂ) := by
    intro n
    rw [← prime_term (a := Q), ← prime_term (a := P)]
    unfold kW; ring
  have hs1 : Summable fun n : ℕ => Λ n * VonKoch.Q Q η (Real.log n) :=
    summable_of_ne_finset_zero (primeSum_finite hη)
  have hs0 : Summable fun n : ℕ => Λ n * VonKoch.Q P η (Real.log n) :=
    summable_of_ne_finset_zero (primeSum_finite hη)
  have hP : ∑' n : ℕ, ((Λ n / Real.sqrt n : ℝ) : ℂ) * (kW P Q η (Real.log n) + kW P Q η (-Real.log n))
      = ((primeSum Q η - primeSum P η : ℝ) : ℂ) := by
    rw [tsum_congr hterm, (Complex.summable_ofReal.mpr hs1).tsum_sub
      (Complex.summable_ofReal.mpr hs0), primeSum, primeSum, Complex.ofReal_sub,
      Complex.ofReal_tsum, Complex.ofReal_tsum]
  have e : ∑' ρ : C, (zeroMult (ρ : ℂ) : ℂ) * paperFT (kW P Q η) (gammaOf ρ)
      = Zeta23.EF.literatureRHS (kW P Q η) := hEF
  rw [Zeta23.EF.literatureRHS, hP] at e
  generalize (∫ r : ℝ, paperFT (kW P Q η) r * (Zeta23.EF.gammaBracket r : ℂ)) = G at e ⊢
  generalize (∑' ρ : C, (zeroMult (ρ : ℂ) : ℂ) * paperFT (kW P Q η) (gammaOf ρ)) = Z at e ⊢
  linear_combination e

/-- For `L + p ≥ 1/2`: `kW(u) = e^{L/2} g(u − L)`. -/
lemma kW_eq {p q L : ℝ} (hη : 0 < η) (hpq : p ≤ q) (hp : 1 / 2 ≤ L + p) (u : ℝ) :
    kW (L + p) (L + q) η u = ((Real.exp (L / 2) : ℝ) : ℂ) * gC p q η (u - L) := by
  unfold kW k gC gw
  rw [← Complex.ofReal_sub, ← Complex.ofReal_mul]
  congr 1
  have hB : VonKoch.Q (L + q) η u - VonKoch.Q (L + p) η u = Bw p q η (u - L) := by
    unfold VonKoch.Q Bw
    rw [show u - (L + p) = u - L - p by ring, show u - (L + q) = u - L - q by ring]
    ring
  have e : F (L + q) η u - F (L + p) η u
      = E u * VonKoch.P u * (VonKoch.Q (L + q) η u - VonKoch.Q (L + p) η u) := by
    unfold F; ring
  rw [e, hB]
  by_cases hb : Bw p q η (u - L) = 0
  · rw [hb]; ring
  · have hm : u - L ∈ Ioo p (q + η) := by
      by_contra h; exact hb (Bw_eq_zero hη hpq h)
    rw [P_eq_one (by linarith [hm.1]), E,
      show Real.exp (u / 2) = Real.exp (L / 2) * Real.exp ((u - L) / 2) by
        rw [← Real.exp_add]; ring_nf]
    ring

lemma paperFT_kW {p q L : ℝ} (hη : 0 < η) (hpq : p ≤ q) (hp : 1 / 2 ≤ L + p) (z : ℂ) :
    paperFT (kW (L + p) (L + q) η) z
      = ((Real.exp (L / 2) : ℝ) : ℂ) * cexp (I * z * L) * paperFT (gC p q η) z := by
  have e : kW (L + p) (L + q) η = fun u => ((Real.exp (L / 2) : ℝ) : ℂ) * gC p q η (u - L) :=
    funext (kW_eq hη hpq hp)
  rw [e, paperFT_shift]

end kernel

end LeanClassics.Selberg
