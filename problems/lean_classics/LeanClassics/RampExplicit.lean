/-
**Explicit derivative bounds for Mathlib's smooth transition.** `|s′(u)| ≤ 960` and `|s″(u)| ≤ 960` for
every real `u`, where `s = Real.smoothTransition`. This is the numeral behind `VonKoch.exists_ramp_bound`'s `∃ c`.

Proof. On `(0, 1)`, `s = p/(p + q)` with `p = e^{−1/x}`, `q = e^{−1/(1−x)}`. Then
`s′ = T w` and `s″ = s′(1 − 2s) w + T w′`, where `T = s(1 − s) = pq/(p+q)²`, `w = x⁻² + (1−x)⁻²`.
For `x ≤ 1/2`: `q ≥ e^{−2}` so `T ≤ s ≤ p/q ≤ 8p`, and `p · x^{−k} ≤ k!` (from `yᵏ/k! ≤ eʸ`, `y = 1/x`).
With `y = 1/x ≥ 2 ≥ 1/(1−x) = z`: `T w ≤ 8p · 2y² ≤ 32`, `T w² ≤ 8p · 4y⁴ ≤ 768`, `T |w′| ≤ 8p · 4y³ ≤ 192`.
`x ≥ 1/2` is the same with `p ↔ q`. Outside `[0, 1]` both derivatives vanish (`VonKoch.s1_eq_zero`'s
argument), and at the end points the bound passes to the closure by continuity.
-/
import Mathlib

open Real Set Filter Topology

noncomputable section

namespace LeanClassics.RampExplicit

local notation "sT" => Real.smoothTransition

/-- The explicit ramp constant. -/
def rampC : ℝ := 960

/-! ### Elementary bounds -/

lemma exp_two_le_eight : Real.exp 2 ≤ 8 := by
  have h := Real.exp_one_lt_d9
  have e : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
  rw [e]; nlinarith [Real.exp_pos 1]

/-- `e^{−y} yᵏ ≤ k!` for `y ≥ 0`. -/
lemma exp_neg_mul_pow_le (k : ℕ) {y : ℝ} (hy : 0 ≤ y) :
    Real.exp (-y) * y ^ k ≤ (k.factorial : ℝ) := by
  have h := Real.pow_div_factorial_le_exp y hy k
  have hf : (0 : ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
  rw [div_le_iff₀ hf] at h
  have he : Real.exp (-y) * Real.exp y = 1 := by rw [← Real.exp_add]; simp
  calc Real.exp (-y) * y ^ k ≤ Real.exp (-y) * (Real.exp y * k.factorial) :=
        mul_le_mul_of_nonneg_left h (Real.exp_pos _).le
    _ = k.factorial := by rw [← mul_assoc, he, one_mul]

/-- The symmetric core estimate. `P = e^{−y}`, `T ≤ 8P`, `y ≥ 2`, `0 < z ≤ 2`. -/
lemma core {T y z : ℝ} (hT0 : 0 ≤ T) (hT : T ≤ 8 * Real.exp (-y)) (hy : 2 ≤ y) (hz0 : 0 < z)
    (hz : z ≤ 2) :
    T * (y ^ 2 + z ^ 2) ≤ 32 ∧ T * (y ^ 2 + z ^ 2) ^ 2 ≤ 768 ∧ T * (2 * y ^ 3 + 2 * z ^ 3) ≤ 192 := by
  have hy0 : 0 ≤ y := by linarith
  have h2 := exp_neg_mul_pow_le 2 hy0
  have h3 := exp_neg_mul_pow_le 3 hy0
  have h4 := exp_neg_mul_pow_le 4 hy0
  norm_num [Nat.factorial] at h2 h3 h4
  have hP := Real.exp_pos (-y)
  have hz2 : z ^ 2 ≤ y ^ 2 := by nlinarith
  have hz3 : z ^ 3 ≤ y ^ 3 := by
    have : z ≤ y := by linarith
    exact pow_le_pow_left₀ hz0.le this 3
  refine ⟨?_, ?_, ?_⟩
  · calc T * (y ^ 2 + z ^ 2) ≤ (8 * Real.exp (-y)) * (2 * y ^ 2) :=
          mul_le_mul hT (by linarith) (by positivity) (by positivity)
      _ = 16 * (Real.exp (-y) * y ^ 2) := by ring
      _ ≤ 32 := by linarith
  · have hw : (y ^ 2 + z ^ 2) ^ 2 ≤ 4 * y ^ 4 := by nlinarith [sq_nonneg z]
    calc T * (y ^ 2 + z ^ 2) ^ 2 ≤ (8 * Real.exp (-y)) * (4 * y ^ 4) :=
          mul_le_mul hT hw (by positivity) (by positivity)
      _ = 32 * (Real.exp (-y) * y ^ 4) := by ring
      _ ≤ 768 := by linarith
  · calc T * (2 * y ^ 3 + 2 * z ^ 3) ≤ (8 * Real.exp (-y)) * (4 * y ^ 3) :=
          mul_le_mul hT (by linarith) (by positivity) (by positivity)
      _ = 32 * (Real.exp (-y) * y ^ 3) := by ring
      _ ≤ 192 := by linarith

/-! ### The explicit formula on (0, 1) -/

def p (x : ℝ) : ℝ := Real.exp (-x⁻¹)
def q (x : ℝ) : ℝ := Real.exp (-(1 - x)⁻¹)
def S (x : ℝ) : ℝ := p x / (p x + q x)
def w (x : ℝ) : ℝ := (x ^ 2)⁻¹ + ((1 - x) ^ 2)⁻¹
def w' (x : ℝ) : ℝ := -(2 * x) / (x ^ 2) ^ 2 + 2 * (1 - x) / ((1 - x) ^ 2) ^ 2
def D1 (x : ℝ) : ℝ := S x * (1 - S x) * w x
def D2 (x : ℝ) : ℝ := D1 x * (1 - 2 * S x) * w x + S x * (1 - S x) * w' x

lemma p_pos (x : ℝ) : 0 < p x := Real.exp_pos _
lemma q_pos (x : ℝ) : 0 < q x := Real.exp_pos _

lemma sT_eq_S {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) : sT x = S x := by
  have h0 : ¬ x ≤ 0 := not_le.mpr hx.1
  have h1 : ¬ 1 - x ≤ 0 := not_le.mpr (by linarith [hx.2])
  simp [Real.smoothTransition, expNegInvGlue, h0, h1, S, p, q]

lemma hasDerivAt_p {x : ℝ} (hx : x ≠ 0) : HasDerivAt p (p x * (x ^ 2)⁻¹) x := by
  have h := (hasDerivAt_inv hx).neg.exp
  have e : p x * (x ^ 2)⁻¹ = Real.exp ((-fun y : ℝ => y⁻¹) x) * - -(x ^ 2)⁻¹ := by simp [p]
  rw [e]; exact h

lemma hasDerivAt_q {x : ℝ} (hx : 1 - x ≠ 0) : HasDerivAt q (-(q x * ((1 - x) ^ 2)⁻¹)) x := by
  have hl : HasDerivAt (fun y : ℝ => 1 - y) (-1) x := by
    simpa using (hasDerivAt_id x).const_sub 1
  have h : HasDerivAt (fun y : ℝ => -(1 - y)⁻¹) (-((1 - x) ^ 2)⁻¹) x := by
    have := (hl.inv hx).neg
    convert this using 1
    · field_simp
  show HasDerivAt (fun y : ℝ => Real.exp (-(1 - y)⁻¹)) (-(Real.exp (-(1 - x)⁻¹) * ((1 - x) ^ 2)⁻¹)) x
  convert h.exp using 1
  ring

lemma hasDerivAt_S {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) : HasDerivAt S (D1 x) x := by
  have hx0 : x ≠ 0 := hx.1.ne'
  have hx1 : 1 - x ≠ 0 := by linarith [hx.2]
  have hpq : p x + q x ≠ 0 := (add_pos (p_pos x) (q_pos x)).ne'
  have h := (hasDerivAt_p hx0).div ((hasDerivAt_p hx0).add (hasDerivAt_q hx1)) hpq
  refine h.congr_deriv ?_
  have hp := p_pos x; have hq := q_pos x
  have hx1' : (1 - x) ≠ 0 := hx1
  simp only [D1, S, w, Pi.add_apply]
  field_simp
  ring

lemma hasDerivAt_w {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) : HasDerivAt w (w' x) x := by
  have hx0 : x ^ 2 ≠ 0 := pow_ne_zero 2 hx.1.ne'
  have hx1 : (1 - x) ^ 2 ≠ 0 := pow_ne_zero 2 (by linarith [hx.2])
  have ha : HasDerivAt (fun y : ℝ => y ^ 2) (2 * x) x := by
    simpa using hasDerivAt_pow 2 x
  have hb : HasDerivAt (fun y : ℝ => (1 - y) ^ 2) (-(2 * (1 - x))) x := by
    have hl : HasDerivAt (fun y : ℝ => 1 - y) (-1) x := by
      simpa using (hasDerivAt_id x).const_sub 1
    have := hl.pow 2
    convert this using 1
    simp
  have h := (ha.inv hx0).add (hb.inv hx1)
  have hfun : w = (fun y : ℝ => y ^ 2)⁻¹ + (fun y : ℝ => (1 - y) ^ 2)⁻¹ := by
    funext y; simp [w]
  rw [hfun]
  refine h.congr_deriv ?_
  simp only [w']
  ring

lemma hasDerivAt_D1 {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) : HasDerivAt D1 (D2 x) x := by
  have hS := hasDerivAt_S hx
  have h := ((hS.mul (hS.const_sub 1)).mul (hasDerivAt_w hx))
  have hfun : D1 = (S * fun y => 1 - S y) * w := by
    funext y; simp [D1]
  rw [hfun]
  refine h.congr_deriv ?_
  simp only [D2, D1, Pi.mul_apply]
  ring

lemma deriv_sT_eq {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) : deriv sT x = D1 x := by
  have hev : sT =ᶠ[𝓝 x] S := by
    filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy using sT_eq_S hy
  rw [hev.deriv_eq, (hasDerivAt_S hx).deriv]

lemma deriv2_sT_eq {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) : deriv (deriv sT) x = D2 x := by
  have hev : deriv sT =ᶠ[𝓝 x] D1 := by
    filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy using deriv_sT_eq hy
  rw [hev.deriv_eq, (hasDerivAt_D1 hx).deriv]

/-! ### Bounds on (0, 1) -/

lemma S_mem (x : ℝ) : 0 ≤ S x ∧ S x ≤ 1 := by
  have hp := p_pos x; have hq := q_pos x
  refine ⟨by unfold S; positivity, ?_⟩
  unfold S; rw [div_le_one (by positivity)]; linarith

lemma T_le_left {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) (hh : x ≤ 1 / 2) :
    S x * (1 - S x) ≤ 8 * Real.exp (-(x⁻¹)) := by
  obtain ⟨h0, h1⟩ := S_mem x
  have hp := p_pos x; have hq := q_pos x
  have hq2 : Real.exp (-2) ≤ q x := by
    unfold q; apply Real.exp_le_exp.mpr
    have h1x : 1 / 2 ≤ 1 - x := by linarith
    have : (1 - x)⁻¹ ≤ 2 := by
      rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
    linarith
  have hSle : S x ≤ p x / q x := by
    unfold S; exact div_le_div_of_nonneg_left hp.le hq (by linarith)
  have he : 1 / q x ≤ 8 := by
    rw [div_le_iff₀ hq]
    have := exp_two_le_eight
    have e2 : Real.exp 2 * Real.exp (-2) = 1 := by rw [← Real.exp_add]; simp
    nlinarith [Real.exp_pos 2, Real.exp_pos (-2)]
  calc S x * (1 - S x) ≤ S x * 1 := mul_le_mul_of_nonneg_left (by linarith) h0
    _ ≤ p x / q x := by rw [mul_one]; exact hSle
    _ = p x * (1 / q x) := by ring
    _ ≤ p x * 8 := mul_le_mul_of_nonneg_left he hp.le
    _ = 8 * Real.exp (-(x⁻¹)) := by unfold p; ring

lemma T_le_right {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) (hh : 1 / 2 ≤ x) :
    S x * (1 - S x) ≤ 8 * Real.exp (-((1 - x)⁻¹)) := by
  obtain ⟨h0, h1⟩ := S_mem x
  have hp := p_pos x; have hq := q_pos x
  have hp2 : Real.exp (-2) ≤ p x := by
    unfold p; apply Real.exp_le_exp.mpr
    have : x⁻¹ ≤ 2 := by
      rw [inv_le_comm₀ (by linarith [hx.1]) (by norm_num)]; linarith
    linarith
  have h1S : 1 - S x = q x / (p x + q x) := by
    unfold S; field_simp; ring
  have hSle : 1 - S x ≤ q x / p x := by
    rw [h1S]; exact div_le_div_of_nonneg_left hq.le hp (by linarith)
  have he : 1 / p x ≤ 8 := by
    rw [div_le_iff₀ hp]
    have := exp_two_le_eight
    have e2 : Real.exp 2 * Real.exp (-2) = 1 := by rw [← Real.exp_add]; simp
    nlinarith [Real.exp_pos 2, Real.exp_pos (-2)]
  calc S x * (1 - S x) ≤ 1 * (1 - S x) := mul_le_mul_of_nonneg_right h1 (by linarith)
    _ ≤ q x / p x := by rw [one_mul]; exact hSle
    _ = q x * (1 / p x) := by ring
    _ ≤ q x * 8 := mul_le_mul_of_nonneg_left he hq.le
    _ = 8 * Real.exp (-((1 - x)⁻¹)) := by unfold q; ring

lemma bounds_Ioo {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    S x * (1 - S x) * w x ≤ 32 ∧ S x * (1 - S x) * w x ^ 2 ≤ 768 ∧
      S x * (1 - S x) * |w' x| ≤ 192 := by
  obtain ⟨h0, h1⟩ := S_mem x
  have hT0 : 0 ≤ S x * (1 - S x) := mul_nonneg h0 (by linarith)
  have hx0 := hx.1
  have hx1 : 0 < 1 - x := by linarith [hx.2]
  set y := x⁻¹ with hy
  set z := (1 - x)⁻¹ with hz
  have hw : w x = y ^ 2 + z ^ 2 := by simp [w, hy, hz, inv_pow]
  have hw' : |w' x| ≤ 2 * y ^ 3 + 2 * z ^ 3 := by
    have e : w' x = -(2 * y ^ 3) + 2 * z ^ 3 := by
      simp only [w', hy, hz]; field_simp
    rw [e]
    have : 0 < y := by positivity
    have : 0 < z := by positivity
    rw [abs_le]; constructor <;> nlinarith [pow_pos ‹0 < y› 3, pow_pos ‹0 < z› 3]
  have hy0 : 0 < y := by positivity
  have hz0 : 0 < z := by positivity
  rcases le_total x (1 / 2) with hh | hh
  · have hT := T_le_left hx hh
    have hy2 : 2 ≤ y := by rw [hy, le_inv_comm₀ (by norm_num) hx0]; linarith
    have hz2 : z ≤ 2 := by rw [hz, inv_le_comm₀ hx1 (by norm_num)]; linarith
    obtain ⟨a1, a2, a3⟩ := core hT0 hT hy2 hz0 hz2
    refine ⟨by rw [hw]; exact a1, by rw [hw]; exact a2, ?_⟩
    exact (mul_le_mul_of_nonneg_left hw' hT0).trans a3
  · have hT := T_le_right hx hh
    have hz2 : 2 ≤ z := by rw [hz, le_inv_comm₀ (by norm_num) hx1]; linarith
    have hy2 : y ≤ 2 := by rw [hy, inv_le_comm₀ hx0 (by norm_num)]; linarith
    obtain ⟨a1, a2, a3⟩ := core hT0 hT hz2 hy0 hy2
    have e1 : y ^ 2 + z ^ 2 = z ^ 2 + y ^ 2 := by ring
    have e3 : 2 * y ^ 3 + 2 * z ^ 3 = 2 * z ^ 3 + 2 * y ^ 3 := by ring
    refine ⟨by rw [hw, e1]; exact a1, by rw [hw, e1]; exact a2, ?_⟩
    exact (mul_le_mul_of_nonneg_left hw' hT0).trans (by rw [e3]; exact a3)

lemma abs_D1_le {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) : |D1 x| ≤ 32 := by
  obtain ⟨h0, h1⟩ := S_mem x
  obtain ⟨a1, -, -⟩ := bounds_Ioo hx
  have hw0 : 0 ≤ w x := by unfold w; positivity
  have : 0 ≤ D1 x := by unfold D1; exact mul_nonneg (mul_nonneg h0 (by linarith)) hw0
  rw [abs_of_nonneg this]; exact a1

lemma abs_D2_le {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) : |D2 x| ≤ 960 := by
  obtain ⟨h0, h1⟩ := S_mem x
  obtain ⟨-, a2, a3⟩ := bounds_Ioo hx
  have hT0 : 0 ≤ S x * (1 - S x) := mul_nonneg h0 (by linarith)
  have hw0 : 0 ≤ w x := by unfold w; positivity
  have h12 : |1 - 2 * S x| ≤ 1 := by rw [abs_le]; constructor <;> linarith
  have e : |D1 x * (1 - 2 * S x) * w x| ≤ S x * (1 - S x) * w x ^ 2 := by
    rw [abs_mul, abs_mul, D1, abs_of_nonneg (mul_nonneg hT0 hw0), abs_of_nonneg hw0]
    have := mul_le_mul_of_nonneg_left h12 (mul_nonneg hT0 hw0)
    nlinarith
  have f : |S x * (1 - S x) * w' x| ≤ S x * (1 - S x) * |w' x| := by
    rw [abs_mul, abs_of_nonneg hT0]
  unfold D2
  calc |D1 x * (1 - 2 * S x) * w x + S x * (1 - S x) * w' x|
      ≤ |D1 x * (1 - 2 * S x) * w x| + |S x * (1 - S x) * w' x| := abs_add_le _ _
    _ ≤ 768 + 192 := by linarith
    _ = 960 := by norm_num

/-! ### Everywhere -/

lemma sT_contDiff : ContDiff ℝ 3 sT := Real.smoothTransition.contDiff

lemma deriv_sT_continuous : Continuous (deriv sT) :=
  (sT_contDiff.continuous_deriv (by norm_num))

lemma deriv2_sT_continuous : Continuous (deriv (deriv sT)) := by
  have h : ContDiff ℝ 2 (deriv sT) := sT_contDiff.deriv'
  exact h.continuous_deriv (by norm_num)

lemma sT_eventually_const {u : ℝ} (hu : u ∉ Icc (0 : ℝ) 1) :
    ∃ c : ℝ, sT =ᶠ[𝓝 u] fun _ => c := by
  rcases not_and_or.mp hu with h | h
  · refine ⟨0, ?_⟩
    filter_upwards [Iio_mem_nhds (lt_of_not_ge h)] with v hv
    exact Real.smoothTransition.zero_of_nonpos hv.le
  · refine ⟨1, ?_⟩
    filter_upwards [Ioi_mem_nhds (lt_of_not_ge h)] with v hv
    exact Real.smoothTransition.one_of_one_le hv.le

lemma deriv_eq_zero_out {u : ℝ} (hu : u ∉ Icc (0 : ℝ) 1) : deriv sT u = 0 := by
  obtain ⟨c, hc⟩ := sT_eventually_const hu
  rw [hc.deriv_eq, deriv_const]

lemma deriv2_eq_zero_out {u : ℝ} (hu : u ∉ Icc (0 : ℝ) 1) : deriv (deriv sT) u = 0 := by
  have hopen : IsOpen (Icc (0 : ℝ) 1)ᶜ := isClosed_Icc.isOpen_compl
  have : deriv sT =ᶠ[𝓝 u] fun _ => 0 := by
    filter_upwards [hopen.mem_nhds hu] with v hv using deriv_eq_zero_out hv
  rw [this.deriv_eq, deriv_const]

/-- Pass a bound from `(0, 1)` and the outside to every point, by continuity. -/
lemma bound_everywhere {f : ℝ → ℝ} (hf : Continuous f) {M : ℝ} (hM : 0 ≤ M)
    (hin : ∀ x ∈ Ioo (0 : ℝ) 1, |f x| ≤ M) (hout : ∀ u ∉ Icc (0 : ℝ) 1, f u = 0) (u : ℝ) :
    |f u| ≤ M := by
  by_cases hu : u ∈ Icc (0 : ℝ) 1
  · have hcl : IsClosed {x : ℝ | |f x| ≤ M} :=
      isClosed_le (continuous_abs.comp hf) continuous_const
    have hsub : Ioo (0 : ℝ) 1 ⊆ {x : ℝ | |f x| ≤ M} := fun x hx => hin x hx
    have := hcl.closure_subset_iff.2 hsub
    rw [closure_Ioo zero_ne_one] at this
    exact this hu
  · rw [hout u hu, abs_zero]; exact hM

/-- **The explicit ramp bound**: `|s′| ≤ 960` and `|s″| ≤ 960` everywhere. -/
theorem ramp_bound_explicit : 1 ≤ rampC ∧ ∀ u : ℝ, |deriv sT u| ≤ rampC ∧
    |deriv (deriv sT) u| ≤ rampC := by
  refine ⟨by norm_num [rampC], fun u => ⟨?_, ?_⟩⟩
  · refine bound_everywhere deriv_sT_continuous (by norm_num [rampC]) (fun x hx => ?_)
      (fun v hv => deriv_eq_zero_out hv) u
    rw [deriv_sT_eq hx]; exact (abs_D1_le hx).trans (by norm_num [rampC])
  · refine bound_everywhere deriv2_sT_continuous (by norm_num [rampC]) (fun x hx => ?_)
      (fun v hv => deriv2_eq_zero_out hv) u
    rw [deriv2_sT_eq hx, rampC]; exact abs_D2_le hx

end LeanClassics.RampExplicit
