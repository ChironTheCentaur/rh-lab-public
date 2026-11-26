/-
**De Bruijn's strip theorem at a general time** (de Bruijn 1950, Thm 13; Polymath15, Res. Math. Sci. 6 (2019),
Lemma 2.4 form). Discharges the named Prop `HeatFlow.Lambda.DeBruijnStripFlow` of R3b.

If every zero of `H_{t₀}` has `(Im w)² ≤ D`, then for `t ≥ t₀` every zero of `H_t` has
`(Im w)² ≤ max (D − 2(t − t₀)) 0`.

Proof: the argument of `Bound.lean` / `StripBound.lean`, run on the kernel `e^{t₀u²} Φ(u)` instead of `Φ(u)`,
with the endpoint step (`NormMonoIm`, which only gives real zeros) replaced by Hurwitz's theorem (which keeps any
closed zero set, here the strip):

* `Gt t₀ a k z = ∫_0^∞ cosh(au)^k e^{t₀u²} Φ(u) cos(zu) du`; `Gt t₀ a 0 = H_{t₀}` and
  `Gt t₀ a (k+1) z = (Gt t₀ a k (z+ia) + Gt t₀ a k (z−ia))/2`, so the strip lemma `strip_step` gives: every
  non-real zero of `Gt t₀ a k` has `(Im z)² ≤ D − k a²` (`Gt_zeros_of_strip`).
* With `a = √(2s/n)`, `k = n`: zeros of `Gt t₀ a n` are real or have `(Im z)² ≤ D − 2s`, and
  `cosh(au)^n → e^{su²}` (`StripBound.tendsto_cosh_pow_of_nonneg`), dominated by `e^{su²}`; with `|Im z| ≤ M` and
  `master_bound`, `Gt t₀ a n → H_{t₀+s}` locally uniformly on `ℂ` (`tendstoLocallyUniformly_Gt`).
* `Hurwitz.zero_mem_of_tendstoLocallyUniformlyOn` (problems/hurwitz) with the closed set
  `{w | Im w = 0 ∨ (Im w)² ≤ D − 2s}` and `H_{t₀+s}(0) ≠ 0` (`H_zero_ne_zero`).

No hypothesis on `t₀` or `D` is needed. This is a formalisation of a 1950 theorem, not a new result.
-/
import DbnConverse.HeatFlowLambda

open Complex Filter Topology Set MeasureTheory DeBruijnNewman
open scoped ComplexConjugate

noncomputable section

namespace DbnConverse.HeatFlow.StripFlow

open DbnConverse

/-- `Gt t₀ a k z = ∫_0^∞ cosh(au)^k e^{t₀u²} Φ(u) cos(zu) du`. -/
def Gt (t₀ a : ℝ) (k : ℕ) (z : ℂ) : ℂ :=
  ∫ u in Ioi (0 : ℝ), ((Real.cosh (a * u) ^ k * (Real.exp (t₀ * u ^ 2) * Φ u) : ℝ) : ℂ) *
    Complex.cos (z * u)

lemma continuous_integrand_Gt (t₀ a : ℝ) (k : ℕ) (z : ℂ) :
    Continuous fun u : ℝ =>
      ((Real.cosh (a * u) ^ k * (Real.exp (t₀ * u ^ 2) * Φ u) : ℝ) : ℂ) * Complex.cos (z * u) := by
  have := continuous_Φ; fun_prop

lemma integrand_Gt_bound (t₀ a : ℝ) (k : ℕ) (z : ℂ) (u : ℝ) :
    ‖((Real.cosh (a * u) ^ k * (Real.exp (t₀ * u ^ 2) * Φ u) : ℝ) : ℂ) * Complex.cos (z * u)‖ ≤
      480 * Real.exp ((t₀ + 2) ^ 2 / 64 + (k * |a| + |z.im|) ^ 2 / 4) * Real.exp (-1 * u ^ 2) := by
  have hm := master_bound t₀ (k * |a| + |z.im|) u
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_mul,
    abs_of_nonneg (pow_nonneg (Real.cosh_pos _).le _), abs_of_pos (Real.exp_pos _)]
  have hc := norm_cos_le (z * u)
  rw [abs_im_mul_ofReal] at hc
  have hch : Real.cosh (a * u) ^ k ≤ Real.exp (k * |a| * |u|) := by
    calc Real.cosh (a * u) ^ k ≤ Real.exp |a * u| ^ k :=
          pow_le_pow_left₀ (Real.cosh_pos _).le (cosh_le_exp_abs _) k
      _ = Real.exp (k * |a| * |u|) := by rw [← Real.exp_nat_mul, abs_mul]; ring_nf
  calc Real.cosh (a * u) ^ k * (Real.exp (t₀ * u ^ 2) * |Φ u|) * ‖Complex.cos (z * u)‖
      ≤ Real.exp (k * |a| * |u|) * (Real.exp (t₀ * u ^ 2) * |Φ u|) * Real.exp (|z.im| * |u|) :=
        mul_le_mul (mul_le_mul_of_nonneg_right hch (by positivity)) hc (norm_nonneg _)
          (by positivity)
    _ = Real.exp (t₀ * u ^ 2) * Real.exp ((k * |a| + |z.im|) * |u|) * |Φ u| := by
        rw [add_mul, Real.exp_add]; ring
    _ ≤ _ := hm

lemma integrable_Gt (t₀ a : ℝ) (k : ℕ) (z : ℂ) :
    Integrable fun u : ℝ =>
      ((Real.cosh (a * u) ^ k * (Real.exp (t₀ * u ^ 2) * Φ u) : ℝ) : ℂ) * Complex.cos (z * u) :=
  (integrable_gauss _).mono' (continuous_integrand_Gt t₀ a k z).aestronglyMeasurable
    (Eventually.of_forall (integrand_Gt_bound t₀ a k z))

lemma Gt_zero_eq (t₀ a : ℝ) : Gt t₀ a 0 = H t₀ := by
  funext z; unfold Gt H; simp

/-- **The averaging step**: `Gt t₀ a (k+1) z = (Gt t₀ a k (z + ia) + Gt t₀ a k (z − ia))/2`. -/
lemma Gt_succ (t₀ a : ℝ) (k : ℕ) (z : ℂ) :
    Gt t₀ a (k + 1) z = (Gt t₀ a k (z + a * I) + Gt t₀ a k (z - a * I)) / 2 := by
  unfold Gt
  rw [← integral_add (integrable_Gt t₀ a k _).integrableOn (integrable_Gt t₀ a k _).integrableOn,
    ← integral_div]
  congr 1 with u
  have e : Complex.cos ((z + a * I) * u) + Complex.cos ((z - a * I) * u) =
      2 * Complex.cos (z * u) * Complex.cosh (a * u) := by
    rw [show (z + a * I) * u = z * u + (a * u) * I by ring,
      show (z - a * I) * u = z * u - (a * u) * I by ring, Complex.cos_add, Complex.cos_sub,
      Complex.cos_mul_I]
    ring
  simp only [ofReal_mul, ofReal_pow, ofReal_cosh, ofReal_exp]
  linear_combination
    (-(Complex.cosh (a * u)) ^ k * (Complex.exp (t₀ * u ^ 2) * (Φ u : ℂ)) / 2) * e

lemma Gt_neg (t₀ a : ℝ) (k : ℕ) (z : ℂ) : Gt t₀ a k (-z) = Gt t₀ a k z := by
  unfold Gt; congr 1 with u; rw [neg_mul, Complex.cos_neg]

lemma Gt_conj (t₀ a : ℝ) (k : ℕ) (z : ℂ) : Gt t₀ a k (conj z) = conj (Gt t₀ a k z) := by
  unfold Gt
  rw [← integral_conj]
  congr 1 with u
  rw [map_mul, Complex.conj_ofReal, ← Complex.cos_conj, map_mul, Complex.conj_ofReal]

lemma differentiable_Gt (t₀ a : ℝ) (k : ℕ) : Differentiable ℂ (Gt t₀ a k) := by
  induction k with
  | zero => rw [Gt_zero_eq]; exact differentiable_H t₀
  | succ k ih =>
    rw [show Gt t₀ a (k + 1) = fun z => (Gt t₀ a k (z + a * I) + Gt t₀ a k (z - a * I)) / 2 from
      funext (Gt_succ t₀ a k)]
    exact ((ih.comp (differentiable_id.add_const _)).add
      (ih.comp (differentiable_id.sub_const _))).div_const 2

lemma Gt_zero_eq_ofReal (t₀ a : ℝ) (k : ℕ) :
    Gt t₀ a k 0 =
      ((∫ u in Ioi (0 : ℝ), Real.cosh (a * u) ^ k * (Real.exp (t₀ * u ^ 2) * Φ u) : ℝ) : ℂ) := by
  unfold Gt
  simp only [zero_mul, Complex.cos_zero, mul_one]
  exact integral_ofReal

lemma integral_Gt_zero_pos (t₀ a : ℝ) (k : ℕ) :
    0 < ∫ u in Ioi (0 : ℝ), Real.cosh (a * u) ^ k * (Real.exp (t₀ * u ^ 2) * Φ u) := by
  have hint : IntegrableOn
      (fun u : ℝ => Real.cosh (a * u) ^ k * (Real.exp (t₀ * u ^ 2) * Φ u)) (Ioi 0) := by
    have h := (integrable_Gt t₀ a k 0).re
    simp only [zero_mul, Complex.cos_zero, mul_one] at h
    exact h.integrableOn
  have hpos : ∀ u : ℝ, 0 < u → 0 < Real.cosh (a * u) ^ k * (Real.exp (t₀ * u ^ 2) * Φ u) :=
    fun u hu => mul_pos (pow_pos (Real.cosh_pos _) _)
      (mul_pos (Real.exp_pos _) (DeBruijnNewman.Φ_pos hu.le))
  have hnn : 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))]
      fun u : ℝ => Real.cosh (a * u) ^ k * (Real.exp (t₀ * u ^ 2) * Φ u) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    exact (hpos u hu).le
  rw [setIntegral_pos_iff_support_of_nonneg_ae hnn hint]
  have hsub : Ioi (0 : ℝ) ⊆ Function.support
      (fun u : ℝ => Real.cosh (a * u) ^ k * (Real.exp (t₀ * u ^ 2) * Φ u)) ∩ Ioi 0 :=
    fun u hu => ⟨(hpos u hu).ne', hu⟩
  refine lt_of_lt_of_le ?_ (measure_mono hsub)
  rw [Real.volume_Ioi]
  exact ENNReal.zero_lt_top

lemma Gt_zero_ne (t₀ a : ℝ) (k : ℕ) : Gt t₀ a k 0 ≠ 0 := by
  rw [Gt_zero_eq_ofReal]; exact_mod_cast (integral_Gt_zero_pos t₀ a k).ne'

/-- Growth: each `Gt t₀ a k` has order `< 2`. -/
lemma norm_Gt_le (t₀ a : ℝ) (k : ℕ) :
    ∃ K > 0, ∀ z : ℂ, ‖Gt t₀ a k z‖ ≤ Real.exp (K * (1 + ‖z‖ ^ 2) ^ (3 / 4 : ℝ)) := by
  induction k with
  | zero => rw [Gt_zero_eq]; exact LaguerrePolya.norm_H_le t₀
  | succ k ih =>
    obtain ⟨K, hK, hb⟩ := ih
    refine ⟨K * (2 + 2 * a ^ 2) ^ (3 / 4 : ℝ), by positivity, fun z => ?_⟩
    have hs : ∀ c : ℂ, ‖c‖ = |a| → ‖Gt t₀ a k (z + c)‖ ≤
        Real.exp (K * (2 + 2 * a ^ 2) ^ (3 / 4 : ℝ) * (1 + ‖z‖ ^ 2) ^ (3 / 4 : ℝ)) := by
      intro c hc
      refine (hb _).trans (Real.exp_le_exp.mpr ?_)
      have h1 : 1 + ‖z + c‖ ^ 2 ≤ (2 + 2 * a ^ 2) * (1 + ‖z‖ ^ 2) := by
        have h := norm_add_le z c
        rw [hc] at h
        have h2 : ‖z + c‖ ^ 2 ≤ (‖z‖ + |a|) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h 2
        nlinarith [sq_abs a, norm_nonneg z, abs_nonneg a, sq_nonneg (‖z‖ - |a|)]
      calc K * (1 + ‖z + c‖ ^ 2) ^ (3 / 4 : ℝ)
          ≤ K * ((2 + 2 * a ^ 2) * (1 + ‖z‖ ^ 2)) ^ (3 / 4 : ℝ) :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) h1 (by norm_num)) hK.le
        _ = _ := by rw [Real.mul_rpow (by positivity) (by positivity)]; ring
    have hnorm : ‖(a : ℂ) * I‖ = |a| := by simp
    have hnorm' : ‖-((a : ℂ) * I)‖ = |a| := by rw [norm_neg, hnorm]
    rw [Gt_succ, norm_div, Complex.norm_ofNat, sub_eq_add_neg]
    have := norm_add_le (Gt t₀ a k (z + a * I)) (Gt t₀ a k (z + -(a * I)))
    have h1 := hs _ hnorm
    have h2 := hs _ hnorm'
    linarith

/-- **The strip shrinks**: if every zero of `H_{t₀}` has `(Im w)² ≤ D`, every non-real zero of `Gt t₀ a k`
has `(Im z)² ≤ D − k a²`. -/
lemma Gt_zeros_of_strip {t₀ D a : ℝ} (ha : 0 < a) (hH : ∀ w, H t₀ w = 0 → w.im ^ 2 ≤ D) (k : ℕ) :
    ∀ w, Gt t₀ a k w = 0 → w.im = 0 ∨ w.im ^ 2 ≤ D - k * a ^ 2 := by
  induction k with
  | zero => intro w h; rw [Gt_zero_eq] at h; right; simpa using hH w h
  | succ k ih =>
    intro w h
    obtain ⟨K, hK, hb⟩ := norm_Gt_le t₀ a k
    rw [Gt_succ, div_eq_zero_iff] at h
    have h' := h.resolve_right two_ne_zero
    rcases strip_step (differentiable_Gt t₀ a k) (Gt_neg t₀ a k) (Gt_conj t₀ a k) hK (by norm_num)
      (by norm_num) hb (Gt_zero_ne t₀ a k) ha ih w h' with h1 | h1
    · exact Or.inl h1
    · right; push_cast; linarith

/-- With `a = √(E/n)`, `n ≥ 1`, `E > 0`: every non-real zero of `Gt t₀ a n` has `(Im z)² ≤ D − E`. -/
lemma Gt_zeros_sqrt {t₀ D E : ℝ} (hE : 0 < E) (hH : ∀ w, H t₀ w = 0 → w.im ^ 2 ≤ D)
    {n : ℕ} (hn : 1 ≤ n) :
    ∀ w, Gt t₀ (Real.sqrt (E / n)) n w = 0 → w.im = 0 ∨ w.im ^ 2 ≤ D - E := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hEn : 0 < E / n := div_pos hE hn0
  intro w h
  have e : (n : ℝ) * Real.sqrt (E / n) ^ 2 = E := by
    rw [Real.sq_sqrt hEn.le]; field_simp
  have h' := Gt_zeros_of_strip (Real.sqrt_pos.mpr hEn) hH n w h
  rwa [e] at h'

/-! ### Convergence to `H_{t₀ + E/2}` -/

/-- Domination of `|cosh(√(E/n)u)^n e^{t₀u²} − e^{(t₀+E/2)u²}| |Φ(u)| e^{M|u|}`. -/
lemma diff_bound {t₀ E : ℝ} (hE : 0 ≤ E) (M : ℝ) (n : ℕ) (u : ℝ) :
    |Real.cosh (Real.sqrt (E / n) * u) ^ n * Real.exp (t₀ * u ^ 2) -
        Real.exp ((t₀ + E / 2) * u ^ 2)| * |Φ u| * Real.exp (M * |u|) ≤
      2 * (480 * Real.exp ((t₀ + E / 2 + 2) ^ 2 / 64 + M ^ 2 / 4) * Real.exp (-1 * u ^ 2)) := by
  have hc := cosh_pow_le_of_nonneg hE n u
  have hsplit : Real.exp ((t₀ + E / 2) * u ^ 2) =
      Real.exp (E / 2 * u ^ 2) * Real.exp (t₀ * u ^ 2) := by
    rw [← Real.exp_add]; ring_nf
  have h0 : 0 ≤ Real.cosh (Real.sqrt (E / n) * u) ^ n * Real.exp (t₀ * u ^ 2) :=
    mul_nonneg (pow_nonneg (Real.cosh_pos _).le _) (Real.exp_pos _).le
  have h1 : Real.cosh (Real.sqrt (E / n) * u) ^ n * Real.exp (t₀ * u ^ 2) ≤
      Real.exp ((t₀ + E / 2) * u ^ 2) := by
    rw [hsplit]; exact mul_le_mul_of_nonneg_right hc (Real.exp_pos _).le
  have habs : |Real.cosh (Real.sqrt (E / n) * u) ^ n * Real.exp (t₀ * u ^ 2) -
      Real.exp ((t₀ + E / 2) * u ^ 2)| ≤ 2 * Real.exp ((t₀ + E / 2) * u ^ 2) := by
    rw [abs_le]; constructor <;> nlinarith [Real.exp_pos ((t₀ + E / 2) * u ^ 2)]
  have h2 := master_bound (t₀ + E / 2) M u
  calc _ ≤ 2 * Real.exp ((t₀ + E / 2) * u ^ 2) * |Φ u| * Real.exp (M * |u|) := by gcongr
    _ = 2 * (Real.exp ((t₀ + E / 2) * u ^ 2) * Real.exp (M * |u|) * |Φ u|) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h2 (by norm_num)

lemma continuous_diff (t₀ E M : ℝ) (n : ℕ) : Continuous fun u : ℝ =>
    |Real.cosh (Real.sqrt (E / n) * u) ^ n * Real.exp (t₀ * u ^ 2) -
        Real.exp ((t₀ + E / 2) * u ^ 2)| * |Φ u| * Real.exp (M * |u|) := by
  have := continuous_Φ; fun_prop

/-- `∫_0^∞ |cosh(√(E/n)u)^n e^{t₀u²} − e^{(t₀+E/2)u²}| |Φ(u)| e^{M|u|} du → 0`. -/
lemma tendsto_integral_diff {t₀ E : ℝ} (hE : 0 ≤ E) (M : ℝ) :
    Tendsto (fun n : ℕ => ∫ u in Ioi (0 : ℝ),
      |Real.cosh (Real.sqrt (E / n) * u) ^ n * Real.exp (t₀ * u ^ 2) -
        Real.exp ((t₀ + E / 2) * u ^ 2)| * |Φ u| * Real.exp (M * |u|)) atTop (𝓝 0) := by
  have key := tendsto_integral_filter_of_dominated_convergence (μ := volume.restrict (Ioi (0 : ℝ)))
    (l := atTop) (F := fun (n : ℕ) u =>
      |Real.cosh (Real.sqrt (E / n) * u) ^ n * Real.exp (t₀ * u ^ 2) -
        Real.exp ((t₀ + E / 2) * u ^ 2)| * |Φ u| * Real.exp (M * |u|))
    (f := fun _ => 0)
    (fun u => 2 * (480 * Real.exp ((t₀ + E / 2 + 2) ^ 2 / 64 + M ^ 2 / 4) * Real.exp (-1 * u ^ 2)))
    (Eventually.of_forall fun n => (continuous_diff t₀ E M n).aestronglyMeasurable)
    (Eventually.of_forall fun n => Eventually.of_forall fun u => by
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact diff_bound hE M n u)
    ((integrable_gauss _).const_mul 2).integrableOn
    (Eventually.of_forall fun u => by
      have hsplit : Real.exp ((t₀ + E / 2) * u ^ 2) =
          Real.exp (E / 2 * u ^ 2) * Real.exp (t₀ * u ^ 2) := by
        rw [← Real.exp_add]; ring_nf
      have h := ((tendsto_cosh_pow_of_nonneg hE u).mul_const (Real.exp (t₀ * u ^ 2))).sub_const
        (Real.exp ((t₀ + E / 2) * u ^ 2))
      rw [hsplit, sub_self] at h
      have h' := ((h.abs.mul_const |Φ u|).mul_const (Real.exp (M * |u|)))
      simp only [abs_zero, zero_mul] at h'
      rw [hsplit]
      exact h')
  simpa using key

/-- `‖Gt t₀ (√(E/n)) n z − H_{t₀+E/2}(z)‖ ≤` the integral above, for `|Im z| ≤ M`. -/
lemma norm_Gt_sub_le {t₀ E M : ℝ} (hE : 0 ≤ E) (n : ℕ) {z : ℂ} (hz : |z.im| ≤ M) :
    ‖Gt t₀ (Real.sqrt (E / n)) n z - H (t₀ + E / 2) z‖ ≤ ∫ u in Ioi (0 : ℝ),
      |Real.cosh (Real.sqrt (E / n) * u) ^ n * Real.exp (t₀ * u ^ 2) -
        Real.exp ((t₀ + E / 2) * u ^ 2)| * |Φ u| * Real.exp (M * |u|) := by
  unfold Gt H
  rw [← integral_sub (integrable_Gt _ _ n z).integrableOn (integrable_H _ z).integrableOn]
  refine norm_integral_le_of_norm_le
    (((integrable_gauss (480 * Real.exp ((t₀ + E / 2 + 2) ^ 2 / 64 + M ^ 2 / 4))).const_mul 2).mono'
      (continuous_diff t₀ E M n).aestronglyMeasurable
      (Eventually.of_forall fun u => ?_)).integrableOn (Eventually.of_forall fun u => ?_)
  · rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact diff_bound hE M n u
  · rw [← sub_mul, ← Complex.ofReal_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      show Real.cosh (Real.sqrt (E / n) * u) ^ n * (Real.exp (t₀ * u ^ 2) * Φ u) -
          Real.exp ((t₀ + E / 2) * u ^ 2) * Φ u =
        (Real.cosh (Real.sqrt (E / n) * u) ^ n * Real.exp (t₀ * u ^ 2) -
          Real.exp ((t₀ + E / 2) * u ^ 2)) * Φ u by ring, abs_mul]
    have hc := norm_cos_le (z * u)
    rw [abs_im_mul_ofReal] at hc
    have hc' : ‖Complex.cos (z * u)‖ ≤ Real.exp (M * |u|) :=
      hc.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hz (abs_nonneg u)))
    gcongr

/-- **`Gt t₀ (√(E/n)) n → H_{t₀+E/2}` locally uniformly on `ℂ`.** -/
theorem tendstoLocallyUniformly_Gt {t₀ E : ℝ} (hE : 0 ≤ E) :
    TendstoLocallyUniformly (fun n : ℕ => Gt t₀ (Real.sqrt (E / n)) n) (H (t₀ + E / 2)) atTop := by
  rw [Metric.tendstoLocallyUniformly_iff]
  intro ε hε x
  refine ⟨Metric.ball x 1, Metric.ball_mem_nhds x one_pos, ?_⟩
  filter_upwards [(tendsto_order.1 (tendsto_integral_diff (t₀ := t₀) hE (|x.im| + 1))).2 ε hε]
    with n hn y hy
  rw [dist_comm, dist_eq_norm]
  exact (norm_Gt_sub_le hE n (im_le_of_mem_ball hy)).trans_lt hn

/-! ### The strip theorem -/

/-- **De Bruijn's strip theorem, intermediate times**: if every zero of `H_{t₀}` has `(Im w)² ≤ D` and
`E > 0`, every non-real zero of `H_{t₀+E/2}` has `(Im w)² ≤ D − E`. -/
theorem H_zeros_of_strip {t₀ D E : ℝ} (hE : 0 < E) (hH : ∀ w, H t₀ w = 0 → w.im ^ 2 ≤ D) :
    ∀ w, H (t₀ + E / 2) w = 0 → w.im = 0 ∨ w.im ^ 2 ≤ D - E := by
  intro w hw
  have hS : IsClosed {z : ℂ | z.im = 0 ∨ z.im ^ 2 ≤ D - E} :=
    (isClosed_eq Complex.continuous_im continuous_const).union
      (isClosed_le (Complex.continuous_im.pow 2) continuous_const)
  exact Hurwitz.zero_mem_of_tendstoLocallyUniformlyOn (l := atTop) isOpen_univ
    isPreconnected_univ
    (Eventually.of_forall fun n => (differentiable_Gt _ _ n).differentiableOn)
    ((tendstoLocallyUniformly_Gt (t₀ := t₀) hE.le).tendstoLocallyUniformlyOn) hS
    ((eventually_ge_atTop 1).mono fun n hn z _ hz => Gt_zeros_sqrt hE hH hn z hz)
    (fun h => H_zero_ne_zero _ (h 0 (mem_univ 0))) (mem_univ w) hw

/-- **`DeBruijnStripFlow` holds** (de Bruijn 1950, Thm 13). Discharges R3b's named hypothesis. -/
theorem deBruijnStripFlow : HeatFlow.Lambda.DeBruijnStripFlow := by
  intro t₀ D _ _ hH t ht w hw
  rcases ht.lt_or_eq with ht | rfl
  · have hE : 0 < 2 * (t - t₀) := by linarith
    have e : t₀ + 2 * (t - t₀) / 2 = t := by ring
    rcases H_zeros_of_strip hE hH w (by rw [e]; exact hw) with h | h
    · rw [h]; simp
    · exact h.trans (le_max_left _ _)
  · exact (hH w hw).trans (by simp)

/-! ### R3b without the strip-flow hypothesis -/

open HeatFlow.Lambda in
/-- **R3b with `DeBruijnStripFlow` discharged**: for `1/2 ≤ b ≤ 7/8`, `ZetaZeroFreeRight b`, continuity of `M` and
the 24 row hypotheses give `Λ ≤ 13963/100000`. Still conditional on `TopHeightContinuous`, `TopHeightDynamics`. -/
theorem deBruijnNewmanConstant_le_heatFlow {b : ℝ} (hb1 : 1 / 2 ≤ b) (hb2 : b ≤ 7 / 8)
    (hb : ZetaZeroFreeRight b) (hcont : TopHeightContinuous) (hdyn : TopHeightDynamics) :
    deBruijnNewmanConstant ≤ ((13963 / 100000 : ℝ) : EReal) :=
  HeatFlow.Lambda.deBruijnNewmanConstant_le_heatFlow hb1 hb2 hb deBruijnStripFlow hcont hdyn

open HeatFlow.Lambda in
/-- The `b = 7/8` instance (`OAIQuasiRH`). -/
theorem deBruijnNewmanConstant_le_heatFlow_oai (hq : OAIQuasiRH) (hcont : TopHeightContinuous)
    (hdyn : TopHeightDynamics) : deBruijnNewmanConstant ≤ ((13963 / 100000 : ℝ) : EReal) :=
  HeatFlow.Lambda.deBruijnNewmanConstant_le_heatFlow_oai hq deBruijnStripFlow hcont hdyn

open HeatFlow.Lambda in
/-- The Liu instance (`LiuHalfPlane`; Liu arXiv:2610.12234, not yet refereed). -/
theorem deBruijnNewmanConstant_le_heatFlow_liu (hq : LiuHalfPlane) (hcont : TopHeightContinuous)
    (hdyn : TopHeightDynamics) : deBruijnNewmanConstant ≤ ((13963 / 100000 : ℝ) : EReal) :=
  HeatFlow.Lambda.deBruijnNewmanConstant_le_heatFlow_liu hq deBruijnStripFlow hcont hdyn

end DbnConverse.HeatFlow.StripFlow
