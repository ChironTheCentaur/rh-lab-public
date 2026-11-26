import Mathlib

/-!
# Hasse's series for the Riemann zeta function

Hasse (Math. Z. 32 (1930)), as quoted by Blagouchine (arXiv:1606.02044, s.1) in map node `rh:thm:hasse-series`:
`ζ(s) = 1/(s-1) · ∑_{n ≥ 0} 1/(n+1) ∑_{k=0}^{n} (-1)^k C(n,k) (k+1)^(1-s)`.

* `hasse_tendsto` (unconditional): the series converges to `(s-1) ζ(s)` for `1 < Re s`.
* `hasse_tendsto_of_globalConvergence`: if the partial sums converge locally uniformly on `ℂ` (Hasse's global
  convergence theorem, carried as the hypothesis `HasseGlobalConvergence`, not proved here), the series converges to
  `(s-1) ζ(s)` for every `s ≠ 1`, and to `1` at `s = 1`.

Proof on `1 < Re s`: by the binomial theorem and the Gamma integral,
`Γ(s-1) ∑_k (-1)^k C(n,k) (k+1)^(1-s) = ∫_0^∞ t^(s-2) e^(-t) (1 - e^(-t))^n dt`; summing over `n` with weights
`1/(n+1)` gives `∑ x^n/(n+1) = -log(1-x)/x`, which at `x = 1 - e^(-t)` is `t/(1-e^(-t))`, so the sum is
`∫_0^∞ t^(s-1)/(e^t - 1) dt = Γ(s) ζ(s)` (dominated convergence twice, dominator `t^(σ-2) e^(-t) (1+t)`).
-/

open Complex Filter Finset MeasureTheory Set Topology

noncomputable section

namespace LeanClassics.HasseSeries

/-- The `n`-th term of Hasse's series: `1/(n+1) ∑_{k=0}^{n} (-1)^k C(n,k) (k+1)^(1-s)`. -/
def hasseTerm (n : ℕ) (s : ℂ) : ℂ :=
  1 / ((n : ℂ) + 1) * ∑ k ∈ range (n + 1), (-1 : ℂ) ^ k * (n.choose k : ℂ) * ((k : ℂ) + 1) ^ (1 - s)

/-- Partial sums of Hasse's series. -/
def hasseSum (N : ℕ) (s : ℂ) : ℂ := ∑ n ∈ range N, hasseTerm n s

/-- A function on `(0, ∞)` dominated by `e^(-t) t^(a-1)` with `0 < a` is integrable there. -/
lemma integrableOn_of_norm_le {f : ℝ → ℂ} (hf : ContinuousOn f (Ioi 0)) {a : ℝ} (ha : 0 < a)
    (h : ∀ t ∈ Ioi (0 : ℝ), ‖f t‖ ≤ Real.exp (-t) * t ^ (a - 1)) : IntegrableOn f (Ioi 0) :=
  (Real.GammaIntegral_convergent ha).mono' (hf.aestronglyMeasurable measurableSet_Ioi)
    ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall h))

lemma continuousOn_cpow (w : ℂ) : ContinuousOn (fun t : ℝ => (t : ℂ) ^ w) (Ioi 0) := by
  intro t ht
  exact (ContinuousAt.cpow continuous_ofReal.continuousAt continuousAt_const
    (ofReal_mem_slitPlane.2 ht)).continuousWithinAt

lemma norm_cpow {t : ℝ} (ht : 0 < t) (w : ℂ) : ‖(t : ℂ) ^ w‖ = t ^ w.re :=
  norm_cpow_eq_rpow_re_of_pos ht w

lemma exp_mul_one_sub_pow (x : ℂ) (n : ℕ) :
    x * (1 - x) ^ n = ∑ k ∈ range (n + 1), (-1 : ℂ) ^ k * (n.choose k : ℂ) * x ^ (k + 1) := by
  rw [show (1 - x) = -x + 1 by ring, add_pow, mul_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [neg_pow]; ring

lemma cpow_mul_exp_pow (t : ℝ) (s : ℂ) (k : ℕ) :
    (t : ℂ) ^ (s - 2) * ((Real.exp (-t) : ℝ) : ℂ) ^ (k + 1)
      = (t : ℂ) ^ ((s - 1) - 1) * Complex.exp (-(((k + 1 : ℝ) : ℂ) * t)) := by
  rw [ofReal_exp, ← Complex.exp_nat_mul]; push_cast; ring_nf

lemma integral_cpow_mul_exp_pow {s : ℂ} (hs : 1 < s.re) (k : ℕ) :
    ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (s - 2) * ((Real.exp (-t) : ℝ) : ℂ) ^ (k + 1)
      = Gamma (s - 1) * ((k : ℂ) + 1) ^ (1 - s) := by
  have hk : (0 : ℝ) < k + 1 := by positivity
  rw [setIntegral_congr_fun measurableSet_Ioi (fun t _ => cpow_mul_exp_pow t s k),
    integral_cpow_mul_exp_neg_mul_Ioi (by simp; linarith) hk, mul_comm]
  congr 1
  rw [one_div, inv_cpow _ _ (by rw [arg_ofReal_of_nonneg hk.le]; exact Real.pi_ne_zero.symm),
    show (1 - s) = -(s - 1) by ring, cpow_neg]
  push_cast; rfl

/-- `t^(s-2) φ(t)` is integrable on `(0, ∞)` when `1 < Re s` and `|φ(t)| ≤ e^(-t)`. -/
lemma integrableOn_cpow_mul {s : ℂ} (hs : 1 < s.re) {φ : ℝ → ℂ} (hφ : ContinuousOn φ (Ioi 0))
    (hb : ∀ t ∈ Ioi (0 : ℝ), ‖φ t‖ ≤ Real.exp (-t)) :
    IntegrableOn (fun t : ℝ => (t : ℂ) ^ (s - 2) * φ t) (Ioi 0) := by
  refine integrableOn_of_norm_le ((continuousOn_cpow _).mul hφ) (a := s.re - 1) (by linarith)
    fun t ht => ?_
  rw [norm_mul, norm_cpow ht, mul_comm]
  have : (s - 2).re = s.re - 1 - 1 := by simp; ring
  rw [this]
  exact mul_le_mul_of_nonneg_right (hb t ht) (Real.rpow_pos_of_pos ht _).le

lemma norm_exp_pow_le (t : ℝ) (ht : 0 ≤ t) (k : ℕ) :
    ‖((Real.exp (-t) : ℝ) : ℂ) ^ (k + 1)‖ ≤ Real.exp (-t) := by
  rw [norm_pow, norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  exact pow_le_of_le_one (Real.exp_pos _).le (Real.exp_le_one_iff.2 (by linarith)) (by omega)

lemma continuousOn_exp_pow (k : ℕ) :
    ContinuousOn (fun t : ℝ => ((Real.exp (-t) : ℝ) : ℂ) ^ (k + 1)) (Ioi 0) := by
  fun_prop

/-- The Gamma-integral representation of the inner finite difference of Hasse's series. -/
lemma integral_inner {s : ℂ} (hs : 1 < s.re) (n : ℕ) :
    ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (s - 2) *
        (((Real.exp (-t) : ℝ) : ℂ) * ((1 - Real.exp (-t) : ℝ) : ℂ) ^ n)
      = Gamma (s - 1) *
          ∑ k ∈ range (n + 1), (-1 : ℂ) ^ k * (n.choose k : ℂ) * ((k : ℂ) + 1) ^ (1 - s) := by
  have h : ∀ t : ℝ, (t : ℂ) ^ (s - 2) *
        (((Real.exp (-t) : ℝ) : ℂ) * ((1 - Real.exp (-t) : ℝ) : ℂ) ^ n)
      = ∑ k ∈ range (n + 1), (-1 : ℂ) ^ k * (n.choose k : ℂ) *
          ((t : ℂ) ^ (s - 2) * ((Real.exp (-t) : ℝ) : ℂ) ^ (k + 1)) := by
    intro t
    rw [ofReal_sub, ofReal_one, exp_mul_one_sub_pow, mul_sum]
    refine sum_congr rfl fun k _ => ?_
    ring
  simp_rw [h]
  rw [integral_finsetSum _ fun k _ =>
    ((integrableOn_cpow_mul hs (continuousOn_exp_pow k) fun t ht =>
      norm_exp_pow_le t (le_of_lt ht) k).const_mul _), mul_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [integral_const_mul, integral_cpow_mul_exp_pow hs]
  ring

section Real

variable {t : ℝ}

lemma x_pos (ht : 0 < t) : 0 < 1 - Real.exp (-t) := by
  have := Real.exp_lt_one_iff.2 (neg_lt_zero.2 ht); linarith

lemma x_lt_one : 1 - Real.exp (-t) < 1 := by have := Real.exp_pos (-t); linarith

/-- `∑ x^n/(n+1) = -log(1-x)/x` at `x = 1 - e^(-t)`, which is `t/(1 - e^(-t))`. -/
lemma hasSum_log (ht : 0 < t) :
    HasSum (fun n : ℕ => (1 - Real.exp (-t)) ^ n / (n + 1)) (t / (1 - Real.exp (-t))) := by
  have hx := x_pos ht
  have h := (Real.hasSum_pow_div_log_of_abs_lt_one (x := 1 - Real.exp (-t))
    (by rw [abs_of_pos hx]; exact x_lt_one)).div_const (1 - Real.exp (-t))
  rw [show 1 - (1 - Real.exp (-t)) = Real.exp (-t) by ring, Real.log_exp, neg_neg] at h
  have e : (fun n : ℕ => (1 - Real.exp (-t)) ^ n / (n + 1))
      = fun i : ℕ => (1 - Real.exp (-t)) ^ (i + 1) / (i + 1) / (1 - Real.exp (-t)) := by
    funext n; field_simp; ring
  rw [e]; exact h

/-- `∑_{m ≥ 0} e^(-(m+1)t) = e^(-t)/(1 - e^(-t))`. -/
lemma hasSum_geom (ht : 0 < t) :
    HasSum (fun m : ℕ => Real.exp (-t) ^ (m + 1)) (Real.exp (-t) / (1 - Real.exp (-t))) := by
  have h0 := (Real.exp_pos (-t)).le
  have h1 : Real.exp (-t) < 1 := Real.exp_lt_one_iff.2 (neg_lt_zero.2 ht)
  have := (hasSum_geometric_of_lt_one h0 h1).mul_left (Real.exp (-t))
  have e : (fun m : ℕ => Real.exp (-t) ^ (m + 1)) = fun i : ℕ => Real.exp (-t) * Real.exp (-t) ^ i := by
    funext m; ring
  rw [e, div_eq_mul_inv]; exact this

/-- `t/(1 - e^(-t)) ≤ 1 + t`, i.e. `1 + t ≤ e^t`. -/
lemma div_x_le (ht : 0 < t) : t / (1 - Real.exp (-t)) ≤ 1 + t := by
  have hx := x_pos ht
  rw [div_le_iff₀ hx]
  have h := Real.add_one_le_exp t
  have h2 : Real.exp (-t) * Real.exp t = 1 := by rw [← Real.exp_add]; simp
  have h3 := Real.exp_pos (-t)
  nlinarith

end Real

/-- The common dominator `t^(σ-2) e^(-t) (1+t)` is integrable on `(0, ∞)` for `1 < σ`. -/
lemma integrableOn_bound {σ : ℝ} (hσ : 1 < σ) :
    IntegrableOn (fun t : ℝ => t ^ (σ - 2) * (Real.exp (-t) * (1 + t))) (Ioi 0) := by
  have h1 := Real.GammaIntegral_convergent (s := σ - 1) (by linarith)
  have h2 := Real.GammaIntegral_convergent (s := σ) (by linarith)
  refine (h1.add h2).congr_fun (fun t (ht : 0 < t) => ?_) measurableSet_Ioi
  have : t ^ (σ - 1) = t ^ (σ - 2) * t := by
    rw [← Real.rpow_add_one ht.ne']; ring_nf
  simp only [Pi.add_apply, show σ - 1 - 1 = σ - 2 by ring, this]
  ring

/-- The limit integrand `t^(s-2) e^(-t) t/(1 - e^(-t))`, which is `t^(s-1)/(e^t - 1)`. -/
def limInt (s : ℂ) (t : ℝ) : ℂ :=
  (t : ℂ) ^ (s - 2) * ((Real.exp (-t) * (t / (1 - Real.exp (-t))) : ℝ) : ℂ)

lemma norm_cpow_mul_real_le {s : ℂ} {t : ℝ} (ht : 0 < t) {r : ℝ} (hr : 0 ≤ r)
    (hle : r ≤ Real.exp (-t) * (1 + t)) :
    ‖(t : ℂ) ^ (s - 2) * (r : ℂ)‖ ≤ t ^ (s.re - 2) * (Real.exp (-t) * (1 + t)) := by
  rw [norm_mul, norm_cpow ht, norm_real, Real.norm_of_nonneg hr,
    show (s - 2).re = s.re - 2 by simp]
  exact mul_le_mul_of_nonneg_left hle (Real.rpow_pos_of_pos ht _).le

lemma integral_hasseSum {s : ℂ} (hs : 1 < s.re) (N : ℕ) :
    ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (s - 2) *
        ((Real.exp (-t) * ∑ n ∈ range N, (1 - Real.exp (-t)) ^ n / (n + 1) : ℝ) : ℂ)
      = Gamma (s - 1) * hasseSum N s := by
  have h : ∀ t : ℝ, (t : ℂ) ^ (s - 2) *
        ((Real.exp (-t) * ∑ n ∈ range N, (1 - Real.exp (-t)) ^ n / (n + 1) : ℝ) : ℂ)
      = ∑ n ∈ range N, 1 / ((n : ℂ) + 1) * ((t : ℂ) ^ (s - 2) *
          (((Real.exp (-t) : ℝ) : ℂ) * ((1 - Real.exp (-t) : ℝ) : ℂ) ^ n)) := by
    intro t; push_cast; rw [mul_sum, mul_sum]
    refine sum_congr rfl fun n _ => ?_
    ring
  simp_rw [h]
  rw [integral_finsetSum _ fun n _ => (integrableOn_cpow_mul hs (by fun_prop) fun t (ht : 0 < t) => ?_).const_mul _]
  · unfold hasseSum; rw [mul_sum]
    refine sum_congr rfl fun n _ => ?_
    rw [integral_const_mul, integral_inner hs]; unfold hasseTerm; ring
  · rw [norm_mul, norm_pow, norm_real, norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
      Real.norm_of_nonneg (x_pos ht).le]
    exact mul_le_of_le_one_right (Real.exp_pos _).le (pow_le_one₀ (x_pos ht).le x_lt_one.le)

/-- First dominated convergence: `Γ(s-1) · (partial sums of Hasse's series) → ∫ limInt`. -/
lemma tendsto_integral_hasseSum {s : ℂ} (hs : 1 < s.re) :
    Tendsto (fun N => Gamma (s - 1) * hasseSum N s) atTop
      (𝓝 (∫ t in Ioi (0 : ℝ), limInt s t)) := by
  simp_rw [← integral_hasseSum hs]
  refine tendsto_integral_of_dominated_convergence
    (fun t : ℝ => t ^ (s.re - 2) * (Real.exp (-t) * (1 + t))) (fun N => ?_)
    (integrableOn_bound hs) (fun N => ?_) ?_
  · exact ((continuousOn_cpow _).mul (by fun_prop)).aestronglyMeasurable measurableSet_Ioi
  · refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t (ht : 0 < t) => ?_)
    have hP := sum_le_hasSum (range N) (fun i _ => by have := (x_pos ht).le; positivity)
      (hasSum_log ht)
    refine norm_cpow_mul_real_le ht (by have := (x_pos ht).le; positivity) ?_
    exact mul_le_mul_of_nonneg_left (hP.trans (div_x_le ht)) (Real.exp_pos _).le
  · refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t (ht : 0 < t) => ?_)
    exact (((continuous_ofReal.tendsto _).comp
      ((hasSum_log ht).tendsto_sum_nat.const_mul (Real.exp (-t)))).const_mul _)

lemma integral_zetaSum {s : ℂ} (hs : 1 < s.re) (M : ℕ) :
    ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (s - 2) *
        ((t * ∑ m ∈ range M, Real.exp (-t) ^ (m + 1) : ℝ) : ℂ)
      = ∑ m ∈ range M, Gamma s * (1 / ((m : ℂ) + 1) ^ s) := by
  have hs1 : 1 < (s + 1).re := by simp; linarith
  have h : ∀ t ∈ Ioi (0 : ℝ), (t : ℂ) ^ (s - 2) *
        ((t * ∑ m ∈ range M, Real.exp (-t) ^ (m + 1) : ℝ) : ℂ)
      = ∑ m ∈ range M, (t : ℂ) ^ ((s + 1) - 2) * ((Real.exp (-t) : ℝ) : ℂ) ^ (m + 1) := by
    intro t (ht : 0 < t)
    rw [show (s + 1) - 2 = (s - 2) + 1 by ring, cpow_add _ _ (ofReal_ne_zero.2 ht.ne'), cpow_one]
    push_cast; simp only [mul_sum]
    refine sum_congr rfl fun m _ => ?_
    ring
  rw [setIntegral_congr_fun measurableSet_Ioi h, integral_finsetSum _ fun m _ =>
    integrableOn_cpow_mul hs1 (continuousOn_exp_pow m) fun t ht => norm_exp_pow_le t (le_of_lt ht) m]
  refine sum_congr rfl fun m _ => ?_
  rw [integral_cpow_mul_exp_pow hs1, show s + 1 - 1 = s by ring, show 1 - (s + 1) = -s by ring,
    cpow_neg, one_div]

/-- Second dominated convergence: `Γ(s) · (partial sums of ζ) → ∫ limInt`. -/
lemma tendsto_integral_zetaSum {s : ℂ} (hs : 1 < s.re) :
    Tendsto (fun M => ∑ m ∈ range M, Gamma s * (1 / ((m : ℂ) + 1) ^ s)) atTop
      (𝓝 (∫ t in Ioi (0 : ℝ), limInt s t)) := by
  simp_rw [← integral_zetaSum hs]
  refine tendsto_integral_of_dominated_convergence
    (fun t : ℝ => t ^ (s.re - 2) * (Real.exp (-t) * (1 + t))) (fun M => ?_)
    (integrableOn_bound hs) (fun M => ?_) ?_
  · exact ((continuousOn_cpow _).mul (by fun_prop)).aestronglyMeasurable measurableSet_Ioi
  · refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t (ht : 0 < t) => ?_)
    have hP := sum_le_hasSum (range M) (fun i _ => by positivity) (hasSum_geom ht)
    refine norm_cpow_mul_real_le ht (by positivity) ?_
    calc t * ∑ m ∈ range M, Real.exp (-t) ^ (m + 1)
        ≤ t * (Real.exp (-t) / (1 - Real.exp (-t))) := mul_le_mul_of_nonneg_left hP ht.le
      _ = Real.exp (-t) * (t / (1 - Real.exp (-t))) := by ring
      _ ≤ Real.exp (-t) * (1 + t) := mul_le_mul_of_nonneg_left (div_x_le ht) (Real.exp_pos _).le
  · refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t (ht : 0 < t) => ?_)
    have h := ((continuous_ofReal.tendsto _).comp
      ((hasSum_geom ht).tendsto_sum_nat.const_mul t)).const_mul ((t : ℂ) ^ (s - 2))
    rw [show t * (Real.exp (-t) / (1 - Real.exp (-t))) = Real.exp (-t) * (t / (1 - Real.exp (-t)))
      by ring] at h
    exact h

lemma tendsto_zetaSum {s : ℂ} (hs : 1 < s.re) :
    Tendsto (fun M => ∑ m ∈ range M, Gamma s * (1 / ((m : ℂ) + 1) ^ s)) atTop
      (𝓝 (Gamma s * riemannZeta s)) := by
  have hsum : Summable (fun m : ℕ => 1 / ((m : ℂ) + 1) ^ s) := by
    have := (summable_nat_add_iff 1).2 (Complex.summable_one_div_nat_cpow.2 hs)
    simpa using this
  simp_rw [← mul_sum]
  rw [zeta_eq_tsum_one_div_nat_add_one_cpow hs]
  exact hsum.hasSum.tendsto_sum_nat.const_mul _

/-- **Hasse's series on `1 < Re s`** (unconditional):
`∑_{n ≥ 0} 1/(n+1) ∑_{k=0}^{n} (-1)^k C(n,k) (k+1)^(1-s) = (s-1) ζ(s)`, as a limit of partial sums. -/
theorem hasse_tendsto {s : ℂ} (hs : 1 < s.re) :
    Tendsto (fun N => hasseSum N s) atTop (𝓝 ((s - 1) * riemannZeta s)) := by
  have hI := tendsto_nhds_unique (tendsto_integral_zetaSum hs) (tendsto_zetaSum hs)
  have h1 := tendsto_integral_hasseSum hs
  rw [hI] at h1
  have hG : Gamma (s - 1) ≠ 0 := Gamma_ne_zero_of_re_pos (by simp; linarith)
  have hs1 : s - 1 ≠ 0 := by
    intro h; have := congrArg re h; simp at this; linarith
  have hΓ : Gamma s = (s - 1) * Gamma (s - 1) := by
    rw [← Gamma_add_one _ hs1, sub_add_cancel]
  have := h1.const_mul (Gamma (s - 1))⁻¹
  simp_rw [← mul_assoc, inv_mul_cancel₀ hG, one_mul] at this
  rw [hΓ] at this
  convert this using 2
  field_simp

/-- Hasse's form on `1 < Re s` (unconditional): `ζ(s) = 1/(s-1) · ∑_{n ≥ 0} 1/(n+1) ∑_k (-1)^k C(n,k) (k+1)^(1-s)`. -/
theorem riemannZeta_eq_hasse {s : ℂ} (hs : 1 < s.re) :
    Tendsto (fun N => 1 / (s - 1) * hasseSum N s) atTop (𝓝 (riemannZeta s)) := by
  have hs1 : s - 1 ≠ 0 := by
    intro h; have := congrArg re h; simp at this; linarith
  have := (hasse_tendsto hs).const_mul (1 / (s - 1))
  rwa [← mul_assoc, one_div_mul_cancel hs1, one_mul] at this

/-- **Hasse's global convergence theorem** (Hasse 1930; Blagouchine, arXiv:1606.02044, s.1, "globally convergent"),
NOT proved here and carried as a hypothesis: the partial sums of Hasse's series converge locally uniformly on `ℂ`
(to some function; that the limit is `(s-1) ζ(s)` is then proved below). -/
def HasseGlobalConvergence : Prop :=
  ∃ F : ℂ → ℂ, TendstoLocallyUniformly (fun N s => hasseSum N s) F atTop

lemma differentiable_hasseSum (N : ℕ) : Differentiable ℂ (hasseSum N) := by
  intro s
  unfold hasseSum hasseTerm
  refine DifferentiableAt.fun_sum fun n _ => ?_
  refine DifferentiableAt.const_mul (DifferentiableAt.fun_sum fun k _ => ?_) _
  refine DifferentiableAt.const_mul ?_ _
  exact (differentiableAt_id.const_sub (1 : ℂ)).const_cpow (Or.inl (Nat.cast_add_one_ne_zero k))

/-- Under `HasseGlobalConvergence`, the locally uniform limit equals `(s-1) ζ(s)` off `s = 1`
(identity theorem on the connected set `ℂ \ {1}`, from agreement on `1 < Re s`). -/
lemma limit_eq_of_globalConvergence {F : ℂ → ℂ}
    (hF : TendstoLocallyUniformly (fun N s => hasseSum N s) F atTop) :
    Differentiable ℂ F ∧ EqOn F (fun s => (s - 1) * riemannZeta s) {1}ᶜ := by
  have hF' := tendstoLocallyUniformlyOn_univ.2 hF
  have hFd : Differentiable ℂ F := differentiableOn_univ.1 <|
    hF'.differentiableOn (Eventually.of_forall fun N => (differentiable_hasseSum N).differentiableOn)
      isOpen_univ
  refine ⟨hFd, ?_⟩
  have hU : IsOpen ({1}ᶜ : Set ℂ) := isOpen_compl_singleton
  have hg : DifferentiableOn ℂ (fun s => (s - 1) * riemannZeta s) {1}ᶜ := fun s hs =>
    ((differentiableAt_id.sub_const 1).mul (differentiableAt_riemannZeta hs)).differentiableWithinAt
  have hpre : IsPreconnected ({1}ᶜ : Set ℂ) :=
    (isConnected_compl_singleton_of_one_lt_rank (by rw [Complex.rank_real_complex]; norm_num) 1).isPreconnected
  refine AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq (hFd.differentiableOn.analyticOnNhd hU) (hg.analyticOnNhd hU)
    hpre (z₀ := 2) (by norm_num) ?_
  have hopen : IsOpen {s : ℂ | 1 < s.re} := isOpen_lt continuous_const continuous_re
  filter_upwards [hopen.mem_nhds (by norm_num : (1 : ℝ) < (2 : ℂ).re)] with s hs
  exact tendsto_nhds_unique (hF'.tendsto_at (mem_univ s)) (hasse_tendsto hs)

/-- **Hasse's series on all of `ℂ \ {1}`, given global convergence**: for every `s ≠ 1`,
`∑_{n ≥ 0} 1/(n+1) ∑_k (-1)^k C(n,k) (k+1)^(1-s) = (s-1) ζ(s)`. -/
theorem hasse_tendsto_of_globalConvergence (H : HasseGlobalConvergence) {s : ℂ} (hs : s ≠ 1) :
    Tendsto (fun N => hasseSum N s) atTop (𝓝 ((s - 1) * riemannZeta s)) := by
  obtain ⟨F, hF⟩ := H
  have h : F s = (s - 1) * riemannZeta s := (limit_eq_of_globalConvergence hF).2 hs
  rw [← h]
  exact (tendstoLocallyUniformlyOn_univ.2 hF).tendsto_at (mem_univ s)

/-- At `s = 1` the series (given global convergence) sums to the residue `1`. -/
theorem hasse_tendsto_one_of_globalConvergence (H : HasseGlobalConvergence) :
    Tendsto (fun N => hasseSum N 1) atTop (𝓝 (1 : ℂ)) := by
  obtain ⟨F, hF⟩ := H
  obtain ⟨hFd, hEq⟩ := limit_eq_of_globalConvergence hF
  have h1 : Tendsto F (𝓝[≠] (1 : ℂ)) (𝓝 1) := by
    refine riemannZeta_residue_one.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact (hEq hs).symm
  have h2 : Tendsto F (𝓝[≠] (1 : ℂ)) (𝓝 (F 1)) :=
    (hFd.continuous.continuousAt (x := 1)).tendsto.mono_left nhdsWithin_le_nhds
  have h3 : F 1 = 1 := tendsto_nhds_unique h2 h1
  have h4 := (tendstoLocallyUniformlyOn_univ.2 hF).tendsto_at (mem_univ (1 : ℂ))
  rwa [h3] at h4

/-- Hasse's form on `ℂ \ {1}`, given global convergence: `ζ(s) = 1/(s-1) · ∑_{n ≥ 0} …`. -/
theorem riemannZeta_eq_hasse_of_globalConvergence (H : HasseGlobalConvergence) {s : ℂ} (hs : s ≠ 1) :
    Tendsto (fun N => 1 / (s - 1) * hasseSum N s) atTop (𝓝 (riemannZeta s)) := by
  have := (hasse_tendsto_of_globalConvergence H hs).const_mul (1 / (s - 1))
  rwa [← mul_assoc, one_div_mul_cancel (sub_ne_zero.2 hs), one_mul] at this

end LeanClassics.HasseSeries
