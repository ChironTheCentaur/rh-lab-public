import JensenPolya.Basic

/-!
# Hyperbolic Jensen polynomials force real zeros

Let `α : ℕ → ℝ` be a sequence such that `F(w) = ∑ α(j) w^j / j!` converges absolutely on all of `ℂ`.
If every Jensen polynomial `J^{d,0}_α` is hyperbolic, then every zero of `F` is real, unless `F`
vanishes identically (`JensenPolya.im_eq_zero_of_jensen`). This is the direction of the
Jensen–Pólya criterion that needs no Hadamard product.

The proof avoids Hurwitz's theorem. A real polynomial with only real zeros satisfies
`‖p(x + iy)‖ ≤ ‖p(x + iy')‖` whenever `|y| ≤ |y'|` (`norm_eval_mono_of_roots_real`). Since
`J^{d,0}_α(w/d) → F(w)` pointwise as `d → ∞` (`tendsto_aeval_jensenPoly_div`), `F` inherits the
inequality, so a non-real zero `x₀ + iy₀` of `F` would force `F(x₀ + iy) = 0` for all `|y| ≤ |y₀|`, and
the identity theorem would make `F` vanish identically.
-/

open Polynomial Filter Topology Complex
open scoped Nat

namespace JensenPolya

/-- For `z` real (`z.im = 0`), `‖x + iy - z‖` is monotone in `|y|`. -/
theorem norm_sub_real_mono {z : ℂ} (hz : z.im = 0) (x y y' : ℝ) (hy : |y| ≤ |y'|) :
    ‖(x : ℂ) + y * I - z‖ ≤ ‖(x : ℂ) + y' * I - z‖ := by
  have hsq : ‖(x : ℂ) + y * I - z‖ ^ 2 ≤ ‖(x : ℂ) + y' * I - z‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
    simp [hz]
    nlinarith [sq_abs y, sq_abs y', abs_nonneg y, abs_nonneg y']
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp hsq

/-- A complex polynomial whose zeros are all real satisfies `‖P(x+iy)‖ ≤ ‖P(x+iy')‖` for
`|y| ≤ |y'|`. -/
theorem norm_eval_mono_of_roots_real (P : ℂ[X]) (hP : ∀ z, P.eval z = 0 → z.im = 0)
    (x y y' : ℝ) (hy : |y| ≤ |y'|) :
    ‖P.eval ((x : ℂ) + y * I)‖ ≤ ‖P.eval ((x : ℂ) + y' * I)‖ := by
  induction h : P.natDegree generalizing P with
  | zero =>
    rw [eq_C_of_natDegree_eq_zero h]
    simp
  | succ n ih =>
    have hdeg : 0 < P.degree := by
      rw [degree_eq_natDegree (by rintro rfl; simp at h)]
      exact_mod_cast (by omega : 0 < P.natDegree)
    obtain ⟨r, hr⟩ := Complex.exists_root hdeg
    have hfac := mul_divByMonic_eq_iff_isRoot.mpr hr
    set Q := P /ₘ (X - C r)
    have hQ : ∀ z, Q.eval z = 0 → z.im = 0 := by
      intro z hz
      apply hP
      rw [← hfac, eval_mul, hz, mul_zero]
    have hQdeg : Q.natDegree = n := by
      rw [natDegree_divByMonic _ (monic_X_sub_C r), natDegree_X_sub_C, h]
      rfl
    have hri : r.im = 0 := hP r hr
    rw [← hfac, eval_mul, eval_mul, norm_mul, norm_mul]
    simp only [eval_sub, eval_X, eval_C]
    exact mul_le_mul (norm_sub_real_mono hri x y y' hy) (ih Q hQ hQdeg) (norm_nonneg _)
      (norm_nonneg _)

theorem IsHyperbolic.norm_aeval_mono {p : ℝ[X]} (hp : IsHyperbolic p) (x y y' : ℝ)
    (hy : |y| ≤ |y'|) :
    ‖aeval ((x : ℂ) + y * I) p‖ ≤ ‖aeval ((x : ℂ) + y' * I) p‖ := by
  have hev : ∀ z : ℂ, aeval z p = eval z (p.map (algebraMap ℝ ℂ)) := fun z => by
    rw [aeval_def, eval₂_eq_eval_map]
  have key := norm_eval_mono_of_roots_real (p.map (algebraMap ℝ ℂ))
    (fun z hz => hp z (by rwa [hev])) x y y' hy
  rwa [hev, hev]

/-- `C(d,j) / d^j → 1 / j!` as `d → ∞`. -/
theorem tendsto_choose_div_pow (j : ℕ) :
    Tendsto (fun d : ℕ => (d.choose j : ℝ) / (d : ℝ) ^ j) atTop (𝓝 (1 / (j ! : ℝ))) := by
  -- squeeze between `((d+1-j)/d)^j / j!` and `1 / j!`
  have hlow : Tendsto (fun d : ℕ => ((1 : ℝ) + (1 - j) / d) ^ j / j !) atTop
      (𝓝 (1 / (j ! : ℝ))) := by
    have h1 : Tendsto (fun d : ℕ => (1 - (j : ℝ)) / d) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have h2 := ((tendsto_const_nhds (x := (1 : ℝ))).add h1).pow j
    simpa using h2.div_const (j ! : ℝ)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop (j + 1)] with d hd
    have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
    have hpc := Nat.pow_le_choose (α := ℝ) j d
    have hcast : (((d + 1 - j : ℕ) : ℝ)) = (d : ℝ) * (1 + (1 - j) / d) := by
      rw [Nat.cast_sub (by omega)]
      push_cast
      field_simp
      ring
    rw [hcast, mul_pow] at hpc
    rw [le_div_iff₀ (by positivity)]
    calc (1 + (1 - (j : ℝ)) / d) ^ j / j ! * (d : ℝ) ^ j
        = (d : ℝ) ^ j * (1 + (1 - j) / d) ^ j / j ! := by ring
      _ ≤ d.choose j := hpc
  · filter_upwards [eventually_ge_atTop 1] with d hd
    have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
    have := Nat.choose_le_pow_div (α := ℝ) j d
    rw [div_le_iff₀ (by positivity)]
    calc (d.choose j : ℝ) ≤ (d : ℝ) ^ j / j ! := this
      _ = 1 / j ! * (d : ℝ) ^ j := by ring

theorem choose_div_pow_le (d j : ℕ) : (d.choose j : ℝ) / (d : ℝ) ^ j ≤ 1 / (j ! : ℝ) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · rcases Nat.eq_zero_or_pos j with rfl | hj
    · simp
    · rw [Nat.choose_eq_zero_of_lt hj]
      simp
  · have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
    rw [div_le_iff₀ (by positivity)]
    calc (d.choose j : ℝ) ≤ (d : ℝ) ^ j / j ! := Nat.choose_le_pow_div j d
      _ = 1 / j ! * (d : ℝ) ^ j := by ring

/-- The entire function `F(w) = ∑ α(j) w^j / j!` attached to a sequence. -/
noncomputable def egf (α : ℕ → ℝ) (w : ℂ) : ℂ :=
  ∑' j, ((α j / j ! : ℝ) : ℂ) * w ^ j

/-- Absolute convergence of `∑ α(j) w^j / j!` on all of `ℂ`. -/
def EntireEgf (α : ℕ → ℝ) : Prop :=
  ∀ r : ℝ, 0 ≤ r → Summable fun j => |α j / j !| * r ^ j

/-- `J^{d,0}_α(w/d) → F(w)` as `d → ∞`. -/
theorem tendsto_aeval_jensenPoly_div {α : ℕ → ℝ} (hα : EntireEgf α) (w : ℂ) :
    Tendsto (fun d : ℕ => aeval (w / d) (jensenPoly α d 0)) atTop (𝓝 (egf α w)) := by
  have hterm : ∀ d : ℕ, aeval (w / d) (jensenPoly α d 0) =
      ∑' j, (((d.choose j : ℝ) / (d : ℝ) ^ j * α j : ℝ) : ℂ) * w ^ j := by
    intro d
    rw [aeval_jensenPoly, tsum_eq_sum (s := Finset.range (d + 1))]
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [zero_add, div_pow]
      push_cast
      rcases Nat.eq_zero_or_pos d with rfl | hd
      · rcases Nat.eq_zero_or_pos j with rfl | hj
        · simp
        · simp [Nat.choose_eq_zero_of_lt hj, zero_pow hj.ne']
      · have : ((d : ℂ)) ^ j ≠ 0 := pow_ne_zero _ (by exact_mod_cast hd.ne')
        field_simp
    · intro j hj
      rw [Finset.mem_range, not_lt] at hj
      rw [Nat.choose_eq_zero_of_lt (by omega)]
      simp
  simp_rw [hterm]
  refine tendsto_tsum_of_dominated_convergence (bound := fun j => |α j / j !| * ‖w‖ ^ j)
    (hα ‖w‖ (norm_nonneg w)) ?_ ?_
  · intro j
    have h := ((tendsto_choose_div_pow j).mul_const (α j))
    have h' : Tendsto (fun d : ℕ => ((((d.choose j : ℝ) / (d : ℝ) ^ j * α j : ℝ)) : ℂ)) atTop
        (𝓝 (((1 / (j ! : ℝ) * α j : ℝ) : ℂ))) := (continuous_ofReal.tendsto _).comp h
    have := h'.mul_const (w ^ j)
    convert this using 2
    push_cast
    ring
  · refine Eventually.of_forall fun d j => ?_
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (d.choose j : ℝ) / (d : ℝ) ^ j), abs_div,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ (j ! : ℝ)), div_eq_mul_one_div (|α j|), mul_comm]
    exact mul_le_mul_of_nonneg_left (choose_div_pow_le d j) (abs_nonneg _)

/-- If every `J^{d,0}_α` is hyperbolic, `F` satisfies `‖F(x+iy)‖ ≤ ‖F(x+iy')‖` for `|y| ≤ |y'|`. -/
theorem norm_egf_mono {α : ℕ → ℝ} (hα : EntireEgf α) (hJ : ∀ d, IsHyperbolic (jensenPoly α d 0))
    (x y y' : ℝ) (hy : |y| ≤ |y'|) :
    ‖egf α ((x : ℂ) + y * I)‖ ≤ ‖egf α ((x : ℂ) + y' * I)‖ := by
  refine le_of_tendsto_of_tendsto' (tendsto_aeval_jensenPoly_div hα _).norm
    (tendsto_aeval_jensenPoly_div hα _).norm fun d => ?_
  have e : ∀ t : ℝ, ((x : ℂ) + t * I) / d = ((x / d : ℝ) : ℂ) + ((t / d : ℝ) : ℂ) * I := by
    intro t
    push_cast
    ring
  rw [e, e]
  refine (hJ d).norm_aeval_mono _ _ _ ?_
  rw [abs_div, abs_div]
  exact div_le_div_of_nonneg_right hy (abs_nonneg _)

theorem analyticOnNhd_egf {α : ℕ → ℝ} (hα : EntireEgf α) :
    AnalyticOnNhd ℂ (egf α) Set.univ := by
  set c : ℕ → ℂ := fun j => ((α j / j ! : ℝ) : ℂ)
  have hrad : (FormalMultilinearSeries.ofScalars ℂ c).radius = ⊤ := by
    refine FormalMultilinearSeries.radius_eq_top_of_summable_norm _ fun r => ?_
    simp_rw [FormalMultilinearSeries.ofScalars_norm]
    simpa [c, Complex.norm_real, Real.norm_eq_abs, abs_div] using hα r r.2
  have hps := (FormalMultilinearSeries.ofScalars ℂ c).hasFPowerSeriesOnBall (by rw [hrad]; simp)
  have heq : (FormalMultilinearSeries.ofScalars ℂ c).sum = egf α := by
    funext w
    rw [← FormalMultilinearSeries.ofScalarsSum, FormalMultilinearSeries.ofScalars_sum_eq]
    simp [egf, c, smul_eq_mul]
  rw [hrad, heq] at hps
  have := hps.analyticOnNhd
  simpa using this

/-- **Jensen ⇒ real zeros.** If `F(w) = ∑ α(j) w^j / j!` is entire and not identically zero, and every
Jensen polynomial `J^{d,0}_α` is hyperbolic, then every zero of `F` is real. -/
theorem im_eq_zero_of_jensen {α : ℕ → ℝ} (hα : EntireEgf α)
    (hJ : ∀ d, IsHyperbolic (jensenPoly α d 0)) (hF : ∃ w, egf α w ≠ 0) {w₀ : ℂ}
    (hw₀ : egf α w₀ = 0) : w₀.im = 0 := by
  by_contra hne
  set x₀ := w₀.re
  set y₀ := w₀.im
  have hzero : ∀ t : ℝ, |t| ≤ |y₀| → egf α ((x₀ : ℂ) + t * I) = 0 := by
    intro t ht
    have h := norm_egf_mono hα hJ x₀ t y₀ ht
    have hw : (x₀ : ℂ) + y₀ * I = w₀ := Complex.re_add_im w₀
    rw [hw, hw₀, norm_zero] at h
    exact norm_le_zero_iff.mp h
  -- zeros `x₀ + i y₀/(n+2)` accumulate at `x₀`
  set u : ℕ → ℂ := fun n => (x₀ : ℂ) + ((y₀ / (n + 2) : ℝ) : ℂ) * I
  have hu0 : ∀ n, egf α (u n) = 0 := by
    intro n
    apply hzero
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < n + 2)]
    exact div_le_self (abs_nonneg _) (by linarith)
  have hlim : Tendsto u atTop (𝓝[≠] (x₀ : ℂ)) := by
    rw [tendsto_nhdsWithin_iff]
    constructor
    · have h1 : Tendsto (fun n : ℕ => y₀ / ((n : ℝ) + 2)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop)
      have h2 := ((continuous_ofReal.tendsto _).comp h1).mul_const I
      have h3 := (tendsto_const_nhds (x := (x₀ : ℂ))).add h2
      simpa [u, Function.comp_def] using h3
    · refine Eventually.of_forall fun n => ?_
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff, u]
      intro h
      have := congrArg Complex.im h
      have e : ((x₀ : ℂ) + ((y₀ / (n + 2) : ℝ) : ℂ) * I).im = y₀ / (n + 2) := by
        rw [Complex.add_im, Complex.ofReal_im, Complex.mul_I_im, Complex.ofReal_re, zero_add]
      rw [e, Complex.ofReal_im] at this
      have hpos : (0 : ℝ) < n + 2 := by positivity
      exact hne (by simpa [hpos.ne'] using this)
  have hfreq : ∃ᶠ z in 𝓝[≠] (x₀ : ℂ), egf α z = 0 :=
    hlim.frequently (Frequently.of_forall hu0)
  have hall := (analyticOnNhd_egf hα).eqOn_zero_of_preconnected_of_frequently_eq_zero
    isPreconnected_univ (Set.mem_univ _) hfreq
  obtain ⟨w, hw⟩ := hF
  exact hw (hall (Set.mem_univ w))

end JensenPolya
