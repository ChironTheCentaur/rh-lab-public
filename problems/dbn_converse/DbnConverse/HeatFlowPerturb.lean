import DbnConverse.HeatFlowEuler

/-
**Heat-flow rung D4c-4a: Cauchy estimates for `E` and the bounds for `P_N − ζ(s_B)`.**

HB arXiv:2610.12803 (not refereed), main.tex sha256 143b57ba, Prop. two-density proof (main.tex:1098-1124):

* `cauchy_two`, `cauchy_eta`: `|E| ≤ 2·10⁻⁶` on the disk of radius `1/20` gives `|E'(z₀)| ≤ η₁ = 4·10⁻⁵`
  and `|E''(z₀)| ≤ η₂ = 16·10⁻⁴` (main.tex:1045, 1108-1109);
* `deriv2_comp`, `LSeries_derivs`, `dirichlet_comp_bounds`: a Dirichlet series in a moving variable
  `s(z)` has `|g| ≤ A₀`, `|g'| ≤ c₁A₁`, `|g''| ≤ c₂A₂ + κA₁` with `A_j = Σ |c_n| (log n)^j n^{-σ}`;
* `hw`, `PN`, `pc`, `PN_sub_zeta`, `perturb_bounds`: HB's `h_n`, `P_N(s,t)` and the coefficients of
  `P_N − ζ` (`h_n − 1` up to `N`, `−1` beyond), and the three bounds for `P_N(s_B) − ζ(s_B)`.

No hypotheses, no `sorry`. The sums `A_j` are not yet compared with HB's `δ_j` (that needs the heat-weight
estimate `h_n n^{-Re s_B} ≤ n^{-u₈}` beyond `N₁` and the integral test: D4c-4b/4c). Still to come
(HYPOTHESES.md): the reflected sum `R` (`ρ_j`), Lemma approx as a Prop, D4c-5 assembly.
-/

open Complex Filter Topology Metric LSeries

noncomputable section

namespace DbnConverse.HeatFlow.Perturb

open DbnConverse.HeatFlow.TwoDensity

/-- **Cauchy's estimates, orders one and two**: `|f| ≤ M` on the circle of radius `r` about `c`
gives `|f'(c)| ≤ M/r` and `|f''(c)| ≤ 2M/r²`. -/
theorem cauchy_two {f : ℂ → ℂ} {c : ℂ} {r M : ℝ} (hr : 0 < r) (hf : DiffContOnCl ℂ f (ball c r))
    (hM : ∀ z ∈ sphere c r, ‖f z‖ ≤ M) :
    ‖deriv f c‖ ≤ M / r ∧ ‖deriv (deriv f) c‖ ≤ 2 * M / r ^ 2 := by
  refine ⟨Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr hf hM, ?_⟩
  have h := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le 2 hr hf hM
  simpa [iteratedDeriv_succ, iteratedDeriv_one] using h

/-- **HB's `η₁, η₂`** (main.tex:1045, 1106-1109): `E` holomorphic on the closed disk of radius `1/20`
with `|E| < 2·10⁻⁶` there gives `|E'(z₀)| ≤ 4·10⁻⁵ = η₁` and `|E''(z₀)| ≤ 16·10⁻⁴ = η₂`. -/
theorem cauchy_eta {E : ℂ → ℂ} {z₀ : ℂ} (hE : DifferentiableOn ℂ E (closedBall z₀ (1 / 20)))
    (hb : ∀ z ∈ closedBall z₀ (1 / 20), ‖E z‖ ≤ 2 / 10 ^ 6) :
    ‖deriv E z₀‖ ≤ 4 / 10 ^ 5 ∧ ‖deriv (deriv E) z₀‖ ≤ 16 / 10 ^ 4 := by
  have hc : DiffContOnCl ℂ E (ball z₀ (1 / 20)) := hE.diffContOnCl_ball subset_rfl
  obtain ⟨h1, h2⟩ := cauchy_two (by norm_num) hc fun z hz => hb z (sphere_subset_closedBall hz)
  constructor
  · calc ‖deriv E z₀‖ ≤ 2 / 10 ^ 6 / (1 / 20) := h1
      _ = 4 / 10 ^ 5 := by norm_num
  · calc ‖deriv (deriv E) z₀‖ ≤ 2 * (2 / 10 ^ 6) / (1 / 20) ^ 2 := h2
      _ = 16 / 10 ^ 4 := by norm_num

/-- Chain rule to second order at a point, for maps holomorphic near the point. -/
theorem deriv2_comp {g s : ℂ → ℂ} {z₀ : ℂ} (hs : ∀ᶠ z in 𝓝 z₀, DifferentiableAt ℂ s z)
    (hg : ∀ᶠ w in 𝓝 (s z₀), DifferentiableAt ℂ g w) :
    deriv (fun z => g (s z)) z₀ = deriv g (s z₀) * deriv s z₀ ∧
    deriv (deriv fun z => g (s z)) z₀ =
      deriv (deriv g) (s z₀) * deriv s z₀ ^ 2 + deriv g (s z₀) * deriv (deriv s) z₀ := by
  have as := analyticAt_of_eventually hs
  have ag := analyticAt_of_eventually hg
  have hgs : ∀ᶠ z in 𝓝 z₀, DifferentiableAt ℂ g (s z) := as.continuousAt.eventually hg
  have hR : (deriv fun z => g (s z)) =ᶠ[𝓝 z₀] fun z => deriv g (s z) * deriv s z := by
    filter_upwards [hs, hgs] with z h1 h2
    exact deriv_comp z h2 h1
  refine ⟨hR.self_of_nhds, ?_⟩
  rw [hR.deriv_eq]
  have d1 : HasDerivAt (fun z => deriv g (s z)) (deriv (deriv g) (s z₀) * deriv s z₀) z₀ :=
    ag.deriv.differentiableAt.hasDerivAt.comp z₀ as.differentiableAt.hasDerivAt
  have d2 : HasDerivAt (deriv s) (deriv (deriv s) z₀) z₀ := as.deriv.differentiableAt.hasDerivAt
  have h3 : deriv (fun z => deriv g (s z) * deriv s z) z₀ = _ := (d1.mul d2).deriv
  rw [h3]
  ring

/-- An L-series is holomorphic near any point strictly right of its abscissa. -/
lemma LSeries_eventually_diff {c : ℕ → ℂ} {w : ℂ} (h : abscissaOfAbsConv c < w.re) :
    ∀ᶠ v in 𝓝 w, DifferentiableAt ℂ (LSeries c) v :=
  Filter.eventually_of_mem ((isOpen_re_gt_EReal _).mem_nhds h) fun _ hv =>
    (LSeries_hasDerivAt hv).differentiableAt

/-- The first two derivatives of an L-series: `L' = −L(log·c)`, `L'' = L(log²·c)`. -/
lemma LSeries_derivs {c : ℕ → ℂ} {w : ℂ} (h : abscissaOfAbsConv c < w.re) :
    deriv (LSeries c) w = -LSeries (logMul c) w ∧
    deriv (deriv (LSeries c)) w = LSeries (logMul (logMul c)) w := by
  refine ⟨LSeries_deriv h, ?_⟩
  have hE : deriv (LSeries c) =ᶠ[𝓝 w] -LSeries (logMul c) :=
    Filter.eventuallyEq_of_mem ((isOpen_re_gt_EReal _).mem_nhds h) LSeries_deriv_eqOn
  rw [hE.deriv_eq, deriv.neg']
  show -deriv (LSeries (logMul c)) w = _
  rw [LSeries_deriv (by simpa using h), neg_neg]

/-- **Termwise bounds for a Dirichlet series in a moving variable** (HB main.tex:1112-1124, the
step "termwise differentiation then gives"). For `g = L(c) ∘ s` with `σ ≤ Re s(z₀)` right of the
abscissa of `c`, and `A_j = Σ |c_n| (log n)^j n^{-σ}`:
`|g(z₀)| ≤ A₀`, `|g'(z₀)| ≤ c₁A₁`, `|g''(z₀)| ≤ c₂A₂ + κA₁`, whenever
`|s'(z₀)| ≤ c₁`, `|s'(z₀)|² ≤ c₂`, `|s''(z₀)| ≤ κ`. -/
theorem dirichlet_comp_bounds {c : ℕ → ℂ} {s : ℂ → ℂ} {z₀ : ℂ} {σ c1 c2 κ : ℝ}
    (hs : ∀ᶠ z in 𝓝 z₀, DifferentiableAt ℂ s z) (habs : abscissaOfAbsConv c < σ)
    (hσ : σ ≤ (s z₀).re) (hs1 : ‖deriv s z₀‖ ≤ c1) (hs1sq : ‖deriv s z₀‖ ^ 2 ≤ c2)
    (hs2 : ‖deriv (deriv s) z₀‖ ≤ κ) :
    ‖LSeries c (s z₀)‖ ≤ ∑' n, ‖term c σ n‖ ∧
    ‖deriv (fun z => LSeries c (s z)) z₀‖ ≤ c1 * ∑' n, ‖term (logMul c) σ n‖ ∧
    ‖deriv (deriv fun z => LSeries c (s z)) z₀‖ ≤
      c2 * ∑' n, ‖term (logMul (logMul c)) σ n‖ + κ * ∑' n, ‖term (logMul c) σ n‖ := by
  have hw : abscissaOfAbsConv c < (s z₀).re := habs.trans_le (by exact_mod_cast hσ)
  have sum0 : LSeriesSummable c σ := LSeriesSummable_of_abscissaOfAbsConv_lt_re (by simpa using habs)
  have sum1 : LSeriesSummable (logMul c) σ :=
    LSeriesSummable_of_abscissaOfAbsConv_lt_re (by simpa using habs)
  have sum2 : LSeriesSummable (logMul (logMul c)) σ :=
    LSeriesSummable_of_abscissaOfAbsConv_lt_re (by simpa using habs)
  have b0 := norm_LSeries_le_of_le hσ sum0
  have b1 := norm_LSeries_le_of_le hσ sum1
  have b2 := norm_LSeries_le_of_le hσ sum2
  obtain ⟨d1, d2⟩ := deriv2_comp hs (LSeries_eventually_diff hw)
  obtain ⟨l1, l2⟩ := LSeries_derivs hw
  have A1 : 0 ≤ ∑' n, ‖term (logMul c) σ n‖ := tsum_nonneg fun _ => norm_nonneg _
  have A2 : 0 ≤ ∑' n, ‖term (logMul (logMul c)) σ n‖ := tsum_nonneg fun _ => norm_nonneg _
  refine ⟨b0, ?_, ?_⟩
  · rw [d1, l1, norm_mul, norm_neg, mul_comm]
    exact mul_le_mul hs1 b1 (norm_nonneg _) ((norm_nonneg _).trans hs1)
  · rw [d2, l2, l1]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, norm_neg, norm_pow]
    have e1 : ‖LSeries (logMul (logMul c)) (s z₀)‖ * ‖deriv s z₀‖ ^ 2 ≤
        c2 * ∑' n, ‖term (logMul (logMul c)) σ n‖ := by
      rw [mul_comm]; exact mul_le_mul hs1sq b2 (norm_nonneg _) ((pow_nonneg (norm_nonneg _) 2).trans hs1sq)
    have e2 : ‖LSeries (logMul c) (s z₀)‖ * ‖deriv (deriv s) z₀‖ ≤
        κ * ∑' n, ‖term (logMul c) σ n‖ := by
      rw [mul_comm]; exact mul_le_mul hs2 b1 (norm_nonneg _) ((norm_nonneg _).trans hs2)
    linarith

/-- `‖term (logMul^j c) σ n‖ = |c n| (log n)^j n^{-σ}` for `n ≥ 1` (the three `A_j` summands). -/
lemma norm_term_logMul (c : ℕ → ℂ) (σ : ℝ) {n : ℕ} (hn : n ≠ 0) :
    ‖term c σ n‖ = ‖c n‖ * (n : ℝ) ^ (-σ) ∧
    ‖term (logMul c) σ n‖ = ‖c n‖ * Real.log n * (n : ℝ) ^ (-σ) ∧
    ‖term (logMul (logMul c)) σ n‖ = ‖c n‖ * Real.log n ^ 2 * (n : ℝ) ^ (-σ) := by
  have hl : 0 ≤ Real.log n := Real.log_natCast_nonneg n
  have hp : ‖(n : ℂ) ^ (σ : ℂ)‖ = (n : ℝ) ^ σ := by
    rw [norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn)]; simp
  have hnp : (0 : ℝ) < (n : ℝ) ^ σ := Real.rpow_pos_of_pos (by exact_mod_cast Nat.pos_of_ne_zero hn) σ
  have hlog : ‖Complex.log (n : ℂ)‖ = Real.log n := by
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_log (Nat.cast_nonneg n), norm_real,
      Real.norm_of_nonneg hl]
  have hi : ‖((n : ℂ) ^ (σ : ℂ))⁻¹‖ = ((n : ℝ) ^ σ)⁻¹ := by rw [norm_inv, hp]
  simp only [term_of_ne_zero hn, logMul, norm_mul, hlog, div_eq_mul_inv, hi,
    Real.rpow_neg (Nat.cast_nonneg n)]
  refine ⟨trivial, by ring, by ring⟩

/-- HB's heat weight `h_n = e^{t log² n / 4}` (main.tex:225). -/
def hw (t : ℝ) (n : ℕ) : ℝ := Real.exp (t * Real.log n ^ 2 / 4)

/-- HB's `P_N(s,t) = Σ_{n=1}^N h_n n^{-s}` (main.tex:225), written with `/ n^s`. -/
def PN (t : ℝ) (N : ℕ) (s : ℂ) : ℂ := ∑ n ∈ Finset.Icc 1 N, (hw t n : ℂ) / (n : ℂ) ^ s

/-- Coefficients of `P_N(s,t) − ζ(s)`: `h_n − 1` for `n ≤ N`, `−1` beyond (main.tex:1113-1115). -/
def pc (t : ℝ) (N : ℕ) (n : ℕ) : ℂ := if n ≤ N then ((hw t n - 1 : ℝ) : ℂ) else -1

lemma abscissa_pc_le (t : ℝ) (N : ℕ) : abscissaOfAbsConv (pc t N) ≤ 1 := by
  apply LSeries.abscissaOfAbsConv_le_one_of_isBigO_one
  refine Asymptotics.IsBigO.of_bound 1 (eventually_atTop.2 ⟨N + 1, fun n hn => ?_⟩)
  have : ¬ n ≤ N := by omega
  simp [pc, this]

/-- `P_N(s,t) − ζ(s) = L(pc, s)` for `Re s > 1`. -/
lemma PN_sub_zeta (t : ℝ) (N : ℕ) {s : ℂ} (hs : 1 < s.re) :
    PN t N s - riemannZeta s = LSeries (pc t N) s := by
  set f : ℕ → ℂ := fun n => if n ≤ N then (hw t n : ℂ) else 0 with hf
  have hfin : ∀ n ∉ Finset.range (N + 1), term f s n = 0 := by
    intro n hn
    have : ¬ n ≤ N := by simp at hn; omega
    simp [term, hf, this]
  have hsumf : LSeriesSummable f s := summable_of_ne_finset_zero hfin
  have hLf : LSeries f s = PN t N s := by
    rw [LSeries, tsum_eq_sum hfin]
    symm
    calc PN t N s = ∑ n ∈ Finset.Icc 1 N, term f s n := by
          refine Finset.sum_congr rfl fun n hn => ?_
          have h0 : n ≠ 0 := by simp at hn; omega
          have hN : n ≤ N := by simp at hn; omega
          simp [term_of_ne_zero h0, hf, hN]
      _ = ∑ n ∈ Finset.range (N + 1), term f s n := by
          refine Finset.sum_subset (fun n hn => ?_) (fun n hn hn' => ?_)
          · simp only [Finset.mem_Icc, Finset.mem_range] at hn ⊢; omega
          · have : n = 0 := by simp only [Finset.mem_Icc, Finset.mem_range] at hn hn'; omega
            subst this; simp
  have hpc : pc t N = f - 1 := by
    funext n
    by_cases h : n ≤ N <;> simp [pc, hf, h]
  rw [hpc, LSeries_sub hsumf (LSeriesSummable_one_iff.mpr hs), hLf, LSeries_one_eq_riemannZeta hs]

/-- **`|P − ζ(s_B)|` and its derivatives** (HB main.tex:1112-1124, cutoff `N` fixed): with
`A_j = Σ |pc_n| (log n)^j n^{-σ}` and `1 < σ ≤ Re s(z₀)`,
`|P_N(s) − ζ(s)| ≤ A₀`, `|(…)'| ≤ c₁A₁`, `|(…)''| ≤ c₂A₂ + κA₁` at `z₀`. -/
theorem perturb_bounds {t : ℝ} {N : ℕ} {s : ℂ → ℂ} {z₀ : ℂ} {σ c1 c2 κ : ℝ}
    (hs : ∀ᶠ z in 𝓝 z₀, DifferentiableAt ℂ s z) (h1 : 1 < σ)
    (hσ : σ ≤ (s z₀).re) (hs1 : ‖deriv s z₀‖ ≤ c1) (hs1sq : ‖deriv s z₀‖ ^ 2 ≤ c2)
    (hs2 : ‖deriv (deriv s) z₀‖ ≤ κ) :
    ‖PN t N (s z₀) - riemannZeta (s z₀)‖ ≤ ∑' n, ‖term (pc t N) σ n‖ ∧
    ‖deriv (fun z => PN t N (s z) - riemannZeta (s z)) z₀‖ ≤
      c1 * ∑' n, ‖term (logMul (pc t N)) σ n‖ ∧
    ‖deriv (deriv fun z => PN t N (s z) - riemannZeta (s z)) z₀‖ ≤
      c2 * ∑' n, ‖term (logMul (logMul (pc t N))) σ n‖ +
        κ * ∑' n, ‖term (logMul (pc t N)) σ n‖ := by
  have hcont : ContinuousAt s z₀ := hs.self_of_nhds.continuousAt
  have hre : ∀ᶠ z in 𝓝 z₀, 1 < (s z).re :=
    hcont.eventually ((isOpen_lt continuous_const continuous_re).mem_nhds (h1.trans_le hσ))
  have hE : (fun z => PN t N (s z) - riemannZeta (s z)) =ᶠ[𝓝 z₀]
      fun z => LSeries (pc t N) (s z) := hre.mono fun z hz => PN_sub_zeta t N hz
  have habs : abscissaOfAbsConv (pc t N) < σ :=
    (abscissa_pc_le t N).trans_lt (by exact_mod_cast h1)
  obtain ⟨b0, b1, b2⟩ := dirichlet_comp_bounds hs habs hσ hs1 hs1sq hs2
  refine ⟨?_, ?_, ?_⟩
  · have := hE.self_of_nhds; simp only at this; rw [this]; exact b0
  · rw [hE.deriv_eq]; exact b1
  · rw [hE.deriv.deriv_eq]; exact b2

end DbnConverse.HeatFlow.Perturb
