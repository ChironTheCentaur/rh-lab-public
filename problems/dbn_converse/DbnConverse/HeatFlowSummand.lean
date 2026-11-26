import DbnConverse.HeatFlowWeights

/-!
# Heat-flow rung D4d-5b: `SummandErr` proved

R. Hakimoglu-Brown, arXiv:2610.12803 (not refereed; main.tex sha256 143b57ba…), proof of Lemma approx,
main.tex:344-366 ("Errors in the summands"), which re-derives Polymath15 Prop. 6.1 (debruijn.tex:621-682) with the
vertical Stirling bound. D4d-3 (`HeatFlowApprox.lean`) carried it as the named statement `Approx.SummandErr`. This
file proves it with no hypotheses:

* `rt_err` — for `s₀` on the line `Im s = x/2`, `|Re s₀| ≤ 3`, `x ≥ 6·10¹⁰`, `0 < t ≤ 1/5`, `1 ≤ n ≤ √(Q + t/16) + 1`:
  `‖r_{t,n}(s₀) − T₀‖ ≤ (e^{d(x)} − 1)‖T₀‖`, `T₀ = M_t(s₀) h_n n^{−s₀−(t/2)α(s₀)}`, with HB's
  `d(x) = (L²/400 + 0.626)/(x − 6.66)`.
* `summandErr : SummandErr` — the two components (`s₀ = conj w` with `Re = (1+y)/2 ∈ [2,3]`, `s₀ = v` with
  `Re = (1−y)/2 ∈ [−2,−1]`), via `T0_conj` and `γ = M_t(v)/M_t(w)`.

How. Polymath shift the Gaussian contour by `√t αₙ/2`. Here the integral stays on the real line, which avoids the
contour shift and its decay estimates:
* `r₀ₙ(s₀ + τ) = M₀(s₀) n^{−s₀} exp(αₙτ + Φ(τ) + θ((s₀+τ)/2))` for real `τ` (`r0_line`), from
  `𝓜 = M₀ e^{θ(s/2)}` (`Mcal_eq`, D4d-2's `Gamma_eq_exp`) and a branch `GM` of `log M₀` with `GM' = α` (`hasDerivAt_GM`).
* `‖Φ(τ)‖ ≤ (1/x + 6/x²)τ²/2` by second-order Taylor along the horizontal line (`taylor2`; `|α'| ≤ 1/x + 6/x²` holds
  on the whole line `Im s = x/2`), and `‖θ‖ ≤ 1/(3x) + 2/(3x²)` (`Stirling.norm_theta_le`) (`norm_err_line`).
* The main term is exact: `∫ e^{−v²} e^{αₙ√t v} dv = √π e^{tαₙ²/4}` (Mathlib `integral_cexp_quadratic`), and
  `M₀(s₀) n^{−s₀} e^{tαₙ²/4} = T₀` (`T0_eq`).
* The error is `≤ ‖M₀ n^{−s₀}‖ ∫ e^{−v²+βv}(e^{av²+b} − 1)`, `β = √t Re αₙ`, `a = (1/x + 6/x²)t/2`, a real Gaussian
  (`integral_exp_quad`). Relative to `‖T₀‖ = ‖M₀ n^{−s₀}‖ e^{t(Re²αₙ − Im²αₙ)/4}` this is
  `e^{t Im²αₙ/4}(e^b (1−a)^{−1/2} e^{tRe²αₙ a/(4(1−a))} − 1)`. The extra factor `e^{t Im²αₙ/4} ≤ e^{0.128}`
  (`|Im α| ≤ 8/5`, `abs_im_α_le`) is what staying on the real line costs; with `|Re αₙ| ≤ L/2 + 1/1000`
  (`abs_re_αn_le`) the total is about `(L²/700 + 0.50)/x`, inside HB's `d(x) ≈ (L²/400 + 0.626)/x` (`summand_num`).

Consequences: `approxDisk_of_props'''` and `deBruijnNewmanConstant_le_heatFlow_of_approxProps'''` drop `SummandErr`
(five named statements remain: `RSFormula`, `RSResidues`, `AriasRS`, `RemainderFromArias`, `NormaliseR`).
-/

open Complex MeasureTheory Set ComplexConjugate
open scoped Real

noncomputable section

namespace DbnConverse.HeatFlow.Summand

open DbnConverse.HeatFlow.Approx DeBruijnNewman DbnConverse.HeatFlow.Normalizer DbnConverse.HeatFlow.Perturb
  DbnConverse.HeatFlow.Assembly DbnConverse.HeatFlow.PointBounds DbnConverse.HeatFlow

/-! ### Generic analysis: second-order Taylor on ℝ, `‖e^z − 1‖`, Gaussian integrals -/


/-- Second-order Taylor bound on `[0, Δ]`. -/
lemma taylor2_nonneg {φ φ' : ℝ → ℂ} {C : ℝ} (hd : ∀ τ, HasDerivAt φ (φ' τ) τ) (h0 : φ 0 = 0)
    (hb : ∀ τ, 0 ≤ τ → ‖φ' τ‖ ≤ C * τ) {Δ : ℝ} (hΔ : 0 ≤ Δ) : ‖φ Δ‖ ≤ C * Δ ^ 2 / 2 := by
  have hB : ∀ x, HasDerivAt (fun τ : ℝ => C * τ ^ 2 / 2) (C * x) x := by
    intro x
    have := ((hasDerivAt_pow 2 x).const_mul C).div_const 2
    convert this using 1; ring
  refine image_norm_le_of_norm_deriv_right_le_deriv_boundary (a := 0) (b := Δ)
    (fun x _ => (hd x).continuousAt.continuousWithinAt) (fun x _ => (hd x).hasDerivWithinAt)
    (by simp [h0]) hB (fun x hx => hb x hx.1) ⟨hΔ, le_rfl⟩

/-- Second-order Taylor bound, both signs: `φ 0 = 0`, `‖φ'(τ)‖ ≤ C|τ|` give `‖φ(Δ)‖ ≤ CΔ²/2`. -/
lemma taylor2 {φ φ' : ℝ → ℂ} {C : ℝ} (hd : ∀ τ, HasDerivAt φ (φ' τ) τ) (h0 : φ 0 = 0)
    (hb : ∀ τ, ‖φ' τ‖ ≤ C * |τ|) (Δ : ℝ) : ‖φ Δ‖ ≤ C * Δ ^ 2 / 2 := by
  rcases le_total 0 Δ with hΔ | hΔ
  · exact taylor2_nonneg hd h0 (fun τ hτ => by simpa [abs_of_nonneg hτ] using hb τ) hΔ
  · have hd' : ∀ τ, HasDerivAt (fun τ => φ (-τ)) ((-1 : ℝ) • φ' (-τ)) τ := by
      intro τ
      exact (hd (-τ)).scomp τ (hasDerivAt_neg τ)
    have := taylor2_nonneg hd' (by simp [h0])
      (fun τ hτ => by
        rw [norm_smul, norm_neg, norm_one, one_mul]
        simpa [abs_of_nonneg hτ] using hb (-τ)) (neg_nonneg.2 hΔ)
    simpa using this

/-- `‖e^z − 1‖ ≤ e^{‖z‖} − 1`. -/
lemma norm_cexp_sub_one_le (z : ℂ) : ‖cexp z - 1‖ ≤ Real.exp ‖z‖ - 1 := by
  have hd : ∀ τ : ℝ, HasDerivAt (fun τ : ℝ => cexp (τ * z) - 1) (cexp (τ * z) * z) τ := by
    intro τ
    have := ((hasDerivAt_id (τ : ℂ)).mul_const z).cexp.comp_ofReal
    simpa using this.sub_const 1
  have hB : ∀ x, HasDerivAt (fun τ : ℝ => Real.exp (τ * ‖z‖) - 1) (Real.exp (x * ‖z‖) * ‖z‖) x := by
    intro x
    simpa using (((hasDerivAt_id x).mul_const ‖z‖).exp).sub_const 1
  have := image_norm_le_of_norm_deriv_right_le_deriv_boundary (a := 0) (b := 1)
    (f := fun τ : ℝ => cexp (τ * z) - 1)
    (fun x _ => (hd x).continuousAt.continuousWithinAt) (fun x _ => (hd x).hasDerivWithinAt)
    (by simp) hB (fun x hx => by
      rw [norm_mul, Complex.norm_exp]
      gcongr
      calc (↑x * z).re ≤ ‖(x : ℂ) * z‖ := re_le_norm _
        _ = x * ‖z‖ := by rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hx.1])
    (show (1 : ℝ) ∈ Icc 0 1 by simp)
  simpa using this

/-- Real Gaussian with a linear term: `∫ e^{−q v² + β v} = √(π/q) e^{β²/(4q)}`. -/
lemma integral_exp_quad {q : ℝ} (hq : 0 < q) (β : ℝ) :
    ∫ v : ℝ, Real.exp (-q * v ^ 2 + β * v) = Real.sqrt (π / q) * Real.exp (β ^ 2 / (4 * q)) := by
  have h := integral_cexp_quadratic (b := -(q : ℂ)) (by simpa using hq) (β : ℂ) 0
  have e1 : (fun v : ℝ => cexp (-(q : ℂ) * v ^ 2 + β * v + 0)) =
      fun v : ℝ => ((Real.exp (-q * v ^ 2 + β * v) : ℝ) : ℂ) := by
    funext v; rw [ofReal_exp]; push_cast; ring_nf
  rw [e1, integral_complex_ofReal] at h
  have e2 : ((π : ℂ) / -(-(q : ℂ))) ^ (1 / 2 : ℂ) = ((Real.sqrt (π / q) : ℝ) : ℂ) := by
    rw [neg_neg, Real.sqrt_eq_rpow, ← ofReal_div, ofReal_cpow (by positivity)]
    push_cast; ring_nf
  have e3 : cexp (0 - (β : ℂ) ^ 2 / (4 * -(q : ℂ))) = ((Real.exp (β ^ 2 / (4 * q)) : ℝ) : ℂ) := by
    rw [ofReal_exp]; congr 1; push_cast; field_simp; ring
  rw [e2, e3, ← ofReal_mul] at h
  exact_mod_cast h

lemma integrable_exp_quad {q : ℝ} (hq : 0 < q) (β : ℝ) :
    Integrable (fun v : ℝ => Real.exp (-q * v ^ 2 + β * v)) := by
  have h := (integrable_cexp_quadratic (b := (q : ℂ)) (by simpa using hq) (β : ℂ) 0).re
  refine h.congr (Filter.Eventually.of_forall fun v => ?_)
  simp only
  rw [show -(q : ℂ) * (v : ℂ) ^ 2 + β * v + 0 = ((-q * v ^ 2 + β * v : ℝ) : ℂ) by push_cast; ring,
    ← ofReal_exp]
  exact Complex.ofReal_re _

/-- Complex Gaussian against `e^{c v}`: `∫ e^{−v²} e^{c v} = √π e^{c²/4}`. -/
lemma integral_gauss_lin (c : ℂ) :
    ∫ v : ℝ, cexp (-(v : ℂ) ^ 2) * cexp (c * v) = ((Real.sqrt π : ℝ) : ℂ) * cexp (c ^ 2 / 4) := by
  have h := integral_cexp_quadratic (b := -1) (by simp) c 0
  have e1 : (fun v : ℝ => cexp (-(v : ℂ) ^ 2) * cexp (c * v)) =
      fun v : ℝ => cexp (-1 * (v : ℂ) ^ 2 + c * v + 0) := by
    funext v; rw [← Complex.exp_add]; ring_nf
  rw [e1, h]
  congr 1
  · rw [neg_neg, div_one, Real.sqrt_eq_rpow, ofReal_cpow Real.pi_pos.le]; push_cast; ring_nf
  · congr 1; ring

lemma integrable_gauss_lin (c : ℂ) :
    Integrable (fun v : ℝ => cexp (-(v : ℂ) ^ 2) * cexp (c * v)) := by
  have h := integrable_cexp_quadratic (b := 1) (by simp) c 0
  refine h.congr (Filter.Eventually.of_forall fun v => ?_)
  simp only; rw [← Complex.exp_add]; ring_nf


/-! ### The scalar inequality -/



lemma Lq_nonneg {x : ℝ} (hx : 6 * 10 ^ 10 ≤ x) : 0 ≤ Lq x := by
  unfold Lq; apply Real.log_nonneg
  rw [le_div_iff₀ (by positivity)]; nlinarith [Real.pi_lt_d2]

/-- `L² ≤ x/3`. -/
lemma Lq_sq_le {x : ℝ} (hx : 6 * 10 ^ 10 ≤ x) : Lq x ^ 2 ≤ x / 3 := by
  have hpi := Real.pi_gt_three
  have hy : 0 < x / (4 * π) := by positivity
  have h1 : Real.log (Real.sqrt (x / (4 * π))) ≤ Real.sqrt (x / (4 * π)) - 1 :=
    Real.log_le_sub_one_of_pos (Real.sqrt_pos.2 hy)
  rw [Real.log_sqrt hy.le] at h1
  have h0 := Lq_nonneg hx
  have hs := Real.sq_sqrt hy.le
  have hs0 := Real.sqrt_nonneg (x / (4 * π))
  have hL : Lq x ≤ 2 * Real.sqrt (x / (4 * π)) := by unfold Lq; linarith
  have : Lq x ^ 2 ≤ 4 * (x / (4 * π)) := by nlinarith
  calc Lq x ^ 2 ≤ 4 * (x / (4 * π)) := this
    _ = x / π := by field_simp
    _ ≤ x / 3 := by gcongr

set_option maxHeartbeats 2000000 in
/-- The scalar inequality closing `SummandErr`. -/
lemma summand_num {x t a b ρ ι : ℝ} (hx : 6 * 10 ^ 10 ≤ x) (ht0 : 0 ≤ t) (ht : t ≤ 1 / 5)
    (ha0 : 0 ≤ a) (ha : a ≤ t * (1 / x + 6 / x ^ 2) / 2) (hb0 : 0 ≤ b) (hb : b ≤ 1 / (3 * x) + 2 / (3 * x ^ 2))
    (hρ : |ρ| ≤ Lq x / 2 + 1 / 1000) (hι : |ι| ≤ 8 / 5) :
    Real.exp (t * ι ^ 2 / 4) * (Real.exp b / Real.sqrt (1 - a) * Real.exp (t * ρ ^ 2 * a / (4 * (1 - a))) - 1)
      ≤ Real.exp (dX x) - 1 := by
  have hx0 : 0 < x := lt_of_lt_of_le (by norm_num) hx
  set L := Lq x with hLdef
  have hL0 : 0 ≤ L := Lq_nonneg hx
  have hL2 : L ^ 2 ≤ x / 3 := Lq_sq_le hx
  have hxinv : 1 / x ≤ 1 / (6 * 10 ^ 10) := by gcongr
  have hix : 0 < 1 / x := by positivity
  have hx2 : 6 / x ^ 2 ≤ 1 / x * (1 / 10 ^ 10) := by
    rw [show 6 / x ^ 2 = 1 / x * (6 / x) by ring]
    refine mul_le_mul_of_nonneg_left ?_ hix.le
    rw [div_le_iff₀ hx0]; linarith
  have hx2b : 2 / (3 * x ^ 2) ≤ 1 / x * (1 / 10 ^ 10) := by
    rw [show 2 / (3 * x ^ 2) = 1 / x * (2 / (3 * x)) by field_simp]
    refine mul_le_mul_of_nonneg_left ?_ hix.le
    rw [div_le_iff₀ (by positivity)]; linarith
  -- a ≤ 0.10000001/x, b ≤ 0.33333334/x
  have ha1 : a ≤ 0.10000001 * (1 / x) := by
    have : t * (1 / x + 6 / x ^ 2) / 2 ≤ (1 / 5) * (1 / x + 1 / x * (1 / 10 ^ 10)) / 2 := by gcongr
    nlinarith
  have hb1 : b ≤ 0.33333334 * (1 / x) := by
    have : 1 / (3 * x) = 1 / 3 * (1 / x) := by ring
    nlinarith
  have ha_small : a ≤ 1 / 1000 := by nlinarith
  -- ρ² ≤ (L/2 + 1/1000)²
  have hρ2 : ρ ^ 2 ≤ (L / 2 + 1 / 1000) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hρ 2
  set u := t * ρ ^ 2 * a / (4 * (1 - a)) with hu
  have h1a : 0 < 1 - a := by linarith
  have hu0 : 0 ≤ u := by positivity
  -- u ≤ 0.00501 (L/2+1/1000)² / x
  have hu1 : u ≤ 0.00501 * (L / 2 + 1 / 1000) ^ 2 * (1 / x) := by
    rw [hu, div_le_iff₀ (by positivity)]
    have hP : 0 ≤ (L / 2 + 1 / 1000) ^ 2 := by positivity
    have e1 : t * ρ ^ 2 * a ≤ (1 / 5) * (L / 2 + 1 / 1000) ^ 2 * (0.10000001 * (1 / x)) := by
      gcongr
    have e2 : (0.999 : ℝ) * 4 ≤ 4 * (1 - a) := by linarith
    nlinarith [mul_nonneg hP hix.le]
  set Y := b + u with hY
  have hY0 : 0 ≤ Y := by positivity
  -- Y ≤ 1/1000
  have hPL : (L / 2 + 1 / 1000) ^ 2 ≤ x / 6 + 1 := by nlinarith
  have hY1 : Y ≤ 1 / 1000 := by
    have : 0.00501 * (L / 2 + 1 / 1000) ^ 2 * (1 / x) ≤ 0.00501 * (x / 6 + 1) * (1 / x) := by gcongr
    have e : 0.00501 * (x / 6 + 1) * (1 / x) = 0.00501 / 6 + 0.00501 * (1 / x) := by field_simp
    nlinarith
  -- the pieces
  have hexpY : Real.exp b * Real.exp u = Real.exp Y := by rw [hY, Real.exp_add]
  have hsq : 1 / Real.sqrt (1 - a) ≤ 1 + a := by
    rw [div_le_iff₀ (Real.sqrt_pos.2 h1a)]
    have hs := Real.sq_sqrt h1a.le
    have hs0 := Real.sqrt_nonneg (1 - a)
    -- (1+a)√(1-a) ≥ 1  ⇐  (1+a)²(1-a) ≥ 1
    have hk : 1 ≤ (1 + a) ^ 2 * (1 - a) := by
      nlinarith [mul_nonneg ha0 (show 0 ≤ 1 - a - a ^ 2 by nlinarith)]
    have hq2 : 1 ≤ ((1 + a) * Real.sqrt (1 - a)) ^ 2 := by rw [mul_pow, hs]; exact hk
    have hq0 : 0 ≤ (1 + a) * Real.sqrt (1 - a) := by positivity
    nlinarith
  have hEY : Real.exp Y ≤ 1 / (1 - Y) := Real.exp_bound_div_one_sub_of_interval hY0 (by linarith)
  have hinner : Real.exp b / Real.sqrt (1 - a) * Real.exp u - 1 ≤ (a + Y) / (1 - Y) := by
    have : Real.exp b / Real.sqrt (1 - a) * Real.exp u = Real.exp Y * (1 / Real.sqrt (1 - a)) := by
      rw [← hexpY]; ring
    rw [this]
    have h1Y : 0 < 1 - Y := by linarith
    calc Real.exp Y * (1 / Real.sqrt (1 - a)) - 1 ≤ 1 / (1 - Y) * (1 + a) - 1 := by
          have := mul_le_mul hEY hsq (by positivity) (by positivity)
          linarith
      _ = (a + Y) / (1 - Y) := by field_simp; ring
  have hk : t * ι ^ 2 / 4 ≤ 0.128 := by
    have : ι ^ 2 ≤ (8 / 5) ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hι 2
    nlinarith [sq_nonneg ι]
  have hK : Real.exp (t * ι ^ 2 / 4) ≤ 1 / (1 - 0.128) :=
    (Real.exp_le_exp.2 hk).trans (Real.exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num))
  have hR0 : 0 ≤ (a + Y) / (1 - Y) := div_nonneg (by linarith) (by linarith)
  have step1 : Real.exp (t * ι ^ 2 / 4) * (Real.exp b / Real.sqrt (1 - a) * Real.exp u - 1)
      ≤ 1 / (1 - 0.128) * ((a + Y) / (1 - Y)) :=
    (mul_le_mul_of_nonneg_left hinner (Real.exp_pos _).le).trans
      (mul_le_mul_of_nonneg_right hK hR0)
  have hd : dX x ≤ Real.exp (dX x) - 1 := by linarith [Real.add_one_le_exp (dX x)]
  refine step1.trans (le_trans ?_ hd)
  -- final scalar comparison
  unfold dX
  rw [← hLdef]
  have hx66 : 0 < x - 6.66 := by linarith
  have h1Y : 0.999 ≤ 1 - Y := by linarith
  have hAY : (a + Y) * x ≤ 0.4334 + 0.00501 * (L / 2 + 1 / 1000) ^ 2 := by
    have e : (a + Y) ≤ (0.10000001 + 0.33333334 + 0.00501 * (L / 2 + 1 / 1000) ^ 2) * (1 / x) := by
      rw [hY]; nlinarith
    have := mul_le_mul_of_nonneg_right e hx0.le
    rw [show (0.10000001 + 0.33333334 + 0.00501 * (L / 2 + 1 / 1000) ^ 2) * (1 / x) * x
      = 0.10000001 + 0.33333334 + 0.00501 * (L / 2 + 1 / 1000) ^ 2 by field_simp] at this
    linarith
  rw [div_mul_div_comm, div_le_div_iff₀ (by nlinarith) hx66]
  have hAY0 : 0 ≤ a + Y := by linarith
  have hlhs : 1 * (a + Y) * (x - 6.66) ≤ 0.4334 + 0.00501 * (L / 2 + 1 / 1000) ^ 2 := by
    nlinarith
  have hrhs : (0.4334 + 0.00501 * (L / 2 + 1 / 1000) ^ 2) ≤ (L ^ 2 / 400 + 0.626) * ((1 - 0.128) * 0.999) := by
    nlinarith
  have hpos : 0 ≤ L ^ 2 / 400 + 0.626 := by positivity
  nlinarith [mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1Y (by norm_num : (0:ℝ) ≤ 1 - 0.128)) hpos]


/-! ### `log M₀`, `𝓜 = M₀ e^{θ}` and `n^{−s}` off the real axis -/

/-- A branch of `log M₀ − log(√(2π)/16)` on `Im s ≠ 0`. -/
def GM (s : ℂ) : ℂ :=
  log s + log (s - 1) + (-(s / 2) * (Real.log Real.pi : ℂ) + (s / 2 - 1 / 2) * log (s / 2) - s / 2)

lemma M0_eq_exp_GM {s : ℂ} (h : s.im ≠ 0) : M0 s = (Real.sqrt (2 * Real.pi) : ℂ) / 16 * cexp (GM s) := by
  unfold M0 GM
  rw [Complex.exp_add, Complex.exp_add, Complex.exp_log (ne_zero_of_im h),
    Complex.exp_log (sub_one_ne_zero_of_im h)]
  ring

lemma slit_im {s : ℂ} (h : s.im ≠ 0) : s ∈ slitPlane := by rw [mem_slitPlane_iff]; right; exact h

/-- `(log M₀)' = α` off the real axis. -/
lemma hasDerivAt_GM {s : ℂ} (h : s.im ≠ 0) : HasDerivAt GM (α s) s := by
  have h0 := ne_zero_of_im h
  have h1 := sub_one_ne_zero_of_im h
  have h1' : (s - 1).im ≠ 0 := by simpa using h
  have h2 : (s / 2).im ≠ 0 := by simpa using h
  have d1 := hasDerivAt_log (slit_im h)
  have d2 := (hasDerivAt_log (slit_im h1')).comp s ((hasDerivAt_id' s).sub_const (1 : ℂ))
  set E : ℂ → ℂ := fun s => -(s / 2) * (Real.log Real.pi : ℂ) + (s / 2 - 1 / 2) * log (s / 2) - s / 2 with hE
  have dE : HasDerivAt E (-(1 / 2) * (Real.log Real.pi : ℂ) + (1 / 2 * log (s / 2) +
      (s / 2 - 1 / 2) * ((s / 2)⁻¹ * (1 / 2))) - 1 / 2) s := by
    have a := ((hasDerivAt_id' s).div_const (2 : ℂ)).neg.mul_const (Real.log Real.pi : ℂ)
    have b := (((hasDerivAt_id' s).div_const (2 : ℂ)).sub_const (1 / 2 : ℂ)).mul
      ((hasDerivAt_log (slit_im h2)).comp s ((hasDerivAt_id' s).div_const (2 : ℂ)))
    have c' := (hasDerivAt_id' s).div_const (2 : ℂ)
    convert (a.add b).sub c' using 1
    · funext y; simp [E]
    · simp
  have e : GM = fun s => log s + log (s - 1) + E s := rfl
  rw [e]
  have := (d1.add d2).add dE
  refine this.congr_deriv ?_
  unfold α
  rw [log_div_two_pi_im h]
  field_simp
  ring

lemma sqrt_two_pi_eq : ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ) = cexp ((Real.log (2 * Real.pi) / 2 : ℝ) : ℂ) := by
  rw [← ofReal_exp, Real.sqrt_eq_rpow, Real.rpow_def_of_pos (by positivity)]
  congr 2; ring

/-- `𝓜(s) = M₀(s) e^{θ(s/2)}` (vertical Stirling, D4d-2) off the real axis. -/
lemma Mcal_eq {s : ℂ} (h : s.im ≠ 0) : Mcal s = M0 s * cexp (Stirling.theta (s / 2)) := by
  have h2 : (s / 2).im ≠ 0 := by simpa using h
  unfold Mcal
  rw [M0_eq_cpow, Stirling.Gamma_eq_exp h2, sqrt_two_pi_eq]
  rw [show (s / 2 - 1 / 2) * log (s / 2) - s / 2 + ((Real.log (2 * π) / 2 : ℝ) : ℂ) + Stirling.theta (s / 2)
      = ((Real.log (2 * Real.pi) / 2 : ℝ) : ℂ) + ((s / 2 - 1 / 2) * log (s / 2) - s / 2) +
        Stirling.theta (s / 2) by ring, Complex.exp_add, Complex.exp_add]
  ring

lemma natCpow_eq {n : ℕ} (hn : 1 ≤ n) (s : ℂ) : (n : ℂ) ^ s = cexp ((Real.log n : ℂ) * s) := by
  rw [cpow_def_of_ne_zero (by exact_mod_cast (show n ≠ 0 by omega)),
    show (n : ℂ) = ((n : ℝ) : ℂ) by push_cast; rfl, ← ofReal_log (Nat.cast_nonneg n)]

/-! ### The main term and the pointwise identity -/

/-- The main term `M_t(s) h_n / n^{s + (t/2)α(s)}` (HB: `γ h_n n^{−s_A}` and `h_n n^{−s_B}` after multiplying by
`B_t`). -/
def T0 (t : ℝ) (n : ℕ) (s : ℂ) : ℂ := Mt t s * ((hw t n : ℂ) / (n : ℂ) ^ (s + t / 2 * α s))

lemma T0_eq {t : ℝ} {n : ℕ} (hn : 1 ≤ n) (s : ℂ) :
    T0 t n s = M0 s * (n : ℂ) ^ (-s) * cexp (t * (α s - Real.log n) ^ 2 / 4) := by
  unfold T0 Mt hw
  rw [natCpow_eq hn, natCpow_eq hn, ofReal_exp, ← Complex.exp_sub, mul_assoc, mul_assoc, ← Complex.exp_add,
    ← Complex.exp_add]
  congr 2
  push_cast
  ring

lemma T0_conj {t : ℝ} {n : ℕ} (hn : 1 ≤ n) {s : ℂ} (h : s.im ≠ 0) : T0 t n (conj s) = conj (T0 t n s) := by
  unfold T0
  rw [Mt_conj t h, α_conj h, natCpow_eq hn, natCpow_eq hn, map_mul, map_div₀, conj_ofReal, ← exp_conj]
  simp only [map_mul, map_add, map_div₀, conj_ofReal, conj_two]

/-- The Taylor remainder of `log M₀` along the horizontal line through `s₀`. -/
def Φ (s0 : ℂ) (τ : ℝ) : ℂ := GM (s0 + τ) - GM s0 - α s0 * τ

/-- The pointwise identity behind Polymath Prop. 6.1: on the horizontal line through `s₀`,
`r₀ₙ(s₀ + τ) = M₀(s₀) n^{−s₀} exp(αₙ τ + Φ(τ) + θ((s₀+τ)/2))`, `αₙ = α(s₀) − log n`. -/
lemma r0_line {s0 : ℂ} (h : s0.im ≠ 0) {n : ℕ} (hn : 1 ≤ n) (τ : ℝ) :
    r0 n (s0 + τ) = M0 s0 * (n : ℂ) ^ (-s0) *
      cexp ((α s0 - Real.log n) * τ + (Φ s0 τ + Stirling.theta ((s0 + τ) / 2))) := by
  have hτ : (s0 + τ).im ≠ 0 := by simpa using h
  unfold r0
  rw [Mcal_eq hτ, M0_eq_exp_GM hτ, M0_eq_exp_GM h, natCpow_eq hn, natCpow_eq hn]
  have key : (α s0 - Real.log n) * τ + (Φ s0 τ + Stirling.theta ((s0 + τ) / 2)) =
      (GM (s0 + τ) + Stirling.theta ((s0 + τ) / 2) + (Real.log n : ℂ) * -(s0 + τ)) - GM s0
        - (Real.log n : ℂ) * -s0 := by
    unfold Φ; ring
  rw [key, Complex.exp_sub, Complex.exp_sub, Complex.exp_add, Complex.exp_add]
  field_simp

/-! ### Uniform bounds on the horizontal line `Im s = x/2` -/

lemma norm_α₁_line {s : ℂ} {x : ℝ} (hx : 0 < x) (him : s.im = x / 2) : ‖α₁ s‖ ≤ 1 / x + 6 / x ^ 2 := by
  have hR : (0 : ℝ) < x / 2 := by positivity
  have h1 : x / 2 ≤ ‖s‖ := by rw [← him]; exact (le_abs_self _).trans (abs_im_le_norm s)
  have h2 : x / 2 ≤ ‖s - 1‖ := by
    have : (s - 1).im = x / 2 := by simp [him]
    rw [← this]; exact (le_abs_self _).trans (abs_im_le_norm _)
  have := norm_α₁_le hR h1 h2
  have e : 1 / (2 * (x / 2)) + 3 / (2 * (x / 2) ^ 2) = 1 / x + 6 / x ^ 2 := by field_simp; ring
  linarith

lemma norm_theta_line {s : ℂ} {x : ℝ} (hx : 0 < x) (him : s.im = x / 2) :
    ‖Stirling.theta (s / 2)‖ ≤ 1 / (3 * x) + 2 / (3 * x ^ 2) := by
  have hi : (s / 2).im = x / 4 := by rw [div_ofNat_im, him]; ring
  have := Stirling.norm_theta_le (z := s / 2) (by rw [hi]; positivity)
  rw [hi, abs_of_pos (by positivity)] at this
  have e : 1 / (12 * (x / 4)) + 1 / (24 * (x / 4) ^ 2) = 1 / (3 * x) + 2 / (3 * x ^ 2) := by field_simp; ring
  linarith

/-- The exponent error: `‖Φ(τ) + θ‖ ≤ (1/x + 6/x²) τ²/2 + 1/(3x) + 2/(3x²)` for every real `τ`. -/
lemma norm_err_line {s0 : ℂ} {x : ℝ} (hx : 0 < x) (him : s0.im = x / 2) (τ : ℝ) :
    ‖Φ s0 τ + Stirling.theta ((s0 + τ) / 2)‖ ≤
      (1 / x + 6 / x ^ 2) * τ ^ 2 / 2 + (1 / (3 * x) + 2 / (3 * x ^ 2)) := by
  have hne : ∀ σ : ℝ, (s0 + σ).im ≠ 0 := fun σ => by simp [him]; positivity
  have himσ : ∀ σ : ℝ, (s0 + σ).im = x / 2 := fun σ => by simp [him]
  set C := 1 / x + 6 / x ^ 2
  -- α is C-Lipschitz along the line
  have dα : ∀ σ : ℝ, HasDerivAt (fun σ : ℝ => α (s0 + σ)) (α₁ (s0 + σ)) σ := by
    intro σ
    have := (hasDerivAt_α_im (hne σ)).comp (σ : ℂ) ((hasDerivAt_id (σ : ℂ)).const_add s0)
    simpa using this.comp_ofReal
  have lip : ∀ σ : ℝ, ‖α (s0 + σ) - α s0‖ ≤ C * |σ| := by
    intro σ
    have := (convex_univ : Convex ℝ (univ : Set ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun σ : ℝ => α (s0 + σ)) (fun y _ => (dα y).hasDerivWithinAt)
      (fun y _ => norm_α₁_line hx (himσ y)) (mem_univ 0) (mem_univ σ)
    exact (by simpa [Real.norm_eq_abs] using this : ‖α (s0 + σ) - α s0‖ ≤ (1 / x + 6 / x ^ 2) * |σ|)
  -- second-order Taylor for Φ
  have dΦ : ∀ σ : ℝ, HasDerivAt (Φ s0) (α (s0 + σ) - α s0) σ := by
    intro σ
    have g := ((hasDerivAt_GM (hne σ)).comp (σ : ℂ) ((hasDerivAt_id (σ : ℂ)).const_add s0)).comp_ofReal
    have l := ((hasDerivAt_id (σ : ℂ)).const_mul (α s0)).comp_ofReal (z := σ)
    have := (g.sub_const (GM s0)).sub l
    unfold Φ
    convert this using 1
    · funext y; simp
    · ring
  have hΦ := taylor2 dΦ (by simp [Φ]) lip τ
  have hθ := norm_theta_line hx (himσ τ)
  exact (norm_add_le _ _).trans (add_le_add hΦ hθ)

/-- `|Im α(s)| ≤ 8/5` on the line (`|arg| ≤ π`). -/
lemma abs_im_α_le {s : ℂ} {x : ℝ} (hx : 6 * 10 ^ 10 ≤ x) (him : s.im = x / 2) : |(α s).im| ≤ 8 / 5 := by
  have hx0 : 0 < x := lt_of_lt_of_le (by norm_num) hx
  have h1 : x / 2 ≤ ‖s‖ := by rw [← him]; exact (le_abs_self _).trans (abs_im_le_norm s)
  have h2 : x / 2 ≤ ‖s - 1‖ := by
    have : (s - 1).im = x / 2 := by simp [him]
    rw [← this]; exact (le_abs_self _).trans (abs_im_le_norm _)
  have b1 : ‖1 / (2 * s)‖ ≤ 1 / x := by
    rw [norm_div, norm_one, norm_mul, Complex.norm_two, div_le_div_iff₀ (by linarith) hx0]; linarith
  have b2 : ‖1 / (s - 1)‖ ≤ 2 / x := by
    rw [norm_div, norm_one, div_le_div_iff₀ (by linarith) hx0]; linarith
  have b3 : |(1 / 2 * log (s / (2 * Real.pi))).im| ≤ Real.pi / 2 := by
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; ring, im_ofReal_mul, log_im, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    have := abs_arg_le_pi (s / (2 * Real.pi)); linarith
  unfold α
  rw [add_im, add_im]
  have e1 := (abs_im_le_norm (1 / (2 * s))).trans b1
  have e2 := (abs_im_le_norm (1 / (s - 1))).trans b2
  have hxi : 3 / x ≤ 1 / 100 := by rw [div_le_iff₀ hx0]; linarith
  have := Real.pi_lt_d2
  calc |(1 / (2 * s)).im + (1 / (s - 1)).im + (1 / 2 * log (s / (2 * Real.pi))).im|
      ≤ |(1 / (2 * s)).im| + |(1 / (s - 1)).im| + |(1 / 2 * log (s / (2 * Real.pi))).im| :=
        (abs_add_le _ _).trans (add_le_add_left (abs_add_le _ _) _) |>.trans (by linarith)
    _ ≤ 1 / x + 2 / x + Real.pi / 2 := by linarith
    _ ≤ 8 / 5 := by have : 1 / x + 2 / x = 3 / x := by ring
                    linarith

/-- `|Re α(s) − log n| ≤ L/2 + 1/1000` on the line, `|Re s| ≤ 3`, `1 ≤ n ≤ N`. -/
lemma abs_re_αn_le {s : ℂ} {t x : ℝ} (ht : 0 ≤ t) (ht5 : t ≤ 1 / 5) (hx : 6 * 10 ^ 10 ≤ x)
    (him : s.im = x / 2) (hre : |s.re| ≤ 3) {n : ℕ} (hn1 : 1 ≤ n)
    (hn : (n : ℝ) ≤ Real.sqrt (x / (4 * π) + t / 16) + 1) :
    |(α s).re - Real.log n| ≤ Lq x / 2 + 1 / 1000 := by
  have hx0 : 0 < x := lt_of_lt_of_le (by norm_num) hx
  have hpi := Real.pi_pos
  have h1 : x / 2 ≤ ‖s‖ := by rw [← him]; exact (le_abs_self _).trans (abs_im_le_norm s)
  have h2 : x / 2 ≤ ‖s - 1‖ := by
    have : (s - 1).im = x / 2 := by simp [him]
    rw [← this]; exact (le_abs_self _).trans (abs_im_le_norm _)
  have hR : (0 : ℝ) < x / 2 := by positivity
  have lo := re_α_ge_gen hR h1 h2
  have hi := Weights.re_α_le_gen hR h1 h2
  have hn0 : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn1)
  obtain ⟨hlogn, -⟩ := Weights.log_n_le ht ht5 hx hn1 hn
  have e3 : 3 / (2 * (x / 2)) = 3 / x := by field_simp
  rw [e3] at lo hi
  have hxi : 3 / x ≤ 1 / 10 ^ 9 := by rw [div_le_iff₀ hx0]; linarith
  -- log(‖s‖/2π) between L and L + 6/x
  have hlo : Lq x ≤ Real.log (‖s‖ / (2 * Real.pi)) := by
    unfold Lq; apply Real.log_le_log (by positivity)
    rw [show x / (4 * π) = (x / 2) / (2 * Real.pi) by field_simp; ring]; gcongr
  have hsn : ‖s‖ ≤ x / 2 + 3 := by
    calc ‖s‖ ≤ |s.re| + |s.im| := Complex.norm_le_abs_re_add_abs_im s
      _ ≤ 3 + x / 2 := by rw [him, abs_of_pos (show (0 : ℝ) < x / 2 by linarith)]; linarith
      _ = x / 2 + 3 := by ring
  have hhi : Real.log (‖s‖ / (2 * Real.pi)) ≤ Lq x + 6 / x := by
    have hs0 : 0 < ‖s‖ := lt_of_lt_of_le hR h1
    have : Real.log (‖s‖ / (2 * Real.pi)) - Lq x = Real.log (‖s‖ / (x / 2)) := by
      unfold Lq
      rw [← Real.log_div (by positivity) (by positivity)]
      congr 1; field_simp; ring
    have hl := Real.log_le_sub_one_of_pos (show 0 < ‖s‖ / (x / 2) by positivity)
    have : ‖s‖ / (x / 2) - 1 ≤ 6 / x := by
      rw [div_sub_one hR.ne', div_le_div_iff₀ hR hx0]; nlinarith
    linarith
  have h6 : 6 / x ≤ 1 / 10 ^ 9 := by rw [div_le_iff₀ hx0]; linarith
  rw [abs_le]; constructor <;> linarith [Lq_nonneg hx]

/-! ### The Gaussian average (Polymath Prop. 6.1; HB main.tex:344-366) -/

set_option maxHeartbeats 1000000 in
/-- **Core estimate** (Polymath Prop. 6.1 in HB's domain, no contour shift). For `s₀` on the line `Im s = x/2`
with `|Re s₀| ≤ 3`, `x ≥ 6·10¹⁰`, `0 < t ≤ 1/5`, `1 ≤ n ≤ √(x/(4π) + t/16) + 1`:
`‖r_{t,n}(s₀) − M_t(s₀) h_n n^{−s₀−(t/2)α(s₀)}‖ ≤ (e^{d(x)} − 1) ‖M_t(s₀) h_n n^{−s₀−(t/2)α(s₀)}‖`. -/
theorem rt_err {s0 : ℂ} {t x : ℝ} (ht : 0 < t) (ht5 : t ≤ 1 / 5) (hx : 6 * 10 ^ 10 ≤ x)
    (him : s0.im = x / 2) (hre : |s0.re| ≤ 3) {n : ℕ} (hn1 : 1 ≤ n)
    (hn : (n : ℝ) ≤ Real.sqrt (x / (4 * π) + t / 16) + 1) :
    ‖rt t n s0 - T0 t n s0‖ ≤ (Real.exp (dX x) - 1) * ‖T0 t n s0‖ := by
  have hx0 : 0 < x := lt_of_lt_of_le (by norm_num) hx
  have hs0 : s0.im ≠ 0 := by rw [him]; positivity
  set A : ℂ := M0 s0 * (n : ℂ) ^ (-s0) with hA
  set c : ℂ := α s0 - Real.log n with hc
  set q : ℝ := Real.sqrt t with hq
  set C : ℝ := 1 / x + 6 / x ^ 2 with hC
  set b : ℝ := 1 / (3 * x) + 2 / (3 * x ^ 2) with hb
  set a : ℝ := C * t / 2 with ha
  set ρ : ℝ := c.re with hρ
  set ι : ℝ := c.im with hι
  set β : ℝ := q * ρ with hβ
  have hq2 : q ^ 2 = t := Real.sq_sqrt ht.le
  have hC0 : 0 ≤ C := by positivity
  have hb0 : 0 ≤ b := by positivity
  have ha0 : 0 ≤ a := by positivity
  have ha1 : a < 1 := by
    have h1 : 1 / x ≤ 1 := by rw [div_le_iff₀ hx0]; linarith
    have h2 : 6 / x ^ 2 ≤ 1 := by rw [div_le_iff₀ (by positivity)]; nlinarith
    rw [ha, hC]; nlinarith
  have h1a : 0 < 1 - a := by linarith
  -- the two integrands
  set f : ℝ → ℂ := fun v => cexp (-(v : ℂ) ^ 2) * r0 n (s0 + (q : ℂ) * v) with hf_def
  set g : ℝ → ℂ := fun v => A * (cexp (-(v : ℂ) ^ 2) * cexp ((c * q) * v)) with hg_def
  have hf : Integrable f := (SubGaussian.subGaussian t ht s0 hs0 n 0).1
  have hg : Integrable g := (integrable_gauss_lin (c * q)).const_mul A
  have hsπ : ((Real.sqrt π : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 Real.pi_pos).ne'
  have hrt : rt t n s0 = ((Real.sqrt π : ℝ) : ℂ)⁻¹ * ∫ v, f v := rfl
  have hT : T0 t n s0 = ((Real.sqrt π : ℝ) : ℂ)⁻¹ * ∫ v, g v := by
    rw [hg_def, integral_const_mul, integral_gauss_lin, T0_eq hn1]
    have hcq : (c * (q : ℂ)) ^ 2 / 4 = t * (α s0 - Real.log n) ^ 2 / 4 := by
      rw [mul_pow, show (q : ℂ) ^ 2 = (t : ℂ) by exact_mod_cast hq2, hc]; ring
    rw [hcq]
    field_simp
    rw [hA]
  -- pointwise error
  set E : ℝ → ℂ := fun v => Φ s0 (q * v) + Stirling.theta ((s0 + ((q * v : ℝ) : ℂ)) / 2) with hE
  have hpt : ∀ v : ℝ, f v - g v = g v * (cexp (E v) - 1) := by
    intro v
    have hr := r0_line hs0 hn1 (q * v)
    simp only [hf_def, hg_def, hE]
    rw [show s0 + (q : ℂ) * (v : ℂ) = s0 + ((q * v : ℝ) : ℂ) by push_cast; ring, hr, Complex.exp_add,
      ← hA, ← hc, ofReal_mul]
    ring_nf
  have hEb : ∀ v : ℝ, ‖E v‖ ≤ a * v ^ 2 + b := by
    intro v
    have := norm_err_line hx0 him (q * v)
    have e : C * (q * v) ^ 2 / 2 = a * v ^ 2 := by rw [ha, mul_pow, hq2]; ring
    simp only [hE]
    rw [← hC, e] at this
    exact this
  have hnorm_g : ∀ v : ℝ, ‖g v‖ = ‖A‖ * (Real.exp (-v ^ 2) * Real.exp (β * v)) := by
    intro v
    simp only [hg_def, norm_mul, Complex.norm_exp]
    congr 3
    · simp [sq]
    · rw [show c * (q : ℂ) * (v : ℂ) = c * ((q * v : ℝ) : ℂ) by push_cast; ring, re_mul_ofReal, hβ, ← hρ]
      ring
  set B : ℝ → ℝ := fun v => ‖A‖ * (Real.exp b * Real.exp (-(1 - a) * v ^ 2 + β * v) -
    Real.exp (-1 * v ^ 2 + β * v)) with hB_def
  have hbound : ∀ v : ℝ, ‖f v - g v‖ ≤ B v := by
    intro v
    rw [hpt, norm_mul, hnorm_g]
    have h1 := (norm_cexp_sub_one_le (E v)).trans (by gcongr; exact hEb v :
      Real.exp ‖E v‖ - 1 ≤ Real.exp (a * v ^ 2 + b) - 1)
    have e : Real.exp b * Real.exp (-(1 - a) * v ^ 2 + β * v) - Real.exp (-1 * v ^ 2 + β * v) =
        Real.exp (-v ^ 2) * Real.exp (β * v) * (Real.exp (a * v ^ 2 + b) - 1) := by
      rw [mul_sub, mul_one, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
      congr 1 <;> congr 1 <;> ring
    simp only [hB_def]
    rw [e, mul_assoc]
    gcongr
  have hBi : Integrable B :=
    (((integrable_exp_quad h1a β).const_mul (Real.exp b)).sub (integrable_exp_quad one_pos β)).const_mul ‖A‖
  have hBint : ∫ v, B v = ‖A‖ * (Real.exp b * (Real.sqrt (π / (1 - a)) * Real.exp (β ^ 2 / (4 * (1 - a)))) -
      Real.sqrt (π / 1) * Real.exp (β ^ 2 / (4 * 1))) := by
    simp only [hB_def]
    rw [integral_const_mul, integral_sub ((integrable_exp_quad h1a β).const_mul _) (integrable_exp_quad one_pos β),
      integral_const_mul, integral_exp_quad h1a, integral_exp_quad one_pos]
  -- the estimate
  have hdiff : ‖rt t n s0 - T0 t n s0‖ ≤ (Real.sqrt π)⁻¹ * ∫ v, B v := by
    rw [hrt, hT, ← mul_sub, ← integral_sub hf hg, norm_mul, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    gcongr
    exact norm_integral_le_of_norm_le hBi (Filter.Eventually.of_forall hbound)
  have hT0n : ‖T0 t n s0‖ = ‖A‖ * Real.exp (t * (ρ ^ 2 - ι ^ 2) / 4) := by
    rw [T0_eq hn1, norm_mul, Complex.norm_exp]
    congr 2
    rw [← hc]
    have : (t : ℂ) * c ^ 2 / 4 = ((t / 4 : ℝ) : ℂ) * c ^ 2 := by push_cast; ring
    rw [this, re_ofReal_mul, sq, mul_re, ← hρ, ← hι]
    ring
  -- scalar inputs
  have hρb : |ρ| ≤ Lq x / 2 + 1 / 1000 := by
    have e : ρ = (α s0).re - Real.log n := by rw [hρ, hc, sub_re, ofReal_re]
    rw [e]; exact abs_re_αn_le ht.le ht5 hx him hre hn1 hn
  have hιb : |ι| ≤ 8 / 5 := by
    have e : ι = (α s0).im := by rw [hι, hc, sub_im, ofReal_im, sub_zero]
    rw [e]; exact abs_im_α_le hx him
  have hnum := summand_num hx ht.le ht5 ha0 (by rw [ha, hC]; ring_nf; rfl) hb0 le_rfl hρb hιb
  have hsqrtpi : 0 < Real.sqrt π := Real.sqrt_pos.2 Real.pi_pos
  have hkey : (Real.sqrt π)⁻¹ * ∫ v, B v = ‖A‖ * Real.exp (t * (ρ ^ 2 - ι ^ 2) / 4) *
      (Real.exp (t * ι ^ 2 / 4) * (Real.exp b / Real.sqrt (1 - a) * Real.exp (t * ρ ^ 2 * a / (4 * (1 - a))) - 1)) := by
    clear_value A c q C b a ρ ι β
    rw [hBint, Real.sqrt_div Real.pi_pos.le, div_one]
    have hβ2 : β ^ 2 = t * ρ ^ 2 := by rw [hβ, mul_pow, hq2]
    have e1 : β ^ 2 / (4 * (1 - a)) = t * ρ ^ 2 / 4 + t * ρ ^ 2 * a / (4 * (1 - a)) := by
      rw [hβ2]; field_simp; ring
    have e2 : β ^ 2 / (4 * 1) = t * ρ ^ 2 / 4 := by rw [hβ2]; ring
    have e3 : Real.exp (t * ρ ^ 2 / 4) = Real.exp (t * (ρ ^ 2 - ι ^ 2) / 4) * Real.exp (t * ι ^ 2 / 4) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [e1, e2, Real.exp_add, e3]
    have hs1 : Real.sqrt (1 - a) ≠ 0 := (Real.sqrt_pos.2 h1a).ne'
    have hs2 : Real.sqrt π ≠ 0 := hsqrtpi.ne'
    generalize Real.exp b = Eb
    generalize Real.exp (t * (ρ ^ 2 - ι ^ 2) / 4) = P
    generalize Real.exp (t * ι ^ 2 / 4) = K
    generalize Real.exp (t * ρ ^ 2 * a / (4 * (1 - a))) = U
    generalize Real.sqrt (1 - a) = S at hs1 ⊢
    field_simp
  calc ‖rt t n s0 - T0 t n s0‖ ≤ (Real.sqrt π)⁻¹ * ∫ v, B v := hdiff
    _ = ‖A‖ * Real.exp (t * (ρ ^ 2 - ι ^ 2) / 4) *
      (Real.exp (t * ι ^ 2 / 4) * (Real.exp b / Real.sqrt (1 - a) * Real.exp (t * ρ ^ 2 * a / (4 * (1 - a))) - 1)) := hkey
    _ ≤ ‖A‖ * Real.exp (t * (ρ ^ 2 - ι ^ 2) / 4) * (Real.exp (dX x) - 1) := by gcongr
    _ = (Real.exp (dX x) - 1) * ‖T0 t n s0‖ := by rw [hT0n]; ring

/-! ### `SummandErr` -/

/-- **HB's summand errors** (main.tex:344-366, Polymath Prop. 6.1), on the band `x ≥ 6·10¹⁰`, `3 ≤ y ≤ 5`. -/
theorem summandErr : SummandErr := by
  intro t ht z hz n hn
  obtain ⟨hn1, hnN⟩ := Finset.mem_Icc.1 hn
  have hnb := Weights.le_sqrt_add_one_of_le_Nz hnN
  have hx := hz.1
  have hx0 : 0 < z.re := lt_of_lt_of_le (by norm_num) hx
  have hy3 := hz.2.1
  have hy5 := hz.2.2
  have hB : Bt t z ≠ 0 := Bt_ne_zero t (by linarith)
  have hBn : 0 < ‖Bt t z‖ := norm_pos_iff.2 hB
  constructor
  · set w := wOf z
    have hw0 : (conj w).im ≠ 0 := by rw [conj_im, im_wOf]; intro h; linarith
    have him : (conj w).im = z.re / 2 := by rw [conj_im, im_wOf]; ring
    have hre : |(conj w).re| ≤ 3 := by
      rw [conj_re, re_wOf, abs_le]; constructor <;> linarith
    have core := rt_err ht.1 ht.2 hx him hre hn1 hnb
    set X := (hw t n : ℂ) / (n : ℂ) ^ sB t z
    have hTc : conj (T0 t n (conj w)) = Bt t z * X := by
      rw [← T0_conj hn1 hw0, conj_conj]; rfl
    have hstar : starF (rt t n) w = conj (rt t n (conj w)) := rfl
    have e1 : starF (rt t n) w / Bt t z - X = (conj (rt t n (conj w)) - conj (T0 t n (conj w))) / Bt t z := by
      rw [hTc, hstar]; field_simp
    have e2 : ‖T0 t n (conj w)‖ = ‖Bt t z‖ * ‖X‖ := by rw [← Complex.norm_conj, hTc, norm_mul]
    rw [e1, norm_div, ← map_sub, Complex.norm_conj, div_le_iff₀ hBn]
    calc ‖rt t n (conj w) - T0 t n (conj w)‖ ≤ (Real.exp (dX (z.re)) - 1) * ‖T0 t n (conj w)‖ := core
      _ = (Real.exp (dX z.re) - 1) * ‖X‖ * ‖Bt t z‖ := by rw [e2]; ring
  · set v := vOf z
    have him : v.im = z.re / 2 := im_vOf z
    have hre : |v.re| ≤ 3 := by
      rw [re_vOf, abs_le]; constructor <;> linarith
    have core := rt_err ht.1 ht.2 hx him hre hn1 hnb
    set X := gam t z * ((hw t n : ℂ) / (n : ℂ) ^ sA t z)
    have hBw : Mt t (wOf z) ≠ 0 := hB
    have hT : T0 t n v = Bt t z * X := by
      simp only [X, T0, gam, Bt, sA, v]
      field_simp
    have e1 : rt t n v / Bt t z - X = (rt t n v - T0 t n v) / Bt t z := by
      rw [hT]; field_simp
    rw [e1, norm_div, div_le_iff₀ hBn]
    calc ‖rt t n v - T0 t n v‖ ≤ (Real.exp (dX z.re) - 1) * ‖T0 t n v‖ := core
      _ = (Real.exp (dX z.re) - 1) * ‖X‖ * ‖Bt t z‖ := by rw [hT, norm_mul]; ring

/-! ### Consequences -/

/-- **`ApproxDisk X`** from the five remaining named statements. -/
theorem approxDisk_of_props''' (hRS : RSFormula) (hRes : RSResidues) (hAr : AriasRS)
    (hRA : RemainderFromArias) (hNo : NormaliseR) : Assembly.ApproxDisk X :=
  Weights.approxDisk_of_props'' hRS hRes hAr hRA hNo summandErr

/-- D4c-5c's `Λ ≤ 0.13963` with `ApproxDisk X` replaced by the five remaining named statements. -/
theorem deBruijnNewmanConstant_le_heatFlow_of_approxProps''' {b : ℝ} (hb1 : 1 / 2 ≤ b) (hb2 : b ≤ 7 / 8)
    (hb : DbnConverse.ZetaZeroFreeRight b) (hhead : LogDeriv.HeadLemma X)
    (hRS : RSFormula) (hRes : RSResidues) (hAr : AriasRS) (hRA : RemainderFromArias)
    (hNo : NormaliseR)
    (hs : Rows.RowScalarsAll) (hk : ∀ i < 24, LogDeriv.TopSimpleAttain i) :
    DeBruijnNewman.deBruijnNewmanConstant ≤ ((13963 / 100000 : ℝ) : EReal) :=
  Weights.deBruijnNewmanConstant_le_heatFlow_of_approxProps'' hb1 hb2 hb hhead hRS hRes hAr hRA hNo summandErr hs hk

end DbnConverse.HeatFlow.Summand
