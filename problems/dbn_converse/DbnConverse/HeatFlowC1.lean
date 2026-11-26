import DbnConverse.HeatFlowC0

/-!
# Heat-flow rung D4d-9 R3: the first Riemann–Siegel correction `C₁(ρ, u)`

Rung R1 (`HeatFlowSaddle.lean`)
wrote `Q_N(u) = e^{iπ/8} ∫ e^{2πiz²} e^{h_u(z)} / (2i cos(πητ)) dτ` with `z = ρ/2 + ητ`, and

    h_u(z) = −u log(1 + z/a) − 2πi a²(log(1 + z/a) − z/a + z²/(2a²)) = h₁(u, z)/a + O(1/a²),
    h₁(u, z) = −u z − (2πi/3) z³.

Rung R2 (`HeatFlowC0.lean`) evaluated the `h = 0` term `C₀int(ρ)`. This file evaluates the `1/a` term

    `C₁int(ρ, u) = e^{iπ/8} ∫ e^{2πiz²} h₁(u, z) / (2i cos(πητ)) dτ`.

**Method.** The moments `M_k(ρ) = e^{iπ/8} ∫ e^{2πiz²} z^k / (2i cos(πητ)) dτ` (`Mom k`; `Mom 0 = C0int`) are
differentiable in `ρ` (dominated convergence; `∂_ρ z = 1/2`), with

    M_k' = 2πi M_{k+1} + (k/2) M_{k−1}          (`hasDerivAt_Mom`).

So `C₀' = 2πi M₁`, `C₀'' = −4π² M₂ + πi M₀`, `C₀''' = −8π³i M₃ − 6π² M₁`, and eliminating `M₁`, `M₃`:

    C₁int(ρ, u) = C₀'''(ρ)/(12π²) + (1/2 − u) C₀'(ρ)/(2πi) = A(ρ) + u B(ρ)      (`C1int_eq_deriv`, `C1int_affine`)

for EVERY real `ρ` and `u`, with `A = C₀'''/(12π²) + C₀'/(4πi)` and `B = i C₀'/(2π)` (derivatives of `C0int`).
At `u = 1/2` this is the classical `C₁ = −Φ'''/(96π²)` of Riemann–Siegel (`d/dp = −2 d/dρ`). Off the zeros of
`cos πρ`, `C0int = C0f` near `ρ`, so the derivatives may be taken of Polymath's explicit `C0f` (`C1int_eq_C0f`).

**Elementary form, every `ρ`.** Differentiating `C0int(ρ)·D(ρ) = Nf(ρ)` (rung R2, `C0int_mul_cos`;
`D = 2cos πρ`, `Nf = e^{πi(ρ²/2+3/8)} − i√2 cos(πρ/2)`) gives the Leibniz relations `leibniz1/2/3`
(`D C₀^{(k)} = Nf^{(k)} − Σ_{j≥1} C(k,j) D^{(j)} C₀^{(k−j)}`), with every derivative of `D` and `Nf` written out
(`hasDerivAt_Nf0..2`, `hasDerivAt_D0..2`). Off the zeros of `cos πρ` this is a closed, division-by-`D`-only recursion
for `C₀'`, `C₀''`, `C₀'''` in elementary functions (`C0d1/2/3`, `C1int_closed`) — the form rung R5's interval
arithmetic evaluates.

Float check (mpmath, NOT a certificate): `d4d/d4d9/r3/c1_float.py` → `c1_float.out`: the integral `C1int` against the
derivative form (mpmath `diff` of `C0f`) at 8 points `(ρ, u)`: worst difference `3.1e-31`; and `|C1int|` equals the
extrapolated `lim a(Q_N(u) − C0f)` of `c1_check.py` (`c1_run1.out`) in all 6 printed digits at the 8 points
(e.g. `ρ = −0.95, u = −1`: `0.117062`). `|B(0.4)| = 0.030507` (scope: `|C₁|/|u| → 0.0306`).

PROVED here (no hypotheses, standard axioms): `integrable_G`, `hasDerivAt_Mom`, `C1int_eq_moments`,
`deriv_C0int`, `C1int_eq_deriv`, `C1int_affine`, `B1_eq`, `C1int_eq_C0f`, `leibniz1`, `leibniz2`, `leibniz3`,
`C1int_closed`.
-/

open Complex MeasureTheory Set Filter Topology
open scoped Real

noncomputable section

namespace DbnConverse.HeatFlow.C1

open DbnConverse.HeatFlow.Approx DbnConverse.HeatFlow.SubGaussian DbnConverse.HeatFlow.C0
  DbnConverse.HeatFlow.Saddle DbnConverse.HeatFlow

/-! ### Moments of the `h = 0` saddle integrand -/

/-- The weighted integrand `e^{2πiz²} z^k / (2i cos(πητ))`, `z = ρ/2 + ητ`. -/
def G (k : ℕ) (ρ τ : ℝ) : ℂ := C0F ρ τ * zOf ρ τ ^ k

/-- `M_k(ρ) = e^{iπ/8} ∫ e^{2πiz²} z^k / (2i cos(πητ)) dτ`. -/
def Mom (k : ℕ) (ρ : ℝ) : ℂ := cexp (π / 8 * I) * ∫ τ : ℝ, G k ρ τ

lemma Mom_zero : Mom 0 = C0int := by
  funext ρ; simp [Mom, G, C0int]

/-- The `1/a` part of the saddle exponent: `h₁(u, z) = −u z − (2πi/3) z³`. -/
def h1 (u : ℝ) (z : ℂ) : ℂ := -(u : ℂ) * z - 2 * π * I / 3 * z ^ 3

/-- `C₁int(ρ, u) = e^{iπ/8} ∫ e^{2πiz²} h₁(u, z) / (2i cos(πητ)) dτ`: the `1/a` coefficient of `Q_N(u)`. -/
def C1int (ρ u : ℝ) : ℂ := cexp (π / 8 * I) * ∫ τ : ℝ, C0F ρ τ * h1 u (zOf ρ τ)

/-! ### Bounds -/

lemma norm_η : ‖η‖ = 1 := by
  unfold η
  rw [show (π / 4 * I : ℂ) = ((π / 4 : ℝ) : ℂ) * I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

lemma norm_zOf_le (ρ τ : ℝ) : ‖zOf ρ τ‖ ≤ |ρ| / 2 + |τ| := by
  unfold zOf
  refine (norm_add_le _ _).trans (le_of_eq ?_)
  rw [Complex.norm_real, norm_mul, norm_η, one_mul, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_div, abs_two]

lemma norm_zOf_pow_le {R ρ : ℝ} (hρ : |ρ| ≤ R) (k : ℕ) (τ : ℝ) :
    ‖zOf ρ τ‖ ^ k ≤ (R / 2 + 1) ^ k * Real.exp (k * |τ|) := by
  have hR : 0 ≤ R := (abs_nonneg ρ).trans hρ
  have ht := abs_nonneg τ
  have h1 : ‖zOf ρ τ‖ ≤ (R / 2 + 1) * Real.exp |τ| := by
    refine (norm_zOf_le ρ τ).trans ?_
    have he : 1 + |τ| ≤ Real.exp |τ| := by have := Real.add_one_le_exp |τ|; linarith
    calc |ρ| / 2 + |τ| ≤ (R / 2 + 1) * (1 + |τ|) := by nlinarith
      _ ≤ (R / 2 + 1) * Real.exp |τ| := mul_le_mul_of_nonneg_left he (by linarith)
  calc ‖zOf ρ τ‖ ^ k ≤ ((R / 2 + 1) * Real.exp |τ|) ^ k := pow_le_pow_left₀ (norm_nonneg _) h1 k
    _ = _ := by rw [mul_pow, ← Real.exp_nat_mul]

lemma norm_C0F_le_R {R ρ : ℝ} (hρ : |ρ| ≤ R) (τ : ℝ) : ‖C0F ρ τ‖ ≤ prof (2 * π * R) τ / 2 := by
  unfold C0F
  rw [norm_div]
  have hnum : ‖cexp (2 * π * I * zOf ρ τ ^ 2)‖ ≤ prof (2 * π * R) τ := by
    rw [zOf_eq, Complex.norm_exp]
    have hre : ((2 : ℂ) * π * I * (((ρ / 2 + hh * τ : ℝ) : ℂ) + ((hh * τ : ℝ) : ℂ) * I) ^ 2).re =
        -(4 * π * (ρ / 2 + hh * τ) * (hh * τ)) := by
      simp [pow_two, Complex.mul_re, Complex.mul_im]; ring
    rw [hre, prof]
    apply Real.exp_le_exp.2
    have hπ := Real.pi_pos
    have h1 : |ρ * hh * τ| ≤ R * |τ| := by
      rw [abs_mul, abs_mul, abs_of_pos hh_pos]
      have := abs_nonneg τ
      have := mul_le_mul hρ hh_le_one hh_pos.le ((abs_nonneg ρ).trans hρ)
      nlinarith [abs_nonneg ρ]
    have h2 := neg_abs_le (ρ * hh * τ)
    have h3 : hh * hh = 1 / 2 := by rw [← sq]; exact hh_sq
    have e : -(4 * π * (ρ / 2 + hh * τ) * (hh * τ)) = -(2 * π) * (ρ * hh * τ) - 4 * π * (hh * hh) * τ ^ 2 := by
      ring
    rw [e, h3]
    nlinarith [sq_nonneg τ]
  exact div_le_div₀ (Real.exp_pos _).le hnum (by norm_num) (norm_den_C0 τ)

/-- The dominating function for `G k` on `|ρ| ≤ R`. -/
abbrev bnd (R : ℝ) (k : ℕ) (τ : ℝ) : ℝ := (R / 2 + 1) ^ k / 2 * prof (2 * π * R + k) τ

lemma norm_G_le {R ρ : ℝ} (hρ : |ρ| ≤ R) (k : ℕ) (τ : ℝ) : ‖G k ρ τ‖ ≤ bnd R k τ := by
  unfold G
  rw [norm_mul, norm_pow]
  have h1 := norm_C0F_le_R hρ τ
  have h2 := norm_zOf_pow_le hρ k τ
  calc ‖C0F ρ τ‖ * ‖zOf ρ τ‖ ^ k ≤ prof (2 * π * R) τ / 2 * ((R / 2 + 1) ^ k * Real.exp (k * |τ|)) :=
        mul_le_mul h1 h2 (by positivity) (by positivity)
    _ = bnd R k τ := by
        simp only [bnd, prof]
        rw [show -π * τ ^ 2 + (2 * π * R + k) * |τ| = (-π * τ ^ 2 + 2 * π * R * |τ|) + k * |τ| by ring,
          Real.exp_add (-π * τ ^ 2 + 2 * π * R * |τ|)]
        ring

lemma integrable_bnd (R : ℝ) (k : ℕ) : Integrable (bnd R k) :=
  (integrable_prof _).const_mul _

lemma continuous_G (k : ℕ) (ρ : ℝ) : Continuous (G k ρ) := by
  unfold G
  exact (continuous_C0F_tau ρ).mul (by unfold zOf; fun_prop)

lemma integrable_G (k : ℕ) (ρ : ℝ) : Integrable (G k ρ) :=
  (integrable_bnd |ρ| k).mono' (continuous_G k ρ).aestronglyMeasurable
    (Eventually.of_forall fun τ => norm_G_le le_rfl k τ)

/-! ### Differentiation in `ρ` -/

lemma hasDerivAt_zOf (ρ τ : ℝ) : HasDerivAt (fun x : ℝ => zOf x τ) (1 / 2 : ℂ) ρ := by
  unfold zOf
  have h := ((hasDerivAt_id ρ).div_const 2).ofReal_comp
  have h' := h.add_const (η * (τ : ℂ))
  convert h' using 1
  · simp
  · norm_num

/-- `∂_ρ G_k = 2πi G_{k+1} + (k/2) G_{k−1}` (pointwise in `τ`). -/
lemma hasDerivAt_G (k : ℕ) (ρ τ : ℝ) :
    HasDerivAt (fun x : ℝ => G k x τ) (2 * π * I * G (k + 1) ρ τ + (k / 2 : ℂ) * G (k - 1) ρ τ) ρ := by
  have hz := hasDerivAt_zOf ρ τ
  have hE := ((hz.pow 2).const_mul (2 * π * I)).cexp
  have hC := hE.div_const (2 * I * Complex.cos (π * η * τ))
  have hP := hz.pow k
  have h := hC.mul hP
  unfold G C0F
  convert h using 1
  simp only [Pi.pow_apply]
  norm_num
  ring_nf

lemma hasDerivAt_Mom (k : ℕ) (ρ : ℝ) :
    HasDerivAt (Mom k) (2 * π * I * Mom (k + 1) ρ + (k / 2 : ℂ) * Mom (k - 1) ρ) ρ := by
  set R := |ρ| + 1
  have hball : ∀ x ∈ Metric.ball ρ 1, |x| ≤ R := by
    intro x hx
    rw [Metric.mem_ball, Real.dist_eq] at hx
    have := abs_sub_abs_le_abs_sub x ρ
    simp only [R]; linarith
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume) (F := fun x τ => G k x τ)
    (F' := fun x τ => 2 * π * I * G (k + 1) x τ + (k / 2 : ℂ) * G (k - 1) x τ) (x₀ := ρ)
    (bound := fun τ => 2 * π * bnd R (k + 1) τ + (k / 2) * bnd R (k - 1) τ) (Metric.ball_mem_nhds ρ one_pos)
    (Eventually.of_forall fun x => (continuous_G k x).aestronglyMeasurable) (integrable_G k ρ)
    (((continuous_G (k + 1) ρ).const_mul _).add ((continuous_G (k - 1) ρ).const_mul _)).aestronglyMeasurable
    (Eventually.of_forall fun τ x hx => by
      have hxR := hball x hx
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_mul]
        have : ‖(2 : ℂ) * π * I‖ = 2 * π := by simp [abs_of_pos Real.pi_pos]
        rw [this]
        exact mul_le_mul_of_nonneg_left (norm_G_le hxR (k + 1) τ) (by positivity)
      · rw [norm_mul]
        have : ‖((k : ℂ) / 2)‖ = (k : ℝ) / 2 := by
          rw [norm_div, Complex.norm_natCast]; norm_num
        rw [this]
        exact mul_le_mul_of_nonneg_left (norm_G_le hxR (k - 1) τ) (by positivity))
    (((integrable_bnd R (k + 1)).const_mul _).add ((integrable_bnd R (k - 1)).const_mul _))
    (Eventually.of_forall fun τ x _ => hasDerivAt_G k x τ)
  have hd := key.2.const_mul (cexp (π / 8 * I))
  have e : (∫ τ, (2 * π * I * G (k + 1) ρ τ + (k / 2 : ℂ) * G (k - 1) ρ τ)) =
      2 * π * I * (∫ τ, G (k + 1) ρ τ) + (k / 2 : ℂ) * ∫ τ, G (k - 1) ρ τ := by
    rw [integral_add ((integrable_G _ ρ).const_mul _) ((integrable_G _ ρ).const_mul _), integral_const_mul,
      integral_const_mul]
  rw [e] at hd
  unfold Mom
  convert hd using 1
  ring

lemma hasDerivAt_C0int (ρ : ℝ) : HasDerivAt C0int (2 * π * I * Mom 1 ρ) ρ := by
  have h := hasDerivAt_Mom 0 ρ
  rw [Mom_zero] at h
  simpa using h

lemma deriv_C0int : deriv C0int = fun ρ => 2 * π * I * Mom 1 ρ :=
  funext fun ρ => (hasDerivAt_C0int ρ).deriv

lemma deriv2_C0int : deriv (deriv C0int) = fun ρ => 2 * π * I * (2 * π * I * Mom 2 ρ + 1 / 2 * C0int ρ) := by
  rw [deriv_C0int]
  funext ρ
  have h := (hasDerivAt_Mom 1 ρ).const_mul (2 * π * I)
  rw [Mom_zero] at h
  rw [h.deriv]; push_cast; ring

lemma deriv3_C0int : deriv (deriv (deriv C0int)) =
    fun ρ => 2 * π * I * (2 * π * I * (2 * π * I * Mom 3 ρ + Mom 1 ρ) + 1 / 2 * (2 * π * I * Mom 1 ρ)) := by
  rw [deriv2_C0int]
  funext ρ
  have h2 := hasDerivAt_Mom 2 ρ
  have h0 := hasDerivAt_C0int ρ
  have h : HasDerivAt (fun x => 2 * π * I * (2 * π * I * Mom 2 x + 1 / 2 * C0int x)) _ ρ :=
    ((h2.const_mul (2 * π * I)).add (h0.const_mul (1 / 2 : ℂ))).const_mul (2 * π * I)
  rw [h.deriv]; push_cast; ring

/-! ### `C₁` from the moments, and from the derivatives of `C₀` -/

/-- `C₁int = −u M₁ − (2πi/3) M₃`. -/
theorem C1int_eq_moments (ρ u : ℝ) : C1int ρ u = -(u : ℂ) * Mom 1 ρ - 2 * π * I / 3 * Mom 3 ρ := by
  unfold C1int Mom h1
  have e : (fun τ => C0F ρ τ * (-(u : ℂ) * zOf ρ τ - 2 * π * I / 3 * zOf ρ τ ^ 3)) =
      fun τ => -(u : ℂ) * G 1 ρ τ - 2 * π * I / 3 * G 3 ρ τ := by
    funext τ; simp only [G]; ring
  rw [e, integral_sub ((integrable_G 1 ρ).const_mul _) ((integrable_G 3 ρ).const_mul _), integral_const_mul,
    integral_const_mul]
  ring

/-- **D4d-9 R3: `C₁` in closed form.** For every real `ρ`, `u`:
`C₁int(ρ, u) = C₀'''(ρ)/(12π²) + (1/2 − u) C₀'(ρ)/(2πi)` (derivatives of `C0int`). -/
theorem C1int_eq_deriv (ρ u : ℝ) :
    C1int ρ u = deriv (deriv (deriv C0int)) ρ / (12 * π ^ 2) + (1 / 2 - u) * deriv C0int ρ / (2 * π * I) := by
  rw [C1int_eq_moments, deriv3_C0int, deriv_C0int]
  beta_reduce
  have hπ : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
  have hI3 : I ^ 3 = -I := by rw [pow_succ, Complex.I_sq]; ring
  field_simp
  ring_nf
  simp only [Complex.I_sq, hI3]
  ring

/-- `A(ρ) = C₀'''/(12π²) + C₀'/(4πi)`. -/
def A1 (ρ : ℝ) : ℂ := deriv (deriv (deriv C0int)) ρ / (12 * π ^ 2) + deriv C0int ρ / (4 * π * I)

/-- `B(ρ) = −C₀'/(2πi) = i C₀'/(2π)`. -/
def B1 (ρ : ℝ) : ℂ := -(deriv C0int ρ / (2 * π * I))

/-- **`C₁` is affine in `u`**: `C₁int(ρ, u) = A(ρ) + u B(ρ)`, every real `ρ`, `u`. -/
theorem C1int_affine (ρ u : ℝ) : C1int ρ u = A1 ρ + u * B1 ρ := by
  rw [C1int_eq_deriv, A1, B1]
  have hπ : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
  field_simp
  ring

/-- `B(ρ) = M₁(ρ)·(−1)`: the coefficient of `u` is minus the first moment. -/
lemma B1_eq (ρ : ℝ) : B1 ρ = -Mom 1 ρ := by
  rw [B1, deriv_C0int]
  have hπ : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
  field_simp

/-! ### Off the zeros of `cos πρ`: derivatives of Polymath's `C0f` -/

lemma C0int_eventuallyEq {ρ : ℝ} (h : Real.cos (π * ρ) ≠ 0) : C0int =ᶠ[𝓝 ρ] C0f := by
  have hc : ContinuousAt (fun x : ℝ => Real.cos (π * x)) ρ := by fun_prop
  filter_upwards [hc.eventually_ne h] with x hx using C0int_eq_C0f hx

/-- Off the zeros of `cos πρ`: `C₁int(ρ, u) = C0f'''(ρ)/(12π²) + (1/2 − u) C0f'(ρ)/(2πi)`. -/
theorem C1int_eq_C0f {ρ : ℝ} (h : Real.cos (π * ρ) ≠ 0) (u : ℝ) :
    C1int ρ u = deriv (deriv (deriv C0f)) ρ / (12 * π ^ 2) + (1 / 2 - u) * deriv C0f ρ / (2 * π * I) := by
  have e0 := C0int_eventuallyEq h
  have e1 := e0.deriv
  have e2 := e1.deriv
  rw [C1int_eq_deriv, e0.deriv_eq, e2.deriv_eq]

/-! ### Elementary form at every `ρ`: Leibniz on `C0int · D = Nf` -/

/-- `D(ρ) = 2cos(πρ)`. -/
def D0 (ρ : ℝ) : ℂ := 2 * (Real.cos (π * ρ) : ℂ)
/-- `D'`. -/
def D1 (ρ : ℝ) : ℂ := -(2 * π * (Real.sin (π * ρ) : ℂ))
/-- `D''`. -/
def D2 (ρ : ℝ) : ℂ := -(2 * π ^ 2 * (Real.cos (π * ρ) : ℂ))
/-- `D'''`. -/
def D3 (ρ : ℝ) : ℂ := 2 * π ^ 3 * (Real.sin (π * ρ) : ℂ)

/-- `E(ρ) = e^{πi(ρ²/2 + 3/8)}`. -/
def E0 (ρ : ℝ) : ℂ := cexp (π * I * ((ρ : ℂ) ^ 2 / 2 + 3 / 8))

/-- `Nf(ρ) = e^{πi(ρ²/2+3/8)} − i√2 cos(πρ/2)`, the numerator of `C0f`. -/
def N0 (ρ : ℝ) : ℂ := E0 ρ - I * (Real.sqrt 2 : ℂ) * (Real.cos (π * ρ / 2) : ℂ)
/-- `Nf'`. -/
def N1 (ρ : ℝ) : ℂ := π * I * ρ * E0 ρ + I * (Real.sqrt 2 : ℂ) * (π / 2) * (Real.sin (π * ρ / 2) : ℂ)
/-- `Nf''`. -/
def N2 (ρ : ℝ) : ℂ := (π * I + (π * I * ρ) ^ 2) * E0 ρ +
  I * (Real.sqrt 2 : ℂ) * (π / 2) ^ 2 * (Real.cos (π * ρ / 2) : ℂ)
/-- `Nf'''`. -/
def N3 (ρ : ℝ) : ℂ := (3 * (π * I) ^ 2 * ρ + (π * I * ρ) ^ 3) * E0 ρ -
  I * (Real.sqrt 2 : ℂ) * (π / 2) ^ 3 * (Real.sin (π * ρ / 2) : ℂ)

lemma hasDerivAt_sq_ofReal (ρ : ℝ) : HasDerivAt (fun x : ℝ => (x : ℂ) ^ 2) (2 * ρ) ρ := by
  have := (hasDerivAt_pow 2 (ρ : ℂ)).comp_ofReal
  simpa using this

lemma hasDerivAt_E0 (ρ : ℝ) : HasDerivAt E0 (π * I * ρ * E0 ρ) ρ := by
  have h := ((((hasDerivAt_sq_ofReal ρ).div_const 2).add_const (3 / 8 : ℂ)).const_mul (π * I : ℂ)).cexp
  unfold E0
  convert h using 1
  ring_nf

lemma hasDerivAt_cosC (c : ℝ) (ρ : ℝ) :
    HasDerivAt (fun x : ℝ => (Real.cos (c * x) : ℂ)) (-(c * (Real.sin (c * ρ) : ℂ))) ρ := by
  have h := (((hasDerivAt_id ρ).const_mul c).cos).ofReal_comp
  convert h using 1
  · rfl
  · show _ = ((-Real.sin (c * ρ) * (c * 1) : ℝ) : ℂ)
    push_cast; ring

lemma hasDerivAt_sinC (c : ℝ) (ρ : ℝ) :
    HasDerivAt (fun x : ℝ => (Real.sin (c * x) : ℂ)) (c * (Real.cos (c * ρ) : ℂ)) ρ := by
  have h := (((hasDerivAt_id ρ).const_mul c).sin).ofReal_comp
  convert h using 1
  · rfl
  · show _ = ((Real.cos (c * ρ) * (c * 1) : ℝ) : ℂ)
    push_cast; ring

lemma half_eq (ρ : ℝ) : π * ρ / 2 = π / 2 * ρ := by ring

lemma hasDerivAt_D0 (ρ : ℝ) : HasDerivAt D0 (D1 ρ) ρ := by
  have h := (hasDerivAt_cosC π ρ).const_mul (2 : ℂ)
  unfold D0 D1; convert h using 1; ring

lemma hasDerivAt_D1 (ρ : ℝ) : HasDerivAt D1 (D2 ρ) ρ := by
  have h := ((hasDerivAt_sinC π ρ).const_mul (2 * π : ℂ)).neg
  unfold D1 D2; convert h using 1; ring

lemma hasDerivAt_D2 (ρ : ℝ) : HasDerivAt D2 (D3 ρ) ρ := by
  have h := ((hasDerivAt_cosC π ρ).const_mul (2 * π ^ 2 : ℂ)).neg
  unfold D2 D3; convert h using 1; ring

lemma hasDerivAt_N0 (ρ : ℝ) : HasDerivAt N0 (N1 ρ) ρ := by
  have h := (hasDerivAt_E0 ρ).sub ((hasDerivAt_cosC (π / 2) ρ).const_mul (I * (Real.sqrt 2 : ℂ)))
  unfold N0 N1
  simp only [half_eq]
  convert h using 1
  push_cast; ring

lemma hasDerivAt_N1 (ρ : ℝ) : HasDerivAt N1 (N2 ρ) ρ := by
  have hE := hasDerivAt_E0 ρ
  have hx : HasDerivAt (fun x : ℝ => (x : ℂ)) 1 ρ := (hasDerivAt_id ρ).ofReal_comp
  have h := ((hx.const_mul (π * I : ℂ)).mul hE).add
    ((hasDerivAt_sinC (π / 2) ρ).const_mul (I * (Real.sqrt 2 : ℂ) * (π / 2)))
  unfold N1 N2
  simp only [half_eq]
  convert h using 1
  push_cast; ring

lemma hasDerivAt_N2 (ρ : ℝ) : HasDerivAt N2 (N3 ρ) ρ := by
  have hE := hasDerivAt_E0 ρ
  have hx : HasDerivAt (fun x : ℝ => (x : ℂ)) 1 ρ := (hasDerivAt_id ρ).ofReal_comp
  have hq : HasDerivAt (fun x : ℝ => π * I + (π * I * x) ^ 2) ((π * I) ^ 2 * (2 * ρ)) ρ := by
    have := ((hasDerivAt_sq_ofReal ρ).const_mul ((π * I : ℂ) ^ 2)).const_add (π * I : ℂ)
    convert this using 1; funext x; ring
  have h := (hq.mul hE).add ((hasDerivAt_cosC (π / 2) ρ).const_mul (I * (Real.sqrt 2 : ℂ) * (π / 2) ^ 2))
  unfold N2 N3
  simp only [half_eq]
  convert h using 1
  push_cast; ring

lemma C0int_mul_D0 : (fun ρ => C0int ρ * D0 ρ) = N0 := by
  funext ρ; rw [D0, C0int_mul_cos]; rfl

lemma hasDerivAt_dC0 (ρ : ℝ) : HasDerivAt (deriv C0int) (deriv (deriv C0int) ρ) ρ := by
  rw [deriv_C0int]
  exact ((hasDerivAt_Mom 1 ρ).const_mul _).differentiableAt.hasDerivAt

lemma hasDerivAt_ddC0 (ρ : ℝ) :
    HasDerivAt (deriv (deriv C0int)) (deriv (deriv (deriv C0int)) ρ) ρ := by
  rw [deriv2_C0int]
  exact ((((hasDerivAt_Mom 2 ρ).const_mul _).add ((hasDerivAt_C0int ρ).const_mul _)).const_mul
    _).differentiableAt.hasDerivAt

/-- **Leibniz, order 1** (every `ρ`): `C₀' D + C₀ D' = Nf'`. -/
theorem leibniz1 (ρ : ℝ) : deriv C0int ρ * D0 ρ + C0int ρ * D1 ρ = N1 ρ := by
  have h := (hasDerivAt_N0 ρ).congr_of_eventuallyEq (f₁ := C0int * D0) (Eventually.of_forall fun x => by
    simp only [Pi.mul_apply]; exact congrFun C0int_mul_D0 x)
  rw [(hasDerivAt_C0int ρ).deriv]
  exact ((hasDerivAt_C0int ρ).mul (hasDerivAt_D0 ρ)).unique h

lemma leibniz1_fun : (fun ρ => deriv C0int ρ * D0 ρ + C0int ρ * D1 ρ) = N1 := funext leibniz1

/-- **Leibniz, order 2** (every `ρ`): `C₀'' D + 2C₀' D' + C₀ D'' = Nf''`. -/
theorem leibniz2 (ρ : ℝ) :
    deriv (deriv C0int) ρ * D0 ρ + 2 * deriv C0int ρ * D1 ρ + C0int ρ * D2 ρ = N2 ρ := by
  have h := ((hasDerivAt_dC0 ρ).mul (hasDerivAt_D0 ρ)).add ((hasDerivAt_C0int ρ).mul (hasDerivAt_D1 ρ))
  have h1 := (hasDerivAt_N1 ρ).congr_of_eventuallyEq (f₁ := deriv C0int * D0 + C0int * D1)
    (Eventually.of_forall fun x => by simp only [Pi.add_apply, Pi.mul_apply]; exact leibniz1 x)
  have := h.unique h1
  rw [(hasDerivAt_C0int ρ).deriv] at this ⊢
  linear_combination this

/-- **Leibniz, order 3** (every `ρ`): `C₀''' D + 3C₀'' D' + 3C₀' D'' + C₀ D''' = Nf'''`. -/
theorem leibniz3 (ρ : ℝ) :
    deriv (deriv (deriv C0int)) ρ * D0 ρ + 3 * deriv (deriv C0int) ρ * D1 ρ + 3 * deriv C0int ρ * D2 ρ +
      C0int ρ * D3 ρ = N3 ρ := by
  have h := (((hasDerivAt_ddC0 ρ).mul (hasDerivAt_D0 ρ)).add
    (((hasDerivAt_dC0 ρ).mul (hasDerivAt_D1 ρ)).const_mul (2 : ℂ))).add
    ((hasDerivAt_C0int ρ).mul (hasDerivAt_D2 ρ))
  have h2 := (hasDerivAt_N2 ρ).congr_of_eventuallyEq
    (f₁ := (deriv (deriv C0int) * D0 + fun y => 2 * (deriv C0int * D1) y) + C0int * D2)
    (Eventually.of_forall fun x => by simp only [Pi.add_apply, Pi.mul_apply]; rw [← leibniz2 x]; ring)
  have := h.unique h2
  rw [(hasDerivAt_C0int ρ).deriv] at this ⊢
  linear_combination this

/-! ### The closed recursion off the zeros of `cos πρ` -/

/-- `C₀'` in elementary functions: `(Nf' − C0f D')/D`. -/
def C0d1 (ρ : ℝ) : ℂ := (N1 ρ - C0f ρ * D1 ρ) / D0 ρ
/-- `C₀''`: `(Nf'' − 2C₀' D' − C0f D'')/D`. -/
def C0d2 (ρ : ℝ) : ℂ := (N2 ρ - 2 * C0d1 ρ * D1 ρ - C0f ρ * D2 ρ) / D0 ρ
/-- `C₀'''`: `(Nf''' − 3C₀'' D' − 3C₀' D'' − C0f D''')/D`. -/
def C0d3 (ρ : ℝ) : ℂ := (N3 ρ - 3 * C0d2 ρ * D1 ρ - 3 * C0d1 ρ * D2 ρ - C0f ρ * D3 ρ) / D0 ρ

/-- **D4d-9 R3, elementary closed form.** Where `cos πρ ≠ 0`:
`C₁int(ρ, u) = C0d3(ρ)/(12π²) + (1/2 − u) C0d1(ρ)/(2πi)`, every real `u`. -/
theorem C1int_closed {ρ : ℝ} (h : Real.cos (π * ρ) ≠ 0) (u : ℝ) :
    C1int ρ u = C0d3 ρ / (12 * π ^ 2) + (1 / 2 - u) * C0d1 ρ / (2 * π * I) := by
  have hD : D0 ρ ≠ 0 := mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.2 h)
  have h0 : C0int ρ = C0f ρ := C0int_eq_C0f h
  have h1 : deriv C0int ρ = C0d1 ρ := by
    rw [C0d1, eq_div_iff hD, ← h0]; linear_combination leibniz1 ρ
  have h2 : deriv (deriv C0int) ρ = C0d2 ρ := by
    rw [C0d2, eq_div_iff hD, ← h0, ← h1]; linear_combination leibniz2 ρ
  have h3 : deriv (deriv (deriv C0int)) ρ = C0d3 ρ := by
    rw [C0d3, eq_div_iff hD, ← h0, ← h1, ← h2]; linear_combination leibniz3 ρ
  rw [C1int_eq_deriv, h1, h3]

end DbnConverse.HeatFlow.C1
