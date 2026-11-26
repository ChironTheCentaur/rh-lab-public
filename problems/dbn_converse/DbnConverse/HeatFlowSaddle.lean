import DbnConverse.HeatFlowPhase

/-!
# Heat-flow rung D4d-9 R1: the exact saddle-point form of the Riemann–Siegel bracket `Q_N(u)`

The target of D4d-9 is
`AriasNorm.AriasNorm`: `‖Q_N(u)‖ ≤ 1/2 + ariasB' a u` for `Q_N(u) = I_N(u + iT')/(ω_N a^{−u})` (`Phase.Qr`),
`a = √(T'/2π)`. This file rewrites `Q_N(u)` EXACTLY as a Mordell-type integral centred at the saddle `w = a` of
`w^{−s} e^{iπw²}`, with all of the `T'`-dependence collected in one exponent `h_u(z)` that vanishes to third order
at `z = 0` (Arias de Reyna, Math. Comp. 80 (2011), §2; Siegel's original route).

With `η = e^{iπ/4}`, `ρ = 1 − 2(a − N)` and `z = ρ/2 + ητ` (so `w = N + 1/2 + ητ = a + z`):

    Q_N(u) = e^{iπ/8} ∫_ℝ e^{2πiz²} e^{h_u(z)} / (2i cos(πητ)) dτ,
    h_u(z) = −u L − 2πi a² (L − z/a + z²/(2a²)),   L = log(1 + z/a).

Notes.
* No contour is moved: the line stays at `N + 1/2` (Arias's choice). So the identity holds for EVERY `N`, `T' > 0`
  and real `u`, including `a = N` (`ρ = 1`), the binding corner of `AriasNorm`, where a line through the saddle
  `z = 0` would pass through the pole `z = (ρ − 1)/2 = 0`.
* `(−1)^N` cancels: `sin π(N + 1/2 + ητ) = (−1)^N cos(πητ)`, and `(−1)^N (−1)^{N−1} = −1` against the `−e^{iπ/4}`
  of `IN`; `a^{−s} e^{iπa²} = ω_N a^{−u} (−1)^{N−1} e^{−iπ/8}` is the definition of `θ`.
* At `h = 0` the integral is `C₀(ρ)` (Mordell; rung R2). `h_u` is what rungs R3/R4 expand:
  `h_u(z) = −u z/a + O(u z²/a²) − 2πi z³/(3a) + O(z⁴/a²)`.

Float check (mpmath, NOT a certificate): `d4d/d4d9/r1/saddle_float.py` → `saddle_float.out`: the right side against
`Q_N(u)` computed from the Lean definitions, `a ∈ {3.3, 7, 10.71, 25.5, 120.02}`, `N ∈ {⌊a⌋−1, ⌊a⌋, ⌊a⌋+1}`,
`u ∈ {−3, −1/2, 0, 1.7}`: worst relative error `2.8e-26` (60 points); `h = 0` integral against `C0f ρ` to `3e-30`.

PROVED here (no hypotheses, standard axioms):

* `rsKer_saddle` — the pointwise identity of integrands.
* `Qr_saddle` — the displayed formula, for every `N`, `T' > 0`, `u`.
* `norm_Qr_saddle` — `‖Q_N(u)‖ = ‖∫ saddleF‖` (the form `AriasNorm` needs).
* `norm_log_cubic_le`, `norm_hU_le` — for `‖z‖ ≤ a/2`, `‖h_u(z)‖ ≤ (3|u|‖z‖/2 + 4π‖z‖³/3)/a` (input to R3/R4).
-/

open Complex MeasureTheory Set Filter Topology
open scoped Real

noncomputable section

namespace DbnConverse.HeatFlow.Saddle

open DbnConverse.HeatFlow.Approx DbnConverse.HeatFlow.Phase

/-- `η = e^{iπ/4}`, the direction of the Riemann–Siegel line. -/
def η : ℂ := cexp (π / 4 * I)

/-- `ρ = 1 − 2(a − N)` (`ρ ∈ (−1, 1]` when `N = ⌊a⌋`). -/
def rhoOf (N : ℕ) (a : ℝ) : ℝ := 1 - 2 * (a - N)

/-- The saddle exponent `h_u(z) = −u log(1 + z/a) − 2πi a² (log(1 + z/a) − z/a + z²/(2a²))`. -/
def hU (a u : ℝ) (z : ℂ) : ℂ :=
  -(u : ℂ) * Complex.log (1 + z / a) -
    2 * π * I * (a : ℂ) ^ 2 * (Complex.log (1 + z / a) - z / a + z ^ 2 / (2 * (a : ℂ) ^ 2))

/-- The point `z = ρ/2 + ητ` of the line, in saddle coordinates. -/
def zOf (ρ τ : ℝ) : ℂ := (ρ / 2 : ℝ) + η * τ

/-- The saddle integrand `e^{2πiz²} e^{h_u(z)} / (2i cos(πητ))`, `z = ρ/2 + ητ`. -/
def saddleF (a u ρ τ : ℝ) : ℂ :=
  cexp (2 * π * I * zOf ρ τ ^ 2) * cexp (hU a u (zOf ρ τ)) / (2 * I * Complex.cos (π * η * τ))

lemma aOf_sq {T' : ℝ} (hT : 0 < T') : (aOf T') ^ 2 = T' / (2 * π) :=
  Real.sq_sqrt (by positivity)

lemma T'_eq {T' : ℝ} (hT : 0 < T') : T' = 2 * π * (aOf T') ^ 2 := by
  rw [aOf_sq hT]; field_simp

/-- `θ(T') = 2πa² log a − πa² − π/8`. -/
lemma thetaRS_eq {T' : ℝ} (hT : 0 < T') :
    thetaRS T' = 2 * π * (aOf T') ^ 2 * Real.log (aOf T') - π * (aOf T') ^ 2 - π / 8 := by
  have ha := aOf_pos hT
  have h2 : Real.log (T' / (2 * π)) = 2 * Real.log (aOf T') := by
    rw [← aOf_sq hT, Real.log_pow]; push_cast; ring
  unfold thetaRS
  rw [h2, aOf_sq hT]
  field_simp

/-- `sin(π(N + 1/2 + ητ))`-form: `e^{iπw} − e^{−iπw} = (−1)^N · 2i cos(πητ)` for `w = N + 1/2 + ητ`. -/
lemma den_eq (N : ℕ) (τ : ℝ) :
    cexp (π * I * ((N : ℂ) + 1 / 2 + η * τ)) - cexp (-(π * I * ((N : ℂ) + 1 / 2 + η * τ))) =
      (-1 : ℂ) ^ N * (2 * I * Complex.cos (π * η * τ)) := by
  have e1 : cexp (π * I * ((N : ℂ) + 1 / 2 + η * τ)) =
      cexp (N * (π * I)) * cexp (π / 2 * I) * cexp (π * η * τ * I) := by
    rw [← Complex.exp_add, ← Complex.exp_add]; ring_nf
  have e2 : cexp (-(π * I * ((N : ℂ) + 1 / 2 + η * τ))) =
      cexp (N * (π * I)) * cexp (-(π / 2 * I)) * cexp (-(π * η * τ) * I) := by
    rw [← Complex.exp_add, ← Complex.exp_add]
    have : cexp (2 * (N * (π * I))) = 1 := by
      rw [show 2 * ((N : ℂ) * (π * I)) = (N : ℕ) * (2 * π * I) by ring]
      exact Complex.exp_nat_mul_two_pi_mul_I N
    calc cexp (-(π * I * ((N : ℂ) + 1 / 2 + η * τ)))
        = cexp (-(π * I * ((N : ℂ) + 1 / 2 + η * τ))) * cexp (2 * (N * (π * I))) := by rw [this, mul_one]
      _ = _ := by rw [← Complex.exp_add]; ring_nf
  have hN : cexp (N * (π * I)) = (-1 : ℂ) ^ N := by
    rw [← Complex.exp_pi_mul_I, ← Complex.exp_nat_mul]
  have hi : cexp (π / 2 * I) = I := Complex.exp_pi_div_two_mul_I
  have hmi : cexp (-(π / 2 * I)) = -I := by
    rw [Complex.exp_neg, hi, Complex.inv_I]
  rw [e1, e2, hN, hi, hmi, Complex.cos]
  ring

lemma w_eq (N : ℕ) {a : ℝ} (ha : 0 < a) (τ : ℝ) :
    (N : ℂ) + 1 / 2 + η * τ = (a : ℂ) * (1 + zOf (rhoOf N a) τ / a) := by
  have : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  unfold zOf rhoOf; push_cast; field_simp; ring

lemma w_ne (N : ℕ) (τ : ℝ) : (N : ℂ) + 1 / 2 + η * τ ≠ 0 := by
  intro h
  have him := congrArg Complex.im h
  have hre := congrArg Complex.re h
  have hη : η = ((Real.sqrt 2 / 2 : ℝ) : ℂ) + ((Real.sqrt 2 / 2 : ℝ) : ℂ) * I := by
    unfold η
    rw [show (π / 4 * I : ℂ) = ((π / 4 : ℝ) : ℂ) * I by push_cast; ring, Complex.exp_mul_I]
    rw [← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_four, Real.sin_pi_div_four]
  rw [hη] at him hre
  simp at him hre
  have hs : 0 < Real.sqrt 2 := by positivity
  have hτ : τ = 0 := by simpa [hs.ne'] using him
  subst hτ
  simp at hre
  have : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  linarith

/-- **Pointwise identity.** On the Riemann–Siegel line `w = N + 1/2 + ητ`, with `s = u + iT'`, `a = aOf T'`,
`−e^{iπ/4} rsKer(s, w) / (ω_N a^{−u}) = e^{iπ/8} saddleF a u ρ τ`. -/
theorem rsKer_saddle {T' : ℝ} (hT : 0 < T') (N : ℕ) (u τ : ℝ) :
    -cexp (π / 4 * I) * rsKer ((u : ℂ) + T' * I) ((N : ℂ) + 1 / 2 + η * τ) /
        (ωN N T' * ((aOf T' ^ (-u) : ℝ) : ℂ)) =
      cexp (π / 8 * I) * saddleF (aOf T') u (rhoOf N (aOf T')) τ := by
  set a := aOf T' with ha_def
  have ha : 0 < a := aOf_pos hT
  have ha0 : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  set z := zOf (rhoOf N a) τ with hz
  set L := Complex.log (1 + z / a) with hL
  have hw := w_eq N ha τ
  rw [← hz] at hw
  have hwne := w_ne N τ
  have h1 : (1 + z / a) ≠ 0 := by
    intro h0; apply hwne; rw [hw, h0, mul_zero]
  -- log w = log a + L
  have hlog : Complex.log ((N : ℂ) + 1 / 2 + η * τ) = (Real.log a : ℂ) + L := by
    rw [hw, Complex.log_ofReal_mul ha h1]
  -- the real power and θ
  have hrp : ((a ^ (-u) : ℝ) : ℂ) = cexp (-(u : ℂ) * (Real.log a : ℂ)) := by
    rw [Real.rpow_def_of_pos ha, Complex.ofReal_exp]; push_cast; ring_nf
  have hθ := thetaRS_eq hT
  rw [← ha_def] at hθ
  have hT' : (T' : ℂ) = 2 * π * (a : ℂ) ^ 2 := by
    have := T'_eq hT; rw [← ha_def] at this; exact_mod_cast this
  -- the numerator as one exponential
  have hnum : rsKer ((u : ℂ) + T' * I) ((N : ℂ) + 1 / 2 + η * τ) =
      cexp (-(u : ℂ) * (Real.log a : ℂ) + (-((thetaRS T' : ℂ) * I)) - π / 8 * I) *
        (cexp (2 * π * I * z ^ 2) * cexp (hU a u z)) /
        ((-1 : ℂ) ^ N * (2 * I * Complex.cos (π * η * τ))) := by
    unfold rsKer
    rw [← den_eq N τ, Complex.cpow_def_of_ne_zero hwne, hlog, ← Complex.exp_add, ← Complex.exp_add,
      ← Complex.exp_add]
    congr 2
    rw [hθ, hw, hT']
    unfold hU
    rw [← hL]
    push_cast
    field_simp
    ring
  rw [hnum, hrp]
  unfold ωN saddleF
  rw [← hz]
  -- collect: (−1)^N (−1)^{N−1} = −1, exponentials combine
  have hpm : (-1 : ℂ) ^ ((N : ℤ) - 1) = -((-1 : ℂ) ^ N) := by
    rw [zpow_sub₀ (by norm_num : (-1 : ℂ) ≠ 0), zpow_natCast, zpow_one]
    rw [div_neg, div_one]
  rw [hpm]
  have hsq : ((-1 : ℂ) ^ N) * ((-1 : ℂ) ^ N) = 1 := by
    rw [← mul_pow]; norm_num
  have hE : cexp (-(u : ℂ) * (Real.log a : ℂ) + (-((thetaRS T' : ℂ) * I)) - π / 8 * I) =
      cexp (-((thetaRS T' : ℂ) * I)) * cexp (-(u : ℂ) * (Real.log a : ℂ)) * cexp (-(π / 8 * I)) := by
    rw [← Complex.exp_add, ← Complex.exp_add]; ring_nf
  have h8 : cexp (π / 4 * I) * cexp (-(π / 8 * I)) = cexp (π / 8 * I) := by
    rw [← Complex.exp_add]; ring_nf
  have hX : cexp (-((thetaRS T' : ℂ) * I)) ≠ 0 := Complex.exp_ne_zero _
  have hY : cexp (-(u : ℂ) * (Real.log a : ℂ)) ≠ 0 := Complex.exp_ne_zero _
  have hp : ((-1 : ℂ) ^ N) ≠ 0 := pow_ne_zero _ (by norm_num)
  rw [hE, ← h8]
  by_cases hc : 2 * I * Complex.cos (π * η * τ) = 0
  · rw [hc]; simp
  have hcos : Complex.cos (π * η * τ) ≠ 0 := by
    intro h0; apply hc; rw [h0, mul_zero]
  field_simp
  linear_combination (-(cexp (π / 4 * I) * cexp (-(π / 8 * I)) * cexp (2 * π * I * z ^ 2) * cexp (hU a u z) *
    cexp (-((thetaRS T' : ℂ) * I)) * cexp (-(u : ℂ) * (Real.log a : ℂ)) * (2 * I * Complex.cos (π * η * τ))) +
    (cexp (π / 4 * I) * cexp (-(π / 8 * I)) * cexp (2 * π * I * z ^ 2) * cexp (hU a u z) *
    cexp (-((thetaRS T' : ℂ) * I)) * cexp (-(u : ℂ) * (Real.log a : ℂ)) * I * Complex.cos (π * η * τ) * 2 - 1)) * hsq

/-- **D4d-9 R1: the exact saddle form of `Q_N(u)`.** For every `N`, `T' > 0` and real `u`, with `a = √(T'/2π)`,
`ρ = 1 − 2(a − N)`, `z = ρ/2 + e^{iπ/4}τ`:
`Q_N(u) = e^{iπ/8} ∫ e^{2πiz²} e^{h_u(z)} / (2i cos(πe^{iπ/4}τ)) dτ`. -/
theorem Qr_saddle {T' : ℝ} (hT : 0 < T') (N : ℕ) (u : ℝ) :
    Qr N T' u = cexp (π / 8 * I) * ∫ τ : ℝ, saddleF (aOf T') u (rhoOf N (aOf T')) τ := by
  unfold Qr IN
  rw [← integral_const_mul, ← integral_const_mul, ← integral_div]
  refine integral_congr_ae (Eventually.of_forall fun τ => ?_)
  exact rsKer_saddle hT N u τ

/-- `‖Q_N(u)‖ = ‖∫ saddleF‖`: the phase `e^{iπ/8}` drops out. -/
theorem norm_Qr_saddle {T' : ℝ} (hT : 0 < T') (N : ℕ) (u : ℝ) :
    ‖Qr N T' u‖ = ‖∫ τ : ℝ, saddleF (aOf T') u (rhoOf N (aOf T')) τ‖ := by
  rw [Qr_saddle hT N u, norm_mul,
    show (π / 8 * I : ℂ) = ((π / 8 : ℝ) : ℂ) * I by push_cast; ring, Complex.norm_exp_ofReal_mul_I, one_mul]

/-! ### The size of `h_u` near the saddle (input to rungs R3/R4) -/

/-- The cubic Taylor remainder of `log(1 + x)`: `‖log(1+x) − x + x²/2‖ ≤ ‖x‖³/(3(1 − ‖x‖))` for `‖x‖ < 1`. -/
lemma norm_log_cubic_le {x : ℂ} (hx : ‖x‖ < 1) :
    ‖Complex.log (1 + x) - x + x ^ 2 / 2‖ ≤ ‖x‖ ^ 3 / (3 * (1 - ‖x‖)) := by
  have h := Complex.norm_log_sub_logTaylor_le 2 hx
  have ht : Complex.logTaylor (2 + 1) x = x - x ^ 2 / 2 := by
    simp [Complex.logTaylor, Finset.sum_range_succ]; ring
  rw [ht] at h
  have hpos : 0 < 1 - ‖x‖ := by linarith
  calc ‖Complex.log (1 + x) - x + x ^ 2 / 2‖ = ‖Complex.log (1 + x) - (x - x ^ 2 / 2)‖ := by ring_nf
    _ ≤ ‖x‖ ^ (2 + 1) * (1 - ‖x‖)⁻¹ / ((2 : ℕ) + 1) := h
    _ = ‖x‖ ^ 3 / (3 * (1 - ‖x‖)) := by push_cast; field_simp; ring

/-- `h_u(z) = −u L − 2πi a²(L − z/a + z²/(2a²))` with `L − z/a + z²/(2a²)` the cubic remainder at `x = z/a`. -/
lemma hU_eq {a : ℝ} (ha : 0 < a) (u : ℝ) (z : ℂ) :
    hU a u z = -(u : ℂ) * Complex.log (1 + z / a) -
      2 * π * I * (a : ℂ) ^ 2 * (Complex.log (1 + z / a) - z / a + (z / a) ^ 2 / 2) := by
  have : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  unfold hU; congr 3; field_simp

/-- **Size of `h_u` near the saddle.** For `‖z‖ ≤ a/2`:
`‖h_u(z)‖ ≤ (3|u|‖z‖/2 + 4π‖z‖³/3)/a`. -/
theorem norm_hU_le {a : ℝ} (ha : 0 < a) (u : ℝ) {z : ℂ} (hz : ‖z‖ ≤ a / 2) :
    ‖hU a u z‖ ≤ (3 * |u| * ‖z‖ / 2 + 4 * π * ‖z‖ ^ 3 / 3) / a := by
  have hxa : ‖z / (a : ℂ)‖ = ‖z‖ / a := by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg ha.le]
  have hx2 : ‖z / (a : ℂ)‖ ≤ 1 / 2 := by
    rw [hxa, div_le_iff₀ ha]; linarith
  have hx1 : ‖z / (a : ℂ)‖ < 1 := by linarith
  have hL := Complex.norm_log_one_add_half_le_self hx2
  have hC := norm_log_cubic_le hx1
  have hC' : ‖Complex.log (1 + z / a) - z / a + (z / a) ^ 2 / 2‖ ≤ 2 * (‖z‖ / a) ^ 3 / 3 := by
    refine hC.trans ?_
    rw [hxa] at hx2 ⊢
    have h0 : 0 ≤ ‖z‖ / a := by positivity
    rw [div_le_iff₀ (by linarith)]
    nlinarith [pow_nonneg h0 3]
  rw [hU_eq ha]
  have hnorm2 : ‖(2 : ℂ) * π * I * (a : ℂ) ^ 2‖ = 2 * π * a ^ 2 := by
    simp [Complex.norm_real, abs_of_pos ha, abs_of_pos Real.pi_pos]
  calc ‖-(u : ℂ) * Complex.log (1 + z / a) -
        2 * π * I * (a : ℂ) ^ 2 * (Complex.log (1 + z / a) - z / a + (z / a) ^ 2 / 2)‖
      ≤ ‖-(u : ℂ) * Complex.log (1 + z / a)‖ +
        ‖2 * π * I * (a : ℂ) ^ 2 * (Complex.log (1 + z / a) - z / a + (z / a) ^ 2 / 2)‖ := norm_sub_le _ _
    _ ≤ |u| * (3 / 2 * (‖z‖ / a)) + 2 * π * a ^ 2 * (2 * (‖z‖ / a) ^ 3 / 3) := by
      rw [norm_mul, norm_mul, hnorm2, norm_neg, Complex.norm_real, Real.norm_eq_abs]
      rw [hxa] at hL
      gcongr
    _ = (3 * |u| * ‖z‖ / 2 + 4 * π * ‖z‖ ^ 3 / 3) / a := by field_simp; ring

end DbnConverse.HeatFlow.Saddle
