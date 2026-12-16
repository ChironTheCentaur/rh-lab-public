import DbnConverse.HeatFlowPhase

/-!
# Heat-flow rungs D4d-6b-3 and D4d-6b-4: Gaussian completion, the choice of `K`, the tails, and
# `RemainderFromArias` (HB main.tex:396-466)

R. Hakimoglu-Brown, arXiv:2610.12803 (not refereed; main.tex sha256 143b57ba…), main.tex:396-466. Starting from
`Phase.Rt_ratio` (D4d-6b-2), `R_{t,N}(σ+iT) / (ω_N e^{iπσ/4} e^{tπ²/64} M₀(iT')) = E[e^{E(U)} Q_N(U)]`, `U = σ + √t V`,
`Q_N(U) = I_N(U+iT')/(ω_N a^{−U})` (exactly `AriasRS`'s bracket), this file proves HB eq (R) with (eps).

Route (follows HB; the deviations are noted):

* **`C₀`.** `AriasRS` lets `C₀(ρ,u)` depend on `u` at the removable points `cos πρ = 0`, and gives no measurability of
  `u ↦ C₀(ρ,u)`. So `C₀` is taken as the Gaussian mean of the radial projection of `e^{E}Q` onto the disc
  `|z| ≤ 1/2` (`proj`): `|C₀| ≤ 1/2` by averaging, and `|e^E Q − proj(e^E Q)| ≤ |e^E Q − C₀(ρ,U)|` pointwise
  (`norm_sub_proj_le`). If `v ↦ e^{−v²}e^{E}Q` is not integrable the Bochner integral is `0` and `C₀ = ε = 0`.
* **Constant-mode error.** `|e^E − 1| ≤ 2(e^{2q} − 1)` for `|E| ≤ q` (`norm_cexp_sub_one_le`) in place of
  `e^{q} − 1`; its Gaussian mean is still `< 3·10⁻⁹`.
* **Pointwise Arias bound** (`arias_pointwise`): `K = 1` for `U ≥ 0` (`|C₁|/a + |RS₁| ≤ 0.2·9^U/(a − 0.865)`),
  `K = 100` for `−97 < U < 0` (first hundred coefficients `≤ 0.029·2^{−U}/a`, `|RS₁₀₀| ≤ 10⁻¹²`),
  `K = ⌊−U⌋ + 3` for `U ≤ −97` (everything `≤ exp((m+5)(m+4)+m)`, `m = −U`; HB's Tonelli sum is replaced by this
  crude bound, which half the Gaussian swallows: `tail_le`, `≤ e^{−1000}e^{−v²/2}`).
* **Gaussian completion** (`integral_gq`, exact): `π^{−1/2}∫ e^{−v²} e^{κ(U²+1)+λU} dv =
  D^{−1/2} exp(κ(σ²+1) + λσ + t(2κσ+λ)²/(4D))`, `D = 1 − κt`; HB's three displays are `GE_zero_le`
  (`≤ 1 + 1/(4·10⁸)`), `GE_log9_le` (`≤ 1.5·9^σ`: HB's 0.2·factor < 0.3) and `GE_log2_le` (`≤ 1.03·2^{−σ}`:
  HB's 0.029·factor < 0.04), all for `κ ≤ 10⁻¹⁰`, `0 < t ≤ 1/5`, `|σ| ≤ 4`.

The margin flagged in float (first-hundred sum `0.0282` against HB's `0.029`) is carried exactly:
`lead_le : P₀√πκ₀ ≤ 0.0285` from `(P₀√πκ₀)² = 1/(8π⁴(3 − 2 log 2))`.

PROVED here (no hypotheses): `remainderFromArias : RemainderFromArias`, hence `approxDisk_of_props'''''`
with THREE named Props left (`RSFormula`, `RSResidues`, `AriasRS`).
-/

open Complex MeasureTheory Set Filter Topology
open scoped Real

noncomputable section

namespace DbnConverse.HeatFlow.Remainder

open DbnConverse.HeatFlow.Approx DbnConverse.HeatFlow.Normalizer DbnConverse.HeatFlow.Summand
  DbnConverse.HeatFlow DbnConverse.HeatFlow.Phase

/-! ### The disc projection -/


def proj (z : ℂ) : ℂ := if ‖z‖ ≤ 1 / 2 then z else (((1 / 2) / ‖z‖ : ℝ) : ℂ) * z

lemma measurable_proj : Measurable proj := by
  unfold proj
  refine Measurable.ite (measurableSet_le measurable_norm measurable_const) measurable_id ?_
  fun_prop

lemma norm_proj_le (z : ℂ) : ‖proj z‖ ≤ 1 / 2 := by
  unfold proj; split_ifs with h
  · exact h
  · push_neg at h
    have hz : 0 < ‖z‖ := by linarith
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
    field_simp; rfl

lemma norm_sub_proj_le (z c : ℂ) (hc : ‖c‖ ≤ 1 / 2) : ‖z - proj z‖ ≤ ‖z - c‖ := by
  unfold proj; split_ifs with h
  · simp
  · push_neg at h
    have hz : 0 < ‖z‖ := by linarith
    have e : z - (((1 / 2) / ‖z‖ : ℝ) : ℂ) * z = (((1 - (1 / 2) / ‖z‖) : ℝ) : ℂ) * z := by
      push_cast; ring
    have h1 : 0 ≤ 1 - (1 / 2) / ‖z‖ := by
      rw [sub_nonneg, div_le_one hz]; linarith
    rw [e, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h1]
    have : (1 - (1 / 2) / ‖z‖) * ‖z‖ = ‖z‖ - 1 / 2 := by field_simp
    rw [this]
    have := norm_sub_norm_le z c
    linarith

lemma Gamma_half_nonneg (k : ℕ) : 0 ≤ Real.Gamma (k / 2) :=
  Real.Gamma_nonneg_of_nonneg (by positivity)

lemma Gamma_half_le : ∀ k : ℕ, 1 ≤ k → Real.Gamma (k / 2) ≤ 2 * (k : ℝ) ^ k
  | 0, h => by omega
  | 1, _ => by
      have : ((1 : ℕ) : ℝ) / 2 = 1 / 2 := by norm_num
      rw [this, Real.Gamma_one_half_eq]
      have : Real.sqrt π ≤ 2 := by
        rw [Real.sqrt_le_left (by norm_num)]; linarith [Real.pi_lt_d2]
      simpa using this
  | 2, _ => by norm_num
  | k + 3, _ => by
      have ih := Gamma_half_le (k + 1) (by omega)
      have e : (((k + 3 : ℕ) : ℝ) / 2) = ((k + 1 : ℕ) : ℝ) / 2 + 1 := by push_cast; ring
      rw [e, Real.Gamma_add_one (by push_cast; positivity)]
      have h0 : 0 ≤ ((k + 1 : ℕ) : ℝ) / 2 := by push_cast; positivity
      calc ((k + 1 : ℕ) : ℝ) / 2 * Real.Gamma (((k + 1 : ℕ) : ℝ) / 2)
          ≤ ((k + 1 : ℕ) : ℝ) / 2 * (2 * ((k + 1 : ℕ) : ℝ) ^ (k + 1)) :=
            mul_le_mul_of_nonneg_left ih h0
        _ ≤ 2 * ((k + 3 : ℕ) : ℝ) ^ (k + 3) := by
            have hb : ((k + 1 : ℕ) : ℝ) ≤ ((k + 3 : ℕ) : ℝ) := by push_cast; linarith
            have hp : ((k + 1 : ℕ) : ℝ) ^ (k + 1) ≤ ((k + 3 : ℕ) : ℝ) ^ (k + 1) :=
              pow_le_pow_left₀ (by positivity) hb _
            have h3 : (1 : ℝ) ≤ ((k + 3 : ℕ) : ℝ) := by push_cast; linarith
            have hB : 0 ≤ ((k + 3 : ℕ) : ℝ) ^ (k + 1) := by positivity
            have e2 : ((k + 3 : ℕ) : ℝ) ^ (k + 3) = ((k + 3 : ℕ) : ℝ) ^ (k + 1) * ((k + 3 : ℕ) : ℝ) ^ 2 := by
              rw [← pow_add]
            have h4 : ((k + 1 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) ^ (k + 1) ≤
                ((k + 3 : ℕ) : ℝ) * ((k + 3 : ℕ) : ℝ) ^ (k + 1) :=
              mul_le_mul hb hp (by positivity) (by positivity)
            have h5 : ((k + 3 : ℕ) : ℝ) * ((k + 3 : ℕ) : ℝ) ^ (k + 1) ≤ ((k + 3 : ℕ) : ℝ) ^ (k + 3) := by
              rw [e2]
              have : ((k + 3 : ℕ) : ℝ) ≤ ((k + 3 : ℕ) : ℝ) ^ 2 := by nlinarith
              nlinarith [mul_le_mul_of_nonneg_left this hB]
            calc ((k + 1 : ℕ) : ℝ) / 2 * (2 * ((k + 1 : ℕ) : ℝ) ^ (k + 1))
                = ((k + 1 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) ^ (k + 1) := by ring
              _ ≤ ((k + 3 : ℕ) : ℝ) ^ (k + 3) := h4.trans h5
              _ ≤ 2 * ((k + 3 : ℕ) : ℝ) ^ (k + 3) := by linarith [pow_nonneg (show (0:ℝ) ≤ ((k + 3 : ℕ) : ℝ) by positivity) (k + 3)]

lemma exp_le_inv_one_sub {y : ℝ} (hy : y < 1) : Real.exp y ≤ 1 / (1 - y) := by
  have h := Real.add_one_le_exp (-y)
  rw [le_div_iff₀ (by linarith)]
  have : Real.exp y * Real.exp (-y) = 1 := by rw [← Real.exp_add]; simp
  nlinarith [Real.exp_pos y]


lemma X_ge : 5.067 ≤ (3 - 2 * Real.log 2) * π := by
  nlinarith [Real.log_two_lt_d9, Real.pi_gt_d2, Real.log_two_gt_d9]

lemma κ0_sq : κ0 ^ 2 = 1 / ((3 - 2 * Real.log 2) * π) := by
  have hX : 0 < (3 - 2 * Real.log 2) * π := by linarith [X_ge]
  unfold κ0
  rw [← Real.rpow_natCast, ← Real.rpow_mul hX.le]; norm_num
  rw [Real.rpow_neg_one]; field_simp

lemma κ0_pos : 0 < κ0 := Real.rpow_pos_of_pos (by linarith [X_ge]) _

lemma κ0_sq_le : κ0 ^ 2 ≤ 0.2 := by
  rw [κ0_sq, div_le_iff₀ (by linarith [X_ge])]; nlinarith [X_ge]

lemma κ0_le : κ0 ≤ 1 / 2 := by nlinarith [κ0_sq_le, κ0_pos]

lemma P0_pos : 0 < P0 := by unfold P0; positivity

lemma P0_le : P0 ≤ 0.036 := by
  unfold P0
  rw [div_le_iff₀ (by positivity)]
  have : Real.sqrt 2 ≤ 1.415 := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  nlinarith [Real.pi_gt_d2]

lemma lead_le : P0 * Real.sqrt π * κ0 ≤ 0.0285 := by
  have hX : 0 < (3 - 2 * Real.log 2) * π := by linarith [X_ge]
  have hpos : 0 ≤ P0 * Real.sqrt π * κ0 := by
    have := P0_pos; have := κ0_pos; positivity
  have hsq : (P0 * Real.sqrt π * κ0) ^ 2 = 1 / (8 * π ^ 4 * (3 - 2 * Real.log 2)) := by
    rw [mul_pow, mul_pow, κ0_sq, Real.sq_sqrt Real.pi_pos.le]
    unfold P0; rw [div_pow, Real.sq_sqrt (by norm_num)]
    field_simp; ring
  have h2 : (P0 * Real.sqrt π * κ0) ^ 2 ≤ 0.0285 ^ 2 := by
    have hl : 0 < 3 - 2 * Real.log 2 := by linarith [Real.log_two_lt_d9]
    rw [hsq, div_le_iff₀ (by positivity)]
    have hp4 : (3.14 : ℝ) ^ 4 ≤ π ^ 4 := pow_le_pow_left₀ (by norm_num) Real.pi_gt_d2.le 4
    nlinarith [Real.log_two_lt_d9]
  nlinarith [sq_nonneg (P0 * Real.sqrt π * κ0 - 0.0285)]

lemma log9_le : Real.log 9 ≤ 2.2046 := by
  have h : Real.log 9 = 3 * Real.log 2 + Real.log (9 / 8) := by
    rw [← Real.log_rpow (by norm_num), ← Real.log_mul (by norm_num) (by norm_num)]; norm_num
  have h2 : Real.log (9 / 8) ≤ 9 / 8 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
  rw [h]; linarith [Real.log_two_lt_d9]

/-! ### Gaussian completion -/

/-- The Gaussian-weighted integrand `e^{−v²} e^{κ(U²+1) + λU}`, `U = σ + √t v`. -/
def gq (κ l t σ v : ℝ) : ℝ :=
  Real.exp (-v ^ 2) * Real.exp (κ * ((σ + Real.sqrt t * v) ^ 2 + 1) + l * (σ + Real.sqrt t * v))

/-- Its normalised integral (Gaussian completion), `D = 1 − κt`. -/
def GE (κ l t σ : ℝ) : ℝ :=
  Real.exp (κ * (σ ^ 2 + 1) + l * σ + t * (2 * κ * σ + l) ^ 2 / (4 * (1 - κ * t))) / Real.sqrt (1 - κ * t)

lemma gq_eq {κ l t σ : ℝ} (ht : 0 ≤ t) (v : ℝ) :
    gq κ l t σ v = Real.exp (κ * (σ ^ 2 + 1) + l * σ) *
      Real.exp (-(1 - κ * t) * v ^ 2 + (Real.sqrt t * (2 * κ * σ + l)) * v) := by
  unfold gq
  rw [← Real.exp_add, ← Real.exp_add]
  congr 1
  have : Real.sqrt t ^ 2 = t := Real.sq_sqrt ht
  linear_combination (κ * v ^ 2) * this

lemma integrable_gq {κ l t σ : ℝ} (ht : 0 ≤ t) (hD : 0 < 1 - κ * t) : Integrable (gq κ l t σ) := by
  have := (integrable_exp_quad hD (Real.sqrt t * (2 * κ * σ + l))).const_mul (Real.exp (κ * (σ ^ 2 + 1) + l * σ))
  refine this.congr (Filter.Eventually.of_forall fun v => ?_)
  simp only; rw [gq_eq ht]

lemma integral_gq {κ l t σ : ℝ} (ht : 0 ≤ t) (hD : 0 < 1 - κ * t) :
    (Real.sqrt π)⁻¹ * ∫ v, gq κ l t σ v = GE κ l t σ := by
  simp_rw [gq_eq ht]
  rw [integral_const_mul, integral_exp_quad hD]
  unfold GE
  have hs : Real.sqrt (π / (1 - κ * t)) = Real.sqrt π / Real.sqrt (1 - κ * t) :=
    Real.sqrt_div' _ hD.le
  have hb : (Real.sqrt t * (2 * κ * σ + l)) ^ 2 = t * (2 * κ * σ + l) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt ht]
  rw [hs, hb, Real.exp_add (κ * (σ ^ 2 + 1) + l * σ)]
  have : 0 < Real.sqrt π := Real.sqrt_pos.2 Real.pi_pos
  field_simp

/-- `1/√D ≤ 1/D` and `D ≥ 1 − 2·10⁻¹¹`. -/
lemma inv_sqrtD_le {κ t : ℝ} (hk0 : 0 ≤ κ) (hk : κ ≤ 1 / 10 ^ 10) (ht0 : 0 < t) (ht : t ≤ 1 / 5) :
    1 / Real.sqrt (1 - κ * t) ≤ 1 + 1 / 10 ^ 10 := by
  have hkt : κ * t ≤ 1 / (5 * 10 ^ 10) := by nlinarith
  have hD : 0 < 1 - κ * t := by nlinarith
  have hD1 : 1 - κ * t ≤ 1 := by nlinarith
  have hsq : 1 - κ * t ≤ Real.sqrt (1 - κ * t) := by
    rw [Real.le_sqrt hD.le] <;> nlinarith
  rw [div_le_iff₀ (Real.sqrt_pos.2 hD)]
  nlinarith

lemma expo_le {κ l t σ : ℝ} (hk0 : 0 ≤ κ) (hk : κ ≤ 1 / 10 ^ 10) (ht0 : 0 < t) (ht : t ≤ 1 / 5)
    (hσ : |σ| ≤ 4) (Λ : ℝ) (hl : |l| ≤ Λ) :
    κ * (σ ^ 2 + 1) + t * (2 * κ * σ + l) ^ 2 / (4 * (1 - κ * t)) ≤
      17 / 10 ^ 10 + (Λ + 8 / 10 ^ 10) ^ 2 * (0.0500001) := by
  have hkt : κ * t ≤ 1 / (5 * 10 ^ 10) := by nlinarith
  have hD : 0 < 1 - κ * t := by nlinarith
  have hσ2 : σ ^ 2 ≤ 16 := by nlinarith [abs_le.1 hσ, sq_abs σ]
  have h1 : κ * (σ ^ 2 + 1) ≤ 17 / 10 ^ 10 := by nlinarith
  have hb : |2 * κ * σ + l| ≤ Λ + 8 / 10 ^ 10 := by
    have : |2 * κ * σ| ≤ 8 / 10 ^ 10 := by
      rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2), abs_of_nonneg hk0]; nlinarith [abs_nonneg σ]
    exact (abs_add_le _ _).trans (by linarith)
  have hb2 : (2 * κ * σ + l) ^ 2 ≤ (Λ + 8 / 10 ^ 10) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hb 2
  have h4 : t / (4 * (1 - κ * t)) ≤ 0.0500001 := by
    rw [div_le_iff₀ (by linarith)]; nlinarith
  have h5 : t * (2 * κ * σ + l) ^ 2 / (4 * (1 - κ * t)) = t / (4 * (1 - κ * t)) * (2 * κ * σ + l) ^ 2 := by
    ring
  rw [h5]
  have := mul_le_mul h4 hb2 (sq_nonneg _) (by norm_num)
  nlinarith

lemma GE_eq {κ l t σ : ℝ} : GE κ l t σ = Real.exp (l * σ) *
    (Real.exp (κ * (σ ^ 2 + 1) + t * (2 * κ * σ + l) ^ 2 / (4 * (1 - κ * t))) / Real.sqrt (1 - κ * t)) := by
  unfold GE; rw [mul_div_assoc', ← Real.exp_add]; ring_nf

lemma GE_bound {κ l t σ : ℝ} (hk0 : 0 ≤ κ) (hk : κ ≤ 1 / 10 ^ 10) (ht0 : 0 < t) (ht : t ≤ 1 / 5)
    (hσ : |σ| ≤ 4) (Λ : ℝ) (hl : |l| ≤ Λ) (hY : 17 / 10 ^ 10 + (Λ + 8 / 10 ^ 10) ^ 2 * (0.0500001) < 1) :
    GE κ l t σ ≤ Real.exp (l * σ) *
      ((1 + 1 / 10 ^ 10) / (1 - (17 / 10 ^ 10 + (Λ + 8 / 10 ^ 10) ^ 2 * (0.0500001)))) := by
  rw [GE_eq]
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  have hkt : κ * t ≤ 1 / (5 * 10 ^ 10) := by nlinarith
  have hD : 0 < 1 - κ * t := by nlinarith
  have e1 := (Real.exp_le_exp.2 (expo_le hk0 hk ht0 ht hσ Λ hl)).trans (exp_le_inv_one_sub hY)
  have e2 := inv_sqrtD_le hk0 hk ht0 ht
  rw [div_eq_mul_one_div, div_eq_mul_one_div (1 + _), mul_comm (1 + _)]
  exact mul_le_mul e1 e2 (by positivity) (by have : 0 < 1 - (17 / 10 ^ 10 + (Λ + 8 / 10 ^ 10) ^ 2 * (0.0500001)) := by linarith
                                             positivity)

lemma GE_zero_le {κ t σ : ℝ} (hk0 : 0 ≤ κ) (hk : κ ≤ 1 / 10 ^ 10) (ht0 : 0 < t) (ht : t ≤ 1 / 5)
    (hσ : |σ| ≤ 4) : GE κ 0 t σ ≤ 1 + 1 / (4 * 10 ^ 8) := by
  have := GE_bound (l := 0) hk0 hk ht0 ht hσ 0 (by simp) (by norm_num)
  simp only [zero_mul, Real.exp_zero, one_mul] at this
  refine this.trans ?_
  norm_num

lemma GE_log9_le {κ t σ : ℝ} (hk0 : 0 ≤ κ) (hk : κ ≤ 1 / 10 ^ 10) (ht0 : 0 < t) (ht : t ≤ 1 / 5)
    (hσ : |σ| ≤ 4) : GE κ (Real.log 9) t σ ≤ 1.5 * Real.exp (Real.log 9 * σ) := by
  have hl : |Real.log 9| ≤ 2.2046 := by
    rw [abs_of_nonneg (Real.log_nonneg (by norm_num))]; exact log9_le
  have := GE_bound hk0 hk ht0 ht hσ 2.2046 hl (by norm_num)
  refine this.trans ?_
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right (by norm_num) (Real.exp_pos _).le

lemma GE_log2_le {κ t σ : ℝ} (hk0 : 0 ≤ κ) (hk : κ ≤ 1 / 10 ^ 10) (ht0 : 0 < t) (ht : t ≤ 1 / 5)
    (hσ : |σ| ≤ 4) : GE κ (-Real.log 2) t σ ≤ 1.03 * Real.exp (-Real.log 2 * σ) := by
  have hl : |-Real.log 2| ≤ 0.6932 := by
    rw [abs_neg, abs_of_nonneg (Real.log_nonneg (by norm_num))]; linarith [Real.log_two_lt_d9]
  have := GE_bound hk0 hk ht0 ht hσ 0.6932 hl (by norm_num)
  refine this.trans ?_
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right (by norm_num) (Real.exp_pos _).le

/-! ### The pointwise Arias bound -/

lemma rpow9 (u : ℝ) : (9 : ℝ) ^ u = Real.exp (Real.log 9 * u) := Real.rpow_def_of_pos (by norm_num) u
lemma rpow2 (u : ℝ) : (2 : ℝ) ^ (-u) = Real.exp (-Real.log 2 * u) := by
  rw [Real.rpow_def_of_pos (by norm_num)]; ring_nf

/-- `‖∑_{k<n} f(k+1)‖`-type split: `∑_{k ≤ K} f k = f 0 + ∑_{k<K} f (k+1)`. -/
lemma sum_split (f : ℕ → ℂ) (K : ℕ) :
    ∑ k ∈ Finset.range (K + 1), f k = f 0 + ∑ k ∈ Finset.range K, f (k + 1) := by
  rw [Finset.sum_range_succ']; ring

/-- The tail majorant used for `U ≤ −97`. -/
def tailG (u : ℝ) : ℝ := if u ≤ -97 then Real.exp ((-u + 5) * (-u + 4) - u) else 0

/-- The pointwise Arias majorant of `‖Q(u) − C₀‖`. -/
def ariasB (a u : ℝ) : ℝ :=
  0.2 / (a - 0.865) * Real.exp (Real.log 9 * u) + 0.029 / a * Real.exp (-Real.log 2 * u) + 1 / 10 ^ 12 + tailG u

lemma tailG_nonneg (u : ℝ) : 0 ≤ tailG u := by
  unfold tailG; split_ifs <;> positivity

lemma pow_le_exp_sq {M : ℕ} (hM : 1 ≤ M) : (M : ℝ) ^ (M + 1) ≤ Real.exp (((M : ℝ) + 1) * M) := by
  have hM0 : (0 : ℝ) < M := by exact_mod_cast hM
  rw [← Real.exp_log (pow_pos hM0 _), Real.log_pow]
  apply Real.exp_le_exp.2
  push_cast
  have : Real.log M ≤ M := (Real.log_le_sub_one_of_pos hM0).trans (by linarith)
  nlinarith

lemma Gamma_half_le' (k : ℕ) (hk : 1 ≤ k) : Real.Gamma (((k : ℝ)) / 2) ≤ 2 * (k : ℝ) ^ k := Gamma_half_le k hk

lemma zpow_nine_tenths_le (n : ℤ) (hn : 0 ≤ n) : (9 / 10 : ℝ) ^ n ≤ 1 := zpow_le_one₀ (by norm_num) (by norm_num) hn

/-- **The pointwise Arias bound** (HB main.tex:437-466): with `K = 1` for `u ≥ 0`, `K = 100` for `−97 < u < 0`,
`K = ⌊−u⌋ + 3` for `u ≤ −97`. -/
theorem arias_pointwise (c : ℕ → ℝ → ℂ) (Q : ℝ → ℂ) (a : ℝ) (ha : 69000 ≤ a)
    (hCpos : ∀ k u, 1 ≤ k → 0 < u →
      ‖c k u‖ ≤ Real.sqrt 2 / (2 * π) * ((9 : ℝ) ^ u * Real.Gamma (k / 2) / 2 ^ k))
    (hCneg : ∀ k u, 1 ≤ k → u ≤ 0 → ‖c k u‖ ≤ P0 * (2 : ℝ) ^ (-u) * Real.Gamma (k / 2) * κ0 ^ k)
    (hRSpos : ∀ (u : ℝ) (K : ℕ), 1 ≤ K → 0 ≤ u →
      ‖Q u - ∑ k ∈ Finset.range (K + 1), c k u / (a : ℂ) ^ k‖ ≤
        1 / 7 * (2 : ℝ) ^ (3 * u / 2) * Real.Gamma ((K + 1) / 2) * (1.1 / a) ^ (K + 1))
    (hRSneg : ∀ (u : ℝ) (K : ℕ), 1 ≤ K → u < 0 → 2 ≤ K + u →
      ‖Q u - ∑ k ∈ Finset.range (K + 1), c k u / (a : ℂ) ^ k‖ ≤
        1 / 2 * (9 / 10 : ℝ) ^ ⌈-u⌉ * Real.Gamma ((K + 1) / 2) * (1.1 / a) ^ (K + 1))
    (u : ℝ) : ‖Q u - c 0 u‖ ≤ ariasB a u := by
  have ha0 : 0 < a := by linarith
  have hapow : ∀ k : ℕ, ‖(a : ℂ) ^ k‖ = a ^ k := fun k => by
    rw [norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha0]
  have dec : ∀ K : ℕ, Q u - c 0 u = ∑ k ∈ Finset.range K, c (k + 1) u / (a : ℂ) ^ (k + 1) +
      (Q u - ∑ k ∈ Finset.range (K + 1), c k u / (a : ℂ) ^ k) := by
    intro K; rw [sum_split]; simp only [pow_zero, div_one]; ring
  have hterm : ∀ k : ℕ, ‖c (k + 1) u / (a : ℂ) ^ (k + 1)‖ = ‖c (k + 1) u‖ / a ^ (k + 1) := fun k => by
    rw [norm_div, hapow]
  have e9 := Real.exp_pos (Real.log 9 * u)
  have e2 := Real.exp_pos (-Real.log 2 * u)
  have hk9 : 0 ≤ 0.2 / (a - 0.865) := div_nonneg (by norm_num) (by linarith)
  have hk2 : 0 ≤ 0.029 / a := div_nonneg (by norm_num) ha0.le
  have hTG := tailG_nonneg u
  have hκ := κ0_pos
  have hκle := κ0_le
  have hP := P0_pos
  unfold ariasB
  rcases le_or_gt 0 u with hu | hu
  · -- K = 1
    rw [dec 1]
    refine (norm_add_le _ _).trans ?_
    simp only [Finset.range_one, Finset.sum_singleton, zero_add, pow_one]
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha0]
    have hC1 : ‖c 1 u‖ ≤ 0.2 * Real.exp (Real.log 9 * u) := by
      rcases hu.lt_or_eq with hu' | hu'
      · refine (hCpos 1 u le_rfl hu').trans ?_
        rw [rpow9]
        have : ((1 : ℕ) : ℝ) / 2 = 1 / 2 := by norm_num
        rw [this, Real.Gamma_one_half_eq]
        have hs2 : Real.sqrt 2 ≤ 1.4143 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
        have hsp : 1.772 ≤ Real.sqrt π := by
          rw [Real.le_sqrt (by norm_num) Real.pi_pos.le]; nlinarith [Real.pi_gt_d2]
        have hsp' : Real.sqrt π ^ 2 = π := Real.sq_sqrt Real.pi_pos.le
        have key : Real.sqrt 2 / (2 * π) * (Real.sqrt π / 2 ^ 1) ≤ 0.2 := by
          rw [div_mul_div_comm, div_le_iff₀ (by positivity)]
          have h0 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
          nlinarith [mul_le_mul_of_nonneg_right hs2 (show 0 ≤ Real.sqrt π by linarith)]
        calc Real.sqrt 2 / (2 * π) * (Real.exp (Real.log 9 * u) * Real.sqrt π / 2 ^ 1)
            = Real.sqrt 2 / (2 * π) * (Real.sqrt π / 2 ^ 1) * Real.exp (Real.log 9 * u) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right key e9.le
      · subst hu'
        refine (hCneg 1 0 le_rfl le_rfl).trans ?_
        simp only [neg_zero, Real.rpow_zero, mul_one, mul_zero, Real.exp_zero, pow_one]
        have : ((1 : ℕ) : ℝ) / 2 = 1 / 2 := by norm_num
        rw [this, Real.Gamma_one_half_eq]
        linarith [lead_le]
    have hRS1 := hRSpos u 1 le_rfl hu
    have h32 : (2 : ℝ) ^ (3 * u / 2) ≤ Real.exp (Real.log 9 * u) := by
      rw [Real.rpow_def_of_pos (by norm_num)]
      apply Real.exp_le_exp.2
      have h4 : Real.log 4 ≤ Real.log 9 := Real.log_le_log (by norm_num) (by norm_num)
      have h4' : Real.log 4 = 2 * Real.log 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
      have := Real.log_nonneg (show (1 : ℝ) ≤ 2 by norm_num)
      nlinarith
    have hRS1' : 1 / 7 * (2 : ℝ) ^ (3 * u / 2) * Real.Gamma ((((1 : ℕ) : ℝ) + 1) / 2) * (1.1 / a) ^ (1 + 1) ≤
        0.1729 / a ^ 2 * Real.exp (Real.log 9 * u) := by
      have : (((1 : ℕ) : ℝ) + 1) / 2 = 1 := by norm_num
      rw [this, Real.Gamma_one, div_pow]
      have hpos : 0 < a ^ 2 := by positivity
      rw [show 1 / 7 * (2 : ℝ) ^ (3 * u / 2) * 1 * (1.1 ^ (1 + 1) / a ^ (1 + 1)) =
        (1.21 / 7) / a ^ 2 * (2 : ℝ) ^ (3 * u / 2) by ring]
      exact mul_le_mul (div_le_div_of_nonneg_right (by norm_num) hpos.le) h32
        (by positivity) (by positivity)
    have hfin : 0.2 * Real.exp (Real.log 9 * u) / a + 0.1729 / a ^ 2 * Real.exp (Real.log 9 * u) ≤
        0.2 / (a - 0.865) * Real.exp (Real.log 9 * u) := by
      have : 0.2 / a + 0.1729 / a ^ 2 ≤ 0.2 / (a - 0.865) := by
        rw [div_add_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity) (by linarith)]
        nlinarith
      calc _ = (0.2 / a + 0.1729 / a ^ 2) * Real.exp (Real.log 9 * u) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right this e9.le
    have := div_le_div_of_nonneg_right hC1 ha0.le
    have hR := hRS1.trans hRS1'
    push_cast at hR
    nlinarith
  · -- u < 0
    set w := (2 : ℝ) ^ (-u) with hw
    have hw1 : 1 ≤ w := Real.one_le_rpow (by norm_num) (by linarith)
    have hwe : w = Real.exp (-Real.log 2 * u) := rpow2 u
    have hCk : ∀ k : ℕ, ‖c (k + 1) u / (a : ℂ) ^ (k + 1)‖ ≤
        P0 * w * (Real.Gamma (((k + 1 : ℕ) : ℝ) / 2) * (κ0 / a) ^ (k + 1)) := by
      intro k
      rw [hterm, div_le_iff₀ (by positivity)]
      have := hCneg (k + 1) u (by omega) hu.le
      rw [div_pow]
      have hapos : 0 < a ^ (k + 1) := by positivity
      calc ‖c (k + 1) u‖ ≤ P0 * w * Real.Gamma (((k + 1 : ℕ) : ℝ) / 2) * κ0 ^ (k + 1) := this
        _ = P0 * w * (Real.Gamma (((k + 1 : ℕ) : ℝ) / 2) * (κ0 ^ (k + 1) / a ^ (k + 1))) * a ^ (k + 1) := by
          field_simp
    rcases lt_or_ge (-97) u with hu97 | hu97
    · -- K = 100
      have hG0 : tailG u = 0 := by unfold tailG; rw [if_neg (show ¬ u ≤ -97 by linarith)]
      rw [dec 100]
      refine (norm_add_le _ _).trans ?_
      -- the hundred coefficients
      have hsum : ‖∑ k ∈ Finset.range 100, c (k + 1) u / (a : ℂ) ^ (k + 1)‖ ≤ 0.029 / a * w := by
        refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun k _ => hCk k).trans ?_)
        rw [← Finset.mul_sum, Finset.sum_range_succ', Finset.sum_range_succ']
        set r := (50 : ℝ) / a with hr
        have hr0 : 0 ≤ r := by positivity
        have hr1 : r ≤ 1 / 1380 := by rw [hr, div_le_iff₀ ha0]; linarith
        have htail : ∑ k ∈ Finset.range 98, Real.Gamma (((k + 1 + 1 + 1 : ℕ) : ℝ) / 2) * (κ0 / a) ^ (k + 1 + 1 + 1)
            ≤ 2 * r ^ 3 / (1 - r) := by
          have hgeom : ∑ k ∈ Finset.range 98, r ^ k ≤ 1 / (1 - r) := by
            have := geom_sum_Ico_le_of_lt_one (m := 0) (n := 98) hr0 (by linarith)
            rwa [← Finset.range_eq_Ico, pow_zero] at this
          calc ∑ k ∈ Finset.range 98, Real.Gamma (((k + 1 + 1 + 1 : ℕ) : ℝ) / 2) * (κ0 / a) ^ (k + 1 + 1 + 1)
              ≤ ∑ k ∈ Finset.range 98, 2 * r ^ 3 * r ^ k := by
                refine Finset.sum_le_sum fun k hk => ?_
                have hk' : k < 98 := Finset.mem_range.1 hk
                have hG := Gamma_half_le (k + 1 + 1 + 1) (by omega)
                have hκa : 0 ≤ κ0 / a := by positivity
                have hb : ((k + 1 + 1 + 1 : ℕ) : ℝ) * (κ0 / a) ≤ r := by
                  rw [hr, mul_div_assoc', div_le_div_iff_of_pos_right ha0]
                  have : ((k + 1 + 1 + 1 : ℕ) : ℝ) ≤ 100 := by
                    have : k + 1 + 1 + 1 ≤ 100 := by omega
                    exact_mod_cast this
                  nlinarith
                calc Real.Gamma (((k + 1 + 1 + 1 : ℕ) : ℝ) / 2) * (κ0 / a) ^ (k + 1 + 1 + 1)
                    ≤ 2 * ((k + 1 + 1 + 1 : ℕ) : ℝ) ^ (k + 1 + 1 + 1) * (κ0 / a) ^ (k + 1 + 1 + 1) :=
                      mul_le_mul_of_nonneg_right hG (by positivity)
                  _ = 2 * (((k + 1 + 1 + 1 : ℕ) : ℝ) * (κ0 / a)) ^ (k + 1 + 1 + 1) := by rw [mul_pow]; ring
                  _ ≤ 2 * r ^ (k + 1 + 1 + 1) := by
                      gcongr
                  _ = 2 * r ^ 3 * r ^ k := by ring
            _ = 2 * r ^ 3 * ∑ k ∈ Finset.range 98, r ^ k := by rw [Finset.mul_sum]
            _ ≤ 2 * r ^ 3 * (1 / (1 - r)) := mul_le_mul_of_nonneg_left hgeom (by positivity)
            _ = 2 * r ^ 3 / (1 - r) := by ring
        have h0 : Real.Gamma (((0 + 1 : ℕ) : ℝ) / 2) * (κ0 / a) ^ (0 + 1) = Real.sqrt π * κ0 / a := by
          norm_num [Real.Gamma_one_half_eq]; ring
        have h1 : Real.Gamma (((1 + 1 : ℕ) : ℝ) / 2) * (κ0 / a) ^ (1 + 1) ≤ 0.2 / a ^ 2 := by
          norm_num; rw [div_pow]
          exact div_le_div_of_nonneg_right (by have := κ0_sq_le; norm_num at this ⊢; linarith) (by positivity)
        simp only [zero_add] at h0 h1 htail ⊢
        rw [h0]
        -- P0 * w * (S + Γ(1)κ²/a² + √πκ/a) ≤ 0.029/a * w
        have hnum : P0 * (Real.sqrt π * κ0 / a + 0.2 / a ^ 2 + 2 * r ^ 3 / (1 - r)) ≤ 0.029 / a := by
          have hL := lead_le
          have hP36 := P0_le
          have e1 : P0 * (Real.sqrt π * κ0 / a) ≤ 0.0285 / a := by
            rw [mul_div_assoc', ← mul_assoc]; exact div_le_div_of_nonneg_right hL ha0.le
          have e2 : 0.2 / a ^ 2 ≤ (0.2 / 69000) / a := by
            rw [div_div, pow_two]; exact div_le_div_of_nonneg_left (by norm_num) (by positivity)
              (by nlinarith)
          have e3 : 2 * r ^ 3 / (1 - r) ≤ (1 / 10 ^ 4) / a := by
            rw [div_le_div_iff₀ (by linarith) ha0, hr]
            have : (50 / a) ^ 3 * a = 125000 / a ^ 2 := by field_simp; norm_num
            have hr' : 2 * (50 / a) ^ 3 * a ≤ 1 / 10 ^ 4 * (1 - 50 / a) := by
              rw [mul_assoc, this]
              rw [← hr]
              have : 125000 / a ^ 2 ≤ 125000 / 69000 ^ 2 :=
                div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by nlinarith)
              nlinarith
            linarith
          have hsum3 : Real.sqrt π * κ0 / a + 0.2 / a ^ 2 + 2 * r ^ 3 / (1 - r) ≤
              (0.2 / 69000) / a + (1 / 10 ^ 4) / a + Real.sqrt π * κ0 / a := by linarith
          calc P0 * (Real.sqrt π * κ0 / a + 0.2 / a ^ 2 + 2 * r ^ 3 / (1 - r))
              ≤ P0 * ((0.2 / 69000) / a + (1 / 10 ^ 4) / a + Real.sqrt π * κ0 / a) :=
                mul_le_mul_of_nonneg_left hsum3 hP.le
            _ = P0 * ((0.2 / 69000) + (1 / 10 ^ 4)) / a + P0 * (Real.sqrt π * κ0 / a) := by ring
            _ ≤ 0.036 * ((0.2 / 69000) + (1 / 10 ^ 4)) / a + 0.0285 / a := by
                gcongr
            _ ≤ 0.029 / a := by rw [← add_div]; exact div_le_div_of_nonneg_right (by norm_num) ha0.le
        have hw0 : 0 ≤ w := by linarith
        calc P0 * w * (∑ k ∈ Finset.range 98, Real.Gamma (((k + 3 : ℕ) : ℝ) / 2) * (κ0 / a) ^ (k + 3) +
              Real.Gamma (((2 : ℕ) : ℝ) / 2) * (κ0 / a) ^ 2 + Real.sqrt π * κ0 / a)
            ≤ P0 * w * (2 * r ^ 3 / (1 - r) + 0.2 / a ^ 2 + Real.sqrt π * κ0 / a) := by
              gcongr
          _ = w * (P0 * (Real.sqrt π * κ0 / a + 0.2 / a ^ 2 + 2 * r ^ 3 / (1 - r))) := by ring
          _ ≤ w * (0.029 / a) := mul_le_mul_of_nonneg_left hnum hw0
          _ = 0.029 / a * w := by ring
      have hRS := hRSneg u 100 (by norm_num) hu (by push_cast; linarith)
      have hRS' : 1 / 2 * (9 / 10 : ℝ) ^ ⌈-u⌉ * Real.Gamma ((((100 : ℕ) : ℝ) + 1) / 2) * (1.1 / a) ^ (100 + 1)
          ≤ 1 / 10 ^ 12 := by
        have hz : (9 / 10 : ℝ) ^ ⌈-u⌉ ≤ 1 := zpow_le_one₀ (by norm_num) (by norm_num) (Int.ceil_nonneg (by linarith))
        have hz0 : 0 ≤ (9 / 10 : ℝ) ^ ⌈-u⌉ := zpow_nonneg (by norm_num) _
        have hG := Gamma_half_le 101 (by norm_num)
        have hG0 : 0 ≤ Real.Gamma (((101 : ℕ) : ℝ) / 2) := Gamma_half_nonneg 101
        have e : (((100 : ℕ) : ℝ) + 1) / 2 = ((101 : ℕ) : ℝ) / 2 := by norm_num
        rw [e]
        have hq : (1.1 / a) ^ (100 + 1) * (101 : ℝ) ^ 101 = (111.1 / a) ^ 101 := by
          rw [← mul_pow]; ring_nf
        have hs : 111.1 / a ≤ 1 / 600 := by rw [div_le_iff₀ ha0]; linarith
        have hs0 : 0 ≤ 111.1 / a := by positivity
        have h5 : (111.1 / a) ^ 101 ≤ (1 / 600) ^ 5 :=
          (pow_le_pow_of_le_one hs0 (by linarith) (by norm_num : 5 ≤ 101)).trans
            (pow_le_pow_left₀ hs0 hs 5)
        have hpow0 : 0 ≤ (1.1 / a) ^ (100 + 1) := by positivity
        calc 1 / 2 * (9 / 10 : ℝ) ^ ⌈-u⌉ * Real.Gamma (((101 : ℕ) : ℝ) / 2) * (1.1 / a) ^ (100 + 1)
            ≤ 1 / 2 * 1 * (2 * ((101 : ℕ) : ℝ) ^ 101) * (1.1 / a) ^ (100 + 1) := by gcongr
          _ = (111.1 / a) ^ 101 := by push_cast; rw [← hq]; ring
          _ ≤ (1 / 600) ^ 5 := h5
          _ ≤ 1 / 10 ^ 12 := by norm_num
      have hRS'' := hRS.trans hRS'
      rw [hG0, ← hwe]
      have : 0 ≤ 0.2 / (a - 0.865) * Real.exp (Real.log 9 * u) := by positivity
      push_cast at hRS''
      linarith
    · -- u ≤ −97, K = ⌊−u⌋ + 3
      have hG0 : tailG u = Real.exp ((-u + 5) * (-u + 4) - u) := by unfold tailG; rw [if_pos hu97]
      set m := -u with hm
      have hm97 : 97 ≤ m := by linarith
      set K := ⌊m⌋₊ + 3 with hK
      have hfl : (⌊m⌋₊ : ℝ) ≤ m := Nat.floor_le (by linarith)
      have hfl' : m < (⌊m⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one m
      have hKr : (K : ℝ) = (⌊m⌋₊ : ℝ) + 3 := by rw [hK]; push_cast; ring
      have hMle : ((K + 1 : ℕ) : ℝ) ≤ m + 4 := by push_cast; linarith
      have hM1 : 1 ≤ K + 1 := by omega
      set M := K + 1 with hMdef
      have hMM : ∀ k : ℕ, 1 ≤ k → k ≤ M → Real.Gamma ((k : ℝ) / 2) ≤ 2 * (M : ℝ) ^ M := by
        intro k hk1 hkM
        refine (Gamma_half_le k hk1).trans ?_
        have hkM' : (k : ℝ) ≤ M := by exact_mod_cast hkM
        have hM1' : (1 : ℝ) ≤ M := by exact_mod_cast hM1
        have := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ k) hkM' k
        have := pow_le_pow_right₀ hM1' hkM
        linarith
      rw [dec K]
      refine (norm_add_le _ _).trans ?_
      have hκa1 : κ0 / a ≤ 1 := by rw [div_le_one ha0]; linarith
      have hsum : ‖∑ k ∈ Finset.range K, c (k + 1) u / (a : ℂ) ^ (k + 1)‖ ≤ K * (P0 * w * (2 * (M : ℝ) ^ M)) := by
        refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun k _ => hCk k).trans ?_)
        have : ∀ k ∈ Finset.range K, P0 * w * (Real.Gamma (((k + 1 : ℕ) : ℝ) / 2) * (κ0 / a) ^ (k + 1)) ≤
            P0 * w * (2 * (M : ℝ) ^ M) := by
          intro k hk
          have hk' := Finset.mem_range.1 hk
          have hG := hMM (k + 1) (by omega) (by omega)
          have hp : (κ0 / a) ^ (k + 1) ≤ 1 := pow_le_one₀ (by positivity) hκa1
          have hp0 : 0 ≤ (κ0 / a) ^ (k + 1) := by positivity
          have hG0 : 0 ≤ Real.Gamma (((k + 1 : ℕ) : ℝ) / 2) := Gamma_half_nonneg _
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          calc Real.Gamma (((k + 1 : ℕ) : ℝ) / 2) * (κ0 / a) ^ (k + 1) ≤ Real.Gamma (((k + 1 : ℕ) : ℝ) / 2) * 1 :=
                mul_le_mul_of_nonneg_left hp hG0
            _ ≤ _ := by rw [mul_one]; exact hG
        refine (Finset.sum_le_card_nsmul _ _ _ this).trans ?_
        rw [Finset.card_range, nsmul_eq_mul]
      have hRS := hRSneg u K (by omega) hu (by rw [hKr]; linarith)
      have hRS' : 1 / 2 * (9 / 10 : ℝ) ^ ⌈-u⌉ * Real.Gamma ((((K : ℕ) : ℝ) + 1) / 2) * (1.1 / a) ^ (K + 1)
          ≤ (M : ℝ) ^ M := by
        have hz : (9 / 10 : ℝ) ^ ⌈-u⌉ ≤ 1 := zpow_le_one₀ (by norm_num) (by norm_num) (Int.ceil_nonneg (by linarith))
        have hz0 : 0 ≤ (9 / 10 : ℝ) ^ ⌈-u⌉ := zpow_nonneg (by norm_num) _
        have e : (((K : ℕ) : ℝ) + 1) / 2 = ((M : ℕ) : ℝ) / 2 := by rw [hMdef]; push_cast; ring
        rw [e]
        have hG := hMM M hM1 le_rfl
        have hG0 : 0 ≤ Real.Gamma (((M : ℕ) : ℝ) / 2) := Gamma_half_nonneg _
        have hp : (1.1 / a) ^ (K + 1) ≤ 1 := pow_le_one₀ (by positivity) (by rw [div_le_one ha0]; linarith)
        have hp0 : 0 ≤ (1.1 / a) ^ (K + 1) := by positivity
        calc 1 / 2 * (9 / 10 : ℝ) ^ ⌈-u⌉ * Real.Gamma (((M : ℕ) : ℝ) / 2) * (1.1 / a) ^ (K + 1)
            ≤ 1 / 2 * 1 * (2 * (M : ℝ) ^ M) * 1 := by gcongr
          _ = (M : ℝ) ^ M := by ring
      have hRS'' := hRS.trans hRS'
      -- total ≤ M^M (2 K P0 w + 1) ≤ M^(M+1) w ≤ exp((m+5)(m+4) + m)
      have hP36 := P0_le
      have hMpow0 : 0 ≤ (M : ℝ) ^ M := by positivity
      have hMr : (M : ℝ) = K + 1 := by rw [hMdef]; push_cast; ring
      have htot : K * (P0 * w * (2 * (M : ℝ) ^ M)) + (M : ℝ) ^ M ≤ (M : ℝ) ^ (M + 1) * w := by
        rw [pow_succ]
        have hK0 : (0 : ℝ) ≤ K := by positivity
        have h2P0 : 2 * P0 ≤ 1 := by linarith only [hP36]
        have h2P : P0 * w * 2 ≤ w := by
          calc P0 * w * 2 = (2 * P0) * w := by ring
            _ ≤ 1 * w := mul_le_mul_of_nonneg_right h2P0 (by linarith only [hw1])
            _ = w := one_mul w
        have h1 : (K : ℝ) * (P0 * w * 2) ≤ K * w := mul_le_mul_of_nonneg_left h2P hK0
        have : K * (P0 * w * 2) + 1 ≤ M * w := by rw [hMr]; linarith only [h1, hw1]
        calc (K : ℝ) * (P0 * w * (2 * (M : ℝ) ^ M)) + (M : ℝ) ^ M = (M : ℝ) ^ M * (K * (P0 * w * 2) + 1) := by ring
          _ ≤ (M : ℝ) ^ M * (M * w) := mul_le_mul_of_nonneg_left this hMpow0
          _ = (M : ℝ) ^ M * M * w := by ring
      have hexp : (M : ℝ) ^ (M + 1) * w ≤ Real.exp ((-u + 5) * (-u + 4) - u) := by
        have h1 := pow_le_exp_sq hM1
        have h2 : w ≤ Real.exp m := by
          rw [hwe]; apply Real.exp_le_exp.2
          have e : -Real.log 2 * u = Real.log 2 * m := by rw [hm]; ring
          rw [e]
          have : Real.log 2 * m ≤ 1 * m := mul_le_mul_of_nonneg_right (by linarith only [Real.log_two_lt_d9]) (by linarith only [hm97])
          linarith only [this]
        have h3 : ((M : ℝ) + 1) * M ≤ (m + 5) * (m + 4) := by
          have : (0 : ℝ) ≤ M := Nat.cast_nonneg M
          exact mul_le_mul (by linarith only [hMle]) hMle this (by linarith only [hm97])
        calc (M : ℝ) ^ (M + 1) * w ≤ Real.exp (((M : ℝ) + 1) * M) * Real.exp m :=
              mul_le_mul h1 h2 (by linarith only [hw1]) (Real.exp_pos _).le
          _ = Real.exp (((M : ℝ) + 1) * M + m) := by rw [Real.exp_add]
          _ ≤ Real.exp ((-u + 5) * (-u + 4) - u) := by
              apply Real.exp_le_exp.2; linarith only [h3, hm]
      rw [hG0]
      have : 0 ≤ 0.2 / (a - 0.865) * Real.exp (Real.log 9 * u) := by positivity
      have h9 : 0 ≤ 0.029 / a * Real.exp (-Real.log 2 * u) := by positivity
      have hsumall := add_le_add hsum hRS''
      have h12 : (0 : ℝ) ≤ 1 / 10 ^ 12 := by norm_num
      have hexp' : Real.exp ((-u + 5) * (-u + 4) - u) = Real.exp ((m + 5) * (m + 4) - u) := rfl
      rw [hexp'] at hexp
      exact hsumall.trans (htot.trans (hexp.trans (le_add_of_nonneg_left (add_nonneg (add_nonneg this h9) h12))))


/-! ### The exponent-error factor -/

/-- `‖e^z − 1‖ ≤ 2(e^{2q} − 1)` whenever `‖z‖ ≤ q`. -/
lemma norm_cexp_sub_one_le {z : ℂ} {q : ℝ} (hz : ‖z‖ ≤ q) :
    ‖cexp z - 1‖ ≤ 2 * (Real.exp (2 * q) - 1) := by
  have hq0 : 0 ≤ q := (norm_nonneg z).trans hz
  have h2q : 1 + 2 * q ≤ Real.exp (2 * q) := by linarith [Real.add_one_le_exp (2 * q)]
  rcases le_or_gt ‖z‖ 1 with h1 | h1
  · exact (Complex.norm_exp_sub_one_le h1).trans (by linarith)
  · have hq1 : 1 ≤ q := by linarith
    have hE : ‖cexp z‖ ≤ Real.exp q := (Complex.norm_exp_le_exp_norm z).trans (Real.exp_le_exp.2 hz)
    have hsq : Real.exp (2 * q) = Real.exp q * Real.exp q := by rw [← Real.exp_add]; ring_nf
    have hq2 : 2 ≤ Real.exp q := by linarith [Real.add_one_le_exp q]
    calc ‖cexp z - 1‖ ≤ ‖cexp z‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ ≤ Real.exp q + 1 := by rw [norm_one]; linarith
      _ ≤ 2 * (Real.exp (2 * q) - 1) := by rw [hsq]; nlinarith

lemma cexp_neg_sq (v : ℝ) : cexp (-(v : ℂ) ^ 2) = ((Real.exp (-v ^ 2) : ℝ) : ℂ) := by
  rw [ofReal_exp]; push_cast; ring_nf

lemma norm_cexp_neg_sq (v : ℝ) : ‖cexp (-(v : ℂ) ^ 2)‖ = Real.exp (-v ^ 2) := by
  rw [cexp_neg_sq, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]

/-- `‖e^{E}Q − C₀‖ ≤ e^{q}‖Q − C₀‖ + (e^{2q} − 1)` for `‖E‖ ≤ q`, `‖C₀‖ ≤ 1/2`. -/
lemma norm_expQ_sub_le {E Q c : ℂ} {q : ℝ} (hE : ‖E‖ ≤ q) (hc : ‖c‖ ≤ 1 / 2) :
    ‖cexp E * Q - c‖ ≤ Real.exp q * ‖Q - c‖ + (Real.exp (2 * q) - 1) := by
  have e : cexp E * Q - c = cexp E * (Q - c) + (cexp E - 1) * c := by ring
  rw [e]
  have h1 : ‖cexp E * (Q - c)‖ ≤ Real.exp q * ‖Q - c‖ := by
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right ((Complex.norm_exp_le_exp_norm E).trans (Real.exp_le_exp.2 hE))
      (norm_nonneg _)
  have h2 : ‖(cexp E - 1) * c‖ ≤ Real.exp (2 * q) - 1 := by
    rw [norm_mul]
    have := norm_cexp_sub_one_le hE
    have hq0 : 0 ≤ Real.exp (2 * q) - 1 := by
      have : 0 ≤ q := (norm_nonneg E).trans hE
      have := Real.add_one_le_exp (2 * q); linarith
    calc ‖cexp E - 1‖ * ‖c‖ ≤ (2 * (Real.exp (2 * q) - 1)) * (1 / 2) :=
          mul_le_mul this hc (norm_nonneg _) (by linarith)
      _ = Real.exp (2 * q) - 1 := by ring
  exact (norm_add_le _ _).trans (add_le_add h1 h2)

/-! ### The far negative tail -/

/-- For `U = σ + √t v ≤ −97`, the tail majorant is swallowed by half of the Gaussian:
`e^{−v²} e^{(U²+1)/A} G(U) ≤ e^{−1000} e^{−v²/2}`. -/
lemma tail_le {t σ A v : ℝ} (ht0 : 0 < t) (ht : t ≤ 1 / 5) (hσ : -3 ≤ σ) (hA : 100 ≤ A) :
    Real.exp (-v ^ 2) * (Real.exp (((σ + Real.sqrt t * v) ^ 2 + 1) / A) * tailG (σ + Real.sqrt t * v)) ≤
      Real.exp (-1000) * Real.exp (-(1 / 2) * v ^ 2) := by
  set U := σ + Real.sqrt t * v with hU
  unfold tailG
  split_ifs with h97
  · rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    apply Real.exp_le_exp.2
    set m := -U with hm
    have hm97 : 97 ≤ m := by linarith
    have hst : Real.sqrt t ^ 2 = t := Real.sq_sqrt ht0.le
    -- t v² = (U − σ)² ≥ (m − 3)²
    have hUs : Real.sqrt t * v = U - σ := by rw [hU]; ring
    have htv : t * v ^ 2 = (U - σ) ^ 2 := by rw [← hUs, mul_pow, hst]
    have hms : (m - 3) ^ 2 ≤ (U - σ) ^ 2 := by
      have : U - σ ≤ -(m - 3) := by linarith
      nlinarith
    have hv : 5 * (m - 3) ^ 2 ≤ v ^ 2 := by nlinarith
    have hq : (U ^ 2 + 1) / A ≤ (m ^ 2 + 1) / 100 := by
      have : U ^ 2 = m ^ 2 := by rw [hm]; ring
      rw [this]; exact div_le_div_of_nonneg_left (by positivity) (by norm_num) hA
    have : -U = m := rfl
    nlinarith
  · rw [mul_zero, mul_zero]; positivity

/-! ### Assembly (HB main.tex:396-466) -/

/-- The integrand majorant: three Gaussian-completed Arias pieces, the constant-mode error and the tail. -/
def Φb (A a t σ v : ℝ) : ℝ :=
  0.2 / (a - 0.865) * gq (1 / A) (Real.log 9) t σ v + 0.029 / a * gq (1 / A) (-Real.log 2) t σ v +
    1 / 10 ^ 12 * gq (1 / A) 0 t σ v + (gq (2 / A) 0 t σ v - Real.exp (-1 * v ^ 2)) +
    Real.exp (-1000) * Real.exp (-(1 / 2) * v ^ 2)

lemma integrable_Φb {A a t σ : ℝ} (ht0 : 0 < t) (ht : t ≤ 1 / 5) (hA : 1 ≤ A) :
    Integrable (Φb A a t σ) := by
  have hD1 : 0 < 1 - 1 / A * t := by
    have : 1 / A * t ≤ 1 / 5 := by
      calc 1 / A * t ≤ 1 * (1 / 5) := mul_le_mul (by rw [div_le_one (by linarith)]; exact hA) ht ht0.le
            (by norm_num)
        _ = 1 / 5 := by ring
    linarith
  have hD2 : 0 < 1 - 2 / A * t := by
    have : 2 / A * t ≤ 2 / 5 := by
      calc 2 / A * t ≤ 2 * (1 / 5) := mul_le_mul (by rw [div_le_iff₀ (by linarith)]; linarith) ht ht0.le
            (by norm_num)
        _ = 2 / 5 := by ring
    linarith
  unfold Φb
  refine ((((integrable_gq ht0.le hD1).const_mul _).add ((integrable_gq ht0.le hD1).const_mul _)).add
    ((integrable_gq ht0.le hD1).const_mul _)).add ((integrable_gq ht0.le hD2).sub
      (integrable_exp_neg_mul_sq one_pos)) |>.add ((integrable_exp_neg_mul_sq (by norm_num)).const_mul _)

lemma integral_Φb {A a t σ : ℝ} (ht0 : 0 < t) (ht : t ≤ 1 / 5) (hA : 1 ≤ A) :
    (Real.sqrt π)⁻¹ * ∫ v, Φb A a t σ v =
      0.2 / (a - 0.865) * GE (1 / A) (Real.log 9) t σ + 0.029 / a * GE (1 / A) (-Real.log 2) t σ +
        1 / 10 ^ 12 * GE (1 / A) 0 t σ + (GE (2 / A) 0 t σ - 1) + Real.exp (-1000) * Real.sqrt 2 := by
  have hD1 : 0 < 1 - 1 / A * t := by
    have : 1 / A * t ≤ 1 / 5 := by
      calc 1 / A * t ≤ 1 * (1 / 5) := mul_le_mul (by rw [div_le_one (by linarith)]; exact hA) ht ht0.le
            (by norm_num)
        _ = 1 / 5 := by ring
    linarith
  have hD2 : 0 < 1 - 2 / A * t := by
    have : 2 / A * t ≤ 2 / 5 := by
      calc 2 / A * t ≤ 2 * (1 / 5) := mul_le_mul (by rw [div_le_iff₀ (by linarith)]; linarith) ht ht0.le
            (by norm_num)
        _ = 2 / 5 := by ring
    linarith
  have i1 := integrable_gq (l := Real.log 9) (σ := σ) ht0.le hD1
  have i2 := integrable_gq (l := -Real.log 2) (σ := σ) ht0.le hD1
  have i3 := integrable_gq (l := 0) (σ := σ) ht0.le hD1
  have i4 := integrable_gq (l := 0) (σ := σ) ht0.le hD2
  have i5 := integrable_exp_neg_mul_sq (b := 1) one_pos
  have i6 := integrable_exp_neg_mul_sq (b := 1 / 2) (by norm_num)
  have g1 := integral_gq (l := Real.log 9) (σ := σ) ht0.le hD1
  have g2 := integral_gq (l := -Real.log 2) (σ := σ) ht0.le hD1
  have g3 := integral_gq (l := 0) (σ := σ) ht0.le hD1
  have g4 := integral_gq (l := 0) (σ := σ) ht0.le hD2
  have g5 : ∫ v : ℝ, Real.exp (-1 * v ^ 2) = Real.sqrt π := by rw [integral_gaussian]; simp
  have g6 : ∫ v : ℝ, Real.exp (-(1 / 2) * v ^ 2) = Real.sqrt π * Real.sqrt 2 := by
    rw [integral_gaussian, show π / (1 / 2) = π * 2 by ring, Real.sqrt_mul Real.pi_pos.le]
  set c1 := 0.2 / (a - 0.865)
  set c2 := 0.029 / a
  have j1 : Integrable (fun v => c1 * gq (1 / A) (Real.log 9) t σ v) := i1.const_mul _
  have j2 : Integrable (fun v => c2 * gq (1 / A) (-Real.log 2) t σ v) := i2.const_mul _
  have j3 : Integrable (fun v => 1 / 10 ^ 12 * gq (1 / A) 0 t σ v) := i3.const_mul _
  have j4 : Integrable (fun v => gq (2 / A) 0 t σ v - Real.exp (-1 * v ^ 2)) := i4.sub i5
  have j6 : Integrable (fun v => Real.exp (-1000) * Real.exp (-(1 / 2) * v ^ 2)) := i6.const_mul _
  have j12 : Integrable (fun v => c1 * gq (1 / A) (Real.log 9) t σ v + c2 * gq (1 / A) (-Real.log 2) t σ v) :=
    j1.add j2
  have j123 : Integrable (fun v => c1 * gq (1 / A) (Real.log 9) t σ v + c2 * gq (1 / A) (-Real.log 2) t σ v +
      1 / 10 ^ 12 * gq (1 / A) 0 t σ v) := j12.add j3
  have j1234 : Integrable (fun v => c1 * gq (1 / A) (Real.log 9) t σ v + c2 * gq (1 / A) (-Real.log 2) t σ v +
      1 / 10 ^ 12 * gq (1 / A) 0 t σ v + (gq (2 / A) 0 t σ v - Real.exp (-1 * v ^ 2))) := j123.add j4
  unfold Φb
  rw [integral_add j1234 j6, integral_add j123 j4, integral_add j12 j3, integral_add j1 j2, integral_sub i4 i5,
    integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul, g5, g6]
  have hs : 0 < Real.sqrt π := Real.sqrt_pos.2 Real.pi_pos
  rw [← g1, ← g2, ← g3, ← g4]
  field_simp

/-- **`RemainderFromArias`** (HB main.tex:396-466): Polymath Prop. 6.2 (`AriasRS`) implies HB eq (R) with (eps). -/
theorem remainderFromArias : RemainderFromArias := by
  intro hAr t ht x hx σ hσ
  obtain ⟨C, -, hC0n, hCpos, hCneg, hRS⟩ := hAr
  have ht0 : 0 < t := ht.1
  have ht5 : t ≤ 1 / 5 := ht.2
  have hx4 : 4 ≤ x := by linarith
  set T' := Tp t x with hT'
  have hT'x : x / 2 ≤ T' := by rw [hT']; unfold Tp; have := Real.pi_pos; nlinarith
  have hT'0 : 0 < T' := by linarith
  set a := aOf T' with ha_def
  have haT : aT t x = a := rfl
  have ha : 69000 ≤ a := by
    rw [ha_def, aOf, Real.le_sqrt (by norm_num) (by positivity), le_div_iff₀ (by positivity)]
    nlinarith [Real.pi_lt_d2, Real.pi_pos]
  set N := ⌊a⌋₊ with hN
  set ρ := 1 - 2 * (a - N) with hρ
  set A := x / 2 - 3 with hA
  have hA1 : 3 * 10 ^ 10 - 3 ≤ A := by rw [hA]; linarith
  -- the integrand
  set h : ℝ → ℂ := fun v => cexp (Eexp T' (σ + Real.sqrt t * v)) * Qr N T' (σ + Real.sqrt t * v) with hh
  set f : ℝ → ℂ := fun v => cexp (-(v : ℂ) ^ 2) * h v with hf
  have hRt := Phase.Rt_ratio ht0 N σ hx4
  rw [haT]
  have hσ4 : |σ| ≤ 4 := abs_le.2 ⟨by linarith [hσ.1], by linarith [hσ.2]⟩
  have ha1 : 1 < a := by linarith
  have heps0 : 0 ≤ epsB σ a := by
    unfold epsB
    have : 0 ≤ (0.3 * (9 : ℝ) ^ σ + 0.04 * (2 : ℝ) ^ (-σ)) / (a - 1) := by
      apply div_nonneg _ (by linarith); positivity
    positivity
  by_cases hfi : Integrable f
  swap
  · refine ⟨0, 0, ?_, by simp, by simpa using heps0⟩
    rw [hRt]
    have : ∫ v : ℝ, cexp (-(v : ℂ) ^ 2) * (cexp (Eexp T' (σ + Real.sqrt t * v)) * Qr N T' (σ + Real.sqrt t * v))
        = 0 := integral_undef hfi
    rw [this]; simp
  -- the projected part
  set g : ℝ → ℂ := fun v => cexp (-(v : ℂ) ^ 2) * proj (h v) with hg
  have hhm : AEStronglyMeasurable h := by
    have e : h = fun v : ℝ => cexp ((v : ℂ) ^ 2) * f v := by
      funext v; rw [hf]
      rw [← mul_assoc, ← Complex.exp_add]; simp
    rw [e]
    exact (Continuous.aestronglyMeasurable (by fun_prop)).mul hfi.aestronglyMeasurable
  have hgm : AEStronglyMeasurable g :=
    (Continuous.aestronglyMeasurable (by fun_prop)).mul
      (measurable_proj.comp_aemeasurable hhm.aemeasurable).aestronglyMeasurable
  have hgb : ∀ v, ‖g v‖ ≤ 1 / 2 * Real.exp (-1 * v ^ 2) := by
    intro v; rw [hg]
    rw [norm_mul, norm_cexp_neg_sq]
    have := norm_proj_le (h v)
    have : Real.exp (-1 * v ^ 2) = Real.exp (-v ^ 2) := by ring_nf
    rw [this]; nlinarith [Real.exp_pos (-v ^ 2)]
  have hgi : Integrable g :=
    Integrable.mono' ((integrable_exp_neg_mul_sq one_pos).const_mul (1 / 2)) hgm
      (Filter.Eventually.of_forall hgb)
  refine ⟨((Real.sqrt π : ℝ) : ℂ)⁻¹ * ∫ v : ℝ, g v, ((Real.sqrt π : ℝ) : ℂ)⁻¹ * ∫ v : ℝ, (f v - g v), ?_, ?_, ?_⟩
  · have hJ : (∫ v : ℝ, cexp (-(v : ℂ) ^ 2) * (cexp (Eexp (Tp t x) (σ + Real.sqrt t * v)) *
        Qr N (Tp t x) (σ + Real.sqrt t * v))) = (∫ v : ℝ, g v) + ∫ v : ℝ, (f v - g v) := by
      have hfg : Integrable (fun v : ℝ => f v - g v) := hfi.sub hgi
      rw [← integral_add hgi hfg]
      congr 1; funext v; simp only [hf, hh]; ring
    rw [hRt, hJ]; ring
  · -- ‖C₀‖ ≤ 1/2
    have hs : 0 < Real.sqrt π := Real.sqrt_pos.2 Real.pi_pos
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs]
    have hI : ‖∫ v : ℝ, g v‖ ≤ ∫ v : ℝ, 1 / 2 * Real.exp (-1 * v ^ 2) :=
      norm_integral_le_of_norm_le ((integrable_exp_neg_mul_sq one_pos).const_mul (1 / 2))
        (Filter.Eventually.of_forall hgb)
    rw [integral_const_mul, integral_gaussian] at hI
    simp only [div_one] at hI
    rw [inv_mul_le_iff₀ hs]; linarith
  · -- ‖ε‖ ≤ (eps)
    have hs : 0 < Real.sqrt π := Real.sqrt_pos.2 Real.pi_pos
    have hA100 : 100 ≤ A := by linarith
    have hpt : ∀ v, ‖f v - g v‖ ≤ Φb A a t σ v := by
      intro v
      set U := σ + Real.sqrt t * v with hU
      have e1 : f v - g v = cexp (-(v : ℂ) ^ 2) * (h v - proj (h v)) := by rw [hf, hg]; ring
      rw [e1, norm_mul, norm_cexp_neg_sq]
      have hc : ‖C 0 ρ U‖ ≤ 1 / 2 := hC0n ρ U
      have hp := norm_sub_proj_le (h v) (C 0 ρ U) hc
      have hE : ‖Eexp T' U‖ ≤ (U ^ 2 + 1) / A := Phase.norm_Eexp_le_A (by linarith) hT'x U
      have hq := norm_expQ_sub_le (Q := Qr N T' U) hE hc
      have hAr := arias_pointwise (fun k u => C k ρ u) (fun u => Qr N T' u) a ha
        (fun k u hk hu => hCpos k ρ u hk hu) (fun k u hk hu => hCneg k ρ u hk hu)
        (fun u K hK hu => (hRS u T' hT'0 K hK).1 hu) (fun u K hK hu hKu => (hRS u T' hT'0 K hK).2 hu hKu) U
      have hev : 0 < Real.exp (-v ^ 2) := Real.exp_pos _
      have htl := tail_le (σ := σ) (A := A) (v := v) ht0 ht5 (by linarith [hσ.1]) hA100
      have chain : ‖h v - proj (h v)‖ ≤
          Real.exp ((U ^ 2 + 1) / A) * ariasB a U + (Real.exp (2 * ((U ^ 2 + 1) / A)) - 1) := by
        refine hp.trans (hq.trans ?_)
        exact add_le_add (mul_le_mul_of_nonneg_left hAr (Real.exp_pos ((U ^ 2 + 1) / A)).le) le_rfl
      refine (mul_le_mul_of_nonneg_left chain hev.le).trans ?_
      · unfold Φb gq ariasB
        have e9 : Real.exp (1 / A * (U ^ 2 + 1) + Real.log 9 * U) =
            Real.exp ((U ^ 2 + 1) / A) * Real.exp (Real.log 9 * U) := by rw [← Real.exp_add]; ring_nf
        have e2 : Real.exp (1 / A * (U ^ 2 + 1) + -Real.log 2 * U) =
            Real.exp ((U ^ 2 + 1) / A) * Real.exp (-Real.log 2 * U) := by rw [← Real.exp_add]; ring_nf
        have e0 : Real.exp (1 / A * (U ^ 2 + 1) + 0 * U) = Real.exp ((U ^ 2 + 1) / A) := by ring_nf
        have e0' : Real.exp (2 / A * (U ^ 2 + 1) + 0 * U) = Real.exp (2 * ((U ^ 2 + 1) / A)) := by ring_nf
        have e1' : Real.exp (-1 * v ^ 2) = Real.exp (-v ^ 2) := by ring_nf
        rw [e9, e2, e0, e0', e1']
        have hT := htl
        rw [← hU] at hT
        linarith [hT]
    have hI : ‖∫ v : ℝ, (f v - g v)‖ ≤ ∫ v : ℝ, Φb A a t σ v :=
      norm_integral_le_of_norm_le (integrable_Φb ht0 ht5 (by linarith)) (Filter.Eventually.of_forall hpt)
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs]
    refine (mul_le_mul_of_nonneg_left hI (inv_nonneg.2 hs.le)).trans ?_
    rw [integral_Φb ht0 ht5 (by linarith)]
    -- numerics
    have hk1 : 0 ≤ 1 / A := by positivity
    have hk1' : 1 / A ≤ 1 / 10 ^ 10 := by
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
    have hk2 : 0 ≤ 2 / A := by positivity
    have hk2' : 2 / A ≤ 1 / 10 ^ 10 := by
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
    have b9 := GE_log9_le hk1 hk1' ht0 ht5 hσ4
    have b2 := GE_log2_le hk1 hk1' ht0 ht5 hσ4
    have b0 := GE_zero_le hk1 hk1' ht0 ht5 hσ4
    have b0' := GE_zero_le hk2 hk2' ht0 ht5 hσ4
    have hδ : Real.exp (-1000) * Real.sqrt 2 ≤ 1 / 10 ^ 9 := by
      have h1 : Real.exp (-1000) ≤ 1 / 10 ^ 10 := by
        have h2 : Real.exp 1000 = Real.exp 1 ^ 1000 := by rw [← Real.exp_nat_mul]; norm_num
        have h3 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
        have h4 : (2 : ℝ) ^ 1000 ≤ Real.exp 1 ^ 1000 := pow_le_pow_left₀ (by norm_num) h3 1000
        have h5 : (10 : ℝ) ^ 10 ≤ 2 ^ 1000 :=
          calc (10 : ℝ) ^ 10 ≤ 2 ^ 34 := by norm_num
            _ ≤ 2 ^ 1000 := pow_le_pow_right₀ (by norm_num) (by norm_num)
        have hE : (10 : ℝ) ^ 10 ≤ Real.exp 1000 := by rw [h2]; exact h5.trans h4
        rw [Real.exp_neg, one_div]; exact inv_anti₀ (by positivity) hE
      have h2 : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
      have := Real.exp_pos (-1000)
      nlinarith [Real.sqrt_nonneg 2]
    unfold epsB
    rw [rpow9, rpow2]
    have e9p := Real.exp_pos (Real.log 9 * σ)
    have e2p := Real.exp_pos (-Real.log 2 * σ)
    have hq9 : 0.2 / (a - 0.865) * GE (1 / A) (Real.log 9) t σ ≤ 0.3 * Real.exp (Real.log 9 * σ) / (a - 1) := by
      calc 0.2 / (a - 0.865) * GE (1 / A) (Real.log 9) t σ ≤ 0.2 / (a - 0.865) * (1.5 * Real.exp (Real.log 9 * σ)) :=
            mul_le_mul_of_nonneg_left b9 (div_nonneg (by norm_num) (by linarith))
        _ = 0.3 * Real.exp (Real.log 9 * σ) / (a - 0.865) := by ring
        _ ≤ 0.3 * Real.exp (Real.log 9 * σ) / (a - 1) :=
            div_le_div_of_nonneg_left (by positivity) (by linarith) (by linarith)
    have hq2 : 0.029 / a * GE (1 / A) (-Real.log 2) t σ ≤ 0.04 * Real.exp (-Real.log 2 * σ) / (a - 1) := by
      calc 0.029 / a * GE (1 / A) (-Real.log 2) t σ ≤ 0.029 / a * (1.03 * Real.exp (-Real.log 2 * σ)) :=
            mul_le_mul_of_nonneg_left b2 (div_nonneg (by norm_num) (by linarith))
        _ = 0.02987 * Real.exp (-Real.log 2 * σ) / a := by ring
        _ ≤ 0.04 * Real.exp (-Real.log 2 * σ) / a := by gcongr; norm_num
        _ ≤ 0.04 * Real.exp (-Real.log 2 * σ) / (a - 1) :=
            div_le_div_of_nonneg_left (by positivity) (by linarith) (by linarith)
    have hsplit : (0.3 * Real.exp (Real.log 9 * σ) + 0.04 * Real.exp (-Real.log 2 * σ)) / (a - 1) =
        0.3 * Real.exp (Real.log 9 * σ) / (a - 1) + 0.04 * Real.exp (-Real.log 2 * σ) / (a - 1) := by ring
    rw [hsplit]
    have hc3 : 1 / 10 ^ 12 * GE (1 / A) 0 t σ ≤ 1 / 10 ^ 12 * (1 + 1 / (4 * 10 ^ 8)) :=
      mul_le_mul_of_nonneg_left b0 (by norm_num)
    linarith

/-! ### Corollaries -/

/-- `ApproxDisk X` from THREE named statements: the Riemann–Siegel formula, its residue expansion, and Arias de
Reyna's bounds (Polymath Prop. 6.2). -/
theorem approxDisk_of_props''''' (hRS : RSFormula) (hRes : RSResidues) (hAr : AriasRS) : Assembly.ApproxDisk PointBounds.X :=
  Normalise.approxDisk_of_props'''' hRS hRes hAr remainderFromArias

/-- D4c-5c's `Λ ≤ 0.13963` with `ApproxDisk X` replaced by the three remaining named statements. -/
theorem deBruijnNewmanConstant_le_heatFlow_of_approxProps''''' {b : ℝ} (hb1 : 1 / 2 ≤ b) (hb2 : b ≤ 7 / 8)
    (hb : DbnConverse.ZetaZeroFreeRight b) (hhead : LogDeriv.HeadLemma PointBounds.X)
    (hRS : RSFormula) (hRes : RSResidues) (hAr : AriasRS)
    (hs : Rows.RowScalarsAll) (hk : ∀ i < 24, LogDeriv.TopSimpleAttain i) :
    DeBruijnNewman.deBruijnNewmanConstant ≤ ((13963 / 100000 : ℝ) : EReal) :=
  Normalise.deBruijnNewmanConstant_le_heatFlow_of_approxProps'''' hb1 hb2 hb hhead hRS hRes hAr remainderFromArias
    hs hk

end DbnConverse.HeatFlow.Remainder
