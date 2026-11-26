/-
Littlewood (1924), with his rate: the gaps between consecutive ordinates of zeta zeros are
O(1 / log log log T). There is an absolute A > 0 such that for all large T, ζ has a zero ρ with
0 < Re ρ < 1 and T < Im ρ ≤ T + A / log log log T (Titchmarsh, *The Theory of the Riemann
Zeta-Function*, Theorem 9.12).

Proof. `ZeroGaps` proves the qualitative statement by a chain of ⌈10/δ⌉ discs from σ = 3
to σ = 1/2 at height T, assuming no zero with |Im ρ − T| ≤ δ. Here the chain is run with explicit
constants. Write L = log T, α = 1 − θ₀ (θ₀ = log 4 / log 6, so 0 < α ≤ 1/2) and
e = log 3 / L. If |log|ζ|| ≤ εL on the small disc of a step with ε ≤ 1, the step gives
ε' ≤ ε + (4ε)^α (6(3 + ε))^θ₀ ≤ 25 ε^α, so by induction |log|ζ|| ≤ b_k L at step k, where
b_k = 625 e^{α^k} (`bnd`), as long as b_k ≤ 1. With K = ⌈10/δ⌉ steps the final disc gives
|J| ≤ b_{K+1} L, and `ZeroGaps`' Γ-side argument is a contradiction once b_{K+1} ≤ δ/8.
For δ ≥ A/ℓ, ℓ = log log log T, A = 22 log(1/α): α^{K+1} ≥ α^{11/δ} ≥ exp(−ℓ/2), so
b_{K+1} ≤ 625 exp(−exp(ℓ/2)/2) ≤ 10⁴/ℓ² ≤ δ/8 once ℓ ≥ 80000/A.
-/
import LeanClassics.ZeroGaps

open Complex Real Set Filter Topology

noncomputable section

namespace LeanClassics.ZeroGapsRate

open LeanClassics.ZeroGaps

/-! ### The exponent α = 1 − θ₀ -/

lemma theta0_ge_half : 1 / 2 ≤ θ₀ := by
  rw [θ₀, le_div_iff₀ (Real.log_pos (by norm_num))]
  have h1 : Real.log 6 ≤ Real.log 16 := Real.log_le_log (by norm_num) (by norm_num)
  have h16 : Real.log 16 = 2 * Real.log 4 := by
    rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.log_pow]; norm_num
  linarith

lemma alpha_pos : 0 < 1 - θ₀ := by linarith [theta0_lt_one]

lemma alpha_lt_one : 1 - θ₀ < 1 := by linarith [theta0_ge_half]

/-- One step for ε ≤ 1: (4ε)^α (6(3 + ε))^θ₀ ≤ 24 ε^α. -/
lemma step_le {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    (4 * ε) ^ (1 - θ₀) * (6 * (3 + ε)) ^ θ₀ ≤ 24 * ε ^ (1 - θ₀) := by
  have hα := alpha_pos
  have hθ := theta0_nonneg
  rw [Real.mul_rpow (by norm_num) hε0.le]
  have h1 : (6 * (3 + ε)) ^ θ₀ ≤ (24 : ℝ) ^ θ₀ :=
    Real.rpow_le_rpow (by positivity) (by linarith) hθ
  have h2 : (4 : ℝ) ^ (1 - θ₀) ≤ (24 : ℝ) ^ (1 - θ₀) :=
    Real.rpow_le_rpow (by norm_num) (by norm_num) hα.le
  have h3 : (24 : ℝ) ^ (1 - θ₀) * (24 : ℝ) ^ θ₀ = 24 := by
    rw [← Real.rpow_add (by norm_num)]; simp
  have hεa : 0 ≤ ε ^ (1 - θ₀) := Real.rpow_nonneg hε0.le _
  have h4 : 0 ≤ (4 : ℝ) ^ (1 - θ₀) := Real.rpow_nonneg (by norm_num) _
  have h5 : 0 ≤ (6 * (3 + ε)) ^ θ₀ := Real.rpow_nonneg (by positivity) _
  calc (4 : ℝ) ^ (1 - θ₀) * ε ^ (1 - θ₀) * (6 * (3 + ε)) ^ θ₀
      ≤ (24 : ℝ) ^ (1 - θ₀) * ε ^ (1 - θ₀) * (24 : ℝ) ^ θ₀ := by
        apply mul_le_mul (mul_le_mul_of_nonneg_right h2 hεa) h1 h5
        exact mul_nonneg (Real.rpow_nonneg (by norm_num) _) hεa
    _ = (24 : ℝ) ^ (1 - θ₀) * (24 : ℝ) ^ θ₀ * ε ^ (1 - θ₀) := by ring
    _ = 24 * ε ^ (1 - θ₀) := by rw [h3]

lemma step_le25 {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    ε + (4 * ε) ^ (1 - θ₀) * (6 * (3 + ε)) ^ θ₀ ≤ 25 * ε ^ (1 - θ₀) := by
  have h1 : ε ≤ ε ^ (1 - θ₀) := by
    calc ε = ε ^ (1 : ℝ) := (Real.rpow_one ε).symm
      _ ≤ ε ^ (1 - θ₀) :=
        Real.rpow_le_rpow_of_exponent_ge hε0 hε1 (by linarith [theta0_nonneg])
  linarith [step_le hε0 hε1]

/-! ### The bound b_k = 625 e^{α^k} -/

/-- The bound after k steps, in units of log T, starting from |log|ζ|| ≤ e log T. -/
def bnd (e : ℝ) (k : ℕ) : ℝ := 625 * e ^ ((1 - θ₀) ^ k)

lemma bnd_pos {e : ℝ} (he : 0 < e) (k : ℕ) : 0 < bnd e k := by
  unfold bnd; have := Real.rpow_pos_of_pos he ((1 - θ₀) ^ k); positivity

lemma sqrt625 : (625 : ℝ) ^ (1 / 2 : ℝ) = 25 := by
  rw [show (625 : ℝ) = 25 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
  norm_num

lemma bnd_succ {e : ℝ} (he : 0 < e) (k : ℕ) : 25 * bnd e k ^ (1 - θ₀) ≤ bnd e (k + 1) := by
  unfold bnd
  have hθ := theta0_ge_half
  rw [Real.mul_rpow (by norm_num) (Real.rpow_nonneg he.le _), ← Real.rpow_mul he.le, ← pow_succ]
  have hp : 0 < e ^ ((1 - θ₀) ^ (k + 1)) := Real.rpow_pos_of_pos he _
  have h625 : 25 ≤ (625 : ℝ) ^ θ₀ := by
    rw [← sqrt625]; exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hθ
  have hsplit : (625 : ℝ) ^ (1 - θ₀) * (625 : ℝ) ^ θ₀ = 625 := by
    rw [← Real.rpow_add (by norm_num)]; simp
  have hpos : 0 < (625 : ℝ) ^ (1 - θ₀) := Real.rpow_pos_of_pos (by norm_num) _
  have h : 25 * (625 : ℝ) ^ (1 - θ₀) ≤ 625 := by nlinarith
  nlinarith

lemma bnd_mono {e : ℝ} (he0 : 0 < e) (he1 : e ≤ 1) : Monotone (bnd e) := by
  refine monotone_nat_of_le_succ fun k => ?_
  unfold bnd
  have h : (1 - θ₀) ^ (k + 1) ≤ (1 - θ₀) ^ k :=
    pow_le_pow_of_le_one alpha_pos.le alpha_lt_one.le (Nat.le_succ k)
  have := Real.rpow_le_rpow_of_exponent_ge he0 he1 h
  linarith

/-! ### The chain with explicit constants -/

lemma chain_rate {δ T : ℝ} (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 4) (hT : 3 ≤ T)
    (hupb : ∀ s : ℂ, 1 / 4 ≤ s.re → |s.im - T| ≤ 1 → Real.log ‖riemannZeta s‖ ≤ 3 * Real.log T)
    (hH : NoZeroNear T δ) (hK : bnd (Real.log 3 / Real.log T) (nSteps δ) ≤ 1) :
    ∀ k : ℕ, k ≤ nSteps δ → ∀ z : ℂ, ‖z‖ ≤ δ / 4 →
      |Real.log ‖riemannZeta ((σc δ k : ℂ) + T * I + z)‖| ≤
        bnd (Real.log 3 / Real.log T) k * Real.log T := by
  set e : ℝ := Real.log 3 / Real.log T with he
  have hL : 0 < Real.log T := Real.log_pos (by linarith)
  have hl3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hl3T : Real.log 3 ≤ Real.log T := Real.log_le_log (by norm_num) hT
  have he0 : 0 < e := div_pos hl3 hL
  have he1 : e ≤ 1 := by rw [he, div_le_one hL]; exact hl3T
  have heL : e * Real.log T = Real.log 3 := by rw [he]; field_simp
  intro k
  induction k with
  | zero =>
    intro _ z hz
    have hb0 : bnd e 0 = 625 * e := by simp [bnd]
    rw [hb0]
    have : -‖z‖ ≤ z.re := by linarith [neg_abs_le z.re, Complex.abs_re_le_norm z]
    refine (abs_log_norm_zeta_le ?_).trans ?_
    · simp [σc]; linarith
    · nlinarith
  | succ k ih =>
    intro hk z hz
    have hkK : k ≤ nSteps δ := by omega
    set ε : ℝ := bnd e k with hε
    have hε0 : 0 < ε := bnd_pos he0 k
    have hε1 : ε ≤ 1 := (bnd_mono he0 he1 hkK).trans hK
    obtain ⟨J, -, -, hJre, hJb⟩ := zeta_disc hδ0 hδ (σc_ge hδ0 hkK) (by linarith)
      hupb hH (mul_pos hε0 hL) (ih hkK)
    set w : ℂ := z - (stepLen δ : ℂ) with hw
    have hwn : ‖w‖ ≤ δ / 2 := by
      calc ‖w‖ ≤ ‖z‖ + ‖(stepLen δ : ℂ)‖ := norm_sub_le _ _
        _ = ‖z‖ + stepLen δ := by rw [Complex.norm_real, Real.norm_of_nonneg (stepLen_pos hδ0).le]
        _ ≤ δ / 2 := by linarith [stepLen_le hδ0]
    have heq : (σc δ (k + 1) : ℂ) + T * I + z = (σc δ k : ℂ) + T * I + w := by
      simp only [hw, σc]; push_cast; ring
    rw [heq]
    have hre := hJre w (mem_ball_zero_iff.mpr (by linarith))
    have hb := hJb w hwn
    rw [step_scale hε0.le hL] at hb
    have h0 := ih hkK 0 (by rw [norm_zero]; linarith)
    rw [add_zero] at h0
    have hJw := Complex.abs_re_le_norm (J w)
    have h25 := step_le25 hε0 hε1
    have hsucc := bnd_succ he0 k
    rw [← hε] at hsucc
    have hP : (ε + (4 * ε) ^ (1 - θ₀) * (6 * (3 + ε)) ^ θ₀) * Real.log T ≤
        bnd e (k + 1) * Real.log T :=
      mul_le_mul_of_nonneg_right (h25.trans hsucc) hL.le
    rw [abs_le] at h0 ⊢
    rw [abs_le] at hJw
    constructor <;> nlinarith

/-! ### The Γ-side contradiction (as in `ZeroGaps.exists_zero_near`) -/

lemma gamma_contra : ∃ T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T → ∀ δ : ℝ, 0 < δ → δ ≤ 1 / 4 →
    NoZeroNear T δ → ∀ J : ℂ → ℂ, AnalyticOnNhd ℂ J (Metric.ball 0 δ) →
      (∀ z ∈ Metric.closedBall (0 : ℂ) (δ / 2), deriv J z =
        deriv riemannZeta (((1 / 2 : ℝ) : ℂ) + T * I + z) /
          riemannZeta (((1 / 2 : ℝ) : ℂ) + T * I + z)) →
      (∀ z : ℂ, ‖z‖ ≤ δ / 2 → ‖J z‖ ≤ δ / 8 * Real.log T) → False := by
  obtain ⟨Cμ, hCμ⟩ := Zeta23.StirlingVert.mu_stirling
  set A : ℝ := 2 * Real.log (4 * Real.pi) + 4 * Real.pi * |Cμ| + 1 with hA
  refine ⟨max 5 (Real.exp A), fun T hT δ hδ0 hδ hH J hJan hJd hJb' => ?_⟩
  have hT5 : 5 ≤ T := (le_max_left _ _).trans hT
  have hLA : A ≤ Real.log T := by
    rw [← Real.log_exp A]; exact Real.log_le_log (Real.exp_pos _) ((le_max_right _ _).trans hT)
  have hL : 0 < Real.log T := Real.log_pos (by linarith)
  set φ : ℝ → ℝ := fun t => (J (((t : ℂ) - T) * I)).im with hφ
  have hzn : ∀ t : ℝ, ‖((t : ℂ) - T) * I‖ = |t - T| := by
    intro t
    rw [norm_mul, Complex.norm_I, mul_one, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs]
  have hderiv : ∀ t : ℝ, |t - T| ≤ δ / 2 → HasDerivAt φ (-(Real.pi * Zeta23.mu t)) t := by
    intro t ht
    set z : ℂ := ((t : ℂ) - T) * I with hz
    have hzb : z ∈ Metric.ball (0 : ℂ) δ := mem_ball_zero_iff.mpr (by rw [hzn]; linarith)
    have hzc : z ∈ Metric.closedBall (0 : ℂ) (δ / 2) :=
      mem_closedBall_zero_iff.mpr (by rw [hzn]; exact ht)
    have hJdiff : DifferentiableAt ℂ J z := (hJan z hzb).differentiableAt
    have h1 : HasDerivAt (fun w : ℂ => (w - T) * I) I (t : ℂ) := by
      simpa using ((hasDerivAt_id (t : ℂ)).sub_const (T : ℂ)).mul_const I
    have h2 := (hJdiff.hasDerivAt.comp (t : ℂ) h1).const_mul (-I)
    have hr := h2.real_of_complex
    have hfun : (fun x : ℝ => (-I * (J ∘ fun w : ℂ => (w - T) * I) (x : ℂ)).re) = φ := by
      funext x; simp [hφ]
    have hval : -I * (deriv J z * I) = deriv J z := by
      ring_nf; rw [Complex.I_sq]; ring
    rw [hfun, hval, hJd z hzc] at hr
    have hs : ((1 / 2 : ℝ) : ℂ) + T * I + z = 1 / 2 + t * I := by
      rw [hz]; push_cast; ring
    have ht1 : 1 < t := by linarith [(abs_le.mp ht).1]
    have hζ : riemannZeta (1 / 2 + t * I) ≠ 0 := by
      refine zeta_ne_zero_near hH (by simp) ?_
      simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im]
      norm_num
      linarith
    rw [hs, re_logDeriv_zeta_half ht1 hζ] at hr
    exact hr
  have hlt : T - δ / 2 < T + δ / 2 := by linarith
  have hcont : ContinuousOn φ (Icc (T - δ / 2) (T + δ / 2)) := fun t ht =>
    (hderiv t (abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩)).continuousAt.continuousWithinAt
  obtain ⟨ξ, hξ, hξeq⟩ := exists_hasDerivAt_eq_slope φ (fun t => -(Real.pi * Zeta23.mu t)) hlt
    hcont (fun t ht => hderiv t (abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩))
  have hd : T + δ / 2 - (T - δ / 2) = δ := by ring
  rw [hd, eq_div_iff hδ0.ne'] at hξeq
  have hφb : ∀ t : ℝ, |t - T| ≤ δ / 2 → |φ t| ≤ δ / 8 * Real.log T := fun t ht =>
    (Complex.abs_im_le_norm _).trans (hJb' _ (by rw [hzn]; exact ht))
  have hb1 := abs_le.mp (hφb (T - δ / 2) (by rw [abs_le]; constructor <;> linarith))
  have hb2 := abs_le.mp (hφb (T + δ / 2) (by rw [abs_le]; constructor <;> linarith))
  have hup : Real.pi * Zeta23.mu ξ * δ ≤ δ / 4 * Real.log T := by nlinarith
  have hupμ : Real.pi * Zeta23.mu ξ ≤ Real.log T / 4 := by
    have : Real.pi * Zeta23.mu ξ * δ ≤ Real.log T / 4 * δ := by linarith
    exact le_of_mul_le_mul_right this hδ0
  have hξ1 : T / 2 ≤ ξ := by linarith [hξ.1]
  have hξpos : 1 ≤ ξ := by linarith
  have hst := hCμ ξ (by rw [abs_of_pos (by linarith)]; exact hξpos)
  rw [abs_of_pos (by linarith : (0 : ℝ) < ξ)] at hst
  have hlogξ : Real.log T - Real.log (4 * Real.pi) ≤ Real.log (ξ / (2 * Real.pi)) := by
    rw [← Real.log_div (by linarith) (by positivity)]
    apply Real.log_le_log (by positivity)
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [Real.pi_pos]
  have hC2 : Cμ / ξ ^ 2 ≤ |Cμ| := by
    rw [div_le_iff₀ (by positivity)]
    have h1 : 1 ≤ ξ ^ 2 := by nlinarith
    nlinarith [le_abs_self Cμ, abs_nonneg Cμ, mul_le_mul_of_nonneg_left h1 (abs_nonneg Cμ)]
  have hμlo : (1 / (2 * Real.pi)) * (Real.log T - Real.log (4 * Real.pi)) - |Cμ| ≤
      Zeta23.mu ξ := by
    have h1 : (1 / (2 * Real.pi)) * (Real.log T - Real.log (4 * Real.pi)) ≤
        (1 / (2 * Real.pi)) * Real.log (ξ / (2 * Real.pi)) :=
      mul_le_mul_of_nonneg_left hlogξ (by positivity)
    linarith [(abs_le.mp hst).1]
  have hπ := Real.pi_pos
  have key : Real.pi * ((1 / (2 * Real.pi)) * (Real.log T - Real.log (4 * Real.pi)) - |Cμ|) ≤
      Real.log T / 4 :=
    (mul_le_mul_of_nonneg_left hμlo hπ.le).trans hupμ
  have e : Real.pi * ((1 / (2 * Real.pi)) * (Real.log T - Real.log (4 * Real.pi)) - |Cμ|) =
      (Real.log T - Real.log (4 * Real.pi)) / 2 - Real.pi * |Cμ| := by
    field_simp
  rw [e] at key
  nlinarith

/-! ### No zero-free window once b_{K+1} ≤ δ/8 -/

theorem exists_zero_near_of_bnd : ∃ T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T → ∀ δ : ℝ, 0 < δ → δ ≤ 1 / 4 →
    bnd (Real.log 3 / Real.log T) (nSteps δ + 1) ≤ δ / 8 → ¬ NoZeroNear T δ := by
  obtain ⟨T₁, hT₁5, hT₁⟩ := upper_bound
  obtain ⟨T₂, hT₂⟩ := gamma_contra
  refine ⟨max T₁ T₂, fun T hT δ hδ0 hδ hbnd hH => ?_⟩
  have hTT₁ : T₁ ≤ T := (le_max_left _ _).trans hT
  have hTT₂ : T₂ ≤ T := (le_max_right _ _).trans hT
  have hT3 : 3 ≤ T := by linarith
  set e : ℝ := Real.log 3 / Real.log T with he
  have hL : 0 < Real.log T := Real.log_pos (by linarith)
  have he0 : 0 < e := div_pos (Real.log_pos (by norm_num)) hL
  have he1 : e ≤ 1 := by
    rw [he, div_le_one hL]; exact Real.log_le_log (by norm_num) hT3
  have hKK : bnd e (nSteps δ) ≤ bnd e (nSteps δ + 1) := bnd_mono he0 he1 (Nat.le_succ _)
  have hK1 : bnd e (nSteps δ) ≤ 1 := by linarith
  have hch := chain_rate hδ0 hδ hT3 (hT₁ T hTT₁) hH hK1 (nSteps δ) le_rfl
  set ε : ℝ := bnd e (nSteps δ) with hε
  have hε0 : 0 < ε := bnd_pos he0 _
  have hin : ∀ z : ℂ, ‖z‖ ≤ δ / 4 →
      |Real.log ‖riemannZeta (((1 / 2 : ℝ) : ℂ) + T * I + z)‖| ≤ ε * Real.log T := by
    intro z hz
    have := hch z hz
    rwa [σc_K hδ0] at this
  obtain ⟨J, hJan, hJd, -, hJb⟩ := zeta_disc hδ0 hδ (le_refl (1 / 2)) (by linarith)
    (hT₁ T hTT₁) hH (mul_pos hε0 hL) hin
  have hstep : (4 * ε) ^ (1 - θ₀) * (6 * (3 + ε)) ^ θ₀ ≤ δ / 8 := by
    have h1 := step_le hε0 hK1
    have h2 := bnd_succ he0 (nSteps δ)
    rw [← hε] at h2
    have h3 : 0 ≤ ε ^ (1 - θ₀) := Real.rpow_nonneg hε0.le _
    linarith
  refine hT₂ T hTT₂ δ hδ0 hδ hH J hJan hJd fun z hz => ?_
  have := hJb z hz
  rw [step_scale hε0.le hL] at this
  exact this.trans (mul_le_mul_of_nonneg_right hstep hL.le)

/-! ### b_{K+1} ≤ δ/8 for δ ≥ A / log log log T -/

/-- Littlewood's constant: A = 22 log(1/α). -/
def Aconst : ℝ := 22 * (-Real.log (1 - θ₀))

lemma Aconst_pos : 0 < Aconst := by
  unfold Aconst
  have := Real.log_neg alpha_pos alpha_lt_one
  linarith

lemma nSteps_succ_le {δ : ℝ} (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 4) :
    ((nSteps δ + 1 : ℕ) : ℝ) ≤ 11 / δ := by
  have h1 : (nSteps δ : ℝ) < 10 / δ + 1 := Nat.ceil_lt_add_one (by positivity)
  have h2 : 4 ≤ 1 / δ := by rw [le_div_iff₀ hδ0]; linarith
  push_cast
  have : 11 / δ = 10 / δ + 1 / δ := by ring
  linarith

/-- The real-variable estimate: with ℓ = log u, u = log L ≥ 2, L > 0, ℓ ≥ max 1 (80000/A) and
A/ℓ ≤ δ ≤ 1/4, b_{K+1} ≤ δ/8. -/
lemma bnd_le_of_large {L δ : ℝ} (hL : 0 < L) (hu : 2 ≤ Real.log L)
    (hℓ1 : 1 ≤ Real.log (Real.log L)) (hℓA : 80000 / Aconst ≤ Real.log (Real.log L))
    (hδlo : Aconst / Real.log (Real.log L) ≤ δ) (hδ : δ ≤ 1 / 4) :
    bnd (Real.log 3 / L) (nSteps δ + 1) ≤ δ / 8 := by
  set u : ℝ := Real.log L with hu_def
  set ℓ : ℝ := Real.log u with hℓ_def
  set a : ℝ := 1 - θ₀ with ha
  set c : ℝ := -Real.log a with hc
  have hA := Aconst_pos
  have hAc : Aconst = 22 * c := rfl
  have hc0 : 0 < c := by linarith
  have hℓ0 : 0 < ℓ := by linarith
  have hδ0 : 0 < δ := lt_of_lt_of_le (div_pos hA hℓ0) hδlo
  have hu0 : 0 < u := by linarith
  have hexpℓ : Real.exp ℓ = u := Real.exp_log hu0
  -- y = α^{K+1} ≥ exp(−ℓ/2)
  set n : ℕ := nSteps δ + 1 with hn
  have hn11 : (n : ℝ) ≤ 11 / δ := nSteps_succ_le hδ0 hδ
  have hinvδ : 1 / δ ≤ ℓ / Aconst := by
    rw [div_le_div_iff₀ hδ0 hA]
    rw [div_le_iff₀ hℓ0] at hδlo
    linarith
  have hy : Real.exp (-(ℓ / 2)) ≤ a ^ n := by
    rw [← Real.rpow_natCast]
    have h1 : a ^ (11 / δ) ≤ a ^ (n : ℝ) :=
      Real.rpow_le_rpow_of_exponent_ge alpha_pos alpha_lt_one.le hn11
    refine le_trans ?_ h1
    rw [Real.rpow_def_of_pos alpha_pos]
    apply Real.exp_le_exp.mpr
    have h2 : 11 / δ ≤ 11 * (ℓ / Aconst) := by
      have := mul_le_mul_of_nonneg_left hinvδ (by norm_num : (0 : ℝ) ≤ 11)
      calc 11 / δ = 11 * (1 / δ) := by ring
        _ ≤ _ := this
    have h3 : 11 * (ℓ / Aconst) * c = ℓ / 2 := by
      rw [hAc]; field_simp; ring
    have h4 : Real.log a = -c := by rw [hc]; ring
    rw [h4]
    nlinarith
  -- e^y ≤ exp(−exp(ℓ/2)/2)
  set e : ℝ := Real.log 3 / L with he
  have hl3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have he0 : 0 < e := div_pos hl3 hL
  have hloge : Real.log e ≤ -(u / 2) := by
    rw [he, Real.log_div hl3.ne' hL.ne']
    have h1 : Real.log (Real.log 3) ≤ Real.log 3 - 1 := Real.log_le_sub_one_of_pos hl3
    have h2 : Real.log 3 ≤ 3 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
    linarith
  have hyexp : e ^ (a ^ n) ≤ Real.exp (-(Real.exp (ℓ / 2) / 2)) := by
    rw [Real.rpow_def_of_pos he0]
    apply Real.exp_le_exp.mpr
    have hy0 : 0 ≤ a ^ n := pow_nonneg alpha_pos.le n
    have h1 : Real.log e * a ^ n ≤ -(u / 2) * a ^ n := mul_le_mul_of_nonneg_right hloge hy0
    have h2 : -(u / 2) * a ^ n ≤ -(u / 2) * Real.exp (-(ℓ / 2)) :=
      mul_le_mul_of_nonpos_left hy (by linarith)
    have h3 : u * Real.exp (-(ℓ / 2)) = Real.exp (ℓ / 2) := by
      rw [← hexpℓ, ← Real.exp_add]; ring_nf
    nlinarith
  -- exp(−exp(ℓ/2)/2) ≤ 16/ℓ²
  have hq := Real.quadratic_le_exp_of_nonneg (by linarith : (0 : ℝ) ≤ ℓ / 2)
  have hX : ℓ ^ 2 / 16 ≤ Real.exp (ℓ / 2) / 2 := by nlinarith
  have hexpX : Real.exp (-(Real.exp (ℓ / 2) / 2)) ≤ 16 / ℓ ^ 2 := by
    rw [Real.exp_neg]
    have h1 : Real.exp (ℓ / 2) / 2 + 1 ≤ Real.exp (Real.exp (ℓ / 2) / 2) := Real.add_one_le_exp _
    have hpos : 0 < ℓ ^ 2 / 16 := by positivity
    rw [inv_le_comm₀ (Real.exp_pos _) (by positivity)]
    calc (16 / ℓ ^ 2)⁻¹ = ℓ ^ 2 / 16 := by rw [inv_div]
      _ ≤ _ := by linarith
  -- 625 · 16/ℓ² ≤ A/(8ℓ) ≤ δ/8
  have hfin : 625 * (16 / ℓ ^ 2) ≤ Aconst / ℓ / 8 := by
    rw [div_le_iff₀ hA] at hℓA
    rw [show 625 * (16 / ℓ ^ 2) = 10000 / ℓ ^ 2 by ring,
      show Aconst / ℓ / 8 = Aconst * ℓ / (8 * ℓ ^ 2) by field_simp,
      div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  unfold bnd
  calc 625 * e ^ (a ^ n) ≤ 625 * (16 / ℓ ^ 2) := by linarith
    _ ≤ Aconst / ℓ / 8 := hfin
    _ ≤ δ / 8 := by linarith

lemma tendsto_logloglog : Tendsto (fun T : ℝ => Real.log (Real.log (Real.log T))) atTop atTop :=
  Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop)

/-! ### Main theorems -/

/-- For all large T and every δ with A / log log log T ≤ δ ≤ 1/4, ζ has a zero in the critical
strip with |Im ρ − T| ≤ δ (A = `Aconst`). -/
theorem eventually_zero_near_rate :
    ∀ᶠ T in atTop, ∀ δ : ℝ, Aconst / Real.log (Real.log (Real.log T)) ≤ δ → δ ≤ 1 / 4 →
      ∃ ρ : ℂ, riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im - T| ≤ δ := by
  obtain ⟨T₀, hT₀⟩ := exists_zero_near_of_bnd
  have h1 : ∀ᶠ T in atTop, T₀ ≤ T := eventually_ge_atTop T₀
  have h2 : ∀ᶠ T : ℝ in atTop, 1 < T := eventually_gt_atTop 1
  have h3 : ∀ᶠ T : ℝ in atTop, 2 ≤ Real.log (Real.log T) :=
    (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).eventually_ge_atTop 2
  have h4 : ∀ᶠ T : ℝ in atTop, max 1 (80000 / Aconst) ≤ Real.log (Real.log (Real.log T)) :=
    tendsto_logloglog.eventually_ge_atTop _
  filter_upwards [h1, h2, h3, h4] with T hT0 hT1 hT3 hT4 δ hδlo hδ
  have hℓ0 : 0 < Real.log (Real.log (Real.log T)) := by linarith [le_max_left 1 (80000 / Aconst)]
  have hδ0 : 0 < δ := lt_of_lt_of_le (div_pos Aconst_pos hℓ0) hδlo
  have hb := bnd_le_of_large (Real.log_pos hT1) hT3 ((le_max_left _ _).trans hT4)
    ((le_max_right _ _).trans hT4) hδlo hδ
  have := hT₀ T hT0 δ hδ0 hδ hb
  unfold NoZeroNear at this
  push Not at this
  obtain ⟨ρ, h0, hre0, hre1, him⟩ := this
  exact ⟨ρ, h0, hre0, hre1, him⟩

/-- **Littlewood (1924), with rate.** There is A > 0 such that for all large T, ζ has a zero ρ with
0 < Re ρ < 1 and T < Im ρ ≤ T + A / log log log T. -/
theorem riemannZeta_zero_in_window_rate :
    ∃ A : ℝ, 0 < A ∧ ∃ T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T → ∃ ρ : ℂ, riemannZeta ρ = 0 ∧ 0 < ρ.re ∧
      ρ.re < 1 ∧ T < ρ.im ∧ ρ.im ≤ T + A / Real.log (Real.log (Real.log T)) := by
  obtain ⟨T₁, hT₁⟩ := eventually_atTop.mp eventually_zero_near_rate
  have h2 : ∀ᶠ T : ℝ in atTop, 1 < T := eventually_gt_atTop 1
  have h3 : ∀ᶠ T : ℝ in atTop, 1 < Real.log T :=
    Real.tendsto_log_atTop.eventually_gt_atTop 1
  have h3' : ∀ᶠ T : ℝ in atTop, 1 < Real.log (Real.log T) :=
    (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).eventually_gt_atTop 1
  have h4 : ∀ᶠ T : ℝ in atTop, 4 * Aconst ≤ Real.log (Real.log (Real.log T)) :=
    tendsto_logloglog.eventually_ge_atTop _
  obtain ⟨T₂, hT₂⟩ := eventually_atTop.mp ((((eventually_ge_atTop T₁).and h2).and
    (h3.and h3')).and h4)
  refine ⟨3 * Aconst, by linarith [Aconst_pos], T₂, fun T hT => ?_⟩
  obtain ⟨⟨⟨hTT₁, hT1⟩, hlog1, hlog2⟩, hℓ⟩ := hT₂ T hT
  set ℓ : ℝ := Real.log (Real.log (Real.log T)) with hℓdef
  have hA := Aconst_pos
  have hℓ0 : 0 < ℓ := by linarith
  set δ : ℝ := Aconst / ℓ with hδ
  have hδ0 : 0 < δ := div_pos hA hℓ0
  have hδ4 : δ ≤ 1 / 4 := by
    rw [hδ, div_le_iff₀ hℓ0]; linarith
  set T' : ℝ := T + 2 * δ with hT'
  -- ℓ(T') ≥ ℓ(T), so A/ℓ(T') ≤ δ; the zero has T + δ ≤ Im ρ ≤ T + 3δ
  have hmono : ℓ ≤ Real.log (Real.log (Real.log T')) := by
    have a1 : Real.log T ≤ Real.log T' := Real.log_le_log (by linarith) (by linarith)
    have a2 : Real.log (Real.log T) ≤ Real.log (Real.log T') := Real.log_le_log (by linarith) a1
    exact Real.log_le_log (by linarith) a2
  have hδ' : Aconst / Real.log (Real.log (Real.log T')) ≤ δ :=
    div_le_div_of_nonneg_left hA.le hℓ0 hmono
  obtain ⟨ρ, h0, hre0, hre1, him⟩ := hT₁ T' (by linarith) δ hδ' hδ4
  have him' := abs_le.mp him
  refine ⟨ρ, h0, hre0, hre1, by linarith [him'.1], ?_⟩
  have : 3 * Aconst / ℓ = 3 * δ := by rw [hδ]; ring
  rw [this]
  linarith [him'.2]

/-- Consecutive-ordinate form: γ_{n+1} − γ_n ≤ A / log log log γ_n for all large γ_n. -/
theorem riemannZeta_zero_gap_rate :
    ∃ A : ℝ, 0 < A ∧ ∃ T₀ : ℝ, ∀ ρ : ℂ, riemannZeta ρ = 0 → 0 < ρ.re → ρ.re < 1 → T₀ ≤ ρ.im →
      ∃ ρ' : ℂ, riemannZeta ρ' = 0 ∧ 0 < ρ'.re ∧ ρ'.re < 1 ∧ ρ.im < ρ'.im ∧
        ρ'.im ≤ ρ.im + A / Real.log (Real.log (Real.log ρ.im)) := by
  obtain ⟨A, hA, T₀, hT₀⟩ := riemannZeta_zero_in_window_rate
  exact ⟨A, hA, T₀, fun ρ _ _ _ hρ => hT₀ ρ.im hρ⟩

end LeanClassics.ZeroGapsRate
