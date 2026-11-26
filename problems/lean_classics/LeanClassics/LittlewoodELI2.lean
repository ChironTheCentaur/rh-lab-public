import LeanClassics.LittlewoodELI

/-!
# Large values at rate `(log log log x)²` under RH and `ELI2`

Rung R2f of the Littlewood ¬isBigO plan. With `lll = log log log`:

* `exists_primeCounting_gt_rate_sq`: under RH and `ELI2` there is `c > 0` with
  `π(n) > Li(n) + c (lll n)² √n / log n` for infinitely many `n`; `exists_primeCounting_gt_rate_sq_of_ELI2`: the
  same under `ELI2` alone.
* `exists_theta_gt_rate_sq`, `exists_psi_gt_rate_sq`: under `ELI2` alone there is `c > 0` with
  `θ(x) − x > c (lll x)² √x` (and the same for `ψ`) for arbitrarily large `x`.
* The RH-false case: `psi_omega_plus_of_not_RH` (Landau's one-sided argument from `PsiOmegaPM` at a zero right of
  the line: `ψ(n) − n > c n^θ` i.o., every `c`, some `θ > 1/2`) and `PiLiOmegaPM.primeCounting_sub_Li_omega_pm_of_not_RH`.

The constant `c` depends on the exponent `A` of `ELI2`: `c = 1/(240 π e^{1/2} (A + 4)²)` for `π − Li`. It is not
sharp (Montgomery–Monach announce `1/(2π)` from a stronger hypothesis; MV pp. 483–484). Only the upper side.

Proof: `LittlewoodELI.false_of_rate_gen` with `κ(x) = a (lll max(x, 100))² + b`. At the averaging height
`exp(exp(T^{A+4}))` that is `a ((A + 4) log T)² + b`, beaten by `(log T)²/(20π)` once `6 e^{1/2} a (A+4)² < 1/(20π)`.
For `θ`, `theta_le_rate_transfer_gen` is `PiLiPsiRate.theta_le_rate_transfer` for a general monotone coefficient.
-/

open MeasureTheory Set Filter Topology
open scoped Real

noncomputable section

namespace LeanClassics.LittlewoodELI2

open LeanClassics.PiLiOmegaPM (Li)
open LeanClassics.PiLiPsiSqrt (F integral_le_of_le primeCounting_sub_Li_eq f f_eq intervalIntegrable_f
  eventually_const_le_F)
open LeanClassics.LittlewoodBigO (lll)
open LeanClassics.LittlewoodELI

/-! ### The rate `(lll)²` -/

lemma one_le_loglog {x : ℝ} (hx : 100 ≤ x) : 1 ≤ Real.log (Real.log x) := by
  have h1 : Real.exp 1 ≤ Real.log 100 := LeanClassics.PiLiRate.exp_one_le_log_hundred
  have h2 : Real.log 100 ≤ Real.log x := Real.log_le_log (by norm_num) hx
  rw [Real.le_log_iff_exp_le (by linarith [Real.exp_pos 1])]
  linarith

lemma lll_nonneg {x : ℝ} (hx : 100 ≤ x) : 0 ≤ lll x := Real.log_nonneg (one_le_loglog hx)

lemma lll_mono {x y : ℝ} (hx : 100 ≤ x) (h : x ≤ y) : lll x ≤ lll y := by
  have hx0 : 0 < x := by linarith
  have l1 : 0 < Real.log x := Real.log_pos (by linarith)
  have l2 : 0 < Real.log (Real.log x) := by linarith [one_le_loglog hx]
  unfold lll
  exact Real.log_le_log l2 (Real.log_le_log l1 (Real.log_le_log hx0 h))

/-- `κ(x) = a (lll max(x, 100))² + b`. -/
def κsq (a b x : ℝ) : ℝ := a * lll (max x 100) ^ 2 + b

lemma κsq_nonneg {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (x : ℝ) : 0 ≤ κsq a b x := by
  unfold κsq; positivity

lemma κsq_mono {a b : ℝ} (ha : 0 ≤ a) : Monotone (κsq a b) := by
  intro x y h
  unfold κsq
  have h0 := lll_nonneg (le_max_right x 100)
  have h1 := lll_mono (le_max_right x 100) (max_le_max h le_rfl)
  have : lll (max x 100) ^ 2 ≤ lll (max y 100) ^ 2 := pow_le_pow_left₀ h0 h1 2
  nlinarith

lemma κsq_eq {a b x : ℝ} (hx : 100 ≤ x) : κsq a b x = a * lll x ^ 2 + b := by
  unfold κsq; rw [max_eq_left hx]

lemma eventually_quad_sq (c α M : ℝ) (hα : α < 1 / (20 * π)) :
    ∀ᶠ u : ℝ in atTop, α * u ^ 2 + M < (u - c) ^ 2 / (20 * π) := by
  have hπ := Real.pi_pos
  set β := 1 / (20 * π) - α with hβ
  have hβ0 : 0 < β := by linarith
  set N := (|c| / (10 * π) + |c ^ 2 / (20 * π) - M| + 1) / β
  filter_upwards [eventually_ge_atTop (max 1 N)] with u hu
  have hu1 : 1 ≤ u := le_trans (le_max_left _ _) hu
  have huN : N ≤ u := le_trans (le_max_right _ _) hu
  have key : (u - c) ^ 2 / (20 * π) - α * u ^ 2 - M =
      β * u ^ 2 - c / (10 * π) * u + (c ^ 2 / (20 * π) - M) := by
    rw [hβ]; field_simp; ring
  have h1 : |c| / (10 * π) + |c ^ 2 / (20 * π) - M| + 1 ≤ β * u := by
    have := mul_le_mul_of_nonneg_left huN hβ0.le
    simp only [N] at this
    rwa [mul_div_cancel₀ _ hβ0.ne'] at this
  have h2 : (|c| / (10 * π) + |c ^ 2 / (20 * π) - M| + 1) * u ≤ β * u ^ 2 := by
    have := mul_le_mul_of_nonneg_right h1 (by linarith : (0 : ℝ) ≤ u)
    nlinarith
  have h3 : c / (10 * π) * u ≤ |c| / (10 * π) * u :=
    mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (le_abs_self c) (by positivity)) (by linarith)
  have h4 : -(c ^ 2 / (20 * π) - M) ≤ |c ^ 2 / (20 * π) - M| * u := by
    have := neg_le_abs (c ^ 2 / (20 * π) - M)
    nlinarith [abs_nonneg (c ^ 2 / (20 * π) - M)]
  nlinarith

/-- The growth condition of `false_of_rate_gen` for `κsq a b`, once `6 e^{1/2} a (A + 4)² < 1/(20π)`. -/
lemma small_κsq {a b : ℝ} (A : ℕ) (hsm : 6 * Real.exp (1 / 2) * a * ((A : ℝ) + 4) ^ 2 < 1 / (20 * π)) (M : ℝ) :
    ∀ᶠ T : ℝ in atTop, M + 6 * Real.exp (1 / 2) * κsq a b (Real.exp (Real.exp (T ^ (A + 4)))) <
      (Real.log T - Real.log (4 * π)) ^ 2 / (20 * π) := by
  have hq := (Real.tendsto_log_atTop).eventually (eventually_quad_sq (Real.log (4 * π))
    (6 * Real.exp (1 / 2) * a * ((A : ℝ) + 4) ^ 2) (M + 6 * Real.exp (1 / 2) * b) hsm)
  filter_upwards [hq, eventually_ge_atTop (100 : ℝ)] with T hT h100
  have hT0 : 0 < T := by linarith
  have hT1 : 1 ≤ T := by linarith
  have hu : (100 : ℝ) ≤ Real.exp (Real.exp (T ^ (A + 4))) := by
    have h2 : (100 : ℝ) ≤ T ^ (A + 4) := by
      calc (100 : ℝ) ≤ T := h100
        _ = T ^ 1 := (pow_one T).symm
        _ ≤ T ^ (A + 4) := pow_le_pow_right₀ hT1 (by omega)
    have h3 := Real.add_one_le_exp (T ^ (A + 4))
    have h4 := Real.add_one_le_exp (Real.exp (T ^ (A + 4)))
    linarith
  rw [κsq_eq hu]
  have hl : lll (Real.exp (Real.exp (T ^ (A + 4)))) = ((A : ℝ) + 4) * Real.log T := by
    unfold lll; rw [Real.log_exp, Real.log_exp, Real.log_pow]; push_cast; ring
  rw [hl]
  nlinarith [hT]

/-! ### `π − Li` -/

/-- **Under RH and `ELI2`, `π(n) > Li(n) + c (lll n)² √n/log n` for infinitely many `n`**, some `c > 0`. -/
theorem exists_primeCounting_gt_rate_sq (hRH : RiemannHypothesis) (hE : ELI2) :
    ∃ c : ℝ, 0 < c ∧ ∃ᶠ n : ℕ in atTop,
      Li n + c * lll n ^ 2 * √(n : ℝ) / Real.log n < (Nat.primeCounting n : ℝ) := by
  obtain ⟨A, CE, hCE, hfreq⟩ := hE
  set c := 1 / (240 * π * Real.exp (1 / 2) * ((A : ℝ) + 4) ^ 2) with hcdef
  have hc : 0 < c := by positivity
  refine ⟨c, hc, ?_⟩
  by_contra hcon
  rw [Filter.not_frequently] at hcon
  have hsm : 6 * Real.exp (1 / 2) * c * ((A : ℝ) + 4) ^ 2 < 1 / (20 * π) := by
    have e : 6 * Real.exp (1 / 2) * c * ((A : ℝ) + 4) ^ 2 = 1 / (40 * π) := by
      rw [hcdef]; field_simp; ring
    rw [e]; have := Real.pi_pos
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]; linarith
  refine false_of_rate_gen hRH hCE hfreq (κ := κsq c 0) (κsq_nonneg hc.le le_rfl) (κsq_mono hc.le) ?_
    (small_κsq A hsm)
  filter_upwards [hcon, eventually_ge_atTop 100] with n h hn
  have hn' : (100 : ℝ) ≤ n := by exact_mod_cast hn
  rw [κsq_eq hn', add_zero]
  exact not_lt.mp h

/-! ### `θ` and `ψ` -/

/-- **Transfer with a general monotone coefficient** (`PiLiPsiRate.theta_le_rate_transfer` with `a κc + b`
replaced by any monotone `κ ≥ 0`). -/
theorem theta_le_rate_transfer_gen {κ : ℝ → ℝ} (hκ0 : ∀ x, 0 ≤ κ x) (hκm : Monotone κ)
    (hθ : ∀ᶠ t : ℝ in atTop, Chebyshev.theta t - t ≤ κ t * √t) :
    ∀ᶠ n : ℕ in atTop, (Nat.primeCounting n : ℝ) ≤ Li n + (5 * κ n + 1) * √(n : ℝ) / Real.log n := by
  obtain ⟨t₁, ht₁⟩ := eventually_atTop.mp hθ
  set t₀ := max t₁ 21
  set c₁ := ∫ t in (2 : ℝ)..t₀, f t
  filter_upwards [eventually_const_le_F (c₁ + 2 / Real.log 2),
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop t₀)] with n hc hn
  set K := κ n with hKdef
  have hK : 0 ≤ K := hκ0 n
  have h21 : (21 : ℝ) ≤ t₀ := le_max_right _ _
  have hn2 : (2 : ℝ) ≤ n := by linarith
  have hl : 0 < Real.log n := Real.log_pos (by linarith)
  have e := primeCounting_sub_Li_eq hn2
  rw [Nat.floor_natCast] at e
  have hsplit : ∫ t in (2 : ℝ)..(n : ℝ), f t = c₁ + ∫ t in t₀..(n : ℝ), f t :=
    (intervalIntegral.integral_add_adjacent_intervals (intervalIntegrable_f le_rfl (by linarith))
      (intervalIntegrable_f (by linarith) hn)).symm
  have hI : ∫ t in t₀..(n : ℝ), f t ≤ 4 * K * F n := by
    refine integral_le_of_le hK h21 hn ((intervalIntegrable_iff_integrableOn_Icc_of_le hn).mp
      (intervalIntegrable_f (by linarith) hn)) fun t ht => ?_
    have ht21 : 21 < t := lt_of_le_of_lt h21 ht.1
    have ht0 : 0 < t := by linarith
    rw [f_eq (by linarith)]
    have hl0 : 0 < Real.log t := Real.log_pos (by linarith)
    have hs : 0 < √t := Real.sqrt_pos.mpr ht0
    have hθt := ht₁ t ((le_max_left _ _).trans ht.1.le)
    have hκ : κ t ≤ K := hκm ht.2.le
    have hθt' : Chebyshev.theta t - t ≤ K * √t :=
      hθt.trans (mul_le_mul_of_nonneg_right hκ hs.le)
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hsq : √t * √t = t := Real.mul_self_sqrt ht0.le
    have : (Chebyshev.theta t - t) * (√t * Real.log t ^ 2) ≤ K * √t * (√t * Real.log t ^ 2) :=
      mul_le_mul_of_nonneg_right hθt' (by positivity)
    have hk : K * √t * (√t * Real.log t ^ 2) = K * (t * Real.log t ^ 2) := by
      rw [show K * √t * (√t * Real.log t ^ 2) = K * (√t * √t) * Real.log t ^ 2 by ring, hsq]; ring
    linarith
  have hA : (Chebyshev.theta n - n) / Real.log n ≤ K * F n := by
    have := ht₁ n ((le_max_left _ _).trans hn)
    unfold F; rw [mul_div_assoc']; exact div_le_div_of_nonneg_right this hl.le
  have hF : (5 * K + 1) * √(n : ℝ) / Real.log n = 5 * K * F n + F n := by unfold F; ring
  have e2 : (Nat.primeCounting n : ℝ) - Li n = (Chebyshev.theta n - n) / Real.log n
      + (∫ t in (2 : ℝ)..(n : ℝ), f t) + 2 / Real.log 2 := e
  rw [hsplit] at e2
  rw [hF]
  linarith

/-- Under RH and `ELI2`: `θ(t) > t + c (lll t)² √t` for arbitrarily large `t`, some `c > 0`. -/
theorem exists_theta_gt_rate_sq_of_RH (hRH : RiemannHypothesis) (hE : ELI2) :
    ∃ c : ℝ, 0 < c ∧ ∃ᶠ t : ℝ in atTop, t + c * lll t ^ 2 * √t < Chebyshev.theta t := by
  obtain ⟨A, CE, hCE, hfreq⟩ := hE
  set c := 1 / (1200 * π * Real.exp (1 / 2) * ((A : ℝ) + 4) ^ 2) with hcdef
  have hc : 0 < c := by positivity
  refine ⟨c, hc, ?_⟩
  by_contra hcon
  rw [Filter.not_frequently] at hcon
  have hθ : ∀ᶠ t : ℝ in atTop, Chebyshev.theta t - t ≤ κsq c 0 t * √t := by
    filter_upwards [hcon, eventually_ge_atTop (100 : ℝ)] with t h ht
    rw [κsq_eq ht, add_zero]
    linarith [not_lt.mp h]
  have hπ := theta_le_rate_transfer_gen (κsq_nonneg hc.le le_rfl) (κsq_mono hc.le) hθ
  have hsm : 6 * Real.exp (1 / 2) * (5 * c) * ((A : ℝ) + 4) ^ 2 < 1 / (20 * π) := by
    have e : 6 * Real.exp (1 / 2) * (5 * c) * ((A : ℝ) + 4) ^ 2 = 1 / (40 * π) := by
      rw [hcdef]; field_simp; ring
    rw [e]; have := Real.pi_pos
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]; linarith
  refine false_of_rate_gen hRH hCE hfreq (κ := κsq (5 * c) 1) (κsq_nonneg (by positivity) zero_le_one)
    (κsq_mono (by positivity)) ?_ (small_κsq A hsm)
  filter_upwards [hπ] with n h
  have e : κsq (5 * c) 1 n = 5 * κsq c 0 n + 1 := by unfold κsq; ring
  rw [e]; exact h

/-! ### The RH-false case -/

/-- `(lll t)² √t ≤ t^θ` for all large `t`, every `θ > 1/2`. -/
lemma rate_sq_le_rpow {θ : ℝ} (hθ : 1 / 2 < θ) : ∀ᶠ t : ℝ in atTop, lll t ^ 2 * √t ≤ t ^ θ := by
  set ε := (θ - 1 / 2) / 4 with hεdef
  have hε : 0 < ε := by rw [hεdef]; linarith
  obtain ⟨C, hC0, hC⟩ := (LittlewoodBigO.lll_isBigO_rpow hε).exists_pos
  have hgrow : Tendsto (fun t : ℝ => t ^ (2 * ε)) atTop atTop := tendsto_rpow_atTop (by positivity)
  filter_upwards [hC.bound, hgrow.eventually_ge_atTop (C ^ 2), eventually_gt_atTop (0 : ℝ)] with t h1 h2 ht
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos ht ε)] at h1
  have hsq : lll t ^ 2 ≤ C ^ 2 * (t ^ ε) ^ 2 := by
    rw [← mul_pow, ← sq_abs (lll t)]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
  have e1 : (t ^ ε) ^ 2 = t ^ (2 * ε) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul ht.le]; ring_nf
  have h3 : lll t ^ 2 ≤ t ^ (2 * ε) * t ^ (2 * ε) := by
    rw [e1] at hsq; nlinarith [Real.rpow_pos_of_pos ht (2 * ε)]
  have e2 : t ^ (2 * ε) * t ^ (2 * ε) * √t = t ^ θ := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add ht, ← Real.rpow_add ht]; congr 1; rw [hεdef]; ring
  rw [← e2]
  exact mul_le_mul_of_nonneg_right h3 (Real.sqrt_nonneg _)

/-- **If RH fails**, `ψ(n) − n > c n^θ` for infinitely many `n`, every `c`, for some `θ > 1/2`
(Landau's one-sided argument, `PsiOmegaPM.riemannZeta_ne_zero`, at a zero right of the critical line). -/
theorem psi_omega_plus_of_not_RH (h : ¬RiemannHypothesis) :
    ∃ θ : ℝ, 1 / 2 < θ ∧ ∀ c : ℝ, ∃ᶠ n : ℕ in atTop, c * (n : ℝ) ^ θ < Chebyshev.psi n - n := by
  obtain ⟨ρ, hρ, hre⟩ := LeanClassics.PiLiOmegaPM.exists_zero_re_gt_half_of_not_RH h
  set θ := min ((1 / 2 + ρ.re) / 2) (3 / 4) with hθdef
  have hθ1 : 1 / 2 < θ := lt_min (by linarith) (by norm_num)
  have hθρ : θ < ρ.re := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hθ3 : θ < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  refine ⟨θ, hθ1, fun c => ?_⟩
  rw [Nat.frequently_atTop_iff_infinite]
  intro hfin
  obtain ⟨N₀, hN₀⟩ := hfin.bddAbove
  have hb : ∀ n, 0 ≤ LeanClassics.PsiOmegaPM.b θ c (N₀ + 1) (-1) n := by
    intro n
    simp only [LeanClassics.PsiOmegaPM.b]
    split_ifs with hn
    · exact le_rfl
    · have : ¬ c * (n : ℝ) ^ θ < Chebyshev.psi n - n := fun hlt => by
        have := hN₀ (show n ∈ {n : ℕ | c * (n : ℝ) ^ θ < Chebyshev.psi n - n} from hlt); omega
      linarith [not_lt.mp this]
  have hρ1 : ρ ≠ 1 := by rintro rfl; exact riemannZeta_one_ne_zero hρ
  exact LeanClassics.PsiOmegaPM.riemannZeta_ne_zero θ c (N₀ + 1) (-1) (by norm_num)
    (by linarith) hθ3 hb hθρ hρ1 hρ

/-! ### The unconditional statements under `ELI2` -/

/-- **Under `ELI2`, `ψ(t) > t + c (lll t)² √t` for arbitrarily large `t`**, some `c > 0`. -/
theorem exists_psi_gt_rate_sq (hE : ELI2) :
    ∃ c : ℝ, 0 < c ∧ ∃ᶠ t : ℝ in atTop, t + c * lll t ^ 2 * √t < Chebyshev.psi t := by
  by_cases hRH : RiemannHypothesis
  · obtain ⟨c, hc, hfr⟩ := exists_theta_gt_rate_sq_of_RH hRH hE
    exact ⟨c, hc, hfr.mono fun t ht => ht.trans_le (Chebyshev.theta_le_psi t)⟩
  · obtain ⟨θ, hθ, hfr⟩ := psi_omega_plus_of_not_RH hRH
    refine ⟨1, one_pos, ?_⟩
    have hN : ∃ᶠ n : ℕ in atTop, (n : ℝ) + 1 * lll n ^ 2 * √(n : ℝ) < Chebyshev.psi n := by
      refine ((hfr 1).and_eventually (tendsto_natCast_atTop_atTop.eventually (rate_sq_le_rpow hθ))).mono ?_
      rintro n ⟨h1, h2⟩
      linarith
    exact tendsto_natCast_atTop_atTop.frequently hN

/-- **Under `ELI2`, `θ(t) > t + c (lll t)² √t` for arbitrarily large `t`**, some `c > 0`. -/
theorem exists_theta_gt_rate_sq (hE : ELI2) :
    ∃ c : ℝ, 0 < c ∧ ∃ᶠ t : ℝ in atTop, t + c * lll t ^ 2 * √t < Chebyshev.theta t := by
  by_cases hRH : RiemannHypothesis
  · exact exists_theta_gt_rate_sq_of_RH hRH hE
  · obtain ⟨θ, hθ, hfr⟩ := psi_omega_plus_of_not_RH hRH
    obtain ⟨C, hC⟩ := Chebyshev.psi_sub_theta_le_mul_sqrt
    refine ⟨1, one_pos, ?_⟩
    -- `C √n ≤ |C| n^θ` and `(lll n)² √n ≤ n^θ`, against `ψ(n) − n > (|C| + 1) n^θ`
    have hsq : ∀ᶠ t : ℝ in atTop, C * √t ≤ |C| * t ^ θ := by
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
      have h1 : √t ≤ t ^ θ := by
        rw [Real.sqrt_eq_rpow]; exact Real.rpow_le_rpow_of_exponent_le ht hθ.le
      nlinarith [le_abs_self C, abs_nonneg C, Real.sqrt_nonneg t]
    have hN : ∃ᶠ n : ℕ in atTop, (n : ℝ) + 1 * lll n ^ 2 * √(n : ℝ) < Chebyshev.theta n := by
      refine ((hfr (|C| + 1)).and_eventually ((tendsto_natCast_atTop_atTop.eventually (rate_sq_le_rpow hθ)).and
        (tendsto_natCast_atTop_atTop.eventually hsq))).mono ?_
      rintro n ⟨h1, h2, h3⟩
      have h4 := hC n
      nlinarith
    exact tendsto_natCast_atTop_atTop.frequently hN

/-- **Under `ELI2`, `π(n) > Li(n) + c (lll n)² √n/log n` for infinitely many `n`**, some `c > 0`. -/
theorem exists_primeCounting_gt_rate_sq_of_ELI2 (hE : ELI2) :
    ∃ c : ℝ, 0 < c ∧ ∃ᶠ n : ℕ in atTop,
      Li n + c * lll n ^ 2 * √(n : ℝ) / Real.log n < (Nat.primeCounting n : ℝ) := by
  by_cases hRH : RiemannHypothesis
  · exact exists_primeCounting_gt_rate_sq hRH hE
  · obtain ⟨θ, hθ, hfr⟩ := LeanClassics.PiLiOmegaPM.primeCounting_sub_Li_omega_pm_of_not_RH hRH
    refine ⟨1, one_pos, ((hfr 1).1.and_eventually ((tendsto_natCast_atTop_atTop.eventually (rate_sq_le_rpow hθ)).and
      (eventually_ge_atTop 3))).mono ?_⟩
    rintro n ⟨h1, h2, hn⟩
    have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
    have hl : 1 ≤ Real.log n := by
      rw [Real.le_log_iff_exp_le (by linarith)]
      linarith [Real.exp_one_lt_d9]
    have h0 : 0 ≤ lll n ^ 2 * √(n : ℝ) := by positivity
    have h5 : 1 * lll n ^ 2 * √(n : ℝ) / Real.log n ≤ lll n ^ 2 * √(n : ℝ) := by
      rw [one_mul, div_le_iff₀ (by linarith)]; nlinarith
    linarith

/-- Lamzouri's `ELI` form. -/
theorem exists_psi_gt_rate_sq_of_ELI (hE : ELI) :
    ∃ c : ℝ, 0 < c ∧ ∃ᶠ t : ℝ in atTop, t + c * lll t ^ 2 * √t < Chebyshev.psi t :=
  exists_psi_gt_rate_sq (eli2_of_eli hE)

end LeanClassics.LittlewoodELI2
