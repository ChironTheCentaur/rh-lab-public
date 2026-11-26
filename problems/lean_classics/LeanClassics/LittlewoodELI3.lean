import LeanClassics.LittlewoodELI2
import LeanClassics.PiLiRateLower

/-!
# Large values at rate `(log log log x)²` under `ELI2`, lower side

The mirror of `LittlewoodELI2`. With `lll = log log log`, under `ELI2` alone there is `c > 0` with
`ψ(x) − x < −c (lll x)² √x` for arbitrarily large `x` (`exists_psi_lt_rate_sq`), the same for `θ`
(`exists_theta_lt_rate_sq`), and `π(n) < Li(n) − c (lll n)² √n/log n` for infinitely many `n`
(`exists_primeCounting_lt_rate_sq_of_ELI2`). With `LittlewoodELI2` this is `Ω±(√x (lll x)²)`.

Proof. `false_of_rate_gen_lower` is `LittlewoodELI.false_of_rate_gen` with the upper bound
`Re A(v) ≤ B + D + 2` (`PiLiRateLower.exists_re_Zf_le`, `re_integral_le_rate`) and the weight phases shifted by
`π`, so that `TrigWeight.sum_le_of_forall_ge` applies to `−Re A`. The RH-false side is Landau's one-sided argument
(`PsiOmegaPM.riemannZeta_ne_zero` with `ε = +1`; `PiLiOmegaPM.primeCounting_sub_Li_omega_pm_of_not_RH`).
The θ transfer is `PiLiPsiRate.theta_ge_rate_transfer` for a general monotone coefficient. The constant is not sharp.
-/

open MeasureTheory Complex Set Filter Topology
open scoped Real

noncomputable section

namespace LeanClassics.LittlewoodELI3

open LeanClassics.PiLiTest LeanClassics.PiLiPrime LeanClassics.PiLiEF LeanClassics.PiLiFejer
  LeanClassics.PiLiIngham LeanClassics.PiLiSqrt LeanClassics.PiLiRate
open LeanClassics.PiLiOmegaPM (Li)
open Zeta23 Zeta23.XiPrime Zeta23.XiPrime.ZeroFree
open LeanClassics.LittlewoodELI LeanClassics.LittlewoodELI2
open LeanClassics.LittlewoodBigO (lll)

local notation "𝒵" => zetaZeroConfig.carrier

set_option maxHeartbeats 8000000 in
/-- **The core, lower side.** Under RH and the `ELI2` property at exponent `A`, `π(n) ≥ Li(n) −
κ(n) √n/log n` for all large `n` is impossible, for every monotone `κ ≥ 0` that grows slowly at the averaging
height: `M + 6 e^{1/2} κ(exp(exp(T^{A+4}))) < (log T − log 4π)²/(20π)` for all large `T`, for every `M`. -/
theorem false_of_rate_gen_lower (hRH : RiemannHypothesis) {A : ℕ} {CE : ℝ} (hCE : 0 < CE)
    (hfreq : ∃ᶠ T in atTop, ∀ G : Finset ℝ, (∀ g ∈ G, IsOrd T g) →
      ∀ ℓ : G → ℤ, ℓ ≠ 0 → (∃ k, |ℓ k| ≤ 2 ∧ ∀ i, i ≠ k → |ℓ i| ≤ 1) →
        CE * Real.exp (-(T ^ A)) ≤ |∑ i, (ℓ i : ℝ) * (i : ℝ)|)
    {κ : ℝ → ℝ} (hκ0 : ∀ x, 0 ≤ κ x) (hκm : Monotone κ)
    (hπ : ∀ᶠ n : ℕ in atTop, Li n - κ n * √(n : ℝ) / Real.log n ≤ (Nat.primeCounting n : ℝ))
    (hsmall : ∀ M : ℝ, ∀ᶠ T : ℝ in atTop,
      M + 6 * Real.exp (1 / 2) * κ (Real.exp (Real.exp (T ^ (A + 4)))) < (Real.log T - Real.log (4 * π)) ^ 2 / (20 * π)) :
    False := by
  obtain ⟨B, V₂, hB0, hV₂, hup0⟩ := PiLiRateLower.exists_re_Zf_le hRH hκ0 hκm hπ
  obtain ⟨C, hC0, hK⟩ := PiLiKernel.norm_Khat_mul_le
  obtain ⟨Cd, hCd, hG⟩ := LeanClassics.VonKoch.gammaBracket_bound
  obtain ⟨e, he_def⟩ : ∃ z : ℝ, z = Real.exp (1 / 2) := ⟨_, rfl⟩
  have he : 0 < e := by rw [he_def]; exact Real.exp_pos _
  have hL₁ : 0 < L₁ := by unfold L₁; positivity
  have hZ₂ : 0 ≤ Z₂ := tsum_nonneg fun _ => by positivity
  obtain ⟨x₁, hx₁def⟩ : ∃ z : ℝ, z = 2 * C * Z₂ + 32 * Cd * L₁ * e + 64 * Cd * L₁ * C := ⟨_, rfl⟩
  have hx₁0 : 0 ≤ x₁ := by rw [hx₁def]; positivity
  obtain ⟨Λ, hΛdef⟩ : ∃ z : ℝ, z = 12 * x₁ + e * π * (32 * Cd + 40) + |V₂| + 5 := ⟨_, rfl⟩
  have hΛ5 : 5 ≤ Λ := by
    rw [hΛdef]
    have h1 := abs_nonneg V₂
    have h2 : 0 ≤ e * π * (32 * Cd + 40) := by positivity
    linarith
  obtain ⟨A₀, C₁, T₀, hrecip⟩ := LeanClassics.ZeroRecip.sum_mult_div_im_eq
  set f : ℂ → ℝ := fun ρ => ((analyticOrderAt riemannZeta ρ).toNat : ℝ) / ρ.im with hfdef
  set W₁ := LeanClassics.RvM.W f 0 1
  -- the constants of the closing inequality
  set K₀ := 3 * B + 6 + (|A₀| + |C₁| + |W₁|) / 5
  have hfin := hsmall K₀
  obtain ⟨T, hTE, hT4, hTT₀, hTK, hTq⟩ := (hfreq.and_eventually ((eventually_ge_atTop (4 : ℝ)).and
    ((eventually_ge_atTop (2 * T₀)).and ((eventually_ge_atTop (Λ + Z₂ + 6 + 1 / CE + 1)).and hfin)))).exists
  have hT : 0 < T := by linarith
  have hT1 : 1 ≤ T := by linarith
  have hT2 : 2 ≤ T := by linarith
  set δ := 1 / (2 * T) with hδdef
  have hδ : 0 < δ := by positivity
  have hδ1 : δ ≤ 1 := by rw [hδdef, div_le_one (by positivity)]; linarith
  have hKδ := hK δ hδ hδ1
  have hCδ : C / δ = 2 * C * T := by rw [hδdef]; field_simp
  have hBδ : Bδ δ ≤ 2 * C * T * Z₂ := by have := PiLiKernel.Bδ_le hKδ hδ hδ1; rwa [hCδ] at this
  obtain ⟨F, hFdef⟩ : ∃ z : ℝ, z = 32 * Cd * L₁ * (e + 2 * C * T) := ⟨_, rfl⟩
  have hΦ : ∀ v : ℝ, ‖Φ δ v‖ ≤ F := fun v => by
    have h := PiLiKernel.integral_norm_fRL_le hC0 hCd hG hKδ hδ hδ1
    rw [hCδ] at h
    rw [hFdef, he_def]
    exact (norm_Φ_le v).trans h
  have hΦc : Continuous fun v : ℝ => Φ δ v :=
    continuous_const.mul (Zeta23.Taper.continuous_paperFT_ofReal (integrable_fRL hCd hG hδ hδ1))
  obtain ⟨Xs, hXsdef⟩ : ∃ z : ℝ, z = 2 * C * T * Z₂ + F := ⟨_, rfl⟩
  have hXle : Bδ δ + F ≤ Xs := by rw [hXsdef]; linarith
  have hXs0 : 0 ≤ Xs := by rw [hXsdef, hFdef]; positivity
  have hXx : Xs ≤ x₁ * T := by
    have h1 : 32 * Cd * L₁ * e ≤ 32 * Cd * L₁ * e * T := le_mul_of_one_le_right (by positivity) hT1
    rw [hXsdef, hFdef, hx₁def]; nlinarith
  -- the zeros with `|γ| < T` and their distinct `|γ|`
  obtain ⟨S, hS⟩ := exists_window_finset T
  set G : Finset ℝ := S.image fun ρ : 𝒵 => |(ρ : ℂ).im| with hGdef
  have hGord : ∀ g ∈ G, IsOrd T g := by
    intro g hg
    obtain ⟨ρ, hρ, rfl⟩ := Finset.mem_image.mp hg
    exact isOrd_abs ρ ((hS ρ).mp hρ)
  set μ := CE * Real.exp (-(T ^ A)) with hμdef
  have hμ : 0 < μ := by positivity
  have hsep : TrigWeight.Sep (fun i : G => (i : ℝ)) μ := hTE G hGord
  set n := Fintype.card G
  have hn : (n : ℝ) ≤ T ^ 2 * Z₂ := by
    have h1 : n ≤ S.card := by
      simp only [n, Fintype.card_coe]; exact Finset.card_image_le
    exact (Nat.cast_le.mpr h1).trans (card_le_sq S hS)
  -- the averaging window `[Y, 2Y]`
  set Y := Λ * T ^ 2 * 2 ^ (n + 4) * Real.exp (T ^ A) * (1 / CE + 1) with hYdef
  have hT2' : (4 : ℝ) ≤ T ^ 2 := by nlinarith
  have hΛT : Λ * T ^ 2 ≤ Y := by
    have h1 : (1 : ℝ) ≤ 2 ^ (n + 4) := one_le_pow₀ (by norm_num)
    have h2 : (1 : ℝ) ≤ Real.exp (T ^ A) := Real.one_le_exp (by positivity)
    have h3 : (1 : ℝ) ≤ 1 / CE + 1 := by linarith [show (0 : ℝ) ≤ 1 / CE by positivity]
    have h4 : (1 : ℝ) ≤ 2 ^ (n + 4) * Real.exp (T ^ A) * (1 / CE + 1) := by
      have := mul_le_mul h1 h2 zero_le_one (by positivity)
      have := mul_le_mul this h3 zero_le_one (by positivity)
      linarith
    have hΛT0 : 0 ≤ Λ * T ^ 2 := by positivity
    calc Λ * T ^ 2 = Λ * T ^ 2 * 1 := (mul_one _).symm
      _ ≤ Λ * T ^ 2 * (2 ^ (n + 4) * Real.exp (T ^ A) * (1 / CE + 1)) := mul_le_mul_of_nonneg_left h4 hΛT0
      _ = Y := by rw [hYdef]; ring
  have hY20 : 20 ≤ Y := by nlinarith
  have hYμ : 16 * 2 ^ n / μ ≤ Y := by
    rw [hμdef, div_le_iff₀ hμ]
    have e1 : Y * (CE * Real.exp (-(T ^ A))) =
        Λ * T ^ 2 * 16 * 2 ^ n * (1 + CE) := by
      rw [hYdef, pow_add]
      have : Real.exp (T ^ A) * Real.exp (-(T ^ A)) = 1 := by rw [← Real.exp_add]; simp
      have hc : (1 / CE + 1) * CE = 1 + CE := by field_simp
      linear_combination (Λ * T ^ 2 * 2 ^ n * 16 * (1 / CE + 1) * CE) * this + (Λ * T ^ 2 * 2 ^ n * 16) * hc
    rw [e1]
    have h1 : (1 : ℝ) ≤ Λ * T ^ 2 := by nlinarith
    have h2 : (0 : ℝ) ≤ 16 * 2 ^ n := by positivity
    nlinarith [mul_le_mul_of_nonneg_right h1 h2]
  have hlogY : Real.log Y ≤ T ^ (A + 3) :=
    log_window_le hT1 (by linarith) hZ₂ hCE hn hTK
  -- `4Y + 1 ≤ exp(T^{A+4})`
  have h4Y : 4 * Y + 1 ≤ Real.exp (T ^ (A + 4)) := by
    have h1 : Real.log (4 * Y + 1) ≤ Real.log 5 + Real.log Y := by
      rw [← Real.log_mul (by norm_num) (by linarith)]
      exact Real.log_le_log (by linarith) (by linarith)
    have h5 : Real.log 5 ≤ 4 := by
      have := Real.log_le_sub_one_of_pos (show (0:ℝ) < 5 by norm_num)
      have h' : Real.log 5 = 2 * Real.log (Real.sqrt 5) := by
        rw [← Real.log_rpow (by positivity), Real.rpow_two, Real.sq_sqrt (by norm_num)]
      have hs : Real.log (Real.sqrt 5) ≤ Real.sqrt 5 - 1 := Real.log_le_sub_one_of_pos (by positivity)
      have hs5 : Real.sqrt 5 < 3 := by
        rw [Real.sqrt_lt' (by norm_num)]; norm_num
      linarith
    have hTA3 : (2 : ℝ) ≤ T ^ (A + 3) := by
      calc (2 : ℝ) ≤ T := hT2
        _ = T ^ 1 := (pow_one T).symm
        _ ≤ T ^ (A + 3) := pow_le_pow_right₀ hT1 (by omega)
    have h2 : Real.log (4 * Y + 1) ≤ T ^ (A + 4) := by
      have e : T ^ (A + 4) = T * T ^ (A + 3) := by ring
      rw [e]; nlinarith
    rw [← Real.exp_log (by linarith : (0 : ℝ) < 4 * Y + 1)]
    exact Real.exp_le_exp.mpr h2
  obtain ⟨D, hDdef⟩ : ∃ z : ℝ, z = 2 * e * κ (Real.exp (Real.exp (T ^ (A + 4)))) := ⟨_, rfl⟩
  have hD0 : 0 ≤ D := by rw [hDdef]; have := hκ0 (Real.exp (Real.exp (T ^ (A + 4)))); positivity
  have hκD : ∀ v w : ℝ, v ≤ 2 * Y → V₂ ≤ w → w ≤ 2 * v →
      2 * Real.exp (1 / 2) * κ (Real.exp (w + 1)) ≤ D := by
    intro v w hv _ hw
    have h1 : κ (Real.exp (w + 1)) ≤ κ (Real.exp (Real.exp (T ^ (A + 4)))) :=
      hκm (Real.exp_le_exp.mpr (by linarith))
    rw [hDdef, ← he_def]
    exact mul_le_mul_of_nonneg_left h1 (by positivity)
  -- the pointwise lower bound on `[Y, 2Y]`
  have hΛmul := lambda_mul hx₁0 (by positivity : (0:ℝ) ≤ e * π * (32 * Cd + 40)) hT2' hΛdef
  set r : G → ℝ := fun i =>
    (∑ ρ ∈ S.filter (fun ρ : 𝒵 => |(ρ : ℂ).im| = i), (zeroMult (ρ : ℂ) : ℝ)) * ‖aa T δ i‖ with hrdef
  set φ₀ : G → ℝ := fun i => Complex.arg (aa T δ i)
  set φ : G → ℝ := fun i => φ₀ i + π
  have hr : ∀ i, 0 ≤ r i := fun i =>
    mul_nonneg (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _) (norm_nonneg _)
  have hpt : ∀ v ∈ Set.Icc Y (Y + Y), -(B + D + 2) ≤ ∑ i, r i * Real.cos ((i : ℝ) * v + φ i) := by
    intro v hv
    have hvY : Y ≤ v := hv.1
    have hv2Y : v ≤ 2 * Y := by linarith [hv.2]
    have hfar : 12 * x₁ * T ^ 2 + V₂ + 1 ≤ v := by
      have h2 : V₂ ≤ |V₂| * T ^ 2 :=
        (le_abs_self V₂).trans (le_mul_of_one_le_right (abs_nonneg _) (by linarith))
      linarith [hΛmul.2]
    obtain ⟨hY1, hY2, ht1, ht2⟩ := tail_arith hx₁0 hXs0 hT2 hV₂ hXx hfar
    have htails := tails_le hT2 hXs0 hY1 hY2 ht1 ht2
    have hvπ : π ≤ v := by linarith [Real.pi_le_four]
    have hbig : e * π * (32 * Cd + 40) * T ^ 2 ≤ v := by linarith [hΛmul.1]
    have hΓ : ‖∫ y, (W T y : ℂ) * Φ δ (v + y)‖ ≤ 1 := by
      have h := norm_integral_W_Φ_le hCd hG hδ hδ1 hT1 hvπ
      rw [← he_def] at h
      exact h.trans (gamma_le hCd hT2 he hbig)
    have hup' : ∀ w, V₂ ≤ w → w ≤ 2 * v → (Zf δ w).re ≤ (B + D) + (Φ δ w).re := by
      intro w hw1 hw2
      have h := hup0 δ w hδ hδ1 hw1
      have := hκD v w hv2Y hw1 hw2
      linarith
    have hav := PiLiRateLower.re_integral_le_rate hT hδ hδ1 (by linarith) hΦ hΦc hXle hup' (v₁ := v)
    have hΓre : (∫ y, (W T y : ℂ) * Φ δ (v + y)).re ≤ 1 := by
      have := Complex.abs_re_le_norm (∫ y, (W T y : ℂ) * Φ δ (v + y))
      have := le_abs_self (∫ y, (W T y : ℂ) * Φ δ (v + y)).re
      linarith
    -- the average is the finite sum, regrouped by `|γ|`
    have hsum : (∫ y, (W T y : ℂ) * Zf δ (v + y)).re = ∑ i, r i * Real.cos ((i : ℝ) * v + φ₀ i) := by
      rw [integral_W_Z hT hδ hδ1, tsum_eq_sum (s := S) (fun ρ hρ => by
        rw [tri_eq_zero hT (not_lt.mp ((hS ρ).not.mp hρ))]; simp), Complex.re_sum]
      have e1 : ∀ ρ ∈ S, ((zeroMult (ρ : ℂ) : ℂ) * (tri T (ρ : ℂ).im : ℂ) * zterm δ v (ρ : ℂ).im).re =
          (zeroMult (ρ : ℂ) : ℝ) * (fun g : ℝ => ‖aa T δ g‖ * Real.cos (g * v + Complex.arg (aa T δ g)))
            |(ρ : ℂ).im| := by
        intro ρ _
        rw [mul_assoc, show (zeroMult (ρ : ℂ) : ℂ) = ((zeroMult (ρ : ℂ) : ℝ) : ℂ) by push_cast; rfl,
          Complex.re_ofReal_mul, re_tri_zterm]
      rw [Finset.sum_congr rfl e1]
      refine (sum_fiber hGdef (fun g : ℝ => ‖aa T δ g‖ * Real.cos (g * v + Complex.arg (aa T δ g)))).trans ?_
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [r, φ₀]; ring
    have hneg : ∑ i, r i * Real.cos ((i : ℝ) * v + φ i) = -∑ i, r i * Real.cos ((i : ℝ) * v + φ₀ i) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [φ]
      rw [← add_assoc, Real.cos_add_pi]; ring
    rw [hneg, ← hsum]
    linarith
  -- the weight bound
  have hupper := TrigWeight.sum_le_of_forall_ge (φ := φ) hμ hsep hr (by linarith) hYμ hpt
  -- the main term
  have hlower : (1 / 5) * LeanClassics.RvM.W f 1 (T / 2) ≤ ∑ i, r i := by
    have e1 : ∑ i, r i = ∑ ρ ∈ S, (zeroMult (ρ : ℂ) : ℝ) * (fun g : ℝ => ‖aa T δ g‖) |(ρ : ℂ).im| := by
      exact (sum_fiber hGdef (fun g : ℝ => ‖aa T δ g‖)).symm
    rw [e1, W_eq_sum_filter f S hS, Finset.mul_sum]
    refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset (fun ρ : 𝒵 => 1 < (ρ : ℂ).im ∧ (ρ : ℂ).im ≤ T / 2) S)
      fun ρ _ _ => mul_nonneg (Nat.cast_nonneg _) (norm_nonneg _))
    refine Finset.sum_le_sum fun ρ hρ => ?_
    obtain ⟨-, h1, h2⟩ := Finset.mem_filter.mp hρ
    have hγ0 : 0 < (ρ : ℂ).im := by linarith
    simp only
    rw [abs_of_pos hγ0]
    have ha := norm_aa_ge hT h1.le h2
    have hm : (0 : ℝ) ≤ zeroMult (ρ : ℂ) := Nat.cast_nonneg _
    have hfρ : f ρ = (zeroMult (ρ : ℂ) : ℝ) / (ρ : ℂ).im := rfl
    rw [hfρ]
    calc 1 / 5 * ((zeroMult (ρ : ℂ) : ℝ) / (ρ : ℂ).im) = (zeroMult (ρ : ℂ) : ℝ) * (1 / (5 * (ρ : ℂ).im)) := by
          field_simp
      _ ≤ (zeroMult (ρ : ℂ) : ℝ) * ‖aa T δ (ρ : ℂ).im‖ := mul_le_mul_of_nonneg_left ha hm
  -- `W(1, T/2) ≥ log²(T/(4π))/(4π) + A₀ − |C₁| − W₁`
  have hW : Real.log (T / 2 / (2 * π)) ^ 2 / (4 * π) + A₀ - |C₁| - W₁ ≤ LeanClassics.RvM.W f 1 (T / 2) := by
    have hadd := LeanClassics.RvM.W_add f (zero_le_one) (show (1 : ℝ) ≤ T / 2 by linarith)
    have hr := hrecip (T / 2) (by linarith)
    rw [LeanClassics.ZeroRecip.finsum_eq_W] at hr
    have hlog : C₁ * Real.log (T / 2) / (T / 2) ≤ |C₁| := by
      have hT2p : 0 < T / 2 := by linarith
      have hl0 : 0 ≤ Real.log (T / 2) := Real.log_nonneg (by linarith)
      have hl : Real.log (T / 2) ≤ T / 2 := by
        have := Real.log_le_sub_one_of_pos hT2p; linarith
      have : Real.log (T / 2) / (T / 2) ≤ 1 := by rw [div_le_one hT2p]; exact hl
      calc C₁ * Real.log (T / 2) / (T / 2) = C₁ * (Real.log (T / 2) / (T / 2)) := by ring
        _ ≤ |C₁| * (Real.log (T / 2) / (T / 2)) :=
            mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
        _ ≤ |C₁| * 1 := mul_le_mul_of_nonneg_left this (abs_nonneg _)
        _ = |C₁| := mul_one _
    have hfeq : (fun ρ : ℂ => ((analyticOrderAt riemannZeta ρ).toNat : ℝ) / ρ.im) = f := rfl
    rw [hfeq] at hr
    have := (abs_le.mp hr).1
    linarith
  -- (log T − log 4π)² / (20π) ≤ K₀ + 3D contradicts the choice of `T`
  have hlogsplit : Real.log (T / 2 / (2 * π)) = Real.log T - Real.log (4 * π) := by
    rw [show T / 2 / (2 * π) = T / (4 * π) by ring, Real.log_div (by linarith) (by positivity)]
  rw [hlogsplit] at hW
  have hfinal : (Real.log T - Real.log (4 * π)) ^ 2 / (20 * π) ≤ K₀ + 3 * D := by
    have h1 : (1 / 5) * ((Real.log T - Real.log (4 * π)) ^ 2 / (4 * π) + A₀ - |C₁| - W₁) ≤
        3 * (B + D + 2) := by
      have := mul_le_mul_of_nonneg_left hW (by norm_num : (0:ℝ) ≤ 1 / 5)
      linarith
    have e2 : (Real.log T - Real.log (4 * π)) ^ 2 / (20 * π) =
        (1 / 5) * ((Real.log T - Real.log (4 * π)) ^ 2 / (4 * π)) := by field_simp; ring
    simp only [K₀]
    rw [e2]
    nlinarith [le_abs_self A₀, neg_abs_le A₀, le_abs_self W₁, neg_abs_le W₁, abs_nonneg C₁]
  have h3D : 3 * D = 6 * Real.exp (1 / 2) * κ (Real.exp (Real.exp (T ^ (A + 4)))) := by
    rw [hDdef, he_def]; ring
  linarith [hTq]


/-! ### `π − Li`, lower -/

/-- **Under RH and `ELI2`, `π(n) < Li(n) − c (lll n)² √n/log n` for infinitely many `n`**, some `c > 0`. -/
theorem exists_primeCounting_lt_rate_sq (hRH : RiemannHypothesis) (hE : ELI2) :
    ∃ c : ℝ, 0 < c ∧ ∃ᶠ n : ℕ in atTop,
      (Nat.primeCounting n : ℝ) < Li n - c * lll n ^ 2 * √(n : ℝ) / Real.log n := by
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
  refine false_of_rate_gen_lower hRH hCE hfreq (κ := κsq c 0) (κsq_nonneg hc.le le_rfl) (κsq_mono hc.le) ?_
    (small_κsq A hsm)
  filter_upwards [hcon, eventually_ge_atTop 100] with n h hn
  have hn' : (100 : ℝ) ≤ n := by exact_mod_cast hn
  rw [κsq_eq hn', add_zero]
  exact not_lt.mp h

/-! ### `θ` and `ψ`, lower -/

open LeanClassics.PiLiPsiSqrt (F integral_le_of_le primeCounting_sub_Li_eq f f_eq intervalIntegrable_f
  eventually_const_le_F) in
/-- **Transfer with a general monotone coefficient, lower** (`PiLiPsiRate.theta_ge_rate_transfer` with
`a κc + b` replaced by any monotone `κ ≥ 0`). -/
theorem theta_ge_rate_transfer_gen {κ : ℝ → ℝ} (hκ0 : ∀ x, 0 ≤ κ x) (hκm : Monotone κ)
    (hθ : ∀ᶠ t : ℝ in atTop, -(κ t * √t) ≤ Chebyshev.theta t - t) :
    ∀ᶠ n : ℕ in atTop, Li n - (5 * κ n + 1) * √(n : ℝ) / Real.log n ≤ (Nat.primeCounting n : ℝ) := by
  obtain ⟨t₁, ht₁⟩ := eventually_atTop.mp hθ
  set t₀ := max t₁ 21
  set c₁ := ∫ t in (2 : ℝ)..t₀, f t
  filter_upwards [eventually_const_le_F (-c₁ + 2 / Real.log 2),
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop t₀)] with n hc hn
  set K := κ n with hKdef
  have hK : 0 ≤ K := hκ0 n
  have h21 : (21 : ℝ) ≤ t₀ := le_max_right _ _
  have hn2 : (2 : ℝ) ≤ n := by linarith
  have hl : 0 < Real.log n := Real.log_pos (by linarith)
  have hl2 : 0 < 2 / Real.log 2 := div_pos two_pos (Real.log_pos one_lt_two)
  have e := primeCounting_sub_Li_eq hn2
  rw [Nat.floor_natCast] at e
  have hsplit : ∫ t in (2 : ℝ)..(n : ℝ), f t = c₁ + ∫ t in t₀..(n : ℝ), f t :=
    (intervalIntegral.integral_add_adjacent_intervals (intervalIntegrable_f le_rfl (by linarith))
      (intervalIntegrable_f (by linarith) hn)).symm
  have hI : ∫ t in t₀..(n : ℝ), -f t ≤ 4 * K * F n := by
    refine integral_le_of_le hK h21 hn ((intervalIntegrable_iff_integrableOn_Icc_of_le hn).mp
      (intervalIntegrable_f (by linarith) hn)).neg fun t ht => ?_
    have ht21 : 21 < t := lt_of_le_of_lt h21 ht.1
    have ht0 : 0 < t := by linarith
    rw [f_eq (by linarith), ← neg_div]
    have hl0 : 0 < Real.log t := Real.log_pos (by linarith)
    have hs : 0 < √t := Real.sqrt_pos.mpr ht0
    have hθt := ht₁ t ((le_max_left _ _).trans ht.1.le)
    have hκ : κ t ≤ K := hκm ht.2.le
    have hθt' : -(K * √t) ≤ Chebyshev.theta t - t :=
      le_trans (neg_le_neg (mul_le_mul_of_nonneg_right hκ hs.le)) hθt
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hsq : √t * √t = t := Real.mul_self_sqrt ht0.le
    have : -(Chebyshev.theta t - t) * (√t * Real.log t ^ 2) ≤ K * √t * (√t * Real.log t ^ 2) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have hk : K * √t * (√t * Real.log t ^ 2) = K * (t * Real.log t ^ 2) := by
      rw [show K * √t * (√t * Real.log t ^ 2) = K * (√t * √t) * Real.log t ^ 2 by ring, hsq]; ring
    linarith
  rw [intervalIntegral.integral_neg] at hI
  have hA : -(K * F n) ≤ (Chebyshev.theta n - n) / Real.log n := by
    have := ht₁ n ((le_max_left _ _).trans hn)
    unfold F; rw [mul_div_assoc', ← neg_div]; exact div_le_div_of_nonneg_right this hl.le
  have hF : (5 * K + 1) * √(n : ℝ) / Real.log n = 5 * K * F n + F n := by unfold F; ring
  have e2 : (Nat.primeCounting n : ℝ) - Li n = (Chebyshev.theta n - n) / Real.log n
      + (∫ t in (2 : ℝ)..(n : ℝ), f t) + 2 / Real.log 2 := e
  rw [hsplit] at e2
  rw [hF]
  linarith

/-- Under RH and `ELI2`: `θ(t) < t − c (lll t)² √t` for arbitrarily large `t`, some `c > 0`. -/
theorem exists_theta_lt_rate_sq_of_RH (hRH : RiemannHypothesis) (hE : ELI2) :
    ∃ c : ℝ, 0 < c ∧ ∃ᶠ t : ℝ in atTop, Chebyshev.theta t < t - c * lll t ^ 2 * √t := by
  obtain ⟨A, CE, hCE, hfreq⟩ := hE
  set c := 1 / (1200 * π * Real.exp (1 / 2) * ((A : ℝ) + 4) ^ 2) with hcdef
  have hc : 0 < c := by positivity
  refine ⟨c, hc, ?_⟩
  by_contra hcon
  rw [Filter.not_frequently] at hcon
  have hθ : ∀ᶠ t : ℝ in atTop, -(κsq c 0 t * √t) ≤ Chebyshev.theta t - t := by
    filter_upwards [hcon, eventually_ge_atTop (100 : ℝ)] with t h ht
    rw [κsq_eq ht, add_zero]
    linarith [not_lt.mp h]
  have hπ := theta_ge_rate_transfer_gen (κsq_nonneg hc.le le_rfl) (κsq_mono hc.le) hθ
  have hsm : 6 * Real.exp (1 / 2) * (5 * c) * ((A : ℝ) + 4) ^ 2 < 1 / (20 * π) := by
    have e : 6 * Real.exp (1 / 2) * (5 * c) * ((A : ℝ) + 4) ^ 2 = 1 / (40 * π) := by
      rw [hcdef]; field_simp; ring
    rw [e]; have := Real.pi_pos
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]; linarith
  refine false_of_rate_gen_lower hRH hCE hfreq (κ := κsq (5 * c) 1)
    (κsq_nonneg (by positivity) zero_le_one) (κsq_mono (by positivity)) ?_ (small_κsq A hsm)
  filter_upwards [hπ] with n h
  have e : κsq (5 * c) 1 n = 5 * κsq c 0 n + 1 := by unfold κsq; ring
  rw [e]; exact h

/-- **If RH fails**, `ψ(n) − n < −c n^θ` for infinitely many `n`, every `c`, for some `θ > 1/2`. -/
theorem psi_omega_minus_of_not_RH (h : ¬RiemannHypothesis) :
    ∃ θ : ℝ, 1 / 2 < θ ∧ ∀ c : ℝ, ∃ᶠ n : ℕ in atTop, Chebyshev.psi n - n < -(c * (n : ℝ) ^ θ) := by
  obtain ⟨ρ, hρ, hre⟩ := LeanClassics.PiLiOmegaPM.exists_zero_re_gt_half_of_not_RH h
  set θ := min ((1 / 2 + ρ.re) / 2) (3 / 4) with hθdef
  have hθ1 : 1 / 2 < θ := lt_min (by linarith) (by norm_num)
  have hθρ : θ < ρ.re := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hθ3 : θ < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  refine ⟨θ, hθ1, fun c => ?_⟩
  rw [Nat.frequently_atTop_iff_infinite]
  intro hfin
  obtain ⟨N₀, hN₀⟩ := hfin.bddAbove
  have hb : ∀ n, 0 ≤ LeanClassics.PsiOmegaPM.b θ c (N₀ + 1) 1 n := by
    intro n
    simp only [LeanClassics.PsiOmegaPM.b]
    split_ifs with hn
    · exact le_rfl
    · have : ¬ Chebyshev.psi n - n < -(c * (n : ℝ) ^ θ) := fun hlt => by
        have := hN₀ (show n ∈ {n : ℕ | Chebyshev.psi n - n < -(c * (n : ℝ) ^ θ)} from hlt); omega
      linarith [not_lt.mp this]
  have hρ1 : ρ ≠ 1 := by rintro rfl; exact riemannZeta_one_ne_zero hρ
  exact LeanClassics.PsiOmegaPM.riemannZeta_ne_zero θ c (N₀ + 1) 1 one_ne_zero
    (by linarith) hθ3 hb hθρ hρ1 hρ

/-! ### The unconditional statements under `ELI2`, lower -/

/-- **Under `ELI2`, `θ(t) < t − c (lll t)² √t` for arbitrarily large `t`**, some `c > 0`. -/
theorem exists_theta_lt_rate_sq (hE : ELI2) :
    ∃ c : ℝ, 0 < c ∧ ∃ᶠ t : ℝ in atTop, Chebyshev.theta t < t - c * lll t ^ 2 * √t := by
  by_cases hRH : RiemannHypothesis
  · exact exists_theta_lt_rate_sq_of_RH hRH hE
  · obtain ⟨θ, hθ, hfr⟩ := psi_omega_minus_of_not_RH hRH
    refine ⟨1, one_pos, ?_⟩
    have hN : ∃ᶠ n : ℕ in atTop, Chebyshev.theta n < (n : ℝ) - 1 * lll n ^ 2 * √(n : ℝ) := by
      refine ((hfr 1).and_eventually (tendsto_natCast_atTop_atTop.eventually (rate_sq_le_rpow hθ))).mono ?_
      rintro n ⟨h1, h2⟩
      have := Chebyshev.theta_le_psi n
      linarith
    exact tendsto_natCast_atTop_atTop.frequently hN

/-- **Under `ELI2`, `ψ(t) < t − c (lll t)² √t` for arbitrarily large `t`**, some `c > 0`. -/
theorem exists_psi_lt_rate_sq (hE : ELI2) :
    ∃ c : ℝ, 0 < c ∧ ∃ᶠ t : ℝ in atTop, Chebyshev.psi t < t - c * lll t ^ 2 * √t := by
  by_cases hRH : RiemannHypothesis
  · obtain ⟨c, hc, hfr⟩ := exists_theta_lt_rate_sq_of_RH hRH hE
    obtain ⟨C, hC⟩ := Chebyshev.psi_sub_theta_le_mul_sqrt
    refine ⟨c / 2, by positivity, ?_⟩
    -- `ψ − θ ≤ C √t ≤ (c/2) (lll t)² √t` once `(lll t)² ≥ 2C/c`
    have hl : Tendsto (fun t => lll t ^ 2) atTop atTop :=
      (tendsto_pow_atTop (by norm_num)).comp LittlewoodBigO.tendsto_lll
    refine (hfr.and_eventually ((hl.eventually_ge_atTop (2 * |C| / c)).and
      (eventually_ge_atTop (0 : ℝ)))).mono ?_
    rintro t ⟨h1, h2, ht⟩
    have h3 := hC t
    have hs := Real.sqrt_nonneg t
    have h4 : |C| ≤ c / 2 * lll t ^ 2 := by
      rw [div_le_iff₀ hc] at h2; linarith
    have h5 : C * √t ≤ c / 2 * lll t ^ 2 * √t := by
      nlinarith [le_abs_self C]
    nlinarith
  · obtain ⟨θ, hθ, hfr⟩ := psi_omega_minus_of_not_RH hRH
    refine ⟨1, one_pos, ?_⟩
    have hN : ∃ᶠ n : ℕ in atTop, Chebyshev.psi n < (n : ℝ) - 1 * lll n ^ 2 * √(n : ℝ) := by
      refine ((hfr 1).and_eventually (tendsto_natCast_atTop_atTop.eventually (rate_sq_le_rpow hθ))).mono ?_
      rintro n ⟨h1, h2⟩
      linarith
    exact tendsto_natCast_atTop_atTop.frequently hN

/-- **Under `ELI2`, `π(n) < Li(n) − c (lll n)² √n/log n` for infinitely many `n`**, some `c > 0`. -/
theorem exists_primeCounting_lt_rate_sq_of_ELI2 (hE : ELI2) :
    ∃ c : ℝ, 0 < c ∧ ∃ᶠ n : ℕ in atTop,
      (Nat.primeCounting n : ℝ) < Li n - c * lll n ^ 2 * √(n : ℝ) / Real.log n := by
  by_cases hRH : RiemannHypothesis
  · exact exists_primeCounting_lt_rate_sq hRH hE
  · obtain ⟨θ, hθ, hfr⟩ := LeanClassics.PiLiOmegaPM.primeCounting_sub_Li_omega_pm_of_not_RH hRH
    refine ⟨1, one_pos, ((hfr 1).2.and_eventually ((tendsto_natCast_atTop_atTop.eventually (rate_sq_le_rpow hθ)).and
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

/-! ### Both sides -/

/-- **`ELI2 ⇒ ψ(x) − x = Ω±(√x (lll x)²)`**: one `c > 0` for both sides. -/
theorem psi_sub_rate_sq_omega_pm (hE : ELI2) :
    ∃ c : ℝ, 0 < c ∧ (∃ᶠ t : ℝ in atTop, t + c * lll t ^ 2 * √t < Chebyshev.psi t) ∧
      (∃ᶠ t : ℝ in atTop, Chebyshev.psi t < t - c * lll t ^ 2 * √t) := by
  obtain ⟨c₁, hc₁, h₁⟩ := exists_psi_gt_rate_sq hE
  obtain ⟨c₂, hc₂, h₂⟩ := exists_psi_lt_rate_sq hE
  refine ⟨min c₁ c₂, lt_min hc₁ hc₂, (h₁.and_eventually (eventually_ge_atTop 0)).mono ?_,
    (h₂.and_eventually (eventually_ge_atTop 0)).mono ?_⟩
  · rintro t ⟨h, ht⟩
    have := mul_le_mul_of_nonneg_right (min_le_left c₁ c₂) (by positivity : 0 ≤ lll t ^ 2 * √t)
    nlinarith
  · rintro t ⟨h, ht⟩
    have := mul_le_mul_of_nonneg_right (min_le_right c₁ c₂) (by positivity : 0 ≤ lll t ^ 2 * √t)
    nlinarith

/-- **`ELI2 ⇒ θ(x) − x = Ω±(√x (lll x)²)`**. -/
theorem theta_sub_rate_sq_omega_pm (hE : ELI2) :
    ∃ c : ℝ, 0 < c ∧ (∃ᶠ t : ℝ in atTop, t + c * lll t ^ 2 * √t < Chebyshev.theta t) ∧
      (∃ᶠ t : ℝ in atTop, Chebyshev.theta t < t - c * lll t ^ 2 * √t) := by
  obtain ⟨c₁, hc₁, h₁⟩ := exists_theta_gt_rate_sq hE
  obtain ⟨c₂, hc₂, h₂⟩ := exists_theta_lt_rate_sq hE
  refine ⟨min c₁ c₂, lt_min hc₁ hc₂, (h₁.and_eventually (eventually_ge_atTop 0)).mono ?_,
    (h₂.and_eventually (eventually_ge_atTop 0)).mono ?_⟩
  · rintro t ⟨h, ht⟩
    have := mul_le_mul_of_nonneg_right (min_le_left c₁ c₂) (by positivity : 0 ≤ lll t ^ 2 * √t)
    nlinarith
  · rintro t ⟨h, ht⟩
    have := mul_le_mul_of_nonneg_right (min_le_right c₁ c₂) (by positivity : 0 ≤ lll t ^ 2 * √t)
    nlinarith

end LeanClassics.LittlewoodELI3
