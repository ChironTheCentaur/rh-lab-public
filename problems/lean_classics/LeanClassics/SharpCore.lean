import LeanClassics.SharpWeight
import LeanClassics.SharpPrime
import LeanClassics.SharpPair

/-!
# The Littlewood–ELI₂ core with the sharp bookkeeping

`LittlewoodELI.false_of_rate_gen` with the losses L1–L4 and L6 of littlewood-sharp-2026-10-28/PLAN.md removed:
the weight bound `Σ r ≤ 2(1 + η)L` (`SharpWeight`), the prime side `e^{δ/2} v/(v − 1)` (`SharpPrime`), the main
term `2(1 − 4η) Σ_{1/η<γ≤ηT} m/γ` (`SharpPair`), and the averaging window `log(4Y + 1) ≤ c T^{max(A,2)}` in place
of `T^{A+4}`.

`false_of_rate_sharp`: under RH and the `ELI2` spacing at exponent `A`, `π(n) ≤ Li(n) + κ(n) √n/log n` for all
large `n` is impossible when, for some `η ∈ (0, 1/4]` and every `M` and `c > 0`,
`M + 2(1 + η)³ κ(exp(exp(c T^{max(A,2)}))) < 2(1 − 4η) (log(ηT) − log 2π)²/(4π)` for all large `T`.
-/

open MeasureTheory Complex Set Filter Topology
open scoped Real

noncomputable section

namespace LeanClassics.SharpCore

open LeanClassics.PiLiTest LeanClassics.PiLiPrime LeanClassics.PiLiEF LeanClassics.PiLiFejer
  LeanClassics.PiLiIngham LeanClassics.PiLiSqrt LeanClassics.PiLiRate LeanClassics.LittlewoodELI
open LeanClassics.PiLiOmegaPM (Li)
open Zeta23 Zeta23.XiPrime Zeta23.XiPrime.ZeroFree

local notation "𝒵" => zetaZeroConfig.carrier

lemma exp_le_one_add_two_mul {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1 / 2) : Real.exp x ≤ 1 + 2 * x := by
  refine (Real.exp_bound_div_one_sub_of_interval h0 (by linarith)).trans ?_
  rw [div_le_iff₀ (by linarith)]; nlinarith

/-- The window sum `Σ_{a<γ≤b}` as a sum over the window finset (`b < T`, `0 ≤ a`). -/
lemma W_eq_sum_filter_gen (g : ℂ → ℝ) {T a b : ℝ} (ha : 0 ≤ a) (hb : b < T) (S : Finset 𝒵)
    (hS : ∀ ρ : 𝒵, ρ ∈ S ↔ |(ρ : ℂ).im| < T) :
    LeanClassics.RvM.W g a b =
      ∑ ρ ∈ S.filter (fun ρ : 𝒵 => a < (ρ : ℂ).im ∧ (ρ : ℂ).im ≤ b), g ρ := by
  set S' := S.filter (fun ρ : 𝒵 => a < (ρ : ℂ).im ∧ (ρ : ℂ).im ≤ b)
  have hset : (Zeta23.zerosIn_finite a b).toFinset = S'.map (Function.Embedding.subtype _) := by
    ext z
    simp only [Set.Finite.mem_toFinset, Zeta23.zerosIn, Set.mem_ofPred_eq, Finset.mem_map,
      Function.Embedding.coe_subtype, S', Finset.mem_filter]
    constructor
    · rintro ⟨hz, h1, h2⟩
      refine ⟨⟨z, hz⟩, ⟨(hS _).mpr ?_, h1, h2⟩, rfl⟩
      rw [abs_lt]; constructor <;> simp <;> linarith
    · rintro ⟨ρ, ⟨-, h1, h2⟩, rfl⟩
      exact ⟨ρ.2, h1, h2⟩
  rw [LeanClassics.RvM.W, hset, Finset.sum_map]
  rfl

/-- `log(4Y + 1) ≤ c T^{max(A,2)}` for the averaging window. -/
lemma log_window_le_sharp {T Λ Z CE η : ℝ} {A n : ℕ} (hT : 1 ≤ T) (hΛ : 1 ≤ Λ) (hZ : 0 ≤ Z) (hCE : 0 < CE)
    (hη : 0 < η) (hn : (n : ℝ) ≤ T ^ 2 * Z) :
    Real.log (4 * (Λ * T ^ 2 * 2 ^ (n + 4) * Real.exp (T ^ A) * (1 / CE + 1) * (1 / η + 1)) + 1) ≤
      (Λ + Z + 1 / CE + 1 / η + 12) * T ^ (max A 2) := by
  set Y := Λ * T ^ 2 * 2 ^ (n + 4) * Real.exp (T ^ A) * (1 / CE + 1) * (1 / η + 1) with hY
  have hT0 : 0 < T := by linarith
  have hT2 : 1 ≤ T ^ 2 := one_le_pow₀ hT
  have hTA : 1 ≤ T ^ A := one_le_pow₀ hT
  have hΛT : 0 < Λ * T ^ 2 := by positivity
  have hY0 : 0 < Y := by positivity
  have hlogY : Real.log Y ≤ Λ * T ^ 2 + (T ^ 2 * Z + 4) + T ^ A + (1 / CE + 1) + (1 / η + 1) := by
    rw [hY, Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_mul hΛT.ne' (by positivity), Real.log_pow,
      Real.log_exp]
    have l1 : Real.log (Λ * T ^ 2) ≤ Λ * T ^ 2 := by
      have := Real.log_le_sub_one_of_pos hΛT; linarith
    have l2 : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num); linarith
    have l3 : Real.log (1 / CE + 1) ≤ 1 / CE + 1 := by
      have := Real.log_le_sub_one_of_pos (show (0:ℝ) < 1 / CE + 1 by positivity); linarith
    have l4 : Real.log (1 / η + 1) ≤ 1 / η + 1 := by
      have := Real.log_le_sub_one_of_pos (show (0:ℝ) < 1 / η + 1 by positivity); linarith
    have l20 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    have hn4 : ((n + 4 : ℕ) : ℝ) * Real.log 2 ≤ T ^ 2 * Z + 4 := by push_cast; nlinarith
    linarith
  have h5 : Real.log (4 * Y + 1) ≤ Real.log 5 + Real.log Y := by
    rw [← Real.log_mul (by norm_num) hY0.ne']
    have hY1 : 1 ≤ Y := by
      have h1 : (1 : ℝ) ≤ 2 ^ (n + 4) := one_le_pow₀ (by norm_num)
      have h2 : (1 : ℝ) ≤ Real.exp (T ^ A) := Real.one_le_exp (by positivity)
      have h3 : (1 : ℝ) ≤ 1 / CE + 1 := by linarith [show (0 : ℝ) ≤ 1 / CE by positivity]
      have h4 : (1 : ℝ) ≤ 1 / η + 1 := by linarith [show (0 : ℝ) ≤ 1 / η by positivity]
      have h0 : (1 : ℝ) ≤ Λ * T ^ 2 := by nlinarith
      rw [hY]
      calc (1 : ℝ) = 1 * 1 * 1 * 1 * 1 := by ring
        _ ≤ Λ * T ^ 2 * 2 ^ (n + 4) * Real.exp (T ^ A) * (1 / CE + 1) * (1 / η + 1) := by gcongr
    exact Real.log_le_log (by linarith) (by linarith)
  have h5' : Real.log 5 ≤ 4 := by
    have := Real.log_le_sub_one_of_pos (show (0:ℝ) < 5 by norm_num); linarith
  have hA2 : T ^ 2 ≤ T ^ (max A 2) := pow_le_pow_right₀ hT (le_max_right _ _)
  have hAA : T ^ A ≤ T ^ (max A 2) := pow_le_pow_right₀ hT (le_max_left _ _)
  have h1 : (1 : ℝ) ≤ T ^ (max A 2) := one_le_pow₀ hT
  have hc : 0 ≤ 1 / CE := by positivity
  have hc' : 0 ≤ 1 / η := by positivity
  have e : (Λ + Z + 1 / CE + 1 / η + 12) * T ^ (max A 2) = Λ * T ^ (max A 2) + Z * T ^ (max A 2) +
      1 / CE * T ^ (max A 2) + 1 / η * T ^ (max A 2) + 12 * T ^ (max A 2) := by ring
  rw [e]
  nlinarith [mul_le_mul_of_nonneg_left hA2 (by linarith : (0:ℝ) ≤ Λ), mul_le_mul_of_nonneg_left hA2 hZ,
    mul_le_mul_of_nonneg_left h1 hc, mul_le_mul_of_nonneg_left h1 hc']

set_option maxHeartbeats 8000000 in
/-- **The sharp core.** Under RH and the `ELI2` spacing at exponent `A`, `π(n) ≤ Li(n) + κ(n) √n/log n` for all
large `n` is impossible for every monotone `κ ≥ 0` with, for some `η ∈ (0, 1/4]`, every `M` and every `c > 0`:
`M + 2(1 + η)³ κ(exp(exp(c T^{max(A,2)}))) < 2(1 − 4η) (log(ηT) − log 2π)²/(4π)` for all large `T`. -/
theorem false_of_rate_sharp (hRH : RiemannHypothesis) {A : ℕ} {CE : ℝ} (hCE : 0 < CE)
    (hfreq : ∃ᶠ T in atTop, ∀ G : Finset ℝ, (∀ g ∈ G, IsOrd T g) →
      ∀ ℓ : G → ℤ, ℓ ≠ 0 → (∃ k, |ℓ k| ≤ 2 ∧ ∀ i, i ≠ k → |ℓ i| ≤ 1) →
        CE * Real.exp (-(T ^ A)) ≤ |∑ i, (ℓ i : ℝ) * (i : ℝ)|)
    {κ : ℝ → ℝ} (hκ0 : ∀ x, 0 ≤ κ x) (hκm : Monotone κ)
    (hπ : ∀ᶠ n : ℕ in atTop, (Nat.primeCounting n : ℝ) ≤ Li n + κ n * √(n : ℝ) / Real.log n)
    {η : ℝ} (hη : 0 < η) (hη4 : η ≤ 1 / 4)
    (hsmall : ∀ M c : ℝ, 0 < c → ∀ᶠ T : ℝ in atTop,
      M + 2 * (1 + η) ^ 3 * κ (Real.exp (Real.exp (c * T ^ (max A 2)))) <
        2 * (1 - 4 * η) * (Real.log (η * T) - Real.log (2 * π)) ^ 2 / (4 * π)) :
    False := by
  have hη1 : η ≤ 1 := by linarith
  obtain ⟨B₀, V₂, hB0, hV₂, hlow⟩ := SharpPrime.exists_re_Zf_ge_sharp hRH hκ0 hκm hπ
  -- small `w` go into the constant
  set W₀ := 1 + 1 / η with hW₀
  have hW₀1 : 1 < W₀ := by rw [hW₀]; have : 0 < 1 / η := by positivity
                           linarith
  set B := B₀ + 2 * Real.exp (1 / 2) * κ (Real.exp (W₀ + 1)) with hBdef
  have hB0' : 0 ≤ B := by have := hκ0 (Real.exp (W₀ + 1)); positivity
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
  set W₁ := LeanClassics.RvM.W f 0 (1 / η)
  set K₀ := 2 * (1 + η) * (B + 2) + 2 * (|A₀| + |C₁| + |W₁|)
  set cw := Λ + Z₂ + 1 / CE + 1 / η + 12 with hcw
  have hcw0 : 0 < cw := by
    have : 0 < 1 / CE := by positivity
    have : 0 < 1 / η := by positivity
    rw [hcw]; linarith
  have hfin := hsmall K₀ cw hcw0
  obtain ⟨T, hTE, hT4, hTm, hTη, hTq⟩ := (hfreq.and_eventually ((eventually_ge_atTop (4 : ℝ)).and
    ((eventually_ge_atTop (max (T₀ / η) (1 / η ^ 2))).and ((eventually_ge_atTop (1 / η)).and hfin)))).exists
  have hT : 0 < T := by linarith
  have hT1 : 1 ≤ T := by linarith
  have hT2 : 2 ≤ T := by linarith
  have hηT : 0 < η * T := by positivity
  have hηT₀ : T₀ ≤ η * T := by
    have h1 : T₀ / η ≤ T := (le_max_left _ _).trans hTm
    rwa [div_le_iff₀ hη, mul_comm] at h1
  have hηT1 : 1 / η ≤ η * T := by
    have h1 : 1 / η ^ 2 ≤ T := (le_max_right _ _).trans hTm
    rw [div_le_iff₀ (by positivity)] at h1
    rw [div_le_iff₀ hη]; nlinarith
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
  set Y := Λ * T ^ 2 * 2 ^ (n + 4) * Real.exp (T ^ A) * (1 / CE + 1) * (1 / η + 1) with hYdef
  have hT2' : (4 : ℝ) ≤ T ^ 2 := by nlinarith
  have hΛT : Λ * T ^ 2 ≤ Y := by
    have h1 : (1 : ℝ) ≤ 2 ^ (n + 4) := one_le_pow₀ (by norm_num)
    have h2 : (1 : ℝ) ≤ Real.exp (T ^ A) := Real.one_le_exp (by positivity)
    have h3 : (1 : ℝ) ≤ 1 / CE + 1 := by linarith [show (0 : ℝ) ≤ 1 / CE by positivity]
    have h3' : (1 : ℝ) ≤ 1 / η + 1 := by linarith [show (0 : ℝ) ≤ 1 / η by positivity]
    have hΛT0 : 0 ≤ Λ * T ^ 2 := by positivity
    calc Λ * T ^ 2 = Λ * T ^ 2 * 1 * 1 * 1 * 1 := by ring
      _ ≤ Y := by rw [hYdef]; gcongr
  have hY20 : 20 ≤ Y := by nlinarith
  have hYμ : 16 * 2 ^ Fintype.card G / (η * μ) ≤ Y := by
    rw [div_le_iff₀ (by positivity)]
    have e1 : Y * (η * μ) = Λ * T ^ 2 * 16 * 2 ^ n * (1 + CE) * (1 + η) := by
      rw [hYdef, hμdef, pow_add]
      have : Real.exp (T ^ A) * Real.exp (-(T ^ A)) = 1 := by rw [← Real.exp_add]; simp
      have hc : (1 / CE + 1) * CE = 1 + CE := by field_simp
      have hc' : (1 / η + 1) * η = 1 + η := by field_simp
      calc Λ * T ^ 2 * (2 ^ n * 2 ^ 4) * Real.exp (T ^ A) * (1 / CE + 1) * (1 / η + 1) *
            (η * (CE * Real.exp (-(T ^ A))))
          = Λ * T ^ 2 * (2 ^ n * 2 ^ 4) * (Real.exp (T ^ A) * Real.exp (-(T ^ A))) *
            ((1 / CE + 1) * CE) * ((1 / η + 1) * η) := by ring
        _ = _ := by rw [this, hc, hc']; ring
    rw [e1]
    have h1 : (1 : ℝ) ≤ Λ * T ^ 2 := by nlinarith
    have h2 : (0 : ℝ) ≤ 16 * 2 ^ n := by positivity
    have h3 : (1 : ℝ) ≤ (1 + CE) * (1 + η) := by nlinarith
    calc 16 * 2 ^ Fintype.card G = 1 * (16 * 2 ^ n) * 1 := by ring
      _ ≤ Λ * T ^ 2 * (16 * 2 ^ n) * ((1 + CE) * (1 + η)) := by gcongr
      _ = _ := by ring
  -- `4Y + 1 ≤ exp(c T^{max(A,2)})`
  have h4Y : 4 * Y + 1 ≤ Real.exp (cw * T ^ (max A 2)) := by
    have h := log_window_le_sharp (A := A) (Λ := Λ) hT1 (by linarith) hZ₂ hCE hη hn
    rw [← Real.exp_log (by positivity : (0 : ℝ) < 4 * Y + 1)]
    exact Real.exp_le_exp.mpr h
  obtain ⟨D, hDdef⟩ : ∃ z : ℝ, z = (1 + η) ^ 2 * κ (Real.exp (Real.exp (cw * T ^ (max A 2)))) := ⟨_, rfl⟩
  have hD0 : 0 ≤ D := by rw [hDdef]; have := hκ0 (Real.exp (Real.exp (cw * T ^ (max A 2)))); positivity
  -- `e^{δ/2} ≤ 1 + η`
  have hexpδ : Real.exp (δ / 2) ≤ 1 + η := by
    have hδη : δ / 2 ≤ η / 2 := by
      have : δ ≤ η := by
        rw [hδdef, div_le_iff₀ (by positivity)]
        have := hTη; rw [div_le_iff₀ hη] at this; nlinarith
      linarith
    exact (exp_le_one_add_two_mul (by positivity) (by linarith)).trans (by linarith)
  have hκD : ∀ v w : ℝ, v ≤ 2 * Y → V₂ ≤ w → w ≤ 2 * v →
      Real.exp (δ / 2) * (w / (w - 1)) * κ (Real.exp (w + 1)) ≤ 2 * Real.exp (1 / 2) * κ (Real.exp (W₀ + 1)) + D := by
    intro v w hv hw1 hw
    have hw2 : 2 ≤ w := hV₂.trans hw1
    have hw0 : 0 < w - 1 := by linarith
    have hκw := hκ0 (Real.exp (w + 1))
    have hq0 : 0 ≤ w / (w - 1) := by positivity
    rcases le_or_gt w W₀ with hwW | hwW
    · have h1 : Real.exp (δ / 2) ≤ Real.exp (1 / 2) := Real.exp_le_exp.mpr (by linarith)
      have h2 : w / (w - 1) ≤ 2 := by rw [div_le_iff₀ hw0]; linarith
      have h3 : κ (Real.exp (w + 1)) ≤ κ (Real.exp (W₀ + 1)) := hκm (Real.exp_le_exp.mpr (by linarith))
      have h4 : Real.exp (δ / 2) * (w / (w - 1)) ≤ 2 * Real.exp (1 / 2) := by
        nlinarith [Real.exp_pos (δ / 2), Real.exp_pos (1 / 2)]
      have := mul_le_mul h4 h3 hκw (by positivity)
      linarith
    · have h2 : w / (w - 1) ≤ 1 + η := by
        rw [div_le_iff₀ hw0]
        have : 1 + 1 / η < w := hwW
        have hw' : 1 < η * (w - 1) := by
          have := (div_lt_iff₀ hη).mp (show 1 / η < w - 1 by linarith); linarith
        nlinarith
      have h3 : κ (Real.exp (w + 1)) ≤ κ (Real.exp (Real.exp (cw * T ^ (max A 2)))) :=
        hκm (Real.exp_le_exp.mpr (by linarith))
      have h4 : Real.exp (δ / 2) * (w / (w - 1)) ≤ (1 + η) ^ 2 := by
        rw [sq]; exact mul_le_mul hexpδ h2 hq0 (by linarith)
      have := mul_le_mul h4 h3 hκw (by positivity)
      have h5 : 0 ≤ 2 * Real.exp (1 / 2) * κ (Real.exp (W₀ + 1)) := by
        have := hκ0 (Real.exp (W₀ + 1)); positivity
      rw [hDdef]; linarith
  -- the pointwise lower bound on `[Y, 2Y]`
  have hΛmul := lambda_mul hx₁0 (by positivity : (0:ℝ) ≤ e * π * (32 * Cd + 40)) hT2' hΛdef
  set r : G → ℝ := fun i =>
    (∑ ρ ∈ S.filter (fun ρ : 𝒵 => |(ρ : ℂ).im| = i), (zeroMult (ρ : ℂ) : ℝ)) * ‖aa T δ i‖ with hrdef
  set φ : G → ℝ := fun i => Complex.arg (aa T δ i)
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
    have hlow' : ∀ w, V₂ ≤ w → w ≤ 2 * v → -(B + D) + (Φ δ w).re ≤ (Zf δ w).re := by
      intro w hw1 hw2
      have h := hlow δ w hδ hδ1 hw1
      have := hκD v w hv2Y hw1 hw2
      rw [hBdef]; linarith
    have hav := re_integral_ge_rate hT hδ hδ1 (by linarith) hΦ hΦc hXle hlow' (v₁ := v)
    have hΓre : -1 ≤ (∫ y, (W T y : ℂ) * Φ δ (v + y)).re := by
      have := Complex.abs_re_le_norm (∫ y, (W T y : ℂ) * Φ δ (v + y))
      have := neg_abs_le (∫ y, (W T y : ℂ) * Φ δ (v + y)).re
      linarith
    have hsum : (∫ y, (W T y : ℂ) * Zf δ (v + y)).re = ∑ i, r i * Real.cos ((i : ℝ) * v + φ i) := by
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
      simp only [r, φ]; ring
    rw [← hsum]
    linarith
  -- the weight bound, sharp
  have hupper := SharpWeight.sum_le_two_mul_of_forall_ge (φ := φ) hμ hsep hr (by linarith) hη hη1 hYμ hpt
  -- the main term, both signs
  have hlower : 2 * (1 - 4 * η) * LeanClassics.RvM.W f (1 / η) (η * T) ≤ ∑ i, r i := by
    have e1 : ∑ i, r i = ∑ ρ ∈ S, (zeroMult (ρ : ℂ) : ℝ) * (fun g : ℝ => ‖aa T δ g‖) |(ρ : ℂ).im| := by
      exact (sum_fiber hGdef (fun g : ℝ => ‖aa T δ g‖)).symm
    have hηTT : η * T < T := by nlinarith
    rw [e1, W_eq_sum_filter_gen f (by positivity) hηTT S hS]
    have h2 := SharpPair.sum_ge_two_mul (b := η * T) (by positivity : (0 : ℝ) ≤ 1 / η) S hS
      (fun g : ℝ => ‖aa T δ g‖) (fun _ => norm_nonneg _)
    have hin : (1 - 4 * η) * ∑ ρ ∈ S.filter (fun ρ : 𝒵 => 1 / η < (ρ : ℂ).im ∧ (ρ : ℂ).im ≤ η * T), f ρ ≤
        ∑ ρ ∈ S.filter (fun ρ : 𝒵 => 1 / η < (ρ : ℂ).im ∧ (ρ : ℂ).im ≤ η * T),
          (zeroMult (ρ : ℂ) : ℝ) * ‖aa T δ (ρ : ℂ).im‖ := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun ρ hρ => ?_
      obtain ⟨-, h1, h2⟩ := Finset.mem_filter.mp hρ
      have ha := SharpPair.norm_aa_ge_sharp hη hη1 h1.le h2 (T := T)
      have hm : (0 : ℝ) ≤ zeroMult (ρ : ℂ) := Nat.cast_nonneg _
      have hfρ : f ρ = (zeroMult (ρ : ℂ) : ℝ) / (ρ : ℂ).im := rfl
      rw [hfρ]
      calc (1 - 4 * η) * ((zeroMult (ρ : ℂ) : ℝ) / (ρ : ℂ).im) =
            (zeroMult (ρ : ℂ) : ℝ) * ((1 - 4 * η) / (ρ : ℂ).im) := by ring
        _ ≤ (zeroMult (ρ : ℂ) : ℝ) * ‖aa T δ (ρ : ℂ).im‖ := mul_le_mul_of_nonneg_left ha hm
    linarith
  -- `W(1/η, ηT) ≥ log²(ηT/2π)/(4π) + A₀ − |C₁| − W₁`
  have hW : Real.log (η * T / (2 * π)) ^ 2 / (4 * π) + A₀ - |C₁| - W₁ ≤
      LeanClassics.RvM.W f (1 / η) (η * T) := by
    have hadd := LeanClassics.RvM.W_add f (show (0 : ℝ) ≤ 1 / η by positivity) hηT1
    have hr := hrecip (η * T) hηT₀
    rw [LeanClassics.ZeroRecip.finsum_eq_W] at hr
    have hlog : C₁ * Real.log (η * T) / (η * T) ≤ |C₁| := by
      have hl0 : 0 ≤ Real.log (η * T) := Real.log_nonneg (by
        have : 1 ≤ 1 / η := by rw [le_div_iff₀ hη]; linarith
        linarith)
      have hl : Real.log (η * T) ≤ η * T := by
        have := Real.log_le_sub_one_of_pos hηT; linarith
      have : Real.log (η * T) / (η * T) ≤ 1 := by rw [div_le_one hηT]; exact hl
      calc C₁ * Real.log (η * T) / (η * T) = C₁ * (Real.log (η * T) / (η * T)) := by ring
        _ ≤ |C₁| * (Real.log (η * T) / (η * T)) :=
            mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
        _ ≤ |C₁| * 1 := mul_le_mul_of_nonneg_left this (abs_nonneg _)
        _ = |C₁| := mul_one _
    have hfeq : (fun ρ : ℂ => ((analyticOrderAt riemannZeta ρ).toNat : ℝ) / ρ.im) = f := rfl
    rw [hfeq] at hr
    have := (abs_le.mp hr).1
    linarith
  have hlogsplit : Real.log (η * T / (2 * π)) = Real.log (η * T) - Real.log (2 * π) := by
    rw [Real.log_div hηT.ne' (by positivity)]
  rw [hlogsplit] at hW
  -- `2(1 − 4η) log²/(4π) ≤ K₀ + 2(1 + η) D` contradicts the choice of `T`
  have h14 : 0 ≤ 1 - 4 * η := by linarith
  have hfinal : 2 * (1 - 4 * η) * (Real.log (η * T) - Real.log (2 * π)) ^ 2 / (4 * π) ≤
      K₀ + 2 * (1 + η) * D := by
    have h1 := mul_le_mul_of_nonneg_left hW (by positivity : (0:ℝ) ≤ 2 * (1 - 4 * η))
    have h2 : 2 * (1 - 4 * η) * (|A₀| + |C₁| + |W₁|) ≤ 2 * (|A₀| + |C₁| + |W₁|) := by
      have : 0 ≤ |A₀| + |C₁| + |W₁| := by positivity
      nlinarith
    have e2 : 2 * (1 - 4 * η) * (Real.log (η * T) - Real.log (2 * π)) ^ 2 / (4 * π) =
        2 * (1 - 4 * η) * ((Real.log (η * T) - Real.log (2 * π)) ^ 2 / (4 * π)) := by ring
    simp only [K₀]
    rw [e2]
    nlinarith [le_abs_self A₀, neg_abs_le A₀, le_abs_self W₁, neg_abs_le W₁, abs_nonneg C₁,
      mul_le_mul_of_nonneg_left (le_abs_self A₀) h14, mul_le_mul_of_nonneg_left (neg_abs_le A₀) h14,
      mul_le_mul_of_nonneg_left (le_abs_self W₁) h14, mul_le_mul_of_nonneg_left (neg_abs_le W₁) h14,
      mul_le_mul_of_nonneg_left (abs_nonneg C₁) h14]
  have h3D : 2 * (1 + η) * D = 2 * (1 + η) ^ 3 * κ (Real.exp (Real.exp (cw * T ^ (max A 2)))) := by
    rw [hDdef]; ring
  linarith [hTq]

end LeanClassics.SharpCore
