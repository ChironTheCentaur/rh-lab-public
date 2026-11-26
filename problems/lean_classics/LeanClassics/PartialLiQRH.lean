import LeanClassics.PartialLiCountNumeric

/-!
# Partial Li at T = 3·10¹² with a zero-free half-plane Re s > 7/8

`liCoeff_pos_of_RH_3e12_qrh`: if every nontrivial zero with |Im ρ| ≤ 3·10¹² is on the critical line
(Platt–Trudgian 2021) and no zero has Re ρ > 7/8, then λ_n > 0 for every 1 ≤ n ≤ 9.12·10²⁶.

The 7/8 hypothesis enters only through the per-zero loss: with |2β − 1| ≤ κ the radius bound
`abs_log_norm_w_le` improves from 1/(2γ²) to κ/(2γ²) (`abs_log_norm_w_le_kappa`), so the loss of a zero above T
is φ(κN/(2γ²)) instead of φ(N/(2γ²)). With κ = 3/4 and N = 912·10²⁴ we have κN = 684·10²⁴ ≤ 685·10²⁴, so the
loss integral and its numeric bound are rung L5's (`integral_le_BL5_count`) by monotonicity of φ; only the
positivity side is re-evaluated, at Y = N/3.14159. The paper optimum for κ = 3/4 is 9.27583·10²⁶
(problems/partial_li/pli_sharp.out).
-/

open Real MeasureTheory intervalIntegral Set Filter Topology

noncomputable section

namespace LeanClassics.PartialLi

open LeanClassics.Li LeanClassics.ZeroSum
open Zeta23 Zeta23.XiPrime Zeta23.XiPrime.ZeroFree

/-! ### The radius with a zero-free strip: |log ‖w‖| ≤ κ/(2γ²) when |2β − 1| ≤ κ -/

theorem normSq_w_le_kappa {ρ : ℂ} (him : ρ.im ≠ 0) {κ : ℝ} (hk0 : 0 ≤ κ) (hk : 1 - 2 * ρ.re ≤ κ) :
    Complex.normSq (1 - 1 / ρ) ≤ 1 + κ / ρ.im ^ 2 := by
  have h0 : ρ ≠ 0 := fun h => him (by simp [h])
  have hN : 0 < Complex.normSq ρ := Complex.normSq_pos.2 h0
  have hg : 0 < ρ.im ^ 2 := by positivity
  have hle : ρ.im ^ 2 ≤ Complex.normSq ρ := by
    rw [Complex.normSq_apply]; nlinarith [sq_nonneg ρ.re]
  rw [normSq_w h0, normSq_sub_one', div_le_iff₀ hN]
  have : κ ≤ κ / ρ.im ^ 2 * Complex.normSq ρ := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hg]
    exact mul_le_mul_of_nonneg_left hle hk0
  rw [add_mul, one_mul]
  linarith

theorem inv_normSq_w_le_kappa {ρ : ℂ} (him : ρ.im ≠ 0) {κ : ℝ} (hk0 : 0 ≤ κ) (hk : 2 * ρ.re - 1 ≤ κ) :
    (Complex.normSq (1 - 1 / ρ))⁻¹ ≤ 1 + κ / ρ.im ^ 2 := by
  have h0 : ρ ≠ 0 := fun h => him (by simp [h])
  have h1 : ρ - 1 ≠ 0 := fun h => him (by
    have : ρ = 1 := sub_eq_zero.1 h
    simp [this])
  have hN1 : 0 < Complex.normSq (ρ - 1) := Complex.normSq_pos.2 h1
  have hg : 0 < ρ.im ^ 2 := by positivity
  have hle : ρ.im ^ 2 ≤ Complex.normSq (ρ - 1) := by
    rw [Complex.normSq_apply]; simp; nlinarith [sq_nonneg (ρ.re - 1)]
  rw [normSq_w h0, inv_div, div_le_iff₀ hN1]
  have hρ : Complex.normSq ρ = Complex.normSq (ρ - 1) + 2 * ρ.re - 1 := by
    rw [normSq_sub_one']; ring
  rw [hρ]
  have : κ ≤ κ / ρ.im ^ 2 * Complex.normSq (ρ - 1) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hg]
    exact mul_le_mul_of_nonneg_left hle hk0
  rw [add_mul, one_mul]
  linarith

theorem abs_log_norm_w_le_kappa {ρ : ℂ} (him : ρ.im ≠ 0) {κ : ℝ} (hk0 : 0 ≤ κ)
    (hk : |2 * ρ.re - 1| ≤ κ) :
    |Real.log ‖1 - 1 / ρ‖| ≤ κ / (2 * ρ.im ^ 2) := by
  have h0 : ρ ≠ 0 := fun h => him (by simp [h])
  have hk' := abs_le.1 hk
  have hns : 0 < Complex.normSq (1 - 1 / ρ) := by
    have h1 : ρ - 1 ≠ 0 := fun h => him (by
      have : ρ = 1 := sub_eq_zero.mp h
      simp [this])
    rw [normSq_w h0]
    exact div_pos (Complex.normSq_pos.mpr h1) (Complex.normSq_pos.mpr h0)
  have hlog : Real.log ‖1 - 1 / ρ‖ = Real.log (Complex.normSq (1 - 1 / ρ)) / 2 := by
    rw [Complex.normSq_eq_norm_sq, Real.log_pow]; push_cast; ring
  rw [hlog, abs_le]
  have hu := normSq_w_le_kappa him hk0 (by linarith [hk'.1])
  have hl := inv_normSq_w_le_kappa him hk0 hk'.2
  have e1 := Real.log_le_sub_one_of_pos hns
  have e2 := Real.log_le_sub_one_of_pos (inv_pos.mpr hns)
  rw [Real.log_inv] at e2
  have : κ / (2 * ρ.im ^ 2) = (κ / ρ.im ^ 2) / 2 := by ring
  rw [this]
  constructor <;> linarith

/-! ### The per-zero loss with κ -/

/-- For 1 ≤ n ≤ N and a zero above T with |2β − 1| ≤ κ: loss ≤ (n/N)²·φ(κN/(2γ²)). -/
theorem loss_le_phi_kappa {ρ : ℂ} {T : ℝ} (hγ : T < |ρ.im|) (hT : 0 < T) {κ : ℝ} (hk0 : 0 ≤ κ)
    (hk : |2 * ρ.re - 1| ≤ κ) {n N : ℕ} (hnN : n ≤ N) (hN : 0 < N) :
    ‖1 - 1 / ρ‖ ^ n + (‖1 - 1 / ρ‖ ^ n)⁻¹ - 2 ≤ ((n : ℝ) / N) ^ 2 * phi (κ * N / (2 * ρ.im ^ 2)) := by
  have him : ρ.im ≠ 0 := fun h => by rw [h, abs_zero] at hγ; linarith
  have h0 : ρ ≠ 0 := fun h => him (by simp [h])
  have hρ1 : ρ - 1 ≠ 0 := fun h => him (by
    have : ρ = 1 := sub_eq_zero.mp h
    simp [this])
  have hw : 0 < ‖1 - 1 / ρ‖ := by
    rw [norm_pos_iff]; intro h
    apply hρ1
    have : (1 : ℂ) = 1 / ρ := by linear_combination h
    field_simp at this; exact sub_eq_zero.mpr this
  set r := ‖1 - 1 / ρ‖
  set A := Real.log r
  have hA : |A| ≤ κ / (2 * ρ.im ^ 2) := abs_log_norm_w_le_kappa him hk0 hk
  have hrn : r ^ n = Real.exp (n * A) := by rw [Real.exp_nat_mul, Real.exp_log hw]
  have hrn' : (r ^ n)⁻¹ = Real.exp (-(n * A)) := by rw [hrn, Real.exp_neg]
  have hloss : r ^ n + (r ^ n)⁻¹ - 2 = phi (n * A) := by rw [hrn', hrn]; rfl
  rw [hloss, ← phi_abs]
  have hg2 : 0 < ρ.im ^ 2 := by positivity
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN
  have hnNR : (n : ℝ) ≤ N := by exact_mod_cast hnN
  have h1 : |(n : ℝ) * A| ≤ (n : ℝ) / N * (κ * N / (2 * ρ.im ^ 2)) := by
    rw [abs_mul, Nat.abs_cast]
    calc (n : ℝ) * |A| ≤ n * (κ / (2 * ρ.im ^ 2)) := mul_le_mul_of_nonneg_left hA (Nat.cast_nonneg n)
      _ = (n : ℝ) / N * (κ * N / (2 * ρ.im ^ 2)) := by field_simp
  refine (phi_mono (abs_nonneg _) h1).trans ?_
  exact phi_scale (by positivity) ((div_le_one hNR).2 hnNR) (by positivity)

/-- The loss term of one zero with κ (for the top index N). -/
def lossK (κ : ℝ) (N : ℕ) (T : ℝ) (ρ : ℂ) : ℝ :=
  if T < |ρ.im| then phi (κ * N / (2 * ρ.im ^ 2)) else 0

/-- Per-zero lower bound with κ: pair n ρ ≥ posT − (n/N)²·lossK. -/
theorem pair_ge_kappa {ρ : ℂ} (hre0 : 0 < ρ.re) (hre1 : ρ.re < 1) {n N : ℕ} (hnN : n ≤ N) (hN : 0 < N)
    {Y T : ℝ} (hY : 1 ≤ Y) (hYn : n * Y / (Y ^ 2 - 1 / 4) ≤ Real.pi) (hT : 0 < T)
    (hRH : |ρ.im| ≤ T → ρ.re = 1 / 2) {κ : ℝ} (hk0 : 0 ≤ κ) (hk : |2 * ρ.re - 1| ≤ κ) :
    posT n Y ρ - ((n : ℝ) / N) ^ 2 * lossK κ N T ρ ≤ pair n ρ := by
  have h0 : ρ ≠ 0 := fun h => by rw [h] at hre0; simp at hre0
  have h1 : ρ ≠ 1 := fun h => by rw [h] at hre1; simp at hre1
  have hw0 : 1 - 1 / ρ ≠ 0 := by
    intro h; apply h1
    have : (1 : ℂ) = 1 / ρ := by linear_combination h
    field_simp at this; exact this
  have hpl := pair_lower_polar hw0 n
  rw [← w_refl h0 h1] at hpl
  have hpos : posT n Y ρ ≤ 2 * (1 - Real.cos (n * Complex.arg (1 - 1 / ρ))) := by
    unfold posT; split_ifs with hγ
    · exact pos_le hre0.le hre1.le hY hYn hγ
    · have := Real.cos_le_one (n * Complex.arg (1 - 1 / ρ)); linarith
  have hloss : ‖1 - 1 / ρ‖ ^ n + (‖1 - 1 / ρ‖ ^ n)⁻¹ - 2 ≤ ((n : ℝ) / N) ^ 2 * lossK κ N T ρ := by
    unfold lossK; split_ifs with hγ
    · exact loss_le_phi_kappa hγ hT hk0 hk hnN hN
    · rw [loss_eq_zero (hRH (not_lt.1 hγ)) n, mul_zero]
  unfold pair
  linarith

/-- **Partial Li with a zero-free strip.** As `liCoeff_pos_of_RH_upTo_gen`, with every zero satisfying
|2β − 1| ≤ κ, and the loss integral and criterion taken at κN in place of N. -/
theorem liCoeff_pos_of_RH_upTo_genK {N : ℕ} {Y T c B' κ : ℝ} (A B : ℝ) (hNpos : 0 < N) (hk0 : 0 ≤ κ)
    (hY : Real.exp 1 ≤ Y) (hYn : N * Y / (Y ^ 2 - 1 / 4) ≤ Real.pi) (hT : 2 * Real.pi ≤ T)
    (hTY : T ≤ Y) (hTc : T ≤ c)
    (hRH : ∀ ρ : StripZero, |ρ.1.im| ≤ T → ρ.1.re = 1 / 2)
    (hQ : ∀ ρ : StripZero, |2 * ρ.1.re - 1| ≤ κ)
    (hD : ∀ t₁ t₂, T ≤ t₁ → t₁ ≤ t₂ →
      |zcount t₂ - zcount t₁ - 2 * (Mf t₂ - Mf t₁)| ≤ 2 * (EG A B t₁ + EG A B t₂))
    (hB : ∀ R, c ≤ R → ∫ t in T..R, phi (κ * N / (2 * t ^ 2)) * ufG A t ≤ B')
    (hcrit : phi (κ * N / (2 * T ^ 2)) * (4 * EG A B T) + B' <
      (N : ℝ) ^ 2 * (4 / Real.pi ^ 2 * (Y ^ 2 / (1 + Y ^ 2)) * S2G A B Y))
    {n : ℕ} (hn1 : 1 ≤ n) (hn : n ≤ N) : 0 < liCoeff n := by
  have hpi := Real.pi_pos
  have hY1 : 1 ≤ Y := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hden : 0 < Y ^ 2 - 1 / 4 := by nlinarith
  have hnR : (n : ℝ) ≤ N := by exact_mod_cast hn
  have hNR : (0 : ℝ) < N := by exact_mod_cast hNpos
  have hYn' : n * Y / (Y ^ 2 - 1 / 4) ≤ Real.pi :=
    le_trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hnR (by linarith)) hden.le) hYn
  have hT0 : 0 < T := by linarith
  set h : StripZero → ℝ := fun ρ => |ρ.1.im|
  have hNf : ∀ t, Nf mult h finite_absIm_le t = zcount t := fun t => rfl
  have hup : ∀ t, T ≤ t → Nf mult h finite_absIm_le t - Nf mult h finite_absIm_le T ≤
      2 * (Mf t - Mf T + EG A B t + EG A B T) := fun t ht => by
    rw [hNf, hNf]
    have h1 := abs_le.1 (hD T t le_rfl ht)
    linarith [h1.2]
  have hlo : ∀ t, Y ≤ t → 2 * (Mf t - Mf Y - EG A B t - EG A B Y) ≤
      Nf mult h finite_absIm_le t - Nf mult h finite_absIm_le Y := fun t ht => by
    rw [hNf, hNf]
    have h1 := abs_le.1 (hD Y t hTY ht)
    linarith [h1.1]
  -- the positivity sum (as in liCoeff_pos_of_RH_upTo_gen)
  set f2 : StripZero → ℝ := fun ρ => if Y < h ρ then mult ρ * (h ρ ^ 2)⁻¹ else 0
  have hs2 : Summable f2 := by
    refine Summable.of_nonneg_of_le (fun ρ => ?_) (fun ρ => ?_) (summable_mult_div_normSq.mul_left 2)
    · simp only [f2]; split_ifs
      · have := mult_nonneg ρ; positivity
      · exact le_rfl
    · simp only [f2, h]; split_ifs with hγ
      · have hm := mult_nonneg ρ
        have hg : 1 ≤ ρ.1.im ^ 2 := by
          have := pow_le_pow_left₀ (by linarith) (hY1.trans hγ.le) 2
          rwa [one_pow, sq_abs] at this
        have hn' : Complex.normSq ρ.1 ≤ 2 * ρ.1.im ^ 2 := by
          rw [Complex.normSq_apply]
          have := ρ.2.2.1; have := ρ.2.2.2
          nlinarith
        have hn0 : 0 < Complex.normSq ρ.1 := Complex.normSq_pos.2 (ne_zero ρ)
        rw [sq_abs, mul_div_assoc', le_div_iff₀ hn0]
        calc mult ρ * (ρ.1.im ^ 2)⁻¹ * Complex.normSq ρ.1
            ≤ mult ρ * (ρ.1.im ^ 2)⁻¹ * (2 * ρ.1.im ^ 2) :=
              mul_le_mul_of_nonneg_left hn' (by positivity)
          _ = 2 * mult ρ := by
              have : ρ.1.im ≠ 0 := by intro h0; rw [h0] at hg; norm_num at hg
              field_simp
      · have := mult_nonneg ρ; have := Complex.normSq_nonneg ρ.1; positivity
  have hS2 := tsum_inv_sq_geG mult h finite_absIm_le mult_nonneg A B (by linarith : (0 : ℝ) < Y) hlo hs2
  -- the loss sum, at κN
  set fL : StripZero → ℝ := fun ρ => if T < h ρ then mult ρ * phi (κ * (N : ℝ) / (2 * h ρ ^ 2)) else 0
  obtain ⟨hsL, hSL⟩ := tsum_phi_leG mult h finite_absIm_le mult_nonneg A B (N := κ * (N : ℝ))
    (mul_nonneg hk0 hNR.le) hT hTc hup hB
  set c2 := 4 * (n : ℝ) ^ 2 / Real.pi ^ 2 * (Y ^ 2 / (1 + Y ^ 2))
  set d := ((n : ℝ) / N) ^ 2
  have hterm : ∀ ρ : StripZero, c2 * f2 ρ - d * fL ρ ≤ mult ρ * pair n ρ.1 := fun ρ => by
    have hp := pair_ge_kappa ρ.2.2.1 ρ.2.2.2 hn hNpos hY1 hYn' hT0 (hRH ρ) hk0 (hQ ρ)
    have hm := mult_nonneg ρ
    have e2 : c2 * f2 ρ = mult ρ * posT n Y ρ.1 := by
      simp only [f2, posT, h, c2]; split_ifs <;> [rw [sq_abs]; skip] <;> ring
    have e4 : d * fL ρ = mult ρ * (((n : ℝ) / N) ^ 2 * lossK κ N T ρ.1) := by
      simp only [fL, lossK, h, d]; split_ifs <;> [rw [sq_abs]; skip] <;> ring
    rw [e2, e4, ← mul_sub]
    exact mul_le_mul_of_nonneg_left hp hm
  have hsum := (hs2.mul_left c2).sub (hsL.mul_left d)
  have hle := Summable.tsum_le_tsum hterm hsum (hasSum_pair n).summable
  rw [(hasSum_pair n).tsum_eq, (hs2.mul_left c2).tsum_sub (hsL.mul_left d), tsum_mul_left,
    tsum_mul_left] at hle
  have hc2 : 0 ≤ c2 := by positivity
  have hd : 0 ≤ d := by positivity
  have h2 := mul_le_mul_of_nonneg_left hS2 hc2
  have h4 := mul_le_mul_of_nonneg_left hSL hd
  have hdN : d * (N : ℝ) ^ 2 = (n : ℝ) ^ 2 := by simp only [d]; field_simp
  have hdpos : 0 < d := by simp only [d]; positivity
  have hlt := mul_lt_mul_of_pos_left hcrit hdpos
  have e : d * ((N : ℝ) ^ 2 * (4 / Real.pi ^ 2 * (Y ^ 2 / (1 + Y ^ 2)) * S2G A B Y)) = c2 * S2G A B Y := by
    rw [← mul_assoc, hdN]; simp only [c2]; ring
  rw [e] at hlt
  linarith

/-! ### Numerics at T = 3·10¹², κ = 3/4, N = 912·10²⁴ -/

/-- n* = 912·10²⁴ (κn* = 684·10²⁴ ≤ 685·10²⁴ = `nstarL5`). -/
def nstarQ : ℕ := 912 * 10 ^ 24

/-- Y = N/3.14159. -/
def YQ : ℝ := 912 * 10 ^ 24 / 3.14159

lemma kappa_nstarQ_le : (3 / 4 : ℝ) * (nstarQ : ℝ) ≤ nstarL5 := by
  unfold nstarQ nstarL5; push_cast; norm_num

lemma le_log_YQ : 60.6 ≤ Real.log YQ := by
  rw [Real.le_log_iff_exp_le (by unfold YQ; norm_num)]
  have := exp_le_split 60 10 (f := 0.6) (by norm_num) (by norm_num)
  refine (this.trans_eq' (by norm_num)).trans ?_
  unfold YQ; norm_num

lemma log_YQ_le : Real.log YQ ≤ 100 := by
  rw [Real.log_le_iff_le_exp (by unfold YQ; norm_num)]
  refine le_trans ?_ (pow_le_exp (k := 100) |>.trans_eq (by norm_num))
  unfold YQ; norm_num

theorem integral_le_BL5_qrh (R : ℝ) (hR : 15 / 10 * Tpl ≤ R) :
    ∫ t in Tpl..R, phi ((3 / 4 : ℝ) * (nstarQ : ℝ) / (2 * t ^ 2)) * ufG 110 t ≤ (1 + kCount) * BL5 := by
  have hT0 : (0 : ℝ) < Tpl := by unfold Tpl; norm_num
  have hTR : Tpl ≤ R := by linarith
  have hpt : ∀ t ∈ Icc Tpl R, phi ((3 / 4 : ℝ) * (nstarQ : ℝ) / (2 * t ^ 2)) * ufG 110 t ≤
      phi ((nstarL5 : ℝ) / (2 * t ^ 2)) * ufG 110 t := by
    intro t ht
    have ht0 : 0 < t := by linarith [ht.1]
    have hu : 0 ≤ ufG 110 t := by
      rw [ufG_eq]
      have := one_le_uf ht.1
      have : 0 ≤ 2 * (110 - 2 / 5) * t⁻¹ := by positivity
      linarith
    have hx0 : 0 ≤ (3 / 4 : ℝ) * (nstarQ : ℝ) / (2 * t ^ 2) := by positivity
    have hx : (3 / 4 : ℝ) * (nstarQ : ℝ) / (2 * t ^ 2) ≤ (nstarL5 : ℝ) / (2 * t ^ 2) :=
      div_le_div_of_nonneg_right kappa_nstarQ_le (by positivity)
    exact mul_le_mul_of_nonneg_right (phi_mono hx0 hx) hu
  have hint1 : IntervalIntegrable (fun t => phi ((3 / 4 : ℝ) * (nstarQ : ℝ) / (2 * t ^ 2)) * ufG 110 t)
      volume Tpl R :=
    ((continuousOn_Gphi _ hT0).mul (continuousOn_ufG 110 hT0)).intervalIntegrable_of_Icc hTR
  have hint2 : IntervalIntegrable (fun t => phi ((nstarL5 : ℝ) / (2 * t ^ 2)) * ufG 110 t) volume Tpl R :=
    ((continuousOn_Gphi _ hT0).mul (continuousOn_ufG 110 hT0)).intervalIntegrable_of_Icc hTR
  exact (integral_mono_on hTR hint1 hint2 hpt).trans (integral_le_BL5_count R hR)

/-- The criterion at T = 3·10¹², κ = 3/4, N = 912·10²⁴, with the proved count's error. -/
theorem crit_qrh : phi ((3 / 4 : ℝ) * (nstarQ : ℝ) / (2 * Tpl ^ 2)) * (4 * EG 110 1 Tpl) + (1 + kCount) * BL5 <
    (nstarQ : ℝ) ^ 2 * (4 / π ^ 2 * (YQ ^ 2 / (1 + YQ ^ 2)) * S2G 110 1 YQ) := by
  have hpi0 := Real.pi_gt_d6
  have hpi1 := Real.pi_lt_d6
  have hY : (10 : ℝ) ^ 26 ≤ YQ := by unfold YQ; norm_num
  have hlT := log_Tpl_le_sharp
  have hl1 := log_two_pi_ge_sharp
  have hl2 := log_two_pi_le_sharp
  have hlY := le_log_YQ
  have hlY' := log_YQ_le
  have hT0 : (0 : ℝ) < Tpl := by unfold Tpl; norm_num
  have hX0 : 0 ≤ (3 / 4 : ℝ) * (nstarQ : ℝ) / (2 * Tpl ^ 2) := by positivity
  have hX : 0 ≤ (nstarL5 : ℝ) / (2 * Tpl ^ 2) := by unfold nstarL5 Tpl; norm_num
  have hmono : phi ((3 / 4 : ℝ) * (nstarQ : ℝ) / (2 * Tpl ^ 2)) ≤ phi ((nstarL5 : ℝ) / (2 * Tpl ^ 2)) :=
    phi_mono hX0 (div_le_div_of_nonneg_right kappa_nstarQ_le (by positivity))
  have hphi : phi ((3 / 4 : ℝ) * (nstarQ : ℝ) / (2 * Tpl ^ 2)) ≤
      2.7182818286 ^ 38 * (1 / (1 - (1 / 18 : ℝ) / 10)) ^ 10 :=
    hmono.trans ((phi_le_exp hX).trans (exp_cell0.trans_eq' (by unfold Tpl; norm_num)))
  have hE : EG 110 1 Tpl ≤ 110 * 28.74 + 1 := by unfold EG; linarith
  have hE0 : 0 ≤ EG 110 1 Tpl := by
    unfold EG; have : 0 ≤ Real.log Tpl := Real.log_nonneg (by unfold Tpl; norm_num)
    linarith
  have hL : phi ((3 / 4 : ℝ) * (nstarQ : ℝ) / (2 * Tpl ^ 2)) * (4 * EG 110 1 Tpl) ≤
      2.7182818286 ^ 38 * (1 / (1 - (1 / 18 : ℝ) / 10)) ^ 10 * (4 * (110 * 28.74 + 1)) := by
    have : 0 ≤ phi ((3 / 4 : ℝ) * (nstarQ : ℝ) / (2 * Tpl ^ 2)) := phi_nonneg _
    gcongr
  have hYp : 0 < YQ := by linarith [show (0 : ℝ) < 10 ^ 26 by norm_num]
  have hS2 : (60.6 - 1.84 + 1) / (3.141593 * YQ) - (4 * 110 * 100 + 4 * 1 + 110) / YQ ^ 2 ≤
      S2G 110 1 YQ := by
    unfold S2G
    have h1 : (60.6 - 1.84 + 1) / (3.141593 * YQ) ≤ (Real.log YQ - Real.log (2 * π) + 1) / (π * YQ) := by
      gcongr
      linarith
    have h2 : (4 * 110 * Real.log YQ + 4 * 1 + 110) / YQ ^ 2 ≤ (4 * 110 * 100 + 4 * 1 + 110) / YQ ^ 2 := by
      gcongr
    linarith
  have hfrac : (10 : ℝ) ^ 52 / (1 + 10 ^ 52) ≤ YQ ^ 2 / (1 + YQ ^ 2) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have : (10 : ℝ) ^ 52 ≤ YQ ^ 2 := by
      calc (10 : ℝ) ^ 52 = ((10 : ℝ) ^ 26) ^ 2 := by norm_num
        _ ≤ YQ ^ 2 := pow_le_pow_left₀ (by positivity) hY 2
    nlinarith
  have hpos2 : 0 ≤ (60.6 - 1.84 + 1) / (3.141593 * YQ) - (4 * 110 * 100 + 4 * 1 + 110) / YQ ^ 2 := by
    rw [sub_nonneg, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have hR : (nstarQ : ℝ) ^ 2 * (4 / 3.141593 ^ 2 * ((10 : ℝ) ^ 52 / (1 + 10 ^ 52)) *
      ((60.6 - 1.84 + 1) / (3.141593 * YQ) - (4 * 110 * 100 + 4 * 1 + 110) / YQ ^ 2)) ≤
      (nstarQ : ℝ) ^ 2 * (4 / π ^ 2 * (YQ ^ 2 / (1 + YQ ^ 2)) * S2G 110 1 YQ) := by
    gcongr
  refine lt_of_le_of_lt (add_le_add hL le_rfl) (lt_of_lt_of_le ?_ hR)
  unfold BL5 kCount nstarL5 nstarQ Tpl YQ
  norm_num

/-- No zero with Re ρ > 7/8 gives |2β − 1| ≤ 3/4 for every zero in the strip (reflection ρ ↦ 1 − ρ̄). -/
lemma abs_two_re_sub_one_le_of_seven_eighths (hQ : ∀ ρ : StripZero, ρ.1.re ≤ 7 / 8) (ρ : StripZero) :
    |2 * ρ.1.re - 1| ≤ 3 / 4 := by
  have hmem := zetaZeroConfig.reflect_mem ρ.1 ρ.2
  have hr := hQ ⟨reflect ρ.1, hmem⟩
  have hre : (reflect ρ.1).re = 1 - ρ.1.re := by
    show (1 - (starRingEnd ℂ) ρ.1).re = 1 - ρ.1.re
    rw [Complex.sub_re, Complex.one_re, Complex.conj_re]
  have h1 : (⟨reflect ρ.1, hmem⟩ : StripZero).1.re = 1 - ρ.1.re := hre
  rw [h1] at hr
  have h2 := hQ ρ
  rw [abs_le]; constructor <;> linarith

/-- **Partial Li at T = 3·10¹² with the 7/8 half-plane.** If every nontrivial zero with |Im ρ| ≤ 3·10¹² is on the
critical line (Platt–Trudgian 2021) and no nontrivial zero has Re ρ > 7/8, then λ_n > 0 for every
1 ≤ n ≤ 9.12·10²⁶ (about 3.53·T² log T). The zero count is proved, not assumed. -/
theorem liCoeff_pos_of_RH_3e12_qrh
    (hRH : ∀ ρ : StripZero, |ρ.1.im| ≤ 3 * 10 ^ 12 → ρ.1.re = 1 / 2)
    (hQ : ∀ ρ : StripZero, ρ.1.re ≤ 7 / 8)
    {n : ℕ} (hn1 : 1 ≤ n) (hn : n ≤ 912 * 10 ^ 24) : 0 < liCoeff n := by
  have hpi0 := Real.pi_gt_d6
  have hpi1 := Real.pi_lt_d6
  have hY : Real.exp 1 ≤ YQ := by
    have := Real.exp_one_lt_d9
    unfold YQ; norm_num at this ⊢; linarith
  have hYn : (nstarQ : ℝ) * YQ / (YQ ^ 2 - 1 / 4) ≤ Real.pi := by
    have hY2 : (10 : ℝ) ^ 52 ≤ YQ ^ 2 := by
      have h : (10 : ℝ) ^ 26 ≤ YQ := by unfold YQ; norm_num
      calc (10 : ℝ) ^ 52 = ((10 : ℝ) ^ 26) ^ 2 := by norm_num
        _ ≤ YQ ^ 2 := pow_le_pow_left₀ (by positivity) h 2
    have hden : 0 < YQ ^ 2 - 1 / 4 := by nlinarith
    have hn : (nstarQ : ℝ) = 3.14159 * YQ := by unfold nstarQ YQ; push_cast; ring
    rw [div_le_iff₀ hden, hn]
    nlinarith
  have hT : 2 * Real.pi ≤ Tpl := by unfold Tpl; linarith
  have hTY : Tpl ≤ YQ := by unfold Tpl YQ; norm_num
  have hTc : Tpl ≤ 15 / 10 * Tpl := by unfold Tpl; norm_num
  have hT4 : (4 : ℝ) ≤ Tpl := by unfold Tpl; norm_num
  exact liCoeff_pos_of_RH_upTo_genK (N := nstarQ) (κ := 3 / 4) 110 1 (by unfold nstarQ; norm_num)
    (by norm_num) hY hYn hT hTY hTc (by simpa [Tpl] using hRH)
    (abs_two_re_sub_one_le_of_seven_eighths hQ)
    (fun t₁ t₂ h1 h12 => zcount_sub_le (hT4.trans h1) h12)
    integral_le_BL5_qrh crit_qrh hn1 (by unfold nstarQ; exact hn)

end LeanClassics.PartialLi
