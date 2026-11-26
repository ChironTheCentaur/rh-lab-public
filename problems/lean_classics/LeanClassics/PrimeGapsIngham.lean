/-
**G2: primes in (x, x + x^θ] for every θ > 2/3, from a zero-free half-plane and Ingham's density theorem.**
If ζ has no zero with Re s > b for some b < 1, then for every θ > 2/3, every large x has a prime in (x, x + x^θ]
(`exists_prime_between_of_zeroFreeRight_density`).

This is the exponent of Ingham's method with the convexity bound μ = 1/4 (Ingham 1937 had 5/8 from μ = 1/6; later
results go lower; all FROM MEMORY, not bound to sources). It is not a record: the value is the formalization. Here the
half-plane replaces the classical zero-free region: the density theorem used, `DensityIngham.Nsigma_isBigO_ingham`,
loses T^ε, which only a zero-free strip of positive width absorbs.

Proof. Cramér's window (`Cramer.lean`) with a = log x, η = x^{θ−1}/4, T = 5c/η:
  x η ≤ Δ + 2η + ‖Γ-integral‖ + ‖zero sum‖,   Δ = ∑_{x < n ≤ x e^{2η}} Λ(n) ΔQ(log n).
* zero sum ≤ 4ηM₂ ∑_ρ m_ρ e^{max(β−1/2,0)(a+2η)} T²/(T²+γ²) (`InghamZeroSum.zero_sum_kD_off`, rung 1), and the sum is
  ≤ e^{hΛ} K₀ T log T + ∑_j e^{(j+1)hΛ} K_j T^{3(1/2−jh)+ε} (`InghamLayers.tsum_wOff_le`, rung 2). With
  δ = 3θ − 2 and h = ε = δ(1 − b)/8, every term times M₂ ≍ √x is O(x^{1−δ(1−b)/2}) = o(x), so the zero sum is ≤ xη/4.
* Γ-integral ≤ 80c·Cd·M₂·L = O(√x log x) (`Cramer.gamma_weight`).
* If (x, x + x^θ] holds no prime, Δ ≤ log y · #prime powers ≤ 2 log x (x^{θ−1/2} + 1 + 2x^{1/3})
  (`Cramer.delta_le`, `Cramer.card_primePow_le`), which is o(x^θ). Contradiction with x η = x^θ/4.
-/
import LeanClassics.InghamLayers

open Complex Filter Topology MeasureTheory Set
open LeanClassics.VonKoch LeanClassics.Cramer LeanClassics.InghamZeroSum LeanClassics.InghamLayers
open LeanClassics.SBMGen LeanClassics.Abscissa

noncomputable section

namespace LeanClassics.PrimeGapsIngham

open Zeta23 Zeta23.XiPrime Zeta23.XiPrime.ZeroFree

local notation "C" => zetaZeroConfig.carrier

/-- **The window estimate with no hypothesis on the zeros**:
`e^a η ≤ Δ + 2η + M₂ Kg (2 log(5c/η + 3) + 4) + 4ηM₂ ∑_ρ m_ρ e^{max(β−1/2,0)(a+2η)} T²/(T²+γ²)`, `T = 5c/η`. -/
lemma window_bound_off :
    ∃ c Kg : ℝ, 1 ≤ c ∧ 0 ≤ Kg ∧ ∀ a η : ℝ, 1 ≤ a → 0 < η → η ≤ 1 / 2 →
      Real.exp a * η ≤ (primeSum (a + η) η - primeSum a η) + 2 * η
        + M2 a η * (Kg * (2 * Real.log (5 * c / η + 3) + 4))
        + 4 * η * M2 a η * ∑' ρ : C, (zeroMult (ρ : ℂ) : ℝ) * wOff (a + 2 * η) (5 * c / η) ρ := by
  obtain ⟨c, hc1, hc⟩ := exists_ramp_bound
  obtain ⟨Cd, hCd, hG⟩ := gammaBracket_bound
  refine ⟨c, 80 * c * Cd, hc1, by positivity, fun a η ha hη hη2 => ?_⟩
  have hη1 : η ≤ 1 := by linarith
  set M := M2 a η with hM
  have hM0 : 0 < M := Real.exp_pos _
  set Ah := 2 * η * M with hAh
  set T := 5 * c / η with hT
  have hT0 : 0 < T := by positivity
  have hT1 : 1 ≤ T := by rw [hT, le_div_iff₀ hη]; linarith
  have hAT : Ah * T = 10 * c * M := by rw [hAh, hT]; field_simp; ring
  have hIA : ∫ u, ‖kD a η u‖ ≤ Ah := integral_norm_kD_le ha hη
  have hIB : ∫ u, ‖deriv (deriv (kD a η)) u‖ ≤ Ah * T ^ 2 := by
    refine (integral_norm_kD2_le ha hη hη1 hc1 hc).trans ?_
    rw [hAh, hT, div_le_iff₀ hη]
    have e : 2 * η * M * (5 * c / η) ^ 2 * η = 50 * c ^ 2 * M := by field_simp; ring
    rw [e, ← hM]
    have h1 : 0 ≤ c * M := by positivity
    nlinarith
  have hsupp := kD_supp ha hη
  have hZ := zero_sum_kD_off ha hη hη1 hc1 hc
  have hΓ := gamma_weight contDiff_kD hsupp hT0 hIA hIB hCd hG hT1
  have hI := norm_paperFT_kD_I_half ha hη
  have hid := ef_identity_D (a := a) hη
  rw [paperFT_kD_neg_I_half] at hid
  set L := 2 * Real.log (T + 3) + 4 with hL
  set main := ∫ u, (F (a + η) η u - F a η u) * Real.exp (u / 2) with hmain
  set Δ := primeSum (a + η) η - primeSum a η with hΔ
  set hI2 := paperFT (kD a η) (I / 2)
  set G := (1 / (2 * Real.pi) : ℂ) * ∫ r : ℝ, paperFT (kD a η) r * (Zeta23.EF.gammaBracket r : ℂ)
  set Z := ∑' ρ : C, (zeroMult (ρ : ℂ) : ℂ) * paperFT (kD a η) (gammaOf ρ)
  have hdiff : ((main - Δ : ℝ) : ℂ) = -hI2 - G + Z := by
    rw [Complex.ofReal_sub, hid]; ring
  have hle : main - Δ ≤ ‖hI2‖ + ‖G‖ + ‖Z‖ := by
    have h1 : |main - Δ| = ‖-hI2 - G + Z‖ := by
      rw [← hdiff, Complex.norm_real, Real.norm_eq_abs]
    have h2 : ‖-hI2 - G + Z‖ ≤ ‖hI2‖ + ‖G‖ + ‖Z‖ := by
      calc ‖-hI2 - G + Z‖ ≤ ‖-hI2 - G‖ + ‖Z‖ := norm_add_le _ _
        _ ≤ ‖-hI2‖ + ‖G‖ + ‖Z‖ := by gcongr; exact norm_sub_le _ _
        _ = ‖hI2‖ + ‖G‖ + ‖Z‖ := by rw [norm_neg]
    linarith [le_abs_self (main - Δ)]
  have hmainlb := main_D ha hη
  have hG' : ‖G‖ ≤ M * (80 * c * Cd * L) := by
    calc ‖G‖ ≤ 2 * Ah * Cd * L * (4 * T) := hΓ
      _ = 8 * Cd * L * (Ah * T) := by ring
      _ = M * (80 * c * Cd * L) := by rw [hAT]; ring
  have hZ' : ‖Z‖ ≤ 4 * η * M * ∑' ρ : C, (zeroMult (ρ : ℂ) : ℝ) * wOff (a + 2 * η) T ρ := by
    calc ‖Z‖ ≤ _ := hZ
      _ = _ := by ring
  linarith

/-- `K x^κ (log x + 1) ≤ x^μ / D` for large `x` when `κ < μ`. -/
lemma ev_le {K D κ μ : ℝ} (hD : 0 < D) (hκ : κ < μ) :
    ∀ᶠ x : ℝ in atTop, K * (x ^ κ * (Real.log x + 1)) ≤ x ^ μ / D := by
  set d := μ - κ with hd
  have hd0 : 0 < d := by linarith
  have hlog := (isLittleO_log_rpow_atTop (by linarith : (0 : ℝ) < d / 2)).bound
    (show (0 : ℝ) < 1 / 2 by norm_num)
  have hbig := (tendsto_rpow_atTop (by linarith : (0 : ℝ) < d / 2)).eventually_ge_atTop 2
  have hsmall := (tendsto_rpow_neg_atTop (by linarith : (0 : ℝ) < d / 2)).eventually
    (ge_mem_nhds (show (0 : ℝ) < 1 / (D * (|K| + 1)) by positivity))
  filter_upwards [hlog, hbig, hsmall, eventually_ge_atTop (1 : ℝ)] with x hl hb hs hx1
  have hx0 : 0 < x := by linarith
  have hlx : 0 ≤ Real.log x := Real.log_nonneg hx1
  rw [Real.norm_of_nonneg hlx, Real.norm_of_nonneg (Real.rpow_nonneg hx0.le _)] at hl
  have hL : Real.log x + 1 ≤ x ^ (d / 2) := by linarith
  have hxk : 0 ≤ x ^ κ := Real.rpow_nonneg hx0.le _
  have h1 : K * (x ^ κ * (Real.log x + 1)) ≤ |K| * (x ^ κ * x ^ (d / 2)) := by
    calc K * (x ^ κ * (Real.log x + 1)) ≤ |K| * (x ^ κ * (Real.log x + 1)) :=
          mul_le_mul_of_nonneg_right (le_abs_self K) (by positivity)
      _ ≤ |K| * (x ^ κ * x ^ (d / 2)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hL hxk) (abs_nonneg K)
  have e : x ^ κ * x ^ (d / 2) = x ^ μ * x ^ (-(d / 2)) := by
    rw [← Real.rpow_add hx0, ← Real.rpow_add hx0]; congr 1; rw [hd]; ring
  rw [e] at h1
  have hxμ : 0 ≤ x ^ μ := Real.rpow_nonneg hx0.le _
  have h2 : |K| * (x ^ μ * x ^ (-(d / 2))) ≤ |K| * (x ^ μ * (1 / (D * (|K| + 1)))) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hs hxμ) (abs_nonneg K)
  have h3 : |K| * (x ^ μ * (1 / (D * (|K| + 1)))) ≤ x ^ μ / D := by
    rw [show |K| * (x ^ μ * (1 / (D * (|K| + 1)))) = x ^ μ / D * (|K| / (|K| + 1)) by
      field_simp]
    have : |K| / (|K| + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith
    have hxD : 0 ≤ x ^ μ / D := by positivity
    nlinarith
  linarith

/-- `x^p · x^q = x^{p+q}` for `x > 0`, in the direction used below. -/
lemma rpow_mul_rpow {x : ℝ} (hx : 0 < x) (p q : ℝ) : x ^ p * x ^ q = x ^ (p + q) :=
  (Real.rpow_add hx p q).symm

/-- The last step: if the window inequality holds with the Γ and zero parts small, `(x, x + x^θ]` holds a prime. -/
lemma tail_contra {x θ l s η G Z : ℝ} (hx1 : 1 ≤ x) (hl : l = Real.log x) (hl1 : 1 ≤ l)
    (hs : s = Real.sqrt x) (_hθ : 1 / 2 < θ) (hθ1 : θ ≤ 1) (hη0 : 0 < η) (hη32 : η ≤ 1 / 32)
    (hxη : x * η = x ^ θ / 4)
    (hWx : x ^ θ / 4 ≤ primeSum (l + η) η - primeSum l η + 2 * η + G + Z)
    (hG : G ≤ x ^ θ / 32) (hZη : Z ≤ x ^ θ / 16)
    (f1 : 2 * (x ^ (θ - 1 / 2) * (Real.log x + 1)) ≤ x ^ θ / 32)
    (f2 : 2 * (x ^ (0 : ℝ) * (Real.log x + 1)) ≤ x ^ θ / 32)
    (f3 : 4 * (x ^ ((1 : ℝ) / 3) * (Real.log x + 1)) ≤ x ^ θ / 32) :
    ∃ p : ℕ, p.Prime ∧ x < p ∧ (p : ℝ) ≤ x + x ^ θ := by
  have hx0 : 0 < x := by linarith
  have hl0 : 0 ≤ l := by linarith
  have hsr : s = x ^ ((1 : ℝ) / 2) := by rw [hs]; exact Real.sqrt_eq_rpow x
  have hs0 : 0 < s := by rw [hs]; exact Real.sqrt_pos.mpr hx0
  have hss : s * s = x := by rw [hs]; exact Real.mul_self_sqrt hx0.le
  have hxθ : 0 < x ^ θ := Real.rpow_pos_of_pos hx0 _
  rw [← hl] at f1 f2 f3
  -- (linarith fails in a context holding the raw f1-f3, so they are consumed and cleared here)
  have g1 : 2 * l * x ^ (θ - 1 / 2) ≤ x ^ θ / 32 := by
    have ha := Real.rpow_nonneg hx0.le (θ - 1 / 2)
    have : 2 * l * x ^ (θ - 1 / 2) ≤ 2 * (x ^ (θ - 1 / 2) * (l + 1)) := by nlinarith only [ha]
    exact this.trans f1
  have g2 : 2 * l + 1 ≤ x ^ θ / 32 := by
    rw [Real.rpow_zero] at f2
    linarith only [f2]
  have g3 : 2 * l * (2 * x ^ ((1 : ℝ) / 3)) ≤ x ^ θ / 32 := by
    have ha := Real.rpow_nonneg hx0.le ((1 : ℝ) / 3)
    have : 2 * l * (2 * x ^ ((1 : ℝ) / 3)) ≤ 4 * (x ^ ((1 : ℝ) / 3) * (l + 1)) := by nlinarith only [ha]
    exact this.trans f3
  clear f1 f2 f3
  obtain ⟨y, hy⟩ : ∃ y : ℝ, y = x + x ^ θ := ⟨_, rfl⟩
  have hxθx : x ^ θ ≤ x := by
    calc x ^ θ ≤ x ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
      _ = x := Real.rpow_one x
  have hxy : x ≤ y := by rw [hy]; exact le_add_of_nonneg_right hxθ.le
  have hy2 : y ≤ 2 * x := by rw [hy, two_mul]; exact add_le_add (le_refl x) hxθx
  have hexp : Real.exp (l + 2 * η) ≤ y := by
    rw [Real.exp_add, hl, Real.exp_log hx0]
    have h2η : 2 * η < 1 := by linarith
    have hb' := Real.exp_bound_div_one_sub_of_interval' (by positivity : 0 < 2 * η) h2η
    have h1 : 1 / (1 - 2 * η) ≤ 1 + 4 * η := by
      rw [div_le_iff₀ (by linarith)]
      nlinarith
    have h3 : Real.exp (2 * η) ≤ 1 + 4 * η := hb'.le.trans h1
    calc x * Real.exp (2 * η) ≤ x * (1 + 4 * η) := mul_le_mul_of_nonneg_left h3 hx0.le
      _ = x + 4 * (x * η) := by ring
      _ = y := by rw [hxη, hy]; ring
  by_contra hno
  push Not at hno
  have hno' : ∀ p : ℕ, p.Prime → x < p → y < p := fun p hp hxp => by rw [hy]; exact hno p hp hxp
  have hΔ := delta_le (a := l) hη0 hx1 hl hexp
  have hcard := card_primePow_le hx1 hxy hy2 hno'
  rw [← hs] at hcard
  have hly : Real.log y ≤ 2 * l := by
    calc Real.log y ≤ Real.log (2 * x) := Real.log_le_log (by linarith) hy2
      _ = Real.log 2 + l := by rw [hl]; exact Real.log_mul (by norm_num) hx0.ne'
      _ ≤ 2 * l := by have := Real.log_two_lt_d9; linarith
  have hly0 : 0 ≤ Real.log y := Real.log_nonneg (by linarith)
  have hsy : Real.sqrt y - s ≤ x ^ (θ - 1 / 2) := by
    have hsy0 : s ≤ Real.sqrt y := by rw [hs]; exact Real.sqrt_le_sqrt hxy
    have hyy : Real.sqrt y * Real.sqrt y = y := Real.mul_self_sqrt (by linarith)
    have h1 : (Real.sqrt y - s) * s ≤ x ^ θ := by
      have h2 := mul_le_mul_of_nonneg_left (show s ≤ Real.sqrt y + s by linarith) (sub_nonneg.mpr hsy0)
      have h3 : (Real.sqrt y - s) * (Real.sqrt y + s) = y - x := by
        rw [show (Real.sqrt y - s) * (Real.sqrt y + s) = Real.sqrt y * Real.sqrt y - s * s by ring, hyy, hss]
      have hyx : y - x = x ^ θ := by rw [hy]; ring
      rw [h3, hyx] at h2
      exact h2
    have h4 : x ^ (θ - 1 / 2) * s = x ^ θ := by
      rw [hsr, rpow_mul_rpow hx0]; ring_nf
    rw [← h4] at h1
    exact le_of_mul_le_mul_right h1 hs0
  have hty : y ^ ((1 : ℝ) / 3) ≤ 2 * x ^ ((1 : ℝ) / 3) := by
    calc y ^ ((1 : ℝ) / 3) ≤ (2 * x) ^ ((1 : ℝ) / 3) := Real.rpow_le_rpow (by linarith) hy2 (by norm_num)
      _ = 2 ^ ((1 : ℝ) / 3) * x ^ ((1 : ℝ) / 3) := Real.mul_rpow (by norm_num) hx0.le
      _ ≤ 2 * x ^ ((1 : ℝ) / 3) := by
          refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hx0.le _)
          calc (2 : ℝ) ^ ((1 : ℝ) / 3) ≤ 2 ^ (1 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
            _ = 2 := Real.rpow_one 2
  have hbound : 0 ≤ Real.sqrt y - s + 1 + y ^ ((1 : ℝ) / 3) := by
    have := Real.sqrt_le_sqrt hxy
    have := Real.rpow_nonneg (show (0 : ℝ) ≤ y by linarith) ((1 : ℝ) / 3)
    linarith
  have hΔ' : primeSum (l + η) η - primeSum l η
      ≤ 2 * l * (x ^ (θ - 1 / 2) + 1 + 2 * x ^ ((1 : ℝ) / 3)) := by
    refine hΔ.trans ?_
    calc Real.log y * (((Finset.Ioc ⌊x⌋₊ ⌊y⌋₊).filter IsPrimePow).card : ℝ)
        ≤ Real.log y * (Real.sqrt y - s + 1 + y ^ ((1 : ℝ) / 3)) :=
          mul_le_mul_of_nonneg_left hcard hly0
      _ ≤ 2 * l * (x ^ (θ - 1 / 2) + 1 + 2 * x ^ ((1 : ℝ) / 3)) :=
          mul_le_mul hly (by linarith) hbound (by positivity)
  have hη1 : 2 * η ≤ 1 := by linarith
  have hsum : x ^ θ / 4 ≤ x ^ θ / 32 * 4 + x ^ θ / 16 := by
    have e : 2 * l * (x ^ (θ - 1 / 2) + 1 + 2 * x ^ ((1 : ℝ) / 3))
        = 2 * l * x ^ (θ - 1 / 2) + 2 * l + 2 * l * (2 * x ^ ((1 : ℝ) / 3)) := by ring
    linarith
  linarith


set_option maxHeartbeats 4000000 in
/-- **Core case `2/3 < θ ≤ 3/4`.** -/
theorem exists_prime_core {b : ℝ} (hb : ZeroFreeRight b) (hb1 : b < 1) {θ : ℝ} (hθ : 2 / 3 < θ)
    (hθ1 : θ ≤ 3 / 4) :
    ∀ᶠ x : ℝ in atTop, ∃ p : ℕ, p.Prime ∧ x < p ∧ (p : ℝ) ≤ x + x ^ θ := by
  have hb2 := half_le_of_zeroFreeRight hb
  set δ := 3 * θ - 2 with hδ
  have hδ0 : 0 < δ := by linarith
  have hb0 : 0 < 1 - b := by linarith
  set h := δ * (1 - b) / 8 with hh
  have hh0 : 0 < h := by positivity
  have hh1 : h ≤ 1 / 64 := by
    have h1 : 1 - b ≤ 1 / 2 := by linarith
    have h2 : δ ≤ 1 / 4 := by linarith
    have : δ * (1 - b) ≤ 1 / 4 * (1 / 2) := mul_le_mul h2 h1 hb0.le (by norm_num)
    rw [hh]; linarith
  obtain ⟨J, K₀, T₀, K, hK₀, hK, hT₀, hJ, hS⟩ := tsum_wOff_le hb hh0 hh0 (by linarith)
  obtain ⟨c, Kg, hc1, hKg, hW⟩ := window_bound_off
  set L₀ := Real.log (20 * c + 3) with hL₀
  have hL₀0 : 0 ≤ L₀ := Real.log_nonneg (by linarith)
  set e : ℕ → ℝ := fun j => 3 * (1 / 2 - j * h) + h with he
  have hJ1 : (0 : ℝ) < J + 1 := by positivity
  -- the eventual bounds
  have E0 := ev_le (K := 80 * c * K₀ * (L₀ + 1)) (D := 32) (by norm_num)
    (show 1 / 2 + h + (1 - θ) < 1 by linarith)
  have Ej : ∀ j ∈ Finset.Icc 1 J, ∀ᶠ x : ℝ in atTop,
      (4 * K j * (20 * c) ^ e j) * (x ^ (1 / 2 + (j + 1) * h + (1 - θ) * e j) * (Real.log x + 1))
        ≤ x ^ (1 : ℝ) / (32 * (J + 1)) := fun j hj =>
    ev_le (by positivity) (by
      have hjb := hJ j hj
      have hp : δ * (1 - b) ≤ δ * (1 / 2 - j * h) := mul_le_mul_of_nonneg_left (by linarith) hδ0.le
      have hq : (1 - θ) * h ≤ 1 / 3 * h := mul_le_mul_of_nonneg_right (by linarith) hh0.le
      have key : 1 / 2 + (j + 1) * h + (1 - θ) * e j = 1 + h + (1 - θ) * h - δ * (1 / 2 - j * h) := by
        simp only [he, hδ]; ring
      rw [key]
      have : δ * (1 - b) = 8 * h := by rw [hh]; ring
      linarith)
  have F1 := ev_le (K := 2) (D := 32) (by norm_num) (show θ - 1 / 2 < θ by linarith)
  have F2 := ev_le (K := 2) (D := 32) (by norm_num) (show (0 : ℝ) < θ by linarith)
  have F3 := ev_le (K := 4) (D := 32) (by norm_num) (show (1 / 3 : ℝ) < θ by linarith)
  have F4 := ev_le (K := 4 * Kg * (L₀ + 2)) (D := 32) (by norm_num) (show (1 / 2 : ℝ) < θ by linarith)
  have hTb : ∀ᶠ x : ℝ in atTop, T₀ ≤ 20 * c * x ^ (1 - θ) := by
    filter_upwards [(tendsto_rpow_atTop (by linarith : (0 : ℝ) < 1 - θ)).eventually_ge_atTop (T₀ / (20 * c))]
      with x hx
    rwa [div_le_iff₀' (by positivity)] at hx
  have hηs : ∀ᶠ x : ℝ in atTop, x ^ (θ - 1) ≤ 1 / 8 := by
    filter_upwards [(tendsto_rpow_neg_atTop (by linarith : (0 : ℝ) < 1 - θ)).eventually
      (ge_mem_nhds (show (0 : ℝ) < 1 / 8 by norm_num))] with x hx
    rwa [show -(1 - θ) = θ - 1 by ring] at hx
  filter_upwards [E0, (Filter.eventually_all_finset _).2 Ej, F1, F2, F3, F4, hTb, hηs,
    eventually_ge_atTop (Real.exp 1)] with x h0 hjall f1 f2 f3 f4 hTx hηx hxe
  have hx1 : 1 ≤ x := le_trans (Real.one_le_exp zero_le_one) hxe
  have hx0 : 0 < x := by linarith
  set l := Real.log x with hl
  have hl1 : 1 ≤ l := by rw [hl, ← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) hxe
  have hl0 : 0 ≤ l := by linarith
  set s := Real.sqrt x with hs
  have hsr : s = x ^ ((1 : ℝ) / 2) := Real.sqrt_eq_rpow x
  have hs0 : 0 < s := Real.sqrt_pos.mpr hx0
  have hss : s * s = x := Real.mul_self_sqrt hx0.le
  have hxθ : 0 < x ^ θ := Real.rpow_pos_of_pos hx0 _
  -- the window
  set η := x ^ (θ - 1) / 4 with hη
  have hη0 : 0 < η := by positivity
  have hη32 : η ≤ 1 / 32 := by rw [hη]; linarith
  have hxη : x * η = x ^ θ / 4 := by
    rw [hη, ← mul_div_assoc]
    congr 1
    rw [show x * x ^ (θ - 1) = x ^ (1 : ℝ) * x ^ (θ - 1) by rw [Real.rpow_one], rpow_mul_rpow hx0]
    ring_nf
  set T := 5 * c / η with hT
  have hTe : T = 20 * c * x ^ (1 - θ) := by
    rw [hT, hη, show (1 - θ) = -(θ - 1) by ring, Real.rpow_neg hx0.le]
    field_simp
    ring
  have hT0 : 0 < T := by positivity
  have hTT₀ : T₀ ≤ T := by rw [hTe]; exact hTx
  have hx1θ : x ^ (1 - θ) ≤ x := by
    calc x ^ (1 - θ) ≤ x ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
      _ = x := Real.rpow_one x
  have hlogT : Real.log (T + 3) ≤ L₀ + l := by
    have h1 : T + 3 ≤ (20 * c + 3) * x := by rw [hTe]; nlinarith
    calc Real.log (T + 3) ≤ Real.log ((20 * c + 3) * x) := Real.log_le_log (by positivity) h1
      _ = L₀ + l := Real.log_mul (by positivity) hx0.ne'
  set Λ := l + 2 * η with hΛ
  have hΛ0 : 0 ≤ Λ := by positivity
  have hSx := hS Λ hΛ0 T hTT₀
  have hWx := hW l η hl1 hη0 (by linarith)
  rw [hl, Real.exp_log hx0, ← hl, hxη] at hWx
  set M := M2 l η with hM
  have hM2 : M ≤ 2 * s := by
    rw [hM]; unfold M2
    rw [show (l + 2 * η) / 2 = l / 2 + η by ring, Real.exp_add]
    have h1 : Real.exp (l / 2) = s := by
      rw [hsr, Real.rpow_def_of_pos hx0, ← hl]; congr 1; ring
    have h2 : Real.exp η ≤ 2 := (Real.exp_le_exp.mpr (by linarith)).trans exp_half_le_two
    rw [h1]
    calc s * Real.exp η ≤ s * 2 := mul_le_mul_of_nonneg_left h2 hs0.le
      _ = 2 * s := by ring
  have hM0 : 0 ≤ M := (Real.exp_pos _).le
  have hexpΛ : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → Real.exp (t * Λ) ≤ 2 * x ^ t := by
    intro t ht0 ht1
    rw [hΛ, mul_add, Real.exp_add]
    have h1 : Real.exp (t * l) = x ^ t := by rw [Real.rpow_def_of_pos hx0, ← hl, mul_comm]
    have h2 : Real.exp (t * (2 * η)) ≤ 2 :=
      (Real.exp_le_exp.mpr (by nlinarith)).trans exp_half_le_two
    rw [h1]
    nlinarith [Real.rpow_pos_of_pos hx0 t]
  -- the zero part: M ∑ ≤ x/16
  have hZ : M * ∑' ρ : C, (zeroMult (ρ : ℂ) : ℝ) * wOff Λ T ρ ≤ x / 16 := by
    have hA : M * (Real.exp (h * Λ) * (K₀ * (T * (Real.log (T + 3) + 1)))) ≤ x / 32 := by
      have hlt : Real.log (T + 3) + 1 ≤ (L₀ + 1) * (l + 1) := by nlinarith
      have hlt0 : 0 ≤ Real.log (T + 3) + 1 := by
        have := Real.log_nonneg (show (1 : ℝ) ≤ T + 3 by linarith); linarith
      have he1 := hexpΛ h hh0.le (by linarith)
      have hp : s * x ^ h * x ^ (1 - θ) = x ^ (1 / 2 + h + (1 - θ)) := by
        rw [hsr, rpow_mul_rpow hx0, rpow_mul_rpow hx0]
      calc M * (Real.exp (h * Λ) * (K₀ * (T * (Real.log (T + 3) + 1))))
          ≤ (2 * s) * ((2 * x ^ h) * (K₀ * ((20 * c * x ^ (1 - θ)) * ((L₀ + 1) * (l + 1))))) := by
            rw [← hTe]
            have hTl : 0 ≤ K₀ * (T * (Real.log (T + 3) + 1)) := by positivity
            gcongr
          _ = 80 * c * K₀ * (L₀ + 1) * ((s * x ^ h * x ^ (1 - θ)) * (l + 1)) := by ring
          _ = 80 * c * K₀ * (L₀ + 1) * (x ^ (1 / 2 + h + (1 - θ)) * (Real.log x + 1)) := by rw [hp]
          _ ≤ x ^ (1 : ℝ) / 32 := h0
          _ = x / 32 := by rw [Real.rpow_one]
    have hB : ∀ j ∈ Finset.Icc 1 J,
        M * (Real.exp ((j + 1) * h * Λ) * (K j * T ^ (3 * (1 / 2 - j * h) + h))) ≤ x / (32 * (J + 1)) := by
      intro j hj
      have hjb := hJ j hj
      have hjh : 0 ≤ (j : ℝ) * h := by positivity
      have ht1 : (j + 1) * h ≤ 1 := by nlinarith
      have he1 := hexpΛ ((j + 1) * h) (by positivity) ht1
      have hTe' : T ^ e j = (20 * c) ^ e j * x ^ ((1 - θ) * e j) := by
        rw [hTe, Real.mul_rpow (by positivity) (Real.rpow_nonneg hx0.le _), ← Real.rpow_mul hx0.le]
      have hp : s * x ^ ((j + 1) * h) * x ^ ((1 - θ) * e j)
          = x ^ (1 / 2 + (j + 1) * h + (1 - θ) * e j) := by
        rw [hsr, rpow_mul_rpow hx0, rpow_mul_rpow hx0]
      have hKj := hK j
      have hTj0 : 0 ≤ K j * T ^ e j := by positivity
      have hjx := hjall j hj
      calc M * (Real.exp ((j + 1) * h * Λ) * (K j * T ^ (3 * (1 / 2 - j * h) + h)))
          = M * (Real.exp ((j + 1) * h * Λ) * (K j * T ^ e j)) := rfl
        _ ≤ (2 * s) * ((2 * x ^ ((j + 1) * h)) * (K j * T ^ e j)) := by gcongr
        _ = 4 * K j * (20 * c) ^ e j * ((s * x ^ ((j + 1) * h) * x ^ ((1 - θ) * e j)) * 1) := by
            rw [hTe']; ring
        _ ≤ 4 * K j * (20 * c) ^ e j * ((s * x ^ ((j + 1) * h) * x ^ ((1 - θ) * e j)) * (l + 1)) := by
            gcongr; linarith
        _ = 4 * K j * (20 * c) ^ e j * (x ^ (1 / 2 + (j + 1) * h + (1 - θ) * e j) * (Real.log x + 1)) := by
            rw [hp]
        _ ≤ x ^ (1 : ℝ) / (32 * (J + 1)) := hjx
        _ = x / (32 * (J + 1)) := by rw [Real.rpow_one]
    have hBs : ∑ j ∈ Finset.Icc 1 J,
        M * (Real.exp ((j + 1) * h * Λ) * (K j * T ^ (3 * (1 / 2 - j * h) + h))) ≤ x / 32 := by
      refine (Finset.sum_le_sum hB).trans ?_
      rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
      rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
      have : (J : ℝ) * x * 32 ≤ (32 * (J + 1)) * x := by nlinarith
      linarith
    calc M * ∑' ρ : C, (zeroMult (ρ : ℂ) : ℝ) * wOff Λ T ρ
        ≤ M * (Real.exp (h * Λ) * (K₀ * (T * (Real.log (T + 3) + 1)))
          + ∑ j ∈ Finset.Icc 1 J,
              Real.exp ((j + 1) * h * Λ) * (K j * T ^ (3 * (1 / 2 - j * h) + h))) :=
          mul_le_mul_of_nonneg_left hSx hM0
      _ = M * (Real.exp (h * Λ) * (K₀ * (T * (Real.log (T + 3) + 1))))
          + ∑ j ∈ Finset.Icc 1 J,
              M * (Real.exp ((j + 1) * h * Λ) * (K j * T ^ (3 * (1 / 2 - j * h) + h))) := by
          rw [mul_add, Finset.mul_sum]
      _ ≤ x / 32 + x / 32 := add_le_add hA hBs
      _ = x / 16 := by ring
  have hZη : 4 * η * M * ∑' ρ : C, (zeroMult (ρ : ℂ) : ℝ) * wOff Λ T ρ ≤ x ^ θ / 16 := by
    calc 4 * η * M * ∑' ρ : C, (zeroMult (ρ : ℂ) : ℝ) * wOff Λ T ρ
        = 4 * η * (M * ∑' ρ : C, (zeroMult (ρ : ℂ) : ℝ) * wOff Λ T ρ) := by ring
      _ ≤ 4 * η * (x / 16) := mul_le_mul_of_nonneg_left hZ (by positivity)
      _ = x * η / 4 := by ring
      _ = x ^ θ / 16 := by rw [hxη]; ring
  -- the Γ part
  have hG : M * (Kg * (2 * Real.log (5 * c / η + 3) + 4)) ≤ x ^ θ / 32 := by
    rw [← hT]
    calc M * (Kg * (2 * Real.log (T + 3) + 4)) ≤ (2 * s) * (Kg * (2 * (L₀ + l) + 4)) := by
          have : 0 ≤ Real.log (T + 3) := Real.log_nonneg (by linarith)
          gcongr
      _ = 4 * Kg * (s * (L₀ + l + 2)) := by ring
      _ ≤ 4 * Kg * ((L₀ + 2) * (s * (l + 1))) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          nlinarith [mul_nonneg hs0.le hl0, mul_nonneg (mul_nonneg hs0.le hl0) hL₀0]
      _ = 4 * Kg * (L₀ + 2) * (x ^ ((1 : ℝ) / 2) * (Real.log x + 1)) := by rw [hsr]; ring
      _ ≤ x ^ θ / 32 := f4
  exact tail_contra hx1 hl hl1 hs (by linarith) (by linarith) hη0 hη32 hxη hWx hG hZη f1 f2 f3

/-- **G2: primes in (x, x + x^θ] for every θ > 2/3, from a zero-free half-plane.** If ζ has no zero with Re s > b
and b < 1, then for every θ > 2/3 every large x has a prime p with x < p ≤ x + x^θ. -/
theorem exists_prime_between_of_zeroFreeRight_density {b : ℝ} (hb : ZeroFreeRight b) (hb1 : b < 1)
    {θ : ℝ} (hθ : 2 / 3 < θ) :
    ∀ᶠ x : ℝ in atTop, ∃ p : ℕ, p.Prime ∧ x < p ∧ (p : ℝ) ≤ x + x ^ θ := by
  have hcore := exists_prime_core hb hb1 (θ := min θ (3 / 4)) (lt_min hθ (by norm_num)) (min_le_right _ _)
  filter_upwards [hcore, eventually_ge_atTop (1 : ℝ)] with x ⟨p, hp, hxp, hpy⟩ hx1
  exact ⟨p, hp, hxp, hpy.trans (by
    have := Real.rpow_le_rpow_of_exponent_le hx1 (min_le_left θ (3 / 4))
    linarith)⟩

end LeanClassics.PrimeGapsIngham
