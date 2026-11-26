/-
**A power rate for weighted Nyman–Beurling approximation inside a zero-free half-plane.** For `1/2 ≤ b < 1`, if
ζ has no zero with `Re s > b`, then for every `b < σ < 1` there is `C` such that for every `M ≥ 1` some Nyman
function with `M` dilations `θ_k = 1/(k+1)`, `k < M`, and `∑ c_k θ_k = 0` satisfies

    ∫₀¹ |1 − ∑_{k<M} c_k {θ_k/x}|² x^{2σ−1} dx ≤ C M^{−(σ−b)}            (`nymanWeighted_rate`).

So the weighted distance (the square root) is `O(M^{−(σ−b)/2})`. At `σ = 1/2` no power rate is possible (Burnol,
Adv. Math. 170 (2002): the unweighted distance is `≥ c/√(log M)`), so the rate genuinely uses `σ > b`.

Proof. The coefficients are those of `NymanConverse` with the shift `ε = 0`: `c_k = −μ(k+1) S((k+1)/N)` corrected at
`k = 0`, `N = M/3`. Their Mellin transform on `Re s = σ` is
`(1 + ζ(s)(D(1) − D(s)))/s = (ζ(s)D(1) − ζ(s)(D(s) − 1/ζ(s)))/s` with `D(w) = ∑ μ(n) n^{−w} S(n/N)`. Since the line
lies strictly inside the zero-free region, `|D(s) − 1/ζ(s)| ≤ C N^{−(σ−b)/2}(1 + |t|)^{1/8}`
(`NymanB.smoothed_inv_zeta_b` at `ε = σ − b`), and `|D(1)| ≤ C N^{−(1−b)/2}` (`NymanB.smoothed_mobius_one_b`, the
same contour shift at `w = 1`, where `1/ζ` vanishes). With `|ζ(σ + it)| ≤ C(1 + |t|)^{1/16}`
(`NymanB.zeta_line_bound_b`) and weighted Plancherel (`NymanB.integral_norm_sq_mellin_weighted`) both terms are
`O(N^{−(σ−b)})` in the squared norm. The `ε → 0` limit of `NymanB.nymanWeighted_of_zeroFreeRight_lt_one` is not
needed, which is what makes the rate explicit.
-/
import LeanClassics.UnifyNyman

open Complex Real Set Filter Topology MeasureTheory
open scoped ArithmeticFunction.Moebius

noncomputable section

namespace LeanClassics.NymanRate

open LeanClassics.SBMGen (ZeroFreeRight)
open LeanClassics.NymanB LeanClassics.Nyman.Converse

lemma sq_rpow_neg_half {N : ℝ} (hN : 0 < N) (a : ℝ) : (N ^ (-(a / 2))) ^ 2 = N ^ (-a) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hN.le]
  congr 1; push_cast; ring

/-- **The rate with `N` as parameter**: `Mn N = ⌈3N⌉` terms. -/
theorem nymanWeighted_rate_N {b : ℝ} (hH : ZeroFreeRight b) (hb₀ : 1 / 2 ≤ b) (hb₁ : b < 1)
    {σ : ℝ} (hbσ : b < σ) (hσ1 : σ < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℝ, 1 ≤ N → ∃ (n : ℕ) (c : Fin n → ℂ), n = Mn N ∧
      ∑ k : Fin n, c k * ((1 / ((k : ℝ) + 1) : ℝ) : ℂ) = 0 ∧
      ∫ x in Ioc (0 : ℝ) 1,
        ‖1 - ∑ k : Fin n, c k * ((Int.fract ((1 / ((k : ℝ) + 1)) / x) : ℝ) : ℂ)‖ ^ 2 *
          x ^ (2 * σ - 1) ≤ C * N ^ (-(σ - b)) := by
  have hσ0 : 0 < σ := by linarith
  have ⟨ν, ContDiffν, ν_nonneg', suppν, ν_massOne'⟩ := SmoothExistence
  have diffν : ContDiff ℝ 1 ν := ContDiffν.of_le (by simp)
  have νpos : ∀ x > 0, 0 ≤ ν x := fun x _ ↦ ν_nonneg' x
  have mass_one : ∫ x in Ioi 0, ν x / x = 1 := by
    rwa [← MeasureTheory.integral_Ici_eq_integral_Ioi]
  set A₀ : ℝ := 4 / (min σ 1) ^ 2 with hA₀
  have hA₀0 : 0 ≤ A₀ := by positivity
  obtain ⟨C₁, hC₁, hζ⟩ := zeta_line_bound_b hH (by linarith) hbσ hσ1
  have hζξ : ∀ ξ : ℝ, ‖riemannZeta (sB σ ξ)‖ ≤ C₁ * (1 + |2 * π * ξ|) ^ (1 / 16 : ℝ) :=
    fun ξ => by rw [sB_eq]; exact hζ _
  have hz0 : ∀ ξ : ℝ, riemannZeta (sB σ ξ) ≠ 0 := fun ξ =>
    SBMGen.zeta_ne_zero hH (by rw [sB_re]; exact hbσ)
  obtain ⟨C₂, hC₂, hsm⟩ := smoothed_inv_zeta_b hH hb₀ hb₁ diffν νpos suppν mass_one
    (κ := 1 / 2) (by norm_num) (by norm_num) (ε := σ - b) (by linarith) (by linarith)
  obtain ⟨C₃, hC₃, hone⟩ := smoothed_mobius_one_b hH hb₀ hb₁ diffν νpos suppν mass_one
    (κ := 1 / 2) (by norm_num) (by norm_num)
  set J₂ : ℝ := ∫ ξ : ℝ, (1 + |2 * π * ξ|) ^ (-(13 / 8 : ℝ)) with hJ₂
  set J₃ : ℝ := ∫ ξ : ℝ, (1 + |2 * π * ξ|) ^ (-(15 / 8 : ℝ)) with hJ₃
  have hJ₂0 : 0 ≤ J₂ := integral_nonneg fun ξ => by positivity
  have hJ₃0 : 0 ≤ J₃ := integral_nonneg fun ξ => by positivity
  refine ⟨2 * (A₀ * (C₁ * C₂) ^ 2 * J₂ + A₀ * (C₁ * C₃) ^ 2 * J₃), by positivity, fun N hN1 => ?_⟩
  have hN0 : 0 < N := by linarith
  have hM : 0 < Mn N := Nat.ceil_pos.mpr (by linarith)
  set e₂ : ℝ := (σ - b) / 2 with he₂
  set e₃ : ℝ := (1 - b) / 2 with he₃
  have hD1 : ‖D ν N 1‖ ≤ C₃ * N ^ (-e₃) := hone N hN1
  refine ⟨Mn N, cN ν 0 N, rfl, sum_cN_θN ν 0 N hM, ?_⟩
  set g : ℝ → ℂ := fun x => 1 - ∑ k, cN ν 0 N k * ((Int.fract (θN N k / x) : ℝ) : ℂ) with hg
  have hfm : ∀ k, Measurable (fun x : ℝ => ((Int.fract (θN N k / x) : ℝ) : ℂ)) := fun k =>
    Complex.measurable_ofReal.comp (measurable_fract.comp (measurable_const.div measurable_id))
  have hgm : Measurable g :=
    measurable_const.sub (Finset.measurable_fun_sum _ fun k _ => measurable_const.mul (hfm k))
  have hgb : ∀ x ∈ Ioc (0 : ℝ) 1, ‖g x‖ ≤ 1 + ∑ k, ‖cN ν 0 N k‖ := fun x _ => by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_one]
    refine add_le_add le_rfl ((norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_))
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (Nyman.norm_fract_le _)
  show ∫ x in Ioc (0 : ℝ) 1, ‖g x‖ ^ 2 * x ^ (2 * σ - 1) ≤ _
  rw [integral_norm_sq_mellin_weighted hgm hgb (by linarith)]
  set mf : ℝ → ℝ := fun ξ => 2 * (
    A₀ * (C₁ * C₂ * N ^ (-e₂)) ^ 2 * (1 + |2 * π * ξ|) ^ (-(13 / 8 : ℝ)) +
    A₀ * (C₁ * (C₃ * N ^ (-e₃))) ^ 2 * (1 + |2 * π * ξ|) ^ (-(15 / 8 : ℝ))) with hmf
  have hpt : ∀ ξ : ℝ, ‖∫ x in Ioc (0 : ℝ) 1, g x * (x : ℂ) ^ (sB σ ξ - 1)‖ ^ 2 ≤ mf ξ := by
    intro ξ
    rw [mellin_nyman (cN ν 0 N) (θN N) (θN_mem N) (sum_cN_θN ν 0 N hM)
      (by rw [sB_re]; exact hσ0) (by rw [sB_re]; exact hσ1), sum_cN_cpow ν suppν hN0 hM]
    simp only [ofReal_zero, add_zero]
    have hzξ := hz0 ξ
    set s := sB σ ξ
    set z := riemannZeta s
    set X₂ : ℂ := z * (D ν N s - z⁻¹)
    set X₃ : ℂ := z * D ν N 1
    have halg : (1 + z * (D ν N 1 - D ν N s)) / s = X₃ / s - X₂ / s := by
      rw [div_sub_div_same]
      congr 1
      simp only [X₂, X₃]
      rw [mul_sub z (D ν N s), mul_inv_cancel₀ hzξ]
      ring
    have hwB : s = wB b (σ - b) (2 * π * ξ) := by
      apply Complex.ext
      · simp [s, sB, wB]
      · simp [s, sB, wB]
    have h2 : ‖D ν N s - z⁻¹‖ ≤ C₂ * N ^ (-e₂) * (1 + |2 * π * ξ|) ^ (1 / 8 : ℝ) := by
      simp only [z]; rw [hwB]; exact hsm N hN1 (2 * π * ξ)
    have hu : 0 < 1 + |2 * π * ξ| := by positivity
    have hX₂ : ‖X₂‖ ≤ C₁ * C₂ * N ^ (-e₂) * (1 + |2 * π * ξ|) ^ (3 / 16 : ℝ) := by
      rw [norm_mul]
      calc ‖z‖ * ‖D ν N s - z⁻¹‖ ≤
            (C₁ * (1 + |2 * π * ξ|) ^ (1 / 16 : ℝ)) *
              (C₂ * N ^ (-e₂) * (1 + |2 * π * ξ|) ^ (1 / 8 : ℝ)) :=
            mul_le_mul (hζξ ξ) h2 (norm_nonneg _) (by positivity)
        _ = C₁ * C₂ * N ^ (-e₂) *
              ((1 + |2 * π * ξ|) ^ (1 / 16 : ℝ) * (1 + |2 * π * ξ|) ^ (1 / 8 : ℝ)) := by ring
        _ = _ := by rw [← Real.rpow_add hu]; norm_num
    have hX₃ : ‖X₃‖ ≤ C₁ * (C₃ * N ^ (-e₃)) * (1 + |2 * π * ξ|) ^ (1 / 16 : ℝ) := by
      rw [norm_mul]
      calc ‖z‖ * ‖D ν N 1‖ ≤ (C₁ * (1 + |2 * π * ξ|) ^ (1 / 16 : ℝ)) * (C₃ * N ^ (-e₃)) :=
            mul_le_mul (hζξ ξ) hD1 (norm_nonneg _) (by positivity)
        _ = _ := by ring
    have b₂ := sq_div_le_B hσ0 hX₂
    have b₃ := sq_div_le_B hσ0 hX₃
    rw [show 2 * (3 / 16 : ℝ) - 2 = -(13 / 8) by norm_num] at b₂
    rw [show 2 * (1 / 16 : ℝ) - 2 = -(15 / 8) by norm_num] at b₃
    rw [halg]
    have hsq : ‖X₃ / s - X₂ / s‖ ^ 2 ≤ 2 * (‖X₂ / s‖ ^ 2 + ‖X₃ / s‖ ^ 2) := by
      have h := norm_sub_le (X₃ / s) (X₂ / s)
      have h0 := norm_nonneg (X₃ / s - X₂ / s)
      nlinarith [sq_nonneg (‖X₃ / s‖ - ‖X₂ / s‖)]
    refine hsq.trans ?_
    simp only [hmf]
    gcongr
  have hw₂ := (integrable_weight (r := 13 / 8) (by norm_num)).const_mul
    (A₀ * (C₁ * C₂ * N ^ (-e₂)) ^ 2)
  have hw₃ := (integrable_weight (r := 15 / 8) (by norm_num)).const_mul
    (A₀ * (C₁ * (C₃ * N ^ (-e₃))) ^ 2)
  have hmint : Integrable mf := (hw₂.add hw₃).const_mul 2
  have hint_m : ∫ ξ, mf ξ = 2 * (A₀ * (C₁ * C₂ * N ^ (-e₂)) ^ 2 * J₂ +
      A₀ * (C₁ * (C₃ * N ^ (-e₃))) ^ 2 * J₃) := by
    have e1 := integral_add hw₂ hw₃
    simp only [hmf]
    rw [integral_const_mul, e1, integral_const_mul, integral_const_mul]
  have hp₂ : (N ^ (-e₂)) ^ 2 = N ^ (-(σ - b)) := sq_rpow_neg_half hN0 _
  have hp₃ : (N ^ (-e₃)) ^ 2 = N ^ (-(1 - b)) := sq_rpow_neg_half hN0 _
  have hp₃₂ : N ^ (-(1 - b)) ≤ N ^ (-(σ - b)) :=
    Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
  have hP : 0 ≤ N ^ (-(σ - b)) := by positivity
  calc (∫ ξ : ℝ, ‖∫ x in Ioc (0 : ℝ) 1, g x * (x : ℂ) ^ (sB σ ξ - 1)‖ ^ 2) ≤ ∫ ξ, mf ξ :=
        integral_mono_of_nonneg (ae_of_all _ fun ξ => by positivity) hmint (ae_of_all _ hpt)
    _ = 2 * (A₀ * (C₁ * C₂) ^ 2 * J₂ * (N ^ (-e₂)) ^ 2 +
          A₀ * (C₁ * C₃) ^ 2 * J₃ * (N ^ (-e₃)) ^ 2) := by rw [hint_m]; ring
    _ ≤ 2 * (A₀ * (C₁ * C₂) ^ 2 * J₂ * N ^ (-(σ - b)) +
          A₀ * (C₁ * C₃) ^ 2 * J₃ * N ^ (-(σ - b))) := by
        rw [hp₂, hp₃]; gcongr
    _ = _ := by ring

/-- **Power rate for weighted Nyman–Beurling approximation.** Given no zeros of ζ right of `b`
(`1/2 ≤ b < 1`) and `b < σ < 1`: for every `M ≥ 1` there are `c : Fin M → ℂ` with `∑ c_k/(k+1) = 0` and
`∫₀¹ |1 − ∑_{k<M} c_k {1/((k+1)x)}|² x^{2σ−1} dx ≤ C M^{−(σ−b)}`. -/
theorem nymanWeighted_rate {b : ℝ} (hH : ZeroFreeRight b) (hb₀ : 1 / 2 ≤ b) (hb₁ : b < 1)
    {σ : ℝ} (hbσ : b < σ) (hσ1 : σ < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ M : ℕ, 1 ≤ M → ∃ c : Fin M → ℂ,
      ∑ k : Fin M, c k * ((1 / ((k : ℝ) + 1) : ℝ) : ℂ) = 0 ∧
      ∫ x in Ioc (0 : ℝ) 1,
        ‖1 - ∑ k : Fin M, c k * ((Int.fract ((1 / ((k : ℝ) + 1)) / x) : ℝ) : ℂ)‖ ^ 2 *
          x ^ (2 * σ - 1) ≤ C * (M : ℝ) ^ (-(σ - b)) := by
  obtain ⟨C, hC0, hC⟩ := nymanWeighted_rate_N hH hb₀ hb₁ hbσ hσ1
  have hσ0 : 0 < σ := by linarith
  have hδ0 : 0 < σ - b := by linarith
  have hδ1 : σ - b < 1 := by linarith
  refine ⟨max (C * 3 ^ (σ - b)) (1 / σ), le_max_of_le_right (by positivity), fun M hM => ?_⟩
  have hM0 : (0 : ℝ) < M := by exact_mod_cast hM
  rcases le_or_gt 3 M with h3 | h3
  · have hN1 : (1 : ℝ) ≤ M / 3 := by
      rw [le_div_iff₀ (by norm_num)]; exact_mod_cast (by omega : 1 * 3 ≤ M)
    obtain ⟨n, c, hn, hsum, hint⟩ := hC (M / 3) hN1
    have hnM : n = M := by
      rw [hn, Mn, show 3 * ((M : ℝ) / 3) = M by ring, Nat.ceil_natCast]
    subst hnM
    refine ⟨c, hsum, hint.trans ?_⟩
    rw [Real.div_rpow hM0.le (by norm_num), Real.rpow_neg (by positivity),
      Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 3)]
    have hn0 : 0 < (n : ℝ) ^ (σ - b) := by positivity
    have h3p : 0 < (3 : ℝ) ^ (σ - b) := by positivity
    have heq : C * (((n : ℝ) ^ (σ - b))⁻¹ / ((3 : ℝ) ^ (σ - b))⁻¹) =
        C * 3 ^ (σ - b) * ((n : ℝ) ^ (σ - b))⁻¹ := by
      field_simp
    rw [heq]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  · refine ⟨0, by simp, ?_⟩
    have hint : ∫ x in Ioc (0 : ℝ) 1, ‖1 - ∑ k : Fin M, (0 : Fin M → ℂ) k *
        ((Int.fract ((1 / ((k : ℝ) + 1)) / x) : ℝ) : ℂ)‖ ^ 2 * x ^ (2 * σ - 1) = 1 / (2 * σ) := by
      simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, sub_zero, norm_one, one_pow,
        one_mul]
      rw [← intervalIntegral.integral_of_le zero_le_one,
        integral_rpow (Or.inl (by linarith))]
      rw [show 2 * σ - 1 + 1 = 2 * σ by ring, Real.one_rpow,
        Real.zero_rpow (by linarith)]
      ring
    rw [hint]
    have hMle : (M : ℝ) ≤ 2 := by exact_mod_cast (by omega : M ≤ 2)
    have hMp : (M : ℝ) ^ (-(σ - b)) ≥ 1 / 2 := by
      have h1 : (2 : ℝ) ^ (-(σ - b)) ≤ (M : ℝ) ^ (-(σ - b)) :=
        Real.rpow_le_rpow_of_nonpos hM0 hMle (by linarith)
      have h2 : (2 : ℝ) ^ (-(1 : ℝ)) ≤ (2 : ℝ) ^ (-(σ - b)) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      have h3 : (2 : ℝ) ^ (-(1 : ℝ)) = 1 / 2 := by rw [Real.rpow_neg_one]; norm_num
      rw [h3] at h2
      linarith
    calc 1 / (2 * σ) = (1 / σ) * (1 / 2) := by field_simp
      _ ≤ max (C * 3 ^ (σ - b)) (1 / σ) * (M : ℝ) ^ (-(σ - b)) :=
          mul_le_mul (le_max_right _ _) hMp (by norm_num) (by positivity)

/-- The rate gives back weighted density (`NymanB.NymanWeighted σ`): `C M^{−(σ−b)} → 0`. -/
theorem nymanWeighted_of_rate {b : ℝ} (hH : ZeroFreeRight b) (hb₀ : 1 / 2 ≤ b) (hb₁ : b < 1)
    {σ : ℝ} (hbσ : b < σ) (hσ1 : σ < 1) : NymanWeighted σ := by
  obtain ⟨C, hC0, hC⟩ := nymanWeighted_rate hH hb₀ hb₁ hbσ hσ1
  intro η hη
  have hlim : Tendsto (fun M : ℕ => C * (M : ℝ) ^ (-(σ - b))) atTop (𝓝 0) := by
    have := ((tendsto_rpow_neg_atTop (by linarith : 0 < σ - b)).comp
      tendsto_natCast_atTop_atTop).const_mul C
    simpa using this
  obtain ⟨M, hM1, hM⟩ := ((eventually_ge_atTop 1).and
    (hlim.eventually (gt_mem_nhds hη))).exists
  obtain ⟨c, hsum, hint⟩ := hC M hM1
  exact ⟨M, c, hsum, hint.trans_lt hM⟩

/-- **Power rate on every line `bLiu < σ < 1`**, given Liu's half-plane (`bLiu = 0.874957019420098947`):
squared weighted Nyman distance with `M` dilations `≤ C M^{−(σ − bLiu)}`. -/
theorem nymanWeighted_rate_of_liu (H : QuasiRH.LiuHalfPlane) {σ : ℝ} (hbσ : QuasiRH.bLiu < σ)
    (hσ1 : σ < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ M : ℕ, 1 ≤ M → ∃ c : Fin M → ℂ,
      ∑ k : Fin M, c k * ((1 / ((k : ℝ) + 1) : ℝ) : ℂ) = 0 ∧
      ∫ x in Ioc (0 : ℝ) 1,
        ‖1 - ∑ k : Fin M, c k * ((Int.fract ((1 / ((k : ℝ) + 1)) / x) : ℝ) : ℂ)‖ ^ 2 *
          x ^ (2 * σ - 1) ≤ C * (M : ℝ) ^ (-(σ - QuasiRH.bLiu)) :=
  nymanWeighted_rate (QuasiRH.zeroFreeRight_of_liu H) (by norm_num [QuasiRH.bLiu])
    (by norm_num [QuasiRH.bLiu]) hbσ hσ1

/-- **Power rate on every line `7/8 < σ < 1`**, given the OpenAI quasi-RH half-plane. -/
theorem nymanWeighted_rate_of_oai (H : QuasiRH.OAIQuasiRH) {σ : ℝ} (hbσ : 7 / 8 < σ) (hσ1 : σ < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ M : ℕ, 1 ≤ M → ∃ c : Fin M → ℂ,
      ∑ k : Fin M, c k * ((1 / ((k : ℝ) + 1) : ℝ) : ℂ) = 0 ∧
      ∫ x in Ioc (0 : ℝ) 1,
        ‖1 - ∑ k : Fin M, c k * ((Int.fract ((1 / ((k : ℝ) + 1)) / x) : ℝ) : ℂ)‖ ^ 2 *
          x ^ (2 * σ - 1) ≤ C * (M : ℝ) ^ (-(σ - 7 / 8)) :=
  nymanWeighted_rate (QuasiRH.zeroFreeRight_of_oai H) (by norm_num) (by norm_num) hbσ hσ1

end LeanClassics.NymanRate
