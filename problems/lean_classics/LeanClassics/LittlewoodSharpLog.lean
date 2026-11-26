/-
# Littlewood's sharp constants on the 1-line, part 2: `log |ζ(1 + it)|` as a short prime sum

`log_norm_zeta_approx`: under RH, with `ν`, `a`, `σ₀` as in `LittlewoodSharp.perron_error`,
`X = (log t)^a`, `w(n) = Smooth1 ν (1/2) (n/X)` and `B = ⌈2X⌉`,
`|log |ζ(1 + it)| − Re ∑_{n < B} Λ(n) w(n) / (log n · n^{1+it})| ≤ K (log t)^{−κ} + K / log(X/2)`
for `t ≥ T`, `κ = a(1 − σ₀) − 1 > 0`. Both error terms tend to `0`.

Proof. `φ(σ) = log |ζ(σ + it)| − Re P(σ)`, `P(σ) = ∑_{n<B} Λ(n) w(n) n^{−σ−it}/log n`, has
`φ' = Re(A − F)`, `A(σ) = ∑_{n<B} Λ(n) w(n) n^{−σ−it}`, `F = −ζ'/ζ`. On `[1, 2]`,
`|A − F| ≤ K (log t)^{−κ}` (`perron_error`). On `[2, ∞)`, `F − A = ∑ Λ(n)(1 − w(n)) n^{−σ−it}` and
`w(n) = 1` for `n ≤ X/2`, so `|F − A| ≤ K₂ (X/2)^{2−σ}`, `K₂ = ∑ Λ(n)/n²`, whose integral over
`[2, ∞)` is `K₂/log(X/2)`. Finally `φ(U) → 0` as `U → ∞` (`ζ(U + it) → 1`, each `n^{−U} → 0`).
-/
import LeanClassics.LittlewoodSharpContour

open Complex Real Set Filter Topology
open scoped ArithmeticFunction.vonMangoldt

noncomputable section

namespace LeanClassics.LittlewoodSharp

open LittlewoodOne

/-! ### 1. A two-sided monotonicity bound -/

/-- If `|φ'| ≤ b = P'` on `[α, β]`, then `|φ β − φ α| ≤ P β − P α`. -/
lemma abs_sub_le_of_deriv {φ φ' P b : ℝ → ℝ} {α β : ℝ} (hαβ : α ≤ β)
    (hφ : ∀ x ∈ Icc α β, HasDerivAt φ (φ' x) x) (hP : ∀ x ∈ Icc α β, HasDerivAt P (b x) x)
    (hb : ∀ x ∈ Icc α β, |φ' x| ≤ b x) : |φ β - φ α| ≤ P β - P α := by
  have hα : α ∈ Icc α β := ⟨le_rfl, hαβ⟩
  have hβ : β ∈ Icc α β := ⟨hαβ, le_rfl⟩
  have hmono : MonotoneOn (fun x => φ x + P x) (Icc α β) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    · exact fun x hx => ((hφ x hx).fun_add (hP x hx)).continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      exact ((hφ x (Ioo_subset_Icc_self hx)).fun_add
        (hP x (Ioo_subset_Icc_self hx))).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      rw [((hφ x (Ioo_subset_Icc_self hx)).fun_add (hP x (Ioo_subset_Icc_self hx))).deriv]
      linarith [(abs_le.mp (hb x (Ioo_subset_Icc_self hx))).1]
  have hanti : AntitoneOn (fun x => φ x - P x) (Icc α β) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
    · exact fun x hx => ((hφ x hx).fun_sub (hP x hx)).continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      exact ((hφ x (Ioo_subset_Icc_self hx)).fun_sub
        (hP x (Ioo_subset_Icc_self hx))).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      rw [((hφ x (Ioo_subset_Icc_self hx)).fun_sub (hP x (Ioo_subset_Icc_self hx))).deriv]
      linarith [(abs_le.mp (hb x (Ioo_subset_Icc_self hx))).2]
  have hm := hmono hα hβ hαβ
  have ha := hanti hα hβ hαβ
  simp only at hm ha
  rw [abs_le]; constructor <;> linarith

/-! ### 2. Derivatives in `σ` -/

lemma ne_one_of_im {t : ℝ} (ht : t ≠ 0) (x : ℝ) : (x : ℂ) + t * I ≠ 1 := by
  intro h; have := congrArg Complex.im h; simp at this; exact ht this

/-- `d/dσ log |ζ(σ + it)| = Re (ζ'/ζ)(σ + it)` for `σ ≥ 1`, `t ≠ 0`. -/
lemma hasDerivAt_log_norm_zeta {t : ℝ} (ht : t ≠ 0) {x : ℝ} (hx : 1 ≤ x) :
    HasDerivAt (fun x : ℝ => Real.log ‖riemannZeta ((x : ℂ) + t * I)‖)
      (deriv riemannZeta ((x : ℂ) + t * I) / riemannZeta ((x : ℂ) + t * I)).re x := by
  set p : ℝ → ℂ := fun x => riemannZeta ((x : ℂ) + t * I) with hp
  have hpx : p x ≠ 0 := riemannZeta_ne_zero_of_one_le_re (by simpa using hx)
  have hpd : HasDerivAt p (deriv riemannZeta ((x : ℂ) + t * I)) x := by
    have h := ((differentiableAt_riemannZeta (ne_one_of_im ht x)).hasDerivAt.comp (x : ℂ)
      ((hasDerivAt_id (x : ℂ)).add_const (t * I)))
    simp only [mul_one] at h
    exact h.comp_ofReal
  have hre : (2 * inner ℝ (p x) (deriv riemannZeta ((x : ℂ) + t * I))) / ‖p x‖ ^ 2 / 2 =
      (deriv riemannZeta ((x : ℂ) + t * I) / riemannZeta ((x : ℂ) + t * I)).re := by
    set z : ℂ := (x : ℂ) + t * I
    have hd : deriv riemannZeta z = p x * (deriv riemannZeta z / riemannZeta z) := by
      have : p x = riemannZeta z := rfl
      rw [this, mul_div_cancel₀ _ (this ▸ hpx)]
    conv_lhs => rw [hd, Complex.inner]
    have e : (p x * (deriv riemannZeta z / riemannZeta z) * (starRingEnd ℂ) (p x)).re
        = ‖p x‖ ^ 2 * (deriv riemannZeta z / riemannZeta z).re := by
      rw [mul_comm (p x) (deriv riemannZeta z / riemannZeta z), mul_assoc, Complex.mul_conj,
        Complex.re_mul_ofReal, mul_comm, Complex.sq_norm]
    rw [e]
    have hn : 0 < ‖p x‖ ^ 2 := by have := norm_pos_iff.mpr hpx; positivity
    generalize (deriv riemannZeta z / riemannZeta z).re = r
    field_simp
  have hsq := hpd.norm_sq
  have hl := (hsq.log (pow_ne_zero 2 (norm_ne_zero_iff.mpr hpx))).div_const 2
  rw [hre] at hl
  refine hl.congr_of_eventuallyEq (Eventually.of_forall fun y => ?_)
  simp only [hp, Real.log_pow]; push_cast; ring

/-- `d/dσ n^{−(σ + it)} = −log n · n^{−(σ + it)}`. -/
lemma hasDerivAt_cpow_neg (t : ℝ) {n : ℕ} (hn : n ≠ 0) (x : ℝ) :
    HasDerivAt (fun x : ℝ => (n : ℂ) ^ (-((x : ℂ) + t * I)))
      (-((Real.log n : ℂ) * (n : ℂ) ^ (-((x : ℂ) + t * I)))) x := by
  have h0 := ((hasDerivAt_id x).ofReal_comp.add_const (t * I)).fun_neg
  have hz : HasDerivAt (fun x : ℝ => -((x : ℂ) + t * I)) (-1) x := h0.congr_deriv (by simp)
  have hc : HasDerivAt (fun z : ℂ => (n : ℂ) ^ z)
      ((n : ℂ) ^ (-((x : ℂ) + t * I)) * Complex.log n) (-((x : ℂ) + t * I)) :=
    (hasStrictDerivAt_const_cpow (Or.inl (by exact_mod_cast hn))).hasDerivAt
  have h := hc.comp x hz
  refine h.congr_deriv ?_
  rw [← Complex.natCast_log]; ring

/-- The coefficient `Λ(n) w(n)/log n` (zero for `n ≤ 1`). -/
def coef (w : ℕ → ℝ) (n : ℕ) : ℝ := Λ n / Real.log n * w n

/-- `P(σ) = ∑_{n<B} coef(n) n^{−σ−it}`. -/
def Psum (w : ℕ → ℝ) (B : ℕ) (t x : ℝ) : ℂ :=
  ∑ n ∈ Finset.range B, (coef w n : ℂ) * (n : ℂ) ^ (-((x : ℂ) + t * I))

/-- `A(σ) = ∑_{n<B} Λ(n) w(n) n^{−σ−it}`, as in `perron_error` (factor order as there). -/
def Asum (w : ℕ → ℝ) (B : ℕ) (t x : ℝ) : ℂ :=
  ∑ n ∈ Finset.range B, (Λ n : ℂ) * (n : ℂ) ^ (-((x : ℂ) + t * I)) * (w n : ℂ)

lemma hasDerivAt_Psum (w : ℕ → ℝ) (B : ℕ) (t x : ℝ) :
    HasDerivAt (fun x => Psum w B t x) (-Asum w B t x) x := by
  unfold Psum Asum
  rw [← Finset.sum_neg_distrib]
  refine HasDerivAt.fun_sum fun n _ => ?_
  rcases Nat.lt_or_ge n 2 with hn | hn
  · have hΛ : Λ n = 0 := by interval_cases n <;> simp
    simp only [coef, hΛ, zero_div, zero_mul, Complex.ofReal_zero, neg_zero]
    exact hasDerivAt_const _ _
  · have hn0 : n ≠ 0 := by omega
    have hlog : Real.log n ≠ 0 := (Real.log_pos (by exact_mod_cast (by omega : 1 < n))).ne'
    refine ((hasDerivAt_cpow_neg t hn0 x).const_mul (coef w n : ℂ)).congr_deriv ?_
    have hlogC : Complex.log (n : ℂ) ≠ 0 := by
      rw [← Complex.natCast_log]; exact_mod_cast hlog
    simp only [coef]; push_cast
    field_simp

lemma hasDerivAt_re {f : ℝ → ℂ} {f' : ℂ} {x : ℝ} (h : HasDerivAt f f' x) :
    HasDerivAt (fun x => (f x).re) f'.re x := by
  exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt x h

/-! ### 3. The tail `σ ≥ 2` -/

/-- `|ζ(s) − 1| ≤ 2^{2−σ}(π²/6 − 1)` for `σ = Re s ≥ 2`. -/
lemma norm_zeta_sub_one_le' {s : ℂ} (hs : 2 ≤ s.re) :
    ‖riemannZeta s - 1‖ ≤ (2 : ℝ) ^ (2 - s.re) * (Real.pi ^ 2 / 6 - 1) := by
  have hs1 : 1 < s.re := by linarith
  have hsum2 := RHLindelof.summable_one_div_rpow (σ := 2) (by norm_num)
  have hle0 : ∀ n : ℕ, ‖1 / ((n : ℂ) + 1) ^ s‖ ≤ 1 / ((n : ℝ) + 1) ^ (2 : ℝ) := fun n => by
    rw [RHLindelof.norm_one_div_cpow]
    gcongr
    · exact le_add_of_nonneg_left (Nat.cast_nonneg n)
  have hsC : Summable (fun n : ℕ => 1 / ((n : ℂ) + 1) ^ s) :=
    Summable.of_norm (hsum2.of_nonneg_of_le (fun _ => norm_nonneg _) hle0)
  rw [zeta_eq_tsum_one_div_nat_add_one_cpow hs1, hsC.tsum_eq_zero_add]
  simp only [Nat.cast_zero, zero_add, one_cpow, div_one, add_sub_cancel_left]
  have hle' : ∀ n : ℕ, ‖1 / ((((n + 1 : ℕ) : ℂ)) + 1) ^ s‖ ≤
      (2 : ℝ) ^ (2 - s.re) * (1 / (((n + 1 : ℕ) : ℝ) + 1) ^ (2 : ℝ)) := by
    intro n
    rw [RHLindelof.norm_one_div_cpow]
    set m : ℝ := ((n + 1 : ℕ) : ℝ) + 1 with hm
    have hm2 : 2 ≤ m := by rw [hm]; push_cast; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    have hm0 : 0 < m := by linarith
    have e : 1 / m ^ s.re = m ^ (2 - s.re) * (1 / m ^ (2 : ℝ)) := by
      rw [Real.rpow_sub hm0]; field_simp
    rw [e]
    exact mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_nonpos (by norm_num) hm2 (by linarith)) (by positivity)
  have hsum2' := ((summable_nat_add_iff 1).mpr hsum2).mul_left ((2 : ℝ) ^ (2 - s.re))
  refine (norm_tsum_le_tsum_norm ((hsum2'.of_nonneg_of_le (fun _ => norm_nonneg _) hle'))).trans ?_
  refine (Summable.tsum_le_tsum hle' (hsum2'.of_nonneg_of_le (fun _ => norm_nonneg _) hle')
    hsum2').trans ?_
  rw [tsum_mul_left]
  refine mul_le_mul_of_nonneg_left (le_of_eq ?_) (by positivity)
  have hz := hasSum_zeta_two
  have h1 : HasSum (fun n : ℕ => (1 : ℝ) / ((n + 1 : ℕ) : ℝ) ^ 2) (Real.pi ^ 2 / 6) := by
    have := (hasSum_nat_add_iff' 1).mpr hz
    simpa using this
  have h2 := (hasSum_nat_add_iff' 1).mpr h1
  simp only [Finset.range_one, Finset.sum_singleton, Nat.cast_add, Nat.cast_one, Nat.cast_zero,
    zero_add, one_pow, div_one] at h2
  rw [← h2.tsum_eq]
  refine tsum_congr fun n => ?_
  push_cast
  rw [Real.rpow_two]

/-- `log |ζ(U + it)| → 0` as `U → ∞`. -/
lemma tendsto_log_norm_zeta (t : ℝ) :
    Tendsto (fun U : ℝ => Real.log ‖riemannZeta ((U : ℂ) + t * I)‖) atTop (𝓝 0) := by
  have h2 : Tendsto (fun U : ℝ => (2 : ℝ) ^ (2 - U) * (Real.pi ^ 2 / 6 - 1)) atTop (𝓝 0) := by
    have : Tendsto (fun U : ℝ => (2 : ℝ) ^ (2 - U)) atTop (𝓝 0) := by
      have h := (tendsto_rpow_atBot_of_base_gt_one 2 (by norm_num)).comp
        (tendsto_atBot_add_const_left atTop 2 tendsto_neg_atTop_atBot)
      refine h.congr fun U => ?_
      simp [Function.comp, sub_eq_add_neg]
    simpa using this.mul_const (Real.pi ^ 2 / 6 - 1)
  have hz : Tendsto (fun U : ℝ => riemannZeta ((U : ℂ) + t * I)) atTop (𝓝 1) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ h2
    filter_upwards [eventually_ge_atTop 2] with U hU
    have := norm_zeta_sub_one_le' (s := (U : ℂ) + t * I) (by simpa using hU)
    simpa using this
  have hn : Tendsto (fun U : ℝ => ‖riemannZeta ((U : ℂ) + t * I)‖) atTop (𝓝 1) := by
    have := (continuous_norm.tendsto (1 : ℂ)).comp hz
    rw [norm_one] at this; exact this
  have := (Real.continuousAt_log (by norm_num : (1 : ℝ) ≠ 0)).tendsto.comp hn
  rw [Real.log_one] at this; exact this

/-- `Re P(U) → 0` as `U → ∞`. -/
lemma tendsto_Psum (w : ℕ → ℝ) (B : ℕ) (t : ℝ) :
    Tendsto (fun U : ℝ => (Psum w B t U).re) atTop (𝓝 0) := by
  have h : Tendsto (fun U : ℝ => Psum w B t U) atTop (𝓝 0) := by
    unfold Psum
    rw [show (0 : ℂ) = ∑ n ∈ Finset.range B, (0 : ℂ) by simp]
    refine tendsto_finsetSum _ fun n _ => ?_
    rcases Nat.lt_or_ge n 2 with hn | hn
    · have hΛ : Λ n = 0 := by interval_cases n <;> simp
      simp [coef, hΛ]
    · rw [tendsto_zero_iff_norm_tendsto_zero]
      have hn0 : 0 < n := by omega
      have hn1 : (1 : ℝ) < n := by exact_mod_cast (by omega : 1 < n)
      have e : ∀ U : ℝ, ‖(coef w n : ℂ) * (n : ℂ) ^ (-((U : ℂ) + t * I))‖ =
          |coef w n| * (n : ℝ) ^ (-U) := by
        intro U
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_natCast_cpow_of_pos hn0]
        simp
      simp_rw [e]
      have h0 : Tendsto (fun U : ℝ => (n : ℝ) ^ (-U)) atTop (𝓝 0) := by
        exact (tendsto_rpow_atBot_of_base_gt_one (n : ℝ) hn1).comp tendsto_neg_atTop_atBot
      simpa using h0.const_mul |coef w n|
  have := (Complex.continuous_re.tendsto 0).comp h
  rw [Complex.zero_re] at this; exact this

open scoped LSeries.notation in
/-- `K₂ = ∑ Λ(n)/n²`. -/
def K₂ : ℝ := ∑' n, ‖LSeries.term (fun n => (Λ n : ℂ)) 2 n‖

lemma K₂_nonneg : 0 ≤ K₂ := tsum_nonneg fun _ => norm_nonneg _

open scoped LSeries.notation in
/-- For `σ ≥ 2`, `|F(σ + it) − A(σ)| ≤ K₂ (X/2)^{2−σ}`: the smoothing is `1` up to `X/2`. -/
lemma F_sub_Asum_tail {ν : ℝ → ℝ} (νpos : ∀ x > 0, 0 ≤ ν x) (suppν : ν.support ⊆ Icc (1 / 2) 2)
    (mass_one : ∫ x in Ioi (0 : ℝ), ν x / x = 1) {X : ℝ} (hX : 4 ≤ X) (t : ℝ) {σ : ℝ}
    (hσ : 2 ≤ σ) :
    ‖F ((σ : ℂ) + t * I) - Asum (fun n : ℕ => Smooth1 ν (1 / 2) (n / X)) ⌈2 * X⌉₊ t σ‖ ≤
      K₂ * (X / 2) ^ (2 - σ) := by
  have hX0 : 0 < X := by linarith
  set s : ℂ := (σ : ℂ) + t * I with hs
  have hsre : s.re = σ := by simp [hs]
  have hs1 : 1 < s.re := by rw [hsre]; linarith
  set w : ℕ → ℝ := fun n => Smooth1 ν (1 / 2) (n / X) with hw
  have hterm : ∀ n : ℕ, LSeries.term (fun n => (Λ n : ℂ)) s n = (Λ n : ℂ) * (n : ℂ) ^ (-s) := by
    intro n
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    rw [LSeries.term_of_ne_zero hn, Complex.cpow_neg, div_eq_mul_inv]
  have hsum1 : Summable fun n : ℕ => (Λ n : ℂ) * (n : ℂ) ^ (-s) := by
    simp_rw [← hterm]; exact ArithmeticFunction.LSeriesSummable_vonMangoldt hs1
  have hF : F s = ∑' n : ℕ, (Λ n : ℂ) * (n : ℂ) ^ (-s) := by
    have e := ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs1
    unfold LSeries at e
    simp_rw [hterm] at e
    rw [e, F, neg_div]
  have hA : Asum w ⌈2 * X⌉₊ t σ = ∑' n : ℕ, (Λ n : ℂ) * (n : ℂ) ^ (-s) * (w n : ℂ) :=
    (tsum_smooth_eq_sum suppν hX0 (fun n => (Λ n : ℂ) * (n : ℂ) ^ (-s))).symm
  have hsum2 : Summable fun n : ℕ => (Λ n : ℂ) * (n : ℂ) ^ (-s) * (w n : ℂ) := by
    refine summable_of_ne_finset_zero (s := Finset.range ⌈2 * X⌉₊) fun n hn => ?_
    rw [Finset.mem_range, not_lt] at hn
    show (Λ n : ℂ) * (n : ℂ) ^ (-s) * ((Smooth1 ν (1 / 2) (n / X) : ℝ) : ℂ) = 0
    rw [smooth_zero suppν hX0 hn]; simp
  rw [hF, hA, ← hsum1.tsum_sub hsum2]
  have hS2 := (ArithmeticFunction.LSeriesSummable_vonMangoldt (s := 2) (by norm_num)).norm
  obtain ⟨c, -, hc, hbelow⟩ := Smooth1Properties_below suppν mass_one
  have hle : ∀ n : ℕ, ‖(Λ n : ℂ) * (n : ℂ) ^ (-s) - (Λ n : ℂ) * (n : ℂ) ^ (-s) * (w n : ℂ)‖ ≤
      ‖LSeries.term (fun n => (Λ n : ℂ)) 2 n‖ * (X / 2) ^ (2 - σ) := by
    intro n
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    have hn0 : 0 < n := Nat.pos_of_ne_zero hn
    have hnR : (0 : ℝ) < n := by exact_mod_cast hn0
    have hnX : (0 : ℝ) < n / X := div_pos hnR hX0
    have hw0 := Smooth1Nonneg νpos hnX (by norm_num : (0 : ℝ) < 1 / 2)
    have hw1 := Smooth1LeOne νpos mass_one (by norm_num : (0 : ℝ) < 1 / 2) hnX
    have e1 : (Λ n : ℂ) * (n : ℂ) ^ (-s) - (Λ n : ℂ) * (n : ℂ) ^ (-s) * (w n : ℂ) =
        (Λ n : ℂ) * (n : ℂ) ^ (-s) * ((1 - w n : ℝ) : ℂ) := by push_cast; ring
    have hΛ := ArithmeticFunction.vonMangoldt_nonneg (n := n)
    have e2 : ‖LSeries.term (fun n => (Λ n : ℂ)) 2 n‖ = Λ n * (n : ℝ) ^ (-2 : ℝ) := by
      rw [LSeries.norm_term_eq, if_neg hn, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hΛ]
      simp [Real.rpow_neg hnR.le, div_eq_mul_inv]
    rw [e1, e2, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
      Complex.norm_natCast_cpow_of_pos hn0, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hΛ,
      Complex.neg_re, hsre]
    by_cases hsmall : (n : ℝ) ≤ X / 2
    · have : w n = 1 := by
        apply hbelow (1 / 2) _ (by norm_num) hnX
        rw [hc]
        have : (n : ℝ) / X ≤ 1 / 2 := by rw [div_le_iff₀ hX0]; linarith
        linarith [Real.log_two_lt_d9]
      rw [this, sub_self, abs_zero, mul_zero]
      positivity
    · push Not at hsmall
      have h1 : |1 - w n| ≤ 1 := by rw [abs_le]; constructor <;> linarith
      have h2 : (n : ℝ) ^ (-σ) ≤ (n : ℝ) ^ (-2 : ℝ) * (X / 2) ^ (2 - σ) := by
        have e : (n : ℝ) ^ (-σ) = (n : ℝ) ^ (-2 : ℝ) * (n : ℝ) ^ (2 - σ) := by
          rw [← Real.rpow_add hnR]; ring_nf
        rw [e]
        exact mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_nonpos (by linarith) hsmall.le (by linarith)) (by positivity)
      have h3 : 0 ≤ (n : ℝ) ^ (-σ) := by positivity
      calc Λ n * (n : ℝ) ^ (-σ) * |1 - w n| ≤ Λ n * (n : ℝ) ^ (-σ) * 1 :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ ≤ Λ n * ((n : ℝ) ^ (-2 : ℝ) * (X / 2) ^ (2 - σ)) := by
            rw [mul_one]; exact mul_le_mul_of_nonneg_left h2 hΛ
        _ = _ := by ring
  have hsumR := hS2.mul_right ((X / 2) ^ (2 - σ))
  refine (norm_tsum_le_tsum_norm (hsumR.of_nonneg_of_le (fun _ => norm_nonneg _) hle)).trans ?_
  refine (Summable.tsum_le_tsum hle (hsumR.of_nonneg_of_le (fun _ => norm_nonneg _) hle)
    hsumR).trans ?_
  rw [tsum_mul_right, K₂]

/-! ### 4. Assembly -/

/-- **Under RH**, `log |ζ(1 + it)| = Re ∑_{n < 2X} Λ(n) w(n)/(log n · n^{1+it}) + o(1)`,
`X = (log t)^a`, with the explicit error `K (log t)^{−κ} + K/log(X/2)`. -/
theorem log_norm_zeta_approx (hRH : RiemannHypothesis) {ν : ℝ → ℝ} (diffν : ContDiff ℝ 1 ν)
    (νpos : ∀ x > 0, 0 ≤ ν x) (suppν : ν.support ⊆ Icc (1 / 2) 2)
    (mass_one : ∫ x in Ioi (0 : ℝ), ν x / x = 1) {a σ₀ : ℝ} (ha : 2 ≤ a) (hσ₀ : 1 / 2 < σ₀)
    (hσ₀' : σ₀ ≤ 3 / 4) (hκ : 1 < a * (1 - σ₀)) :
    ∃ K T : ℝ, 0 ≤ K ∧ 8 ≤ T ∧ ∀ t : ℝ, T ≤ t →
      |Real.log ‖riemannZeta (1 + t * I)‖ -
          (Psum (fun n : ℕ => Smooth1 ν (1 / 2) (n / Real.log t ^ a))
            ⌈2 * Real.log t ^ a⌉₊ t 1).re| ≤
        K * Real.log t ^ (-(a * (1 - σ₀) - 1)) + K / Real.log (Real.log t ^ a / 2) := by
  obtain ⟨Kp, T, hKp, hT8, hper⟩ :=
    perron_error hRH diffν νpos suppν mass_one (by linarith) hσ₀ hσ₀' hκ
  refine ⟨Kp + K₂, T, by linarith [K₂_nonneg], hT8, fun t ht => ?_⟩
  have ht8 : 8 ≤ t := le_trans hT8 ht
  have ht0 : 0 < t := by linarith
  set Lg : ℝ := Real.log t with hLt
  have hL2 : 2 ≤ Lg := by
    rw [hLt, Real.le_log_iff_exp_le ht0]
    have : Real.exp 2 = Real.exp 1 ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
    rw [this]; nlinarith [Real.exp_one_lt_d9, Real.exp_pos 1]
  set X : ℝ := Lg ^ a with hX
  have hX4 : 4 ≤ X := by
    calc (4 : ℝ) = 2 ^ (2 : ℝ) := by norm_num
      _ ≤ Lg ^ (2 : ℝ) := Real.rpow_le_rpow (by norm_num) hL2 (by norm_num)
      _ ≤ Lg ^ a := Real.rpow_le_rpow_of_exponent_le (by linarith) ha
  have hX2 : 1 < X / 2 := by linarith
  have hlX : 0 < Real.log (X / 2) := Real.log_pos hX2
  set w : ℕ → ℝ := fun n => Smooth1 ν (1 / 2) (n / X) with hw
  set B : ℕ := ⌈2 * X⌉₊ with hB
  set κ : ℝ := a * (1 - σ₀) - 1 with hκdef
  set E : ℝ := Kp * Lg ^ (-κ) with hE
  have hE0 : 0 ≤ E := by positivity
  have htne : t ≠ 0 := ht0.ne'
  set φ : ℝ → ℝ := fun x => Real.log ‖riemannZeta ((x : ℂ) + t * I)‖ - (Psum w B t x).re with hφ
  set φ' : ℝ → ℝ := fun x =>
    (deriv riemannZeta ((x : ℂ) + t * I) / riemannZeta ((x : ℂ) + t * I)).re + (Asum w B t x).re
    with hφ'
  have hφd : ∀ x, 1 ≤ x → HasDerivAt φ (φ' x) x := by
    intro x hx
    have := (hasDerivAt_log_norm_zeta htne hx).fun_sub (hasDerivAt_re (hasDerivAt_Psum w B t x))
    refine this.congr_deriv ?_
    simp only [hφ', Complex.neg_re, sub_neg_eq_add]
  have hφb : ∀ x, |φ' x| ≤ ‖F ((x : ℂ) + t * I) - Asum w B t x‖ := by
    intro x
    have e : φ' x = (-(F ((x : ℂ) + t * I) - Asum w B t x)).re := by
      simp only [hφ', F, Complex.neg_re, Complex.sub_re]; ring
    rw [e, ← norm_neg (F _ - _)]
    exact Complex.abs_re_le_norm _
  -- [1, 2]
  have h12 : |φ 2 - φ 1| ≤ E := by
    have := abs_sub_le_of_deriv (φ := φ) (φ' := φ') (P := fun x => E * x) (b := fun _ => E)
      (by norm_num : (1 : ℝ) ≤ 2) (fun x hx => hφd x hx.1)
      (fun x _ => by simpa using (hasDerivAt_id x).const_mul E)
      (fun x hx => (hφb x).trans (by
        have := hper x t hx.1 hx.2 ht
        simpa [Asum, hw, hX, hB] using this))
    have e : E * 2 - E * 1 = E := by ring
    rw [e] at this; exact this
  -- [2, U]
  have h2U : ∀ U : ℝ, 2 ≤ U → |φ U - φ 2| ≤ K₂ / Real.log (X / 2) := by
    intro U hU
    have hPd : ∀ x : ℝ, HasDerivAt (fun x : ℝ => -(K₂ * (X / 2) ^ (2 - x) / Real.log (X / 2)))
        (K₂ * (X / 2) ^ (2 - x)) x := by
      intro x
      have h1 : HasDerivAt (fun x : ℝ => 2 - x) (-1) x := by
        simpa using (hasDerivAt_id x).const_sub 2
      have h2 := (h1.const_rpow (a := X / 2) (by linarith))
      have h3 := ((h2.const_mul K₂).div_const (Real.log (X / 2))).neg
      refine h3.congr_deriv ?_
      field_simp
    have := abs_sub_le_of_deriv (φ := φ) (φ' := φ') hU (fun x hx => hφd x (by linarith [hx.1]))
      (fun x _ => hPd x)
      (fun x hx => (hφb x).trans (F_sub_Asum_tail νpos suppν mass_one hX4 t hx.1))
    refine this.trans ?_
    have hp : 0 ≤ K₂ * (X / 2) ^ (2 - U) / Real.log (X / 2) := by
      have := K₂_nonneg; positivity
    have e : (X / 2) ^ (2 - (2 : ℝ)) = 1 := by simp
    simp only [e, mul_one]
    linarith
  -- the limit U → ∞
  have hlim : Tendsto (fun U : ℝ => E + K₂ / Real.log (X / 2) + |φ U|) atTop
      (𝓝 (E + K₂ / Real.log (X / 2) + 0)) := by
    refine tendsto_const_nhds.add ?_
    have := ((tendsto_log_norm_zeta t).sub (tendsto_Psum w B t)).abs
    simpa [hφ] using this
  have hφ1 : |φ 1| ≤ E + K₂ / Real.log (X / 2) := by
    have := ge_of_tendsto hlim (by
      filter_upwards [eventually_ge_atTop 2] with U hU
      have a1 := h12
      have a2 := h2U U hU
      have t1 : |φ 1 - φ U| ≤ |φ 1 - φ 2| + |φ 2 - φ U| := abs_sub_le _ _ _
      have t2 : |φ 1| ≤ |φ 1 - φ U| + |φ U| := by
        have := abs_add_le (φ 1 - φ U) (φ U); simpa using this
      rw [abs_sub_comm (φ 1) (φ 2), abs_sub_comm (φ 2) (φ U)] at t1
      linarith)
    simpa using this
  have hK2 : K₂ / Real.log (X / 2) ≤ (Kp + K₂) / Real.log (X / 2) :=
    div_le_div_of_nonneg_right (by linarith) hlX.le
  have hE' : E ≤ (Kp + K₂) * Lg ^ (-κ) :=
    mul_le_mul_of_nonneg_right (by linarith [K₂_nonneg]) (by positivity)
  have e1 : φ 1 = Real.log ‖riemannZeta (1 + t * I)‖ - (Psum w B t 1).re := by simp [hφ]
  rw [← e1]
  linarith

end LeanClassics.LittlewoodSharp
