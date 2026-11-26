/-
Ω-theorems from Hardy's zeros: ψ(x) − x is not O(x^α), and the Mertens function M(n) is not O(n^α),
for any α < 1/2.

Proof. The argument of `PsiCriterion` with one exponent: if ψ(x) − x = O(x^α) with 0 < α < 1, then
−ζ'/ζ − ζ = s · mellin f(−s) continues holomorphically to Re s > α, and comparing analytic orders of
h = (s − 1)ζ(s) and h' at a zero shows ζ has no zeros with Re s > α. For α < 1/2 this contradicts Hardy's
theorem (infinitely many zeros on Re s = 1/2); a smaller α is first raised to 1/4. For M the same
argument runs on Littlewood's identity 1/ζ(s) = s · mellin f(−s), f = 1_{(1,∞)} · M(⌊t⌋).
-/
import LeanClassics.PsiCriterion
import LeanClassics.Hardy
import LeanClassics.MertensCriterion

open Filter Asymptotics Complex ArithmeticFunction
open scoped ArithmeticFunction.vonMangoldt ArithmeticFunction.Moebius LSeries.notation

noncomputable section

namespace LeanClassics.PsiOmega

open LeanClassics.Psi

section
variable {α : ℝ} (hψ : (fun x : ℝ => Chebyshev.psi x - x) =O[atTop] fun x : ℝ => x ^ α)
include hψ

lemma A_isBigO {r : ℝ} (hr : α ≤ r) : (fun n : ℕ => A n) =O[atTop] fun n : ℕ => (n : ℝ) ^ r := by
  have h := hψ.comp_tendsto tendsto_natCast_atTop_atTop
  have h2 : (fun n : ℕ => (n : ℝ) ^ α) =O[atTop] fun n : ℕ => (n : ℝ) ^ r := by
    refine IsBigO.of_bound 1 ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _),
      Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _), one_mul]
    exact Real.rpow_le_rpow_of_exponent_le hn' hr
  simp only [A_eq]
  exact isBigO_ofReal_left.mpr (h.trans h2)

lemma f_isBigO (hα0 : 0 < α) {r : ℝ} (hr : α ≤ r) : f =O[atTop] fun t : ℝ => t ^ r := by
  have h1 : (fun t : ℝ => A ⌊t⌋₊) =O[atTop] fun t : ℝ => t ^ r :=
    ((A_isBigO hψ hr).comp_tendsto tendsto_nat_floor_atTop).trans <|
      isEquivalent_nat_floor.isBigO.rpow (by linarith) (eventually_ge_atTop 0)
  refine (IsBigO.of_bound 1 ?_).trans h1
  filter_upwards [eventually_gt_atTop 1] with t ht
  simp [f, Set.indicator_of_mem (show t ∈ Set.Ioi (1:ℝ) from ht)]

omit hψ in
lemma g_differentiableAt (hα0 : 0 < α) (hψ : (fun x : ℝ => Chebyshev.psi x - x) =O[atTop]
    fun x : ℝ => x ^ α) {s : ℂ} (hs : α < s.re) : DifferentiableAt ℂ g s := by
  have hm : DifferentiableAt ℂ (mellin f) (-s) := by
    refine mellin_differentiableAt_of_isBigO_rpow (a := -((s.re + α) / 2)) (b := -s.re - 1)
      f_locallyIntegrableOn ?_ ?_ (f_bot _) ?_
    · simpa using f_isBigO hψ hα0 (r := (s.re + α) / 2) (by linarith)
    · simp; linarith
    · simp
  exact differentiableAt_id.mul (hm.comp s differentiableAt_id.neg)

omit hψ in
lemma g_eq_LSeries (hα1 : α < 1) (hψ : (fun x : ℝ => Chebyshev.psi x - x) =O[atTop]
    fun x : ℝ => x ^ α) {s : ℂ} (hs : 1 < s.re) : g s = L a s := by
  have hO : (fun n ↦ ∑ k ∈ Finset.Icc 1 n, a k) =O[atTop] fun n : ℕ ↦ (n : ℝ) ^ (1 : ℝ) :=
    A_isBigO hψ hα1.le
  have hS : LSeriesSummable a s :=
    (LSeriesSummable_vonMangoldt hs).sub (LSeriesSummable_one_iff.mpr hs)
  rw [LSeries_eq_mul_integral _ zero_le_one hs hS hO, g, mellin]
  congr 1
  rw [MeasureTheory.setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (s := Set.Ioi 1)
    measurableSet_Ioi (Set.Ioi_subset_Ioi zero_le_one)]
  · refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi (fun t ht => ?_)
    simp only [f, Set.indicator_of_mem ht, one_mul, smul_eq_mul, A]
    rw [mul_comm]; congr 1; ring_nf
  · intro t ht
    have : t ∉ Set.Ioi (1 : ℝ) := ht.2
    simp [f, Set.indicator_of_notMem this]

variable (hα0 : 0 < α) (hα1 : α < 1)
include hα0 hα1

/-- If `ψ(x) − x = O(x^α)` with `0 < α < 1`, ζ has no zeros with `Re s > α` other than possibly 1. -/
theorem riemannZeta_ne_zero_of_lt_re {s : ℂ} (hs : α < s.re) (hs1 : s ≠ 1) :
    riemannZeta s ≠ 0 := by
  set h := riemannZeta₁ with hh
  set U : Set ℂ := {z | α < z.re} with hU
  have hUo : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hUc : Convex ℝ U := convex_halfSpace_re_gt _
  have hgA : AnalyticOnNhd ℂ g U :=
    DifferentiableOn.analyticOnNhd (f := g)
      (fun z hz => (g_differentiableAt hα0 hψ hz).differentiableWithinAt) hUo
  have hhA : ∀ z, AnalyticAt ℂ h z := fun z => differentiable_riemannZeta₁.analyticAt z
  have hh'A : ∀ z, AnalyticAt ℂ (deriv h) z := fun z => (hhA z).deriv
  set Φ : ℂ → ℂ := fun z =>
    (z - 1) * deriv h z - h z + (z - 1) * h z * g z + h z ^ 2 with hΦ
  have hΦA : AnalyticOnNhd ℂ Φ U := fun z hz =>
    ((((analyticAt_id.sub analyticAt_const).mul (hh'A z)).sub (hhA z)).add
      (((analyticAt_id.sub analyticAt_const).mul (hhA z)).mul (hgA z hz))).add ((hhA z).pow 2)
  have hΦ0 : Φ =ᶠ[nhds 2] 0 := by
    have : {z : ℂ | 1 < z.re} ∈ nhds (2 : ℂ) :=
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by simp)
    filter_upwards [this] with z hz
    have hz1 : z ≠ 1 := by rintro rfl; simp at hz
    have hz1' : z - 1 ≠ 0 := sub_ne_zero.mpr hz1
    have hζ : riemannZeta z ≠ 0 := riemannZeta_ne_zero_of_one_lt_re hz
    have hg := g_eq_LSeries hα1 hψ hz
    rw [LSeries_a hz] at hg
    have hhz : h z = (z - 1) * riemannZeta z := by
      show riemannZeta₁ z = _
      rw [riemannZeta_eq_inv_sub_mul hz1]; field_simp
    have hd := deriv_riemannZeta_eq hz1
    have key1 : (z - 1) * deriv h z - h z = (z - 1) ^ 2 * deriv riemannZeta z := by
      rw [hd]; field_simp; rfl
    have key2 : riemannZeta z * g z = -deriv riemannZeta z - riemannZeta z ^ 2 := by
      rw [hg]; field_simp
    simp only [hΦ, Pi.zero_apply]
    linear_combination key1 + (z - 1) ^ 2 * key2 + ((z - 1) * g z + h z + (z - 1) * riemannZeta z) * hhz
  have hEq := hΦA.eqOn_zero_of_preconnected_of_eventuallyEq_zero
    hUc.isPreconnected (show (2:ℂ) ∈ U by simp [hU]; linarith) hΦ0
  intro hz
  have hρ : h s = 0 := by
    rw [riemannZeta_eq_inv_sub_mul hs1] at hz
    simpa [sub_ne_zero.mpr hs1] using hz
  -- local identity (z − 1)·h' = h·k near s
  set k : ℂ → ℂ := fun z => 1 - (z - 1) * g z - h z with hk
  have hloc : (fun z => (z - 1)) * deriv h =ᶠ[nhds s] h * k := by
    filter_upwards [hUo.mem_nhds hs] with z hz
    have := hEq hz
    simp only [hΦ, Pi.zero_apply] at this
    simp only [Pi.mul_apply, hk]
    linear_combination this
  have hkA : AnalyticAt ℂ k s :=
    (analyticAt_const.sub ((analyticAt_id.sub analyticAt_const).mul (hgA s hs))).sub (hhA s)
  have hlinA : AnalyticAt ℂ (fun z : ℂ => z - 1) s := by fun_prop
  have hord := analyticOrderAt_congr hloc
  rw [analyticOrderAt_mul hlinA (hh'A s),
    analyticOrderAt_mul (hhA s) hkA] at hord
  have hlin : analyticOrderAt (fun z : ℂ => z - 1) s = 0 :=
    hlinA.analyticOrderAt_eq_zero.mpr (sub_ne_zero.mpr hs1)
  rw [hlin, zero_add] at hord
  have hder := (hhA s).analyticOrderAt_deriv_add_one
  simp only [hρ, sub_zero] at hder
  have hfin : analyticOrderAt h s ≠ ⊤ := by
    refine (AnalyticOnNhd.analyticOrderAt_ne_top_of_isPreconnected (x := 1) (U := Set.univ)
      (fun z _ => hhA z) isPreconnected_univ trivial trivial ?_)
    rw [(hhA 1).analyticOrderAt_eq_zero.mpr (by simp [hh])]
    simp
  have hfin' : analyticOrderAt (deriv h) s ≠ ⊤ := by
    intro htop; rw [htop] at hder; simp at hder; exact hfin hder.symm
  have : analyticOrderAt (deriv h) s + 1 ≤ analyticOrderAt (deriv h) s := by
    calc analyticOrderAt (deriv h) s + 1 = analyticOrderAt h s := hder
      _ ≤ analyticOrderAt h s + analyticOrderAt k s := le_self_add
      _ = analyticOrderAt (deriv h) s := hord.symm
  exact absurd this (not_le.mpr (ENat.lt_add_one_iff hfin' |>.mpr le_rfl))

end

/-- **`ψ(x) − x` is not `O(x^α)` for any `α < 1/2`** (Landau; Schmidt 1903 for the Ω± form). -/
theorem psi_sub_not_isBigO {α : ℝ} (hα : α < 1 / 2) :
    ¬ (fun x : ℝ => Chebyshev.psi x - x) =O[atTop] fun x : ℝ => x ^ α := by
  intro hψ
  set β := max α (1 / 4) with hβ
  have hβ0 : 0 < β := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  have hβ2 : β < 1 / 2 := max_lt hα (by norm_num)
  have hψβ : (fun x : ℝ => Chebyshev.psi x - x) =O[atTop] fun x : ℝ => x ^ β := by
    refine hψ.trans (IsBigO.of_bound 1 ?_)
    filter_upwards [eventually_ge_atTop 1] with x hx
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _),
      Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _), one_mul]
    exact Real.rpow_le_rpow_of_exponent_le hx (le_max_left _ _)
  obtain ⟨ρ, hρ0, hρre⟩ := riemannZeta_zeros_on_critical_line_infinite.nonempty
  have hρ1 : ρ ≠ 1 := by rintro rfl; norm_num at hρre
  exact riemannZeta_ne_zero_of_lt_re hψβ hβ0 (by linarith) (by rw [hρre]; exact hβ2) hρ1 hρ0

end LeanClassics.PsiOmega

namespace LeanClassics.MertensOmega

open LeanClassics.Mertens

section
variable {α : ℝ} (hM : (fun n : ℕ => M n) =O[atTop] fun n : ℕ => (n : ℝ) ^ α)
include hM

lemma M_isBigO {r : ℝ} (hr : α ≤ r) : (fun n : ℕ => M n) =O[atTop] fun n : ℕ => (n : ℝ) ^ r := by
  refine hM.trans (IsBigO.of_bound 1 ?_)
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _),
    Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _), one_mul]
  exact Real.rpow_le_rpow_of_exponent_le hn' hr

lemma f_isBigO (hα0 : 0 < α) {r : ℝ} (hr : α ≤ r) : f =O[atTop] fun t : ℝ => t ^ r := by
  have h1 : (fun t : ℝ => M ⌊t⌋₊) =O[atTop] fun t : ℝ => t ^ r :=
    ((M_isBigO hM hr).comp_tendsto tendsto_nat_floor_atTop).trans <|
      isEquivalent_nat_floor.isBigO.rpow (by linarith) (eventually_ge_atTop 0)
  refine (IsBigO.of_bound 1 ?_).trans h1
  filter_upwards [eventually_gt_atTop 1] with t ht
  simp [f, Set.indicator_of_mem (show t ∈ Set.Ioi (1:ℝ) from ht)]

lemma g_differentiableAt (hα0 : 0 < α) {s : ℂ} (hs : α < s.re) : DifferentiableAt ℂ g s := by
  have hm : DifferentiableAt ℂ (mellin f) (-s) := by
    refine mellin_differentiableAt_of_isBigO_rpow (a := -((s.re + α) / 2)) (b := -s.re - 1)
      f_locallyIntegrableOn ?_ ?_ (f_bot _) ?_
    · simpa using f_isBigO hM hα0 (r := (s.re + α) / 2) (by linarith)
    · simp; linarith
    · simp
  exact differentiableAt_id.mul (hm.comp s differentiableAt_id.neg)

lemma g_eq_LSeries (hα1 : α < 1) {s : ℂ} (hs : 1 < s.re) : g s = L ↗μ s := by
  have hO : (fun n ↦ ∑ k ∈ Finset.Icc 1 n, (↗μ : ℕ → ℂ) k) =O[atTop]
      fun n : ℕ ↦ (n : ℝ) ^ (1 : ℝ) := by
    simpa [M] using M_isBigO hM hα1.le
  rw [LSeries_eq_mul_integral _ zero_le_one hs
    (ArithmeticFunction.LSeriesSummable_moebius_iff.mpr hs) hO, g, mellin]
  congr 1
  rw [MeasureTheory.setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (s := Set.Ioi 1)
    measurableSet_Ioi (Set.Ioi_subset_Ioi zero_le_one)]
  · refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi (fun t ht => ?_)
    simp only [f, Set.indicator_of_mem ht, one_mul, smul_eq_mul, M]
    rw [mul_comm]; congr 1; ring_nf
  · intro t ht
    have : t ∉ Set.Ioi (1 : ℝ) := ht.2
    simp [f, Set.indicator_of_notMem this]

/-- If `M(n) = O(n^α)` with `0 < α < 1`, ζ has no zeros with `Re s > α`. -/
theorem riemannZeta_ne_zero_of_lt_re (hα0 : 0 < α) (hα1 : α < 1) {s : ℂ} (hs : α < s.re) :
    riemannZeta s ≠ 0 := by
  rcases eq_or_ne s 1 with rfl | hs1
  · exact riemannZeta_one_ne_zero
  set U : Set ℂ := {z | α < z.re} with hU
  have hUo : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hUc : Convex ℝ U := convex_halfSpace_re_gt _
  set Φ : ℂ → ℂ := fun z => riemannZeta₁ z * g z - (z - 1) with hΦ
  have hΦd : DifferentiableOn ℂ Φ U := fun z hz =>
    ((differentiable_riemannZeta₁ z).mul (g_differentiableAt hM hα0 hz)
      |>.sub (differentiableAt_id.sub_const 1)).differentiableWithinAt
  have hΦ0 : Φ =ᶠ[nhds 2] 0 := by
    have : {z : ℂ | 1 < z.re} ∈ nhds (2 : ℂ) :=
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by simp)
    filter_upwards [this] with z hz
    have hz1 : z ≠ 1 := by rintro rfl; simp at hz
    have h1 := LSeries_zeta_mul_Lseries_moebius hz
    rw [LSeries_zeta_eq_riemannZeta hz] at h1
    simp only [hΦ, Pi.zero_apply, g_eq_LSeries hM hα1 hz]
    rw [riemannZeta_eq_inv_sub_mul hz1] at h1
    have hz1' : z - 1 ≠ 0 := sub_ne_zero.mpr hz1
    field_simp at h1
    linear_combination h1
  have hEq := (hΦd.analyticOnNhd hUo).eqOn_zero_of_preconnected_of_eventuallyEq_zero
    hUc.isPreconnected (show (2:ℂ) ∈ U by simp [hU]; linarith) hΦ0
  intro hz
  have h := hEq hs
  have hz₁ : riemannZeta₁ s = 0 := by
    rw [riemannZeta_eq_inv_sub_mul hs1] at hz
    simpa [sub_ne_zero.mpr hs1] using hz
  simp only [hΦ, hz₁, zero_mul, zero_sub, Pi.zero_apply, neg_eq_zero] at h
  exact hs1 (sub_eq_zero.mp h)

end

/-- **The Mertens function is not `O(n^α)` for any `α < 1/2`.** -/
theorem mertens_not_isBigO {α : ℝ} (hα : α < 1 / 2) :
    ¬ (fun n : ℕ => ∑ k ∈ Finset.Icc 1 n, (μ k : ℂ)) =O[atTop] fun n : ℕ => (n : ℝ) ^ α := by
  intro hM
  set β := max α (1 / 4) with hβ
  have hβ0 : 0 < β := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  have hβ2 : β < 1 / 2 := max_lt hα (by norm_num)
  have hMβ : (fun n : ℕ => M n) =O[atTop] fun n : ℕ => (n : ℝ) ^ β :=
    M_isBigO (α := α) hM (le_max_left _ _)
  obtain ⟨ρ, hρ0, hρre⟩ := riemannZeta_zeros_on_critical_line_infinite.nonempty
  exact riemannZeta_ne_zero_of_lt_re hMβ hβ0 (by linarith) (by rw [hρre]; exact hβ2) hρ0

end LeanClassics.MertensOmega
