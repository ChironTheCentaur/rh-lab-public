import LeanClassics.LiouvilleRH
import LeanClassics.Landau
import LeanClassics.MoebiusSum

/-!
# `L(x) = o(x)` and `∑ λ(n)/n = 0`

`liouville_isLittleO`: `L(N) = ∑_{n ≤ N} λ(n) = o(N)`. `tendsto_sum_liouville_div`:
`∑_{n ≥ 1} λ(n)/n = 0`, as the limit of the partial sums. Both are the Liouville forms of
`Landau.mertens_isLittleO` (`M(N) = o(N)`) and `MoebiusSum.tendsto_sum_moebius_div`
(`∑ μ(n)/n = 0`), and rest on them.

Proof. `λ = q * μ` with `q` the indicator of the squares (`LiouvilleRH`), so
  `L(N) = ∑_{a ≤ N} q(a) M(⌊N/a⌋)`, `∑_{n ≤ N} λ(n)/n = ∑_{a ≤ N} (q(a)/a) m(⌊N/a⌋)`,
with `m(y) = ∑_{n ≤ y} μ(n)/n`. Each term tends to 0 as `N → ∞` (for `L(N)/N` the `a`-th term is at
most `|q(a)| |M(m)|/m` with `m = ⌊N/a⌋`), and the terms are bounded by `|q(a)|/a` (using
`|M(m)| ≤ m`) and by `B |q(a)|/a` (`|m| ≤ B`), which are summable since `q` lives on the squares.
Tannery's theorem (Mathlib's `tendsto_tsum_of_dominated_convergence`) finishes.
-/

open Filter Topology Asymptotics Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius

noncomputable section

namespace LeanClassics.LiouvilleLandau

open LeanClassics.LiouvilleRH (q q_support liouville_eq summable_square_support icc_eq)

lemma tendsto_div_atTop {a : ℕ} (ha : 1 ≤ a) : Tendsto (fun N : ℕ => N / a) atTop atTop :=
  tendsto_atTop_atTop.mpr fun b => ⟨b * a, fun _ hN => (Nat.le_div_iff_mul_le ha).mpr hN⟩

lemma summable_q : Summable (fun a : ℕ => |(q a : ℝ)| * (a : ℝ) ^ (-1 : ℝ)) :=
  summable_square_support q_support (by norm_num)

lemma abs_q_le (a : ℕ) : |(q a : ℝ)| ≤ 1 := by
  rw [← Int.cast_abs]; exact_mod_cast (q_support a).1

/-- `Mf(m) = ∑_{k ≤ m} μ(k)`. -/
def Mf (m : ℕ) : ℝ := ∑ k ∈ Ioc 0 m, (μ k : ℝ)

/-- `mf(m) = ∑_{k ≤ m} μ(k)/k`. -/
def mf (m : ℕ) : ℝ := ∑ k ∈ Ioc 0 m, (μ k : ℝ) / k

lemma abs_Mf_le (m : ℕ) : |Mf m| ≤ m := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ k ∈ Ioc 0 m, |(μ k : ℝ)| ≤ ∑ k ∈ Ioc 0 m, (1 : ℝ) :=
        sum_le_sum fun k _ => by exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := k)
    _ = m := by simp

lemma liouville_sum_eq (N : ℕ) :
    ∑ n ∈ Ioc 0 N, (liouville n : ℝ) = ∑ a ∈ Ioc 0 N, (q a : ℝ) * Mf (N / a) := by
  have := congrArg (fun z : ℤ => (z : ℝ)) (sum_Ioc_mul_eq_sum_sum q (μ : ArithmeticFunction ℤ) N)
  push_cast at this
  rw [← liouville_eq] at this
  simpa [Mf] using this

/-- `n ↦ f(n)/n` as an arithmetic function. -/
def divN (f : ArithmeticFunction ℤ) : ArithmeticFunction ℝ := ⟨fun n => (f n : ℝ) / n, by simp⟩

lemma divN_apply (f : ArithmeticFunction ℤ) (n : ℕ) : divN f n = (f n : ℝ) / n := rfl

lemma divN_mul (f g : ArithmeticFunction ℤ) : divN (f * g) = divN f * divN g := by
  ext n
  rw [divN_apply, mul_apply, mul_apply]
  push_cast
  rw [sum_div]
  refine sum_congr rfl fun x hx => ?_
  obtain ⟨hx, hn⟩ := Nat.mem_divisorsAntidiagonal.mp hx
  have h1 : (x.1 : ℝ) ≠ 0 := by
    have : x.1 ≠ 0 := fun h => hn (by rw [← hx, h, zero_mul])
    exact_mod_cast this
  have h2 : (x.2 : ℝ) ≠ 0 := by
    have : x.2 ≠ 0 := fun h => hn (by rw [← hx, h, mul_zero])
    exact_mod_cast this
  rw [divN_apply, divN_apply, ← hx]
  push_cast
  field_simp

lemma liouville_div_sum_eq (N : ℕ) :
    ∑ n ∈ Ioc 0 N, (liouville n : ℝ) / n = ∑ a ∈ Ioc 0 N, (q a : ℝ) / a * mf (N / a) := by
  have := sum_Ioc_mul_eq_sum_sum (divN q) (divN (μ : ArithmeticFunction ℤ)) N
  rw [← divN_mul, ← liouville_eq] at this
  simpa [divN_apply, mf] using this

/-- **`L(N) = ∑_{n ≤ N} λ(n) = o(N)`.** -/
theorem liouville_isLittleO :
    (fun N : ℕ => ∑ n ∈ Finset.Icc 1 N, (liouville n : ℝ)) =o[atTop] fun N => (N : ℝ) := by
  have hM : Tendsto (fun m : ℕ => Mf m / m) atTop (𝓝 0) := by
    have h := Landau.mertens_isLittleO.tendsto_div_nhds_zero
    refine h.congr fun m => ?_
    simp only [Mf, icc_eq]
  set F : ℕ → ℕ → ℝ := fun N a => (q a : ℝ) * Mf (N / a) / N with hF
  have hlim : ∀ a : ℕ, Tendsto (F · a) atTop (𝓝 0) := by
    intro a
    rcases Nat.eq_zero_or_pos a with rfl | ha
    · simp [hF]
    have hcomp := hM.comp (tendsto_div_atTop ha)
    have hc' : Tendsto (fun N : ℕ => |Mf (N / a)| / ((N / a : ℕ) : ℝ)) atTop (𝓝 0) := by
      simpa [Function.comp, norm_div, Real.norm_eq_abs] using hcomp.norm
    refine squeeze_zero_norm' ?_ hc'
    · filter_upwards [eventually_ge_atTop a] with N hN
      have hm : 1 ≤ N / a := (Nat.le_div_iff_mul_le ha).mpr (by omega)
      have hm0 : (0 : ℝ) < (N / a : ℕ) := by exact_mod_cast hm
      have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
      have hmN : ((N / a : ℕ) : ℝ) ≤ N := by exact_mod_cast Nat.div_le_self N a
      simp only [hF, norm_div, norm_mul, Real.norm_eq_abs]
      rw [abs_of_pos hN0]
      calc |(q a : ℝ)| * |Mf (N / a)| / N ≤ 1 * |Mf (N / a)| / N := by
            gcongr; exact abs_q_le a
        _ ≤ |Mf (N / a)| / ((N / a : ℕ) : ℝ) := by
            rw [one_mul]; exact div_le_div_of_nonneg_left (abs_nonneg _) hm0 hmN
  have hbound : ∀ᶠ N : ℕ in atTop, ∀ a, ‖F N a‖ ≤ |(q a : ℝ)| * (a : ℝ) ^ (-1 : ℝ) := by
    filter_upwards [eventually_ge_atTop 1] with N hN a
    have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
    rcases Nat.eq_zero_or_pos a with rfl | ha
    · simp [hF]
    have ha0 : (0 : ℝ) < a := by exact_mod_cast ha
    rw [Real.rpow_neg_one, hF, Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos hN0]
    have h1 : |Mf (N / a)| ≤ (N : ℝ) / a :=
      (abs_Mf_le _).trans Nat.cast_div_le
    rw [div_le_iff₀ hN0]
    calc |(q a : ℝ)| * |Mf (N / a)| ≤ |(q a : ℝ)| * ((N : ℝ) / a) :=
          mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
      _ = |(q a : ℝ)| * (a : ℝ)⁻¹ * N := by field_simp
  have hT := tendsto_tsum_of_dominated_convergence summable_q hlim hbound
  simp only [tsum_zero] at hT
  rw [isLittleO_iff_tendsto'
    (Eventually.of_forall fun N hN => by rw [Nat.cast_eq_zero.mp hN]; simp)]
  refine hT.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  rw [tsum_eq_sum (s := Ioc 0 N)]
  · rw [icc_eq, liouville_sum_eq, sum_div]
  · intro a ha
    rw [mem_Ioc, not_and_or] at ha
    rcases ha with ha | ha
    · simp [hF, show a = 0 by omega]
    · simp [hF, Nat.div_eq_of_lt (not_le.mp ha), Mf]

/-- **`∑_{n ≥ 1} λ(n)/n = 0`**, as the limit of the partial sums. -/
theorem tendsto_sum_liouville_div :
    Tendsto (fun N : ℕ => ∑ n ∈ Finset.Icc 1 N, (liouville n : ℝ) / n) atTop (𝓝 0) := by
  have hm : Tendsto mf atTop (𝓝 0) :=
    MoebiusSum.tendsto_sum_moebius_div.congr fun m => by simp only [mf, icc_eq]
  obtain ⟨B, hB⟩ := isBounded_iff_forall_norm_le.mp (Metric.isBounded_range_of_tendsto mf hm)
  have hB' : ∀ m, |mf m| ≤ B := fun m => by
    have := hB (mf m) ⟨m, rfl⟩
    rwa [Real.norm_eq_abs] at this
  set F : ℕ → ℕ → ℝ := fun N a => (q a : ℝ) / a * mf (N / a) with hF
  have hlim : ∀ a : ℕ, Tendsto (F · a) atTop (𝓝 0) := by
    intro a
    rcases Nat.eq_zero_or_pos a with rfl | ha
    · simp [hF]
    have := (hm.comp (tendsto_div_atTop ha)).const_mul ((q a : ℝ) / a)
    simpa [hF] using this
  have hbound : ∀ᶠ N : ℕ in atTop, ∀ a, ‖F N a‖ ≤ B * (|(q a : ℝ)| * (a : ℝ) ^ (-1 : ℝ)) := by
    refine Eventually.of_forall fun N a => ?_
    rcases Nat.eq_zero_or_pos a with rfl | ha
    · simp [hF]
    have ha0 : (0 : ℝ) < a := by exact_mod_cast ha
    rw [Real.rpow_neg_one, hF, Real.norm_eq_abs, abs_mul, abs_div, abs_of_pos ha0]
    calc |(q a : ℝ)| / a * |mf (N / a)| ≤ |(q a : ℝ)| / a * B :=
          mul_le_mul_of_nonneg_left (hB' _) (by positivity)
      _ = B * (|(q a : ℝ)| * (a : ℝ)⁻¹) := by ring
  have hT := tendsto_tsum_of_dominated_convergence (summable_q.mul_left B) hlim hbound
  simp only [tsum_zero] at hT
  refine hT.congr fun N => ?_
  rw [tsum_eq_sum (s := Ioc 0 N)]
  · rw [icc_eq, liouville_div_sum_eq]
  · intro a ha
    rw [mem_Ioc, not_and_or] at ha
    rcases ha with ha | ha
    · simp [hF, show a = 0 by omega]
    · simp [hF, Nat.div_eq_of_lt (not_le.mp ha), mf]

end LeanClassics.LiouvilleLandau
