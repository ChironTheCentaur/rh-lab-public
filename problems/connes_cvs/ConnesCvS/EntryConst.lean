import ConnesCvS.EntryTail

/-!
# Chain step L3c, part 3c: certified enclosures of `log`, `log 2`, `log π` and `γ`

* `log_series_bounds`: for `0 ≤ y < 1`, `log((1+y)/(1−y))` lies between the partial sum `S y K` of its odd series and
  `S y K + 2y^(2K+1)/(1 − y²)` (Mathlib's `hasSum_log_sub_log_of_abs_lt_one`, geometric tail). `log_rat_bounds` puts it
  in the form used later: for rational `r ≥ 1`, `log r` between two rationals computed from `y = (r−1)/(r+1)`.
* `gamma_approx`: for `n ≥ 2`, `γ` equals `H_n − 1 + 1/(2(n+1)) + (n − ½)(log(n+1) − log n) − log n` up to
  `(1/(n−1)³ + 1/n³)/24`. This is `tail_trap` (the trapezoidal rule) applied to `f(x) = 1/(x+1) + log x − log(x+1)`, whose
  partial sums telescope to `H_N − log N`, with antiderivative `F(x) = 1 + x log x − x log(x+1) → 0` and
  `|f''(x)| = (3x+1)/(x²(x+1)³) ≤ 3/x⁴`.
-/

open Real Set Filter Topology

namespace ConnesCvS.EntryConst

open EntryTail

/-! ### The odd log series -/

/-- Partial sum of `log((1+y)/(1−y)) = Σ 2 y^(2k+1)/(2k+1)`. -/
noncomputable def S (y : ℝ) (K : ℕ) : ℝ := ∑ k ∈ Finset.range K, (2 : ℝ) * (1 / (2 * k + 1)) * y ^ (2 * k + 1)

/-- The same partial sum over `ℚ`, for kernel evaluation. -/
def Sq (y : ℚ) (K : ℕ) : ℚ := ∑ k ∈ Finset.range K, (2 : ℚ) * (1 / (2 * k + 1)) * y ^ (2 * k + 1)

lemma Sq_cast (y : ℚ) (K : ℕ) : ((Sq y K : ℚ) : ℝ) = S y K := by
  unfold Sq S; push_cast; rfl

theorem log_series_bounds {y : ℝ} (h0 : 0 ≤ y) (h1 : y < 1) (K : ℕ) :
    S y K ≤ Real.log (1 + y) - Real.log (1 - y) ∧
      Real.log (1 + y) - Real.log (1 - y) ≤ S y K + 2 * y ^ (2 * K + 1) / (1 - y ^ 2) := by
  have h := hasSum_log_sub_log_of_abs_lt_one (by rwa [abs_of_nonneg h0])
  have hnn : ∀ k : ℕ, 0 ≤ (2 : ℝ) * (1 / (2 * k + 1)) * y ^ (2 * k + 1) := fun k => by positivity
  refine ⟨sum_le_hasSum (Finset.range K) (fun k _ => hnn k) h, ?_⟩
  have hy2 : y ^ 2 < 1 := by nlinarith
  have hg := (hasSum_geometric_of_lt_one (sq_nonneg y) hy2).mul_left (2 * y ^ (2 * K + 1))
  have ht := (h.summable.hasSum_iff.mpr rfl)
  rw [← h.tsum_eq, ← h.summable.sum_add_tsum_nat_add K]
  unfold S
  have hle : ∑' k : ℕ, (2 : ℝ) * (1 / (2 * ((k + K : ℕ) : ℝ) + 1)) * y ^ (2 * (k + K) + 1) ≤
      2 * y ^ (2 * K + 1) * (1 - y ^ 2)⁻¹ := by
    refine hasSum_le (fun k => ?_) ((summable_nat_add_iff K).mpr h.summable).hasSum hg
    have hc : (1 : ℝ) ≤ 2 * ((k + K : ℕ) : ℝ) + 1 := by have := (Nat.cast_nonneg (α := ℝ) (k + K)); linarith
    have e : y ^ (2 * (k + K) + 1) = y ^ (2 * K + 1) * (y ^ 2) ^ k := by rw [← pow_mul, ← pow_add]; ring_nf
    rw [e]
    have hp : 0 ≤ y ^ (2 * K + 1) * (y ^ 2) ^ k := by positivity
    calc (2 : ℝ) * (1 / (2 * ((k + K : ℕ) : ℝ) + 1)) * (y ^ (2 * K + 1) * (y ^ 2) ^ k)
        ≤ 2 * 1 * (y ^ (2 * K + 1) * (y ^ 2) ^ k) := by
          gcongr; rw [div_le_one (by linarith)]; exact hc
      _ = 2 * y ^ (2 * K + 1) * (y ^ 2) ^ k := by ring
  have := ht
  rw [div_eq_mul_inv]
  linarith

/-- `log r` for rational `r ≥ 1` between two rationals: `y = (r−1)/(r+1)`. -/
theorem log_rat_bounds {r : ℚ} (hr : 1 ≤ r) (K : ℕ) :
    ((Sq ((r - 1) / (r + 1)) K : ℚ) : ℝ) ≤ Real.log r ∧
      Real.log r ≤ ((Sq ((r - 1) / (r + 1)) K +
        2 * ((r - 1) / (r + 1)) ^ (2 * K + 1) / (1 - ((r - 1) / (r + 1)) ^ 2) : ℚ) : ℝ) := by
  have hr0 : (0 : ℚ) < r + 1 := by linarith
  have hy0 : (0 : ℚ) ≤ (r - 1) / (r + 1) := div_nonneg (by linarith) hr0.le
  have hy1 : (r - 1) / (r + 1) < (1 : ℚ) := by rw [div_lt_one hr0]; linarith
  have hy0' : (0 : ℝ) ≤ (((r - 1) / (r + 1) : ℚ) : ℝ) := by exact_mod_cast hy0
  have hy1' : (((r - 1) / (r + 1) : ℚ) : ℝ) < 1 := by exact_mod_cast hy1
  have hb := log_series_bounds hy0' hy1' K
  have hrR : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hlog : Real.log (1 + (((r - 1) / (r + 1) : ℚ) : ℝ)) - Real.log (1 - (((r - 1) / (r + 1) : ℚ) : ℝ)) =
      Real.log r := by
    push_cast
    have h1 : (0 : ℝ) < (r : ℝ) + 1 := by linarith
    rw [← Real.log_div (by have : (0 : ℝ) < 1 + ((r : ℝ) - 1) / (r + 1) := by positivity
                           exact this.ne')
      (by have : (0 : ℝ) < 1 - ((r : ℝ) - 1) / (r + 1) := by rw [sub_pos, div_lt_one h1]; linarith
          exact this.ne')]
    congr 1
    field_simp
    ring
  rw [hlog] at hb
  rw [Sq_cast]
  refine ⟨hb.1, hb.2.trans (le_of_eq ?_)⟩
  push_cast [Sq_cast]
  rfl

/-! ### Euler's constant -/

/-- The summand whose partial sums telescope to `H_N − log N`. -/
noncomputable def fγ (x : ℝ) : ℝ := 1 / (x + 1) + Real.log x - Real.log (x + 1)

/-- Its antiderivative, `→ 0` at infinity. -/
noncomputable def Fγ (x : ℝ) : ℝ := 1 + x * Real.log x - x * Real.log (x + 1)

lemma hasDerivAt_Fγ {x : ℝ} (hx : 0 < x) : HasDerivAt Fγ (fγ x) x := by
  have h1 : (x + 1) ≠ 0 := by linarith
  have hd := (((hasDerivAt_id' x).mul ((hasDerivAt_id' x).log hx.ne')).sub
    ((hasDerivAt_id' x).mul (((hasDerivAt_id' x).add_const 1).log h1))).const_add 1
  refine (hd.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun y => by
    unfold Fγ; simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply]; ring)
  unfold fγ; field_simp; ring

lemma hasDerivAt_fγ {x : ℝ} (hx : 0 < x) :
    HasDerivAt fγ (-1 / (x + 1) ^ 2 + 1 / x - 1 / (x + 1)) x := by
  have h1 : (x + 1) ≠ 0 := by linarith
  have hd := (((hasDerivAt_id' x).add_const 1).inv h1).add (Real.hasDerivAt_log hx.ne') |>.sub
    ((Real.hasDerivAt_log h1).comp x ((hasDerivAt_id' x).add_const 1))
  refine (hd.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun y => by unfold fγ; simp [one_div])
  field_simp

lemma hasDerivAt_fγ1 {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun x => -1 / (x + 1) ^ 2 + 1 / x - 1 / (x + 1)) (-(3 * x + 1) / (x ^ 2 * (x + 1) ^ 3)) x := by
  have h1 : (x + 1) ≠ 0 := by linarith
  have ha := (((hasDerivAt_id' x).add_const 1).pow 2).inv (pow_ne_zero 2 h1)
  have hb := (hasDerivAt_id' x).inv hx.ne'
  have hc := ((hasDerivAt_id' x).add_const 1).inv h1
  have hd := ((ha.const_mul (-1)).add hb).sub hc
  refine (hd.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun y => by simp [div_eq_mul_inv])
  simp only [Pi.pow_apply]; beta_reduce; field_simp; ring

lemma abs_fγ2_le {x : ℝ} (hx : 1 ≤ x) : |-(3 * x + 1) / (x ^ 2 * (x + 1) ^ 3)| ≤ 3 * (1 / x ^ 4) := by
  have hx0 : 0 < x := by linarith
  rw [abs_div, abs_neg, abs_of_pos (by positivity), abs_of_pos (by positivity), div_le_iff₀ (by positivity)]
  rw [show 3 * (1 / x ^ 4) * (x ^ 2 * (x + 1) ^ 3) = 3 * (x + 1) ^ 3 / x ^ 2 by field_simp]
  rw [le_div_iff₀ (by positivity)]
  nlinarith [pow_pos hx0 2, pow_pos hx0 3]

lemma fγ_nat (k : ℕ) (hk : 1 ≤ k) :
    fγ k = ((harmonic (k + 1) : ℚ) : ℝ) - Real.log (k + 1 : ℕ) - (((harmonic k : ℚ) : ℝ) - Real.log k) := by
  rw [harmonic_succ]; unfold fγ; push_cast; ring

lemma partial_fγ {n : ℕ} (hn : 1 ≤ n) (N : ℕ) :
    ∑ j ∈ Finset.range N, fγ ((j + n : ℕ) : ℝ) =
      (((harmonic (N + n) : ℚ) : ℝ) - Real.log (N + n : ℕ)) - (((harmonic n : ℚ) : ℝ) - Real.log n) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih, fγ_nat _ (by omega), show N + 1 + n = N + n + 1 by ring]
    ring

lemma fγ_nonpos_bound {x : ℝ} (hx : 1 ≤ x) : |fγ x| ≤ 1 / x ^ 2 := by
  have hx0 : 0 < x := by linarith
  have e : Real.log x - Real.log (x + 1) = -Real.log (1 + 1 / x) := by
    rw [← Real.log_div hx0.ne' (by linarith), ← Real.log_inv]; congr 1; field_simp
  have hup : Real.log (1 + 1 / x) ≤ 1 / x := by
    have := Real.log_le_sub_one_of_pos (show 0 < 1 + 1 / x by positivity); linarith
  have hlo : 1 / (x + 1) ≤ Real.log (1 + 1 / x) := by
    have h := Real.one_sub_inv_le_log_of_pos (show 0 < 1 + 1 / x by positivity)
    have : 1 - (1 + 1 / x)⁻¹ = 1 / (x + 1) := by field_simp; ring
    linarith
  unfold fγ; rw [add_sub_assoc, e, abs_le]
  have hd : 1 / x - 1 / (x + 1) ≤ 1 / x ^ 2 := by
    rw [div_sub_div _ _ hx0.ne' (by linarith), div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
  have : 0 ≤ 1 / x ^ 2 := by positivity
  constructor <;> linarith

lemma summable_fγ : Summable (fun j : ℕ => fγ j) := by
  refine (summable_nat_add_iff 1).mp ?_
  refine Summable.of_norm_bounded (g := fun j : ℕ => 1 / ((j : ℝ) + 1) ^ 2) ?_ (fun j => ?_)
  · exact (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr one_lt_two) |>.congr
      (fun j => by push_cast; ring)
  · rw [Real.norm_eq_abs]; push_cast
    exact fγ_nonpos_bound (by have := (Nat.cast_nonneg (α := ℝ) j); linarith)

lemma tsum_fγ {n : ℕ} (hn : 1 ≤ n) :
    ∑' j : ℕ, fγ ((j + n : ℕ) : ℝ) = eulerMascheroniConstant - (((harmonic n : ℚ) : ℝ) - Real.log n) := by
  have hs : Summable (fun j : ℕ => fγ ((j + n : ℕ) : ℝ)) := (summable_nat_add_iff n).mpr summable_fγ
  have h1 := hs.hasSum.tendsto_sum_nat
  have h2 : Tendsto (fun N : ℕ => ∑ j ∈ Finset.range N, fγ ((j + n : ℕ) : ℝ)) atTop
      (𝓝 (eulerMascheroniConstant - (((harmonic n : ℚ) : ℝ) - Real.log n))) := by
    have := (tendsto_harmonic_sub_log.comp (tendsto_add_atTop_nat n)).sub_const
      (((harmonic n : ℚ) : ℝ) - Real.log n)
    refine this.congr fun N => ?_
    rw [partial_fγ hn]; rfl
  exact tendsto_nhds_unique h1 h2

lemma tendsto_Fγ : Tendsto Fγ atTop (𝓝 0) := by
  have h := (Real.tendsto_mul_log_one_add_div_atTop 1).const_sub 1
  rw [sub_self] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with x hx
  unfold Fγ
  rw [show 1 + 1 / x = (x + 1) / x by field_simp, Real.log_div (by linarith) hx.ne']
  ring

lemma tail_inv4 {n : ℕ} (hn : 2 ≤ n) : Summable (fun j : ℕ => 1 / ((j + n : ℕ) : ℝ) ^ 4) ∧
    ∑' j : ℕ, 1 / ((j + n : ℕ) : ℝ) ^ 4 ≤ (1 / ((n : ℝ) - 1) ^ 3 + 1 / (n : ℝ) ^ 3) / 6 := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have := tsum_le_of_telescope (a := fun j : ℕ => 1 / ((j + n : ℕ) : ℝ) ^ 4)
    (t := fun j : ℕ => (1 / (((j + n : ℕ) : ℝ) - 1) ^ 3 + 1 / ((j + n : ℕ) : ℝ) ^ 3) / 6)
    (fun j => by positivity)
    (fun j => by
      have hb : (1 : ℝ) < ((j + n : ℕ) : ℝ) := by push_cast; have := (Nat.cast_nonneg (α := ℝ) j); linarith
      have h := inv_pow4_le hb
      have e : (((j + 1 + n : ℕ) : ℝ)) = ((j + n : ℕ) : ℝ) + 1 := by push_cast; ring
      simp only [show j + 1 + n = (j + n) + 1 by ring] at e ⊢
      rw [e, add_sub_cancel_right]
      linarith)
    (by
      have ht : Tendsto (fun j : ℕ => ((j + n : ℕ) : ℝ)) atTop atTop := by
        refine tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat n)
      have h1 : Tendsto (fun j : ℕ => 1 / (((j + n : ℕ) : ℝ) - 1) ^ 3) atTop (𝓝 0) := by
        have := (tendsto_pow_atTop (n := 3) (by norm_num)).comp (tendsto_atTop_add_const_right _ (-1) ht)
        refine this.inv_tendsto_atTop.congr fun j => ?_
        simp only [Pi.inv_apply, Function.comp_apply, one_div]; push_cast; ring
      have h2 : Tendsto (fun j : ℕ => 1 / ((j + n : ℕ) : ℝ) ^ 3) atTop (𝓝 0) := by
        have := (tendsto_pow_atTop (n := 3) (by norm_num)).comp ht
        refine this.inv_tendsto_atTop.congr fun j => ?_
        simp only [Pi.inv_apply, Function.comp_apply, one_div]
      simpa using (h1.add h2).div_const 6)
  simpa using this

/-- **`γ` from `H_n`, `log n` and `log(n+1)`**, error `≤ (1/(n−1)³ + 1/n³)/24` for `n ≥ 2`. -/
theorem gamma_approx {n : ℕ} (hn : 2 ≤ n) :
    |eulerMascheroniConstant - (((harmonic n : ℚ) : ℝ) - 1 + 1 / (2 * ((n : ℝ) + 1)) +
        ((n : ℝ) - 1 / 2) * (Real.log ((n : ℝ) + 1) - Real.log n) - Real.log n)| ≤
      (1 / ((n : ℝ) - 1) ^ 3 + 1 / (n : ℝ) ^ 3) / 24 := by
  have hn1 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have key := tail_trap (J := n) (f := fγ) (F := Fγ)
    (f1 := fun x => -1 / (x + 1) ^ 2 + 1 / x - 1 / (x + 1))
    (f2 := fun x => -(3 * x + 1) / (x ^ 2 * (x + 1) ^ 3))
    (M := fun j => 3 * (1 / (j : ℝ) ^ 4))
    (fun x hx => hasDerivAt_Fγ (by linarith)) tendsto_Fγ
    (fun x hx => hasDerivAt_fγ (by linarith)) (fun x hx => hasDerivAt_fγ1 (by linarith))
    (fun j hj x hx => by
      have hj1 : (1 : ℝ) ≤ j := by have : (n : ℝ) ≤ j := by exact_mod_cast hj
                                   linarith
      refine (abs_fγ2_le (hj1.trans hx.1)).trans ?_
      have hj0 : (0 : ℝ) < j := by linarith
      have := one_div_le_one_div_of_le (pow_pos hj0 4) (pow_le_pow_left₀ hj0.le hx.1 4)
      linarith)
    ((Real.summable_one_div_nat_pow.mpr (by norm_num)).mul_left 3) summable_fγ
  have ht := tail_inv4 hn
  have hM : ∑' j : ℕ, 3 * (1 / ((j + n : ℕ) : ℝ) ^ 4) ≤ 3 * ((1 / ((n : ℝ) - 1) ^ 3 + 1 / (n : ℝ) ^ 3) / 6) := by
    rw [tsum_mul_left]; gcongr; exact ht.2
  rw [tsum_fγ (by omega)] at key
  have e : eulerMascheroniConstant - (((harmonic n : ℚ) : ℝ) - Real.log n) - (-Fγ n + fγ n / 2) =
      eulerMascheroniConstant - (((harmonic n : ℚ) : ℝ) - 1 + 1 / (2 * ((n : ℝ) + 1)) +
        ((n : ℝ) - 1 / 2) * (Real.log ((n : ℝ) + 1) - Real.log n) - Real.log n) := by
    have h2 : (1 : ℝ) / (2 * ((n : ℝ) + 1)) = 1 / ((n : ℝ) + 1) / 2 := by rw [div_div, mul_comm]
    rw [h2]; unfold Fγ fγ; ring
  rw [e] at key
  refine key.trans ?_
  linarith

end ConnesCvS.EntryConst
