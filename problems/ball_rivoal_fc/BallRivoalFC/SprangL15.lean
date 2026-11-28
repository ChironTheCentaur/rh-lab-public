import BallRivoalFC.SprangL14
import BallRivoalFC.Endgame

/-!
# Rung R4b: Sprang Lemma 1.5, the series `r_n^{(D,j)}` as a linear form in Hurwitz zeta values

Sprang, arXiv:1802.09410v1, §1 pp. 6–7. Mathlib only; hypotheses `1 ≤ D`, `3D ≤ s`, `1 ≤ n`, `s` odd, `nD` even.

For `1 ≤ j ≤ D`, with `α = j/D`, `a_i = ∑_{k=0}^{n} a_{i,k}` and
`a_0^{(D,j)} = −∑_{i=1}^{s} ∑_{k=0}^{n} ∑_{l=0}^{k} a_{i,k}/(l + α)^i`:

* `sprang_lemma15`: `∑_{m ≥ 1} R_n^{(D)}(m + α) = ∑_{i odd, 3 ≤ i ≤ s} a_i ζ(i, α) + a_0^{(D,j)}` (as a `HasSum`),
  with `ζ(i, α) = hurwitzR i α = ∑_{m ≥ 0} 1/(m+α)^i`;
* `sprang_lemma15_integral`: `d_n^{s−i} a_i ∈ ℤ`, and `d_n^s a_0^{(D,j)} ∈ ℤ` (Lemma 1.4 with `l ≤ k`, which is
  exactly the range the `l`-sum here runs over);
* `coefSum_one_eq_zero`: `a_1 = 0`, from `t R(t) → 0` (`R` is a product of `s ≥ 3` factors that are each
  `O(1/t)`) against `t · ∑ a_{i,k}/(t+k)^i → a_1`;
* `coefSum_even_eq_zero`: `a_i = 0` for even `i` (Lemma 1.3 symmetry, `s` odd, `nD` even).

Sprang takes the limit `z ↗ 1` of a Lerch-type series (Abel summation); here instead the `i = 1` part is
`∑_k a_{1,k} (1/(m+k+1+α) − 1/(m+α))` (using `a_1 = 0`), a nonnegative telescoping series, and each `i ≥ 2` part is
a tail of the Hurwitz series. Sprang's printed statement asks for `nD` even only; his symmetry sign
`(−1)^{i−1}(−1)^{nD}` needs `s` odd as well (R3 erratum), which his Lemma 2.1 assumes.
-/

namespace BallRivoalFC

open Finset Filter Topology

/-! ## Definitions -/

/-- The real Hurwitz zeta value `ζ(i, α) = ∑_{m ≥ 0} 1/(m+α)^i` (summable for `i ≥ 2`, `α > 0`). -/
noncomputable def hurwitzR (i : ℕ) (α : ℝ) : ℝ := ∑' m : ℕ, 1 / ((m : ℝ) + α) ^ i

/-- `a_i = ∑_{k=0}^{n} a_{i,k}`. -/
def coefSum (n : ℕ) (a : ℕ → ℕ → ℚ) (i : ℕ) : ℚ := ∑ k ∈ range (n + 1), a i k

/-- Sprang's `a_0^{(D,j)} = −∑_{i=1}^{s} ∑_{k=0}^{n} ∑_{l=0}^{k} a_{i,k}/(l + j/D)^i`. -/
def sprangA0 (D n s j : ℕ) (a : ℕ → ℕ → ℚ) : ℚ :=
  -∑ i ∈ Icc 1 s, ∑ k ∈ range (n + 1), ∑ l ∈ range (k + 1), a i k / ((l : ℚ) + j / D) ^ i

/-- `m ↦ 1/(m+α)^i`. -/
noncomputable def gfun (i : ℕ) (α : ℝ) (m : ℕ) : ℝ := 1 / ((m : ℝ) + α) ^ i

lemma isZ_sum {ι : Type*} (S : Finset ι) {f : ι → ℚ} (h : ∀ x ∈ S, IsZ (f x)) : IsZ (∑ x ∈ S, f x) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using IsZ.zero
  | insert x S hx ih =>
    rw [sum_insert hx]
    exact (h x (mem_insert_self x S)).add (ih fun y hy => h y (mem_insert_of_mem hy))

/-! ## Integrality -/

theorem isZ_coefSum {D n s : ℕ} (hD : 1 ≤ D) (hs : 3 * D ≤ s) {a : ℕ → ℕ → ℚ}
    (ha : ∀ t, Good n t → pfEval n s a t = sprangR D n s t) :
    ∀ i ∈ Icc 1 s, IsZ ((dn n : ℚ) ^ (s - i) * coefSum n a i) := by
  intro i hi
  rw [coefSum, mul_sum]
  exact isZ_sum _ fun k hk => sprang_lemma13_integral hD hs ha i hi k hk

theorem isZ_sprangA0 {D n s : ℕ} (hD : 1 ≤ D) (hs : 3 * D ≤ s) (hn : 1 ≤ n) {a : ℕ → ℕ → ℚ}
    (ha : ∀ t, Good n t → pfEval n s a t = sprangR D n s t) {j : ℕ} (hj : 1 ≤ j) (hjD : j ≤ D) :
    IsZ ((dn n : ℚ) ^ s * sprangA0 D n s j a) := by
  rw [sprangA0, mul_neg]
  refine IsZ.neg ?_
  rw [sum_comm, mul_sum]
  refine isZ_sum _ fun k hk => ?_
  rw [sum_comm, mul_sum]
  refine isZ_sum _ fun l hl => ?_
  exact sprang_lemma14 hD hs hn ha (mem_range_succ_iff.1 hk) (mem_range_succ_iff.1 hl) hj hjD

/-! ## `a_i = 0` for even `i` -/

theorem coefSum_even_eq_zero {D n s : ℕ} (hD : 1 ≤ D) (hs : Odd s) (hnD : Even (n * D))
    {a : ℕ → ℕ → ℚ} (ha : ∀ t, Good n t → pfEval n s a t = sprangR D n s t) {i : ℕ} (hi : i ∈ Icc 1 s)
    (hie : Even i) : coefSum n a i = 0 := by
  have h := sprang_lemma13_symm_odd hD hs ha i hi
  have hi1 := (mem_Icc.1 hi).1
  have hodd : Odd (i - 1) := by
    obtain ⟨u, hu⟩ := hie
    exact ⟨u - 1, by omega⟩
  have hsign : ((-1 : ℚ)) ^ (i - 1) * (-1) ^ (n * D) = -1 := by
    rw [hodd.neg_one_pow, hnD.neg_one_pow]; norm_num
  have hrefl : coefSum n a i = -coefSum n a i := by
    unfold coefSum
    conv_lhs => rw [sum_congr rfl h]
    simp only [hsign, neg_one_mul, sum_neg_distrib]
    congr 1
    rw [← sum_range_reflect]
    exact sum_congr rfl fun k hk => by
      rw [show n + 1 - 1 - k = n - k by omega, Nat.sub_sub_self (by have := mem_range.1 hk; omega)]
  linarith

/-! ## `a_1 = 0`: asymptotics at `t → ∞` -/

lemma tendsto_one_div_add (v : ℝ) : Tendsto (fun t : ℝ => 1 / (t + v)) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ v tendsto_id)

lemma tendsto_ratio_one (u v : ℝ) : Tendsto (fun t : ℝ => (t + u) / (t + v)) atTop (𝓝 1) := by
  have h : Tendsto (fun t : ℝ => 1 + (u - v) / (t + v)) atTop (𝓝 (1 + 0)) :=
    (tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ v tendsto_id)).const_add 1
  rw [add_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (-v)] with t ht
  have : t + v ≠ 0 := by linarith
  field_simp
  ring

lemma tendsto_div_add_one (v : ℝ) : Tendsto (fun t : ℝ => t / (t + v)) atTop (𝓝 1) :=
  (tendsto_ratio_one 0 v).congr fun t => by rw [add_zero]

lemma ratio_prod_eq (n : ℕ) (u : ℕ → ℝ) (t : ℝ) :
    (∏ q ∈ range n, (t + u q)) / piN n t = (∏ q ∈ range n, ((t + u q) / (t + q))) * (1 / (t + n)) := by
  rw [piN, prod_range_succ, prod_div_distrib, div_mul_div_comm, mul_one]

lemma tendsto_ratio_prod (n : ℕ) (u : ℕ → ℝ) :
    Tendsto (fun t : ℝ => (∏ q ∈ range n, (t + u q)) / piN n t) atTop (𝓝 0) := by
  have h1 : Tendsto (fun t : ℝ => ∏ q ∈ range n, ((t + u q) / (t + q))) atTop (𝓝 1) := by
    simpa using tendsto_finsetProd (range n) (fun q _ => tendsto_ratio_one (u q) q)
  have h := h1.mul (tendsto_one_div_add n)
  rw [mul_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with t ht
  exact (ratio_prod_eq n u t).symm

lemma tendsto_mul_ratio_prod (n : ℕ) (u : ℕ → ℝ) :
    Tendsto (fun t : ℝ => t * ((∏ q ∈ range n, (t + u q)) / piN n t)) atTop (𝓝 1) := by
  have h1 : Tendsto (fun t : ℝ => ∏ q ∈ range n, ((t + u q) / (t + q))) atTop (𝓝 1) := by
    simpa using tendsto_finsetProd (range n) (fun q _ => tendsto_ratio_one (u q) q)
  have h := h1.mul (tendsto_div_add_one n)
  rw [mul_one] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with t ht
  rw [ratio_prod_eq n u t]
  ring

lemma tendsto_facA (n : ℕ) : Tendsto (facA n) atTop (𝓝 0) := by
  have h : Tendsto (fun t : ℝ => ∏ j ∈ range (n + 1), (t + j)⁻¹) atTop (𝓝 (∏ j ∈ range (n + 1), (0 : ℝ))) :=
    tendsto_finsetProd _ fun j _ => tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ _ tendsto_id)
  rw [prod_const, card_range, zero_pow (Nat.succ_ne_zero n)] at h
  have h2 := h.const_mul (n.factorial : ℝ)
  rw [mul_zero] at h2
  refine h2.congr fun t => ?_
  rw [facA, div_eq_mul_inv, piN, prod_inv_distrib]

lemma tendsto_mul_facB (n : ℕ) : Tendsto (fun t => t * facB n t) atTop (𝓝 1) :=
  tendsto_mul_ratio_prod n (fun q => (q : ℝ) - n)

lemma tendsto_facC (n : ℕ) : Tendsto (facC n) atTop (𝓝 0) :=
  tendsto_ratio_prod n (fun q => (n : ℝ) + 1 + q)

lemma tendsto_facT (D n r : ℕ) (c : ℤ) : Tendsto (facT D n r c) atTop (𝓝 0) := by
  have h := (tendsto_ratio_prod n (fun q => (c : ℝ) + q + ((r : ℝ) + 1) / D)).const_mul ((D : ℝ) ^ (2 * n))
  rw [mul_zero] at h
  refine h.congr fun t => ?_
  rw [facT, twM, mul_div_assoc]

/-- `t · R_n^{(D)}(t) → 0`. -/
theorem tendsto_mul_sprangR {D n s : ℕ} (hD : 1 ≤ D) (hs : 3 * D ≤ s) :
    Tendsto (fun t => t * sprangR D n s t) atTop (𝓝 0) := by
  have hA := (tendsto_facA n).pow (s - (3 * D - 1))
  have hT : Tendsto (fun t => ∏ r ∈ range (D - 1),
      (facT D n r (-(n : ℤ)) t * facT D n r 0 t * facT D n r n t)) atTop
      (𝓝 (∏ r ∈ range (D - 1), ((0 : ℝ) * 0 * 0))) :=
    tendsto_finsetProd _ fun r _ =>
      ((tendsto_facT D n r _).mul (tendsto_facT D n r _)).mul (tendsto_facT D n r _)
  have h := hA.mul (((tendsto_mul_facB n).mul (tendsto_facC n)).mul hT)
  rw [mul_zero, zero_mul, mul_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with t ht
  have hg : Good n t := fun k _ => by positivity
  rw [sprangR_eq_prod hD hs hg]
  ring

/-- `t · ∑_{i,k} a_{i,k}/(t+k)^i → a_1`. -/
theorem tendsto_mul_pfEval (n s : ℕ) (a : ℕ → ℕ → ℚ) (hs : 1 ≤ s) :
    Tendsto (fun t => t * pfEval n s a t) atTop (𝓝 (coefSum n a 1 : ℝ)) := by
  have h : Tendsto (fun t : ℝ => ∑ i ∈ Icc 1 s, ∑ k ∈ range (n + 1),
      (a i k : ℝ) * (t / (t + k) * (1 / (t + k)) ^ (i - 1))) atTop
      (𝓝 (∑ i ∈ Icc 1 s, ∑ k ∈ range (n + 1), (a i k : ℝ) * (1 * 0 ^ (i - 1)))) :=
    tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun k _ =>
      tendsto_const_nhds.mul ((tendsto_div_add_one k).mul ((tendsto_one_div_add k).pow (i - 1)))
  have hv : ∑ i ∈ Icc 1 s, ∑ k ∈ range (n + 1), (a i k : ℝ) * (1 * 0 ^ (i - 1)) = (coefSum n a 1 : ℝ) := by
    rw [sum_eq_single 1]
    · simp [coefSum]
    · intro i hi hne
      have : i - 1 ≠ 0 := by have := (mem_Icc.1 hi).1; omega
      simp [zero_pow this]
    · intro h1; exact absurd (mem_Icc.2 ⟨le_rfl, hs⟩) h1
  rw [hv] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with t ht
  rw [pfEval, mul_sum]
  refine sum_congr rfl fun i hi => ?_
  rw [mul_sum]
  refine sum_congr rfl fun k _ => ?_
  obtain ⟨e, rfl⟩ : ∃ e, i = e + 1 := ⟨i - 1, by have := (mem_Icc.1 hi).1; omega⟩
  have hk : t + k ≠ 0 := by positivity
  rw [show e + 1 - 1 = e by omega, pow_succ]
  field_simp
  rw [one_div, inv_pow, mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hk), mul_one]

/-- **`a_1 = 0`** (Sprang p. 6, there by Abel summation). -/
theorem coefSum_one_eq_zero {D n s : ℕ} (hD : 1 ≤ D) (hs : 3 * D ≤ s) {a : ℕ → ℕ → ℚ}
    (ha : ∀ t, Good n t → pfEval n s a t = sprangR D n s t) : coefSum n a 1 = 0 := by
  have h1 := tendsto_mul_pfEval n s a (by omega)
  have h2 : Tendsto (fun t => t * pfEval n s a t) atTop (𝓝 0) := by
    refine (tendsto_mul_sprangR (n := n) hD hs).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with t ht
    rw [ha t fun k _ => by positivity]
  exact_mod_cast tendsto_nhds_unique h1 h2

/-! ## The series -/

lemma summable_gfun {α : ℝ} (hα : 0 < α) {i : ℕ} (hi : 2 ≤ i) : Summable (gfun i α) := by
  have h := (Real.summable_one_div_nat_add_rpow α (i : ℝ)).2 (by exact_mod_cast hi)
  refine h.congr fun m => ?_
  rw [abs_of_pos (by positivity), Real.rpow_natCast]
  rfl

lemma hasSum_gfun_tail {α : ℝ} (hα : 0 < α) {i : ℕ} (hi : 2 ≤ i) (K : ℕ) :
    HasSum (fun m => gfun i α (m + K)) (hurwitzR i α - ∑ l ∈ range K, gfun i α l) :=
  (hasSum_nat_add_iff' K).2 (summable_gfun hα hi).hasSum

lemma hasSum_tele {α : ℝ} (hα : 0 < α) (K : ℕ) :
    HasSum (fun m => gfun 1 α m - gfun 1 α (m + K)) (∑ l ∈ range K, gfun 1 α l) := by
  have hnn : ∀ m, 0 ≤ gfun 1 α m - gfun 1 α (m + K) := fun m => by
    simp only [gfun, pow_one, sub_nonneg]
    apply one_div_le_one_div_of_le (by positivity)
    push_cast; linarith [(Nat.cast_nonneg K : (0 : ℝ) ≤ K)]
  rw [hasSum_iff_tendsto_nat_of_nonneg hnn]
  have hpart : ∀ M, ∑ m ∈ range M, (gfun 1 α m - gfun 1 α (m + K)) =
      ∑ l ∈ range K, gfun 1 α l - ∑ l ∈ range K, gfun 1 α (M + l) := fun M => by
    have e1 := sum_range_add (gfun 1 α) M K
    have e2 := sum_range_add (gfun 1 α) K M
    rw [add_comm M K] at e1
    rw [sum_sub_distrib]
    have e3 : ∑ m ∈ range M, gfun 1 α (m + K) = ∑ m ∈ range M, gfun 1 α (K + m) :=
      sum_congr rfl fun m _ => by rw [add_comm]
    rw [e3]
    linarith
  have hlim : Tendsto (fun M : ℕ => ∑ l ∈ range K, gfun 1 α (M + l)) atTop (𝓝 (∑ l ∈ range K, (0 : ℝ))) :=
    tendsto_finsetSum _ fun l _ => by
      have h : Tendsto (fun M : ℕ => ((M : ℝ) + (l + α))⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
      refine h.congr fun M => ?_
      simp only [gfun, pow_one, one_div]
      push_cast; ring_nf
  rw [sum_const_zero] at hlim
  have := hlim.const_sub (∑ l ∈ range K, gfun 1 α l)
  rw [sub_zero] at this
  exact this.congr fun M => (hpart M).symm

/-- **Sprang Lemma 1.5** (`s` odd, `nD` even, `1 ≤ j ≤ D`):
`∑_{m ≥ 1} R_n^{(D)}(m + j/D) = ∑_{i odd, 3 ≤ i ≤ s} a_i ζ(i, j/D) + a_0^{(D,j)}`. -/
theorem sprang_lemma15 {D n s : ℕ} (hD : 1 ≤ D) (hs : 3 * D ≤ s) (hsodd : Odd s) (hnD : Even (n * D))
    {a : ℕ → ℕ → ℚ} (ha : ∀ t, Good n t → pfEval n s a t = sprangR D n s t) {j : ℕ} (hj : 1 ≤ j) :
    HasSum (fun m : ℕ => sprangR D n s ((m : ℝ) + 1 + j / D))
      (∑ i ∈ oddIdx s, (coefSum n a i : ℝ) * hurwitzR i (j / D) + (sprangA0 D n s j a : ℝ)) := by
  set α : ℝ := (j : ℝ) / D with hαdef
  have hα : 0 < α := by
    have : (0 : ℝ) < j := by exact_mod_cast hj
    have : (0 : ℝ) < D := by exact_mod_cast hD
    positivity
  have hc1 := coefSum_one_eq_zero hD hs ha
  have hterm : ∀ i ∈ Icc 1 s, ∀ k ∈ range (n + 1),
      HasSum (fun m => (a i k : ℝ) * (gfun i α (m + (k + 1)) - if i = 1 then gfun 1 α m else 0))
        ((a i k : ℝ) * ((if i = 1 then 0 else hurwitzR i α) - ∑ l ∈ range (k + 1), gfun i α l)) := by
    intro i hi k _
    apply HasSum.mul_left
    by_cases h1 : i = 1
    · subst h1
      simp only [ite_true, zero_sub]
      have := (hasSum_tele hα (k + 1)).neg
      refine this.congr_fun fun m => ?_
      ring
    · simp only [h1, ite_false, sub_zero]
      exact hasSum_gfun_tail hα (by have := (mem_Icc.1 hi).1; omega) (k + 1)
  have hall := hasSum_sum fun i hi => hasSum_sum fun k hk => hterm i hi k hk
  convert hall using 1
  · funext m
    have hgood : Good n ((m : ℝ) + 1 + α) := fun k _ => by positivity
    rw [← ha _ hgood, pfEval]
    simp only [mul_sub, sum_sub_distrib]
    have h0 : ∑ i ∈ Icc 1 s, ∑ k ∈ range (n + 1), (a i k : ℝ) * (if i = 1 then gfun 1 α m else 0) = 0 := by
      rw [sum_eq_single 1]
      · simp only [ite_true]
        rw [← sum_mul]
        have : ∑ k ∈ range (n + 1), (a 1 k : ℝ) = ((coefSum n a 1 : ℚ) : ℝ) := by
          rw [coefSum]; push_cast; rfl
        rw [this, hc1]; simp
      · intro i _ hne; simp [hne]
      · intro h1; exact absurd (mem_Icc.2 ⟨le_rfl, by omega⟩) h1
    rw [h0, sub_zero]
    refine sum_congr rfl fun i _ => sum_congr rfl fun k _ => ?_
    simp only [gfun]
    push_cast
    rw [mul_one_div]
    congr 2
    ring
  · simp only [mul_sub, sum_sub_distrib]
    congr 1
    · symm
      have hsub : oddIdx s ⊆ Icc 1 s := fun i hi => by
        simp only [oddIdx, mem_filter, mem_range] at hi
        exact mem_Icc.2 ⟨by omega, by omega⟩
      rw [← sum_subset hsub]
      · refine sum_congr rfl fun i hi => ?_
        have hne : i ≠ 1 := by simp only [oddIdx, mem_filter] at hi; omega
        rw [← sum_mul]
        simp only [hne, ite_false]
        rw [coefSum]
        push_cast; ring
      · intro i hi hno
        rw [← sum_mul]
        by_cases h1 : i = 1
        · simp [h1]
        · have hev : Even i := by
            simp only [oddIdx, mem_filter, mem_range, not_and] at hno
            have := mem_Icc.1 hi
            by_contra hodd
            rw [Nat.not_even_iff_odd] at hodd
            exact absurd hodd (hno (by omega) (by
              obtain ⟨u, hu⟩ := hodd
              omega))
          have := coefSum_even_eq_zero hD hsodd hnD ha hi hev
          have : ∑ k ∈ range (n + 1), (a i k : ℝ) = 0 := by
            have h' : ((coefSum n a i : ℚ) : ℝ) = 0 := by rw [this]; simp
            rw [coefSum] at h'; push_cast at h'; exact h'
          rw [this, zero_mul]
    · rw [sprangA0]
      push_cast
      congr 1
      refine sum_congr rfl fun i _ => sum_congr rfl fun k _ => ?_
      rw [mul_sum]
      refine sum_congr rfl fun l _ => ?_
      simp only [gfun, hαdef]
      rw [mul_one_div]

/-- **Sprang Lemma 1.5, integrality**: `d_n^{s−i} a_i ∈ ℤ`, `d_n^s a_0^{(D,j)} ∈ ℤ`, `a_1 = 0`, and `a_i = 0` for
even `i`. -/
theorem sprang_lemma15_integral {D n s : ℕ} (hD : 1 ≤ D) (hs : 3 * D ≤ s) (hn : 1 ≤ n) (hsodd : Odd s)
    (hnD : Even (n * D)) {a : ℕ → ℕ → ℚ} (ha : ∀ t, Good n t → pfEval n s a t = sprangR D n s t) {j : ℕ}
    (hj : 1 ≤ j) (hjD : j ≤ D) :
    (∀ i ∈ Icc 1 s, IsZ ((dn n : ℚ) ^ (s - i) * coefSum n a i)) ∧
      IsZ ((dn n : ℚ) ^ s * sprangA0 D n s j a) ∧ coefSum n a 1 = 0 ∧
      (∀ i ∈ Icc 1 s, Even i → coefSum n a i = 0) :=
  ⟨isZ_coefSum hD hs ha, isZ_sprangA0 hD hs hn ha hj hjD, coefSum_one_eq_zero hD hs ha,
    fun _ hi hie => coefSum_even_eq_zero hD hsodd hnD ha hi hie⟩

/-! ## Worked example (`exR`: `D = 1, n = 2, s = 3`, `j = 1`): an Apéry-type form `−60 ζ(3) + 1731/24` -/

theorem exR_coefSum3 : coefSum 2 exR 3 = -60 := by
  simp [coefSum, exR, Finset.sum_range_succ]; norm_num

theorem exR_sprangA0 : sprangA0 1 2 3 1 exR = 1731 / 24 := by
  rw [sprangA0, show Icc 1 3 = {1, 2, 3} by decide]
  simp [exR, Finset.sum_range_succ]
  norm_num

/-- `d_2^3 a_0 = 577 ∈ ℤ`. -/
theorem exR_isZ_sprangA0 : IsZ ((dn 2 : ℚ) ^ 3 * sprangA0 1 2 3 1 exR) :=
  isZ_sprangA0 (D := 1) (n := 2) (s := 3) le_rfl (by norm_num) (by norm_num) exR_expansion le_rfl le_rfl

/-- Lemma 1.5 on the example: `∑_{m ≥ 1} R_2^{(1)}(m + 1) = −60 ζ(3, 1) + 1731/24`. -/
theorem exR_lemma15 :
    HasSum (fun m : ℕ => sprangR 1 2 3 ((m : ℝ) + 1 + 1)) (-60 * hurwitzR 3 1 + 1731 / 24) := by
  have h := sprang_lemma15 (D := 1) (n := 2) (s := 3) le_rfl (by norm_num) (by decide) (by decide)
    exR_expansion (j := 1) le_rfl
  rw [show oddIdx 3 = {3} by decide, sum_singleton, exR_coefSum3, exR_sprangA0] at h
  convert h using 2 <;> norm_num

/-- The opposite sign of `a_0` is false on the example (sums are unique and `a_0 ≠ 0`). -/
theorem exR_lemma15_wrong_a0 :
    ¬ HasSum (fun m : ℕ => sprangR 1 2 3 ((m : ℝ) + 1 + 1)) (-60 * hurwitzR 3 1 - 1731 / 24) := fun h => by
  have := h.unique exR_lemma15
  linarith

end BallRivoalFC
