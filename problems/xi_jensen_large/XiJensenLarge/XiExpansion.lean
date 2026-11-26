import XiJensenLarge.MomentExpansion
import XiJensenLarge.Xi

/-!
# The expansion (15) for `γ`, unconditionally; GORZ Theorem 1

Combining the two factors of `γ(n+j)/γ(n) = c(n+j)/c(n) · μ(2n+2j)/μ(2n)`:

  `log(γ(n+j)/γ(n)) = A(n) j − δ(n)² j² + G_n(j) + o(δ(n)^d)`     (`j ≤ d`),

with `A(n) = −log n + 2y₀(2n)`, `δ(n)² = 1/(2n)` and `G_n = Gc_n + Lg_n` negligible coefficientwise
(`log_xiGamma_expansion`). A negligible polynomial is exactly the general GORZ hypothesis with
`g_i = [X^i] G_n` (`hexp_of_poly`), and absorbing `g_1` into `A` and `g_2` into `δ` gives the
paper's form (15) (`hasGORZExpansion_of_poly`). Hence:

* **`xiGamma_hasGORZExpansion`**: `HasGORZExpansion xiGamma d` for every `d` (the expansion (15) of
  GORZ arXiv:1902.07321v2, which they derive from their Theorem 7);
* **`xiGamma_eventually_isHyperbolic`** (GORZ Theorem 1): for every `d`, `J^{d,n}_γ` is hyperbolic for
  all sufficiently large `n`.

The route is not GORZ's explicit saddle-point series (their Theorem 7): it is a concentration bound
for `log u` under `Φ(u)u^{2n}du` (`concentration`), which is all that (15) needs.
-/

open Real Polynomial Finset Filter Asymptotics Topology JensenPolya
open scoped Nat

noncomputable section

namespace XiJensenLarge

/-! ### `(A + B)^m − A^m` -/

lemma add_pow_sub_pow_isLittleO {A B : ℕ → ℝ} {g : ℕ → ℝ} (hA : Tendsto A atTop (𝓝 0))
    (hB0 : Tendsto B atTop (𝓝 0)) (hB : B =o[atTop] g) (m : ℕ) :
    (fun n => (A n + B n) ^ m - A n ^ m) =o[atTop] g := by
  set S : ℕ → ℝ := fun n => ∑ t ∈ range m, (A n + B n) ^ t * A n ^ (m - 1 - t) with hS
  have hSt : Tendsto S atTop (𝓝 (∑ t ∈ range m, ((0 : ℝ) + 0) ^ t * 0 ^ (m - 1 - t))) :=
    tendsto_finsetSum _ fun t _ => ((hA.add hB0).pow t).mul (hA.pow _)
  have h := (hSt.isBigO_one ℝ).mul_isLittleO hB
  refine h.congr (fun n => ?_) (fun n => one_mul _)
  have := (Commute.all (A n + B n) (A n)).geom_sum₂_mul m
  simp only [hS]
  rw [← this]; ring

/-! ### The logarithm of `E_j` -/

/-- `Lg_n = ∑_{i<d} (−1)^i/(i+1) W_n^{i+1}` (the truncated `log(1 + W_n)`). -/
def Lg (d n : ℕ) : ℝ[X] := ∑ i ∈ range d, C (-(-1) ^ (i + 1) / ((i : ℝ) + 1)) * W d n ^ (i + 1)

lemma isN_Lg (d : ℕ) : IsN δX (Lg d) := by
  refine IsN.sum (range d) fun i _ => ?_
  have h : IsN δX (fun n => W d n ^ (i + 1)) :=
    ((isN_W d).mul_isB ((isN_W d).isB.pow i)).congr fun n => by ring
  exact h.const_mul _

lemma coeff_zero_Lg (d n : ℕ) : (Lg d n).coeff 0 = 0 := by
  have hW : (W d n).eval 0 = 0 := by rw [← coeff_zero_eq_eval_zero]; exact coeff_zero_W d n
  rw [coeff_zero_eq_eval_zero]
  simp [Lg, eval_finsetSum, hW]

lemma natDegree_Lg (d n : ℕ) : (Lg d n).natDegree ≤ d * d :=
  natDegree_sum_le_of_forall_le _ _ fun i hi =>
    (natDegree_C_mul_le _ _).trans (natDegree_pow_le.trans
      (Nat.mul_le_mul (show i + 1 ≤ d by rw [mem_range] at hi; omega) (natDegree_W d n)))

lemma log_Ej_expansion (d : ℕ) {j : ℕ} (hj : j ≤ d) :
    (fun n => Real.log (Ej n j) - (Lg d n).eval (j : ℝ)) =o[atTop] (fun n => δX n ^ d) := by
  set a : ℕ → ℝ := fun n => (W d n).eval (j : ℝ) with ha
  set ρ : ℕ → ℝ := fun n => Ej n j - 1 - a n with hρ
  -- sizes
  have haO : a =O[atTop] δX := eval_isBigO tendsto_δX (isN_W d).isB (coeff_zero_W d)
    (L := d + 1) (fun n => (natDegree_W d n).trans_lt (by omega)) (j : ℝ)
  have hρo : ρ =o[atTop] (fun n => δX n ^ (d + 1)) :=
    (Ej_expansion d hj).trans_isLittleO (εN_isLittleO.pow (by omega))
  have hρd : ρ =o[atTop] (fun n => δX n ^ d) :=
    hρo.trans_isBigO (pow_isBigO_pow tendsto_δX (by omega))
  have hρ1 : ρ =O[atTop] δX := by
    have := (hρo.isBigO.trans (pow_isBigO_pow tendsto_δX (a := 1) (by omega)))
    simpa only [pow_one] using this
  have ha0 : Tendsto a atTop (𝓝 0) := haO.trans_tendsto tendsto_δX
  have hρ0 : Tendsto ρ atTop (𝓝 0) := hρ1.trans_tendsto tendsto_δX
  set x : ℕ → ℝ := fun n => a n + ρ n with hx
  have hxO : x =O[atTop] δX := haO.add hρ1
  have hx0 : Tendsto x atTop (𝓝 0) := by
    have := ha0.add hρ0; rw [add_zero] at this; exact this
  have hEj : ∀ n, Ej n j = 1 + x n := fun n => by simp only [hx, hρ]; ring
  -- the logarithm series
  set S : ℕ → ℝ := fun n => ∑ i ∈ range d, (-x n) ^ (i + 1) / ((i : ℝ) + 1) with hS
  have hlog : (fun n => Real.log (1 + x n) + S n) =o[atTop] (fun n => δX n ^ d) := by
    have hb : (fun n => Real.log (1 + x n) + S n) =O[atTop] (fun n => x n ^ (d + 1)) := by
      refine IsBigO.of_bound 2 ?_
      filter_upwards [hx0.eventually (Metric.ball_mem_nhds 0 (by norm_num : (0 : ℝ) < 1 / 2))]
        with n hn
      rw [Real.dist_eq, sub_zero] at hn
      have habs : |-x n| < 1 := by rw [abs_neg]; linarith
      have h := Real.abs_log_sub_add_sum_range_le habs d
      rw [sub_neg_eq_add, abs_neg] at h
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_pow, add_comm]
      refine h.trans ?_
      rw [div_le_iff₀ (by linarith)]
      have : 0 ≤ |x n| ^ (d + 1) := by positivity
      nlinarith
    exact hb.trans_isLittleO ((hxO.pow (d + 1)).trans_isLittleO
      (pow_isLittleO_pow tendsto_δX (by omega)))
  -- replacing `x` by `a` inside the series
  have hser : (fun n => S n - ∑ i ∈ range d, (-a n) ^ (i + 1) / ((i : ℝ) + 1)) =o[atTop]
      (fun n => δX n ^ d) := by
    have e : ∀ n, S n - ∑ i ∈ range d, (-a n) ^ (i + 1) / ((i : ℝ) + 1) =
        ∑ i ∈ range d, (((-a n) + (-ρ n)) ^ (i + 1) - (-a n) ^ (i + 1)) / ((i : ℝ) + 1) := by
      intro n
      simp only [hS, hx, ← sum_sub_distrib]
      refine sum_congr rfl fun i _ => by ring
    refine (IsLittleO.fun_sum fun i _ => ?_).congr_left fun n => (e n).symm
    have h1 : Tendsto (fun n => -a n) atTop (𝓝 0) := by simpa using ha0.neg
    have h2 : Tendsto (fun n => -ρ n) atTop (𝓝 0) := by simpa using hρ0.neg
    exact ((add_pow_sub_pow_isLittleO h1 h2 hρd.neg_left (i + 1)).const_mul_left
      ((i : ℝ) + 1)⁻¹).congr_left fun n => by rw [div_eq_inv_mul]
  have hLg : ∀ n, (Lg d n).eval (j : ℝ) = -∑ i ∈ range d, (-a n) ^ (i + 1) / ((i : ℝ) + 1) := by
    intro n
    simp only [Lg, eval_finsetSum, eval_mul, eval_C, eval_pow, ha, ← sum_neg_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [neg_pow (a n)]; ring
  refine (hlog.sub hser).congr (fun n => ?_) (fun n => rfl)
  rw [hEj, hLg]; ring

/-! ### Assembly for `γ` -/

lemma xiGamma_ratio (n j : ℕ) :
    xiGamma (n + j) / xiGamma n = combFactor (n + j) / combFactor n *
      (XiTaylor.moment (2 * (n + j)) / XiTaylor.moment (2 * n)) := by
  rw [XiTaylor.xiGamma_eq_moment, XiTaylor.xiGamma_eq_moment]
  have h1 := XiTaylor.moment_pos (2 * n)
  have h2 := combFactor_pos n
  simp only [combFactor] at h2 ⊢
  have : (0 : ℝ) < (2 * n) ! := by exact_mod_cast Nat.factorial_pos _
  field_simp

/-- `A(n) = −log n + 2 y₀(2n)`. -/
def Aγ (n : ℕ) : ℝ := -Real.log n + 2 * y0 (sN n)

/-- `G_n = Gc_n + Lg_n`. -/
def Gγ (d n : ℕ) : ℝ[X] := Gc d n + Lg d n

lemma isN_Gγ (d : ℕ) : IsN δX (Gγ d) := (isN_Gc d).add (isN_Lg d)

lemma coeff_zero_Gγ (d n : ℕ) : (Gγ d n).coeff 0 = 0 := by
  simp [Gγ, coeff_zero_Gc, coeff_zero_Lg]

lemma natDegree_Gγ (d n : ℕ) : (Gγ d n).natDegree ≤ d * d + d + 3 :=
  (natDegree_add_le _ _).trans (max_le ((natDegree_Gc d n).trans (by omega))
    ((natDegree_Lg d n).trans (by omega)))

/-- **The expansion of `log(γ(n+j)/γ(n))`**, with a negligible polynomial. -/
theorem log_xiGamma_expansion (d : ℕ) {j : ℕ} (hj : j ≤ d) :
    (fun n => Real.log (xiGamma (n + j) / xiGamma n) -
      (Aγ n * j - δX n ^ 2 * (j : ℝ) ^ 2 + (Gγ d n).eval (j : ℝ))) =o[atTop]
        (fun n => δX n ^ d) := by
  refine ((log_comb_expansion d hj).add (log_Ej_expansion d hj)).congr (fun n => ?_)
    (fun n => rfl)
  have hc : 0 < combFactor (n + j) / combFactor n := div_pos (combFactor_pos _) (combFactor_pos _)
  have hE : 0 < Ej n j := by
    have h := moment_ratio n j
    have hm : 0 < XiTaylor.moment (2 * (n + j)) / XiTaylor.moment (2 * n) :=
      div_pos (XiTaylor.moment_pos _) (XiTaylor.moment_pos _)
    rw [h] at hm
    exact pos_of_mul_pos_right hm (exp_pos _).le
  rw [xiGamma_ratio, Real.log_mul hc.ne' (by rw [moment_ratio]; positivity), moment_ratio,
    Real.log_mul (exp_pos _).ne' hE.ne', Real.log_exp]
  simp only [Aγ, Gγ, eval_add]
  ring

/-! ### From a negligible polynomial to the GORZ hypotheses -/

/-- A negligible polynomial (no constant term, bounded degree) gives the general hypothesis of
`eventually_isHyperbolic_jensenPoly`, with `g_i = [X^i] G_n`. -/
theorem hexp_of_poly {α A δ : ℕ → ℝ} {d : ℕ} (hδ : Tendsto δ atTop (𝓝 0)) {G : ℕ → ℝ[X]}
    (hG : IsN δ G) (hG0 : ∀ n, (G n).coeff 0 = 0) {L : ℕ} (hL : ∀ n, (G n).natDegree ≤ L)
    (hexp : ∀ j ≤ d, (fun n => Real.log (α (n + j) / α n) -
      (A n * j - δ n ^ 2 * j ^ 2 + (G n).eval (j : ℝ))) =o[atTop] (fun n => δ n ^ d)) :
    ∀ j ≤ d, (fun n => Real.log (α (n + j) / α n) -
      (A n * j - δ n ^ 2 * j ^ 2 + ∑ i ∈ Icc 1 d, (G n).coeff i * (j : ℝ) ^ i)) =o[atTop]
        (fun n => δ n ^ d) := by
  intro j hj
  set N := L + d + 1 with hN
  have hev : ∀ n, (G n).eval (j : ℝ) = ∑ i ∈ range N, (G n).coeff i * (j : ℝ) ^ i := fun n => by
    rw [eval_eq_sum_range' (n := N) ((hL n).trans_lt (by omega))]
  have hIcc : ∀ n, ∑ i ∈ Icc 1 d, (G n).coeff i * (j : ℝ) ^ i =
      ∑ i ∈ range N, if i ∈ Icc 1 d then (G n).coeff i * (j : ℝ) ^ i else 0 := fun n => by
    rw [← sum_filter]
    congr 1
    ext i; simp only [mem_filter, mem_range, mem_Icc]; omega
  have hrest : (fun n => ∑ i ∈ range N,
      (if i ∈ Icc 1 d then 0 else (G n).coeff i * (j : ℝ) ^ i)) =o[atTop] (fun n => δ n ^ d) := by
    refine IsLittleO.fun_sum fun i _ => ?_
    by_cases hi : i ∈ Icc 1 d
    · simp only [hi, ite_true]; exact isLittleO_zero _ _
    · simp only [hi, ite_false]
      rcases Nat.eq_zero_or_pos i with h0 | hpos
      · subst h0; simp only [hG0, zero_mul]; exact isLittleO_zero _ _
      · have hid : d < i := by rw [mem_Icc] at hi; omega
        exact ((hG i).trans_isBigO (pow_isBigO_pow hδ hid.le)).mul_isBigO
          (isBigO_const_const _ one_ne_zero _) |>.congr_right fun n => by ring
  refine ((hexp j hj).add hrest).congr (fun n => ?_) (fun n => rfl)
  rw [hev, hIcc, ← sub_eq_zero]
  have : ∑ i ∈ range N, (G n).coeff i * (j : ℝ) ^ i =
      (∑ i ∈ range N, if i ∈ Icc 1 d then (G n).coeff i * (j : ℝ) ^ i else 0) +
        ∑ i ∈ range N, if i ∈ Icc 1 d then 0 else (G n).coeff i * (j : ℝ) ^ i := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun i _ => by split_ifs <;> ring
  rw [this]; ring

/-- **GORZ Theorem 1.** For every `d`, `J^{d,n}_γ` is hyperbolic for all sufficiently large `n`. -/
theorem xiGamma_eventually_isHyperbolic (d : ℕ) :
    ∀ᶠ n in atTop, IsHyperbolic (jensenPoly xiGamma d n) := by
  refine eventually_isHyperbolic_jensenPoly XiTaylor.xiGamma_pos d (A := Aγ) tendsto_δX
    (fun n => (δX_pos n).ne') (g := fun i n => (Gγ d n).coeff i) (fun i _ => isN_Gγ d i) ?_
  exact hexp_of_poly tendsto_δX (isN_Gγ d) (coeff_zero_Gγ d) (natDegree_Gγ d)
    (fun j hj => log_xiGamma_expansion d hj)

/-! ### The paper's form (15): absorbing `g_1` into `A` and `g_2` into `δ` -/

lemma isBigO_pow_of_sq_le {a b : ℕ → ℝ} (h : ∀ᶠ n in atTop, a n ^ 2 ≤ 2 * b n ^ 2) (i : ℕ) :
    (fun n => a n ^ i) =O[atTop] (fun n => b n ^ i) := by
  refine IsBigO.of_bound (2 ^ i) ?_
  filter_upwards [h] with n hn
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_pow, abs_pow]
  have e1 : (|a n| ^ i) ^ 2 = (a n ^ 2) ^ i := by rw [← pow_mul, mul_comm, pow_mul, sq_abs]
  have e1b : (|b n| ^ i) ^ 2 = (b n ^ 2) ^ i := by rw [← pow_mul, mul_comm, pow_mul, sq_abs]
  have h1 : (|a n| ^ i) ^ 2 ≤ (2 ^ i * |b n| ^ i) ^ 2 := by
    rw [mul_pow, e1, e1b]
    have h2 : (a n ^ 2) ^ i ≤ (2 * b n ^ 2) ^ i := pow_le_pow_left₀ (sq_nonneg _) hn i
    have h3 : (2 : ℝ) ^ i ≤ (2 ^ i) ^ 2 := by
      rw [sq]; exact le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num))
    rw [mul_pow] at h2
    have : 0 ≤ (b n ^ 2) ^ i := by positivity
    nlinarith
  exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).1 h1

lemma sum_Icc_one_split (g : ℕ → ℕ → ℝ) (d n : ℕ) (x : ℝ) :
    ∑ i ∈ Icc 1 d, g i n * x ^ i = (if 1 ≤ d then g 1 n else 0) * x +
      (if 2 ≤ d then g 2 n else 0) * x ^ 2 + ∑ i ∈ Icc 3 d, g i n * x ^ i := by
  rcases Nat.lt_or_ge d 2 with hd | hd
  · interval_cases d <;> simp
  · rw [← insert_Icc_add_one_left_eq_Icc (by omega : 1 ≤ d), sum_insert (by simp),
      ← insert_Icc_add_one_left_eq_Icc (by omega : 1 + 1 ≤ d), sum_insert (by simp),
      if_pos (by omega), if_pos hd]
    simp only [pow_one]
    ring

/-- **From the general form to (15).** If `log(α(n+j)/α(n)) = A j − δ² j² + ∑_{i=1}^{d} g_i j^i + o(δ^d)`
with `g_i = o(δ^i)` (`1 ≤ i ≤ d`) and `δ > 0`, then `α` has the GORZ expansion (15) in degree `d`. -/
theorem hasGORZExpansion_of_Icc_one {α : ℕ → ℝ} {d : ℕ} {A δ : ℕ → ℝ}
    (hδ : Tendsto δ atTop (𝓝 0)) (hδpos : ∀ n, 0 < δ n) {g : ℕ → ℕ → ℝ}
    (hg : ∀ i ∈ Icc 1 d, (fun n => g i n) =o[atTop] (fun n => δ n ^ i))
    (hexp : ∀ j ≤ d, (fun n => Real.log (α (n + j) / α n) -
      (A n * j - δ n ^ 2 * j ^ 2 + ∑ i ∈ Icc 1 d, g i n * (j : ℝ) ^ i)) =o[atTop]
        (fun n => δ n ^ d)) :
    HasGORZExpansion α d := by
  set g1 : ℕ → ℝ := fun n => if 1 ≤ d then g 1 n else 0 with hg1
  set g2 : ℕ → ℝ := fun n => if 2 ≤ d then g 2 n else 0 with hg2
  have hg2o : g2 =o[atTop] (fun n => δ n ^ 2) := by
    by_cases h : 2 ≤ d
    · simp only [hg2, if_pos h]; exact hg 2 (mem_Icc.2 ⟨by omega, h⟩)
    · simp only [hg2, if_neg h]; exact isLittleO_zero _ _
  set D : ℕ → ℝ := fun n => δ n ^ 2 - g2 n with hD
  set δ' : ℕ → ℝ := fun n => if 0 < D n then Real.sqrt (D n) else δ n with hδ'
  -- eventually `δ²/2 ≤ D ≤ 3δ²/2` and `δ'² = D`
  have hev : ∀ᶠ n in atTop, |g2 n| ≤ δ n ^ 2 / 2 := by
    have := hg2o.def (by norm_num : (0 : ℝ) < 1 / 2)
    filter_upwards [this] with n hn
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (δ n))] at hn
    linarith
  have hsq : ∀ᶠ n in atTop, δ' n ^ 2 = D n ∧ δ n ^ 2 / 2 ≤ D n ∧ D n ≤ 2 * δ n ^ 2 := by
    filter_upwards [hev] with n hn
    have hd2 : 0 < δ n ^ 2 := pow_pos (hδpos n) 2
    have h1 : δ n ^ 2 / 2 ≤ D n := by simp only [hD]; linarith [neg_abs_le (g2 n), le_abs_self (g2 n)]
    have h2 : D n ≤ 2 * δ n ^ 2 := by simp only [hD]; linarith [neg_abs_le (g2 n)]
    have hpos : 0 < D n := by linarith
    refine ⟨?_, h1, h2⟩
    simp only [hδ', if_pos hpos]
    exact Real.sq_sqrt hpos.le
  have hO1 : ∀ i, (fun n => δ n ^ i) =O[atTop] (fun n => δ' n ^ i) := fun i =>
    isBigO_pow_of_sq_le (hsq.mono fun n ⟨h1, h2, _⟩ => by rw [h1]; linarith) i
  have hO2 : ∀ i, (fun n => δ' n ^ i) =O[atTop] (fun n => δ n ^ i) := fun i =>
    isBigO_pow_of_sq_le (hsq.mono fun n ⟨h1, _, h3⟩ => by rw [h1]; linarith) i
  refine ⟨fun n => A n + g1 n, δ', g, ?_, ?_, ?_, ?_⟩
  · have := (hO2 1).trans_tendsto (by simpa using hδ)
    simpa using this
  · intro n
    simp only [hδ']
    split_ifs with h
    · exact (Real.sqrt_pos.2 h).ne'
    · exact (hδpos n).ne'
  · intro i hi
    exact (hg i (mem_Icc.2 ⟨by rw [mem_Icc] at hi; omega, (mem_Icc.1 hi).2⟩)).trans_isBigO (hO1 i)
  · intro j hj
    refine ((hexp j hj).trans_isBigO (hO1 d)).congr' (hsq.mono fun n ⟨h1, _, _⟩ => ?_)
      (Eventually.of_forall fun _ => rfl)
    beta_reduce
    rw [sum_Icc_one_split g d n (j : ℝ), h1]
    simp only [hD, hg1, hg2]
    ring

/-- **The expansion (15) for `γ`** (GORZ arXiv:1902.07321v2, §5.1; their Theorem 7 is the source
of it in the paper). For every `d`, `HasGORZExpansion xiGamma d`. -/
theorem xiGamma_hasGORZExpansion (d : ℕ) : HasGORZExpansion xiGamma d :=
  hasGORZExpansion_of_Icc_one tendsto_δX δX_pos (g := fun i n => (Gγ d n).coeff i)
    (fun i _ => isN_Gγ d i)
    (hexp_of_poly tendsto_δX (isN_Gγ d) (coeff_zero_Gγ d) (natDegree_Gγ d)
      (fun j hj => log_xiGamma_expansion d hj))

/-- GORZ Theorem 1 again, through the conditional theorem of `XiJensenLarge.Xi`. -/
theorem xiGamma_eventually_isHyperbolic' (d : ℕ) :
    ∀ᶠ n in atTop, IsHyperbolic (jensenPoly xiGamma d n) :=
  xiGamma_eventually_isHyperbolic_of_expansion (xiGamma_hasGORZExpansion d)

end XiJensenLarge
