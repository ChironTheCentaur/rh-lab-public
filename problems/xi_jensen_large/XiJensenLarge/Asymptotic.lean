import XiJensenLarge.Hermite
import XiJensenLarge.FiniteDiff

/-!
# Finite differences of `exp(−δ² j² + small)`: the Hermite limit

Let `δ n → 0`. A family `P : ℕ → ℝ[X]` (polynomials in the shift variable `j`) is
* `IsB δ P` if every coefficient of `X^D` is `O(δ^D)`;
* `IsN δ P` if every coefficient of `X^D` is `o(δ^D)`.

The main result, `fdv_sub_hc_isLittleO`, is the analytic heart of GORZ Theorem 3: if
`r_n(j) = exp(−δ_n² j² + G_n(j) + e_n(j))` for `j ≤ d`, where `G_n` is an `IsN` polynomial without
constant term and `e_n(j) = o(δ_n^d)`, then for `m + i ≤ d`
`fdv m r_n i = hc m · δ_n^m + o(δ_n^m)`.
-/

open Polynomial Finset Filter Topology Asymptotics

namespace XiJensenLarge

variable {δ : ℕ → ℝ}

/-! ### Powers of `δ` -/

theorem pow_isBigO_pow (hδ : Tendsto δ atTop (𝓝 0)) {a b : ℕ} (hab : a ≤ b) :
    (fun n => δ n ^ b) =O[atTop] (fun n => δ n ^ a) := by
  have h := (isBigO_refl (fun n => δ n ^ a) atTop).mul ((hδ.pow (b - a)).isBigO_one ℝ)
  refine (h.congr_left fun n => ?_).congr_right fun n => ?_
  · rw [← pow_add, Nat.add_sub_cancel' hab]
  · rw [mul_one]

theorem pow_isLittleO_pow (hδ : Tendsto δ atTop (𝓝 0)) {a b : ℕ} (hab : a < b) :
    (fun n => δ n ^ b) =o[atTop] (fun n => δ n ^ a) := by
  have h0 : Tendsto (fun n => δ n ^ (b - a)) atTop (𝓝 0) := by
    have := hδ.pow (b - a)
    rwa [zero_pow (by omega)] at this
  have h := (isBigO_refl (fun n => δ n ^ a) atTop).mul_isLittleO
    ((isLittleO_one_iff ℝ).2 h0)
  refine (h.congr' (Eventually.of_forall fun n => ?_) (Eventually.of_forall fun n => ?_))
  · simp only; rw [← pow_add, Nat.add_sub_cancel' hab.le]
  · simp only; rw [mul_one]

/-! ### `IsB` and `IsN` -/

/-- Every coefficient of `X^D` is `O(δ^D)`. -/
def IsB (δ : ℕ → ℝ) (P : ℕ → ℝ[X]) : Prop :=
  ∀ D, (fun n => (P n).coeff D) =O[atTop] (fun n => δ n ^ D)

/-- Every coefficient of `X^D` is `o(δ^D)`. -/
def IsN (δ : ℕ → ℝ) (P : ℕ → ℝ[X]) : Prop :=
  ∀ D, (fun n => (P n).coeff D) =o[atTop] (fun n => δ n ^ D)

variable {P Q : ℕ → ℝ[X]}

theorem IsN.isB (h : IsN δ P) : IsB δ P := fun D => (h D).isBigO

theorem IsB.congr (h : IsB δ P) (e : ∀ n, P n = Q n) : IsB δ Q := by
  intro D; simpa only [e] using h D

theorem IsN.congr (h : IsN δ P) (e : ∀ n, P n = Q n) : IsN δ Q := by
  intro D; simpa only [e] using h D

theorem isN_zero : IsN δ (fun _ => 0) := fun D => by
  simpa only [coeff_zero] using (isLittleO_zero (fun n => δ n ^ D) atTop)

theorem isB_one : IsB δ (fun _ => 1) := by
  intro D
  rcases D with _ | D
  · simpa only [coeff_one_zero, pow_zero] using (isBigO_refl (fun _ : ℕ => (1 : ℝ)) atTop)
  · simpa only [coeff_one, Nat.succ_ne_zero, ↓reduceIte] using
      (isBigO_zero (fun n => δ n ^ (D + 1)) atTop)

theorem IsB.add (hP : IsB δ P) (hQ : IsB δ Q) : IsB δ (fun n => P n + Q n) := fun D => by
  simpa only [coeff_add] using (hP D).add (hQ D)

theorem IsN.add (hP : IsN δ P) (hQ : IsN δ Q) : IsN δ (fun n => P n + Q n) := fun D => by
  simpa only [coeff_add] using (hP D).add (hQ D)

theorem IsN.sub (hP : IsN δ P) (hQ : IsN δ Q) : IsN δ (fun n => P n - Q n) := fun D => by
  simpa only [coeff_sub] using (hP D).sub (hQ D)

theorem IsB.const_mul (hP : IsB δ P) (c : ℝ) : IsB δ (fun n => C c * P n) := fun D => by
  simpa only [coeff_C_mul] using (hP D).const_mul_left c

theorem IsN.const_mul (hP : IsN δ P) (c : ℝ) : IsN δ (fun n => C c * P n) := fun D => by
  simpa only [coeff_C_mul] using (hP D).const_mul_left c

theorem IsB.mul (hP : IsB δ P) (hQ : IsB δ Q) : IsB δ (fun n => P n * Q n) := by
  intro D
  simp only [coeff_mul]
  refine IsBigO.fun_sum fun x hx => ?_
  rw [HasAntidiagonal.mem_antidiagonal] at hx
  have h := (hP x.1).mul (hQ x.2)
  refine h.congr_right fun n => ?_
  rw [← pow_add, hx]

theorem IsN.mul_isB (hP : IsN δ P) (hQ : IsB δ Q) : IsN δ (fun n => P n * Q n) := by
  intro D
  simp only [coeff_mul]
  refine IsLittleO.fun_sum fun x hx => ?_
  rw [HasAntidiagonal.mem_antidiagonal] at hx
  have h := (hP x.1).mul_isBigO (hQ x.2)
  refine h.congr_right fun n => ?_
  rw [← pow_add, hx]

theorem IsB.mul_isN (hP : IsB δ P) (hQ : IsN δ Q) : IsN δ (fun n => P n * Q n) :=
  (hQ.mul_isB hP).congr fun _ => mul_comm _ _

theorem IsB.pow (hP : IsB δ P) (k : ℕ) : IsB δ (fun n => P n ^ k) := by
  induction k with
  | zero => simpa only [pow_zero] using (isB_one : IsB δ fun _ => 1)
  | succ k ih => exact (ih.mul hP).congr fun _ => (pow_succ _ _).symm

theorem IsN.sum {ι : Type*} (s : Finset ι) {F : ι → ℕ → ℝ[X]} (h : ∀ i ∈ s, IsN δ (F i)) :
    IsN δ (fun n => ∑ i ∈ s, F i n) := by
  intro D
  simp only [finsetSum_coeff]
  exact IsLittleO.fun_sum fun i hi => h i hi D

/-- `(V₀ + G)^k − V₀^k` is negligible when `V₀` is `IsB` and `G` is `IsN`. -/
theorem pow_sub_pow_isN {V0 G : ℕ → ℝ[X]} (hV0 : IsB δ V0) (hG : IsN δ G) (k : ℕ) :
    IsN δ (fun n => (V0 n + G n) ^ k - V0 n ^ k) := by
  induction k with
  | zero => exact (isN_zero).congr fun _ => by simp
  | succ k ih =>
    have h1 := (hV0.add hG.isB).mul_isN ih
    have h2 := hG.mul_isB (hV0.pow k)
    exact (h1.add h2).congr fun n => by ring

/-! ### Evaluation -/

theorem eval_isBigO (hδ : Tendsto δ atTop (𝓝 0)) {V : ℕ → ℝ[X]} (hV : IsB δ V)
    (h0 : ∀ n, (V n).coeff 0 = 0) {L : ℕ} (hL : ∀ n, (V n).natDegree < L) (x : ℝ) :
    (fun n => (V n).eval x) =O[atTop] δ := by
  have e : ∀ n, (V n).eval x = ∑ D ∈ range L, x ^ D * (V n).coeff D := fun n => by
    rw [eval_eq_sum_range' (hL n)]; exact sum_congr rfl fun D _ => mul_comm _ _
  have hs : (fun n => ∑ D ∈ range L, x ^ D * (V n).coeff D) =O[atTop] δ := by
    refine IsBigO.fun_sum fun D _ => ?_
    rcases D with _ | D
    · simp only [h0, mul_zero]; exact isBigO_zero _ _
    · refine ((hV (D + 1)).trans ?_).const_mul_left _
      simpa only [pow_one] using pow_isBigO_pow hδ (a := 1) (b := D + 1) (by omega)
  exact hs.congr_left fun n => (e n).symm

/-- `exp(a + e) = ∑_{k ≤ d} a^k/k! + o(δ^d)` when `a = O(δ)` and `e = o(δ^d)`. -/
theorem exp_trunc (hδ : Tendsto δ atTop (𝓝 0)) (d : ℕ) {a e : ℕ → ℝ} (ha : a =O[atTop] δ)
    (he : e =o[atTop] (fun n => δ n ^ d)) :
    (fun n => Real.exp (a n + e n) - ∑ k ∈ range (d + 1), a n ^ k / (k.factorial : ℝ))
      =o[atTop] (fun n => δ n ^ d) := by
  have ha0 : Tendsto a atTop (𝓝 0) := ha.trans_tendsto hδ
  have he0 : Tendsto e atTop (𝓝 0) :=
    (isLittleO_one_iff ℝ).1 (he.trans_isBigO ((hδ.pow d).isBigO_one ℝ))
  -- part 1: `exp(a+e) − exp a = exp a · (exp e − 1)`
  have hexpa : (fun n => Real.exp (a n)) =O[atTop] (fun _ => (1 : ℝ)) :=
    ((Real.continuous_exp.tendsto 0).comp ha0).isBigO_one ℝ
  have hE : (fun n => Real.exp (e n) - 1) =O[atTop] e := by
    refine IsBigO.of_bound 2 ?_
    filter_upwards [he0.eventually (Metric.ball_mem_nhds 0 one_pos)] with n hn
    rw [Real.dist_eq, sub_zero] at hn
    simpa only [Real.norm_eq_abs] using Real.abs_exp_sub_one_le hn.le
  have p1 := (hexpa.mul_isLittleO (hE.trans_isLittleO he)).congr_right fun n => one_mul (δ n ^ d)
  -- part 2: Taylor remainder
  have p2 : (fun n => Real.exp (a n) - ∑ k ∈ range (d + 1), a n ^ k / (k.factorial : ℝ))
      =o[atTop] (fun n => δ n ^ d) := by
    have hb : (fun n => Real.exp (a n) - ∑ k ∈ range (d + 1), a n ^ k / (k.factorial : ℝ))
        =O[atTop] (fun n => a n ^ (d + 1)) := by
      refine IsBigO.of_bound (((d + 1).succ : ℝ) / ((d + 1).factorial * (d + 1 : ℕ))) ?_
      filter_upwards [ha0.eventually (Metric.ball_mem_nhds 0 one_pos)] with n hn
      rw [Real.dist_eq, sub_zero] at hn
      have := Real.exp_bound hn.le (n := d + 1) (by omega)
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_pow]
      linarith [this]
    exact hb.trans_isLittleO ((ha.pow (d + 1)).trans_isLittleO (pow_isLittleO_pow hδ (by omega)))
  refine (p1.add p2).congr (fun n => ?_) (fun n => by simp)
  rw [Real.exp_add]; ring

/-! ### The finite-difference limit -/

theorem hc_eq_sum (d m : ℕ) (hm : m ≤ d) (x : ℝ) :
    hc m = ∑ k ∈ range (d + 1),
      if 2 * k = m then 1 / (k.factorial : ℝ) * (-1) ^ k * fdX m (2 * k) x else 0 := by
  by_cases h : Even m
  · obtain ⟨k0, rfl⟩ := h
    rw [sum_eq_single k0]
    · rw [ite_eq_left (two_mul k0), two_mul, fdX_self, hc, ite_eq_left ⟨k0, rfl⟩,
        show (k0 + k0) / 2 = k0 by omega, pow_add, ← mul_pow]
      norm_num
      ring
    · intro b _ hb
      rw [ite_eq_right (by omega)]
    · intro hk0
      exact absurd (mem_range.2 (by omega)) hk0
  · rw [hc, ite_eq_right h, eq_comm]
    refine sum_eq_zero fun k _ => ?_
    rw [ite_eq_right]
    rintro rfl
    exact h ⟨k, two_mul k⟩

/-- The Gaussian main term `V₀ = −δ² X²`. -/
theorem isB_gauss : IsB δ (fun n => C (-(δ n) ^ 2) * X ^ 2) := by
  intro D
  simp only [coeff_C_mul_X_pow]
  split_ifs with h
  · subst h; exact (isBigO_refl (fun n => δ n ^ 2) atTop).neg_left
  · exact isBigO_zero _ _

/-- **Finite differences of `exp(−δ² j² + G(j) + e(j))`.** For `i + m ≤ d`,
`fdv m r i = hc m · δ^m + o(δ^m)`. -/
theorem fdv_sub_hc_isLittleO (hδ : Tendsto δ atTop (𝓝 0)) (d : ℕ) {G : ℕ → ℝ[X]}
    (hG : IsN δ G) (hG0 : ∀ n, (G n).coeff 0 = 0) {L0 : ℕ} (hGdeg : ∀ n, (G n).natDegree ≤ L0)
    {r e : ℕ → ℕ → ℝ}
    (hr : ∀ n, ∀ j ≤ d, r n j = Real.exp ((C (-(δ n) ^ 2) * X ^ 2 + G n).eval (j : ℝ) + e n j))
    (he : ∀ j ≤ d, (fun n => e n j) =o[atTop] (fun n => δ n ^ d)) {m i : ℕ} (hmi : i + m ≤ d) :
    (fun n => fdv m (r n) i - hc m * δ n ^ m) =o[atTop] (fun n => δ n ^ m) := by
  set V0 : ℕ → ℝ[X] := fun n => C (-(δ n) ^ 2) * X ^ 2 with hV0def
  set V : ℕ → ℝ[X] := fun n => V0 n + G n with hVdef
  have hV0 : IsB δ V0 := isB_gauss
  have hV : IsB δ V := hV0.add hG.isB
  have hVc0 : ∀ n, (V n).coeff 0 = 0 := fun n => by
    simp [hVdef, hV0def, hG0]
  have hV0deg : ∀ n, (V0 n).natDegree ≤ L0 + 2 := fun n =>
    (natDegree_C_mul_X_pow_le _ _).trans (by omega)
  have hVdeg : ∀ n, (V n).natDegree ≤ L0 + 2 := fun n =>
    (natDegree_add_le _ _).trans (max_le (hV0deg n) ((hGdeg n).trans (by omega)))
  set T : ℕ → ℝ[X] := fun n => ∑ k ∈ range (d + 1), C (1 / (k.factorial : ℝ)) * V n ^ k with hT
  set T0 : ℕ → ℝ[X] := fun n => ∑ k ∈ range (d + 1), C (1 / (k.factorial : ℝ)) * V0 n ^ k
    with hT0
  have hm : m ≤ d := by omega
  -- part 1: the exponential remainder
  have p1 : (fun n => fdv m (fun j => r n j - (T n).eval (j : ℝ)) i) =o[atTop]
      (fun n => δ n ^ m) := by
    unfold fdv
    refine IsLittleO.fun_sum fun l hl => ?_
    rw [mem_range] at hl
    have hj : i + l ≤ d := by omega
    have ha := eval_isBigO hδ hV hVc0 (L := L0 + 3) (fun n => by have := hVdeg n; omega)
      ((i + l : ℕ) : ℝ)
    have h := exp_trunc hδ d ha (he (i + l) hj)
    refine (IsLittleO.const_mul_left (h.trans_isBigO (pow_isBigO_pow hδ hm))
      ((m.choose l : ℝ) * (-1) ^ l)).congr
      (fun n => ?_) (fun n => rfl)
    beta_reduce
    rw [hr n (i + l) hj]
    simp only [hT, hVdef, hV0def, eval_finsetSum, eval_mul, eval_C, eval_pow]
    congr 2
    exact sum_congr rfl fun k _ => by ring
  -- part 2: the negligible polynomial `T − T0`
  have hTN : IsN δ (fun n => T n - T0 n) := by
    have := IsN.sum (range (d + 1)) (fun k _ => (pow_sub_pow_isN hV0 hG k).const_mul
      (1 / (k.factorial : ℝ)))
    refine this.congr fun n => ?_
    simp only [hT, hT0, hVdef, ← sum_sub_distrib, mul_sub]
  have hTdeg : ∀ n, (T n - T0 n).natDegree < d * (L0 + 2) + 1 := by
    intro n
    have h1 : (T n).natDegree ≤ d * (L0 + 2) := natDegree_sum_le_of_forall_le _ _ fun k hk =>
      (natDegree_C_mul_le _ _).trans ((natDegree_pow_le).trans
        (Nat.mul_le_mul (by rw [mem_range] at hk; omega) (hVdeg n)))
    have h2 : (T0 n).natDegree ≤ d * (L0 + 2) := natDegree_sum_le_of_forall_le _ _ fun k hk =>
      (natDegree_C_mul_le _ _).trans ((natDegree_pow_le).trans
        (Nat.mul_le_mul (by rw [mem_range] at hk; omega) (hV0deg n)))
    have := natDegree_sub_le (T n) (T0 n)
    omega
  have p2 : (fun n => fdv m (fun j => (T n - T0 n).eval (j : ℝ)) i) =o[atTop]
      (fun n => δ n ^ m) := by
    have e : ∀ n, fdv m (fun j => (T n - T0 n).eval (j : ℝ)) i =
        ∑ D ∈ range (d * (L0 + 2) + 1), fdX m D i * (T n - T0 n).coeff D := fun n => by
      rw [fdv_eval m _ (hTdeg n)]; exact sum_congr rfl fun D _ => mul_comm _ _
    refine (?_ : (fun n => ∑ D ∈ range (d * (L0 + 2) + 1), fdX m D i * (T n - T0 n).coeff D)
      =o[atTop] _).congr_left fun n => (e n).symm
    refine IsLittleO.fun_sum fun D _ => ?_
    by_cases hD : D < m
    · simp only [fdX_eq_zero_of_lt hD, zero_mul]; exact isLittleO_zero _ _
    · exact ((hTN D).trans_isBigO (pow_isBigO_pow hδ (by omega))).const_mul_left _
  -- part 3: the Gaussian main term
  have e3 : ∀ n, fdv m (fun j => (T0 n).eval (j : ℝ)) i =
      ∑ k ∈ range (d + 1), 1 / (k.factorial : ℝ) * (-1) ^ k * fdX m (2 * k) i * δ n ^ (2 * k) := by
    intro n
    simp only [fdv, fdX, hT0, hV0def, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X, mul_sum, sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun k _ => sum_congr rfl fun l _ => ?_
    push_cast
    rw [mul_pow, ← pow_mul, neg_pow (δ n ^ 2), ← pow_mul]
    ring
  have p3 : (fun n => fdv m (fun j => (T0 n).eval (j : ℝ)) i - hc m * δ n ^ m) =o[atTop]
      (fun n => δ n ^ m) := by
    have e : ∀ n, fdv m (fun j => (T0 n).eval (j : ℝ)) i - hc m * δ n ^ m =
        ∑ k ∈ range (d + 1), (1 / (k.factorial : ℝ) * (-1) ^ k * fdX m (2 * k) i * δ n ^ (2 * k) -
          (if 2 * k = m then 1 / (k.factorial : ℝ) * (-1) ^ k * fdX m (2 * k) i else 0) *
            δ n ^ m) := fun n => by
      rw [e3, hc_eq_sum d m hm (i : ℝ), sum_mul, ← sum_sub_distrib]
    refine (?_ : (fun n => ∑ k ∈ range (d + 1), (1 / (k.factorial : ℝ) * (-1) ^ k * fdX m (2 * k) i *
      δ n ^ (2 * k) - (if 2 * k = m then 1 / (k.factorial : ℝ) * (-1) ^ k * fdX m (2 * k) i else 0) *
        δ n ^ m)) =o[atTop] _).congr_left fun n => (e n).symm
    refine IsLittleO.fun_sum fun k _ => ?_
    rcases lt_trichotomy (2 * k) m with h | h | h
    · simp only [fdX_eq_zero_of_lt h, ite_eq_right h.ne, mul_zero, zero_mul, sub_zero]
      exact isLittleO_zero _ _
    · rw [ite_eq_left h, h]; simp only [sub_self]; exact isLittleO_zero _ _
    · simp only [ite_eq_right h.ne', zero_mul, sub_zero]
      exact (pow_isLittleO_pow hδ h).const_mul_left _
  refine ((p1.add p2).add p3).congr (fun n => ?_) (fun n => rfl)
  simp only [fdv, ← sum_add_distrib, eval_sub]
  rw [← add_sub_assoc, ← sum_add_distrib]; congr 1
  refine sum_congr rfl fun l _ => by ring

/-- The normalised finite difference converges: `fdv m r i / δ^m → hc m`. -/
theorem tendsto_fdv_div (hδ : Tendsto δ atTop (𝓝 0)) (hδ0 : ∀ n, δ n ≠ 0) (d : ℕ)
    {G : ℕ → ℝ[X]} (hG : IsN δ G) (hG0 : ∀ n, (G n).coeff 0 = 0) {L0 : ℕ}
    (hGdeg : ∀ n, (G n).natDegree ≤ L0) {r e : ℕ → ℕ → ℝ}
    (hr : ∀ n, ∀ j ≤ d, r n j = Real.exp ((C (-(δ n) ^ 2) * X ^ 2 + G n).eval (j : ℝ) + e n j))
    (he : ∀ j ≤ d, (fun n => e n j) =o[atTop] (fun n => δ n ^ d)) {m i : ℕ} (hmi : i + m ≤ d) :
    Tendsto (fun n => fdv m (r n) i / δ n ^ m) atTop (𝓝 (hc m)) := by
  have h := (fdv_sub_hc_isLittleO hδ d hG hG0 hGdeg hr he hmi).tendsto_div_nhds_zero
  have h' := h.add_const (hc m)
  rw [zero_add] at h'
  refine h'.congr fun n => ?_
  have : δ n ^ m ≠ 0 := pow_ne_zero _ (hδ0 n)
  field_simp
  ring

end XiJensenLarge
