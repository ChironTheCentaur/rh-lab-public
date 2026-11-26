import XiJensenLarge.Concentration
import XiJensenLarge.CombExpansion

/-!
# The moment factor of `γ(n+j)/γ(n)`

With `s = 2n`, `μ(2n+2j)/μ(2n) = e^{2j y₀} E_j(n)` (`moment_ratio`), where
`E_j(n) = ∫ e^{2jz} wΦ / ∫ wΦ` and `z = y − y₀(2n)`. Taylor-expanding `e^{2jz}` to order `d` and using
`concentration` for every moment,

  `E_j(n) = 1 + W_n(j) + O(ε^{d+1})`,   `W_n = ∑_{k=1}^{d} 2^k m_k(n)/k! X^k`,  `|m_k(n)| ≤ K ε^k`,

with `ε(n) = λ(2n)^{−1/2}`, and `ε = o(δ)` because `λ(2n) ≥ u₀(2n)(2n+1)/8` and `u₀ → ∞`
(`εN_isLittleO`). Hence `W` is negligible (`isN_W`), and so is its logarithm
`Lg_n = ∑_{i<d} (−1)^i/(i+1) W_n^{i+1}`: `log E_j(n) = Lg_n(j) + o(δ^d)` (`log_moment_expansion`).
-/

open Real Polynomial MeasureTheory Finset Filter Asymptotics Topology DeBruijnNewman
open scoped Nat

noncomputable section

namespace XiJensenLarge

/-! ### Exponential Taylor remainder -/

lemma abs_exp_sub_sum_le (d : ℕ) (x : ℝ) :
    |exp x - ∑ k ∈ range (d + 1), x ^ k / k !| ≤ (d + 2) * (|x| ^ (d + 1) * exp |x|) := by
  have he1 : 1 ≤ exp |x| := one_le_exp (abs_nonneg x)
  have hx0 := abs_nonneg x
  rcases le_or_gt |x| 1 with hx | hx
  · have h := Real.exp_bound hx (n := d + 1) (by omega)
    refine h.trans ?_
    have hf : (1 : ℝ) ≤ (d + 1).factorial := by exact_mod_cast Nat.factorial_pos _
    have hq : ((d + 1).succ : ℝ) / ((d + 1).factorial * ((d + 1 : ℕ) : ℝ)) ≤ d + 2 := by
      rw [div_le_iff₀ (by positivity)]
      push_cast
      have : (1 : ℝ) ≤ (d + 1)! * (d + 1) :=
        one_le_mul_of_one_le_of_one_le hf (by linarith [(Nat.cast_nonneg d : (0 : ℝ) ≤ d)])
      nlinarith
    have hp : 0 ≤ |x| ^ (d + 1) := by positivity
    calc |x| ^ (d + 1) * (((d + 1).succ : ℝ) / ((d + 1).factorial * ((d + 1 : ℕ) : ℝ)))
        ≤ |x| ^ (d + 1) * (d + 2) := mul_le_mul_of_nonneg_left hq hp
      _ ≤ (d + 2) * (|x| ^ (d + 1) * exp |x|) := by
          have := mul_le_mul_of_nonneg_left he1 hp
          nlinarith
  · have hpow : ∀ k ∈ range (d + 1), |x ^ k / k !| ≤ |x| ^ (d + 1) := fun k hk => by
      rw [abs_div, abs_pow, Nat.abs_cast]
      have hk' : k ≤ d + 1 := by rw [mem_range] at hk; omega
      have : |x| ^ k ≤ |x| ^ (d + 1) := pow_le_pow_right₀ hx.le hk'
      have hf : (1 : ℝ) ≤ k ! := by exact_mod_cast Nat.factorial_pos _
      exact (div_le_self (by positivity) hf).trans this
    have hs : |∑ k ∈ range (d + 1), x ^ k / k !| ≤ (d + 1) * |x| ^ (d + 1) := by
      refine (abs_sum_le_sum_abs _ _).trans ?_
      refine (sum_le_sum hpow).trans ?_
      simp
    have hexp : |exp x| ≤ exp |x| := by rw [abs_of_pos (exp_pos x)]; exact exp_le_exp.2 (le_abs_self x)
    have h1 : 1 ≤ |x| ^ (d + 1) := one_le_pow₀ hx.le
    have hp : 0 ≤ |x| ^ (d + 1) := by positivity
    calc |exp x - ∑ k ∈ range (d + 1), x ^ k / k !|
        ≤ |exp x| + |∑ k ∈ range (d + 1), x ^ k / k !| := abs_sub _ _
      _ ≤ exp |x| + (d + 1) * |x| ^ (d + 1) := add_le_add hexp hs
      _ ≤ (d + 2) * (|x| ^ (d + 1) * exp |x|) := by
          have a1 := mul_le_mul_of_nonneg_right h1 (exp_pos |x|).le
          have a2 := mul_le_mul_of_nonneg_left he1 hp
          nlinarith

/-! ### Notation for `s = 2n` -/

/-- `s = 2n`. -/
def sN (n : ℕ) : ℝ := 2 * n

lemma sN_nonneg (n : ℕ) : 0 ≤ sN n := by unfold sN; positivity

/-- The total mass `∫ wΦ(2n) = μ(2n)`. -/
def mass (n : ℕ) : ℝ := ∫ y, wΦ (sN n) y

lemma mass_eq (n : ℕ) : mass n = XiTaylor.moment (2 * n) := by
  rw [moment_eq_integral, mass]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp only [wΦ, sN]; push_cast; ring_nf

lemma mass_pos (n : ℕ) : 0 < mass n := by rw [mass_eq]; exact XiTaylor.moment_pos _

/-- The normalised `k`-th moment of `z = y − y₀`. -/
def mk (n k : ℕ) : ℝ := (∫ y, (y - y0 (sN n)) ^ k * wΦ (sN n) y) / mass n

/-- `E_j(n) = ∫ e^{2jz} wΦ / ∫ wΦ`. -/
def Ej (n j : ℕ) : ℝ := (∫ y, exp (2 * j * (y - y0 (sN n))) * wΦ (sN n) y) / mass n

/-- `ε(n) = λ(2n)^{−1/2}`. -/
def εN (n : ℕ) : ℝ := 1 / Real.sqrt (lam (sN n))

lemma εN_pos (n : ℕ) : 0 < εN n := by
  unfold εN; have := Real.sqrt_pos.2 (lam_pos (sN n)); positivity

lemma moment_ratio (n j : ℕ) :
    XiTaylor.moment (2 * (n + j)) / XiTaylor.moment (2 * n) = exp (2 * j * y0 (sN n)) * Ej n j := by
  rw [← mass_eq, ← mass_eq, Ej, mul_div_assoc', ← integral_const_mul, mass]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  have e : (sN (n + j) + 1) * y =
      2 * j * y0 (sN n) + (2 * j * (y - y0 (sN n)) + (sN n + 1) * y) := by
    simp only [sN]; push_cast; ring
  simp only [wΦ]
  rw [e, exp_add, exp_add]; ring

/-! ### The good range of `n` -/

lemma tendsto_u0_sN : Tendsto (fun n => u0 (sN n)) atTop atTop :=
  tendsto_u0.comp (by
    unfold sN
    exact Tendsto.const_mul_atTop (by norm_num) tendsto_natCast_atTop_atTop)

lemma tendsto_bS_sN : Tendsto (fun n => bS (sN n)) atTop atTop := by
  -- `λ(2n) ≥ u₀(2n)(2n+1)/8 ≥ u₀(2n)/8`
  have h : Tendsto (fun n => u0 (sN n) / 8) atTop atTop :=
    tendsto_u0_sN.atTop_div_const (by norm_num)
  have hl : Tendsto (fun n => lam (sN n)) atTop atTop := by
    refine tendsto_atTop_mono (fun n => ?_) h
    have := lam_ge (sN_nonneg n)
    have hu := u0_pos (sN n)
    have hs := sN_nonneg n
    nlinarith
  have := (Real.tendsto_sqrt_atTop.comp hl).atTop_div_const (by norm_num : (0 : ℝ) < 10)
  exact this

lemma eventually_good (T : ℝ) :
    ∀ᶠ n in atTop, 1 / 4 ≤ u0 (sN n) ∧ T ≤ bS (sN n) / 4 := by
  filter_upwards [tendsto_u0_sN.eventually_ge_atTop (1 / 4),
    (tendsto_bS_sN.atTop_div_const (by norm_num : (0 : ℝ) < 4)).eventually_ge_atTop T]
    with n h1 h2
  exact ⟨h1, h2⟩

/-- `ε = o(δ)`. -/
lemma εN_isLittleO : εN =o[atTop] δX := by
  refine IsLittleO.of_bound fun c hc => ?_
  filter_upwards [tendsto_u0_sN.eventually_ge_atTop (8 / c ^ 2), eventually_ge_atTop 1] with n hu hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hs := sN_nonneg n
  have hu0 := u0_pos (sN n)
  have hl := lam_pos (sN n)
  have hlg := lam_ge hs
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (εN_pos n), abs_of_pos (δX_pos n)]
  -- compare squares
  have hsq : εN n ^ 2 ≤ (c * δX n) ^ 2 := by
    rw [εN, div_pow, one_pow, Real.sq_sqrt hl.le, mul_pow, δX_sq hn]
    rw [div_le_iff₀ hl]
    have h8 : 8 ≤ c ^ 2 * u0 (sN n) := by
      rw [div_le_iff₀ (by positivity)] at hu; linarith
    simp only [sN] at hlg h8 hu0 ⊢
    rw [show c ^ 2 * (1 / (2 * (n : ℝ))) * lam (2 * n) = (c ^ 2 * lam (2 * n)) / (2 * n) by ring,
      le_div_iff₀ (by positivity)]
    nlinarith
  exact (pow_le_pow_iff_left₀ (εN_pos n).le (by have := δX_pos n; positivity) (by norm_num)).1 hsq

/-! ### Moments -/

lemma integrable_zpow {n : ℕ} (hu : 1 / 4 ≤ u0 (sN n)) (k : ℕ) :
    Integrable (fun y => (y - y0 (sN n)) ^ k * wΦ (sN n) y) := by
  have hb : (0 : ℝ) ≤ bS (sN n) / 4 := by have := bS_pos (sN n); positivity
  refine (integrable_momInt (sN_nonneg n) hu k le_rfl hb).mono' ?_
    (Eventually.of_forall fun y => ?_)
  · have := continuous_wΦ (sN n)
    exact (by fun_prop : Continuous fun y => (y - y0 (sN n)) ^ k * wΦ (sN n) y).aestronglyMeasurable
  · rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg (wΦ_nonneg _ _), momInt]
    simp

lemma abs_mk_le {n : ℕ} (hu : 1 / 4 ≤ u0 (sN n)) (k : ℕ) : |mk n k| ≤ Kc k * εN n ^ k := by
  have hb : (0 : ℝ) ≤ bS (sN n) / 4 := by have := bS_pos (sN n); positivity
  have hc := concentration (sN_nonneg n) hu k le_rfl hb
  have hm := mass_pos n
  rw [mk, abs_div, abs_of_pos hm, div_le_iff₀ hm]
  refine (abs_integral_le_integral_abs).trans ?_
  refine le_trans (le_of_eq ?_) hc
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp only [momInt, abs_mul, abs_pow, abs_of_nonneg (wΦ_nonneg _ _), zero_mul, exp_zero, mul_one]

lemma mk_isBigO (k : ℕ) : (fun n => mk n k) =O[atTop] (fun n => εN n ^ k) := by
  refine IsBigO.of_bound (Kc k) ?_
  filter_upwards [eventually_good 0] with n hn
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (pow_pos (εN_pos n) k)]
  exact abs_mk_le hn.1 k

lemma mk_zero (n : ℕ) : mk n 0 = 1 := by
  rw [mk]; simp only [pow_zero, one_mul]; exact div_self (mass_pos n).ne'

/-! ### The expansion of `E_j` -/

/-- `W_n = ∑_{k<d} 2^{k+1} m_{k+1}(n)/(k+1)! X^{k+1}`. -/
def W (d n : ℕ) : ℝ[X] := ∑ k ∈ range d, C (2 ^ (k + 1) * mk n (k + 1) / (k + 1) !) * X ^ (k + 1)

lemma coeff_W (d n p : ℕ) :
    (W d n).coeff p = if 1 ≤ p ∧ p ≤ d then 2 ^ p * mk n p / p ! else 0 := by
  simp only [W, finsetSum_coeff, coeff_C_mul_X_pow]
  rcases p with _ | p
  · simp
  · by_cases hp : p < d
    · rw [Finset.sum_eq_single p (fun b _ hb => if_neg (by omega))
        (fun h => absurd (mem_range.2 hp) h), if_pos rfl, if_pos ⟨by omega, by omega⟩]
    · rw [if_neg (by omega)]
      exact Finset.sum_eq_zero fun k hk => if_neg (by rw [mem_range] at hk; omega)

lemma isN_W (d : ℕ) : IsN δX (W d) := by
  intro p
  simp only [coeff_W]
  split_ifs with hp
  · have h1 : (fun n => 2 ^ p * mk n p / p !) =O[atTop] (fun n => εN n ^ p) :=
      ((mk_isBigO p).const_mul_left (2 ^ p / (p ! : ℝ))).congr_left (fun n => by ring)
    exact h1.trans_isLittleO (εN_isLittleO.pow (by omega))
  · exact isLittleO_zero _ _

lemma coeff_zero_W (d n : ℕ) : (W d n).coeff 0 = 0 := by simp [coeff_W]

lemma natDegree_W (d n : ℕ) : (W d n).natDegree ≤ d :=
  natDegree_sum_le_of_forall_le _ _ fun k hk =>
    (natDegree_C_mul_X_pow_le _ _).trans (by rw [mem_range] at hk; omega)

lemma eval_W (d n j : ℕ) :
    (W d n).eval (j : ℝ) = ∑ k ∈ range d, (2 * j : ℝ) ^ (k + 1) / (k + 1) ! * mk n (k + 1) := by
  simp only [W, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X]
  refine sum_congr rfl fun k _ => by rw [mul_pow]; ring

/-- `E_j(n) = 1 + W_n(j) + O(ε^{d+1})`. -/
lemma Ej_expansion (d : ℕ) {j : ℕ} (hj : j ≤ d) :
    (fun n => Ej n j - 1 - (W d n).eval (j : ℝ)) =O[atTop] (fun n => εN n ^ (d + 1)) := by
  refine IsBigO.of_bound ((d + 2) * (2 * j) ^ (d + 1) * Kc (d + 1)) ?_
  filter_upwards [eventually_good (2 * j)] with n ⟨hu, hT⟩
  set s := sN n with hsdef
  set w := wΦ s with hw
  set z : ℝ → ℝ := fun y => y - y0 s with hz
  have hm := mass_pos n
  have hT0 : (0 : ℝ) ≤ 2 * j := by positivity
  -- integrability
  have hint : ∀ k, Integrable (fun y => (y - y0 s) ^ k * w y) := integrable_zpow hu
  set R : ℝ → ℝ := fun y => exp (2 * j * (y - y0 s)) -
    ∑ k ∈ range (d + 1), (2 * j * (y - y0 s)) ^ k / k ! with hR
  have hRb : ∀ y, |R y * w y| ≤ (d + 2) * (2 * j) ^ (d + 1) * momInt s (d + 1) (2 * j) y := by
    intro y
    have h := abs_exp_sub_sum_le d (2 * j * (y - y0 s))
    rw [abs_mul, abs_of_nonneg (wΦ_nonneg _ _), momInt]
    rw [abs_mul, abs_of_nonneg hT0, mul_pow] at h
    have hw0 := wΦ_nonneg s y
    calc |R y| * w y ≤ (d + 2) * ((2 * j) ^ (d + 1) * |y - y0 s| ^ (d + 1) *
          exp (2 * j * |y - y0 s|)) * w y := mul_le_mul_of_nonneg_right h hw0
      _ = _ := by ring
  have hRint : Integrable (fun y => R y * w y) := by
    refine ((integrable_momInt (sN_nonneg n) hu (d + 1) hT0 hT).const_mul
      ((d + 2) * (2 * j) ^ (d + 1))).mono' ?_ (Eventually.of_forall fun y => ?_)
    · have := continuous_wΦ s
      exact (by simp only [hR]; fun_prop : Continuous fun y => R y * w y).aestronglyMeasurable
    · rw [Real.norm_eq_abs]; exact hRb y
  have hsplit : ∀ y, exp (2 * j * (y - y0 s)) * w y =
      ∑ k ∈ range (d + 1), (2 * j : ℝ) ^ k / k ! * ((y - y0 s) ^ k * w y) + R y * w y := by
    intro y
    simp only [hR]
    rw [sub_mul, sum_mul]
    have : ∀ k ∈ range (d + 1), (2 * j * (y - y0 s)) ^ k / k ! * w y =
        (2 * j : ℝ) ^ k / k ! * ((y - y0 s) ^ k * w y) := fun k _ => by rw [mul_pow]; ring
    rw [sum_congr rfl this]
    ring
  have hI : ∫ y, exp (2 * j * (y - y0 s)) * w y =
      ∑ k ∈ range (d + 1), (2 * j : ℝ) ^ k / k ! * (∫ y, (y - y0 s) ^ k * w y) +
        ∫ y, R y * w y := by
    rw [integral_congr_ae (Eventually.of_forall hsplit), integral_add
      (integrable_finsetSum _ fun k _ => (hint k).const_mul _) hRint,
      integral_finsetSum _ fun k _ => (hint k).const_mul _]
    exact congrArg₂ (· + ·) (sum_congr rfl fun k _ => integral_const_mul ((2 * j : ℝ) ^ k / k !) _)
      rfl
  -- divide by the mass
  have hEj : Ej n j - 1 - (W d n).eval (j : ℝ) = (∫ y, R y * w y) / mass n := by
    rw [Ej, ← hsdef, ← hw, hI, add_div, sum_div, sum_range_succ', eval_W]
    have h0 : (2 * j : ℝ) ^ 0 / (0 : ℕ) ! * (∫ y, (y - y0 s) ^ 0 * w y) / mass n = 1 := by
      have := mk_zero n
      rw [mk] at this
      simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_mul] at this ⊢
      exact this
    rw [h0]
    have hk : ∀ k ∈ range d, (2 * j : ℝ) ^ (k + 1) / (k + 1) ! * (∫ y, (y - y0 s) ^ (k + 1) * w y) /
        mass n = (2 * j : ℝ) ^ (k + 1) / (k + 1) ! * mk n (k + 1) := fun k _ => by
      rw [mk, ← hsdef, ← hw]; ring
    rw [sum_congr rfl hk]
    ring
  rw [hEj, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (pow_pos (εN_pos n) _), abs_div,
    abs_of_pos hm, div_le_iff₀ hm]
  have hc := concentration (sN_nonneg n) hu (d + 1) hT0 hT
  calc |∫ y, R y * w y| ≤ ∫ y, |R y * w y| := abs_integral_le_integral_abs
    _ ≤ ∫ y, (d + 2) * (2 * j) ^ (d + 1) * momInt s (d + 1) (2 * j) y :=
        integral_mono hRint.abs ((integrable_momInt (sN_nonneg n) hu (d + 1) hT0 hT).const_mul _)
          hRb
    _ = (d + 2) * (2 * j) ^ (d + 1) * ∫ y, momInt s (d + 1) (2 * j) y := integral_const_mul _ _
    _ ≤ (d + 2) * (2 * j) ^ (d + 1) * (Kc (d + 1) * (1 / Real.sqrt (lam s)) ^ (d + 1) * mass n) :=
        mul_le_mul_of_nonneg_left hc (by positivity)
    _ = (d + 2) * (2 * j) ^ (d + 1) * Kc (d + 1) * εN n ^ (d + 1) * mass n := by
        rw [εN, ← hsdef]; ring

end XiJensenLarge
