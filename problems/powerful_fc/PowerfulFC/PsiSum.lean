import PowerfulFC.Hyperbola
import LeanClassics.VanDerCorputSecond

/-!
# Rung BG2: the second-derivative bound for sums of the sawtooth `ψ`

`ψ t = {t} − 1/2` (BG1). Main results, all unconditional:

* `abs_sum_psi_le_delta`: if `λ ≤ f'' ≤ αλ` on `[m, m + N − 1]` (`λ > 0`), then for every `0 < Δ ≤ 1/2`,
  `|∑_{n<N} ψ(f(m + n))| ≤ NΔ/2 + 4αN√(λ/Δ) + 7/√λ`.
* `abs_sum_psi_le`: the same with `Δ = λ^{1/3}`:
  `|∑_{n<N} ψ(f(m + n))| ≤ (1/2 + 4α) N λ^{1/3} + 7 λ^{−1/2}`.

This is the classical van der Corput bound `∑ ψ(f(n)) ≪ N λ^{1/3} + λ^{−1/2}` (e.g. Graham–Kolesnik,
*Van der Corput's method of exponential sums*, Ch. 1 + Thm 2.2; Krätzel, *Lattice points*, Thm 1.9 type), with explicit
constants.

Proof (no truncated Fourier series of `ψ` is needed).
1. `P x = B₂({x}) = {x}² − {x} + 1/6` has the absolutely convergent expansion
   `π² P x = ∑_{h ≥ 1} cos(2πhx)/h²` (Mathlib `hasSum_one_div_nat_pow_mul_cos`, `k = 1`).
2. Sandwich (`P_add_sub_le`, `le_P_sub_sub`): for `0 ≤ Δ ≤ 1`,
   `(P(x + Δ) − P x)/(2Δ) − Δ/2 ≤ ψ x ≤ (P x − P(x − Δ))/(2Δ) + Δ/2` (exact algebra on `{x}`; `P' = 2ψ`).
3. Summing over `n` and expanding `P` (step 1): the shifted differences are `Re((e(h(c+Δ)) − e(hc)) S_h)/(π² h²)`
   with `S_h = ∑_n e(h f(m+n))`, and `|e(hΔ) − 1| ≤ min(2, 2πhΔ)`.
4. `‖S_h‖ ≤ 4α N √(hλ) + 7/√(hλ)` (`LeanClassics.VanDerCorput.van_der_corput_second` on `h f`), and the
   `h`-series is split at `H = ⌊1/Δ⌋`.
-/

open Finset Real LeanClassics.VanDerCorput

noncomputable section

namespace PowerfulFC.BG2

open PowerfulFC.BG1 (ψ)

/-- `P x = B₂({x}) = {x}² − {x} + 1/6`, the periodic second Bernoulli function. -/
def P (x : ℝ) : ℝ := Int.fract x ^ 2 - Int.fract x + 1 / 6

/-- **Fourier series of `P`**: `∑_{h ≥ 0} cos(2πhx)/h² = π² P x` (the `h = 0` term is `0` since `1/0 = 0`). -/
theorem hasSum_cos_P (x : ℝ) :
    HasSum (fun h : ℕ => 1 / (h : ℝ) ^ 2 * Real.cos (2 * π * h * x)) (π ^ 2 * P x) := by
  have hI : Int.fract x ∈ Set.Icc (0 : ℝ) 1 := ⟨Int.fract_nonneg x, (Int.fract_lt_one x).le⟩
  have h := hasSum_one_div_nat_pow_mul_cos (k := 1) one_ne_zero hI
  have hfun : (fun h : ℕ => 1 / (h : ℝ) ^ (2 * 1) * Real.cos (2 * π * h * Int.fract x)) =
      (fun h : ℕ => 1 / (h : ℝ) ^ 2 * Real.cos (2 * π * h * x)) := by
    funext h
    congr 1
    have : 2 * π * h * Int.fract x = 2 * π * h * x - ((h * ⌊x⌋ : ℤ) : ℝ) * (2 * π) := by
      rw [Int.fract]; push_cast; ring
    rw [this, Real.cos_sub_int_mul_two_pi]
  rw [hfun] at h
  convert h using 1
  change _ = _ * bernoulliFun (2 * 1) (Int.fract x)
  rw [show 2 * 1 = 2 from rfl, bernoulliFun_two, P]
  norm_num [Nat.factorial]
  left; ring

/-- `{x + Δ}` for `0 ≤ Δ ≤ 1`: either `{x} + Δ`, or `{x} + Δ − 1` with `{x} + Δ ≥ 1`. -/
lemma fract_add_cases (x Δ : ℝ) (h0 : 0 ≤ Δ) (h1 : Δ ≤ 1) :
    Int.fract (x + Δ) = Int.fract x + Δ ∨
      (Int.fract (x + Δ) = Int.fract x + Δ - 1 ∧ 1 ≤ Int.fract x + Δ) := by
  have hx : x + Δ = (Int.fract x + Δ) + (⌊x⌋ : ℤ) := by rw [Int.fract]; ring
  have hf0 := Int.fract_nonneg x
  have hf1 := Int.fract_lt_one x
  rw [hx, Int.fract_add_intCast]
  rcases lt_or_ge (Int.fract x + Δ) 1 with h | h
  · left; exact Int.fract_eq_self.mpr ⟨by linarith, h⟩
  · right
    refine ⟨?_, h⟩
    have h2 := Int.fract_add_one (Int.fract x + Δ - 1)
    rw [sub_add_cancel] at h2
    rw [h2, Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩]

/-- Upper sandwich step: `P(x + Δ) − P x ≤ 2Δψ(x) + Δ²` for `0 ≤ Δ ≤ 1`. -/
lemma P_add_sub_le (x Δ : ℝ) (h0 : 0 ≤ Δ) (h1 : Δ ≤ 1) :
    P (x + Δ) - P x ≤ 2 * Δ * ψ x + Δ ^ 2 := by
  unfold P ψ
  rcases fract_add_cases x Δ h0 h1 with h | ⟨h, hge⟩ <;> rw [h]
  · nlinarith
  · nlinarith

/-- Lower sandwich step: `2Δψ(x) − Δ² ≤ P x − P(x − Δ)` for `0 ≤ Δ ≤ 1`. -/
lemma le_P_sub_sub (x Δ : ℝ) (h0 : 0 ≤ Δ) (h1 : Δ ≤ 1) :
    2 * Δ * ψ x - Δ ^ 2 ≤ P x - P (x - Δ) := by
  have hc := fract_add_cases (x - Δ) Δ h0 h1
  rw [sub_add_cancel] at hc
  unfold P ψ
  rcases hc with h | ⟨h, hge⟩
  · have : Int.fract (x - Δ) = Int.fract x - Δ := by linarith
    rw [this]; nlinarith
  · have : Int.fract (x - Δ) = Int.fract x - Δ + 1 := by linarith
    have hf1 := Int.fract_lt_one (x - Δ)
    rw [this]; nlinarith

/-! ### From `P` to exponential sums -/

lemma re_e (t : ℝ) : (e t).re = Real.cos (2 * π * t) := by
  rw [e_eq]
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
    Complex.I_im]
  ring

/-- `‖e t − 1‖ ≤ min 2 (2π|t|)`. -/
lemma norm_e_sub_one_le (t : ℝ) : ‖e t - 1‖ ≤ min 2 (2 * π * |t|) := by
  refine le_min ?_ ?_
  · calc ‖e t - 1‖ ≤ ‖e t‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = 2 := by rw [norm_e]; norm_num
  · have h := Real.norm_exp_I_mul_ofReal_sub_one_le (x := 2 * π * t)
    have he : e t = Complex.exp (Complex.I * ((2 * π * t : ℝ) : ℂ)) := by rw [e, mul_comm]
    rw [he]
    refine h.trans (le_of_eq ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * π)]

/-- The shifted `P`-difference sum `T = ∑_{n<N} (P(uₙ + c + Δ) − P(uₙ + c))`. -/
def T (u : ℕ → ℝ) (N : ℕ) (c Δ : ℝ) : ℝ := ∑ n ∈ range N, (P (u n + c + Δ) - P (u n + c))

/-- The cosine difference sum at frequency `h`. -/
def D (u : ℕ → ℝ) (N : ℕ) (c Δ : ℝ) (h : ℕ) : ℝ :=
  ∑ n ∈ range N, (Real.cos (2 * π * h * (u n + c + Δ)) - Real.cos (2 * π * h * (u n + c)))

lemma hasSum_T (u : ℕ → ℝ) (N : ℕ) (c Δ : ℝ) :
    HasSum (fun h : ℕ => 1 / (h : ℝ) ^ 2 * D u N c Δ h) (π ^ 2 * T u N c Δ) := by
  have hs : ∀ n ∈ range N, HasSum
      (fun h : ℕ => 1 / (h : ℝ) ^ 2 * Real.cos (2 * π * h * (u n + c + Δ)) -
        1 / (h : ℝ) ^ 2 * Real.cos (2 * π * h * (u n + c)))
      (π ^ 2 * P (u n + c + Δ) - π ^ 2 * P (u n + c)) :=
    fun n _ => (hasSum_cos_P _).sub (hasSum_cos_P _)
  have h := hasSum_sum hs
  convert h using 1
  · funext h
    rw [D, mul_sum]
    refine sum_congr rfl fun n _ => ?_
    ring
  · rw [T, mul_sum]
    refine sum_congr rfl fun n _ => ?_
    ring

/-- `|D_h| ≤ min 2 (2πhΔ) · ‖∑_{n<N} e(h uₙ)‖` for `Δ ≥ 0`. -/
lemma abs_D_le (u : ℕ → ℝ) (N : ℕ) (c Δ : ℝ) (hΔ : 0 ≤ Δ) (h : ℕ) :
    |D u N c Δ h| ≤ min 2 (2 * π * h * Δ) * ‖∑ n ∈ range N, e (h * u n)‖ := by
  have hre : D u N c Δ h =
      ((e (h * (c + Δ)) - e (h * c)) * ∑ n ∈ range N, e (h * u n)).re := by
    rw [mul_sum, Complex.re_sum, D]
    refine sum_congr rfl fun n _ => ?_
    rw [sub_mul, ← e_add, ← e_add, Complex.sub_re, re_e, re_e]
    congr 2 <;> ring
  rw [hre]
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [norm_mul]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  have : e (h * (c + Δ)) - e (h * c) = e (h * c) * (e (h * Δ) - 1) := by
    rw [mul_sub, ← e_add, mul_one]; congr 2; ring
  rw [this, norm_mul, norm_e, one_mul]
  refine (norm_e_sub_one_le _).trans (le_of_eq ?_)
  rw [abs_of_nonneg (by positivity)]
  ring_nf

/-- The weighted exponential-sum series `W = ∑_h h⁻² min(2, 2πhΔ) ‖S_h‖`. -/
def W (u : ℕ → ℝ) (N : ℕ) (Δ : ℝ) : ℝ :=
  ∑' h : ℕ, 1 / (h : ℝ) ^ 2 * min 2 (2 * π * h * Δ) * ‖∑ n ∈ range N, e (h * u n)‖

lemma W_terms_nonneg (u : ℕ → ℝ) (N : ℕ) (Δ : ℝ) (hΔ : 0 ≤ Δ) (h : ℕ) :
    0 ≤ 1 / (h : ℝ) ^ 2 * min 2 (2 * π * h * Δ) * ‖∑ n ∈ range N, e (h * u n)‖ := by
  have : 0 ≤ min 2 (2 * π * h * Δ) := le_min (by norm_num) (by positivity)
  positivity

lemma summable_W (u : ℕ → ℝ) (N : ℕ) (Δ : ℝ) (hΔ : 0 ≤ Δ) :
    Summable (fun h : ℕ => 1 / (h : ℝ) ^ 2 * min 2 (2 * π * h * Δ) * ‖∑ n ∈ range N, e (h * u n)‖) := by
  have hs : Summable (fun h : ℕ => 1 / (h : ℝ) ^ 2 * (2 * N)) :=
    (Real.summable_one_div_nat_pow.mpr one_lt_two).mul_right _
  refine Summable.of_nonneg_of_le (W_terms_nonneg u N Δ hΔ) (fun h => ?_) hs
  have h1 : min 2 (2 * π * h * Δ) ≤ 2 := min_le_left _ _
  have h2 : ‖∑ n ∈ range N, e (h * u n)‖ ≤ N := norm_sum_e_le _ N
  have h0 : 0 ≤ min 2 (2 * π * h * Δ) := le_min (by norm_num) (by positivity)
  calc 1 / (h : ℝ) ^ 2 * min 2 (2 * π * h * Δ) * ‖∑ n ∈ range N, e (h * u n)‖
      ≤ 1 / (h : ℝ) ^ 2 * 2 * N := by gcongr
    _ = 1 / (h : ℝ) ^ 2 * (2 * N) := by ring

lemma abs_T_le (u : ℕ → ℝ) (N : ℕ) (c Δ : ℝ) (hΔ : 0 ≤ Δ) :
    π ^ 2 * |T u N c Δ| ≤ W u N Δ := by
  have hF := hasSum_T u N c Δ
  have hG := (summable_W u N Δ hΔ).hasSum
  have hb : ∀ h : ℕ, |1 / (h : ℝ) ^ 2 * D u N c Δ h| ≤
      1 / (h : ℝ) ^ 2 * min 2 (2 * π * h * Δ) * ‖∑ n ∈ range N, e (h * u n)‖ := fun h => by
    rw [abs_mul, abs_of_nonneg (by positivity), mul_assoc]
    exact mul_le_mul_of_nonneg_left (abs_D_le u N c Δ hΔ h) (by positivity)
  have hup := hasSum_le (fun h => (le_abs_self _).trans (hb h)) hF hG
  have hlo := hasSum_le (fun h => (neg_le_abs _).trans (hb h)) hF.neg hG
  rw [← abs_of_pos (by positivity : (0 : ℝ) < π ^ 2), ← abs_mul, abs_le]
  exact ⟨by rw [W]; linarith, hup⟩

/-- **ψ-sums by the weighted exponential-sum series.** For any real sequence `u` and `0 < Δ ≤ 1`,
`|∑_{n<N} ψ(uₙ)| ≤ NΔ/2 + W/(2π²Δ)`, `W = ∑_h h⁻² min(2, 2πhΔ) ‖∑_{n<N} e(h uₙ)‖`. -/
theorem abs_sum_psi_le_W (u : ℕ → ℝ) (N : ℕ) (Δ : ℝ) (h0 : 0 < Δ) (h1 : Δ ≤ 1) :
    |∑ n ∈ range N, ψ (u n)| ≤ N * Δ / 2 + W u N Δ / (2 * π ^ 2 * Δ) := by
  have hT0 := abs_T_le u N 0 Δ h0.le
  have hT1 := abs_T_le u N (-Δ) Δ h0.le
  have hlow : T u N 0 Δ - N * Δ ^ 2 ≤ 2 * Δ * ∑ n ∈ range N, ψ (u n) := by
    rw [T, mul_sum]
    have : ∑ n ∈ range N, (P (u n + 0 + Δ) - P (u n + 0)) - N * Δ ^ 2 =
        ∑ n ∈ range N, (P (u n + 0 + Δ) - P (u n + 0) - Δ ^ 2) := by
      rw [sum_sub_distrib]; simp
    rw [this]
    refine sum_le_sum fun n _ => ?_
    have := P_add_sub_le (u n) Δ h0.le h1
    simp only [add_zero]
    linarith
  have hupp : 2 * Δ * ∑ n ∈ range N, ψ (u n) ≤ T u N (-Δ) Δ + N * Δ ^ 2 := by
    rw [T, mul_sum]
    have : ∑ n ∈ range N, (P (u n + -Δ + Δ) - P (u n + -Δ)) + N * Δ ^ 2 =
        ∑ n ∈ range N, (P (u n + -Δ + Δ) - P (u n + -Δ) + Δ ^ 2) := by
      rw [sum_add_distrib]; simp
    rw [this]
    refine sum_le_sum fun n _ => ?_
    have := le_P_sub_sub (u n) Δ h0.le h1
    have e1 : u n + -Δ + Δ = u n := by ring
    have e2 : u n + -Δ = u n - Δ := by ring
    rw [e1, e2]
    linarith
  have hpi : 0 < π ^ 2 := by positivity
  have hW0 : |T u N 0 Δ| ≤ W u N Δ / π ^ 2 := by rw [le_div_iff₀ hpi]; linarith
  have hW1 : |T u N (-Δ) Δ| ≤ W u N Δ / π ^ 2 := by rw [le_div_iff₀ hpi]; linarith
  have key : (N * Δ / 2 + W u N Δ / (2 * π ^ 2 * Δ)) * (2 * Δ) = N * Δ ^ 2 + W u N Δ / π ^ 2 := by
    field_simp
  have a0 := abs_le.mp hW0
  have a1 := abs_le.mp hW1
  rw [abs_le]
  constructor
  · nlinarith
  · nlinarith

/-! ### The `h`-series -/

/-- `1/√(k+1) ≤ 2√(k+1) − 2√k`. -/
lemma inv_sqrt_succ_le (k : ℝ) (hk : 0 ≤ k) : 1 / √(k + 1) ≤ 2 * √(k + 1) - 2 * √k := by
  have ha := Real.sqrt_nonneg k
  have hb : 0 < √(k + 1) := Real.sqrt_pos.mpr (by linarith)
  have ha2 := Real.sq_sqrt hk
  have hb2 := Real.sq_sqrt (by linarith : (0 : ℝ) ≤ k + 1)
  rw [div_le_iff₀ hb]
  nlinarith [sq_nonneg (√(k + 1) - √k)]

/-- `1/((k+1)√(k+1)) ≤ 2/√k − 2/√(k+1)` for `k ≥ 1`. -/
lemma inv_pow_three_halves_le (k : ℝ) (hk : 1 ≤ k) :
    1 / ((k + 1) * √(k + 1)) ≤ 2 / √k - 2 / √(k + 1) := by
  have ha : 0 < √k := Real.sqrt_pos.mpr (by linarith)
  have hb : 0 < √(k + 1) := Real.sqrt_pos.mpr (by linarith)
  have ha2 := Real.sq_sqrt (by linarith : (0 : ℝ) ≤ k)
  have hb2 := Real.sq_sqrt (by linarith : (0 : ℝ) ≤ k + 1)
  have hab : √k ≤ √(k + 1) := Real.sqrt_le_sqrt (by linarith)
  set a := √k
  set b := √(k + 1)
  have hk1 : k + 1 = b ^ 2 := hb2.symm
  rw [hk1]
  rw [div_sub_div _ _ ha.ne' hb.ne', div_le_div_iff₀ (by positivity) (by positivity)]
  -- `(2b − 2a) b³ − a b ≥ 0`, i.e. `b (b − a)² (2b + a) ≥ 0` using `b² − a² = 1`
  have h1 : b ^ 2 - a ^ 2 = 1 := by rw [ha2, hb2]; ring
  have h2 : 0 ≤ b * ((b - a) ^ 2 * (2 * b + a)) := by positivity
  nlinarith [h1, h2]

/-- Head sum: `∑_{i<K, i+1 ≤ H} 1/√(i+1) ≤ 2√(min K H)`. -/
lemma sum_head_le (H K : ℕ) :
    ∑ i ∈ range K, (if i + 1 ≤ H then 1 / √((i : ℝ) + 1) else 0) ≤ 2 * √(min K H : ℕ) := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [sum_range_succ]
    split_ifs with h
    · have hm : min (K + 1) H = K + 1 := min_eq_left h
      have hm' : min K H = K := min_eq_left (by omega)
      rw [hm] at *
      rw [hm'] at ih
      have := inv_sqrt_succ_le (K : ℝ) (by positivity)
      push_cast
      linarith
    · have hle : ((min K H : ℕ) : ℝ) ≤ (min (K + 1) H : ℕ) := by exact_mod_cast min_le_min_right H (Nat.le_succ K)
      have := Real.sqrt_le_sqrt hle
      linarith

/-- Tail sum: `∑_{i<K, i+1 > H} 1/((i+1)√(i+1)) ≤ 2/√H − 2/√(max K H)` for `H ≥ 1`. -/
lemma sum_tail_le (H K : ℕ) (hH : 1 ≤ H) :
    ∑ i ∈ range K, (if H < i + 1 then 1 / (((i : ℝ) + 1) * √((i : ℝ) + 1)) else 0) ≤
      2 / √(H : ℝ) - 2 / √(max K H : ℕ) := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [sum_range_succ]
    split_ifs with h
    · have hKH : H ≤ K := by omega
      have hm : max (K + 1) H = K + 1 := max_eq_left (by omega)
      have hm' : max K H = K := max_eq_left hKH
      rw [hm'] at ih
      rw [hm]
      have hK : (1 : ℝ) ≤ K := by exact_mod_cast (le_trans hH hKH)
      have := inv_pow_three_halves_le (K : ℝ) hK
      push_cast
      linarith
    · have hm : max (K + 1) H = H := max_eq_right (by omega)
      have hm' : max K H = H := max_eq_right (by omega)
      rw [hm'] at ih
      rw [hm]
      linarith

/-- `∑_{i<K} 1/((i+1)√(i+1)) ≤ 3`. -/
lemma sum_three_halves_le (K : ℕ) :
    ∑ i ∈ range K, 1 / (((i : ℝ) + 1) * √((i : ℝ) + 1)) ≤ 3 := by
  have h := sum_tail_le 1 K le_rfl
  have hsplit : ∀ i ∈ range K, 1 / (((i : ℝ) + 1) * √((i : ℝ) + 1)) ≤
      (if 1 < i + 1 then 1 / (((i : ℝ) + 1) * √((i : ℝ) + 1)) else 0) + (if i = 0 then 1 else 0) := by
    intro i _
    rcases Nat.eq_zero_or_pos i with h0 | h0
    · subst h0; simp
    · simp [show 1 < i + 1 by omega, show i ≠ 0 by omega]
  refine (sum_le_sum hsplit).trans ?_
  rw [sum_add_distrib]
  have h3 : ∑ i ∈ range K, (if i = 0 then (1 : ℝ) else 0) ≤ 1 := by
    rw [sum_ite_eq']; split_ifs <;> norm_num
  have h4 : 0 ≤ 2 / √((max K 1 : ℕ) : ℝ) := by positivity
  simp only [Nat.cast_one, Real.sqrt_one, div_one] at h
  linarith

/-- **The `h`-series bound.** If `‖S_h‖ ≤ A√h + B/√h` for every `h ≥ 1` (`A, B ≥ 0`), then for `Δ ≥ 0` and
`H ≥ 1`, `∑_h h⁻² min(2, 2πhΔ) ‖S_h‖ ≤ 4πΔA√H + 4A/√H + 6πΔB`. -/
theorem tsum_le_of_bound (S : ℕ → ℝ) (A B Δ : ℝ) (H : ℕ) (hA : 0 ≤ A) (hB : 0 ≤ B) (hΔ : 0 ≤ Δ)
    (hH : 1 ≤ H) (hS0 : ∀ h, 0 ≤ S h) (hS : ∀ h : ℕ, 1 ≤ h → S h ≤ A * √(h : ℝ) + B / √(h : ℝ)) :
    ∑' h : ℕ, 1 / (h : ℝ) ^ 2 * min 2 (2 * π * h * Δ) * S h ≤
      4 * π * Δ * A * √(H : ℝ) + 4 * A / √(H : ℝ) + 6 * π * Δ * B := by
  have hnn : ∀ h : ℕ, 0 ≤ 1 / (h : ℝ) ^ 2 * min 2 (2 * π * h * Δ) * S h := fun h => by
    have : 0 ≤ min 2 (2 * π * h * Δ) := le_min (by norm_num) (by positivity)
    have := hS0 h
    positivity
  refine Real.tsum_le_of_sum_range_le hnn fun K => ?_
  -- per-term bound at `h = i + 1`
  have hterm : ∀ i ∈ range K, 1 / ((i + 1 : ℕ) : ℝ) ^ 2 * min 2 (2 * π * (i + 1 : ℕ) * Δ) * S (i + 1) ≤
      2 * π * Δ * A * (if i + 1 ≤ H then 1 / √((i : ℝ) + 1) else 0) +
      2 * A * (if H < i + 1 then 1 / (((i : ℝ) + 1) * √((i : ℝ) + 1)) else 0) +
      2 * π * Δ * B * (1 / (((i : ℝ) + 1) * √((i : ℝ) + 1))) := by
    intro i _
    push_cast
    set k : ℝ := (i : ℝ) + 1 with hk
    have hk1 : 1 ≤ k := by rw [hk]; linarith [(Nat.cast_nonneg i : (0 : ℝ) ≤ i)]
    have hs : 0 < √k := Real.sqrt_pos.mpr (by linarith)
    have hs2 : √k ^ 2 = k := Real.sq_sqrt (by linarith)
    have hSk : S (i + 1) ≤ A * √k + B / √k := by
      have := hS (i + 1) (by omega); push_cast at this; exact this
    set m := min 2 (2 * π * k * Δ) with hm
    have hm0 : 0 ≤ m := le_min (by norm_num) (by positivity)
    have hmA : 1 / k ^ 2 * m * S (i + 1) ≤ m * (A / (k * √k)) + m * (B / (k ^ 2 * √k)) := by
      have e1 : 1 / k ^ 2 * m * (A * √k + B / √k) = m * (A / (k * √k)) + m * (B / (k ^ 2 * √k)) := by
        field_simp
        rw [hs2]
        ring
      rw [← e1]
      exact mul_le_mul_of_nonneg_left hSk (by positivity)
    refine hmA.trans ?_
    have hB' : m * (B / (k ^ 2 * √k)) ≤ 2 * π * Δ * B * (1 / (k * √k)) := by
      have : m * (B / (k ^ 2 * √k)) ≤ 2 * π * k * Δ * (B / (k ^ 2 * √k)) :=
        mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
      refine this.trans (le_of_eq ?_)
      field_simp
    split_ifs with h1 h2 h2
    · omega
    · have hA' : m * (A / (k * √k)) ≤ 2 * π * Δ * A * (1 / √k) := by
        have : m * (A / (k * √k)) ≤ 2 * π * k * Δ * (A / (k * √k)) :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
        refine this.trans (le_of_eq ?_)
        field_simp
      linarith
    · have hA' : m * (A / (k * √k)) ≤ 2 * A * (1 / (k * √k)) := by
        have : m * (A / (k * √k)) ≤ 2 * (A / (k * √k)) :=
          mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)
        refine this.trans (le_of_eq ?_)
        ring
      linarith
    · omega
  calc ∑ i ∈ range K, 1 / (i : ℝ) ^ 2 * min 2 (2 * π * i * Δ) * S i
      ≤ ∑ i ∈ range (K + 1), 1 / (i : ℝ) ^ 2 * min 2 (2 * π * i * Δ) * S i := by
        rw [sum_range_succ]; linarith [hnn K]
    _ = ∑ i ∈ range K, 1 / ((i + 1 : ℕ) : ℝ) ^ 2 * min 2 (2 * π * (i + 1 : ℕ) * Δ) * S (i + 1) := by
        rw [sum_range_succ']; simp
    _ ≤ ∑ i ∈ range K, (2 * π * Δ * A * (if i + 1 ≤ H then 1 / √((i : ℝ) + 1) else 0) +
          2 * A * (if H < i + 1 then 1 / (((i : ℝ) + 1) * √((i : ℝ) + 1)) else 0) +
          2 * π * Δ * B * (1 / (((i : ℝ) + 1) * √((i : ℝ) + 1)))) := sum_le_sum hterm
    _ = 2 * π * Δ * A * ∑ i ∈ range K, (if i + 1 ≤ H then 1 / √((i : ℝ) + 1) else 0) +
          2 * A * ∑ i ∈ range K, (if H < i + 1 then 1 / (((i : ℝ) + 1) * √((i : ℝ) + 1)) else 0) +
          2 * π * Δ * B * ∑ i ∈ range K, (1 / (((i : ℝ) + 1) * √((i : ℝ) + 1))) := by
        rw [sum_add_distrib, sum_add_distrib, mul_sum, mul_sum, mul_sum]
    _ ≤ 2 * π * Δ * A * (2 * √(H : ℝ)) + 2 * A * (2 / √(H : ℝ)) + 2 * π * Δ * B * 3 := by
        have h1 := sum_head_le H K
        have h1' : √((min K H : ℕ) : ℝ) ≤ √(H : ℝ) :=
          Real.sqrt_le_sqrt (by exact_mod_cast min_le_right K H)
        have h2 := sum_tail_le H K hH
        have h2' : 0 ≤ 2 / √((max K H : ℕ) : ℝ) := by positivity
        have h3 := sum_three_halves_le K
        have c1 : 0 ≤ 2 * π * Δ * A := by positivity
        have c3 : 0 ≤ 2 * π * Δ * B := by positivity
        gcongr ?_ + ?_ + ?_
        · exact mul_le_mul_of_nonneg_left (h1.trans (by linarith)) c1
        · exact mul_le_mul_of_nonneg_left (by linarith) (by linarith)
        · exact mul_le_mul_of_nonneg_left h3 c3
    _ = 4 * π * Δ * A * √(H : ℝ) + 4 * A / √(H : ℝ) + 6 * π * Δ * B := by ring

/-! ### Van der Corput on each frequency, and the choice of `Δ` -/

/-- `‖∑_{n<N} e(h f(m+n))‖ ≤ 4αN√λ · √h + (7/√λ)/√h` (`van_der_corput_second` applied to `h f`). -/
lemma norm_S_le (f f' f'' : ℝ → ℝ) (m : ℤ) (N : ℕ) (lam alpha : ℝ) (hlam : 0 < lam)
    (hf : ∀ t ∈ Set.Icc (m : ℝ) (m + N - 1), HasDerivAt f (f' t) t)
    (hf' : ∀ t ∈ Set.Icc (m : ℝ) (m + N - 1), HasDerivAt f' (f'' t) t)
    (hlo : ∀ t ∈ Set.Icc (m : ℝ) (m + N - 1), lam ≤ f'' t)
    (hhi : ∀ t ∈ Set.Icc (m : ℝ) (m + N - 1), f'' t ≤ alpha * lam) (h : ℕ) (hh : 1 ≤ h) :
    ‖∑ n ∈ range N, e (h * f (m + n))‖ ≤ 4 * alpha * N * √lam * √(h : ℝ) + 7 / √lam / √(h : ℝ) := by
  have hhr : (0 : ℝ) < h := by exact_mod_cast hh
  have hv := van_der_corput_second (fun t => h * f t) (fun t => h * f' t) (fun t => h * f'' t) m N
    (h * lam) alpha (by positivity)
    (fun t ht => (hf t ht).const_mul _) (fun t ht => (hf' t ht).const_mul _)
    (fun t ht => mul_le_mul_of_nonneg_left (hlo t ht) hhr.le)
    (fun t ht => by
      have := mul_le_mul_of_nonneg_left (hhi t ht) hhr.le
      calc (h : ℝ) * f'' t ≤ h * (alpha * lam) := this
        _ = alpha * (h * lam) := by ring)
  rw [Real.sqrt_mul hhr.le] at hv
  refine hv.trans (le_of_eq ?_)
  rw [div_div]
  ring

/-- The final real-number step: with `t² ∈ [1/(2Δ), 1/Δ]`,
`(4πΔAt + 4A/t + 6πΔB)/(2π²Δ) ≤ A/√Δ + B`. -/
lemma final_alg (A B Δ t : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B) (hΔ : 0 < Δ) (ht : 0 < t)
    (ht1 : t ^ 2 ≤ 1 / Δ) (ht2 : 1 / (2 * Δ) ≤ t ^ 2) :
    (4 * π * Δ * A * t + 4 * A / t + 6 * π * Δ * B) / (2 * π ^ 2 * Δ) ≤ A / √Δ + B := by
  have hpi := Real.pi_gt_three
  have hs : 0 < √Δ := Real.sqrt_pos.mpr hΔ
  have hs2 : √Δ ^ 2 = Δ := Real.sq_sqrt hΔ.le
  set s := √Δ
  set p := t * s with hp
  have hp0 : 0 < p := by positivity
  have hp1 : p ≤ 1 := by
    have : p ^ 2 ≤ 1 := by
      rw [hp, mul_pow, hs2]
      rw [le_div_iff₀ hΔ] at ht1
      linarith
    nlinarith
  have hp2 : 1 / 2 ≤ p := by
    have : 1 / 2 ≤ p ^ 2 := by
      rw [hp, mul_pow, hs2]
      rw [div_le_iff₀ (by positivity)] at ht2
      linarith
    nlinarith
  have e1 : (4 * π * Δ * A * t + 4 * A / t + 6 * π * Δ * B) / (2 * π ^ 2 * Δ) =
      A / s * (2 * p / π + 2 / (π ^ 2 * p)) + 3 * B / π := by
    rw [hp, ← hs2]
    field_simp
    ring
  have k1 : 2 * p / π + 2 / (π ^ 2 * p) ≤ 1 := by
    have a1 : 2 * p / π ≤ 2 * p / 3 := div_le_div_of_nonneg_left (by positivity) (by norm_num) hpi.le
    have a2 : 2 / (π ^ 2 * p) ≤ 2 / (9 * p) :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity)
        (by have h9 : (9 : ℝ) < π ^ 2 := by nlinarith
            nlinarith)
    have a3 : 2 * p / 3 + 2 / (9 * p) ≤ 1 := by
      rw [div_add_div _ _ (by norm_num) (by positivity), div_le_one (by positivity)]
      nlinarith
    linarith
  have k2 : 3 * B / π ≤ B := by
    rw [div_le_iff₀ (by positivity)]; nlinarith
  rw [e1]
  have : A / s * (2 * p / π + 2 / (π ^ 2 * p)) ≤ A / s * 1 :=
    mul_le_mul_of_nonneg_left k1 (by positivity)
  linarith

/-- **ψ-sum second-derivative bound with a free cut-off.** If `f' = f′`, `f'' = f′′` on `[m, m + N − 1]` and
`λ ≤ f'' ≤ αλ` there (`λ > 0`), then for every `0 < Δ ≤ 1/2`,
`|∑_{n<N} ψ(f(m + n))| ≤ NΔ/2 + 4αN√(λ/Δ) + 7/√λ`. -/
theorem abs_sum_psi_le_delta (f f' f'' : ℝ → ℝ) (m : ℤ) (N : ℕ) (lam alpha : ℝ) (hlam : 0 < lam)
    (hf : ∀ t ∈ Set.Icc (m : ℝ) (m + N - 1), HasDerivAt f (f' t) t)
    (hf' : ∀ t ∈ Set.Icc (m : ℝ) (m + N - 1), HasDerivAt f' (f'' t) t)
    (hlo : ∀ t ∈ Set.Icc (m : ℝ) (m + N - 1), lam ≤ f'' t)
    (hhi : ∀ t ∈ Set.Icc (m : ℝ) (m + N - 1), f'' t ≤ alpha * lam)
    (Δ : ℝ) (h0 : 0 < Δ) (h1 : Δ ≤ 1 / 2) :
    |∑ n ∈ range N, ψ (f (m + n))| ≤ N * Δ / 2 + 4 * alpha * N * √(lam / Δ) + 7 / √lam := by
  rcases Nat.eq_zero_or_pos N with hN0 | hN
  · subst hN0; simp; positivity
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hmI : (m : ℝ) ∈ Set.Icc (m : ℝ) (m + N - 1) := ⟨le_rfl, by linarith⟩
  have halpha : 1 ≤ alpha := by
    have := (hlo m hmI).trans (hhi m hmI)
    nlinarith
  set u : ℕ → ℝ := fun n => f (m + n) with hu
  have hψ := abs_sum_psi_le_W u N Δ h0 (by linarith)
  set H : ℕ := ⌊1 / Δ⌋₊ with hHdef
  have hinv : 2 ≤ 1 / Δ := by rw [le_div_iff₀ h0]; linarith
  have hH1 : 1 ≤ H := Nat.le_floor (by push_cast; linarith)
  have hHle : (H : ℝ) ≤ 1 / Δ := Nat.floor_le (by positivity)
  have hHge : 1 / (2 * Δ) ≤ (H : ℝ) := by
    have := Nat.lt_floor_add_one (1 / Δ)
    have e : 1 / (2 * Δ) = (1 / Δ) / 2 := by field_simp
    rw [e]; linarith
  set A : ℝ := 4 * alpha * N * √lam
  set B : ℝ := 7 / √lam
  have hA : 0 ≤ A := by positivity
  have hB : 0 ≤ B := by positivity
  have hW : W u N Δ ≤ 4 * π * Δ * A * √(H : ℝ) + 4 * A / √(H : ℝ) + 6 * π * Δ * B :=
    tsum_le_of_bound (fun h => ‖∑ n ∈ range N, e (h * u n)‖) A B Δ H hA hB h0.le hH1
      (fun _ => norm_nonneg _) (fun h hh => norm_S_le f f' f'' m N lam alpha hlam hf hf' hlo hhi h hh)
  have ht : 0 < √(H : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hH1)
  have ht2 : √(H : ℝ) ^ 2 = H := Real.sq_sqrt (by positivity)
  have hfin := final_alg A B Δ (√(H : ℝ)) hA hB h0 ht (by rw [ht2]; exact hHle) (by rw [ht2]; exact hHge)
  have hdiv : W u N Δ / (2 * π ^ 2 * Δ) ≤
      (4 * π * Δ * A * √(H : ℝ) + 4 * A / √(H : ℝ) + 6 * π * Δ * B) / (2 * π ^ 2 * Δ) :=
    div_le_div_of_nonneg_right hW (by positivity)
  have hsq : 4 * alpha * N * √(lam / Δ) = A / √Δ := by
    rw [Real.sqrt_div hlam.le]; ring
  rw [hsq]
  linarith

/-- **The ψ-sum second-derivative bound** (van der Corput; explicit constants). If `f' = f′`, `f'' = f′′` on
`[m, m + N − 1]` and `λ ≤ f'' ≤ αλ` there (`λ > 0`), then
`|∑_{n<N} ψ(f(m + n))| ≤ (1/2 + 4α) N λ^{1/3} + 7/√λ`. -/
theorem abs_sum_psi_le (f f' f'' : ℝ → ℝ) (m : ℤ) (N : ℕ) (lam alpha : ℝ) (hlam : 0 < lam)
    (hf : ∀ t ∈ Set.Icc (m : ℝ) (m + N - 1), HasDerivAt f (f' t) t)
    (hf' : ∀ t ∈ Set.Icc (m : ℝ) (m + N - 1), HasDerivAt f' (f'' t) t)
    (hlo : ∀ t ∈ Set.Icc (m : ℝ) (m + N - 1), lam ≤ f'' t)
    (hhi : ∀ t ∈ Set.Icc (m : ℝ) (m + N - 1), f'' t ≤ alpha * lam) :
    |∑ n ∈ range N, ψ (f (m + n))| ≤ (1 / 2 + 4 * alpha) * N * lam ^ (1 / 3 : ℝ) + 7 / √lam := by
  rcases Nat.eq_zero_or_pos N with hN0 | hN
  · subst hN0; simp; positivity
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hmI : (m : ℝ) ∈ Set.Icc (m : ℝ) (m + N - 1) := ⟨le_rfl, by linarith⟩
  have halpha : 1 ≤ alpha := by
    have := (hlo m hmI).trans (hhi m hmI)
    nlinarith
  set c := lam ^ (1 / 3 : ℝ) with hc
  have hc0 : 0 < c := Real.rpow_pos_of_pos hlam _
  have hc3 : c ^ 3 = lam := by
    rw [hc, ← Real.rpow_natCast, ← Real.rpow_mul hlam.le]; norm_num
  have h7 : 0 ≤ 7 / √lam := by positivity
  rcases le_or_gt lam (1 / 8) with hl | hl
  · have hc1 : c ≤ 1 / 2 := by nlinarith [sq_nonneg c, sq_nonneg (c - 1 / 2)]
    have h := abs_sum_psi_le_delta f f' f'' m N lam alpha hlam hf hf' hlo hhi c hc0 hc1
    have hsq : √(lam / c) = c := by
      rw [← hc3, show c ^ 3 / c = c ^ 2 by field_simp, Real.sqrt_sq hc0.le]
    rw [hsq] at h
    linarith
  · have hc1 : 1 / 2 < c := by nlinarith [sq_nonneg c, sq_nonneg (c - 1 / 2)]
    have hab : |∑ n ∈ range N, ψ (f (m + n))| ≤ N * (1 / 2) := by
      refine (abs_sum_le_sum_abs _ _).trans ?_
      have := sum_le_sum (s := range N) (fun n _ => PowerfulFC.BG1.abs_psi_le (f (m + n)))
      simpa using this
    have hk : 1 / 2 ≤ (1 / 2 + 4 * alpha) * c := by nlinarith
    have : (N : ℝ) * (1 / 2) ≤ (1 / 2 + 4 * alpha) * N * c := by
      have := mul_le_mul_of_nonneg_left hk (by positivity : (0 : ℝ) ≤ N)
      linarith
    linarith

end PowerfulFC.BG2
