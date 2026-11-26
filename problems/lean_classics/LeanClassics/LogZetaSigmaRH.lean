import LeanClassics.LogZetaInvRH

/-!
# Under RH, `log |ζ(σ + iT)| ≪ (log T)^{2 − 2σ} / log log T` for fixed `1/2 < σ < 1`

**Theorem** (Littlewood 1924; Titchmarsh §14.14). Under RH, for fixed `1/2 < σ < 1`,
`|log |ζ(σ + iT)|| ≤ C (log T)^{2 − 2σ} / log log T` for `T ≥ T₀`. Both signs, so `log |1/ζ|` too.
By-product (Titchmarsh §14.5 shape, no `ε`): `|ζ′/ζ(σ + iT)| ≤ C (log T)^{2 − 2σ}`.

These sharpen `RHLogBound` / `RHLogDeriv` (exponent `2 − 2σ + ε`, from Borel–Carathéodory and three
circles) and `LogZetaInvRH` (exponent `1` off the line).

Proof. The explicit formula of `SBound` (weight `log(x/n)₊`, kernel `P_x(a) = log x/a − 1/a² +
x^{−a}/a²`) has a zero sum whose `−1/a²` part does not decay in `x`; it is the `(ζ′/ζ)′` residue.
Taking the formula at `x = e y` and at `y` and subtracting cancels it (`log x − log y = 1`):
  `ζ′/ζ(s) = ζ′/ζ(s + 2) + (A_x − A_y)(s) − R(s) − ∑_ρ m_ρ (k(s − ρ) − k(s + 2 − ρ))`,
`k(a) = (x^{−a} − y^{−a})/a²`, and under RH `|k(s − ρ)| ≤ 2 y^{1/2 − σ}/|s − ρ|²`. So the zero sum is
at most `4 y^{1/2−σ}/(σ − 1/2) · P(s)`, `P(s) ≤ |ζ′/ζ(s)| + log(T + 3) + 6`, and it is absorbed
once `8 y^{1/2 − σ} ≤ σ − 1/2`, giving (`norm_logDeriv_le`)
  `|ζ′/ζ(σ + iT)| ≤ 2(M + 6 + 2 ∑_{n ≤ x} Λ(n) n^{−σ}) + 8 y^{1/2−σ} (log(T + 3) + 6)/(σ − 1/2)`.
The condition holds at every `u ≥ σ`, so integrating over `[σ, 2]` (`abs_log_norm_le_sigma`) gains
a `log`: `∫_σ^2 ∑ Λ(n) n^{−u} ≤ ∑ Λ(n) n^{−σ}/log n` and `∫_σ^2 y^{1/2−u} ≤ y^{1/2−σ}/log y`.
Chebyshev (`Chebyshev.psi_le_const_mul_self`) and Abel summation give
`∑_{n ≤ x} Λ(n) n^{−σ} ≤ c x^{1−σ}/(1 − σ)`, and `y = (log T)²` finishes.
-/

open Complex Set MeasureTheory Filter Topology
open scoped Interval

noncomputable section

namespace LeanClassics.LogZetaSigmaRH

open LeanClassics.SBound LeanClassics.ZeroSum LeanClassics.LogZetaRH LeanClassics.LogZetaInvRH

local notation "Λ" => ArithmeticFunction.vonMangoldt

/-- `g x σ = ∑_{n ≤ x} Λ(n) n^{−σ}`. -/
def g (x σ : ℝ) : ℝ := ∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, Λ n * (n : ℝ) ^ (-σ)

/-- `h x σ = ∑_{n ≤ x} Λ(n) n^{−σ} / log n`. -/
def h (x σ : ℝ) : ℝ := ∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, Λ n * (n : ℝ) ^ (-σ) / Real.log n

lemma g_nonneg (x σ : ℝ) : 0 ≤ g x σ :=
  Finset.sum_nonneg fun n _ => mul_nonneg ArithmeticFunction.vonMangoldt_nonneg
    (Real.rpow_nonneg (Nat.cast_nonneg n) _)

lemma h_nonneg (x σ : ℝ) : 0 ≤ h x σ :=
  Finset.sum_nonneg fun n _ => div_nonneg (mul_nonneg ArithmeticFunction.vonMangoldt_nonneg
    (Real.rpow_nonneg (Nat.cast_nonneg n) _)) (Real.log_natCast_nonneg n)

lemma g_anti (x : ℝ) {σ σ' : ℝ} (h : σ ≤ σ') : g x σ' ≤ g x σ := by
  unfold g
  refine Finset.sum_le_sum fun n hn => ?_
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (Finset.mem_Ioc.mp hn).1
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn1 (by linarith))
    ArithmeticFunction.vonMangoldt_nonneg

lemma one_lt_exp_mul {y : ℝ} (hy : 1 < y) : y ≤ Real.exp 1 * y := by
  have := Real.add_one_le_exp (1 : ℝ); nlinarith

lemma log_exp_mul {y : ℝ} (hy : 0 < y) : Real.log (Real.exp 1 * y) = 1 + Real.log y := by
  rw [Real.log_mul (Real.exp_pos 1).ne' hy.ne', Real.log_exp]

/-! ### The differenced explicit formula -/

/-- The explicit formula at `e y` minus the one at `y`: the `−1/a²` parts cancel. -/
theorem hasSum_diff {s : ℂ} (hs : 0 < s.re) (hs1 : s ≠ 1) (hζ : riemannZeta s ≠ 0) {y : ℝ}
    (hy : 1 < y) :
    HasSum (fun ρ : StripZero => mult ρ *
        ((kk (Real.exp 1 * y) (s - ρ.1) - kk (Real.exp 1 * y) (s + 2 - ρ.1))
          - (kk y (s - ρ.1) - kk y (s + 2 - ρ.1))))
      (Ax (Real.exp 1 * y) s - Ax y s - Rr s + Dd s) := by
  have hx : 1 < Real.exp 1 * y := lt_of_lt_of_le hy (one_lt_exp_mul hy)
  have h := (hasSum_K hs hs1 hζ hx).sub (hasSum_K hs hs1 hζ hy)
  have hf : (fun ρ : StripZero => mult ρ *
        ((kk (Real.exp 1 * y) (s - ρ.1) - kk (Real.exp 1 * y) (s + 2 - ρ.1))
          - (kk y (s - ρ.1) - kk y (s + 2 - ρ.1))))
      = fun ρ : StripZero => mult ρ * (kk (Real.exp 1 * y) (s - ρ.1)
          - kk (Real.exp 1 * y) (s + 2 - ρ.1)) - mult ρ * (kk y (s - ρ.1) - kk y (s + 2 - ρ.1)) := by
    funext ρ; ring
  have hv : Ax (Real.exp 1 * y) s - Ax y s - Rr s + Dd s
      = Ax (Real.exp 1 * y) s - Real.log (Real.exp 1 * y) * Rr s
          + Real.log (Real.exp 1 * y) * Dd s - (Ax y s - Real.log y * Rr s + Real.log y * Dd s) := by
    rw [log_exp_mul (by linarith)]; push_cast; ring
  rw [hf, hv]; exact h

lemma norm_kk_sub_le {x y : ℝ} (hy : 1 ≤ y) (hxy : y ≤ x) {a : ℂ} (ha : 0 ≤ a.re) :
    ‖kk x a - kk y a‖ ≤ 2 * y ^ (-a.re) / ‖a‖ ^ 2 := by
  have e : kk x a - kk y a = ((x : ℂ) ^ (-a) - (y : ℂ) ^ (-a)) / a ^ 2 := by unfold kk; ring
  have hx' : ‖(x : ℂ) ^ (-a)‖ ≤ y ^ (-a.re) := by
    rw [norm_cpow_neg (by linarith)]
    exact Real.rpow_le_rpow_of_nonpos (by linarith) hxy (by linarith)
  have hy' : ‖(y : ℂ) ^ (-a)‖ = y ^ (-a.re) := norm_cpow_neg (by linarith) a
  rw [e, norm_div, norm_pow]
  gcongr
  calc _ ≤ ‖(x : ℂ) ^ (-a)‖ + ‖(y : ℂ) ^ (-a)‖ := norm_sub_le _ _
    _ ≤ _ := by rw [hy']; linarith

lemma norm_zero_term_le (hRH : RiemannHypothesis) {s : ℂ} (hs : 1 / 2 < s.re) {x y : ℝ}
    (hy : 1 ≤ y) (hxy : y ≤ x) (ρ : StripZero) :
    ‖mult ρ * ((kk x (s - ρ.1) - kk x (s + 2 - ρ.1)) - (kk y (s - ρ.1) - kk y (s + 2 - ρ.1)))‖
      ≤ ‖mult ρ‖ * (4 * y ^ (1 / 2 - s.re) / ‖s - ρ.1‖ ^ 2) := by
  have hre : (s - ρ.1).re = s.re - 1 / 2 := by simp [re_eq_half hRH ρ]
  have hre2 : (s + 2 - ρ.1).re = s.re - 1 / 2 + 2 := by simp [re_eq_half hRH ρ]; ring
  have hle := norm_sub_zero_le_add_two hRH hs ρ
  have h1 := norm_kk_sub_le hy hxy (a := s - ρ.1) (by rw [hre]; linarith)
  have h2 := norm_kk_sub_le hy hxy (a := s + 2 - ρ.1) (by rw [hre2]; linarith)
  rw [hre, show -(s.re - 1 / 2) = 1 / 2 - s.re by ring] at h1
  rw [hre2] at h2
  have hy0 : 0 < y := by linarith
  have hpow : y ^ (-(s.re - 1 / 2 + 2)) ≤ y ^ (1 / 2 - s.re) :=
    Real.rpow_le_rpow_of_exponent_le hy (by linarith)
  have hpos : 0 < ‖s - ρ.1‖ := norm_pos_iff.mpr (sub_zero_ne hRH hs ρ)
  have h2' : 2 * y ^ (-(s.re - 1 / 2 + 2)) / ‖s + 2 - ρ.1‖ ^ 2
      ≤ 2 * y ^ (1 / 2 - s.re) / ‖s - ρ.1‖ ^ 2 := by
    calc _ ≤ 2 * y ^ (1 / 2 - s.re) / ‖s + 2 - ρ.1‖ ^ 2 := by gcongr
      _ ≤ _ := by gcongr
  rw [norm_mul]
  gcongr
  have e : (kk x (s - ρ.1) - kk x (s + 2 - ρ.1)) - (kk y (s - ρ.1) - kk y (s + 2 - ρ.1))
      = (kk x (s - ρ.1) - kk y (s - ρ.1)) - (kk x (s + 2 - ρ.1) - kk y (s + 2 - ρ.1)) := by ring
  rw [e]
  have e4 : 4 * y ^ (1 / 2 - s.re) / ‖s - ρ.1‖ ^ 2
      = 2 * y ^ (1 / 2 - s.re) / ‖s - ρ.1‖ ^ 2 + 2 * y ^ (1 / 2 - s.re) / ‖s - ρ.1‖ ^ 2 := by ring
  rw [e4]
  exact (norm_sub_le _ _).trans (add_le_add h1 (h2.trans h2'))

/-- **The zero sum decays like `y^{1/2 − σ}`.** -/
lemma norm_zero_sum_le (hRH : RiemannHypothesis) {s : ℂ} (hs : 1 / 2 < s.re) (hs1 : s ≠ 1)
    {x y : ℝ} (hy : 1 ≤ y) (hxy : y ≤ x) :
    ‖∑' ρ : StripZero, mult ρ *
        ((kk x (s - ρ.1) - kk x (s + 2 - ρ.1)) - (kk y (s - ρ.1) - kk y (s + 2 - ρ.1)))‖
      ≤ 4 * y ^ (1 / 2 - s.re) / (s.re - 1 / 2) * Pv s :=
  tsum_of_norm_bounded (hasSum_Q hRH hs hs1 _) (norm_zero_term_le hRH hs hy hxy)

/-! ### The prime side -/

lemma norm_Pk_sub_le {y T : ℝ} (hy : 1 < y) (hxT : Real.exp 1 * y ≤ T) {b : ℂ}
    (hb : T ≤ |b.im|) (hre : -1 ≤ b.re) :
    ‖Pk (Real.exp 1 * y) b - Pk y b‖ ≤ 3 / 2 := by
  have hyx := one_lt_exp_mul hy
  set x := Real.exp 1 * y with hxdef
  have hT : 2 ≤ T := by
    have := Real.add_one_le_exp (1 : ℝ); nlinarith
  have e : Pk x b - Pk y b = 1 / b + ((x : ℂ) ^ (-b) - (y : ℂ) ^ (-b)) / b ^ 2 := by
    unfold Pk; rw [hxdef, log_exp_mul (by linarith)]; push_cast; ring
  have hn : T ≤ ‖b‖ := hb.trans (Complex.abs_im_le_norm b)
  have hb0 : 0 < ‖b‖ := by linarith
  have hcx : ‖(x : ℂ) ^ (-b)‖ ≤ x := by
    rw [norm_cpow_neg (by linarith)]
    calc x ^ (-b.re) ≤ x ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
      _ = x := Real.rpow_one x
  have hcy : ‖(y : ℂ) ^ (-b)‖ ≤ x := by
    rw [norm_cpow_neg (by linarith)]
    calc y ^ (-b.re) ≤ y ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hy.le (by linarith)
      _ = y := Real.rpow_one y
      _ ≤ x := hyx
  rw [e]
  have h1 : ‖(1 : ℂ) / b‖ ≤ 1 / 2 := by
    rw [norm_div, norm_one]; exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  have h2 : ‖((x : ℂ) ^ (-b) - (y : ℂ) ^ (-b)) / b ^ 2‖ ≤ 1 := by
    rw [norm_div, norm_pow, div_le_one (pow_pos hb0 2)]
    have hnum := norm_sub_le ((x : ℂ) ^ (-b)) ((y : ℂ) ^ (-b))
    nlinarith [mul_le_mul hn hn (by linarith) (by linarith)]
  linarith [norm_add_le ((1 : ℂ) / b) (((x : ℂ) ^ (-b) - (y : ℂ) ^ (-b)) / b ^ 2)]

lemma weight_bounds {y : ℝ} (hy : 0 < y) {n : ℕ} (hn : 0 < n) :
    0 ≤ max (Real.log (Real.exp 1 * y / n)) 0 - max (Real.log (y / n)) 0 ∧
      max (Real.log (Real.exp 1 * y / n)) 0 - max (Real.log (y / n)) 0 ≤ 1 := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have e : Real.log (Real.exp 1 * y / n) = 1 + Real.log (y / n) := by
    rw [mul_div_assoc, log_exp_mul (by positivity)]
  rw [e]
  set a := Real.log (y / n)
  constructor
  · rcases le_total a 0 with h | h
    · rw [max_eq_right h]; exact sub_nonneg.mpr (le_max_right _ _)
    · rw [max_eq_left h, max_eq_left (by linarith)]; linarith
  · rcases le_total a 0 with h | h
    · rw [max_eq_right h, sub_zero]; exact max_le (by linarith) (by norm_num)
    · rw [max_eq_left h, max_eq_left (by linarith)]; linarith

lemma dirSum_eq {X v : ℝ} (hv : 0 ≤ v) (hvX : v ≤ X) (z : ℂ) :
    ∑' n : ℕ, LSeries.term vM z n * ((max (Real.log (v / n)) 0 : ℝ) : ℂ)
      = ∑ n ∈ Finset.Ioc 0 ⌊X⌋₊, LSeries.term vM z n * ((max (Real.log (v / n)) 0 : ℝ) : ℂ) := by
  refine tsum_eq_sum fun n hn => ?_
  rcases Nat.eq_zero_or_pos n with rfl | hn0
  · simp
  have hnX : ⌊X⌋₊ < n := by
    by_contra hc; exact hn (Finset.mem_Ioc.mpr ⟨hn0, by omega⟩)
  have hXn : X < n := Nat.lt_of_floor_lt hnX
  have hn0' : (0 : ℝ) < n := by exact_mod_cast hn0
  have : Real.log (v / n) ≤ 0 :=
    Real.log_nonpos (by positivity) ((div_le_one hn0').mpr (by linarith))
  rw [max_eq_right this]; simp

lemma norm_dirSum_sub_le {y : ℝ} (hy : 1 < y) (z : ℂ) :
    ‖∑ n ∈ Finset.Ioc 0 ⌊Real.exp 1 * y⌋₊,
        LSeries.term vM z n * ((max (Real.log (Real.exp 1 * y / n)) 0 : ℝ) : ℂ)
      - ∑ n ∈ Finset.Ioc 0 ⌊Real.exp 1 * y⌋₊,
        LSeries.term vM z n * ((max (Real.log (y / n)) 0 : ℝ) : ℂ)‖
      ≤ g (Real.exp 1 * y) z.re := by
  rw [← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n hn => ?_)
  have hn0 : 0 < n := (Finset.mem_Ioc.mp hn).1
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn0
  obtain ⟨hw0, hw1⟩ := weight_bounds (by linarith : 0 < y) hn0
  rw [← mul_sub, norm_mul, LSeries.norm_term_eq, if_neg (by omega), ← Complex.ofReal_sub]
  simp only [vM, Complex.norm_real, Real.norm_of_nonneg hw0,
    Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
  rw [Real.rpow_neg (by linarith), ← div_eq_mul_inv]
  have : 0 ≤ Λ n / (n : ℝ) ^ z.re := div_nonneg ArithmeticFunction.vonMangoldt_nonneg (by positivity)
  calc Λ n / (n : ℝ) ^ z.re * _ ≤ Λ n / (n : ℝ) ^ z.re * 1 := mul_le_mul_of_nonneg_left hw1 this
    _ = _ := mul_one _

lemma norm_Dir_sub_le {y : ℝ} (hy : 1 < y) (s : ℂ) :
    ‖Dir (Real.exp 1 * y) s - Dir y s‖ ≤ 2 * g (Real.exp 1 * y) s.re := by
  have hyx := one_lt_exp_mul hy
  unfold Dir
  rw [dirSum_eq (by linarith) le_rfl s, dirSum_eq (by linarith) le_rfl (s + 2),
    dirSum_eq (X := Real.exp 1 * y) (by linarith) hyx s,
    dirSum_eq (X := Real.exp 1 * y) (by linarith) hyx (s + 2)]
  set A := ∑ n ∈ Finset.Ioc 0 ⌊Real.exp 1 * y⌋₊,
    LSeries.term vM s n * ((max (Real.log (Real.exp 1 * y / n)) 0 : ℝ) : ℂ)
  set B := ∑ n ∈ Finset.Ioc 0 ⌊Real.exp 1 * y⌋₊,
    LSeries.term vM (s + 2) n * ((max (Real.log (Real.exp 1 * y / n)) 0 : ℝ) : ℂ)
  set C := ∑ n ∈ Finset.Ioc 0 ⌊Real.exp 1 * y⌋₊,
    LSeries.term vM s n * ((max (Real.log (y / n)) 0 : ℝ) : ℂ)
  set D := ∑ n ∈ Finset.Ioc 0 ⌊Real.exp 1 * y⌋₊,
    LSeries.term vM (s + 2) n * ((max (Real.log (y / n)) 0 : ℝ) : ℂ)
  have e : A - B - (C - D) = (A - C) - (B - D) := by ring
  rw [e]
  have h1 := norm_dirSum_sub_le hy s
  have h2 := norm_dirSum_sub_le hy (s + 2)
  have h3 := g_anti (Real.exp 1 * y) (show s.re ≤ (s + 2).re by simp)
  linarith [norm_sub_le (A - C) (B - D)]

lemma norm_Ax_sub_le {y T : ℝ} (hy : 1 < y) (hxT : Real.exp 1 * y ≤ T) {s : ℂ}
    (hs : 0 ≤ s.re) (him : |s.im| = T) :
    ‖Ax (Real.exp 1 * y) s - Ax y s‖ ≤ 9 / 2 + 2 * g (Real.exp 1 * y) s.re := by
  set x := Real.exp 1 * y with hxdef
  have e : Ax x s - Ax y s = (Pk x (s - 1) - Pk y (s - 1)) - (Pk x (s + 1) - Pk y (s + 1))
      - (Pk x (s + 2) - Pk y (s + 2)) - (Dir x s - Dir y s) := by unfold Ax; ring
  rw [e]
  have h1 := norm_Pk_sub_le hy hxT (b := s - 1) (by simp [him]) (by simp; linarith)
  have h2 := norm_Pk_sub_le hy hxT (b := s + 1) (by simp [him]) (by simp; linarith)
  have h3 := norm_Pk_sub_le hy hxT (b := s + 2) (by simp [him]) (by simp; linarith)
  have h4 := norm_Dir_sub_le hy s
  rw [← hxdef] at h1 h2 h3 h4
  have := norm_sub_le ((Pk x (s - 1) - Pk y (s - 1)) - (Pk x (s + 1) - Pk y (s + 1))
      - (Pk x (s + 2) - Pk y (s + 2))) (Dir x s - Dir y s)
  have := norm_sub_le ((Pk x (s - 1) - Pk y (s - 1)) - (Pk x (s + 1) - Pk y (s + 1)))
      (Pk x (s + 2) - Pk y (s + 2))
  have := norm_sub_le (Pk x (s - 1) - Pk y (s - 1)) (Pk x (s + 1) - Pk y (s + 1))
  linarith

/-! ### The pointwise bound for `ζ′/ζ` -/

/-- **`ζ′/ζ` with a decaying zero sum**: under RH, for `y > 1`, `e y ≤ T`, `1/2 < σ ≤ 4` and
`8 y^{1/2 − σ} ≤ σ − 1/2`,
`|ζ′/ζ(σ + iT)| ≤ 2(M + 6 + 2 ∑_{n ≤ e y} Λ(n) n^{−σ}) + 8 y^{1/2−σ}/(σ − 1/2) (log(T + 3) + 6)`. -/
theorem norm_logDeriv_le (hRH : RiemannHypothesis) {M : ℝ}
    (hM : ∀ z : ℂ, 2 ≤ z.re → ‖logDeriv riemannZeta z‖ ≤ M) {y T σ : ℝ} (hy : 1 < y)
    (hxT : Real.exp 1 * y ≤ T) (hσ : 1 / 2 < σ) (hσ4 : σ ≤ 4)
    (hq : 8 * y ^ (1 / 2 - σ) ≤ σ - 1 / 2) :
    ‖logDeriv riemannZeta (pt T σ)‖
      ≤ 2 * (M + 6 + 2 * g (Real.exp 1 * y) σ)
        + 8 * y ^ (1 / 2 - σ) / (σ - 1 / 2) * (Real.log (T + 3) + 6) := by
  have hyx := one_lt_exp_mul hy
  have hT : 2 ≤ T := by have := Real.add_one_le_exp (1 : ℝ); nlinarith
  set s := pt T σ with hsdef
  have hsre : s.re = σ := by simp [hsdef]
  have hsim : |s.im| = T := by simp [hsdef, abs_of_pos (show 0 < T by linarith)]
  have hT0 : T ≠ 0 := by linarith
  have hs1 : s ≠ 1 := pt_ne_one hT0 σ
  have hs : 1 / 2 < s.re := by rw [hsre]; exact hσ
  have hζ := zeta_ne_zero_of_half_lt hRH hs
  have hH := hasSum_diff (by linarith : 0 < s.re) hs1 hζ hy
  have hZs := norm_zero_sum_le hRH hs hs1 hy.le hyx
  rw [hH.tsum_eq, hsre] at hZs
  have hPv : Pv s = (logDeriv riemannZeta s + 1 / s + 1 / (s - 1) + logDeriv Gammaℝ s).re := rfl
  rw [hPv] at hZs
  have hid : logDeriv riemannZeta s = logDeriv riemannZeta (s + 2)
      + (Ax (Real.exp 1 * y) s - Ax y s) - Rr s
      - (Ax (Real.exp 1 * y) s - Ax y s - Rr s + Dd s) := by unfold Dd; ring
  have hTa : 2 ≤ |s.im| := by rw [hsim]; exact hT
  have n1 := norm_one_div_le (w := s) hTa
  have n2 := norm_one_div_le (w := s - 1) (by simpa using hTa)
  have hΓ := norm_logDeriv_Gammaℝ_le (s := s) (by linarith) (by rw [hsre]; exact hσ4) hTa
  rw [hsim] at hΓ
  have hP := P_le s
  have hP0 := P_nonneg hRH hs hs1
  have hR := norm_Rr_le hTa
  have hM2 := hM (s + 2) (by rw [Complex.add_re, hsre]; norm_num; linarith)
  have hA := norm_Ax_sub_le hy hxT (s := s) (by linarith) hsim
  rw [hsre] at hA
  have key : ‖logDeriv riemannZeta s‖ ≤ ‖logDeriv riemannZeta (s + 2)‖
      + ‖Ax (Real.exp 1 * y) s - Ax y s‖ + ‖Rr s‖
      + ‖Ax (Real.exp 1 * y) s - Ax y s - Rr s + Dd s‖ := by
    conv_lhs => rw [hid]
    have := norm_sub_le (logDeriv riemannZeta (s + 2) + (Ax (Real.exp 1 * y) s - Ax y s) - Rr s)
      (Ax (Real.exp 1 * y) s - Ax y s - Rr s + Dd s)
    have := norm_sub_le (logDeriv riemannZeta (s + 2) + (Ax (Real.exp 1 * y) s - Ax y s)) (Rr s)
    have := norm_add_le (logDeriv riemannZeta (s + 2)) (Ax (Real.exp 1 * y) s - Ax y s)
    linarith
  set q := 4 * y ^ (1 / 2 - σ) / (σ - 1 / 2) with hqdef
  have hd : 0 < σ - 1 / 2 := by linarith
  have hq0 : 0 ≤ q := by positivity
  have hq' : q ≤ 1 / 2 := by rw [hqdef, div_le_iff₀ hd]; linarith
  set Z := ‖logDeriv riemannZeta s‖ with hZ
  set E := Real.log (T + 3) + 6 with hE
  have hPZ : (logDeriv riemannZeta s + 1 / s + 1 / (s - 1) + logDeriv Gammaℝ s).re ≤ Z + E := by
    rw [hE]; linarith
  have h1 := mul_le_mul_of_nonneg_left hPZ hq0
  have hZ0 : 0 ≤ Z := norm_nonneg _
  have h2 : q * Z ≤ Z / 2 := by nlinarith
  have e8 : 8 * y ^ (1 / 2 - σ) / (σ - 1 / 2) = 2 * q := by rw [hqdef]; ring
  rw [e8]
  nlinarith

/-! ### Integrating over `[σ, 2]` -/

lemma continuous_g (x : ℝ) : Continuous (g x) := by
  show Continuous fun σ : ℝ => ∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, Λ n * (n : ℝ) ^ (-σ)
  refine continuous_finsetSum _ fun n hn => continuous_const.mul ?_
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := (Finset.mem_Ioc.mp hn).1; omega)
  exact Continuous.rpow continuous_const continuous_neg fun _ => Or.inl hn0

lemma continuous_rpow_sub {a : ℝ} (ha : 0 < a) (b : ℝ) : Continuous fun u : ℝ => a ^ (b - u) :=
  Continuous.rpow continuous_const (continuous_const.sub continuous_id) fun _ => Or.inl ha.ne'

/-- `∫_σ^τ a^{b − u} du ≤ a^{b − σ} / log a` for `a > 1`. -/
lemma integral_rpow_sub_le {a : ℝ} (ha : 1 < a) (b σ τ : ℝ) :
    ∫ u in σ..τ, a ^ (b - u) ≤ a ^ (b - σ) / Real.log a := by
  have ha0 : 0 < a := by linarith
  have hl : 0 < Real.log a := Real.log_pos ha
  have hd : ∀ u ∈ uIcc σ τ,
      HasDerivAt (fun u : ℝ => -(a ^ (b - u)) / Real.log a) (a ^ (b - u)) u := by
    intro u _
    have h1 := ((hasDerivAt_id' u).const_sub b).const_rpow ha0
    have h2 := h1.neg.div_const (Real.log a)
    have e : -(Real.log a * -1 * a ^ (b - u)) / Real.log a = a ^ (b - u) := by field_simp
    rw [e] at h2
    exact h2
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((continuous_rpow_sub ha0 b).intervalIntegrable _ _)]
  have : 0 ≤ a ^ (b - τ) / Real.log a := by positivity
  have e : -a ^ (b - τ) / Real.log a - -a ^ (b - σ) / Real.log a
      = a ^ (b - σ) / Real.log a - a ^ (b - τ) / Real.log a := by ring
  linarith

/-- `∫_σ^2 ∑_{n ≤ x} Λ(n) n^{−u} du ≤ ∑_{n ≤ x} Λ(n) n^{−σ} / log n`: the `log` gain. -/
lemma integral_g_le (x σ : ℝ) : ∫ u in σ..2, g x u ≤ h x σ := by
  show ∫ u in σ..2, ∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, Λ n * (n : ℝ) ^ (-u) ≤ h x σ
  unfold h
  rw [intervalIntegral.integral_finsetSum fun n hn => ?_]
  · refine Finset.sum_le_sum fun n hn => ?_
    rw [intervalIntegral.integral_const_mul]
    have hn1 : 1 ≤ n := (Finset.mem_Ioc.mp hn).1
    rcases eq_or_lt_of_le hn1 with h1 | h2
    · subst h1; simp
    · have hn2 : (1 : ℝ) < n := by exact_mod_cast h2
      have := integral_rpow_sub_le hn2 0 σ 2
      simp only [zero_sub] at this
      rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_left this ArithmeticFunction.vonMangoldt_nonneg
  · have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := (Finset.mem_Ioc.mp hn).1; omega)
    exact ((Continuous.rpow continuous_const continuous_neg fun _ => Or.inl hn0).const_mul
      _).intervalIntegrable _ _

/-- **Explicit, `σ`-uniform form**: under RH, for `y > 1`, `e y ≤ T`, `σ > 1/2` with
`8 y^{1/2 − σ} ≤ σ − 1/2`,
`|log |ζ(σ + iT)|| ≤ 2 + 3(M + 6) + 4 ∑_{n ≤ e y} Λ(n) n^{−σ}/log n
  + 8 (log(T + 3) + 6)/(σ − 1/2) · y^{1/2 − σ}/log y`. -/
theorem abs_log_norm_le_sigma (hRH : RiemannHypothesis) {M : ℝ}
    (hM : ∀ z : ℂ, 2 ≤ z.re → ‖logDeriv riemannZeta z‖ ≤ M) {y T σ : ℝ} (hy : 1 < y)
    (hxT : Real.exp 1 * y ≤ T) (hσ : 1 / 2 < σ) (hq : 8 * y ^ (1 / 2 - σ) ≤ σ - 1 / 2) :
    |Real.log ‖riemannZeta (pt T σ)‖|
      ≤ 2 + 3 * (M + 6) + 4 * h (Real.exp 1 * y) σ
        + 8 * (Real.log (T + 3) + 6) / (σ - 1 / 2) * (y ^ (1 / 2 - σ) / Real.log y) := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 2 (by norm_num))
  have hT : 2 ≤ T := by have := Real.add_one_le_exp (1 : ℝ); nlinarith
  have hT0 : T ≠ 0 := by linarith
  have hy0 : 0 < y := by linarith
  have hly : 0 < Real.log y := Real.log_pos hy
  have hd : 0 < σ - 1 / 2 := by linarith
  have hE0 : 0 ≤ Real.log (T + 3) + 6 := by
    have := Real.log_nonneg (show (1 : ℝ) ≤ T + 3 by linarith); linarith
  have hK : 0 ≤ 8 * (Real.log (T + 3) + 6) / (σ - 1 / 2) := by positivity
  have hR0 : 0 ≤ 3 * (M + 6) + 4 * h (Real.exp 1 * y) σ
      + 8 * (Real.log (T + 3) + 6) / (σ - 1 / 2) * (y ^ (1 / 2 - σ) / Real.log y) := by
    have := h_nonneg (Real.exp 1 * y) σ
    have : 0 ≤ y ^ (1 / 2 - σ) / Real.log y := by positivity
    positivity
  rcases le_or_gt 2 σ with h2 | h2
  · have := abs_log_norm_le_two (s := pt T σ) (by simpa using h2)
    linarith
  have hζ : ∀ u ∈ Icc σ 2, riemannZeta (pt T u) ≠ 0 := fun u hu =>
    zeta_ne_zero_of_half_lt hRH (by simp; linarith [hu.1])
  have hc : ContinuousOn (fun u : ℝ => logDeriv riemannZeta (pt T u)) (Icc σ 2) := by
    have := continuousOn_logDeriv_line (T := T) (S := Icc σ 2) (c := 0)
      (fun u hu => by rw [add_zero]; exact hζ u hu)
      (fun u _ => by rw [add_zero]; exact pt_ne_one hT0 u)
    simpa using this
  have hcr : ContinuousOn (fun u : ℝ => (logDeriv riemannZeta (pt T u)).re) (Icc σ 2) :=
    Complex.continuous_re.comp_continuousOn hc
  have hftc : Real.log ‖riemannZeta (pt T 2)‖ - Real.log ‖riemannZeta (pt T σ)‖
      = (∫ u in σ..2, logDeriv riemannZeta (pt T u)).re := by
    have hd : ∀ u ∈ uIcc σ 2, HasDerivAt (fun u : ℝ => Real.log ‖riemannZeta (pt T u)‖)
        (logDeriv riemannZeta (pt T u)).re u := fun u hu => by
      rw [Set.uIcc_of_le h2.le] at hu
      exact hasDerivAt_log_norm hT0 (hζ u hu)
    rw [← Complex.reCLM_apply, ← ContinuousLinearMap.intervalIntegral_comp_comm _
      ((hc.mono (by rw [Set.uIcc_of_le h2.le])).intervalIntegrable)]
    exact (intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((hcr.mono (by rw [Set.uIcc_of_le h2.le])).intervalIntegrable)).symm
  have hGc : Continuous fun u : ℝ => 2 * (M + 6) + 4 * g (Real.exp 1 * y) u
      + 8 * (Real.log (T + 3) + 6) / (σ - 1 / 2) * y ^ (1 / 2 - u) :=
    (continuous_const.add (continuous_const.mul (continuous_g _))).add
      (continuous_const.mul (continuous_rpow_sub hy0 _))
  have hbound : ∀ᵐ u ∂volume, u ∈ Ioc σ 2 → ‖logDeriv riemannZeta (pt T u)‖
      ≤ 2 * (M + 6) + 4 * g (Real.exp 1 * y) u
        + 8 * (Real.log (T + 3) + 6) / (σ - 1 / 2) * y ^ (1 / 2 - u) := by
    refine Eventually.of_forall fun u hu => ?_
    have hu1 : 1 / 2 < u := by linarith [hu.1]
    have hpow : y ^ (1 / 2 - u) ≤ y ^ (1 / 2 - σ) :=
      Real.rpow_le_rpow_of_exponent_le hy.le (by linarith [hu.1])
    have hp := norm_logDeriv_le hRH hM hy hxT hu1 (by linarith [hu.2]) (by linarith [hu.1])
    have hy' : 0 ≤ y ^ (1 / 2 - u) := Real.rpow_nonneg hy0.le _
    have hk : 8 * y ^ (1 / 2 - u) / (u - 1 / 2) * (Real.log (T + 3) + 6)
        ≤ 8 * (Real.log (T + 3) + 6) / (σ - 1 / 2) * y ^ (1 / 2 - u) := by
      calc 8 * y ^ (1 / 2 - u) / (u - 1 / 2) * (Real.log (T + 3) + 6)
          ≤ 8 * y ^ (1 / 2 - u) / (σ - 1 / 2) * (Real.log (T + 3) + 6) := by
            gcongr; linarith [hu.1]
        _ = _ := by ring
    linarith
  have hI := intervalIntegral.norm_integral_le_of_norm_le h2.le hbound
    (hGc.intervalIntegrable _ _)
  have i1 : IntervalIntegrable (fun _ : ℝ => 2 * (M + 6)) volume σ 2 := intervalIntegrable_const
  have i2 : IntervalIntegrable (fun u => 4 * g (Real.exp 1 * y) u) volume σ 2 :=
    ((continuous_g _).const_mul _).intervalIntegrable _ _
  have i3 : IntervalIntegrable
      (fun u => 8 * (Real.log (T + 3) + 6) / (σ - 1 / 2) * y ^ (1 / 2 - u)) volume σ 2 :=
    ((continuous_rpow_sub hy0 _).const_mul _).intervalIntegrable _ _
  rw [intervalIntegral.integral_add (i1.add i2) i3, intervalIntegral.integral_add i1 i2,
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, smul_eq_mul] at hI
  have hg := integral_g_le (Real.exp 1 * y) σ
  have hy2 := integral_rpow_sub_le hy (1 / 2) σ 2
  have h3 : (2 - σ) * (2 * (M + 6)) ≤ 3 * (M + 6) := by nlinarith
  have h4 := mul_le_mul_of_nonneg_left hy2 hK
  have hre := Complex.abs_re_le_norm (∫ u in σ..2, logDeriv riemannZeta (pt T u))
  have h2b := abs_log_norm_le_two (s := pt T 2) (by simp)
  rw [← hftc] at hre
  have := abs_sub_abs_le_abs_sub (Real.log ‖riemannZeta (pt T σ)‖)
    (Real.log ‖riemannZeta (pt T 2)‖)
  rw [abs_sub_comm] at this
  linarith

/-! ### Chebyshev: `∑_{n ≤ x} Λ(n) n^{−σ} ≤ c x^{1−σ}/(1 − σ)` -/

lemma sum_Icc_eq_sum_Ioc' {c : ℕ → ℝ} (hc : c 0 = 0) (n : ℕ) :
    ∑ k ∈ Finset.Icc 0 n, c k = ∑ k ∈ Finset.Ioc 0 n, c k := by
  rw [Finset.Icc_eq_cons_Ioc (Nat.zero_le n), Finset.sum_cons, hc, zero_add]

lemma psi_eq_sum_Icc'' (t : ℝ) : ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, Λ k = Chebyshev.psi t := by
  rw [sum_Icc_eq_sum_Ioc' (by simp) ⌊t⌋₊]; rfl

theorem g_le {x σ : ℝ} (hx : 1 ≤ x) (hσ0 : 0 ≤ σ) (hσ1 : σ < 1) :
    g x σ ≤ (Real.log 4 + 4) * x ^ (1 - σ) / (1 - σ) := by
  have hx0 : 0 < x := by linarith
  have he : 0 < 1 - σ := by linarith
  have hc0 : 0 ≤ Real.log 4 + 4 := by
    have := Real.log_nonneg (show (1 : ℝ) ≤ 4 by norm_num); linarith
  have hf_diff : ∀ t ∈ Set.Icc (1 : ℝ) x, DifferentiableAt ℝ (fun t : ℝ => t ^ (-σ)) t :=
    fun t ht => Real.differentiableAt_rpow_const_of_ne _ (by linarith [ht.1] : t ≠ 0)
  have hderiv : deriv (fun t : ℝ => t ^ (-σ)) = fun t : ℝ => -σ * t ^ (-σ - 1) :=
    Real.deriv_rpow_const' _
  have hf_int : IntegrableOn (deriv fun t : ℝ => t ^ (-σ)) (Set.Icc 1 x) := by
    rw [hderiv]
    refine (ContinuousOn.mul continuousOn_const ?_).integrableOn_Icc
    intro t ht
    exact (Real.continuousAt_rpow_const t _ (Or.inl (by linarith [ht.1] : t ≠ 0))).continuousWithinAt
  have habel := sum_mul_eq_sub_integral_mul₀ (fun n => Λ n) (by simp) x hf_diff hf_int
  have hL : ∑ k ∈ Finset.Icc 0 ⌊x⌋₊, (k : ℝ) ^ (-σ) * Λ k = g x σ := by
    rw [sum_Icc_eq_sum_Ioc' (by simp) ⌊x⌋₊]
    exact Finset.sum_congr rfl fun k _ => mul_comm _ _
  rw [hL, psi_eq_sum_Icc''] at habel
  have hI : (∫ t in Set.Ioc 1 x, deriv (fun t : ℝ => t ^ (-σ)) t
        * ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, (fun n => Λ n) k)
      = -σ * ∫ t in Set.Ioc 1 x, t ^ (-σ - 1) * Chebyshev.psi t := by
    rw [← MeasureTheory.integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioc fun t _ => ?_
    simp only [hderiv]
    rw [← psi_eq_sum_Icc'' t]
    ring
  rw [hI] at habel
  -- the tail integral
  have hmeas : AEStronglyMeasurable (fun t : ℝ => t ^ (-σ - 1) * Chebyshev.psi t)
      (volume.restrict (Set.Ioc 1 x)) := by
    refine AEStronglyMeasurable.mul ?_ ?_
    · exact ContinuousOn.aestronglyMeasurable (fun t ht =>
        (Real.continuousAt_rpow_const t _
          (Or.inl (by linarith [(Set.mem_Ioc.mp ht).1] : t ≠ 0))).continuousWithinAt)
        measurableSet_Ioc
    · exact (Chebyshev.psi_mono.measurable.aestronglyMeasurable).restrict
  have hint_f : IntegrableOn (fun t : ℝ => t ^ (-σ - 1) * Chebyshev.psi t) (Set.Ioc 1 x) := by
    refine Integrable.mono' (g := fun _ => (Real.log 4 + 4) * x)
      (integrableOn_const (by simp)) hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have ht1 : (1 : ℝ) ≤ t := ht.1.le
    have h1 : t ^ (-σ - 1) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos ht1 (by linarith)
    have h2 : (0 : ℝ) ≤ Chebyshev.psi t := Chebyshev.psi_nonneg t
    have h3 : Chebyshev.psi t ≤ (Real.log 4 + 4) * x :=
      le_trans (Chebyshev.psi_mono ht.2) (Chebyshev.psi_le_const_mul_self hx0.le)
    have hrnn : (0 : ℝ) ≤ t ^ (-σ - 1) := Real.rpow_nonneg (by linarith) _
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hrnn h2)]
    nlinarith
  have hcont_g : ContinuousOn (fun t : ℝ => (Real.log 4 + 4) * t ^ (-σ)) (Set.Icc 1 x) :=
    continuousOn_const.mul fun t ht =>
      (Real.continuousAt_rpow_const t _ (Or.inl (by linarith [ht.1] : t ≠ 0))).continuousWithinAt
  have hint_g : IntegrableOn (fun t : ℝ => (Real.log 4 + 4) * t ^ (-σ)) (Set.Ioc 1 x) :=
    hcont_g.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hpoint : ∀ t ∈ Set.Ioc (1 : ℝ) x,
      t ^ (-σ - 1) * Chebyshev.psi t ≤ (Real.log 4 + 4) * t ^ (-σ) := by
    intro t ht
    have ht0 : (0 : ℝ) < t := by linarith [ht.1]
    have hψ := Chebyshev.psi_le_const_mul_self ht0.le
    have hrnn : (0 : ℝ) ≤ t ^ (-σ - 1) := Real.rpow_nonneg ht0.le _
    have e1 : t ^ (-σ - 1) * t = t ^ (-σ) := by
      rw [← Real.rpow_add_one ht0.ne']; ring_nf
    calc t ^ (-σ - 1) * Chebyshev.psi t ≤ t ^ (-σ - 1) * ((Real.log 4 + 4) * t) :=
          mul_le_mul_of_nonneg_left hψ hrnn
      _ = (Real.log 4 + 4) * (t ^ (-σ - 1) * t) := by ring
      _ = _ := by rw [e1]
  have htail := setIntegral_mono_on hint_f hint_g measurableSet_Ioc hpoint
  have hgi : ∫ t in Set.Ioc 1 x, (Real.log 4 + 4) * t ^ (-σ)
      = (Real.log 4 + 4) * ((x ^ (-σ + 1) - 1) / (-σ + 1)) := by
    rw [MeasureTheory.integral_const_mul, ← intervalIntegral.integral_of_le hx,
      integral_rpow (Or.inl (by linarith : (-1 : ℝ) < -σ)), Real.one_rpow]
  rw [hgi] at htail
  -- assemble
  have hψx := Chebyshev.psi_le_const_mul_self hx0.le
  have hxσ : 0 ≤ x ^ (-σ) := Real.rpow_nonneg hx0.le _
  have e1 : x ^ (-σ) * x = x ^ (1 - σ) := by
    rw [← Real.rpow_add_one hx0.ne']; ring_nf
  have h1 : x ^ (-σ) * Chebyshev.psi x ≤ (Real.log 4 + 4) * x ^ (1 - σ) := by
    calc x ^ (-σ) * Chebyshev.psi x ≤ x ^ (-σ) * ((Real.log 4 + 4) * x) :=
          mul_le_mul_of_nonneg_left hψx hxσ
      _ = (Real.log 4 + 4) * (x ^ (-σ) * x) := by ring
      _ = _ := by rw [e1]
  have e2 : -σ + 1 = 1 - σ := by ring
  rw [e2] at htail
  have h2 := mul_le_mul_of_nonneg_left htail hσ0
  rw [habel]
  set X := x ^ (1 - σ)
  have hX : 0 ≤ X := Real.rpow_nonneg hx0.le _
  have hfin : (Real.log 4 + 4) * X / (1 - σ)
      - ((Real.log 4 + 4) * X + σ * ((Real.log 4 + 4) * ((X - 1) / (1 - σ))))
      = σ * (Real.log 4 + 4) / (1 - σ) := by field_simp; ring
  have : 0 ≤ σ * (Real.log 4 + 4) / (1 - σ) := by positivity
  nlinarith

/-- Splitting at `z`: `∑_{n ≤ x} Λ(n) n^{−σ}/log n ≤ 2 ∑_{n ≤ z} Λ(n) n^{−σ} + (∑_{n ≤ x} Λ(n) n^{−σ})/log z`. -/
theorem h_le (x : ℝ) {z : ℝ} (hz : 1 < z) (σ : ℝ) :
    h x σ ≤ 2 * g z σ + g x σ / Real.log z := by
  have hlz : 0 < Real.log z := Real.log_pos hz
  have ha0 : ∀ n : ℕ, 0 ≤ Λ n * (n : ℝ) ^ (-σ) := fun n =>
    mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)
  have hterm : ∀ n ∈ Finset.Ioc 0 ⌊x⌋₊, Λ n * (n : ℝ) ^ (-σ) / Real.log n
      ≤ 2 * (if (n : ℝ) ≤ z then Λ n * (n : ℝ) ^ (-σ) else 0)
        + Λ n * (n : ℝ) ^ (-σ) / Real.log z := by
    intro n hn
    by_cases hΛ : Λ n = 0
    · simp [hΛ]
    have hn2 : 2 ≤ n := by
      by_contra hc
      have : n = 1 := by have := (Finset.mem_Ioc.mp hn).1; omega
      exact hΛ (by simp [this])
    have hln : 1 / 2 ≤ Real.log n := by
      have := Real.log_two_gt_d9
      have : Real.log 2 ≤ Real.log n := Real.log_le_log (by norm_num) (by exact_mod_cast hn2)
      linarith
    have hln0 : 0 < Real.log n := by linarith
    have hq := div_nonneg (ha0 n) hlz.le
    split_ifs with hnz
    · have : Λ n * (n : ℝ) ^ (-σ) / Real.log n ≤ 2 * (Λ n * (n : ℝ) ^ (-σ)) := by
        rw [div_le_iff₀ hln0]; nlinarith [ha0 n]
      linarith
    · push Not at hnz
      have : Real.log z ≤ Real.log n := Real.log_le_log (by linarith) hnz.le
      have := div_le_div_of_nonneg_left (ha0 n) hlz this
      linarith
  unfold h
  calc _ ≤ ∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, (2 * (if (n : ℝ) ≤ z then Λ n * (n : ℝ) ^ (-σ) else 0)
        + Λ n * (n : ℝ) ^ (-σ) / Real.log z) := Finset.sum_le_sum hterm
    _ = 2 * ∑ n ∈ (Finset.Ioc 0 ⌊x⌋₊).filter (fun n : ℕ => (n : ℝ) ≤ z), Λ n * (n : ℝ) ^ (-σ)
        + g x σ / Real.log z := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_div, Finset.sum_filter]; rfl
    _ ≤ 2 * g z σ + g x σ / Real.log z := by
        gcongr
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun n _ _ => ha0 n
        intro n hn
        rw [Finset.mem_filter, Finset.mem_Ioc] at hn
        exact Finset.mem_Ioc.mpr ⟨hn.1.1, Nat.le_floor hn.2⟩

/-! ### `y = (log T)²` -/

lemma eventually_facts {σ : ℝ} (hσ1 : 1 / 2 < σ) (hσ2 : σ < 1) : ∀ᶠ T : ℝ in atTop,
    Real.exp 1 * Real.log T ^ 2 ≤ T ∧ 8 * Real.log T ^ (-(2 * σ - 1)) ≤ σ - 1 / 2 ∧
      Real.log (Real.log T) ≤ Real.log T ^ (1 - σ) ∧ Real.exp 1 ≤ Real.log (Real.log T) ∧
        16 ≤ Real.log T := by
  have hL := Real.tendsto_log_atTop
  have e1 : ∀ᶠ T : ℝ in atTop, Real.exp 1 * Real.log T ^ 2 ≤ T := by
    have hb := (Real.isLittleO_pow_log_id_atTop (n := 2)).bound (inv_pos.mpr (Real.exp_pos 1))
    filter_upwards [hb, eventually_ge_atTop 0] with T hT hT0
    rw [Real.norm_of_nonneg (by positivity), id_eq, Real.norm_of_nonneg hT0] at hT
    have := Real.exp_pos 1
    calc Real.exp 1 * Real.log T ^ 2 ≤ Real.exp 1 * ((Real.exp 1)⁻¹ * T) := by gcongr
      _ = T := by field_simp
  have e2 : ∀ᶠ T : ℝ in atTop, 8 * Real.log T ^ (-(2 * σ - 1)) ≤ σ - 1 / 2 := by
    have ht := (tendsto_rpow_neg_atTop (show 0 < 2 * σ - 1 by linarith)).comp hL
    filter_upwards [ht.eventually_lt_const (show (0 : ℝ) < (σ - 1 / 2) / 8 by linarith)]
      with T hT
    simp only [Function.comp] at hT
    linarith
  have e3 : ∀ᶠ T : ℝ in atTop, Real.log (Real.log T) ≤ Real.log T ^ (1 - σ) := by
    have hb := (isLittleO_log_rpow_atTop (show 0 < 1 - σ by linarith)).bound one_pos
    filter_upwards [hL.eventually (hb.and (eventually_ge_atTop 0))] with T hT
    obtain ⟨hT, hT0⟩ := hT
    rw [one_mul, Real.norm_of_nonneg (Real.rpow_nonneg hT0 _), Real.norm_eq_abs] at hT
    exact (le_abs_self _).trans hT
  have e4 : ∀ᶠ T : ℝ in atTop, Real.exp 1 ≤ Real.log (Real.log T) :=
    hL.eventually (hL.eventually_ge_atTop (Real.exp 1))
  filter_upwards [e1, e2, e3, e4, hL.eventually_ge_atTop 16] with T h1 h2 h3 h4 h5
    using ⟨h1, h2, h3, h4, h5⟩

lemma sq_rpow_eq {L : ℝ} (hL : 0 ≤ L) (r : ℝ) : (L ^ 2) ^ r = L ^ (2 * r) := by
  rw [← Real.rpow_natCast L 2, ← Real.rpow_mul hL]; push_cast; ring_nf

/-- `log(T + 3) + 6 ≤ 2 log T` once `log T ≥ 16`. -/
lemma log_add_three_le {T : ℝ} (hT0 : 0 < T) (hL : 16 ≤ Real.log T) :
    Real.log (T + 3) + 6 ≤ 2 * Real.log T := by
  have hT : Real.exp 16 ≤ T := by
    rw [← Real.exp_log hT0]; exact Real.exp_le_exp.mpr hL
  have hT3 : 3 ≤ T := by linarith [Real.add_one_le_exp (16 : ℝ)]
  have h1 : Real.log (T + 3) ≤ Real.log 2 + Real.log T := by
    rw [← Real.log_mul (by norm_num) (by linarith)]
    exact Real.log_le_log (by linarith) (by linarith)
  have := Real.log_two_lt_d9
  linarith

/-- **Titchmarsh 14.14 under RH**: for fixed `1/2 < σ < 1` there are `C, T₀` with
`|log |ζ(σ + iT)|| ≤ C (log T)^{2 − 2σ} / log log T` for `T ≥ T₀`. -/
theorem abs_log_norm_zeta_sigma_le (hRH : RiemannHypothesis) {σ : ℝ} (hσ1 : 1 / 2 < σ)
    (hσ2 : σ < 1) : ∃ C T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T →
      |Real.log ‖riemannZeta (σ + T * I)‖|
        ≤ C * (Real.log T ^ (2 - 2 * σ) / Real.log (Real.log T)) := by
  obtain ⟨M, hM0, hM⟩ := exists_logDeriv_bound_two
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.mp (eventually_facts hσ1 hσ2)
  have hd : 0 < σ - 1 / 2 := by linarith
  have he : 0 < 1 - σ := by linarith
  have hc0 : 0 < Real.log 4 + 4 := by
    have := Real.log_nonneg (show (1 : ℝ) ≤ 4 by norm_num); linarith
  set c := Real.log 4 + 4 with hc
  refine ⟨2 + 3 * (M + 6) + 8 * c / (1 - σ) + 4 * (c * Real.exp 1 / (1 - σ)) + 8 / (σ - 1 / 2),
    T₀, fun T hT => ?_⟩
  obtain ⟨h1, h2, h3, h4, h5⟩ := hT₀ T hT
  set L := Real.log T with hLdef
  set lam := Real.log L with hlam
  have hL0 : 0 < L := by linarith
  have hlam0 : 0 < lam := by linarith [Real.exp_pos 1]
  have hy : 1 < L ^ 2 := by nlinarith
  have hq : 8 * (L ^ 2) ^ (1 / 2 - σ) ≤ σ - 1 / 2 := by
    rw [sq_rpow_eq hL0.le, show 2 * (1 / 2 - σ) = -(2 * σ - 1) by ring]; exact h2
  have hmain := abs_log_norm_le_sigma hRH hM hy h1 hσ1 hq
  have e : pt T σ = (σ : ℂ) + T * I := rfl
  rw [e, sq_rpow_eq hL0.le, show 2 * (1 / 2 - σ) = -(2 * σ - 1) by ring, Real.log_pow] at hmain
  push_cast at hmain
  set P := L ^ (1 - σ) with hP
  set Q := L ^ (2 - 2 * σ) with hQ
  set R := L ^ (-(2 * σ - 1)) with hR
  have hQP : Q = P * P := by rw [hQ, hP, ← Real.rpow_add hL0]; congr 1; ring
  have hLR : L * R = Q := by
    rw [hQ, hR, show 2 - 2 * σ = 1 + -(2 * σ - 1) by ring, Real.rpow_add hL0, Real.rpow_one]
  have hP1 : 1 ≤ P := Real.one_le_rpow (by linarith) he.le
  have hR0 : 0 ≤ R := Real.rpow_nonneg hL0.le _
  have hPF : P ≤ Q / lam := by rw [le_div_iff₀ hlam0, hQP]; nlinarith
  have hF1 : 1 ≤ Q / lam := by rw [le_div_iff₀ hlam0, hQP]; nlinarith
  -- the prime side
  have hhl := h_le (Real.exp 1 * L ^ 2) (show 1 < L by linarith) σ
  have hgL := g_le (show 1 ≤ L by linarith) (by linarith) hσ2
  have hx1 : 1 ≤ Real.exp 1 * L ^ 2 := by
    nlinarith [Real.add_one_le_exp (1 : ℝ)]
  have hgx := g_le hx1 (by linarith) hσ2
  have hxpow : (Real.exp 1 * L ^ 2) ^ (1 - σ) ≤ Real.exp 1 * Q := by
    rw [Real.mul_rpow (Real.exp_pos 1).le (by positivity), sq_rpow_eq hL0.le,
      show 2 * (1 - σ) = 2 - 2 * σ by ring]
    have : Real.exp 1 ^ (1 - σ) ≤ Real.exp 1 := by
      calc Real.exp 1 ^ (1 - σ) ≤ Real.exp 1 ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith [Real.add_one_le_exp (1 : ℝ)])
              (by linarith)
        _ = Real.exp 1 := Real.rpow_one _
    exact mul_le_mul_of_nonneg_right this (Real.rpow_nonneg hL0.le _)
  have t2 : 4 * (2 * g L σ) ≤ 8 * c / (1 - σ) * (Q / lam) := by
    have : c * L ^ (1 - σ) / (1 - σ) ≤ c * (Q / lam) / (1 - σ) := by
      rw [← hP]; gcongr
    have e8 : 8 * c / (1 - σ) * (Q / lam) = 8 * (c * (Q / lam) / (1 - σ)) := by ring
    linarith
  have t3 : 4 * (g (Real.exp 1 * L ^ 2) σ / lam) ≤ 4 * (c * Real.exp 1 / (1 - σ)) * (Q / lam) := by
    have : g (Real.exp 1 * L ^ 2) σ ≤ c * Real.exp 1 / (1 - σ) * Q := by
      calc _ ≤ c * (Real.exp 1 * L ^ 2) ^ (1 - σ) / (1 - σ) := hgx
        _ ≤ c * (Real.exp 1 * Q) / (1 - σ) := by gcongr
        _ = _ := by ring
    have := div_le_div_of_nonneg_right this hlam0.le
    have e4 : 4 * (c * Real.exp 1 / (1 - σ)) * (Q / lam)
        = 4 * (c * Real.exp 1 / (1 - σ) * Q / lam) := by ring
    linarith
  have t4 : 8 * (Real.log (T + 3) + 6) / (σ - 1 / 2) * (R / (2 * lam))
      ≤ 8 / (σ - 1 / 2) * (Q / lam) := by
    have hE := log_add_three_le (by nlinarith [Real.exp_pos 1]) h5
    rw [← hLdef] at hE
    calc 8 * (Real.log (T + 3) + 6) / (σ - 1 / 2) * (R / (2 * lam))
        ≤ 8 * (2 * L) / (σ - 1 / 2) * (R / (2 * lam)) := by gcongr
      _ = 8 / (σ - 1 / 2) * (L * R / lam) := by field_simp
      _ = _ := by rw [hLR]
  have t1 : 2 + 3 * (M + 6) ≤ (2 + 3 * (M + 6)) * (Q / lam) :=
    le_mul_of_one_le_right (by linarith) hF1
  have hfin : (2 + 3 * (M + 6) + 8 * c / (1 - σ) + 4 * (c * Real.exp 1 / (1 - σ))
      + 8 / (σ - 1 / 2)) * (Q / lam) = (2 + 3 * (M + 6)) * (Q / lam)
        + 8 * c / (1 - σ) * (Q / lam) + 4 * (c * Real.exp 1 / (1 - σ)) * (Q / lam)
        + 8 / (σ - 1 / 2) * (Q / lam) := by ring
  rw [hfin]
  linarith

theorem log_norm_zeta_sigma_isBigO (hRH : RiemannHypothesis) {σ : ℝ} (hσ1 : 1 / 2 < σ)
    (hσ2 : σ < 1) :
    (fun T : ℝ => Real.log ‖riemannZeta (σ + T * I)‖) =O[atTop]
      fun T => Real.log T ^ (2 - 2 * σ) / Real.log (Real.log T) := by
  obtain ⟨C, T₀, h⟩ := abs_log_norm_zeta_sigma_le hRH hσ1 hσ2
  refine Asymptotics.IsBigO.of_bound (max C 0) ?_
  filter_upwards [eventually_ge_atTop T₀, eventually_ge_atTop (Real.exp 1)] with T hT he
  have hL : 1 ≤ Real.log T := by
    rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos _) he
  have hq : 0 ≤ Real.log T ^ (2 - 2 * σ) / Real.log (Real.log T) :=
    div_nonneg (Real.rpow_nonneg (by linarith) _) (Real.log_nonneg hL)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hq]
  exact (h T hT).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hq)

/-- **The `1/ζ` side**: `log |1/ζ(σ + iT)| = O((log T)^{2 − 2σ} / log log T)` under RH. -/
theorem log_norm_inv_zeta_sigma_isBigO (hRH : RiemannHypothesis) {σ : ℝ} (hσ1 : 1 / 2 < σ)
    (hσ2 : σ < 1) :
    (fun T : ℝ => Real.log ‖(riemannZeta (σ + T * I))⁻¹‖) =O[atTop]
      fun T => Real.log T ^ (2 - 2 * σ) / Real.log (Real.log T) := by
  refine (log_norm_zeta_sigma_isBigO hRH hσ1 hσ2).neg_left.congr_left fun T => ?_
  rw [norm_inv, Real.log_inv]

/-- **Exponential form**: `|ζ(σ + iT)|` and `|1/ζ(σ + iT)|` are at most
`exp(C (log T)^{2 − 2σ} / log log T)` for `T ≥ T₀`. -/
theorem norm_zeta_sigma_le_exp (hRH : RiemannHypothesis) {σ : ℝ} (hσ1 : 1 / 2 < σ)
    (hσ2 : σ < 1) : ∃ C T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T →
      ‖riemannZeta (σ + T * I)‖
          ≤ Real.exp (C * (Real.log T ^ (2 - 2 * σ) / Real.log (Real.log T))) ∧
        ‖(riemannZeta (σ + T * I))⁻¹‖
          ≤ Real.exp (C * (Real.log T ^ (2 - 2 * σ) / Real.log (Real.log T))) := by
  obtain ⟨C, T₀, h⟩ := abs_log_norm_zeta_sigma_le hRH hσ1 hσ2
  refine ⟨C, T₀, fun T hT => ?_⟩
  have h0 : riemannZeta (σ + T * I) ≠ 0 := zeta_ne_zero_of_half_lt hRH (by simpa using hσ1)
  have hpos : 0 < ‖riemannZeta (σ + T * I)‖ := norm_pos_iff.mpr h0
  have hb := abs_le.mp (h T hT)
  constructor
  · rw [← Real.exp_log hpos]; exact Real.exp_le_exp.mpr hb.2
  · rw [norm_inv, ← Real.exp_log (inv_pos.mpr hpos), Real.log_inv]
    exact Real.exp_le_exp.mpr (by linarith [hb.1])

/-- **`ζ′/ζ` without the `ε`** (Titchmarsh §14.5 shape): under RH, for fixed `1/2 < σ < 1`,
`|ζ′/ζ(σ + iT)| ≤ C (log T)^{2 − 2σ}` for `T ≥ T₀`. -/
theorem norm_logDeriv_zeta_sigma_le (hRH : RiemannHypothesis) {σ : ℝ} (hσ1 : 1 / 2 < σ)
    (hσ2 : σ < 1) : ∃ C T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T →
      ‖logDeriv riemannZeta (σ + T * I)‖ ≤ C * Real.log T ^ (2 - 2 * σ) := by
  obtain ⟨M, hM0, hM⟩ := exists_logDeriv_bound_two
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.mp (eventually_facts hσ1 hσ2)
  have hd : 0 < σ - 1 / 2 := by linarith
  have he : 0 < 1 - σ := by linarith
  have hc0 : 0 < Real.log 4 + 4 := by
    have := Real.log_nonneg (show (1 : ℝ) ≤ 4 by norm_num); linarith
  set c := Real.log 4 + 4 with hc
  refine ⟨2 * (M + 6) + 4 * (c * Real.exp 1 / (1 - σ)) + 16 / (σ - 1 / 2), T₀, fun T hT => ?_⟩
  obtain ⟨h1, h2, h3, h4, h5⟩ := hT₀ T hT
  set L := Real.log T with hLdef
  have hL0 : 0 < L := by linarith
  have hy : 1 < L ^ 2 := by nlinarith
  have hq : 8 * (L ^ 2) ^ (1 / 2 - σ) ≤ σ - 1 / 2 := by
    rw [sq_rpow_eq hL0.le, show 2 * (1 / 2 - σ) = -(2 * σ - 1) by ring]; exact h2
  have hp := norm_logDeriv_le hRH hM hy h1 hσ1 (by linarith) hq
  have e : pt T σ = (σ : ℂ) + T * I := rfl
  rw [e, sq_rpow_eq hL0.le, show 2 * (1 / 2 - σ) = -(2 * σ - 1) by ring] at hp
  set Q := L ^ (2 - 2 * σ) with hQ
  set R := L ^ (-(2 * σ - 1)) with hR
  have hLR : L * R = Q := by
    rw [hQ, hR, show 2 - 2 * σ = 1 + -(2 * σ - 1) by ring, Real.rpow_add hL0, Real.rpow_one]
  have hQ1 : 1 ≤ Q := Real.one_le_rpow (by linarith) (by linarith)
  have hR0 : 0 ≤ R := Real.rpow_nonneg hL0.le _
  have hx1 : 1 ≤ Real.exp 1 * L ^ 2 := by nlinarith [Real.add_one_le_exp (1 : ℝ)]
  have hgx := g_le hx1 (by linarith) hσ2
  have hxpow : (Real.exp 1 * L ^ 2) ^ (1 - σ) ≤ Real.exp 1 * Q := by
    rw [Real.mul_rpow (Real.exp_pos 1).le (by positivity), sq_rpow_eq hL0.le,
      show 2 * (1 - σ) = 2 - 2 * σ by ring]
    have : Real.exp 1 ^ (1 - σ) ≤ Real.exp 1 := by
      calc Real.exp 1 ^ (1 - σ) ≤ Real.exp 1 ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith [Real.add_one_le_exp (1 : ℝ)])
              (by linarith)
        _ = Real.exp 1 := Real.rpow_one _
    exact mul_le_mul_of_nonneg_right this (Real.rpow_nonneg hL0.le _)
  have t2 : g (Real.exp 1 * L ^ 2) σ ≤ c * Real.exp 1 / (1 - σ) * Q := by
    calc _ ≤ c * (Real.exp 1 * L ^ 2) ^ (1 - σ) / (1 - σ) := hgx
      _ ≤ c * (Real.exp 1 * Q) / (1 - σ) := by gcongr
      _ = _ := by ring
  have t4 : 8 * R / (σ - 1 / 2) * (Real.log (T + 3) + 6) ≤ 16 / (σ - 1 / 2) * Q := by
    have hE := log_add_three_le (by nlinarith [Real.exp_pos 1]) h5
    rw [← hLdef] at hE
    calc 8 * R / (σ - 1 / 2) * (Real.log (T + 3) + 6) ≤ 8 * R / (σ - 1 / 2) * (2 * L) := by
          gcongr
      _ = 16 / (σ - 1 / 2) * (L * R) := by ring
      _ = _ := by rw [hLR]
  have hM6 : 0 ≤ M + 6 := by linarith
  have t1 : 2 * (M + 6) ≤ 2 * (M + 6) * Q := le_mul_of_one_le_right (by linarith) hQ1
  have hfin : (2 * (M + 6) + 4 * (c * Real.exp 1 / (1 - σ)) + 16 / (σ - 1 / 2)) * Q
      = 2 * (M + 6) * Q + 4 * (c * Real.exp 1 / (1 - σ) * Q) + 16 / (σ - 1 / 2) * Q := by ring
  rw [hfin]
  linarith

theorem logDeriv_zeta_sigma_isBigO (hRH : RiemannHypothesis) {σ : ℝ} (hσ1 : 1 / 2 < σ)
    (hσ2 : σ < 1) :
    (fun T : ℝ => logDeriv riemannZeta (σ + T * I)) =O[atTop]
      fun T => Real.log T ^ (2 - 2 * σ) := by
  obtain ⟨C, T₀, h⟩ := norm_logDeriv_zeta_sigma_le hRH hσ1 hσ2
  refine Asymptotics.IsBigO.of_bound (max C 0) ?_
  filter_upwards [eventually_ge_atTop T₀, eventually_ge_atTop 1] with T hT h1
  have hq : 0 ≤ Real.log T ^ (2 - 2 * σ) := Real.rpow_nonneg (Real.log_nonneg h1) _
  rw [Real.norm_eq_abs, abs_of_nonneg hq]
  exact (h T hT).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hq)

end LeanClassics.LogZetaSigmaRH
