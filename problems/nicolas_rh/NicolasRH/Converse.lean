import NicolasRH.Transfer
import NicolasRH.Main

/-!
# Nicolas's criterion: `RiemannHypothesis ↔ NicolasStatement`

`NicolasRH.Transfer.not_nicolasStatement_of_zero` proves the `¬RH` half under a power saving for `θ`
(input (B)), which is false when the real parts of the zeros have supremum `Θ = 1`. This file removes
(B), following Nicolas 1983 (*Petites valeurs de la fonction d'Euler*, J. Number Theory 17, 375–388,
end of §4; `problems/lean_classics/NICOLAS.md`, "The case Θ = 1", steps 3–6). Nicolas does not absorb
the error `(θ(x)/x − 1)²` pointwise; he evaluates `log f` only at the points where `y(x) = K(x) − x^{−b}`
has a local maximum, and there `θ(x) − x` is small.

The form used here needs no derivatives:

* `nicolasK_sub`: `K(a) − K(c) = ∫_a^c (θ(t) − t) w(t) dt` (`w` Nicolas's kernel, `2 ≤ a ≤ c`);
* `abs_thetaError_le_of_max`: if `y(x) ≥ y(x − h)` and `y(x) ≥ y(x + h)` for some `0 < h ≤ 1`, then
  `|θ(x) − x| ≤ 2 log x + 4 b x^{1−b} log x` (on `[x − h, x + h]`, `θ` moves by at most one prime);
* `exists_max_point`: a zero `ρ` with `Re ρ > 1/2` gives, beyond every `X`, a point of `[X₁, Z]` where `y`
  is maximal, with `y(X₁) < 0 < y(x₁) ` and `y(Z) < 0` (the `Ω₋` of `J` from Robin1984 at the two ends,
  input (A) for `J` in between), so the maximum is interior and positive;
* `frequently_one_lt_nicolasFunction_of_zero`: at those points `log f ≥ K − 4/x − 10 (θ/x − 1)² > 0`.

Main results: `not_nicolasStatement_of_not_riemannHypothesis` and
`riemannHypothesis_iff_nicolasStatement` (with Mathlib's `RiemannHypothesis`).
-/

open Real Filter Set MeasureTheory Topology

noncomputable section

namespace NicolasRH.Converse

open NicolasRH NicolasRH.OmegaPlus Robin1984

/-- The integrand of Nicolas's `K`: `(θ(t) − t) w(t)`. -/
def thetaIntegrand (t : ℝ) : ℝ := nicolasThetaError t * nicolasTailKernel t

lemma thetaIntegrand_integrableOn : IntegrableOn thetaIntegrand (Ioi 2) :=
  nicolasThetaTail_integrableOn_Ioi_two

lemma integrableOn_of_subset {s : Set ℝ} (hs : s ⊆ Ioi 2) : IntegrableOn thetaIntegrand s :=
  thetaIntegrand_integrableOn.mono_set hs

/-! ## Elementary facts: `θ` across a gap of length `≤ 1`, the kernel, `x^{−b}` -/

lemma theta_natCast_succ (n : ℕ) :
    Chebyshev.theta ((n + 1 : ℕ) : ℝ) =
      Chebyshev.theta (n : ℝ) + if (n + 1).Prime then log ((n + 1 : ℕ) : ℝ) else 0 := by
  rw [Chebyshev.theta, Chebyshev.theta, Nat.floor_natCast, Nat.floor_natCast,
    Finset.sum_filter, Finset.sum_filter, Finset.sum_Ioc_succ_top (Nat.zero_le n)]

/-- `θ(x) − θ(y) ≤ log x` when `0 ≤ y ≤ x ≤ y + 1` and `1 ≤ x`: at most one integer lies in `(y, x]`. -/
lemma theta_sub_le {x y : ℝ} (hy : 0 ≤ y) (hyx : y ≤ x) (hxy : x ≤ y + 1) (hx : 1 ≤ x) :
    Chebyshev.theta x - Chebyshev.theta y ≤ log x := by
  have hlog : 0 ≤ log x := log_nonneg hx
  rw [Chebyshev.theta_eq_theta_coe_floor x, Chebyshev.theta_eq_theta_coe_floor y]
  have h1 : ⌊y⌋₊ ≤ ⌊x⌋₊ := Nat.floor_le_floor hyx
  have h2 : ⌊x⌋₊ ≤ ⌊y⌋₊ + 1 := by
    have := Nat.floor_le_floor (a := x) (b := y + 1) hxy
    rwa [Nat.floor_add_one hy] at this
  rcases Nat.lt_or_ge ⌊y⌋₊ ⌊x⌋₊ with hlt | hge
  · have heq : ⌊x⌋₊ = ⌊y⌋₊ + 1 := by omega
    rw [heq, theta_natCast_succ]
    split_ifs with hp
    · have hle : (((⌊y⌋₊ + 1 : ℕ)) : ℝ) ≤ x := by
        rw [← heq]; exact Nat.floor_le (by linarith)
      have hpos : (0 : ℝ) < ((⌊y⌋₊ + 1 : ℕ) : ℝ) := by exact_mod_cast hp.pos
      have := log_le_log hpos hle
      linarith
    · linarith
  · have heq : ⌊x⌋₊ = ⌊y⌋₊ := le_antisymm hge h1
    rw [heq]
    linarith

lemma kernel_pos {t : ℝ} (ht : 1 < t) : 0 < nicolasTailKernel t := by
  unfold nicolasTailKernel
  have := log_pos ht
  positivity

lemma kernel_anti {s t : ℝ} (hs : 1 < s) (hst : s ≤ t) : nicolasTailKernel t ≤ nicolasTailKernel s := by
  unfold nicolasTailKernel
  have hls := log_pos hs
  have hlst : log s ≤ log t := log_le_log (by linarith) hst
  have hs0 : 0 < s := by linarith
  have h1 : 1 / log t ≤ 1 / log s := one_div_le_one_div_of_le hls hlst
  have h2 : 1 / log t ^ 2 ≤ 1 / log s ^ 2 :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ hls.le hlst 2)
  have h3 : s ^ 2 ≤ t ^ 2 := pow_le_pow_left₀ hs0.le hst 2
  have hnum : 0 ≤ 1 / log t + 1 / log t ^ 2 := by
    have := hls.trans_le hlst
    positivity
  calc (1 / log t + 1 / log t ^ 2) / t ^ 2 ≤ (1 / log t + 1 / log t ^ 2) / s ^ 2 :=
        div_le_div_of_nonneg_left hnum (by positivity) h3
    _ ≤ (1 / log s + 1 / log s ^ 2) / s ^ 2 := by
        apply div_le_div_of_nonneg_right _ (by positivity)
        linarith

lemma kernel_ge {x : ℝ} (hx : 1 < x) : 1 / (x ^ 2 * log x) ≤ nicolasTailKernel x := by
  unfold nicolasTailKernel
  have hl := log_pos hx
  have hx0 : 0 < x := by linarith
  have : 0 ≤ 1 / log x ^ 2 := by positivity
  rw [show 1 / (x ^ 2 * log x) = (1 / log x) / x ^ 2 by field_simp]
  apply div_le_div_of_nonneg_right _ (by positivity)
  linarith

/-- `u^{−b} − (u + h)^{−b} ≤ (b h / u) u^{−b}` for `0 ≤ b ≤ 1` (Bernoulli). -/
lemma rpow_neg_sub_le {u h b : ℝ} (hu : 0 < u) (hh : 0 ≤ h) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    u ^ (-b) - (u + h) ^ (-b) ≤ b * h / u * u ^ (-b) := by
  set s := h / u with hs
  have hs0 : 0 ≤ s := div_nonneg hh hu.le
  have huh : u + h = u * (1 + s) := by rw [hs]; field_simp
  have hB : (1 + s) ^ b ≤ 1 + b * s := rpow_one_add_le_one_add_mul_self (by linarith) hb0 hb1
  have hpos : 0 < (1 + s) ^ b := rpow_pos_of_pos (by linarith) b
  have hinv : 1 - b * s ≤ (1 + s) ^ (-b) := by
    rw [rpow_neg (by linarith)]
    have h1 : (1 + b * s)⁻¹ ≤ ((1 + s) ^ b)⁻¹ := inv_anti₀ hpos hB
    have h2 : 1 - b * s ≤ (1 + b * s)⁻¹ := by
      have hbs : 0 ≤ b * s := mul_nonneg hb0 hs0
      rw [← one_div, le_div_iff₀ (by linarith)]
      nlinarith
    linarith
  have hu0 : 0 < u ^ (-b) := rpow_pos_of_pos hu _
  rw [huh, mul_rpow hu.le (by linarith)]
  have : u ^ (-b) * (1 - b * s) ≤ u ^ (-b) * (1 + s) ^ (-b) :=
    mul_le_mul_of_nonneg_left hinv hu0.le
  have hbs : b * h / u * u ^ (-b) = u ^ (-b) * (b * s) := by rw [hs]; ring
  rw [hbs]
  nlinarith

/-- `u^{−b} ≤ 2 x^{−b}` when `x ≤ 2u`, `0 ≤ b ≤ 1`. -/
lemma rpow_neg_le_two_mul {u x b : ℝ} (hu : 0 < u) (hxu : x ≤ 2 * u) (hx : 0 < x) (hb0 : 0 ≤ b)
    (hb1 : b ≤ 1) : u ^ (-b) ≤ 2 * x ^ (-b) := by
  rw [rpow_neg hu.le, rpow_neg hx.le]
  have hxb : x ^ b ≤ 2 * u ^ b := by
    calc x ^ b ≤ (2 * u) ^ b := rpow_le_rpow hx.le hxu hb0
      _ = 2 ^ b * u ^ b := mul_rpow (by norm_num) hu.le
      _ ≤ 2 * u ^ b := by
          apply mul_le_mul_of_nonneg_right _ (rpow_nonneg hu.le _)
          calc (2 : ℝ) ^ b ≤ 2 ^ (1 : ℝ) := rpow_le_rpow_of_exponent_le (by norm_num) hb1
            _ = 2 := rpow_one 2
  have hxb0 : 0 < x ^ b := rpow_pos_of_pos hx b
  have hub0 : 0 < u ^ b := rpow_pos_of_pos hu b
  rw [inv_le_iff_one_le_mul₀ hub0]
  calc (1 : ℝ) = x ^ b * (x ^ b)⁻¹ := (mul_inv_cancel₀ hxb0.ne').symm
    _ ≤ (2 * u ^ b) * (x ^ b)⁻¹ := mul_le_mul_of_nonneg_right hxb (inv_nonneg.mpr hxb0.le)
    _ = 2 * (x ^ b)⁻¹ * u ^ b := by ring

/-! ## `K` on a bounded interval -/

/-- `K(a) − K(c) = ∫_a^c (θ(t) − t) w(t) dt` for `2 ≤ a ≤ c`. -/
theorem nicolasK_sub {a c : ℝ} (ha : 2 ≤ a) (hac : a ≤ c) :
    nicolasK a - nicolasK c = ∫ t in a..c, thetaIntegrand t := by
  have h1 : IntegrableOn thetaIntegrand (Ioc a c) :=
    integrableOn_of_subset fun t ht => lt_of_le_of_lt ha ht.1
  have h2 : IntegrableOn thetaIntegrand (Ioi c) :=
    integrableOn_of_subset fun t ht => lt_of_le_of_lt (ha.trans hac) ht
  have hU := setIntegral_union (Ioc_disjoint_Ioi_same (a := a) (b := c)) measurableSet_Ioi h1 h2
  rw [Ioc_union_Ioi_eq_Ioi hac] at hU
  rw [intervalIntegral.integral_of_le hac]
  unfold nicolasK
  change (∫ t in Ioi a, thetaIntegrand t) - (∫ t in Ioi c, thetaIntegrand t) = _
  rw [hU]
  ring

lemma intervalIntegrable_of {a c : ℝ} (ha : 2 < a) (hac : a ≤ c) :
    IntervalIntegrable thetaIntegrand volume a c :=
  (intervalIntegrable_iff_integrableOn_Icc_of_le hac).mpr
    (integrableOn_of_subset fun t ht => lt_of_lt_of_le ha ht.1)

/-- `y(x) = K(x) − x^{−b}` is continuous on `[a, c]`, `a > 2`. -/
theorem continuousOn_turning {a c b : ℝ} (ha : 2 < a) (hac : a ≤ c) :
    ContinuousOn (fun x => nicolasK x - x ^ (-b)) (Icc a c) := by
  have hint : IntegrableOn thetaIntegrand (uIcc a c) := by
    rw [uIcc_of_le hac]
    exact integrableOn_of_subset fun t ht => lt_of_lt_of_le ha ht.1
  have hprim := intervalIntegral.continuousOn_primitive_interval hint
  rw [uIcc_of_le hac] at hprim
  have hK : ContinuousOn nicolasK (Icc a c) := by
    have hc : ContinuousOn (fun x => nicolasK a - ∫ t in a..x, thetaIntegrand t) (Icc a c) :=
      continuousOn_const.sub hprim
    apply hc.congr
    intro x hx
    have := nicolasK_sub ha.le hx.1
    simp only
    linarith
  apply hK.sub
  exact continuousOn_id.rpow_const fun x hx => Or.inl (by
    have : 0 < x := by linarith [hx.1]
    exact this.ne')

/-! ## At a local maximum of `y`, `θ(x) − x` is small -/

/-- **Nicolas's step 4, derivative-free.** If `y(x) = K(x) − x^{−b}` satisfies `y(x − h) ≤ y(x)` and
`y(x + h) ≤ y(x)` for some `0 < h ≤ 1`, then `|θ(x) − x| ≤ 2 log x + 4 b x x^{−b} log x`. -/
theorem abs_thetaError_le_of_max {b x h : ℝ} (hb0 : 0 ≤ b) (hb1 : b ≤ 1) (hx : 4 ≤ x) (hh0 : 0 < h)
    (hh1 : h ≤ 1)
    (hL : nicolasK (x - h) - (x - h) ^ (-b) ≤ nicolasK x - x ^ (-b))
    (hR : nicolasK (x + h) - (x + h) ^ (-b) ≤ nicolasK x - x ^ (-b)) :
    |Chebyshev.theta x - x| ≤ 2 * log x + 4 * b * x * x ^ (-b) * log x := by
  have hx0 : 0 < x := by linarith
  have hlog : 0 < log x := log_pos (by linarith)
  have hlog1 : log (x + 1) ≤ 2 * log x := by
    rw [← log_rpow hx0, show x ^ (2 : ℝ) = x ^ 2 by norm_cast]
    exact log_le_log (by linarith) (by nlinarith)
  have hxb : 0 < x ^ (-b) := rpow_pos_of_pos hx0 _
  have hextra : 0 ≤ 4 * b * x * x ^ (-b) * log x := by positivity
  rw [abs_le]
  constructor
  · -- lower bound, from the right comparison
    by_contra hneg
    set M := Chebyshev.theta x - x + 2 * log x with hM
    have hM0 : M < 0 := by rw [hM]; linarith
    have hwpos : 0 < nicolasTailKernel (x + h) := kernel_pos (by linarith)
    have hint : (∫ t in x..(x + h), thetaIntegrand t) ≤ ∫ t in x..(x + h), M * nicolasTailKernel (x + h) := by
      apply intervalIntegral.integral_mono_on (by linarith) (intervalIntegrable_of (by linarith) (by linarith))
        intervalIntegrable_const
      intro t ht
      have hθ := theta_sub_le (x := t) (y := x) hx0.le ht.1 (by linarith [ht.2]) (by linarith [ht.1])
      have hlogt : log t ≤ log (x + 1) := log_le_log (by linarith [ht.1]) (by linarith [ht.2])
      have hS : nicolasThetaError t ≤ M := by
        unfold nicolasThetaError; rw [hM]; linarith [ht.1]
      have hw0 : 0 ≤ nicolasTailKernel t := (kernel_pos (by linarith [ht.1])).le
      have hwt : nicolasTailKernel (x + h) ≤ nicolasTailKernel t := kernel_anti (by linarith [ht.1]) ht.2
      unfold thetaIntegrand
      calc nicolasThetaError t * nicolasTailKernel t ≤ M * nicolasTailKernel t :=
            mul_le_mul_of_nonneg_right hS hw0
        _ ≤ M * nicolasTailKernel (x + h) := mul_le_mul_of_nonpos_left hwt hM0.le
    rw [intervalIntegral.integral_const, smul_eq_mul] at hint
    have hdiff := nicolasK_sub (a := x) (c := x + h) (by linarith) (by linarith)
    have hmono : (x + h) ^ (-b) ≤ x ^ (-b) := rpow_le_rpow_of_nonpos hx0 (by linarith) (by linarith)
    have hneg' : (x + h - x) * (M * nicolasTailKernel (x + h)) < 0 := by
      have : M * nicolasTailKernel (x + h) < 0 := mul_neg_of_neg_of_pos hM0 hwpos
      nlinarith
    linarith
  · -- upper bound, from the left comparison
    by_contra hpos
    set m := Chebyshev.theta x - x - 2 * log x with hm
    have hm0 : 4 * b * x * x ^ (-b) * log x < m := by rw [hm]; linarith
    have hmpos : 0 < m := lt_of_le_of_lt hextra hm0
    have hwx : 0 < nicolasTailKernel x := kernel_pos (by linarith)
    have hint : (∫ t in (x - h)..x, m * nicolasTailKernel x) ≤ ∫ t in (x - h)..x, thetaIntegrand t := by
      apply intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const
        (intervalIntegrable_of (by linarith) (by linarith))
      intro t ht
      have hθ := theta_sub_le (x := x) (y := t) (by linarith [ht.1]) ht.2 (by linarith [ht.1])
        (by linarith)
      have hS : m ≤ nicolasThetaError t := by
        unfold nicolasThetaError; rw [hm]; linarith [ht.2]
      have hwt : nicolasTailKernel x ≤ nicolasTailKernel t := kernel_anti (by linarith [ht.1]) ht.2
      unfold thetaIntegrand
      exact mul_le_mul hS hwt hwx.le (hmpos.le.trans hS)
    rw [intervalIntegral.integral_const, smul_eq_mul] at hint
    have hdiff := nicolasK_sub (a := x - h) (c := x) (by linarith) (by linarith)
    have hB := rpow_neg_sub_le (u := x - h) (h := h) (b := b) (by linarith) hh0.le hb0 hb1
    rw [sub_add_cancel] at hB
    have h2 := rpow_neg_le_two_mul (u := x - h) (x := x) (b := b) (by linarith) (by linarith) hx0 hb0 hb1
    have hinvu : 1 / (x - h) ≤ 2 / x := by
      rw [div_le_div_iff₀ (by linarith) hx0]; linarith
    -- `m w(x) h ≤ 4 b h x^{−b} / x`
    have hchain : m * nicolasTailKernel x * h ≤ 4 * b * h * x ^ (-b) / x := by
      have e1 : (x - (x - h)) * (m * nicolasTailKernel x) = m * nicolasTailKernel x * h := by ring
      have e2 : b * h / (x - h) * (x - h) ^ (-b) ≤ b * h * (2 / x) * (2 * x ^ (-b)) := by
        have hbh : 0 ≤ b * h := mul_nonneg hb0 hh0.le
        have : b * h / (x - h) = b * h * (1 / (x - h)) := by ring
        rw [this]
        apply mul_le_mul (mul_le_mul_of_nonneg_left hinvu hbh) h2
          (rpow_nonneg (by linarith) _) (by positivity)
      have e3 : b * h * (2 / x) * (2 * x ^ (-b)) = 4 * b * h * x ^ (-b) / x := by ring
      linarith
    have hmw : m * nicolasTailKernel x ≤ 4 * b * x ^ (-b) / x := by
      have : m * nicolasTailKernel x * h ≤ 4 * b * x ^ (-b) / x * h := by
        calc m * nicolasTailKernel x * h ≤ 4 * b * h * x ^ (-b) / x := hchain
          _ = 4 * b * x ^ (-b) / x * h := by ring
      exact le_of_mul_le_mul_right this hh0
    have hk := kernel_ge (x := x) (by linarith)
    have hm1 : m * (1 / (x ^ 2 * log x)) ≤ 4 * b * x ^ (-b) / x :=
      (mul_le_mul_of_nonneg_left hk hmpos.le).trans hmw
    have hfin : m ≤ 4 * b * x * x ^ (-b) * log x := by
      have hden : 0 < x ^ 2 * log x := by positivity
      have : m = m * (1 / (x ^ 2 * log x)) * (x ^ 2 * log x) := by field_simp
      rw [this]
      calc m * (1 / (x ^ 2 * log x)) * (x ^ 2 * log x) ≤ 4 * b * x ^ (-b) / x * (x ^ 2 * log x) :=
            mul_le_mul_of_nonneg_right hm1 hden.le
        _ = 4 * b * x * x ^ (-b) * log x := by field_simp
    linarith

/-! ## The turning points -/

lemma eventually_rpow_neg_le {a ε : ℝ} (ha : 0 < a) (hε : 0 < ε) :
    ∀ᶠ x : ℝ in atTop, x ^ (-a) ≤ ε :=
  (tendsto_rpow_neg_atTop ha).eventually (ge_mem_nhds hε)

/-- `x^{−b} (log x)² → 0`. -/
lemma eventually_log_sq_mul_rpow_le {b ε : ℝ} (hb : 0 < b) (hε : 0 < ε) :
    ∀ᶠ x : ℝ in atTop, x ^ (-b) * log x ^ 2 ≤ ε := by
  have h := (isLittleO_log_rpow_rpow_atTop (2 : ℝ) hb).tendsto_div_nhds_zero
  filter_upwards [h.eventually (ge_mem_nhds hε), eventually_gt_atTop (1 : ℝ)] with x hx hx1
  have hl := log_pos hx1
  have hx0 : 0 < x := by linarith
  rw [show log x ^ (2 : ℝ) = log x ^ 2 by norm_cast, div_eq_mul_inv, ← rpow_neg hx0.le] at hx
  linarith

/-- **The points `x_i`.** If `ζ(ρ) = 0` with `Re ρ > 1/2` and `1 − Re ρ < b' < b < 1/2`, then beyond every
`X` there is `x` and `0 < h ≤ 1` with `y(x) > 0`, `y(x − h) ≤ y(x)`, `y(x + h) ≤ y(x)`,
`y = K − x^{−b}`. -/
theorem exists_turning_point {rho : ℂ} (hZero : riemannZeta rho = 0) (hHalf : (1 / 2 : ℝ) < rho.re)
    {b' b : ℝ} (hb' : 1 - rho.re < b') (hbb : b' < b) (hb : b < 1 / 2) (X : ℝ) :
    ∃ x h : ℝ, X ≤ x ∧ 0 < h ∧ h ≤ 1 ∧ x ^ (-b) < nicolasK x ∧
      nicolasK (x - h) - (x - h) ^ (-b) ≤ nicolasK x - x ^ (-b) ∧
      nicolasK (x + h) - (x + h) ^ (-b) ≤ nicolasK x - x ^ (-b) := by
  have hOne : rho.re < 1 := by
    by_contra h
    exact riemannZeta_ne_zero_of_one_le_re (not_lt.mp h) hZero
  obtain ⟨b'', -, -, c, hc, hMinus⟩ :=
    exists_nicolasJ_omegaMinus_of_riemannZeta_zero_re_gt_half hZero hHalf hOne
  have hJ := frequently_rpow_le_nicolasJ_of_zero hZero hHalf hb' (by linarith)
  -- `x^{−b} + 8 x^{−1/2} < x^{−b'}` eventually
  have hEv : ∀ᶠ x : ℝ in atTop, x ^ (-b) + 8 * x ^ (-(1 / 2 : ℝ)) < x ^ (-b') := by
    filter_upwards [eventually_rpow_neg_le (a := b - b') (ε := 1 / 4) (by linarith) (by norm_num),
      eventually_rpow_neg_le (a := 1 / 2 - b') (ε := 1 / 16) (by linarith) (by norm_num),
      eventually_gt_atTop (0 : ℝ)] with x h1 h2 hx0
    have e1 : x ^ (-b) = x ^ (-b') * x ^ (-(b - b')) := by rw [← rpow_add hx0]; ring_nf
    have e2 : x ^ (-(1 / 2 : ℝ)) = x ^ (-b') * x ^ (-(1 / 2 - b')) := by rw [← rpow_add hx0]; ring_nf
    have hp : 0 < x ^ (-b') := rpow_pos_of_pos hx0 _
    rw [e1, e2]
    nlinarith
  obtain ⟨X2, hX2⟩ := eventually_atTop.mp hEv
  -- the point where `y < 0` on the left
  have hNeg : ∀ Y : ℝ, ∃ z, Y ≤ z ∧ nicolasK z - z ^ (-b) < 0 := by
    intro Y
    obtain ⟨z, hz, hzc⟩ := hMinus (max Y 3)
    refine ⟨z, (le_max_left _ _).trans hz, ?_⟩
    have hz3 : 3 ≤ z := (le_max_right _ _).trans hz
    have hz0 : 0 < z := by linarith
    have hKJ := nicolasK_le_J (x := z) (by linarith)
      (nicolasThetaTail_integrableOn_Ioi_two.mono_set (Ioi_subset_Ioi (by linarith)))
      (nicolasPsiTail_integrableOn_Ioi_three.mono_set (Ioi_subset_Ioi hz3))
    have h1 : 0 < c * z ^ (-b'') := mul_pos hc (rpow_pos_of_pos hz0 _)
    have h2 : 0 < z ^ (-b) := rpow_pos_of_pos hz0 _
    change c * z ^ (-b'') ≤ -nicolasJ z at hzc
    linarith
  obtain ⟨X1, hX1, hyX1⟩ := hNeg (max X (max X2 3))
  have hX1' : 3 ≤ X1 := (le_max_right _ _).trans ((le_max_right _ _).trans hX1)
  obtain ⟨x1, hx1, hJx1⟩ := frequently_atTop.mp hJ (X1 + 1)
  have hyx1 : 0 < nicolasK x1 - x1 ^ (-b) := by
    have hT := primePowerTail_le (x := x1) (by linarith)
    have hE := hX2 x1 (by
      have := (le_max_left X2 3).trans ((le_max_right X _).trans hX1)
      linarith)
    linarith
  obtain ⟨Z, hZ, hyZ⟩ := hNeg (x1 + 1)
  have hX1Z : X1 ≤ Z := by linarith
  obtain ⟨xs, hxs, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hX1Z)
    (continuousOn_turning (b := b) (by linarith) hX1Z)
  have hmax' := isMaxOn_iff.mp hmax
  have hge : nicolasK x1 - x1 ^ (-b) ≤ nicolasK xs - xs ^ (-b) :=
    hmax' x1 ⟨by linarith, by linarith⟩
  have hlo : X1 < xs := by
    rcases eq_or_lt_of_le hxs.1 with h | h
    · rw [← h] at hge; linarith
    · exact h
  have hhi : xs < Z := by
    rcases eq_or_lt_of_le hxs.2 with h | h
    · rw [h] at hge; linarith
    · exact h
  set h := min 1 (min (xs - X1) (Z - xs)) with hh
  have hh0 : 0 < h := lt_min one_pos (lt_min (by linarith) (by linarith))
  have hh1 : h ≤ 1 := min_le_left _ _
  have hh2 : h ≤ xs - X1 := (min_le_right _ _).trans (min_le_left _ _)
  have hh3 : h ≤ Z - xs := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨xs, h, ?_, hh0, hh1, by linarith, hmax' _ ⟨by linarith, by linarith⟩,
    hmax' _ ⟨by linarith, by linarith⟩⟩
  exact ((le_max_left _ _).trans hX1).trans hxs.1

/-! ## The `¬RH` half -/

/-- **Nicolas 1983, Théorème 3(c), the sign needed for the criterion**: a zero `ρ` with `Re ρ > 1/2` makes
`f(x) > 1` for arbitrarily large `x`. No power saving for `θ` is assumed. -/
theorem frequently_one_lt_nicolasFunction_of_zero {rho : ℂ} (hZero : riemannZeta rho = 0)
    (hHalf : (1 / 2 : ℝ) < rho.re) : ∃ᶠ x : ℝ in atTop, 1 < nicolasFunction x := by
  have hOne : rho.re < 1 := by
    by_contra h
    exact riemannZeta_ne_zero_of_one_le_re (not_lt.mp h) hZero
  set r := 1 - rho.re with hr
  have hr0 : 0 < r := by linarith
  have hr1 : r < 1 / 2 := by linarith
  set b' := (2 * r + 1 / 2) / 3 with hb'
  set b := (r + 1) / 3 with hb
  have hb0 : 0 < b := by linarith
  have hbh : b < 1 / 2 := by linarith
  -- the eventual size conditions
  have hEv : ∀ᶠ x : ℝ in atTop, 4 ≤ x ∧ 4 / x ≤ x ^ (-b) / 2 ∧ x ^ (-b) * log x ^ 2 ≤ 1 / 640 := by
    filter_upwards [eventually_ge_atTop (4 : ℝ),
      eventually_rpow_neg_le (a := 1 - b) (ε := 1 / 8) (by linarith) (by norm_num),
      eventually_log_sq_mul_rpow_le hb0 (by norm_num : (0 : ℝ) < 1 / 640)] with x hx4 h1 h2
    refine ⟨hx4, ?_, h2⟩
    have hx0 : 0 < x := by linarith
    have e : 4 / x = 4 * (x ^ (-b) * x ^ (-(1 - b))) := by
      rw [← rpow_add hx0, show -b + -(1 - b) = (-1 : ℝ) by ring, rpow_neg_one]; ring
    have hp : 0 < x ^ (-b) := rpow_pos_of_pos hx0 _
    rw [e]
    nlinarith
  rw [frequently_atTop]
  intro X0
  obtain ⟨X2, hX2⟩ := eventually_atTop.mp hEv
  obtain ⟨x, h, hx, hh0, hh1, hK, hL, hR⟩ :=
    exists_turning_point hZero hHalf (b' := b') (b := b) (by linarith) (by linarith) hbh (max X0 X2)
  obtain ⟨hx4, hsmall1, hsmall2⟩ := hX2 x ((le_max_right _ _).trans hx)
  refine ⟨x, (le_max_left _ _).trans hx, ?_⟩
  have hx0 : 0 < x := by linarith
  have hlog1 : 1 ≤ log x := by
    rw [← log_exp 1]; exact log_le_log (exp_pos 1) (by linarith [exp_one_lt_d9])
  have hS := abs_thetaError_le_of_max hb0.le (by linarith) hx4 hh0 hh1 hL hR
  have hxb : 0 < x ^ (-b) := rpow_pos_of_pos hx0 _
  -- `|θ/x − 1| ≤ 4 x^{−b} log x`
  have hinv : 1 / x ≤ x ^ (-b) := by
    have : x ^ (-(1 : ℝ)) ≤ x ^ (-b) := rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    rwa [rpow_neg_one, ← one_div] at this
  have ht : |Chebyshev.theta x / x - 1| ≤ 4 * (x ^ (-b) * log x) := by
    have e : Chebyshev.theta x / x - 1 = (Chebyshev.theta x - x) / x := by field_simp
    rw [e, abs_div, abs_of_pos hx0, div_le_iff₀ hx0]
    have h2 : 2 * log x ≤ 2 * (x ^ (-b) * log x) * x := by
      have : 1 ≤ x ^ (-b) * x := by
        have := mul_le_mul_of_nonneg_right hinv hx0.le
        rwa [one_div, inv_mul_cancel₀ hx0.ne'] at this
      nlinarith
    have h3 : 4 * b * x * x ^ (-b) * log x ≤ 2 * (x ^ (-b) * log x) * x := by
      have : 0 ≤ x * x ^ (-b) * log x := by positivity
      nlinarith
    linarith
  have hP : x ^ (-b) * log x ≤ x ^ (-b) * log x ^ 2 := by
    apply mul_le_mul_of_nonneg_left _ hxb.le
    nlinarith
  have hnear : |Chebyshev.theta x / x - 1| ≤ 1 / 4 := by linarith
  have hsq : 10 * (Chebyshev.theta x / x - 1) ^ 2 ≤ x ^ (-b) / 4 := by
    have h1 : (Chebyshev.theta x / x - 1) ^ 2 ≤ (4 * (x ^ (-b) * log x)) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) ht 2
    have h2 : (4 * (x ^ (-b) * log x)) ^ 2 = 16 * x ^ (-b) * (x ^ (-b) * log x ^ 2) := by ring
    have h3 : 16 * x ^ (-b) * (x ^ (-b) * log x ^ 2) ≤ 16 * x ^ (-b) * (1 / 640) :=
      mul_le_mul_of_nonneg_left hsmall2 (by positivity)
    nlinarith
  have hlow := Transfer.neg_sub_le_log_nicolasFunction (by linarith) hnear
  have hD := mertensError_le (x := x) (by linarith)
  have hlogpos : 0 < log (nicolasFunction x) := by linarith
  have hθ : 1 < Chebyshev.theta x := by
    have h := (abs_le.mp hnear).1
    have : (3 / 4 : ℝ) ≤ Chebyshev.theta x / x := by linarith
    rw [le_div_iff₀ hx0] at this
    linarith
  exact (log_pos_iff (Transfer.nicolasFunction_pos hθ).le).mp hlogpos

/-- A zero off the critical line in the right half of the strip makes Nicolas's inequality fail for
infinitely many `k`. -/
theorem frequently_not_nicolasIneq_of_zero {rho : ℂ} (hZero : riemannZeta rho = 0)
    (hHalf : (1 / 2 : ℝ) < rho.re) : ∃ᶠ k : ℕ in atTop, ¬ NicolasIneq k :=
  Transfer.frequently_not_nicolasIneq_of_frequently (frequently_one_lt_nicolasFunction_of_zero hZero hHalf)

/-- **`¬RH` ⇒ Nicolas's inequality fails for infinitely many `k`.** -/
theorem frequently_not_nicolasIneq_of_not_riemannHypothesis (hNotRH : ¬ RiemannHypothesis) :
    ∃ᶠ k : ℕ in atTop, ¬ NicolasIneq k := by
  obtain ⟨rho, hZero, hHalf, -⟩ := exists_riemannZeta_zero_re_gt_half_of_not_riemannHypothesis hNotRH
  exact frequently_not_nicolasIneq_of_zero hZero hHalf

/-- **`¬RH` ⇒ `¬ NicolasStatement`.** -/
theorem not_nicolasStatement_of_not_riemannHypothesis (hNotRH : ¬ RiemannHypothesis) :
    ¬ NicolasStatement := by
  intro h
  obtain ⟨k, hk, hk'⟩ := frequently_atTop.mp (frequently_not_nicolasIneq_of_not_riemannHypothesis hNotRH) 1
  exact hk' (h k hk)

end NicolasRH.Converse

namespace NicolasRH

/-- **Nicolas's criterion (1983).** The Riemann hypothesis holds iff
`e^γ log log N_k < N_k / φ(N_k)` for every `k ≥ 1`, `N_k` the product of the first `k` primes.
`RiemannHypothesis` is Mathlib's. -/
theorem riemannHypothesis_iff_nicolasStatement : RiemannHypothesis ↔ NicolasStatement :=
  ⟨nicolasStatement_of_riemannHypothesis, fun h => by
    by_contra hNot
    exact Converse.not_nicolasStatement_of_not_riemannHypothesis hNot h⟩

end NicolasRH
