/-
**Prime gaps from a zero-free half-plane.** If ζ has no zero with Re s > b and b < 1, there is C such that
every large x has a prime in (x, x + C x^b log² x]. Taking x = p_n: p_{n+1} − p_n = O(p_n^b log² p_n).

At b = 1/2 (RH) this is a log-factor weaker than Cramér's √x log x (`Cramer.lean`); its use is at the
unconditional half-planes, b = 7/8 (QRH1) and b = bLiu (`problems/qrh1_liu_uncond`). It is not a record: the
classical short-interval exponents (Ingham 1937 and later) are far below 7/8.

Proof. `PrimeGaps.exists_prime_between_of_riemannHypothesis` with the θ bound replaced. If (x, y] holds no prime
then θ(y) = θ(x), so y − x = (θ(x) − x) − (θ(y) − y). The ε-free bound θ(x) − x = O(x^b log² x) comes from
`PsiSharpB.psi_sub_isBigO_of_zeroFreeRight` (Ingham's sharp von Koch) and ψ − θ = O(√x).
`exists_prime_of_theta_bound` is the step for a general gauge g.
-/
import LeanClassics.PrimeGaps
import LeanClassics.PsiSharpB

open Real Filter Asymptotics Topology
open LeanClassics.SBMGen LeanClassics.Abscissa

noncomputable section

namespace LeanClassics.PrimeGapsB

/-- **Short-interval step for a general gauge.** If |θ(x) − x| ≤ C₀ g(x) for x ≥ X, g > 0 there, g grows by at most
a factor K across [x, 2x], C > (1 + K)|C₀| and C g(x) ≤ x eventually, then every large x has a prime in
(x, x + C g(x)]. -/
theorem exists_prime_of_theta_bound {g : ℝ → ℝ} {C₀ K X C : ℝ} (hK : 0 ≤ K)
    (hθ : ∀ x, X ≤ x → |Chebyshev.theta x - x| ≤ C₀ * g x)
    (hpos : ∀ x, X ≤ x → 0 < g x)
    (hdbl : ∀ᶠ x : ℝ in atTop, ∀ y, x ≤ y → y ≤ 2 * x → g y ≤ K * g x)
    (hCbig : (1 + K) * |C₀| < C)
    (hsmall : ∀ᶠ x : ℝ in atTop, C * g x ≤ x) :
    ∀ᶠ x : ℝ in atTop, ∃ p : ℕ, p.Prime ∧ x < p ∧ (p : ℝ) ≤ x + C * g x := by
  filter_upwards [hdbl, hsmall, eventually_ge_atTop (max X 1)] with x hdx hsx hxX
  have hx1 : 1 ≤ x := (le_max_right _ _).trans hxX
  have hXx : X ≤ x := (le_max_left _ _).trans hxX
  have hx0 : 0 < x := by linarith
  have hgx : 0 < g x := hpos x hXx
  set y := x + C * g x with hy
  have hC : 0 < C := lt_of_le_of_lt (mul_nonneg (by linarith) (abs_nonneg _)) hCbig
  have hxy : x ≤ y := by have := mul_pos hC hgx; linarith
  have hy2 : y ≤ 2 * x := by linarith
  by_contra hno
  push Not at hno
  have hθe : Chebyshev.theta y = Chebyshev.theta x := by
    refine PrimeGaps.theta_eq_of_no_prime hxy fun p hp hpx => ?_
    have h1 : x < p := (Nat.floor_lt hx0.le).mp hpx
    exact (Nat.floor_lt (by linarith)).mpr (hno p hp h1)
  have bx := hθ x hXx
  have byy := hθ y (hXx.trans hxy)
  have hgy0 : 0 < g y := hpos y (hXx.trans hxy)
  have hgy := hdx y hxy hy2
  have h1 : |Chebyshev.theta x - x| ≤ |C₀| * g x :=
    bx.trans (mul_le_mul_of_nonneg_right (le_abs_self _) hgx.le)
  have h2 : |Chebyshev.theta y - y| ≤ |C₀| * (K * g x) :=
    byy.trans (mul_le_mul (le_abs_self _) hgy hgy0.le (abs_nonneg _))
  have e : C * g x = (Chebyshev.theta x - x) - (Chebyshev.theta y - y) := by rw [hθe, hy]; ring
  have h3 : C * g x ≤ |C₀| * g x + |C₀| * (K * g x) := by
    rw [e]
    have := abs_sub (Chebyshev.theta x - x) (Chebyshev.theta y - y)
    have := le_abs_self ((Chebyshev.theta x - x) - (Chebyshev.theta y - y))
    linarith
  have h4 : (1 + K) * |C₀| * g x < C * g x := mul_lt_mul_of_pos_right hCbig hgx
  nlinarith

/-- √x = O(x^b log² x) for b ≥ 1/2. -/
lemma sqrt_isBigO_rpow_mul_log_sq {b : ℝ} (hb : 1 / 2 ≤ b) :
    Real.sqrt =O[atTop] fun x : ℝ => x ^ b * Real.log x ^ 2 := by
  refine IsBigO.of_bound 1 ?_
  filter_upwards [eventually_ge_atTop (Real.exp 1)] with x hx
  have hx1 : 1 ≤ x := le_trans (Real.one_le_exp zero_le_one) hx
  have hl1 : 1 ≤ Real.log x := by
    rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) hx
  have hs : Real.sqrt x ≤ x ^ b := by
    rw [Real.sqrt_eq_rpow]; exact Real.rpow_le_rpow_of_exponent_le hx1 hb
  have hxb : 0 ≤ x ^ b := Real.rpow_nonneg (by linarith) _
  rw [Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.norm_of_nonneg (by positivity), one_mul]
  calc Real.sqrt x ≤ x ^ b := hs
    _ = x ^ b * 1 := (mul_one _).symm
    _ ≤ x ^ b * Real.log x ^ 2 := mul_le_mul_of_nonneg_left (by nlinarith) hxb

/-- **Θ ≤ b ⇒ θ(x) = x + O(x^b log² x).** -/
theorem theta_sub_isBigO_of_zeroFreeRight {b : ℝ} (hb : ZeroFreeRight b) :
    (fun x : ℝ => Chebyshev.theta x - x) =O[atTop] fun x : ℝ => x ^ b * Real.log x ^ 2 := by
  have hψ := PsiSharpB.psi_sub_isBigO_of_zeroFreeRight hb
  have hs := Chebyshev.isBigO_psi_sub_theta_sqrt.trans
    (sqrt_isBigO_rpow_mul_log_sq (half_le_of_zeroFreeRight hb))
  refine (hψ.sub hs).congr_left fun x => ?_
  simp only [Pi.sub_apply]; ring

/-- **Prime gaps from a zero-free half-plane.** If ζ has no zero with Re s > b and b < 1, there is C such that every
large x has a prime in (x, x + C x^b log² x]. -/
theorem exists_prime_between_of_zeroFreeRight {b : ℝ} (hb : ZeroFreeRight b) (hb1 : b < 1) :
    ∃ C : ℝ, ∀ᶠ x : ℝ in atTop,
      ∃ p : ℕ, p.Prime ∧ x < p ∧ (p : ℝ) ≤ x + C * (x ^ b * Real.log x ^ 2) := by
  have hb2 : 1 / 2 ≤ b := half_le_of_zeroFreeRight hb
  have hb0 : 0 < b := by linarith
  set g : ℝ → ℝ := fun x => x ^ b * Real.log x ^ 2 with hg
  obtain ⟨C₀, hC₀⟩ := (theta_sub_isBigO_of_zeroFreeRight hb).bound
  obtain ⟨X₀, hX₀⟩ := eventually_atTop.mp hC₀
  set X := max X₀ 2 with hX
  have hpos : ∀ x, X ≤ x → 0 < g x := by
    intro x hx
    have hx2 : 2 ≤ x := (le_max_right _ _).trans hx
    have hl : 0 < Real.log x := Real.log_pos (by linarith)
    exact mul_pos (Real.rpow_pos_of_pos (by linarith) b) (by positivity)
  have hθ : ∀ x, X ≤ x → |Chebyshev.theta x - x| ≤ C₀ * g x := by
    intro x hx
    have h := hX₀ x ((le_max_left _ _).trans hx)
    rwa [Real.norm_eq_abs, Real.norm_of_nonneg (hpos x hx).le] at h
  set K : ℝ := 8 with hK
  have hdbl : ∀ᶠ x : ℝ in atTop, ∀ y, x ≤ y → y ≤ 2 * x → g y ≤ K * g x := by
    filter_upwards [eventually_ge_atTop (2 : ℝ)] with x hx2 y hxy hy2
    have hx0 : 0 < x := by linarith
    have hlx : 0 < Real.log x := Real.log_pos (by linarith)
    have hly0 : 0 ≤ Real.log y := Real.log_nonneg (by linarith)
    have hly : Real.log y ≤ 2 * Real.log x := by
      calc Real.log y ≤ Real.log (2 * x) := Real.log_le_log (by linarith) hy2
        _ = Real.log 2 + Real.log x := Real.log_mul (by norm_num) hx0.ne'
        _ ≤ Real.log x + Real.log x := by
            have := Real.log_le_log (by norm_num) hx2
            linarith
        _ = 2 * Real.log x := by ring
    have hyb : y ^ b ≤ 2 * x ^ b := by
      calc y ^ b ≤ (2 * x) ^ b := Real.rpow_le_rpow (by linarith) hy2 hb0.le
        _ = 2 ^ b * x ^ b := Real.mul_rpow (by norm_num) hx0.le
        _ ≤ 2 * x ^ b := by
          refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hx0.le _)
          calc (2 : ℝ) ^ b ≤ 2 ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hb1.le
            _ = 2 := Real.rpow_one 2
    have hly2 : Real.log y ^ 2 ≤ 4 * Real.log x ^ 2 := by nlinarith
    simp only [hg, hK]
    calc y ^ b * Real.log y ^ 2 ≤ (2 * x ^ b) * (4 * Real.log x ^ 2) :=
          mul_le_mul hyb hly2 (by positivity) (by positivity)
      _ = 8 * (x ^ b * Real.log x ^ 2) := by ring
  set C : ℝ := (1 + K) * |C₀| + 1 with hC
  have hCpos : 0 < C := by
    have : 0 ≤ (1 + K) * |C₀| := mul_nonneg (by rw [hK]; norm_num) (abs_nonneg _)
    linarith
  have hsmall : ∀ᶠ x : ℝ in atTop, C * g x ≤ x := by
    have hlo := (isLittleO_log_rpow_rpow_atTop (2 : ℝ) (by linarith : (0 : ℝ) < 1 - b)).bound
      (by positivity : (0 : ℝ) < 1 / C)
    filter_upwards [hlo, eventually_ge_atTop (1 : ℝ)] with x hx hx1
    have hx0 : 0 < x := by linarith
    have hl : 0 ≤ Real.log x := Real.log_nonneg hx1
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hl _), Real.norm_of_nonneg (Real.rpow_nonneg hx0.le _)] at hx
    rw [show Real.log x ^ (2 : ℝ) = Real.log x ^ 2 by exact_mod_cast Real.rpow_natCast (Real.log x) 2] at hx
    have hxb : 0 < x ^ b := Real.rpow_pos_of_pos hx0 b
    have e : x ^ b * x ^ (1 - b) = x := by rw [← Real.rpow_add hx0]; simp
    have h1 : C * Real.log x ^ 2 ≤ x ^ (1 - b) := by
      have := mul_le_mul_of_nonneg_left hx hCpos.le
      rwa [← mul_assoc, mul_one_div_cancel hCpos.ne', one_mul] at this
    calc C * g x = x ^ b * (C * Real.log x ^ 2) := by simp only [hg]; ring
      _ ≤ x ^ b * x ^ (1 - b) := mul_le_mul_of_nonneg_left h1 hxb.le
      _ = x := e
  exact ⟨C, exists_prime_of_theta_bound (by norm_num [hK]) hθ hpos hdbl (by linarith) hsmall⟩

end LeanClassics.PrimeGapsB
