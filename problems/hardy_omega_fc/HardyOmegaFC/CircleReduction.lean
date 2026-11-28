import HardyOmegaFC.Circle
import HardyOmegaFC.CircleLattice

/-!
# Gauss circle problem, rung C1: the Diophantine reduction

`error_not_isLittleO_of_smoothedVoronoi : SmoothedVoronoiC → ¬E =o[atTop] (fun r => √r * √√r.log)`,
where `E` is formal-conjectures' circle error (copied in `HardyOmegaFC/Circle.lean`) and `SmoothedVoronoiC` is the
named analytic input: the Gaussian average of `E` in the radius,
`∫ φ_δ(u) E(R+u) du` with `φ_δ(u) = δ⁻¹ e^{-π u²/δ²}`, equals
`(√R/π) Σ_{k ∈ ℤ², k ≠ 0} ‖k‖^{-3/2} e^{-πδ²‖k‖²} cos(2πR‖k‖ - 3π/4)` up to `O(√R)`,
for `R ≥ R₀` and `(log R)⁻¹ ≤ δ ≤ 1`. Rungs C2-C5 (PLAN_C.md) prove it (2-D Poisson + disc Fourier transform + the
`J₁` asymptotic); this file shows it is all that is missing.

Argument: if `E = o(√r (log r)^{1/4})`, the smoothed average is `≤ ε √(2R) (log 2R)^{1/4} + 425` (`smooth_upper`).
Take `δ = 2/√M`, `R₂ = e^M` and Dirichlet's simultaneous approximation (`dirichlet_simul`, `Q = 64`) to find
`R = q R₂`, `1 ≤ q ≤ 64^M`, with `R √n` within `1/64` of an integer for all `n ≤ M`. Then every term with
`‖k‖² ≤ M` has `cos ≤ -1/2`, the rest is a tail `≤ 36 M^{1/4} e^{-4π}`, so the series is `≤ -(1/120)(M/4)^{1/4}`
(`main_sum_le`), while `log 2R ≤ 6M`. Comparing, `(M/4)^{1/4} ≤ 240π (C + 425)`: false for large `M`.
-/

open GaussCircleProblem Real Filter MeasureTheory Asymptotics
open scoped EuclideanGeometry

namespace HardyC1

theorem norm_vec_sq (m n : ℤ) : ‖!₂[(m:ℝ), (n:ℝ)]‖ ^ 2 = (m:ℝ) ^ 2 + (n:ℝ) ^ 2 := by
  simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]

theorem N_le (r : ℝ) : (N r : ℝ) ≤ (2 * |r| + 3) ^ 2 := by
  set K : ℤ := ⌈|r|⌉
  have hsub : { (m, n) : ℤ × ℤ | !₂[(m:ℝ), (n:ℝ)] ∈ Metric.closedBall (0 : ℝ²) r } ⊆
      ((Finset.Icc (-K) K) ×ˢ (Finset.Icc (-K) K) : Finset (ℤ × ℤ)) := by
    rintro ⟨m, n⟩ h
    simp only [Set.mem_ofPred_eq, Metric.mem_closedBall, dist_zero_right] at h
    have h0 : 0 ≤ r := le_trans (norm_nonneg _) h
    have hsq := norm_vec_sq m n
    have h2 : (m:ℝ)^2 + (n:ℝ)^2 ≤ r^2 := by
      rw [← hsq]; exact pow_le_pow_left₀ (norm_nonneg _) h 2
    have hm : |(m:ℝ)| ≤ |r| := by
      apply sq_le_sq.mp; nlinarith [sq_nonneg (n:ℝ)]
    have hn : |(n:ℝ)| ≤ |r| := by
      apply sq_le_sq.mp; nlinarith [sq_nonneg (m:ℝ)]
    have hK : |r| ≤ (K:ℝ) := Int.le_ceil _
    simp only [Finset.coe_product, Finset.coe_Icc, Set.mem_prod, Set.mem_Icc]
    rw [abs_le] at hm hn
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
    · have : (-(K:ℝ)) ≤ m := by linarith
      exact_mod_cast this
    · have : (m:ℝ) ≤ K := by linarith
      exact_mod_cast this
    · have : (-(K:ℝ)) ≤ n := by linarith
      exact_mod_cast this
    · have : (n:ℝ) ≤ K := by linarith
      exact_mod_cast this
  have hc := Set.ncard_le_ncard hsub (Finset.finite_toSet _)
  rw [Set.ncard_coe_finset] at hc
  have hK0 : 0 ≤ K := Int.ceil_nonneg (abs_nonneg r)
  have hcard : ((Finset.Icc (-K) K) ×ˢ (Finset.Icc (-K) K) : Finset (ℤ × ℤ)).card = (2 * K.toNat + 1) ^ 2 := by
    rw [Finset.card_product, Int.card_Icc]
    have : (K + 1 - -K).toNat = 2 * K.toNat + 1 := by omega
    rw [this]; ring
  rw [hcard] at hc
  have hKr : (K:ℝ) ≤ |r| + 1 := (Int.ceil_lt_add_one _).le
  have hKn : ((K.toNat : ℕ) : ℝ) = (K:ℝ) := by exact_mod_cast Int.toNat_of_nonneg hK0
  have : (N r : ℝ) ≤ ((2 * K.toNat + 1 : ℕ) : ℝ) ^ 2 := by exact_mod_cast hc
  push_cast at this; rw [hKn] at this
  have hK0' : (0:ℝ) ≤ K := by exact_mod_cast hK0
  nlinarith

theorem abs_E_le (r : ℝ) : |E r| ≤ 15 * (1 + r ^ 2) := by
  have h1 := N_le r
  have h0 : (0:ℝ) ≤ N r := Nat.cast_nonneg _
  have hpi := Real.pi_lt_four
  have hpi0 := Real.pi_pos
  have ha := abs_nonneg r
  have hsq : |r| ^ 2 = r ^ 2 := sq_abs r
  rw [E, abs_le]
  constructor <;> nlinarith [sq_nonneg (|r| - 1)]

/-- The Gaussian kernel of width `δ` in the radius, `∫ φ δ = 1`, `\hat φ δ (ξ) = exp(-π δ² ξ²)`. -/
noncomputable def phi (δ u : ℝ) : ℝ := δ⁻¹ * exp (-π * u ^ 2 / δ ^ 2)

theorem gauss_eq (δ u : ℝ) (c : ℝ) : exp (-(π / (c * δ ^ 2)) * u ^ 2) = exp (-π * u ^ 2 / (c * δ ^ 2)) := by
  congr 1; ring

theorem integral_gauss_scaled {δ : ℝ} (hδ : 0 < δ) {c : ℝ} (hc : 0 < c) :
    ∫ u : ℝ, exp (-(π / (c * δ ^ 2)) * u ^ 2) = √c * δ := by
  rw [integral_gaussian]
  have : π / (π / (c * δ ^ 2)) = c * δ ^ 2 := by field_simp
  rw [this, Real.sqrt_mul hc.le, Real.sqrt_sq hδ.le]

theorem integrable_gauss_scaled {δ : ℝ} (hδ : 0 < δ) {c : ℝ} (hc : 0 < c) :
    Integrable (fun u : ℝ => exp (-(π / (c * δ ^ 2)) * u ^ 2)) :=
  integrable_exp_neg_mul_sq (by positivity)

theorem phi_eq (δ u : ℝ) : phi δ u = δ⁻¹ * exp (-(π / (1 * δ ^ 2)) * u ^ 2) := by
  rw [phi, gauss_eq]; simp

theorem integral_phi {δ : ℝ} (hδ : 0 < δ) : ∫ u, phi δ u = 1 := by
  simp_rw [phi_eq]
  rw [integral_const_mul, integral_gauss_scaled hδ one_pos]
  simp [hδ.ne']

theorem integrable_phi {δ : ℝ} (hδ : 0 < δ) : Integrable (phi δ) := by
  have := (integrable_gauss_scaled hδ one_pos).const_mul δ⁻¹
  refine this.congr (Eventually.of_forall fun u => ?_)
  simp only [phi_eq]

theorem phi_nonneg {δ : ℝ} (hδ : 0 < δ) (u : ℝ) : 0 ≤ phi δ u := by
  unfold phi; positivity

/-- far-tail weight: `φ δ u · (180 u² + 120 u⁴) ≤ 300 δ⁻¹ exp(-(π/(2δ²)) u²)` for `δ ≤ 1`. -/
theorem phi_poly_le {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (u : ℝ) :
    phi δ u * (180 * u ^ 2 + 120 * u ^ 4) ≤ 300 * δ⁻¹ * exp (-(π / (2 * δ ^ 2)) * u ^ 2) := by
  set x := π * u ^ 2 / (2 * δ ^ 2) with hx
  have hx0 : 0 ≤ x := by positivity
  have hδ2 : δ ^ 2 ≤ 1 := by nlinarith
  have hδ20 : 0 < δ ^ 2 := by positivity
  have hu2 : u ^ 2 = 2 * δ ^ 2 * x / π := by rw [hx]; field_simp
  have hpi3 : 3 < π := Real.pi_gt_three
  have e1 : 1 + x + x ^ 2 / 2 ≤ exp x := Real.quadratic_le_exp_of_nonneg hx0
  have hsplit : exp (-π * u ^ 2 / δ ^ 2) = exp (-(π / (2 * δ ^ 2)) * u ^ 2) * exp (-x) := by
    rw [← Real.exp_add]; congr 1; rw [hx]; field_simp; ring
  have hexx : exp x * exp (-x) = 1 := by rw [← Real.exp_add]; simp
  -- 180 u² + 120 u⁴ ≤ 300 exp x
  have hpoly : 180 * u ^ 2 + 120 * u ^ 4 ≤ 300 * exp x := by
    have h4 : u ^ 4 = (u ^ 2) ^ 2 := by ring
    rw [h4, hu2]
    have hA : 2 * δ ^ 2 * x / π ≤ x := by
      rw [div_le_iff₀ Real.pi_pos]; nlinarith
    have hA0 : 0 ≤ 2 * δ ^ 2 * x / π := by positivity
    have hB : (2 * δ ^ 2 * x / π) ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ hA0 hA 2
    nlinarith
  unfold phi
  rw [hsplit]
  have hg : 0 ≤ exp (-(π / (2 * δ ^ 2)) * u ^ 2) := (Real.exp_pos _).le
  have hδi : 0 ≤ δ⁻¹ := by positivity
  have hmx : 0 ≤ exp (-x) := (Real.exp_pos _).le
  calc δ⁻¹ * (exp (-(π / (2 * δ ^ 2)) * u ^ 2) * exp (-x)) * (180 * u ^ 2 + 120 * u ^ 4)
      ≤ δ⁻¹ * (exp (-(π / (2 * δ ^ 2)) * u ^ 2) * exp (-x)) * (300 * exp x) :=
        mul_le_mul_of_nonneg_left hpoly (by positivity)
    _ = 300 * δ⁻¹ * exp (-(π / (2 * δ ^ 2)) * u ^ 2) * (exp x * exp (-x)) := by ring
    _ = 300 * δ⁻¹ * exp (-(π / (2 * δ ^ 2)) * u ^ 2) := by rw [hexx, mul_one]

/-- The FC comparison function. -/
noncomputable def fcf (r : ℝ) : ℝ := √r * √√r.log

theorem fcf_mono {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) : fcf a ≤ fcf b := by
  unfold fcf
  have hla : 0 ≤ Real.log a := Real.log_nonneg ha
  have hl : Real.log a ≤ Real.log b := Real.log_le_log (by linarith) hab
  exact mul_le_mul (Real.sqrt_le_sqrt hab) (Real.sqrt_le_sqrt (Real.sqrt_le_sqrt hl))
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)

theorem fcf_nonneg (a : ℝ) : 0 ≤ fcf a := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)

/-- **Upper bound.** If `E = o(√r (log r)^{1/4})`, the Gaussian average of `E` near `R` is at most
`ε √(2R) (log 2R)^{1/4} + 425`, uniformly in `0 < δ ≤ 1`. -/
theorem smooth_upper (hE : E =o[atTop] fcf) {ε : ℝ} (hε : 0 < ε) :
    ∃ R₁ : ℝ, 1 ≤ R₁ ∧ ∀ R ≥ R₁, ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
      |∫ u, phi δ u * E (R + u)| ≤ ε * fcf (2 * R) + 425 := by
  obtain ⟨R', hR'⟩ := eventually_atTop.mp (hE.bound hε)
  refine ⟨max (2 * R') 2, le_max_of_le_right (by norm_num), fun R hR δ hδ hδ1 => ?_⟩
  have hR2 : 2 ≤ R := le_trans (le_max_right _ _) hR
  have hRR' : 2 * R' ≤ R := le_trans (le_max_left _ _) hR
  set B := ε * fcf (2 * R)
  have hB0 : 0 ≤ B := mul_nonneg hε.le (fcf_nonneg _)
  -- pointwise bound
  have hpt : ∀ u, phi δ u * |E (R + u)| ≤
      B * phi δ u + 300 * δ⁻¹ * exp (-(π / (2 * δ ^ 2)) * u ^ 2) := by
    intro u
    have hp0 := phi_nonneg hδ u
    have hg0 : 0 ≤ 300 * δ⁻¹ * exp (-(π / (2 * δ ^ 2)) * u ^ 2) := by positivity
    by_cases hu : |u| ≤ R / 2
    · have hu' := abs_le.mp hu
      have h1 : R' ≤ R + u := by linarith
      have h2 : 1 ≤ R + u := by linarith
      have hb := hR' (R + u) h1
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (fcf_nonneg _)] at hb
      have hm : fcf (R + u) ≤ fcf (2 * R) := fcf_mono h2 (by linarith)
      have : |E (R + u)| ≤ B := le_trans hb (mul_le_mul_of_nonneg_left hm hε.le)
      nlinarith
    · push Not at hu
      have hE15 := abs_E_le (R + u)
      have hu2 : R ^ 2 < 4 * u ^ 2 := by
        have : R / 2 < |u| := hu
        have h0 : 0 ≤ R / 2 := by linarith
        have := mul_lt_mul'' this this h0 h0
        rw [← sq, ← sq, sq_abs] at this
        nlinarith
      have hEp : |E (R + u)| ≤ 180 * u ^ 2 + 120 * u ^ 4 := by
        have hR1 : (1:ℝ) ≤ R ^ 2 := by nlinarith
        have : 15 * (1 + (R + u) ^ 2) ≤ 180 * u ^ 2 + 120 * u ^ 4 := by
          nlinarith [sq_nonneg (R - u), sq_nonneg (R + u), sq_nonneg u, sq_nonneg (u ^ 2 - 1)]
        linarith
      have := mul_le_mul_of_nonneg_left hEp hp0
      linarith [phi_poly_le hδ hδ1 u, mul_nonneg hB0 hp0]
  have hint_rhs : Integrable (fun u => B * phi δ u + 300 * δ⁻¹ * exp (-(π / (2 * δ ^ 2)) * u ^ 2)) :=
    ((integrable_phi hδ).const_mul B).add
      (by simpa [mul_assoc] using (integrable_gauss_scaled hδ two_pos).const_mul (300 * δ⁻¹))
  have hint_val : ∫ u, (B * phi δ u + 300 * δ⁻¹ * exp (-(π / (2 * δ ^ 2)) * u ^ 2)) =
      B + 300 * √2 := by
    rw [integral_add ((integrable_phi hδ).const_mul B)
      (by simpa [mul_assoc] using (integrable_gauss_scaled hδ two_pos).const_mul (300 * δ⁻¹)),
      integral_const_mul, integral_phi hδ, integral_const_mul, integral_gauss_scaled hδ two_pos]
    field_simp
  calc |∫ u, phi δ u * E (R + u)| ≤ ∫ u, |phi δ u * E (R + u)| := by
        simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm (fun u => phi δ u * E (R + u))
    _ ≤ ∫ u, (B * phi δ u + 300 * δ⁻¹ * exp (-(π / (2 * δ ^ 2)) * u ^ 2)) := by
        refine integral_mono_of_nonneg (Eventually.of_forall fun u => abs_nonneg _) hint_rhs
          (Eventually.of_forall fun u => ?_)
        simp only
        rw [abs_mul, abs_of_nonneg (phi_nonneg hδ u)]
        exact hpt u
    _ = B + 300 * √2 := hint_val
    _ ≤ B + 425 := by
        have : √2 < 1.415 := by
          rw [Real.sqrt_lt' (by norm_num)]; norm_num
        linarith

/-- **Dirichlet's simultaneous approximation** (pigeonhole): for `Q ≥ 1` and any reals `α 0, …, α (M-1)` there is
`1 ≤ q ≤ Q^M` with every `q α i` within `1/Q` of an integer. -/
theorem dirichlet_simul (M Q : ℕ) (hQ : 0 < Q) (α : ℕ → ℝ) :
    ∃ q : ℕ, 1 ≤ q ∧ q ≤ Q ^ M ∧ ∀ i < M, ∃ m : ℤ, |(q : ℝ) * α i - m| ≤ 1 / Q := by
  have hQr : (0:ℝ) < Q := by exact_mod_cast hQ
  have hlt : ∀ (q : ℕ) (i : ℕ), ⌊(Q:ℝ) * Int.fract ((q:ℝ) * α i)⌋₊ < Q := by
    intro q i
    apply (Nat.floor_lt (by have := Int.fract_nonneg ((q:ℝ) * α i); positivity)).mpr
    have := Int.fract_lt_one ((q:ℝ) * α i)
    nlinarith
  let f : ℕ → (Fin M → Fin Q) := fun q i => ⟨⌊(Q:ℝ) * Int.fract ((q:ℝ) * α i)⌋₊, hlt q i⟩
  have hc : (Finset.univ : Finset (Fin M → Fin Q)).card < (Finset.range (Q ^ M + 1)).card := by
    simp
  obtain ⟨x, hx, y, hy, hxy, hfxy⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to hc (f := f) (fun _ _ => Finset.mem_univ _)
  simp only [Finset.mem_range] at hx hy
  -- key: equal boxes give close fractional parts
  have key : ∀ a b : ℕ, f a = f b → ∀ i < M,
      |Int.fract ((a:ℝ) * α i) - Int.fract ((b:ℝ) * α i)| < 1 / Q := by
    intro a b hab i hi
    have h := congrArg (fun g => (g ⟨i, hi⟩ : ℕ)) hab
    simp only [f] at h
    set A := (Q:ℝ) * Int.fract ((a:ℝ) * α i)
    set B := (Q:ℝ) * Int.fract ((b:ℝ) * α i)
    have hA0 : 0 ≤ A := mul_nonneg hQr.le (Int.fract_nonneg _)
    have hB0 : 0 ≤ B := mul_nonneg hQr.le (Int.fract_nonneg _)
    have h1 := Nat.floor_le hA0
    have h2 := Nat.lt_floor_add_one A
    have h3 := Nat.floor_le hB0
    have h4 := Nat.lt_floor_add_one B
    rw [h] at h1 h2
    have hAB : |A - B| < 1 := by rw [abs_lt]; constructor <;> linarith
    rw [lt_div_iff₀ hQr]
    have : |A - B| = |Int.fract ((a:ℝ) * α i) - Int.fract ((b:ℝ) * α i)| * Q := by
      simp only [A, B]; rw [← mul_sub, abs_mul, abs_of_pos hQr, mul_comm]
    linarith
  have main : ∀ a b : ℕ, a < b → b ≤ Q ^ M → f a = f b →
      ∃ q : ℕ, 1 ≤ q ∧ q ≤ Q ^ M ∧ ∀ i < M, ∃ m : ℤ, |(q : ℝ) * α i - m| ≤ 1 / Q := by
    intro a b hab hb hf
    refine ⟨b - a, by omega, by omega, fun i hi => ?_⟩
    refine ⟨⌊(b:ℝ) * α i⌋ - ⌊(a:ℝ) * α i⌋, ?_⟩
    have hk := key b a hf.symm i hi
    have hcast : ((b - a : ℕ) : ℝ) = (b:ℝ) - a := by rw [Nat.cast_sub hab.le]
    rw [hcast]
    have e1 := Int.floor_add_fract ((b:ℝ) * α i)
    have e2 := Int.floor_add_fract ((a:ℝ) * α i)
    have : ((b:ℝ) - a) * α i - ((⌊(b:ℝ) * α i⌋ - ⌊(a:ℝ) * α i⌋ : ℤ) : ℝ) =
        Int.fract ((b:ℝ) * α i) - Int.fract ((a:ℝ) * α i) := by
      push_cast; linarith
    rw [this]; exact hk.le
  rcases lt_or_gt_of_ne hxy with h | h
  · exact main x y h (by omega) hfxy
  · exact main y x h (by omega) hfxy.symm

/-- **The analytic input** (rungs C2-C5): the Gaussian average of FC's `E` in the radius is the smoothed Voronoi
series up to `O(√R)`. -/
def SmoothedVoronoiC : Prop :=
  ∃ C R₀ : ℝ, ∀ R ≥ R₀, ∀ δ : ℝ, (Real.log R)⁻¹ ≤ δ → δ ≤ 1 →
    |(∫ u, phi δ u * E (R + u)) - √R / π * ∑' k : ℤ × ℤ, w δ R k| ≤ C * √R

theorem rpow_quarter_eq (x : ℝ) (hx : 0 ≤ x) : x ^ (1/4 : ℝ) = √√x := by
  rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hx]; norm_num

set_option maxHeartbeats 1000000 in
/-- **Rung C1.** The smoothed Voronoi expansion implies Hardy's Ω-theorem in formal-conjectures' wording. -/
theorem error_not_isLittleO_of_smoothedVoronoi (hV : SmoothedVoronoiC) :
    ¬E =o[atTop] (fun r => √r * √√r.log) := by
  intro hE
  have hE' : E =o[atTop] fcf := hE
  obtain ⟨C, R₀, hCV⟩ := hV
  set ε : ℝ := 1 / 4000 with hε
  obtain ⟨R₁, hR₁, hup⟩ := smooth_upper hE' (ε := ε) (by norm_num)
  set K : ℝ := 1200 * (|C| + 425) with hK
  have hK0 : 0 < K := by positivity
  -- choose M
  set M : ℕ := ⌈max (max 8 (4 * K ^ 4)) (Real.log (max (max R₀ R₁) 1))⌉₊ + 1 with hMdef
  have hMc := Nat.le_ceil (max (max 8 (4 * K ^ 4)) (Real.log (max (max R₀ R₁) 1)))
  have hMr : max (max 8 (4 * K ^ 4)) (Real.log (max (max R₀ R₁) 1)) + 1 ≤ (M : ℝ) := by
    rw [hMdef]; push_cast; linarith
  have m1 := le_max_left (8:ℝ) (4 * K ^ 4)
  have m2 := le_max_right (8:ℝ) (4 * K ^ 4)
  have m3 := le_max_left (max 8 (4 * K ^ 4)) (Real.log (max (max R₀ R₁) 1))
  have m4 := le_max_right (max 8 (4 * K ^ 4)) (Real.log (max (max R₀ R₁) 1))
  have hM8r : (8:ℝ) + 1 ≤ M := by linarith
  have hM8 : 8 ≤ M := by
    have : (8:ℝ) ≤ M := by linarith
    exact_mod_cast this
  have hMK : 4 * K ^ 4 < (M : ℝ) := by linarith
  have hMlog : Real.log (max (max R₀ R₁) 1) ≤ (M : ℝ) := by linarith
  have hM0 : (0:ℝ) < M := by linarith
  -- δ and R₂
  set δ : ℝ := 2 / √(M : ℝ) with hδ
  have hsM : 0 < √(M : ℝ) := Real.sqrt_pos.mpr hM0
  have hδ0 : 0 < δ := by positivity
  have hδM : δ ^ 2 * M = 4 := by
    rw [hδ, div_pow, Real.sq_sqrt hM0.le]; field_simp; norm_num
  have hδ1 : δ ≤ 1 := by
    rw [hδ, div_le_one hsM, Real.le_sqrt (by norm_num) hM0.le]; linarith
  set R₂ : ℝ := exp M with hR₂
  have hR₂big : max (max R₀ R₁) 1 ≤ R₂ := by
    rw [hR₂, ← Real.log_le_iff_le_exp (by positivity)]; exact hMlog
  -- Dirichlet
  obtain ⟨q, hq1, hqQ, hq⟩ := dirichlet_simul M 64 (by norm_num) (fun i => R₂ * √((i : ℝ) + 1))
  have hq' : ∀ i < M, ∃ m : ℤ, |(q : ℝ) * (R₂ * √((i : ℝ) + 1)) - m| ≤ 1 / 64 := by
    intro i hi; obtain ⟨m, hm⟩ := hq i hi; exact ⟨m, by simpa using hm⟩
  set R : ℝ := (q : ℝ) * R₂ with hR
  have hq1r : (1:ℝ) ≤ q := by exact_mod_cast hq1
  have hR₂1 : 1 ≤ R₂ := le_trans (le_max_right _ _) hR₂big
  have hRR₂ : R₂ ≤ R := by rw [hR]; nlinarith
  have hR1 : 1 ≤ R := le_trans hR₂1 hRR₂
  have hRR₀ : R₀ ≤ R := by linarith [le_max_left R₀ R₁, le_max_left (max R₀ R₁) 1]
  have hRR₁ : R₁ ≤ R := by linarith [le_max_right R₀ R₁, le_max_left (max R₀ R₁) 1]
  have hlogR : (M : ℝ) ≤ Real.log R := by
    have : Real.log R₂ = M := by rw [hR₂, Real.log_exp]
    rw [← this]; exact Real.log_le_log (by linarith) hRR₂
  have hδlog : (Real.log R)⁻¹ ≤ δ := by
    have hl0 : 0 < Real.log R := by linarith
    rw [inv_le_comm₀ hl0 hδ0, hδ, inv_div]
    have : √(M:ℝ) / 2 ≤ M := by
      have := Real.sqrt_le_sqrt (show (M:ℝ) ≤ M ^ 2 by nlinarith)
      rw [Real.sqrt_sq hM0.le] at this; linarith
    linarith
  -- the three estimates
  have hV := hCV R hRR₀ δ hδlog hδ1
  have hU := hup R hRR₁ δ hδ0 hδ1
  have hS := main_sum_le hM8 hδM hq'
  -- log (2R) ≤ 6M
  have hlog2R : Real.log (2 * R) ≤ 6 * M := by
    have hq64 : Real.log q ≤ M * Real.log 64 := by
      rw [← Real.log_pow]
      exact Real.log_le_log (by linarith) (by exact_mod_cast hqQ)
    have hl64 : Real.log 64 < 4.2 := by
      rw [Real.log_lt_iff_lt_exp (by norm_num)]
      have := Real.exp_one_gt_d9
      have h5 : exp (4.2:ℝ) = exp 4 * exp 0.2 := by rw [← Real.exp_add]; norm_num
      have h6 : exp (4:ℝ) = exp 1 ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
      have h7 : (2.7182818283:ℝ) ^ 4 ≤ exp 1 ^ 4 := pow_le_pow_left₀ (by norm_num) this.le 4
      have h8 : (0.2:ℝ) + 1 ≤ exp 0.2 := Real.add_one_le_exp _
      norm_num at h7
      rw [h5]; nlinarith [Real.exp_pos (4:ℝ)]
    have hl2 : Real.log 2 < 1 := by
      rw [Real.log_lt_iff_lt_exp (by norm_num)]
      have := Real.exp_one_gt_d9; linarith
    have hsplit : Real.log (2 * R) = Real.log 2 + Real.log q + M := by
      rw [Real.log_mul (by norm_num) (by linarith), hR, Real.log_mul (by linarith) (by positivity),
        hR₂, Real.log_exp]; ring
    rw [hsplit]
    have := mul_le_mul_of_nonneg_left hl64.le hM0.le
    nlinarith
  set X : ℝ := ((M : ℝ) / 4) ^ (1/4 : ℝ) with hX
  have hX0 : 0 ≤ X := by positivity
  have hXK : K < X := by
    rw [hX, rpow_quarter_eq _ (by positivity)]
    have h1 : K ^ 4 < (M : ℝ) / 4 := by linarith
    have h2 : K ^ 2 < √((M : ℝ) / 4) := by
      rw [Real.lt_sqrt (by positivity), ← pow_mul]; exact h1
    rw [Real.lt_sqrt hK0.le]; exact h2
  -- fcf (2R) ≤ (3/2)·3·√R·X
  have hfcf : fcf (2 * R) ≤ (3/2 * √R) * (3 * X) := by
    unfold fcf
    have h1 : √(2 * R) ≤ 3/2 * √R := by
      rw [Real.sqrt_mul (by norm_num)]
      have : √(2:ℝ) ≤ 3/2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
      exact mul_le_mul_of_nonneg_right this (Real.sqrt_nonneg _)
    have h2 : √√(Real.log (2 * R)) ≤ 3 * X := by
      have hl0 : 0 ≤ Real.log (2 * R) := Real.log_nonneg (by linarith)
      have : √√(Real.log (2 * R)) ≤ √√(24 * ((M:ℝ) / 4)) :=
        Real.sqrt_le_sqrt (Real.sqrt_le_sqrt (by linarith))
      refine this.trans ?_
      rw [hX, rpow_quarter_eq _ (by positivity), Real.sqrt_mul (by norm_num), Real.sqrt_mul (by positivity)]
      have h24 : √√(24:ℝ) ≤ 3 := by
        rw [Real.sqrt_le_left (by norm_num), Real.sqrt_le_left (by norm_num)]; norm_num
      exact mul_le_mul_of_nonneg_right h24 (Real.sqrt_nonneg _)
    exact mul_le_mul h1 h2 (Real.sqrt_nonneg _) (by positivity)
  -- combine
  have hsR : 1 ≤ √R := by rw [Real.one_le_sqrt]; exact hR1
  set I := ∫ u, phi δ u * E (R + u)
  set S := ∑' k : ℤ × ℤ, w δ R k
  have hpi := Real.pi_pos
  have hpi4 := Real.pi_lt_four
  have hA : √R / π * (X / 120) ≤ -(√R / π * S) := by
    have : -(1 / 120) * X ≥ S := hS
    have h' : √R / π * S ≤ √R / π * (-(1/120) * X) :=
      mul_le_mul_of_nonneg_left this (by positivity)
    linarith
  have hB : -(√R / π * S) ≤ C * √R + |I| := by
    have h1 := (abs_le.mp hV).2
    have h2 := neg_le_abs I
    linarith
  have hC : |I| ≤ ε * ((3/2 * √R) * (3 * X)) + 425 :=
    hU.trans (add_le_add_left (mul_le_mul_of_nonneg_left hfcf (by norm_num)) 425)
  -- √R·X/(120π) ≤ |C|√R + (9/8000)√R X + 425 √R
  have e1 : ε * ((3/2 * √R) * (3 * X)) = √R * X * (9 / 8000) := by rw [hε]; ring
  have e2 : √R / π * (X / 120) = √R * X / (120 * π) := by rw [div_mul_div_comm, mul_comm π 120]
  have h2 : C * √R ≤ |C| * √R := mul_le_mul_of_nonneg_right (le_abs_self C) (Real.sqrt_nonneg _)
  have h3 : (425:ℝ) ≤ 425 * √R := by linarith
  have hfin : √R * X / (120 * π) ≤ √R * (|C| + 425) + √R * X * (9 / 8000) := by
    have e3 : √R * (|C| + 425) = |C| * √R + 425 * √R := by ring
    rw [e3, ← e2]; linarith
  have hsR0 : 0 < √R := by linarith
  have hfin' : X / (120 * π) ≤ (|C| + 425) + X * (9 / 8000) := by
    have : √R * (X / (120 * π)) ≤ √R * ((|C| + 425) + X * (9 / 8000)) := by
      have e4 : √R * (X / (120 * π)) = √R * X / (120 * π) := by ring
      have e5 : √R * ((|C| + 425) + X * (9 / 8000)) = √R * (|C| + 425) + √R * X * (9 / 8000) := by ring
      rw [e4, e5]; exact hfin
    exact le_of_mul_le_mul_left this hsR0
  have hpiX : X / 480 ≤ X / (120 * π) := by
    apply div_le_div_of_nonneg_left hX0 (by positivity); linarith
  have hX1100 : X / 1100 ≤ |C| + 425 := by linarith
  linarith

end HardyC1
