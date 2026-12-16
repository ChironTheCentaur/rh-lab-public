/-
**Exact Nyman exponent (rung 2): a lower bound for every coefficient vector.** Let `1/2 ≤ b < 1`, suppose ζ has
no zero with `Re s > b`, and let `ρ = β + iγ` be a zero with `0 < β < 1`. For every `b < σ < 1` and `ε > 0`
there is `κ > 0` such that for every `M ≥ 1` and EVERY `c : Fin M → ℂ` with `∑ c_k/(k+1) = 0`,

    κ M^{−(2(σ − β) + ε)} ≤ ∫₀¹ |1 − ∑_{k<M} c_k {1/((k+1)x)}|² x^{2σ−1} dx          (`nymanWeighted_lower`).

With `NymanExponent.nymanWeighted_rate_sharp` (upper bound `C M^{−(2(σ − b) − η)}` for SOME coefficients) this
pins the exponent of the minimum at `2(σ − b)` when `b` is the supremum of the real parts of the zeros
(`nymanWeighted_exponent_exact`), at `2σ − 1` under RH (`nymanWeighted_exponent_of_RH`), and gives
`riemannHypothesis_iff_nyman_rate`: RH iff the rate `M^{−(2σ−1)+η}` holds on EVERY line `1/2 < σ < 1`.

Proof of the lower bound (plan: `NYMAN_LOWER_PLAN.md`). Write `A(s) = ∑ c_k (k+1)^{−s}`, `G = 1 + ζA`,
`d² =` the integral, `σ₁ = σ + δ < 1`.
* Mellin + Cauchy–Schwarz (`norm_G_le`): on `Re s = σ₁`, `|G(s)| ≤ |s| · d · (∫₀¹ x^{2δ−1})^{1/2}`
  (`Nyman.Converse.mellin_nyman` and an AM–GM form of Cauchy–Schwarz, `le_sqrt_mul_sqrt_of_amgm`).
* `A = (G − 1)/ζ` and `NymanB.G_bound_ext` (`|1/ζ| ≪ 1 + |t|` on `Re s = σ₁`) give `|A| ≤ C₀ (1 + |t|)²` there
  once `d ≤ 1` (for `d > 1` the bound is trivial).
* Phragmén–Lindelöf (`pl_left`, Mathlib's `right_half_plane_of_bounded_on_real` reflected) for
  `W(s) = M^s A(s)/(σ₁ + 2 − s)²`, bounded on `Re s ≤ σ₁` because `M/(k+1) ≥ 1`:
  `|A(σ' + it)| ≤ 2C₀ M^{σ₁−σ'} |σ₁ + 2 − σ' − it|²` for every `σ' ≤ σ₁`.
* `|ζ(s)| ≤ K e^{3|t|}` on every strip `L ≤ Re s ≤ u < 1` (`zeta_strip_bound`: compactness for `|t| ≤ 1`,
  `Zeta23.RvM.riemannZeta_linear_growth` for `Re s ≥ 1/4`, the functional equation `riemannZeta_one_sub` with
  `|Γ(w)| ≤ Γ(Re w)` and `|cos z| ≤ e^{|Im z|}` for `Re s ≤ 1/4`).
* Hadamard three lines (Mathlib `norm_le_interp_of_mem_verticalClosedStrip'`) for
  `H(s) = G(s) e^{(s − iγ)²}` on `σ' ≤ Re s ≤ σ₁` at `s = ρ`, where `H(ρ) = e^{β²} ≥ 1`:
  `1 ≤ (C₁ M^{σ₁−σ'})^{1−λ} (C₂ d)^{λ}`, `λ = (β − σ')/(σ₁ − σ')`, so `d ≥ κ₁ M^{−(σ₁−σ')(σ₁−β)/(β−σ')}`.
* `δ = min(ε/8, (1 − σ)/2)` and `σ' = β − 4/ε − 1` make the exponent at most `σ − β + ε/2`.

No hypothesis beyond those in the statements is used: no named Prop hypothesis was needed.
-/
import LeanClassics.NymanExponent
import LeanClassics.Lindelof
import LeanClassics.Hardy
import Zeta23.RvM.ZetaGrowth

open Complex Real Set Filter Topology MeasureTheory

noncomputable section

namespace LeanClassics.NymanLower

open LeanClassics.SBMGen (ZeroFreeRight)
open Complex.HadamardThreeLines (verticalStrip verticalClosedStrip)

/-! ### 1. Elementary bounds -/

/-- `e^{a|t|} e^{−(t−γ)²} ≤ e^{a|γ| + a²/4}`. -/
lemma exp_gauss_le {a : ℝ} (ha : 0 ≤ a) (γ t : ℝ) :
    Real.exp (a * |t|) * Real.exp (-(t - γ) ^ 2) ≤ Real.exp (a * |γ| + a ^ 2 / 4) := by
  rw [← Real.exp_add]
  apply Real.exp_le_exp.2
  have h1 : |t| ≤ |t - γ| + |γ| := by
    calc |t| = |(t - γ) + γ| := by ring_nf
      _ ≤ _ := abs_add_le _ _
  have h2 : (t - γ) ^ 2 = |t - γ| ^ 2 := (sq_abs _).symm
  nlinarith [sq_nonneg (|t - γ| - a / 2), mul_le_mul_of_nonneg_left h1 ha]

lemma norm_exp_gauss (s : ℂ) (γ : ℝ) :
    ‖Complex.exp ((s - γ * I) ^ 2)‖ = Real.exp (s.re ^ 2 - (s.im - γ) ^ 2) := by
  rw [Complex.norm_exp]
  congr 1
  simp only [sq, Complex.mul_re, Complex.sub_re, Complex.sub_im, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im]
  ring

lemma one_add_abs_le_exp (t : ℝ) : 1 + |t| ≤ Real.exp |t| := by
  linarith [Real.add_one_le_exp |t|]

/-- Cauchy–Schwarz from its AM–GM form: if `X ≤ τP/2 + Q/(2τ)` for every `τ > 0` then `X ≤ √P √Q`. -/
lemma le_sqrt_mul_sqrt_of_amgm {X P Q : ℝ} (hP : 0 ≤ P) (hQ : 0 ≤ Q)
    (h : ∀ τ : ℝ, 0 < τ → X ≤ τ * P / 2 + Q / τ / 2) : X ≤ √P * √Q := by
  by_contra hX
  push_neg at hX
  have hS : 0 ≤ √P * √Q := by positivity
  have hX0 : 0 < X := lt_of_le_of_lt hS hX
  rcases hP.eq_or_lt with hP0 | hPpos
  · have h1 := h (Q / X + 1) (by positivity)
    rw [← hP0, mul_zero, zero_div, zero_add] at h1
    have e : X * ((Q / X + 1) * 2) = 2 * Q + 2 * X := by field_simp
    have h2 : Q / (Q / X + 1) / 2 < X := by
      rw [div_div, div_lt_iff₀ (by positivity), e]
      linarith
    linarith
  rcases hQ.eq_or_lt with hQ0 | hQpos
  · have h1 := h (X / (P + 1)) (by positivity)
    rw [← hQ0, zero_div, zero_div, add_zero] at h1
    have h2 : X / (P + 1) * P / 2 < X := by
      rw [div_mul_eq_mul_div, div_div, div_lt_iff₀ (by positivity)]
      nlinarith
    linarith
  · have hp := Real.sqrt_pos.2 hPpos
    have hq := Real.sqrt_pos.2 hQpos
    have h1 := h (√Q / √P) (by positivity)
    have e : √Q / √P * P / 2 + Q / (√Q / √P) / 2 = √P * √Q := by
      have eP : P = √P ^ 2 := (Real.sq_sqrt hP).symm
      have eQ : Q = √Q ^ 2 := (Real.sq_sqrt hQ).symm
      rw [eP, eQ, Real.sqrt_sq hp.le, Real.sqrt_sq hq.le]
      field_simp
      ring
    linarith

/-! ### 2. Growth of ζ in vertical strips -/

/-- `|ζ(s)| ≤ K e^{3|Im s|}` on every strip `L ≤ Re s ≤ u < 1`. -/
lemma zeta_strip_bound (L : ℝ) {u : ℝ} (hu : u < 1) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ s : ℂ, L ≤ s.re → s.re ≤ u →
      ‖riemannZeta s‖ ≤ K * Real.exp (3 * |s.im|) := by
  -- the compact part `|Im s| ≤ 1`
  set R : ℝ := |L| + |u| + 2 with hR
  have hcpt : IsCompact (Metric.closedBall (0 : ℂ) R ∩ {s : ℂ | s.re ≤ u}) :=
    (isCompact_closedBall 0 R).inter_right (isClosed_le continuous_re continuous_const)
  obtain ⟨C₁, hC₁⟩ := hcpt.exists_bound_of_continuousOn (f := riemannZeta) fun s hs => by
    have h2 : s.re ≤ u := hs.2
    have hs1 : s ≠ 1 := fun h => by rw [h, Complex.one_re] at h2; linarith
    exact (differentiableAt_riemannZeta hs1).continuousAt.continuousWithinAt
  -- Γ on `[3/4, X]`
  set X : ℝ := max (1 - L) 1 with hX
  have hΓc : ContinuousOn Real.Gamma (Icc (3 / 4 : ℝ) X) := fun x hx => by
    refine (Real.differentiableAt_Gamma fun m h => ?_).continuousAt.continuousWithinAt
    have h0 : (0 : ℝ) < x := by linarith [hx.1]
    rw [h] at h0
    linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
  obtain ⟨KΓ, hKΓ⟩ := isCompact_Icc.exists_bound_of_continuousOn hΓc
  have hKΓ0 : 0 ≤ KΓ :=
    (norm_nonneg _).trans (hKΓ (3 / 4) ⟨le_rfl, by rw [hX]; exact le_max_of_le_right (by norm_num)⟩)
  have hK0 : 0 ≤ max (max C₁ 0) (max (13 / 2) (8 * KΓ)) := le_max_of_le_left (le_max_right _ _)
  refine ⟨max (max C₁ 0) (max (13 / 2) (8 * KΓ)), hK0, fun s hL hu' => ?_⟩
  set t := s.im with ht
  have hE : 1 ≤ Real.exp (3 * |t|) := Real.one_le_exp (by positivity)
  have hlin : ∀ y : ℝ, 0 ≤ y → y ≤ Real.exp y := fun y _ => by linarith [Real.add_one_le_exp y]
  rcases le_or_gt |t| 1 with ht1 | ht1
  · have hmem : s ∈ Metric.closedBall (0 : ℂ) R ∩ {s : ℂ | s.re ≤ u} := by
      refine ⟨?_, hu'⟩
      rw [Metric.mem_closedBall, dist_zero_right]
      refine (Complex.norm_le_abs_re_add_abs_im s).trans ?_
      have : |s.re| ≤ |L| + |u| := abs_le.2 ⟨by linarith [neg_abs_le L, abs_nonneg u],
        by linarith [le_abs_self u, abs_nonneg L]⟩
      rw [hR]; linarith
    calc ‖riemannZeta s‖ ≤ C₁ := hC₁ s hmem
      _ ≤ max (max C₁ 0) (max (13 / 2) (8 * KΓ)) := le_max_of_le_left (le_max_left _ _)
      _ ≤ _ := le_mul_of_one_le_right hK0 hE
  rcases le_or_gt (1 / 4) s.re with hq | hq
  · have h := Zeta23.RvM.riemannZeta_linear_growth (δ := 1 / 4) (by norm_num) hq ht1.le
    have h3 := hlin (3 * |t|) (by positivity)
    calc ‖riemannZeta s‖ ≤ (5 / 2 + (1 / 4)⁻¹) * |t| := h
      _ ≤ 13 / 2 * Real.exp (3 * |t|) := by norm_num; linarith [abs_nonneg t]
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_of_le_right (le_max_left _ _)) (by positivity)
  · -- the functional equation at `w = 1 − s`, `Re w > 3/4`
    have hwre : (1 - s).re = 1 - s.re := by simp
    have hwim : (1 - s).im = -t := by simp [ht]
    have hw0 : ∀ n : ℕ, 1 - s ≠ -n := fun n h => by
      have := congrArg Complex.re h
      rw [hwre] at this
      simp at this
      linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    have hw1 : 1 - s ≠ 1 := fun h => by
      have := congrArg Complex.im h
      rw [hwim] at this
      simp at this
      rw [this] at ht1; norm_num at ht1
    have hfe := riemannZeta_one_sub hw0 hw1
    rw [sub_sub_cancel] at hfe
    have h2pi : ‖(2 * (π : ℂ)) ^ (-(1 - s))‖ ≤ 1 := by
      rw [show (2 * (π : ℂ)) = ((2 * π : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_cpow_eq_rpow_re_of_pos (by positivity)]
      refine Real.rpow_le_one_of_one_le_of_nonpos (by nlinarith [Real.pi_gt_three]) ?_
      rw [Complex.neg_re, hwre]; linarith
    have hΓ : ‖Complex.Gamma (1 - s)‖ ≤ KΓ := by
      refine (Lindelof.norm_Gamma_le_Gamma_re (by rw [hwre]; linarith)).trans ?_
      refine (le_abs_self _).trans ?_
      rw [← Real.norm_eq_abs]
      exact hKΓ _ ⟨by rw [hwre]; linarith, by rw [hwre, hX]; exact le_max_of_le_left (by linarith)⟩
    have hcos : ‖Complex.cos (π * (1 - s) / 2)‖ ≤ Real.exp (2 * |t|) := by
      refine (Lindelof.norm_cos_le_exp _).trans (Real.exp_le_exp.2 ?_)
      have : ((π : ℂ) * (1 - s) / 2).im = π * (-t) / 2 := by simp [ht]
      rw [this, abs_div, abs_mul, abs_neg, abs_of_pos Real.pi_pos, abs_two]
      nlinarith [Real.pi_le_four, abs_nonneg t]
    have hζw : ‖riemannZeta (1 - s)‖ ≤ 4 * Real.exp |t| := by
      have h := Zeta23.RvM.riemannZeta_linear_growth (δ := 3 / 4) (by norm_num)
        (s := 1 - s) (by rw [hwre]; linarith) (by rw [hwim, abs_neg]; exact ht1.le)
      rw [hwim, abs_neg] at h
      have := hlin |t| (abs_nonneg t)
      calc _ ≤ (5 / 2 + (3 / 4)⁻¹) * |t| := h
        _ ≤ 4 * Real.exp |t| := by norm_num; linarith [abs_nonneg t]
    rw [hfe, norm_mul, norm_mul, norm_mul, norm_mul]
    have hn2 : ‖(2 : ℂ)‖ = 2 := by simp
    rw [hn2]
    have e1 : 2 * ‖(2 * (π : ℂ)) ^ (-(1 - s))‖ ≤ 2 * 1 := by linarith
    have e2 := mul_le_mul e1 hΓ (norm_nonneg _) (by norm_num)
    have e3 := mul_le_mul e2 hcos (norm_nonneg _) (by positivity)
    have e4 := mul_le_mul e3 hζw (norm_nonneg _) (by positivity)
    calc _ ≤ 2 * 1 * KΓ * Real.exp (2 * |t|) * (4 * Real.exp |t|) := e4
      _ = 8 * KΓ * Real.exp (3 * |t|) := by
          rw [show 3 * |t| = 2 * |t| + |t| by ring, Real.exp_add]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_of_le_right (le_max_right _ _)) (by positivity)

/-! ### 3. Phragmén–Lindelöf on a left half-plane -/

/-- A function differentiable and bounded on `Re z ≤ u`, bounded by `C` on `Re z = u`, is bounded by `C` on
`Re z ≤ u` (Mathlib's `PhragmenLindelof.right_half_plane_of_bounded_on_real` after `z ↦ u − z`). -/
lemma pl_left {W : ℂ → ℂ} {u K C : ℝ} (hd : ∀ z : ℂ, z.re ≤ u → DifferentiableAt ℂ W z)
    (hK : ∀ z : ℂ, z.re ≤ u → ‖W z‖ ≤ K) (hC : ∀ t : ℝ, ‖W (u + t * I)‖ ≤ C) :
    ∀ z : ℂ, z.re ≤ u → ‖W z‖ ≤ C := by
  set f : ℂ → ℂ := fun z => W (u - z) with hf
  have hfre : ∀ z : ℂ, 0 ≤ z.re → ((u : ℂ) - z).re ≤ u := fun z hz => by simp; linarith
  have hdf : DifferentiableOn ℂ f {z : ℂ | 0 ≤ z.re} := fun z hz =>
    ((hd _ (hfre z hz)).comp z ((differentiableAt_const _).sub differentiableAt_id)).differentiableWithinAt
  have hdc : DiffContOnCl ℂ f {z : ℂ | 0 < z.re} :=
    DifferentiableOn.diffContOnCl (hdf.mono (closure_minimal (fun z (hz : 0 < z.re) => show 0 ≤ z.re from le_of_lt hz)
      (isClosed_le continuous_const continuous_re)))
  have hexp : ∃ c < (2 : ℝ), ∃ B,
      f =O[Bornology.cobounded ℂ ⊓ 𝓟 {z | 0 < z.re}] fun z => Real.exp (B * ‖z‖ ^ c) := by
    refine ⟨0, by norm_num, 0, Asymptotics.IsBigO.of_bound K ?_⟩
    refine Filter.mem_inf_of_right (Filter.mem_principal.2 fun z hz => ?_)
    simp only [Set.mem_setOf_eq, zero_mul, Real.exp_zero, norm_one, mul_one]
    exact hK _ (hfre z (le_of_lt hz))
  have hre : IsBoundedUnder (· ≤ ·) atTop fun x : ℝ => ‖f x‖ := by
    refine ⟨K, ?_⟩
    rw [Filter.eventually_map]
    filter_upwards [eventually_ge_atTop 0] with x hx
    exact hK _ (hfre _ (by simpa using hx))
  have him : ∀ x : ℝ, ‖f (x * I)‖ ≤ C := fun x => by
    have := hC (-x)
    convert this using 3
    push_cast
    ring
  intro z hz
  have := PhragmenLindelof.right_half_plane_of_bounded_on_real hdc hexp hre him
    (z := (u : ℂ) - z) (by simp; linarith)
  simpa [hf] using this

/-! ### 4. The Dirichlet polynomial of a Nyman function -/

/-- `A(s) = ∑_{k<M} c_k (1/(k+1))^s`. -/
def A {M : ℕ} (c : Fin M → ℂ) (s : ℂ) : ℂ :=
  ∑ k : Fin M, c k * (((1 / ((k : ℝ) + 1) : ℝ) : ℂ) ^ s)

lemma theta_pos {M : ℕ} (k : Fin M) : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity

lemma theta_le_one {M : ℕ} (k : Fin M) : 1 / ((k : ℝ) + 1) ≤ 1 := by
  rw [div_le_one (by positivity)]
  linarith [(Nat.cast_nonneg (k : ℕ) : (0 : ℝ) ≤ k)]

lemma A_differentiable {M : ℕ} (c : Fin M → ℂ) : Differentiable ℂ (A c) := by
  intro z
  unfold A
  refine DifferentiableAt.fun_sum (u := Finset.univ) fun k _ => ?_
  have h0 : (((1 / ((k : ℝ) + 1) : ℝ) : ℂ)) ≠ 0 := by exact_mod_cast (theta_pos k).ne'
  exact (differentiableAt_const _).mul (differentiableAt_id.const_cpow (Or.inl h0))

/-- On `Re s ≥ L`: `|A(s)| ≤ ∑ |c_k| (1/(k+1))^L`. -/
lemma norm_A_le {M : ℕ} (c : Fin M → ℂ) {L : ℝ} {s : ℂ} (hs : L ≤ s.re) :
    ‖A c s‖ ≤ ∑ k : Fin M, ‖c k‖ * (1 / ((k : ℝ) + 1)) ^ L := by
  unfold A
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos (theta_pos k)]
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_ge (theta_pos k) (theta_le_one k) hs) (norm_nonneg _)

/-- On `Re s ≤ u`: `|M^s A(s)| ≤ ∑ |c_k| (M/(k+1))^u`, since `M/(k+1) ≥ 1`. -/
lemma norm_MA_le {M : ℕ} (hM : 1 ≤ M) (c : Fin M → ℂ) {u : ℝ} {s : ℂ} (hs : s.re ≤ u) :
    ‖(M : ℂ) ^ s * A c s‖ ≤ ∑ k : Fin M, ‖c k‖ * ((M : ℝ) * (1 / ((k : ℝ) + 1))) ^ u := by
  have hM0 : (0 : ℝ) < M := by exact_mod_cast (show 0 < M by omega)
  rw [norm_mul, Complex.norm_natCast_cpow_of_pos (by omega)]
  calc (M : ℝ) ^ s.re * ‖A c s‖
      ≤ (M : ℝ) ^ s.re * ∑ k : Fin M, ‖c k‖ * (1 / ((k : ℝ) + 1)) ^ s.re :=
        mul_le_mul_of_nonneg_left (norm_A_le c le_rfl) (by positivity)
    _ = ∑ k : Fin M, ‖c k‖ * ((M : ℝ) * (1 / ((k : ℝ) + 1))) ^ s.re := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Real.mul_rpow hM0.le (theta_pos k).le]
        ring
    _ ≤ _ := Finset.sum_le_sum fun k _ => by
        refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le ?_ hs) (norm_nonneg _)
        have hk : ((k : ℕ) : ℝ) + 1 ≤ M := by exact_mod_cast Nat.succ_le_of_lt k.isLt
        rw [mul_one_div, le_div_iff₀ (by positivity), one_mul]
        exact hk

/-! ### 5. The point bound on `Re s = σ + δ` (Mellin + Cauchy–Schwarz) -/

/-- On `Re s = σ + δ < 1`: `|1 + ζ(s)A(s)| ≤ |s| · (∫₀¹ |g|² x^{2σ−1})^{1/2} (∫₀¹ x^{2δ−1})^{1/2}`. -/
lemma norm_G_le {M : ℕ} (c : Fin M → ℂ)
    (hsum : ∑ k : Fin M, c k * ((1 / ((k : ℝ) + 1) : ℝ) : ℂ) = 0) {σ δ : ℝ} (hσ : 0 < σ)
    (hδ : 0 < δ) (hσδ : σ + δ < 1) (s : ℂ) (hs : s.re = σ + δ) :
    ‖1 + riemannZeta s * A c s‖ ≤ ‖s‖ *
      (√(∫ x in Ioc (0 : ℝ) 1,
          ‖1 - ∑ k : Fin M, c k * ((Int.fract ((1 / ((k : ℝ) + 1)) / x) : ℝ) : ℂ)‖ ^ 2 *
            x ^ (2 * σ - 1)) *
        √(∫ x in Ioc (0 : ℝ) 1, x ^ (2 * δ - 1))) := by
  set g : ℝ → ℂ := fun x => 1 - ∑ k : Fin M, c k * ((Int.fract ((1 / ((k : ℝ) + 1)) / x) : ℝ) : ℂ)
    with hg
  have hs0 : 0 < s.re := by linarith
  have hs1 : s.re < 1 := by linarith
  have hsne : s ≠ 0 := fun h => by rw [h, Complex.zero_re] at hs0; exact lt_irrefl _ hs0
  have hid : ∫ x in Ioc (0 : ℝ) 1, g x * (x : ℂ) ^ (s - 1) = (1 + riemannZeta s * A c s) / s := by
    have := Nyman.Converse.mellin_nyman c (fun k => 1 / ((k : ℝ) + 1))
      (fun k => ⟨theta_pos k, theta_le_one k⟩) hsum hs0 hs1
    simpa only [A, hg] using this
  have hG : 1 + riemannZeta s * A c s = s * ∫ x in Ioc (0 : ℝ) 1, g x * (x : ℂ) ^ (s - 1) := by
    rw [hid]; field_simp
  rw [hG, norm_mul]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  have hfm : ∀ k : Fin M, Measurable (fun x : ℝ => ((Int.fract ((1 / ((k : ℝ) + 1)) / x) : ℝ) : ℂ)) :=
    fun k => Complex.measurable_ofReal.comp (measurable_fract.comp (measurable_const.div measurable_id))
  have hgm : Measurable g :=
    measurable_const.sub (Finset.measurable_fun_sum _ fun k _ => measurable_const.mul (hfm k))
  have hgb : ∀ x, ‖g x‖ ≤ 1 + ∑ k, ‖c k‖ := fun x => by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_one]
    refine add_le_add le_rfl ((norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_))
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (Nyman.norm_fract_le _)
  have hg2 : IntegrableOn (fun x => ‖g x‖ ^ 2 * x ^ (2 * σ - 1)) (Ioc (0 : ℝ) 1) := by
    refine NymanB.integrableOn_bdd_mul_rpow (hgm.norm.pow_const 2) (M := (1 + ∑ k, ‖c k‖) ^ 2)
      (fun x _ => ?_) (by linarith)
    rw [abs_of_nonneg (by positivity)]
    exact pow_le_pow_left₀ (norm_nonneg _) (hgb x) 2
  have hBint : IntegrableOn (fun x : ℝ => x ^ (2 * δ - 1)) (Ioc 0 1) :=
    NymanB.integrableOn_rpow_Ioc (by linarith)
  refine le_sqrt_mul_sqrt_of_amgm
    (setIntegral_nonneg measurableSet_Ioc fun x hx => by
      have : (0 : ℝ) < x := hx.1
      positivity)
    (setIntegral_nonneg measurableSet_Ioc fun x hx => by
      have : (0 : ℝ) < x := hx.1
      positivity) fun τ hτ => ?_
  have hamgm : ∀ u v : ℝ, u * v ≤ (τ * u ^ 2 + v ^ 2 / τ) / 2 := fun u v => by
    have key : (τ * u ^ 2 + v ^ 2 / τ) / 2 - u * v = (τ * u - v) ^ 2 / (2 * τ) := by
      field_simp; ring
    have : 0 ≤ (τ * u - v) ^ 2 / (2 * τ) := by positivity
    linarith
  have hpt : ∀ x ∈ Ioc (0 : ℝ) 1, ‖g x * (x : ℂ) ^ (s - 1)‖ ≤
      (τ * (‖g x‖ ^ 2 * x ^ (2 * σ - 1)) + x ^ (2 * δ - 1) / τ) / 2 := by
    intro x hx
    have hx0 : 0 < x := hx.1
    have e1 : ‖(x : ℂ) ^ (s - 1)‖ = x ^ (σ - 1 / 2) * x ^ (δ - 1 / 2) := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hx0, ← Real.rpow_add hx0]
      congr 1
      simp only [Complex.sub_re, Complex.one_re, hs]
      ring
    have e2 : (‖g x‖ * x ^ (σ - 1 / 2)) ^ 2 = ‖g x‖ ^ 2 * x ^ (2 * σ - 1) := by
      rw [mul_pow, NymanB.rpow_sq_eq hx0.le, show 2 * (σ - 1 / 2) = 2 * σ - 1 by ring]
    have e3 : (x ^ (δ - 1 / 2)) ^ 2 = x ^ (2 * δ - 1) := by
      rw [NymanB.rpow_sq_eq hx0.le]
      congr 1
      ring
    rw [norm_mul, e1, ← e2, ← e3, ← mul_assoc]
    exact hamgm _ _
  have hR : IntegrableOn (fun x : ℝ =>
      (τ * (‖g x‖ ^ 2 * x ^ (2 * σ - 1)) + x ^ (2 * δ - 1) / τ) / 2) (Ioc 0 1) :=
    ((hg2.const_mul τ).add (hBint.div_const τ)).div_const 2
  calc ‖∫ x in Ioc (0 : ℝ) 1, g x * (x : ℂ) ^ (s - 1)‖
      ≤ ∫ x in Ioc (0 : ℝ) 1, ‖g x * (x : ℂ) ^ (s - 1)‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ x in Ioc (0 : ℝ) 1, (τ * (‖g x‖ ^ 2 * x ^ (2 * σ - 1)) + x ^ (2 * δ - 1) / τ) / 2 :=
        integral_mono_of_nonneg (Eventually.of_forall fun x => norm_nonneg _) hR
          ((ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall hpt))
    _ = τ * (∫ x in Ioc (0 : ℝ) 1, ‖g x‖ ^ 2 * x ^ (2 * σ - 1)) / 2 +
          (∫ x in Ioc (0 : ℝ) 1, x ^ (2 * δ - 1)) / τ / 2 := by
        rw [integral_div, integral_add (hg2.const_mul τ) (hBint.div_const τ), integral_const_mul,
          integral_div]
        ring

/-- `|z|² ≤ l² + u²` for `l ≤ Re z ≤ u`, real version. -/
lemma sq_le_of_mem_Icc {l u x : ℝ} (h1 : l ≤ x) (h2 : x ≤ u) : x ^ 2 ≤ l ^ 2 + u ^ 2 := by
  rcases le_total 0 x with hx | hx
  · nlinarith [sq_nonneg l]
  · nlinarith [sq_nonneg u]

/-! ### 6. The lower bound -/

set_option maxHeartbeats 1000000 in
/-- **Lower bound for every admissible coefficient vector.** Given a zero `ρ` of ζ with `0 < Re ρ < 1` and
`ZeroFreeRight b`, for every `b < σ < 1` and `ε > 0` the weighted Nyman distance with `M` dilations is at least
`κ M^{−(2(σ − Re ρ) + ε)}`, uniformly in the coefficients. -/
theorem nymanWeighted_lower {b : ℝ} (hH : ZeroFreeRight b) (hb₀ : 1 / 2 ≤ b) (hb₁ : b < 1)
    {ρ : ℂ} (hρ : riemannZeta ρ = 0) (hρ0 : 0 < ρ.re) (hρ1 : ρ.re < 1)
    {σ : ℝ} (hbσ : b < σ) (hσ1 : σ < 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ M : ℕ, 1 ≤ M → ∀ c : Fin M → ℂ,
      ∑ k : Fin M, c k * ((1 / ((k : ℝ) + 1) : ℝ) : ℂ) = 0 →
      κ * (M : ℝ) ^ (-(2 * (σ - ρ.re) + ε)) ≤
        ∫ x in Ioc (0 : ℝ) 1,
          ‖1 - ∑ k : Fin M, c k * ((Int.fract ((1 / ((k : ℝ) + 1)) / x) : ℝ) : ℂ)‖ ^ 2 *
            x ^ (2 * σ - 1) := by
  set β := ρ.re with hβ
  set γ := ρ.im with hγ
  have hβb : β ≤ b := hH ρ hρ
  -- parameters
  set δ : ℝ := min (ε / 8) ((1 - σ) / 2) with hδ
  have hδ0 : 0 < δ := lt_min (by linarith) (by linarith)
  have hδε : δ ≤ ε / 8 := min_le_left _ _
  have hδσ : δ ≤ (1 - σ) / 2 := min_le_right _ _
  set σ₁ : ℝ := σ + δ with hσ₁
  have hσ₁1 : σ₁ < 1 := by linarith
  have hσ0 : 0 < σ := by linarith
  have hσ₁0 : 0 < σ₁ := by linarith
  set σ' : ℝ := β - 4 / ε - 1 with hσ'
  have h4ε : 0 < 4 / ε := by positivity
  have hσ'0 : σ' < 0 := by linarith
  have hσ'σ₁ : σ' < σ₁ := by linarith
  have hβσ' : 0 < β - σ' := by linarith
  have hσ₁β : 0 < σ₁ - β := by linarith
  -- `1/ζ` on `Re s = σ₁`
  set δ₂ : ℝ := min ((σ₁ - b) / 2) ((1 - b) / 4) with hδ₂
  have hδ₂0 : 0 < δ₂ := lt_min (by linarith) (by linarith)
  obtain ⟨CG, hCG0, hCG⟩ :=
    NymanB.G_bound_ext hH hb₀ hb₁ hδ₂0 (min_le_right _ _) (η := 1) one_pos
  have hσ₁b : b + 2 * δ₂ ≤ σ₁ := by
    have := min_le_left ((σ₁ - b) / 2) ((1 - b) / 4)
    linarith
  -- constants
  set r : ℝ := √(∫ x in Ioc (0 : ℝ) 1, x ^ (2 * δ - 1)) with hr
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  set C₀ : ℝ := CG * (1 + r) with hC₀
  have hC₀0 : 0 ≤ C₀ := mul_nonneg hCG0 (by positivity)
  obtain ⟨Kz, hKz0, hKz⟩ := zeta_strip_bound σ' hσ₁1
  set L₀ : ℝ := σ₁ + 2 - σ' with hL₀
  have hL₀1 : 1 ≤ L₀ := by linarith
  set Q : ℝ := 2 * C₀ * Kz * L₀ ^ 2 with hQ
  have hQ0 : 0 ≤ Q := mul_nonneg (mul_nonneg (mul_nonneg zero_le_two hC₀0) hKz0) (sq_nonneg _)
  set C₁ : ℝ := (1 + Q) * Real.exp (σ' ^ 2 + (5 * |γ| + 5 ^ 2 / 4)) with hC₁
  have hC₁pos : 0 < C₁ := mul_pos (by linarith) (Real.exp_pos _)
  set C₂ : ℝ := (r + 1) * Real.exp (σ₁ ^ 2 + (1 * |γ| + 1 ^ 2 / 4)) with hC₂
  have hC₂pos : 0 < C₂ := mul_pos (by linarith) (Real.exp_pos _)
  set lam : ℝ := (β - σ') / (σ₁ - σ') with hlam
  have hlam0 : 0 < lam := div_pos hβσ' (by linarith)
  have hlam1 : lam < 1 := by rw [hlam, div_lt_one (by linarith)]; linarith
  set p : ℝ := (1 - lam) / lam with hp
  set e : ℝ := (σ₁ - σ') * p with he
  set κ₁ : ℝ := 1 / (C₂ * C₁ ^ p) with hκ₁
  have hκ₁0 : 0 < κ₁ := by
    have := Real.rpow_pos_of_pos hC₁pos p
    positivity
  -- the exponent
  have hee : e ≤ σ - β + ε / 2 := by
    have hpe : p = (σ₁ - β) / (β - σ') := by
      have hne : σ₁ - σ' ≠ 0 := sub_ne_zero.mpr hσ'σ₁.ne'
      rw [hp, hlam]
      field_simp [hne, hβσ'.ne']
      ring
    have hD : β - σ' = 4 / ε + 1 := by rw [hσ']; ring
    set X := σ₁ - β with hX
    have hX1 : X < 1 := by linarith
    have heX : e = X + X ^ 2 / (β - σ') := by
      rw [he, hpe, show σ₁ - σ' = X + (β - σ') by rw [hX]; ring]
      field_simp
      ring
    have hXD : X ^ 2 / (β - σ') ≤ ε / 4 := by
      rw [div_le_iff₀ hβσ', hD]
      have : ε / 4 * (4 / ε + 1) = 1 + ε / 4 := by field_simp
      rw [this]
      have : X ^ 2 ≤ 1 := pow_le_one₀ hσ₁β.le hX1.le
      linarith
    rw [heX]
    linarith
  refine ⟨min (κ₁ ^ 2) 1, lt_min (by positivity) one_pos, fun M hM c hc => ?_⟩
  set d2 : ℝ := ∫ x in Ioc (0 : ℝ) 1,
    ‖1 - ∑ k : Fin M, c k * ((Int.fract ((1 / ((k : ℝ) + 1)) / x) : ℝ) : ℂ)‖ ^ 2 *
      x ^ (2 * σ - 1) with hd2
  have hd20 : 0 ≤ d2 := setIntegral_nonneg measurableSet_Ioc fun x hx => by
    have : (0 : ℝ) < x := hx.1
    positivity
  have hM0 : (0 : ℝ) < M := by exact_mod_cast (show 0 < M by omega)
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  rcases lt_or_ge 1 d2 with hbig | hsmall
  · calc min (κ₁ ^ 2) 1 * (M : ℝ) ^ (-(2 * (σ - β) + ε)) ≤ 1 * 1 :=
          mul_le_mul (min_le_right _ _)
            (Real.rpow_le_one_of_one_le_of_nonpos hM1 (by linarith)) (by positivity) zero_le_one
      _ ≤ d2 := by linarith
  have hsq1 : √d2 ≤ 1 := Real.sqrt_le_one.mpr hsmall
  -- `A` on the right line
  have hAright : ∀ z : ℂ, z.re = σ₁ → ‖A c z‖ ≤ C₀ * (1 + |z.im|) ^ 2 := by
    intro z hz
    have hz1 : z ≠ 1 := fun h => by rw [h, Complex.one_re] at hz; linarith
    have hζ : riemannZeta z ≠ 0 := SBMGen.zeta_ne_zero hH (by rw [hz]; linarith)
    have hinv : ‖(riemannZeta z)⁻¹‖ ≤ CG * (1 + |z.im|) := by
      have := hCG z.re z.im (by rw [hz]; exact hσ₁b)
      rwa [Complex.re_add_im, MertensRH.G_eq hz1, Real.rpow_one] at this
    have hG := norm_G_le c hc hσ0 hδ0 (by linarith) z hz
    have hzn : ‖z‖ ≤ 1 + |z.im| := by
      have := Complex.norm_le_abs_re_add_abs_im z
      rw [hz, abs_of_pos hσ₁0] at this
      linarith
    have hA : A c z = ((1 + riemannZeta z * A c z) - 1) * (riemannZeta z)⁻¹ := by
      field_simp
      ring
    have hGn : ‖1 + riemannZeta z * A c z‖ ≤ (1 + |z.im|) * r := by
      calc _ ≤ ‖z‖ * (√d2 * r) := hG
        _ ≤ (1 + |z.im|) * (1 * r) :=
            mul_le_mul hzn (mul_le_mul_of_nonneg_right hsq1 hr0) (by positivity) (by positivity)
        _ = _ := by ring
    have h1 : 1 ≤ 1 + |z.im| := by linarith [abs_nonneg z.im]
    have hsub : ‖1 + riemannZeta z * A c z - 1‖ ≤ (1 + r) * (1 + |z.im|) := by
      refine (norm_sub_le _ _).trans ?_
      rw [norm_one]
      have e : (1 + r) * (1 + |z.im|) = (1 + |z.im|) * r + 1 + |z.im| := by ring
      linarith [abs_nonneg z.im]
    rw [hA, norm_mul]
    calc ‖1 + riemannZeta z * A c z - 1‖ * ‖(riemannZeta z)⁻¹‖
        ≤ ((1 + r) * (1 + |z.im|)) * (CG * (1 + |z.im|)) :=
          mul_le_mul hsub hinv (norm_nonneg _) (by positivity)
      _ = C₀ * (1 + |z.im|) ^ 2 := by rw [hC₀]; ring
  -- Phragmén–Lindelöf for `W(s) = M^s A(s)/(σ₁ + 2 − s)²`
  have hden : ∀ z : ℂ, z.re ≤ σ₁ → 2 ≤ ‖((σ₁ + 2 : ℝ) : ℂ) - z‖ := fun z hz => by
    refine le_trans ?_ (Complex.re_le_norm _)
    simp only [Complex.sub_re, Complex.ofReal_re]
    linarith
  have hden0 : ∀ z : ℂ, z.re ≤ σ₁ → ((σ₁ + 2 : ℝ) : ℂ) - z ≠ 0 := fun z hz h => by
    have := hden z hz
    rw [h, norm_zero] at this
    linarith
  have hMc : (M : ℂ) ≠ 0 := by exact_mod_cast (show M ≠ 0 by omega)
  have hWd : ∀ z : ℂ, z.re ≤ σ₁ → DifferentiableAt ℂ
      (fun z => (M : ℂ) ^ z * A c z / (((σ₁ + 2 : ℝ) : ℂ) - z) ^ 2) z := fun z hz =>
    ((differentiableAt_id.const_cpow (Or.inl hMc)).mul (A_differentiable c z)).div
      (((differentiableAt_const _).sub differentiableAt_id).pow 2) (pow_ne_zero 2 (hden0 z hz))
  have hWK : ∀ z : ℂ, z.re ≤ σ₁ → ‖(M : ℂ) ^ z * A c z / (((σ₁ + 2 : ℝ) : ℂ) - z) ^ 2‖ ≤
      ∑ k : Fin M, ‖c k‖ * ((M : ℝ) * (1 / ((k : ℝ) + 1))) ^ σ₁ := fun z hz => by
    rw [norm_div, norm_pow]
    have h2 := hden z hz
    exact (div_le_self (norm_nonneg _) (one_le_pow₀ (by linarith))).trans (norm_MA_le hM c hz)
  have hWline : ∀ t : ℝ, ‖(M : ℂ) ^ ((σ₁ : ℂ) + t * I) * A c ((σ₁ : ℂ) + t * I) /
      (((σ₁ + 2 : ℝ) : ℂ) - ((σ₁ : ℂ) + t * I)) ^ 2‖ ≤ 2 * C₀ * (M : ℝ) ^ σ₁ := fun t => by
    have hre : ((σ₁ : ℂ) + t * I).re = σ₁ := by simp
    have him : ((σ₁ : ℂ) + t * I).im = t := by simp
    have hA := hAright _ hre
    rw [him] at hA
    have hdn : ‖((σ₁ + 2 : ℝ) : ℂ) - ((σ₁ : ℂ) + t * I)‖ ^ 2 = 4 + t ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp
      ring
    rw [norm_div, norm_pow, hdn, norm_mul, Complex.norm_natCast_cpow_of_pos (by omega), hre,
      div_le_iff₀ (by positivity)]
    have h4 : (1 + |t|) ^ 2 ≤ 2 * (4 + t ^ 2) := by
      have e1 : (1 + |t|) ^ 2 = 1 + 2 * |t| + |t| ^ 2 := by ring
      have e2 : (|t| - 1) ^ 2 = |t| ^ 2 - 2 * |t| + 1 := by ring
      rw [e1]
      linarith [sq_abs t, sq_nonneg (|t| - 1)]
    calc (M : ℝ) ^ σ₁ * ‖A c ((σ₁ : ℂ) + t * I)‖ ≤ (M : ℝ) ^ σ₁ * (C₀ * (1 + |t|) ^ 2) :=
          mul_le_mul_of_nonneg_left hA (by positivity)
      _ ≤ (M : ℝ) ^ σ₁ * (C₀ * (2 * (4 + t ^ 2))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h4 hC₀0) (by positivity)
      _ = _ := by ring
  have hPL := pl_left (u := σ₁) hWd hWK hWline
  -- `A` on the left line `Re s = σ'`
  have hAleft : ∀ z : ℂ, z.re = σ' →
      ‖A c z‖ ≤ 2 * C₀ * L₀ ^ 2 * (M : ℝ) ^ (σ₁ - σ') * Real.exp (2 * |z.im|) := by
    intro z hz
    have hzle : z.re ≤ σ₁ := by rw [hz]; linarith
    have hW1 := hPL z hzle
    have hdz := hden0 z hzle
    have hnB : ‖(M : ℂ) ^ z * A c z‖ = (M : ℝ) ^ σ' * ‖A c z‖ := by
      rw [norm_mul, Complex.norm_natCast_cpow_of_pos (by omega), hz]
    have hdn : ‖((σ₁ + 2 : ℝ) : ℂ) - z‖ ≤ L₀ * Real.exp |z.im| := by
      have h1 := Complex.norm_le_abs_re_add_abs_im (((σ₁ + 2 : ℝ) : ℂ) - z)
      have hre : (((σ₁ + 2 : ℝ) : ℂ) - z).re = L₀ := by
        simp only [Complex.sub_re, Complex.ofReal_re, hz, hL₀]
      have him : |(((σ₁ + 2 : ℝ) : ℂ) - z).im| = |z.im| := by simp
      rw [hre, him, abs_of_pos (by linarith : (0 : ℝ) < L₀)] at h1
      have he := one_add_abs_le_exp z.im
      have e : L₀ * (1 + |z.im|) = L₀ + |z.im| + (L₀ - 1) * |z.im| := by ring
      have h2 := mul_nonneg (sub_nonneg.2 hL₀1) (abs_nonneg z.im)
      calc _ ≤ L₀ + |z.im| := h1
        _ ≤ L₀ * (1 + |z.im|) := by linarith
        _ ≤ L₀ * Real.exp |z.im| := mul_le_mul_of_nonneg_left he (by linarith)
    have hMσ' : 0 < (M : ℝ) ^ σ' := Real.rpow_pos_of_pos hM0 _
    have hfac : ‖(M : ℂ) ^ z * A c z‖ ≤ 2 * C₀ * (M : ℝ) ^ σ₁ * (L₀ * Real.exp |z.im|) ^ 2 := by
      have hBz : (M : ℂ) ^ z * A c z =
          (M : ℂ) ^ z * A c z / (((σ₁ + 2 : ℝ) : ℂ) - z) ^ 2 * (((σ₁ + 2 : ℝ) : ℂ) - z) ^ 2 := by
        field_simp
      rw [hBz, norm_mul, norm_pow]
      exact mul_le_mul hW1 (pow_le_pow_left₀ (norm_nonneg _) hdn 2) (by positivity)
        (by have := Real.rpow_pos_of_pos hM0 σ₁; positivity)
    rw [hnB] at hfac
    have he2 : Real.exp |z.im| ^ 2 = Real.exp (2 * |z.im|) := by
      rw [sq, ← Real.exp_add]; ring_nf
    have hsplit : (M : ℝ) ^ σ₁ = (M : ℝ) ^ (σ₁ - σ') * (M : ℝ) ^ σ' := by
      rw [← Real.rpow_add hM0]; ring_nf
    rw [mul_pow, he2, hsplit] at hfac
    have : (M : ℝ) ^ σ' * ‖A c z‖ ≤
        (M : ℝ) ^ σ' * (2 * C₀ * L₀ ^ 2 * (M : ℝ) ^ (σ₁ - σ') * Real.exp (2 * |z.im|)) := by
      linarith
    exact le_of_mul_le_mul_left this hMσ'
  -- the three-lines function
  set H : ℂ → ℂ := fun z => (1 + riemannZeta z * A c z) * Complex.exp ((z - γ * I) ^ 2) with hHdef
  have hHnorm : ∀ z : ℂ, ‖H z‖ =
      ‖1 + riemannZeta z * A c z‖ * Real.exp (z.re ^ 2 - (z.im - γ) ^ 2) := fun z => by
    rw [hHdef, norm_mul, norm_exp_gauss]
  have hHleft : ∀ z ∈ re ⁻¹' {σ'}, ‖H z‖ ≤ C₁ * (M : ℝ) ^ (σ₁ - σ') := by
    intro z hz
    have hz : z.re = σ' := hz
    have hζ := hKz z (le_of_eq hz.symm) (by rw [hz]; linarith)
    have hA := hAleft z hz
    have hP : 1 ≤ (M : ℝ) ^ (σ₁ - σ') := Real.one_le_rpow hM1 (by linarith)
    have hE5 : 1 ≤ Real.exp (5 * |z.im|) := Real.one_le_exp (by positivity)
    have hX : 1 ≤ (M : ℝ) ^ (σ₁ - σ') * Real.exp (5 * |z.im|) := one_le_mul_of_one_le_of_one_le hP hE5
    have hG : ‖1 + riemannZeta z * A c z‖ ≤ (1 + Q) * ((M : ℝ) ^ (σ₁ - σ') * Real.exp (5 * |z.im|)) := by
      calc ‖1 + riemannZeta z * A c z‖ ≤ 1 + ‖riemannZeta z‖ * ‖A c z‖ := by
            refine (norm_add_le _ _).trans ?_
            rw [norm_one, norm_mul]
        _ ≤ 1 + (Kz * Real.exp (3 * |z.im|)) *
              (2 * C₀ * L₀ ^ 2 * (M : ℝ) ^ (σ₁ - σ') * Real.exp (2 * |z.im|)) := by
            have := mul_le_mul hζ hA (norm_nonneg _) (by positivity)
            linarith
        _ = 1 + Q * ((M : ℝ) ^ (σ₁ - σ') * Real.exp (5 * |z.im|)) := by
            rw [hQ, show 5 * |z.im| = 3 * |z.im| + 2 * |z.im| by ring, Real.exp_add]
            ring
        _ ≤ _ := by
            have e : (1 + Q) * ((M : ℝ) ^ (σ₁ - σ') * Real.exp (5 * |z.im|)) =
                (M : ℝ) ^ (σ₁ - σ') * Real.exp (5 * |z.im|) +
                  Q * ((M : ℝ) ^ (σ₁ - σ') * Real.exp (5 * |z.im|)) := by ring
            linarith
    rw [hHnorm, hz]
    have hg := exp_gauss_le (a := 5) (by norm_num) γ z.im
    have hsplit : Real.exp (σ' ^ 2 - (z.im - γ) ^ 2) = Real.exp (σ' ^ 2) * Real.exp (-(z.im - γ) ^ 2) := by
      rw [← Real.exp_add]; congr 1
    rw [hsplit]
    calc ‖1 + riemannZeta z * A c z‖ * (Real.exp (σ' ^ 2) * Real.exp (-(z.im - γ) ^ 2))
        ≤ (1 + Q) * ((M : ℝ) ^ (σ₁ - σ') * Real.exp (5 * |z.im|)) *
            (Real.exp (σ' ^ 2) * Real.exp (-(z.im - γ) ^ 2)) :=
          mul_le_mul_of_nonneg_right hG (by positivity)
      _ = (1 + Q) * Real.exp (σ' ^ 2) * (M : ℝ) ^ (σ₁ - σ') *
            (Real.exp (5 * |z.im|) * Real.exp (-(z.im - γ) ^ 2)) := by ring
      _ ≤ (1 + Q) * Real.exp (σ' ^ 2) * (M : ℝ) ^ (σ₁ - σ') *
            Real.exp (5 * |γ| + 5 ^ 2 / 4) :=
          mul_le_mul_of_nonneg_left hg (by have := Real.rpow_pos_of_pos hM0 (σ₁ - σ'); positivity)
      _ = C₁ * (M : ℝ) ^ (σ₁ - σ') := by rw [hC₁, Real.exp_add (σ' ^ 2)]; ring
  have hHright : ∀ z ∈ re ⁻¹' {σ₁}, ‖H z‖ ≤ C₂ * √d2 := by
    intro z hz
    have hz : z.re = σ₁ := hz
    have hG := norm_G_le c hc hσ0 hδ0 (by linarith) z hz
    have hzn : ‖z‖ ≤ Real.exp |z.im| := by
      have := Complex.norm_le_abs_re_add_abs_im z
      rw [hz, abs_of_pos hσ₁0] at this
      linarith [one_add_abs_le_exp z.im]
    have hg := exp_gauss_le (a := 1) (by norm_num) γ z.im
    rw [hHnorm, hz]
    have hsplit : Real.exp (σ₁ ^ 2 - (z.im - γ) ^ 2) =
        Real.exp (σ₁ ^ 2) * Real.exp (-(z.im - γ) ^ 2) := by
      rw [← Real.exp_add]; congr 1
    rw [hsplit]
    have hsd : 0 ≤ √d2 * r := by positivity
    calc ‖1 + riemannZeta z * A c z‖ * (Real.exp (σ₁ ^ 2) * Real.exp (-(z.im - γ) ^ 2))
        ≤ (Real.exp |z.im| * (√d2 * r)) * (Real.exp (σ₁ ^ 2) * Real.exp (-(z.im - γ) ^ 2)) :=
          mul_le_mul_of_nonneg_right (hG.trans (mul_le_mul_of_nonneg_right hzn hsd)) (by positivity)
      _ = (√d2 * r) * Real.exp (σ₁ ^ 2) * (Real.exp (1 * |z.im|) * Real.exp (-(z.im - γ) ^ 2)) := by
          rw [one_mul]; ring
      _ ≤ (√d2 * r) * Real.exp (σ₁ ^ 2) * Real.exp (1 * |γ| + 1 ^ 2 / 4) :=
          mul_le_mul_of_nonneg_left hg (by positivity)
      _ ≤ (√d2 * (r + 1)) * Real.exp (σ₁ ^ 2) * Real.exp (1 * |γ| + 1 ^ 2 / 4) := by
          gcongr
          linarith
      _ = C₂ * √d2 := by rw [hC₂, Real.exp_add (σ₁ ^ 2)]; ring
  -- boundedness of `H` on the closed strip
  set KA : ℝ := ∑ k : Fin M, ‖c k‖ * (1 / ((k : ℝ) + 1)) ^ σ' with hKA
  have hKA0 : 0 ≤ KA := Finset.sum_nonneg fun k _ => by
    have := theta_pos k
    positivity
  have hBdd : BddAbove ((norm ∘ H) '' verticalClosedStrip σ' σ₁) := by
    refine ⟨(1 + Kz * KA) * Real.exp (σ' ^ 2 + σ₁ ^ 2) * Real.exp (3 * |γ| + 3 ^ 2 / 4), ?_⟩
    rintro _ ⟨z, ⟨hz1, hz2⟩, rfl⟩
    have hζ := hKz z hz1 hz2
    have hA := norm_A_le c hz1
    rw [← hKA] at hA
    have hE3 : 1 ≤ Real.exp (3 * |z.im|) := Real.one_le_exp (by positivity)
    have hG : ‖1 + riemannZeta z * A c z‖ ≤ (1 + Kz * KA) * Real.exp (3 * |z.im|) := by
      calc ‖1 + riemannZeta z * A c z‖ ≤ 1 + ‖riemannZeta z‖ * ‖A c z‖ := by
            refine (norm_add_le _ _).trans ?_
            rw [norm_one, norm_mul]
        _ ≤ 1 + Kz * Real.exp (3 * |z.im|) * KA := by
            have := mul_le_mul hζ hA (norm_nonneg _) (by positivity)
            linarith
        _ ≤ _ := by
            have e : (1 + Kz * KA) * Real.exp (3 * |z.im|) =
                Real.exp (3 * |z.im|) + Kz * KA * Real.exp (3 * |z.im|) := by ring
            have e2 : Kz * Real.exp (3 * |z.im|) * KA = Kz * KA * Real.exp (3 * |z.im|) := by ring
            linarith
    have hre2 : z.re ^ 2 ≤ σ' ^ 2 + σ₁ ^ 2 := sq_le_of_mem_Icc hz1 hz2
    have hg := exp_gauss_le (a := 3) (by norm_num) γ z.im
    change ‖H z‖ ≤ _
    rw [hHnorm]
    have hsplit : Real.exp (z.re ^ 2 - (z.im - γ) ^ 2) =
        Real.exp (z.re ^ 2) * Real.exp (-(z.im - γ) ^ 2) := by
      rw [← Real.exp_add]; congr 1
    rw [hsplit]
    have h0 : 0 ≤ 1 + Kz * KA := by have := mul_nonneg hKz0 hKA0; linarith
    have hstep : Real.exp (z.re ^ 2) * Real.exp (-(z.im - γ) ^ 2) ≤
        Real.exp (σ' ^ 2 + σ₁ ^ 2) * Real.exp (-(z.im - γ) ^ 2) :=
      mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 hre2) (Real.exp_pos _).le
    calc ‖1 + riemannZeta z * A c z‖ * (Real.exp (z.re ^ 2) * Real.exp (-(z.im - γ) ^ 2))
        ≤ (1 + Kz * KA) * Real.exp (3 * |z.im|) *
            (Real.exp (σ' ^ 2 + σ₁ ^ 2) * Real.exp (-(z.im - γ) ^ 2)) :=
          mul_le_mul hG hstep (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
            (mul_nonneg h0 (Real.exp_pos _).le)
      _ = (1 + Kz * KA) * Real.exp (σ' ^ 2 + σ₁ ^ 2) *
            (Real.exp (3 * |z.im|) * Real.exp (-(z.im - γ) ^ 2)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hg (by positivity)
  have hHd : DiffContOnCl ℂ H (verticalStrip σ' σ₁) := by
    refine DifferentiableOn.diffContOnCl fun z hz => ?_
    have hz' : z ∈ verticalClosedStrip σ' σ₁ :=
      (closure_minimal (preimage_mono Ioo_subset_Icc_self)
        (isClosed_Icc.preimage continuous_re)) hz
    have hz1 : z ≠ 1 := fun h => by
      have h2 : z.re ≤ σ₁ := hz'.2
      rw [h, Complex.one_re] at h2
      linarith
    have hexp : DifferentiableAt ℂ (fun z : ℂ => Complex.exp ((z - γ * I) ^ 2)) z := by fun_prop
    exact (((differentiableAt_const _).add
      ((differentiableAt_riemannZeta hz1).mul (A_differentiable c z))).mul hexp).differentiableWithinAt
  -- three lines at `ρ`
  have hρmem : ρ ∈ verticalClosedStrip σ' σ₁ :=
    ⟨show σ' ≤ ρ.re by linarith, show ρ.re ≤ σ₁ by linarith⟩
  have h3 := Complex.HadamardThreeLines.norm_le_interp_of_mem_verticalClosedStrip' hσ'σ₁ hρmem hHd
    hBdd hHleft hHright
  have hHρ : 1 ≤ ‖H ρ‖ := by
    rw [hHnorm, hρ, zero_mul, add_zero, norm_one, one_mul]
    exact Real.one_le_exp (by rw [← hγ, sub_self, zero_pow two_ne_zero, sub_zero]; exact sq_nonneg _)
  set a : ℝ := C₁ * (M : ℝ) ^ (σ₁ - σ') with ha
  set bb : ℝ := C₂ * √d2 with hbb
  have ha0 : 0 < a := mul_pos hC₁pos (Real.rpow_pos_of_pos hM0 _)
  have hbb0 : 0 ≤ bb := mul_nonneg hC₂pos.le (Real.sqrt_nonneg _)
  have h1 : 1 ≤ a ^ (1 - lam) * bb ^ lam := hHρ.trans h3
  have h2 : 1 ≤ a ^ p * bb := by
    have := Real.one_le_rpow h1 (le_of_lt (one_div_pos.2 hlam0))
    have e1 : (1 - lam) * (1 / lam) = p := by rw [mul_one_div]
    have e2 : lam * (1 / lam) = 1 := mul_one_div_cancel hlam0.ne'
    rwa [Real.mul_rpow (Real.rpow_nonneg ha0.le _) (Real.rpow_nonneg hbb0 _), ← Real.rpow_mul ha0.le,
      ← Real.rpow_mul hbb0, e1, e2, Real.rpow_one] at this
  have hap : a ^ p = C₁ ^ p * (M : ℝ) ^ e := by
    rw [ha, Real.mul_rpow hC₁pos.le (Real.rpow_nonneg hM0.le _), ← Real.rpow_mul hM0.le]
  rw [hap, hbb] at h2
  have hC₁p : 0 < C₁ ^ p := Real.rpow_pos_of_pos hC₁pos p
  have hMe : 0 < (M : ℝ) ^ e := Real.rpow_pos_of_pos hM0 e
  have hsd : κ₁ * (M : ℝ) ^ (-e) ≤ √d2 := by
    rw [Real.rpow_neg hM0.le, hκ₁, ← div_eq_mul_inv, div_div, div_le_iff₀ (by positivity)]
    calc (1 : ℝ) ≤ C₁ ^ p * (M : ℝ) ^ e * (C₂ * √d2) := h2
      _ = _ := by ring
  have hsq : κ₁ ^ 2 * (M : ℝ) ^ (-(2 * e)) ≤ d2 := by
    have := pow_le_pow_left₀ (by positivity) hsd 2
    rwa [mul_pow, NymanExponent.sq_rpow_neg hM0, Real.sq_sqrt hd20] at this
  calc min (κ₁ ^ 2) 1 * (M : ℝ) ^ (-(2 * (σ - β) + ε))
      ≤ κ₁ ^ 2 * (M : ℝ) ^ (-(2 * e)) :=
        mul_le_mul (min_le_left _ _) (Real.rpow_le_rpow_of_exponent_le hM1 (by linarith))
          (by positivity) (by positivity)
    _ ≤ d2 := hsq

/-! ### 7. The exact exponent -/

/-- **The exact exponent.** If `b ∈ [1/2, 1)` is the supremum of the real parts of the zeros of ζ
(`ZeroFreeRight b` and zeros with real part arbitrarily close to `b`), then for `b < σ < 1` and `η > 0` the best
weighted Nyman distance with `M` dilations lies between `κ M^{−(2(σ − b) + η)}` and `C M^{−(2(σ − b) − η)}`. -/
theorem nymanWeighted_exponent_exact {b : ℝ} (hH : ZeroFreeRight b) (hb₀ : 1 / 2 ≤ b) (hb₁ : b < 1)
    (hsup : ∀ δ : ℝ, 0 < δ → ∃ ρ : ℂ, riemannZeta ρ = 0 ∧ b - δ < ρ.re ∧ ρ.re < 1)
    {σ : ℝ} (hbσ : b < σ) (hσ1 : σ < 1) {η : ℝ} (hη : 0 < η) :
    ∃ κ : ℝ, 0 < κ ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ M : ℕ, 1 ≤ M →
      (∃ c : Fin M → ℂ, ∑ k : Fin M, c k * ((1 / ((k : ℝ) + 1) : ℝ) : ℂ) = 0 ∧
        ∫ x in Ioc (0 : ℝ) 1,
          ‖1 - ∑ k : Fin M, c k * ((Int.fract ((1 / ((k : ℝ) + 1)) / x) : ℝ) : ℂ)‖ ^ 2 *
            x ^ (2 * σ - 1) ≤ C * (M : ℝ) ^ (-(2 * (σ - b) - η))) ∧
      (∀ c : Fin M → ℂ, ∑ k : Fin M, c k * ((1 / ((k : ℝ) + 1) : ℝ) : ℂ) = 0 →
        κ * (M : ℝ) ^ (-(2 * (σ - b) + η)) ≤
          ∫ x in Ioc (0 : ℝ) 1,
            ‖1 - ∑ k : Fin M, c k * ((Int.fract ((1 / ((k : ℝ) + 1)) / x) : ℝ) : ℂ)‖ ^ 2 *
              x ^ (2 * σ - 1)) := by
  obtain ⟨C, hC0, hC⟩ := NymanExponent.nymanWeighted_rate_sharp hH hb₀ hb₁ hbσ hσ1 hη
  obtain ⟨ρ, hρ, hρb, hρ1⟩ := hsup (min (η / 4) (b / 2)) (lt_min (by linarith) (by linarith))
  have hm1 := min_le_left (η / 4) (b / 2)
  have hm2 := min_le_right (η / 4) (b / 2)
  have hρ0 : 0 < ρ.re := by linarith
  obtain ⟨κ, hκ, hlow⟩ :=
    nymanWeighted_lower hH hb₀ hb₁ hρ hρ0 hρ1 hbσ hσ1 (ε := η / 2) (by linarith)
  refine ⟨κ, hκ, C, hC0, fun M hM => ⟨hC M hM, fun c hc => le_trans ?_ (hlow M hM c hc)⟩⟩
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hM1 (by linarith)) hκ.le

/-- **Under RH the exponent is exactly `2σ − 1`** on every line `1/2 < σ < 1`. -/
theorem nymanWeighted_exponent_of_RH (hRH : RiemannHypothesis) {σ : ℝ} (hσ : 1 / 2 < σ)
    (hσ1 : σ < 1) {η : ℝ} (hη : 0 < η) :
    ∃ κ : ℝ, 0 < κ ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ M : ℕ, 1 ≤ M →
      (∃ c : Fin M → ℂ, ∑ k : Fin M, c k * ((1 / ((k : ℝ) + 1) : ℝ) : ℂ) = 0 ∧
        ∫ x in Ioc (0 : ℝ) 1,
          ‖1 - ∑ k : Fin M, c k * ((Int.fract ((1 / ((k : ℝ) + 1)) / x) : ℝ) : ℂ)‖ ^ 2 *
            x ^ (2 * σ - 1) ≤ C * (M : ℝ) ^ (-(2 * σ - 1 - η))) ∧
      (∀ c : Fin M → ℂ, ∑ k : Fin M, c k * ((1 / ((k : ℝ) + 1) : ℝ) : ℂ) = 0 →
        κ * (M : ℝ) ^ (-(2 * σ - 1 + η)) ≤
          ∫ x in Ioc (0 : ℝ) 1,
            ‖1 - ∑ k : Fin M, c k * ((Int.fract ((1 / ((k : ℝ) + 1)) / x) : ℝ) : ℂ)‖ ^ 2 *
              x ^ (2 * σ - 1)) := by
  have hH := SBMGen.riemannHypothesis_iff_zeroFreeRight_half.1 hRH
  obtain ⟨ρ₀, hρ₀, hre⟩ := LeanClassics.riemannZeta_zeros_on_critical_line_infinite.nonempty
  have h := nymanWeighted_exponent_exact hH le_rfl (by norm_num)
    (fun δ hδ => ⟨ρ₀, hρ₀, by rw [hre]; linarith, by rw [hre]; norm_num⟩) hσ hσ1 hη
  have e1 : 2 * (σ - 1 / 2) - η = 2 * σ - 1 - η := by ring
  have e2 : 2 * (σ - 1 / 2) + η = 2 * σ - 1 + η := by ring
  simpa only [e1, e2] using h

/-- **RH iff the Nyman rate `M^{−(2σ−1)+η}` on every line `1/2 < σ < 1`.** -/
theorem riemannHypothesis_iff_nyman_rate :
    RiemannHypothesis ↔ ∀ σ : ℝ, 1 / 2 < σ → σ < 1 → ∀ η : ℝ, 0 < η → ∃ C : ℝ, ∀ M : ℕ, 1 ≤ M →
      ∃ c : Fin M → ℂ, ∑ k : Fin M, c k * ((1 / ((k : ℝ) + 1) : ℝ) : ℂ) = 0 ∧
        ∫ x in Ioc (0 : ℝ) 1,
          ‖1 - ∑ k : Fin M, c k * ((Int.fract ((1 / ((k : ℝ) + 1)) / x) : ℝ) : ℂ)‖ ^ 2 *
            x ^ (2 * σ - 1) ≤ C * (M : ℝ) ^ (-(2 * σ - 1) + η) := by
  constructor
  · intro hRH σ hσ hσ1 η hη
    obtain ⟨C, -, hC⟩ := NymanExponent.nymanWeighted_rate_sharp
      (SBMGen.riemannHypothesis_iff_zeroFreeRight_half.1 hRH) le_rfl (by norm_num) hσ hσ1 hη
    refine ⟨C, fun M hM => ?_⟩
    have e : -(2 * (σ - 1 / 2) - η) = -(2 * σ - 1) + η := by ring
    simpa only [e] using hC M hM
  · intro h
    refine SBMGen.riemannHypothesis_iff_zeroFreeRight_half.2
      (NymanB.zeroFreeRight_of_nymanWeighted_gen (by norm_num) fun σ hσ hσ1 ε hε => ?_)
    set x : ℝ := (2 * σ - 1) / 2 with hx
    have hx0 : 0 < x := by rw [hx]; linarith
    obtain ⟨C, hC⟩ := h σ hσ hσ1 x hx0
    have hpos : (0 : ℝ) < ε / (|C| + 1) := by positivity
    have hev := ((tendsto_rpow_neg_atTop hx0).comp tendsto_natCast_atTop_atTop).eventually
      (gt_mem_nhds hpos)
    obtain ⟨M, hM1, hMε⟩ := ((eventually_ge_atTop 1).and hev).exists
    obtain ⟨c, hsum, hint⟩ := hC M hM1
    refine ⟨M, c, fun k => 1 / ((k : ℝ) + 1), fun k => ⟨theta_pos k, theta_le_one k⟩, hsum, ?_⟩
    have e : -(2 * σ - 1) + x = -x := by rw [hx]; ring
    rw [e] at hint
    simp only [Function.comp_apply] at hMε
    have hy : 0 ≤ (M : ℝ) ^ (-x) := by positivity
    calc _ ≤ C * (M : ℝ) ^ (-x) := hint
      _ ≤ |C| * (M : ℝ) ^ (-x) := mul_le_mul_of_nonneg_right (le_abs_self C) hy
      _ ≤ (|C| + 1) * (M : ℝ) ^ (-x) := mul_le_mul_of_nonneg_right (by linarith) hy
      _ < (|C| + 1) * (ε / (|C| + 1)) := mul_lt_mul_of_pos_left hMε (by positivity)
      _ = ε := by field_simp

end LeanClassics.NymanLower
