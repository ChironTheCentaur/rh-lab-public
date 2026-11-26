import LeanClassics.BacklundUpper
import LeanClassics.BacklundFactor

/-!
# Backlund (1918), second half: few zeros in unit windows imply the Lindelöf hypothesis

`lindelof_of_backlundCount`: `BacklundCount → LindelofHyp`, i.e. if `N(σ; T, T + 1) = o(log T)`
for every `σ > 1/2`, then `|ζ(1/2 + it)| ≪_ε |t|^ε`.

Proof. This is `RHLindelof`'s argument with the zeros divided out instead of excluded by RH.
Fix `0 < δ ≤ 1/4`, `t ≥ 6`, `c = 2 + it`. `factor_zeros` writes `ζ(z) = P(z) g(z)` on
`|z − c| < 3/2 − δ/8`, where `P(z) = ∏ (z − u)^{m_u}` runs over the zeros `u` of `ζ` in
`|z − c| ≤ R₁ = 3/2 − δ/4` and `g` has no zeros there. The number `N` of those zeros (with
multiplicity) is at most `N(1/2 + δ/4; t − 2, t + 2)`. Since `|z − u| ≥ δ/16` on
`|z − c| = 3/2 − 3δ/16`, the maximum principle gives `|g| ≤ K(t+2)(16/δ)^N` on the smaller disc;
`1 ≤ |c − u| ≤ 3/2` controls `g(c)`, and `|z − u| ≥ 1/4` for `|z − c| < 3/4`. So the holomorphic
logarithm `J` of `g(c + ·)/g(c)` (PNT+'s `LogOfAnalyticFunction`) has
`Re J ≤ log(3K(t+2)) + N log(24/δ)` on `|z| < R₁` and `Re J ≤ log(3(ζ(5/4)+1)) + N log 6` on
`|z| < 3/4`. Borel–Carathéodory and Hadamard's three circles (`RHLindelof.bc_bound`,
`RHLindelof.three_circles`, same radii and exponent `θ < 1`) bound `|J|` at `z = −(3/2 − 2δ)`, and
`log|ζ(1/2 + 2δ + it)| ≤ N log 3 + log 2 + (4M₁)^{1−θ} (4M₃/δ)^θ`. With `N = o(log t)` both
`M₁ = o(log t)` and `M₃ = O(log t)`, so `|ζ(1/2 + 2δ + it)| ≤ t^ε` for large `t`. Phragmén–Lindelöf
on `0 ≤ Re s ≤ 1/2 + 2δ` (`RHLindelof.F_strip_bound_gen`) finishes as in
`RHLindelof.lindelof_of_riemannHypothesis`.
-/

open Complex Real Set Filter Metric Asymptotics Topology
open Zeta23 LeanClassics.Density

noncomputable section

namespace LeanClassics.Backlund

/-- `N(σ; a, c) = N(σ; a, b) + N(σ; b, c)` for `a ≤ b ≤ c`. -/
lemma Nsigma_add {σ a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c) :
    Nsigma σ a c = Nsigma σ a b + Nsigma σ b c := by
  unfold Nsigma
  have h1 : (zerosIn a b ∩ {ρ | σ ≤ ρ.re}).Finite :=
    (zerosIn_finite a b).subset inter_subset_left
  have h2 : (zerosIn b c ∩ {ρ | σ ≤ ρ.re}).Finite :=
    (zerosIn_finite b c).subset inter_subset_left
  have hset : zerosIn a c ∩ {ρ | σ ≤ ρ.re} =
      (zerosIn a b ∩ {ρ | σ ≤ ρ.re}) ∪ (zerosIn b c ∩ {ρ | σ ≤ ρ.re}) := by
    ext ρ
    simp only [zerosIn, mem_inter_iff, mem_union, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨⟨hz, h1, h2⟩, hs⟩
      by_cases hb : ρ.im ≤ b
      · exact Or.inl ⟨⟨hz, h1, hb⟩, hs⟩
      · exact Or.inr ⟨⟨hz, lt_of_not_ge hb, h2⟩, hs⟩
    · rintro (⟨⟨hz, h1, h2⟩, hs⟩ | ⟨⟨hz, h1, h2⟩, hs⟩)
      · exact ⟨⟨hz, h1, h2.trans hbc⟩, hs⟩
      · exact ⟨⟨hz, hab.trans_lt h1, h2⟩, hs⟩
  have hdisj : Disjoint (zerosIn a b ∩ {ρ | σ ≤ ρ.re}) (zerosIn b c ∩ {ρ | σ ≤ ρ.re}) :=
    Set.disjoint_left.mpr fun ρ h h' => (not_lt.mpr h.1.2.2) h'.1.2.1
  rw [hset, finsum_mem_union hdisj h1 h2]

/-- `log ‖∏ (z − u)^{m_u}‖ = ∑ m_u log ‖z − u‖` when `z` is none of the `u`. -/
lemma log_norm_prod (S : Finset ℂ) (m : ℂ → ℕ) {z : ℂ} (hz : ∀ u ∈ S, z ≠ u) :
    Real.log ‖∏ u ∈ S, (z - u) ^ m u‖ = ∑ u ∈ S, (m u : ℝ) * Real.log ‖z - u‖ := by
  rw [norm_prod, Real.log_prod]
  · refine Finset.sum_congr rfl fun u _ => ?_
    rw [norm_pow, Real.log_pow]
  · intro u hu
    rw [norm_pow]
    exact pow_ne_zero _ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr (hz u hu)))

set_option maxHeartbeats 1000000 in
/-- **The bound on the line Re s = 1/2 + 2δ from the zero count.** For `0 < δ ≤ 1/4`, `t ≥ 6`
and `X ≥ N(1/2 + δ/4; t − 2, t + 2)`:
`log|ζ(1/2 + 2δ + it)| ≤ X log 3 + log 2 + (4M₁)^{1−θ} (4M₃/δ)^θ` with
`M₁ = log(3(ζ(5/4) + 1)) + X log 6`, `M₃ = log(3K(t + 2)) + X log(24/δ)`. -/
lemma log_bound_of_count {δ : ℝ} (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 4) {K : ℝ} (hK : 1 ≤ K)
    (hKb : ∀ s : ℂ, 1 / 2 ≤ s.re → 4 ≤ |s.im| → ‖riemannZeta s‖ ≤ K * |s.im|)
    {t : ℝ} (ht : 6 ≤ t) {X : ℝ}
    (hX : (Nsigma (1 / 2 + δ / 4) (t - 2) (t + 2) : ℝ) ≤ X) :
    Real.log ‖riemannZeta (((1 / 2 + 2 * δ : ℝ) : ℂ) + t * I)‖ ≤
      X * Real.log 3 + Real.log 2 +
        (4 * (Real.log (3 * (RHLindelof.Z (5 / 4) + 1)) + X * Real.log 6)) ^
            (1 - RHLindelof.theta δ) *
          (4 * (Real.log (3 * (K * (t + 2))) + X * Real.log (24 / δ)) / δ) ^
            RHLindelof.theta δ := by
  have hKt : 8 ≤ K * (t + 2) := by nlinarith
  set c : ℂ := 2 + t * I with hc
  set R₀ : ℝ := 3 / 2 - δ / 8 with hR₀
  set R₁ : ℝ := 3 / 2 - δ / 4 with hR₁
  set R₂ : ℝ := 3 / 2 - 3 * δ / 16 with hR₂
  have hX0 : 0 ≤ X := le_trans (Nat.cast_nonneg _) hX
  have hθ0 : 0 ≤ RHLindelof.theta δ := RHLindelof.theta_nonneg hδ
  set θ := RHLindelof.theta δ with hθ
  set Zc : ℝ := RHLindelof.Z (5 / 4) with hZc
  have hZ0 : 0 ≤ Zc := RHLindelof.Z_nonneg _
  have hcre : c.re = 2 := by simp [hc]
  have hcim : c.im = t := by simp [hc]
  have hzre : ∀ z : ℂ, |z.re| ≤ ‖z‖ := Complex.abs_re_le_norm
  have hzim : ∀ z : ℂ, |z.im| ≤ ‖z‖ := Complex.abs_im_le_norm
  have hne1 : ∀ z ∈ closedBall c R₀, z ≠ 1 := fun z hz =>
    ne_one_of_mem_closedBall (by linarith) (by rw [hR₀]; linarith) hz
  have hζan : AnalyticOnNhd ℂ riemannZeta (closedBall c R₀) := analyticOnNhd_zeta hne1
  have hfin : ∀ u ∈ closedBall c R₀, analyticOrderAt riemannZeta u ≠ ⊤ := fun u hu =>
    analyticOrderAt_riemannZeta_ne_top (hne1 u hu)
  obtain ⟨S, g, hS, hgan, hgne, hfac⟩ :=
    factor_zeros (r := R₁) (R := R₀) (by rw [hR₁, hR₀]; linarith) hζan hfin
  set P : ℂ → ℂ := fun z => ∏ u ∈ S, (z - u) ^ zeroMult u with hP
  have hfac' : ∀ z ∈ ball c R₀, riemannZeta z = P z * g z := hfac
  set N : ℝ := ∑ u ∈ S, (zeroMult u : ℝ) with hN
  have hN0 : 0 ≤ N := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  -- facts about the zeros u ∈ S
  have hu : ∀ u ∈ S, riemannZeta u = 0 ∧ ‖u - c‖ ≤ R₁ ∧ 1 / 2 + δ / 4 ≤ u.re ∧ u.re < 1 ∧
      |u.im - t| ≤ R₁ := by
    intro u huS
    obtain ⟨hub, hu0⟩ := hS u huS
    rw [mem_closedBall, dist_eq_norm] at hub
    have hr := (abs_le.mp ((hzre (u - c)).trans hub)).1
    have hi := (hzim (u - c)).trans hub
    simp only [sub_re, sub_im, hcre, hcim] at hr hi
    refine ⟨hu0, hub, by rw [hR₁] at hr; linarith, ?_, hi⟩
    by_contra h1
    exact riemannZeta_ne_zero_of_one_le_re (not_lt.mp h1) hu0
  have hcu : ∀ u ∈ S, 1 ≤ ‖c - u‖ ∧ ‖c - u‖ ≤ 3 / 2 := by
    intro u huS
    obtain ⟨-, hub, -, hre1, -⟩ := hu u huS
    constructor
    · have := hzre (c - u)
      simp only [sub_re, hcre] at this
      rw [abs_of_pos (by linarith)] at this
      linarith
    · rw [norm_sub_rev]; rw [hR₁] at hub; linarith
  -- N ≤ X
  have hNX : N ≤ X := by
    refine le_trans ?_ hX
    set W : Set ℂ := zerosIn (t - 2) (t + 2) ∩ {ρ | 1 / 2 + δ / 4 ≤ ρ.re}
    have hW : W.Finite := (zerosIn_finite _ _).subset inter_subset_left
    rw [Nsigma, finsum_mem_eq_finite_toFinset_sum _ hW]
    push_cast
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun u huS => ?_) fun _ _ _ => Nat.cast_nonneg _
    obtain ⟨h0, -, hre, hre1, him⟩ := hu u huS
    rw [Set.Finite.mem_toFinset]
    refine ⟨⟨⟨h0, by linarith, hre1⟩, ?_, ?_⟩, hre⟩
    · have := (abs_le.mp him).1; rw [hR₁] at this; linarith
    · have := (abs_le.mp him).2; rw [hR₁] at this; linarith
  -- log bounds for P
  have hlogP_lo : ∀ z : ℂ, ∀ a : ℝ, 0 < a → a ≤ 1 → (∀ u ∈ S, a ≤ ‖z - u‖) →
      X * Real.log a ≤ Real.log ‖P z‖ := by
    intro z a ha ha1 hza
    have hzu : ∀ u ∈ S, z ≠ u := fun u huS h => by
      have := hza u huS; rw [h, sub_self, norm_zero] at this; linarith
    rw [hP, log_norm_prod S zeroMult hzu]
    have hla : Real.log a ≤ 0 := Real.log_nonpos ha.le ha1
    calc X * Real.log a ≤ N * Real.log a := mul_le_mul_of_nonpos_right hNX hla
      _ = ∑ u ∈ S, (zeroMult u : ℝ) * Real.log a := by rw [hN, Finset.sum_mul]
      _ ≤ _ := Finset.sum_le_sum fun u huS =>
          mul_le_mul_of_nonneg_left (Real.log_le_log ha (hza u huS)) (Nat.cast_nonneg _)
  have hlogP_hi : ∀ z : ℂ, ∀ b : ℝ, 1 ≤ b → (∀ u ∈ S, z ≠ u ∧ ‖z - u‖ ≤ b) →
      Real.log ‖P z‖ ≤ X * Real.log b := by
    intro z b hb hzb
    rw [hP, log_norm_prod S zeroMult fun u huS => (hzb u huS).1]
    have hlb : 0 ≤ Real.log b := Real.log_nonneg hb
    calc ∑ u ∈ S, (zeroMult u : ℝ) * Real.log ‖z - u‖
        ≤ ∑ u ∈ S, (zeroMult u : ℝ) * Real.log b := Finset.sum_le_sum fun u huS =>
          mul_le_mul_of_nonneg_left (Real.log_le_log (norm_pos_iff.mpr
            (sub_ne_zero.mpr (hzb u huS).1)) (hzb u huS).2) (Nat.cast_nonneg _)
      _ = N * Real.log b := by rw [hN, Finset.sum_mul]
      _ ≤ X * Real.log b := mul_le_mul_of_nonneg_right hNX hlb
  -- bound for g on |z − c| ≤ R₂ (maximum principle)
  set Mg : ℝ := K * (t + 2) * Real.exp (X * Real.log (16 / δ)) with hMg
  have hgsphere : ∀ z ∈ sphere c R₂, ‖g z‖ ≤ Mg := by
    intro z hz
    rw [mem_sphere, dist_eq_norm] at hz
    have hzb : z ∈ ball c R₀ := by
      rw [mem_ball, dist_eq_norm, hz, hR₂, hR₀]; linarith
    have hfar : ∀ u ∈ S, δ / 16 ≤ ‖z - u‖ := by
      intro u huS
      have h1 := (hu u huS).2.1
      have h2 : ‖z - c‖ ≤ ‖z - u‖ + ‖u - c‖ := by
        calc ‖z - c‖ = ‖(z - u) + (u - c)‖ := by ring_nf
          _ ≤ _ := norm_add_le _ _
      rw [hz, hR₂] at h2; rw [hR₁] at h1; linarith
    have hPlo := hlogP_lo z (δ / 16) (by positivity) (by linarith) hfar
    have hPne : P z ≠ 0 := by
      rw [hP, Finset.prod_ne_zero_iff]
      intro u huS
      refine pow_ne_zero _ (sub_ne_zero.mpr fun h => ?_)
      have := hfar u huS; rw [h, sub_self, norm_zero] at this; linarith
    have hPpos : 0 < ‖P z‖ := norm_pos_iff.mpr hPne
    have hPge : Real.exp (X * Real.log (δ / 16)) ≤ ‖P z‖ := by
      rw [← Real.exp_log hPpos]; exact Real.exp_le_exp.mpr hPlo
    have hζz : ‖riemannZeta z‖ ≤ K * (t + 2) := by
      have hre : 1 / 2 ≤ z.re := by
        have := (abs_le.mp ((hzre (z - c)).trans hz.le)).1
        simp only [sub_re, hcre] at this; rw [hR₂] at this; linarith
      have hi := abs_le.mp ((hzim (z - c)).trans hz.le)
      simp only [sub_im, hcim] at hi
      rw [hR₂] at hi
      have habs : |z.im| = z.im := abs_of_pos (by linarith)
      have := hKb z hre (by rw [habs]; linarith)
      rw [habs] at this
      refine this.trans (mul_le_mul_of_nonneg_left (by linarith) (by linarith))
    have hgz : ‖g z‖ = ‖riemannZeta z‖ / ‖P z‖ := by
      rw [hfac' z hzb, norm_mul, mul_div_cancel_left₀ _ hPpos.ne']
    rw [hgz, div_le_iff₀ hPpos, hMg]
    have hlog16 : Real.log (16 / δ) = -Real.log (δ / 16) := by
      rw [← Real.log_inv, inv_div]
    have he : Real.exp (X * Real.log (16 / δ)) * Real.exp (X * Real.log (δ / 16)) = 1 := by
      rw [← Real.exp_add, hlog16]; simp
    calc ‖riemannZeta z‖ ≤ K * (t + 2) := hζz
      _ = K * (t + 2) * Real.exp (X * Real.log (16 / δ)) * Real.exp (X * Real.log (δ / 16)) := by
          rw [mul_assoc, he, mul_one]
      _ ≤ K * (t + 2) * Real.exp (X * Real.log (16 / δ)) * ‖P z‖ := by
          gcongr
  have hgmax : ∀ z ∈ closedBall c R₂, ‖g z‖ ≤ Mg := by
    intro z hz
    have hR₂0 : 0 < R₂ := by rw [hR₂]; linarith
    have hd : DiffContOnCl ℂ g (ball c R₂) := by
      refine DifferentiableOn.diffContOnCl ?_
      rw [closure_ball c hR₂0.ne']
      intro w hw
      refine (hgan w ?_).differentiableAt.differentiableWithinAt
      exact closedBall_subset_ball (by rw [hR₂, hR₀]; linarith) hw
    refine Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hd ?_ ?_
    · intro w hw
      rw [frontier_ball c hR₂0.ne'] at hw
      exact hgsphere w hw
    · rw [closure_ball c hR₂0.ne']; exact hz
  -- the function G(w) = g(c + w) and its logarithm J
  set G : ℂ → ℂ := fun w => g (c + w) with hG
  have hR₁1 : 1 < R₁ := by rw [hR₁]; linarith
  have hGan : AnalyticOnNhd ℂ G (closedBall 0 R₁) := by
    intro w hw
    have hw' : c + w ∈ ball c R₀ := by
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left]
      have := mem_closedBall_zero_iff.mp hw
      rw [hR₁] at this; rw [hR₀]; linarith
    exact (hgan (c + w) hw').comp (analyticAt_const.add analyticAt_id)
  have hcw : ∀ w : ℂ, ‖w‖ ≤ R₁ → c + w ∈ closedBall c R₁ := by
    intro w hw; rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left]; exact hw
  have hGne : ∀ w ∈ closedBall (0 : ℂ) R₁, G w ≠ 0 := fun w hw =>
    hgne (c + w) (hcw w (mem_closedBall_zero_iff.mp hw))
  obtain ⟨J, hJan, hJ0, -, hJre⟩ := LogOfAnalyticFunction (r := 1) one_pos hR₁1 hGan hGne
  have hJd : DifferentiableOn ℂ J (ball 0 R₁) := hJan.differentiableOn
  -- G(0) = g(c)
  have hcb : c ∈ ball c R₀ := mem_ball_self (by rw [hR₀]; linarith)
  have hζc_lo : 1 / 3 ≤ ‖riemannZeta c‖ := RHLindelof.norm_zeta_ge (by rw [hcre])
  have hζc_hi : ‖riemannZeta c‖ ≤ 2 := by
    have h1 := RHLindelof.norm_zeta_sub_one_le (s := c) (by rw [hcre])
    have hpi : Real.pi ^ 2 < 10 := by nlinarith [Real.pi_lt_d2, Real.pi_pos]
    have h2 := norm_le_norm_sub_add (riemannZeta c) 1
    rw [norm_one] at h2
    linarith
  have hcS : ∀ u ∈ S, c ≠ u := fun u huS h => by
    have := (hcu u huS).1; rw [h, sub_self, norm_zero] at this; linarith
  have hPc_lo : 0 ≤ Real.log ‖P c‖ := by
    have := hlogP_lo c 1 one_pos le_rfl fun u huS => (hcu u huS).1
    rwa [Real.log_one, mul_zero] at this
  have hPc_hi : Real.log ‖P c‖ ≤ X * Real.log (3 / 2) :=
    hlogP_hi c (3 / 2) (by norm_num) fun u huS => ⟨hcS u huS, (hcu u huS).2⟩
  have hPcne : P c ≠ 0 := by
    rw [hP, Finset.prod_ne_zero_iff]
    exact fun u huS => pow_ne_zero _ (sub_ne_zero.mpr (hcS u huS))
  have hG0 : G 0 = g c := by simp [hG]
  have hG0ne : g c ≠ 0 := hgne c (mem_closedBall_self (by rw [hR₁]; linarith))
  have hlogg : ∀ z ∈ ball c R₀, riemannZeta z ≠ 0 →
      Real.log ‖g z‖ = Real.log ‖riemannZeta z‖ - Real.log ‖P z‖ := by
    intro z hz h0
    rw [hfac' z hz] at h0 ⊢
    rw [norm_mul, Real.log_mul (norm_ne_zero_iff.mpr (left_ne_zero_of_mul h0))
      (norm_ne_zero_iff.mpr (right_ne_zero_of_mul h0))]
    ring
  have hζc0 : riemannZeta c ≠ 0 := by
    intro h; rw [h, norm_zero] at hζc_lo; norm_num at hζc_lo
  have hgc_lo : Real.log (1 / 3) - X * Real.log (3 / 2) ≤ Real.log ‖g c‖ := by
    rw [hlogg c hcb hζc0]
    have := Real.log_le_log (by norm_num) hζc_lo
    linarith
  have hgc_hi : Real.log ‖g c‖ ≤ Real.log 2 := by
    rw [hlogg c hcb hζc0]
    have := Real.log_le_log (by linarith) hζc_hi
    linarith
  have hReJ : ∀ w ∈ ball (0 : ℂ) R₁, (J w).re = Real.log ‖G w‖ - Real.log ‖g c‖ := by
    intro w hw; rw [← hJre w hw, hG0]
  have hlog13 : Real.log (1 / 3) = -Real.log 3 := by rw [one_div, Real.log_inv]
  -- inner circle
  set M₁ : ℝ := Real.log (3 * (Zc + 1)) + X * Real.log 6 with hM₁
  have hM₁pos : 0 < M₁ := by
    have h1 : 0 < Real.log (3 * (Zc + 1)) := Real.log_pos (by linarith)
    have h2 : 0 ≤ X * Real.log 6 := mul_nonneg hX0 (Real.log_nonneg (by norm_num))
    linarith
  have hmaps₁ : ∀ w ∈ ball (0 : ℂ) (3 / 4), (J w).re ≤ M₁ := by
    intro w hw
    have hw' : ‖w‖ < 3 / 4 := mem_ball_zero_iff.mp hw
    have hwR : w ∈ ball (0 : ℂ) R₁ := mem_ball_zero_iff.mpr (by rw [hR₁]; linarith)
    have hcwb : c + w ∈ ball c R₀ := by
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left]; rw [hR₀]; linarith
    have hre : 5 / 4 ≤ (c + w).re := by
      have := (abs_le.mp ((hzre w).trans hw'.le)).1
      simp only [add_re, hcre]; linarith
    have hζw : ‖riemannZeta (c + w)‖ ≤ Zc + 1 :=
      (RHLindelof.norm_zeta_le_of_re (σ₀ := 5 / 4) (by norm_num) hre).trans
        (le_add_of_nonneg_right zero_le_one)
    have hζw0 : riemannZeta (c + w) ≠ 0 :=
      riemannZeta_ne_zero_of_one_le_re (by linarith)
    have hfar : ∀ u ∈ S, 1 / 4 ≤ ‖c + w - u‖ := by
      intro u huS
      have h1 := (hcu u huS).1
      have : ‖c - u‖ ≤ ‖c + w - u‖ + ‖w‖ := by
        calc ‖c - u‖ = ‖(c + w - u) + (-w)‖ := by ring_nf
          _ ≤ ‖c + w - u‖ + ‖-w‖ := norm_add_le _ _
          _ = _ := by rw [norm_neg]
      linarith
    have hPw := hlogP_lo (c + w) (1 / 4) (by norm_num) (by norm_num) hfar
    rw [hReJ w hwR]
    show Real.log ‖g (c + w)‖ - Real.log ‖g c‖ ≤ M₁
    rw [hlogg (c + w) hcwb hζw0]
    have hl1 : Real.log ‖riemannZeta (c + w)‖ ≤ Real.log (Zc + 1) :=
      Real.log_le_log (norm_pos_iff.mpr hζw0) hζw
    have e1 : Real.log (1 / 4) = -Real.log 4 := by rw [one_div, Real.log_inv]
    have e2 : Real.log (3 * (Zc + 1)) = Real.log 3 + Real.log (Zc + 1) :=
      Real.log_mul (by norm_num) (by linarith)
    have e3 : Real.log 6 = Real.log 4 + Real.log (3 / 2) := by
      rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
    rw [hM₁, e2, e3]
    rw [e1] at hPw
    rw [hlog13] at hgc_lo
    nlinarith
  have hinner : ∀ z : ℂ, ‖z‖ ≤ 1 / 2 → ‖J z‖ ≤ 4 * M₁ := by
    intro z hz
    have := RHLindelof.bc_bound (J := J) (R := 3 / 4) (r := 1 / 2) hM₁pos
      (hJd.mono (ball_subset_ball (by rw [hR₁]; linarith))) hmaps₁ hJ0 (by norm_num)
      (by norm_num) hz
    have e : 2 * M₁ * (1 / 2) / (3 / 4 - 1 / 2) = 4 * M₁ := by ring
    linarith
  -- outer circle
  set M₃ : ℝ := Real.log (3 * (K * (t + 2))) + X * Real.log (24 / δ) with hM₃
  have hM₃pos : 0 < M₃ := by
    have h1 : 0 < Real.log (3 * (K * (t + 2))) := Real.log_pos (by linarith)
    have h2 : 0 ≤ X * Real.log (24 / δ) :=
      mul_nonneg hX0 (Real.log_nonneg (by rw [le_div_iff₀ hδ0]; linarith))
    linarith
  have hmaps₃ : ∀ w ∈ ball (0 : ℂ) R₁, (J w).re ≤ M₃ := by
    intro w hw
    have hw' : ‖w‖ < R₁ := mem_ball_zero_iff.mp hw
    rw [hReJ w hw]
    show Real.log ‖g (c + w)‖ - Real.log ‖g c‖ ≤ M₃
    have hcw2 : c + w ∈ closedBall c R₂ := by
      rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left]; rw [hR₁] at hw'; rw [hR₂]; linarith
    have hgw := hgmax (c + w) hcw2
    have hgw0 : g (c + w) ≠ 0 := hgne (c + w) (hcw w hw'.le)
    have hMg0 : 0 < Mg := by rw [hMg]; have : 0 < K * (t + 2) := by linarith
                             positivity
    have hl : Real.log ‖g (c + w)‖ ≤ Real.log Mg :=
      Real.log_le_log (norm_pos_iff.mpr hgw0) hgw
    have eMg : Real.log Mg = Real.log (K * (t + 2)) + X * Real.log (16 / δ) := by
      rw [hMg, Real.log_mul (by linarith) (Real.exp_pos _).ne', Real.log_exp]
    have e2 : Real.log (3 * (K * (t + 2))) = Real.log 3 + Real.log (K * (t + 2)) :=
      Real.log_mul (by norm_num) (by linarith)
    have e3 : Real.log (24 / δ) = Real.log (16 / δ) + Real.log (3 / 2) := by
      rw [← Real.log_mul (by positivity) (by norm_num)]; congr 1; field_simp; norm_num
    rw [hM₃, e2, e3]
    rw [hlog13] at hgc_lo
    nlinarith
  have houter : ∀ z : ℂ, ‖z‖ ≤ 3 / 2 - δ → ‖J z‖ ≤ 4 * M₃ / δ := by
    intro z hz
    have := RHLindelof.bc_bound (J := J) hM₃pos hJd hmaps₃ hJ0 (by linarith)
      (by rw [hR₁]; linarith) hz
    refine this.trans ?_
    rw [hR₁, div_le_div_iff₀ (by linarith) hδ0]
    nlinarith [mul_pos hM₃pos (mul_pos hδ0 hδ0)]
  -- three circles at z = −(3/2 − 2δ)
  set z₂ : ℂ := -(((3 / 2 - 2 * δ : ℝ)) : ℂ) with hz₂
  have hr2 : ‖z₂‖ = 3 / 2 - 2 * δ := by
    rw [hz₂, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
  have h3c := RHLindelof.three_circles (J := J) (R := R₁) (r₁ := 1 / 2) (r₂ := 3 / 2 - 2 * δ)
    (r₃ := 3 / 2 - δ) (a := 4 * M₁) (b := 4 * M₃ / δ) (by norm_num) (by linarith) (by linarith)
    (by linarith) (by rw [hR₁]; linarith) hJd (fun z hz => hinner z hz.le)
    (fun z hz => houter z hz.le) hr2
  have hθeq : (Real.log (3 / 2 - 2 * δ) - Real.log (1 / 2)) /
      (Real.log (3 / 2 - δ) - Real.log (1 / 2)) = θ := rfl
  rw [hθeq] at h3c
  have hcz : c + z₂ = ((1 / 2 + 2 * δ : ℝ) : ℂ) + t * I := by
    rw [hc, hz₂]; push_cast; ring
  rw [← hcz]
  have hrhs0 : 0 ≤ (4 * M₁) ^ (1 - θ) * (4 * M₃ / δ) ^ θ := by positivity
  have hX3 : 0 ≤ X * Real.log 3 := mul_nonneg hX0 (Real.log_nonneg (by norm_num))
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  by_cases h0 : riemannZeta (c + z₂) = 0
  · rw [h0, norm_zero, Real.log_zero]; linarith
  have hz2b : z₂ ∈ ball (0 : ℂ) R₁ := mem_ball_zero_iff.mpr (by rw [hr2, hR₁]; linarith)
  have hcz2b : c + z₂ ∈ ball c R₀ := by
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, hr2, hR₀]; linarith
  have hPz2 : Real.log ‖P (c + z₂)‖ ≤ X * Real.log 3 := by
    refine hlogP_hi (c + z₂) 3 (by norm_num) fun u huS => ⟨fun h => ?_, ?_⟩
    · rw [h, (hu u huS).1] at h0; exact h0 rfl
    · have h1 := (hcu u huS).2
      calc ‖c + z₂ - u‖ = ‖(c - u) + z₂‖ := by ring_nf
        _ ≤ ‖c - u‖ + ‖z₂‖ := norm_add_le _ _
        _ ≤ 3 := by rw [hr2]; linarith
  have hgz2 : Real.log ‖g (c + z₂)‖ ≤ ‖J z₂‖ + Real.log 2 := by
    have h1 := hReJ z₂ hz2b
    have h2 : (J z₂).re ≤ ‖J z₂‖ := Complex.re_le_norm _
    simp only [hG] at h1
    linarith
  rw [show riemannZeta (c + z₂) = riemannZeta (c + z₂) from rfl]
  have hsplit := hlogg (c + z₂) hcz2b h0
  linarith

end LeanClassics.Backlund
