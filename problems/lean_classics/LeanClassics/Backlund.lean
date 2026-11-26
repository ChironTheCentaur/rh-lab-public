import LeanClassics.BacklundLower

/-!
# Backlund's criterion (1918): the Lindelöf hypothesis ⇔ few zeros in unit windows

`lindelof_iff_backlundCount`: `|ζ(1/2 + it)| ≪_ε |t|^ε` for every `ε > 0` if and only if
`N(σ; T, T + 1) = o(log T)` for every `σ > 1/2`, where `N(σ; T₁, T₂)` (`Density.Nsigma`) counts
the zeros `ρ` of `ζ` with `0 < Re ρ < 1`, `T₁ < Im ρ ≤ T₂`, `Re ρ ≥ σ`, with multiplicity.
(Titchmarsh, The Theory of the Riemann Zeta-Function, 2nd ed., §13.5; Backlund 1918.)

`⇒` is `BacklundUpper.backlundCount_of_lindelof`. `⇐`: `BacklundLower.log_bound_of_count` with
`N(1/2 + δ/4; t − 2, t + 2) ≤ η log t` (four unit windows) gives `|ζ(1/2 + 2δ + it)| ≤ t^ε` for
large `t` (`zeta_line_bound_of_count`), and the Phragmén–Lindelöf step of
`RHLindelof.lindelof_of_riemannHypothesis` is repeated with that line bound in place of RH's.
-/

open Complex Real Set Filter Metric Asymptotics Topology
open Zeta23 LeanClassics.Density

noncomputable section

namespace LeanClassics.Backlund

/-- Four unit windows: `N(σ; T, T + 1) = o(log T)` gives `N(σ; t − 2, t + 2) ≤ 8η log t` for large
`t`. -/
lemma Nsigma_four {σ : ℝ} (hB : (fun T : ℝ => (Nsigma σ T (T + 1) : ℝ)) =o[atTop] Real.log)
    {η : ℝ} (hη : 0 < η) : ∃ T₀ : ℝ, ∀ t : ℝ, T₀ ≤ t →
      (Nsigma σ (t - 2) (t + 2) : ℝ) ≤ 8 * η * Real.log t := by
  obtain ⟨T₁, hT₁⟩ := eventually_atTop.mp ((isLittleO_iff.mp hB) hη)
  refine ⟨max (T₁ + 2) 4, fun t ht => ?_⟩
  have htT : T₁ + 2 ≤ t := le_trans (le_max_left _ _) ht
  have ht4 : 4 ≤ t := le_trans (le_max_right _ _) ht
  have hw : ∀ a : ℝ, t - 2 ≤ a → a ≤ t + 1 →
      (Nsigma σ a (a + 1) : ℝ) ≤ 2 * η * Real.log t := by
    intro a ha1 ha2
    have h := hT₁ a (by linarith)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity),
      abs_of_nonneg (Real.log_nonneg (by linarith))] at h
    refine h.trans ?_
    have hl : Real.log a ≤ 2 * Real.log t := by
      rw [show 2 * Real.log t = Real.log (t * t) by
        rw [Real.log_mul (by linarith) (by linarith)]; ring]
      exact Real.log_le_log (by linarith) (by nlinarith)
    nlinarith
  have e : t + 2 = t - 2 + 1 + 1 + 1 + 1 := by ring
  rw [e, Nsigma_add (b := t - 2 + 1 + 1 + 1) (by linarith) (by linarith),
    Nsigma_add (b := t - 2 + 1 + 1) (by linarith) (by linarith),
    Nsigma_add (b := t - 2 + 1) (by linarith) (by linarith)]
  push_cast
  have h1 := hw (t - 2) le_rfl (by linarith)
  have h2 := hw (t - 2 + 1) (by linarith) (by linarith)
  have h3 := hw (t - 2 + 1 + 1) (by linarith) (by linarith)
  have h4 := hw (t - 2 + 1 + 1 + 1) (by linarith) (by linarith)
  linarith

lemma aux_K {K t : ℝ} (hK : 1 ≤ K) (ht6 : 6 ≤ t) (htK : 6 * K ≤ t) :
    1 ≤ 3 * (K * (t + 2)) ∧ 3 * (K * (t + 2)) ≤ t * t := by
  constructor <;> nlinarith

set_option maxHeartbeats 1000000 in
/-- **The line bound from the zero count.** Under `BacklundCount`, for `0 < δ ≤ 1/4` and
`ε > 0`: `|ζ(1/2 + 2δ + it)| ≤ 2 t^ε` for all large `t`. -/
lemma zeta_line_bound_of_count (hB : BacklundCount) {δ : ℝ} (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 4)
    {ε : ℝ} (hε : 0 < ε) : ∃ T : ℝ, 6 ≤ T ∧ ∀ t : ℝ, T ≤ t →
      ‖riemannZeta (((1 / 2 + 2 * δ : ℝ) : ℂ) + t * I)‖ ≤ 2 * t ^ ε := by
  obtain ⟨K, hK, hKb⟩ := RHLindelof.norm_zeta_le_lin
  have hθ0 : 0 ≤ RHLindelof.theta δ := RHLindelof.theta_nonneg hδ
  have hθ1 : RHLindelof.theta δ < 1 := RHLindelof.theta_lt_one hδ0 hδ
  set θ := RHLindelof.theta δ with hθ
  set a : ℝ := Real.log (3 * (RHLindelof.Z (5 / 4) + 1)) with ha
  have ha0 : 0 < a := Real.log_pos (by linarith [RHLindelof.Z_nonneg (5 / 4)])
  have hl6 : 0 < Real.log 6 := Real.log_pos (by norm_num)
  have hl3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hl24 : 0 ≤ Real.log (24 / δ) := Real.log_nonneg (by rw [le_div_iff₀ hδ0]; linarith)
  set A' : ℝ := 4 * (2 + Real.log (24 / δ)) / δ with hA'
  have hA'0 : 0 < A' := by positivity
  set q : ℝ := ε / (2 * (A' ^ θ + 1)) with hq
  have hq0 : 0 < q := by positivity
  set η' : ℝ := min 1 (min (ε / (4 * (Real.log 3 + 1)))
    (q ^ (1 - θ)⁻¹ / (8 * Real.log 6))) with hη'
  have hη'0 : 0 < η' := lt_min one_pos (lt_min (by positivity)
    (div_pos (Real.rpow_pos_of_pos hq0 _) (by positivity)))
  have hη'1 : η' ≤ 1 := min_le_left _ _
  have hη'2 : η' ≤ ε / (4 * (Real.log 3 + 1)) := (min_le_right _ _).trans (min_le_left _ _)
  have hη'3 : η' ≤ q ^ (1 - θ)⁻¹ / (8 * Real.log 6) := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨T₀, hT₀⟩ := Nsigma_four (hB (1 / 2 + δ / 4) (by linarith)) (η := η' / 8) (by positivity)
  obtain ⟨T₁, hT₁⟩ := eventually_atTop.mp (Real.tendsto_log_atTop.eventually_ge_atTop
    (max (a / (Real.log 6 * η')) (4 * Real.log 2 / ε)))
  refine ⟨max (max T₀ T₁) (max 6 (6 * K)), le_trans (le_max_left _ _) (le_max_right _ _),
    fun t ht => ?_⟩
  have htT₀ : T₀ ≤ t := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) ht
  have htT₁ : T₁ ≤ t := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) ht
  have ht6 : 6 ≤ t := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) ht
  have htK : 6 * K ≤ t := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) ht
  have hlt : 0 < Real.log t := Real.log_pos (by linarith)
  obtain ⟨hK1, hKt⟩ := aux_K hK ht6 htK
  have hlog := hT₁ t htT₁
  have hla : a ≤ Real.log 6 * η' * Real.log t := by
    have := (le_max_left _ _).trans hlog
    rw [div_le_iff₀ (by positivity)] at this; linarith
  have hl2 : 4 * Real.log 2 ≤ ε * Real.log t := by
    have := (le_max_right _ _).trans hlog
    rw [div_le_iff₀ hε] at this; linarith
  set X : ℝ := η' * Real.log t with hX
  have hcount : (Nsigma (1 / 2 + δ / 4) (t - 2) (t + 2) : ℝ) ≤ X := by
    have := hT₀ t htT₀; rw [hX]; linarith
  have hmain := log_bound_of_count hδ0 hδ hK hKb ht6 hcount
  rw [← ha, ← hθ] at hmain
  -- the two three-circles inputs, in units of log t
  have h4M₁ : 4 * (a + X * Real.log 6) ≤ 8 * Real.log 6 * η' * Real.log t := by
    rw [hX]; nlinarith
  have hl3K : Real.log (3 * (K * (t + 2))) ≤ 2 * Real.log t := by
    rw [show 2 * Real.log t = Real.log (t * t) by
      rw [Real.log_mul (by linarith) (by linarith)]; ring]
    exact Real.log_le_log (by linarith) hKt
  have h4M₃ : 4 * (Real.log (3 * (K * (t + 2))) + X * Real.log (24 / δ)) / δ ≤
      A' * Real.log t := by
    rw [hA', div_mul_eq_mul_div, div_le_div_iff_of_pos_right hδ0, hX]
    have : η' * Real.log t * Real.log (24 / δ) ≤ Real.log t * Real.log (24 / δ) := by
      have := mul_le_mul_of_nonneg_right hη'1 hlt.le
      nlinarith
    nlinarith
  have hM₁0 : 0 ≤ 4 * (a + X * Real.log 6) := by
    have : 0 ≤ X := by positivity
    positivity
  have hM₃0 : 0 ≤ 4 * (Real.log (3 * (K * (t + 2))) + X * Real.log (24 / δ)) / δ := by
    have : 0 ≤ Real.log (3 * (K * (t + 2))) := Real.log_nonneg hK1
    have : 0 ≤ X := by positivity
    positivity
  have hBq : (8 * Real.log 6 * η') ^ (1 - θ) ≤ q := by
    have h1 : 8 * Real.log 6 * η' ≤ q ^ (1 - θ)⁻¹ := by
      rw [le_div_iff₀ (by positivity)] at hη'3; linarith
    calc (8 * Real.log 6 * η') ^ (1 - θ) ≤ (q ^ (1 - θ)⁻¹) ^ (1 - θ) :=
          Real.rpow_le_rpow (by positivity) h1 (by linarith)
      _ = q := Real.rpow_inv_rpow hq0.le (by linarith)
  have hqA : q * A' ^ θ ≤ ε / 2 := by
    have h0 : 0 ≤ A' ^ θ := by positivity
    have e : q * A' ^ θ = ε / 2 * (A' ^ θ / (A' ^ θ + 1)) := by rw [hq]; field_simp
    have h1 : A' ^ θ / (A' ^ θ + 1) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
    rw [e]
    calc ε / 2 * (A' ^ θ / (A' ^ θ + 1)) ≤ ε / 2 * 1 :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = ε / 2 := mul_one _
  have hprod : (4 * (a + X * Real.log 6)) ^ (1 - θ) *
      (4 * (Real.log (3 * (K * (t + 2))) + X * Real.log (24 / δ)) / δ) ^ θ ≤
      ε / 2 * Real.log t := by
    calc (4 * (a + X * Real.log 6)) ^ (1 - θ) *
          (4 * (Real.log (3 * (K * (t + 2))) + X * Real.log (24 / δ)) / δ) ^ θ
        ≤ (8 * Real.log 6 * η' * Real.log t) ^ (1 - θ) * (A' * Real.log t) ^ θ := by
          gcongr
      _ = (8 * Real.log 6 * η') ^ (1 - θ) * A' ^ θ *
            (Real.log t ^ (1 - θ) * Real.log t ^ θ) := by
          rw [Real.mul_rpow (by positivity) hlt.le, Real.mul_rpow hA'0.le hlt.le]; ring
      _ = (8 * Real.log 6 * η') ^ (1 - θ) * A' ^ θ * Real.log t := by
          rw [← Real.rpow_add hlt]; simp
      _ ≤ q * A' ^ θ * Real.log t :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hBq (by positivity)) hlt.le
      _ ≤ ε / 2 * Real.log t := mul_le_mul_of_nonneg_right hqA hlt.le
  have hX3 : X * Real.log 3 ≤ ε / 4 * Real.log t := by
    rw [hX]
    have h1 : η' * Real.log 3 ≤ ε / 4 := by
      rw [le_div_iff₀ (by positivity)] at hη'2
      nlinarith
    nlinarith
  have hfin : Real.log ‖riemannZeta (((1 / 2 + 2 * δ : ℝ) : ℂ) + t * I)‖ ≤ ε * Real.log t := by
    linarith
  have htε : 0 < t ^ ε := by positivity
  rcases eq_or_ne (riemannZeta (((1 / 2 + 2 * δ : ℝ) : ℂ) + t * I)) 0 with h0 | h0
  · rw [h0, norm_zero]; linarith
  have hpos : 0 < ‖riemannZeta (((1 / 2 + 2 * δ : ℝ) : ℂ) + t * I)‖ := norm_pos_iff.mpr h0
  calc ‖riemannZeta (((1 / 2 + 2 * δ : ℝ) : ℂ) + t * I)‖
      = Real.exp (Real.log ‖riemannZeta (((1 / 2 + 2 * δ : ℝ) : ℂ) + t * I)‖) :=
        (Real.exp_log hpos).symm
    _ ≤ Real.exp (ε * Real.log t) := Real.exp_le_exp.mpr hfin
    _ = t ^ ε := by rw [Real.rpow_def_of_pos (by linarith), mul_comm ε]
    _ ≤ 2 * t ^ ε := by linarith

/-- The bound on the whole line Re s = 1/2 + 2δ, for F(s) = (s − 1)ζ(s), from the zero count
(`RHLindelof.F_line_b` with `zeta_line_bound_of_count` in place of RH). -/
lemma F_line_count (hB : BacklundCount) {δ : ℝ} (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 4)
    {ε : ℝ} (hε : 0 < ε) : ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ,
      ‖Lindelof.F (((1 / 2 + 2 * δ : ℝ) : ℂ) + t * I)‖ ≤
        C * (1 + |t|) ^ (1 + ε) * Real.log (|t| + 3) := by
  obtain ⟨T, hT6, hT⟩ := zeta_line_bound_of_count hB hδ0 hδ hε
  set b : ℝ := 1 / 2 + 2 * δ with hb
  obtain ⟨Mc, hMc⟩ := (isCompact_Icc (a := -T) (b := T)).exists_bound_of_continuousOn
    (f := fun t : ℝ => Lindelof.F (b + t * I)) (Lindelof.F_continuous.comp (by fun_prop)).continuousOn
  have hC0 : 0 ≤ max Mc 2 := le_trans (by norm_num) (le_max_right _ _)
  refine ⟨max Mc 2, hC0, fun t => ?_⟩
  have hl := Lindelof.log_ge_one (t := t)
  have h1t : (1 : ℝ) ≤ 1 + |t| := le_add_of_nonneg_right (abs_nonneg t)
  have hp : 1 ≤ (1 + |t|) ^ (1 + ε) := Real.one_le_rpow h1t (by linarith)
  rcases le_or_gt |t| T with htT | htT
  · have := hMc t (abs_le.mp htT)
    calc ‖Lindelof.F (b + t * I)‖ ≤ max Mc 2 := this.trans (le_max_left _ _)
      _ = max Mc 2 * 1 * 1 := by ring
      _ ≤ _ := by gcongr
  have ht0 : 0 < |t| := by linarith
  have hζ : ‖riemannZeta (b + t * I)‖ ≤ 2 * |t| ^ ε := by
    rcases le_or_gt 0 t with h0 | h0
    · rw [abs_of_nonneg h0] at htT ⊢; exact hT t htT.le
    · rw [abs_of_neg h0] at htT ⊢
      have := hT (-t) htT.le
      have hconj : (starRingEnd ℂ) ((b : ℂ) + ((-t : ℝ) : ℂ) * I) = (b : ℂ) + t * I := by
        apply Complex.ext <;> simp
      rw [← hconj, _root_.riemannZeta_conj, Complex.norm_conj]
      exact this
  have hne : (b : ℂ) + t * I ≠ 1 := by
    intro h; have := congrArg Complex.im h; simp at this; rw [this] at ht0; simp at ht0
  rw [Lindelof.F_eq hne, norm_mul]
  have hn1 : ‖(b : ℂ) + t * I - 1‖ ≤ 1 + |t| := by
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    have hre : ((b : ℂ) + t * I - 1).re = b - 1 := by simp
    have him : ((b : ℂ) + t * I - 1).im = t := by simp
    rw [hre, him]
    have : |b - 1| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
    linarith
  have hpow : |t| ^ ε ≤ (1 + |t|) ^ ε := Real.rpow_le_rpow ht0.le (by linarith) hε.le
  calc ‖(b : ℂ) + t * I - 1‖ * ‖riemannZeta (b + t * I)‖
      ≤ (1 + |t|) * (2 * (1 + |t|) ^ ε) :=
        mul_le_mul hn1 (hζ.trans (by gcongr)) (norm_nonneg _) (by positivity)
    _ = 2 * (1 + |t|) ^ (1 + ε) := by rw [Real.rpow_add (by positivity), Real.rpow_one]; ring
    _ = 2 * (1 + |t|) ^ (1 + ε) * 1 := by ring
    _ ≤ max Mc 2 * (1 + |t|) ^ (1 + ε) * Real.log (|t| + 3) := by
        gcongr
        exact le_max_right _ _

/-! ### Phragmén–Lindelöf on the strip 0 ≤ Re s ≤ b -/


/-- **Backlund (1918): `N(σ; T, T + 1) = o(log T)` for every `σ > 1/2` implies the Lindelöf
hypothesis.** The proof is `RHLindelof.lindelof_of_riemannHypothesis` with `F_line_count` in place
of `RHLindelof.F_line_b`. -/
theorem lindelof_of_backlundCount (hB : BacklundCount) : LindelofHyp := by
  intro ε₀ hε₀
  set ε : ℝ := min ε₀ 1 with hεdef
  have hε : 0 < ε := lt_min hε₀ one_pos
  have hε1 : ε ≤ 1 := min_le_right _ _
  have hεε₀ : ε ≤ ε₀ := min_le_left _ _
  have hδ0 : 0 < ε / 8 := by positivity
  have hδ : ε / 8 ≤ 1 / 4 := by linarith
  obtain ⟨C₁, hC₁, hF⟩ := F_line_count hB hδ0 hδ (ε := ε / 4) (by positivity)
  obtain ⟨K₀, hK₀, hK₀b⟩ := Lindelof.F_line_bounds
  set b : ℝ := 1 / 2 + 2 * (ε / 8) with hb
  have hb0 : 0 < b := by positivity
  have hb1 : b ≤ 1 := by linarith
  set K : ℝ := max C₁ K₀ with hK
  have hK0 : 0 ≤ K := le_trans hC₁ (le_max_left _ _)
  set β : ℝ := (1 / 2 - ε / 4) / b with hβ
  have hβb : β * b = 1 / 2 - ε / 4 := by rw [hβ]; field_simp
  have hβ0 : 0 ≤ β := by rw [hβ]; exact div_nonneg (by linarith) hb0.le
  have he : ∀ σ : ℝ, 0 ≤ σ → σ ≤ b → 0 ≤ 3 / 2 - β * σ ∧ 3 / 2 - β * σ ≤ 2 := by
    intro σ h0 h1
    constructor
    · nlinarith [mul_le_mul_of_nonneg_left h1 hβ0]
    · nlinarith [mul_nonneg hβ0 h0]
  have h0 : ∀ t : ℝ,
      ‖Lindelof.F (t * I)‖ ≤ K * (1 + |t|) ^ (3 / 2 : ℝ) * Real.log (|t| + 3) := by
    intro t
    refine (hK₀b t).2.trans ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _)
      (by positivity)) (by linarith [Lindelof.log_ge_one (t := t)])
  have hbl : ∀ t : ℝ, ‖Lindelof.F (b + t * I)‖ ≤
      K * (1 + |t|) ^ (3 / 2 - β * b) * Real.log (|t| + 3) := by
    intro t
    rw [hβb, show (3 / 2 : ℝ) - (1 / 2 - ε / 4) = 1 + ε / 4 by ring]
    refine (hF t).trans ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (by positivity)) (by linarith [Lindelof.log_ge_one (t := t)])
  refine ⟨16 * (K * Real.exp (13 / 4)) / ε, fun t ht => ?_⟩
  have hPL := RHLindelof.F_strip_bound_gen (α := 3 / 2) (β := β) hb0 hb1 hK0 he h0 hbl
    (σ := 1 / 2) (t₀ := t) (by norm_num) (by linarith)
  set Kc : ℝ := K * Real.exp (13 / 4) with hKc
  have hKc0 : 0 ≤ Kc := by positivity
  have hβε : 1 - ε ≤ β := by
    by_contra h
    push Not at h
    have : (β - (1 - ε)) * b < 0 := mul_neg_of_neg_of_pos (by linarith) hb0
    have e : (β - (1 - ε)) * b = ε ^ 2 / 4 := by rw [sub_mul, hβb, hb]; ring
    nlinarith
  have hexp : 3 / 2 - β * (1 / 2) ≤ 1 + ε / 2 := by linarith
  have ht1 : 1 ≤ |t| := by linarith
  have ht0 : 0 < |t| := by linarith
  have hcast : (1 / 2 : ℂ) + t * I = ((1 / 2 : ℝ) : ℂ) + t * I := by push_cast; ring
  rw [hcast]
  have hne : ((1 / 2 : ℝ) : ℂ) + t * I ≠ 1 := by
    intro h; have := congrArg Complex.re h; simp at this
  have hden : |t| ≤ ‖((1 / 2 : ℝ) : ℂ) + t * I - 1‖ := by
    calc |t| = |(((1 / 2 : ℝ) : ℂ) + t * I - 1).im| := by simp
      _ ≤ _ := Complex.abs_im_le_norm _
  have hζ : ‖riemannZeta (((1 / 2 : ℝ) : ℂ) + t * I)‖ * |t| ≤
      ‖Lindelof.F (((1 / 2 : ℝ) : ℂ) + t * I)‖ := by
    rw [Lindelof.F_eq hne, norm_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right hden (norm_nonneg _)
  have hlogt : Real.log (|t| + 3) ≤ 2 * Real.log |t| := by
    have h1 : Real.log (|t| + 3) ≤ Real.log (2 * |t|) :=
      Real.log_le_log (by positivity) (by linarith)
    have h2 : Real.log (2 * |t|) = Real.log 2 + Real.log |t| := Real.log_mul (by norm_num) ht0.ne'
    have h3 : Real.log 2 ≤ Real.log |t| := Real.log_le_log (by norm_num) (by linarith)
    linarith
  have hlogr : Real.log |t| ≤ |t| ^ (ε / 2) / (ε / 2) :=
    Real.log_le_rpow_div ht0.le (by positivity)
  have hL : Real.log (|t| + 3) ≤ 4 / ε * |t| ^ (ε / 2) := by
    calc Real.log (|t| + 3) ≤ 2 * Real.log |t| := hlogt
      _ ≤ 2 * (|t| ^ (ε / 2) / (ε / 2)) := by gcongr
      _ = 4 / ε * |t| ^ (ε / 2) := by field_simp; ring
  have hP : (1 + |t|) ^ (3 / 2 - β * (1 / 2)) ≤ 4 * |t| ^ (1 + ε / 2) := by
    calc (1 + |t|) ^ (3 / 2 - β * (1 / 2)) ≤ (1 + |t|) ^ (1 + ε / 2) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) hexp
      _ ≤ (2 * |t|) ^ (1 + ε / 2) := Real.rpow_le_rpow (by positivity) (by linarith) (by positivity)
      _ = 2 ^ (1 + ε / 2) * |t| ^ (1 + ε / 2) := Real.mul_rpow (by norm_num) ht0.le
      _ ≤ 4 * |t| ^ (1 + ε / 2) := by
          gcongr
          calc (2 : ℝ) ^ (1 + ε / 2) ≤ 2 ^ (2 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
            _ = 4 := by norm_num
  have hcomb : |t| ^ (1 + ε / 2) * |t| ^ (ε / 2) = |t| ^ ε * |t| := by
    rw [← Real.rpow_add ht0, ← Real.rpow_add_one ht0.ne']; congr 1; ring
  have hmain : ‖riemannZeta (((1 / 2 : ℝ) : ℂ) + t * I)‖ * |t| ≤
      (16 * Kc / ε * |t| ^ ε) * |t| := by
    refine hζ.trans (hPL.trans ?_)
    have hlog0 : 0 ≤ Real.log (|t| + 3) := by linarith [Lindelof.log_ge_one (t := t)]
    calc Kc * (1 + |t|) ^ (3 / 2 - β * (1 / 2)) * Real.log (|t| + 3)
        ≤ Kc * (4 * |t| ^ (1 + ε / 2)) * (4 / ε * |t| ^ (ε / 2)) := by
          apply mul_le_mul (mul_le_mul_of_nonneg_left hP hKc0) hL hlog0 (by positivity)
      _ = 16 * Kc / ε * (|t| ^ (1 + ε / 2) * |t| ^ (ε / 2)) := by ring
      _ = 16 * Kc / ε * |t| ^ ε * |t| := by rw [hcomb]; ring
  have hfin := le_of_mul_le_mul_right hmain ht0
  refine hfin.trans ?_
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le ht1 hεε₀) (by positivity)

/-- **Backlund's criterion (1918).** The Lindelöf hypothesis holds if and only if
`N(σ; T, T + 1) = o(log T)` for every `σ > 1/2`. -/
theorem lindelof_iff_backlundCount : LindelofHyp ↔ BacklundCount :=
  ⟨backlundCount_of_lindelof, lindelof_of_backlundCount⟩

end LeanClassics.Backlund
