import LeanClassics.Convexity
import LeanClassics.ZeroDensity
import LeanClassics.RHLindelof

/-!
# Backlund (1918), first half: the Lindelöf hypothesis bounds the zeros in unit windows

`LindelofHyp`: for every `ε > 0` there is `C` with `|ζ(1/2 + it)| ≤ C |t|^ε` for all `|t| ≥ 3`
(the form proved from RH in `RHLindelof.lindelof_of_riemannHypothesis`).

`BacklundCount`: for every `σ > 1/2`, `N(σ; T, T+1) = o(log T)` as `T → ∞`, with `Nsigma` the
zero count of `ZeroDensity` (zeros `ρ` of `ζ` with `0 < Re ρ < 1`, `T < Im ρ ≤ T + 1`,
`Re ρ ≥ σ`, with multiplicity).

`backlundCount_of_lindelof`: `LindelofHyp → BacklundCount`.

Proof. Under LH, `|ζ(s)| ≪_ε |Im s|^ε` on `Re s ≥ 1/2`, `|Im s| ≥ 4`
(`Convexity.zeta_bound_of_lindelof` for `Re s ≤ 1`, PNT+'s `ZetaUpperBnd` for `1 ≤ Re s ≤ 2`,
the Dirichlet series beyond). Fix `σ = 1/2 + δ`, `0 < δ ≤ 1/2`. Jensen's formula on the discs
centred at `2 + it` of radii `r = 3/2 − 2δ/3 < R = 3/2 − δ/3` (as in `ZeroDensity.count_le`, with
the circle average of `log |ζ|` bounded by `log` of the maximum instead of by `|ζ|²/2`) gives
`(2δ/9) · #{ρ : Re ρ ≥ σ, |Im ρ − t| ≤ δ/3} ≤ ε log(t + 3) + O_ε(1)`. The window `(T, T + 1]` is
covered by `⌈3/δ⌉₊ + 1` such discs, and `ε` is arbitrary.
-/

open Complex Real Set Filter Metric Asymptotics
open Zeta23 MeromorphicOn LeanClassics.Density

noncomputable section

namespace LeanClassics.Backlund

/-- **The Lindelöf hypothesis**: `|ζ(1/2 + it)| ≪_ε |t|^ε`. -/
def LindelofHyp : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ t : ℝ, 3 ≤ |t| → ‖riemannZeta (1 / 2 + t * I)‖ ≤ C * |t| ^ ε

/-- **Backlund's zero-count condition**: `N(σ; T, T + 1) = o(log T)` for every `σ > 1/2`. -/
def BacklundCount : Prop :=
  ∀ σ : ℝ, 1 / 2 < σ → (fun T : ℝ => (Nsigma σ T (T + 1) : ℝ)) =o[atTop] Real.log

/-- Under LH, `|ζ(s)| ≤ C |Im s|^ε` on `Re s ≥ 1/2`, `|Im s| ≥ 4`. -/
lemma zeta_bound_half_plane (hLH : LindelofHyp) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ s : ℂ, 1 / 2 ≤ s.re → 4 ≤ |s.im| →
      ‖riemannZeta s‖ ≤ C * |s.im| ^ ε := by
  obtain ⟨C₁, hC₁⟩ := Convexity.zeta_bound_of_lindelof hLH hε
  obtain ⟨A, hA, C₂, hC₂, hbnd⟩ := ZetaUpperBnd
  have hC2e' : 0 ≤ C₂ / ε := by positivity
  refine ⟨|C₁| + C₂ / ε + 2, by linarith [abs_nonneg C₁], fun s h0 ht => ?_⟩
  have hs : (s.re : ℂ) + s.im * I = s := Complex.re_add_im s
  have ht0 : 0 < |s.im| := by linarith
  have hp1 : 1 ≤ |s.im| ^ ε := Real.one_le_rpow (by linarith) hε.le
  have hp0 : 0 ≤ |s.im| ^ ε := by positivity
  have hC2e : 0 ≤ C₂ / ε := by positivity
  rcases le_or_gt s.re 1 with h1 | h1
  · have := hC₁ s.re h0 h1 s.im (by linarith)
    rw [hs] at this
    refine this.trans ?_
    have : C₁ ≤ |C₁| := le_abs_self C₁
    nlinarith
  rcases le_or_gt s.re 2 with h2 | h2
  · have hl : 0 < Real.log |s.im| := Real.log_pos (by linarith)
    have := hbnd s.re s.im (by linarith) ⟨by
      have : 0 < A / Real.log |s.im| := div_pos hA.1 hl
      linarith, h2⟩
    rw [hs] at this
    have hlog : Real.log |s.im| ≤ |s.im| ^ ε / ε := Real.log_le_rpow_div ht0.le hε
    refine this.trans ?_
    have e : C₂ * (|s.im| ^ ε / ε) = C₂ / ε * |s.im| ^ ε := by ring
    have h3 : C₂ * Real.log |s.im| ≤ C₂ / ε * |s.im| ^ ε := by
      rw [← e]; exact mul_le_mul_of_nonneg_left hlog hC₂.le
    nlinarith [abs_nonneg C₁]
  · have h := RHLindelof.norm_zeta_sub_one_le h2.le
    have hpi : Real.pi ^ 2 < 10 := by nlinarith [Real.pi_lt_d2, Real.pi_pos]
    have h3 := norm_le_norm_sub_add (riemannZeta s) 1
    rw [norm_one] at h3
    nlinarith [abs_nonneg C₁]

/-- **Pointwise Jensen bound with a maximum.** For `0 < δ ≤ 1/2`, `t ≥ 2`, a bound `M` for `|ζ|`
on the circle `|z − (2 + it)| = 3/2 − δ/3`, and a finite set `F` of zeros with
`1/2 + δ ≤ Re ρ < 1` and `|Im ρ − t| ≤ δ/3`: `(2δ/9) ∑_F m_ρ ≤ log M + log 6`. -/
theorem count_le_log {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1 / 2) {t : ℝ} (ht : 2 ≤ t) {M : ℝ}
    (hM : 1 ≤ M) (hMb : ∀ z ∈ sphere (2 + t * I) (3 / 2 - δ / 3), ‖riemannZeta z‖ ≤ M)
    (F : Finset ℂ) (hF : ∀ ρ ∈ F, 1 / 2 + δ ≤ ρ.re ∧ ρ.re < 1 ∧ |ρ.im - t| ≤ δ / 3) :
    2 * δ / 9 * ∑ ρ ∈ F, (zeroMult ρ : ℝ) ≤ Real.log M + Real.log 6 := by
  set c : ℂ := 2 + t * I with hc
  set r : ℝ := 3 / 2 - 2 * δ / 3 with hr
  set R : ℝ := 3 / 2 - δ / 3 with hRdef
  have r_pos : 0 < r := by rw [hr]; linarith
  have r_lt_R : r < R := by rw [hr, hRdef]; linarith
  have hR : 0 < R := r_pos.trans r_lt_R
  have hζR : AnalyticOnNhd ℂ riemannZeta (closedBall c R) :=
    analyticOnNhd_zeta fun z hz => ne_one_of_mem_closedBall ht (by rw [hRdef]; linarith) hz
  have hζr : AnalyticOnNhd ℂ riemannZeta (closedBall c r) :=
    hζR.mono (closedBall_subset_closedBall r_lt_R.le)
  have hc0 : riemannZeta c ≠ 0 := by
    intro h0; have := norm_zeta_two_add_ge t; rw [← hc, h0, norm_zero] at this; norm_num at this
  have hFball : ∀ ρ ∈ F, ρ ∈ closedBall c r := by
    intro ρ hρ
    obtain ⟨h1, h2, h3⟩ := hF ρ hρ
    rw [mem_closedBall, dist_eq_norm]
    have hsq : ‖ρ - c‖ ^ 2 = (ρ.re - 2) ^ 2 + (ρ.im - t) ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [hc]; ring
    have hb : |ρ.im - t| ^ 2 ≤ (δ / 3) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h3 2
    rw [sq_abs] at hb
    have : ‖ρ - c‖ ^ 2 ≤ r ^ 2 := by
      rw [hsq, hr]
      nlinarith
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) r_pos.le two_ne_zero).mp this
  have hJ := sum_divisor_mul_log_le r_pos r_lt_R hζR hc0
  have hcount := sum_zeroMult_le_finsum_divisor hζr F hFball
  have hlog : 2 * δ / 9 ≤ Real.log (R / r) := by
    have h := Real.one_sub_inv_le_log_of_pos (div_pos hR r_pos)
    rw [inv_div] at h
    have : 2 * δ / 9 ≤ 1 - r / R := by
      rw [hr, hRdef, le_sub_iff_add_le, ← le_sub_iff_add_le', div_le_iff₀ (by linarith)]
      nlinarith
    linarith
  have hD0 : 0 ≤ ∑ᶠ u, (divisor riemannZeta (closedBall c r) u : ℝ) :=
    finsum_nonneg fun u => by exact_mod_cast hζr.divisor_nonneg u
  have hmono : circleAverage (fun z => Real.log ‖riemannZeta z‖) c R ≤ Real.log M := by
    apply circleAverage_mono_on_of_le_circle
    · exact (hζR.mono (by rw [abs_of_pos hR]; exact sphere_subset_closedBall)).meromorphicOn
        |>.circleIntegrable_log_norm
    · intro z hz
      rw [abs_of_pos hR] at hz
      rcases eq_or_ne (riemannZeta z) 0 with h0 | h0
      · rw [h0, norm_zero, Real.log_zero]; exact Real.log_nonneg hM
      · exact Real.log_le_log (norm_pos_iff.mpr h0) (hMb z hz)
  have hlc : -Real.log ‖riemannZeta c‖ ≤ Real.log 6 := by
    have h6 := norm_zeta_two_add_ge t
    rw [← hc] at h6
    have : Real.log (1 / 6) ≤ Real.log ‖riemannZeta c‖ := Real.log_le_log (by norm_num) h6
    rw [one_div, Real.log_inv] at this
    linarith
  calc 2 * δ / 9 * ∑ ρ ∈ F, (zeroMult ρ : ℝ)
      ≤ 2 * δ / 9 * ∑ᶠ u, (divisor riemannZeta (closedBall c r) u : ℝ) := by gcongr
    _ ≤ (∑ᶠ u, (divisor riemannZeta (closedBall c r) u : ℝ)) * Real.log (R / r) := by
        rw [mul_comm]; exact mul_le_mul_of_nonneg_left hlog hD0
    _ ≤ circleAverage (fun z => Real.log ‖riemannZeta z‖) c R - Real.log ‖riemannZeta c‖ := hJ
    _ ≤ Real.log M + Real.log 6 := by linarith

/-- `Nsigma` is antitone in `σ`. -/
lemma Nsigma_anti {σ σ' : ℝ} (h : σ' ≤ σ) (T₁ T₂ : ℝ) : Nsigma σ T₁ T₂ ≤ Nsigma σ' T₁ T₂ := by
  unfold Nsigma
  have hfin' : (zerosIn T₁ T₂ ∩ {ρ | σ' ≤ ρ.re}).Finite :=
    (zerosIn_finite T₁ T₂).subset inter_subset_left
  have hfin : (zerosIn T₁ T₂ ∩ {ρ | σ ≤ ρ.re}).Finite :=
    (zerosIn_finite T₁ T₂).subset inter_subset_left
  rw [finsum_mem_eq_finite_toFinset_sum _ hfin, finsum_mem_eq_finite_toFinset_sum _ hfin']
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun ρ hρ => ?_) fun _ _ _ => Nat.zero_le _
  rw [Set.Finite.mem_toFinset] at hρ ⊢
  exact ⟨hρ.1, le_trans h hρ.2⟩

/-- **Unit-window count under LH, explicit form.** For `0 < δ ≤ 1/2` and `ε > 0` there is `K`
with `N(1/2 + δ; T, T + 1) ≤ (⌈3/δ⌉₊ + 1)(9/(2δ)) ε log(T + 3) + K` for `T ≥ 6`. -/
theorem Nsigma_window_le (hLH : LindelofHyp) {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1 / 2)
    {ε : ℝ} (hε : 0 < ε) : ∃ K : ℝ, ∀ T : ℝ, 6 ≤ T →
      (Nsigma (1 / 2 + δ) T (T + 1) : ℝ) ≤
        ((⌈3 / δ⌉₊ : ℝ) + 1) * (9 / (2 * δ)) * (ε * Real.log (T + 3)) + K := by
  obtain ⟨C, hC, hCb⟩ := zeta_bound_half_plane hLH hε
  set h : ℝ := δ / 3 with hh
  set m : ℕ := ⌈3 / δ⌉₊ with hm
  set L : ℝ := 2 * δ / 9 with hL
  have hh0 : 0 < h := by rw [hh]; linarith
  have hL0 : 0 < L := by rw [hL]; linarith
  refine ⟨((m : ℝ) + 1) * (Real.log C + Real.log 6) / L, fun T hT => ?_⟩
  set S : Set ℂ := zerosIn T (T + 1) ∩ {ρ | 1 / 2 + δ ≤ ρ.re}
  have hS : S.Finite := (zerosIn_finite T (T + 1)).subset inter_subset_left
  set FS := hS.toFinset
  have hN : (Nsigma (1 / 2 + δ) T (T + 1) : ℝ) = ∑ ρ ∈ FS, (zeroMult ρ : ℝ) := by
    rw [Nsigma, finsum_mem_eq_finite_toFinset_sum _ hS]; push_cast; rfl
  have hmem : ∀ ρ ∈ FS, IsNontrivialZero ρ ∧ T < ρ.im ∧ ρ.im ≤ T + 1 ∧ 1 / 2 + δ ≤ ρ.re := by
    intro ρ hρ
    rw [Set.Finite.mem_toFinset] at hρ
    exact ⟨hρ.1.1, hρ.1.2.1, hρ.1.2.2, hρ.2⟩
  -- window centres t_j = T + j h, j ≤ m
  set tc : ℕ → ℝ := fun j => T + j * h with htc
  set W : ℕ → Finset ℂ := fun j => FS.filter fun ρ => |ρ.im - tc j| ≤ h with hW
  set Mt : ℝ := C * (T + 3) ^ ε with hMt
  have hMt0 : 1 ≤ Mt := by
    have : 1 ≤ (T + 3) ^ ε := Real.one_le_rpow (by linarith) hε.le
    rw [hMt]; nlinarith
  -- each window
  have hwin : ∀ j ∈ Finset.range (m + 1), L * ∑ ρ ∈ W j, (zeroMult ρ : ℝ) ≤
      Real.log Mt + Real.log 6 := by
    intro j hj
    have hjm : (j : ℝ) ≤ m := by exact_mod_cast Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hm1 : (m : ℝ) ≤ 3 / δ + 1 := (Nat.ceil_lt_add_one (by positivity)).le
    have hjh : (j : ℝ) * h ≤ 1 + h := by
      have : (j : ℝ) * h ≤ (3 / δ + 1) * h := mul_le_mul_of_nonneg_right (hjm.trans hm1) hh0.le
      have e : (3 / δ + 1) * h = 1 + h := by rw [hh]; field_simp
      linarith
    have hj0 : 0 ≤ (j : ℝ) * h := by positivity
    have ht2 : 2 ≤ tc j := by simp only [htc]; linarith
    refine count_le_log hδ hδ' ht2 hMt0 ?_ (W j) ?_
    · intro z hz
      rw [mem_sphere, dist_eq_norm] at hz
      have hzi : |(z - (2 + tc j * I)).im| ≤ 3 / 2 - δ / 3 := by
        rw [← hz]; exact Complex.abs_im_le_norm _
      have hzr : |(z - (2 + tc j * I)).re| ≤ 3 / 2 - δ / 3 := by
        rw [← hz]; exact Complex.abs_re_le_norm _
      have him : (z - (2 + tc j * I)).im = z.im - tc j := by simp
      have hre : (z - (2 + tc j * I)).re = z.re - 2 := by simp
      rw [him] at hzi; rw [hre] at hzr
      obtain ⟨hi1, hi2⟩ := abs_le.mp hzi
      obtain ⟨hr1, -⟩ := abs_le.mp hzr
      have hzim : 4 ≤ z.im := by simp only [htc] at hi1; linarith
      have habs : |z.im| = z.im := abs_of_pos (by linarith)
      have hb := hCb z (by linarith) (by rw [habs]; exact hzim)
      rw [habs] at hb
      refine hb.trans (mul_le_mul_of_nonneg_left ?_ (by linarith))
      exact Real.rpow_le_rpow (by linarith) (by simp only [htc] at hi2; linarith) hε.le
    · intro ρ hρ
      rw [Finset.mem_filter] at hρ
      obtain ⟨hz, -, -, hre⟩ := hmem ρ hρ.1
      exact ⟨hre, hz.2.2, by rw [hh] at hρ; exact hρ.2⟩
  -- covering
  have hcover : ∑ ρ ∈ FS, (zeroMult ρ : ℝ) ≤
      ∑ j ∈ Finset.range (m + 1), ∑ ρ ∈ W j, (zeroMult ρ : ℝ) := by
    simp only [hW, Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun ρ hρ => ?_
    obtain ⟨-, h1, h2, -⟩ := hmem ρ hρ
    set j : ℕ := ⌊(ρ.im - T) / h⌋₊ with hj
    have hq0 : 0 ≤ (ρ.im - T) / h := div_nonneg (by linarith) hh0.le
    have hjle : (j : ℝ) ≤ (ρ.im - T) / h := Nat.floor_le hq0
    have hjlt : (ρ.im - T) / h < j + 1 := Nat.lt_floor_add_one _
    have hjm : j ∈ Finset.range (m + 1) := by
      rw [Finset.mem_range, Nat.lt_succ_iff]
      apply Nat.floor_le_of_le
      calc (ρ.im - T) / h ≤ 1 / h := by gcongr; linarith
        _ = 3 / δ := by rw [hh]; field_simp
        _ ≤ m := Nat.le_ceil _
    have hP : |ρ.im - tc j| ≤ h := by
      rw [le_div_iff₀ hh0] at hjle
      rw [div_lt_iff₀ hh0] at hjlt
      simp only [htc]
      rw [abs_le]; constructor <;> nlinarith
    have hnn : ∀ i ∈ Finset.range (m + 1),
        (0 : ℝ) ≤ if |ρ.im - tc i| ≤ h then (zeroMult ρ : ℝ) else 0 := by
      intro i _; split_ifs <;> positivity
    have := Finset.single_le_sum hnn hjm
    simp only [hP, if_true] at this
    exact this
  have hsum : L * ∑ j ∈ Finset.range (m + 1), ∑ ρ ∈ W j, (zeroMult ρ : ℝ) ≤
      ((m : ℝ) + 1) * (Real.log Mt + Real.log 6) := by
    rw [Finset.mul_sum]
    calc ∑ j ∈ Finset.range (m + 1), L * ∑ ρ ∈ W j, (zeroMult ρ : ℝ)
        ≤ ∑ _j ∈ Finset.range (m + 1), (Real.log Mt + Real.log 6) := Finset.sum_le_sum hwin
      _ = ((m : ℝ) + 1) * (Real.log Mt + Real.log 6) := by simp; ring
  have hlogMt : Real.log Mt = Real.log C + ε * Real.log (T + 3) := by
    rw [hMt, Real.log_mul (by linarith) (by positivity), Real.log_rpow (by linarith)]
  rw [hN]
  have key : ∑ ρ ∈ FS, (zeroMult ρ : ℝ) ≤ ((m : ℝ) + 1) * (Real.log Mt + Real.log 6) / L := by
    rw [le_div_iff₀ hL0, mul_comm]; exact (mul_le_mul_of_nonneg_left hcover hL0.le).trans hsum
  refine key.trans (le_of_eq ?_)
  rw [hlogMt, hL]
  field_simp
  ring

/-- **Backlund (1918): the Lindelöf hypothesis implies `N(σ; T, T + 1) = o(log T)` for every
`σ > 1/2`.** -/
theorem backlundCount_of_lindelof (hLH : LindelofHyp) : BacklundCount := by
  intro σ hσ
  set δ : ℝ := min (σ - 1 / 2) (1 / 2) with hδ
  have hδ0 : 0 < δ := lt_min (by linarith) (by norm_num)
  have hδ1 : δ ≤ 1 / 2 := min_le_right _ _
  have hσδ : 1 / 2 + δ ≤ σ := by have := min_le_left (σ - 1 / 2) (1 / 2); linarith
  rw [isLittleO_iff]
  intro η hη
  set A : ℝ := ((⌈3 / δ⌉₊ : ℝ) + 1) * (9 / (2 * δ)) with hA
  have hA0 : 0 < A := by positivity
  set ε : ℝ := η / (4 * A) with hεdef
  have hε : 0 < ε := by positivity
  obtain ⟨K, hK⟩ := Nsigma_window_le hLH hδ0 hδ1 hε
  have hev : ∀ᶠ T : ℝ in atTop, 2 * |K| / η ≤ Real.log T :=
    Real.tendsto_log_atTop.eventually_ge_atTop _
  filter_upwards [hev, eventually_ge_atTop (6 : ℝ)] with T hTl hT6
  have hlT : 0 < Real.log T := Real.log_pos (by linarith)
  have hl3 : Real.log (T + 3) ≤ 2 * Real.log T := by
    rw [show 2 * Real.log T = Real.log (T * T) by rw [Real.log_mul (by linarith) (by linarith)]; ring]
    exact Real.log_le_log (by linarith) (by nlinarith)
  have hmono : (Nsigma σ T (T + 1) : ℝ) ≤ (Nsigma (1 / 2 + δ) T (T + 1) : ℝ) := by
    exact_mod_cast Nsigma_anti hσδ T (T + 1)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity), abs_of_pos hlT]
  have hb := hK T hT6
  have h1 : A * (ε * Real.log (T + 3)) ≤ η / 2 * Real.log T := by
    have e : A * ε = η / 4 := by rw [hεdef]; field_simp
    calc A * (ε * Real.log (T + 3)) = η / 4 * Real.log (T + 3) := by rw [← e]; ring
      _ ≤ η / 4 * (2 * Real.log T) := by gcongr
      _ = η / 2 * Real.log T := by ring
  have h2 : K ≤ η / 2 * Real.log T := by
    have := (div_le_iff₀ hη).mp hTl
    have hK' : K ≤ |K| := le_abs_self K
    nlinarith
  linarith

end LeanClassics.Backlund
