import LeanClassics.Turan
import LeanClassics.PolyaSimple

/-!
# `∑_{n ≤ N} λ(n)/n` of one sign for all large `N` implies that the zeros of ζ are simple

`analyticOrderAt_eq_one_of_turan_eventually_sign`: if `ε T(N) ≥ 0` for all `N ≥ N₀` (some
`ε ≠ 0`), where `T(N) = ∑_{n ≤ N} λ(n)/n`, every zero `ρ` of ζ with `Re ρ > 0` is simple.
`analyticOrderAt_eq_one_of_turan`: the case `T(N) ≥ 0`.

Proof. `Turan` shows that with `b(n) = ε T(n)` for `n ≥ N₀` (0 before), `b ≥ 0`, the L-series
`L(b, w)` converges absolutely for `Re w > 1/2`, and that
  `Φ(w) = ((w − 1)(L(P, w) + ε⁻¹ L(b, w)) + E(w − 1)) h(w) − (w − 1)ζ(2w)`
vanishes there, `h(w) = (w − 1)ζ(w)`, `P` the first `N₀` values of `T`. From `|T(n)| ≤ 5 n^{1/4}`,
`|E(s)| ≤ 5|s||s + 1| ∑ n^{−5/4}` for `Re s ≥ −1/2`. For real `1/2 < σ < 3/4`, `Φ(σ) = 0` gives
  `(σ − 1/2) ε⁻¹ L(b, σ) = h(2σ)/(2h(σ)) − (σ − 1/2) L(P, σ) − (σ − 1/2) E(σ − 1)/(σ − 1)`,
which is bounded (`h(2σ)/h(σ)` is continuous on `[1/2, 3/4]`); for `σ ≥ 3/4`,
`L(b, σ) ≤ L(b, 3/4)` as `b ≥ 0`. So `L(b, σ) ≤ C/(σ − 1/2)` on `(1/2, 3/2]`, and the same bound
holds for `|L(b, w)|` with `Re w = σ`. With
`Φ'(w) = ((w − 1)(L(P, w) + ε⁻¹ L(b, w)) + E(w − 1))/(w + 1)`,
`ζ(w)Φ'(w) = ζ(2w)/(w + 1)` for `Re w > 1/2`, `w ≠ 1`, and `|Φ'(w)| ≤ |w| K'/(σ − 1/2)` (using
`|w − 1| ≤ |w + 1|`), so `WeakMertensSimple.analyticOrderAt_eq_one_of_mul` applies on the critical
line, where RH (`Turan`) puts every zero with `Re ρ > 0`.
-/

open Complex Filter Topology LSeries
open ArithmeticFunction (liouville)

noncomputable section

namespace LeanClassics.TuranSimple

open LeanClassics.Turan (A Ar K K_pos R E norm_R_le norm_A_le A_eq A_zero)
open LeanClassics.WeakMertensSimple (analyticOrderAt_eq_one_of_mul)

/-! ### Bounds for `E` and `L(P, ·)` -/

lemma summable_54 : Summable fun n : ℕ => (n : ℝ) ^ (-(5 : ℝ) / 4) :=
  Real.summable_nat_rpow.2 (by norm_num)

/-- `Z = ∑ n^{−5/4}`. -/
def Z : ℝ := ∑' n : ℕ, (n : ℝ) ^ (-(5 : ℝ) / 4)

lemma Z_nonneg : 0 ≤ Z := tsum_nonneg fun n => by positivity

lemma norm_R_le' (n : ℕ) {s : ℂ} (hs : -1 / 2 ≤ s.re) :
    ‖R n s‖ ≤ K * (‖s‖ * ‖s + 1‖) * (n : ℝ) ^ (-(5 : ℝ) / 4) := by
  refine (norm_R_le n (by linarith)).trans ?_
  have hK := K_pos
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [Nat.cast_zero, Real.zero_rpow (by linarith), Real.zero_rpow (by norm_num)]
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn1 (by linarith))
    (by positivity)

lemma norm_E_le {s : ℂ} (hs : -1 / 2 ≤ s.re) : ‖E s‖ ≤ K * (‖s‖ * ‖s + 1‖) * Z := by
  have hb := summable_54.mul_left (K * (‖s‖ * ‖s + 1‖))
  have hn : Summable fun n => ‖R n s‖ :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => norm_R_le' n hs) hb
  rw [E, Z, ← tsum_mul_left]
  exact (norm_tsum_le_tsum_norm hn).trans (hn.tsum_le_tsum (fun n => norm_R_le' n hs) hb)

variable (N₀ : ℕ) (ε : ℝ)

lemma norm_A_le_N {n : ℕ} (hn : n < N₀) : ‖A n‖ ≤ K * N₀ := by
  refine (norm_A_le n).trans (mul_le_mul_of_nonneg_left ?_ K_pos.le)
  rcases Nat.eq_zero_or_pos n with rfl | hn0
  · rw [Nat.cast_zero, Real.zero_rpow (by norm_num)]; positivity
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn0
  calc (n : ℝ) ^ ((1 : ℝ) / 4) ≤ (n : ℝ) ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)
    _ ≤ N₀ := by rw [Real.rpow_one]; exact_mod_cast hn.le

lemma norm_LP_le {w : ℂ} (hw : 0 ≤ w.re) : ‖LSeries (Turan.P N₀) w‖ ≤ N₀ * (K * N₀) := by
  rw [LSeries, tsum_eq_sum (s := Finset.range N₀) fun n hn => by
    rw [Finset.mem_range, not_lt] at hn
    rcases eq_or_ne n 0 with rfl | hn0
    · simp
    rw [term_of_ne_zero hn0]
    simp [Turan.P, not_lt.mpr hn]]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ n ∈ Finset.range N₀, ‖term (Turan.P N₀) w n‖ ≤ ∑ n ∈ Finset.range N₀, K * N₀ := by
        refine Finset.sum_le_sum fun n hn => ?_
        have hn' := Finset.mem_range.mp hn
        rw [norm_term_eq]
        split_ifs with h0
        · have := K_pos; positivity
        have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h0
        have hpow : 1 ≤ (n : ℝ) ^ w.re := Real.one_le_rpow hn1 hw
        rw [div_le_iff₀ (by linarith)]
        have hP : ‖Turan.P N₀ n‖ ≤ K * N₀ := by
          simp only [Turan.P, if_pos hn']; exact norm_A_le_N N₀ hn'
        nlinarith [norm_nonneg (Turan.P N₀ n), K_pos, Nat.cast_nonneg (α := ℝ) N₀]
    _ = N₀ * (K * N₀) := by simp

/-! ### The real L-series of `b` -/

lemma b_zero : Turan.b N₀ ε 0 = 0 := by simp [Turan.b, Ar]

lemma term_B {σ : ℝ} (n : ℕ) :
    term (Turan.B N₀ ε) (σ : ℂ) n = ((Turan.b N₀ ε n * (n : ℝ) ^ (-σ) : ℝ) : ℂ) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [b_zero]
  rw [term_of_ne_zero hn, Turan.B, Real.rpow_neg (Nat.cast_nonneg n), ← div_eq_mul_inv,
    ofReal_div, ofReal_cpow (Nat.cast_nonneg n)]
  push_cast
  rfl

lemma norm_term_B (hb : ∀ n, 0 ≤ Turan.b N₀ ε n) (w : ℂ) (n : ℕ) :
    ‖term (Turan.B N₀ ε) w n‖ = Turan.b N₀ ε n * (n : ℝ) ^ (-w.re) := by
  rw [norm_term_eq]
  split_ifs with h
  · subst h; simp [b_zero]
  rw [Turan.B, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hb n),
    Real.rpow_neg (Nat.cast_nonneg n), div_eq_mul_inv]

/-- `β(σ) = ∑ b(n) n^{−σ}`. -/
def β (σ : ℝ) : ℝ := ∑' n : ℕ, Turan.b N₀ ε n * (n : ℝ) ^ (-σ)

variable {N₀ ε}

lemma summable_b (hε : ε ≠ 0) (hb : ∀ n, 0 ≤ Turan.b N₀ ε n) {σ : ℝ} (hσ : 1 / 2 < σ) :
    Summable fun n : ℕ => Turan.b N₀ ε n * (n : ℝ) ^ (-σ) := by
  have habs := Turan.abscissa_B_le_half N₀ ε hε hb
  have hBs : LSeriesSummable (Turan.B N₀ ε) (σ : ℂ) :=
    LSeriesSummable_of_abscissaOfAbsConv_lt_re (habs.trans_lt (by simpa using hσ))
  have : Summable fun n : ℕ => ((Turan.b N₀ ε n * (n : ℝ) ^ (-σ) : ℝ) : ℂ) :=
    hBs.congr fun n => term_B N₀ ε n
  exact Complex.summable_ofReal.mp this

lemma LB_real {σ : ℝ} : LSeries (Turan.B N₀ ε) (σ : ℂ) = (β N₀ ε σ : ℂ) := by
  rw [LSeries, β, Complex.ofReal_tsum]
  exact tsum_congr fun n => term_B N₀ ε n

lemma β_nonneg (hb : ∀ n, 0 ≤ Turan.b N₀ ε n) (σ : ℝ) : 0 ≤ β N₀ ε σ :=
  tsum_nonneg fun n => mul_nonneg (hb n) (by positivity)

lemma norm_LB_le (hε : ε ≠ 0) (hb : ∀ n, 0 ≤ Turan.b N₀ ε n) {w : ℂ} (hw : 1 / 2 < w.re) :
    ‖LSeries (Turan.B N₀ ε) w‖ ≤ β N₀ ε w.re := by
  have hs := summable_b hε hb hw
  have hn : Summable fun n => ‖term (Turan.B N₀ ε) w n‖ :=
    hs.congr fun n => (norm_term_B N₀ ε hb w n).symm
  refine (norm_tsum_le_tsum_norm hn).trans_eq ?_
  exact tsum_congr fun n => norm_term_B N₀ ε hb w n

lemma identity (hε : ε ≠ 0) (hb : ∀ n, 0 ≤ Turan.b N₀ ε n) {σ : ℝ} (hσ : 1 / 2 < σ)
    (hσ1 : σ ≠ 1) :
    ((σ : ℂ) - 1 / 2) * ((ε : ℂ)⁻¹ * LSeries (Turan.B N₀ ε) σ) =
      riemannZeta₁ (2 * σ) / (2 * riemannZeta₁ σ) -
        ((σ : ℂ) - 1 / 2) * LSeries (Turan.P N₀) σ -
          ((σ : ℂ) - 1 / 2) * (E ((σ : ℂ) - 1) / ((σ : ℂ) - 1)) := by
  have habs := Turan.abscissa_B_le_half N₀ ε hε hb
  have h0 := Turan.Φ_eqOn_zero N₀ ε hε le_rfl habs
    (show (σ : ℂ) ∈ {w : ℂ | (1 / 2 : ℝ) < w.re} by simpa using hσ)
  simp only [Turan.Φ, Pi.zero_apply] at h0
  have h2 : (2 * (σ : ℂ)) ≠ 1 := by
    intro h; have := congrArg Complex.re h; simp at this; linarith
  have hσ1' : (σ : ℂ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hσ1)
  have hh := PolyaSimple.riemannZeta₁_ne_zero (show 0 < σ by linarith)
  have hε' : (ε : ℂ) ≠ 0 := by exact_mod_cast hε
  rw [ZetaContinuation.riemannZeta₁_eq h2]
  generalize riemannZeta (2 * (σ : ℂ)) = z at h0 ⊢
  have hinv : (ε : ℂ) * (ε : ℂ)⁻¹ = 1 := mul_inv_cancel₀ hε'
  set LB := LSeries (Turan.B N₀ ε) σ
  set LP := LSeries (Turan.P N₀) σ
  set Em := E ((σ : ℂ) - 1)
  set h := riemannZeta₁ (σ : ℂ)
  have h0' : (((σ : ℂ) - 1) * ((ε : ℂ) * LP + LB) + ε * Em) * h - ε * ((σ : ℂ) - 1) * z = 0 := by
    linear_combination (ε : ℂ) * h0 - (((σ : ℂ) - 1) * LB * h) * hinv
  rw [eq_sub_iff_add_eq, eq_sub_iff_add_eq, ← sub_eq_zero]
  have key : ((σ : ℂ) - 1 / 2) * ((ε : ℂ)⁻¹ * LB) + ((σ : ℂ) - 1 / 2) * (Em / ((σ : ℂ) - 1)) +
      ((σ : ℂ) - 1 / 2) * LP - (2 * (σ : ℂ) - 1) * z / (2 * h) =
      ((σ : ℂ) - 1 / 2) / (ε * ((σ : ℂ) - 1) * h) * ((((σ : ℂ) - 1) * ((ε : ℂ) * LP + LB) +
        ε * Em) * h - ε * ((σ : ℂ) - 1) * z) := by
    field_simp
    ring
  rw [key, h0', mul_zero]

lemma ratio_continuousOn : ContinuousOn (fun σ : ℝ => riemannZeta₁ (2 * σ) / (2 * riemannZeta₁ σ))
    (Set.Icc (1 / 2) (3 / 4)) := by
  have hh : Continuous fun σ : ℝ => riemannZeta₁ (σ : ℂ) :=
    differentiable_riemannZeta₁.continuous.comp Complex.continuous_ofReal
  have hh2 : Continuous fun σ : ℝ => riemannZeta₁ (2 * (σ : ℂ)) :=
    differentiable_riemannZeta₁.continuous.comp (by fun_prop)
  refine hh2.continuousOn.div (continuous_const.mul hh).continuousOn fun σ hσ => ?_
  exact mul_ne_zero two_ne_zero (PolyaSimple.riemannZeta₁_ne_zero (by linarith [hσ.1]))

lemma β_mono (hε : ε ≠ 0) (hb : ∀ n, 0 ≤ Turan.b N₀ ε n) {σ σ' : ℝ} (hσ : 1 / 2 < σ)
    (hσσ' : σ ≤ σ') : β N₀ ε σ' ≤ β N₀ ε σ := by
  refine (summable_b hε hb (hσ.trans_le hσσ')).tsum_le_tsum (fun n => ?_) (summable_b hε hb hσ)
  refine mul_le_mul_of_nonneg_left ?_ (hb n)
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [Nat.cast_zero, Real.zero_rpow (by linarith), Real.zero_rpow (by linarith)]
  exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) (by linarith)

/-- `β(σ) ≤ C/(σ − 1/2)` for `1/2 < σ ≤ 3/2`. -/
lemma β_le (hε : ε ≠ 0) (hb : ∀ n, 0 ≤ Turan.b N₀ ε n) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ σ : ℝ, 1 / 2 < σ → σ ≤ 3 / 2 → β N₀ ε σ ≤ C / (σ - 1 / 2) := by
  obtain ⟨C1, hC1⟩ := isCompact_Icc.exists_bound_of_continuousOn ratio_continuousOn
  set C2 := max C1 0 + N₀ * (K * N₀) + K * Z with hC2
  have hK := K_pos
  have hZ := Z_nonneg
  have hC20 : 0 ≤ C2 := by positivity
  have hβ34 := β_nonneg hb (3 / 4)
  refine ⟨|ε| * C2 + β N₀ ε (3 / 4), by positivity, fun σ hσ hσ3 => ?_⟩
  have hδ : 0 < σ - 1 / 2 := by linarith
  rcases lt_or_ge σ (3 / 4) with h34 | h34
  · have hid := identity hε hb hσ (by linarith)
    rw [LB_real] at hid
    have hn := congrArg norm hid
    have hl : ‖((σ : ℂ) - 1 / 2) * ((ε : ℂ)⁻¹ * (β N₀ ε σ : ℂ))‖ =
        (σ - 1 / 2) * (|ε|⁻¹ * β N₀ ε σ) := by
      rw [show ((σ : ℂ) - 1 / 2) * ((ε : ℂ)⁻¹ * (β N₀ ε σ : ℂ)) =
        ((((σ - 1 / 2) * (ε⁻¹ * β N₀ ε σ)) : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
        Real.norm_eq_abs, abs_mul, abs_mul, abs_inv, abs_of_pos hδ, abs_of_nonneg (β_nonneg hb σ)]
    rw [hl] at hn
    have hr1 : ‖riemannZeta₁ (2 * σ) / (2 * riemannZeta₁ σ)‖ ≤ max C1 0 :=
      (hC1 σ ⟨hσ.le, h34.le⟩).trans (le_max_left _ _)
    have hr2 : ‖((σ : ℂ) - 1 / 2) * LSeries (Turan.P N₀) σ‖ ≤ N₀ * (K * N₀) := by
      rw [norm_mul, show (σ : ℂ) - 1 / 2 = ((σ - 1 / 2 : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos hδ]
      have := norm_LP_le N₀ (w := σ) (by simp; linarith)
      have h0 : 0 ≤ ‖LSeries (Turan.P N₀) σ‖ := norm_nonneg _
      nlinarith
    have hr3 : ‖((σ : ℂ) - 1 / 2) * (E ((σ : ℂ) - 1) / ((σ : ℂ) - 1))‖ ≤ K * Z := by
      have hE := norm_E_le (s := (σ : ℂ) - 1) (by simp; linarith)
      have e1 : ‖(σ : ℂ) - 1 / 2‖ = σ - 1 / 2 := by
        rw [show (σ : ℂ) - 1 / 2 = ((σ - 1 / 2 : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
          Real.norm_eq_abs, abs_of_pos hδ]
      have e2 : ‖(σ : ℂ) - 1‖ = 1 - σ := by
        rw [show (σ : ℂ) - 1 = ((σ - 1 : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
          Real.norm_eq_abs, abs_sub_comm, abs_of_pos (by linarith)]
      have e3 : ‖(σ : ℂ) - 1 + 1‖ = σ := by
        rw [sub_add_cancel, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
      rw [e2, e3] at hE
      rw [norm_mul, norm_div, e1, e2, mul_div_assoc', div_le_iff₀ (by linarith)]
      calc (σ - 1 / 2) * ‖E ((σ : ℂ) - 1)‖ ≤ (σ - 1 / 2) * (K * ((1 - σ) * σ) * Z) := by
            gcongr
        _ ≤ K * Z * (1 - σ) := by
            have h1 : (σ - 1 / 2) * σ ≤ 1 := by nlinarith
            have h2 : 0 ≤ K * Z * (1 - σ) := by
              have : 0 ≤ 1 - σ := by linarith
              positivity
            nlinarith
    have hR : ∀ X Y W : ℂ, ‖X - Y - W‖ ≤ ‖X‖ + ‖Y‖ + ‖W‖ := fun X Y W =>
      (norm_sub_le _ _).trans (by gcongr; exact norm_sub_le _ _)
    have hmain : (σ - 1 / 2) * (|ε|⁻¹ * β N₀ ε σ) ≤ C2 := by
      rw [hn, hC2]
      linarith [hR (riemannZeta₁ (2 * σ) / (2 * riemannZeta₁ σ))
        (((σ : ℂ) - 1 / 2) * LSeries (Turan.P N₀) σ)
        (((σ : ℂ) - 1 / 2) * (E ((σ : ℂ) - 1) / ((σ : ℂ) - 1)))]
    have hε0 : 0 < |ε| := abs_pos.mpr hε
    rw [le_div_iff₀ hδ]
    have : β N₀ ε σ * (σ - 1 / 2) = |ε| * ((σ - 1 / 2) * (|ε|⁻¹ * β N₀ ε σ)) := by
      field_simp
    rw [this]
    have : |ε| * ((σ - 1 / 2) * (|ε|⁻¹ * β N₀ ε σ)) ≤ |ε| * C2 := by gcongr
    nlinarith
  · have h1 := β_mono hε hb (show 1 / 2 < (3 / 4 : ℝ) by norm_num) h34
    rw [le_div_iff₀ hδ]
    have : β N₀ ε σ * (σ - 1 / 2) ≤ β N₀ ε (3 / 4) * 1 := by
      have := β_nonneg hb σ
      nlinarith
    nlinarith [mul_nonneg (abs_nonneg ε) hC20]

/-! ### The function `Φ'` and the theorems -/

variable (N₀ ε) in
/-- `Φ'(w) = ((w − 1)(L(P, w) + ε⁻¹ L(b, w)) + E(w − 1))/(w + 1)`. -/
def Φ' (w : ℂ) : ℂ :=
  ((w - 1) * (LSeries (Turan.P N₀) w + (ε : ℂ)⁻¹ * LSeries (Turan.B N₀ ε) w) + E (w - 1)) /
    (w + 1)

lemma norm_sub_one_le {w : ℂ} (hw : 0 ≤ w.re) : ‖w - 1‖ ≤ ‖w + 1‖ := by
  have h : ‖w - 1‖ ^ 2 ≤ ‖w + 1‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
    simp only [sub_re, one_re, sub_im, one_im, add_re, add_im, sub_zero, add_zero]
    nlinarith
  nlinarith [norm_nonneg (w - 1), norm_nonneg (w + 1)]

lemma norm_Φ'_le (hε : ε ≠ 0) (hb : ∀ n, 0 ≤ Turan.b N₀ ε n) :
    ∃ K' : ℝ, 0 ≤ K' ∧ ∀ w : ℂ, 1 / 2 < w.re → w.re ≤ 3 / 2 →
      ‖Φ' N₀ ε w‖ ≤ ‖w‖ * K' / (w.re - 1 / 2) := by
  obtain ⟨C, hC0, hC⟩ := β_le hε hb
  have hK := K_pos
  have hZ := Z_nonneg
  set CP : ℝ := N₀ * (K * N₀) with hCP
  have hCP0 : 0 ≤ CP := by positivity
  set S : ℝ := CP + |ε|⁻¹ * C with hS
  have hS0 : 0 ≤ S := by positivity
  refine ⟨2 * S + K * Z, by positivity, fun w hw hw3 => ?_⟩
  have hδ : 0 < w.re - 1 / 2 := by linarith
  have hδ1 : w.re - 1 / 2 ≤ 1 := by linarith
  have hwn : 1 / 2 < ‖w‖ := hw.trans_le (Complex.re_le_norm w)
  have hw1 : 0 < ‖w + 1‖ := by
    have : 0 < (w + 1).re := by simp; linarith
    exact this.trans_le (Complex.re_le_norm _)
  have hX : ‖LSeries (Turan.P N₀) w + (ε : ℂ)⁻¹ * LSeries (Turan.B N₀ ε) w‖ ≤
      S / (w.re - 1 / 2) := by
    refine (norm_add_le _ _).trans ?_
    have h1 := norm_LP_le N₀ (w := w) (by linarith)
    have h2 := norm_LB_le hε hb hw
    have h3 := hC w.re hw hw3
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs]
    have hε0 : 0 < |ε| := abs_pos.mpr hε
    have h4 : |ε|⁻¹ * ‖LSeries (Turan.B N₀ ε) w‖ ≤ |ε|⁻¹ * (C / (w.re - 1 / 2)) := by
      gcongr; exact h2.trans h3
    have h5 : CP ≤ CP / (w.re - 1 / 2) := by
      rw [le_div_iff₀ hδ]; nlinarith
    rw [← hCP] at h1
    have e : S / (w.re - 1 / 2) = CP / (w.re - 1 / 2) + |ε|⁻¹ * (C / (w.re - 1 / 2)) := by
      rw [hS]; ring
    rw [e]
    linarith
  have hE := norm_E_le (s := w - 1) (by simp; linarith)
  rw [sub_add_cancel] at hE
  have hsub := norm_sub_one_le (w := w) (by linarith)
  rw [Φ', norm_div, div_le_iff₀ hw1]
  calc ‖(w - 1) * (LSeries (Turan.P N₀) w + (ε : ℂ)⁻¹ * LSeries (Turan.B N₀ ε) w) + E (w - 1)‖
      ≤ ‖w - 1‖ * (S / (w.re - 1 / 2)) + K * (‖w - 1‖ * ‖w‖) * Z := by
        refine (norm_add_le _ _).trans (add_le_add ?_ hE)
        rw [norm_mul]; gcongr
    _ ≤ ‖w + 1‖ * (S / (w.re - 1 / 2)) + K * (‖w + 1‖ * ‖w‖) * Z := by gcongr
    _ = ‖w + 1‖ * (S / (w.re - 1 / 2) + K * Z * ‖w‖) := by ring
    _ ≤ ‖w + 1‖ * (‖w‖ * (2 * S + K * Z) / (w.re - 1 / 2)) := by
        gcongr
        have e : ‖w‖ * (2 * S + K * Z) / (w.re - 1 / 2) =
            S / (w.re - 1 / 2) + (S * (2 * ‖w‖ - 1) + K * Z * ‖w‖) / (w.re - 1 / 2) := by
          field_simp; ring
        rw [e]
        have h6 : K * Z * ‖w‖ ≤ (S * (2 * ‖w‖ - 1) + K * Z * ‖w‖) / (w.re - 1 / 2) := by
          rw [le_div_iff₀ hδ]
          have h7 : 0 ≤ S * (2 * ‖w‖ - 1) := mul_nonneg hS0 (by linarith)
          have h8 : 0 ≤ K * Z * ‖w‖ * (1 - (w.re - 1 / 2)) :=
            mul_nonneg (by positivity) (by linarith)
          nlinarith
        linarith
    _ = ‖w‖ * (2 * S + K * Z) / (w.re - 1 / 2) * ‖w + 1‖ := by ring

lemma zeta_mul_Φ' (hε : ε ≠ 0) (hb : ∀ n, 0 ≤ Turan.b N₀ ε n) {w : ℂ} (hw : 1 / 2 < w.re)
    (hw1 : w ≠ 1) : riemannZeta w * Φ' N₀ ε w = riemannZeta (2 * w) / (w + 1) := by
  have habs := Turan.abscissa_B_le_half N₀ ε hε hb
  have h0 := Turan.Φ_eqOn_zero N₀ ε hε le_rfl habs (show w ∈ {w : ℂ | (1 / 2 : ℝ) < w.re} from hw)
  simp only [Turan.Φ, Pi.zero_apply, ZetaContinuation.riemannZeta₁_eq hw1] at h0
  have hne : w - 1 ≠ 0 := sub_ne_zero.mpr hw1
  have key : riemannZeta w * ((w - 1) * (LSeries (Turan.P N₀) w + (ε : ℂ)⁻¹ *
      LSeries (Turan.B N₀ ε) w) + E (w - 1)) = riemannZeta (2 * w) := by
    have : (w - 1) * (riemannZeta w * ((w - 1) * (LSeries (Turan.P N₀) w + (ε : ℂ)⁻¹ *
        LSeries (Turan.B N₀ ε) w) + E (w - 1)) - riemannZeta (2 * w)) = 0 := by
      linear_combination h0
    exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hne)
  rw [Φ', mul_div_assoc', key]

/-- **If `ε T(N) ≥ 0` for all `N ≥ N₀` (some `ε ≠ 0`), `T(N) = ∑_{n ≤ N} λ(n)/n`, every zero `ρ`
of ζ with `Re ρ > 0` is simple.** -/
theorem analyticOrderAt_eq_one_of_turan_eventually_sign {N₀ : ℕ} {ε : ℝ} (hε : ε ≠ 0)
    (h : ∀ n, N₀ ≤ n → 0 ≤ ε * ∑ k ∈ Finset.Icc 1 n, (liouville k : ℝ) / k) {ρ : ℂ}
    (hρ : riemannZeta ρ = 0) (hρ0 : 0 < ρ.re) : analyticOrderAt riemannZeta ρ = 1 := by
  have hb : ∀ n, 0 ≤ Turan.b N₀ ε n := by
    intro n
    simp only [Turan.b]
    split_ifs with hn
    · exact le_rfl
    · exact h n (not_lt.mp hn)
  have hRH := Turan.riemannHypothesis_of_turan_eventually_sign hε h
  have hρ1 : ρ ≠ 1 := by
    rintro rfl
    exact riemannZeta_ne_zero_of_one_le_re (by simp) hρ
  have hre := hRH ρ hρ (by
    rintro ⟨n, rfl⟩
    have : (-2 * ((n : ℂ) + 1)).re < 0 := by simp; linarith
    linarith) hρ1
  have hρh : ρ ≠ 1 / 2 := by
    rintro rfl
    have := RealZeros.riemannZeta_ne_zero_of_mem_Ioo (σ := 1 / 2) (by norm_num) (by norm_num)
    exact this (by simpa using hρ)
  have h2ρ : 2 * ρ ≠ 1 := fun h2 => hρh (by linear_combination h2 / 2)
  have hρ1' : ρ + 1 ≠ 0 := fun h1 => by
    have := congrArg Complex.re h1; simp at this; linarith
  have hZ : ContinuousAt (fun s : ℂ => riemannZeta (2 * s) / (s + 1)) ρ :=
    ((differentiableAt_riemannZeta h2ρ).continuousAt.comp (f := fun s : ℂ => 2 * s)
      (by fun_prop)).div (by fun_prop) hρ1'
  have hZ0 : riemannZeta (2 * ρ) / (ρ + 1) ≠ 0 :=
    div_ne_zero (riemannZeta_ne_zero_of_one_le_re (by simp [hre])) hρ1'
  obtain ⟨K', hK0, hK⟩ := norm_Φ'_le hε hb
  exact analyticOrderAt_eq_one_of_mul hK0 hK (fun s hs hs1 => zeta_mul_Φ' hε hb hs hs1) hZ hZ0
    hρ hre

/-- **If `∑_{n ≤ N} λ(n)/n ≥ 0` for all large `N`, every zero `ρ` of ζ with `Re ρ > 0` is
simple.** -/
theorem analyticOrderAt_eq_one_of_turan {N₀ : ℕ}
    (h : ∀ n, N₀ ≤ n → 0 ≤ ∑ k ∈ Finset.Icc 1 n, (liouville k : ℝ) / k) {ρ : ℂ}
    (hρ : riemannZeta ρ = 0) (hρ0 : 0 < ρ.re) : analyticOrderAt riemannZeta ρ = 1 :=
  analyticOrderAt_eq_one_of_turan_eventually_sign one_ne_zero
    (fun n hn => by rw [one_mul]; exact h n hn) hρ hρ0

end LeanClassics.TuranSimple
