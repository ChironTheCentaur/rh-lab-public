/-
Riemann's kernel on a complex strip, for Newman's bound `Λ > −∞`.

With `X = π e^{4w}`, `Φ(w) = e^w f(X)` where
`f(X) = ∑_{n ≥ 1} (2n⁴X² − 3n²X) e^{−n²X}` is holomorphic on `Re X > 0`. So `Φ` continues
holomorphically to the strip `|Im w| < π/8` (where `Re π e^{4w} > 0`). This file:

* `fX`, its majorant `fB`, holomorphy on the right half-plane (`differentiableOn_fX`);
* `Φc w = e^w f(π e^{4w})`, holomorphic on the strip, equal to `DeBruijnNewman.Φ` on `ℝ`, even;
* `Φc` is bounded on every closed strip `|Im w| ≤ c < π/8`, and Lipschitz along horizontal lines on
  every narrower closed strip (Cauchy's estimate).
-/
import LaguerrePolya

open Complex Set Metric Filter Topology
open scoped Real

noncomputable section

namespace DbnConverse.Newman

/-! ### The series `f` -/

/-- `a n = (n + 1)²`. -/
def a (n : ℕ) : ℝ := ((n : ℝ) + 1) ^ 2

lemma one_le_a (n : ℕ) : 1 ≤ a n := by
  unfold a; have := n.cast_nonneg (α := ℝ); nlinarith

lemma a_pos (n : ℕ) : 0 < a n := lt_of_lt_of_le one_pos (one_le_a n)

/-- `fT n X = (2(n+1)⁴X² − 3(n+1)²X) e^{−(n+1)²X}`. -/
def fT (n : ℕ) (X : ℂ) : ℂ :=
  (2 * (a n : ℂ) ^ 2 * X ^ 2 - 3 * (a n : ℂ) * X) * cexp (-((a n : ℂ) * X))

/-- `f(X) = ∑_{n ≥ 1} (2n⁴X² − 3n²X) e^{−n²X}`. -/
def fX (X : ℂ) : ℂ := ∑' n, fT n X

/-- The majorant of `‖fT n X‖` when `‖X‖ ≤ A` and `σ ≤ Re X`. -/
def fB (A σ : ℝ) (n : ℕ) : ℝ := (2 * a n ^ 2 * A ^ 2 + 3 * a n * A) * Real.exp (-(a n * σ))

lemma fB_nonneg {A : ℝ} (hA : 0 ≤ A) (σ : ℝ) (n : ℕ) : 0 ≤ fB A σ n := by
  unfold fB; have := a_pos n; positivity

lemma norm_fT_le {n : ℕ} {X : ℂ} {A σ : ℝ} (hA : ‖X‖ ≤ A) (hσ : σ ≤ X.re) :
    ‖fT n X‖ ≤ fB A σ n := by
  have ha := a_pos n
  have hX0 : 0 ≤ ‖X‖ := norm_nonneg _
  unfold fT fB
  rw [norm_mul, Complex.norm_exp]
  have hre : (-((a n : ℂ) * X)).re = -(a n * X.re) := by simp
  rw [hre]
  have hpoly : ‖2 * (a n : ℂ) ^ 2 * X ^ 2 - 3 * (a n : ℂ) * X‖ ≤ 2 * a n ^ 2 * A ^ 2 + 3 * a n * A :=
    calc ‖2 * (a n : ℂ) ^ 2 * X ^ 2 - 3 * (a n : ℂ) * X‖
        ≤ ‖2 * (a n : ℂ) ^ 2 * X ^ 2‖ + ‖3 * (a n : ℂ) * X‖ := norm_sub_le _ _
      _ = 2 * a n ^ 2 * ‖X‖ ^ 2 + 3 * a n * ‖X‖ := by
          simp [norm_pow, abs_of_pos ha]
      _ ≤ 2 * a n ^ 2 * A ^ 2 + 3 * a n * A := by gcongr
  have hexp : Real.exp (-(a n * X.re)) ≤ Real.exp (-(a n * σ)) :=
    Real.exp_le_exp.mpr (by nlinarith)
  exact mul_le_mul hpoly hexp (Real.exp_pos _).le (le_trans (norm_nonneg _) hpoly)

lemma summable_fB (A : ℝ) {σ : ℝ} (hσ : 0 < σ) : Summable (fB A σ) := by
  have h4 : Summable fun n : ℕ => ((n + 1 : ℕ) : ℝ) ^ 4 * Real.exp (-σ * ((n + 1 : ℕ) : ℝ)) :=
    (summable_nat_add_iff 1).mpr (Real.summable_pow_mul_exp_neg_nat_mul 4 hσ)
  have h2 : Summable fun n : ℕ => ((n + 1 : ℕ) : ℝ) ^ 2 * Real.exp (-σ * ((n + 1 : ℕ) : ℝ)) :=
    (summable_nat_add_iff 1).mpr (Real.summable_pow_mul_exp_neg_nat_mul 2 hσ)
  refine Summable.of_norm_bounded ((h4.mul_left (2 * A ^ 2)).add (h2.mul_left (3 * |A|)))
    (fun n => ?_)
  have ha := one_le_a n
  have hn : (1 : ℝ) ≤ (n : ℝ) + 1 := by have := n.cast_nonneg (α := ℝ); linarith
  have hexp : Real.exp (-(a n * σ)) ≤ Real.exp (-σ * ((n + 1 : ℕ) : ℝ)) := by
    apply Real.exp_le_exp.mpr
    push_cast
    unfold a
    have h1 : (n : ℝ) + 1 ≤ ((n : ℝ) + 1) ^ 2 := by nlinarith
    have := mul_le_mul_of_nonneg_right h1 hσ.le
    linarith
  have ha2 : a n ^ 2 = ((n + 1 : ℕ) : ℝ) ^ 4 := by unfold a; push_cast; ring
  have ha1 : a n = ((n + 1 : ℕ) : ℝ) ^ 2 := by unfold a; push_cast; ring
  rw [Real.norm_eq_abs]
  unfold fB
  rw [abs_mul, abs_of_pos (Real.exp_pos _)]
  have hpos : 0 ≤ ((n + 1 : ℕ) : ℝ) := by positivity
  calc |2 * a n ^ 2 * A ^ 2 + 3 * a n * A| * Real.exp (-(a n * σ))
      ≤ (2 * a n ^ 2 * A ^ 2 + 3 * a n * |A|) * Real.exp (-σ * ((n + 1 : ℕ) : ℝ)) := by
        gcongr
        · calc |2 * a n ^ 2 * A ^ 2 + 3 * a n * A| ≤ |2 * a n ^ 2 * A ^ 2| + |3 * a n * A| :=
                abs_add_le _ _
            _ = 2 * a n ^ 2 * A ^ 2 + 3 * a n * |A| := by
                rw [abs_of_nonneg (by positivity), abs_mul, abs_of_pos (by linarith)]
    _ = 2 * A ^ 2 * (((n + 1 : ℕ) : ℝ) ^ 4 * Real.exp (-σ * ((n + 1 : ℕ) : ℝ))) +
          3 * |A| * (((n + 1 : ℕ) : ℝ) ^ 2 * Real.exp (-σ * ((n + 1 : ℕ) : ℝ))) := by
        rw [ha2, ha1]; ring

lemma summable_norm_fT {X : ℂ} (hX : 0 < X.re) : Summable fun n => ‖fT n X‖ :=
  Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun _ => norm_fT_le le_rfl le_rfl)
    (summable_fB _ hX)

lemma summable_fT {X : ℂ} (hX : 0 < X.re) : Summable fun n => fT n X :=
  (summable_norm_fT hX).of_norm

lemma norm_fX_le {X : ℂ} {A σ : ℝ} (hA : ‖X‖ ≤ A) (hσ : σ ≤ X.re) (hσ0 : 0 < σ) :
    ‖fX X‖ ≤ ∑' n, fB A σ n :=
  tsum_of_norm_bounded (summable_fB A hσ0).hasSum (fun _ => norm_fT_le hA hσ)

lemma differentiable_fT (n : ℕ) : Differentiable ℂ (fT n) := by
  unfold fT; fun_prop

/-- The open right half-plane. -/
def RHP : Set ℂ := {X | 0 < X.re}

lemma isOpen_RHP : IsOpen RHP := isOpen_lt continuous_const Complex.continuous_re

/-- **`f` is holomorphic on `Re X > 0`.** -/
theorem differentiableOn_fX : DifferentiableOn ℂ fX RHP := by
  intro X₀ hX₀
  have hX₀' : 0 < X₀.re := hX₀
  set U : Set ℂ := {X | X₀.re / 2 < X.re} ∩ ball 0 (‖X₀‖ + 1)
  have hU : IsOpen U :=
    (isOpen_lt continuous_const Complex.continuous_re).inter isOpen_ball
  have hd : DifferentiableOn ℂ fX U :=
    differentiableOn_tsum_of_summable_norm (summable_fB (‖X₀‖ + 1) (half_pos hX₀'))
      (fun n => (differentiable_fT n).differentiableOn) hU
      (fun n X hX => norm_fT_le (by
        have := hX.2; rw [mem_ball_zero_iff] at this; exact this.le) hX.1.le)
  have hmem : X₀ ∈ U := ⟨by simp only [mem_ofPred_eq]; linarith,
    by rw [mem_ball_zero_iff]; linarith⟩
  exact (hd.differentiableAt (hU.mem_nhds hmem)).differentiableWithinAt

/-! ### `Φ` on the strip -/

/-- The open strip `|Im w| < c`. -/
def S (c : ℝ) : Set ℂ := Complex.im ⁻¹' Ioo (-c) c

/-- The closed strip `|Im w| ≤ c`. -/
def Sc (c : ℝ) : Set ℂ := Complex.im ⁻¹' Icc (-c) c

lemma isOpen_S (c : ℝ) : IsOpen (S c) := isOpen_Ioo.preimage Complex.continuous_im

lemma convex_S (c : ℝ) : Convex ℝ (S c) := (convex_Ioo (-c) c).is_linear_preimage Complex.imLm.isLinear

lemma convex_Sc (c : ℝ) : Convex ℝ (Sc c) := (convex_Icc (-c) c).is_linear_preimage Complex.imLm.isLinear

lemma mem_S {c : ℝ} {w : ℂ} : w ∈ S c ↔ |w.im| < c := by
  simp only [S, mem_preimage, mem_Ioo, abs_lt]

lemma mem_Sc {c : ℝ} {w : ℂ} : w ∈ Sc c ↔ |w.im| ≤ c := by
  simp only [Sc, mem_preimage, mem_Icc, abs_le]

/-- `Re (π e^{4w}) = π e^{4 Re w} cos (4 Im w)`. -/
lemma re_X (w : ℂ) : ((π : ℂ) * cexp (4 * w)).re = π * Real.exp (4 * w.re) * Real.cos (4 * w.im) := by
  rw [Complex.re_ofReal_mul, Complex.exp_re]; simp; ring

lemma norm_X (w : ℂ) : ‖(π : ℂ) * cexp (4 * w)‖ = π * Real.exp (4 * w.re) := by
  rw [norm_mul, Complex.norm_exp, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
  simp

lemma cos_four_im_pos {w : ℂ} (hw : w ∈ S (π / 8)) : 0 < Real.cos (4 * w.im) := by
  rw [mem_S] at hw
  apply Real.cos_pos_of_mem_Ioo
  constructor <;> [skip; skip] <;> cases abs_lt.mp hw <;> linarith

lemma X_mem_RHP {w : ℂ} (hw : w ∈ S (π / 8)) : (π : ℂ) * cexp (4 * w) ∈ RHP := by
  change 0 < ((π : ℂ) * cexp (4 * w)).re
  rw [re_X]
  have := cos_four_im_pos hw
  positivity

/-- **Riemann's kernel on the strip**: `Φc w = e^w f(π e^{4w})`. -/
def Φc (w : ℂ) : ℂ := cexp w * fX ((π : ℂ) * cexp (4 * w))

theorem differentiableOn_Φc : DifferentiableOn ℂ Φc (S (π / 8)) := by
  have h : DifferentiableOn ℂ (fun w : ℂ => (π : ℂ) * cexp (4 * w)) (S (π / 8)) := by
    fun_prop
  exact (differentiable_exp.differentiableOn).mul
    (differentiableOn_fX.comp h (fun w hw => X_mem_RHP hw))

lemma analyticOnNhd_Φc : AnalyticOnNhd ℂ Φc (S (π / 8)) :=
  differentiableOn_Φc.analyticOnNhd (isOpen_S _)

lemma ofReal_mem_S {c : ℝ} (hc : 0 < c) (x : ℝ) : (x : ℂ) ∈ S c := by
  rw [mem_S]; simpa using hc

/-- **`Φc = Φ` on the real line.** -/
theorem Φc_ofReal (x : ℝ) : Φc x = (DeBruijnNewman.Φ x : ℂ) := by
  have hX : 0 < ((π : ℂ) * cexp (4 * (x : ℂ))).re := X_mem_RHP (ofReal_mem_S (by positivity) x)
  unfold Φc fX DeBruijnNewman.Φ
  rw [← tsum_mul_left, Complex.ofReal_tsum]
  congr 1
  funext n
  rw [DeBruijnNewman.phiTerm_eq]
  unfold fT DeBruijnNewman.Y a
  push_cast
  rw [show (-(((n : ℂ) + 1) ^ 2 * (↑π * cexp (4 * ↑x)))) =
    -(↑π * ((n : ℂ) + 1) ^ 2 * cexp (4 * ↑x)) by ring]
  ring

/-- **`Φc` is even on the strip** (identity theorem from `Φ_neg`). -/
theorem Φc_neg {w : ℂ} (hw : w ∈ S (π / 8)) : Φc (-w) = Φc w := by
  have hneg : MapsTo (fun z : ℂ => -z) (S (π / 8)) (S (π / 8)) := fun z hz => by
    rw [mem_S] at hz ⊢; simpa using hz
  have hA : AnalyticOnNhd ℂ (fun z => Φc (-z)) (S (π / 8)) :=
    analyticOnNhd_Φc.comp (analyticOnNhd_id.neg) hneg
  have h0 : (0 : ℂ) ∈ S (π / 8) := by rw [mem_S]; simp; positivity
  have hfreq : ∃ᶠ z in 𝓝[≠] (0 : ℂ), Φc (-z) = Φc z := by
    have ht : Tendsto (fun x : ℝ => (x : ℂ)) (𝓝[≠] 0) (𝓝[≠] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (by simpa using (Complex.continuous_ofReal.tendsto 0).mono_left nhdsWithin_le_nhds)
        (eventually_nhdsWithin_of_forall fun x hx => by
          simpa using (show x ≠ 0 from hx))
    refine ht.frequently (Filter.Eventually.frequently (Filter.Eventually.of_forall fun x => ?_))
    rw [← Complex.ofReal_neg, Φc_ofReal, Φc_ofReal, DeBruijnNewman.Φ_neg]
  exact hA.eqOn_of_preconnected_of_frequently_eq analyticOnNhd_Φc (convex_S _).isPreconnected
    h0 hfreq hw

/-! ### Bounds on closed strips -/

lemma cube_mul_exp_le {κ ρ : ℝ} (hκ : 0 < κ) (hρ : 0 ≤ ρ) :
    ρ ^ 3 * Real.exp (-(κ * ρ / 2)) ≤ 48 / κ ^ 3 := by
  have h := Real.pow_div_factorial_le_exp (κ * ρ / 2) (by positivity) 3
  have hf : ((Nat.factorial 3 : ℕ) : ℝ) = 6 := by norm_num [Nat.factorial]
  rw [hf] at h
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ (Real.exp_pos _) (by positivity)]
  have : ρ ^ 3 * κ ^ 3 = 48 * ((κ * ρ / 2) ^ 3 / 6) := by ring
  rw [this]
  exact mul_le_mul_of_nonneg_left h (by norm_num)

/-- **`Φc` is bounded on `|Im w| ≤ c`, `Re w ≥ 0`**, for `c < π/8`. -/
lemma norm_Φc_le_of_re_nonneg {c : ℝ} (hc : c < π / 8) :
    ∃ M, ∀ w : ℂ, |w.im| ≤ c → 0 ≤ w.re → ‖Φc w‖ ≤ M := by
  set κ := Real.cos (4 * c)
  have hc0 : ∀ w : ℂ, |w.im| ≤ c → κ ≤ Real.cos (4 * w.im) := by
    intro w hw
    rw [← Real.cos_abs (4 * w.im), abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    apply Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) (by linarith [Real.pi_pos])
    linarith
  refine ⟨5 * (48 / κ ^ 3) * ∑' n, fB 1 (κ * π / 2) n, fun w hw hre => ?_⟩
  have hcnn : 0 ≤ c := (abs_nonneg _).trans hw
  have hκ : 0 < κ := by
    apply Real.cos_pos_of_mem_Ioo; constructor <;> linarith [Real.pi_pos]
  set X := (π : ℂ) * cexp (4 * w)
  set ρ := π * Real.exp (4 * w.re)
  have hρπ : π ≤ ρ := by
    have : 1 ≤ Real.exp (4 * w.re) := Real.one_le_exp (by linarith)
    nlinarith [Real.pi_pos]
  have hρ1 : 1 ≤ ρ := le_trans (by linarith [Real.pi_gt_three]) hρπ
  have hXn : ‖X‖ = ρ := norm_X w
  have hXre : κ * ρ ≤ X.re := by
    rw [re_X]; have := hc0 w hw
    have hρ0 : 0 ≤ ρ := by positivity
    nlinarith
  have hew : ‖cexp w‖ ≤ ρ := by
    rw [Complex.norm_exp]
    have h1 : Real.exp w.re ≤ Real.exp (4 * w.re) := Real.exp_le_exp.mpr (by linarith)
    have h2 : Real.exp (4 * w.re) ≤ ρ := by
      have := Real.pi_gt_three; have := Real.exp_pos (4 * w.re); nlinarith
    linarith
  have hfX := norm_fX_le hXn.le hXre (by positivity)
  have hsum1 := summable_fB ρ (show 0 < κ * ρ by positivity)
  have hsum2 := summable_fB 1 (show 0 < κ * π / 2 by positivity)
  unfold Φc
  rw [norm_mul]
  calc ‖cexp w‖ * ‖fX X‖ ≤ ρ * ∑' n, fB ρ (κ * ρ) n := by
        gcongr
    _ = ∑' n, ρ * fB ρ (κ * ρ) n := (tsum_mul_left).symm
    _ ≤ ∑' n, 5 * (48 / κ ^ 3) * fB 1 (κ * π / 2) n := by
        refine (hsum1.mul_left ρ).tsum_le_tsum (fun n => ?_) (hsum2.mul_left _)
        have ha := one_le_a n
        have hcube := cube_mul_exp_le hκ (by positivity : 0 ≤ ρ)
        have hsplit : Real.exp (-(a n * (κ * ρ))) ≤
            Real.exp (-(κ * ρ / 2)) * Real.exp (-(a n * (κ * π / 2))) := by
          rw [← Real.exp_add]; apply Real.exp_le_exp.mpr
          have : 0 ≤ (a n - 1) * κ * ρ := by
            have : 0 ≤ a n - 1 := by linarith
            positivity
          nlinarith [mul_le_mul_of_nonneg_left hρπ (show 0 ≤ a n * κ by positivity)]
        unfold fB
        have hE := Real.exp_pos (-(a n * (κ * π / 2)))
        have hpoly : ρ * (2 * a n ^ 2 * ρ ^ 2 + 3 * a n * ρ) ≤ 5 * a n ^ 2 * ρ ^ 3 := by
          have : a n ≤ a n ^ 2 := by nlinarith
          have : ρ ^ 2 ≤ ρ ^ 3 := by nlinarith
          nlinarith
        calc ρ * ((2 * a n ^ 2 * ρ ^ 2 + 3 * a n * ρ) * Real.exp (-(a n * (κ * ρ))))
            ≤ 5 * a n ^ 2 * ρ ^ 3 * (Real.exp (-(κ * ρ / 2)) * Real.exp (-(a n * (κ * π / 2)))) := by
              rw [← mul_assoc]; gcongr
          _ = 5 * a n ^ 2 * (ρ ^ 3 * Real.exp (-(κ * ρ / 2))) * Real.exp (-(a n * (κ * π / 2))) := by
              ring
          _ ≤ 5 * a n ^ 2 * (48 / κ ^ 3) * Real.exp (-(a n * (κ * π / 2))) := by gcongr
          _ ≤ 5 * (48 / κ ^ 3) * ((2 * a n ^ 2 * 1 ^ 2 + 3 * a n * 1) *
                Real.exp (-(a n * (κ * π / 2)))) := by
              have : 0 ≤ 48 / κ ^ 3 := by positivity
              have : 0 ≤ a n := by linarith
              nlinarith [mul_nonneg (mul_nonneg this ‹0 ≤ 48 / κ ^ 3›) hE.le]
    _ = 5 * (48 / κ ^ 3) * ∑' n, fB 1 (κ * π / 2) n := tsum_mul_left

/-- **`Φc` is bounded on every closed strip `|Im w| ≤ c < π/8`.** -/
theorem norm_Φc_le {c : ℝ} (hc : c < π / 8) : ∃ M, ∀ w ∈ Sc c, ‖Φc w‖ ≤ M := by
  obtain ⟨M, hM⟩ := norm_Φc_le_of_re_nonneg hc
  refine ⟨M, fun w hw => ?_⟩
  rw [mem_Sc] at hw
  rcases le_total 0 w.re with h | h
  · exact hM w hw h
  · have hwS : w ∈ S (π / 8) := by rw [mem_S]; linarith
    rw [← Φc_neg hwS]
    exact hM (-w) (by simpa using hw) (by simpa using h)

lemma Sc_subset_S {c c' : ℝ} (h : c < c') : Sc c ⊆ S c' := fun w hw => by
  rw [mem_Sc] at hw; rw [mem_S]; linarith

/-- **Cauchy's estimate**: `deriv Φc` is bounded on `|Im w| ≤ c' < c < π/8`. -/
theorem norm_deriv_Φc_le {c c' : ℝ} (hc : c < π / 8) (hcc : c' < c) :
    ∃ L, ∀ w ∈ Sc c', ‖deriv Φc w‖ ≤ L := by
  obtain ⟨M, hM⟩ := norm_Φc_le hc
  refine ⟨M / (c - c'), fun w hw => ?_⟩
  have hr : 0 < c - c' := sub_pos.mpr hcc
  have hcl : closedBall w (c - c') ⊆ Sc c := fun z hz => by
    rw [mem_Sc]; rw [mem_Sc] at hw
    have h1 : |z.im - w.im| ≤ c - c' := by
      have := Complex.abs_im_le_norm (z - w)
      rw [mem_closedBall, dist_eq_norm] at hz
      simp only [Complex.sub_im] at this
      linarith
    have := abs_sub_abs_le_abs_sub z.im w.im
    linarith
  apply Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr
  · apply DifferentiableOn.diffContOnCl
    rw [closure_ball w hr.ne']
    exact differentiableOn_Φc.mono (hcl.trans (Sc_subset_S hc))
  · exact fun z hz => hM z (hcl (sphere_subset_closedBall hz))

/-- **Lipschitz along horizontal lines**: on `|Im w| ≤ c' < π/8`,
`‖Φc(w + v) − Φc(w)‖ ≤ L |v|` for real `v`. -/
theorem lipschitz_Φc {c' : ℝ} (hc' : c' < π / 8) :
    ∃ L, 0 ≤ L ∧ ∀ w ∈ Sc c', ∀ v : ℝ, ‖Φc (v + w) - Φc w‖ ≤ L * |v| := by
  obtain ⟨L, hL⟩ := norm_deriv_Φc_le (c := (c' + π / 8) / 2) (c' := c') (by linarith) (by linarith)
  refine ⟨max L 0, le_max_right _ _, fun w hw v => ?_⟩
  have hvw : (v : ℂ) + w ∈ Sc c' := by rw [mem_Sc] at hw ⊢; simpa using hw
  have h := (convex_Sc c').norm_image_sub_le_of_norm_deriv_le
    (fun z hz => (differentiableOn_Φc.differentiableAt
      ((isOpen_S _).mem_nhds (Sc_subset_S (by linarith) hz))))
    (fun z hz => (hL z hz).trans (le_max_left L 0)) hw hvw
  simpa [Complex.norm_real] using h

lemma continuousOn_Φc : ContinuousOn Φc (S (π / 8)) := differentiableOn_Φc.continuousOn

lemma Φc_zero_ne : Φc 0 ≠ 0 := by
  have := Φc_ofReal 0
  rw [Complex.ofReal_zero] at this
  rw [this, Complex.ofReal_ne_zero]
  exact (DeBruijnNewman.Φ_pos le_rfl).ne'

end DbnConverse.Newman
