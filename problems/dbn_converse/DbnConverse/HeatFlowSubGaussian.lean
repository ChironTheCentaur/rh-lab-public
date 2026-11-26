import DbnConverse.HeatFlowApprox
import DbnConverse.HeatFlowStirling

/-!
# Heat-flow rung D4d-4: `SubGaussian` proved

Polymath15, arXiv:1904.12438v2 (e-print sha256 1be3bc38…), debruijn.tex before (htz-expand): "the functions
`r₀ₙ`, `R₀_N` grow sub-Gaussianly along horizontal lines, so the Gaussian averages defining `r_{t,n}`, `R_{t,N}`
converge absolutely". D4d-3 (`HeatFlowApprox.lean`) carried this as the named statement `Approx.SubGaussian`.
This file proves it, with no hypotheses:

* `slowB_Mcal` — `‖𝓜(s + c v)‖ ≤ exp g(v)` with `g(v) ≤ ε v² + C_ε` for every `ε > 0`, from the explicit vertical
  Stirling formula of D4d-2 (`Stirling.Gamma_eq_exp`, `Stirling.norm_theta_le`), valid for every real part.
* `norm_sin_line` — on the Riemann–Siegel line `w = N + 1/2 + e^{iπ/4}τ`, `|sin πw| ≥ 1`.
* `slowB_IN` — the same sub-Gaussian bound for `I_N(s + c v)`: on the line, `|w^{−s}| ≤ e^{π|Im s|} |w|^{−Re s}`,
  `|e^{iπw²}| = e^{−π(τ² + √2(N+1/2)τ)}`, and `|w|^{|σ|}` is absorbed by the Gaussian in `τ` at a cost
  `e^{|σ| log(1+|σ|)}`, still sub-Gaussian in `v`.
* `subGaussian : Approx.SubGaussian`.

Consequence: `decomp39` (Polymath (htz-expand) = HB (decomposition)) now rests on `RSFormula` and `RSResidues` only,
and `approxDisk_of_props'` / `deBruijnNewmanConstant_le_heatFlow_of_approxProps'` drop the `SubGaussian` argument.
-/

open Complex MeasureTheory Set Filter Topology
open scoped Real

noncomputable section

namespace DbnConverse.HeatFlow.SubGaussian

open DbnConverse.HeatFlow.Approx DeBruijnNewman DbnConverse.HeatFlow.Normalizer DbnConverse.HeatFlow.Perturb
  DbnConverse.HeatFlow.Assembly DbnConverse.HeatFlow.PointBounds DbnConverse.HeatFlow.Certificate DbnConverse.HeatFlow

/-! ### Sub-Gaussian exponents -/

/-- `g` is a sub-Gaussian exponent: `g v ≤ ε v² + C_ε` for every `ε > 0`. -/
def SlowE (g : ℝ → ℝ) : Prop := ∀ ε > 0, ∃ C : ℝ, ∀ v, g v ≤ ε * v ^ 2 + C

/-- `f` grows sub-Gaussianly: `‖f v‖ ≤ exp (g v)` for a sub-Gaussian exponent `g`. -/
def SlowB (f : ℝ → ℂ) : Prop := ∃ g, SlowE g ∧ ∀ v, ‖f v‖ ≤ Real.exp (g v)

lemma SlowE.const (K : ℝ) : SlowE fun _ => K := fun ε hε =>
  ⟨K, fun v => by have := mul_nonneg hε.le (sq_nonneg v); linarith⟩

lemma SlowE.add {g h : ℝ → ℝ} (hg : SlowE g) (hh : SlowE h) : SlowE fun v => g v + h v := by
  intro ε hε
  obtain ⟨C1, h1⟩ := hg (ε / 2) (by positivity)
  obtain ⟨C2, h2⟩ := hh (ε / 2) (by positivity)
  exact ⟨C1 + C2, fun v => by have := h1 v; have := h2 v; linarith⟩

lemma SlowE.smul {g : ℝ → ℝ} (hg : SlowE g) {c : ℝ} (hc : 0 ≤ c) : SlowE fun v => c * g v := by
  intro ε hε
  obtain ⟨C, h⟩ := hg (ε / (c + 1)) (by positivity)
  refine ⟨c * C, fun v => ?_⟩
  have h1 := mul_le_mul_of_nonneg_left (h v) hc
  have h2 : c * (ε / (c + 1)) ≤ ε := by
    rw [mul_div_assoc', div_le_iff₀ (by linarith)]; nlinarith
  have h3 : c * (ε / (c + 1) * v ^ 2 + C) = c * (ε / (c + 1)) * v ^ 2 + c * C := by ring
  have h4 := mul_le_mul_of_nonneg_right h2 (sq_nonneg v)
  linarith

lemma SlowE.mono {g h : ℝ → ℝ} (hh : SlowE h) (hgh : ∀ v, g v ≤ h v) : SlowE g := fun ε hε => by
  obtain ⟨C, hC⟩ := hh ε hε
  exact ⟨C, fun v => (hgh v).trans (hC v)⟩

lemma SlowE.abs : SlowE fun v => |v| := fun ε hε => by
  refine ⟨1 / (4 * ε), fun v => ?_⟩
  show |v| ≤ ε * v ^ 2 + 1 / (4 * ε)
  have h0 : 0 ≤ (2 * ε * |v| - 1) ^ 2 / (4 * ε) := by positivity
  have hv : |v| ^ 2 = v ^ 2 := sq_abs v
  have e : ε * v ^ 2 + 1 / (4 * ε) - |v| = (2 * ε * |v| - 1) ^ 2 / (4 * ε) := by
    field_simp; rw [← hv]; ring
  linarith

/-- Linear growth `a + b|v|` (`b ≥ 0`). -/
lemma SlowE.lin (a : ℝ) {b : ℝ} (hb : 0 ≤ b) : SlowE fun v => a + b * |v| :=
  (SlowE.const a).add (SlowE.abs.smul hb)

/-- `log(1+u) ≤ δ u − log δ` for `u ≥ 0`, `0 < δ ≤ 1`… in the form we use: `log(1+u) ≤ δ(1+u) − 1 − log δ`. -/
lemma log_one_add_le {u δ : ℝ} (hu : 0 ≤ u) (hδ : 0 < δ) :
    Real.log (1 + u) ≤ δ * (1 + u) - 1 - Real.log δ := by
  have h := Real.log_le_sub_one_of_pos (show 0 < δ * (1 + u) by positivity)
  rw [Real.log_mul hδ.ne' (by linarith)] at h
  linarith

/-- `U log(1+U)` with `U = a + b|v|` (`a, b ≥ 0`) is a sub-Gaussian exponent. -/
lemma SlowE.ulog {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    SlowE fun v => (a + b * |v|) * Real.log (1 + (a + b * |v|)) := by
  intro ε hε
  set δ := ε / (4 * b ^ 2 + 1) with hδdef
  have hδ : 0 < δ := by positivity
  set K := |δ - 1 - Real.log δ|
  obtain ⟨C, hC⟩ := (SlowE.abs.smul (mul_nonneg hb (abs_nonneg (δ - 1 - Real.log δ)))) (ε / 2) (by positivity)
  refine ⟨2 * δ * a ^ 2 + a * K + C, fun v => ?_⟩
  set U := a + b * |v|
  have hU : 0 ≤ U := by positivity
  have hl := log_one_add_le hU hδ
  have h1 : U * Real.log (1 + U) ≤ U * (δ * (1 + U) - 1 - Real.log δ) := mul_le_mul_of_nonneg_left hl hU
  have h2 : U * (δ * (1 + U) - 1 - Real.log δ) = δ * U ^ 2 + U * (δ - 1 - Real.log δ) := by ring
  have h3 : U * (δ - 1 - Real.log δ) ≤ U * K := mul_le_mul_of_nonneg_left (le_abs_self _) hU
  have hsq : U ^ 2 ≤ 2 * a ^ 2 + 2 * b ^ 2 * v ^ 2 := by
    have : |v| ^ 2 = v ^ 2 := sq_abs v
    nlinarith [sq_nonneg (a - b * |v|)]
  have h4 : δ * U ^ 2 ≤ 2 * δ * a ^ 2 + 2 * δ * b ^ 2 * v ^ 2 := by nlinarith
  have h5 : 2 * δ * b ^ 2 ≤ ε / 2 := by
    rw [hδdef]
    rw [show 2 * (ε / (4 * b ^ 2 + 1)) * b ^ 2 = ε * (2 * b ^ 2) / (4 * b ^ 2 + 1) by ring,
      div_le_iff₀ (by positivity)]
    nlinarith [sq_nonneg b]
  have h6 : 2 * δ * b ^ 2 * v ^ 2 ≤ ε / 2 * v ^ 2 := mul_le_mul_of_nonneg_right h5 (sq_nonneg v)
  have h7 : U * K = a * K + b * K * |v| := by ring
  have h8 := hC v
  simp only at h8
  have h9 : b * K * |v| = b * |δ - 1 - Real.log δ| * |v| := rfl
  nlinarith

/-! ### `SlowB` algebra and the integrability criterion -/

lemma SlowB.mul {f g : ℝ → ℂ} (hf : SlowB f) (hg : SlowB g) : SlowB fun v => f v * g v := by
  obtain ⟨a, ha, hfa⟩ := hf
  obtain ⟨b, hb, hgb⟩ := hg
  refine ⟨fun v => a v + b v, ha.add hb, fun v => ?_⟩
  rw [norm_mul, Real.exp_add]
  exact mul_le_mul (hfa v) (hgb v) (norm_nonneg _) (Real.exp_pos _).le

lemma norm_gauss (v : ℝ) : ‖cexp (-(v : ℂ) ^ 2)‖ = Real.exp (-v ^ 2) := by
  rw [show -(v : ℂ) ^ 2 = ((-v ^ 2 : ℝ) : ℂ) by push_cast; ring, Complex.norm_exp_ofReal]

/-- A sub-Gaussian function times `e^{−v²}` is integrable. -/
lemma integrable_of_slowB {f : ℝ → ℂ} (hm : AEStronglyMeasurable f volume) (hf : SlowB f) :
    Integrable fun v : ℝ => cexp (-(v : ℂ) ^ 2) * f v := by
  obtain ⟨g, hg, hfg⟩ := hf
  obtain ⟨C, hC⟩ := hg (1 / 2) (by norm_num)
  refine ((integrable_exp_neg_mul_sq (b := 1 / 2) (by norm_num)).const_mul (Real.exp C)).mono'
    ((Continuous.aestronglyMeasurable (by fun_prop)).mul hm) (Eventually.of_forall fun v => ?_)
  rw [norm_mul, norm_gauss]
  calc Real.exp (-v ^ 2) * ‖f v‖ ≤ Real.exp (-v ^ 2) * Real.exp (1 / 2 * v ^ 2 + C) :=
        mul_le_mul_of_nonneg_left ((hfg v).trans (Real.exp_le_exp.2 (hC v))) (Real.exp_pos _).le
    _ = Real.exp C * Real.exp (-(1 / 2) * v ^ 2) := by
        rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring

/-! ### The Gamma factor (explicit vertical Stirling, D4d-2) -/

/-- `|log ‖w‖| ≤ |log τ| + log(1 + |Re w|/τ)` with `τ = |Im w| > 0`. -/
lemma abs_log_norm_le {w : ℂ} (hw : w.im ≠ 0) :
    |Real.log ‖w‖| ≤ |Real.log (|w.im|)| + Real.log (1 + (|w.re|) / (|w.im|)) := by
  have hτ : 0 < |w.im| := abs_pos.2 hw
  have h1 : |w.im| ≤ ‖w‖ := Complex.abs_im_le_norm w
  have h2 : ‖w‖ ≤ |w.re| + |w.im| := Complex.norm_le_abs_re_add_abs_im w
  have hpos : 0 < ‖w‖ := lt_of_lt_of_le hτ h1
  have hl0 : 0 ≤ Real.log (1 + (|w.re|) / (|w.im|)) :=
    Real.log_nonneg (le_add_of_nonneg_right (by have := abs_nonneg w.re; positivity))
  have hsplit : |w.re| + |w.im| = |w.im| * (1 + (|w.re|) / (|w.im|)) := by field_simp; ring
  rw [abs_le]
  constructor
  · have := Real.log_le_log hτ h1
    have := neg_abs_le (Real.log |w.im|)
    linarith
  · have h3 := Real.log_le_log hpos h2
    rw [hsplit, Real.log_mul hτ.ne' (by positivity)] at h3
    have := le_abs_self (Real.log |w.im|)
    linarith

/-- Explicit growth bound for `Γ` off the real axis, every real part (from `Stirling.Gamma_eq_exp`). -/
lemma norm_Gamma_le {w : ℂ} (hw : w.im ≠ 0) :
    ‖Gamma w‖ ≤ Real.exp (|w.re - 1 / 2| * |Real.log ‖w‖| + π * |w.im| + |w.re| + Real.log (2 * π) / 2 +
      (1 / (12 * |w.im|) + 1 / (24 * w.im ^ 2))) := by
  rw [Stirling.Gamma_eq_exp hw, Complex.norm_exp]
  apply Real.exp_le_exp.2
  have hθ := (Complex.re_le_norm (Stirling.theta w)).trans (Stirling.norm_theta_le hw)
  have hre : ((w - 1 / 2) * log w - w + ((Real.log (2 * π) / 2 : ℝ) : ℂ) + Stirling.theta w).re =
      (w.re - 1 / 2) * Real.log ‖w‖ - w.im * arg w - w.re + Real.log (2 * π) / 2 + (Stirling.theta w).re := by
    simp [Complex.log_re, Complex.log_im]
  rw [hre]
  have e1 : (w.re - 1 / 2) * Real.log ‖w‖ ≤ |w.re - 1 / 2| * |Real.log ‖w‖| := by
    rw [← abs_mul]; exact le_abs_self _
  have e2 : -(w.im * arg w) ≤ π * |w.im| := by
    have := Complex.abs_arg_le_pi w
    have h : |w.im * arg w| ≤ |w.im| * π := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left this (abs_nonneg _)
    have := neg_abs_le (w.im * arg w)
    have := neg_le_abs (w.im * arg w)
    linarith
  have e3 : -w.re ≤ |w.re| := neg_le_abs _
  linarith

/-! ### `𝓜` along a horizontal line -/

variable (s : ℂ) (c : ℝ)

/-- The horizontal line `p(v) = s + c v`. -/
abbrev pL (v : ℝ) : ℂ := s + (c : ℂ) * (v : ℂ)

lemma pL_re (v : ℝ) : (pL s c v).re = s.re + c * v := by simp [pL]

lemma pL_im (v : ℝ) : (pL s c v).im = s.im := by simp [pL]

lemma abs_pL_re_le (v : ℝ) : |(pL s c v).re| ≤ |s.re| + |c| * |v| := by
  rw [pL_re, ← abs_mul]; exact abs_add_le _ _

lemma norm_pL_le (v : ℝ) : ‖pL s c v‖ ≤ ‖s‖ + |c| * |v| := by
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]

lemma slowB_poly : SlowB fun v => pL s c v * (pL s c v - 1) / 16 := by
  refine ⟨fun v => 2 * (‖s‖ + |c| * |v|), (SlowE.lin _ (abs_nonneg c)).smul (by norm_num), fun v => ?_⟩
  set x := ‖pL s c v‖
  have hx : 0 ≤ x := norm_nonneg _
  have h1 : ‖pL s c v * (pL s c v - 1) / 16‖ ≤ x * (x + 1) := by
    rw [norm_div, norm_mul, Complex.norm_ofNat]
    have : ‖pL s c v - 1‖ ≤ x + 1 := (norm_sub_le _ _).trans (by simp [x])
    have := mul_le_mul_of_nonneg_left this hx
    have : 0 ≤ x * ‖pL s c v - 1‖ := by positivity
    linarith [div_le_self this (by norm_num : (1 : ℝ) ≤ 16)]
  have h2 : x * (x + 1) ≤ Real.exp x * Real.exp x := by
    have a1 : x ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
    have a2 : x + 1 ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
    exact mul_le_mul a1 a2 (by linarith) (Real.exp_pos _).le
  rw [← Real.exp_add] at h2
  have h3 : Real.exp (x + x) ≤ Real.exp (2 * (‖s‖ + |c| * |v|)) := by
    apply Real.exp_le_exp.2; have := norm_pL_le s c v; linarith
  linarith

lemma slowB_piPow : SlowB fun v => (π : ℂ) ^ (-pL s c v / 2) := by
  refine ⟨fun v => Real.log π * (|s.re| + |c| * |v|), (SlowE.lin _ (abs_nonneg c)).smul
    (Real.log_nonneg (by linarith [Real.pi_gt_three])), fun v => ?_⟩
  rw [Complex.norm_cpow_eq_rpow_re_of_pos Real.pi_pos, Real.rpow_def_of_pos Real.pi_pos]
  apply Real.exp_le_exp.2
  have hl : 0 ≤ Real.log π := Real.log_nonneg (by linarith [Real.pi_gt_three])
  have hre : (-pL s c v / 2).re = -(pL s c v).re / 2 := by simp
  rw [hre]
  have := abs_pL_re_le s c v
  have h2 : -(pL s c v).re / 2 ≤ |s.re| + |c| * |v| := by
    have := neg_le_abs (pL s c v).re; have := abs_nonneg (pL s c v).re; linarith
  exact mul_le_mul_of_nonneg_left h2 hl

lemma slowB_Gamma (hs : s.im ≠ 0) : SlowB fun v => Gamma (pL s c v / 2) := by
  set τ := |s.im| / 2 with hτdef
  have hτ : 0 < τ := by have := abs_pos.2 hs; positivity
  -- `U v = |Re p(v)/2| / τ`, bounded by a linear function
  set a := |s.re| / 2 / τ
  set b := |c| / 2 / τ
  have ha : 0 ≤ a := by positivity
  have hb : 0 ≤ b := by positivity
  let g : ℝ → ℝ := fun v => (τ * (a + b * |v|) + 1 / 2) * |Real.log τ| +
    τ * ((a + b * |v|) * Real.log (1 + (a + b * |v|))) + (a + b * |v|) / 2 + π * τ + τ * (a + b * |v|) +
    Real.log (2 * π) / 2 + (1 / (12 * τ) + 1 / (24 * τ ^ 2))
  have hg : SlowE g := by
    have l2 := (((SlowE.lin a hb).smul hτ.le).add (SlowE.const (1 / 2))).smul (abs_nonneg (Real.log τ))
    have l3 := (SlowE.ulog ha hb).smul hτ.le
    have l4 := (SlowE.lin a hb).smul (show (0 : ℝ) ≤ 1 / 2 by norm_num)
    have l5 := (SlowE.lin a hb).smul hτ.le
    have := (((l2.add l3).add l4).add l5).add
      (SlowE.const (π * τ + Real.log (2 * π) / 2 + (1 / (12 * τ) + 1 / (24 * τ ^ 2))))
    exact this.mono (fun v => le_of_eq (by simp only [g]; ring))
  refine ⟨g, hg, fun v => ?_⟩
  set w := pL s c v / 2
  have hwim : w.im = s.im / 2 := by simp [w, pL_im]
  have hw : w.im ≠ 0 := by rw [hwim]; exact div_ne_zero hs two_ne_zero
  have habsim : |w.im| = τ := by rw [hwim, abs_div, abs_two]
  have hR : |w.re| ≤ τ * (a + b * |v|) := by
    have hwre : w.re = (pL s c v).re / 2 := by simp [w]
    rw [hwre, abs_div, abs_two]
    have := abs_pL_re_le s c v
    have e : τ * (a + b * |v|) = (|s.re| + |c| * |v|) / 2 := by
      simp only [a, b]; field_simp
    rw [e]; linarith
  refine (norm_Gamma_le hw).trans (Real.exp_le_exp.2 ?_)
  rw [habsim]
  have hlog := abs_log_norm_le hw
  rw [habsim] at hlog
  set U := a + b * |v| with hUdef
  have hU : 0 ≤ U := by positivity
  have hRU : (|w.re|) / τ ≤ U := by rw [div_le_iff₀ hτ]; linarith
  have hl1 : Real.log (1 + (|w.re|) / τ) ≤ Real.log (1 + U) :=
    Real.log_le_log (by positivity) (by linarith)
  have hl0 : 0 ≤ Real.log (1 + (|w.re|) / τ) := Real.log_nonneg (le_add_of_nonneg_right (by positivity))
  have hlU : Real.log (1 + U) ≤ U := by
    have := Real.log_le_sub_one_of_pos (show 0 < 1 + U by linarith); linarith
  have hA : |w.re - 1 / 2| ≤ τ * U + 1 / 2 := by
    have := abs_sub (w.re) (1 / 2); rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at this; linarith
  have hB : |Real.log ‖w‖| ≤ |Real.log τ| + Real.log (1 + U) := by linarith
  have hAB : |w.re - 1 / 2| * |Real.log ‖w‖| ≤ (τ * U + 1 / 2) * (|Real.log τ| + Real.log (1 + U)) :=
    mul_le_mul hA hB (abs_nonneg _) (by have := abs_nonneg w.re; nlinarith)
  have hexp : (τ * U + 1 / 2) * (|Real.log τ| + Real.log (1 + U)) =
      (τ * U + 1 / 2) * |Real.log τ| + τ * (U * Real.log (1 + U)) + 1 / 2 * Real.log (1 + U) := by ring
  have hw2 : 1 / (24 * w.im ^ 2) = 1 / (24 * τ ^ 2) := by rw [← sq_abs w.im, habsim]
  rw [hw2]
  simp only [g]
  rw [← hUdef]
  nlinarith

lemma slowB_Mcal (hs : s.im ≠ 0) : SlowB fun v => Mcal (pL s c v) := by
  have := ((slowB_poly s c).mul (slowB_piPow s c)).mul (slowB_Gamma s c hs)
  simpa [Mcal, neg_div] using this

lemma slowB_natPow (hs : s.im ≠ 0) (n : ℕ) : SlowB fun v => (n : ℂ) ^ (-pL s c v) := by
  refine ⟨fun v => |Real.log n| * (|s.re| + |c| * |v|), (SlowE.lin _ (abs_nonneg c)).smul (abs_nonneg _),
    fun v => ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hne : -pL s c v ≠ 0 := by
      intro h
      have := congrArg Complex.im h
      rw [neg_im, pL_im, zero_im] at this
      exact hs (by linarith)
    show ‖((0 : ℕ) : ℂ) ^ (-pL s c v)‖ ≤ Real.exp (|Real.log ((0 : ℕ) : ℝ)| * (|s.re| + |c| * |v|))
    rw [Nat.cast_zero, Complex.zero_cpow hne, norm_zero]; positivity
  · rw [Complex.norm_natCast_cpow_of_pos hn, Real.rpow_def_of_pos (by exact_mod_cast hn)]
    apply Real.exp_le_exp.2
    have hl : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn)
    have : (-pL s c v).re = -(pL s c v).re := by simp
    rw [this, abs_of_nonneg hl]
    have h1 := abs_pL_re_le s c v
    have h2 := neg_le_abs (pL s c v).re
    exact mul_le_mul_of_nonneg_left (by linarith) hl

/-! ### The Riemann–Siegel line `w = N + 1/2 + e^{iπ/4} τ` -/

/-- `h = √2/2 = cos(π/4) = sin(π/4)`. -/
abbrev hh : ℝ := Real.sqrt 2 / 2

lemma hh_sq : hh ^ 2 = 1 / 2 := by
  rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num

lemma hh_pos : 0 < hh := by positivity

lemma hh_le_one : hh ≤ 1 := by nlinarith [hh_sq, hh_pos]

lemma exp_pi4 : cexp (π / 4 * I) = (hh : ℂ) + (hh : ℂ) * I := by
  rw [show (π : ℂ) / 4 = ((π / 4 : ℝ) : ℂ) by push_cast; ring, Complex.exp_mul_I, ← Complex.ofReal_cos,
    ← Complex.ofReal_sin, Real.cos_pi_div_four, Real.sin_pi_div_four]

/-- The point of the line at parameter `τ`. -/
abbrev wL (N : ℕ) (τ : ℝ) : ℂ := (N : ℂ) + 1 / 2 + cexp (π / 4 * I) * τ

lemma wL_eq (N : ℕ) (τ : ℝ) : wL N τ = (((N : ℝ) + 1 / 2 + hh * τ : ℝ) : ℂ) + ((hh * τ : ℝ) : ℂ) * I := by
  rw [wL, exp_pi4]; push_cast; ring

lemma wL_re (N : ℕ) (τ : ℝ) : (wL N τ).re = (N : ℝ) + 1 / 2 + hh * τ := by
  rw [wL_eq]; simp

lemma wL_im (N : ℕ) (τ : ℝ) : (wL N τ).im = hh * τ := by
  rw [wL_eq]; simp

lemma norm_wL_ge (N : ℕ) (τ : ℝ) : 1 / 3 ≤ ‖wL N τ‖ := by
  have h2 : ‖wL N τ‖ ^ 2 = ((N : ℝ) + 1 / 2 + hh * τ) ^ 2 + (hh * τ) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, wL_re, wL_im]; ring
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have h8 : 1 / 8 ≤ ‖wL N τ‖ ^ 2 := by
    rw [h2]
    have : ((N : ℝ) + 1 / 2 + hh * τ) ^ 2 + (hh * τ) ^ 2 - ((N : ℝ) + 1 / 2) ^ 2 / 2 =
        ((N : ℝ) + 1 / 2 + 2 * (hh * τ)) ^ 2 / 2 := by ring
    nlinarith [sq_nonneg ((N : ℝ) + 1 / 2 + 2 * (hh * τ))]
  by_contra hc
  push_neg at hc
  have := norm_nonneg (wL N τ)
  nlinarith

lemma wL_ne_zero (N : ℕ) (τ : ℝ) : wL N τ ≠ 0 := fun h => by
  have := norm_wL_ge N τ; rw [h, norm_zero] at this; linarith

lemma norm_wL_le (N : ℕ) (τ : ℝ) : ‖wL N τ‖ ≤ (N : ℝ) + 1 / 2 + 2 * |τ| := by
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  rw [wL_re, wL_im]
  have h1 : |hh * τ| ≤ |τ| := by
    rw [abs_mul, abs_of_pos hh_pos]; exact mul_le_of_le_one_left (abs_nonneg _) hh_le_one
  have h2 : |(N : ℝ) + 1 / 2 + hh * τ| ≤ (N : ℝ) + 1 / 2 + |hh * τ| := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_of_nonneg (by positivity)]
  linarith

lemma norm_exp_wL (N : ℕ) (τ : ℝ) :
    ‖cexp (π * I * wL N τ ^ 2)‖ ≤ Real.exp (-π * τ ^ 2 + 2 * π * ((N : ℝ) + 1 / 2) * |τ|) := by
  rw [Complex.norm_exp]
  apply Real.exp_le_exp.2
  have hre : ((π : ℂ) * I * wL N τ ^ 2).re = -π * (2 * (wL N τ).re * (wL N τ).im) := by
    simp [pow_two, Complex.mul_re, Complex.mul_im]; ring
  rw [hre, wL_re, wL_im]
  have hN : (0 : ℝ) ≤ (N : ℝ) + 1 / 2 := by positivity
  have h1 : -(hh * τ) ≤ |τ| := by
    have : |hh * τ| ≤ |τ| := by
      rw [abs_mul, abs_of_pos hh_pos]; exact mul_le_of_le_one_left (abs_nonneg _) hh_le_one
    linarith [neg_le_abs (hh * τ)]
  have e : -π * (2 * ((N : ℝ) + 1 / 2 + hh * τ) * (hh * τ)) =
      -π * τ ^ 2 * (2 * hh ^ 2) + 2 * π * ((N : ℝ) + 1 / 2) * (-(hh * τ)) := by ring
  rw [e, hh_sq]
  have := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 2 * π * ((N : ℝ) + 1 / 2))
  nlinarith

lemma den_eq (w : ℂ) : cexp (π * I * w) - cexp (-(π * I * w)) = 2 * I * Complex.sin (π * w) := by
  rw [Complex.sin, show -(↑π * w) * I = -(↑π * I * w) by ring, show ↑π * w * I = ↑π * I * w by ring]
  linear_combination (cexp (↑π * I * w) - cexp (-(↑π * I * w))) * I_sq

lemma sin_sq_le_sinh_sq (y : ℝ) : Real.sin y ^ 2 ≤ Real.sinh y ^ 2 := by
  have h1 : Real.sin y ^ 2 ≤ y ^ 2 := Real.sin_sq_le_sq
  have h2 : |y| ≤ |Real.sinh y| := by
    rw [Real.abs_sinh]; exact Real.self_le_sinh_iff.2 (abs_nonneg y)
  have h3 : y ^ 2 ≤ Real.sinh y ^ 2 := by
    rw [← sq_abs y, ← sq_abs (Real.sinh y)]; exact pow_le_pow_left₀ (abs_nonneg _) h2 2
  linarith

/-- **`|sin πw| ≥ 1` on the Riemann–Siegel line**: `|sin(x+iy)|² = sin²x + sinh²y`, and on the line
`sin²x = cos²y`, `sinh² y ≥ sin² y`. -/
lemma norm_sin_line (N : ℕ) (τ : ℝ) : 1 ≤ ‖Complex.sin (π * wL N τ)‖ := by
  set y := π * (hh * τ)
  have hpw : (π : ℂ) * wL N τ = ((N * π + π / 2 + y : ℝ) : ℂ) + ((y : ℝ) : ℂ) * I := by
    rw [wL_eq]; simp only [y, hh]; push_cast; ring
  rw [hpw, Complex.sin_add_mul_I, ← Complex.ofReal_sin, ← Complex.ofReal_cos, ← Complex.ofReal_cosh,
    ← Complex.ofReal_sinh, show ∀ a b c d : ℝ, (a : ℂ) * (b : ℂ) + (c : ℂ) * (d : ℂ) * I =
      ((a * b : ℝ) : ℂ) + ((c * d : ℝ) : ℂ) * I from fun a b c d => by push_cast; ring,
    Complex.norm_add_mul_I]
  rw [Real.le_sqrt (by norm_num) (by positivity), one_pow]
  have hs : Real.sin (N * π + π / 2 + y) = Real.cos (N * π) * Real.cos y := by
    rw [Real.sin_add, Real.sin_add_pi_div_two, Real.cos_add_pi_div_two, Real.sin_nat_mul_pi]; ring
  have hc : Real.cos (N * π + π / 2 + y) = -(Real.cos (N * π) * Real.sin y) := by
    rw [Real.cos_add, Real.sin_add_pi_div_two, Real.cos_add_pi_div_two, Real.sin_nat_mul_pi]; ring
  have hN : Real.cos (N * π) ^ 2 = 1 := by
    rw [Real.cos_nat_mul_pi, ← pow_mul, mul_comm, pow_mul]; simp
  rw [hs, hc]
  have hch := Real.cosh_sq y
  have hsc := Real.sin_sq_add_cos_sq y
  have hss := sin_sq_le_sinh_sq y
  have e : (Real.cos (N * π) * Real.cos y * Real.cosh y) ^ 2 + (-(Real.cos (N * π) * Real.sin y) * Real.sinh y) ^ 2
      = Real.cos (N * π) ^ 2 * (Real.cos y ^ 2 * Real.cosh y ^ 2 + Real.sin y ^ 2 * Real.sinh y ^ 2) := by ring
  rw [e, hN, one_mul, hch]
  nlinarith [sq_nonneg (Real.sinh y), sq_nonneg (Real.cos y)]

lemma norm_den_ge (N : ℕ) (τ : ℝ) :
    2 ≤ ‖cexp (π * I * wL N τ) - cexp (-(π * I * wL N τ))‖ := by
  rw [den_eq, norm_mul, norm_mul, Complex.norm_I, Complex.norm_ofNat, mul_one]
  linarith [norm_sin_line N τ]

/-- `|log ‖w‖| ≤ log 3 + log(1 + (N+1/2) + 2|τ|)` on the line. -/
lemma abs_log_norm_wL (N : ℕ) (τ : ℝ) :
    |Real.log ‖wL N τ‖| ≤ Real.log 3 + Real.log (1 + ((N : ℝ) + 1 / 2 + 2 * |τ|)) := by
  have h1 := norm_wL_ge N τ
  have h2 := norm_wL_le N τ
  have hpos : 0 < ‖wL N τ‖ := by linarith
  have hl3 : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
  have hlY : 0 ≤ Real.log (1 + ((N : ℝ) + 1 / 2 + 2 * |τ|)) := Real.log_nonneg (le_add_of_nonneg_right (by positivity))
  rw [abs_le]
  constructor
  · have := Real.log_le_log (by norm_num) h1
    rw [one_div, Real.log_inv] at this
    linarith
  · have := Real.log_le_log hpos (h2.trans (by linarith : (N : ℝ) + 1 / 2 + 2 * |τ| ≤
      1 + ((N : ℝ) + 1 / 2 + 2 * |τ|)))
    linarith

/-- The `τ`-profile `exp(−πτ² + B|τ|)`. -/
abbrev prof (B τ : ℝ) : ℝ := Real.exp (-π * τ ^ 2 + B * |τ|)

lemma integrable_prof (B : ℝ) : Integrable (prof B) := by
  refine ((integrable_exp_neg_mul_sq (b := π / 2) (by positivity)).const_mul
    (Real.exp (B ^ 2 / (2 * π)))).mono' (Continuous.aestronglyMeasurable (by fun_prop))
    (Eventually.of_forall fun τ => ?_)
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_add]
  apply Real.exp_le_exp.2
  have hπ := Real.pi_pos
  have key : 0 ≤ π / 2 * (|τ| - B / π) ^ 2 := by positivity
  have hτ : |τ| ^ 2 = τ ^ 2 := sq_abs τ
  have e : π / 2 * (|τ| - B / π) ^ 2 = π / 2 * |τ| ^ 2 - B * |τ| + B ^ 2 / (2 * π) := by
    field_simp; ring
  rw [e, hτ] at key
  nlinarith

/-- `K(p) = π|Im p| + |Re p| log 3 + (N + 3/2) + |Re p| log(1 + |Re p|)`. -/
abbrev Kp (N : ℕ) (p : ℂ) : ℝ :=
  π * |p.im| + |p.re| * Real.log 3 + (1 + ((N : ℝ) + 1 / 2)) + |p.re| * Real.log (1 + |p.re|)

/-- `B_N = 2 + 2π(N + 1/2)`. -/
abbrev BN (N : ℕ) : ℝ := 2 + 2 * π * ((N : ℝ) + 1 / 2)

/-- **Pointwise kernel bound on the line.** -/
lemma norm_rsKer_le (N : ℕ) (p : ℂ) (τ : ℝ) :
    ‖rsKer p (wL N τ)‖ ≤ 1 / 2 * Real.exp (Kp N p) * prof (BN N) τ := by
  set w := wL N τ
  set σ := p.re
  set a : ℝ := (N : ℝ) + 1 / 2
  have hw0 := wL_ne_zero N τ
  unfold rsKer
  rw [norm_div, norm_mul]
  -- the power
  have hpow : ‖w ^ (-p)‖ ≤ Real.exp (π * |p.im|) * Real.exp (|σ| * |Real.log ‖w‖|) := by
    rw [Complex.norm_cpow_of_ne_zero hw0, Real.rpow_def_of_pos (norm_pos_iff.2 hw0), div_eq_mul_inv,
      ← Real.exp_neg, mul_comm, neg_re, neg_im]
    apply mul_le_mul
    · apply Real.exp_le_exp.2
      have := Complex.abs_arg_le_pi w
      have h : |arg w * -p.im| ≤ π * |p.im| := by
        rw [abs_mul, abs_neg]; exact mul_le_mul_of_nonneg_right this (abs_nonneg _)
      linarith [neg_abs_le (arg w * -p.im)]
    · apply Real.exp_le_exp.2
      calc Real.log ‖w‖ * -σ ≤ |Real.log ‖w‖ * -σ| := le_abs_self _
        _ = |σ| * |Real.log ‖w‖| := by rw [abs_mul, abs_neg, mul_comm]
    · exact (Real.exp_pos _).le
    · exact (Real.exp_pos _).le
  -- `|σ| |log ‖w‖| ≤ |σ| log 3 + (1 + a + 2|τ|) + |σ| log(1 + |σ|)`
  have hlog : |σ| * |Real.log ‖w‖| ≤ |σ| * Real.log 3 + (1 + a + 2 * |τ|) + |σ| * Real.log (1 + |σ|) := by
    have h1 := mul_le_mul_of_nonneg_left (abs_log_norm_wL N τ) (abs_nonneg σ)
    have hu : 0 ≤ a + 2 * |τ| := by positivity
    have h2 := log_one_add_le hu (show 0 < 1 / (1 + |σ|) by positivity)
    rw [one_div, Real.log_inv, ← one_div] at h2
    have h3 := mul_le_mul_of_nonneg_left h2 (abs_nonneg σ)
    have h4 : |σ| * (1 / (1 + |σ|) * (1 + (a + 2 * |τ|))) ≤ 1 + (a + 2 * |τ|) := by
      rw [← mul_assoc]
      apply mul_le_of_le_one_left (by positivity)
      rw [mul_one_div, div_le_one (by positivity)]; linarith
    have e : |σ| * (1 / (1 + |σ|) * (1 + (a + 2 * |τ|)) - 1 - -Real.log (1 + |σ|)) =
        |σ| * (1 / (1 + |σ|) * (1 + (a + 2 * |τ|))) - |σ| + |σ| * Real.log (1 + |σ|) := by ring
    rw [e] at h3
    have := abs_nonneg σ
    simp only [a] at *
    nlinarith
  have hexp := norm_exp_wL N τ
  have hden := norm_den_ge N τ
  have hnum : ‖w ^ (-p)‖ * ‖cexp (π * I * w ^ 2)‖ ≤
      Real.exp (π * |p.im|) * Real.exp (|σ| * Real.log 3 + (1 + a + 2 * |τ|) + |σ| * Real.log (1 + |σ|)) *
        Real.exp (-π * τ ^ 2 + 2 * π * a * |τ|) := by
    apply mul_le_mul _ hexp (norm_nonneg _) (by positivity)
    exact hpow.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 hlog) (Real.exp_pos _).le)
  rw [div_le_iff₀ (by linarith)]
  refine hnum.trans ?_
  have e : Real.exp (π * |p.im|) * Real.exp (|σ| * Real.log 3 + (1 + a + 2 * |τ|) + |σ| * Real.log (1 + |σ|)) *
        Real.exp (-π * τ ^ 2 + 2 * π * a * |τ|) = Real.exp (Kp N p) * prof (BN N) τ := by
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; simp only [Kp, BN, a, σ]; ring
  rw [e]
  have : 0 ≤ Real.exp (Kp N p) * prof (BN N) τ := by positivity
  nlinarith

/-- `J_N = ∫ exp(−πτ² + B_N|τ|) dτ`. -/
abbrev JN (N : ℕ) : ℝ := ∫ τ, prof (BN N) τ

lemma norm_IN_le (N : ℕ) (p : ℂ) : ‖IN N p‖ ≤ 1 / 2 * Real.exp (Kp N p) * JN N := by
  have hn : ‖-cexp (π / 4 * I)‖ = 1 := by
    rw [norm_neg, show (π : ℂ) / 4 * I = ((π / 4 : ℝ) : ℂ) * I by push_cast; ring, Complex.norm_exp_ofReal_mul_I]
  unfold IN
  rw [norm_mul, hn, one_mul]
  show ‖∫ τ, rsKer p (wL N τ)‖ ≤ _
  refine (norm_integral_le_of_norm_le ((integrable_prof (BN N)).const_mul (1 / 2 * Real.exp (Kp N p)))
    (Eventually.of_forall fun τ => norm_rsKer_le N p τ)).trans (le_of_eq ?_)
  rw [integral_const_mul]

lemma slowB_IN (N : ℕ) : SlowB fun v => IN N (pL s c v) := by
  have hJ : 0 ≤ JN N := integral_nonneg fun τ => (Real.exp_pos _).le
  set A := |s.re|
  have hA : 0 ≤ A := abs_nonneg _
  let g : ℝ → ℝ := fun v => JN N + π * |s.im| + Real.log 3 * (A + |c| * |v|) + (1 + ((N : ℝ) + 1 / 2)) +
    (A + |c| * |v|) * Real.log (1 + (A + |c| * |v|))
  have hg : SlowE g :=
    ((((SlowE.const (JN N + π * |s.im|)).add ((SlowE.lin A (abs_nonneg c)).smul
      (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 3)))).add (SlowE.const (1 + ((N : ℝ) + 1 / 2)))).add (SlowE.ulog hA (abs_nonneg c))).mono
      (fun v => le_of_eq (by simp only [g]))
  refine ⟨g, hg, fun v => (norm_IN_le N _).trans ?_⟩
  set u := |(pL s c v).re|
  have hu : u ≤ A + |c| * |v| := abs_pL_re_le s c v
  have hu0 : 0 ≤ u := abs_nonneg _
  have hl3 : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
  have hK : Kp N (pL s c v) ≤ π * |s.im| + Real.log 3 * (A + |c| * |v|) + (1 + ((N : ℝ) + 1 / 2)) +
      (A + |c| * |v|) * Real.log (1 + (A + |c| * |v|)) := by
    simp only [Kp, pL_im]
    have h1 : u * Real.log 3 ≤ Real.log 3 * (A + |c| * |v|) := by nlinarith
    have h2 : u * Real.log (1 + u) ≤ (A + |c| * |v|) * Real.log (1 + (A + |c| * |v|)) :=
      mul_le_mul hu (Real.log_le_log (by linarith) (by linarith)) (Real.log_nonneg (by linarith)) (by linarith)
    linarith
  have hJe : 1 / 2 * JN N ≤ Real.exp (JN N) := by
    have := Real.add_one_le_exp (JN N); linarith
  calc 1 / 2 * Real.exp (Kp N (pL s c v)) * JN N = (1 / 2 * JN N) * Real.exp (Kp N (pL s c v)) := by ring
    _ ≤ Real.exp (JN N) * Real.exp (π * |s.im| + Real.log 3 * (A + |c| * |v|) + (1 + ((N : ℝ) + 1 / 2)) +
      (A + |c| * |v|) * Real.log (1 + (A + |c| * |v|))) :=
        mul_le_mul hJe (Real.exp_le_exp.2 hK) (Real.exp_pos _).le (Real.exp_pos _).le
    _ = Real.exp (g v) := by rw [← Real.exp_add]; congr 1; simp only [g]; ring

/-! ### Measurability along the line -/

lemma continuous_Mcal (hs : s.im ≠ 0) : Continuous fun v => Mcal (pL s c v) := by
  have hpL : Continuous (pL s c) := by fun_prop
  have hG : Continuous fun v => Gamma (pL s c v / 2) := by
    rw [continuous_iff_continuousAt]
    intro v
    refine (Complex.differentiableAt_Gamma _ fun m h => ?_).continuousAt.comp (hpL.div_const 2).continuousAt
    have := congrArg Complex.im h
    simp [pL_im] at this
    exact hs this
  have hpi : Continuous fun v => (π : ℂ) ^ (-pL s c v / 2) :=
    (hpL.neg.div_const 2).const_cpow (Or.inl (by exact_mod_cast Real.pi_pos.ne'))
  unfold Mcal
  exact ((hpL.mul (hpL.sub continuous_const)).div_const 16 |>.mul hpi).mul hG

lemma aesm_r0 (hs : s.im ≠ 0) (n : ℕ) : AEStronglyMeasurable (fun v => r0 n (pL s c v)) volume := by
  unfold r0
  refine (continuous_Mcal s c hs).aestronglyMeasurable.mul ?_
  exact (Measurable.pow measurable_const (by fun_prop)).aestronglyMeasurable

lemma aesm_R0 (hs : s.im ≠ 0) (N : ℕ) : AEStronglyMeasurable (fun v => R0 N (pL s c v)) volume := by
  unfold R0
  refine (continuous_Mcal s c hs).aestronglyMeasurable.mul ?_
  unfold IN
  refine AEStronglyMeasurable.const_mul ?_ _
  have hm : Measurable fun q : ℝ × ℝ => rsKer (pL s c q.1) ((N : ℂ) + 1 / 2 + cexp (π / 4 * I) * q.2) := by
    unfold rsKer pL
    fun_prop
  exact hm.aestronglyMeasurable.integral_prod_right'

/-! ### The theorem -/

/-- **`SubGaussian` (Polymath, before (htz-expand)) holds**: for every `t > 0`, `Im s ≠ 0`, `n`, `N`, the
Gaussian averages defining `r_{t,n}(s)` and `R_{t,N}(s)` converge absolutely. No hypotheses. -/
theorem subGaussian : SubGaussian := by
  intro t _ s hs n N
  refine ⟨?_, ?_⟩
  · exact integrable_of_slowB (f := fun v => r0 n (pL s (Real.sqrt t) v)) (aesm_r0 s _ hs n)
      ((slowB_Mcal s _ hs).mul (slowB_natPow s _ hs n))
  · exact integrable_of_slowB (f := fun v => R0 N (pL s (Real.sqrt t) v)) (aesm_R0 s _ hs N)
      ((slowB_Mcal s _ hs).mul (slowB_IN s _ N))

/-! ### Corollaries: the D4d-3 assembly without `SubGaussian` -/

/-- Polymath (htz-expand) = HB (decomposition) from `RSFormula` and `RSResidues` alone. -/
theorem decomp39' (hRS : RSFormula) (hRes : RSResidues) {t : ℝ} (ht : 0 < t) {z : ℂ} (hz : z.re ≠ 0) (N : ℕ) :
    H t z = ∑ n ∈ Finset.Icc 1 N, rt t n (vOf z) + ∑ n ∈ Finset.Icc 1 N, starF (rt t n) (wOf z)
      + Rt t N (vOf z) + starF (Rt t N) (wOf z) :=
  decomp39 hRS hRes subGaussian ht hz N

/-- **`ApproxDisk X` from eight named statements** (D4d-3's nine, `SubGaussian` now proved). -/
theorem approxDisk_of_props' (hRS : RSFormula) (hRes : RSResidues) (hAr : AriasRS)
    (hRA : RemainderFromArias) (hNo : NormaliseR) (hS : SummandErr) (hW : MainWeights)
    (hF : FrozenWeights) : Assembly.ApproxDisk X :=
  approxDisk_of_props hRS hRes subGaussian hAr hRA hNo hS hW hF

/-- D4c-5c's `Λ ≤ 0.13963` with `ApproxDisk X` replaced by the eight remaining named statements. -/
theorem deBruijnNewmanConstant_le_heatFlow_of_approxProps' {b : ℝ} (hb1 : 1 / 2 ≤ b) (hb2 : b ≤ 7 / 8)
    (hb : DbnConverse.ZetaZeroFreeRight b) (hhead : LogDeriv.HeadLemma X)
    (hRS : RSFormula) (hRes : RSResidues) (hAr : AriasRS) (hRA : RemainderFromArias)
    (hNo : NormaliseR) (hS : SummandErr) (hW : MainWeights) (hF : FrozenWeights)
    (hs : Rows.RowScalarsAll) (hk : ∀ i < 24, LogDeriv.TopSimpleAttain i) :
    DeBruijnNewman.deBruijnNewmanConstant ≤ ((13963 / 100000 : ℝ) : EReal) :=
  deBruijnNewmanConstant_le_heatFlow_of_approxProps hb1 hb2 hb hhead hRS hRes subGaussian hAr hRA hNo hS hW hF hs hk

end DbnConverse.HeatFlow.SubGaussian
