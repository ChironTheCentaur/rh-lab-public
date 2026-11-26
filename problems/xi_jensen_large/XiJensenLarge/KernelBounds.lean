import XiTaylor

/-!
# Riemann's kernel `Φ` against its first term

`ω(u) = exp(9u − π e^{4u})`. On `[0, ∞)`, `c·ω ≤ Φ ≤ C·ω` with `c = 2π² − 3π > 0`
(`Φ` dominates its first term, all terms being positive) and an explicit `C`
(termwise comparison with a geometric series). With `u = e^y` the moments become
integrals over the whole line (`moment_eq_integral`).
-/

open Real MeasureTheory Set Filter DeBruijnNewman

noncomputable section

namespace XiJensenLarge

/-- The first-term profile `ω(u) = exp(9u − π e^{4u})` of Riemann's kernel. -/
def ω (u : ℝ) : ℝ := exp (9 * u - π * exp (4 * u))

lemma ω_pos (u : ℝ) : 0 < ω u := exp_pos _

/-- The lower constant `2π² − 3π`. -/
def cω : ℝ := 2 * π ^ 2 - 3 * π

lemma cω_pos : 0 < cω := by
  unfold cω
  have := pi_gt_three
  nlinarith

lemma cω_mul_ω_le_Φ {u : ℝ} (hu : 0 ≤ u) : cω * ω u ≤ Φ u := by
  have h0 : phiTerm 0 u ≤ Φ u :=
    (summable_phiTerm u).le_tsum 0 (fun j _ => (phiTerm_pos j hu).le)
  refine le_trans ?_ h0
  have h59 : exp (5 * u) ≤ exp (9 * u) := exp_le_exp.2 (by linarith)
  have hpi : 0 < π := pi_pos
  simp only [phiTerm, cω, ω, Nat.cast_zero, zero_add, one_pow, mul_one]
  rw [show 9 * u - π * exp (4 * u) = 9 * u + (-π * exp (4 * u)) by ring, exp_add]
  have he : 0 < exp (-π * exp (4 * u)) := exp_pos _
  have : (2 * π ^ 2 - 3 * π) * exp (9 * u) ≤ 2 * π ^ 2 * exp (9 * u) - 3 * π * exp (5 * u) := by
    nlinarith
  calc (2 * π ^ 2 - 3 * π) * (exp (9 * u) * exp (-π * exp (4 * u)))
      = ((2 * π ^ 2 - 3 * π) * exp (9 * u)) * exp (-π * exp (4 * u)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right this he.le

/-- The upper constant. -/
def Cω : ℝ := 48 * exp 1 * π ^ 2 * (1 - exp (-5))⁻¹

lemma phiTerm_le {u : ℝ} (hu : 0 ≤ u) (m : ℕ) :
    phiTerm m u ≤ 48 * exp 1 * π ^ 2 * exp (-5) ^ m * ω u := by
  have hpi : 0 < π := pi_pos
  have hpi3 := pi_gt_three
  have hm : (0 : ℝ) ≤ m := m.cast_nonneg
  have h4u : 1 ≤ exp (4 * u) := one_le_exp (by linarith)
  -- drop the negative part
  have h1 : phiTerm m u ≤ 2 * π ^ 2 * ((m : ℝ) + 1) ^ 4 * exp (9 * u) *
      exp (-π * ((m : ℝ) + 1) ^ 2 * exp (4 * u)) := by
    unfold phiTerm
    have : 0 ≤ 3 * π * ((m : ℝ) + 1) ^ 2 * exp (5 * u) := by positivity
    have he := exp_pos (-π * ((m : ℝ) + 1) ^ 2 * exp (4 * u))
    nlinarith
  -- `(m+1)⁴ ≤ 24 e^{m+1}`
  have h2 : ((m : ℝ) + 1) ^ 4 ≤ 24 * exp ((m : ℝ) + 1) := by
    have := pow_div_factorial_le_exp ((m : ℝ) + 1) (by linarith) 4
    norm_num [Nat.factorial] at this
    linarith
  -- `e^{−π(m+1)² e^{4u}} ≤ e^{−π e^{4u}} e^{−6m}`
  have h3 : exp (-π * ((m : ℝ) + 1) ^ 2 * exp (4 * u)) ≤
      exp (-π * exp (4 * u)) * exp (-6 * m) := by
    rw [← exp_add]
    refine exp_le_exp.2 ?_
    have : π * ((m : ℝ) + 1) ^ 2 * exp (4 * u) = π * exp (4 * u) + π * (m ^ 2 + 2 * m) * exp (4 * u) := by
      ring
    have h5 : π * (m ^ 2 + 2 * m) ≤ π * (m ^ 2 + 2 * m) * exp (4 * u) :=
      le_mul_of_one_le_right (by positivity) h4u
    have h6 : 6 * (m : ℝ) ≤ π * (m ^ 2 + 2 * m) := by nlinarith
    nlinarith
  have hω : ω u = exp (9 * u) * exp (-π * exp (4 * u)) := by
    rw [ω, ← exp_add]; ring_nf
  have hgeom : exp (-5) ^ m = exp (-5 * m) := by rw [← exp_nat_mul]; ring_nf
  have he1 : exp ((m : ℝ) + 1) * exp (-6 * m) = exp 1 * exp (-5 * m) := by
    rw [← exp_add, ← exp_add]; ring_nf
  calc phiTerm m u ≤ 2 * π ^ 2 * ((m : ℝ) + 1) ^ 4 * exp (9 * u) *
        exp (-π * ((m : ℝ) + 1) ^ 2 * exp (4 * u)) := h1
    _ ≤ 2 * π ^ 2 * (24 * exp ((m : ℝ) + 1)) * exp (9 * u) *
        (exp (-π * exp (4 * u)) * exp (-6 * m)) := by
      gcongr
    _ = 48 * π ^ 2 * (exp ((m : ℝ) + 1) * exp (-6 * m)) *
        (exp (9 * u) * exp (-π * exp (4 * u))) := by ring
    _ = 48 * exp 1 * π ^ 2 * exp (-5) ^ m * ω u := by
      rw [he1, hω, hgeom]; ring

lemma Φ_le_Cω_mul_ω {u : ℝ} (hu : 0 ≤ u) : Φ u ≤ Cω * ω u := by
  have hr0 : 0 ≤ exp (-5) := (exp_pos _).le
  have hr1 : exp (-5) < 1 := exp_lt_one_iff.2 (by norm_num)
  have hs : Summable fun m : ℕ => 48 * exp 1 * π ^ 2 * exp (-5) ^ m * ω u := by
    have := (summable_geometric_of_lt_one hr0 hr1).mul_left (48 * exp 1 * π ^ 2)
    simpa only [mul_assoc] using this.mul_right (ω u)
  have h := (summable_phiTerm u).tsum_le_tsum (phiTerm_le hu) hs
  refine h.trans (le_of_eq ?_)
  rw [tsum_mul_right, tsum_mul_left, tsum_geometric_of_lt_one hr0 hr1, Cω]

lemma Cω_pos : 0 < Cω := by
  unfold Cω
  have : exp (-5) < 1 := exp_lt_one_iff.2 (by norm_num)
  have : 0 < (1 - exp (-5))⁻¹ := inv_pos.2 (by linarith)
  have := pi_pos
  positivity

/-! ### The substitution `u = e^y` -/

/-- `∫_0^∞ Φ(u) uᵏ du = ∫_ℝ Φ(e^y) e^{(k+1)y} dy`. -/
lemma moment_eq_integral (k : ℕ) :
    XiTaylor.moment k = ∫ y, Φ (exp y) * exp (((k : ℝ) + 1) * y) := by
  rw [XiTaylor.moment, ← integral_comp_exp]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp only [smul_eq_mul]
  rw [← exp_nat_mul, show ((k : ℝ) + 1) * y = k * y + y by ring, exp_add]
  ring

lemma integrable_moment (k : ℕ) :
    Integrable (fun y => Φ (exp y) * exp (((k : ℝ) + 1) * y)) := by
  have h := (integrable_comp_exp (fun u => Φ u * u ^ k)).2 (XiTaylor.integrable_Φ_mul_pow k)
  refine h.congr (Eventually.of_forall fun y => ?_)
  simp only [smul_eq_mul]
  rw [← exp_nat_mul, show ((k : ℝ) + 1) * y = k * y + y by ring, exp_add]
  ring

end XiJensenLarge
