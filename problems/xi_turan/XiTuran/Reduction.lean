import XiTuran.Chebyshev
import XiTuran.Family

/-!
# From `(log Φ)''' < 0` to the Turán inequalities for `γ`

`N3 = Φ'''Φ² − 3Φ''Φ'Φ + 2Φ'³ = Φ³ (log Φ)'''`. If `N3 < 0` on `(0, ∞)` then `(log Φ)''` is strictly
decreasing on `[0, ∞)`, so `(log Φ)' = Φ'/Φ` is concave there; since it vanishes at `0` (`Φ` is even),
`(log Φ)'(t)/t` is nonincreasing and `ψ(t) = −Φ'(t)/(tΦ(t))` is nondecreasing on `(0, ∞)`. That is the
hypothesis of `turan_of_monotoneOn`, and with `XiTaylor.xiGamma_eq_moment` it gives

  `γ(m)γ(m+2) ≤ γ(m+1)²`                       (`xiGamma_turan_of_N3_neg`).

The sign of `N3` itself is proved in `XiTuran.Positivity` (certificate + dominant term).
-/

open Real MeasureTheory Set Filter Topology
open scoped Nat

noncomputable section

namespace XiTuran

open DeBruijnNewman

/-- `Φ^{(k)}` as a shorthand. -/
local notation "f" => phiD

lemma phiD_zero_pos (u : ℝ) : 0 < f 0 u := by
  rw [phiD_zero]
  rcases le_total 0 u with h | h
  · exact Φ_pos h
  · rw [← Φ_neg]; exact Φ_pos (by linarith)

/-- `N3 = Φ'''Φ² − 3Φ''Φ'Φ + 2Φ'³ = Φ³ (log Φ)'''`. -/
def N3 (u : ℝ) : ℝ := f 3 u * f 0 u ^ 2 - 3 * f 2 u * f 1 u * f 0 u + 2 * f 1 u ^ 3

/-- `L1 = Φ'/Φ = (log Φ)'`. -/
def L1 (u : ℝ) : ℝ := f 1 u / f 0 u

/-- `L2 = (Φ''Φ − Φ'²)/Φ² = (log Φ)''`. -/
def L2 (u : ℝ) : ℝ := (f 2 u * f 0 u - f 1 u ^ 2) / f 0 u ^ 2

lemma hasDerivAt_L1 (u : ℝ) : HasDerivAt L1 (L2 u) u := by
  have h0 := (phiD_zero_pos u).ne'
  have h := (hasDerivAt_phiD 1 u).div (hasDerivAt_phiD 0 u) h0
  unfold L1 L2
  convert h using 1
  field_simp

lemma hasDerivAt_L2 (u : ℝ) : HasDerivAt L2 (N3 u / f 0 u ^ 3) u := by
  have h0 := (phiD_zero_pos u).ne'
  have h := (((hasDerivAt_phiD 2 u).mul (hasDerivAt_phiD 0 u)).sub
    ((hasDerivAt_phiD 1 u).pow 2)).div ((hasDerivAt_phiD 0 u).pow 2) (pow_ne_zero 2 h0)
  simp only [Pi.mul_apply, Pi.sub_apply, Pi.pow_apply, Nat.reduceAdd, Nat.cast_ofNat,
    Nat.add_one_sub_one, pow_one, zero_add] at h
  unfold L2 N3
  convert h using 1
  field_simp
  ring

lemma L1_zero : L1 0 = 0 := by
  unfold L1; rw [phiD_odd_zero 1 odd_one, zero_div]

/-- `N3 < 0` on `(0, ∞)` ⇒ `ψ(t) = −Φ'(t)/(tΦ(t))` is nondecreasing on `(0, ∞)`. -/
theorem monotoneOn_psi_of_N3_neg (hN : ∀ u, 0 < u → N3 u < 0) :
    MonotoneOn (fun t => -f 1 t / (t * f 0 t)) (Ioi 0) := by
  have hint : interior (Ici (0 : ℝ)) = Ioi 0 := interior_Ici
  -- (log Φ)'' is strictly decreasing on [0, ∞)
  have hL2 : StrictAntiOn L2 (Ici 0) := by
    refine strictAntiOn_of_deriv_neg (convex_Ici 0)
      (fun u _ => (hasDerivAt_L2 u).continuousAt.continuousWithinAt) ?_
    rw [hint]
    intro u hu
    rw [(hasDerivAt_L2 u).deriv]
    exact div_neg_of_neg_of_pos (hN u hu) (pow_pos (phiD_zero_pos u) 3)
  -- so (log Φ)' is concave on [0, ∞)
  have hderiv : deriv L1 = L2 := funext fun u => (hasDerivAt_L1 u).deriv
  have hconc : ConcaveOn ℝ (Ici 0) L1 := by
    refine AntitoneOn.concaveOn_of_deriv (convex_Ici 0)
      (fun u _ => (hasDerivAt_L1 u).continuousAt.continuousWithinAt)
      (fun u _ => (hasDerivAt_L1 u).differentiableAt.differentiableWithinAt) ?_
    rw [hderiv, hint]
    exact (hL2.mono Ioi_subset_Ici_self).antitoneOn
  -- slope from 0: L1 t / t is nonincreasing
  intro s hs t ht hst
  have hs' : (0 : ℝ) < s := hs
  have ht' : (0 : ℝ) < t := ht
  have key : s / t * L1 t ≤ L1 s := by
    have := hconc.2 (show t ∈ Ici (0 : ℝ) from mem_Ici.mpr ht'.le)
      (show (0 : ℝ) ∈ Ici (0 : ℝ) from mem_Ici.mpr le_rfl)
      (show (0 : ℝ) ≤ s / t from div_nonneg hs'.le ht'.le)
      (show (0 : ℝ) ≤ 1 - s / t by rw [sub_nonneg, div_le_one ht']; exact hst)
      (show s / t + (1 - s / t) = 1 by ring)
    simp only [smul_eq_mul, mul_zero, add_zero, L1_zero] at this
    have e : s / t * t = s := by field_simp
    rwa [e] at this
  have e1 : ∀ x, 0 < x → -f 1 x / (x * f 0 x) = -(L1 x / x) := fun x hx => by
    unfold L1; have := (phiD_zero_pos x).ne'; have := hx.ne'; field_simp
  simp only
  rw [e1 s hs', e1 t ht', neg_le_neg_iff, div_le_div_iff₀ ht' hs']
  have := mul_le_mul_of_nonneg_left key ht'.le
  have e2 : t * (s / t * L1 t) = L1 t * s := by field_simp
  linarith

/-- **Turán inequalities for the even moments of Φ, given `N3 < 0` on `(0, ∞)`.** -/
theorem moment_turan_of_N3_neg (hN : ∀ u, 0 < u → N3 u < 0) (m : ℕ) :
    (2 * m + 1) * XiTaylor.moment (2 * m) * XiTaylor.moment (2 * m + 4) ≤
      (2 * m + 3) * XiTaylor.moment (2 * m + 2) ^ 2 := by
  have h := turan_of_monotoneOn (hasDerivAt_phiD 0)
    (fun t _ => phiD_zero_pos t) (fun k => integrableOn_G_mul_pow _ k)
    (fun k => integrableOn_G_mul_pow _ k) (fun k => tendsto_pow_mul_G _ (k + 1))
    (monotoneOn_psi_of_N3_neg hN) m
  simpa only [XiTaylor.moment, phiD_zero] using h

/-- **Turán inequalities for GORZ's `γ`, given `N3 < 0` on `(0, ∞)`:** `γ(m)γ(m+2) ≤ γ(m+1)²`. -/
theorem xiGamma_turan_of_N3_neg (hN : ∀ u, 0 < u → N3 u < 0) (m : ℕ) :
    JensenPolya.xiGamma m * JensenPolya.xiGamma (m + 2) ≤ JensenPolya.xiGamma (m + 1) ^ 2 := by
  have h := moment_turan_of_N3_neg hN m
  rw [XiTaylor.xiGamma_eq_moment, XiTaylor.xiGamma_eq_moment, XiTaylor.xiGamma_eq_moment]
  have e1 : 2 * (m + 2) = 2 * m + 4 := by ring
  have e2 : 2 * (m + 1) = 2 * m + 2 := by ring
  rw [e1, e2]
  set a := XiTaylor.moment (2 * m)
  set b := XiTaylor.moment (2 * m + 2)
  set c := XiTaylor.moment (2 * m + 4)
  have ha := XiTaylor.moment_pos (2 * m)
  have hc := XiTaylor.moment_pos (2 * m + 4)
  have f1 : ((2 * m + 4)! : ℝ) = (2 * m + 4) * (2 * m + 3) * (2 * m + 2) * (2 * m + 1) * (2 * m)! := by
    rw [show 2 * m + 4 = (2 * m + 3) + 1 by ring, Nat.factorial_succ,
      show 2 * m + 3 = (2 * m + 2) + 1 by ring, Nat.factorial_succ,
      show 2 * m + 2 = (2 * m + 1) + 1 by ring, Nat.factorial_succ, Nat.factorial_succ]
    push_cast; ring
  have f2 : ((2 * m + 2)! : ℝ) = (2 * m + 2) * (2 * m + 1) * (2 * m)! := by
    rw [show 2 * m + 2 = (2 * m + 1) + 1 by ring, Nat.factorial_succ, Nat.factorial_succ]
    push_cast; ring
  have f3 : ((m + 2)! : ℝ) = (m + 2) * (m + 1) * m ! := by
    rw [Nat.factorial_succ, Nat.factorial_succ]; push_cast; ring
  have f4 : ((m + 1)! : ℝ) = (m + 1) * m ! := by
    rw [Nat.factorial_succ]; push_cast; ring
  rw [f1, f2, f3, f4]
  have hm : (0 : ℝ) < m ! := by exact_mod_cast m.factorial_pos
  have h2m : (0 : ℝ) < (2 * m)! := by exact_mod_cast (2 * m).factorial_pos
  have hmr : (0 : ℝ) ≤ m := m.cast_nonneg
  set R : ℝ := (64 * 4 ^ (m + 1) * ((m + 1) * m !) / ((2 * m + 2) * (2 * m + 1) * (2 * m)!)) ^ 2
  have eP : 64 * 4 ^ m * m ! / (2 * m)! * a *
      (64 * 4 ^ (m + 2) * ((m + 2) * (m + 1) * m !) /
        ((2 * m + 4) * (2 * m + 3) * (2 * m + 2) * (2 * m + 1) * (2 * m)!) * c) =
      R * ((2 * m + 1) / (2 * m + 3) * (a * c)) := by
    simp only [R]; field_simp; ring
  have eQ : (64 * 4 ^ (m + 1) * ((m + 1) * m !) / ((2 * m + 2) * (2 * m + 1) * (2 * m)!) * b) ^ 2 =
      R * b ^ 2 := by
    simp only [R]; ring
  rw [eP, eQ]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  linarith
