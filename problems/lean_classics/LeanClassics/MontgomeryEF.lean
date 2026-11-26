import LeanClassics.SelbergKernel
import LeanClassics.DigammaLip

/-!
# Montgomery's explicit formula, smoothed

Montgomery's pair-correlation argument (Montgomery 1973, "The pair correlation of zeros of the zeta function";
reference recalled, the paper was not re-read for this file) starts from an explicit formula expressing a zero sum
`∑_γ x^{iγ} w(t − γ)` by a Dirichlet polynomial `∑_n Λ(n) n^{−1/2−it} (…)` plus small terms, with a kernel that is
not compactly supported. Here the test function is any `g ∈ C²` with support in `[−a, a]`, so that zeta23's Weil
explicit formula applies directly.

For `L > a` and real `t` put `k(u) = g(u − L) e^{−itu}` (`mk`). Its transform is
`ĥ(z) = e^{i(z − t)L} ĝ(z − t)` (`paperFT_mk`). The explicit formula for `k` is `montgomery_identity`
(zero sum + prime sum = `ĥ(i/2) + ĥ(−i/2) +` Γ-term, exactly), and with the error terms bounded it reads
(`montgomery_explicit`)

  `∑_ρ m_ρ e^{i(γ_ρ − t)L} ĝ(γ_ρ − t) + ∑_n Λ(n) n^{−1/2} g(log n − L) n^{−it} = E(t)`,

  `‖E(t)‖ ≤ (‖g‖₁ + ‖g''‖₁) (KG + 2 e^a (e^{L/2} + e^{−L/2})/(1 + t²))`,

with `γ_ρ = (ρ − 1/2)/i` (`gammaOf`) and an absolute constant `KG` (`KG_nonneg`). This holds unconditionally;
under RH every `γ_ρ` is real (`montgomery_explicit_rh`). The mirror prime term `g(−log n − L)` vanishes
because `L > a`; the two pole terms are `ĥ(±i/2)`; the Γ-term is bounded uniformly in `t` and `L`
(`norm_gamma_term_le`) because `∫ ĥ = 2π k(0) = 0`, so `Re ψ(1/4 + ir/2)` may be replaced by
`Re ψ(1/4 + ir/2) − Re ψ(1/4 + it/2)`, which is `O(1 + log(1 + |r − t|))` (`abs_gammaBracket_sub_le_log`).

Not proved here: Montgomery's own (non-compactly supported) kernel, and anything about the mean
square of either side over `t` (the next rung).
-/

open Complex Filter Topology MeasureTheory Set
open scoped ArithmeticFunction

noncomputable section

namespace LeanClassics.MontgomeryEF

open Zeta23 Zeta23.XiPrime Zeta23.XiPrime.ZeroFree

local notation "C" => zetaZeroConfig.carrier

/-! ### The Γ-bracket is `log(2 + |r|) + O(1)` -/

lemma log_norm_le (r : ℝ) :
    |Real.log ‖(1 / 4 + I * (r : ℂ) / 2) + 2‖ - Real.log (2 + |r|)| ≤ 3 := by
  set w : ℂ := (1 / 4 + I * (r : ℂ) / 2) + 2
  have hre : w.re = 9 / 4 := by simp [w]; norm_num
  have him : w.im = r / 2 := by simp [w]
  have h1 : ‖w‖ ≤ 2 * (2 + |r|) := by
    refine (Complex.norm_le_abs_re_add_abs_im w).trans ?_
    rw [hre, him, abs_of_pos (by norm_num : (0:ℝ) < 9 / 4), abs_div, abs_two]; linarith [abs_nonneg r]
  have h2 : (2 + |r|) / 4 ≤ ‖w‖ := by
    have a1 := Complex.abs_re_le_norm w
    have a2 := Complex.abs_im_le_norm w
    rw [hre] at a1; rw [him, abs_div, abs_two] at a2
    norm_num at a1
    rcases le_total |r| 2 with h | h <;> linarith
  have hw0 : 0 < ‖w‖ := by linarith [abs_nonneg r]
  have hp : 0 < 2 + |r| := by linarith [abs_nonneg r]
  have u1 : Real.log ‖w‖ ≤ Real.log (2 * (2 + |r|)) := Real.log_le_log hw0 h1
  rw [Real.log_mul (by norm_num) hp.ne'] at u1
  have l2 : Real.log 2 ≤ 3 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num); linarith
  have u2 : Real.log ((2 + |r|) / 4) ≤ Real.log ‖w‖ := Real.log_le_log (by positivity) h2
  rw [Real.log_div hp.ne' (by norm_num)] at u2
  have l4 : Real.log 4 ≤ 3 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 4 by norm_num); linarith
  rw [abs_le]; constructor <;> linarith

/-- `|Re ψ(1/4 + ir/2) − log π − log(2 + |r|)| ≤ 12`. -/
theorem abs_gammaBracket_sub_log_le (r : ℝ) :
    |Zeta23.EF.gammaBracket r - Real.log (2 + |r|)| ≤ 12 := by
  set s : ℂ := 1 / 4 + I * (r : ℂ) / 2
  have hsre : s.re = 1 / 4 := by simp [s]
  have hshift := ZeroFreeBridge.digamma_eq_shift_sub (s := s) (by rw [hsre]; norm_num) 2
  have hre2 : (2 : ℝ) ≤ (s + ((2 : ℕ) : ℂ)).re := by simp [hsre]
  have hB := ZeroFreeBridge.norm_digamma_sub_log_le hre2
  have hB' : ‖Complex.digamma (s + ((2 : ℕ) : ℂ)) - Complex.log (s + ((2 : ℕ) : ℂ))‖ ≤ 4 / 5 := by
    refine hB.trans (le_of_eq ?_); simp [hsre]; norm_num
  have hs0 : 1 / 4 ≤ ‖s‖ := by have := Complex.abs_re_le_norm s; rw [hsre] at this; norm_num at this ⊢; linarith
  have hs1 : 5 / 4 ≤ ‖s + 1‖ := by
    have := Complex.abs_re_le_norm (s + 1); simp only [Complex.add_re, hsre, Complex.one_re] at this
    norm_num at this ⊢; linarith
  have hsum : ‖∑ k ∈ Finset.range 2, (s + (k : ℂ))⁻¹‖ ≤ 4 + 4 / 5 := by
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    refine (norm_add_le _ _).trans ?_
    simp only [Nat.cast_zero, add_zero, Nat.cast_one, norm_inv]
    have e1 : ‖s‖⁻¹ ≤ 4 := by
      rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
    have e2 : ‖s + 1‖⁻¹ ≤ 4 / 5 := by
      rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
    linarith
  have hlog : (Complex.log (s + ((2 : ℕ) : ℂ))).re = Real.log ‖s + 2‖ := by
    rw [Complex.log_re]; norm_num
  have hL : |Real.log ‖s + 2‖ - Real.log (2 + |r|)| ≤ 3 := log_norm_le r
  have hpi0 : 0 ≤ Real.log Real.pi := Real.log_nonneg (by linarith [Real.pi_gt_three])
  have hpi1 : Real.log Real.pi ≤ 3 := by
    have := Real.log_le_sub_one_of_pos Real.pi_pos; linarith [Real.pi_le_four]
  unfold Zeta23.EF.gammaBracket
  rw [hshift]
  have key : (Complex.digamma (s + ((2 : ℕ) : ℂ)) - ∑ k ∈ Finset.range 2, (s + (k : ℂ))⁻¹).re
      - Real.log ‖s + 2‖
      = (Complex.digamma (s + ((2 : ℕ) : ℂ)) - Complex.log (s + ((2 : ℕ) : ℂ))
          - ∑ k ∈ Finset.range 2, (s + (k : ℂ))⁻¹).re := by
    rw [Complex.sub_re, Complex.sub_re, Complex.sub_re, hlog]; ring
  have hk := Complex.abs_re_le_norm (Complex.digamma (s + ((2 : ℕ) : ℂ)) - Complex.log (s + ((2 : ℕ) : ℂ))
          - ∑ k ∈ Finset.range 2, (s + (k : ℂ))⁻¹)
  have hn := norm_sub_le (Complex.digamma (s + ((2 : ℕ) : ℂ)) - Complex.log (s + ((2 : ℕ) : ℂ)))
    (∑ k ∈ Finset.range 2, (s + (k : ℂ))⁻¹)
  rw [← key] at hk
  rw [abs_le] at hk hL ⊢
  constructor <;> nlinarith

/-- `log(2 + |r|) − log(2 + |t|) ≤ log(1 + |r − t|)`. -/
lemma log_two_add_sub_le (r t : ℝ) :
    Real.log (2 + |r|) - Real.log (2 + |t|) ≤ Real.log (1 + |r - t|) := by
  have ht : 0 < 2 + |t| := by linarith [abs_nonneg t]
  have hd : 0 < 1 + |r - t| := by linarith [abs_nonneg (r - t)]
  have h : 2 + |r| ≤ (2 + |t|) * (1 + |r - t|) := by
    have := abs_sub_abs_le_abs_sub r t
    nlinarith [abs_nonneg t, abs_nonneg (r - t)]
  have := Real.log_le_log (by linarith [abs_nonneg r]) h
  rw [Real.log_mul ht.ne' hd.ne'] at this
  linarith

/-- `|G(r) − G(t)| ≤ 24 + log(1 + |r − t|)` for the Γ-bracket `G`. -/
theorem abs_gammaBracket_sub_le_log (r t : ℝ) :
    |Zeta23.EF.gammaBracket r - Zeta23.EF.gammaBracket t| ≤ 24 + Real.log (1 + |r - t|) := by
  have h1 := abs_gammaBracket_sub_log_le r
  have h2 := abs_gammaBracket_sub_log_le t
  have h3 := log_two_add_sub_le r t
  have h4 := log_two_add_sub_le t r
  rw [abs_sub_comm t r] at h4
  rw [abs_le] at h1 h2 ⊢
  constructor <;> linarith

/-! ### The weight `w(v) = (24 + log(1 + |v|))/(1 + v²)` and the constant `KG` -/

/-- The weight that bounds the Γ-term. -/
def wG (v : ℝ) : ℝ := (24 + Real.log (1 + |v|)) / (1 + v ^ 2)

lemma continuous_wG : Continuous wG := by
  unfold wG
  refine Continuous.div (continuous_const.add (Continuous.log (by fun_prop) fun v => ?_)) (by fun_prop)
    fun v => by positivity
  have := abs_nonneg v; linarith

lemma wG_nonneg (v : ℝ) : 0 ≤ wG v := by
  unfold wG
  have : 0 ≤ Real.log (1 + |v|) := Real.log_nonneg (by linarith [abs_nonneg v])
  positivity

lemma integrable_wG : Integrable wG := by
  refine ((Selberg.integrable_hfun).const_mul 25).mono' continuous_wG.aestronglyMeasurable
    (Eventually.of_forall fun v => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (wG_nonneg v)]
  unfold wG
  have hl := Selberg.one_le_log_add_three v
  have h1 : Real.log (1 + |v|) ≤ Real.log (|v| + 3) :=
    Real.log_le_log (by linarith [abs_nonneg v]) (by linarith)
  have h2 : 24 + Real.log (1 + |v|) ≤ 25 * Real.log (|v| + 3) ^ 2 := by nlinarith
  rw [mul_div_assoc']
  exact div_le_div_of_nonneg_right h2 (by positivity)

/-- The absolute constant `KG = (1/2π) ∫ (24 + log(1 + |v|))/(1 + v²) dv` of the Γ-term bound. -/
def KG : ℝ := 1 / (2 * Real.pi) * ∫ v, wG v

lemma KG_nonneg : 0 ≤ KG := by
  unfold KG
  have : 0 ≤ ∫ v, wG v := integral_nonneg fun v => wG_nonneg v
  positivity

/-! ### The kernel `k(u) = g(u − L) e^{−itu}` -/

/-- Montgomery's kernel `k(u) = g(u − L) e^{−itu}`. -/
def mk (g : ℝ → ℂ) (L t : ℝ) (u : ℝ) : ℂ := g (u - L) * cexp (-(I * t * u))

/-- `‖g‖₁ + ‖g''‖₁`. -/
def Ng (g : ℝ → ℂ) : ℝ := (∫ u, ‖g u‖) + ∫ u, ‖deriv (deriv g) u‖

lemma Ng_nonneg (g : ℝ → ℂ) : 0 ≤ Ng g :=
  add_nonneg (integral_nonneg fun _ => norm_nonneg _) (integral_nonneg fun _ => norm_nonneg _)

variable {g : ℝ → ℂ} {a L t : ℝ}

lemma contDiff_mk (hg : ContDiff ℝ 2 g) : ContDiff ℝ 2 (mk g L t) := by
  unfold mk
  refine (hg.comp (contDiff_id.sub contDiff_const)).mul ?_
  have h1 : ContDiff ℝ 2 (fun u : ℝ => (u : ℂ)) := Complex.ofRealCLM.contDiff
  exact ((contDiff_const.mul h1).neg).cexp

lemma mk_supp (hsupp : ∀ v, g v ≠ 0 → |v| ≤ a) (u : ℝ) (h : mk g L t u ≠ 0) : |u| ≤ |L| + a := by
  have h1 := hsupp _ (left_ne_zero_of_mul h)
  have := abs_sub_abs_le_abs_sub u L
  linarith

lemma hasCompactSupport_mk (hsupp : ∀ v, g v ≠ 0 → |v| ≤ a) : HasCompactSupport (mk g L t) :=
  Zeta23.hasCompactSupport_of_support_subset_abs (mk_supp hsupp)

lemma integrable_mk (hg : ContDiff ℝ 2 g) (hsupp : ∀ v, g v ≠ 0 → |v| ≤ a) : Integrable (mk g L t) :=
  (contDiff_mk hg).continuous.integrable_of_hasCompactSupport (hasCompactSupport_mk hsupp)

/-- `ĥ(z) = e^{i(z − t)L} ĝ(z − t)`. -/
lemma paperFT_mk (z : ℂ) : paperFT (mk g L t) z = cexp (I * (z - t) * L) * paperFT g (z - t) := by
  have h := Selberg.paperFT_shift g 1 L (z - t)
  simp only [one_mul] at h
  rw [← h, paperFT_def, paperFT_def]
  congr 1; funext u; unfold mk
  rw [mul_assoc, ← Complex.exp_add]; congr 2; ring

lemma norm_cexp_mk (z : ℂ) : ‖cexp (I * (z - t) * L)‖ = Real.exp (-(z.im * L)) := by
  rw [Complex.norm_exp]; congr 1; simp [Complex.mul_re, Complex.mul_im]

/-- The pole terms: for `Re z = 0`, `|Im z| ≤ 1`, `‖ĥ(z)‖ ≤ e^{−L Im z} · 2 e^a (‖g‖₁ + ‖g''‖₁)/(1 + t²)`. -/
lemma norm_paperFT_mk_pole (hg : ContDiff ℝ 2 g) (ha : 0 ≤ a) (hsupp : ∀ v, g v ≠ 0 → |v| ≤ a)
    {z : ℂ} (hre : z.re = 0) (him : |z.im| ≤ 1) :
    ‖paperFT (mk g L t) z‖ ≤ Real.exp (-(z.im * L)) * (2 * Real.exp a * Ng g / (1 + t ^ 2)) := by
  rw [paperFT_mk, norm_mul, norm_cexp_mk]
  have hgi : Integrable g := hg.continuous.integrable_of_hasCompactSupport
    (Zeta23.hasCompactSupport_of_support_subset_abs hsupp)
  have h := Zeta23.WeilEF.norm_paperFT_le_uniform hg hgi ha hsupp (z := z - t) (by simpa using him)
  have e : (z - (t : ℂ)).re ^ 2 = t ^ 2 := by simp [hre]
  rw [e] at h
  exact mul_le_mul_of_nonneg_left h (Real.exp_pos _).le

/-- On the real line, `‖ĥ(r)‖ ≤ (‖g‖₁ + ‖g''‖₁)/(1 + (r − t)²)`. -/
lemma norm_paperFT_mk_real (hg : ContDiff ℝ 2 g) (hsupp : ∀ v, g v ≠ 0 → |v| ≤ a) (r : ℝ) :
    ‖paperFT (mk g L t) r‖ ≤ Ng g / (1 + (r - t) ^ 2) := by
  rw [paperFT_mk, norm_mul, norm_cexp_mk, Complex.ofReal_im, zero_mul, neg_zero, Real.exp_zero, one_mul,
    le_div_iff₀ (by positivity)]
  have h := Zeta23.EF.norm_paperFT_mul_one_add_sq_le hg hsupp (r - t)
  push_cast at h
  exact h

/-! ### The Γ-term -/

/-- The Γ-term of the explicit formula for `k` is bounded by `KG (‖g‖₁ + ‖g''‖₁)`, uniformly in `t` and `L > a`. -/
theorem norm_gamma_term_le (hg : ContDiff ℝ 2 g) (ha : 0 ≤ a) (hsupp : ∀ v, g v ≠ 0 → |v| ≤ a)
    (hL : a < L) (t : ℝ) :
    ‖(1 / (2 * Real.pi) : ℂ) * ∫ r : ℝ, paperFT (mk g L t) r * (Zeta23.EF.gammaBracket r : ℂ)‖
      ≤ Ng g * KG := by
  set φ : ℝ → ℂ := fun r => paperFT (mk g L t) r with hφdef
  have hmi := integrable_mk (L := L) (t := t) hg hsupp
  have hφc : Continuous φ := Zeta23.Taper.continuous_paperFT_ofReal hmi
  have hφb := norm_paperFT_mk_real (L := L) (t := t) hg hsupp
  have hdom : Integrable fun r : ℝ => Ng g / (1 + (r - t) ^ 2) := by
    have := (integrable_inv_one_add_sq.comp_sub_right t).const_mul (Ng g)
    refine this.congr (Eventually.of_forall fun r => ?_)
    simp [div_eq_mul_inv]
  have hφi : Integrable φ :=
    hdom.mono' hφc.aestronglyMeasurable (Eventually.of_forall hφb)
  -- `∫ ĥ = 2π k(0) = 0`
  have hφ0 : ∫ r, φ r = 0 := by
    have hF := Zeta23.EF.integrable_fourier_of_contDiff_two (contDiff_mk (L := L) (t := t) hg)
      (hasCompactSupport_mk hsupp)
    have hinv := Zeta23.EF.paper_inversion (contDiff_mk (L := L) (t := t) hg).continuous hmi hF 0
    have hk0 : mk g L t 0 = 0 := by
      unfold mk
      have : g (0 - L) = 0 := by
        by_contra h
        have := hsupp _ h
        rw [zero_sub, abs_neg, abs_of_pos (by linarith)] at this
        linarith
      rw [this, zero_mul]
    rw [hk0] at hinv
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one] at hinv
    have hpi : (1 / (2 * Real.pi) : ℂ) ≠ 0 := by
      have : (2 * Real.pi : ℂ) ≠ 0 := by exact_mod_cast (by positivity : (2 * Real.pi) ≠ 0)
      exact one_div_ne_zero this
    exact (mul_eq_zero.mp hinv.symm).resolve_left hpi
  set G := Zeta23.EF.gammaBracket
  set ψ : ℝ → ℂ := fun r => φ r * ((G r - G t : ℝ) : ℂ) with hψdef
  have hψb : ∀ r, ‖ψ r‖ ≤ Ng g * wG (r - t) := by
    intro r
    rw [hψdef, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have h1 := hφb r
    have h2 := abs_gammaBracket_sub_le_log r t
    have hw : Ng g / (1 + (r - t) ^ 2) * (24 + Real.log (1 + |r - t|)) = Ng g * wG (r - t) := by
      unfold wG; ring
    rw [← hw]
    exact mul_le_mul h1 h2 (abs_nonneg _) (div_nonneg (Ng_nonneg g) (by positivity))
  have hGc : Continuous G := Selberg.continuous_gammaBracket
  have hψi : Integrable ψ := by
    refine ((integrable_wG.comp_sub_right t).const_mul (Ng g)).mono' ?_ (Eventually.of_forall hψb)
    exact (hφc.mul (Complex.continuous_ofReal.comp ((hGc.sub continuous_const)))).aestronglyMeasurable
  have hsplit : (fun r => φ r * (G r : ℂ)) = fun r => ψ r + (G t : ℂ) * φ r := by
    funext r; rw [hψdef]; push_cast; ring
  have hI : ∫ r, φ r * (G r : ℂ) = ∫ r, ψ r := by
    rw [hsplit, integral_add hψi (hφi.const_mul _), integral_const_mul, hφ0, mul_zero, add_zero]
  show ‖(1 / (2 * Real.pi) : ℂ) * ∫ r, φ r * (G r : ℂ)‖ ≤ Ng g * KG
  rw [hI, norm_mul]
  have hn : ‖(1 / (2 * Real.pi) : ℂ)‖ = 1 / (2 * Real.pi) := by
    rw [show (1 / (2 * Real.pi) : ℂ) = ((1 / (2 * Real.pi) : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (by positivity)]
  rw [hn]
  have hle : ‖∫ r, ψ r‖ ≤ Ng g * ∫ v, wG v := by
    refine (norm_integral_le_of_norm_le ((integrable_wG.comp_sub_right t).const_mul (Ng g))
      (Eventually.of_forall hψb)).trans (le_of_eq ?_)
    rw [integral_const_mul, integral_sub_right_eq_self (fun v => wG v) t]
  unfold KG
  calc 1 / (2 * Real.pi) * ‖∫ r, ψ r‖ ≤ 1 / (2 * Real.pi) * (Ng g * ∫ v, wG v) :=
        mul_le_mul_of_nonneg_left hle (by positivity)
    _ = Ng g * (1 / (2 * Real.pi) * ∫ v, wG v) := by ring

/-! ### The explicit formula -/

open ArithmeticFunction in
/-- **The identity.** For `g ∈ C²` supported in `[−a, a]`, `L > a` and real `t`, with `k = mk g L t`:
  `∑_ρ m_ρ e^{i(γ_ρ − t)L} ĝ(γ_ρ − t) + ∑_n Λ(n) n^{−1/2} g(log n − L) n^{−it}
     = ĥ(i/2) + ĥ(−i/2) + (1/2π) ∫ ĥ(r) G(r) dr`. -/
theorem montgomery_identity (hg : ContDiff ℝ 2 g) (hsupp : ∀ v, g v ≠ 0 → |v| ≤ a) (hL : a < L) (t : ℝ) :
    (∑' ρ : C, (zeroMult (ρ : ℂ) : ℂ) * (cexp (I * (gammaOf ρ - t) * L) * paperFT g (gammaOf ρ - t)))
      + ∑' n : ℕ, ((Λ n / Real.sqrt n : ℝ) : ℂ) * (g (Real.log n - L) * cexp (-(I * t * Real.log n)))
      = paperFT (mk g L t) (I / 2) + paperFT (mk g L t) (-I / 2)
        + (1 / (2 * Real.pi) : ℂ) * ∫ r : ℝ, paperFT (mk g L t) r * (Zeta23.EF.gammaBracket r : ℂ) := by
  have hEF := (Zeta23.WeilEF.EF_lit_zeta zetaSeam (mk g L t) (contDiff_mk hg)
    (hasCompactSupport_mk hsupp)).2
  have e : ∑' ρ : C, (zeroMult (ρ : ℂ) : ℂ) * paperFT (mk g L t) (gammaOf ρ)
      = Zeta23.EF.literatureRHS (mk g L t) := hEF
  have hZ : ∑' ρ : C, (zeroMult (ρ : ℂ) : ℂ) * paperFT (mk g L t) (gammaOf ρ)
      = ∑' ρ : C, (zeroMult (ρ : ℂ) : ℂ) * (cexp (I * (gammaOf ρ - t) * L) * paperFT g (gammaOf ρ - t)) :=
    tsum_congr fun ρ => by rw [paperFT_mk]
  have hterm : ∀ n : ℕ, ((Λ n / Real.sqrt n : ℝ) : ℂ) * (mk g L t (Real.log n) + mk g L t (-Real.log n))
      = ((Λ n / Real.sqrt n : ℝ) : ℂ) * (g (Real.log n - L) * cexp (-(I * t * Real.log n))) := by
    intro n
    have h0 : g (-Real.log n - L) = 0 := by
      by_contra h
      have h1 := hsupp _ h
      have hn : 0 ≤ Real.log n := Real.log_natCast_nonneg n
      have ha : 0 ≤ a := (abs_nonneg _).trans h1
      rw [abs_of_neg (by linarith)] at h1
      linarith
    unfold mk
    rw [h0, zero_mul, add_zero]
  have hP : ∑' n : ℕ, ((Λ n / Real.sqrt n : ℝ) : ℂ) * (mk g L t (Real.log n) + mk g L t (-Real.log n))
      = ∑' n : ℕ, ((Λ n / Real.sqrt n : ℝ) : ℂ) * (g (Real.log n - L) * cexp (-(I * t * Real.log n))) :=
    tsum_congr hterm
  rw [hZ, Zeta23.EF.literatureRHS, hP] at e
  rw [e]; ring

open ArithmeticFunction in
/-- **Montgomery's explicit formula, smoothed.** For `g ∈ C²` supported in `[−a, a]`, `L > a` and real `t`,
  `‖∑_ρ m_ρ e^{i(γ_ρ − t)L} ĝ(γ_ρ − t) + ∑_n Λ(n) n^{−1/2} g(log n − L) n^{−it}‖
     ≤ (‖g‖₁ + ‖g''‖₁)(KG + 2e^a (e^{L/2} + e^{−L/2})/(1 + t²))`.
Unconditional; `γ_ρ = (ρ − 1/2)/i`. -/
theorem montgomery_explicit (hg : ContDiff ℝ 2 g) (ha : 0 ≤ a) (hsupp : ∀ v, g v ≠ 0 → |v| ≤ a)
    (hL : a < L) (t : ℝ) :
    ‖(∑' ρ : C, (zeroMult (ρ : ℂ) : ℂ) * (cexp (I * (gammaOf ρ - t) * L) * paperFT g (gammaOf ρ - t)))
      + ∑' n : ℕ, ((Λ n / Real.sqrt n : ℝ) : ℂ) * (g (Real.log n - L) * cexp (-(I * t * Real.log n)))‖
      ≤ Ng g * (KG + 2 * Real.exp a * (Real.exp (L / 2) + Real.exp (-(L / 2))) / (1 + t ^ 2)) := by
  rw [montgomery_identity hg hsupp hL t]
  set B := 2 * Real.exp a * Ng g / (1 + t ^ 2)
  have hp1 : ‖paperFT (mk g L t) (I / 2)‖ ≤ Real.exp (-(L / 2)) * B := by
    have := norm_paperFT_mk_pole (L := L) (t := t) hg ha hsupp (z := I / 2) (by simp) (by simp; norm_num)
    convert this using 3; simp; ring
  have hp2 : ‖paperFT (mk g L t) (-I / 2)‖ ≤ Real.exp (L / 2) * B := by
    have := norm_paperFT_mk_pole (L := L) (t := t) hg ha hsupp (z := -I / 2) (by simp) (by simp; norm_num)
    convert this using 3; simp; ring
  have hΓ := norm_gamma_term_le hg ha hsupp hL t
  refine (norm_add₃_le).trans ?_
  have e2 : Ng g * (KG + 2 * Real.exp a * (Real.exp (L / 2) + Real.exp (-(L / 2))) / (1 + t ^ 2))
      = Real.exp (-(L / 2)) * B + Real.exp (L / 2) * B + Ng g * KG := by
    simp only [B]; ring
  rw [e2]
  linarith

open ArithmeticFunction in
/-- Under RH the ordinates are real: `γ_ρ = Im ρ`. -/
theorem montgomery_explicit_rh (hRH : RiemannHypothesis) (hg : ContDiff ℝ 2 g) (ha : 0 ≤ a)
    (hsupp : ∀ v, g v ≠ 0 → |v| ≤ a) (hL : a < L) (t : ℝ) :
    ‖(∑' ρ : C, (zeroMult (ρ : ℂ) : ℂ) *
        (cexp (I * (((ρ : ℂ).im - t : ℝ) : ℂ) * L) * paperFT g (((ρ : ℂ).im - t : ℝ) : ℂ)))
      + ∑' n : ℕ, ((Λ n / Real.sqrt n : ℝ) : ℂ) * (g (Real.log n - L) * cexp (-(I * t * Real.log n)))‖
      ≤ Ng g * (KG + 2 * Real.exp a * (Real.exp (L / 2) + Real.exp (-(L / 2))) / (1 + t ^ 2)) := by
  have h := montgomery_explicit hg ha hsupp hL t
  have e : ∀ ρ : C, gammaOf (ρ : ℂ) - (t : ℂ) = (((ρ : ℂ).im - t : ℝ) : ℂ) := fun ρ => by
    rw [VonKoch.gammaOf_eq_of_rh hRH ρ]; push_cast; ring
  simp only [e] at h
  exact h

end LeanClassics.MontgomeryEF
