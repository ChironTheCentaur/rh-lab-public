import LeanClassics.PartialLiBound
import LeanClassics.PartialLiSums

/-!
Partial Li, rung L5 (problems/partial_li/LEAN_PLAN.md, BROWN_FIX.md Lemma 5′): the sharp loss.

The off-line loss of one zero is φ(n·log‖w‖) with φ(x) = eˣ + e⁻ˣ − 2 = 4 sinh²(x/2) (`phi_eq`). L3 bounded
it by n²/(4γ⁴)·e^{n/(2T²)}; here it is kept as φ itself:

* `loss_le_phi`: for 1 ≤ n ≤ N, loss ≤ (n/N)²·φ(N/(2γ²)) (φ even, increasing on [0, ∞), and φ(sx) ≤ s²φ(x)
  for 0 ≤ s ≤ 1, from sinh(su) ≤ s·sinh u).
* `abel_le_int`: summation by parts in the form Σ m G(h) ≤ G(a)U(a) + ∫ₐᵇ G U′.
* `integral_cell_le`: on a cell [a, b] the integrand φ(N/(2t²))·u(t) is at most ub·e^{L(t)} with L the chord of
  N/(2t²) (convex), which integrates in closed form.
* `integral_tail_le`: beyond the cells, φ(x) ≤ x²e^{x} gives the γ⁻⁴-type tail.
-/

open Real MeasureTheory intervalIntegral Set

noncomputable section

namespace LeanClassics.PartialLi

/-! ### φ(x) = eˣ + e⁻ˣ − 2 -/

/-- φ(x) = eˣ + e⁻ˣ − 2. -/
def phi (x : ℝ) : ℝ := Real.exp x + Real.exp (-x) - 2

lemma phi_eq (x : ℝ) : phi x = 4 * Real.sinh (x / 2) ^ 2 := by
  unfold phi; rw [Real.sinh_eq]
  have h1 : Real.exp x = Real.exp (x / 2) ^ 2 := by rw [← Real.exp_nat_mul]; ring_nf
  have h2 : Real.exp (-x) = Real.exp (-(x / 2)) ^ 2 := by rw [← Real.exp_nat_mul]; ring_nf
  have h3 : Real.exp (x / 2) * Real.exp (-(x / 2)) = 1 := by rw [← Real.exp_add]; simp
  rw [h1, h2]
  linear_combination 2 * h3

lemma phi_nonneg (x : ℝ) : 0 ≤ phi x := by rw [phi_eq]; positivity

lemma phi_neg (x : ℝ) : phi (-x) = phi x := by unfold phi; rw [neg_neg]; ring

lemma phi_abs (x : ℝ) : phi |x| = phi x := by
  rcases le_total 0 x with h | h
  · rw [abs_of_nonneg h]
  · rw [abs_of_nonpos h, phi_neg]

lemma phi_mono {x y : ℝ} (h0 : 0 ≤ x) (hxy : x ≤ y) : phi x ≤ phi y := by
  rw [phi_eq, phi_eq]
  have h1 : Real.sinh (x / 2) ≤ Real.sinh (y / 2) := Real.sinh_le_sinh.2 (by linarith)
  have h2 : 0 ≤ Real.sinh (x / 2) := Real.sinh_nonneg_iff.2 (by linarith)
  have := pow_le_pow_left₀ h2 h1 2
  linarith

lemma phi_le_exp {x : ℝ} (hx : 0 ≤ x) : phi x ≤ Real.exp x := by
  unfold phi
  have : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  linarith

/-- sinh(su) ≤ s·sinh u for 0 ≤ s ≤ 1, 0 ≤ u. -/
lemma sinh_mul_le {s u : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hu : 0 ≤ u) :
    Real.sinh (s * u) ≤ s * Real.sinh u := by
  set f : ℝ → ℝ := fun v => s * Real.sinh v - Real.sinh (s * v)
  have hd : ∀ v, HasDerivAt f (s * Real.cosh v - s * Real.cosh (s * v)) v := fun v => by
    have h1 := (Real.hasDerivAt_sinh v).const_mul s
    have h2 := ((hasDerivAt_id v).const_mul s).sinh
    refine (h1.sub h2).congr_deriv ?_
    simp only [id]; ring
  have hmono : MonotoneOn f (Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun v _ => (hd v).continuousAt.continuousWithinAt)
      (fun v _ => (hd v).differentiableAt.differentiableWithinAt) (fun v hv => ?_)
    rw [(hd v).deriv]
    rw [interior_Ici] at hv
    have hv0 : 0 < v := hv
    have hc : Real.cosh (s * v) ≤ Real.cosh v := by
      rw [Real.cosh_le_cosh, abs_of_nonneg (by positivity), abs_of_nonneg hv0.le]
      nlinarith
    nlinarith
  have := hmono (Set.mem_Ici.2 le_rfl) hu hu
  simp only [f, mul_zero, Real.sinh_zero, sub_zero] at this
  linarith

/-- φ(sx) ≤ s²φ(x) for 0 ≤ s ≤ 1, 0 ≤ x. -/
lemma phi_scale {s x : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hx : 0 ≤ x) : phi (s * x) ≤ s ^ 2 * phi x := by
  rw [phi_eq, phi_eq]
  have h1 : Real.sinh (s * (x / 2)) ≤ s * Real.sinh (x / 2) := sinh_mul_le hs0 hs1 (by linarith)
  have h2 : 0 ≤ Real.sinh (s * (x / 2)) := Real.sinh_nonneg_iff.2 (by positivity)
  have := pow_le_pow_left₀ h2 h1 2
  have e : s * x / 2 = s * (x / 2) := by ring
  rw [e]
  nlinarith

/-! ### The sharp per-zero loss -/

/-- For 1 ≤ n ≤ N and a zero with 0 ≤ β ≤ 1 above T: loss ≤ (n/N)²·φ(N/(2γ²)). -/
theorem loss_le_phi {ρ : ℂ} (hre0 : 0 ≤ ρ.re) (hre1 : ρ.re ≤ 1) {T : ℝ} (hγ : T < |ρ.im|) (hT : 0 < T)
    {n N : ℕ} (hnN : n ≤ N) (hN : 0 < N) :
    ‖1 - 1 / ρ‖ ^ n + (‖1 - 1 / ρ‖ ^ n)⁻¹ - 2 ≤ ((n : ℝ) / N) ^ 2 * phi (N / (2 * ρ.im ^ 2)) := by
  have him : ρ.im ≠ 0 := fun h => by rw [h, abs_zero] at hγ; linarith
  have h0 : ρ ≠ 0 := fun h => him (by simp [h])
  have hρ1 : ρ - 1 ≠ 0 := fun h => him (by
    have : ρ = 1 := sub_eq_zero.mp h
    simp [this])
  have hw : 0 < ‖1 - 1 / ρ‖ := by
    rw [norm_pos_iff]; intro h
    apply hρ1
    have : (1 : ℂ) = 1 / ρ := by linear_combination h
    field_simp at this; exact sub_eq_zero.mpr this
  set r := ‖1 - 1 / ρ‖
  set A := Real.log r
  have hA : |A| ≤ 1 / (2 * ρ.im ^ 2) := abs_log_norm_w_le hre0 hre1 him
  have hrn : r ^ n = Real.exp (n * A) := by rw [Real.exp_nat_mul, Real.exp_log hw]
  have hrn' : (r ^ n)⁻¹ = Real.exp (-(n * A)) := by rw [hrn, Real.exp_neg]
  have hloss : r ^ n + (r ^ n)⁻¹ - 2 = phi (n * A) := by rw [hrn', hrn]; rfl
  rw [hloss, ← phi_abs]
  have hg2 : 0 < ρ.im ^ 2 := by positivity
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN
  have hnNR : (n : ℝ) ≤ N := by exact_mod_cast hnN
  have h1 : |(n : ℝ) * A| ≤ (n : ℝ) / N * (N / (2 * ρ.im ^ 2)) := by
    rw [abs_mul, Nat.abs_cast]
    calc (n : ℝ) * |A| ≤ n * (1 / (2 * ρ.im ^ 2)) := mul_le_mul_of_nonneg_left hA (Nat.cast_nonneg n)
      _ = (n : ℝ) / N * (N / (2 * ρ.im ^ 2)) := by field_simp
  refine (phi_mono (abs_nonneg _) h1).trans ?_
  exact phi_scale (by positivity) ((div_le_one hNR).2 hnNR) (by positivity)

/-- The sharp loss term of one zero (for the top index N). -/
def lossS (N : ℕ) (T : ℝ) (ρ : ℂ) : ℝ := if T < |ρ.im| then phi (N / (2 * ρ.im ^ 2)) else 0

/-- Per-zero lower bound with the sharp loss: pair n ρ ≥ posT − (n/N)²·lossS. -/
theorem pair_ge_sharp {ρ : ℂ} (hre0 : 0 < ρ.re) (hre1 : ρ.re < 1) {n N : ℕ} (hnN : n ≤ N) (hN : 0 < N)
    {Y T : ℝ} (hY : 1 ≤ Y) (hYn : n * Y / (Y ^ 2 - 1 / 4) ≤ Real.pi) (hT : 0 < T)
    (hRH : |ρ.im| ≤ T → ρ.re = 1 / 2) :
    posT n Y ρ - ((n : ℝ) / N) ^ 2 * lossS N T ρ ≤ pair n ρ := by
  have h0 : ρ ≠ 0 := fun h => by rw [h] at hre0; simp at hre0
  have h1 : ρ ≠ 1 := fun h => by rw [h] at hre1; simp at hre1
  have hw0 : 1 - 1 / ρ ≠ 0 := by
    intro h; apply h1
    have : (1 : ℂ) = 1 / ρ := by linear_combination h
    field_simp at this; exact this
  have hpl := pair_lower_polar hw0 n
  rw [← w_refl h0 h1] at hpl
  have hpos : posT n Y ρ ≤ 2 * (1 - Real.cos (n * Complex.arg (1 - 1 / ρ))) := by
    unfold posT; split_ifs with hγ
    · exact pos_le hre0.le hre1.le hY hYn hγ
    · have := Real.cos_le_one (n * Complex.arg (1 - 1 / ρ)); linarith
  have hloss : ‖1 - 1 / ρ‖ ^ n + (‖1 - 1 / ρ‖ ^ n)⁻¹ - 2 ≤ ((n : ℝ) / N) ^ 2 * lossS N T ρ := by
    unfold lossS; split_ifs with hγ
    · exact loss_le_phi hre0.le hre1.le hγ hT hnN hN
    · rw [loss_eq_zero (hRH (not_lt.1 hγ)) n, mul_zero]
  unfold pair
  linarith

/-! ### Summation by parts with an integral -/

theorem abel_le_int {ι : Type*} (s : Finset ι) (m h : ι → ℝ) {G g U u : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hs : ∀ i ∈ s, a < h i ∧ h i ≤ b)
    (hG : ∀ t ∈ Icc a b, HasDerivAt G (g t) t) (hg : ContinuousOn g (Icc a b))
    (hgn : ∀ t ∈ Icc a b, g t ≤ 0) (hGb : 0 ≤ G b)
    (hU : ∀ t ∈ Icc a b, HasDerivAt U (u t) t) (hu : ContinuousOn u (Icc a b))
    (hC : ∀ t ∈ Icc a b, cnt s m h t ≤ U t) :
    ∑ i ∈ s, m i * G (h i) ≤ G a * U a + ∫ t in a..b, G t * u t := by
  rw [abel_eq s m h hab hs hG hg]
  have hUc : ContinuousOn U (Icc a b) := fun t ht => (hU t ht).continuousAt.continuousWithinAt
  have hGc : ContinuousOn G (Icc a b) := fun t ht => (hG t ht).continuousAt.continuousWithinAt
  have hgU : IntervalIntegrable (fun t => g t * U t) volume a b := (hg.mul hUc).intervalIntegrable_of_Icc hab
  have hGu : IntervalIntegrable (fun t => G t * u t) volume a b := (hGc.mul hu).intervalIntegrable_of_Icc hab
  have h1 : ∫ t in a..b, g t * U t ≤ ∫ t in a..b, g t * cnt s m h t :=
    integral_mono_on hab hgU (ii_cnt s m h hab hg)
      fun t ht => mul_le_mul_of_nonpos_left (hC t ht) (hgn t ht)
  have h2 : ∫ t in a..b, (g t * U t + G t * u t) = G b * U b - G a * U a :=
    integral_eq_sub_of_hasDerivAt
      (fun t ht => by rw [uIcc_of_le hab] at ht; exact (hG t ht).mul (hU t ht)) (hgU.add hGu)
  rw [integral_add hgU hGu] at h2
  have h3 := mul_le_mul_of_nonneg_left (hC b ⟨hab, le_rfl⟩) hGb
  linarith

/-! ### The integrand G(t)·u(t) with G(t) = φ(N/(2t²)) -/

/-- u(t) = 2(M′(t) + E′(t)), the density of the upper count bound. -/
def uf (t : ℝ) : ℝ := 2 * ((Real.log t - Real.log (2 * π)) / (2 * π) + 2 / 5 / t)

lemma continuousOn_uf {a b : ℝ} (ha : 0 < a) : ContinuousOn uf (Icc a b) := by
  have h : ∀ t ∈ Icc a b, t ≠ 0 := fun t ht => (lt_of_lt_of_le ha ht.1).ne'
  unfold uf
  have hl : ContinuousOn Real.log (Icc a b) := continuousOn_log.mono fun t ht => by simpa using h t ht
  exact continuousOn_const.mul (((hl.sub continuousOn_const).div_const _).add
    (continuousOn_const.div continuousOn_id h))

lemma uf_nonneg {t : ℝ} (ht : 2 * π ≤ t) : 0 ≤ uf t := by
  have hpi := Real.pi_pos
  have ht0 : 0 < t := by linarith
  have : Real.log (2 * π) ≤ Real.log t := Real.log_le_log (by positivity) ht
  unfold uf
  have : 0 ≤ (Real.log t - Real.log (2 * π)) / (2 * π) := div_nonneg (by linarith) (by positivity)
  have : 0 ≤ 2 / 5 / t := by positivity
  linarith

lemma uf_le {a b t : ℝ} (ha : 0 < a) (hat : a ≤ t) (htb : t ≤ b) :
    uf t ≤ 2 * ((Real.log b - Real.log (2 * π)) / (2 * π) + 2 / 5 / a) := by
  have hpi := Real.pi_pos
  have ht0 : 0 < t := by linarith
  have h1 : Real.log t ≤ Real.log b := Real.log_le_log ht0 htb
  have h2 : 2 / 5 / t ≤ 2 / 5 / a := div_le_div_of_nonneg_left (by norm_num) ha hat
  have h3 : (Real.log t - Real.log (2 * π)) / (2 * π) ≤ (Real.log b - Real.log (2 * π)) / (2 * π) :=
    div_le_div_of_nonneg_right (by linarith) (by positivity)
  unfold uf; linarith

lemma continuousOn_Gphi (N : ℝ) {a b : ℝ} (ha : 0 < a) :
    ContinuousOn (fun t : ℝ => phi (N / (2 * t ^ 2))) (Icc a b) := by
  have h : ∀ t ∈ Icc a b, 2 * t ^ 2 ≠ 0 := fun t ht => by
    have := lt_of_lt_of_le ha ht.1; positivity
  have hx : ContinuousOn (fun t : ℝ => N / (2 * t ^ 2)) (Icc a b) :=
    continuousOn_const.div (continuousOn_const.mul (continuousOn_pow 2)) h
  unfold phi
  exact ((Real.continuous_exp.comp_continuousOn hx).add
    (Real.continuous_exp.comp_continuousOn hx.neg)).sub continuousOn_const

/-- Chord bound: N/(2t²) is convex, so on [a, b] it lies below its chord. -/
lemma chord {N a b t : ℝ} (hN : 0 ≤ N) (ha : 0 < a) (hab : a < b) (hat : a ≤ t) (htb : t ≤ b) :
    N / (2 * t ^ 2) ≤ N / (2 * a ^ 2) + (N / (2 * b ^ 2) - N / (2 * a ^ 2)) * (t - a) / (b - a) := by
  have ht : 0 < t := by linarith
  have hb : 0 < b := by linarith
  have key : 1 / t ^ 2 ≤ 1 / a ^ 2 + (1 / b ^ 2 - 1 / a ^ 2) * (t - a) / (b - a) := by
    have hba : 0 < b - a := by linarith
    have hfac : 0 ≤ (t - a) * (b - t) * ((a + b) * t + a * b) := by
      have := mul_nonneg (sub_nonneg.2 hat) (sub_nonneg.2 htb); positivity
    have e : 1 / a ^ 2 + (1 / b ^ 2 - 1 / a ^ 2) * (t - a) / (b - a) - 1 / t ^ 2 =
        (t - a) * (b - t) * ((a + b) * t + a * b) / (a ^ 2 * b ^ 2 * t ^ 2) := by
      field_simp; ring
    have : 0 ≤ (t - a) * (b - t) * ((a + b) * t + a * b) / (a ^ 2 * b ^ 2 * t ^ 2) := by positivity
    linarith
  have e2 : ∀ x : ℝ, 0 < x → N / (2 * x ^ 2) = N / 2 * (1 / x ^ 2) := fun x hx => by field_simp
  rw [e2 t ht, e2 a ha, e2 b hb]
  have := mul_le_mul_of_nonneg_left key (by positivity : 0 ≤ N / 2)
  calc N / 2 * (1 / t ^ 2) ≤ N / 2 * (1 / a ^ 2 + (1 / b ^ 2 - 1 / a ^ 2) * (t - a) / (b - a)) := this
    _ = _ := by ring

/-- One cell: ∫ₐᵇ φ(N/(2t²))·u(t) dt ≤ ub·e^{x(a)}·(b − a)/(x(a) − x(b)), x(t) = N/(2t²). -/
theorem integral_cell_le {N a b : ℝ} (hN : 0 < N) (ha : 2 * π ≤ a) (hab : a < b) :
    ∫ t in a..b, phi (N / (2 * t ^ 2)) * uf t ≤
      2 * ((Real.log b - Real.log (2 * π)) / (2 * π) + 2 / 5 / a) * Real.exp (N / (2 * a ^ 2)) *
        (b - a) / (N / (2 * a ^ 2) - N / (2 * b ^ 2)) := by
  have hpi := Real.pi_pos
  have ha0 : 0 < a := by linarith
  have hb0 : 0 < b := by linarith
  set xa := N / (2 * a ^ 2)
  set xb := N / (2 * b ^ 2)
  set ub := 2 * ((Real.log b - Real.log (2 * π)) / (2 * π) + 2 / 5 / a)
  have hxab : xb < xa := by
    simp only [xa, xb]
    apply div_lt_div_of_pos_left hN (by positivity)
    nlinarith
  have hq : (xb - xa) / (b - a) ≠ 0 := div_ne_zero (by linarith) (by linarith)
  set q := (xb - xa) / (b - a)
  have hub0 : 0 ≤ ub := (uf_nonneg ha).trans (uf_le ha0 le_rfl hab.le)
  -- pointwise bound
  have hpt : ∀ t ∈ Icc a b, phi (N / (2 * t ^ 2)) * uf t ≤ ub * Real.exp (xa + q * (t - a)) := by
    intro t ht
    have ht0 : 0 < t := by linarith [ht.1]
    have hx0 : 0 ≤ N / (2 * t ^ 2) := by positivity
    have h1 : phi (N / (2 * t ^ 2)) ≤ Real.exp (xa + q * (t - a)) := by
      refine (phi_le_exp hx0).trans (Real.exp_le_exp.2 ?_)
      have := chord hN.le ha0 hab ht.1 ht.2
      simp only [q]
      calc N / (2 * t ^ 2) ≤ xa + (xb - xa) * (t - a) / (b - a) := this
        _ = xa + (xb - xa) / (b - a) * (t - a) := by ring
    have h2 : uf t ≤ ub := uf_le ha0 ht.1 ht.2
    have h3 : 0 ≤ uf t := uf_nonneg (ha.trans ht.1)
    calc phi (N / (2 * t ^ 2)) * uf t ≤ Real.exp (xa + q * (t - a)) * uf t :=
          mul_le_mul_of_nonneg_right h1 h3
      _ ≤ Real.exp (xa + q * (t - a)) * ub := mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le
      _ = ub * Real.exp (xa + q * (t - a)) := by ring
  have hint1 : IntervalIntegrable (fun t => phi (N / (2 * t ^ 2)) * uf t) volume a b :=
    ((continuousOn_Gphi N ha0).mul (continuousOn_uf ha0)).intervalIntegrable_of_Icc hab.le
  have hcont2 : Continuous (fun t : ℝ => ub * Real.exp (xa + q * (t - a))) := by fun_prop
  have hint2 : IntervalIntegrable (fun t => ub * Real.exp (xa + q * (t - a))) volume a b :=
    hcont2.intervalIntegrable a b
  refine (integral_mono_on hab.le hint1 hint2 hpt).trans ?_
  -- the exponential integrates in closed form
  have hF : ∀ t ∈ uIcc a b, HasDerivAt (fun t => ub * Real.exp (xa + q * (t - a)) / q)
      (ub * Real.exp (xa + q * (t - a))) t := fun t _ => by
    have h := ((((hasDerivAt_id t).sub_const a).const_mul q).const_add xa).exp.const_mul ub |>.div_const q
    refine h.congr_deriv ?_
    simp only [id]; field_simp
  rw [integral_eq_sub_of_hasDerivAt hF hint2]
  have hba : 0 < b - a := by linarith
  have hd : 0 < xa - xb := by linarith
  have hb' : xa + q * (b - a) = xb := by
    simp only [q]; rw [div_mul_cancel₀ _ hba.ne']; ring
  show ub * Real.exp (xa + q * (b - a)) / q - ub * Real.exp (xa + q * (a - a)) / q ≤ _
  rw [hb', sub_self, mul_zero, add_zero]
  have hne1 : xb - xa ≠ 0 := by linarith
  have e : ub * Real.exp xb / q - ub * Real.exp xa / q =
      ub * (Real.exp xa - Real.exp xb) * (b - a) / (xa - xb) := by
    simp only [q]
    have hne2 : xa - xb ≠ 0 := hd.ne'
    field_simp
    ring
  rw [e]
  have h1 : ub * (Real.exp xa - Real.exp xb) ≤ ub * Real.exp xa := by
    have := Real.exp_pos xb; nlinarith
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h1 hba.le) hd.le

/-- K(t) = 2(−(1/2π)t⁻³((log t − log 2π)/3 + 1/9) − t⁻⁴/10), an antiderivative of t⁻⁴·u(t). -/
def K4 (t : ℝ) : ℝ :=
  2 * (-(1 / (2 * π)) * (t ^ 3)⁻¹ * ((Real.log t - Real.log (2 * π)) / 3 + 1 / 9) - 1 / 10 * (t ^ 4)⁻¹)

lemma hasDerivAt_K4 {t : ℝ} (ht : 0 < t) : HasDerivAt K4 ((t ^ 4)⁻¹ * uf t) t := by
  have ht0 := ht.ne'
  have h3 := d_inv_pow ht0 2
  have h4 := d_inv_pow ht0 3
  have hl := (((Real.hasDerivAt_log ht0).sub_const (Real.log (2 * π))).div_const 3).add_const (1 / 9)
  have := (((h3.const_mul (-(1 / (2 * π)))).mul hl).sub (h4.const_mul (1 / 10))).const_mul 2
  refine this.congr_deriv ?_
  unfold uf
  push_cast
  field_simp
  ring

lemma K4_nonpos {t : ℝ} (ht : 2 * π ≤ t) : K4 t ≤ 0 := by
  have hpi := Real.pi_pos
  have ht0 : 0 < t := by linarith
  have hlog : Real.log (2 * π) ≤ Real.log t := Real.log_le_log (by positivity) ht
  have h1 : 0 ≤ (1 / (2 * π)) * (t ^ 3)⁻¹ * ((Real.log t - Real.log (2 * π)) / 3 + 1 / 9) := by
    have : 0 ≤ (Real.log t - Real.log (2 * π)) / 3 + 1 / 9 := by linarith
    positivity
  have h2 : 0 ≤ 1 / 10 * (t ^ 4)⁻¹ := by positivity
  unfold K4; linarith

/-- The tail: ∫ₐᴿ φ(N/(2t²))·u(t) dt ≤ e^{x(a)}·(N²/4)·(−K(a)). -/
theorem integral_tail_le {N a R : ℝ} (hN : 0 < N) (ha : 2 * π ≤ a) (haR : a ≤ R) :
    ∫ t in a..R, phi (N / (2 * t ^ 2)) * uf t ≤ Real.exp (N / (2 * a ^ 2)) * (N ^ 2 / 4) * (-K4 a) := by
  have hpi := Real.pi_pos
  have ha0 : 0 < a := by linarith
  have hpos : ∀ t ∈ Icc a R, 0 < t := fun t ht => by linarith [ht.1]
  set c := Real.exp (N / (2 * a ^ 2)) * (N ^ 2 / 4)
  have hpt : ∀ t ∈ Icc a R, phi (N / (2 * t ^ 2)) * uf t ≤ c * ((t ^ 4)⁻¹ * uf t) := by
    intro t ht
    have ht0 := hpos t ht
    have hx0 : 0 ≤ N / (2 * t ^ 2) := by positivity
    have h1 : phi (N / (2 * t ^ 2)) ≤ (N / (2 * t ^ 2)) ^ 2 * Real.exp (N / (2 * a ^ 2)) := by
      have := exp_add_exp_neg_sub_two_le (N / (2 * t ^ 2))
      rw [abs_of_nonneg hx0] at this
      refine this.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity))
      exact div_le_div_of_nonneg_left hN.le (by positivity) (by nlinarith [ht.1])
    have h3 : 0 ≤ uf t := uf_nonneg (ha.trans ht.1)
    have e : (N / (2 * t ^ 2)) ^ 2 * Real.exp (N / (2 * a ^ 2)) = c * (t ^ 4)⁻¹ := by
      simp only [c]; field_simp; ring
    calc phi (N / (2 * t ^ 2)) * uf t ≤ (N / (2 * t ^ 2)) ^ 2 * Real.exp (N / (2 * a ^ 2)) * uf t :=
          mul_le_mul_of_nonneg_right h1 h3
      _ = c * ((t ^ 4)⁻¹ * uf t) := by rw [e]; ring
  have hint1 : IntervalIntegrable (fun t => phi (N / (2 * t ^ 2)) * uf t) volume a R :=
    ((continuousOn_Gphi N ha0).mul (continuousOn_uf ha0)).intervalIntegrable_of_Icc haR
  have hc4 : ContinuousOn (fun t : ℝ => (t ^ 4)⁻¹ * uf t) (Icc a R) :=
    (((continuous_pow 4).continuousOn).inv₀ fun t ht => pow_ne_zero _ (hpos t ht).ne').mul
      (continuousOn_uf ha0)
  have hint2 : IntervalIntegrable (fun t => c * ((t ^ 4)⁻¹ * uf t)) volume a R :=
    (continuousOn_const.mul hc4).intervalIntegrable_of_Icc haR
  refine (integral_mono_on haR hint1 hint2 hpt).trans ?_
  rw [intervalIntegral.integral_const_mul,
    integral_eq_sub_of_hasDerivAt (fun t ht => by
      rw [uIcc_of_le haR] at ht; exact hasDerivAt_K4 (hpos t ht)) (hc4.intervalIntegrable_of_Icc haR)]
  have hKR := K4_nonpos (ha.trans haR)
  have hc0 : 0 ≤ c := by positivity
  nlinarith

end LeanClassics.PartialLi
