/-
Cramér (1920): under the Riemann hypothesis there is C such that every large x has a prime in
(x, x + C √x log x]. Taking x = p_n gives Cramér's p_{n+1} − p_n = O(√p_n log p_n) (that form is not
stated separately here).

Proof. Window kernel: with `VonKoch`'s test function k_a(u) = e^{u/2} s(2u)(1 − s((u − a)/η)),
D = k_{a+η} − k_a = e^{u/2}·ΔQ(u), where ΔQ = s((u − a)/η) − s((u − a − η)/η) is a bump on [a, a + 2η]
with ∫ ΔQ = η. zeta23's Weil explicit formula for D gives
  ∑ Λ(n) ΔQ(log n) = h(−i/2) + h(i/2) + (Γ-integral) − ∑_ρ m_ρ h(γ_ρ),
with h(−i/2) = ∫ D(u)e^{u/2} du ≥ e^a η and |h(i/2)| ≤ 2η. Under RH every γ_ρ is real, and
‖D‖₁ ≤ 2ηM, ‖D″‖₁ ≤ 10cM/η (M = e^{(a+2η)/2}), so with T = 5c/η, |h(r)| ≤ 2‖D‖₁ T²/(T² + r²). The
zero count N(t, t+1] ≤ A₀ log(|t| + 3) (zeta23) gives ∑_ρ m_ρ T²/(T² + γ²) = O(T log T), and the
Γ-integral is bounded the same way, so the error is O(M log(1/η)) = O(√x log x) for a = log x.
With η = L log x/√x the main term is L √x log x, and the prime powers p^k (k ≥ 2) in the window
contribute O(log x (log x + x^{1/3})), so for L large there is a prime in (x, x e^{2η}] ⊆
(x, x + 4L √x log x].
-/
import LeanClassics.VonKochSharp

open Complex Filter Topology MeasureTheory Set
open LeanClassics.VonKoch

noncomputable section

namespace LeanClassics.Cramer

local notation "sT" => Real.smoothTransition

/-! ### The window kernel `D = F (a + η) − F a` -/

section kernel

variable {a η : ℝ}

/-- `ΔQ = Q(a + η) − Q(a)`, a bump on `[a, a + 2η]`. -/
def dQ (a η u : ℝ) : ℝ := Q (a + η) η u - Q a η u
def dQ1 (a η u : ℝ) : ℝ := Q1 (a + η) η u - Q1 a η u
def dQ2 (a η u : ℝ) : ℝ := Q2 (a + η) η u - Q2 a η u

/-- The kernel `D(u) = F(a + η)(u) − F(a)(u)`, as a complex function. -/
def kD (a η : ℝ) (u : ℝ) : ℂ := k (a + η) η u - k a η u

lemma dQ_eq (u : ℝ) : dQ a η u = sT ((u - a) / η) - sT ((u - (a + η)) / η) := by
  unfold dQ Q; ring

lemma dQ_nonneg (hη : 0 < η) (u : ℝ) : 0 ≤ dQ a η u := by
  rw [dQ_eq]
  have : (u - (a + η)) / η ≤ (u - a) / η := by
    rw [div_le_div_iff_of_pos_right hη]; linarith
  linarith [Real.smoothTransition.monotone this]

lemma dQ_le_one (u : ℝ) : dQ a η u ≤ 1 := by
  rw [dQ_eq]
  linarith [Real.smoothTransition.le_one ((u - a) / η),
    Real.smoothTransition.nonneg ((u - (a + η)) / η)]

lemma dQ_eq_zero (hη : 0 < η) {u : ℝ} (hu : u ∉ Ioo a (a + 2 * η)) : dQ a η u = 0 := by
  rcases not_and_or.mp hu with h | h
  · have h' : u ≤ a := not_lt.mp h
    unfold dQ
    rw [Q_eq_one hη (by linarith), Q_eq_one hη h', sub_self]
  · have h' : a + 2 * η ≤ u := not_lt.mp h
    unfold dQ
    rw [Q_eq_zero hη (by linarith), Q_eq_zero hη (by linarith), sub_self]

lemma dQ1_eq_zero (hη : 0 < η) {u : ℝ} (hu : u ∉ Icc a (a + 2 * η)) : dQ1 a η u = 0 := by
  unfold dQ1
  rw [Q1_eq_zero hη, Q1_eq_zero hη, sub_self]
  · intro h; exact hu ⟨h.1, by linarith [h.2]⟩
  · intro h; exact hu ⟨by linarith [h.1], by linarith [h.2]⟩

lemma dQ2_eq_zero (hη : 0 < η) {u : ℝ} (hu : u ∉ Icc a (a + 2 * η)) : dQ2 a η u = 0 := by
  unfold dQ2
  rw [Q2_eq_zero hη, Q2_eq_zero hη, sub_self]
  · intro h; exact hu ⟨h.1, by linarith [h.2]⟩
  · intro h; exact hu ⟨by linarith [h.1], by linarith [h.2]⟩

lemma P1_eq_zero_of_gt {u : ℝ} (hu : 1 / 2 < u) : P1 u = 0 := by
  unfold P1; rw [s1_zero_of_gt (by linarith), mul_zero]

lemma P2_eq_zero_of_gt {u : ℝ} (hu : 1 / 2 < u) : P2 u = 0 := by
  unfold P2; rw [s2_zero_of_gt (by linarith), mul_zero]

lemma F_sub_eq (u : ℝ) : F (a + η) η u - F a η u = E u * P u * dQ a η u := by
  unfold F dQ; ring

lemma F2_sub_eq (u : ℝ) : F2 (a + η) η u - F2 a η u =
    E u / 4 * P u * dQ a η u + 2 * (E u / 2) * P1 u * dQ a η u + 2 * (E u / 2) * P u * dQ1 a η u
      + E u * P2 u * dQ a η u + 2 * E u * P1 u * dQ1 a η u + E u * P u * dQ2 a η u := by
  unfold F2 dQ dQ1 dQ2; ring

lemma contDiff_kD : ContDiff ℝ 2 (kD a η) := by
  unfold kD
  exact (contDiff_k (a := a + η) (η := η)).sub (contDiff_k (a := a) (η := η))

lemma kD_eq (u : ℝ) : kD a η u = ((E u * P u * dQ a η u : ℝ) : ℂ) := by
  unfold kD k; rw [← F_sub_eq, Complex.ofReal_sub]

lemma deriv_deriv_kD : deriv (deriv (kD a η)) = fun u => ((F2 (a + η) η u - F2 a η u : ℝ) : ℂ) := by
  have h1 : deriv (kD a η) = fun u => ((F1 (a + η) η u - F1 a η u : ℝ) : ℂ) := by
    funext u
    have := (hasDerivAt_F (a + η) η u).ofReal_comp.sub (hasDerivAt_F a η u).ofReal_comp
    rw [show kD a η = (fun y => ((F (a + η) η y : ℝ) : ℂ)) - (fun y => ((F a η y : ℝ) : ℂ)) from rfl,
      this.deriv, Complex.ofReal_sub]
  rw [h1]
  funext u
  exact (((hasDerivAt_F1 (a + η) η u).sub (hasDerivAt_F1 a η u)).ofReal_comp).deriv

variable (ha : 1 ≤ a) (hη : 0 < η) (hη1 : η ≤ 1)
include ha hη

/-- The window kernel vanishes off `[a, a + 2η]`. -/
lemma kD_supp (u : ℝ) (hu : kD a η u ≠ 0) : |u| ≤ a + 2 * η := by
  by_contra h
  apply hu
  rw [kD_eq, dQ_eq_zero hη, mul_zero, Complex.ofReal_zero]
  intro hm
  exact h (by rw [abs_of_pos (by linarith [hm.1])]; exact hm.2.le)

/-- `M₂ = e^{(a + 2η)/2}`. -/
def M2 (a η : ℝ) : ℝ := Real.exp ((a + 2 * η) / 2)

omit ha hη in
lemma E_le_M2 {u : ℝ} (hu : u ≤ a + 2 * η) : E u ≤ M2 a η := by
  unfold E M2; exact Real.exp_le_exp.mpr (by linarith)

lemma norm_kD_le (u : ℝ) : ‖kD a η u‖ ≤ (Icc a (a + 2 * η)).indicator (fun _ => M2 a η) u := by
  rw [kD_eq, Complex.norm_real, Real.norm_eq_abs]
  by_cases hu : u ∈ Icc a (a + 2 * η)
  · rw [indicator_of_mem hu, P_eq_one (by linarith [hu.1]), mul_one,
      abs_of_nonneg (mul_nonneg (E_pos u).le (dQ_nonneg hη u))]
    calc E u * dQ a η u ≤ M2 a η * 1 :=
          mul_le_mul (E_le_M2 hu.2) (dQ_le_one u) (dQ_nonneg hη u) (Real.exp_pos _).le
      _ = M2 a η := mul_one _
  · rw [indicator_of_notMem hu, dQ_eq_zero hη (fun h => hu ⟨h.1.le, h.2.le⟩), mul_zero, abs_zero]

include hη1 in
lemma norm_kD2_le {c : ℝ} (hc1 : 1 ≤ c) (hc : ∀ u, |deriv sT u| ≤ c ∧ |deriv (deriv sT) u| ≤ c)
    (u : ℝ) : ‖deriv (deriv (kD a η)) u‖ ≤
      (Icc a (a + 2 * η)).indicator (fun _ => 5 * c * M2 a η / η ^ 2) u := by
  rw [deriv_deriv_kD, Complex.norm_real, Real.norm_eq_abs, F2_sub_eq]
  by_cases hu : u ∈ Icc a (a + 2 * η)
  · rw [indicator_of_mem hu]
    have hu2 : 1 / 2 < u := by linarith [hu.1]
    rw [P_eq_one hu2.le, P1_eq_zero_of_gt hu2, P2_eq_zero_of_gt hu2]
    have hE := E_le_M2 hu.2
    have hE0 := E_pos u
    have hq := dQ_le_one (a := a) (η := η) u
    have hq0 := dQ_nonneg (a := a) hη u
    have hq1 : |dQ1 a η u| ≤ 2 * c / η := by
      unfold dQ1
      have := abs_sub (Q1 (a + η) η u) (Q1 a η u)
      have e : 2 * c / η = c / η + c / η := by ring
      linarith [abs_Q1_le (a := a + η) hη hc u, abs_Q1_le (a := a) hη hc u]
    have hq2 : |dQ2 a η u| ≤ 2 * c / η ^ 2 := by
      unfold dQ2
      have := abs_sub (Q2 (a + η) η u) (Q2 a η u)
      have e : 2 * c / η ^ 2 = c / η ^ 2 + c / η ^ 2 := by ring
      linarith [abs_Q2_le (a := a + η) hη hc u, abs_Q2_le (a := a) hη hc u]
    have hη2 : 0 < η ^ 2 := by positivity
    have e : E u / 4 * 1 * dQ a η u + 2 * (E u / 2) * 0 * dQ a η u + 2 * (E u / 2) * 1 * dQ1 a η u
        + E u * 0 * dQ a η u + 2 * E u * 0 * dQ1 a η u + E u * 1 * dQ2 a η u
        = E u * (dQ a η u / 4 + dQ1 a η u + dQ2 a η u) := by ring
    rw [e, abs_mul, abs_of_pos hE0]
    have hsum : |dQ a η u / 4 + dQ1 a η u + dQ2 a η u| ≤ 5 * c / η ^ 2 := by
      have h1 : |dQ a η u / 4| ≤ c / η ^ 2 := by
        rw [abs_of_nonneg (by positivity), le_div_iff₀ hη2]
        have : η ^ 2 ≤ 1 := by nlinarith
        nlinarith
      have h2 : 2 * c / η ≤ 2 * c / η ^ 2 := by
        apply div_le_div_of_nonneg_left (by positivity) hη2
        nlinarith
      calc |dQ a η u / 4 + dQ1 a η u + dQ2 a η u|
          ≤ |dQ a η u / 4| + |dQ1 a η u| + |dQ2 a η u| :=
            (abs_add_le _ _).trans (by linarith [abs_add_le (dQ a η u / 4) (dQ1 a η u)])
        _ ≤ c / η ^ 2 + 2 * c / η ^ 2 + 2 * c / η ^ 2 := by linarith
        _ = 5 * c / η ^ 2 := by ring
    calc E u * |dQ a η u / 4 + dQ1 a η u + dQ2 a η u| ≤ M2 a η * (5 * c / η ^ 2) :=
          mul_le_mul hE hsum (abs_nonneg _) (Real.exp_pos _).le
      _ = 5 * c * M2 a η / η ^ 2 := by ring
  · rw [indicator_of_notMem hu]
    have h1 : dQ a η u = 0 := dQ_eq_zero hη (fun h => hu ⟨h.1.le, h.2.le⟩)
    rw [h1, dQ1_eq_zero hη hu, dQ2_eq_zero hη hu]
    simp

lemma integral_norm_kD_le : ∫ u, ‖kD a η u‖ ≤ 2 * η * M2 a η := by
  have := integral_mono_of_nonneg (Eventually.of_forall fun u => norm_nonneg (kD a η u))
    (integrable_indicator_Icc a (a + 2 * η) (M2 a η)) (Eventually.of_forall (norm_kD_le ha hη))
  rw [integral_indicator_Icc _ _ _ (by linarith)] at this
  linarith

include hη1 in
lemma integral_norm_kD2_le {c : ℝ} (hc1 : 1 ≤ c)
    (hc : ∀ u, |deriv sT u| ≤ c ∧ |deriv (deriv sT) u| ≤ c) :
    ∫ u, ‖deriv (deriv (kD a η)) u‖ ≤ 10 * c * M2 a η / η := by
  have := integral_mono_of_nonneg
    (Eventually.of_forall fun u => norm_nonneg (deriv (deriv (kD a η)) u))
    (integrable_indicator_Icc a (a + 2 * η) (5 * c * M2 a η / η ^ 2))
    (Eventually.of_forall (norm_kD2_le ha hη hη1 hc1 hc))
  rw [integral_indicator_Icc _ _ _ (by linarith)] at this
  calc _ ≤ _ := this
    _ = 10 * c * M2 a η / η := by field_simp; ring

end kernel

/-! ### The weight `T²/(T² + t²)` -/

/-- If `h ≤ A` and `h r² ≤ B ≤ A T²`, then `h ≤ 2A T²/(T² + r²)`. -/
lemma weight_le {h A B T r : ℝ} (hA : h ≤ A) (hB : h * r ^ 2 ≤ B)
    (hBT : B ≤ A * T ^ 2) (hT : 0 < T) : h ≤ 2 * A * T ^ 2 / (T ^ 2 + r ^ 2) := by
  rw [le_div_iff₀ (by positivity)]
  nlinarith

/-- `T²/(T² + t²) · log(t + 3) ≤ (2 log(T + 3) + 4)(1 + t/T)^{-3/2}` for `t ≥ 0`, `T ≥ 1`. -/
lemma weight_log_le {T t : ℝ} (hT : 1 ≤ T) (ht : 0 ≤ t) :
    T ^ 2 / (T ^ 2 + t ^ 2) * Real.log (t + 3)
      ≤ (2 * Real.log (T + 3) + 4) * (1 + t / T) ^ (-(3 / 2 : ℝ)) := by
  have hT0 : 0 < T := by linarith
  set u := t / T with hu
  have hu0 : 0 ≤ u := div_nonneg ht hT0.le
  set v := 1 + u with hv
  have hv1 : 1 ≤ v := by linarith
  set w := Real.sqrt v with hw
  have hw1 : 1 ≤ w := by rw [hw, Real.one_le_sqrt]; exact hv1
  have hwv : w ^ 2 = v := Real.sq_sqrt (by linarith)
  set L := Real.log (T + 3) with hL
  have hL0 : 0 ≤ L := Real.log_nonneg (by linarith)
  -- the rpow factor
  have hr : v ^ (-(3 / 2 : ℝ)) = 1 / w ^ 3 := by
    rw [hw, Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith),
      Real.rpow_neg (by linarith), one_div]
    norm_num
  rw [hr]
  -- T²/(T² + t²) ≤ 2/w⁴
  have h1 : T ^ 2 / (T ^ 2 + t ^ 2) ≤ 2 / w ^ 4 := by
    have ht' : t = u * T := by rw [hu]; field_simp
    have hw4 : w ^ 4 = (1 + u) ^ 2 := by rw [show w ^ 4 = (w ^ 2) ^ 2 by ring, hwv]
    rw [hw4, div_le_div_iff₀ (by positivity) (by positivity), ht']
    nlinarith [sq_nonneg (1 - u), sq_nonneg T, mul_nonneg (sq_nonneg T) (sq_nonneg (1 - u))]
  -- log(t + 3) ≤ L + 2w
  have h2 : Real.log (t + 3) ≤ L + 2 * w := by
    have hle : t + 3 ≤ (T + 3) * v := by
      have e : (T + 3) * (1 + t / T) = T + 3 + t + 3 * (t / T) := by field_simp; ring
      rw [hv, hu, e]
      nlinarith [div_nonneg ht hT0.le]
    have hlv : Real.log v ≤ 2 * w := by
      rw [← hwv, Real.log_pow]
      have := Real.log_le_sub_one_of_pos (by linarith : 0 < w)
      push_cast; linarith
    calc Real.log (t + 3) ≤ Real.log ((T + 3) * v) := Real.log_le_log (by linarith) hle
      _ = L + Real.log v := Real.log_mul (by linarith) (by linarith)
      _ ≤ L + 2 * w := by linarith
  have hlog0 : 0 ≤ Real.log (t + 3) := Real.log_nonneg (by linarith)
  calc T ^ 2 / (T ^ 2 + t ^ 2) * Real.log (t + 3) ≤ 2 / w ^ 4 * (L + 2 * w) :=
        mul_le_mul h1 h2 hlog0 (by positivity)
    _ ≤ (2 * L + 4) * (1 / w ^ 3) := by
        rw [div_mul_eq_mul_div, mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
        have : 0 ≤ (w - 1) * L * w ^ 3 := by
          have := mul_nonneg (sub_nonneg.mpr hw1) hL0
          positivity
        nlinarith [pow_pos (by linarith : (0 : ℝ) < w) 3]

lemma rpow_three_halves_antitone {T : ℝ} (hT : 0 < T) :
    AntitoneOn (fun t : ℝ => (1 + t / T) ^ (-(3 / 2 : ℝ))) (Ici 0) := by
  intro s hs t ht hst
  have hs' : 0 ≤ s := hs
  apply Real.rpow_le_rpow_of_nonpos (by positivity) (by gcongr) (by norm_num)

/-- `∫₀ⁿ (1 + t/T)^{-3/2} dt ≤ 2T`. -/
lemma integral_rpow_le {T : ℝ} (hT : 0 < T) (n : ℝ) (hn : 0 ≤ n) :
    ∫ t in (0 : ℝ)..n, (1 + t / T) ^ (-(3 / 2 : ℝ)) ≤ 2 * T := by
  have hd : ∀ t ∈ uIcc (0 : ℝ) n, HasDerivAt (fun t => -(2 * T) * (1 + t / T) ^ (-(1 / 2 : ℝ)))
      ((1 + t / T) ^ (-(3 / 2 : ℝ))) t := by
    intro t ht
    have ht0 : 0 ≤ t := by
      rw [uIcc_of_le hn] at ht; exact ht.1
    have hpos : 0 < 1 + t / T := by positivity
    have h1 : HasDerivAt (fun t => 1 + t / T) (1 / T) t := by
      simpa using ((hasDerivAt_id t).div_const T).const_add 1
    have h2 := (h1.rpow_const (p := -(1 / 2 : ℝ)) (Or.inl hpos.ne')).const_mul (-(2 * T))
    refine h2.congr_deriv ?_
    rw [show (-(1 / 2 : ℝ) - 1) = -(3 / 2 : ℝ) by norm_num]
    field_simp
  have hint : IntervalIntegrable (fun t => (1 + t / T) ^ (-(3 / 2 : ℝ))) volume 0 n := by
    refine ContinuousOn.intervalIntegrable fun t ht => ?_
    have ht0 : 0 ≤ t := by rw [uIcc_of_le hn] at ht; exact ht.1
    exact (ContinuousAt.rpow_const (by fun_prop) (Or.inl (by positivity))).continuousWithinAt
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint]
  simp only [zero_div, add_zero, Real.one_rpow, mul_one]
  have : 0 ≤ (1 + n / T) ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg (by positivity) _
  nlinarith

/-- `∑_{k=1}^{n} (1 + k/T)^{-3/2} ≤ 2T`. -/
lemma sum_rpow_le {T : ℝ} (hT : 0 < T) (n : ℕ) :
    ∑ i ∈ Finset.range n, (1 + ((i + 1 : ℕ) : ℝ) / T) ^ (-(3 / 2 : ℝ)) ≤ 2 * T := by
  have h := AntitoneOn.sum_le_integral (x₀ := 0) (a := n)
    ((rpow_three_halves_antitone hT).mono (fun t ht => ht.1))
  simp only [zero_add] at h
  exact h.trans (integral_rpow_le hT n n.cast_nonneg)

/-- `∫ (1 + |r|/T)^{-3/2} dr = 4T`. -/
lemma integral_rpow_abs {T : ℝ} (hT : 0 < T) :
    ∫ r : ℝ, (1 + |r| / T) ^ (-(3 / 2 : ℝ)) = 4 * T := by
  have e : (fun r : ℝ => (1 + |r| / T) ^ (-(3 / 2 : ℝ)))
      = fun r => (fun s : ℝ => (1 + ‖s‖) ^ (-(1 + 1 / 2 : ℝ))) (r / T) := by
    funext r
    simp only [Real.norm_eq_abs, abs_div, abs_of_pos hT]
    try norm_num
  rw [e]
  have h := Measure.integral_comp_div (fun s : ℝ => (1 + ‖s‖) ^ (-(1 + 1 / 2 : ℝ))) T
  rw [h, VonKochSharp.integral_one_add_abs_rpow (by norm_num), abs_of_pos hT, smul_eq_mul]
  ring

lemma integrable_rpow_abs {T : ℝ} (hT : 0 < T) :
    Integrable fun r : ℝ => (1 + |r| / T) ^ (-(3 / 2 : ℝ)) := by
  have e : (fun r : ℝ => (1 + |r| / T) ^ (-(3 / 2 : ℝ)))
      = fun r => (fun s : ℝ => (1 + ‖s‖) ^ (-(1 + 1 / 2 : ℝ))) (r / T) := by
    funext r
    simp only [Real.norm_eq_abs, abs_div, abs_of_pos hT]
    try norm_num
  rw [e]
  exact (integrable_one_add_norm (by simp)).comp_div hT.ne'

/-! ### Zero sums with the weight `T²/(T² + γ²)` -/

section upper

open Zeta23 Zeta23.RvM LeanClassics.RvM

/-- `m_ρ T²/(T² + γ²)`. -/
def wT (T : ℝ) (ρ : ℂ) : ℝ := (zeroMult ρ : ℝ) * (T ^ 2 / (T ^ 2 + ρ.im ^ 2))

lemma wT_window {T : ℝ} (hT : 1 ≤ T) {n : ℕ} (hn : 1 ≤ n) {A₀ : ℝ} (hA₀ : 0 ≤ A₀)
    (hA : ∀ t : ℝ, (Ncount t (t + 1) : ℝ) ≤ A₀ * Real.log (|t| + 3)) :
    W (wT T) n (n + 1) ≤ A₀ * (2 * Real.log (T + 3) + 4) * (1 + (n : ℝ) / T) ^ (-(3 / 2 : ℝ)) := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hT0 : 0 < T := by linarith
  have hle : W (wT T) n (n + 1) ≤ (Ncount n (n + 1) : ℝ) * (T ^ 2 / (T ^ 2 + (n : ℝ) ^ 2)) := by
    rw [Ncount_eq_sum, Finset.sum_mul, W]
    apply Finset.sum_le_sum
    intro ρ hρ
    rw [Set.Finite.mem_toFinset] at hρ
    unfold wT
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    have : (n : ℝ) < ρ.im := hρ.2.1
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    nlinarith
  refine hle.trans ?_
  have h1 := hA n
  rw [abs_of_nonneg (by positivity)] at h1
  have h2 := weight_log_le hT (n.cast_nonneg (α := ℝ))
  have hw0 : 0 ≤ T ^ 2 / (T ^ 2 + (n : ℝ) ^ 2) := by positivity
  calc (Ncount n (n + 1) : ℝ) * (T ^ 2 / (T ^ 2 + (n : ℝ) ^ 2))
      ≤ A₀ * Real.log ((n : ℝ) + 3) * (T ^ 2 / (T ^ 2 + (n : ℝ) ^ 2)) :=
        mul_le_mul_of_nonneg_right h1 hw0
    _ = A₀ * (T ^ 2 / (T ^ 2 + (n : ℝ) ^ 2) * Real.log ((n : ℝ) + 3)) := by ring
    _ ≤ A₀ * ((2 * Real.log (T + 3) + 4) * (1 + (n : ℝ) / T) ^ (-(3 / 2 : ℝ))) :=
        mul_le_mul_of_nonneg_left h2 hA₀
    _ = _ := by ring

lemma wT_first {T : ℝ} : W (wT T) 0 1 ≤ (Ncount 0 1 : ℝ) := by
  rw [Ncount_eq_sum, W]
  apply Finset.sum_le_sum
  intro ρ _
  unfold wT
  have h1 : T ^ 2 / (T ^ 2 + ρ.im ^ 2) ≤ 1 := by
    rcases eq_or_lt_of_le (sq_nonneg T) with h | h
    · rw [← h, zero_div]; norm_num
    · rw [div_le_one (by positivity)]; nlinarith [sq_nonneg ρ.im]
  calc (zeroMult ρ : ℝ) * (T ^ 2 / (T ^ 2 + ρ.im ^ 2)) ≤ (zeroMult ρ : ℝ) * 1 :=
        mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)
    _ = _ := mul_one _

/-- `∑_{γ > 0} m_ρ T²/(T² + γ²) ≤ N(0, 1] + 2A₀ T (2 log(T + 3) + 4)`. -/
lemma tsum_upper_wT_le {T : ℝ} (hT : 1 ≤ T) {A₀ : ℝ} (hA₀ : 0 ≤ A₀)
    (hA : ∀ t : ℝ, (Ncount t (t + 1) : ℝ) ≤ A₀ * Real.log (|t| + 3)) :
    ∑' ρ : UpperZero, ((analyticOrderAt riemannZeta ρ.1).toNat : ℝ)
        * (T ^ 2 / (T ^ 2 + ρ.1.im ^ 2)) ≤
      (Ncount 0 1 : ℝ) + A₀ * (2 * Real.log (T + 3) + 4) * (2 * T) := by
  have hT0 : 0 < T := by linarith
  set K := A₀ * (2 * Real.log (T + 3) + 4) with hK
  have hK0 : 0 ≤ K := by
    have := Real.log_nonneg (show (1 : ℝ) ≤ T + 3 by linarith)
    positivity
  have hW0 : ∀ n : ℕ, W (wT T) 0 ((n : ℝ) + 1) ≤ (Ncount 0 1 : ℝ)
      + K * ∑ i ∈ Finset.range n, (1 + ((i + 1 : ℕ) : ℝ) / T) ^ (-(3 / 2 : ℝ)) := by
    intro n
    induction n with
    | zero => simpa using wT_first (T := T)
    | succ n ih =>
      have hsplit := W_add (wT T) (a := 0) (b := (n : ℝ) + 1) (c := ((n + 1 : ℕ) : ℝ) + 1)
        (by positivity) (by push_cast; linarith)
      have hwin := wT_window hT (n := n + 1) (by omega) hA₀ hA
      rw [Finset.sum_range_succ, mul_add]
      push_cast at hsplit hwin ih ⊢
      rw [hsplit]
      rw [hK] at ih ⊢
      linarith
  set B : ℝ := (Ncount 0 1 : ℝ) + K * (2 * T) with hB
  have hWB : ∀ n : ℕ, W (wT T) 0 ((n : ℝ) + 1) ≤ B := fun n =>
    (hW0 n).trans (by
      have := mul_le_mul_of_nonneg_left (sum_rpow_le hT0 n) hK0
      simp only [hB]; linarith)
  have hfin : ∀ u : Finset UpperZero,
      ∑ x ∈ u, ((analyticOrderAt riemannZeta x.1).toNat : ℝ) * (T ^ 2 / (T ^ 2 + x.1.im ^ 2)) ≤ B := by
    intro u
    set n : ℕ := ⌈∑ x ∈ u, x.1.im⌉₊ with hn
    have hsub : u.map (Function.Embedding.subtype _) ⊆
        (zerosIn_finite 0 ((n : ℝ) + 1)).toFinset := by
      intro ρ hρ
      rw [Finset.mem_map] at hρ
      obtain ⟨x, hx, rfl⟩ := hρ
      rw [Set.Finite.mem_toFinset]
      refine mem_zerosIn_of_upper x ?_
      have h1 : x.1.im ≤ ∑ y ∈ u, y.1.im :=
        Finset.single_le_sum (f := fun y : UpperZero => y.1.im) (fun y _ => y.2.2.2.2.le) hx
      have h2 : ∑ y ∈ u, y.1.im ≤ n := Nat.le_ceil _
      linarith
    have hnn' : ∀ ρ ∈ (zerosIn_finite 0 ((n : ℝ) + 1)).toFinset, 0 ≤ wT T ρ := fun ρ _ => by
      unfold wT; positivity
    calc ∑ x ∈ u, ((analyticOrderAt riemannZeta x.1).toNat : ℝ) * (T ^ 2 / (T ^ 2 + x.1.im ^ 2))
        = ∑ ρ ∈ u.map (Function.Embedding.subtype _), wT T ρ := by
          rw [Finset.sum_map]; rfl
      _ ≤ W (wT T) 0 ((n : ℝ) + 1) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun ρ h _ => hnn' ρ h)
      _ ≤ B := hWB n
  have hB0 : 0 ≤ B := by simpa using hfin ∅
  refine (tsum_le_of_sum_le' hB0 hfin).trans (le_of_eq ?_)
  simp only [hB, hK]

end upper

section carrier

open Zeta23 Zeta23.XiPrime Zeta23.XiPrime.ZeroFree
open scoped ComplexConjugate

local notation "C" => zetaZeroConfig.carrier

lemma wT_le_rpow {T γ : ℝ} (m : ℝ) (hm : 0 ≤ m) (hγ : γ ≠ 0) :
    m * (T ^ 2 / (T ^ 2 + γ ^ 2)) ≤ T ^ 2 * (m / |γ| ^ (2 : ℝ)) := by
  rw [show |γ| ^ (2 : ℝ) = γ ^ 2 by rw [Real.rpow_two, sq_abs]]
  have hγ2 : 0 < γ ^ 2 := by positivity
  rw [mul_div_assoc', mul_div_assoc', div_le_div_iff₀ (by positivity) hγ2]
  nlinarith [sq_nonneg T, mul_nonneg hm (sq_nonneg T), mul_nonneg (mul_nonneg hm (sq_nonneg T)) (sq_nonneg T)]

lemma summable_carrier_wT (T : ℝ) :
    Summable (fun ρ : C => (zeroMult (ρ : ℂ) : ℝ) * (T ^ 2 / (T ^ 2 + (ρ : ℂ).im ^ 2))) :=
  Summable.of_nonneg_of_le (fun _ => by positivity)
    (fun ρ => wT_le_rpow _ (Nat.cast_nonneg _) (im_ne_zero ρ))
    ((summable_carrier_rpow (by norm_num : (1 : ℝ) < 2)).mul_left (T ^ 2))

lemma tsum_carrier_wT_le (T : ℝ) :
    ∑' ρ : C, (zeroMult (ρ : ℂ) : ℝ) * (T ^ 2 / (T ^ 2 + (ρ : ℂ).im ^ 2)) ≤
      2 * ∑' ρ : LeanClassics.RvM.UpperZero,
        ((analyticOrderAt riemannZeta ρ.1).toNat : ℝ) * (T ^ 2 / (T ^ 2 + ρ.1.im ^ 2)) := by
  set g : LeanClassics.RvM.UpperZero → ℝ :=
    fun ρ => ((analyticOrderAt riemannZeta ρ.1).toNat : ℝ) * (T ^ 2 / (T ^ 2 + ρ.1.im ^ 2)) with hg
  have hgs : Summable g := by
    refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun ρ => ?_)
      ((LeanClassics.RvM.summable_mult_div_im_rpow (by norm_num : (1 : ℝ) < 2)).mul_left (T ^ 2))
    have h := wT_le_rpow (T := T) _ (Nat.cast_nonneg ((analyticOrderAt riemannZeta ρ.1).toNat))
      ρ.2.2.2.2.ne'
    rw [abs_of_pos ρ.2.2.2.2] at h
    exact h
  have hg0 : ∀ ρ, 0 ≤ g ρ := fun ρ => by simp only [hg]; positivity
  set S : Set C := {ρ | 0 < (ρ : ℂ).im}
  let φp : S → LeanClassics.RvM.UpperZero := fun ρ =>
    ⟨ρ.1.1, ρ.1.2.1, ρ.1.2.2.1, ρ.1.2.2.2, ρ.2⟩
  have hφp : Function.Injective φp := fun x y h => by
    apply Subtype.ext; apply Subtype.ext
    have := congrArg Subtype.val h
    exact this
  have hne1 : ∀ ρ : C, (ρ : ℂ) ≠ 1 := fun ρ h => by
    have := ρ.2.2.2; rw [h, Complex.one_re] at this; exact lt_irrefl _ this
  let φm : (Sᶜ : Set C) → LeanClassics.RvM.UpperZero := fun ρ =>
    ⟨conj (ρ.1 : ℂ), by
      rw [riemannZeta_conj (hne1 ρ.1), ρ.1.2.1, map_zero], by
      rw [Complex.conj_re]; exact ρ.1.2.2.1, by
      rw [Complex.conj_re]; exact ρ.1.2.2.2, by
      rw [Complex.conj_im]
      have h1 : ¬ 0 < (ρ.1 : ℂ).im := ρ.2
      have h2 := im_ne_zero ρ.1
      have : (ρ.1 : ℂ).im < 0 := lt_of_le_of_ne (not_lt.mp h1) h2
      linarith⟩
  have hφm : Function.Injective φm := fun x y h => by
    apply Subtype.ext; apply Subtype.ext
    have := congrArg (fun z => conj (Subtype.val z)) h
    simpa [φm] using this
  have hf := summable_carrier_wT T
  rw [← hf.tsum_subtype_add_tsum_subtype_compl S, two_mul]
  refine add_le_add ?_ ?_
  · refine (hf.subtype S).tsum_le_tsum_of_inj φp hφp (fun c _ => hg0 c) (fun ρ => le_of_eq ?_) hgs
    simp only [hg, φp]
    rfl
  · refine (hf.subtype Sᶜ).tsum_le_tsum_of_inj φm hφm (fun c _ => hg0 c) (fun ρ => le_of_eq ?_) hgs
    simp only [hg, φm, Complex.conj_im, neg_sq]
    rw [analyticOrderAt_zeta_conj (hne1 ρ.1)]
    rfl

end carrier

/-! ### Fourier bounds, the zero sum and the Γ-integral for a general kernel -/

section general

open Zeta23 Zeta23.XiPrime Zeta23.XiPrime.ZeroFree

local notation "C" => zetaZeroConfig.carrier

variable {f : ℝ → ℂ} (hf : ContDiff ℝ 2 f) {R : ℝ} (hsupp : ∀ u, f u ≠ 0 → |u| ≤ R)
  {A T : ℝ} (hT : 0 < T) (hA : ∫ u, ‖f u‖ ≤ A) (hB : ∫ u, ‖deriv (deriv f) u‖ ≤ A * T ^ 2)
include hf hsupp hT hA hB

lemma norm_paperFT_weight (r : ℝ) : ‖paperFT f r‖ ≤ 2 * A * T ^ 2 / (T ^ 2 + r ^ 2) := by
  have hcs := Zeta23.hasCompactSupport_of_support_subset_abs hsupp
  have h1 := Zeta23.norm_paperFT_le (hf.continuous.integrable_of_hasCompactSupport hcs) hsupp (r : ℂ)
  have h2 := Zeta23.norm_paperFT_mul_sq_le hf hsupp (r : ℂ)
  simp only [Complex.ofReal_im, abs_zero, zero_mul, Real.exp_zero, one_mul, Complex.norm_real,
    Real.norm_eq_abs, sq_abs] at h1 h2
  exact weight_le (h1.trans hA) (h2.trans hB) le_rfl hT

lemma zero_sum_weight (hRH : RiemannHypothesis) :
    ‖∑' ρ : C, (zeroMult (ρ : ℂ) : ℂ) * paperFT f (gammaOf ρ)‖ ≤
      2 * A * ∑' ρ : C, (zeroMult (ρ : ℂ) : ℝ) * (T ^ 2 / (T ^ 2 + (ρ : ℂ).im ^ 2)) := by
  have hsum := (summable_carrier_wT T).mul_left (2 * A)
  have hb : ∀ ρ : C, ‖(zeroMult (ρ : ℂ) : ℂ) * paperFT f (gammaOf ρ)‖ ≤
      2 * A * ((zeroMult (ρ : ℂ) : ℝ) * (T ^ 2 / (T ^ 2 + (ρ : ℂ).im ^ 2))) := fun ρ => by
    rw [norm_mul, Complex.norm_natCast, VonKoch.gammaOf_eq_of_rh hRH ρ]
    have h := norm_paperFT_weight hf hsupp hT hA hB (ρ : ℂ).im
    calc (zeroMult (ρ : ℂ) : ℝ) * ‖paperFT f (((ρ : ℂ).im : ℝ) : ℂ)‖
        ≤ (zeroMult (ρ : ℂ) : ℝ) * (2 * A * T ^ 2 / (T ^ 2 + (ρ : ℂ).im ^ 2)) :=
          mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)
      _ = _ := by ring
  have hns : Summable fun ρ : C => ‖(zeroMult (ρ : ℂ) : ℂ) * paperFT f (gammaOf ρ)‖ :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hb hsum
  refine (norm_tsum_le_tsum_norm hns).trans ?_
  rw [← tsum_mul_left]
  exact hns.tsum_le_tsum hb hsum

lemma gamma_weight {Cd : ℝ} (hCd : 0 < Cd)
    (hG : ∀ r : ℝ, |Zeta23.EF.gammaBracket r| ≤ Cd * Real.log (2 + |r|)) (hT1 : 1 ≤ T) :
    ‖(1 / (2 * Real.pi) : ℂ) * ∫ r : ℝ, paperFT f r * (Zeta23.EF.gammaBracket r : ℂ)‖ ≤
      2 * A * Cd * (2 * Real.log (T + 3) + 4) * (4 * T) := by
  have hA0 : 0 ≤ A := (integral_nonneg fun _ => norm_nonneg _).trans hA
  set L := 2 * Real.log (T + 3) + 4 with hL
  have hL0 : 0 ≤ L := by
    have := Real.log_nonneg (show (1 : ℝ) ≤ T + 3 by linarith); rw [hL]; positivity
  have hpt : ∀ r : ℝ, ‖paperFT f r * (Zeta23.EF.gammaBracket r : ℂ)‖ ≤
      (2 * A * Cd * L) * (1 + |r| / T) ^ (-(3 / 2 : ℝ)) := fun r => by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have h1 := norm_paperFT_weight hf hsupp hT hA hB r
    have h2 := hG r
    have h3 := weight_log_le hT1 (abs_nonneg r)
    rw [sq_abs] at h3
    have hlog : Real.log (2 + |r|) ≤ Real.log (|r| + 3) :=
      Real.log_le_log (by positivity) (by linarith)
    have hw0 : 0 ≤ T ^ 2 / (T ^ 2 + r ^ 2) := by positivity
    calc ‖paperFT f r‖ * |Zeta23.EF.gammaBracket r|
        ≤ (2 * A * T ^ 2 / (T ^ 2 + r ^ 2)) * (Cd * Real.log (|r| + 3)) :=
          mul_le_mul h1 (h2.trans (mul_le_mul_of_nonneg_left hlog hCd.le)) (abs_nonneg _)
            (by positivity)
      _ = 2 * A * Cd * (T ^ 2 / (T ^ 2 + r ^ 2) * Real.log (|r| + 3)) := by ring
      _ ≤ 2 * A * Cd * (L * (1 + |r| / T) ^ (-(3 / 2 : ℝ))) :=
          mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = _ := by ring
  have hnorm := norm_integral_le_of_norm_le ((integrable_rpow_abs hT).const_mul (2 * A * Cd * L))
    (Eventually.of_forall hpt)
  rw [integral_const_mul, integral_rpow_abs hT] at hnorm
  have hc : ‖(1 / (2 * Real.pi) : ℂ)‖ ≤ 1 := by
    rw [show (1 / (2 * Real.pi) : ℂ) = ((1 / (2 * Real.pi) : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
    rw [div_le_one (by positivity)]; linarith [Real.pi_gt_three]
  rw [norm_mul]
  calc ‖(1 / (2 * Real.pi) : ℂ)‖ * ‖∫ r : ℝ, paperFT f r * (Zeta23.EF.gammaBracket r : ℂ)‖
      ≤ 1 * (2 * A * Cd * L * (4 * T)) :=
        mul_le_mul hc hnorm (norm_nonneg _) zero_le_one
    _ = _ := by ring

end general

/-! ### The explicit formula for the window kernel -/

section window

open Zeta23 Zeta23.XiPrime Zeta23.XiPrime.ZeroFree

local notation "C" => zetaZeroConfig.carrier

variable {a η : ℝ}

lemma hasCompactSupport_kD (hη : 0 < η) : HasCompactSupport (kD a η) :=
  (hasCompactSupport_k (a := a + η) hη).sub (hasCompactSupport_k (a := a) hη)

open ArithmeticFunction in
lemma ef_identity_D (hη : 0 < η) :
    ((primeSum (a + η) η - primeSum a η : ℝ) : ℂ) = paperFT (kD a η) (I / 2)
      + paperFT (kD a η) (-I / 2)
      + ((1 / (2 * Real.pi) : ℂ) * ∫ r : ℝ, paperFT (kD a η) r * (Zeta23.EF.gammaBracket r : ℂ))
      - ∑' ρ : C, (zeroMult (ρ : ℂ) : ℂ) * paperFT (kD a η) (gammaOf ρ) := by
  have hEF := (Zeta23.WeilEF.EF_lit_zeta zetaSeam (kD a η) contDiff_kD
    (hasCompactSupport_kD hη)).2
  have hterm : ∀ n : ℕ, ((Λ n / Real.sqrt n : ℝ) : ℂ) * (kD a η (Real.log n) + kD a η (-Real.log n))
      = ((Λ n * Q (a + η) η (Real.log n) : ℝ) : ℂ) - ((Λ n * Q a η (Real.log n) : ℝ) : ℂ) := by
    intro n
    rw [← prime_term (a := a + η), ← prime_term (a := a)]
    unfold kD; ring
  have hs1 : Summable fun n : ℕ => Λ n * Q (a + η) η (Real.log n) :=
    summable_of_ne_finset_zero (primeSum_finite hη)
  have hs0 : Summable fun n : ℕ => Λ n * Q a η (Real.log n) :=
    summable_of_ne_finset_zero (primeSum_finite hη)
  have hP : ∑' n : ℕ, ((Λ n / Real.sqrt n : ℝ) : ℂ) * (kD a η (Real.log n) + kD a η (-Real.log n))
      = ((primeSum (a + η) η - primeSum a η : ℝ) : ℂ) := by
    rw [tsum_congr hterm, (Complex.summable_ofReal.mpr hs1).tsum_sub
      (Complex.summable_ofReal.mpr hs0), primeSum, primeSum, Complex.ofReal_sub,
      Complex.ofReal_tsum, Complex.ofReal_tsum]
  have e : ∑' ρ : C, (zeroMult (ρ : ℂ) : ℂ) * paperFT (kD a η) (gammaOf ρ)
      = Zeta23.EF.literatureRHS (kD a η) := hEF
  rw [Zeta23.EF.literatureRHS, hP] at e
  generalize (∫ r : ℝ, paperFT (kD a η) r * (Zeta23.EF.gammaBracket r : ℂ)) = G at e ⊢
  generalize (∑' ρ : C, (zeroMult (ρ : ℂ) : ℂ) * paperFT (kD a η) (gammaOf ρ)) = Z at e ⊢
  linear_combination e

lemma paperFT_kD_neg_I_half :
    paperFT (kD a η) (-I / 2)
      = ((∫ u, (F (a + η) η u - F a η u) * Real.exp (u / 2) : ℝ) : ℂ) := by
  rw [Zeta23.paperFT_def, ← integral_complex_ofReal]
  refine integral_congr_ae (Eventually.of_forall fun u => ?_)
  simp only [kD, k]
  rw [show I * (-I / 2) * (u : ℂ) = ((u / 2 : ℝ) : ℂ) by
    push_cast; ring_nf; rw [I_sq]; ring, ← Complex.ofReal_exp]
  push_cast; ring

variable (ha : 1 ≤ a) (hη : 0 < η)
include ha hη

lemma norm_paperFT_kD_I_half : ‖paperFT (kD a η) (I / 2)‖ ≤ 2 * η := by
  rw [Zeta23.paperFT_def]
  have hint : Integrable ((Icc a (a + 2 * η)).indicator (fun _ : ℝ => (1 : ℝ))) :=
    integrable_indicator_Icc _ _ _
  refine (norm_integral_le_of_norm_le hint (Eventually.of_forall fun u => ?_)).trans
    (by rw [integral_indicator_Icc _ _ _ (by linarith)]; linarith)
  rw [norm_mul, show I * (I / 2) * (u : ℂ) = ((-(u / 2) : ℝ) : ℂ) by
    push_cast; ring_nf; rw [I_sq]; ring, ← Complex.ofReal_exp, Complex.norm_real,
    Real.norm_eq_abs, Real.abs_exp, kD_eq, Complex.norm_real, Real.norm_eq_abs]
  by_cases hu : u ∈ Icc a (a + 2 * η)
  · rw [indicator_of_mem hu, P_eq_one (by linarith [hu.1]), mul_one,
      abs_of_nonneg (mul_nonneg (E_pos u).le (dQ_nonneg hη u))]
    unfold E
    rw [mul_comm (Real.exp (u / 2)), mul_assoc, ← Real.exp_add, show u / 2 + -(u / 2) = 0 by ring,
      Real.exp_zero, mul_one]
    exact dQ_le_one u
  · rw [indicator_of_notMem hu, dQ_eq_zero hη (fun h => hu ⟨h.1.le, h.2.le⟩), mul_zero, abs_zero,
      zero_mul]

omit ha hη in
lemma continuous_dQ : Continuous (dQ a η) := by
  unfold dQ Q
  have := Real.smoothTransition.continuous
  fun_prop

omit ha in
lemma integral_dQ : ∫ u, dQ a η u = η := by
  have h0 : ∫ u, dQ a η u = ∫ u in a..a + 2 * η, dQ a η u := by
    rw [intervalIntegral.integral_of_le (by linarith), ← integral_Icc_eq_integral_Ioc,
      ← integral_indicator measurableSet_Icc]
    congr 1; funext u
    by_cases hu : u ∈ Icc a (a + 2 * η)
    · rw [indicator_of_mem hu]
    · rw [indicator_of_notMem hu, dQ_eq_zero hη (fun h => hu ⟨h.1.le, h.2.le⟩)]
  have hsT := Real.smoothTransition.continuous
  have hI : ∀ p q : ℝ, IntervalIntegrable sT volume p q := fun p q => hsT.intervalIntegrable p q
  have e1 : ∫ u in a..a + 2 * η, sT ((u - a) / η) = η * ∫ v in (0 : ℝ)..2, sT v := by
    have := intervalIntegral.integral_comp_div_sub (f := sT) (a := a) (b := a + 2 * η) hη.ne' (a / η)
    simp only [smul_eq_mul] at this
    rw [show (a / η - a / η) = 0 by ring,
      show (a + 2 * η) / η - a / η = 2 by rw [← sub_div, div_eq_iff hη.ne']; ring]
      at this
    rw [← this]
    congr 1; funext u; congr 1; field_simp
  have e2 : ∫ u in a..a + 2 * η, sT ((u - (a + η)) / η) = η * ∫ v in (-1 : ℝ)..1, sT v := by
    have := intervalIntegral.integral_comp_div_sub (f := sT) (a := a) (b := a + 2 * η) hη.ne'
      ((a + η) / η)
    simp only [smul_eq_mul] at this
    rw [show a / η - (a + η) / η = -1 by rw [← sub_div, div_eq_iff hη.ne']; ring,
      show (a + 2 * η) / η - (a + η) / η = 1 by rw [← sub_div, div_eq_iff hη.ne']; ring] at this
    rw [← this]
    congr 1; funext u; congr 1; field_simp
  have i12 : ∫ v in (1 : ℝ)..2, sT v = 1 := by
    rw [intervalIntegral.integral_congr (g := fun _ => (1 : ℝ)) (fun v hv => by
      rw [uIcc_of_le (by norm_num)] at hv
      exact Real.smoothTransition.one_of_one_le hv.1)]
    simp only [intervalIntegral.integral_const, smul_eq_mul, mul_one]
    norm_num
  have im10 : ∫ v in (-1 : ℝ)..0, sT v = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) (fun v hv => by
      rw [uIcc_of_le (by norm_num)] at hv
      exact Real.smoothTransition.zero_of_nonpos hv.2)]
    simp
  have s02 := intervalIntegral.integral_add_adjacent_intervals (hI 0 1) (hI 1 2)
  have sm11 := intervalIntegral.integral_add_adjacent_intervals (hI (-1) 0) (hI 0 1)
  have hsub : ∫ u in a..a + 2 * η, dQ a η u
      = (∫ u in a..a + 2 * η, sT ((u - a) / η)) - ∫ u in a..a + 2 * η, sT ((u - (a + η)) / η) := by
    rw [← intervalIntegral.integral_sub]
    · congr 1; funext u; exact dQ_eq u
    · exact (hsT.comp (by fun_prop)).intervalIntegrable _ _
    · exact (hsT.comp (by fun_prop)).intervalIntegrable _ _
  rw [h0, hsub, e1, e2, ← s02, ← sm11, i12, im10]
  ring

/-- The main term: `∫ (F(a + η) − F(a)) e^{u/2} du ≥ e^a η`. -/
lemma main_D : Real.exp a * η ≤ ∫ u, (F (a + η) η u - F a η u) * Real.exp (u / 2) := by
  have hint1 : Integrable fun u => (F (a + η) η u - F a η u) * Real.exp (u / 2) := by
    have := (integrable_F_mul_exp (a := a + η) hη).sub (integrable_F_mul_exp (a := a) hη)
    refine this.congr (Eventually.of_forall fun u => ?_)
    simp only [Pi.sub_apply]; ring
  have hcs : HasCompactSupport (dQ a η) :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := a) (b := a + 2 * η))
      (fun u hu => by
        by_contra h
        exact hu (dQ_eq_zero hη (fun h' => h ⟨h'.1.le, h'.2.le⟩)))
  have hint2 : Integrable fun u => Real.exp a * dQ a η u :=
    ((continuous_dQ (a := a) (η := η)).integrable_of_hasCompactSupport hcs).const_mul _
  have hle := integral_mono hint2 hint1 (fun u => by
    simp only
    rw [F_sub_eq]
    by_cases hu : u ∈ Ioo a (a + 2 * η)
    · rw [P_eq_one (by linarith [hu.1]), mul_one]
      have h1 : Real.exp a ≤ Real.exp u := Real.exp_le_exp.mpr hu.1.le
      have h2 := dQ_nonneg (a := a) hη u
      have e : E u * dQ a η u * Real.exp (u / 2) = Real.exp u * dQ a η u := by
        unfold E
        rw [show Real.exp u = Real.exp (u / 2) * Real.exp (u / 2) by rw [← Real.exp_add]; ring_nf]
        ring
      rw [e]
      exact mul_le_mul_of_nonneg_right h1 h2
    · rw [dQ_eq_zero hη hu]; simp)
  rw [integral_const_mul, integral_dQ hη] at hle
  exact hle

end window

/-! ### The window estimate under RH -/

section assemble

open Zeta23 Zeta23.XiPrime Zeta23.XiPrime.ZeroFree

local notation "C" => zetaZeroConfig.carrier

/-- Under RH: `e^a η ≤ ∑ Λ(n) ΔQ(log n) + 2η + M₂ (K₁ + K₂ log(5c/η + 3))`. -/
lemma window_bound (hRH : RiemannHypothesis) :
    ∃ c K₁ K₂ : ℝ, 1 ≤ c ∧ 0 ≤ K₁ ∧ 0 ≤ K₂ ∧ ∀ a η : ℝ, 1 ≤ a → 0 < η → η ≤ 1 / 2 →
      Real.exp a * η ≤ (primeSum (a + η) η - primeSum a η) + 2 * η
        + M2 a η * (K₁ + K₂ * Real.log (5 * c / η + 3)) := by
  obtain ⟨c, hc1, hc⟩ := exists_ramp_bound
  obtain ⟨Cd, hCd, hG⟩ := gammaBracket_bound
  obtain ⟨A₀, hA₀1, hA⟩ := Zeta23.RvM.zeta_local_zero_count
  set N01 : ℝ := (Zeta23.Ncount 0 1 : ℝ) with hN01
  have hN0 : 0 ≤ N01 := Nat.cast_nonneg _
  refine ⟨c, 4 * N01 + 320 * c * (A₀ + Cd), 160 * c * (A₀ + Cd), hc1, by positivity,
    by positivity, fun a η ha hη hη2 => ?_⟩
  have hη1 : η ≤ 1 := by linarith
  set M := M2 a η with hM
  have hM0 : 0 < M := Real.exp_pos _
  set Ah := 2 * η * M with hAh
  set T := 5 * c / η with hT
  have hT0 : 0 < T := by positivity
  have hT1 : 1 ≤ T := by rw [hT, le_div_iff₀ hη]; linarith
  have hAT : Ah * T = 10 * c * M := by rw [hAh, hT]; field_simp; ring
  have hAhM : Ah ≤ M := by rw [hAh]; nlinarith
  have hIA : ∫ u, ‖kD a η u‖ ≤ Ah := integral_norm_kD_le ha hη
  have hIB : ∫ u, ‖deriv (deriv (kD a η)) u‖ ≤ Ah * T ^ 2 := by
    refine (integral_norm_kD2_le ha hη hη1 hc1 hc).trans ?_
    rw [hAh, hT, div_le_iff₀ hη]
    have e : 2 * η * M * (5 * c / η) ^ 2 * η = 50 * c ^ 2 * M := by field_simp; ring
    rw [e, ← hM]
    have h1 : 0 ≤ c * M := by positivity
    nlinarith
  have hsupp := kD_supp ha hη
  have hZ := zero_sum_weight contDiff_kD hsupp hT0 hIA hIB hRH
  have hΓ := gamma_weight contDiff_kD hsupp hT0 hIA hIB hCd hG hT1
  have hC := tsum_carrier_wT_le T
  have hU := tsum_upper_wT_le hT1 (by linarith) hA
  have hI := norm_paperFT_kD_I_half ha hη
  have hid := ef_identity_D (a := a) hη
  rw [paperFT_kD_neg_I_half] at hid
  set L := 2 * Real.log (T + 3) + 4 with hL
  have hL0 : 0 ≤ L := by
    have := Real.log_nonneg (show (1 : ℝ) ≤ T + 3 by linarith); rw [hL]; positivity
  set main := ∫ u, (F (a + η) η u - F a η u) * Real.exp (u / 2) with hmain
  set Δ := primeSum (a + η) η - primeSum a η with hΔ
  set hI2 := paperFT (kD a η) (I / 2)
  set G := (1 / (2 * Real.pi) : ℂ) * ∫ r : ℝ, paperFT (kD a η) r * (Zeta23.EF.gammaBracket r : ℂ)
  set Z := ∑' ρ : C, (zeroMult (ρ : ℂ) : ℂ) * paperFT (kD a η) (gammaOf ρ)
  have hdiff : ((main - Δ : ℝ) : ℂ) = -hI2 - G + Z := by
    rw [Complex.ofReal_sub, hid]; ring
  have hle : main - Δ ≤ ‖hI2‖ + ‖G‖ + ‖Z‖ := by
    have h1 : |main - Δ| = ‖-hI2 - G + Z‖ := by
      rw [← hdiff, Complex.norm_real, Real.norm_eq_abs]
    have h2 : ‖-hI2 - G + Z‖ ≤ ‖hI2‖ + ‖G‖ + ‖Z‖ := by
      calc ‖-hI2 - G + Z‖ ≤ ‖-hI2 - G‖ + ‖Z‖ := norm_add_le _ _
        _ ≤ ‖-hI2‖ + ‖G‖ + ‖Z‖ := by gcongr; exact norm_sub_le _ _
        _ = ‖hI2‖ + ‖G‖ + ‖Z‖ := by rw [norm_neg]
    linarith [le_abs_self (main - Δ)]
  have hmainlb := main_D ha hη
  -- the zero sum
  have hAh0 : 0 ≤ Ah := by positivity
  have hZ' : ‖Z‖ ≤ M * (4 * N01) + 80 * c * A₀ * L * M := by
    have hS : ∑' ρ : C, (zeroMult (ρ : ℂ) : ℝ) * (T ^ 2 / (T ^ 2 + (ρ : ℂ).im ^ 2))
        ≤ 2 * (N01 + A₀ * L * (2 * T)) := hC.trans (by rw [hN01, hL]; linarith)
    calc ‖Z‖ ≤ 2 * Ah * ∑' ρ : C, (zeroMult (ρ : ℂ) : ℝ) * (T ^ 2 / (T ^ 2 + (ρ : ℂ).im ^ 2)) := hZ
      _ ≤ 2 * Ah * (2 * (N01 + A₀ * L * (2 * T))) := mul_le_mul_of_nonneg_left hS (by positivity)
      _ = 4 * N01 * Ah + 8 * A₀ * L * (Ah * T) := by ring
      _ ≤ 4 * N01 * M + 8 * A₀ * L * (10 * c * M) := by
          rw [hAT]; gcongr
      _ = M * (4 * N01) + 80 * c * A₀ * L * M := by ring
  have hG' : ‖G‖ ≤ 80 * c * Cd * L * M := by
    calc ‖G‖ ≤ 2 * Ah * Cd * L * (4 * T) := hΓ
      _ = 8 * Cd * L * (Ah * T) := by ring
      _ = 80 * c * Cd * L * M := by rw [hAT]; ring
  have hlog : L = 2 * Real.log (5 * c / η + 3) + 4 := by rw [hL, hT]
  have key : main ≤ Δ + 2 * η + (M * (4 * N01) + 80 * c * A₀ * L * M) + 80 * c * Cd * L * M := by
    linarith
  calc Real.exp a * η ≤ main := hmainlb
    _ ≤ Δ + 2 * η + (M * (4 * N01) + 80 * c * A₀ * L * M) + 80 * c * Cd * L * M := key
    _ = Δ + 2 * η + M * (4 * N01 + 320 * c * (A₀ + Cd)
          + 160 * c * (A₀ + Cd) * Real.log (5 * c / η + 3)) := by rw [hlog]; ring

end assemble

/-! ### Prime powers in a short window -/

section powers

/-- A window `(x, y]` with `y ≤ 2x` and no prime holds at most `√y − √x + 1 + y^{1/3}` prime powers. -/
lemma card_primePow_le {x y : ℝ} (hx : 1 ≤ x) (hxy : x ≤ y) (hy : y ≤ 2 * x)
    (hno : ∀ p : ℕ, p.Prime → x < p → y < p) :
    (((Finset.Ioc ⌊x⌋₊ ⌊y⌋₊).filter IsPrimePow).card : ℝ)
      ≤ Real.sqrt y - Real.sqrt x + 1 + y ^ ((1 : ℝ) / 3) := by
  have hx0 : 0 ≤ x := by linarith
  have hy0 : 0 ≤ y := by linarith
  set S := (Finset.Ioc ⌊x⌋₊ ⌊y⌋₊).filter IsPrimePow with hS
  set U := Finset.Ioc ⌊Real.sqrt x⌋₊ ⌊Real.sqrt y⌋₊ ∪ Finset.Icc 1 ⌊y ^ ((1 : ℝ) / 3)⌋₊ with hU
  -- every element is p^k with p prime and k ≥ 2, x < p^k ≤ y
  have hdecomp : ∀ n ∈ S, ∃ p k : ℕ, p.Prime ∧ 2 ≤ k ∧ p ^ k = n ∧ x < (n : ℝ) ∧ (n : ℝ) ≤ y := by
    intro n hn
    rw [hS, Finset.mem_filter, Finset.mem_Ioc] at hn
    obtain ⟨⟨h1, h2⟩, hpp⟩ := hn
    have hxn : x < n := (Nat.floor_lt hx0).mp h1
    have hny : (n : ℝ) ≤ y := (Nat.le_floor_iff hy0).mp h2
    obtain ⟨p, k, hp, hk, rfl⟩ := (isPrimePow_nat_iff _).mp hpp
    refine ⟨p, k, hp, ?_, rfl, hxn, hny⟩
    by_contra hk2
    have hk1 : k = 1 := by omega
    subst hk1
    have := hno p hp (by simpa using hxn)
    simp at hny; linarith
  have hmaps : ∀ n ∈ S, n.minFac ∈ U := by
    intro n hn
    obtain ⟨p, k, hp, hk, rfl, hxn, hny⟩ := hdecomp n hn
    rw [Nat.pow_minFac (by omega), hp.minFac_eq, hU, Finset.mem_union]
    have hp0 : (0 : ℝ) ≤ p := Nat.cast_nonneg _
    push_cast at hxn hny
    rcases eq_or_lt_of_le hk with h | h
    · subst h
      left
      rw [Finset.mem_Ioc]
      constructor
      · rw [Nat.floor_lt (Real.sqrt_nonneg _)]
        rw [show (p : ℝ) = Real.sqrt ((p : ℝ) ^ 2) by rw [Real.sqrt_sq hp0]]
        exact Real.sqrt_lt_sqrt hx0 hxn
      · rw [Nat.le_floor_iff (Real.sqrt_nonneg _)]
        exact Real.le_sqrt_of_sq_le hny
    · right
      rw [Finset.mem_Icc]
      refine ⟨hp.one_lt.le, ?_⟩
      rw [Nat.le_floor_iff (Real.rpow_nonneg hy0 _)]
      have h3 : (p : ℝ) ^ 3 ≤ y := by
        refine le_trans ?_ hny
        exact pow_le_pow_right₀ (by exact_mod_cast hp.one_lt.le) (by omega)
      have := Real.rpow_le_rpow (by positivity) h3 (by norm_num : (0 : ℝ) ≤ 1 / 3)
      rw [show ((1 : ℝ) / 3) = ((3 : ℕ) : ℝ)⁻¹ by norm_num, Real.pow_rpow_inv_natCast hp0
        (by norm_num)] at this
      calc (p : ℝ) ≤ y ^ ((3 : ℕ) : ℝ)⁻¹ := this
        _ = y ^ ((1 : ℝ) / 3) := by norm_num
  have hinj : Set.InjOn Nat.minFac S := by
    intro n hn n' hn' heq
    obtain ⟨p, k, hp, hk, rfl, hxn, hny⟩ := hdecomp n hn
    obtain ⟨p', k', hp', hk', rfl, hxn', hny'⟩ := hdecomp n' hn'
    rw [Nat.pow_minFac (by omega), hp.minFac_eq, Nat.pow_minFac (by omega), hp'.minFac_eq] at heq
    subst heq
    have hlt : ∀ k k' : ℕ, k < k' → x < ((p ^ k : ℕ) : ℝ) → ((p ^ k' : ℕ) : ℝ) ≤ y → False := by
      intro k k' hkk h1 h2
      have h3 : p ^ (k + 1) ≤ p ^ k' := Nat.pow_le_pow_right hp.pos hkk
      have h4 : 2 * p ^ k ≤ p ^ (k + 1) := by
        rw [pow_succ, mul_comm]; exact Nat.mul_le_mul_left _ hp.two_le
      have h5 : ((2 * p ^ k : ℕ) : ℝ) ≤ ((p ^ k' : ℕ) : ℝ) := by exact_mod_cast h4.trans h3
      push_cast at h5 h1 h2
      linarith
    rcases lt_trichotomy k k' with h | h | h
    · exact (hlt k k' h hxn hny').elim
    · rw [h]
    · exact (hlt k' k h hxn' hny).elim
  have hcard := Finset.card_le_card_of_injOn Nat.minFac hmaps hinj
  have hU' : (U.card : ℝ) ≤ Real.sqrt y - Real.sqrt x + 1 + y ^ ((1 : ℝ) / 3) := by
    have h1 := Finset.card_union_le (Finset.Ioc ⌊Real.sqrt x⌋₊ ⌊Real.sqrt y⌋₊)
      (Finset.Icc 1 ⌊y ^ ((1 : ℝ) / 3)⌋₊)
    have h1' : (U.card : ℝ) ≤ ((Finset.Ioc ⌊Real.sqrt x⌋₊ ⌊Real.sqrt y⌋₊).card : ℝ)
        + ((Finset.Icc 1 ⌊y ^ ((1 : ℝ) / 3)⌋₊).card : ℝ) := by exact_mod_cast h1
    rw [Nat.card_Ioc, Nat.card_Icc, Nat.add_sub_cancel] at h1'
    have h2 : ((⌊Real.sqrt y⌋₊ - ⌊Real.sqrt x⌋₊ : ℕ) : ℝ) ≤ Real.sqrt y - Real.sqrt x + 1 := by
      have hs : Real.sqrt x ≤ Real.sqrt y := Real.sqrt_le_sqrt hxy
      have f1 := Nat.floor_le (Real.sqrt_nonneg y)
      have f2 := Nat.lt_floor_add_one (Real.sqrt x)
      rcases le_total ⌊Real.sqrt x⌋₊ ⌊Real.sqrt y⌋₊ with h | h
      · rw [Nat.cast_sub h]; linarith
      · rw [Nat.sub_eq_zero_of_le h, Nat.cast_zero]; linarith
    have h3 : (⌊y ^ ((1 : ℝ) / 3)⌋₊ : ℝ) ≤ y ^ ((1 : ℝ) / 3) :=
      Nat.floor_le (Real.rpow_nonneg hy0 _)
    linarith
  calc (S.card : ℝ) ≤ U.card := by exact_mod_cast hcard
    _ ≤ _ := hU'

open ArithmeticFunction in
/-- With `y ≥ e^{a + 2η}`, `a = log x`: the window sum is at most
`log y · #{prime powers in (x, y]}`. -/
lemma delta_le {a η x y : ℝ} (hη : 0 < η) (hx : 1 ≤ x) (ha : a = Real.log x)
    (hy : Real.exp (a + 2 * η) ≤ y) :
    primeSum (a + η) η - primeSum a η
      ≤ Real.log y * (((Finset.Ioc ⌊x⌋₊ ⌊y⌋₊).filter IsPrimePow).card : ℝ) := by
  have hx0 : 0 < x := by linarith
  have hy0 : 0 < y := lt_of_lt_of_le (Real.exp_pos _) hy
  have hs1 : Summable fun n : ℕ => Λ n * Q (a + η) η (Real.log n) :=
    summable_of_ne_finset_zero (primeSum_finite hη)
  have hs0 : Summable fun n : ℕ => Λ n * Q a η (Real.log n) :=
    summable_of_ne_finset_zero (primeSum_finite hη)
  have hΔ : primeSum (a + η) η - primeSum a η = ∑' n : ℕ, Λ n * dQ a η (Real.log n) := by
    rw [primeSum, primeSum, ← hs1.tsum_sub hs0]
    congr 1; funext n; unfold dQ; ring
  set s := Finset.Ioc ⌊x⌋₊ ⌊y⌋₊
  have hzero : ∀ n ∉ s, Λ n * dQ a η (Real.log n) = 0 := by
    intro n hn
    rcases Nat.eq_zero_or_pos n with rfl | hn0
    · simp
    have hn0' : (0 : ℝ) < n := by exact_mod_cast hn0
    rw [dQ_eq_zero hη, mul_zero]
    intro hm
    apply hn
    rw [Finset.mem_Ioc]
    constructor
    · rw [Nat.floor_lt hx0.le]
      have := hm.1
      rw [ha, ← Real.exp_lt_exp, Real.exp_log hx0, Real.exp_log hn0'] at this
      exact this
    · rw [Nat.le_floor_iff hy0.le]
      have := hm.2
      rw [← Real.exp_lt_exp, Real.exp_log hn0'] at this
      linarith
  rw [hΔ, tsum_eq_sum (s := s) (fun n hn => hzero n hn), Finset.card_filter, Nat.cast_sum,
    Finset.mul_sum]
  refine Finset.sum_le_sum fun n hn => ?_
  rw [Finset.mem_Ioc] at hn
  have hxn : x < n := (Nat.floor_lt hx0.le).mp hn.1
  have hny : (n : ℝ) ≤ y := (Nat.le_floor_iff hy0.le).mp hn.2
  have hn1 : (1 : ℝ) ≤ n := by
    have : 1 ≤ n := by
      have := hn.1; omega
    exact_mod_cast this
  by_cases hpp : IsPrimePow n
  · rw [if_pos hpp, Nat.cast_one, mul_one]
    calc Λ n * dQ a η (Real.log n) ≤ Λ n * 1 :=
          mul_le_mul_of_nonneg_left (dQ_le_one _) vonMangoldt_nonneg
      _ = Λ n := mul_one _
      _ ≤ Real.log n := vonMangoldt_le_log
      _ ≤ Real.log y := Real.log_le_log (by linarith) hny
  · rw [if_neg hpp, Nat.cast_zero, mul_zero, vonMangoldt_eq_zero_iff.mpr hpp, zero_mul]

end powers

/-! ### Cramér's theorem -/

/-- **Cramér (1920): under RH there is `C` such that every large `x` has a prime in
`(x, x + C √x log x]`.** -/
theorem exists_prime_between_of_riemannHypothesis (hRH : RiemannHypothesis) :
    ∃ C : ℝ, ∀ᶠ x : ℝ in atTop, ∃ p : ℕ, p.Prime ∧ x < p ∧
      (p : ℝ) ≤ x + C * (Real.sqrt x * Real.log x) := by
  obtain ⟨c, K₁, K₂, hc1, hK₁, hK₂, hW⟩ := window_bound hRH
  have hl5 : 0 ≤ Real.log (5 * c + 3) := Real.log_nonneg (by linarith)
  set K := 2 * (K₁ + K₂ * Real.log (5 * c + 3) + K₂) with hK
  have hK0 : 0 ≤ K := by positivity
  set Lc := K + 1 with hLc
  have hLc1 : 1 ≤ Lc := by linarith
  refine ⟨4 * Lc, ?_⟩
  have hlog := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).bound
    (show (0 : ℝ) < 1 / (32 * Lc) by positivity)
  have hsix := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 6)).eventually_ge_atTop 16
  filter_upwards [hlog, hsix, eventually_ge_atTop 144] with x hlx hx6 hx
  have hx0 : 0 < x := by linarith
  set l := Real.log x with hl
  set s := Real.sqrt x with hs
  set t := x ^ ((1 : ℝ) / 3) with ht
  have hl32 : 3 / 2 ≤ l := three_halves_le_log (by linarith)
  have hl0 : 0 < l := by linarith
  have hs12 : 12 ≤ s := by
    rw [hs, show (12 : ℝ) = Real.sqrt (12 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by linarith)
  have hs0 : 0 < s := by linarith
  have hss : s * s = x := Real.mul_self_sqrt hx0.le
  have hsr : s = x ^ ((1 : ℝ) / 2) := Real.sqrt_eq_rpow x
  -- F1: 32 Lc l ≤ s
  have F1 : 32 * Lc * l ≤ s := by
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hl0,
      abs_of_pos (Real.rpow_pos_of_pos hx0 _), ← hsr] at hlx
    have := mul_le_mul_of_nonneg_left hlx (by positivity : (0 : ℝ) ≤ 32 * Lc)
    rwa [← mul_assoc, mul_one_div_cancel (by positivity), one_mul] at this
  -- F2: 16 t ≤ s
  have F2 : 16 * t ≤ s := by
    have e : s = t * x ^ ((1 : ℝ) / 6) := by
      rw [hsr, ht, ← Real.rpow_add hx0]; norm_num
    rw [e]
    have ht0 : 0 ≤ t := Real.rpow_nonneg hx0.le _
    have := mul_le_mul_of_nonneg_left hx6 ht0
    linarith
  have ht0 : 0 ≤ t := Real.rpow_nonneg hx0.le _
  -- the window
  set η := Lc * l / s with hη
  have hη0 : 0 < η := by positivity
  have hη32 : η ≤ 1 / 32 := by
    rw [hη, div_le_iff₀ hs0]; linarith
  have ha1 : 1 ≤ l := by linarith
  set y := x + 4 * Lc * (s * l) with hy
  have hxeta : x * η = Lc * (s * l) := by
    rw [hη, ← hss]; field_simp
  have hxy : x ≤ y := by have : 0 ≤ 4 * Lc * (s * l) := by positivity
                         linarith
  have hy2 : y ≤ 2 * x := by
    have : 4 * Lc * (s * l) ≤ x := by
      rw [← hss]
      have h1 : 4 * Lc * l ≤ s := by
        have : 0 ≤ Lc * l := by positivity
        linarith
      calc 4 * Lc * (s * l) = (4 * Lc * l) * s := by ring
        _ ≤ s * s := mul_le_mul_of_nonneg_right h1 hs0.le
    linarith
  have hexp : Real.exp (l + 2 * η) ≤ y := by
    rw [Real.exp_add, hl, Real.exp_log hx0]
    have h2η : 2 * η < 1 := by linarith
    have hb := Real.exp_bound_div_one_sub_of_interval' (by positivity : 0 < 2 * η) h2η
    have h1 : 1 / (1 - 2 * η) ≤ 1 + 4 * η := by
      rw [div_le_iff₀ (by linarith)]
      have := mul_le_mul_of_nonneg_left hη32 hη0.le
      nlinarith
    have h3 : Real.exp (2 * η) ≤ 1 + 4 * η := hb.le.trans h1
    calc x * Real.exp (2 * η) ≤ x * (1 + 4 * η) := mul_le_mul_of_nonneg_left h3 hx0.le
      _ = x + 4 * (x * η) := by ring
      _ = y := by rw [hxeta, hy]; ring
  by_contra hno
  push Not at hno
  have hno' : ∀ p : ℕ, p.Prime → x < p → y < p := fun p hp hxp => by
    have := hno p hp hxp
    rw [hy] at ⊢; linarith
  -- upper bound for the window sum
  have hΔ := delta_le (a := l) hη0 (by linarith) hl hexp
  have hcard := card_primePow_le (by linarith) hxy hy2 hno'
  have hly : Real.log y ≤ 2 * l := by
    calc Real.log y ≤ Real.log (2 * x) := Real.log_le_log (by linarith) hy2
      _ = Real.log 2 + l := Real.log_mul (by norm_num) hx0.ne'
      _ ≤ 2 * l := by have := Real.log_two_lt_d9; linarith
  have hly0 : 0 ≤ Real.log y := Real.log_nonneg (by linarith)
  have hsy : Real.sqrt y - s ≤ 4 * Lc * l := by
    have hsy0 : s ≤ Real.sqrt y := Real.sqrt_le_sqrt hxy
    have hyy : Real.sqrt y * Real.sqrt y = y := Real.mul_self_sqrt (by linarith)
    have : (Real.sqrt y - s) * s ≤ y - x := by
      have h1 := mul_le_mul_of_nonneg_left (show s ≤ Real.sqrt y + s by linarith)
        (sub_nonneg.mpr hsy0)
      have h2 : (Real.sqrt y - s) * (Real.sqrt y + s) = Real.sqrt y * Real.sqrt y - s * s := by
        ring
      rw [h2, hyy, hss] at h1
      exact h1
    rw [hy] at this
    have e : x + 4 * Lc * (s * l) - x = (4 * Lc * l) * s := by ring
    rw [e] at this
    exact le_of_mul_le_mul_right this hs0
  have hty : y ^ ((1 : ℝ) / 3) ≤ 2 * t := by
    calc y ^ ((1 : ℝ) / 3) ≤ (2 * x) ^ ((1 : ℝ) / 3) :=
          Real.rpow_le_rpow (by linarith) hy2 (by norm_num)
      _ = 2 ^ ((1 : ℝ) / 3) * t := Real.mul_rpow (by norm_num) hx0.le
      _ ≤ 2 * t := by
          refine mul_le_mul_of_nonneg_right ?_ ht0
          calc (2 : ℝ) ^ ((1 : ℝ) / 3) ≤ 2 ^ (1 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
            _ = 2 := Real.rpow_one 2
  have hbound : 0 ≤ Real.sqrt y - s + 1 + y ^ ((1 : ℝ) / 3) := by
    have := Real.sqrt_le_sqrt hxy
    have := Real.rpow_nonneg (show (0 : ℝ) ≤ y by linarith) ((1 : ℝ) / 3)
    linarith
  have hΔ' : primeSum (l + η) η - primeSum l η ≤ 2 * l * (4 * Lc * l + 1 + 2 * t) := by
    refine hΔ.trans ?_
    calc Real.log y * (((Finset.Ioc ⌊x⌋₊ ⌊y⌋₊).filter IsPrimePow).card : ℝ)
        ≤ Real.log y * (Real.sqrt y - s + 1 + y ^ ((1 : ℝ) / 3)) :=
          mul_le_mul_of_nonneg_left hcard hly0
      _ ≤ 2 * l * (4 * Lc * l + 1 + 2 * t) :=
          mul_le_mul hly (by linarith) hbound (by positivity)
  -- the error term
  have hM2 : M2 l η ≤ 2 * s := by
    unfold M2
    rw [show (l + 2 * η) / 2 = l / 2 + η by ring, Real.exp_add]
    have h1 : Real.exp (l / 2) = s := by
      rw [hs, Real.sqrt_eq_rpow, Real.rpow_def_of_pos hx0, ← hl]
      congr 1; ring
    have h2 : Real.exp η ≤ 2 :=
      (Real.exp_le_exp.mpr (by linarith)).trans exp_half_le_two
    rw [h1]
    calc s * Real.exp η ≤ s * 2 := mul_le_mul_of_nonneg_left h2 hs0.le
      _ = 2 * s := by ring
  have hlog5 : Real.log (5 * c / η + 3) ≤ Real.log (5 * c + 3) + l := by
    have h1 : 5 * c / η ≤ 5 * c * s := by
      rw [hη, div_div_eq_mul_div]
      exact div_le_self (by positivity) (one_le_mul_of_one_le_of_one_le hLc1 ha1)
    have h2 : 5 * c / η + 3 ≤ (5 * c + 3) * x := by
      have hsx : s ≤ x := by
        rw [← hss]; exact le_mul_of_one_le_left hs0.le (by linarith)
      have := mul_le_mul_of_nonneg_left hsx (by positivity : (0 : ℝ) ≤ 5 * c)
      have : (3 : ℝ) ≤ 3 * x := by linarith
      linarith
    calc Real.log (5 * c / η + 3) ≤ Real.log ((5 * c + 3) * x) :=
          Real.log_le_log (by positivity) h2
      _ = Real.log (5 * c + 3) + l := Real.log_mul (by positivity) hx0.ne'
  have herr : M2 l η * (K₁ + K₂ * Real.log (5 * c / η + 3)) ≤ K * (s * l) := by
    have hin : K₁ + K₂ * Real.log (5 * c / η + 3) ≤ (K₁ + K₂ * Real.log (5 * c + 3) + K₂) * l := by
      have h0 := mul_le_mul_of_nonneg_left hlog5 hK₂
      have h1 : K₁ + K₂ * Real.log (5 * c + 3) ≤ (K₁ + K₂ * Real.log (5 * c + 3)) * l :=
        le_mul_of_one_le_right (by positivity) ha1
      have e : (K₁ + K₂ * Real.log (5 * c + 3) + K₂) * l
          = (K₁ + K₂ * Real.log (5 * c + 3)) * l + K₂ * l := by ring
      rw [e, mul_add] at *
      linarith
    have hin0 : 0 ≤ K₁ + K₂ * Real.log (5 * c / η + 3) := by
      have := Real.log_nonneg (show (1 : ℝ) ≤ 5 * c / η + 3 by
        have : 0 ≤ 5 * c / η := by positivity
        linarith)
      positivity
    calc M2 l η * (K₁ + K₂ * Real.log (5 * c / η + 3))
        ≤ (2 * s) * ((K₁ + K₂ * Real.log (5 * c + 3) + K₂) * l) :=
          mul_le_mul hM2 hin hin0 (by positivity)
      _ = K * (s * l) := by rw [hK]; ring
  have hmain := hW l η ha1 hη0 (by linarith)
  rw [hl, Real.exp_log hx0, ← hl, hxeta] at hmain
  -- contradiction
  have key : Lc * (s * l) ≤ 2 * l * (4 * Lc * l + 1 + 2 * t) + 1 + K * (s * l) := by
    have : 2 * η ≤ 1 := by linarith
    linarith
  have hsl : 18 ≤ s * l := by
    have := mul_le_mul hs12 hl32 (by norm_num) hs0.le
    linarith
  have p1 : l * (8 * Lc * l) ≤ l * (s / 4) := mul_le_mul_of_nonneg_left (by linarith) hl0.le
  have p2 : l * 2 ≤ l * (s / 6) := mul_le_mul_of_nonneg_left (by linarith) hl0.le
  have p3 : l * (4 * t) ≤ l * (s / 4) := mul_le_mul_of_nonneg_left (by linarith) hl0.le
  have e : 2 * l * (4 * Lc * l + 1 + 2 * t) = l * (8 * Lc * l) + l * 2 + l * (4 * t) := by ring
  have e2 : Lc * (s * l) = K * (s * l) + s * l := by rw [hLc]; ring
  have e3 : l * (s / 4) = s * l / 4 := by ring
  have e4 : l * (s / 6) = s * l / 6 := by ring
  rw [e, e2] at key
  rw [e3] at p1 p3
  rw [e4] at p2
  linarith

end LeanClassics.Cramer
