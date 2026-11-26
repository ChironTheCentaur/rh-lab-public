import LeanClassics.PartialLiSharpZeta
import LeanClassics.PartialLiNumericSharp

/-!
Partial Li, rung L5 numeric instance: T = 3·10¹², N = 685·10²⁴ (2.65·T² log T), Y = N/3.14159.
The integral ∫_T^R φ(N/(2t²))·u(t) dt is bounded by five chord cells with endpoints T·{1, 1.1, 1.2, 1.3, 1.4, 1.5}
(`integral_cell_le`) and the tail beyond 1.5T (`integral_tail_le`); every exponential is bounded by
e^{m+f} ≤ e_hi^m (1/(1 − f/10))^10 at the exact rational exponent N/(2a²) = m + f. Python prototype (exact rationals,
same bounds): criterion ratio 1.26 at this N; the method's optimum is about 6.91·10²⁶.
-/

open Real MeasureTheory intervalIntegral Set

noncomputable section

namespace LeanClassics.PartialLi

/-- N = 685·10²⁴. -/
def nstarL5 : ℕ := 685 * 10 ^ 24

/-- Y = N/3.14159. -/
def YL5 : ℝ := 685 * 10 ^ 24 / 3.14159

lemma ii_Gu {N x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) :
    IntervalIntegrable (fun t => phi (N / (2 * t ^ 2)) * uf t) volume x y :=
  ((continuousOn_Gphi N hx).mul (continuousOn_uf hx)).intervalIntegrable_of_Icc hxy

/-- A cell with numeric bounds substituted. -/
lemma cell_num {N a b Lb l2 p0 E : ℝ} (hN : 0 < N) (ha : 2 * π ≤ a) (hab : a < b)
    (hLb : Real.log b ≤ Lb) (hl2 : l2 ≤ Real.log (2 * π)) (hp0 : p0 ≤ π) (hp0pos : 0 < p0)
    (hE : Real.exp (N / (2 * a ^ 2)) ≤ E) :
    ∫ t in a..b, phi (N / (2 * t ^ 2)) * uf t ≤
      2 * ((Lb - l2) / (2 * p0) + 2 / 5 / a) * E * ((b - a) / (N / (2 * a ^ 2) - N / (2 * b ^ 2))) := by
  have hpi := Real.pi_pos
  have ha0 : 0 < a := by linarith
  have hb0 : 0 < b := by linarith
  have hD : 0 < N / (2 * a ^ 2) - N / (2 * b ^ 2) := by
    rw [sub_pos]; apply div_lt_div_of_pos_left hN (by positivity); nlinarith
  have hW : 0 ≤ (b - a) / (N / (2 * a ^ 2) - N / (2 * b ^ 2)) := div_nonneg (by linarith) hD.le
  have hlb : Real.log (2 * π) ≤ Real.log b := Real.log_le_log (by positivity) (by linarith)
  have hu1 : 0 ≤ (Real.log b - Real.log (2 * π)) / (2 * π) := div_nonneg (by linarith) (by positivity)
  have hu2 : (Real.log b - Real.log (2 * π)) / (2 * π) ≤ (Lb - l2) / (2 * p0) :=
    div_le_div₀ (by linarith) (by linarith) (by positivity) (by linarith)
  have hc := integral_cell_le hN ha hab
  have e : 2 * ((Real.log b - Real.log (2 * π)) / (2 * π) + 2 / 5 / a) * Real.exp (N / (2 * a ^ 2)) *
      (b - a) / (N / (2 * a ^ 2) - N / (2 * b ^ 2)) =
      2 * ((Real.log b - Real.log (2 * π)) / (2 * π) + 2 / 5 / a) * Real.exp (N / (2 * a ^ 2)) *
      ((b - a) / (N / (2 * a ^ 2) - N / (2 * b ^ 2))) := by ring
  rw [e] at hc
  refine hc.trans ?_
  have h25 : 0 ≤ 2 / 5 / a := by positivity
  have hLl : 0 ≤ (Lb - l2) / (2 * p0) := hu1.trans hu2
  gcongr

/-- The tail with numeric bounds substituted. -/
lemma tail_num {N a R La l2 p0 E : ℝ} (hN : 0 < N) (ha : 2 * π ≤ a) (haR : a ≤ R)
    (hLa : Real.log a ≤ La) (hl2 : l2 ≤ Real.log (2 * π)) (hp0 : p0 ≤ π) (hp0pos : 0 < p0)
    (hE : Real.exp (N / (2 * a ^ 2)) ≤ E) :
    ∫ t in a..R, phi (N / (2 * t ^ 2)) * uf t ≤
      E * (N ^ 2 / 4) * (2 * ((1 / (2 * p0)) * (a ^ 3)⁻¹ * ((La - l2) / 3 + 1 / 9) + 1 / 10 * (a ^ 4)⁻¹)) := by
  have hpi := Real.pi_pos
  have ha0 : 0 < a := by linarith
  have hla : Real.log (2 * π) ≤ Real.log a := Real.log_le_log (by positivity) ha
  refine (integral_tail_le hN ha haR).trans ?_
  have hK : -K4 a ≤ 2 * ((1 / (2 * p0)) * (a ^ 3)⁻¹ * ((La - l2) / 3 + 1 / 9) + 1 / 10 * (a ^ 4)⁻¹) := by
    unfold K4
    have h1 : 1 / (2 * π) ≤ 1 / (2 * p0) := one_div_le_one_div_of_le (by positivity) (by linarith)
    have h2 : 0 ≤ (Real.log a - Real.log (2 * π)) / 3 + 1 / 9 := by linarith
    have h3 : (Real.log a - Real.log (2 * π)) / 3 + 1 / 9 ≤ (La - l2) / 3 + 1 / 9 := by linarith
    have h4 : 1 / (2 * π) * (a ^ 3)⁻¹ * ((Real.log a - Real.log (2 * π)) / 3 + 1 / 9) ≤
        1 / (2 * p0) * (a ^ 3)⁻¹ * ((La - l2) / 3 + 1 / 9) := by gcongr
    linarith
  have hK0 : 0 ≤ -K4 a := by linarith [K4_nonpos ha]
  have hE0 : 0 ≤ E := (Real.exp_pos _).le.trans hE
  gcongr

lemma log_qT_le {q : ℝ} (hq : 0 < q) : Real.log (q * Tpl) ≤ 28.74 + (q - 1) := by
  rw [Real.log_mul hq.ne' (by unfold Tpl; norm_num)]
  have := Real.log_le_sub_one_of_pos hq
  linarith [log_Tpl_le_sharp]

lemma exp_cell0 : Real.exp ((nstarL5 : ℝ) / (2 * (1 * Tpl) ^ 2)) ≤
    2.7182818286 ^ 38 * (1 / (1 - (1 / 18 : ℝ) / 10)) ^ 10 := by
  have h := exp_le_split 38 10 (f := (1 / 18 : ℝ)) (by norm_num) (by norm_num)
  have e : (nstarL5 : ℝ) / (2 * (1 * Tpl) ^ 2) = ((38 : ℕ) : ℝ) + 1 / 18 := by
    unfold nstarL5 Tpl; norm_num
  rw [e]; exact h.trans_eq (by norm_num)

lemma exp_cell1 : Real.exp ((nstarL5 : ℝ) / (2 * (11/10 * Tpl) ^ 2)) ≤
    2.7182818286 ^ 31 * (1 / (1 - (491 / 1089 : ℝ) / 10)) ^ 10 := by
  have h := exp_le_split 31 10 (f := (491 / 1089 : ℝ)) (by norm_num) (by norm_num)
  have e : (nstarL5 : ℝ) / (2 * (11/10 * Tpl) ^ 2) = ((31 : ℕ) : ℝ) + 491 / 1089 := by
    unfold nstarL5 Tpl; norm_num
  rw [e]; exact h.trans_eq (by norm_num)

lemma exp_cell2 : Real.exp ((nstarL5 : ℝ) / (2 * (12/10 * Tpl) ^ 2)) ≤
    2.7182818286 ^ 26 * (1 / (1 - (277 / 648 : ℝ) / 10)) ^ 10 := by
  have h := exp_le_split 26 10 (f := (277 / 648 : ℝ)) (by norm_num) (by norm_num)
  have e : (nstarL5 : ℝ) / (2 * (12/10 * Tpl) ^ 2) = ((26 : ℕ) : ℝ) + 277 / 648 := by
    unfold nstarL5 Tpl; norm_num
  rw [e]; exact h.trans_eq (by norm_num)

lemma exp_cell3 : Real.exp ((nstarL5 : ℝ) / (2 * (13/10 * Tpl) ^ 2)) ≤
    2.7182818286 ^ 22 * (1 / (1 - (788 / 1521 : ℝ) / 10)) ^ 10 := by
  have h := exp_le_split 22 10 (f := (788 / 1521 : ℝ)) (by norm_num) (by norm_num)
  have e : (nstarL5 : ℝ) / (2 * (13/10 * Tpl) ^ 2) = ((22 : ℕ) : ℝ) + 788 / 1521 := by
    unfold nstarL5 Tpl; norm_num
  rw [e]; exact h.trans_eq (by norm_num)

lemma exp_cell4 : Real.exp ((nstarL5 : ℝ) / (2 * (14/10 * Tpl) ^ 2)) ≤
    2.7182818286 ^ 19 * (1 / (1 - (367 / 882 : ℝ) / 10)) ^ 10 := by
  have h := exp_le_split 19 10 (f := (367 / 882 : ℝ)) (by norm_num) (by norm_num)
  have e : (nstarL5 : ℝ) / (2 * (14/10 * Tpl) ^ 2) = ((19 : ℕ) : ℝ) + 367 / 882 := by
    unfold nstarL5 Tpl; norm_num
  rw [e]; exact h.trans_eq (by norm_num)

lemma exp_cell5 : Real.exp ((nstarL5 : ℝ) / (2 * (15/10 * Tpl) ^ 2)) ≤
    2.7182818286 ^ 16 * (1 / (1 - (74 / 81 : ℝ) / 10)) ^ 10 := by
  have h := exp_le_split 16 10 (f := (74 / 81 : ℝ)) (by norm_num) (by norm_num)
  have e : (nstarL5 : ℝ) / (2 * (15/10 * Tpl) ^ 2) = ((16 : ℕ) : ℝ) + 74 / 81 := by
    unfold nstarL5 Tpl; norm_num
  rw [e]; exact h.trans_eq (by norm_num)

/-- The explicit bound B on ∫_T^R φ(N/(2t²))·u(t) dt, R ≥ 1.5T. -/
def BL5 : ℝ := (2 * ((28.74 + (11/10 - 1) - 1.8) / (2 * 3.141592) + 2 / 5 / (1 * Tpl)) * (2.7182818286 ^ 38 * (1 / (1 - (1 / 18 : ℝ) / 10)) ^ 10) * (((11/10) * Tpl - (1) * Tpl) / ((nstarL5 : ℝ) / (2 * ((1) * Tpl) ^ 2) - (nstarL5 : ℝ) / (2 * ((11/10) * Tpl) ^ 2)))) + (2 * ((28.74 + (12/10 - 1) - 1.8) / (2 * 3.141592) + 2 / 5 / (11/10 * Tpl)) * (2.7182818286 ^ 31 * (1 / (1 - (491 / 1089 : ℝ) / 10)) ^ 10) * (((12/10) * Tpl - (11/10) * Tpl) / ((nstarL5 : ℝ) / (2 * ((11/10) * Tpl) ^ 2) - (nstarL5 : ℝ) / (2 * ((12/10) * Tpl) ^ 2)))) + (2 * ((28.74 + (13/10 - 1) - 1.8) / (2 * 3.141592) + 2 / 5 / (12/10 * Tpl)) * (2.7182818286 ^ 26 * (1 / (1 - (277 / 648 : ℝ) / 10)) ^ 10) * (((13/10) * Tpl - (12/10) * Tpl) / ((nstarL5 : ℝ) / (2 * ((12/10) * Tpl) ^ 2) - (nstarL5 : ℝ) / (2 * ((13/10) * Tpl) ^ 2)))) + (2 * ((28.74 + (14/10 - 1) - 1.8) / (2 * 3.141592) + 2 / 5 / (13/10 * Tpl)) * (2.7182818286 ^ 22 * (1 / (1 - (788 / 1521 : ℝ) / 10)) ^ 10) * (((14/10) * Tpl - (13/10) * Tpl) / ((nstarL5 : ℝ) / (2 * ((13/10) * Tpl) ^ 2) - (nstarL5 : ℝ) / (2 * ((14/10) * Tpl) ^ 2)))) + (2 * ((28.74 + (15/10 - 1) - 1.8) / (2 * 3.141592) + 2 / 5 / (14/10 * Tpl)) * (2.7182818286 ^ 19 * (1 / (1 - (367 / 882 : ℝ) / 10)) ^ 10) * (((15/10) * Tpl - (14/10) * Tpl) / ((nstarL5 : ℝ) / (2 * ((14/10) * Tpl) ^ 2) - (nstarL5 : ℝ) / (2 * ((15/10) * Tpl) ^ 2)))) + ((2.7182818286 ^ 16 * (1 / (1 - (74 / 81 : ℝ) / 10)) ^ 10) * ((nstarL5 : ℝ) ^ 2 / 4) * (2 * ((1 / (2 * 3.141592)) * (((15/10) * Tpl) ^ 3)⁻¹ * ((28.74 + (15/10 - 1) - 1.8) / 3 + 1 / 9) + 1 / 10 * (((15/10) * Tpl) ^ 4)⁻¹)))

theorem integral_le_BL5 (R : ℝ) (hR : 15 / 10 * Tpl ≤ R) :
    ∫ t in Tpl..R, phi ((nstarL5 : ℝ) / (2 * t ^ 2)) * uf t ≤ BL5 := by
  have hpi0 := Real.pi_gt_d6
  have hpi1 := Real.pi_lt_d6
  have hN : (0 : ℝ) < nstarL5 := by unfold nstarL5; norm_num
  have hT : 2 * π ≤ Tpl := by unfold Tpl; linarith
  have hT0 : (0 : ℝ) < Tpl := by unfold Tpl; norm_num
  have hl2 := log_two_pi_ge_sharp
  have hp : (3.141592 : ℝ) ≤ π := hpi0.le
  set q1T : ℝ := (11/10) * Tpl with hq1T
  set q2T : ℝ := (12/10) * Tpl with hq2T
  set q3T : ℝ := (13/10) * Tpl with hq3T
  set q4T : ℝ := (14/10) * Tpl with hq4T
  set q5T : ℝ := (15/10) * Tpl with hq5T
  have o0 : Tpl < q1T := by simp only [hq1T]; linarith
  have o1 : q1T < q2T := by simp only [hq1T, hq2T]; linarith
  have o2 : q2T < q3T := by simp only [hq2T, hq3T]; linarith
  have o3 : q3T < q4T := by simp only [hq3T, hq4T]; linarith
  have o4 : q4T < q5T := by simp only [hq4T, hq5T]; linarith
  have o5 : q5T ≤ R := by simp only [hq5T]; linarith
  have g1 : 2 * π ≤ q1T := by simp only [hq1T]; linarith
  have g2 : 2 * π ≤ q2T := by simp only [hq2T]; linarith
  have g3 : 2 * π ≤ q3T := by simp only [hq3T]; linarith
  have g4 : 2 * π ≤ q4T := by simp only [hq4T]; linarith
  have g5 : 2 * π ≤ q5T := by simp only [hq5T]; linarith
  have g0 : 2 * π ≤ Tpl := hT
  have hpos : ∀ x, 2 * π ≤ x → 0 < x := fun x hx => by linarith [Real.pi_pos]
  have s0 := integral_add_adjacent_intervals (ii_Gu (N := (nstarL5 : ℝ)) (hpos _ g0) o0.le) (ii_Gu (N := (nstarL5 : ℝ)) (y := R) (hpos _ g1) (by linarith [o1, o2, o3, o4, o5]))
  have s1 := integral_add_adjacent_intervals (ii_Gu (N := (nstarL5 : ℝ)) (hpos _ g1) o1.le) (ii_Gu (N := (nstarL5 : ℝ)) (y := R) (hpos _ g2) (by linarith [o2, o3, o4, o5]))
  have s2 := integral_add_adjacent_intervals (ii_Gu (N := (nstarL5 : ℝ)) (hpos _ g2) o2.le) (ii_Gu (N := (nstarL5 : ℝ)) (y := R) (hpos _ g3) (by linarith [o3, o4, o5]))
  have s3 := integral_add_adjacent_intervals (ii_Gu (N := (nstarL5 : ℝ)) (hpos _ g3) o3.le) (ii_Gu (N := (nstarL5 : ℝ)) (y := R) (hpos _ g4) (by linarith [o4, o5]))
  have s4 := integral_add_adjacent_intervals (ii_Gu (N := (nstarL5 : ℝ)) (hpos _ g4) o4.le) (ii_Gu (N := (nstarL5 : ℝ)) (y := R) (hpos _ g5) o5)
  -- cell bounds
  have c0 := cell_num (N := (nstarL5 : ℝ)) (a := Tpl) (b := q1T) (Lb := 28.74 + (11/10 - 1)) (l2 := 1.8) (p0 := 3.141592) (E := (2.7182818286 ^ 38 * (1 / (1 - (1 / 18 : ℝ) / 10)) ^ 10)) hN g0 o0
    (by simp only [hq1T]; exact log_qT_le (by norm_num)) hl2 hp (by norm_num)
    (by exact exp_cell0.trans_eq' (by unfold nstarL5 Tpl; norm_num))
  have c1 := cell_num (N := (nstarL5 : ℝ)) (a := q1T) (b := q2T) (Lb := 28.74 + (12/10 - 1)) (l2 := 1.8) (p0 := 3.141592) (E := (2.7182818286 ^ 31 * (1 / (1 - (491 / 1089 : ℝ) / 10)) ^ 10)) hN g1 o1
    (by simp only [hq2T]; exact log_qT_le (by norm_num)) hl2 hp (by norm_num)
    (by simp only [hq1T]; exact exp_cell1)
  have c2 := cell_num (N := (nstarL5 : ℝ)) (a := q2T) (b := q3T) (Lb := 28.74 + (13/10 - 1)) (l2 := 1.8) (p0 := 3.141592) (E := (2.7182818286 ^ 26 * (1 / (1 - (277 / 648 : ℝ) / 10)) ^ 10)) hN g2 o2
    (by simp only [hq3T]; exact log_qT_le (by norm_num)) hl2 hp (by norm_num)
    (by simp only [hq2T]; exact exp_cell2)
  have c3 := cell_num (N := (nstarL5 : ℝ)) (a := q3T) (b := q4T) (Lb := 28.74 + (14/10 - 1)) (l2 := 1.8) (p0 := 3.141592) (E := (2.7182818286 ^ 22 * (1 / (1 - (788 / 1521 : ℝ) / 10)) ^ 10)) hN g3 o3
    (by simp only [hq4T]; exact log_qT_le (by norm_num)) hl2 hp (by norm_num)
    (by simp only [hq3T]; exact exp_cell3)
  have c4 := cell_num (N := (nstarL5 : ℝ)) (a := q4T) (b := q5T) (Lb := 28.74 + (15/10 - 1)) (l2 := 1.8) (p0 := 3.141592) (E := (2.7182818286 ^ 19 * (1 / (1 - (367 / 882 : ℝ) / 10)) ^ 10)) hN g4 o4
    (by simp only [hq5T]; exact log_qT_le (by norm_num)) hl2 hp (by norm_num)
    (by simp only [hq4T]; exact exp_cell4)
  have ct := tail_num (N := (nstarL5 : ℝ)) (a := q5T) (R := R) (La := 28.74 + (15/10 - 1)) (l2 := 1.8) (p0 := 3.141592) (E := (2.7182818286 ^ 16 * (1 / (1 - (74 / 81 : ℝ) / 10)) ^ 10)) hN g5 o5
    (by simp only [hq5T]; exact log_qT_le (by norm_num)) hl2 hp (by norm_num)
    (by simp only [hq5T]; exact exp_cell5)
  rw [← s0, ← s1, ← s2, ← s3, ← s4]
  unfold BL5
  simp only [hq1T, hq2T, hq3T, hq4T, hq5T] at c0 c1 c2 c3 c4 ct ⊢
  norm_num at c0 c1 c2 c3 c4 ct ⊢
  linarith

lemma le_log_YL5 : 60.6 ≤ Real.log YL5 := by
  rw [Real.le_log_iff_exp_le (by unfold YL5; norm_num)]
  have := exp_le_split 60 10 (f := 0.6) (by norm_num) (by norm_num)
  refine (this.trans_eq' (by norm_num)).trans ?_
  unfold YL5; norm_num

lemma log_YL5_le : Real.log YL5 ≤ 100 := by
  rw [Real.log_le_iff_le_exp (by unfold YL5; norm_num)]
  refine le_trans ?_ (pow_le_exp (k := 100) |>.trans_eq (by norm_num))
  unfold YL5; norm_num

/-- The L5 criterion at T = 3·10¹², N = 685·10²⁴. -/
theorem crit_L5 : phi ((nstarL5 : ℝ) / (2 * Tpl ^ 2)) * (4 * Ef Tpl) + BL5 <
    (nstarL5 : ℝ) ^ 2 * (4 / π ^ 2 * (YL5 ^ 2 / (1 + YL5 ^ 2)) * S2two YL5) := by
  have hpi0 := Real.pi_gt_d6
  have hpi1 := Real.pi_lt_d6
  have hY : (10 : ℝ) ^ 26 ≤ YL5 := by unfold YL5; norm_num
  have hlT := log_Tpl_le_sharp
  have hl1 := log_two_pi_ge_sharp
  have hl2 := log_two_pi_le_sharp
  have hlY := le_log_YL5
  have hlY' := log_YL5_le
  have hX : 0 ≤ (nstarL5 : ℝ) / (2 * Tpl ^ 2) := by unfold nstarL5 Tpl; norm_num
  have hphi : phi ((nstarL5 : ℝ) / (2 * Tpl ^ 2)) ≤
      2.7182818286 ^ 38 * (1 / (1 - (1 / 18 : ℝ) / 10)) ^ 10 :=
    (phi_le_exp hX).trans (exp_cell0.trans_eq' (by unfold Tpl; norm_num))
  have hEf : Ef Tpl ≤ 2 / 5 * 28.74 + 11 := by unfold Ef; linarith
  have hEf0 : 0 ≤ Ef Tpl := by
    unfold Ef; have : 0 ≤ Real.log Tpl := Real.log_nonneg (by unfold Tpl; norm_num)
    linarith
  have hL : phi ((nstarL5 : ℝ) / (2 * Tpl ^ 2)) * (4 * Ef Tpl) ≤
      2.7182818286 ^ 38 * (1 / (1 - (1 / 18 : ℝ) / 10)) ^ 10 * (4 * (2 / 5 * 28.74 + 11)) := by
    have : 0 ≤ phi ((nstarL5 : ℝ) / (2 * Tpl ^ 2)) := phi_nonneg _
    gcongr
  have hYp : 0 < YL5 := by linarith [show (0 : ℝ) < 10 ^ 26 by norm_num]
  have hS2 : (60.6 - 1.84 + 1) / (3.141593 * YL5) - (8 / 5 * 100 + 222 / 5) / YL5 ^ 2 ≤ S2two YL5 := by
    unfold S2two
    have h1 : (60.6 - 1.84 + 1) / (3.141593 * YL5) ≤ (Real.log YL5 - Real.log (2 * π) + 1) / (π * YL5) := by
      gcongr
      linarith
    have h2 : (8 / 5 * Real.log YL5 + 222 / 5) / YL5 ^ 2 ≤ (8 / 5 * 100 + 222 / 5) / YL5 ^ 2 := by
      gcongr
    linarith
  have hfrac : (10 : ℝ) ^ 52 / (1 + 10 ^ 52) ≤ YL5 ^ 2 / (1 + YL5 ^ 2) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have : (10 : ℝ) ^ 52 ≤ YL5 ^ 2 := by
      calc (10 : ℝ) ^ 52 = ((10 : ℝ) ^ 26) ^ 2 := by norm_num
        _ ≤ YL5 ^ 2 := pow_le_pow_left₀ (by positivity) hY 2
    nlinarith
  have hpos2 : 0 ≤ (60.6 - 1.84 + 1) / (3.141593 * YL5) - (8 / 5 * 100 + 222 / 5) / YL5 ^ 2 := by
    rw [sub_nonneg, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have hR : (nstarL5 : ℝ) ^ 2 * (4 / 3.141593 ^ 2 * ((10 : ℝ) ^ 52 / (1 + 10 ^ 52)) *
      ((60.6 - 1.84 + 1) / (3.141593 * YL5) - (8 / 5 * 100 + 222 / 5) / YL5 ^ 2)) ≤
      (nstarL5 : ℝ) ^ 2 * (4 / π ^ 2 * (YL5 ^ 2 / (1 + YL5 ^ 2)) * S2two YL5) := by
    gcongr
  refine lt_of_le_of_lt (add_le_add hL le_rfl) (lt_of_lt_of_le ?_ hR)
  unfold BL5 nstarL5 Tpl YL5
  norm_num


open LeanClassics.Li LeanClassics.ZeroSum in
/-- **Partial Li at T = 3·10¹², rung L5 (sharp per-zero loss).** RH up to 3·10¹² and the explicit zero count
`hN` give λ_n > 0 for every 1 ≤ n ≤ 6.85·10²⁶ (about 2.65·T² log T). -/
theorem liCoeff_pos_of_RH_3e12_L5
    (hRH : ∀ ρ : StripZero, |ρ.1.im| ≤ 3 * 10 ^ 12 → ρ.1.re = 1 / 2)
    (hN : ∀ t, Real.exp 1 ≤ t → |zcount t - 2 * Mf t| ≤ 2 * Ef t)
    {n : ℕ} (hn1 : 1 ≤ n) (hn : n ≤ 685 * 10 ^ 24) : 0 < liCoeff n := by
  have hpi0 := Real.pi_gt_d6
  have hpi1 := Real.pi_lt_d6
  have hY : Real.exp 1 ≤ YL5 := by
    have := Real.exp_one_lt_d9
    unfold YL5; norm_num at this ⊢; linarith
  have hYn : (nstarL5 : ℝ) * YL5 / (YL5 ^ 2 - 1 / 4) ≤ Real.pi := by
    have hY2 : (10 : ℝ) ^ 52 ≤ YL5 ^ 2 := by
      have h : (10 : ℝ) ^ 26 ≤ YL5 := by unfold YL5; norm_num
      calc (10 : ℝ) ^ 52 = ((10 : ℝ) ^ 26) ^ 2 := by norm_num
        _ ≤ YL5 ^ 2 := pow_le_pow_left₀ (by positivity) h 2
    have hden : 0 < YL5 ^ 2 - 1 / 4 := by nlinarith
    have hn : (nstarL5 : ℝ) = 3.14159 * YL5 := by unfold nstarL5 YL5; push_cast; ring
    rw [div_le_iff₀ hden, hn]
    nlinarith
  have hT : 2 * Real.pi ≤ Tpl := by unfold Tpl; linarith
  have hTc : Tpl ≤ 15 / 10 * Tpl := by unfold Tpl; norm_num
  exact liCoeff_pos_of_RH_upTo_sharp (N := nstarL5) (by unfold nstarL5; norm_num) hY hYn hT hTc
    (by simpa [Tpl] using hRH) hN integral_le_BL5 crit_L5 hn1 (by unfold nstarL5; exact hn)

end LeanClassics.PartialLi
