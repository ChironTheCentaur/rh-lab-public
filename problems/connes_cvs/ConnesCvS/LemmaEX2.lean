import ConnesCvS.LemmaAX2

/-!
# Lean rung W-4: Lemma E for Connes's x = 2 matrix, every `n`

`WeilCvS.bPos k` is `b_k = bPole k + (A − B)/π` (`LemmaAX2.sum_S_eq`) with `c = c_k = 2πk/L`, `L = log 2`,
`A = Σ_{j≥0} h(2j + 1/2)`, `h(x) = c/(x² + c²)`, `B = Σ_j h(2j + 1/2) E_j`, `E_j = 2^{−(2j+1/2)}`.

**Lemma E.** With `α* = (L/(2π²)) (5√2/6 − 7/4)` and `ε_k = b_k − 1/4 − α*/k`,
`k³ |ε_k| ≤ 1/625` for every `k ≥ 1` (true supremum about `0.00128`, AUTOCORR_K2F.md section 3.1).

Proof (no integral representation of `b_k` needed; everything is on the series):

* **A, corrected midpoint rule with a cubic Peano kernel.** For every real `m` and `s = ±1`, with
  `K(t) = t(t − 1)(t − 2)/12`, `Φ(t) = K h''(m + st) − K' s h'(m + st) + K'' h(m + st)` has
  `Φ' = s K h'''(m + st) + h(m + st)/2`, so (`half_cell`)
  `h(m)/2 + s h'(m + s)/12 + s h'(m)/6 − (s/2)(arctan((m + s)/c) − arctan(m/c)) = ∫₀¹ s K h'''(m + st) dt`.
  `0 ≤ K ≤ 1/24` on `[0, 1]` and `|h'''(x)| ≤ 12/(x² + c²)²`, whose antiderivative is
  `Q(x) = x/(2c²(x² + c²)) + arctan(x/c)/(2c³)`. The two halves of the cell `[m − 1, m + 1]` give
  `|h(m) − (G(m + 1) − G(m − 1))| ≤ (Q(m + 1) − Q(m − 1))/2`, `G(x) = arctan(x/c)/2 − h'(x)/12`; cells at
  `m = 2j + 1/2` tile `[−1/2, ∞)`, so the sums telescope (`A_near`):
  `|A − π/4 − arctan(1/(2c))/2 − h'(−1/2)/12| ≤ ((1 + π)/4 + 1/(2c))/(2c³)`.
  With `z − z³/3 ≤ arctan z ≤ z` (`arctan_ge_cubic`): `A = π/4 + 1/(4c) + O(1/c³)`.
* **B.** `E_j/c − c E_j/(β_j² + c²) ∈ [0, E_j β_j²/c³]` and `Σ E_j = (4/3)2^{−1/2}`,
  `Σ E_j β_j² = (113/27) 2^{−1/2}` (mathlib's `Σ n² rⁿ`).
* **Pole.** `bPole k = (4 sinh²(L/4)/π) c/(c² + 1/4) = (4 sinh²(L/4)/π)/c + O(1/c³)`.
* The `1/c` coefficients add up to `α*/k` exactly (`1/(πc) = L/(2π² k)`), so `c³ ε_k ∈ [−3.6/π, 3.6/π]`
  and `k³ = c³ (L/(2π))³` gives `k³ |ε_k| ≤ 3.6 L³/(8π⁴) ≤ 1/625`.

| Lean name | statement |
|---|---|
| **`alphaStar`** | `α* = (log 2/(2π²)) (5√2/6 − 7/4)` (`≈ −0.0200680`), the exact `1/k` coefficient of `b_k − 1/4` |
| `alphaStar_mem` | `−0.02007 ≤ α* ≤ −0.02006` |
| **`etaE`** | `η = 1/625` |
| **`eps_cube_bound`** | every `k ≥ 1`: `k³ |b_k − 1/4 − α*/k| ≤ η` (closed-form `bPos`) |
| **`LemmaE`** | named Prop: `∀ n ≥ 1, n³ |b n − 1/4 − α/n| ≤ η` |
| **`lemmaE_x2`** | `LemmaE etaE alphaStar bW`: Lemma E for Connes's x = 2 matrix, no hypothesis |

No `sorry`, no new axiom.
-/

open Real Finset MeasureTheory Filter Topology intervalIntegral

noncomputable section

namespace ConnesCvS.LemmaEX2

open WeilCvS EntryClosed EveryNX2 SineForm LemmaAX2

/-! ## `h(x) = c/(x² + c²)`, its derivatives, and `Q` -/

/-- `h(x) = c/(x² + c²)`. -/
def h0 (c x : ℝ) : ℝ := c / (x ^ 2 + c ^ 2)
/-- `h'`. -/
def h1 (c x : ℝ) : ℝ := -2 * c * x / (x ^ 2 + c ^ 2) ^ 2
/-- `h''`. -/
def h2 (c x : ℝ) : ℝ := c * (6 * x ^ 2 - 2 * c ^ 2) / (x ^ 2 + c ^ 2) ^ 3
/-- `h'''`. -/
def h3 (c x : ℝ) : ℝ := 24 * c * x * (c ^ 2 - x ^ 2) / (x ^ 2 + c ^ 2) ^ 4
/-- `1/(x² + c²)²`. -/
def qd (c x : ℝ) : ℝ := 1 / (x ^ 2 + c ^ 2) ^ 2
/-- `Q(x) = x/(2c²(x² + c²)) + arctan(x/c)/(2c³)`, an antiderivative of `qd`. -/
def Qf (c x : ℝ) : ℝ := x / (2 * c ^ 2 * (x ^ 2 + c ^ 2)) + Real.arctan (x / c) / (2 * c ^ 3)
/-- `G(x) = arctan(x/c)/2 − h'(x)/12`. -/
def Gf (c x : ℝ) : ℝ := Real.arctan (x / c) / 2 - h1 c x / 12

lemma dpos {c : ℝ} (hc : 0 < c) (x : ℝ) : 0 < x ^ 2 + c ^ 2 := by positivity

lemma hasDerivAt_den (c x : ℝ) : HasDerivAt (fun x : ℝ => x ^ 2 + c ^ 2) (2 * x) x := by
  simpa using (hasDerivAt_pow 2 x).add_const (c ^ 2)

lemma hasDerivAt_h0 {c : ℝ} (hc : 0 < c) (x : ℝ) : HasDerivAt (h0 c) (h1 c x) x := by
  have hD := dpos hc x
  refine ((hasDerivAt_const x c).div (hasDerivAt_den c x) hD.ne').congr_deriv ?_
  unfold h1; field_simp; ring

lemma hasDerivAt_h1 {c : ℝ} (hc : 0 < c) (x : ℝ) : HasDerivAt (h1 c) (h2 c x) x := by
  have hD := dpos hc x
  have hn : HasDerivAt (fun x : ℝ => -2 * c * x) (-2 * c) x := by
    simpa using (hasDerivAt_id x).const_mul (-2 * c)
  refine (hn.div ((hasDerivAt_den c x).pow 2) (pow_pos hD 2).ne').congr_deriv ?_
  simp only [Pi.pow_apply]; unfold h2; field_simp; ring

lemma hasDerivAt_h2 {c : ℝ} (hc : 0 < c) (x : ℝ) : HasDerivAt (h2 c) (h3 c x) x := by
  have hD := dpos hc x
  have hn : HasDerivAt (fun x : ℝ => c * (6 * x ^ 2 - 2 * c ^ 2)) (c * (12 * x)) x := by
    have := ((hasDerivAt_pow 2 x).const_mul 6).sub_const (2 * c ^ 2)
    refine (this.const_mul c).congr_deriv ?_
    push_cast; ring
  refine (hn.div ((hasDerivAt_den c x).pow 3) (pow_pos hD 3).ne').congr_deriv ?_
  simp only [Pi.pow_apply]; unfold h3; field_simp; ring

lemma hasDerivAt_atan {c : ℝ} (hc : 0 < c) (x : ℝ) :
    HasDerivAt (fun x => Real.arctan (x / c)) (h0 c x) x := by
  refine ((Real.hasDerivAt_arctan (x / c)).comp x ((hasDerivAt_id x).div_const c)).congr_deriv ?_
  unfold h0; field_simp; ring

lemma hasDerivAt_Qf {c : ℝ} (hc : 0 < c) (x : ℝ) : HasDerivAt (Qf c) (qd c x) x := by
  have hD := dpos hc x
  have h1' : HasDerivAt (fun x : ℝ => 2 * c ^ 2 * (x ^ 2 + c ^ 2)) (2 * c ^ 2 * (2 * x)) x :=
    (hasDerivAt_den c x).const_mul _
  have ha := (hasDerivAt_id x).div h1' (by positivity)
  have hb := (hasDerivAt_atan hc x).div_const (2 * c ^ 3)
  refine (ha.add hb).congr_deriv ?_
  unfold qd h0; simp only [id]; field_simp; ring

lemma continuous_h0 {c : ℝ} (hc : 0 < c) : Continuous (h0 c) :=
  continuous_const.div (by fun_prop) fun x => (dpos hc x).ne'

lemma continuous_h3 {c : ℝ} (hc : 0 < c) : Continuous (h3 c) :=
  (by fun_prop : Continuous fun x : ℝ => 24 * c * x * (c ^ 2 - x ^ 2)).div (by fun_prop)
    fun x => (pow_pos (dpos hc x) 4).ne'

lemma continuous_qd {c : ℝ} (hc : 0 < c) : Continuous (qd c) :=
  continuous_const.div (by fun_prop) fun x => (pow_pos (dpos hc x) 2).ne'

/-- `|h'''(x)| ≤ 12/(x² + c²)²`. -/
lemma abs_h3_le {c : ℝ} (hc : 0 < c) (x : ℝ) : |h3 c x| ≤ 12 * qd c x := by
  have hD := dpos hc x
  have h2cx : 2 * c * |x| ≤ x ^ 2 + c ^ 2 := by
    nlinarith [sq_nonneg (|x| - c), sq_abs x, abs_nonneg x]
  have hcx : |c ^ 2 - x ^ 2| ≤ x ^ 2 + c ^ 2 := by
    rw [abs_le]; constructor <;> nlinarith [sq_nonneg x, sq_nonneg c]
  have hnum : |24 * c * x * (c ^ 2 - x ^ 2)| ≤ 12 * (x ^ 2 + c ^ 2) ^ 2 := by
    rw [abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 24 * c)]
    have e : 24 * c * |x| = 12 * (2 * c * |x|) := by ring
    rw [e]
    have h := mul_le_mul h2cx hcx (abs_nonneg _) hD.le
    calc 12 * (2 * c * |x|) * |c ^ 2 - x ^ 2| = 12 * (2 * c * |x| * |c ^ 2 - x ^ 2|) := by ring
      _ ≤ 12 * ((x ^ 2 + c ^ 2) * (x ^ 2 + c ^ 2)) := by gcongr
      _ = 12 * (x ^ 2 + c ^ 2) ^ 2 := by ring
  unfold h3 qd
  rw [abs_div, abs_of_pos (pow_pos hD 4), div_le_iff₀ (pow_pos hD 4)]
  have e : 12 * (1 / (x ^ 2 + c ^ 2) ^ 2) * (x ^ 2 + c ^ 2) ^ 4 = 12 * (x ^ 2 + c ^ 2) ^ 2 := by
    field_simp
  rw [e]; exact hnum

/-! ## The half-cell identity and bound -/

/-- The Peano kernel `K(t) = t(t − 1)(t − 2)/12` and its derivatives. -/
def Kk (t : ℝ) : ℝ := t * (t - 1) * (t - 2) / 12
def Kd (t : ℝ) : ℝ := (3 * t ^ 2 - 6 * t + 2) / 12
def Kdd (t : ℝ) : ℝ := (t - 1) / 2

lemma Kk_nonneg {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) : 0 ≤ Kk t := by
  unfold Kk
  have : 0 ≤ t * (1 - t) := mul_nonneg h0 (by linarith)
  nlinarith

lemma Kk_le {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) : Kk t ≤ 1 / 24 := by
  unfold Kk
  have h4 : t * (1 - t) ≤ 1 / 4 := by nlinarith [sq_nonneg (t - 1 / 2)]
  have : 0 ≤ t * (1 - t) := mul_nonneg h0 (by linarith)
  nlinarith

lemma comp_lin {f : ℝ → ℝ} {f' m s t : ℝ} (hf : HasDerivAt f f' (m + s * t)) :
    HasDerivAt (fun t => f (m + s * t)) (f' * s) t := by
  have hl : HasDerivAt (fun t : ℝ => m + s * t) s t := by
    simpa using ((hasDerivAt_id t).const_mul s).const_add m
  exact hf.comp t hl

/-- **Half cell.** For `s² = 1`: the kernel integral equals the corrected-midpoint defect on `[m, m + s]`. -/
theorem half_cell {c : ℝ} (hc : 0 < c) (m s : ℝ) (hs : s * s = 1) :
    ∫ t in (0 : ℝ)..1, s * Kk t * h3 c (m + s * t) =
      (s * h1 c (m + s) / 12 + s * h1 c m / 6 + h0 c m / 2)
        - s / 2 * (Real.arctan ((m + s) / c) - Real.arctan (m / c)) := by
  -- Φ' = s K h''' + h/2
  set Φ : ℝ → ℝ := fun t => Kk t * h2 c (m + s * t) - Kd t * s * h1 c (m + s * t) + Kdd t * h0 c (m + s * t)
  have hΦ : ∀ t, HasDerivAt Φ (s * Kk t * h3 c (m + s * t) + h0 c (m + s * t) / 2) t := by
    intro t
    have hK : HasDerivAt Kk (Kd t) t := by
      refine ((((hasDerivAt_id t).mul ((hasDerivAt_id t).sub_const 1)).mul
        ((hasDerivAt_id t).sub_const 2)).div_const 12).congr_deriv ?_
      unfold Kd; simp only [id, Pi.mul_apply]; ring
    have hKd : HasDerivAt Kd (Kdd t) t := by
      refine ((((hasDerivAt_pow 2 t).const_mul 3).sub ((hasDerivAt_id t).const_mul 6)).add_const 2).div_const 12
        |>.congr_deriv ?_
      unfold Kdd; norm_num; ring
    have hKdd : HasDerivAt Kdd (1 / 2) t := by
      refine (((hasDerivAt_id t).sub_const 1).div_const 2).congr_deriv ?_
      simp
    have e2 := comp_lin (m := m) (s := s) (t := t) (hasDerivAt_h2 hc (m + s * t))
    have e1 := comp_lin (m := m) (s := s) (t := t) (hasDerivAt_h1 hc (m + s * t))
    have e0 := comp_lin (m := m) (s := s) (t := t) (hasDerivAt_h0 hc (m + s * t))
    have e : h2 c (m + s * t) * s * s = h2 c (m + s * t) := by rw [mul_assoc, hs, mul_one]
    exact (((hK.mul e2).sub ((hKd.mul_const s).mul e1)).add (hKdd.mul e0)).congr_deriv
      (by linear_combination (-(Kd t)) * e)
  have hcont : Continuous fun t => s * Kk t * h3 c (m + s * t) + h0 c (m + s * t) / 2 := by
    have a := (continuous_h3 hc).comp (by fun_prop : Continuous fun t : ℝ => m + s * t)
    have b := (continuous_h0 hc).comp (by fun_prop : Continuous fun t : ℝ => m + s * t)
    unfold Kk
    exact ((continuous_const.mul (by fun_prop)).mul a).add (b.div_const 2)
  have hI := integral_eq_sub_of_hasDerivAt (fun t _ => hΦ t) (hcont.intervalIntegrable 0 1)
  -- ∫ h(m + s t) = s Δ arctan
  have hA : ∀ t, HasDerivAt (fun t => Real.arctan ((m + s * t) / c)) (h0 c (m + s * t) * s) t :=
    fun t => comp_lin (f := fun x => Real.arctan (x / c)) (hasDerivAt_atan hc (m + s * t))
  have hcont0 : Continuous fun t => h0 c (m + s * t) * s :=
    ((continuous_h0 hc).comp (by fun_prop : Continuous fun t : ℝ => m + s * t)).mul continuous_const
  have hI0 := integral_eq_sub_of_hasDerivAt (fun t _ => hA t) (hcont0.intervalIntegrable 0 1)
  have hsplit : ∫ t in (0 : ℝ)..1, (s * Kk t * h3 c (m + s * t) + h0 c (m + s * t) / 2) =
      (∫ t in (0 : ℝ)..1, s * Kk t * h3 c (m + s * t)) + (∫ t in (0 : ℝ)..1, h0 c (m + s * t) * s) * (s / 2) := by
    rw [intervalIntegral.integral_add, ← intervalIntegral.integral_mul_const]
    · congr 1; apply integral_congr; intro t _; simp only
      rw [show h0 c (m + s * t) * s * (s / 2) = h0 c (m + s * t) * (s * s) / 2 by ring, hs, mul_one]
    · exact ((continuous_const.mul (by unfold Kk; fun_prop)).mul
        ((continuous_h3 hc).comp (by fun_prop))).intervalIntegrable 0 1
    · exact (((continuous_h0 hc).comp (by fun_prop : Continuous fun t : ℝ => m + s * t)).div_const 2).intervalIntegrable 0 1
  rw [hsplit, hI0] at hI
  simp only [Φ, mul_one, mul_zero, add_zero] at hI
  have k1 : Kk 1 = 0 := by unfold Kk; ring
  have k0 : Kk 0 = 0 := by unfold Kk; ring
  have d1 : Kd 1 = -1 / 12 := by unfold Kd; ring
  have d0 : Kd 0 = 1 / 6 := by unfold Kd; ring
  have dd1 : Kdd 1 = 0 := by unfold Kdd; ring
  have dd0 : Kdd 0 = -1 / 2 := by unfold Kdd; ring
  rw [k1, k0, d1, d0, dd1, dd0] at hI
  linear_combination hI

/-- **Half-cell bound.** -/
theorem half_cell_bound {c : ℝ} (hc : 0 < c) (m s : ℝ) (hs : s * s = 1) :
    |(s * h1 c (m + s) / 12 + s * h1 c m / 6 + h0 c m / 2)
        - s / 2 * (Real.arctan ((m + s) / c) - Real.arctan (m / c))|
      ≤ s * (Qf c (m + s) - Qf c m) / 2 := by
  rw [← half_cell hc m s hs]
  have habs : |s| = 1 := by
    have : |s| * |s| = 1 := by rw [← abs_mul, hs, abs_one]
    nlinarith [abs_nonneg s]
  have hb : ∀ t ∈ Set.Ioc (0 : ℝ) 1, ‖s * Kk t * h3 c (m + s * t)‖ ≤ qd c (m + s * t) * s * s / 2 := by
    intro t ht
    rw [Real.norm_eq_abs, abs_mul, abs_mul, habs, one_mul, abs_of_nonneg (Kk_nonneg ht.1.le ht.2), mul_assoc, hs,
      mul_one]
    have h3b := abs_h3_le hc (m + s * t)
    have hk := Kk_le ht.1.le ht.2
    have hq : 0 ≤ qd c (m + s * t) := by unfold qd; have := dpos hc (m + s * t); positivity
    calc Kk t * |h3 c (m + s * t)| ≤ (1 / 24) * (12 * qd c (m + s * t)) :=
          mul_le_mul hk h3b (abs_nonneg _) (by norm_num)
      _ = qd c (m + s * t) / 2 := by ring
  have hQ : ∀ t, HasDerivAt (fun t => Qf c (m + s * t)) (qd c (m + s * t) * s) t :=
    fun t => comp_lin (hasDerivAt_Qf hc (m + s * t))
  have hcq : Continuous fun t => qd c (m + s * t) * s :=
    ((continuous_qd hc).comp (by fun_prop : Continuous fun t : ℝ => m + s * t)).mul continuous_const
  have hIQ := integral_eq_sub_of_hasDerivAt (fun t _ => hQ t) (hcq.intervalIntegrable 0 1)
  have hle := intervalIntegral.norm_integral_le_of_norm_le (μ := volume) zero_le_one (Filter.Eventually.of_forall hb)
    (((hcq.mul continuous_const).div_const 2).intervalIntegrable 0 1)
  rw [Real.norm_eq_abs] at hle
  refine hle.trans (le_of_eq ?_)
  rw [intervalIntegral.integral_div, intervalIntegral.integral_mul_const, hIQ]
  simp only [mul_one, mul_zero, add_zero]
  ring

/-- **Cell `[m − 1, m + 1]`**: `|h(m) − (G(m + 1) − G(m − 1))| ≤ (Q(m + 1) − Q(m − 1))/2`. -/
theorem cell_bound {c : ℝ} (hc : 0 < c) (m : ℝ) :
    |h0 c m - (Gf c (m + 1) - Gf c (m - 1))| ≤ (Qf c (m + 1) - Qf c (m - 1)) / 2 := by
  have hp := half_cell_bound hc m 1 (by norm_num)
  have hn := half_cell_bound hc m (-1) (by norm_num)
  rw [← sub_eq_add_neg] at hn
  have e : h0 c m - (Gf c (m + 1) - Gf c (m - 1)) =
      ((1 * h1 c (m + 1) / 12 + 1 * h1 c m / 6 + h0 c m / 2) - 1 / 2 * (Real.arctan ((m + 1) / c) - Real.arctan (m / c)))
      + ((-1 * h1 c (m - 1) / 12 + -1 * h1 c m / 6 + h0 c m / 2)
          - -1 / 2 * (Real.arctan ((m - 1) / c) - Real.arctan (m / c))) := by
    unfold Gf; ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  linarith

/-! ## Summing the cells: `A = Σ_j h(2j + 1/2)` -/

lemma sum_cells {c : ℝ} (hc : 0 < c) (J : ℕ) :
    |(∑ j ∈ range J, h0 c (2 * j + 1 / 2)) - (Gf c (2 * J - 1 / 2) - Gf c (-1 / 2))|
      ≤ (Qf c (2 * J - 1 / 2) - Qf c (-1 / 2)) / 2 := by
  have tG : ∑ j ∈ range J, (Gf c (2 * j + 1 / 2 + 1) - Gf c (2 * j + 1 / 2 - 1)) = Gf c (2 * J - 1 / 2) - Gf c (-1 / 2) := by
    have := Finset.sum_range_sub (fun j : ℕ => Gf c (2 * j - 1 / 2)) J
    simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, mul_zero, zero_sub] at this
    rw [show (-(1 / 2) : ℝ) = -1 / 2 by ring] at this
    rw [← this]; apply Finset.sum_congr rfl; intro j _; ring_nf
  have tQ : ∑ j ∈ range J, (Qf c (2 * j + 1 / 2 + 1) - Qf c (2 * j + 1 / 2 - 1)) / 2 =
      (Qf c (2 * J - 1 / 2) - Qf c (-1 / 2)) / 2 := by
    have := Finset.sum_range_sub (fun j : ℕ => Qf c (2 * j - 1 / 2)) J
    simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, mul_zero, zero_sub] at this
    rw [show (-(1 / 2) : ℝ) = -1 / 2 by ring] at this
    rw [← Finset.sum_div, ← this]; congr 1; apply Finset.sum_congr rfl; intro j _; ring_nf
  rw [← tG, ← tQ, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => cell_bound hc _)

lemma Qf_le {c : ℝ} (hc : 0 < c) (x : ℝ) : Qf c x ≤ (1 + π) / (4 * c ^ 3) := by
  unfold Qf
  have hD := dpos hc x
  have h1 : x / (2 * c ^ 2 * (x ^ 2 + c ^ 2)) ≤ 1 / (4 * c ^ 3) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [sq_nonneg (x - c), pow_pos hc 2, mul_pos hc (pow_pos hc 2)]
  have h2 : Real.arctan (x / c) / (2 * c ^ 3) ≤ π / (4 * c ^ 3) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have := Real.arctan_lt_pi_div_two (x / c)
    nlinarith [pow_pos hc 3]
  have e : (1 + π) / (4 * c ^ 3) = 1 / (4 * c ^ 3) + π / (4 * c ^ 3) := by ring
  linarith

lemma neg_Qf_half {c : ℝ} (hc : 0 < c) : -Qf c (-1 / 2) ≤ 1 / (2 * c ^ 4) := by
  unfold Qf
  have ha : Real.arctan (1 / (2 * c)) ≤ 1 / (2 * c) := Real.arctan_le_self (by positivity)
  have e : (-1 / 2 : ℝ) / c = -(1 / (2 * c)) := by field_simp
  rw [e, Real.arctan_neg]
  have h1 : (1 / 2 : ℝ) / (2 * c ^ 2 * ((-1 / 2) ^ 2 + c ^ 2)) ≤ 1 / (4 * c ^ 4) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith [pow_pos hc 2]
  have h2 : Real.arctan (1 / (2 * c)) / (2 * c ^ 3) ≤ 1 / (4 * c ^ 4) := by
    calc Real.arctan (1 / (2 * c)) / (2 * c ^ 3) ≤ (1 / (2 * c)) / (2 * c ^ 3) :=
          div_le_div_of_nonneg_right ha (by positivity)
      _ = 1 / (4 * c ^ 4) := by field_simp; ring
  have e2 : -((-1 / 2 : ℝ) / (2 * c ^ 2 * ((-1 / 2) ^ 2 + c ^ 2)) + -Real.arctan (1 / (2 * c)) / (2 * c ^ 3)) =
      (1 / 2) / (2 * c ^ 2 * ((-1 / 2) ^ 2 + c ^ 2)) + Real.arctan (1 / (2 * c)) / (2 * c ^ 3) := by ring
  rw [e2]
  have e3 : (1 : ℝ) / (2 * c ^ 4) = 1 / (4 * c ^ 4) + 1 / (4 * c ^ 4) := by ring
  linarith

lemma abs_h1_le {c : ℝ} (hc : 0 < c) (x : ℝ) : |h1 c x| ≤ 1 / (x ^ 2 + c ^ 2) := by
  have hD := dpos hc x
  unfold h1
  rw [abs_div, abs_of_pos (pow_pos hD 2), div_le_div_iff₀ (pow_pos hD 2) hD]
  have : |(-2) * c * x| = 2 * c * |x| := by
    rw [abs_mul, abs_mul]; simp [abs_of_pos hc]
  rw [this]
  nlinarith [sq_nonneg (|x| - c), sq_abs x, abs_nonneg x]

lemma tendsto_Gf {c : ℝ} (hc : 0 < c) :
    Tendsto (fun J : ℕ => Gf c (2 * J - 1 / 2)) atTop (𝓝 (π / 4)) := by
  have harg : Tendsto (fun J : ℕ => (2 * (J : ℝ) - 1 / 2)) atTop atTop :=
    tendsto_atTop_add_const_right _ _ (tendsto_natCast_atTop_atTop.const_mul_atTop two_pos)
  have hat : Tendsto (fun J : ℕ => Real.arctan ((2 * (J : ℝ) - 1 / 2) / c)) atTop (𝓝 (π / 2)) :=
    (tendsto_nhds_of_tendsto_nhdsWithin Real.tendsto_arctan_atTop).comp (harg.atTop_div_const hc)
  have hden : Tendsto (fun J : ℕ => (2 * (J : ℝ) - 1 / 2) ^ 2 + c ^ 2) atTop atTop :=
    tendsto_atTop_add_const_right _ _ ((tendsto_pow_atTop two_ne_zero).comp harg)
  have hinv : Tendsto (fun J : ℕ => 1 / ((2 * (J : ℝ) - 1 / 2) ^ 2 + c ^ 2)) atTop (𝓝 0) := by
    have := tendsto_inv_atTop_zero.comp hden
    simpa only [Function.comp_def, one_div] using this
  have hh1 : Tendsto (fun J : ℕ => h1 c (2 * J - 1 / 2)) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun J => ?_) hinv
    rw [Real.norm_eq_abs]; exact abs_h1_le hc _
  have := (hat.div_const 2).sub (hh1.div_const 12)
  simp only [zero_div, sub_zero] at this
  rw [show π / 4 = π / 2 / 2 by ring]
  exact this

/-- **`A` to `O(1/c³)`.** -/
theorem A_near {c : ℝ} (hc : 0 < c) {k : ℕ} (hk : cc (Real.log 2) k = c) :
    |(∑' j : ℕ, fc c j) - π / 4 + Gf c (-1 / 2)| ≤ ((1 + π) / (4 * c ^ 3) + 1 / (2 * c ^ 4)) / 2 := by
  have hs : Summable fun j : ℕ => fc c j := summable_fc hc k hk
  have hT : Tendsto (fun J : ℕ => ∑ j ∈ range J, fc c j) atTop (𝓝 (∑' j : ℕ, fc c j)) :=
    hs.hasSum.tendsto_sum_nat
  have hlim := ((hT.sub (tendsto_Gf hc)).add_const (Gf c (-1 / 2))).abs
  refine le_of_tendsto' hlim fun J => ?_
  have h := sum_cells hc J
  have hfc : ∑ j ∈ range J, fc c j = ∑ j ∈ range J, h0 c (2 * j + 1 / 2) := by
    apply Finset.sum_congr rfl; intro j _; rfl
  rw [hfc]
  have e : (∑ j ∈ range J, h0 c (2 * j + 1 / 2)) - Gf c (2 * J - 1 / 2) + Gf c (-1 / 2) =
      (∑ j ∈ range J, h0 c (2 * j + 1 / 2)) - (Gf c (2 * J - 1 / 2) - Gf c (-1 / 2)) := by ring
  rw [e]
  refine h.trans ?_
  have := Qf_le hc (2 * J - 1 / 2)
  have := neg_Qf_half hc
  linarith

/-! ## `arctan z ≥ z − z³/3` -/

lemma arctan_ge_cubic {z : ℝ} (hz : 0 ≤ z) : z - z ^ 3 / 3 ≤ Real.arctan z := by
  have hmono : ∫ t in (0 : ℝ)..z, (1 - t ^ 2) ≤ ∫ t in (0 : ℝ)..z, 1 / (1 + t ^ 2) := by
    apply integral_mono_on hz
    · exact (by fun_prop : Continuous fun t : ℝ => 1 - t ^ 2).intervalIntegrable _ _
    · exact (continuous_const.div (by fun_prop) fun t => by positivity).intervalIntegrable _ _
    · intro t _
      rw [le_div_iff₀ (by positivity)]
      nlinarith [sq_nonneg t, sq_nonneg (t ^ 2)]
  rw [integral_one_div_one_add_sq, Real.arctan_zero, intervalIntegral.integral_sub, integral_pow] at hmono
  · simp at hmono; linarith
  · exact intervalIntegrable_const
  · exact (continuous_pow 2).intervalIntegrable _ _

/-! ## `A`, `B`, pole in powers of `1/c` -/

/-- `A − π/4 − 1/(4c) ∈ [−(1/48 + R)/c³, (1/12 + R)/c³]`, `R = ((1 + π)/4 + 1/(2c))/2`. -/
theorem A_expand {c : ℝ} (hc : 0 < c) {k : ℕ} (hk : cc (Real.log 2) k = c) :
    -(1 / 48 + ((1 + π) / 4 + 1 / (2 * c)) / 2) / c ^ 3 ≤ (∑' j : ℕ, fc c j) - π / 4 - 1 / (4 * c) ∧
      (∑' j : ℕ, fc c j) - π / 4 - 1 / (4 * c) ≤ (1 / 12 + ((1 + π) / 4 + 1 / (2 * c)) / 2) / c ^ 3 := by
  have hA := abs_le.mp (A_near hc hk)
  have hG : Gf c (-1 / 2) = -(Real.arctan (1 / (2 * c)) / 2) - c / (1 / 4 + c ^ 2) ^ 2 / 12 := by
    unfold Gf h1
    rw [show (-1 / 2 : ℝ) / c = -(1 / (2 * c)) by field_simp, Real.arctan_neg,
      show ((-1 / 2 : ℝ)) ^ 2 + c ^ 2 = 1 / 4 + c ^ 2 by norm_num]
    ring
  rw [hG] at hA
  set z := 1 / (2 * c) with hz
  have hz0 : 0 ≤ z := by positivity
  have hat1 := Real.arctan_le_self hz0
  have hat2 := arctan_ge_cubic hz0
  have hc3 : 0 < c ^ 3 := by positivity
  have hp : 0 ≤ c / (1 / 4 + c ^ 2) ^ 2 / 12 := by positivity
  have hp2 : c / (1 / 4 + c ^ 2) ^ 2 / 12 ≤ 1 / 12 / c ^ 3 := by
    rw [div_div, div_le_div_iff₀ (by positivity) hc3]
    nlinarith [pow_pos hc 2, pow_pos hc 4, mul_pos hc hc3]
  have hz3 : z ^ 3 / 3 / 2 = 1 / 48 / c ^ 3 := by rw [hz]; field_simp; ring
  have e1 : (1 : ℝ) / (4 * c) = z / 2 := by rw [hz]; field_simp; ring
  have eR : ((1 + π) / (4 * c ^ 3) + 1 / (2 * c ^ 4)) / 2 = ((1 + π) / 4 + 1 / (2 * c)) / 2 / c ^ 3 := by
    field_simp
  rw [eR] at hA
  rw [e1]
  constructor
  · rw [neg_div, add_div]; linarith
  · rw [add_div]; linarith

/-- `exp(−L/2) ≤ 0.7072` (it is `2^{−1/2}`). -/
lemma exp_neg_half_le' : Real.exp (-(Real.log 2 / 2)) ≤ 7072 / 10000 := by
  set w := Real.exp (-(Real.log 2 / 2))
  have hw : w ^ 2 = 1 / 2 := by
    rw [← Real.exp_nat_mul, show ((2 : ℕ) : ℝ) * -(Real.log 2 / 2) = -Real.log 2 by push_cast; ring,
      Real.exp_neg, Real.exp_log (by norm_num)]; norm_num
  have hwp : 0 < w := Real.exp_pos _
  nlinarith

lemma exp_half_sq : Real.exp (-(Real.log 2 / 2)) ^ 2 = 1 / 2 := by
  rw [← Real.exp_nat_mul, show ((2 : ℕ) : ℝ) * -(Real.log 2 / 2) = -Real.log 2 by push_cast; ring,
    Real.exp_neg, Real.exp_log (by norm_num)]; norm_num

/-- `β_j² = (2j + 1/2)²`. -/
def Bsq (j : ℕ) : ℝ := (2 * (j : ℝ) + 1 / 2) ^ 2 * Ej j

lemma hasSum_Ej : HasSum Ej (Real.exp (-(Real.log 2 / 2)) * (4 / 3)) := by
  have hg := hasSum_geometric_of_lt_one (r := (1 / 4 : ℝ)) (by norm_num) (by norm_num)
  have := hg.mul_left (Real.exp (-(Real.log 2 / 2)))
  have e : (1 - (1 / 4 : ℝ))⁻¹ = 4 / 3 := by norm_num
  rw [e] at this
  convert this using 1
  funext j; exact Ej_eq j

lemma hasSum_Bsq : HasSum Bsq (Real.exp (-(Real.log 2 / 2)) * (113 / 27)) := by
  have hr : ‖(1 / 4 : ℝ)‖ < 1 := by rw [Real.norm_eq_abs]; norm_num
  have h2 := hasSum_sq_mul_geometric_of_norm_lt_one hr
  have h1 := hasSum_coe_mul_geometric_of_norm_lt_one hr
  have h0 := hasSum_geometric_of_lt_one (r := (1 / 4 : ℝ)) (by norm_num) (by norm_num)
  have := ((h2.mul_left 4).add (h1.mul_left 2)).add (h0.mul_left (1 / 4))
  have := this.mul_left (Real.exp (-(Real.log 2 / 2)))
  convert this using 1
  · funext j; unfold Bsq; rw [Ej_eq]; ring
  · norm_num

/-- `ΣE/c − B ∈ [0, (Σ E_j β_j²)/c³]`. -/
theorem B_expand {c : ℝ} (hc : 0 < c) :
    0 ≤ (∑' j, Ej j) / c - ∑' j : ℕ, fc c j * Ej j ∧
      (∑' j, Ej j) / c - ∑' j : ℕ, fc c j * Ej j ≤ (∑' j, Bsq j) / c ^ 3 := by
  have hsE := hasSum_Ej.summable
  have hsB := hasSum_Bsq.summable
  have hsF := summable_fcE hc
  have e : (∑' j, Ej j) / c - ∑' j : ℕ, fc c j * Ej j = ∑' j, (Ej j / c - fc c j * Ej j) := by
    rw [Summable.tsum_sub (hsE.div_const c) hsF, tsum_div_const]
  rw [e, ← tsum_div_const]
  have term : ∀ j : ℕ, 0 ≤ Ej j / c - fc c j * Ej j ∧ Ej j / c - fc c j * Ej j ≤ Bsq j / c ^ 3 := by
    intro j
    have hE := Ej_nonneg j
    set β := 2 * (j : ℝ) + 1 / 2
    have hβ : 0 ≤ β ^ 2 := sq_nonneg _
    have e2 : Ej j / c - fc c j * Ej j = β ^ 2 * Ej j / (c * (β ^ 2 + c ^ 2)) := by
      unfold fc; field_simp; ring
    rw [e2]
    constructor
    · positivity
    · show β ^ 2 * Ej j / (c * (β ^ 2 + c ^ 2)) ≤ β ^ 2 * Ej j / c ^ 3
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have : 0 ≤ β ^ 2 * Ej j := mul_nonneg hβ hE
      nlinarith [mul_nonneg (mul_nonneg this hβ) hc.le, pow_pos hc 3]
  constructor
  · exact tsum_nonneg fun j => (term j).1
  · exact Summable.tsum_le_tsum (fun j => (term j).2) ((hsE.div_const c).sub hsF) (hsB.div_const _)

/-- Pole: `bPole k − (4 sinh²(L/4)/π)/c ∈ [−(sinh²(L/4)/π)/c³, 0]`. -/
theorem pole_expand {k : ℕ} (hk : 1 ≤ k) :
    -(Real.sinh (Real.log 2 / 4) ^ 2 / π) / cc (Real.log 2) k ^ 3 ≤
        bPole k - 4 * Real.sinh (Real.log 2 / 4) ^ 2 / π / cc (Real.log 2) k ∧
      bPole k - 4 * Real.sinh (Real.log 2 / 4) ^ 2 / π / cc (Real.log 2) k ≤ 0 := by
  set c := cc (Real.log 2) k with hcdef
  have hc : 0 < c := cc_pos hk
  have hπ := Real.pi_pos
  have hL := log2_pos
  have hkc : (k : ℝ) = c * Real.log 2 / (2 * π) := by
    rw [hcdef, cc_eq]; field_simp
  set s2 := Real.sinh (Real.log 2 / 4) ^ 2
  have hs2 : 0 ≤ s2 := sq_nonneg _
  have hP : bPole k = 4 * s2 / π * (c / (c ^ 2 + 1 / 4)) := by
    unfold bPole; rw [← hcdef, hkc]; field_simp; simp only [s2]; ring
  rw [hP]
  have e : 4 * s2 / π * (c / (c ^ 2 + 1 / 4)) - 4 * s2 / π / c = -(s2 / π) / (c * (c ^ 2 + 1 / 4)) := by
    field_simp; ring
  rw [e]
  constructor
  · rw [neg_div, neg_div, neg_le_neg_iff]
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    nlinarith [pow_pos hc 3]
  · rw [neg_div]; exact neg_nonpos.mpr (by positivity)

/-! ## `α*` and Lemma E -/

/-- **`α* = (log 2/(2π²)) (5√2/6 − 7/4)`**, the exact `1/k` coefficient of `b_k − 1/4` (`≈ −0.0200680`). -/
def alphaStar : ℝ := Real.log 2 / (2 * π ^ 2) * (5 / 6 * Real.sqrt 2 - 7 / 4)

/-- **`η = 1/625`.** -/
def etaE : ℝ := 1 / 625

/-- `α*` in the form the proof produces: `(L/(2π²))(4 sinh²(L/4) + 1/4 − (4/3) e^{−L/2})`. -/
lemma alphaStar_eq :
    alphaStar = Real.log 2 / (2 * π ^ 2) *
      (4 * Real.sinh (Real.log 2 / 4) ^ 2 + 1 / 4 - Real.exp (-(Real.log 2 / 2)) * (4 / 3)) := by
  unfold alphaStar
  congr 1
  set w := Real.exp (Real.log 2 / 2)
  have hw : w ^ 2 = 2 := by
    rw [← Real.exp_nat_mul, show ((2 : ℕ) : ℝ) * (Real.log 2 / 2) = Real.log 2 by push_cast; ring,
      Real.exp_log (by norm_num)]
  have hwp : 0 < w := Real.exp_pos _
  have hsq : Real.sqrt 2 = w := by
    rw [← hw, Real.sqrt_sq hwp.le]
  have hinv : Real.exp (-(Real.log 2 / 2)) = w / 2 := by
    rw [Real.exp_neg]; field_simp; linarith
  have h2 : Real.cosh (Real.log 2 / 2) = 1 + 2 * Real.sinh (Real.log 2 / 4) ^ 2 := by
    rw [show Real.log 2 / 2 = 2 * (Real.log 2 / 4) by ring, Real.cosh_two_mul, Real.cosh_sq]
    ring
  have hc : Real.cosh (Real.log 2 / 2) = (w + w⁻¹) / 2 := by
    rw [Real.cosh_eq, Real.exp_neg]
  have hwi : w⁻¹ = w / 2 := by field_simp; linarith
  rw [hc, hwi] at h2
  rw [hsq, hinv]
  linarith

lemma sqrt2_bounds : 1.41421356 < Real.sqrt 2 ∧ Real.sqrt 2 < 1.41421357 := by
  have h0 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  constructor <;> nlinarith

/-- `−0.02007 ≤ α* ≤ −0.02006`. -/
theorem alphaStar_mem : -0.02007 ≤ alphaStar ∧ alphaStar ≤ -0.02006 := by
  obtain ⟨s1, s2⟩ := sqrt2_bounds
  have l1 := Real.log_two_gt_d9
  have l2 := Real.log_two_lt_d9
  have p1 := Real.pi_gt_d6
  have p2 := Real.pi_lt_d6
  unfold alphaStar
  set u := 5 / 6 * Real.sqrt 2 - 7 / 4
  have hu1 : -0.5714888 < u := by simp only [u]; linarith
  have hu2 : u < -0.5714886 := by simp only [u]; linarith
  have hπ2a : (9.8696 : ℝ) < π ^ 2 := by nlinarith
  have hπ2b : π ^ 2 < (9.869607 : ℝ) := by nlinarith
  have hπ2 : 0 < 2 * π ^ 2 := by positivity
  rw [div_mul_eq_mul_div]
  constructor
  · rw [le_div_iff₀ hπ2]; nlinarith
  · rw [div_le_iff₀ hπ2]; nlinarith

lemma alphaStar_div {k : ℕ} (hk : 1 ≤ k) :
    alphaStar / k = (4 * Real.sinh (Real.log 2 / 4) ^ 2 + 1 / 4 - Real.exp (-(Real.log 2 / 2)) * (4 / 3))
      / (π * cc (Real.log 2) k) := by
  rw [div_eq_mul_one_div _ (π * _), inv_pi_cc hk, alphaStar_eq]
  ring

/-- `c³ ε_k ∈ [−3.6/π, 3.6/π]`. -/
theorem eps_c3 {k : ℕ} (hk : 1 ≤ k) :
    |bPos k - 1 / 4 - alphaStar / k| ≤ 36 / 10 / π / cc (Real.log 2) k ^ 3 := by
  set c := cc (Real.log 2) k with hcdef
  have hc : 0 < c := cc_pos hk
  have hc9 : 9 ≤ c := by
    rw [hcdef, cc_eq]
    have : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have hl := Real.log_two_lt_d9
    have hL := log2_pos
    have h2 : (9 : ℝ) ≤ 2 * π / Real.log 2 := by
      rw [le_div_iff₀ hL]; nlinarith [Real.pi_gt_d2]
    nlinarith
  have hπ := Real.pi_pos
  have hπ4 := Real.pi_lt_d2
  have hS := sum_S_eq hc hcdef.symm
  obtain ⟨hA1, hA2⟩ := A_expand hc hcdef.symm
  obtain ⟨hB1, hB2⟩ := B_expand hc
  obtain ⟨hP1, hP2⟩ := pole_expand hk
  rw [← hcdef] at hP1 hP2
  rw [hasSum_Ej.tsum_eq] at hB1 hB2
  rw [hasSum_Bsq.tsum_eq] at hB2
  have hE := exp_neg_half_le'
  have hs2 := sinh_sq_le
  have hc3 : 0 < c ^ 3 := by positivity
  have h2c : 1 / (2 * c) ≤ 1 / 18 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  unfold bPos
  rw [hS, alphaStar_div hk, ← hcdef]
  set A := ∑' j : ℕ, fc c j
  set B := ∑' j : ℕ, fc c j * Ej j
  set s2 := Real.sinh (Real.log 2 / 4) ^ 2
  set e := Real.exp (-(Real.log 2 / 2))
  set R := ((1 + π) / 4 + 1 / (2 * c)) / 2
  have hR : R ≤ ((1 + 3.15) / 4 + 1 / 18) / 2 := by simp only [R]; linarith
  have hR0 : 0 ≤ R := by positivity
  -- the error, with the 1/c terms cancelled
  set X := bPole k - 4 * s2 / π / c
  set Y1 := A - π / 4 - 1 / (4 * c)
  set Y2 := e * (4 / 3) / c - B
  have key : bPole k + (A - B) / π - 1 / 4 - (4 * s2 + 1 / 4 - e * (4 / 3)) / (π * c) = (π * X + (Y1 + Y2)) / π := by
    simp only [X, Y1, Y2]; field_simp; ring
  rw [key, abs_div, abs_of_pos hπ, show (36 / 10 : ℝ) / π / c ^ 3 = (36 / 10 / c ^ 3) / π by ring]
  apply div_le_div_of_nonneg_right _ hπ.le
  have hPX1 : -(s2 / c ^ 3) ≤ π * X := by
    have := mul_le_mul_of_nonneg_left hP1 hπ.le
    rwa [show π * (-(s2 / π) / c ^ 3) = -(s2 / c ^ 3) by field_simp] at this
  have hPX2 : π * X ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hπ.le hP2
  have up : (1 / 12 + R) / c ^ 3 + e * (113 / 27) / c ^ 3 ≤ 36 / 10 / c ^ 3 := by
    rw [← add_div]; apply div_le_div_of_nonneg_right _ hc3.le; nlinarith
  have lo : s2 / c ^ 3 + (1 / 48 + R) / c ^ 3 ≤ 36 / 10 / c ^ 3 := by
    rw [← add_div]; apply div_le_div_of_nonneg_right _ hc3.le; linarith
  rw [neg_div] at hA1
  rw [abs_le]; constructor <;> linarith

/-- **Lemma E (closed form)**: every `k ≥ 1`, `k³ |b_k − 1/4 − α*/k| ≤ 1/625`. -/
theorem eps_cube_bound {k : ℕ} (hk : 1 ≤ k) :
    (k : ℝ) ^ 3 * |bPos k - 1 / 4 - alphaStar / k| ≤ etaE := by
  have h := eps_c3 hk
  set c := cc (Real.log 2) k with hcdef
  have hc : 0 < c := cc_pos hk
  have hπ := Real.pi_pos
  have hL := log2_pos
  have hkc : (k : ℝ) = c * Real.log 2 / (2 * π) := by
    rw [hcdef, cc_eq]; field_simp
  have hk3 : (0 : ℝ) ≤ (k : ℝ) ^ 3 := by positivity
  refine (mul_le_mul_of_nonneg_left h hk3).trans ?_
  rw [hkc]
  have e : (c * Real.log 2 / (2 * π)) ^ 3 * (36 / 10 / π / c ^ 3) = 36 / 10 * Real.log 2 ^ 3 / (8 * π ^ 4) := by
    field_simp; ring
  rw [e, etaE, div_le_iff₀ (by positivity)]
  have l2 := Real.log_two_lt_d9
  have p1 := Real.pi_gt_d2
  have hL3 : Real.log 2 ^ 3 ≤ 0.6932 ^ 3 := by
    apply pow_le_pow_left₀ hL.le; linarith
  have hπ4 : (3.14 : ℝ) ^ 4 ≤ π ^ 4 := pow_le_pow_left₀ (by norm_num) p1.le 4
  nlinarith

/-- **Lemma E as a named Prop**: `n³ |b_n − 1/4 − α/n| ≤ η` for every `n ≥ 1`. -/
def LemmaE (η α : ℝ) (b : ℤ → ℝ) : Prop :=
  ∀ n : ℤ, 1 ≤ n → (n : ℝ) ^ 3 * |b n - 1 / 4 - α / n| ≤ η

/-- **Lemma E for Connes's x = 2 matrix, no hypothesis**: `η = 1/625`, `α = α*`. -/
theorem lemmaE_x2 : LemmaE etaE alphaStar bW := by
  intro n hn
  obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ n by omega)
  rw [bW_nat]
  have hk : 1 ≤ k := by omega
  have := eps_cube_bound hk
  push_cast
  exact this

end ConnesCvS.LemmaEX2
