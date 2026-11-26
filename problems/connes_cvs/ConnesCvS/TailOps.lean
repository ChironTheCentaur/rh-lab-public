import Mathlib

/-!
# Lean rung XL-5, generic part: three operator bounds on finite sections, for every size

Nothing here depends on Connes's
matrix. Every bound holds for every finite index set, so it holds for every `N` at once.

| Lean name | statement |
|---|---|
| `hrow_sum_le` | Schur weight row sum: for `j > 0` and any finite `T ⊆ {k ≥ 1}`, `Σ_{k∈T} √j/(√k (j+k)) ≤ π` |
| **`hilbert_bilin`** | Hilbert's inequality (bilinear, weighted AM-GM form): for `S ⊆ {k ≥ 1}` and `B > 0`, `abs(Σ_{j,k∈S} u_j x_k/(j+k)) ≤ (π/2)(Σ u_j²/B + B Σ x_k²)` |
| `hilbert_diag` | the same with `abs(u_j) ≤ B abs(x_j)`: `abs(Σ u_j x_k/(j+k)) ≤ π B Σ x_k²` |
| **`toep_bound`** | the sawtooth Toeplitz form: for `π ≤ θ ≤ 2π`, `abs(Σ_{j,k∈S} (sin θj − sin θk)/(j − k) x_j x_k) ≤ θ Σ x_j²` (the `j = k` terms are `0/0 = 0`) |
| **`hs_bound`** | Cauchy–Schwarz on pairs: `(Σ_{j,k} c_jk x_j x_k)² ≤ (Σ_{j,k} c_jk²)(Σ x_j²)²` |
| `inv_sq_dist_le` | for any finite `S ⊆ ℕ` and `j`, `Σ_{k∈S} 1/(j − k)² ≤ π²/3` (the `k = j` term is `1/0 = 0`) |
| **`comm_hs`** | the commutator with `abs(R_j) ≤ E/j` on `S ⊆ (J, ∞)`: `Σ_{j,k} ((R_j − R_k)/(j − k))² ≤ (8π²/3) E²/(J + 1)` |

**Hilbert.** `F(t) = 2 arctan(√t/√j)` has derivative `√j/(√t (j+t))`, decreasing in `t`, so by the mean value theorem
each term is at most `F(k) − F(k−1)`; the row sum telescopes to `F(K) − F(0) < π`. The Schur test with weights
`√(j/k)` then gives the bilinear bound (no `j^{-1/2}` integral is evaluated).

**Toeplitz.** With `C(s) = Σ x_j cos(sj)`, `Sn(s) = Σ x_j sin(sj)` and `G(s) = C(s)C(θ−s) − Sn(s)Sn(θ−s)
= Σ_{j,k} x_j x_k cos((j−k)s + θk)`: `∫₀^θ G = Q + θD`, `∫₀^{2π} G = 2πD` (`D = Σ x_j² cos θj`, orthogonality of
`cos(ms + φ)` over a period for an integer `m ≠ 0`), so `2πQ = (2π − θ)∫₀^θ G − θ∫_θ^{2π} G`. Pointwise
`abs(G) ≤ W = (C(s)² + Sn(s)² + C(θ−s)² + Sn(θ−s)²)/2` (two sums of squares) and `∫₀^{2π} W = 2π Σ x_j²` (Parseval for
the trigonometric polynomial, by the same orthogonality). As `2π − θ ≤ θ`, `abs(2πQ) ≤ θ ∫₀^{2π} W`. This is the symbol bound
`max(θ, 2π − θ)` of X3_E2.md Step 1 written without Fourier series.

No `sorry`, no new axiom.
-/

open Real Finset intervalIntegral

noncomputable section

namespace ConnesCvS.TailOps

/-! ## Hilbert's inequality via the Schur test -/

/-- The Schur weight term `√j/(√k (j + k))`. -/
def hrow (j k : ℝ) : ℝ := Real.sqrt j / (Real.sqrt k * (j + k))

/-- The antiderivative `F(t) = 2 arctan(√t/√j)`. -/
def Fh (j t : ℝ) : ℝ := 2 * Real.arctan (Real.sqrt t / Real.sqrt j)

lemma hasDerivAt_Fh {j t : ℝ} (hj : 0 < j) (ht : 0 < t) : HasDerivAt (Fh j) (hrow j t) t := by
  have hs : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt t)) t := Real.hasDerivAt_sqrt ht.ne'
  have h1 := ((hs.div_const (Real.sqrt j)).arctan).const_mul 2
  unfold Fh
  convert h1 using 1
  unfold hrow
  have hsj : 0 < Real.sqrt j := Real.sqrt_pos.2 hj
  have hst : 0 < Real.sqrt t := Real.sqrt_pos.2 ht
  have ej : Real.sqrt j ^ 2 = j := Real.sq_sqrt hj.le
  have et : Real.sqrt t ^ 2 = t := Real.sq_sqrt ht.le
  rw [div_pow, et, ej, show (j : ℝ) + t = Real.sqrt j ^ 2 + Real.sqrt t ^ 2 by rw [ej, et]]
  field_simp
  simp only [ej, et]; ring

lemma hrow_anti {j s t : ℝ} (hj : 0 < j) (hs : 0 < s) (hst : s ≤ t) : hrow j t ≤ hrow j s := by
  unfold hrow
  have h1 : Real.sqrt s ≤ Real.sqrt t := Real.sqrt_le_sqrt hst
  have h0 : 0 < Real.sqrt s := Real.sqrt_pos.2 hs
  apply div_le_div_of_nonneg_left (Real.sqrt_nonneg _) (by positivity)
  exact mul_le_mul h1 (by linarith) (by linarith) (by linarith)

lemma hrow_nonneg {j k : ℝ} (hj : 0 ≤ j) (hk : 0 ≤ k) : 0 ≤ hrow j k := by
  unfold hrow; positivity

lemma Fh_mono {j s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) : Fh j s ≤ Fh j t := by
  unfold Fh
  have := Real.arctan_strictMono.monotone
    (div_le_div_of_nonneg_right (Real.sqrt_le_sqrt hst) (Real.sqrt_nonneg j))
  linarith

/-- Each term is at most the increment of `F` (mean value theorem, `F'` decreasing). -/
lemma hrow_le_step {j : ℝ} (hj : 0 < j) {k : ℕ} (hk : 1 ≤ k) :
    hrow j k ≤ Fh j k - Fh j ((k - 1 : ℕ) : ℝ) := by
  have hk' : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by rw [Nat.cast_sub hk]; simp
  rw [hk']
  have hlt : (k : ℝ) - 1 < k := by linarith
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hcont : ContinuousOn (Fh j) (Set.Icc ((k : ℝ) - 1) k) := by
    unfold Fh; fun_prop
  obtain ⟨c, hc, hd⟩ := exists_hasDerivAt_eq_slope (Fh j) (hrow j) hlt hcont
    (fun t ht => hasDerivAt_Fh hj (by linarith [ht.1]))
  have e : (Fh j k - Fh j ((k : ℝ) - 1)) / ((k : ℝ) - ((k : ℝ) - 1)) = Fh j k - Fh j ((k : ℝ) - 1) := by
    rw [show (k : ℝ) - ((k : ℝ) - 1) = 1 by ring, div_one]
  rw [← e, ← hd]
  exact hrow_anti hj (by linarith [hc.1]) hc.2.le

lemma telescope (g : ℕ → ℝ) (n : ℕ) : ∑ k ∈ range (n + 1), (g k - g (k - 1)) = g n - g 0 := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ, ih]; simp

/-- **Row sum of the Schur weights**: `Σ_{k∈T} √j/(√k (j+k)) ≤ π` for any finite `T ⊆ {k ≥ 1}`. -/
theorem hrow_sum_le {j : ℝ} (hj : 0 < j) (T : Finset ℕ) (hT : ∀ k ∈ T, 1 ≤ k) :
    ∑ k ∈ T, hrow j k ≤ π := by
  set K := T.sup id
  have hsub : T ⊆ range (K + 1) := by
    intro k hk; rw [mem_range]; have := le_sup (f := id) hk; simp at this; omega
  set g : ℕ → ℝ := fun k => Fh j k
  have step : ∀ k ∈ T, hrow j k ≤ g k - g (k - 1) := fun k hk => hrow_le_step hj (hT k hk)
  have hnn : ∀ k ∈ range (K + 1), k ∉ T → 0 ≤ g k - g (k - 1) := by
    intro k _ _
    have : ((k - 1 : ℕ) : ℝ) ≤ k := by exact_mod_cast Nat.sub_le k 1
    simp only [g]; linarith [Fh_mono (j := j) (Nat.cast_nonneg (k - 1)) this]
  calc ∑ k ∈ T, hrow j k ≤ ∑ k ∈ T, (g k - g (k - 1)) := sum_le_sum step
    _ ≤ ∑ k ∈ range (K + 1), (g k - g (k - 1)) := sum_le_sum_of_subset_of_nonneg hsub hnn
    _ = g K - g 0 := telescope g K
    _ ≤ π := by
      simp only [g, Fh, Nat.cast_zero, Real.sqrt_zero, zero_div, Real.arctan_zero, mul_zero, sub_zero]
      have := Real.arctan_lt_pi_div_two (Real.sqrt K / Real.sqrt j)
      linarith

/-- **Hilbert's inequality, bilinear weighted form.** For `S ⊆ {k ≥ 1}` and `B > 0`:
`abs(Σ_{j,k∈S} u_j x_k/(j+k)) ≤ (π/2)(Σ u_j²/B + B Σ x_k²)`. -/
theorem hilbert_bilin (S : Finset ℕ) (hS : ∀ k ∈ S, 1 ≤ k) (u x : ℕ → ℝ) {B : ℝ} (hB : 0 < B) :
    |∑ j ∈ S, ∑ k ∈ S, u j * x k / ((j : ℝ) + k)| ≤
      π / 2 * (∑ j ∈ S, u j ^ 2 / B + B * ∑ k ∈ S, x k ^ 2) := by
  have term : ∀ j ∈ S, ∀ k ∈ S, |u j * x k / ((j : ℝ) + k)| ≤
      (u j ^ 2 / B * hrow j k + B * x k ^ 2 * hrow k j) / 2 := by
    intro j hj k hk
    have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast hS j hj
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hS k hk
    have sj := Real.sqrt_pos.2 (by linarith : (0 : ℝ) < j)
    have sk := Real.sqrt_pos.2 (by linarith : (0 : ℝ) < k)
    have ej : Real.sqrt j ^ 2 = j := Real.sq_sqrt (by linarith)
    have ek : Real.sqrt k ^ 2 = k := Real.sq_sqrt (by linarith)
    unfold hrow
    rw [abs_div, abs_mul, abs_of_pos (by linarith : (0 : ℝ) < j + k)]
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]
    have hjk : (0 : ℝ) < j + k := by linarith
    -- 2|u||x|(j+k)... reduce to a square
    have key : 2 * (|u j| * |x k|) ≤ u j ^ 2 / B * (Real.sqrt j / Real.sqrt k) +
        B * x k ^ 2 * (Real.sqrt k / Real.sqrt j) := by
      have hw : 0 < Real.sqrt j / Real.sqrt k := div_pos sj sk
      have hw' : Real.sqrt k / Real.sqrt j = 1 / (Real.sqrt j / Real.sqrt k) := by field_simp
      rw [hw']
      set w := Real.sqrt j / Real.sqrt k
      have hsq : 0 ≤ (|u j| * w - B * |x k|) ^ 2 := sq_nonneg _
      rw [← sq_abs (u j), ← sq_abs (x k)]
      rw [show |u j| ^ 2 / B * w + B * |x k| ^ 2 * (1 / w) = ((|u j| * w) ^ 2 + (B * |x k|) ^ 2) / (B * w) by
        field_simp]
      rw [le_div_iff₀ (by positivity)]
      nlinarith
    have e1 : Real.sqrt j / (Real.sqrt k * (j + k)) = Real.sqrt j / Real.sqrt k / (j + k) := by
      field_simp
    have e2 : Real.sqrt k / (Real.sqrt j * (k + j)) = Real.sqrt k / Real.sqrt j / (j + k) := by
      rw [add_comm (k : ℝ) j]; field_simp
    rw [e1, e2]
    have : (u j ^ 2 / B * (Real.sqrt j / Real.sqrt k / (j + k)) +
        B * x k ^ 2 * (Real.sqrt k / Real.sqrt j / (j + k))) * (j + k) =
        u j ^ 2 / B * (Real.sqrt j / Real.sqrt k) + B * x k ^ 2 * (Real.sqrt k / Real.sqrt j) := by
      field_simp
    nlinarith
  calc |∑ j ∈ S, ∑ k ∈ S, u j * x k / ((j : ℝ) + k)|
      ≤ ∑ j ∈ S, |∑ k ∈ S, u j * x k / ((j : ℝ) + k)| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ j ∈ S, ∑ k ∈ S, |u j * x k / ((j : ℝ) + k)| := sum_le_sum fun j _ => abs_sum_le_sum_abs _ _
    _ ≤ ∑ j ∈ S, ∑ k ∈ S, (u j ^ 2 / B * hrow j k + B * x k ^ 2 * hrow k j) / 2 :=
        sum_le_sum fun j hj => sum_le_sum fun k hk => term j hj k hk
    _ = (∑ j ∈ S, u j ^ 2 / B * ∑ k ∈ S, hrow j k + ∑ k ∈ S, B * x k ^ 2 * ∑ j ∈ S, hrow k j) / 2 := by
        simp only [add_div, sum_add_distrib, mul_sum, sum_div]
        congr 1
        exact sum_comm
    _ ≤ (∑ j ∈ S, u j ^ 2 / B * π + ∑ k ∈ S, B * x k ^ 2 * π) / 2 := by
        gcongr with j hj k hk
        · exact hrow_sum_le (by exact_mod_cast (hS j hj)) S hS
        · exact hrow_sum_le (by exact_mod_cast (hS k hk)) S hS
    _ = π / 2 * (∑ j ∈ S, u j ^ 2 / B + B * ∑ k ∈ S, x k ^ 2) := by
        rw [← sum_mul, ← sum_mul, ← mul_sum]; ring

/-- Hilbert's inequality with `abs(u_j) ≤ B abs(x_j)`: `abs(Σ u_j x_k/(j+k)) ≤ π B Σ x_k²`. -/
theorem hilbert_diag (S : Finset ℕ) (hS : ∀ k ∈ S, 1 ≤ k) (u x : ℕ → ℝ) {B : ℝ} (hB : 0 < B)
    (hu : ∀ j ∈ S, |u j| ≤ B * |x j|) :
    |∑ j ∈ S, ∑ k ∈ S, u j * x k / ((j : ℝ) + k)| ≤ π * B * ∑ k ∈ S, x k ^ 2 := by
  refine (hilbert_bilin S hS u x hB).trans ?_
  have : ∑ j ∈ S, u j ^ 2 / B ≤ B * ∑ k ∈ S, x k ^ 2 := by
    rw [mul_sum]; refine sum_le_sum fun j hj => ?_
    rw [div_le_iff₀ hB]
    have h := hu j hj
    have : u j ^ 2 ≤ (B * |x j|) ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h 2
    rw [mul_pow, sq_abs] at this
    linarith [show B * x j ^ 2 * B = B ^ 2 * x j ^ 2 by ring]
  have := Real.pi_pos
  nlinarith

/-! ## Orthogonality of `cos(ms + φ)` and the sawtooth Toeplitz bound -/

lemma integral_cos_lin {m a b φ : ℝ} (hm : m ≠ 0) :
    ∫ s in a..b, Real.cos (m * s + φ) = (Real.sin (m * b + φ) - Real.sin (m * a + φ)) / m := by
  have hd : ∀ s ∈ Set.uIcc a b, HasDerivAt (fun s => Real.sin (m * s + φ) / m) (Real.cos (m * s + φ)) s := by
    intro s _
    have h1 : HasDerivAt (fun s => m * s + φ) m s := by
      simpa using ((hasDerivAt_id s).const_mul m).add_const φ
    have h2 := h1.sin.div_const m
    convert h2 using 1; field_simp
  rw [integral_eq_sub_of_hasDerivAt hd (by apply Continuous.intervalIntegrable; fun_prop)]
  ring

/-- **Orthogonality**: `∫₀^{2π} cos(ms + φ) ds = 2π cos φ` if `m = 0` and `0` for an integer `m ≠ 0`. -/
lemma integral_cos_period (m : ℤ) (φ : ℝ) :
    ∫ s in (0 : ℝ)..2 * π, Real.cos (m * s + φ) = if m = 0 then 2 * π * Real.cos φ else 0 := by
  split_ifs with h
  · subst h; simp
  · have hm : (m : ℝ) ≠ 0 := by exact_mod_cast h
    rw [integral_cos_lin hm]
    have : (m : ℝ) * (2 * π) + φ = φ + m * (2 * π) := by ring
    rw [this, Real.sin_add_int_mul_two_pi]; simp

/-- `∫₀^θ cos((j−k)s + θk) ds = (sin θj − sin θk)/(j − k) + [j = k] θ cos θj`. -/
lemma integral_G_term (θ : ℝ) (j k : ℕ) :
    ∫ s in (0 : ℝ)..θ, Real.cos (((j : ℝ) - k) * s + θ * k) =
      (Real.sin (θ * j) - Real.sin (θ * k)) / ((j : ℝ) - k) + if j = k then θ * Real.cos (θ * j) else 0 := by
  split_ifs with h
  · subst h; simp
  · have hm : (j : ℝ) - k ≠ 0 := sub_ne_zero.2 (by exact_mod_cast h)
    rw [integral_cos_lin hm]
    ring_nf

/-- `C(s) = Σ x_j cos(sj)`. -/
def Cs (S : Finset ℕ) (x : ℕ → ℝ) (s : ℝ) : ℝ := ∑ j ∈ S, x j * Real.cos (s * j)
/-- `Sn(s) = Σ x_j sin(sj)`. -/
def Sns (S : Finset ℕ) (x : ℕ → ℝ) (s : ℝ) : ℝ := ∑ j ∈ S, x j * Real.sin (s * j)

lemma G_eq (S : Finset ℕ) (x : ℕ → ℝ) (θ s : ℝ) :
    Cs S x s * Cs S x (θ - s) - Sns S x s * Sns S x (θ - s) =
      ∑ j ∈ S, ∑ k ∈ S, x j * x k * Real.cos (((j : ℝ) - k) * s + θ * k) := by
  unfold Cs Sns
  rw [sum_mul_sum, sum_mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun k _ => ?_
  rw [show ((j : ℝ) - k) * s + θ * k = s * j + (θ - s) * k by ring, Real.cos_add]
  ring

lemma P_eq (S : Finset ℕ) (x : ℕ → ℝ) (s : ℝ) :
    Cs S x s ^ 2 + Sns S x s ^ 2 = ∑ j ∈ S, ∑ k ∈ S, x j * x k * Real.cos (((j : ℤ) - k : ℤ) * s + 0) := by
  unfold Cs Sns
  rw [sq, sq, sum_mul_sum, sum_mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun k _ => ?_
  push_cast
  rw [show ((j : ℝ) - k) * s + 0 = s * j - s * k by ring, Real.cos_sub]
  ring

lemma P'_eq (S : Finset ℕ) (x : ℕ → ℝ) (θ s : ℝ) :
    Cs S x (θ - s) ^ 2 + Sns S x (θ - s) ^ 2 =
      ∑ j ∈ S, ∑ k ∈ S, x j * x k * Real.cos (((k : ℤ) - j : ℤ) * s + θ * ((j : ℝ) - k)) := by
  unfold Cs Sns
  rw [sq, sq, sum_mul_sum, sum_mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun k _ => ?_
  push_cast
  rw [show ((k : ℝ) - j) * s + θ * ((j : ℝ) - k) = (θ - s) * j - (θ - s) * k by ring, Real.cos_sub]
  ring

lemma G_cont (S : Finset ℕ) (x : ℕ → ℝ) (θ : ℝ) :
    Continuous fun s : ℝ => ∑ j ∈ S, ∑ k ∈ S, x j * x k * Real.cos (((j : ℝ) - k) * s + θ * k) := by
  fun_prop

lemma W_cont (S : Finset ℕ) (x : ℕ → ℝ) (θ : ℝ) :
    Continuous fun s : ℝ => (Cs S x s ^ 2 + Sns S x s ^ 2 + (Cs S x (θ - s) ^ 2 + Sns S x (θ - s) ^ 2)) / 2 := by
  unfold Cs Sns; fun_prop

/-- Integral of a double sum of `x_j x_k cos(m_jk s + φ_jk)` over a period. -/
lemma integral_dsum (S : Finset ℕ) (x : ℕ → ℝ) (m : ℕ → ℕ → ℤ) (φ : ℕ → ℕ → ℝ) :
    ∫ s in (0 : ℝ)..2 * π, ∑ j ∈ S, ∑ k ∈ S, x j * x k * Real.cos ((m j k : ℝ) * s + φ j k) =
      ∑ j ∈ S, ∑ k ∈ S, x j * x k * (if m j k = 0 then 2 * π * Real.cos (φ j k) else 0) := by
  rw [integral_finsetSum]
  · refine sum_congr rfl fun j _ => ?_
    rw [integral_finsetSum]
    · refine sum_congr rfl fun k _ => ?_
      rw [intervalIntegral.integral_const_mul, integral_cos_period]
    · intro k _; apply Continuous.intervalIntegrable; fun_prop
  · intro j _; apply Continuous.intervalIntegrable; fun_prop

lemma diag_collapse (S : Finset ℕ) (x : ℕ → ℝ) (f : ℕ → ℕ → ℝ) (m : ℕ → ℕ → ℤ) (hm : ∀ j k, m j k = 0 ↔ j = k) :
    ∑ j ∈ S, ∑ k ∈ S, x j * x k * (if m j k = 0 then f j k else 0) = ∑ j ∈ S, x j ^ 2 * f j j := by
  refine sum_congr rfl fun j hj => ?_
  simp_rw [hm j]
  rw [sum_eq_single j]
  · rw [ite_cond_eq_true _ _ (eq_self _)]; ring
  · intro k _ hk; simp [Ne.symm hk]
  · intro h; exact absurd hj h

/-- **The sawtooth Toeplitz bound.** For `π ≤ θ ≤ 2π` and any finite `S ⊆ ℕ`:
`abs(Σ_{j,k∈S} (sin θj − sin θk)/(j − k) x_j x_k) ≤ θ Σ x_j²`. -/
theorem toep_bound (S : Finset ℕ) (x : ℕ → ℝ) {θ : ℝ} (h1 : π ≤ θ) (h2 : θ ≤ 2 * π) :
    |∑ j ∈ S, ∑ k ∈ S, (Real.sin (θ * j) - Real.sin (θ * k)) / ((j : ℝ) - k) * x j * x k| ≤
      θ * ∑ j ∈ S, x j ^ 2 := by
  set Q := ∑ j ∈ S, ∑ k ∈ S, (Real.sin (θ * j) - Real.sin (θ * k)) / ((j : ℝ) - k) * x j * x k
  set X := ∑ j ∈ S, x j ^ 2
  set D := ∑ j ∈ S, x j ^ 2 * Real.cos (θ * j)
  set G : ℝ → ℝ := fun s => ∑ j ∈ S, ∑ k ∈ S, x j * x k * Real.cos (((j : ℝ) - k) * s + θ * k)
  set W : ℝ → ℝ := fun s => (Cs S x s ^ 2 + Sns S x s ^ 2 + (Cs S x (θ - s) ^ 2 + Sns S x (θ - s) ^ 2)) / 2
  have hπ := Real.pi_pos
  have Gc : Continuous G := G_cont S x θ
  have Wc : Continuous W := W_cont S x θ
  -- pointwise |G| ≤ W
  have hGW : ∀ s, G s ≤ W s ∧ -W s ≤ G s := by
    intro s
    have e : G s = Cs S x s * Cs S x (θ - s) - Sns S x s * Sns S x (θ - s) := (G_eq S x θ s).symm
    simp only [W, e]
    constructor
    · nlinarith [sq_nonneg (Cs S x s - Cs S x (θ - s)), sq_nonneg (Sns S x s + Sns S x (θ - s))]
    · nlinarith [sq_nonneg (Cs S x s + Cs S x (θ - s)), sq_nonneg (Sns S x s - Sns S x (θ - s))]
  have W0 : ∀ s, 0 ≤ W s := fun s => by linarith [(hGW s).1, (hGW s).2]
  -- ∫₀^θ G = Q + θ D
  have I1 : ∫ s in (0 : ℝ)..θ, G s = Q + θ * D := by
    simp only [G]
    rw [integral_finsetSum (fun j _ => by apply Continuous.intervalIntegrable; fun_prop)]
    have : ∀ j ∈ S, ∫ s in (0 : ℝ)..θ, ∑ k ∈ S, x j * x k * Real.cos (((j : ℝ) - k) * s + θ * k) =
        ∑ k ∈ S, ((Real.sin (θ * j) - Real.sin (θ * k)) / ((j : ℝ) - k) * x j * x k) +
          x j ^ 2 * (θ * Real.cos (θ * j)) := by
      intro j hj
      rw [integral_finsetSum (fun k _ => by apply Continuous.intervalIntegrable; fun_prop)]
      simp_rw [intervalIntegral.integral_const_mul, integral_G_term, mul_add, sum_add_distrib]
      congr 1
      · refine sum_congr rfl fun k _ => ?_; ring
      · rw [sum_eq_single j]
        · rw [ite_cond_eq_true _ _ (eq_self _)]; ring
        · intro k _ hk; simp [Ne.symm hk]
        · intro h; exact absurd hj h
    rw [sum_congr rfl this, sum_add_distrib]
    simp only [Q, D, mul_sum]
    congr 1
    refine sum_congr rfl fun j _ => ?_; ring
  -- ∫₀^{2π} G = 2π D
  have I2 : ∫ s in (0 : ℝ)..2 * π, G s = 2 * π * D := by
    have e : G = fun s => ∑ j ∈ S, ∑ k ∈ S,
        x j * x k * Real.cos ((((j : ℤ) - k : ℤ) : ℝ) * s + θ * k) := by
      funext s; simp only [G]; push_cast; rfl
    rw [e, integral_dsum S x (fun j k => (j : ℤ) - k) (fun _ k => θ * k)]
    refine (diag_collapse S x (fun _ k => 2 * π * Real.cos (θ * k)) (fun j k => (j : ℤ) - k)
      (fun j k => by omega)).trans ?_
    simp only [D, mul_sum]; refine sum_congr rfl fun j _ => ?_; ring
  -- ∫₀^{2π} W = 2π X
  have I3 : ∫ s in (0 : ℝ)..2 * π, W s = 2 * π * X := by
    have e : W = fun s => ((∑ j ∈ S, ∑ k ∈ S, x j * x k * Real.cos ((((j : ℤ) - k : ℤ) : ℝ) * s + 0)) +
        ∑ j ∈ S, ∑ k ∈ S, x j * x k * Real.cos ((((k : ℤ) - j : ℤ) : ℝ) * s + θ * ((j : ℝ) - k))) / 2 := by
      funext s; simp only [W]; rw [P_eq, P'_eq]
    rw [e, intervalIntegral.integral_div, integral_add (by apply Continuous.intervalIntegrable; fun_prop)
      (by apply Continuous.intervalIntegrable; fun_prop),
      integral_dsum S x (fun j k => (j : ℤ) - k) (fun _ _ => 0),
      integral_dsum S x (fun j k => (k : ℤ) - j) (fun j k => θ * ((j : ℝ) - k)),
      diag_collapse S x (fun _ _ => 2 * π * Real.cos 0) (fun j k => (j : ℤ) - k) (fun j k => by omega),
      diag_collapse S x (fun j k => 2 * π * Real.cos (θ * ((j : ℝ) - k))) (fun j k => (k : ℤ) - j)
        (fun j k => by omega)]
    simp only [sub_self, mul_zero, Real.cos_zero]
    rw [← sum_add_distrib, sum_div, mul_sum]
    refine sum_congr rfl fun j _ => ?_; ring
  -- split the period at θ
  have hθ0 : 0 ≤ θ := by linarith
  have split : ∀ f : ℝ → ℝ, Continuous f →
      ∫ s in (0 : ℝ)..2 * π, f s = (∫ s in (0 : ℝ)..θ, f s) + ∫ s in θ..2 * π, f s := by
    intro f hf
    exact (integral_add_adjacent_intervals (hf.intervalIntegrable _ _) (hf.intervalIntegrable _ _)).symm
  set A := ∫ s in (0 : ℝ)..θ, G s
  set B' := ∫ s in θ..2 * π, G s
  set a := ∫ s in (0 : ℝ)..θ, W s
  set b := ∫ s in θ..2 * π, W s
  have hA1 : A ≤ a := integral_mono_on hθ0 (Gc.intervalIntegrable _ _) (Wc.intervalIntegrable _ _)
    (fun s _ => (hGW s).1)
  have hA2 : -a ≤ A := by
    have := integral_mono_on (μ := MeasureTheory.volume) hθ0 (Wc.neg.intervalIntegrable 0 θ)
      (Gc.intervalIntegrable 0 θ) (fun s _ => (hGW s).2)
    simpa only [Pi.neg_apply, intervalIntegral.integral_neg] using this
  have hB1 : B' ≤ b := integral_mono_on h2 (Gc.intervalIntegrable _ _) (Wc.intervalIntegrable _ _)
    (fun s _ => (hGW s).1)
  have hB2 : -b ≤ B' := by
    have := integral_mono_on (μ := MeasureTheory.volume) h2 (Wc.neg.intervalIntegrable θ (2 * π))
      (Gc.intervalIntegrable θ (2 * π)) (fun s _ => (hGW s).2)
    simpa only [Pi.neg_apply, intervalIntegral.integral_neg] using this
  have ha0 : 0 ≤ a := integral_nonneg hθ0 (fun s _ => W0 s)
  have hb0 : 0 ≤ b := integral_nonneg h2 (fun s _ => W0 s)
  have hsumG : A + B' = 2 * π * D := by rw [← I2, split G Gc]
  have hsumW : a + b = 2 * π * X := by rw [← I3, split W Wc]
  have hQ : Q = A - θ * D := by rw [I1]; ring
  -- 2πQ = (2π − θ)A − θB'
  have key : 2 * π * Q = (2 * π - θ) * A - θ * B' := by
    rw [hQ]; have : θ * (2 * π * D) = θ * (A + B') := by rw [hsumG]
    nlinarith
  rw [abs_le]
  constructor
  · have : -(2 * π * (θ * X)) ≤ 2 * π * Q := by
      rw [key]
      have e : 2 * π * (θ * X) = θ * (a + b) := by rw [hsumW]; ring
      rw [e]; nlinarith
    nlinarith
  · have : 2 * π * Q ≤ 2 * π * (θ * X) := by
      rw [key]
      have e : 2 * π * (θ * X) = θ * (a + b) := by rw [hsumW]; ring
      rw [e]; nlinarith
    nlinarith

/-! ## Hilbert–Schmidt bound for the remainder commutator -/

/-- **Cauchy–Schwarz on pairs**: `(Σ_{j,k} c_jk x_j x_k)² ≤ (Σ_{j,k} c_jk²)(Σ x_j²)²`. -/
theorem hs_bound (S : Finset ℕ) (c : ℕ → ℕ → ℝ) (x : ℕ → ℝ) :
    (∑ j ∈ S, ∑ k ∈ S, c j k * x j * x k) ^ 2 ≤
      (∑ j ∈ S, ∑ k ∈ S, c j k ^ 2) * (∑ j ∈ S, x j ^ 2) ^ 2 := by
  rw [← sum_product' (f := fun j k => c j k * x j * x k), ← sum_product' (f := fun j k => c j k ^ 2)]
  have e : (∑ j ∈ S, x j ^ 2) ^ 2 = ∑ p ∈ S ×ˢ S, (x p.1 * x p.2) ^ 2 := by
    rw [sq, sum_mul_sum, sum_product]; refine sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_; ring
  rw [e]
  have := sum_mul_sq_le_sq_mul_sq (S ×ˢ S) (fun p => c p.1 p.2) (fun p => x p.1 * x p.2)
  simpa [mul_assoc] using this

lemma inv_sq_one_side (S : Finset ℕ) (f : ℕ → ℕ) (hf : Set.InjOn f S) :
    ∑ k ∈ S, 1 / ((f k : ℝ)) ^ 2 ≤ π ^ 2 / 6 := by
  have hs : Summable fun n : ℕ => 1 / (n : ℝ) ^ 2 := hasSum_zeta_two.summable
  rw [← sum_image (g := f) (f := fun n : ℕ => 1 / (n : ℝ) ^ 2) hf]
  rw [← hasSum_zeta_two.tsum_eq]
  exact hs.sum_le_tsum _ (fun i _ => by positivity)

/-- For any finite `S ⊆ ℕ` and `j`: `Σ_{k∈S} 1/(j − k)² ≤ π²/3` (`k = j` contributes `1/0 = 0`). -/
theorem inv_sq_dist_le (S : Finset ℕ) (j : ℕ) : ∑ k ∈ S, 1 / ((j : ℝ) - k) ^ 2 ≤ π ^ 2 / 3 := by
  have split : ∑ k ∈ S, 1 / ((j : ℝ) - k) ^ 2 =
      ∑ k ∈ S.filter (fun k => k < j), 1 / (((j - k : ℕ) : ℝ)) ^ 2 +
        ∑ k ∈ S.filter (fun k => ¬ k < j), 1 / (((k - j : ℕ) : ℝ)) ^ 2 := by
    rw [← sum_filter_add_sum_filter_not S (fun k => k < j)]
    congr 1
    · refine sum_congr rfl fun k hk => ?_
      rw [mem_filter] at hk
      rw [Nat.cast_sub hk.2.le]
    · refine sum_congr rfl fun k hk => ?_
      rw [mem_filter] at hk
      rw [Nat.cast_sub (by omega : j ≤ k)]
      ring
  rw [split]
  have h1 := inv_sq_one_side (S.filter fun k => k < j) (fun k => j - k)
    (by intro a ha b hb h; simp only [coe_filter, Set.mem_ofPred_eq] at ha hb; simp only at h; omega)
  have h2 := inv_sq_one_side (S.filter fun k => ¬ k < j) (fun k => k - j)
    (by intro a ha b hb h; simp only [coe_filter, Set.mem_ofPred_eq] at ha hb; simp only at h; omega)
  linarith

lemma inv_sq_tail (S : Finset ℕ) {J : ℕ} (hS : ∀ j ∈ S, J < j) :
    ∑ j ∈ S, 1 / ((j : ℝ)) ^ 2 ≤ 2 / ((J : ℝ) + 1) := by
  set M := S.sup id
  have hsub : S ⊆ Ioo J (M + 1) := by
    intro j hj; rw [mem_Ioo]; have := le_sup (f := id) hj; simp at this; exact ⟨hS j hj, by omega⟩
  calc ∑ j ∈ S, 1 / ((j : ℝ)) ^ 2 ≤ ∑ j ∈ Ioo J (M + 1), 1 / ((j : ℝ)) ^ 2 :=
        sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    _ = ∑ j ∈ Ioo J (M + 1), ((j : ℝ) ^ 2)⁻¹ := by simp [one_div]
    _ ≤ 2 / ((J : ℝ) + 1) := sum_Ioo_inv_sq_le J (M + 1)

/-- **The remainder commutator is Hilbert–Schmidt small**: with `abs(R_j) ≤ E/j` on `S ⊆ (J, ∞)`,
`Σ_{j,k∈S} ((R_j − R_k)/(j − k))² ≤ (8π²/3) E²/(J + 1)`. -/
theorem comm_hs (S : Finset ℕ) {J : ℕ} (hS : ∀ j ∈ S, J < j) (R : ℕ → ℝ) {E : ℝ} (hE : 0 ≤ E)
    (hR : ∀ j ∈ S, |R j| ≤ E / j) :
    ∑ j ∈ S, ∑ k ∈ S, ((R j - R k) / ((j : ℝ) - k)) ^ 2 ≤ 8 * π ^ 2 / 3 * E ^ 2 / ((J : ℝ) + 1) := by
  have hR2 : ∀ j ∈ S, R j ^ 2 ≤ E ^ 2 * (1 / (j : ℝ) ^ 2) := by
    intro j hj
    have hj0 : (0 : ℝ) < j := by have := hS j hj; exact_mod_cast (by omega : 0 < j)
    have h := hR j hj
    have : R j ^ 2 ≤ (E / j) ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h 2
    rw [div_pow] at this; rw [mul_one_div]; exact this
  have term : ∀ j k, ((R j - R k) / ((j : ℝ) - k)) ^ 2 ≤
      2 * (R j ^ 2 * (1 / ((j : ℝ) - k) ^ 2)) + 2 * (R k ^ 2 * (1 / ((k : ℝ) - j) ^ 2)) := by
    intro j k
    have e : ((k : ℝ) - j) ^ 2 = ((j : ℝ) - k) ^ 2 := by ring
    calc ((R j - R k) / ((j : ℝ) - k)) ^ 2 = (R j - R k) ^ 2 / ((j : ℝ) - k) ^ 2 := by rw [div_pow]
      _ ≤ (2 * R j ^ 2 + 2 * R k ^ 2) / ((j : ℝ) - k) ^ 2 :=
          div_le_div_of_nonneg_right (by nlinarith [sq_nonneg (R j + R k)]) (sq_nonneg _)
      _ = _ := by rw [e]; ring
  have hsum : ∀ j : ℕ, ∑ k ∈ S, 1 / ((j : ℝ) - k) ^ 2 ≤ π ^ 2 / 3 := inv_sq_dist_le S
  have hpi : 0 ≤ π ^ 2 / 3 := by positivity
  calc ∑ j ∈ S, ∑ k ∈ S, ((R j - R k) / ((j : ℝ) - k)) ^ 2
      ≤ ∑ j ∈ S, ∑ k ∈ S, (2 * (R j ^ 2 * (1 / ((j : ℝ) - k) ^ 2)) +
          2 * (R k ^ 2 * (1 / ((k : ℝ) - j) ^ 2))) := sum_le_sum fun j _ => sum_le_sum fun k _ => term j k
    _ = 2 * ∑ j ∈ S, R j ^ 2 * ∑ k ∈ S, 1 / ((j : ℝ) - k) ^ 2 +
          2 * ∑ k ∈ S, R k ^ 2 * ∑ j ∈ S, 1 / ((k : ℝ) - j) ^ 2 := by
        simp only [sum_add_distrib, mul_sum]
        congr 1; exact sum_comm
    _ ≤ 2 * ∑ j ∈ S, R j ^ 2 * (π ^ 2 / 3) + 2 * ∑ k ∈ S, R k ^ 2 * (π ^ 2 / 3) := by
        gcongr with j _ k _
        · exact hsum j
        · exact hsum k
    _ = 4 * (π ^ 2 / 3) * ∑ j ∈ S, R j ^ 2 := by rw [← sum_mul]; ring
    _ ≤ 4 * (π ^ 2 / 3) * (E ^ 2 * (2 / ((J : ℝ) + 1))) := by
        gcongr
        calc ∑ j ∈ S, R j ^ 2 ≤ ∑ j ∈ S, E ^ 2 * (1 / (j : ℝ) ^ 2) := sum_le_sum hR2
          _ = E ^ 2 * ∑ j ∈ S, 1 / (j : ℝ) ^ 2 := by rw [mul_sum]
          _ ≤ E ^ 2 * (2 / ((J : ℝ) + 1)) := by gcongr; exact inv_sq_tail S hS
    _ = 8 * π ^ 2 / 3 * E ^ 2 / ((J : ℝ) + 1) := by ring

end ConnesCvS.TailOps
