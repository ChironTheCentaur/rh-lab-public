import ConnesCvS.WindowSign
import ConnesCvS.StepFive

/-!
# Lean rung K-L5b: the x = 2 chain end to end, every `N` (Theorem K2b ⇒ K2g Step 5' ⇒ `I(t) < 0`)

Joins K-L1 (`WindowSign.window_sign`, Theorem K2b of `problems/connes_approximants/AUTOCORR_K2B.md`) to K-L5a
(`StepFive.integral_autocorr_sin_pos_of_W`, K2g Step 5') and closes with the sine form of chain step L1
(`SineForm.weighted_sum_neg`'s argument, with "`k` antitone" in place of "`h` symmetric decreasing").

Setting (as in `WindowSign`): `q = cvsMatrix a b` on `{−N, …, N}`, `b` odd, `ξ ≠ 0` even, `Q ξ = μ ξ`, `ξ_0 ≥ 0`. The
test function is `h(y) = ξ_0/2 + Σ_{n=1}^N (−1)^n ξ_n cos(2π n y / L)` on `[−L/2, L/2]` (`endA ξ`; this is
`H_N(1/2 + y/L)/2` for CvS's `H_N(x) = Σ_{|k| ≤ N} ξ_k e^{2πikx}`), and the window weights are
`w_j = −(j ξ_j)/s`, `s = Σ_{|m| ≤ N} ξ_m` (`wOf`).

| Lean name | statement |
|---|---|
| `sum_pos_eq` | index bridge `Σ_{j ∈ Icc 1 N ⊂ ℤ} f j = Σ_{n ∈ Icc 1 N ⊂ ℕ} f n` |
| `endCoeffs_of_window` | K2b's output gives `AutocorrSplit.EndCoeffs N (endA ξ) (wOf N ξ) s` and W1 (`w > 0`) |
| `WindowW2`, `WindowW3` | **named Props**: W2 (`w` nonincreasing) and W3 (`w` convex) on `1..N` (K2de Arb `N ≤ 1280`, K2f `N ≥ 400`; Lean discharge is rung K-L6) |
| `LemmaA` | **named Prop**: Lemma A of EVERYN_REPORT.md, `C_b ≥ 0`, `1/4 − (5/2) C_b > 0`, `|b_n − 1/4| ≤ C_b/n` (`n ≥ 1`) |
| `autocorr_antitone_x2` | `k = h ⋆ h` decreases at rate `≥ s²/4` on `[0, L]` (every `N ≥ 1`, from H1–H3 + W2 + W3) |
| `weighted_sum_neg_of_sin_pos` | chain step L1 with `0 < ∫_0^L k sin(t·)` as the hypothesis (no `SymmDecreasing`) |
| **`weighted_sum_neg_everyN`** | every `N ≥ 1`, H1–H3 + W2 + W3, `t > 0` off the lattice with `F(t) = 0`: `Σ wt_n a_n²/(c_n² − t²) < 0` |
| **`I_neg_everyN`** | the same as `I(t) = Σ_{|m| ≤ N} ξ_m² / ((2π m/L)² − t²) < 0` |
| `I_neg_everyN_lemmaA`, `I_neg_everyN_ground` | with H1/H2 from `LemmaA`; and from a CvS `GroundState` (`μ = 0`) |
| `everyN_hyps_satisfiable` | non-vacuity: `N = 1`, `L = 2π`, `t = √2`, the `window_sign_hyps_satisfiable` matrix |

Every hypothesis is a Lean hypothesis or a named `Prop` (no `sorry`, no new axiom). Not here: discharging W2/W3, H3,
Lemma A for the x = 2 Weil matrix (K-L6), and identifying `a`, `b` with Connes's x = 2 Weil form for general `N`.
-/

open Real Finset

noncomputable section

namespace ConnesCvS.EveryNX2

open WindowSign AutocorrSplit StepFive SineForm Autocorr TrigSums

/-! ## Data: the end coefficients and window weights of `ξ` -/

/-- `a_0 = ξ_0/2`, `a_n = (−1)^n ξ_n` (`n ≥ 1`): the cosine coefficients of `h(y) = H_N(1/2 + y/L)/2`. -/
def endA (ξ : ℤ → ℝ) (n : ℕ) : ℝ := if n = 0 then ξ 0 / 2 else (-1) ^ n * ξ n

lemma endA_zero (ξ : ℤ → ℝ) : endA ξ 0 = ξ 0 / 2 := by simp [endA]

lemma endA_of_ne (ξ : ℤ → ℝ) {n : ℕ} (hn : n ≠ 0) : endA ξ n = (-1) ^ n * ξ n := by simp [endA, hn]

/-- The window weights `w_j = −(j ξ_j)/s`, `s = Σ_{|m| ≤ N} ξ_m`. -/
def wOf (N : ℕ) (ξ : ℤ → ℝ) (n : ℕ) : ℝ := -((n : ℝ) * ξ n) / sN N ξ

/-- **W2 (named Prop).** The window weights are nonincreasing on `1..N`. -/
def WindowW2 (N : ℕ) (ξ : ℤ → ℝ) : Prop :=
  ∀ j : ℕ, 1 ≤ j → j + 1 ≤ N → wOf N ξ (j + 1) ≤ wOf N ξ j

/-- **W3 (named Prop).** The window weights are convex on `1..N`. -/
def WindowW3 (N : ℕ) (ξ : ℤ → ℝ) : Prop :=
  ∀ j : ℕ, 1 ≤ j → j + 2 ≤ N → 0 ≤ wOf N ξ j - 2 * wOf N ξ (j + 1) + wOf N ξ (j + 2)

/-- **Lemma A of EVERYN_REPORT.md (named Prop).** `|b_n − 1/4| ≤ C_b/n` for every `n ≥ 1`, `C_b ≥ 0`,
`1/4 − (5/2) C_b > 0`. -/
def LemmaA (Cb : ℝ) (b : ℤ → ℝ) : Prop :=
  0 ≤ Cb ∧ 0 < 1 / 4 - 5 / 2 * Cb ∧ ∀ n : ℤ, 1 ≤ n → |b n - 1 / 4| ≤ Cb / n

/-! ## Index bridge `ℤ ↔ ℕ` -/

theorem sum_pos_eq (N : ℕ) (f : ℤ → ℝ) : ∑ j ∈ pos N, f j = ∑ n ∈ Finset.Icc 1 N, f n := by
  induction N with
  | zero => simp [pos]
  | succ N ih =>
    rw [pos_succ, Finset.sum_insert (by simp [pos]), Finset.sum_Icc_succ_top (by omega), ih]
    push_cast; ring

lemma mem_pos_of_mem {N j : ℕ} (hj : j ∈ Finset.Icc 1 N) : (j : ℤ) ∈ pos N := by
  simp only [Finset.mem_Icc] at hj; simp only [pos, Finset.mem_Icc]; omega

/-! ## K2b gives the end coefficients -/

/-- **From Theorem K2b to `EndCoeffs`.** Under the hypotheses of `window_sign`: `s > 0`, W1 (`w_j > 0` on `1..N`), and
`EndCoeffs N (endA ξ) (wOf N ξ) s`. -/
theorem endCoeffs_of_window {N : ℕ} {a b ξ : ℤ → ℝ} {μ : ℝ}
    (hb : ∀ i ∈ idx N, b (-i) = -b i) (hξ : ∀ i ∈ idx N, ξ (-i) = ξ i)
    (heig : ∀ i ∈ idx N, qapply N a b ξ i = μ * ξ i)
    (hne : ∃ i ∈ idx N, ξ i ≠ 0) (h0 : 0 ≤ ξ 0)
    (H1 : ∀ j : ℤ, 1 ≤ j → j + 1 ≤ N → b (j + 1) / ((j : ℝ) + 1) < b j / j)
    (H2 : ∀ j ∈ pos N, 0 < b j) (H3 : OddPD N a b μ) :
    0 < sN N ξ ∧ (∀ j ∈ Finset.Icc 1 N, 0 < wOf N ξ j) ∧ EndCoeffs N (endA ξ) (wOf N ξ) (sN N ξ) := by
  obtain ⟨hs, -, -, -, -, hw, hβ⟩ := window_sign hb hξ heig hne h0 H1 H2 H3
  have hs0 : sN N ξ ≠ 0 := hs.ne'
  refine ⟨hs, fun j hj => ?_, ⟨?_, fun j hj => ?_⟩⟩
  · have := (hw _ (mem_pos_of_mem hj)).1
    simpa [wOf] using this
  · -- a_0 = ξ_0/2 = s (1/2 + Σ w_j/j)
    have e : ∑ j ∈ pos N, (-((j : ℝ) * ξ j) / sN N ξ) / (j : ℝ) =
        ∑ n ∈ Finset.Icc 1 N, wOf N ξ n / (n : ℝ) := by
      rw [sum_pos_eq N (fun j : ℤ => (-((j : ℝ) * ξ j) / sN N ξ) / (j : ℝ))]
      refine Finset.sum_congr rfl fun n _ => ?_
      simp [wOf]
    rw [e] at hβ
    rw [endA_zero]
    linarith
  · have hj0 : j ≠ 0 := by simp only [Finset.mem_Icc] at hj; omega
    have hjr : (j : ℝ) ≠ 0 := by exact_mod_cast hj0
    rw [endA_of_ne ξ hj0]
    simp only [wOf]
    congr 1
    field_simp

/-! ## `k` antitone at x = 2, every `N` -/

/-- **`k = h ⋆ h` decreases at rate `≥ s²/4` on `[0, L]`**, for every `N ≥ 1`, under H1–H3, W2, W3. -/
theorem autocorr_antitone_x2 {L : ℝ} (hL : 0 < L) {N : ℕ} (hN : 1 ≤ N) {a b ξ : ℤ → ℝ} {μ : ℝ}
    (hb : ∀ i ∈ idx N, b (-i) = -b i) (hξ : ∀ i ∈ idx N, ξ (-i) = ξ i)
    (heig : ∀ i ∈ idx N, qapply N a b ξ i = μ * ξ i)
    (hne : ∃ i ∈ idx N, ξ i ≠ 0) (h0 : 0 ≤ ξ 0)
    (H1 : ∀ j : ℤ, 1 ≤ j → j + 1 ≤ N → b (j + 1) / ((j : ℝ) + 1) < b j / j)
    (H2 : ∀ j ∈ pos N, 0 < b j) (H3 : OddPD N a b μ) (W2 : WindowW2 N ξ) (W3 : WindowW3 N ξ)
    {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ L) :
    autocorr (cut L (cosPoly L N (endA ξ))) v ≤
      autocorr (cut L (cosPoly L N (endA ξ))) u - sN N ξ ^ 2 / 4 * (v - u) := by
  obtain ⟨-, W1, hE⟩ := endCoeffs_of_window hb hξ heig hne h0 H1 H2 H3
  exact autocorr_decr hL hN hE W1 W2 W3 hu huv hv

/-! ## Chain step L1 with the sine-integral hypothesis -/

/-- `SineForm.weighted_sum_neg` with `0 < ∫_0^L k(u) sin(t u) du` as the hypothesis: that positivity is the only thing
`weighted_sum_neg` uses `SymmDecreasing` and `h(0) ≠ 0` for. -/
theorem weighted_sum_neg_of_sin_pos {L t : ℝ} (hL : 0 < L) (ht : 0 < t) {N : ℕ} {a : ℕ → ℝ}
    (hlat : sin (t * (L / 2)) ≠ 0)
    (hF : ∫ y in (-(L / 2))..(L / 2), cosPoly L N a y * cos (t * y) = 0)
    (hpos : 0 < ∫ u in (0 : ℝ)..L, autocorr (cut L (cosPoly L N a)) u * sin (t * u)) :
    ∑ n ∈ range (N + 1), wt L n * (a n ^ 2 / (cc L n ^ 2 - t ^ 2)) < 0 := by
  have hoff : ∀ n ∈ range (N + 1), cc L n ^ 2 - t ^ 2 ≠ 0 :=
    fun n _ => off_of_sin_ne hL ht hlat n
  have hS : ∑ n ∈ range (N + 1), (-1 : ℝ) ^ n * bco L t a n = 0 := by
    rw [integral_cosPoly_mul_cos hL ht hoff] at hF
    have : 2 * t * sin (t * (L / 2)) ≠ 0 := mul_ne_zero (by positivity) hlat
    exact (mul_eq_zero.1 hF).resolve_left (neg_ne_zero.2 this)
  have hc : Continuous (cosPoly L N a) := continuous_cosPoly L N a
  have hsum : ∑ n ∈ range (N + 1), wt L n * (a n ^ 2 / (cc L n ^ 2 - t ^ 2)) =
      ∫ y in (-(L / 2))..(L / 2), cosPoly L N a y * cosPoly L N (bco L t a) y := by
    rw [integral_cosPoly_mul hL]
    refine sum_congr rfl fun n _ => ?_
    unfold bco; ring
  have hg : ∫ y in (-(L / 2))..(L / 2), cosPoly L N a y * cosPoly L N (bco L t a) y =
      -(1 / t) * ∫ u in (0 : ℝ)..L, autocorr (cut L (cosPoly L N a)) u * sin (t * u) := by
    simp_rw [cosPoly_bco_eq_vc hL ht hoff hS]
    rw [← integral_mul_vc hL hc, ← intervalIntegral.integral_const_mul]
    congr 1; funext y; ring
  rw [hsum, hg]
  have : 0 < 1 / t := by positivity
  nlinarith

/-! ## The end-to-end theorem -/

/-- **The x = 2 chain, every `N ≥ 1`.** Under H1–H3 (Theorem K2b's hypotheses) and the named Props W2, W3: at every
`t > 0` off the lattice (`sin(tL/2) ≠ 0`) with `F(t) = ∫_{−L/2}^{L/2} h(y) cos(ty) dy = 0`,
`Σ_n wt_n a_n²/(c_n² − t²) < 0` for `a = endA ξ`. -/
theorem weighted_sum_neg_everyN {L t : ℝ} (hL : 0 < L) (ht : 0 < t) {N : ℕ} (hN : 1 ≤ N) {a b ξ : ℤ → ℝ} {μ : ℝ}
    (hb : ∀ i ∈ idx N, b (-i) = -b i) (hξ : ∀ i ∈ idx N, ξ (-i) = ξ i)
    (heig : ∀ i ∈ idx N, qapply N a b ξ i = μ * ξ i)
    (hne : ∃ i ∈ idx N, ξ i ≠ 0) (h0 : 0 ≤ ξ 0)
    (H1 : ∀ j : ℤ, 1 ≤ j → j + 1 ≤ N → b (j + 1) / ((j : ℝ) + 1) < b j / j)
    (H2 : ∀ j ∈ pos N, 0 < b j) (H3 : OddPD N a b μ) (W2 : WindowW2 N ξ) (W3 : WindowW3 N ξ)
    (hlat : sin (t * (L / 2)) ≠ 0)
    (hF : ∫ y in (-(L / 2))..(L / 2), cosPoly L N (endA ξ) y * cos (t * y) = 0) :
    ∑ n ∈ range (N + 1), wt L n * (endA ξ n ^ 2 / (cc L n ^ 2 - t ^ 2)) < 0 := by
  obtain ⟨hs, W1, hE⟩ := endCoeffs_of_window hb hξ heig hne h0 H1 H2 H3
  exact weighted_sum_neg_of_sin_pos hL ht hlat hF
    (integral_autocorr_sin_pos_of_W hL ht hN hs.ne' hE W1 W2 W3)

/-- `I(t) = Σ_{|m| ≤ N} ξ_m² / ((2π m/L)² − t²)`. -/
def Isum (L t : ℝ) (N : ℕ) (ξ : ℤ → ℝ) : ℝ :=
  ∑ m ∈ idx N, ξ m ^ 2 / ((2 * π * m / L) ^ 2 - t ^ 2)

/-- For even `ξ`, `Σ_n wt_n a_n²/(c_n² − t²) = (L/4) I(t)`. -/
theorem weighted_sum_eq_Isum (L t : ℝ) (N : ℕ) {ξ : ℤ → ℝ} (hξ : ∀ i ∈ idx N, ξ (-i) = ξ i) :
    ∑ n ∈ range (N + 1), wt L n * (endA ξ n ^ 2 / (cc L n ^ 2 - t ^ 2)) = L / 4 * Isum L t N ξ := by
  unfold Isum
  rw [sum_idx_split, AutocorrSplit.sum_range_succ_Icc, sum_pos_eq N, mul_add, Finset.mul_sum]
  congr 1
  · simp only [wt, endA_zero, cc]; push_cast; ring
  · refine Finset.sum_congr rfl fun n hn => ?_
    have hn0 : n ≠ 0 := by simp only [Finset.mem_Icc] at hn; omega
    have hmem : ((n : ℤ)) ∈ idx N := by simp only [idx, Finset.mem_Icc] at hn ⊢; omega
    rw [hξ _ hmem, endA_of_ne ξ hn0]
    have hsq : (2 * π * ((-(n : ℤ) : ℤ) : ℝ) / L) ^ 2 = (2 * π * ((n : ℤ) : ℝ) / L) ^ 2 := by push_cast; ring
    have hpow : ((-1 : ℝ) ^ n) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    rw [hsq, mul_pow, hpow]
    simp only [wt, hn0, ite_false, cc]
    push_cast
    ring

/-- **The x = 2 chain, every `N ≥ 1`, in CvS's coordinates:** `I(t) = Σ_{|m| ≤ N} ξ_m²/((2πm/L)² − t²) < 0`. -/
theorem I_neg_everyN {L t : ℝ} (hL : 0 < L) (ht : 0 < t) {N : ℕ} (hN : 1 ≤ N) {a b ξ : ℤ → ℝ} {μ : ℝ}
    (hb : ∀ i ∈ idx N, b (-i) = -b i) (hξ : ∀ i ∈ idx N, ξ (-i) = ξ i)
    (heig : ∀ i ∈ idx N, qapply N a b ξ i = μ * ξ i)
    (hne : ∃ i ∈ idx N, ξ i ≠ 0) (h0 : 0 ≤ ξ 0)
    (H1 : ∀ j : ℤ, 1 ≤ j → j + 1 ≤ N → b (j + 1) / ((j : ℝ) + 1) < b j / j)
    (H2 : ∀ j ∈ pos N, 0 < b j) (H3 : OddPD N a b μ) (W2 : WindowW2 N ξ) (W3 : WindowW3 N ξ)
    (hlat : sin (t * (L / 2)) ≠ 0)
    (hF : ∫ y in (-(L / 2))..(L / 2), cosPoly L N (endA ξ) y * cos (t * y) = 0) :
    Isum L t N ξ < 0 := by
  have h := weighted_sum_neg_everyN hL ht hN hb hξ heig hne h0 H1 H2 H3 W2 W3 hlat hF
  rw [weighted_sum_eq_Isum L t N hξ] at h
  have : 0 < L / 4 := by positivity
  by_contra hc
  push Not at hc
  nlinarith

/-- `I_neg_everyN` with H1 and H2 from the named Prop `LemmaA`. -/
theorem I_neg_everyN_lemmaA {L t : ℝ} (hL : 0 < L) (ht : 0 < t) {N : ℕ} (hN : 1 ≤ N) {a b ξ : ℤ → ℝ} {μ Cb : ℝ}
    (hb : ∀ i ∈ idx N, b (-i) = -b i) (hξ : ∀ i ∈ idx N, ξ (-i) = ξ i)
    (heig : ∀ i ∈ idx N, qapply N a b ξ i = μ * ξ i)
    (hne : ∃ i ∈ idx N, ξ i ≠ 0) (h0 : 0 ≤ ξ 0)
    (hA : LemmaA Cb b) (H3 : OddPD N a b μ) (W2 : WindowW2 N ξ) (W3 : WindowW3 N ξ)
    (hlat : sin (t * (L / 2)) ≠ 0)
    (hF : ∫ y in (-(L / 2))..(L / 2), cosPoly L N (endA ξ) y * cos (t * y) = 0) :
    Isum L t N ξ < 0 := by
  obtain ⟨hC, hm, hA⟩ := hA
  have H1 := H1_of_lemmaA hm hA
  have H2 := H2_of_lemmaA hC (by linarith) hA
  exact I_neg_everyN hL ht hN hb hξ heig hne h0 (fun j hj _ => H1 j hj)
    (fun j hj => H2 j (Finset.mem_Icc.mp hj).1) H3 W2 W3 hlat hF

/-- `I_neg_everyN_lemmaA` for a CvS ground state (`GroundState`: `Q ≥ 0`, `ker Q = ℝ ξ`, so `μ = 0`). -/
theorem I_neg_everyN_ground {L t : ℝ} (hL : 0 < L) (ht : 0 < t) {N : ℕ} (hN : 1 ≤ N) {a b ξ : ℤ → ℝ} {Cb : ℝ}
    (hG : GroundState N a b ξ) (h0 : 0 ≤ ξ 0)
    (hA : LemmaA Cb b) (H3 : OddPD N a b 0) (W2 : WindowW2 N ξ) (W3 : WindowW3 N ξ)
    (hlat : sin (t * (L / 2)) ≠ 0)
    (hF : ∫ y in (-(L / 2))..(L / 2), cosPoly L N (endA ξ) y * cos (t * y) = 0) :
    Isum L t N ξ < 0 := by
  have heig : ∀ i ∈ idx N, qapply N a b ξ i = 0 * ξ i := by
    intro i hi
    rw [zero_mul]
    exact (hG.ker_iff ξ).mpr ⟨1, fun j _ => (one_mul _).symm⟩ i hi
  exact I_neg_everyN_lemmaA hL ht hN hG.b_odd hG.even heig hG.ne_zero h0 hA H3 W2 W3 hlat hF

/-! ## Non-vacuity -/

/-- The hypotheses of `I_neg_everyN` hold together: `N = 1`, `a_0 = 1/2`, `a_{±1} = 3`, `b(n) = n`,
`ξ = (−1, 4, −1)`, `μ = 0` (the matrix of `window_sign_hyps_satisfiable`), `L = 2π`, `t = √2`: then
`h(y) = 2 + cos y` and `F(√2) = 0` (as in `weighted_sum_neg_hyps_satisfiable`). W2, W3 are vacuous at `N = 1`. -/
theorem everyN_hyps_satisfiable :
    ∃ (L t : ℝ) (N : ℕ) (a b ξ : ℤ → ℝ) (μ : ℝ), 0 < L ∧ 0 < t ∧ 1 ≤ N ∧
      (∀ i ∈ idx N, b (-i) = -b i) ∧ (∀ i ∈ idx N, ξ (-i) = ξ i) ∧
      (∀ i ∈ idx N, qapply N a b ξ i = μ * ξ i) ∧ (∃ i ∈ idx N, ξ i ≠ 0) ∧ 0 ≤ ξ 0 ∧
      (∀ j : ℤ, 1 ≤ j → j + 1 ≤ N → b (j + 1) / ((j : ℝ) + 1) < b j / j) ∧
      (∀ j ∈ pos N, 0 < b j) ∧ OddPD N a b μ ∧ WindowW2 N ξ ∧ WindowW3 N ξ ∧
      sin (t * (L / 2)) ≠ 0 ∧ (∫ y in (-(L / 2))..(L / 2), cosPoly L N (endA ξ) y * cos (t * y)) = 0 := by
  refine ⟨2 * π, √2, 1, fun n => if n = 0 then 1 / 2 else 3, fun n => n, fun n => if n = 0 then 4 else -1, 0,
    by positivity, by positivity, le_rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun j hj hN => by omega,
    fun j hj hN => by omega, ?_, ?_⟩
  · intro i _; push_cast; ring
  · intro i _; simp
  · intro i hi
    have : idx 1 = {-1, 0, 1} := by decide
    rw [this] at hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    unfold qapply cvsMatrix
    rw [this]
    rcases hi with rfl | rfl | rfl <;> norm_num [Finset.sum_insert, Finset.sum_singleton]
  · exact ⟨0, by simp [idx], by norm_num⟩
  · norm_num
  · intro j hj hN; push_cast at hN; omega
  · intro j hj; simp only [pos, Finset.mem_Icc] at hj; push_cast at hj ⊢; exact_mod_cast (by omega : (0 : ℤ) < j)
  · intro x hx
    have hp : pos 1 = {1} := by decide
    rw [hp] at hx ⊢
    simp only [Finset.mem_singleton, exists_eq_left] at hx
    simp only [Finset.sum_singleton, oddM, cvsMatrix]
    norm_num
    have := mul_self_pos.mpr hx
    linarith
  · have e : √2 * (2 * π / 2) = (√2 * π - π) + π := by ring
    have hs2 : (1 : ℝ) < √2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
    have hs2' : √2 < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    rw [e, sin_add_pi]
    have := sin_pos_of_pos_of_lt_pi (x := √2 * π - π) (by nlinarith [pi_pos]) (by nlinarith [pi_pos])
    exact neg_ne_zero.2 this.ne'
  · have hL' : (0 : ℝ) < 2 * π := by positivity
    have ht' : (0 : ℝ) < √2 := by positivity
    have hs2 : (1 : ℝ) < √2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
    have hs2' : √2 < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    have hlat' : sin (√2 * (2 * π / 2)) ≠ 0 := by
      have e : √2 * (2 * π / 2) = (√2 * π - π) + π := by ring
      rw [e, sin_add_pi]
      have := sin_pos_of_pos_of_lt_pi (x := √2 * π - π) (by nlinarith [pi_pos]) (by nlinarith [pi_pos])
      exact neg_ne_zero.2 this.ne'
    have hcc : ∀ n : ℕ, cc (2 * π) n = n := fun n => by unfold cc; field_simp
    rw [integral_cosPoly_mul_cos hL' ht' (fun n _ => off_of_sin_ne hL' ht' hlat' n)]
    have : ∑ n ∈ range (1 + 1), (-1 : ℝ) ^ n * bco (2 * π) √2 (endA fun n : ℤ => if n = 0 then (4 : ℝ) else -1) n
        = 0 := by
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, bco, hcc, endA]
      norm_num
    rw [this, mul_zero]

end ConnesCvS.EveryNX2
