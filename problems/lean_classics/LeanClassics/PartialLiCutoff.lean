import LeanClassics.PartialLiQRH
import LeanClassics.PartialLiSharpNumeric

/-!
# Partial Li with a general positivity cutoff, and cells that keep e^{x(b)}

Critic path P3, rung R1 (P2a + path 7;).
Nothing here changes an existing declaration; every theorem is new, beside the one it generalises.

* `cos_le_taylor8`: cos x ≤ 1 − x²/2 + x⁴/24 − x⁶/720 + x⁸/40320 for x ≥ 0 (seven derivative steps from sin x ≤ x).
* `one_sub_cos_ge_k`: for c² ≤ 10 and k ≤ 1/2 − c²/24 + c⁴/720 − c⁶/40320, k·x² ≤ 1 − cos x on [0, c]. This replaces
  Jordan's 2x²/π² ≤ 1 − cos x on [0, π] (`one_sub_cos_ge`), whose product k·c = 2/π is below the k·c ≈ 0.7241 of
  c = 2.3243 (Fabbian 2026 uses the same trick with c ≈ 2.3311).
* `posTc`, `pair_ge_kappa_c`, `liCoeff_pos_of_RH_upTo_genKc`: `posT`, `pair_ge_kappa`, `liCoeff_pos_of_RH_upTo_genK`
  with (π, 2/π²) replaced by (c, k): the cutoff hypothesis is nY/(Y² − 1/4) ≤ c and the criterion's right side is
  N²·(2k·Y²/(1 + Y²)·S2). At k = 2/π², c = π it is the old criterion term for term.
* `integral_cell_le_sharp`, `cell_num_sharp`: `integral_cell_le`, `cell_num` keeping the factor e^{x(a)} − e^{x(b)}
  that `integral_cell_le` drops to e^{x(a)} (critic path 7: with the drop, finer cells got worse).
-/

open Real MeasureTheory intervalIntegral Set Filter Topology

noncomputable section

namespace LeanClassics.PartialLi

open LeanClassics.Li LeanClassics.ZeroSum

/-! ### The Taylor bound for cos -/

/-- A function vanishing at 0 with nonnegative derivative on [0, ∞) is nonnegative there. -/
lemma nonneg_of_hasDerivAt {f f' : ℝ → ℝ} (hf : ∀ x, HasDerivAt f (f' x) x) (h0 : f 0 = 0)
    (hd : ∀ x, 0 ≤ x → 0 ≤ f' x) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ f x := by
  have hmono : MonotoneOn f (Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact fun y _ => (hf y).continuousAt.continuousWithinAt
    · exact fun y _ => (hf y).differentiableAt.differentiableWithinAt
    · intro y hy
      rw [interior_Ici] at hy
      rw [(hf y).deriv]
      exact hd y (le_of_lt hy)
  have := hmono (mem_Ici.2 le_rfl) (mem_Ici.2 hx) hx
  linarith

lemma sin_ge_taylor3 {x : ℝ} (hx : 0 ≤ x) : x - x ^ 3 / 6 ≤ Real.sin x := by
  have h := nonneg_of_hasDerivAt (f := fun x => Real.sin x - x + x ^ 3 / 6)
    (f' := fun x => Real.cos x - 1 + x ^ 2 / 2)
    (fun x => by
      have := ((Real.hasDerivAt_sin x).sub (hasDerivAt_id x)).add ((hasDerivAt_pow 3 x).div_const 6)
      refine this.congr_deriv ?_
      push_cast; ring)
    (by simp)
    (fun x _ => by have := Real.one_sub_sq_div_two_le_cos (x := x); linarith) hx
  linarith

lemma cos_le_taylor4 {x : ℝ} (hx : 0 ≤ x) : Real.cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24 := by
  have h := nonneg_of_hasDerivAt (f := fun x => 1 - x ^ 2 / 2 + x ^ 4 / 24 - Real.cos x)
    (f' := fun x => -x + x ^ 3 / 6 + Real.sin x)
    (fun x => by
      have := ((((hasDerivAt_const x (1 : ℝ)).sub ((hasDerivAt_pow 2 x).div_const 2)).add
        ((hasDerivAt_pow 4 x).div_const 24)).sub (Real.hasDerivAt_cos x))
      refine this.congr_deriv ?_
      push_cast; ring)
    (by simp)
    (fun x hx => by have := sin_ge_taylor3 hx; linarith) hx
  linarith

lemma sin_le_taylor5 {x : ℝ} (hx : 0 ≤ x) : Real.sin x ≤ x - x ^ 3 / 6 + x ^ 5 / 120 := by
  have h := nonneg_of_hasDerivAt (f := fun x => x - x ^ 3 / 6 + x ^ 5 / 120 - Real.sin x)
    (f' := fun x => 1 - x ^ 2 / 2 + x ^ 4 / 24 - Real.cos x)
    (fun x => by
      have := ((((hasDerivAt_id x).sub ((hasDerivAt_pow 3 x).div_const 6)).add
        ((hasDerivAt_pow 5 x).div_const 120)).sub (Real.hasDerivAt_sin x))
      refine this.congr_deriv ?_
      push_cast; ring)
    (by simp)
    (fun x hx => by have := cos_le_taylor4 hx; linarith) hx
  linarith

lemma cos_ge_taylor6 {x : ℝ} (hx : 0 ≤ x) :
    1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 ≤ Real.cos x := by
  have h := nonneg_of_hasDerivAt (f := fun x => Real.cos x - 1 + x ^ 2 / 2 - x ^ 4 / 24 + x ^ 6 / 720)
    (f' := fun x => -Real.sin x + x - x ^ 3 / 6 + x ^ 5 / 120)
    (fun x => by
      have := (((((Real.hasDerivAt_cos x).sub (hasDerivAt_const x (1 : ℝ))).add
        ((hasDerivAt_pow 2 x).div_const 2)).sub ((hasDerivAt_pow 4 x).div_const 24)).add
        ((hasDerivAt_pow 6 x).div_const 720))
      refine this.congr_deriv ?_
      push_cast; ring)
    (by simp)
    (fun x hx => by have := sin_le_taylor5 hx; linarith) hx
  linarith

lemma sin_ge_taylor7 {x : ℝ} (hx : 0 ≤ x) :
    x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040 ≤ Real.sin x := by
  have h := nonneg_of_hasDerivAt (f := fun x => Real.sin x - x + x ^ 3 / 6 - x ^ 5 / 120 + x ^ 7 / 5040)
    (f' := fun x => Real.cos x - 1 + x ^ 2 / 2 - x ^ 4 / 24 + x ^ 6 / 720)
    (fun x => by
      have := (((((Real.hasDerivAt_sin x).sub (hasDerivAt_id x)).add
        ((hasDerivAt_pow 3 x).div_const 6)).sub ((hasDerivAt_pow 5 x).div_const 120)).add
        ((hasDerivAt_pow 7 x).div_const 5040))
      refine this.congr_deriv ?_
      push_cast; ring)
    (by simp)
    (fun x hx => by have := cos_ge_taylor6 hx; linarith) hx
  linarith

/-- cos x ≤ 1 − x²/2 + x⁴/24 − x⁶/720 + x⁸/40320 for x ≥ 0. -/
theorem cos_le_taylor8 {x : ℝ} (hx : 0 ≤ x) :
    Real.cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 + x ^ 8 / 40320 := by
  have h := nonneg_of_hasDerivAt
    (f := fun x => 1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 + x ^ 8 / 40320 - Real.cos x)
    (f' := fun x => -x + x ^ 3 / 6 - x ^ 5 / 120 + x ^ 7 / 5040 + Real.sin x)
    (fun x => by
      have := ((((((hasDerivAt_const x (1 : ℝ)).sub ((hasDerivAt_pow 2 x).div_const 2)).add
        ((hasDerivAt_pow 4 x).div_const 24)).sub ((hasDerivAt_pow 6 x).div_const 720)).add
        ((hasDerivAt_pow 8 x).div_const 40320)).sub (Real.hasDerivAt_cos x))
      refine this.congr_deriv ?_
      push_cast; ring)
    (by simp)
    (fun x hx => by have := sin_ge_taylor7 hx; linarith) hx
  linarith

/-- **The cutoff inequality.** For c² ≤ 10 and k ≤ 1/2 − c²/24 + c⁴/720 − c⁶/40320: k·x² ≤ 1 − cos x on [0, c]. -/
theorem one_sub_cos_ge_k {c k x : ℝ} (hc : c ^ 2 ≤ 10)
    (hk : k ≤ 1 / 2 - c ^ 2 / 24 + c ^ 4 / 720 - c ^ 6 / 40320) (h0 : 0 ≤ x) (hx : x ≤ c) :
    k * x ^ 2 ≤ 1 - Real.cos x := by
  have hT := cos_le_taylor8 h0
  set y := x ^ 2 with hy
  set z := c ^ 2 with hz
  have hy0 : 0 ≤ y := by positivity
  have hyz : y ≤ z := pow_le_pow_left₀ h0 hx 2
  have hfac : 0 ≤ 1 / 24 - (y + z) / 720 + (y ^ 2 + y * z + z ^ 2) / 40320 := by
    have : 0 ≤ (y ^ 2 + y * z + z ^ 2) / 40320 := by
      have : 0 ≤ z := hy0.trans hyz
      positivity
    linarith
  have hP : 1 / 2 - z / 24 + z ^ 2 / 720 - z ^ 3 / 40320 ≤ 1 / 2 - y / 24 + y ^ 2 / 720 - y ^ 3 / 40320 := by
    have e : (1 / 2 - y / 24 + y ^ 2 / 720 - y ^ 3 / 40320) - (1 / 2 - z / 24 + z ^ 2 / 720 - z ^ 3 / 40320) =
        (z - y) * (1 / 24 - (y + z) / 720 + (y ^ 2 + y * z + z ^ 2) / 40320) := by ring
    nlinarith [mul_nonneg (sub_nonneg.2 hyz) hfac]
  have hk' : k ≤ 1 / 2 - y / 24 + y ^ 2 / 720 - y ^ 3 / 40320 := by
    have e : c ^ 4 = z ^ 2 := by rw [hz]; ring
    have e' : c ^ 6 = z ^ 3 := by rw [hz]; ring
    rw [e, e'] at hk
    linarith
  have hm := mul_le_mul_of_nonneg_right hk' hy0
  have e : (1 / 2 - y / 24 + y ^ 2 / 720 - y ^ 3 / 40320) * y =
      x ^ 2 / 2 - x ^ 4 / 24 + x ^ 6 / 720 - x ^ 8 / 40320 := by rw [hy]; ring
  rw [e] at hm
  linarith

/-! ### The positivity term with cutoff c and constant k -/

lemma pos_le_of_im_pos_c {ρ : ℂ} (hre0 : 0 ≤ ρ.re) (hre1 : ρ.re ≤ 1) {n : ℕ} {Y c k : ℝ} (hY : 1 ≤ Y)
    (hc : c ^ 2 ≤ 10) (hk : k ≤ 1 / 2 - c ^ 2 / 24 + c ^ 4 / 720 - c ^ 6 / 40320) (hk0 : 0 ≤ k)
    (hYn : n * Y / (Y ^ 2 - 1 / 4) ≤ c) (hγ : Y < ρ.im) :
    2 * k * (n : ℝ) ^ 2 * (Y ^ 2 / (1 + Y ^ 2)) / ρ.im ^ 2 ≤
      2 * (1 - Real.cos (n * Complex.arg (1 - 1 / ρ))) := by
  have him : 1 ≤ ρ.im := by linarith
  set θ := Complex.arg (1 - 1 / ρ)
  have hθ0 : 0 ≤ θ := (Real.arctan_nonneg.2 (by positivity)).trans (arctan_le_arg_w hre0 hre1 him)
  have hθ1 : θ ≤ ρ.im / (ρ.im ^ 2 - 1 / 4) := arg_w_le hre0 hre1 him
  have hnθ : (n : ℝ) * θ ≤ c := by
    calc (n : ℝ) * θ ≤ n * (ρ.im / (ρ.im ^ 2 - 1 / 4)) :=
          mul_le_mul_of_nonneg_left hθ1 (Nat.cast_nonneg n)
      _ ≤ n * (Y / (Y ^ 2 - 1 / 4)) :=
          mul_le_mul_of_nonneg_left (ratio_anti hY hγ.le) (Nat.cast_nonneg n)
      _ = n * Y / (Y ^ 2 - 1 / 4) := by ring
      _ ≤ c := hYn
  have hcos := one_sub_cos_ge_k hc hk (mul_nonneg (Nat.cast_nonneg n) hθ0) hnθ
  have hθsq := arg_w_sq_ge hre0 hre1 him
  have hg2 : 0 < ρ.im ^ 2 := by positivity
  have hc' : Y ^ 2 / (1 + Y ^ 2) / ρ.im ^ 2 ≤ 1 / (1 + ρ.im ^ 2) := by
    rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [pow_le_pow_left₀ (by linarith) hγ.le 2]
  calc 2 * k * (n : ℝ) ^ 2 * (Y ^ 2 / (1 + Y ^ 2)) / ρ.im ^ 2
      = 2 * k * (n : ℝ) ^ 2 * (Y ^ 2 / (1 + Y ^ 2) / ρ.im ^ 2) := by ring
    _ ≤ 2 * k * (n : ℝ) ^ 2 * (1 / (1 + ρ.im ^ 2)) :=
        mul_le_mul_of_nonneg_left hc' (by positivity)
    _ ≤ 2 * k * (n : ℝ) ^ 2 * θ ^ 2 := mul_le_mul_of_nonneg_left hθsq (by positivity)
    _ = 2 * (k * ((n : ℝ) * θ) ^ 2) := by ring
    _ ≤ 2 * (1 - Real.cos (n * θ)) := by linarith

/-- Positivity from one high zero with cutoff c, either sign of γ. -/
theorem pos_le_c {ρ : ℂ} (hre0 : 0 ≤ ρ.re) (hre1 : ρ.re ≤ 1) {n : ℕ} {Y c k : ℝ} (hY : 1 ≤ Y)
    (hc : c ^ 2 ≤ 10) (hk : k ≤ 1 / 2 - c ^ 2 / 24 + c ^ 4 / 720 - c ^ 6 / 40320) (hk0 : 0 ≤ k)
    (hYn : n * Y / (Y ^ 2 - 1 / 4) ≤ c) (hγ : Y < |ρ.im|) :
    2 * k * (n : ℝ) ^ 2 * (Y ^ 2 / (1 + Y ^ 2)) / ρ.im ^ 2 ≤
      2 * (1 - Real.cos (n * Complex.arg (1 - 1 / ρ))) := by
  rcases le_or_gt 0 ρ.im with h | h
  · rw [abs_of_nonneg h] at hγ; exact pos_le_of_im_pos_c hre0 hre1 hY hc hk hk0 hYn hγ
  · rw [abs_of_neg h] at hγ
    have hc' := pos_le_of_im_pos_c (ρ := (starRingEnd ℂ) ρ) (by simpa using hre0) (by simpa using hre1) hY hc
      hk hk0 hYn (by simpa using hγ)
    have him : ρ.im ≠ 0 := h.ne
    rw [cos_arg_w_conj him] at hc'
    simpa using hc'

/-- The positivity term of one zero with constant k (`posT` is k = 2/π²). -/
def posTc (k : ℝ) (n : ℕ) (Y : ℝ) (ρ : ℂ) : ℝ :=
  if Y < |ρ.im| then 2 * k * (n : ℝ) ^ 2 * (Y ^ 2 / (1 + Y ^ 2)) / ρ.im ^ 2 else 0

/-- Per-zero lower bound with κ and cutoff c: pair n ρ ≥ posTc − (n/N)²·lossK. -/
theorem pair_ge_kappa_c {ρ : ℂ} (hre0 : 0 < ρ.re) (hre1 : ρ.re < 1) {n N : ℕ} (hnN : n ≤ N) (hN : 0 < N)
    {Y T c k : ℝ} (hY : 1 ≤ Y) (hc : c ^ 2 ≤ 10) (hk : k ≤ 1 / 2 - c ^ 2 / 24 + c ^ 4 / 720 - c ^ 6 / 40320)
    (hk0 : 0 ≤ k) (hYn : n * Y / (Y ^ 2 - 1 / 4) ≤ c) (hT : 0 < T)
    (hRH : |ρ.im| ≤ T → ρ.re = 1 / 2) {κ : ℝ} (hκ0 : 0 ≤ κ) (hκ : |2 * ρ.re - 1| ≤ κ) :
    posTc k n Y ρ - ((n : ℝ) / N) ^ 2 * lossK κ N T ρ ≤ pair n ρ := by
  have h0 : ρ ≠ 0 := fun h => by rw [h] at hre0; simp at hre0
  have h1 : ρ ≠ 1 := fun h => by rw [h] at hre1; simp at hre1
  have hw0 : 1 - 1 / ρ ≠ 0 := by
    intro h; apply h1
    have : (1 : ℂ) = 1 / ρ := by linear_combination h
    field_simp at this; exact this
  have hpl := pair_lower_polar hw0 n
  rw [← w_refl h0 h1] at hpl
  have hpos : posTc k n Y ρ ≤ 2 * (1 - Real.cos (n * Complex.arg (1 - 1 / ρ))) := by
    unfold posTc; split_ifs with hγ
    · exact pos_le_c hre0.le hre1.le hY hc hk hk0 hYn hγ
    · have := Real.cos_le_one (n * Complex.arg (1 - 1 / ρ)); linarith
  have hloss : ‖1 - 1 / ρ‖ ^ n + (‖1 - 1 / ρ‖ ^ n)⁻¹ - 2 ≤ ((n : ℝ) / N) ^ 2 * lossK κ N T ρ := by
    unfold lossK; split_ifs with hγ
    · exact loss_le_phi_kappa hγ hT hκ0 hκ hnN hN
    · rw [loss_eq_zero (hRH (not_lt.1 hγ)) n, mul_zero]
  unfold pair
  linarith

/-- **Partial Li with a zero-free strip and positivity cutoff c.** `liCoeff_pos_of_RH_upTo_genK` with Jordan's
(π, 2/π²) replaced by any (c, k) with c² ≤ 10, 0 ≤ k ≤ 1/2 − c²/24 + c⁴/720 − c⁶/40320: the cutoff hypothesis is
NY/(Y² − 1/4) ≤ c and the criterion's right side N²·(2k·Y²/(1 + Y²)·S2G A B Y). -/
theorem liCoeff_pos_of_RH_upTo_genKc {N : ℕ} {Y T c' B' κ c k : ℝ} (A B : ℝ) (hNpos : 0 < N) (hκ0 : 0 ≤ κ)
    (hc : c ^ 2 ≤ 10) (hk : k ≤ 1 / 2 - c ^ 2 / 24 + c ^ 4 / 720 - c ^ 6 / 40320) (hk0 : 0 ≤ k)
    (hY : Real.exp 1 ≤ Y) (hYn : N * Y / (Y ^ 2 - 1 / 4) ≤ c) (hT : 2 * Real.pi ≤ T)
    (hTY : T ≤ Y) (hTc : T ≤ c')
    (hRH : ∀ ρ : StripZero, |ρ.1.im| ≤ T → ρ.1.re = 1 / 2)
    (hQ : ∀ ρ : StripZero, |2 * ρ.1.re - 1| ≤ κ)
    (hD : ∀ t₁ t₂, T ≤ t₁ → t₁ ≤ t₂ →
      |zcount t₂ - zcount t₁ - 2 * (Mf t₂ - Mf t₁)| ≤ 2 * (EG A B t₁ + EG A B t₂))
    (hB : ∀ R, c' ≤ R → ∫ t in T..R, phi (κ * N / (2 * t ^ 2)) * ufG A t ≤ B')
    (hcrit : phi (κ * N / (2 * T ^ 2)) * (4 * EG A B T) + B' <
      (N : ℝ) ^ 2 * (2 * k * (Y ^ 2 / (1 + Y ^ 2)) * S2G A B Y))
    {n : ℕ} (hn1 : 1 ≤ n) (hn : n ≤ N) : 0 < liCoeff n := by
  have hpi := Real.pi_pos
  have hY1 : 1 ≤ Y := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hden : 0 < Y ^ 2 - 1 / 4 := by nlinarith
  have hnR : (n : ℝ) ≤ N := by exact_mod_cast hn
  have hNR : (0 : ℝ) < N := by exact_mod_cast hNpos
  have hYn' : n * Y / (Y ^ 2 - 1 / 4) ≤ c :=
    le_trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hnR (by linarith)) hden.le) hYn
  have hT0 : 0 < T := by linarith
  set h : StripZero → ℝ := fun ρ => |ρ.1.im|
  have hNf : ∀ t, Nf mult h finite_absIm_le t = zcount t := fun t => rfl
  have hup : ∀ t, T ≤ t → Nf mult h finite_absIm_le t - Nf mult h finite_absIm_le T ≤
      2 * (Mf t - Mf T + EG A B t + EG A B T) := fun t ht => by
    rw [hNf, hNf]
    have h1 := abs_le.1 (hD T t le_rfl ht)
    linarith [h1.2]
  have hlo : ∀ t, Y ≤ t → 2 * (Mf t - Mf Y - EG A B t - EG A B Y) ≤
      Nf mult h finite_absIm_le t - Nf mult h finite_absIm_le Y := fun t ht => by
    rw [hNf, hNf]
    have h1 := abs_le.1 (hD Y t hTY ht)
    linarith [h1.1]
  -- the positivity sum (as in liCoeff_pos_of_RH_upTo_genK)
  set f2 : StripZero → ℝ := fun ρ => if Y < h ρ then mult ρ * (h ρ ^ 2)⁻¹ else 0
  have hs2 : Summable f2 := by
    refine Summable.of_nonneg_of_le (fun ρ => ?_) (fun ρ => ?_) (summable_mult_div_normSq.mul_left 2)
    · simp only [f2]; split_ifs
      · have := mult_nonneg ρ; positivity
      · exact le_rfl
    · simp only [f2, h]; split_ifs with hγ
      · have hm := mult_nonneg ρ
        have hg : 1 ≤ ρ.1.im ^ 2 := by
          have := pow_le_pow_left₀ (by linarith) (hY1.trans hγ.le) 2
          rwa [one_pow, sq_abs] at this
        have hn' : Complex.normSq ρ.1 ≤ 2 * ρ.1.im ^ 2 := by
          rw [Complex.normSq_apply]
          have := ρ.2.2.1; have := ρ.2.2.2
          nlinarith
        have hn0 : 0 < Complex.normSq ρ.1 := Complex.normSq_pos.2 (ne_zero ρ)
        rw [sq_abs, mul_div_assoc', le_div_iff₀ hn0]
        calc mult ρ * (ρ.1.im ^ 2)⁻¹ * Complex.normSq ρ.1
            ≤ mult ρ * (ρ.1.im ^ 2)⁻¹ * (2 * ρ.1.im ^ 2) :=
              mul_le_mul_of_nonneg_left hn' (by positivity)
          _ = 2 * mult ρ := by
              have : ρ.1.im ≠ 0 := by intro h0; rw [h0] at hg; norm_num at hg
              field_simp
      · have := mult_nonneg ρ; have := Complex.normSq_nonneg ρ.1; positivity
  have hS2 := tsum_inv_sq_geG mult h finite_absIm_le mult_nonneg A B (by linarith : (0 : ℝ) < Y) hlo hs2
  -- the loss sum, at κN
  set fL : StripZero → ℝ := fun ρ => if T < h ρ then mult ρ * phi (κ * (N : ℝ) / (2 * h ρ ^ 2)) else 0
  obtain ⟨hsL, hSL⟩ := tsum_phi_leG mult h finite_absIm_le mult_nonneg A B (N := κ * (N : ℝ))
    (mul_nonneg hκ0 hNR.le) hT hTc hup hB
  set c2 := 2 * k * (n : ℝ) ^ 2 * (Y ^ 2 / (1 + Y ^ 2))
  set d := ((n : ℝ) / N) ^ 2
  have hterm : ∀ ρ : StripZero, c2 * f2 ρ - d * fL ρ ≤ mult ρ * pair n ρ.1 := fun ρ => by
    have hp := pair_ge_kappa_c ρ.2.2.1 ρ.2.2.2 hn hNpos hY1 hc hk hk0 hYn' hT0 (hRH ρ) hκ0 (hQ ρ)
    have hm := mult_nonneg ρ
    have e2 : c2 * f2 ρ = mult ρ * posTc k n Y ρ.1 := by
      simp only [f2, posTc, h, c2]; split_ifs <;> [rw [sq_abs]; skip] <;> ring
    have e4 : d * fL ρ = mult ρ * (((n : ℝ) / N) ^ 2 * lossK κ N T ρ.1) := by
      simp only [fL, lossK, h, d]; split_ifs <;> [rw [sq_abs]; skip] <;> ring
    rw [e2, e4, ← mul_sub]
    exact mul_le_mul_of_nonneg_left hp hm
  have hsum := (hs2.mul_left c2).sub (hsL.mul_left d)
  have hle := Summable.tsum_le_tsum hterm hsum (hasSum_pair n).summable
  rw [(hasSum_pair n).tsum_eq, (hs2.mul_left c2).tsum_sub (hsL.mul_left d), tsum_mul_left,
    tsum_mul_left] at hle
  have hc2 : 0 ≤ c2 := by positivity
  have hd : 0 ≤ d := by positivity
  have h2 := mul_le_mul_of_nonneg_left hS2 hc2
  have h4 := mul_le_mul_of_nonneg_left hSL hd
  have hdN : d * (N : ℝ) ^ 2 = (n : ℝ) ^ 2 := by simp only [d]; field_simp
  have hdpos : 0 < d := by simp only [d]; positivity
  have hlt := mul_lt_mul_of_pos_left hcrit hdpos
  have e : d * ((N : ℝ) ^ 2 * (2 * k * (Y ^ 2 / (1 + Y ^ 2)) * S2G A B Y)) = c2 * S2G A B Y := by
    rw [← mul_assoc, hdN]; simp only [c2]; ring
  rw [e] at hlt
  linarith

/-! ### Cells that keep e^{x(b)} -/

/-- One cell, sharp: ∫ₐᵇ φ(N/(2t²))·u(t) dt ≤ ub·(e^{x(a)} − e^{x(b)})·(b − a)/(x(a) − x(b)), x(t) = N/(2t²). -/
theorem integral_cell_le_sharp {N a b : ℝ} (hN : 0 < N) (ha : 2 * π ≤ a) (hab : a < b) :
    ∫ t in a..b, phi (N / (2 * t ^ 2)) * uf t ≤
      2 * ((Real.log b - Real.log (2 * π)) / (2 * π) + 2 / 5 / a) *
        (Real.exp (N / (2 * a ^ 2)) - Real.exp (N / (2 * b ^ 2))) *
        ((b - a) / (N / (2 * a ^ 2) - N / (2 * b ^ 2))) := by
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
  have e : ub * Real.exp xb / q - ub * Real.exp xa / q =
      ub * (Real.exp xa - Real.exp xb) * ((b - a) / (xa - xb)) := by
    simp only [q]
    have hne1 : xb - xa ≠ 0 := by linarith
    have hne2 : xa - xb ≠ 0 := hd.ne'
    field_simp
    ring
  rw [e]

/-- A sharp cell with numeric bounds substituted: E ≥ e^{x(a)} and El ≤ e^{x(b)}. -/
lemma cell_num_sharp {N a b Lb l2 p0 E El : ℝ} (hN : 0 < N) (ha : 2 * π ≤ a) (hab : a < b)
    (hLb : Real.log b ≤ Lb) (hl2 : l2 ≤ Real.log (2 * π)) (hp0 : p0 ≤ π) (hp0pos : 0 < p0)
    (hE : Real.exp (N / (2 * a ^ 2)) ≤ E) (hEl : El ≤ Real.exp (N / (2 * b ^ 2))) :
    ∫ t in a..b, phi (N / (2 * t ^ 2)) * uf t ≤
      2 * ((Lb - l2) / (2 * p0) + 2 / 5 / a) * (E - El) * ((b - a) / (N / (2 * a ^ 2) - N / (2 * b ^ 2))) := by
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
  have hX : 0 ≤ Real.exp (N / (2 * a ^ 2)) - Real.exp (N / (2 * b ^ 2)) := by
    have := Real.exp_le_exp.2 (sub_pos.1 hD).le; linarith
  have hX' : Real.exp (N / (2 * a ^ 2)) - Real.exp (N / (2 * b ^ 2)) ≤ E - El := by linarith
  refine (integral_cell_le_sharp hN ha hab).trans ?_
  have h25 : 0 ≤ 2 / 5 / a := by positivity
  have hLl : 0 ≤ (Lb - l2) / (2 * p0) := hu1.trans hu2
  gcongr

end LeanClassics.PartialLi
