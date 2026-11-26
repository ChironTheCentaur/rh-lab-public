import DbnConverse.HeatFlowPerturbDelta

/-
**Heat-flow rung D4c-4c: the tail of `δ_j` by the integral test, in closed form.**

HB arXiv:2610.12803 (not refereed), main.tex sha256 143b57ba, main.tex:1040 and 1124 ("the integral test
applies since `(log y)^j y^{-u₈}` decreases for `y ≥ N₁`, `j ≤ 2`").

* `tail_le_of_antitone`: `f ≥ 0` antitone on `[N₁, ∞)` with every `∫_{N₁}^{b} f ≤ I` gives `Σ_{n>N₁} f(n) ≤ I`;
* `logpow_rpow_antitoneOn`: `(log y)^k y^{-a}` is antitone for `y ≥ e^{k/a}`;
* `tailPart_eq`, `tailPart_le`: `tailPart` (D4c-4b) is bounded by any such `I`;
* `integral_logpow_rpow`, `tailPoly`, `tailPart_le_closed`: the integral in closed form, so for `u₈ > 1`,
  `k ≤ 2`, `N₁ ≥ e^{k/u₈}`: `tailPart u₈ N₁ k ≤ N₁^{1−u₈} p_k(log N₁)`, `b = u₈ − 1`,
  `p₀ = 1/b`, `p₁ = L/b + 1/b²`, `p₂ = L²/b + 2L/b² + 2/b³` (this IS HB's `∫_{N₁}^∞ (log y)^k y^{-u₈} dy`).

No hypotheses beyond the stated ranges, no `sorry`. Still open: the numeric comparison with HB's printed
`δ_j` (D4c-5), `R`, Lemma approx, assembly.
-/

open Complex Filter Topology LSeries Set

noncomputable section

namespace DbnConverse.HeatFlow.Perturb

/-- **Integral test for a tail** (HB main.tex:1124, "the integral test applies"): `f ≥ 0` antitone on
`[N₁, ∞)` and every `∫_{N₁}^{b} f ≤ I` (`b ≥ N₁` natural) give `Σ_{n > N₁} f(n) ≤ I`. -/
theorem tail_le_of_antitone {f : ℝ → ℝ} {N1 : ℕ} {I : ℝ} (hf : AntitoneOn f (Ici (N1 : ℝ)))
    (h0 : ∀ y : ℝ, (N1 : ℝ) ≤ y → 0 ≤ f y)
    (hI : ∀ b : ℕ, N1 ≤ b → ∫ y in (N1 : ℝ)..(b : ℝ), f y ≤ I) :
    ∑' n : ℕ, (if N1 < n then f n else 0) ≤ I := by
  have hg0 : ∀ n : ℕ, 0 ≤ (if N1 < n then f n else 0) := by
    intro n; split_ifs with h
    · exact h0 _ (by exact_mod_cast h.le)
    · exact le_rfl
  refine Real.tsum_le_of_sum_range_le hg0 fun m => ?_
  have hsub : ∑ i ∈ Finset.range m, (if N1 < i then f i else 0) =
      ∑ i ∈ Finset.Ico (N1 + 1) m, f i := by
    rw [← Finset.sum_subset (s₁ := Finset.Ico (N1 + 1) m) (fun i hi => by
      simp only [Finset.mem_Ico, Finset.mem_range] at hi ⊢; omega) (fun i hi hi' => by
      simp only [Finset.mem_Ico, Finset.mem_range] at hi hi'
      have : ¬ N1 < i := by omega
      simp [this])]
    refine Finset.sum_congr rfl fun i hi => ?_
    simp only [Finset.mem_Ico] at hi
    simp [show N1 < i by omega]
  rw [hsub]
  by_cases hm : N1 + 1 ≤ m
  · have hb : N1 ≤ m - 1 := by omega
    have hsh : ∑ i ∈ Finset.Ico (N1 + 1) m, f i = ∑ i ∈ Finset.Ico N1 (m - 1), f ↑(i + 1) := by
      rw [Finset.sum_Ico_add' (fun i : ℕ => f i) N1 (m - 1) 1, show m - 1 + 1 = m by omega]
    rw [hsh]
    have hanti : AntitoneOn f (Icc (N1 : ℝ) ((m - 1 : ℕ) : ℝ)) := hf.mono Icc_subset_Ici_self
    exact (hanti.sum_le_integral_Ico hb).trans (hI _ hb)
  · rw [Finset.Ico_eq_empty (by omega), Finset.sum_empty]
    simpa using hI N1 le_rfl

/-- `(log y)^k y^{-a}` is antitone for `y ≥ e^{k/a}` (`a > 0`, every `k`). -/
lemma logpow_rpow_antitoneOn {a : ℝ} (ha : 0 < a) (k : ℕ) :
    AntitoneOn (fun y : ℝ => Real.log y ^ k * y ^ (-a)) (Ici (Real.exp (k / a))) := by
  intro x hx y hy hxy
  simp only [mem_Ici] at hx hy
  have hx0 : 0 < x := (Real.exp_pos _).trans_le hx
  have hy0 : 0 < y := hx0.trans_le hxy
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp only [pow_zero, one_mul]
    exact Real.rpow_le_rpow_of_nonpos hx0 hxy (by linarith)
  · have hkr : (0 : ℝ) < k := by exact_mod_cast hk
    have hb : 0 < a / k := div_pos ha hkr
    have hinv : (a / k)⁻¹ = k / a := by rw [inv_div]
    have hrw : ∀ z : ℝ, 0 < z → Real.log z ^ k * z ^ (-a) = (Real.log z / z ^ (a / k)) ^ k := by
      intro z hz
      rw [div_pow, ← Real.rpow_natCast (z ^ (a / k)), ← Real.rpow_mul hz.le,
        div_mul_cancel₀ a hkr.ne', Real.rpow_neg hz.le, div_eq_mul_inv]
    show Real.log y ^ k * y ^ (-a) ≤ Real.log x ^ k * x ^ (-a)
    rw [hrw x hx0, hrw y hy0]
    have hA := Real.log_div_self_rpow_antitoneOn hb
    rw [hinv] at hA
    have hyx := hA hx hy hxy
    have hnn : 0 ≤ Real.log y / y ^ (a / k) := by
      apply div_nonneg _ (Real.rpow_nonneg hy0.le _)
      have := Real.log_le_log (Real.exp_pos _) hy
      rw [Real.log_exp] at this
      exact (div_nonneg hkr.le ha.le).trans this
    exact pow_le_pow_left₀ hnn hyx k

/-- `tailPart` as a plain real series over `n > N₁`. -/
lemma tailPart_eq (u8 : ℝ) (N1 k : ℕ) :
    tailPart u8 N1 k = ∑' n : ℕ, (if N1 < n then Real.log n ^ k * (n : ℝ) ^ (-u8) else 0) := by
  unfold tailPart
  congr 1; funext n
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · rw [norm_term_iter _ _ _ hn.ne']
    unfold tc
    split_ifs <;> simp

/-- **`tailPart ≤ I`** whenever `I` bounds every `∫_{N₁}^{b} (log y)^k y^{-u₈} dy` and `N₁ ≥ e^{k/u₈}`
(HB main.tex:1040, 1124: their tail is the integral). -/
theorem tailPart_le {u8 I : ℝ} {N1 k : ℕ} (hu : 0 < u8) (hN : Real.exp (k / u8) ≤ N1)
    (hI : ∀ b : ℕ, N1 ≤ b → ∫ y in (N1 : ℝ)..(b : ℝ), Real.log y ^ k * y ^ (-u8) ≤ I) :
    tailPart u8 N1 k ≤ I := by
  rw [tailPart_eq]
  refine tail_le_of_antitone ((logpow_rpow_antitoneOn hu k).mono fun y hy => hN.trans hy) ?_ hI
  intro y hy
  have he : 1 ≤ Real.exp (k / u8) := Real.one_le_exp (div_nonneg (Nat.cast_nonneg k) hu.le)
  have hy1 : 1 ≤ y := he.trans (hN.trans hy)
  exact mul_nonneg (pow_nonneg (Real.log_nonneg hy1) k) (Real.rpow_nonneg (by linarith) _)

/-- **Closed-form integral**: if `b·p(L) − p'(L) = L^k`, then on `[N, X]` (`0 < N ≤ X`)
`∫ (log y)^k y^{-(1+b)} dy = N^{-b} p(log N) − X^{-b} p(log X)`. -/
theorem integral_logpow_rpow {p p' : ℝ → ℝ} {b N X : ℝ} {k : ℕ} (hN : 0 < N) (hNX : N ≤ X)
    (hp : ∀ L, HasDerivAt p (p' L) L) (hrel : ∀ L, b * p L - p' L = L ^ k) :
    ∫ y in N..X, Real.log y ^ k * y ^ (-(1 + b)) =
      N ^ (-b) * p (Real.log N) - X ^ (-b) * p (Real.log X) := by
  have hpos : ∀ y ∈ uIcc N X, 0 < y := fun y hy => by
    rw [uIcc_of_le hNX] at hy; exact hN.trans_le hy.1
  have hderiv : ∀ y ∈ uIcc N X, HasDerivAt (fun y => -(y ^ (-b) * p (Real.log y)))
      (Real.log y ^ k * y ^ (-(1 + b))) y := by
    intro y hy
    have y0 := hpos y hy
    have h1 : HasDerivAt (fun y : ℝ => y ^ (-b)) (-b * y ^ (-b - 1)) y :=
      Real.hasDerivAt_rpow_const (Or.inl y0.ne')
    have h2 : HasDerivAt (fun y => p (Real.log y)) (p' (Real.log y) * y⁻¹) y :=
      (hp _).comp y (Real.hasDerivAt_log y0.ne')
    convert (h1.mul h2).neg using 1
    have e1 : y ^ (-b - 1) = y ^ (-(1 + b)) := by ring_nf
    have e2 : y ^ (-b) * y⁻¹ = y ^ (-(1 + b)) := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add y0]; ring_nf
    rw [← hrel (Real.log y), e1,
      show y ^ (-b) * (p' (Real.log y) * y⁻¹) = p' (Real.log y) * (y ^ (-b) * y⁻¹) from by ring, e2]
    ring
  have hcont : ContinuousOn (fun y => Real.log y ^ k * y ^ (-(1 + b))) (uIcc N X) := by
    intro y hy
    have y0 := hpos y hy
    have c1 : ContinuousAt (fun y : ℝ => Real.log y ^ k) y := (Real.continuousAt_log y0.ne').pow k
    have c2 : ContinuousAt (fun y : ℝ => y ^ (-(1 + b))) y :=
      Real.continuousAt_rpow_const _ _ (Or.inl y0.ne')
    exact (c1.mul c2).continuousWithinAt
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable
  rw [hint]
  ring

/-- The three antiderivative polynomials (`k = 0, 1, 2`, `b = u₈ − 1`). -/
def tailPoly (b : ℝ) : ℕ → ℝ → ℝ
  | 0 => fun _ => 1 / b
  | 1 => fun L => L / b + 1 / b ^ 2
  | _ => fun L => L ^ 2 / b + 2 * L / b ^ 2 + 2 / b ^ 3

/-- **HB's integral tail in closed form** (main.tex:1040): for `u₈ > 1`, `k ≤ 2`, `N₁ ≥ e^{k/u₈}`,
`Σ_{n>N₁} (log n)^k n^{-u₈} ≤ N₁^{1−u₈} p_k(log N₁)` with
`p₀ = 1/b`, `p₁ = L/b + 1/b²`, `p₂ = L²/b + 2L/b² + 2/b³`, `b = u₈ − 1`. -/
theorem tailPart_le_closed {u8 : ℝ} {N1 k : ℕ} (hu : 1 < u8) (hk : k ≤ 2)
    (hN : Real.exp (k / u8) ≤ N1) :
    tailPart u8 N1 k ≤ (N1 : ℝ) ^ (-(u8 - 1)) * tailPoly (u8 - 1) k (Real.log N1) := by
  set b := u8 - 1 with hbdef
  have hb : 0 < b := by linarith
  have hN0 : (0 : ℝ) < N1 := (Real.exp_pos _).trans_le hN
  have hN1 : (1 : ℝ) ≤ N1 := (Real.one_le_exp (div_nonneg (Nat.cast_nonneg k) (by linarith))).trans hN
  have hu8 : u8 = 1 + b := by rw [hbdef]; ring
  -- derivative data for each k
  have hdat : ∃ p' : ℝ → ℝ, (∀ L, HasDerivAt (tailPoly b k) (p' L) L) ∧
      (∀ L, b * tailPoly b k L - p' L = L ^ k) := by
    interval_cases k
    · exact ⟨fun _ => 0, fun L => hasDerivAt_const L _, fun L => by
        simp [tailPoly]; field_simp⟩
    · refine ⟨fun _ => 1 / b, fun L => ?_, fun L => by simp only [tailPoly]; field_simp; ring⟩
      show HasDerivAt (fun L => L / b + 1 / b ^ 2) _ L
      convert ((hasDerivAt_id' L).div_const b).add_const (1 / b ^ 2) using 1
    · refine ⟨fun L => 2 * L / b + 2 / b ^ 2, fun L => ?_, fun L => by
        simp only [tailPoly]; field_simp; ring⟩
      have h := (((hasDerivAt_pow 2 L).div_const b).add
        (((hasDerivAt_id L).const_mul 2).div_const (b ^ 2))).add_const (2 / b ^ 3)
      show HasDerivAt (fun L => L ^ 2 / b + 2 * L / b ^ 2 + 2 / b ^ 3) _ L
      convert h using 1
      simp; ring
  obtain ⟨p', hp, hrel⟩ := hdat
  have hpnn : ∀ L, 0 ≤ L → 0 ≤ tailPoly b k L := by
    intro L hL
    interval_cases k <;> simp only [tailPoly] <;> positivity
  apply tailPart_le (by linarith) hN
  intro X hX
  have hNX : (N1 : ℝ) ≤ X := by exact_mod_cast hX
  rw [hu8, integral_logpow_rpow hN0 hNX hp hrel]
  have : 0 ≤ (X : ℝ) ^ (-b) * tailPoly b k (Real.log X) :=
    mul_nonneg (Real.rpow_nonneg (by linarith) _) (hpnn _ (Real.log_nonneg (hN1.trans hNX)))
  linarith

end DbnConverse.HeatFlow.Perturb
