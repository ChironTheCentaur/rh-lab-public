import ConnesCvS.EFHook

/-!
# Chain step L3a: the explicit-formula side is a bilinear form in the cosine coefficients

`Bent L n m := literatureRHS (conv L (cos c_n ·) (cos c_m ·))` (zeta23's literature right-hand side, verbatim). For every
`a` and `t`, `literatureRHS (kC L t N a) = Σ_n Σ_m a_n bco_m Bent L n m`, with no hypothesis on `t`. The three pieces of
`literatureRHS` are linear for these test functions: `paperFT` (continuous, compact support), the prime sum (finitely
many nonzero terms) and the archimedean integral (`|E_n E_m| ≤ C/(1+r²)` from `cos_exp_identity`, then zeta23's
`gammaR_bracket` and `integrable_mul_logDeriv_Gammaℝ_of_decay`). `Bent` is symmetric.
-/

open Real MeasureTheory Set Finset Complex

namespace ConnesCvS.WeilBilinear

open SineForm TestFn Transform EFHook

/-- The basis cosine `y ↦ cos(c_n y)`. -/
noncomputable def cb (L : ℝ) (n : ℕ) : ℝ → ℝ := fun y => Real.cos (cc L n * y)

/-- The basis test function `conv L (cb n) (cb m)`, complex valued. -/
noncomputable def kb (L : ℝ) (n m : ℕ) : ℝ → ℂ := fun u => (conv L (cb L n) (cb L m) u : ℂ)

/-- The Weil matrix entry in cosine coordinates: zeta23's `literatureRHS` of the basis test function. -/
noncomputable def Bent (L : ℝ) (n m : ℕ) : ℂ := Zeta23.EF.literatureRHS (kb L n m)

lemma continuous_cb (L : ℝ) (n : ℕ) : Continuous (cb L n) := by unfold cb; fun_prop

/-! ### Convolution is bilinear and symmetric -/

lemma cut_sum {L : ℝ} {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ) (x : ℝ) :
    cut L (fun y => ∑ i ∈ s, f i y) x = ∑ i ∈ s, cut L (f i) x := by
  unfold cut; by_cases hx : x ∈ Icc (-(L / 2)) (L / 2) <;> simp [hx, Set.indicator]

lemma cut_smul {L c : ℝ} (f : ℝ → ℝ) (x : ℝ) : cut L (fun y => c * f y) x = c * cut L f x := by
  unfold cut; by_cases hx : x ∈ Icc (-(L / 2)) (L / 2) <;> simp [hx, Set.indicator]

lemma integrable_cut_mul {L : ℝ} {p q : ℝ → ℝ} (hp : Continuous p) (hq : Continuous q) (x : ℝ) :
    Integrable (fun s => cut L p s * cut L q (x - s)) := by
  obtain ⟨M, hM0, hM⟩ := cut_bound (L := L) hq
  refine (integrable_cut hp).mul_bdd (c := M) ?_ (Filter.Eventually.of_forall fun s => ?_)
  · exact ((measurable_cut hq).comp (measurable_const.sub measurable_id)).aestronglyMeasurable
  · rw [Real.norm_eq_abs]; exact hM _

lemma conv_cosPoly (L : ℝ) (N : ℕ) (a b : ℕ → ℝ) (x : ℝ) :
    conv L (cosPoly L N a) (cosPoly L N b) x =
      ∑ n ∈ range (N + 1), ∑ m ∈ range (N + 1), a n * b m * conv L (cb L n) (cb L m) x := by
  have e : ∀ s, cut L (cosPoly L N a) s * cut L (cosPoly L N b) (x - s) =
      ∑ n ∈ range (N + 1), ∑ m ∈ range (N + 1), a n * b m * (cut L (cb L n) s * cut L (cb L m) (x - s)) := by
    intro s
    have ha : cut L (cosPoly L N a) s = ∑ n ∈ range (N + 1), a n * cut L (cb L n) s := by
      unfold cosPoly; rw [cut_sum]; exact sum_congr rfl fun n _ => cut_smul (c := a n) (cb L n) s
    have hb : cut L (cosPoly L N b) (x - s) = ∑ m ∈ range (N + 1), b m * cut L (cb L m) (x - s) := by
      unfold cosPoly; rw [cut_sum]; exact sum_congr rfl fun m _ => cut_smul (c := b m) (cb L m) (x - s)
    rw [ha, hb, sum_mul_sum]
    exact sum_congr rfl fun n _ => sum_congr rfl fun m _ => by ring
  unfold conv
  simp_rw [e]
  rw [integral_finsetSum _ fun n _ => integrable_finsetSum _ fun m _ =>
    (integrable_cut_mul (continuous_cb L n) (continuous_cb L m) x).const_mul _]
  refine sum_congr rfl fun n _ => ?_
  rw [integral_finsetSum _ fun m _ => (integrable_cut_mul (continuous_cb L n) (continuous_cb L m) x).const_mul _]
  exact sum_congr rfl fun m _ => integral_const_mul _ _

lemma conv_comm (L : ℝ) (p q : ℝ → ℝ) (x : ℝ) : conv L p q x = conv L q p x := by
  unfold conv
  rw [← integral_sub_left_eq_self (fun s => cut L p s * cut L q (x - s)) volume x]
  exact integral_congr_ae (Filter.Eventually.of_forall fun s => by simp only [sub_sub_cancel]; ring)

theorem Bent_symm (L : ℝ) (n m : ℕ) : Bent L n m = Bent L m n := by
  unfold Bent kb; congr 1; funext u; rw [conv_comm]

/-! ### Linearity of `literatureRHS` on admissible test functions -/

/-- What linearity of `literatureRHS` needs from a test function. -/
structure Adm (k : ℝ → ℂ) : Prop where
  int_exp : ∀ z : ℂ, Integrable (fun u : ℝ => k u * cexp (I * z * u))
  supp : ∃ R : ℝ, ∀ u : ℝ, R < |u| → k u = 0
  int_arch : Integrable (fun r : ℝ => Zeta23.paperFT k r * (Zeta23.EF.gammaBracket r : ℂ))

lemma paperFT_sum {ι : Type*} (s : Finset ι) (c : ι → ℂ) (k : ι → ℝ → ℂ) (hk : ∀ i ∈ s, Adm (k i)) (z : ℂ) :
    Zeta23.paperFT (fun u => ∑ i ∈ s, c i * k i u) z = ∑ i ∈ s, c i * Zeta23.paperFT (k i) z := by
  unfold Zeta23.paperFT
  have e : ∀ u : ℝ, (∑ i ∈ s, c i * k i u) * cexp (I * z * u) = ∑ i ∈ s, c i * (k i u * cexp (I * z * u)) := by
    intro u; rw [sum_mul]; exact sum_congr rfl fun i _ => by ring
  simp_rw [e]
  rw [integral_finsetSum _ fun i hi => ((hk i hi).int_exp z).const_mul _]
  exact sum_congr rfl fun i _ => integral_const_mul _ _

lemma summable_prime {k : ℝ → ℂ} (hk : Adm k) :
    Summable (fun n : ℕ => ((ArithmeticFunction.vonMangoldt n / Real.sqrt n : ℝ) : ℂ) *
      (k (Real.log n) + k (-Real.log n))) := by
  obtain ⟨R, hR⟩ := hk.supp
  refine summable_of_ne_finset_zero (s := range (⌈Real.exp (max R 0)⌉₊ + 1)) fun n hn => ?_
  simp only [Finset.mem_range, not_lt] at hn
  have hn1 : (1 : ℝ) ≤ n := by
    have : 1 ≤ n := le_trans (Nat.le_add_left 1 _) hn
    exact_mod_cast this
  have hexp : Real.exp (max R 0) < n := by
    have := Nat.le_ceil (Real.exp (max R 0))
    have h2 : ((⌈Real.exp (max R 0)⌉₊ + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast hn
    push_cast at h2; linarith
  have hlog : R < Real.log n := by
    have := (Real.lt_log_iff_exp_lt (by linarith)).mpr hexp
    linarith [le_max_left R 0]
  have hlog0 : 0 ≤ Real.log n := Real.log_nonneg hn1
  rw [hR _ (by rwa [abs_of_nonneg hlog0]), hR _ (by rwa [abs_neg, abs_of_nonneg hlog0])]
  ring

theorem literatureRHS_sum {ι : Type*} (s : Finset ι) (c : ι → ℂ) (k : ι → ℝ → ℂ) (hk : ∀ i ∈ s, Adm (k i)) :
    Zeta23.EF.literatureRHS (fun u => ∑ i ∈ s, c i * k i u) = ∑ i ∈ s, c i * Zeta23.EF.literatureRHS (k i) := by
  unfold Zeta23.EF.literatureRHS
  simp only [paperFT_sum s c k hk]
  have hprime : (∑' n : ℕ, ((ArithmeticFunction.vonMangoldt n / Real.sqrt n : ℝ) : ℂ) *
      ((∑ i ∈ s, c i * k i (Real.log n)) + ∑ i ∈ s, c i * k i (-Real.log n))) =
      ∑ i ∈ s, c i * ∑' n : ℕ, ((ArithmeticFunction.vonMangoldt n / Real.sqrt n : ℝ) : ℂ) *
        (k i (Real.log n) + k i (-Real.log n)) := by
    have e : ∀ n : ℕ, ((ArithmeticFunction.vonMangoldt n / Real.sqrt n : ℝ) : ℂ) *
        ((∑ i ∈ s, c i * k i (Real.log n)) + ∑ i ∈ s, c i * k i (-Real.log n)) =
        ∑ i ∈ s, c i * (((ArithmeticFunction.vonMangoldt n / Real.sqrt n : ℝ) : ℂ) *
          (k i (Real.log n) + k i (-Real.log n))) := by
      intro n; rw [← sum_add_distrib, mul_sum]; exact sum_congr rfl fun i _ => by ring
    simp_rw [e]
    rw [Summable.tsum_finsetSum fun i hi => (summable_prime (hk i hi)).mul_left (c i)]
    exact sum_congr rfl fun i _ => tsum_mul_left
  have harch : (∫ r : ℝ, (∑ i ∈ s, c i * Zeta23.paperFT (k i) r) * (Zeta23.EF.gammaBracket r : ℂ)) =
      ∑ i ∈ s, c i * ∫ r : ℝ, Zeta23.paperFT (k i) r * (Zeta23.EF.gammaBracket r : ℂ) := by
    have e : ∀ r : ℝ, (∑ i ∈ s, c i * Zeta23.paperFT (k i) r) * (Zeta23.EF.gammaBracket r : ℂ) =
        ∑ i ∈ s, c i * (Zeta23.paperFT (k i) r * (Zeta23.EF.gammaBracket r : ℂ)) := by
      intro r; rw [sum_mul]; exact sum_congr rfl fun i _ => by ring
    simp_rw [e]
    rw [integral_finsetSum _ fun i hi => (hk i hi).int_arch.const_mul _]
    exact sum_congr rfl fun i _ => integral_const_mul _ _
  rw [hprime, harch]
  simp only [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
  exact sum_congr rfl fun i _ => by ring

/-! ### The basis test functions are admissible -/

lemma norm_En_le {L : ℝ} (hL : 0 < L) (n : ℕ) (r : ℝ) : ‖En L n r‖ ≤ L := by
  unfold En
  have hb : ∀ y ∈ Set.uIoc (-(L / 2)) (L / 2), ‖Complex.cos (cc L n * y) * cexp (I * (r : ℂ) * y)‖ ≤ 1 := by
    intro y _
    rw [norm_mul]
    have h1 : ‖Complex.cos (cc L n * y)‖ ≤ 1 := by
      rw [show ((cc L n : ℂ) * y) = ((cc L n * y : ℝ) : ℂ) by push_cast; ring,
        ← Complex.ofReal_cos, Complex.norm_real, Real.norm_eq_abs]
      exact Real.abs_cos_le_one _
    have h2 : ‖cexp (I * (r : ℂ) * y)‖ = 1 := by
      rw [show I * (r : ℂ) * y = ((r * y : ℝ) : ℂ) * I by push_cast; ring]; exact Complex.norm_exp_ofReal_mul_I _
    rw [h2, mul_one]; exact h1
  have := intervalIntegral.norm_integral_le_of_norm_le_const hb
  rwa [show |L / 2 - -(L / 2)| = L by rw [abs_of_pos (by linarith)]; ring, one_mul] at this

lemma norm_En_mul_le {L : ℝ} (hL : 0 < L) (n : ℕ) (r : ℝ) :
    |r ^ 2 - cc L n ^ 2| * ‖En L n r‖ ≤ 2 * |r| := by
  have h := cos_exp_identity hL n (r : ℂ)
  have e : ((r : ℂ) ^ 2 - (cc L n : ℂ) ^ 2) = ((r ^ 2 - cc L n ^ 2 : ℝ) : ℂ) := by push_cast; ring
  rw [e] at h
  have hs : ‖Complex.sin ((r : ℂ) * (L / 2 : ℝ))‖ ≤ 1 := by
    rw [show (r : ℂ) * (L / 2 : ℝ) = ((r * (L / 2) : ℝ) : ℂ) by push_cast; ring, ← Complex.ofReal_sin,
      Complex.norm_real, Real.norm_eq_abs]
    exact Real.abs_sin_le_one _
  have := congrArg norm h
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs] at this
  unfold En
  rw [this, norm_mul, norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, mul_one, Complex.norm_real,
    Real.norm_eq_abs, Complex.norm_ofNat]
  calc 2 * |r| * ‖Complex.sin ((r : ℂ) * (L / 2 : ℝ))‖ ≤ 2 * |r| * 1 := by gcongr
    _ = 2 * |r| := mul_one _

/-- `|E_n(r)| ≤ C/(1+|r|)` with an explicit `C`. -/
lemma norm_En_decay {L : ℝ} (hL : 0 < L) (n : ℕ) : ∃ C, 0 ≤ C ∧ ∀ r : ℝ, ‖En L n r‖ ≤ C / (1 + |r|) := by
  set c := |cc L n|
  set R := 2 * c + 1
  refine ⟨L * (1 + R) + 8, by positivity, fun r => ?_⟩
  have hpos : 0 < 1 + |r| := by positivity
  rw [le_div_iff₀ hpos]
  by_cases hr : |r| ≤ R
  · calc ‖En L n r‖ * (1 + |r|) ≤ L * (1 + R) := by
          gcongr
          · exact norm_En_le hL n r
      _ ≤ L * (1 + R) + 8 := by linarith
  · push_neg at hr
    have hc0 : 0 ≤ c := abs_nonneg _
    have hr1 : 1 ≤ |r| := by linarith
    have hbig : |r| ^ 2 / 2 ≤ |r ^ 2 - cc L n ^ 2| := by
      have h1 : cc L n ^ 2 = c ^ 2 := (sq_abs _).symm
      have h2 : r ^ 2 = |r| ^ 2 := (sq_abs _).symm
      have h3 : |r| ^ 2 / 2 ≤ r ^ 2 - cc L n ^ 2 := by rw [h1, h2]; nlinarith
      exact h3.trans (le_abs_self _)
    have hm := norm_En_mul_le hL n r
    have hE0 : 0 ≤ ‖En L n r‖ := norm_nonneg _
    have : |r| ^ 2 / 2 * ‖En L n r‖ ≤ 2 * |r| := le_trans (mul_le_mul_of_nonneg_right hbig hE0) hm
    have hE : |r| * ‖En L n r‖ ≤ 4 := by
      have h3 : |r| * (|r| * ‖En L n r‖) ≤ |r| * 4 := by nlinarith
      exact le_of_mul_le_mul_left h3 (by linarith)
    nlinarith

lemma ft_cut_cb {L : ℝ} (hL : 0 < L) (n : ℕ) (z : ℂ) : ft (cut L (cb L n)) z = En L n z := by
  rw [ft_cut hL]; unfold En cb
  refine intervalIntegral.integral_congr fun y _ => ?_
  push_cast; ring_nf

lemma paperFT_kb {L : ℝ} (hL : 0 < L) (n m : ℕ) (z : ℂ) : Zeta23.paperFT (kb L n m) z = En L n z * En L m z := by
  have : Zeta23.paperFT (kb L n m) z = ft (conv L (cb L n) (cb L m)) z := rfl
  rw [this, ft_conv hL (continuous_cb L n) (continuous_cb L m), ft_cut_cb hL, ft_cut_cb hL]

lemma continuous_En {L : ℝ} (n : ℕ) : Continuous (fun r : ℝ => En L n r) := by
  unfold En
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (by fun_prop) _ _

lemma adm_kb {L : ℝ} (hL : 0 < L) (n m : ℕ) : Adm (kb L n m) := by
  have hc : Continuous (kb L n m) :=
    Complex.continuous_ofReal.comp (continuous_conv (continuous_cb L n) (continuous_cb L m))
  have hs : HasCompactSupport (kb L n m) :=
    (hasCompactSupport_conv L (cb L n) (cb L m)).comp_left Complex.ofReal_zero
  refine ⟨fun z => ?_, ⟨L, fun u hu => ?_⟩, ?_⟩
  · exact (hc.mul (by fun_prop)).integrable_of_hasCompactSupport (hs.mul_right)
  · unfold kb
    rw [conv_eq_zero _ _ (fun h => by rw [Set.mem_Icc] at h; exact absurd (abs_le.mpr h) (not_le.mpr hu))]
    simp
  · -- decay of E_n E_m and the archimedean bracket
    obtain ⟨C1, hC1, h1⟩ := norm_En_decay hL n
    obtain ⟨C2, hC2, h2⟩ := norm_En_decay hL m
    set φ : ℝ → ℂ := fun r => En L n r * En L m r
    have hφc : Continuous φ := (continuous_En n).mul (continuous_En m)
    have hφ : ∀ r : ℝ, ‖φ r‖ ≤ 2 * (C1 * C2) / (1 + r ^ 2) := by
      intro r
      have hp : 0 < 1 + |r| := by positivity
      have hsq : 1 + r ^ 2 ≤ 2 * (1 + |r|) ^ 2 := by nlinarith [sq_abs r, abs_nonneg r]
      calc ‖φ r‖ = ‖En L n r‖ * ‖En L m r‖ := norm_mul _ _
        _ ≤ (C1 / (1 + |r|)) * (C2 / (1 + |r|)) :=
          mul_le_mul (h1 r) (h2 r) (norm_nonneg _) (by positivity)
        _ = C1 * C2 / (1 + |r|) ^ 2 := by field_simp
        _ ≤ 2 * (C1 * C2) / (1 + r ^ 2) := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith [mul_nonneg hC1 hC2]
    have hφ' : ∀ r : ℝ, ‖φ (-r)‖ ≤ 2 * (C1 * C2) / (1 + r ^ 2) := fun r => by
      simpa [neg_sq] using hφ (-r)
    have hA := Zeta23.WeilEF.integrable_mul_logDeriv_Gammaℝ_of_decay hφc (by positivity) hφ
      (σ := 1 / 2) (by norm_num) (by norm_num)
    have hB := (Zeta23.WeilEF.integrable_mul_logDeriv_Gammaℝ_of_decay (hφc.comp continuous_neg) (by positivity) hφ'
      (σ := 1 / 2) (by norm_num) (by norm_num)).comp_neg
    have e : ∀ r : ℝ, Zeta23.paperFT (kb L n m) r * (Zeta23.EF.gammaBracket r : ℂ) =
        φ r * logDeriv Complex.Gammaℝ (((1 / 2 : ℝ) : ℂ) + r * I) +
          φ (- -r) * logDeriv Complex.Gammaℝ (((1 / 2 : ℝ) : ℂ) + ((-r : ℝ) : ℂ) * I) := by
      intro r
      rw [paperFT_kb hL, neg_neg]
      have hg := Zeta23.WeilEF.gammaR_bracket r
      have harg : (1 / 4 + I * (r : ℂ) / 2 : ℂ) = 1 / 4 + (r : ℂ) / 2 * I := by ring
      have a1 : (((1 / 2 : ℝ) : ℂ) + (r : ℂ) * I) = 1 / 2 + (r : ℂ) * I := by push_cast; ring
      have a2 : (((1 / 2 : ℝ) : ℂ) + ((-r : ℝ) : ℂ) * I) = 1 / 2 - (r : ℂ) * I := by push_cast; ring
      unfold Zeta23.EF.gammaBracket
      rw [harg, ← hg, a1, a2]; simp only [φ]; ring
    simp_rw [e]
    exact hA.add hB

/-! ### The bilinear form -/

lemma kC_eq (L t : ℝ) (N : ℕ) (a : ℕ → ℝ) :
    kC L t N a = fun u => ∑ p ∈ range (N + 1) ×ˢ range (N + 1), ((a p.1 * bco L t a p.2 : ℝ) : ℂ) * kb L p.1 p.2 u := by
  funext u
  unfold kC kb
  rw [conv_cosPoly, sum_product]; push_cast
  exact sum_congr rfl fun n _ => sum_congr rfl fun m _ => by ring

/-- **L3a.** The explicit-formula side for the Weil test function is the bilinear form `aᵀ Bent bco`. -/
theorem literatureRHS_kC {L : ℝ} (hL : 0 < L) (t : ℝ) (N : ℕ) (a : ℕ → ℝ) :
    Zeta23.EF.literatureRHS (kC L t N a) =
      ∑ n ∈ range (N + 1), ∑ m ∈ range (N + 1), ((a n * bco L t a m : ℝ) : ℂ) * Bent L n m := by
  rw [kC_eq, literatureRHS_sum _ _ _ fun p _ => adm_kb hL p.1 p.2, sum_product]
  rfl

end ConnesCvS.WeilBilinear
