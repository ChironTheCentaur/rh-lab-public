import LeanClassics.Hecke.InfTypeCont

/-!
# H-23 rung 6a: every Hecke L-series of `ℚ(ζ₃)` is zero-free on `Re s > 1`

Rung 2 (`LeanClassics.Hecke.InfTypeParts`) left the 7/8 theorem for every infinity type resting on two Props,
`GapPartI ℓ` (the 11/12 bound over the class `C_ℓ`) and `GapPartII ℓ` (11/12 ⇒ 7/8). This rung proves the
convergent-half baseline that both Props start from: `β_*(ℓ) ≤ 1` for every `ℓ`, i.e. no character of any infinity
type has a zero on `Re s > 1` (`classZeroFree_one`). OpenAI's finite-order proof uses the same fact
(`OAI...HeckeFamily.LFunction_ne_zero_of_one_lt_re`, from the generic `IdealEuler.series_ne_zero`); this file proves
it afresh for unitary characters of every infinity type, with no hypothesis.

The proof is a Möbius inversion on ideals, done without counting units or identifying ideal norms:

* `wt χ s z = χ(z) |φ z|^(−2s)` (`0` at `z = 0`) is completely multiplicative on `O` (`wt_mul`) and equals `1` at
  every unit (`wt_unit`); `term χ s = wt χ s / 6`.
* With `g I` a generator of the ideal `I` and `μ` Mathlib's Möbius function on the unique factorization monoid
  `Ideal O`, the product `(∑_z wt z) · (∑_I μ(I) wt(g I))` regroups by `B = z · g I` into
  `∑_B wt(B) ∑_{I ∣ (B)} μ(I) = ∑_{B unit} 1` (`sum_moebius_idealDivisors`, the divisor sum on ideals).
* A sum of nonnegative terms one of which is `1` is not `0`, so `∑_z wt z ≠ 0` (`series_ne_zero`).

No claim about `L(E, s)`.
-/

namespace HeckeInfType

open OAI.SevenEighths.HeckeFamily HeckeBridge Complex Set UniqueFactorizationMonoid
open scoped BigOperators

noncomputable section

attribute [local instance] IsCyclotomicExtension.Rat.three_pid

/-! ## Complete multiplicativity of the coefficients -/

lemma angle_mul (φ : K →+* ℂ) (z w : O) : angle φ (z * w) = angle φ z * angle φ w := by
  unfold angle
  have h : φ ((z * w : O) : K) = φ (z : K) * φ (w : K) := by push_cast; exact map_mul φ _ _
  rw [h, norm_mul, Complex.ofReal_mul, mul_div_mul_comm]

open scoped Classical in
lemma coeff_mul (χ : AngChar) (z w : O) : coeff χ (z * w) = coeff χ z * coeff χ w := by
  unfold coeff
  by_cases hz : z = 0
  · simp [hz]
  by_cases hw : w = 0
  · simp [hw]
  rw [ite_eq_right (mul_ne_zero hz hw), ite_eq_right hz, ite_eq_right hw, map_mul, map_mul, angle_mul, mul_zpow]
  ring

open scoped Classical in
lemma coeff_unit (χ : AngChar) (u : Oˣ) : coeff χ (u : O) = 1 := by
  unfold coeff
  rw [ite_eq_right u.ne_zero]
  exact χ.unit_trivial u

open scoped Classical in
/-- The summand without the `1/6`: `χ(z) |φ z|^(−2s)`, `0` at `z = 0`. -/
def wt (χ : AngChar) (s : ℂ) (z : O) : ℂ :=
  if z = 0 then 0 else coeff χ z * ((‖χ.emb z‖ ^ 2 : ℝ) : ℂ) ^ (-s)

lemma term_eq_wt (χ : AngChar) (s : ℂ) (z : O) : term χ s z = wt χ s z / 6 := rfl

@[simp] lemma wt_zero (χ : AngChar) (s : ℂ) : wt χ s 0 = 0 := by simp [wt]

lemma wt_mul (χ : AngChar) (s : ℂ) (z w : O) : wt χ s (z * w) = wt χ s z * wt χ s w := by
  unfold wt
  by_cases hz : z = 0
  · simp [hz]
  by_cases hw : w = 0
  · simp [hw]
  rw [ite_eq_right (mul_ne_zero hz hw), ite_eq_right hz, ite_eq_right hw, coeff_mul]
  have h : ‖χ.emb ((z * w : O) : K)‖ ^ 2 = ‖χ.emb (z : K)‖ ^ 2 * ‖χ.emb (w : K)‖ ^ 2 := by
    push_cast
    rw [map_mul, norm_mul, mul_pow]
  rw [h, Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg (by positivity) (by positivity)]
  ring

lemma wt_unit (χ : AngChar) (s : ℂ) (u : Oˣ) : wt χ s (u : O) = 1 := by
  unfold wt
  rw [ite_eq_right u.ne_zero, coeff_unit, normSq_emb_unit, Complex.ofReal_one, Complex.one_cpow, one_mul]

lemma wt_of_isUnit (χ : AngChar) (s : ℂ) {z : O} (hz : IsUnit z) : wt χ s z = 1 := by
  obtain ⟨u, rfl⟩ := hz
  exact wt_unit χ s u

lemma summable_norm_wt (χ : AngChar) {s : ℂ} (hs : 1 < s.re) : Summable fun z => ‖wt χ s z‖ := by
  have h := (summable_norm_term χ hs).mul_left 6
  refine h.congr fun z => ?_
  rw [term_eq_wt, norm_div, Complex.norm_ofNat]
  ring

lemma series_eq_tsum_wt (χ : AngChar) (s : ℂ) : series χ s = (∑' z, wt χ s z) / 6 := by
  unfold series
  simp_rw [term_eq_wt]
  exact tsum_div_const

/-! ## Generators and the divisor sum of the Möbius function on ideals -/

/-- A generator of an ideal of the PID `O`. -/
def gen (I : Ideal O) : O := Submodule.IsPrincipal.generator I

lemma span_gen (I : Ideal O) : Ideal.span {gen I} = I := Ideal.span_singleton_generator I

lemma gen_ne_zero {I : Ideal O} (hI : I ≠ ⊥) : gen I ≠ 0 := by
  intro h
  apply hI
  rw [← span_gen I, h, Ideal.span_singleton_eq_bot]

lemma gen_injective : Function.Injective gen := by
  intro I J h
  rw [← span_gen I, ← span_gen J, h]

open scoped Classical in
/-- The ideal divisors of `I` (a finite set when `I ≠ ⊥`). -/
def idealDivisors (I : Ideal O) : Finset (Ideal O) :=
  (Ideal.finite_setOfPred_absNorm_le (S := O) (Ideal.absNorm I)).toFinset.filter (fun J => J ∣ I)

lemma mem_idealDivisors {I J : Ideal O} (hI : I ≠ ⊥) : J ∈ idealDivisors I ↔ J ∣ I := by
  classical
  simp only [idealDivisors, Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
  constructor
  · exact And.right
  · intro hJI
    have hn : 0 < Ideal.absNorm I :=
      Nat.pos_iff_ne_zero.mpr (fun hz => hI (Ideal.absNorm_eq_zero_iff.mp hz))
    exact ⟨Nat.le_of_dvd hn (map_dvd Ideal.absNorm hJI), hJI⟩

/-- The distinct prime factors of `I`. -/
def primeSupport (I : Ideal O) : Finset (Ideal O) := (normalizedFactors I).toFinset

lemma support_prime {I P : Ideal O} (hP : P ∈ primeSupport I) : Prime P :=
  prime_of_normalized_factor P (Multiset.mem_toFinset.mp hP)

lemma support_product_ne_zero {I : Ideal O} {S : Finset (Ideal O)} (hS : S ⊆ primeSupport I) :
    (∏ P ∈ S, P) ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr (fun _ hP => (support_prime (hS hP)).ne_zero)

lemma factors_support_product {I : Ideal O} {S : Finset (Ideal O)} (hS : S ⊆ primeSupport I) :
    normalizedFactors (∏ P ∈ S, P) = S.val := by
  have hp : ∀ P ∈ S.val, Prime P := fun P hP => support_prime (hS hP)
  simpa using normalizedFactors_prod_of_prime hp

lemma squarefree_support_product {I : Ideal O} {S : Finset (Ideal O)} (hS : S ⊆ primeSupport I) :
    Squarefree (∏ P ∈ S, P) := by
  apply (squarefree_iff_nodup_normalizedFactors (support_product_ne_zero hS)).mpr
  rw [factors_support_product hS]
  exact S.nodup

lemma support_product_dvd {I : Ideal O} (hI : I ≠ ⊥) {S : Finset (Ideal O)} (hS : S ⊆ primeSupport I) :
    (∏ P ∈ S, P) ∣ I := by
  apply (dvd_iff_normalizedFactors_le_normalizedFactors (support_product_ne_zero hS) hI).mpr
  rw [factors_support_product hS]
  apply (Multiset.le_iff_subset S.nodup).mpr
  intro P hP
  exact Multiset.mem_toFinset.mp (hS hP)

lemma moebius_support_product {I : Ideal O} {S : Finset (Ideal O)} (hS : S ⊆ primeSupport I) :
    (moebius (∏ P ∈ S, P) : ℂ) = (-1 : ℂ) ^ S.card := by
  rw [(squarefree_support_product hS).moebius_eq, factors_eq_normalizedFactors,
    factors_support_product hS]
  simp

lemma support_product_injective {I : Ideal O} {S T : Finset (Ideal O)} (hS : S ⊆ primeSupport I)
    (hT : T ⊆ primeSupport I) (h : (∏ P ∈ S, P) = ∏ P ∈ T, P) : S = T := by
  have hf := congrArg normalizedFactors h
  rw [factors_support_product hS, factors_support_product hT] at hf
  exact Finset.val_inj.mp hf

lemma squarefree_divisor_support {I J : Ideal O} (hI : I ≠ ⊥) (hJ : Squarefree J) (hJI : J ∣ I) :
    primeSupport J ⊆ primeSupport I := by
  have hf := (dvd_iff_normalizedFactors_le_normalizedFactors hJ.ne_zero hI).mp hJI
  intro P hP
  exact Multiset.mem_toFinset.mpr (Multiset.mem_of_le hf (Multiset.mem_toFinset.mp hP))

lemma squarefree_support_product_self {J : Ideal O} (hJ : Squarefree J) : (∏ P ∈ primeSupport J, P) = J := by
  have hn : (normalizedFactors J).Nodup := (squarefree_iff_nodup_normalizedFactors hJ.ne_zero).mp hJ
  have hv : (primeSupport J).val = normalizedFactors J := by
    simpa only [primeSupport, Multiset.toFinset_val] using hn.dedup
  calc
    _ = (primeSupport J).val.prod := (Finset.prod_val _).symm
    _ = (normalizedFactors J).prod := by rw [hv]
    _ = J := Ideal.prod_normalizedFactors_eq_self hJ.ne_zero

open scoped Classical in
lemma squarefree_divisors_eq_image (I : Ideal O) (hI : I ≠ ⊥) :
    (idealDivisors I).filter Squarefree = (primeSupport I).powerset.image (fun S => ∏ P ∈ S, P) := by
  ext J
  simp only [Finset.mem_filter, mem_idealDivisors hI, Finset.mem_image, Finset.mem_powerset]
  constructor
  · rintro ⟨hJI, hJ⟩
    exact ⟨primeSupport J, squarefree_divisor_support hI hJ hJI, squarefree_support_product_self hJ⟩
  · rintro ⟨S, hS, rfl⟩
    exact ⟨support_product_dvd hI hS, squarefree_support_product hS⟩

lemma primeSupport_empty_iff (I : Ideal O) (hI : I ≠ ⊥) : primeSupport I = ∅ ↔ I = ⊤ := by
  constructor
  · intro h
    have hz : normalizedFactors I = 0 := Multiset.toFinset_eq_empty.mp h
    have hp := Ideal.prod_normalizedFactors_eq_self hI
    rw [hz, Multiset.prod_zero] at hp
    simpa only [Ideal.one_eq_top] using hp.symm
  · intro h
    subst I
    simp [primeSupport, ← Ideal.one_eq_top]

open scoped Classical in
/-- **The Möbius divisor sum on ideals:** `∑_{J ∣ I} μ(J) = [I = O]` for `I ≠ 0`. -/
theorem sum_moebius_idealDivisors (I : Ideal O) (hI : I ≠ ⊥) :
    (∑ J ∈ idealDivisors I, (moebius J : ℂ)) = if I = ⊤ then 1 else 0 := by
  classical
  have hfilter : (∑ J ∈ idealDivisors I, (moebius J : ℂ)) =
      ∑ J ∈ (idealDivisors I).filter Squarefree, (moebius J : ℂ) := by
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro J hJ hnot
    have hn : ¬ Squarefree J := by simpa [hJ] using hnot
    rw [moebius_of_not_squarefree hn, Int.cast_zero]
  rw [hfilter, squarefree_divisors_eq_image I hI, Finset.sum_image]
  · have heq : (∑ S ∈ (primeSupport I).powerset, (moebius (∏ P ∈ S, P) : ℂ)) =
        ∑ S ∈ (primeSupport I).powerset, (-1 : ℂ) ^ S.card :=
      Finset.sum_congr rfl (fun S hS => moebius_support_product (Finset.mem_powerset.mp hS))
    have hc : (∑ S ∈ (primeSupport I).powerset, (-1 : ℂ) ^ S.card) =
        ((∑ S ∈ (primeSupport I).powerset, (-1 : ℤ) ^ S.card : ℤ) : ℂ) := by push_cast; rfl
    rw [heq, hc, Finset.sum_powerset_neg_one_pow_card]
    by_cases ht : I = ⊤
    · rw [ite_eq_left ((primeSupport_empty_iff I hI).mpr ht), ite_eq_left ht, Int.cast_one]
    · rw [ite_eq_right (fun h => ht ((primeSupport_empty_iff I hI).mp h)), ite_eq_right ht, Int.cast_zero]
  · intro S hS T hT hST
    exact support_product_injective (Finset.mem_powerset.mp hS) (Finset.mem_powerset.mp hT) hST

/-! ## The fibres of `(z, I) ↦ z · g I` -/

/-- The pairs `(z, I)` with `z · g I = B`. -/
def Fiber (B : O) := {p : O × Ideal O // p.1 * gen p.2 = B}

lemma gen_dvd_iff {I : Ideal O} {B : O} : gen I ∣ B ↔ I ∣ Ideal.span {B} := by
  rw [Ideal.dvd_span_singleton, ← span_gen I, Ideal.mem_span_singleton, span_gen]

/-- For `B ≠ 0`, the fibre over `B` is the set of ideal divisors of `(B)`. -/
def fiberEquiv (B : O) (hB : B ≠ 0) : Fiber B ≃ {J : Ideal O // J ∈ idealDivisors (Ideal.span {B})} := by
  have hspan : Ideal.span {B} ≠ ⊥ := by rwa [Ne, Ideal.span_singleton_eq_bot]
  refine Equiv.ofBijective (fun p => ⟨p.1.2, (mem_idealDivisors hspan).mpr
    (gen_dvd_iff.mp ⟨p.1.1, by rw [mul_comm]; exact p.2.symm⟩)⟩) ⟨?_, ?_⟩
  · intro p q hpq
    have h2 : p.1.2 = q.1.2 := congrArg Subtype.val hpq
    have hg : gen p.1.2 ≠ 0 := by
      intro h0
      apply hB
      rw [← p.2, h0, mul_zero]
    apply Subtype.ext
    apply Prod.ext _ h2
    apply mul_right_cancel₀ hg
    rw [p.2, h2, q.2]
  · intro J
    obtain ⟨z, hz⟩ := gen_dvd_iff.mpr ((mem_idealDivisors hspan).mp J.2)
    exact ⟨⟨(z, J.1), by rw [mul_comm, ← hz]⟩, rfl⟩

open scoped Classical in
lemma tsum_fiber_moebius (B : O) (hB : B ≠ 0) :
    (∑' p : Fiber B, (moebius p.1.2 : ℂ)) = if IsUnit B then 1 else 0 := by
  have hspan : Ideal.span {B} ≠ ⊥ := by rwa [Ne, Ideal.span_singleton_eq_bot]
  calc
    _ = ∑' J : {J : Ideal O // J ∈ idealDivisors (Ideal.span {B})}, (moebius J.1 : ℂ) :=
      (fiberEquiv B hB).tsum_eq (fun J => (moebius J.1 : ℂ))
    _ = ∑ J ∈ idealDivisors (Ideal.span {B}), (moebius J : ℂ) := by
      rw [tsum_fintype]
      exact (Finset.sum_subtype _ (fun J => Iff.rfl) (fun J => (moebius J : ℂ))).symm
    _ = _ := by
      rw [sum_moebius_idealDivisors _ hspan]
      exact if_congr Ideal.span_singleton_eq_top rfl rfl

/-! ## Non-vanishing on `Re s > 1` -/

/-- **The Hecke L-series has no zero on `Re s > 1`**, every infinity type, no hypothesis. -/
theorem series_ne_zero (χ : AngChar) {s : ℂ} (hs : 1 < s.re) : series χ s ≠ 0 := by
  classical
  let f : O → ℂ := wt χ s
  let m : Ideal O → ℂ := fun I => (moebius I : ℂ) * f (gen I)
  have hfs : Summable fun z => ‖f z‖ := summable_norm_wt χ hs
  have hms : Summable fun I => ‖m I‖ := by
    have hg : Summable fun I : Ideal O => ‖f (gen I)‖ := hfs.comp_injective gen_injective
    refine hg.of_nonneg_of_le (fun _ => norm_nonneg _) (fun I => ?_)
    change ‖(moebius I : ℂ) * f (gen I)‖ ≤ _
    rw [norm_mul]
    refine mul_le_of_le_one_left (norm_nonneg _) ?_
    unfold moebius
    split_ifs <;> simp
  let F : O × Ideal O → ℂ := fun p => f p.1 * m p.2
  have hF : Summable F := (hfs.mul_norm hms).of_norm
  have hprod : (∑' z, f z) * (∑' I, m I) = ∑' p, F p :=
    tsum_mul_tsum_of_summable_norm hfs hms
  -- regroup by `B = z · g I`
  have hfib (B : O) : (∑' p : Fiber B, F p.1) = if IsUnit B then 1 else 0 := by
    by_cases hB : B = 0
    · have hz (p : Fiber B) : F p.1 = 0 := by
        change wt χ s p.1.1 * ((moebius p.1.2 : ℂ) * wt χ s (gen p.1.2)) = 0
        rw [mul_left_comm, ← wt_mul, show p.1.1 * gen p.1.2 = 0 from p.2.trans hB, wt_zero, mul_zero]
      have hnu : ¬ IsUnit B := by rw [hB]; exact not_isUnit_zero
      simp only [hz, tsum_zero, hnu, ite_false]
    · calc
        _ = ∑' p : Fiber B, (moebius p.1.2 : ℂ) * f B := by
          refine tsum_congr fun p => ?_
          change wt χ s p.1.1 * ((moebius p.1.2 : ℂ) * wt χ s (gen p.1.2)) = _
          rw [mul_left_comm, ← wt_mul, show p.1.1 * gen p.1.2 = B from p.2]
        _ = (∑' p : Fiber B, (moebius p.1.2 : ℂ)) * f B := tsum_mul_right
        _ = _ := by
          rw [tsum_fiber_moebius B hB]
          split_ifs with hu
          · rw [one_mul]; exact wt_of_isUnit χ s hu
          · exact zero_mul _
  have hsum := hF.hasSum.tsum_fiberwise (fun p : O × Ideal O => p.1 * gen p.2)
  change HasSum (fun B : O => ∑' p : Fiber B, F p.1) (∑' p, F p) at hsum
  simp_rw [hfib] at hsum
  -- a nonnegative sum containing the term `1` (at `B = 1`) is at least `1`
  have hre : HasSum (fun B : O => if IsUnit B then (1 : ℝ) else 0) (∑' p, F p).re := by
    have h := Complex.hasSum_re hsum
    refine h.congr_fun fun B => ?_
    split_ifs <;> simp
  have hge : (1 : ℝ) ≤ (∑' p, F p).re := by
    have h := le_hasSum hre 1 (fun B _ => by split_ifs <;> norm_num)
    simpa using h
  intro h0
  rw [series_eq_tsum_wt, div_eq_zero_iff] at h0
  have h0' : (∑' z, f z) = 0 := by
    rcases h0 with h0 | h0
    · exact h0
    · norm_num at h0
  rw [h0', zero_mul] at hprod
  rw [← hprod, Complex.zero_re] at hge
  linarith

/-- `ZeroFreeAbove 1 χ` for every character: a continuation equals the series on `Re s > 1`. -/
theorem zeroFreeAbove_one (χ : AngChar) : ZeroFreeAbove 1 χ := by
  intro G _ hG s hs _
  rw [hG s hs]
  exact series_ne_zero χ hs

/-- **`β_*(ℓ) ≤ 1` for every class `C_ℓ`** (the convergent-half baseline of `GapPartI ℓ`). -/
theorem classZeroFree_one (ℓ : ℤ) : ClassZeroFree ℓ 1 := fun χ _ => zeroFreeAbove_one χ

/-- Monotonicity in the abscissa: zero-free above `b` gives zero-free above any `b' ≥ b`. -/
theorem ZeroFreeAbove.mono {b b' : ℝ} (h : b ≤ b') {χ : AngChar} (hχ : ZeroFreeAbove b χ) :
    ZeroFreeAbove b' χ :=
  fun G hd hG s hs hs1 => hχ G hd hG s (lt_of_le_of_lt h hs) hs1

end

end HeckeInfType
