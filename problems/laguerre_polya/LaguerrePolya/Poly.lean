import Mathlib

/-!
# Real-rooted real polynomials

`RealRooted p` means that `p` is the zero polynomial or that every complex zero of `p` is real.
The definitions and the first block of lemmas (Laguerre's `p' − r p`, the monotonicity of
`‖p(x+iy)‖` in `|y|`) are copied from `problems/jensen_polya` (`JensenPolya/Basic.lean`,
`Laguerre.lean`, `Limit.lean`, rh-lab main ab77f50e) so that this package needs no path dependency
on it; the proofs are unchanged.

New here:
* `RealRooted.sub_C_mul_derivative`: `p − c p'` is real-rooted for real `c`.
* `RealRooted.sub_C_mul_derivative_derivative`: `p − a p''` is real-rooted for `a ≥ 0`, because
  `1 − aD² = (1 − √a D)(1 + √a D)`.
* `RealRooted.mul`, `realRooted_prod`, `realRooted_one_sub_C_mul_X_sq`: products, and the factor
  `1 − X²/b` for `b > 0`.
-/

open Polynomial Complex

namespace LaguerrePolya

/-- `p` is zero, or every complex zero of `p` is real. -/
def RealRooted (p : ℝ[X]) : Prop := p = 0 ∨ ∀ z : ℂ, aeval z p = 0 → z.im = 0

theorem RealRooted.im_eq_zero {p : ℝ[X]} (hp : RealRooted p) (h0 : p ≠ 0) {z : ℂ}
    (hz : aeval z p = 0) : z.im = 0 :=
  hp.resolve_left h0 z hz

theorem realRooted_of_forall {p : ℝ[X]} (h : p ≠ 0 → ∀ z : ℂ, aeval z p = 0 → z.im = 0) :
    RealRooted p := by
  by_cases h0 : p = 0
  · exact Or.inl h0
  · exact Or.inr (h h0)

theorem aeval_eq_eval_map (p : ℝ[X]) (z : ℂ) : aeval z p = (p.map (algebraMap ℝ ℂ)).eval z := by
  rw [aeval_def, eval₂_eq_eval_map]

theorem im_inv_sub_real {z w : ℂ} (hw : w.im = 0) :
    (1 / (z - w)).im = -z.im / Complex.normSq (z - w) := by
  rw [one_div, Complex.inv_im, Complex.sub_im, hw, sub_zero]

/-- **Laguerre.** For real `r`, `p' − r p` is real-rooted when `p` is (from jensen_polya). -/
theorem RealRooted.derivative_sub_C_mul {p : ℝ[X]} (hp : RealRooted p) (r : ℝ) :
    RealRooted (derivative p - C r * p) := by
  refine realRooted_of_forall fun hq z hz => ?_
  have hp0 : p ≠ 0 := by rintro rfl; simp at hq
  by_contra hzi
  set P := p.map (algebraMap ℝ ℂ) with hP
  have hroots : ∀ w ∈ P.roots, w.im = 0 := by
    intro w hw
    have hP0 : P ≠ 0 := (Polynomial.map_ne_zero_iff (algebraMap ℝ ℂ).injective).mpr hp0
    have := (mem_roots hP0).mp hw
    exact hp.im_eq_zero hp0 (by rw [aeval_eq_eval_map]; exact this)
  have hPz : P.eval z ≠ 0 := by
    intro h
    exact hzi (hp.im_eq_zero hp0 (by rw [aeval_eq_eval_map]; exact h))
  have hz' : (derivative P).eval z = r * P.eval z := by
    rw [aeval_eq_eval_map, Polynomial.map_sub, Polynomial.map_mul, map_C, eval_sub, eval_mul,
      eval_C, sub_eq_zero, ← derivative_map] at hz
    simpa [hP] using hz
  have hsum := (IsAlgClosed.splits P).eval_derivative_div_eval_of_ne_zero hPz
  rw [hz', mul_div_assoc, div_self hPz, mul_one] at hsum
  have him := congrArg Complex.im hsum
  rw [Complex.ofReal_im] at him
  rcases Multiset.empty_or_exists_mem P.roots with h | ⟨w, hw⟩
  · -- `p` is a nonzero constant
    have hdeg : P.natDegree = 0 := by
      rw [← IsAlgClosed.card_roots_eq_natDegree, h, Multiset.card_zero]
    have hpd : p.natDegree = 0 := by rwa [hP, natDegree_map] at hdeg
    rw [eq_C_of_natDegree_eq_zero hpd] at hz hq
    simp only [derivative_C, zero_sub, map_neg, map_mul, aeval_C, neg_eq_zero, mul_eq_zero] at hz hq
    apply hq
    have hinj := (algebraMap ℝ ℂ).injective
    rcases hz with h1 | h1
    · rw [hinj (h1.trans (map_zero _).symm)]; simp
    · rw [hinj (h1.trans (map_zero _).symm)]; simp
  · have hIm : ((P.roots.map fun w => 1 / (z - w)).sum).im =
        -z.im * (P.roots.map fun w => (Complex.normSq (z - w))⁻¹).sum := by
      rw [show ((P.roots.map fun w => 1 / (z - w)).sum).im =
          ((P.roots.map fun w => 1 / (z - w)).map Complex.im).sum from
          map_multiset_sum Complex.imAddGroupHom _, Multiset.map_map,
        ← Multiset.sum_map_mul_left]
      refine congrArg Multiset.sum (Multiset.map_congr rfl fun w hw => ?_)
      simp only [Function.comp_apply]
      rw [im_inv_sub_real (hroots w hw), div_eq_mul_inv]
    have hpos : 0 < (P.roots.map fun w => (Complex.normSq (z - w))⁻¹).sum := by
      obtain ⟨t, ht⟩ := Multiset.exists_cons_of_mem hw
      rw [ht, Multiset.map_cons, Multiset.sum_cons]
      have h1 : 0 < (Complex.normSq (z - w))⁻¹ := by
        apply inv_pos.mpr
        apply Complex.normSq_pos.mpr
        intro h0
        apply hzi
        have := congrArg Complex.im h0
        rw [Complex.sub_im, hroots w hw, sub_zero, Complex.zero_im] at this
        exact this
      have h2 : 0 ≤ (t.map fun w => (Complex.normSq (z - w))⁻¹).sum :=
        Multiset.sum_nonneg fun x hx => by
          obtain ⟨y, _, rfl⟩ := Multiset.mem_map.mp hx
          exact inv_nonneg.mpr (Complex.normSq_nonneg _)
      linarith
    rw [← him] at hIm
    have := mul_eq_zero.mp hIm.symm
    rcases this with h | h
    · exact hzi (by linarith)
    · exact absurd h hpos.ne'

theorem RealRooted.C_mul {p : ℝ[X]} (hp : RealRooted p) (c : ℝ) : RealRooted (C c * p) := by
  refine realRooted_of_forall fun h0 z hz => ?_
  have hc : c ≠ 0 := by rintro rfl; simp at h0
  have hp0 : p ≠ 0 := by rintro rfl; simp at h0
  rw [map_mul, aeval_C, mul_eq_zero] at hz
  rcases hz with h | h
  · exact absurd ((algebraMap ℝ ℂ).injective (h.trans (map_zero _).symm)) hc
  · exact hp.im_eq_zero hp0 h

/-- `p − c p'` is real-rooted for every real `c`. -/
theorem RealRooted.sub_C_mul_derivative {p : ℝ[X]} (hp : RealRooted p) (c : ℝ) :
    RealRooted (p - C c * derivative p) := by
  by_cases hc : c = 0
  · simpa [hc] using hp
  have h := (hp.derivative_sub_C_mul c⁻¹).C_mul (-c)
  have e : C (-c) * (derivative p - C c⁻¹ * p) = p - C c * derivative p := by
    have hcc : C c * C c⁻¹ = (1 : ℝ[X]) := by rw [← Polynomial.C_mul, mul_inv_cancel₀ hc, C_1]
    rw [C_neg]
    linear_combination p * hcc
  rwa [e] at h

/-- `p − a p''` is real-rooted for `a ≥ 0`: `1 − aD² = (1 − √a D)(1 + √a D)`. -/
theorem RealRooted.sub_C_mul_derivative_derivative {p : ℝ[X]} (hp : RealRooted p) {a : ℝ}
    (ha : 0 ≤ a) : RealRooted (p - C a * derivative (derivative p)) := by
  set r := Real.sqrt a
  have h := (hp.sub_C_mul_derivative (-r)).sub_C_mul_derivative r
  have hr : C r * C r = (C a : ℝ[X]) := by rw [← Polynomial.C_mul, Real.mul_self_sqrt ha]
  have e : p - C (-r) * derivative p - C r * derivative (p - C (-r) * derivative p) =
      p - C a * derivative (derivative p) := by
    rw [derivative_sub, derivative_C_mul, C_neg]
    linear_combination (-(derivative (derivative p))) * hr
  rwa [e] at h

theorem RealRooted.mul {p q : ℝ[X]} (hp : RealRooted p) (hq : RealRooted q) :
    RealRooted (p * q) := by
  refine realRooted_of_forall fun h0 z hz => ?_
  have hp0 : p ≠ 0 := by rintro rfl; simp at h0
  have hq0 : q ≠ 0 := by rintro rfl; simp at h0
  rw [map_mul, mul_eq_zero] at hz
  rcases hz with h | h
  · exact hp.im_eq_zero hp0 h
  · exact hq.im_eq_zero hq0 h

theorem realRooted_one : RealRooted (1 : ℝ[X]) :=
  Or.inr fun z hz => by simp at hz

theorem realRooted_prod {ι : Type*} (s : Finset ι) (p : ι → ℝ[X]) (hp : ∀ i ∈ s, RealRooted (p i)) :
    RealRooted (∏ i ∈ s, p i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using realRooted_one
  | insert i s hi ih =>
    rw [Finset.prod_insert hi]
    exact (hp i (Finset.mem_insert_self i s)).mul
      (ih fun j hj => hp j (Finset.mem_insert_of_mem hj))

/-- `1 − X²/b` has only real zeros (namely `±√b`) when `b > 0`. -/
theorem realRooted_one_sub_C_mul_X_sq {b : ℝ} (hb : 0 < b) :
    RealRooted (1 - C b⁻¹ * X ^ 2) := by
  refine Or.inr fun z hz => ?_
  simp only [map_sub, map_one, map_mul, aeval_C, map_pow, aeval_X] at hz
  have hz2 : z ^ 2 = (b : ℂ) := by
    have hb' : ((algebraMap ℝ ℂ) b⁻¹) = ((b : ℂ))⁻¹ := by simp
    rw [hb'] at hz
    have hb0 : (b : ℂ) ≠ 0 := by exact_mod_cast hb.ne'
    field_simp at hz
    linear_combination -hz
  have hre := congrArg Complex.re hz2
  have him := congrArg Complex.im hz2
  simp only [sq, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im] at hre him
  have h2 : z.re * z.im = 0 := by linarith
  rcases mul_eq_zero.mp h2 with h | h
  · rw [h] at hre; nlinarith [sq_nonneg z.im]
  · exact h

/-! ### `‖p(x+iy)‖` is monotone in `|y|` (from jensen_polya's `Limit.lean`) -/

/-- For `z` real (`z.im = 0`), `‖x + iy - z‖` is monotone in `|y|`. -/
theorem norm_sub_real_mono {z : ℂ} (hz : z.im = 0) (x y y' : ℝ) (hy : |y| ≤ |y'|) :
    ‖(x : ℂ) + y * I - z‖ ≤ ‖(x : ℂ) + y' * I - z‖ := by
  have hsq : ‖(x : ℂ) + y * I - z‖ ^ 2 ≤ ‖(x : ℂ) + y' * I - z‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
    simp [hz]
    nlinarith [sq_abs y, sq_abs y', abs_nonneg y, abs_nonneg y']
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp hsq

/-- A complex polynomial whose zeros are all real satisfies `‖P(x+iy)‖ ≤ ‖P(x+iy')‖` for
`|y| ≤ |y'|`. -/
theorem norm_eval_mono_of_roots_real (P : ℂ[X]) (hP : ∀ z, P.eval z = 0 → z.im = 0)
    (x y y' : ℝ) (hy : |y| ≤ |y'|) :
    ‖P.eval ((x : ℂ) + y * I)‖ ≤ ‖P.eval ((x : ℂ) + y' * I)‖ := by
  induction h : P.natDegree generalizing P with
  | zero =>
    rw [eq_C_of_natDegree_eq_zero h]
    simp
  | succ n ih =>
    have hdeg : 0 < P.degree := by
      rw [degree_eq_natDegree (by rintro rfl; simp at h)]
      exact_mod_cast (by omega : 0 < P.natDegree)
    obtain ⟨r, hr⟩ := Complex.exists_root hdeg
    have hfac := mul_divByMonic_eq_iff_isRoot.mpr hr
    set Q := P /ₘ (X - C r)
    have hQ : ∀ z, Q.eval z = 0 → z.im = 0 := by
      intro z hz
      apply hP
      rw [← hfac, eval_mul, hz, mul_zero]
    have hQdeg : Q.natDegree = n := by
      rw [natDegree_divByMonic _ (monic_X_sub_C r), natDegree_X_sub_C, h]
      rfl
    have hri : r.im = 0 := hP r hr
    rw [← hfac, eval_mul, eval_mul, norm_mul, norm_mul]
    simp only [eval_sub, eval_X, eval_C]
    exact mul_le_mul (norm_sub_real_mono hri x y y' hy) (ih Q hQ hQdeg) (norm_nonneg _)
      (norm_nonneg _)

theorem RealRooted.norm_aeval_mono {p : ℝ[X]} (hp : RealRooted p) (x y y' : ℝ)
    (hy : |y| ≤ |y'|) :
    ‖aeval ((x : ℂ) + y * I) p‖ ≤ ‖aeval ((x : ℂ) + y' * I) p‖ := by
  rcases hp with h0 | hp
  · simp [h0]
  have key := norm_eval_mono_of_roots_real (p.map (algebraMap ℝ ℂ))
    (fun z hz => hp z (by rwa [aeval_eq_eval_map])) x y y' hy
  rwa [aeval_eq_eval_map, aeval_eq_eval_map]

end LaguerrePolya
