import JensenPolya.Limit

/-!
# Real-rootedness, Laguerre's operator `D − r`, and Jensen's theorem for polynomials

`RealRooted p` means `p = 0` or `p` is hyperbolic. Main results:
* `RealRooted.derivative_sub_C_mul`: for real `r`, `p' − r p` is real-rooted when `p` is (Laguerre).
* `realRooted_jensenPoly_of_prod`: for `Q = c ∏_{i∈s} (X − r_i)` with real `r_i`, and
  `β(j) = j! · coeff_j(Q)`, every `J^{d,n}_β` is real-rooted (Jensen's theorem for polynomials).
* `RealRooted.of_tendsto`: a pointwise limit of real-rooted polynomials is real-rooted.
* `realRooted_jensenPoly_of_tendsto`: if each `J^{d,0}_{β_i}` is real-rooted and `β_i → α`
  termwise along a filter, then every `J^{d,n}_α` is real-rooted.
-/

open Polynomial Filter Topology Complex
open scoped Nat

namespace JensenPolya

/-- `p` is zero or hyperbolic. -/
def RealRooted (p : ℝ[X]) : Prop := p = 0 ∨ IsHyperbolic p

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

/-- **Laguerre.** For real `r`, `p' − r p` is real-rooted when `p` is. -/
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

theorem RealRooted.derivative {p : ℝ[X]} (hp : RealRooted p) : RealRooted (derivative p) := by
  by_cases h : Polynomial.derivative p = 0
  · exact Or.inl h
  · rcases hp with h0 | hp
    · exact absurd (by rw [h0, derivative_zero]) h
    · exact Or.inr (hp.derivative h)

theorem RealRooted.iterate_derivative {p : ℝ[X]} (hp : RealRooted p) (k : ℕ) :
    RealRooted ((Polynomial.derivative)^[k] p) := by
  induction k with
  | zero => simpa using hp
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact ih.derivative

theorem realRooted_C_mul_iff {c : ℝ} (hc : c ≠ 0) (p : ℝ[X]) :
    RealRooted (C c * p) ↔ RealRooted p := by
  have h0 : C c * p = 0 ↔ p = 0 := by simp [hc]
  unfold RealRooted
  rw [h0, isHyperbolic_C_mul_iff hc]

theorem RealRooted.C_mul {p : ℝ[X]} (hp : RealRooted p) (c : ℝ) : RealRooted (C c * p) := by
  by_cases hc : c = 0
  · left; simp [hc]
  · exact (realRooted_C_mul_iff hc p).mpr hp

theorem realRooted_X_pow (d : ℕ) : RealRooted (X ^ d : ℝ[X]) := by
  refine Or.inr fun z hz => ?_
  simp only [map_pow, aeval_X] at hz
  rw [pow_eq_zero_iff'] at hz
  rw [hz.1, Complex.zero_im]

/-- Real-rootedness of `J^{d,n}_α` from that of `J^{d+n,0}_α`. -/
theorem RealRooted.jensenPoly_shift {α : ℕ → ℝ} {d n : ℕ} (h : RealRooted (jensenPoly α (d + n) 0)) :
    RealRooted (jensenPoly α d n) := by
  obtain ⟨c, hc, hd⟩ := iterate_derivative_jensenPoly α d 0 n
  have := h.iterate_derivative n
  rw [hd, zero_add, realRooted_C_mul_iff hc] at this
  exact this

/-! ### Jensen's theorem for real-rooted polynomials -/

/-- The reversed Jensen polynomial `∑_{j≤d} (d choose j) β(j) X^{d−j}`. -/
noncomputable def revJensen (β : ℕ → ℝ) (d : ℕ) : ℝ[X] :=
  ∑ j ∈ Finset.range (d + 1), C ((d.choose j : ℝ) * β j) * X ^ (d - j)

theorem aeval_jensenPoly_eq_pow_mul_rev (β : ℕ → ℝ) (d : ℕ) {z : ℂ} (hz : z ≠ 0) :
    aeval z (jensenPoly β d 0) = z ^ d * aeval z⁻¹ (revJensen β d) := by
  rw [aeval_jensenPoly, revJensen, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hjd : j ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  simp only [zero_add, map_mul, aeval_C, map_pow, aeval_X, Complex.coe_algebraMap]
  push_cast
  rw [inv_pow, show z ^ d = z ^ j * z ^ (d - j) by rw [← pow_add]; congr 1; omega]
  field_simp

/-- The operator `Q(D)`, `D = d/dX`, as an endomorphism of `ℝ[X]`. -/
noncomputable def derivOp (Q : ℝ[X]) : Module.End ℝ ℝ[X] :=
  aeval (Polynomial.derivative : Module.End ℝ ℝ[X]) Q

theorem derivOp_X_pow (β : ℕ → ℝ) (Q : ℝ[X]) (hQ : ∀ j, β j = j ! * Q.coeff j) (d : ℕ) :
    derivOp Q (X ^ d) = revJensen β d := by
  rw [derivOp, aeval_eq_sum_range' (n := Q.natDegree + d + 1) (by omega)]
  simp only [LinearMap.coe_sum, Finset.sum_apply, LinearMap.smul_apply, Module.End.pow_apply,
    iterate_derivative_X_pow_eq_smul]
  rw [revJensen, ← Finset.sum_range_add_sum_Ico _ (show d + 1 ≤ Q.natDegree + d + 1 by omega)]
  rw [Finset.sum_eq_zero (s := Finset.Ico (d + 1) (Q.natDegree + d + 1)) (fun i hi => by
    rw [Finset.mem_Ico] at hi
    rw [Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)]
    simp), add_zero]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hQ j, smul_smul, smul_eq_C_mul, Nat.descFactorial_eq_factorial_mul_choose]
  push_cast
  ring_nf

/-- `Q(D) X^d` for `Q = c ∏ (X − r_i)` is real-rooted. -/
theorem realRooted_derivOp_prod {ι : Type*} (s : Finset ι) (r : ι → ℝ) (c : ℝ) (h : ℝ[X])
    (hh : RealRooted h) :
    RealRooted (derivOp (C c * ∏ i ∈ s, (X - C (r i))) h) := by
  classical
  have key : ∀ t : Finset ι, ∀ h : ℝ[X], RealRooted h →
      RealRooted (derivOp (∏ i ∈ t, (X - C (r i))) h) := by
    intro t
    induction t using Finset.induction_on with
    | empty => intro h hh; simpa [derivOp] using hh
    | insert i t hi ih =>
      intro h hh
      rw [Finset.prod_insert hi, derivOp, map_mul, Module.End.mul_apply]
      have := (ih h hh).derivative_sub_C_mul (r i)
      simpa [derivOp, map_sub, aeval_X, aeval_C, Algebra.algebraMap_eq_smul_one,
        sub_eq_add_neg, smul_eq_C_mul] using this
  rw [derivOp, map_mul, Module.End.mul_apply, aeval_C]
  have := key s h hh
  rw [derivOp] at this
  simpa [Algebra.algebraMap_eq_smul_one, smul_eq_C_mul] using this.C_mul c

theorem eq_zero_of_aeval_eq_zero {p : ℝ[X]} (h : ∀ z : ℂ, z ≠ 0 → aeval z p = 0) : p = 0 := by
  apply Polynomial.eq_zero_of_infinite_isRoot
  refine Set.Infinite.mono (s := Set.Ioi (0 : ℝ)) (fun x hx => ?_) (Set.Ioi_infinite 0)
  have hx0 : (x : ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt (Set.mem_Ioi.mp hx))
  have := h x hx0
  rw [show (x : ℂ) = algebraMap ℝ ℂ x from rfl, aeval_algebraMap_apply] at this
  have h2 := (algebraMap ℝ ℂ).injective (this.trans (map_zero _).symm)
  simpa [IsRoot.def, aeval_def] using h2

/-- **Jensen's theorem for polynomials.** If `Q = c ∏_{i∈s} (X − r_i)` with real `r_i` and
`β(j) = j! · coeff_j(Q)`, then every `J^{d,0}_β` is real-rooted. -/
theorem realRooted_jensenPoly_of_prod {ι : Type*} (s : Finset ι) (r : ι → ℝ) (c : ℝ)
    (β : ℕ → ℝ) (hβ : ∀ j, β j = j ! * (C c * ∏ i ∈ s, (X - C (r i))).coeff j) (d : ℕ) :
    RealRooted (jensenPoly β d 0) := by
  have hT : RealRooted (revJensen β d) := by
    rw [← derivOp_X_pow β _ hβ d]
    exact realRooted_derivOp_prod s r c _ (realRooted_X_pow d)
  refine realRooted_of_forall fun hJ z hz => ?_
  by_cases hz0 : z = 0
  · rw [hz0, Complex.zero_im]
  have h1 : aeval z⁻¹ (revJensen β d) = 0 := by
    rw [aeval_jensenPoly_eq_pow_mul_rev β d hz0] at hz
    exact (mul_eq_zero.mp hz).resolve_left (pow_ne_zero _ hz0)
  have hT0 : revJensen β d ≠ 0 := by
    intro h0
    apply hJ
    refine eq_zero_of_aeval_eq_zero fun w hw => ?_
    rw [aeval_jensenPoly_eq_pow_mul_rev β d hw, h0, map_zero, mul_zero]
  have h2 := hT.im_eq_zero hT0 h1
  rw [Complex.inv_im, div_eq_zero_iff, neg_eq_zero] at h2
  rcases h2 with h2 | h2
  · exact h2
  · exact absurd (Complex.normSq_eq_zero.mp h2) hz0

theorem RealRooted.norm_aeval_mono {p : ℝ[X]} (hp : RealRooted p) (x y y' : ℝ) (hy : |y| ≤ |y'|) :
    ‖aeval ((x : ℂ) + y * I) p‖ ≤ ‖aeval ((x : ℂ) + y' * I) p‖ := by
  rcases hp with h0 | hp
  · simp [h0]
  · exact hp.norm_aeval_mono x y y' hy

/-- A pointwise limit (on `ℂ`) of real-rooted real polynomials is real-rooted. -/
theorem realRooted_of_tendsto {ι : Type*} {L : Filter ι} [L.NeBot] {p : ι → ℝ[X]} {q : ℝ[X]}
    (hp : ∀ i, RealRooted (p i))
    (hlim : ∀ z : ℂ, Tendsto (fun i => aeval z (p i)) L (𝓝 (aeval z q))) : RealRooted q := by
  refine realRooted_of_forall fun hq z₀ hz₀ => ?_
  by_contra hne
  set x₀ := z₀.re
  set y₀ := z₀.im
  have hmono : ∀ y y' : ℝ, |y| ≤ |y'| →
      ‖aeval ((x₀ : ℂ) + y * I) q‖ ≤ ‖aeval ((x₀ : ℂ) + y' * I) q‖ := fun y y' hy =>
    le_of_tendsto_of_tendsto' (hlim _).norm (hlim _).norm fun i => (hp i).norm_aeval_mono _ _ _ hy
  have hzero : ∀ t ∈ Set.Icc (-|y₀|) |y₀|, aeval ((x₀ : ℂ) + t * I) q = 0 := by
    intro t ht
    have h := hmono t y₀ (abs_le.mpr ⟨ht.1, ht.2⟩ |>.trans (le_abs_self _) |>.trans
      (by rw [abs_abs]))
    have hw : (x₀ : ℂ) + y₀ * I = z₀ := Complex.re_add_im z₀
    rw [hw, hz₀, norm_zero] at h
    exact norm_le_zero_iff.mp h
  apply hq
  have hQ : q.map (algebraMap ℝ ℂ) = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    have hinj : Set.InjOn (fun t : ℝ => (x₀ : ℂ) + t * I) (Set.Icc (-|y₀|) |y₀|) := by
      intro a _ b _ hab
      have := congrArg Complex.im hab
      simpa using this
    have hinf := (Set.Icc_infinite (show -|y₀| < |y₀| by
      have : 0 < |y₀| := abs_pos.mpr hne
      linarith)).image hinj
    refine hinf.mono ?_
    rintro w ⟨t, ht, rfl⟩
    simp only [Set.mem_ofPred_eq, IsRoot.def]
    rw [← aeval_eq_eval_map]
    exact hzero t ht
  exact (Polynomial.map_eq_zero_iff (algebraMap ℝ ℂ).injective).mp hQ

/-- Real-rootedness of every `J^{d,n}_α` from real-rooted `J^{d,0}_{β_i}` with `β_i → α` termwise. -/
theorem realRooted_jensenPoly_of_tendsto {ι : Type*} {L : Filter ι} [L.NeBot] {α : ℕ → ℝ}
    (β : ι → ℕ → ℝ) (hβ : ∀ i d, RealRooted (jensenPoly (β i) d 0))
    (hlim : ∀ j, Tendsto (fun i => β i j) L (𝓝 (α j))) (d n : ℕ) :
    RealRooted (jensenPoly α d n) := by
  apply RealRooted.jensenPoly_shift
  refine realRooted_of_tendsto (L := L) (p := fun i => jensenPoly (β i) (d + n) 0) (fun i => hβ i _) ?_
  intro z
  simp only [aeval_jensenPoly]
  refine tendsto_finsetSum _ fun j _ => ?_
  refine Tendsto.mul_const _ ?_
  exact (continuous_ofReal.tendsto _).comp ((hlim (0 + j)).const_mul _)

end JensenPolya
