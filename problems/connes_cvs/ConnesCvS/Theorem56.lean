import ConnesCvS.Basic

/-!
# CvS Theorem 5.6(ii), proved (route 1, 2026-11-16)

Connes–van Suijlekom, arXiv:2511.23257 (Commun. Math. Phys. 406:312, 2025), Theorem 5.6(ii): for a real
symmetric positive semidefinite matrix `Q` of the form (11) whose kernel is spanned by `ξ ≠ 0`, every zero of
`ξ̂(z) = ∫_0^1 ∑ ξ_k e^{2πikx} e^{−izx} dx` is real.

This file discharges the named hypothesis `ConnesCvS.CvSTheorem56` of `ConnesCvS.Basic`: `cvsTheorem56`.

The argument is CvS's (Lemma 5.1 (16) and Lemma 5.2(ii): `D' = D − |Dξ⟩⟨η|` is `Q`-selfadjoint), applied
to one complex vector instead of the whole spectrum (see `FIDELITY_CVS56.md`):

1. `cvsHat_eq_of_im_ne`: off the real axis `ξ̂(z) = (e^{−iz} − 1) ∑_k ξ_k / (2πik − iz)`, and
   `e^{−iz} ≠ 1`; so a non-real zero gives `∑_k ξ_k/(k − s) = 0` with `s = z/2π` non-real.
2. `no_nonreal_pole_sum_root`: put `v_k = ξ_k/(k − s)`. Then `∑ v = 0`, `k v_k = s v_k + ξ_k`, and with
   `H = ∑ q_ij conj(v_i) v_j` one gets `s H − s̄ H = v*(QD − DQ)v = 0` from `Qξ = 0` and (16) in the form
   `q_ij (j − i) = b_j − b_i` (`cvsMatrix_mul_sub`). So `H = 0`, `Re H = Q(Re v) + Q(Im v) = 0`, so
   `Re v, Im v ∈ ker Q = ℝξ` (`qapply_eq_zero_of_qform_eq_zero`), `v = cξ`, and `(k − s)c = 1` on the
   support of `ξ` forces the support to be one index `k0` and `0 = ∑ v = c ξ_{k0} ≠ 0`.

The evenness fields of `GroundState` (`a_even`, `b_odd`, `even`) are NOT used: `cvsHat_real_zeros_of_kernel`
needs only `Q ≥ 0`, `ker Q = ℝξ`, `ξ ≠ 0`.
-/

open Complex Finset

noncomputable section

namespace ConnesCvS

/-! ## Two identities for the CvS matrix -/

theorem cvsMatrix_symm (a b : ℤ → ℝ) (i j : ℤ) : cvsMatrix a b i j = cvsMatrix a b j i := by
  unfold cvsMatrix
  by_cases h : i = j
  · subst h; rfl
  · simp only [h, Ne.symm h, ite_false]
    rw [← neg_div_neg_eq]
    congr 1 <;> ring

/-- CvS (16), entrywise: `(DQ − QD)_{ij} = b_i − b_j`, i.e. `q_ij (j − i) = b_j − b_i` (also on the diagonal). -/
theorem cvsMatrix_mul_sub (a b : ℤ → ℝ) (i j : ℤ) :
    cvsMatrix a b i j * ((j : ℝ) - i) = b j - b i := by
  unfold cvsMatrix
  by_cases h : i = j
  · subst h; simp
  · simp only [h, ite_false]
    have hij : ((i : ℝ) - j) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast h)
    field_simp
    ring

/-! ## A positive semidefinite form vanishing at `x` kills `x` -/

theorem qapply_eq_zero_of_qform_eq_zero {N : ℕ} {a b : ℤ → ℝ}
    (hnn : ∀ v : ℤ → ℝ, 0 ≤ qform N a b v) {x : ℤ → ℝ} (hx : qform N a b x = 0) :
    ∀ i ∈ idx N, qapply N a b x i = 0 := by
  set u : ℤ → ℝ := qapply N a b x with hu
  set S : ℝ := ∑ i ∈ idx N, u i * u i with hS
  set K : ℝ := qform N a b u with hK
  have hexp : ∀ t : ℝ, qform N a b (fun k => x k + t * u k) =
      qform N a b x + t * ((∑ i ∈ idx N, ∑ j ∈ idx N, cvsMatrix a b i j * x i * u j) +
        ∑ i ∈ idx N, ∑ j ∈ idx N, cvsMatrix a b i j * u i * x j) + t ^ 2 * K := by
    intro t
    simp only [hK, qform, mul_add, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  have hB : ∑ i ∈ idx N, ∑ j ∈ idx N, cvsMatrix a b i j * u i * x j = S := by
    simp only [hS]
    refine Finset.sum_congr rfl fun i _ => ?_
    show ∑ j ∈ idx N, cvsMatrix a b i j * u i * x j = u i * qapply N a b x i
    rw [qapply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  have hA : ∑ i ∈ idx N, ∑ j ∈ idx N, cvsMatrix a b i j * x i * u j = S := by
    rw [Finset.sum_comm, ← hB]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
    rw [cvsMatrix_symm]
    ring
  have hS0 : S = 0 := by
    have hSnn : 0 ≤ S := Finset.sum_nonneg fun i _ => mul_self_nonneg (u i)
    set d : ℝ := |K| + 1 with hd
    have hdpos : 0 < d := by positivity
    set e : ℝ := 1 / d with he
    have hepos : 0 < e := by positivity
    have hKe : K * e < 1 := by
      rw [he, mul_one_div, div_lt_one hdpos]
      linarith [le_abs_self K]
    have h := hnn (fun k => x k + (-S * e) * u k)
    rw [hexp, hx, hA, hB] at h
    have hc : 0 < e * (2 - K * e) := mul_pos hepos (by linarith)
    have h2 : S ^ 2 * (e * (2 - K * e)) ≤ 0 := by nlinarith [h]
    have h3 : S ^ 2 ≤ 0 := by
      by_contra h4
      linarith [mul_pos (lt_of_not_ge h4) hc]
    nlinarith [sq_nonneg S]
  intro i hi
  have := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => mul_self_nonneg (u i))).mp hS0 i hi
  exact mul_self_eq_zero.mp this

/-! ## The core: `∑ ξ_k/(k − s)` has no non-real root -/

/-- **No non-real root.** If `Q ≥ 0` (form (11)), `ker Q = ℝξ` on `{−N..N}` and `ξ ≠ 0`, then
`∑_{|k| ≤ N} ξ_k/(k − s) ≠ 0` for every non-real `s`. (CvS Theorem 5.6(i) away from the lattice; evenness
is not needed.) -/
theorem no_nonreal_pole_sum_root {N : ℕ} {a b ξ : ℤ → ℝ}
    (hnn : ∀ v : ℤ → ℝ, 0 ≤ qform N a b v)
    (hker : ∀ v : ℤ → ℝ, (∀ i ∈ idx N, qapply N a b v i = 0) ↔
      ∃ t : ℝ, ∀ i ∈ idx N, v i = t * ξ i)
    (hne : ∃ i ∈ idx N, ξ i ≠ 0) {s : ℂ} (hs : s.im ≠ 0)
    (hsum : ∑ k ∈ idx N, (ξ k : ℂ) / ((k : ℂ) - s) = 0) : False := by
  have hks : ∀ k : ℤ, (k : ℂ) - s ≠ 0 := by
    intro k h
    apply hs
    have := congrArg Complex.im h
    simpa using this
  set v : ℤ → ℂ := fun k => (ξ k : ℂ) / ((k : ℂ) - s) with hvdef
  have hv : ∀ k : ℤ, (k : ℂ) * v k = s * v k + ξ k := by
    intro k
    simp only [hvdef]
    field_simp [hks k]
    ring
  have hvc : ∀ k : ℤ, (k : ℂ) * (starRingEnd ℂ) (v k) = (starRingEnd ℂ) s * (starRingEnd ℂ) (v k) + ξ k := by
    intro k
    have := congrArg (starRingEnd ℂ) (hv k)
    simpa [map_mul, map_add] using this
  have hsv : ∑ k ∈ idx N, v k = 0 := hsum
  have hsvc : ∑ k ∈ idx N, (starRingEnd ℂ) (v k) = 0 := by
    rw [← map_sum, hsv, map_zero]
  -- `Qξ = 0`
  have hQξ : ∀ i ∈ idx N, qapply N a b ξ i = 0 := (hker ξ).2 ⟨1, fun i _ => (one_mul _).symm⟩
  have hQξc : ∀ i ∈ idx N, ∑ j ∈ idx N, (cvsMatrix a b i j : ℂ) * ξ j = 0 := by
    intro i hi
    have := congrArg (fun r : ℝ => (r : ℂ)) (hQξ i hi)
    simpa [qapply] using this
  set q : ℤ → ℤ → ℂ := fun i j => (cvsMatrix a b i j : ℂ) with hq
  set H : ℂ := ∑ i ∈ idx N, ∑ j ∈ idx N, q i j * (starRingEnd ℂ) (v i) * v j with hH
  -- `v* Q D v = s H`
  have hA : ∑ i ∈ idx N, ∑ j ∈ idx N, q i j * (starRingEnd ℂ) (v i) * ((j : ℂ) * v j) = s * H := by
    have hrow : ∀ i ∈ idx N, ∑ j ∈ idx N, q i j * (starRingEnd ℂ) (v i) * ((j : ℂ) * v j) =
        s * ∑ j ∈ idx N, q i j * (starRingEnd ℂ) (v i) * v j +
          (starRingEnd ℂ) (v i) * ∑ j ∈ idx N, (cvsMatrix a b i j : ℂ) * ξ j := by
      intro i _
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hv j]
      simp only [hq]
      ring
    have hz : ∑ i ∈ idx N, (starRingEnd ℂ) (v i) * ∑ j ∈ idx N, (cvsMatrix a b i j : ℂ) * ξ j = 0 :=
      Finset.sum_eq_zero fun i hi => by rw [hQξc i hi, mul_zero]
    rw [Finset.sum_congr rfl hrow, Finset.sum_add_distrib, hz, add_zero, ← Finset.mul_sum]
  -- `v* D Q v = s̄ H`
  have hB : ∑ i ∈ idx N, ∑ j ∈ idx N, q i j * ((i : ℂ) * (starRingEnd ℂ) (v i)) * v j =
      (starRingEnd ℂ) s * H := by
    have h1 : ∑ i ∈ idx N, ∑ j ∈ idx N, q i j * ((i : ℂ) * (starRingEnd ℂ) (v i)) * v j =
        (starRingEnd ℂ) s * H + ∑ i ∈ idx N, ∑ j ∈ idx N, q i j * (ξ i : ℂ) * v j := by
      rw [hH, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hvc i]
      ring
    have h2 : ∑ i ∈ idx N, ∑ j ∈ idx N, q i j * (ξ i : ℂ) * v j = 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun j hj => ?_
      have : ∑ i ∈ idx N, q i j * (ξ i : ℂ) * v j = (∑ i ∈ idx N, (cvsMatrix a b j i : ℂ) * ξ i) * v j := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [hq]
        rw [cvsMatrix_symm a b i j]
      rw [this, hQξc j hj, zero_mul]
    rw [h1, h2, add_zero]
  -- `v*(QD − DQ)v = 0`, by (16)
  have hqc : ∀ i j : ℤ, q i j * ((j : ℂ) - i) = (b j : ℂ) - b i := by
    intro i j
    have := congrArg (fun r : ℝ => (r : ℂ)) (cvsMatrix_mul_sub a b i j)
    simp only [hq]
    push_cast at this
    exact this
  have hAB : ∑ i ∈ idx N, ∑ j ∈ idx N, q i j * (starRingEnd ℂ) (v i) * ((j : ℂ) * v j) -
      ∑ i ∈ idx N, ∑ j ∈ idx N, q i j * ((i : ℂ) * (starRingEnd ℂ) (v i)) * v j =
      (∑ i ∈ idx N, (starRingEnd ℂ) (v i)) * (∑ j ∈ idx N, (b j : ℂ) * v j) -
        (∑ i ∈ idx N, (b i : ℂ) * (starRingEnd ℂ) (v i)) * (∑ j ∈ idx N, v j) := by
    rw [Finset.sum_mul_sum, Finset.sum_mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    linear_combination ((starRingEnd ℂ) (v i) * v j) * hqc i j
  rw [hA, hB, hsv, hsvc, zero_mul, mul_zero, sub_zero] at hAB
  have hss : s - (starRingEnd ℂ) s ≠ 0 := by
    intro h
    apply hs
    have := congrArg Complex.im h
    simp at this
    linarith
  have hH0 : H = 0 := by
    have : (s - (starRingEnd ℂ) s) * H = 0 := by rw [sub_mul]; exact hAB
    exact (mul_eq_zero.mp this).resolve_left hss
  -- `Re H = Q(Re v) + Q(Im v)`
  set x : ℤ → ℝ := fun k => (v k).re with hx
  set y : ℤ → ℝ := fun k => (v k).im with hy
  have hre : H.re = qform N a b x + qform N a b y := by
    simp only [hH, Complex.re_sum, qform, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp only [hq, hx, hy, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.conj_re, Complex.conj_im]
    ring
  rw [hH0, Complex.zero_re] at hre
  have hqx : qform N a b x = 0 := by linarith [hnn x, hnn y]
  have hqy : qform N a b y = 0 := by linarith [hnn x, hnn y]
  obtain ⟨t1, ht1⟩ := (hker x).1 (qapply_eq_zero_of_qform_eq_zero hnn hqx)
  obtain ⟨t2, ht2⟩ := (hker y).1 (qapply_eq_zero_of_qform_eq_zero hnn hqy)
  set c : ℂ := (t1 : ℂ) + t2 * I with hc
  have hvξ : ∀ k ∈ idx N, v k = c * ξ k := by
    intro k hk
    have e1 := ht1 k hk
    have e2 := ht2 k hk
    simp only [hx, hy] at e1 e2
    apply Complex.ext
    · simp [hc, e1]
    · simp [hc, e2]
  -- on the support of `ξ`, `(k − s) c = 1`
  have hone : ∀ k ∈ idx N, ξ k ≠ 0 → ((k : ℂ) - s) * c = 1 := by
    intro k hk hξk
    have h := hvξ k hk
    simp only [hvdef] at h
    rw [div_eq_iff (hks k)] at h
    have hξ : (ξ k : ℂ) ≠ 0 := by exact_mod_cast hξk
    have : ((k : ℂ) - s) * c * ξ k = 1 * ξ k := by linear_combination (-1 : ℂ) * h
    exact mul_right_cancel₀ hξ this
  obtain ⟨k0, hk0, hξk0⟩ := hne
  have hc0 : c ≠ 0 := right_ne_zero_of_mul_eq_one (hone k0 hk0 hξk0)
  have huniq : ∀ k ∈ idx N, ξ k ≠ 0 → k = k0 := by
    intro k hk hξk
    have h := (hone k hk hξk).trans (hone k0 hk0 hξk0).symm
    have h' : (k : ℂ) - s = (k0 : ℂ) - s := mul_right_cancel₀ hc0 h
    exact_mod_cast sub_left_injective h'
  have hsingle : ∑ k ∈ idx N, (ξ k : ℂ) = ξ k0 :=
    Finset.sum_eq_single_of_mem k0 hk0 fun k hk hkne => by
      by_contra h
      exact hkne (huniq k hk (by exact_mod_cast h))
  have : ∑ k ∈ idx N, v k = c * ξ k0 := by
    rw [Finset.sum_congr rfl hvξ, ← Finset.mul_sum, hsingle]
  rw [hsv] at this
  exact mul_ne_zero hc0 (by exact_mod_cast hξk0) this.symm

/-! ## The transform off the real axis -/

theorem cvsHat_eq_of_im_ne (N : ℕ) (ξ : ℤ → ℝ) {z : ℂ} (hz : z.im ≠ 0) :
    cvsHat N ξ z = (exp (-I * z) - 1) *
      ∑ k ∈ idx N, (ξ k : ℂ) / (2 * Real.pi * I * k - I * z) := by
  rw [cvsHat_eq_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hre : (2 * Real.pi * I * k - I * z).re = z.im := by simp
  have hck : (2 * Real.pi * I * k - I * z) ≠ 0 := by
    intro h; apply hz; rw [← hre, h, Complex.zero_re]
  have he : exp (2 * Real.pi * I * k - I * z) = exp (-I * z) := by
    rw [show (2 * Real.pi * I * k - I * z) = (k * (2 * Real.pi * I)) + (-I * z) by ring,
      Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, one_mul]
  rw [dslope_of_ne _ hck, slope_def_field, he, sub_zero, Complex.exp_zero]
  ring

theorem exp_neg_I_mul_ne_one {z : ℂ} (hz : z.im ≠ 0) : exp (-I * z) ≠ 1 := by
  intro h
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp h
  apply hz
  have := congrArg Complex.re hn
  simpa using this

/-! ## Theorem 5.6(ii) -/

/-- **CvS Theorem 5.6(ii) from the kernel hypotheses alone** (no evenness): `Q ≥ 0` of form (11),
`ker Q = ℝξ` on `{−N..N}`, `ξ ≠ 0` ⇒ every zero of `ξ̂` is real. -/
theorem cvsHat_real_zeros_of_kernel {N : ℕ} {a b ξ : ℤ → ℝ}
    (hnn : ∀ v : ℤ → ℝ, 0 ≤ qform N a b v)
    (hker : ∀ v : ℤ → ℝ, (∀ i ∈ idx N, qapply N a b v i = 0) ↔
      ∃ t : ℝ, ∀ i ∈ idx N, v i = t * ξ i)
    (hne : ∃ i ∈ idx N, ξ i ≠ 0) (z : ℂ) (hz : cvsHat N ξ z = 0) : z.im = 0 := by
  by_contra him
  rw [cvsHat_eq_of_im_ne N ξ him] at hz
  have hsum0 := (mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr (exp_neg_I_mul_ne_one him))
  set s : ℂ := ((2 * Real.pi)⁻¹ : ℝ) * z with hsdef
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hsim : s.im ≠ 0 := by
    rw [hsdef, Complex.im_ofReal_mul]
    exact mul_ne_zero (inv_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero)) him
  apply no_nonreal_pole_sum_root hnn hker hne hsim
  have hks : ∀ k : ℤ, (k : ℂ) - s ≠ 0 := by
    intro k h
    apply hsim
    have := congrArg Complex.im h
    simpa using this
  have hden : ∀ k : ℤ, (2 * Real.pi * I * k - I * z) = 2 * Real.pi * I * ((k : ℂ) - s) := by
    intro k
    rw [hsdef]
    push_cast
    field_simp
  have : ∑ k ∈ idx N, (ξ k : ℂ) / ((k : ℂ) - s) =
      (2 * Real.pi * I) * ∑ k ∈ idx N, (ξ k : ℂ) / (2 * Real.pi * I * k - I * z) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hden k]
    field_simp [hks k, hpi, Complex.I_ne_zero]
  rw [this, hsum0, mul_zero]

/-- **CvS Theorem 5.6(ii), proved.** Discharges the named hypothesis `CvSTheorem56`. -/
theorem cvsTheorem56 : CvSTheorem56 := fun _ _ _ _ hg =>
  cvsHat_real_zeros_of_kernel hg.nonneg hg.ker_iff hg.ne_zero

/-- Under a ground state, every rescaled approximant has only real zeros (no hypothesis left). -/
theorem approximant_real_zeros' {N : ℕ} {a b ξ : ℤ → ℝ} (hg : GroundState N a b ξ) {s w : ℂ} {r : ℝ}
    (hs : s ≠ 0) (hr : r ≠ 0) : ∀ z, approximant s w r N ξ z = 0 → z.im = 0 :=
  approximant_real_zeros cvsTheorem56 hg hs hr

/-- **The reduction with Theorem 5.6 discharged: `CvSConvergence → RiemannHypothesis`.** The convergence
hypothesis (open) is the only input left. -/
theorem riemannHypothesis_of_cvsConvergence (hconv : CvSConvergence) : RiemannHypothesis :=
  riemannHypothesis_of_cvsTheorem56_of_convergence cvsTheorem56 hconv

end ConnesCvS
