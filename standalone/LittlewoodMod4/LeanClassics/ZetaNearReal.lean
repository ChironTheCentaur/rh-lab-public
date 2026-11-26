import Mathlib

/-!
# For `σ > 1`, `ζ(σ + it)` comes arbitrarily close to `ζ(σ)` for arbitrarily large `t`

`exists_norm_zeta_sub_lt`: for `σ > 1`, `ε > 0` and `T`, some `t ≥ T` has
`|ζ(σ + it) − ζ(σ)| < ε`. With `|ζ(σ + it)| ≤ |ζ(σ)|` (`norm_zeta_le`) this says
`sup_{t ≥ T} |ζ(σ + it)| = |ζ(σ)|` for every `T`, and since `ζ(σ) → ∞` as `σ → 1+`,
`zeta_unbounded`: `ζ` is unbounded on `{Re s > 1, Im s ≥ T}` for every `T`.

Proof. Simultaneous Dirichlet approximation (`exists_simultaneous_approx`, by pigeonhole on the
`Q^k + 1` points `(fract(m α_j))_j`, `0 ≤ m ≤ Q^k`, in `Q^k` boxes) gives `1 ≤ d ≤ Q^N` with
`d·L·log(n + 1)/(2π)` within `1/Q` of an integer for all `n < N`; at `t = 2πLd ≥ T` each
`(n + 1)^{−it}` is within `2π/Q` of `1`. Then
`|ζ(σ + it) − ζ(σ)| ≤ (2π/Q) ζ(σ) + 2 ∑_{n ≥ N} (n + 1)^{−σ}`.
-/

open Complex Real Set Filter Topology

noncomputable section

namespace LeanClassics.ZetaNearReal

/-- Simultaneous Dirichlet approximation: for `k` reals and `Q ≥ 1` there is `1 ≤ d ≤ Q^k` with
every `d α_j` within `1/Q` of an integer. -/
lemma exists_simultaneous_approx {k : ℕ} (α : Fin k → ℝ) {Q : ℕ} (hQ : 0 < Q) :
    ∃ d : ℕ, 1 ≤ d ∧ d ≤ Q ^ k ∧ ∀ j, |d * α j - round (d * α j)| ≤ 1 / Q := by
  have hQr : (0 : ℝ) < Q := Nat.cast_pos.mpr hQ
  let box : ℕ → Fin k → Fin Q := fun m j =>
    ⟨⌊(Q : ℝ) * Int.fract (m * α j)⌋₊, by
      have h1 : (Q : ℝ) * Int.fract (m * α j) < Q := by
        have := Int.fract_lt_one (m * α j)
        nlinarith
      exact (Nat.floor_lt (mul_nonneg hQr.le (Int.fract_nonneg _))).mpr h1⟩
  have hcard : (Finset.univ : Finset (Fin k → Fin Q)).card < (Finset.range (Q ^ k + 1)).card := by
    simp
  obtain ⟨m₁, hm₁, m₂, hm₂, hne, heq⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard
    (f := box) (fun m _ => Finset.mem_univ _)
  -- the same box gives fractional parts within `1/Q`
  have hclose : ∀ a b : ℕ, box a = box b → ∀ j,
      |Int.fract (b * α j) - Int.fract (a * α j)| < 1 / Q := by
    intro a b hab j
    have h := congrArg (fun f => (f j : ℕ)) hab
    simp only [box] at h
    set x := (Q : ℝ) * Int.fract (a * α j)
    set y := (Q : ℝ) * Int.fract (b * α j)
    have hx0 : 0 ≤ x := mul_nonneg hQr.le (Int.fract_nonneg _)
    have hy0 : 0 ≤ y := mul_nonneg hQr.le (Int.fract_nonneg _)
    have hx := Nat.floor_le hx0
    have hx' := Nat.lt_floor_add_one x
    have hy := Nat.floor_le hy0
    have hy' := Nat.lt_floor_add_one y
    rw [h] at hx hx'
    have hxy : |y - x| < 1 := by rw [abs_lt]; constructor <;> linarith
    have e : Int.fract (b * α j) - Int.fract (a * α j) = (y - x) / Q := by
      simp only [x, y]; field_simp
    rw [e, abs_div, abs_of_pos hQr]
    exact div_lt_div_of_pos_right hxy hQr
  -- order the two points
  have key : ∀ a b : ℕ, a < b → b ≤ Q ^ k → box a = box b →
      ∃ d : ℕ, 1 ≤ d ∧ d ≤ Q ^ k ∧ ∀ j, |d * α j - round (d * α j)| ≤ 1 / Q := by
    intro a b hab hb hbox
    refine ⟨b - a, by omega, by omega, fun j => ?_⟩
    have hc := hclose a b hbox j
    have hcast : ((b - a : ℕ) : ℝ) = b - a := by rw [Nat.cast_sub hab.le]
    rw [hcast]
    have e : ((b : ℝ) - a) * α j - ((⌊(b : ℝ) * α j⌋ - ⌊(a : ℝ) * α j⌋ : ℤ) : ℝ) =
        Int.fract (b * α j) - Int.fract (a * α j) := by
      push_cast; rw [Int.fract, Int.fract]; ring
    refine (round_le _ (⌊(b : ℝ) * α j⌋ - ⌊(a : ℝ) * α j⌋)).trans ?_
    rw [e]; exact hc.le
  have h1 := Finset.mem_range.mp hm₁
  have h2 := Finset.mem_range.mp hm₂
  rcases lt_or_gt_of_ne hne with h | h
  · exact key m₁ m₂ h (by omega) heq
  · exact key m₂ m₁ h (by omega) heq.symm

/-- `|e^{−2πi x} − 1| ≤ 2π |x − round x|`. -/
lemma norm_exp_sub_one_le (x : ℝ) :
    ‖Complex.exp (I * ((-(2 * π * x) : ℝ) : ℂ)) - 1‖ ≤ 2 * π * |x - round x| := by
  have e : Complex.exp (I * ((-(2 * π * x) : ℝ) : ℂ)) =
      Complex.exp (I * ((-(2 * π * (x - round x)) : ℝ) : ℂ)) := by
    have h : I * ((-(2 * π * x) : ℝ) : ℂ) =
        I * ((-(2 * π * (x - round x)) : ℝ) : ℂ) + ((-(round x) : ℤ) : ℂ) * (2 * π * I) := by
      push_cast; ring
    rw [h, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  rw [e]
  refine norm_exp_I_mul_ofReal_sub_one_le.trans ?_
  rw [Real.norm_eq_abs, abs_neg, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * π)]

/-- The terms of the Dirichlet series: `1/m^{σ+it} − 1/m^σ = m^{−σ}(e^{−it log m} − 1)`. -/
lemma term_sub (σ t : ℝ) (n : ℕ) :
    1 / ((n : ℂ) + 1) ^ ((σ : ℂ) + t * I) - 1 / ((n : ℂ) + 1) ^ (σ : ℂ) =
      ((((n : ℝ) + 1) ^ (-σ) : ℝ) : ℂ) *
        (Complex.exp (I * ((-(t * Real.log ((n : ℝ) + 1)) : ℝ) : ℂ)) - 1) := by
  have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hc : ((n : ℂ) + 1) = (((n : ℝ) + 1 : ℝ) : ℂ) := by push_cast; ring
  have hne : (((n : ℝ) + 1 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hpos.ne'
  have hσ : (((n : ℝ) + 1 : ℝ) : ℂ) ^ (σ : ℂ) = ((((n : ℝ) + 1) ^ σ : ℝ) : ℂ) :=
    (Complex.ofReal_cpow hpos.le σ).symm
  have hit : (((n : ℝ) + 1 : ℝ) : ℂ) ^ ((t : ℂ) * I) =
      Complex.exp (I * ((t * Real.log ((n : ℝ) + 1) : ℝ) : ℂ)) := by
    rw [Complex.cpow_def_of_ne_zero hne, ← Complex.ofReal_log hpos.le]
    congr 1; push_cast; ring
  have hneg : Complex.exp (I * ((-(t * Real.log ((n : ℝ) + 1)) : ℝ) : ℂ)) =
      (Complex.exp (I * ((t * Real.log ((n : ℝ) + 1) : ℝ) : ℂ)))⁻¹ := by
    rw [← Complex.exp_neg]; congr 1; push_cast; ring
  rw [hc, Complex.cpow_add _ _ hne, hσ, hit, hneg, Real.rpow_neg hpos.le, Complex.ofReal_inv]
  have hA : ((((n : ℝ) + 1) ^ σ : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.rpow_pos_of_pos hpos σ).ne'
  have hE := Complex.exp_ne_zero (I * ((t * Real.log ((n : ℝ) + 1) : ℝ) : ℂ))
  field_simp

/-- `‖1/(n + 1)^{σ+it}‖ = (n + 1)^{−σ}`. -/
lemma norm_term (σ t : ℝ) (n : ℕ) :
    ‖1 / ((n : ℂ) + 1) ^ ((σ : ℂ) + t * I)‖ = ((n : ℝ) + 1) ^ (-σ) := by
  have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hc : ((n : ℂ) + 1) = (((n : ℝ) + 1 : ℝ) : ℂ) := by push_cast; ring
  rw [norm_div, norm_one, hc, Complex.norm_cpow_eq_rpow_re_of_pos hpos]
  simp [Real.rpow_neg hpos.le]

/-- `1/(n + 1)^σ = (n + 1)^{−σ}` as a complex number. -/
lemma term_real (σ : ℝ) (n : ℕ) :
    1 / ((n : ℂ) + 1) ^ (σ : ℂ) = ((((n : ℝ) + 1) ^ (-σ) : ℝ) : ℂ) := by
  have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hc : ((n : ℂ) + 1) = (((n : ℝ) + 1 : ℝ) : ℂ) := by push_cast; ring
  rw [hc, Complex.ofReal_cpow hpos.le, Complex.ofReal_neg, Complex.cpow_neg, one_div]

lemma summable_rpow {σ : ℝ} (hσ : 1 < σ) : Summable fun n : ℕ => ((n : ℝ) + 1) ^ (-σ) := by
  have h := Real.summable_nat_rpow.mpr (by linarith : -σ < -1)
  have h1 := (summable_nat_add_iff 1).mpr h
  simpa using h1

/-- `|ζ(σ + it)| ≤ ζ(σ)` for `σ > 1`. -/
lemma norm_zeta_le {σ : ℝ} (hσ : 1 < σ) (t : ℝ) :
    ‖riemannZeta ((σ : ℂ) + t * I)‖ ≤ ‖riemannZeta (σ : ℂ)‖ := by
  have hs : 1 < ((σ : ℂ) + t * I).re := by simpa using hσ
  have hs' : 1 < (σ : ℂ).re := by simpa using hσ
  rw [zeta_eq_tsum_one_div_nat_add_one_cpow hs, zeta_eq_tsum_one_div_nat_add_one_cpow hs']
  simp_rw [term_real]
  rw [← Complex.ofReal_tsum, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (tsum_nonneg fun n => by positivity)]
  refine (norm_tsum_le_tsum_norm ?_).trans (le_of_eq ?_)
  · simp_rw [norm_term]; exact summable_rpow hσ
  · simp_rw [norm_term]

/-- **For `σ > 1`, `ζ(σ + it)` comes within any `ε > 0` of `ζ(σ)` for arbitrarily large
`t`.** -/
theorem exists_norm_zeta_sub_lt {σ : ℝ} (hσ : 1 < σ) {ε : ℝ} (hε : 0 < ε) (T : ℝ) :
    ∃ t : ℝ, T ≤ t ∧ ‖riemannZeta ((σ : ℂ) + t * I) - riemannZeta (σ : ℂ)‖ < ε := by
  set a : ℕ → ℝ := fun n => ((n : ℝ) + 1) ^ (-σ) with ha
  have ha0 : ∀ n, 0 ≤ a n := fun n => by positivity
  have hsum : Summable a := summable_rpow hσ
  set S := ∑' n, a n with hS
  have hS0 : 0 ≤ S := tsum_nonneg ha0
  -- the tail
  obtain ⟨N, hN⟩ : ∃ N : ℕ, ∑' n, a (n + N) < ε / 4 := by
    have h := tendsto_sum_nat_add a
    exact (h.eventually (gt_mem_nhds (by linarith))).exists
  -- the approximation parameter
  obtain ⟨Q, hQ⟩ : ∃ Q : ℕ, 2 * π * (S + 1) * 4 / ε < Q := exists_nat_gt _
  have hQ0 : 0 < Q := by
    have : 0 < 2 * π * (S + 1) * 4 / ε := by positivity
    exact_mod_cast this.trans hQ
  have hQr : (0 : ℝ) < Q := Nat.cast_pos.mpr hQ0
  obtain ⟨L, hL⟩ : ∃ L : ℕ, T ≤ L ∧ 1 ≤ L := by
    obtain ⟨L, hL⟩ := exists_nat_ge (max T 1)
    exact ⟨L, (le_max_left _ _).trans hL, by exact_mod_cast (le_max_right _ _).trans hL⟩
  obtain ⟨d, hd1, -, hd⟩ := exists_simultaneous_approx
    (fun j : Fin N => (L : ℝ) * Real.log ((j : ℕ) + 1) / (2 * π)) hQ0
  refine ⟨L * d, ?_, ?_⟩
  · have : (1 : ℝ) ≤ d := by exact_mod_cast hd1
    have h2 : (0 : ℝ) ≤ L := by positivity
    nlinarith [hL.1]
  have hs : 1 < ((σ : ℂ) + ((L * d : ℝ) : ℂ) * I).re := by simpa using hσ
  have hs' : 1 < (σ : ℂ).re := by simpa using hσ
  rw [zeta_eq_tsum_one_div_nat_add_one_cpow hs, zeta_eq_tsum_one_div_nat_add_one_cpow hs']
  set t : ℝ := L * d with ht
  -- the termwise bound
  set g : ℕ → ℝ := fun n => a n * (if n < N then 2 * π / Q else 2) with hg
  have hterm : ∀ n : ℕ, ‖1 / ((n : ℂ) + 1) ^ ((σ : ℂ) + t * I) - 1 / ((n : ℂ) + 1) ^ (σ : ℂ)‖ ≤
      g n := by
    intro n
    rw [term_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (ha0 n)]
    refine mul_le_mul_of_nonneg_left ?_ (ha0 n)
    split_ifs with hn
    · have e : -(t * Real.log ((n : ℝ) + 1)) =
          -(2 * π * (d * ((L : ℝ) * Real.log ((n : ℝ) + 1) / (2 * π)))) := by
        rw [ht]; field_simp
      rw [e]
      refine (norm_exp_sub_one_le _).trans ?_
      have h := hd ⟨n, hn⟩
      simp only at h
      calc 2 * π * |↑d * (↑L * Real.log (↑n + 1) / (2 * π)) -
            ↑(round (↑d * (↑L * Real.log (↑n + 1) / (2 * π))))| ≤ 2 * π * (1 / Q) :=
            mul_le_mul_of_nonneg_left h (by positivity)
        _ = 2 * π / Q := by ring
    · calc ‖Complex.exp (I * ((-(t * Real.log ((n : ℝ) + 1)) : ℝ) : ℂ)) - 1‖
          ≤ ‖Complex.exp (I * ((-(t * Real.log ((n : ℝ) + 1)) : ℝ) : ℂ))‖ + ‖(1 : ℂ)‖ :=
            norm_sub_le _ _
        _ = 2 := by
            rw [Complex.norm_exp, norm_one]
            simp
            norm_num
  have hgsum : Summable g := by
    refine Summable.of_nonneg_of_le (fun n => ?_) (fun n => ?_) (hsum.mul_right (2 * π / Q + 2))
    · simp only [g]; split_ifs <;> positivity
    · simp only [g]
      refine mul_le_mul_of_nonneg_left ?_ (ha0 n)
      split_ifs
      · linarith [show 0 ≤ (2 : ℝ) by norm_num]
      · have : 0 ≤ 2 * π / Q := by positivity
        linarith
  have hdiff : Summable fun n : ℕ =>
      ‖1 / ((n : ℂ) + 1) ^ ((σ : ℂ) + t * I) - 1 / ((n : ℂ) + 1) ^ (σ : ℂ)‖ :=
    Summable.of_nonneg_of_le (fun n => norm_nonneg _) hterm hgsum
  have hA : Summable fun n : ℕ => 1 / ((n : ℂ) + 1) ^ ((σ : ℂ) + t * I) :=
    Summable.of_norm (by simp_rw [norm_term]; exact hsum)
  have hB : Summable fun n : ℕ => 1 / ((n : ℂ) + 1) ^ (σ : ℂ) := by
    simp_rw [term_real]; exact Complex.summable_ofReal.mpr hsum
  rw [← hA.tsum_sub hB]
  have hle : ‖∑' n : ℕ, (1 / ((n : ℂ) + 1) ^ ((σ : ℂ) + t * I) - 1 / ((n : ℂ) + 1) ^ (σ : ℂ))‖ ≤
      ∑' n, g n :=
    (norm_tsum_le_tsum_norm hdiff).trans (hdiff.tsum_le_tsum hterm hgsum)
  have hsplit := (hgsum.sum_add_tsum_nat_add N).symm
  have hhead : ∑ n ∈ Finset.range N, g n ≤ 2 * π / Q * S := by
    have e : ∑ n ∈ Finset.range N, g n = 2 * π / Q * ∑ n ∈ Finset.range N, a n := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun n hn => ?_
      simp only [g, if_pos (Finset.mem_range.mp hn)]; ring
    rw [e]
    exact mul_le_mul_of_nonneg_left (hsum.sum_le_tsum _ fun n _ => ha0 n) (by positivity)
  have htail : ∑' n, g (n + N) = 2 * ∑' n, a (n + N) := by
    rw [← tsum_mul_left]
    refine tsum_congr fun n => ?_
    simp only [g, if_neg (by omega : ¬ n + N < N)]; ring
  have hQS : 2 * π / Q * S < ε / 4 := by
    rw [div_mul_eq_mul_div, div_lt_iff₀ hQr]
    rw [div_lt_iff₀ hε] at hQ
    nlinarith [Real.pi_pos]
  rw [hsplit, htail] at hle
  linarith


/-- **`ζ` is unbounded on `{Re s > 1, Im s ≥ T}` for every `T`.** -/
theorem zeta_unbounded (M T : ℝ) :
    ∃ s : ℂ, 1 < s.re ∧ T ≤ s.im ∧ M ≤ ‖riemannZeta s‖ := by
  -- `|ζ(σ)| ≥ 1/(2(σ − 1))` for `σ > 1` near `1`
  have hev : ∀ᶠ s in 𝓝[≠] (1 : ℂ), 1 / 2 < ‖(s - 1) * riemannZeta s‖ := by
    have h := riemannZeta_residue_one.norm
    rw [norm_one] at h
    exact h.eventually (lt_mem_nhds (by norm_num))
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhdsWithin_iff.mp hev
  set δ : ℝ := min (r / 2) (1 / (2 * (|M| + 2))) with hδ
  have hδ0 : 0 < δ := lt_min (by linarith) (by positivity)
  have hδr : δ < r := (min_le_left _ _).trans_lt (by linarith)
  have hδM : δ ≤ 1 / (2 * (|M| + 2)) := min_le_right _ _
  set σ : ℝ := 1 + δ with hσ
  have hσ1 : 1 < σ := by linarith
  have hmem : (σ : ℂ) ∈ Metric.ball (1 : ℂ) r ∩ {(1 : ℂ)}ᶜ := by
    refine ⟨?_, ?_⟩
    · rw [Metric.mem_ball, dist_eq_norm,
        show (σ : ℂ) - 1 = ((δ : ℝ) : ℂ) by rw [hσ]; push_cast; ring,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos hδ0]
      exact hδr
    · intro h
      have := congrArg Complex.re (Set.mem_singleton_iff.mp h)
      simp at this; linarith
  have h1 : 1 / 2 < ‖((σ : ℂ) - 1) * riemannZeta (σ : ℂ)‖ := hball hmem
  rw [norm_mul, show (σ : ℂ) - 1 = ((δ : ℝ) : ℂ) by rw [hσ]; push_cast; ring,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos hδ0] at h1
  have hbig : |M| + 1 ≤ ‖riemannZeta (σ : ℂ)‖ := by
    have h2 : δ * (|M| + 2) ≤ 1 / 2 := by
      rw [le_div_iff₀ (by positivity)] at hδM
      linarith
    refine le_of_not_gt fun hc => ?_
    have h3 := mul_lt_mul_of_pos_left hc hδ0
    nlinarith [abs_nonneg M]
  obtain ⟨t, ht, hnear⟩ := exists_norm_zeta_sub_lt hσ1 one_pos T
  refine ⟨(σ : ℂ) + t * I, by simpa using hσ1, by simpa using ht, ?_⟩
  have h3 := norm_sub_norm_le (riemannZeta (σ : ℂ)) (riemannZeta ((σ : ℂ) + t * I))
  rw [norm_sub_rev] at h3
  linarith [le_abs_self M]

end LeanClassics.ZetaNearReal
