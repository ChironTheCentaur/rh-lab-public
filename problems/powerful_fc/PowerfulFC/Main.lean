/- rh-lab attribution notice: this file contains text from another repository.
* definitions `Q`, `A`, `B` and the statement of `asymptotic_erdos_szekeres`, verbatim: from google-deepmind/formal-conjectures (https://github.com/google-deepmind/formal-conjectures), commit ea8e3e198ded6fc73efb7f5653b74b28ac4ae1a8,
  file `FormalConjectures/Wikipedia/PowerfulNumbersDensity.lean`.
  Copyright 2025-2026 The Formal Conjectures Authors (Google DeepMind). Licensed under the Apache License, Version 2.0; see NOTICE at the repository root.
Everything else in this file is rh-lab's own (Apache-2.0). -/
import PowerfulFC.Analytic
import LeanClassics.SquarefreeLSeries

/-!
# Erdős–Szekeres: `Q(x) = (ζ(3/2)/ζ(3)) x^{1/2} + O(x^{1/3})`, in formal-conjectures' wording

The definitions `Q`, `A`, `B` and the statement `asymptotic_erdos_szekeres` are copied token for token from
google-deepmind/formal-conjectures `FormalConjectures/Wikipedia/PowerfulNumbersDensity.lean` (commit `ea8e3e19`),
under the same `open` line.

Proof. Every powerful `n ≥ 1` is `a² b³` with `b` squarefree, uniquely (`PowerfulFC.Decomp`), so
`Q(x) = ∑_{b ≤ x^{1/3}} μ²(b) ⌊√(x/b³)⌋` (`PowerfulFC.Count`). Each floor is within 1 of `√x / b^{3/2}`
(`sqrt_floor_div_cube`), and `∑_{b > K} b^{-3/2} ≤ 2/√K` (`tail_le`), so with `K = ⌊x^{1/3}⌋`,
`|Q(x) − √x ∑_b μ²(b) b^{-3/2}| ≤ 5 x^{1/3}` for `x ≥ 1`. Finally `∑ μ²(b) b^{-3/2} = ζ(3/2)/ζ(3)`
(`LeanClassics.SquarefreeLSeries.LSeries_moebius_sq` at `s = 3/2`).
-/

open Filter Asymptotics Real

namespace PowerfulNumbersDensity

/-- $Q(x)$ is the number of powerful integers $n$ with $1 \le n \le x$. -/
noncomputable abbrev Q (x : ℝ) : ℕ := {n : ℕ | 0 < n ∧ n.Powerful ∧ (n : ℝ) ≤ x}.ncard

/-- The leading constant $\zeta(3/2)/\zeta(3) = 2.173\ldots$ -/
noncomputable abbrev A : ℝ := (riemannZeta (3 / 2)).re / (riemannZeta 3).re

/-- The second-order constant $\zeta(2/3)/\zeta(2)$, where $\zeta(2/3)$ is given by analytic
continuation. -/
noncomputable abbrev B : ℝ := (riemannZeta (2 / 3)).re / (riemannZeta 2).re

end PowerfulNumbersDensity

namespace PowerfulFC

open PowerfulNumbersDensity Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius

/-- The squarefree indicator `μ(n)²`, as a real number. -/
noncomputable def w (n : ℕ) : ℝ := ((μ n ^ 2 : ℤ) : ℝ)

lemma w_nonneg (n : ℕ) : 0 ≤ w n := by unfold w; positivity

lemma w_le_one (n : ℕ) : w n ≤ 1 := by
  unfold w
  have h := abs_moebius_le_one (n := n)
  have : (μ n) ^ 2 ≤ 1 := by nlinarith [abs_nonneg (μ n), sq_abs (μ n)]
  exact_mod_cast this

lemma w_zero : w 0 = 0 := by simp [w]

lemma w_eq_ite (n : ℕ) : w n = if Squarefree n then 1 else 0 := by
  unfold w
  split_ifs with h
  · have := abs_moebius_eq_one_of_squarefree h
    have h2 : (μ n) ^ 2 = 1 := by rw [← sq_abs, this]; norm_num
    rw [h2]; norm_num
  · rw [moebius_eq_zero_of_not_squarefree h]; norm_num

lemma rpow_three_halves {n : ℕ} : (n : ℝ) ^ ((3 : ℝ) / 2) = n * √n := by
  rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add' (Nat.cast_nonneg n) (by norm_num),
    Real.rpow_one, Real.sqrt_eq_rpow]

lemma summable_w : Summable fun n : ℕ => w n / (n * √n) := by
  have hs : Summable fun n : ℕ => (n : ℝ) ^ (-((3 : ℝ) / 2)) :=
    Real.summable_nat_rpow.2 (by norm_num)
  refine Summable.of_nonneg_of_le (fun n => by have := w_nonneg n; positivity) (fun n => ?_) hs
  rw [Real.rpow_neg (Nat.cast_nonneg n), rpow_three_halves, ← one_div]
  exact div_le_div_of_nonneg_right (w_le_one n) (by positivity)

lemma zeta_three_eq : riemannZeta 3 = ((∑' n : ℕ, 1 / (n : ℝ) ^ 3 : ℝ) : ℂ) := by
  have h := zeta_nat_eq_tsum_of_gt_one (k := 3) (by norm_num)
  push_cast at h
  rw [h, Complex.ofReal_tsum]
  push_cast; rfl

/-- `ζ(3/2)/ζ(3) = ∑ μ²(n) n^{-3/2}`, in formal-conjectures' form `A`. -/
theorem A_eq_tsum : A = ∑' n : ℕ, w n / (n * √n) := by
  obtain ⟨hL, -⟩ := LeanClassics.SquarefreeLSeries.LSeries_moebius_sq (s := 3 / 2) (by norm_num)
  have h3 : (2 : ℂ) * (3 / 2) = 3 := by norm_num
  rw [h3] at hL
  have hterm : ∀ n : ℕ, LSeries.term (fun n => ((μ n ^ 2 : ℤ) : ℂ)) (3 / 2) n =
      ((w n / (n * √n) : ℝ) : ℂ) := by
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [LSeries.term]
    · rw [LSeries.term_of_ne_zero hn.ne']
      have hc : ((n : ℂ) ^ ((3 : ℂ) / 2)) = (((n : ℝ) ^ ((3 : ℝ) / 2) : ℝ) : ℂ) := by
        rw [Complex.ofReal_cpow (Nat.cast_nonneg n)]; push_cast; rfl
      rw [hc, rpow_three_halves]
      simp [w]
  have hLS : LSeries (fun n => ((μ n ^ 2 : ℤ) : ℂ)) (3 / 2) =
      ((∑' n : ℕ, w n / (n * √n) : ℝ) : ℂ) := by
    rw [LSeries, Complex.ofReal_tsum]
    exact tsum_congr hterm
  rw [hLS, zeta_three_eq] at hL
  unfold A
  rw [zeta_three_eq, Complex.ofReal_re]
  have := congrArg Complex.re hL
  rw [Complex.ofReal_re, Complex.div_ofReal_re] at this
  exact this.symm

lemma Q_eq_card {x : ℝ} (hx : 0 ≤ x) : Q x = #{n ∈ Icc 1 ⌊x⌋₊ | n.Powerful} := by
  unfold Q
  rw [← Set.ncard_coe_finset]
  congr 1
  ext n
  simp only [coe_filter, mem_Icc, Set.mem_ofPred_eq]
  rw [Nat.le_floor_iff hx, Nat.one_le_iff_ne_zero, Nat.pos_iff_ne_zero]
  tauto

lemma cube_le_floor {x : ℝ} (hx : 0 ≤ x) {b : ℕ} (hb : b ^ 3 ≤ ⌊x⌋₊) : b ≤ ⌊x ^ ((1 : ℝ) / 3)⌋₊ := by
  apply Nat.le_floor
  have h1 : ((b : ℝ)) ^ 3 ≤ x := by
    have := (Nat.cast_le (α := ℝ)).2 hb
    push_cast at this
    exact this.trans (Nat.floor_le hx)
  have h2 : (b : ℝ) = (((b : ℝ)) ^ 3) ^ ((1 : ℝ) / 3) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg b)]; norm_num
  rw [h2]
  exact Real.rpow_le_rpow (by positivity) h1 (by norm_num)

/-- The main estimate: `|Q(x) − A √x| ≤ 5 x^{1/3}` for `x ≥ 1`. -/
theorem abs_Q_sub_le {x : ℝ} (hx : 1 ≤ x) :
    |(Q x : ℝ) - A * √x| ≤ 5 * x ^ ((1 : ℝ) / 3) := by
  have hx0 : 0 ≤ x := by linarith
  set y := x ^ ((1 : ℝ) / 3) with hy
  have hy1 : 1 ≤ y := Real.one_le_rpow hx (by norm_num)
  have hyx : y ^ 3 = x := by
    rw [hy, ← Real.rpow_natCast, ← Real.rpow_mul hx0]; norm_num
  set N := ⌊x⌋₊
  set K := ⌊y⌋₊ with hK
  have hK1 : 1 ≤ K := Nat.le_floor (by exact_mod_cast hy1)
  have hKy : (K : ℝ) ≤ y := Nat.floor_le (by linarith)
  have hKy' : y < K + 1 := Nat.lt_floor_add_one y
  -- exact count
  have hcount : (Q x : ℝ) = ∑ b ∈ range (K + 1), w b * (Nat.sqrt (N / b ^ 3) : ℝ) := by
    rw [Q_eq_card hx0, card_powerful_eq_sum N K (fun b _ hb => cube_le_floor hx0 hb), sum_filter]
    push_cast
    rw [← sum_subset (s₁ := Icc 1 K) (s₂ := range (K + 1))]
    · refine sum_congr rfl fun b _ => ?_
      rw [w_eq_ite]; split_ifs <;> simp
    · intro b hb; simp only [mem_Icc] at hb; simp only [mem_range]; omega
    · intro b hb hb'
      simp only [mem_range] at hb; simp only [mem_Icc, not_and, not_le] at hb'
      have : b = 0 := by by_contra h; exact absurd (hb' (by omega)) (by omega)
      subst this; simp [w_zero]
  -- split the constant
  have hA : A = ∑ b ∈ range (K + 1), w b / (b * √b) + ∑' i, w (i + (K + 1)) / ((i + (K + 1) : ℕ) * √((i + (K + 1) : ℕ))) := by
    rw [A_eq_tsum, ← summable_w.sum_add_tsum_nat_add (K + 1)]
  set T := ∑' i, w (i + (K + 1)) / ((i + (K + 1) : ℕ) * √((i + (K + 1) : ℕ))) with hT
  have hT0 : 0 ≤ T := tsum_nonneg fun i => by have := w_nonneg (i + (K + 1)); positivity
  have hT2 : T ≤ 2 / √K := by
    refine tail_le (g := fun b => w b / (b * √b)) (fun b => by have := w_nonneg b; positivity)
      (fun b hb => ?_) hK1
    have hbR : (0 : ℝ) < b := by exact_mod_cast hb
    exact div_le_div_of_nonneg_right (w_le_one b) (by positivity)
  have hdecomp : (Q x : ℝ) - A * √x =
      ∑ b ∈ range (K + 1), w b * ((Nat.sqrt (N / b ^ 3) : ℝ) - √x / (b * √b)) - √x * T := by
    rw [hcount, hA, add_mul, mul_comm (∑ b ∈ range (K + 1), _) √x, mul_sum, mul_comm T √x]
    rw [show ∀ a b c : ℝ, a - (b + c) = (a - b) - c from fun a b c => by ring, ← sum_sub_distrib]
    congr 1
    refine sum_congr rfl fun b _ => ?_
    ring
  -- first part: at most K + 1 ≤ 2 y
  have hfirst : |∑ b ∈ range (K + 1), w b * ((Nat.sqrt (N / b ^ 3) : ℝ) - √x / (b * √b))| ≤ 2 * y := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    have hterm : ∀ b ∈ range (K + 1),
        |w b * ((Nat.sqrt (N / b ^ 3) : ℝ) - √x / (b * √b))| ≤ 1 := by
      intro b _
      rcases Nat.eq_zero_or_pos b with rfl | hb
      · simp [w_zero]
      obtain ⟨h1, h2⟩ := sqrt_floor_div_cube hx0 hb
      rw [abs_mul, abs_of_nonneg (w_nonneg b)]
      have : |(Nat.sqrt (N / b ^ 3) : ℝ) - √x / (b * √b)| ≤ 1 := by
        rw [abs_le]; constructor <;> linarith
      calc w b * _ ≤ 1 * 1 := mul_le_mul (w_le_one b) this (abs_nonneg _) zero_le_one
        _ = 1 := by norm_num
    calc _ ≤ ∑ b ∈ range (K + 1), (1 : ℝ) := sum_le_sum hterm
      _ = K + 1 := by simp
      _ ≤ 2 * y := by linarith
  -- second part: √x · T ≤ 3 y
  have hsecond : √x * T ≤ 3 * y := by
    have hKpos : (0 : ℝ) < K := by exact_mod_cast hK1
    have hsK : 0 < √(K : ℝ) := Real.sqrt_pos.2 hKpos
    calc √x * T ≤ √x * (2 / √K) := mul_le_mul_of_nonneg_left hT2 (Real.sqrt_nonneg x)
      _ ≤ 3 * y := by
        rw [mul_div_assoc', div_le_iff₀ hsK]
        have hl : 0 ≤ √x * 2 := by positivity
        have hr : 0 ≤ 3 * y * √K := by positivity
        rw [← pow_le_pow_iff_left₀ hl hr (by norm_num : (2 : ℕ) ≠ 0), mul_pow, mul_pow,
          Real.sq_sqrt hx0, Real.sq_sqrt hKpos.le, ← hyx]
        have hK1R : (1 : ℝ) ≤ K := by exact_mod_cast hK1
        have h2K : 0 ≤ 2 * (K : ℝ) - y := by linarith
        nlinarith [mul_nonneg (sq_nonneg y) h2K, mul_nonneg (sq_nonneg y) hKpos.le]
  rw [hdecomp]
  calc |_ - √x * T| ≤ |∑ b ∈ range (K + 1), w b * ((Nat.sqrt (N / b ^ 3) : ℝ) - √x / (b * √b))|
        + |√x * T| := abs_sub _ _
    _ ≤ 2 * y + 3 * y := by
        rw [abs_of_nonneg (by positivity : 0 ≤ √x * T)]; linarith
    _ = 5 * y := by ring

end PowerfulFC

namespace PowerfulNumbersDensity

/--
Erdős and Szekeres [ES35] proved that the number of powerful integers up to $x$ satisfies
$$Q(x) = \frac{\zeta(3/2)}{\zeta(3)} x^{1/2} + O(x^{1/3}).$$
In particular $Q(x) \sim \frac{\zeta(3/2)}{\zeta(3)} \sqrt{x}$.
-/
theorem asymptotic_erdos_szekeres :
    (fun x : ℝ => (Q x : ℝ) - A * x ^ ((1 : ℝ) / 2)) =O[atTop]
      fun x => x ^ ((1 : ℝ) / 3) := by
  refine IsBigO.of_bound 5 (eventually_atTop.2 ⟨1, fun x hx => ?_⟩)
  have hx0 : 0 ≤ x := by linarith
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hx0 _),
    ← Real.sqrt_eq_rpow]
  exact PowerfulFC.abs_Q_sub_le hx

end PowerfulNumbersDensity
