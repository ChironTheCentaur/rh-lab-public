import LeanClassics.VanDerCorputSecond
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Order.Interval.Finset.Defs

/-!
# Van der Corput estimates, rung V3: the Weyl–van der Corput inequality (the A-process)

For `u : ℕ → ℂ`, `N : ℕ` and `1 ≤ H`, put `C(d) = ∑_{0 ≤ k, k + d < N} u(k + d) · conj(u k)` (`corr u N d`,
with `u` extended by `0` outside `[0, N)`). Then

* `weyl_van_der_corput` (Graham–Kolesnik, *Van der Corput's method of exponential sums*, Lemma 2.5):
  `‖∑_{n<N} u n‖² ≤ (N + H − 1)/H · Re ∑_{|d|<H} (1 − |d|/H) C(d)`;
* `weyl_van_der_corput_norm`, the form used to feed the second-derivative test:
  `‖∑_{n<N} u n‖² ≤ (N + H − 1)/H · (∑_{n<N} ‖u n‖² + 2 ∑_{1 ≤ h < H} (1 − h/H) ‖∑_{n<N−h} u(n + h) conj(u n)‖)`;
* `weyl_van_der_corput_unimodular`: the same with `∑ ‖u n‖² = N` when every `‖u n‖ = 1`.

Proof. Extend `u` by zero to `v : ℤ → ℂ`. Over the `N + H − 1` windows `[r, r + H)`, `1 − H ≤ r < N`,
`H · ∑ u = ∑_r ∑_{h<H} v(r + h)`. Cauchy–Schwarz over `r` gives
`H² ‖∑ u‖² ≤ (N + H − 1) ∑_r ‖∑_h v(r + h)‖²`; expanding the square and summing over `r` first turns the right
side into `∑_{h, h' < H} C(h − h')`, and there are `H − |d|` pairs with `h − h' = d`.
All reindexing goes through `finsum` over `ℤ` (shift invariance `finsum_comp_equiv`), so no ℕ subtraction appears
inside the argument.
-/

namespace LeanClassics.VanDerCorput

open Finset

/-- `u` on `[0, N)`, extended by zero to `ℤ`. -/
noncomputable def zext (u : ℕ → ℂ) (N : ℕ) (k : ℤ) : ℂ := if 0 ≤ k ∧ k < N then u k.toNat else 0

theorem zext_ne {u : ℕ → ℂ} {N : ℕ} {k : ℤ} (h : zext u N k ≠ 0) : 0 ≤ k ∧ k < (N : ℤ) := by
  unfold zext at h
  split_ifs at h with hk
  · exact hk
  · exact absurd rfl h

theorem zext_nat (u : ℕ → ℂ) {N n : ℕ} (hn : n < N) : zext u N n = u n := by
  have : (n : ℤ) < N := by exact_mod_cast hn
  simp [zext, this]

/-- The correlation `C(d) = ∑_{k ∈ [0, N)} v(k + d) · conj(v k)` of the zero extension `v` of `u`. -/
noncomputable def corr (u : ℕ → ℂ) (N : ℕ) (d : ℤ) : ℂ :=
  ∑ k ∈ Ico (0 : ℤ) N, zext u N (k + d) * starRingEnd ℂ (zext u N k)

/-- A sum over `[a, b)` of a function supported there is its `finsum`. -/
theorem sum_Ico_eq_finsum (g : ℤ → ℂ) (a b : ℤ) (hg : ∀ k, g k ≠ 0 → a ≤ k ∧ k < b) :
    ∑ k ∈ Ico a b, g k = ∑ᶠ k, g k := by
  refine (finsum_eq_sum_of_support_subset g fun k hk => ?_).symm
  simpa [Finset.mem_Ico] using hg k hk

/-- Reindexing by a shift: both sums are the `finsum` of `g`. -/
theorem sum_Ico_shift (g : ℤ → ℂ) (c a b a' b' : ℤ) (h1 : ∀ k, g (k + c) ≠ 0 → a ≤ k ∧ k < b)
    (h2 : ∀ k, g k ≠ 0 → a' ≤ k ∧ k < b') :
    ∑ k ∈ Ico a b, g (k + c) = ∑ k ∈ Ico a' b', g k := by
  rw [sum_Ico_eq_finsum (fun k => g (k + c)) a b h1, sum_Ico_eq_finsum g a' b' h2]
  exact finsum_comp_equiv (Equiv.addRight c)

theorem sum_Ico_int_eq_range (g : ℤ → ℂ) (N : ℕ) :
    ∑ k ∈ Ico (0 : ℤ) N, g k = ∑ n ∈ range N, g n := by
  refine sum_nbij' (fun k => k.toNat) (fun n => (n : ℤ)) ?_ ?_ ?_ ?_ ?_
  · intro k hk
    simp only [mem_Ico, mem_range] at hk ⊢
    omega
  · intro n hn
    simp only [mem_Ico, mem_range] at hn ⊢
    omega
  · intro k hk
    simp only [mem_Ico] at hk
    exact Int.toNat_of_nonneg hk.1
  · intro n _
    simp
  · intro k hk
    simp only [mem_Ico] at hk
    rw [Int.toNat_of_nonneg hk.1]

theorem sum_zext (u : ℕ → ℂ) (N : ℕ) : ∑ k ∈ Ico (0 : ℤ) N, zext u N k = ∑ n ∈ range N, u n := by
  rw [sum_Ico_int_eq_range]
  exact sum_congr rfl fun n hn => zext_nat u (mem_range.mp hn)

/-- `H · ∑ u = ∑_{1 − H ≤ r < N} ∑_{0 ≤ h < H} v(r + h)`. -/
theorem sum_windows (u : ℕ → ℂ) (N H : ℕ) :
    ∑ r ∈ Ico (1 - (H : ℤ)) N, ∑ h ∈ Ico (0 : ℤ) H, zext u N (r + h) =
      (H : ℂ) * ∑ n ∈ range N, u n := by
  rw [sum_comm]
  have key : ∀ h ∈ Ico (0 : ℤ) H,
      ∑ r ∈ Ico (1 - (H : ℤ)) N, zext u N (r + h) = ∑ n ∈ range N, u n := by
    intro h hh
    rw [mem_Ico] at hh
    rw [sum_Ico_shift (zext u N) h (1 - H) N 0 N (fun k hk => ?_) (fun k hk => zext_ne hk), sum_zext]
    have := zext_ne hk
    omega
  rw [sum_congr rfl key, sum_const, Int.card_Ico, sub_zero, Int.toNat_natCast, nsmul_eq_mul]

/-- The window cross terms are correlations: `∑_r v(r + h) conj(v(r + h')) = C(h − h')`. -/
theorem sum_window_cross (u : ℕ → ℂ) (N H : ℕ) (h h' : ℤ) (hh' : 0 ≤ h' ∧ h' < H) :
    ∑ r ∈ Ico (1 - (H : ℤ)) N, zext u N (r + h) * starRingEnd ℂ (zext u N (r + h')) =
      corr u N (h - h') := by
  set G : ℤ → ℂ := fun k => zext u N (k + (h - h')) * starRingEnd ℂ (zext u N k) with hG
  have e : ∀ r : ℤ, zext u N (r + h) * starRingEnd ℂ (zext u N (r + h')) = G (r + h') := by
    intro r
    simp only [hG]
    rw [show r + h' + (h - h') = r + h by ring]
  simp_rw [e]
  rw [sum_Ico_shift G h' (1 - H) N 0 N (fun k hk => ?_) (fun k hk => ?_)]
  · rfl
  · have := zext_ne ((map_ne_zero _).mp (right_ne_zero_of_mul hk))
    omega
  · exact zext_ne ((map_ne_zero _).mp (right_ne_zero_of_mul hk))

/-- Counting the pairs `(h, h') ∈ [0, H)²` with `h − h' = d`:
`∑_{h, h' < H} F(h − h') = ∑_{|d| < H} (H − |d|) F(d)`. -/
theorem sum_sum_sub (F : ℤ → ℂ) (H : ℕ) :
    ∑ h ∈ Ico (0 : ℤ) H, ∑ h' ∈ Ico (0 : ℤ) H, F (h - h') =
      ∑ d ∈ Ioo (-(H : ℤ)) H, (((H : ℤ) - |d| : ℤ) : ℂ) * F d := by
  rw [sum_comm]
  have inner : ∀ h' ∈ Ico (0 : ℤ) H, ∑ h ∈ Ico (0 : ℤ) H, F (h - h') =
      ∑ d ∈ Ioo (-(H : ℤ)) H, if 0 ≤ d + h' ∧ d + h' < H then F d else 0 := by
    intro h' hh'
    rw [← sum_filter]
    simp only [mem_Ico] at hh'
    refine sum_nbij' (fun h => h - h') (fun d => d + h') ?_ ?_ ?_ ?_ ?_
    · intro x hx
      simp only [mem_Ico, mem_filter, mem_Ioo] at hx ⊢
      omega
    · intro x hx
      simp only [mem_Ico, mem_filter, mem_Ioo] at hx ⊢
      omega
    · intro x _
      simp
    · intro x _
      simp
    · intro x _
      rfl
  rw [sum_congr rfl inner, sum_comm]
  refine sum_congr rfl fun d hd => ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  congr 1
  simp only [mem_Ioo] at hd
  have hc : (((Ico (0 : ℤ) H).filter fun h' => 0 ≤ d + h' ∧ d + h' < H).card : ℤ) = H - |d| := by
    rcases le_or_gt 0 d with hd0 | hd0
    · have : (Ico (0 : ℤ) H).filter (fun h' => 0 ≤ d + h' ∧ d + h' < H) = Ico 0 (H - d) := by
        ext x
        simp only [mem_filter, mem_Ico]
        omega
      rw [this, Int.card_Ico, abs_of_nonneg hd0, Int.toNat_of_nonneg (by omega)]
      ring
    · have : (Ico (0 : ℤ) H).filter (fun h' => 0 ≤ d + h' ∧ d + h' < H) = Ico (-d) H := by
        ext x
        simp only [mem_filter, mem_Ico]
        omega
      rw [this, Int.card_Ico, abs_of_neg hd0, Int.toNat_of_nonneg (by omega)]
  rw [← hc]
  push_cast
  rfl

/-- The core inequality: `H² ‖∑ u‖² ≤ (N + H − 1) · Re ∑_{|d|<H} (H − |d|) C(d)`. -/
theorem weyl_van_der_corput_core (u : ℕ → ℂ) (N H : ℕ) (hH : 1 ≤ H) :
    (H : ℝ) ^ 2 * ‖∑ n ∈ range N, u n‖ ^ 2 ≤
      (N + H - 1) * (∑ d ∈ Ioo (-(H : ℤ)) H, (((H : ℤ) - |d| : ℤ) : ℂ) * corr u N d).re := by
  set W : ℤ → ℂ := fun r => ∑ h ∈ Ico (0 : ℤ) H, zext u N (r + h) with hW
  set R := Ico (1 - (H : ℤ)) N with hR
  have h1 : ∑ r ∈ R, W r = (H : ℂ) * ∑ n ∈ range N, u n := sum_windows u N H
  have hcardZ : ((R.card : ℕ) : ℤ) = N + H - 1 := by
    rw [hR, Int.card_Ico, Int.toNat_of_nonneg (by omega)]
    ring
  have hcard : ((R.card : ℕ) : ℝ) = N + H - 1 := by
    have := congrArg (fun z : ℤ => (z : ℝ)) hcardZ
    push_cast at this
    exact this
  have h2 : ‖(H : ℂ) * ∑ n ∈ range N, u n‖ ^ 2 ≤ (R.card : ℝ) * ∑ r ∈ R, ‖W r‖ ^ 2 := by
    rw [← h1]
    calc ‖∑ r ∈ R, W r‖ ^ 2 ≤ (∑ r ∈ R, ‖W r‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
      _ ≤ (R.card : ℝ) * ∑ r ∈ R, ‖W r‖ ^ 2 := sq_sum_le_card_mul_sum_sq
  have e1 : ∀ r, ‖W r‖ ^ 2 = (W r * starRingEnd ℂ (W r)).re := by
    intro r
    rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  have h3 : ∑ r ∈ R, ‖W r‖ ^ 2 =
      (∑ d ∈ Ioo (-(H : ℤ)) H, (((H : ℤ) - |d| : ℤ) : ℂ) * corr u N d).re := by
    rw [sum_congr rfl fun r _ => e1 r, ← Complex.re_sum]
    congr 1
    calc ∑ r ∈ R, W r * starRingEnd ℂ (W r)
        = ∑ r ∈ R, ∑ h ∈ Ico (0 : ℤ) H, ∑ h' ∈ Ico (0 : ℤ) H,
            zext u N (r + h) * starRingEnd ℂ (zext u N (r + h')) := by
          simp only [hW, map_sum, sum_mul_sum]
      _ = ∑ h ∈ Ico (0 : ℤ) H, ∑ h' ∈ Ico (0 : ℤ) H, ∑ r ∈ R,
            zext u N (r + h) * starRingEnd ℂ (zext u N (r + h')) := by
          rw [sum_comm]
          exact sum_congr rfl fun h _ => sum_comm
      _ = ∑ h ∈ Ico (0 : ℤ) H, ∑ h' ∈ Ico (0 : ℤ) H, corr u N (h - h') := by
          refine sum_congr rfl fun h _ => sum_congr rfl fun h' hh' => ?_
          exact sum_window_cross u N H h h' (mem_Ico.mp hh')
      _ = _ := sum_sum_sub _ H
  rw [norm_mul, Complex.norm_natCast, mul_pow, hcard, h3] at h2
  exact h2

/-- **Weyl–van der Corput inequality** (Graham–Kolesnik Lemma 2.5), for `1 ≤ H`:
`‖∑_{n<N} u n‖² ≤ (N + H − 1)/H · Re ∑_{|d|<H} (1 − |d|/H) C(d)`. -/
theorem weyl_van_der_corput (u : ℕ → ℂ) (N H : ℕ) (hH : 1 ≤ H) :
    ‖∑ n ∈ range N, u n‖ ^ 2 ≤
      (N + H - 1) / H * (∑ d ∈ Ioo (-(H : ℤ)) H, (1 - ((|d| : ℤ) : ℂ) / H) * corr u N d).re := by
  have core := weyl_van_der_corput_core u N H hH
  have hHpos : (0 : ℝ) < H := by exact_mod_cast hH
  have hHC : (H : ℂ) ≠ 0 := by exact_mod_cast (by omega : H ≠ 0)
  set X := (∑ d ∈ Ioo (-(H : ℤ)) H, (1 - ((|d| : ℤ) : ℂ) / H) * corr u N d) with hX
  have e : (∑ d ∈ Ioo (-(H : ℤ)) H, (((H : ℤ) - |d| : ℤ) : ℂ) * corr u N d) = (H : ℂ) * X := by
    rw [hX, mul_sum]
    refine sum_congr rfl fun d _ => ?_
    push_cast
    field_simp
  have e2 : ((H : ℂ) * X).re = H * X.re := by simp [Complex.mul_re]
  rw [e, e2] at core
  rw [div_mul_eq_mul_div, le_div_iff₀ hHpos]
  nlinarith [sq_nonneg ‖∑ n ∈ range N, u n‖]

/-- `C(−d) = conj C(d)`. -/
theorem corr_neg (u : ℕ → ℂ) (N : ℕ) (d : ℤ) :
    corr u N (-d) = starRingEnd ℂ (corr u N d) := by
  unfold corr
  rw [map_sum]
  simp_rw [map_mul, Complex.conj_conj]
  rw [sum_Ico_eq_finsum _ 0 N fun k hk => zext_ne ((map_ne_zero _).mp (right_ne_zero_of_mul hk)),
    sum_Ico_eq_finsum _ 0 N fun k hk => zext_ne (right_ne_zero_of_mul hk)]
  rw [← finsum_comp_equiv (Equiv.addRight (-d))
    (f := fun k => starRingEnd ℂ (zext u N (k + d)) * zext u N k)]
  refine finsum_congr fun k => ?_
  simp only [Equiv.coe_addRight, neg_add_cancel_right]
  ring

/-- For `h ≥ 0`, `C(h) = ∑_{n < N − h} u(n + h) conj(u n)`. -/
theorem corr_nat (u : ℕ → ℂ) (N h : ℕ) :
    corr u N h = ∑ n ∈ range (N - h), u (n + h) * starRingEnd ℂ (u n) := by
  unfold corr
  have hs : ∀ k, zext u N (k + h) * starRingEnd ℂ (zext u N k) ≠ 0 →
      0 ≤ k ∧ k < (N : ℤ) ∧ k + h < N := by
    intro k hk
    have h1 := zext_ne (left_ne_zero_of_mul hk)
    have h2 := zext_ne ((map_ne_zero _).mp (right_ne_zero_of_mul hk))
    omega
  rw [sum_Ico_eq_finsum _ 0 N fun k hk => by have := hs k hk; omega,
    ← sum_Ico_eq_finsum _ 0 ((N - h : ℕ) : ℤ) fun k hk => by have := hs k hk; omega,
    sum_Ico_int_eq_range]
  refine sum_congr rfl fun n hn => ?_
  rw [mem_range] at hn
  rw [show ((n : ℤ) + h) = ((n + h : ℕ) : ℤ) by push_cast; ring, zext_nat u (by omega),
    zext_nat u (by omega)]

/-- A sum over `(−H, H)` of an even function. -/
theorem sum_Ioo_even (φ : ℤ → ℝ) (hφ : ∀ d, φ (-d) = φ d) (H : ℕ) (hH : 1 ≤ H) :
    ∑ d ∈ Ioo (-(H : ℤ)) H, φ d = φ 0 + 2 * ∑ h ∈ Ico 1 H, φ h := by
  have hsplit : Ioo (-(H : ℤ)) H = (Ioo (-(H : ℤ)) 0 ∪ {0}) ∪ Ioo 0 H := by
    ext x
    simp only [mem_union, mem_Ioo, mem_singleton]
    omega
  have pos : ∑ d ∈ Ioo (0 : ℤ) H, φ d = ∑ h ∈ Ico 1 H, φ h := by
    refine sum_nbij' (fun d => d.toNat) (fun h => (h : ℤ)) ?_ ?_ ?_ ?_ ?_
    · intro x hx
      simp only [mem_Ioo, mem_Ico] at hx ⊢
      omega
    · intro x hx
      simp only [mem_Ioo, mem_Ico] at hx ⊢
      omega
    · intro x hx
      simp only [mem_Ioo] at hx
      exact Int.toNat_of_nonneg hx.1.le
    · intro x _
      simp
    · intro x hx
      simp only [mem_Ioo] at hx
      rw [Int.toNat_of_nonneg hx.1.le]
  have neg : ∑ d ∈ Ioo (-(H : ℤ)) 0, φ d = ∑ h ∈ Ico 1 H, φ h := by
    refine sum_nbij' (fun d => (-d).toNat) (fun h => -(h : ℤ)) ?_ ?_ ?_ ?_ ?_
    · intro x hx
      simp only [mem_Ioo, mem_Ico] at hx ⊢
      omega
    · intro x hx
      simp only [mem_Ioo, mem_Ico] at hx ⊢
      omega
    · intro x hx
      simp only [mem_Ioo] at hx
      rw [Int.toNat_of_nonneg (by omega)]
      ring
    · intro x _
      simp
    · intro x hx
      simp only [mem_Ioo] at hx
      rw [Int.toNat_of_nonneg (by omega), hφ]
  rw [hsplit, sum_union, sum_union, sum_singleton, pos, neg]
  · ring
  · exact disjoint_left.mpr fun a ha hb => by simp only [mem_Ioo, mem_singleton] at ha hb; omega
  · exact disjoint_left.mpr fun a ha hb => by
      simp only [mem_union, mem_Ioo, mem_singleton] at ha hb; omega

/-- **Weyl–van der Corput, norm form**: for `1 ≤ H`,
`‖∑_{n<N} u n‖² ≤ (N + H − 1)/H · (∑_{n<N} ‖u n‖² + 2 ∑_{1 ≤ h < H} (1 − h/H) ‖∑_{n<N−h} u(n + h) conj(u n)‖)`. -/
theorem weyl_van_der_corput_norm (u : ℕ → ℂ) (N H : ℕ) (hH : 1 ≤ H) :
    ‖∑ n ∈ range N, u n‖ ^ 2 ≤
      (N + H - 1) / H * (∑ n ∈ range N, ‖u n‖ ^ 2 +
        2 * ∑ h ∈ Ico 1 H, (1 - (h : ℝ) / H) *
          ‖∑ n ∈ range (N - h), u (n + h) * starRingEnd ℂ (u n)‖) := by
  have core := weyl_van_der_corput_core u N H hH
  have hHpos : (0 : ℝ) < H := by exact_mod_cast hH
  have hNH : (0 : ℝ) ≤ N + H - 1 := by
    have : (1 : ℝ) ≤ H := by exact_mod_cast hH
    have : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    linarith
  set φ : ℤ → ℝ := fun d => ((H : ℝ) - |(d : ℝ)|) * ‖corr u N d‖ with hφ
  -- Re ∑ (H − |d|) C(d) ≤ ∑ (H − |d|) ‖C(d)‖
  have step1 : (∑ d ∈ Ioo (-(H : ℤ)) H, (((H : ℤ) - |d| : ℤ) : ℂ) * corr u N d).re ≤
      ∑ d ∈ Ioo (-(H : ℤ)) H, φ d := by
    refine (Complex.re_le_norm _).trans ((norm_sum_le _ _).trans (sum_le_sum fun d hd => ?_))
    simp only [mem_Ioo] at hd
    rw [norm_mul, Complex.norm_intCast, abs_of_nonneg (by
      have : |d| < H := abs_lt.mpr hd
      exact_mod_cast (by omega : (0 : ℤ) ≤ (H : ℤ) - |d|))]
    simp [hφ, Int.cast_abs]
  have heven : ∀ d, φ (-d) = φ d := by
    intro d
    simp only [hφ, Int.cast_neg, abs_neg, corr_neg, Complex.norm_conj]
  have step2 := sum_Ioo_even φ heven H hH
  have hφ0 : φ 0 ≤ H * ∑ n ∈ range N, ‖u n‖ ^ 2 := by
    simp only [hφ, Int.cast_zero, abs_zero, sub_zero]
    refine mul_le_mul_of_nonneg_left ?_ hHpos.le
    have := corr_nat u N 0
    simp only [Nat.cast_zero, Nat.sub_zero, add_zero] at this
    rw [this]
    refine (norm_sum_le _ _).trans (le_of_eq (sum_congr rfl fun n _ => ?_))
    rw [norm_mul, Complex.norm_conj, sq]
  have hφh : ∀ h ∈ Ico 1 H, φ h = H * ((1 - (h : ℝ) / H) *
      ‖∑ n ∈ range (N - h), u (n + h) * starRingEnd ℂ (u n)‖) := by
    intro h _
    simp only [hφ, Int.cast_natCast, corr_nat]
    rw [abs_of_nonneg (Nat.cast_nonneg h)]
    field_simp
  rw [sum_congr rfl hφh, ← mul_sum] at step2
  have bound : (H : ℝ) ^ 2 * ‖∑ n ∈ range N, u n‖ ^ 2 ≤ (N + H - 1) * (H * (∑ n ∈ range N, ‖u n‖ ^ 2 +
        2 * ∑ h ∈ Ico 1 H, (1 - (h : ℝ) / H) *
          ‖∑ n ∈ range (N - h), u (n + h) * starRingEnd ℂ (u n)‖)) := by
    refine core.trans (mul_le_mul_of_nonneg_left ?_ hNH)
    rw [step2] at step1
    linarith
  rw [div_mul_eq_mul_div, le_div_iff₀ hHpos]
  nlinarith [sq_nonneg ‖∑ n ∈ range N, u n‖]

/-- **Weyl–van der Corput for unimodular terms** (`‖u n‖ = 1` for `n < N`), the form the third-derivative test
uses: `‖∑_{n<N} u n‖² ≤ (N + H − 1)/H · (N + 2 ∑_{1 ≤ h < H} (1 − h/H) ‖∑_{n<N−h} u(n + h) conj(u n)‖)`. -/
theorem weyl_van_der_corput_unimodular (u : ℕ → ℂ) (N H : ℕ) (hH : 1 ≤ H)
    (hu : ∀ n < N, ‖u n‖ = 1) :
    ‖∑ n ∈ range N, u n‖ ^ 2 ≤
      (N + H - 1) / H * (N + 2 * ∑ h ∈ Ico 1 H, (1 - (h : ℝ) / H) *
          ‖∑ n ∈ range (N - h), u (n + h) * starRingEnd ℂ (u n)‖) := by
  have := weyl_van_der_corput_norm u N H hH
  have hN : ∑ n ∈ range N, ‖u n‖ ^ 2 = N := by
    rw [sum_congr rfl fun n hn => by rw [hu n (mem_range.mp hn), one_pow]]
    simp
  rwa [hN] at this

end LeanClassics.VanDerCorput
