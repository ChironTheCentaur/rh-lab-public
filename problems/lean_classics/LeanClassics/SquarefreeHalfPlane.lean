import LeanClassics.SquarefreeRH
import LeanClassics.MertensB
import LeanClassics.QuasiRH

/-!
# Squarefree count under a zero-free half-plane: error `O(N^{1/(3−b)+ε})`

`card_squarefree_sub_le_of_zeroFreeRight`: if ζ has no zero with `Re s > b` (`1/2 ≤ b < 1`), then for every
`ε > 0` there is `C` with `|#{1 ≤ n ≤ N : n squarefree} − 6N/π²| ≤ C N^{1/(3−b)+ε}` for all `N ≥ 1`.

This is the argument of `SquarefreeRH.card_squarefree_sub_le_of_RH` with the Mertens bound `M(n) = O(n^{1/2+ε})`
replaced by `M(n) = O(n^{b+ε})` (`MertensB.mertens_bound_of_zeroFreeRight`). With `|M(n)| ≤ C n^a` for all `n`
(`card_squarefree_sub_le_of_mert`), split `∑_{d ≤ √N} μ(d) ⌊N/d²⌋` at `y = ⌊N^p⌋`, `p = 1/(3−a)`:
the error is `≤ y + 6 C N y^{a−2}`, and `N · (N^p)^{a−2} = N^{1 + p(a−2)} = N^p` because `p(3−a) = 1`.
So the error is `≤ (1 + 24 C) N^{1/(3−a)}`, with no `ε` at this stage.

Instances: `b = 7/8` (`OAIQuasiRH`) gives exponent `8/17 + ε`; `b = bLiu` (`LiuHalfPlane`) gives `1/(3 − bLiu) + ε`.
At `b = 1/2` the exponent is `2/5`, the one `card_squarefree_sub_le_of_RH` proves (`exponent_half`).
-/

open Real Finset ArithmeticFunction Filter
open scoped ArithmeticFunction.Moebius

noncomputable section

namespace LeanClassics.SquarefreeHalfPlane

open LeanClassics.SquarefreeCount LeanClassics.SquarefreeRH LeanClassics.SBMGen

/-- From `M(n) = O(n^a)` (`a ≥ 0`) to `|M(n)| ≤ C n^a` for every `n`. -/
lemma exists_mert_le_of_isBigO {a : ℝ} (ha : 0 ≤ a)
    (h : (fun n : ℕ => ∑ k ∈ Finset.Icc 1 n, (μ k : ℂ)) =O[atTop] fun n : ℕ => (n : ℝ) ^ a) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, |mert n| ≤ C * (n : ℝ) ^ a := by
  obtain ⟨c, hc⟩ := h.bound
  obtain ⟨n₀, hn₀⟩ := Filter.eventually_atTop.1 hc
  refine ⟨max c 0 + n₀, by positivity, fun n => ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [mert, Finset.Ioc_self, sum_empty, abs_zero]
    have : (0 : ℝ) ≤ ((0 : ℕ) : ℝ) ^ a := by positivity
    have : (0 : ℝ) ≤ max c 0 + n₀ := by positivity
    positivity
  have h1 : (1 : ℝ) ≤ (n : ℝ) ^ a := Real.one_le_rpow (by exact_mod_cast hn) ha
  have hpos : (0 : ℝ) ≤ (n : ℝ) ^ a := by positivity
  rcases lt_or_ge n n₀ with hlt | hge
  · have : |mert n| ≤ n₀ := (abs_mert_le n).trans (by exact_mod_cast hlt.le)
    nlinarith [le_max_right c 0]
  · have h := hn₀ n hge
    have e : (∑ k ∈ Finset.Icc 1 n, (μ k : ℂ)) = ((mert n : ℝ) : ℂ) := by
      rw [mert, ← Finset.Icc_add_one_left_eq_Ioc, zero_add]; push_cast; rfl
    rw [e, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hpos] at h
    have : c * (n : ℝ) ^ a ≤ max c 0 * (n : ℝ) ^ a :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) hpos
    have : (0 : ℝ) ≤ (n₀ : ℝ) * (n : ℝ) ^ a := by positivity
    nlinarith

/-- **Squarefree count from any power Mertens bound.** If `|M(n)| ≤ C n^a` for all `n` (`0 < a ≤ 1`), then
`|#{1 ≤ n ≤ N : n squarefree} − 6N/π²| ≤ (1 + 24 C) N^{1/(3−a)}` for every `N ≥ 1`. -/
theorem card_squarefree_sub_le_of_mert {C a : ℝ} (hC : 0 ≤ C) (ha0 : 0 < a) (ha1 : a ≤ 1)
    (hM : ∀ n : ℕ, |mert n| ≤ C * (n : ℝ) ^ a) (N : ℕ) (hN : 1 ≤ N) :
    |((((Ioc 0 N).filter Squarefree).card : ℕ) : ℝ) - 6 * N / π ^ 2| ≤
      (1 + 24 * C) * (N : ℝ) ^ (1 / (3 - a)) := by
  have h3a : 0 < 3 - a := by linarith
  set p : ℝ := 1 / (3 - a) with hpdef
  have hp0 : 0 < p := by positivity
  have hp2 : 2 * p ≤ 1 := by
    have e2 : 2 * p = 2 / (3 - a) := by rw [hpdef]; ring
    rw [e2, div_le_one h3a]; linarith
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hN0 : (0 : ℝ) < N := by linarith
  set x : ℝ := (N : ℝ) ^ p with hxdef
  set y : ℕ := ⌊x⌋₊ with hydef
  have hx1 : 1 ≤ x := Real.one_le_rpow hN1 hp0.le
  have hy1 : 1 ≤ y := Nat.le_floor (by simpa using hx1)
  have hyr : (1 : ℝ) ≤ y := by exact_mod_cast hy1
  have hyx : (y : ℝ) ≤ x := Nat.floor_le (by linarith)
  have hxy : x ≤ 2 * y := by have := Nat.lt_floor_add_one x; linarith
  have hyR : y ≤ Nat.sqrt N := by
    rw [Nat.le_sqrt]
    have hxx : x * x = (N : ℝ) ^ (2 * p) := by
      rw [hxdef, ← Real.rpow_add hN0]; ring_nf
    have h2p : (N : ℝ) ^ (2 * p) ≤ N := by
      have := Real.rpow_le_rpow_of_exponent_le hN1 hp2
      simpa using this
    have hy0 : (0 : ℝ) ≤ y := by positivity
    have : (y : ℝ) * y ≤ N := by nlinarith
    exact_mod_cast this
  -- the count as `∑_{d ≤ √N} μ(d) ⌊N/d²⌋`, split at `y`
  have hcZ : ((((Ioc 0 N).filter Squarefree).card : ℕ) : ℤ) =
      ∑ d ∈ Ioc 0 (Nat.sqrt N), (μ d : ℤ) * ((N / (d * d) : ℕ) : ℤ) := by
    rw [← sum_moebius_sq_eq, sum_congr rfl (fun n _ => moebius_sq), sum_boole]
  have hc : ((((Ioc 0 N).filter Squarefree).card : ℕ) : ℝ) =
      ∑ d ∈ Ioc 0 (Nat.sqrt N), (μ d : ℝ) * ((N / (d * d) : ℕ) : ℝ) := by
    have := congrArg (fun z : ℤ => (z : ℝ)) hcZ
    push_cast at this
    exact this
  have hsplit := sum_Ioc_consecutive (fun d => (μ d : ℝ) * ((N / (d * d) : ℕ) : ℝ))
    (Nat.zero_le y) hyR
  set A := ∑ d ∈ Ioc 0 y, (μ d : ℝ) * ((N / (d * d) : ℕ) : ℝ)
  set B := ∑ d ∈ Ioc y (Nat.sqrt N), (μ d : ℝ) * ((N / (d * d) : ℕ) : ℝ)
  set S := ∑ d ∈ Ioc 0 y, (μ d : ℝ) / (d : ℝ) ^ 2
  set Y := (y : ℝ) ^ (a - 2)
  have E1 : |(N : ℝ) * S - A| ≤ y := by
    have := abs_floor_sum_le N (Ioc 0 y) fun d hd => (mem_Ioc.1 hd).1
    simpa using this
  have E2 : |6 / π ^ 2 - S| ≤ 3 * C * Y := abs_tail_le hC ha0 ha1 hM hy1
  have E3 : |B| ≤ 3 * C * N * Y := abs_sum_Ioc_le hC ha0 ha1 hM N hy1
  have hmain : |((((Ioc 0 N).filter Squarefree).card : ℕ) : ℝ) - 6 * N / π ^ 2| ≤
      y + 6 * C * N * Y := by
    rw [hc, ← hsplit]
    have e : A + B - 6 * N / π ^ 2 = -((N : ℝ) * S - A) - N * (6 / π ^ 2 - S) + B := by ring
    rw [e]
    have h2 : |(N : ℝ) * (6 / π ^ 2 - S)| ≤ N * (3 * C * Y) := by
      rw [abs_mul, abs_of_nonneg hN0.le]; exact mul_le_mul_of_nonneg_left E2 hN0.le
    calc |-((N : ℝ) * S - A) - N * (6 / π ^ 2 - S) + B|
        ≤ |(N : ℝ) * S - A| + |(N : ℝ) * (6 / π ^ 2 - S)| + |B| := by
          refine (abs_add_le _ _).trans ?_
          gcongr
          refine (abs_sub _ _).trans ?_
          rw [abs_neg]
      _ ≤ y + N * (3 * C * Y) + 3 * C * N * Y := by gcongr
      _ = y + 6 * C * N * Y := by ring
  -- `Y ≤ 4 x^{a−2}` and `N x^{a−2} = N^p`
  have hYle : Y ≤ 4 * x ^ (a - 2) := by
    have hx2 : 0 < x / 2 := by linarith
    have h1 : Y ≤ (x / 2) ^ (a - 2) :=
      Real.rpow_le_rpow_of_nonpos hx2 (by linarith) (by linarith)
    have h2 : (x / 2) ^ (a - 2) = x ^ (a - 2) * (2 : ℝ) ^ (2 - a) := by
      rw [Real.div_rpow (by linarith) (by norm_num), div_eq_mul_inv, ← Real.rpow_neg (by norm_num),
        neg_sub]
    have h3 : (2 : ℝ) ^ (2 - a) ≤ 4 := by
      have := Real.rpow_le_rpow_of_exponent_le (show (1 : ℝ) ≤ 2 by norm_num)
        (show 2 - a ≤ 2 by linarith)
      norm_num at this ⊢; exact this
    have hxa : 0 ≤ x ^ (a - 2) := by positivity
    rw [h2] at h1
    nlinarith
  have hNx : (N : ℝ) * x ^ (a - 2) = (N : ℝ) ^ p := by
    have hexp : 1 + p * (a - 2) = p := by
      rw [hpdef]; field_simp; ring
    rw [hxdef, ← Real.rpow_mul hN0.le, ← Real.rpow_one_add' hN0.le (by rw [hexp]; exact hp0.ne'),
      hexp]
  calc |((((Ioc 0 N).filter Squarefree).card : ℕ) : ℝ) - 6 * N / π ^ 2|
      ≤ y + 6 * C * N * Y := hmain
    _ ≤ (N : ℝ) ^ p + 6 * C * (4 * (N : ℝ) ^ p) := by
        have h2 : (N : ℝ) * Y ≤ 4 * (N : ℝ) ^ p := by
          calc (N : ℝ) * Y ≤ N * (4 * x ^ (a - 2)) := mul_le_mul_of_nonneg_left hYle hN0.le
            _ = 4 * (N * x ^ (a - 2)) := by ring
            _ = 4 * (N : ℝ) ^ p := by rw [hNx]
        have : 6 * C * N * Y = 6 * C * (N * Y) := by ring
        rw [this]
        gcongr
    _ = (1 + 24 * C) * (N : ℝ) ^ p := by ring

/-- `1/(3 − (b + e)) ≤ 1/(3 − b) + e` for `b < 1` and `0 < e ≤ 1 − b`. -/
lemma exponent_le {b e : ℝ} (hb₁ : b < 1) (he0 : 0 < e) (he1 : e ≤ 1 - b) :
    1 / (3 - (b + e)) ≤ 1 / (3 - b) + e := by
  have h1 : 0 < 3 - (b + e) := by linarith
  have h2 : 0 < 3 - b := by linarith
  set q : ℝ := 1 / (3 - b) with hqdef
  have hq : q * (3 - b) = 1 := by rw [hqdef]; field_simp
  have hq0 : 0 < q := by positivity
  have hqh : q ≤ 1 / 2 := by
    rw [hqdef]; exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  rw [div_le_iff₀ h1]
  have hk : q ≤ 3 - (b + e) := by linarith
  nlinarith [mul_le_mul_of_nonneg_left hk he0.le]

/-- **Squarefree count under a zero-free half-plane.** If ζ has no zero with `Re s > b` (`1/2 ≤ b < 1`), then for
every `ε > 0` there is `C` with `|#{1 ≤ n ≤ N : n squarefree} − 6N/π²| ≤ C N^{1/(3−b)+ε}` for all `N ≥ 1`. -/
theorem card_squarefree_sub_le_of_zeroFreeRight {b : ℝ} (hH : ZeroFreeRight b) (hb₀ : 1 / 2 ≤ b)
    (hb₁ : b < 1) :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ N : ℕ, 1 ≤ N →
      |((((Ioc 0 N).filter Squarefree).card : ℕ) : ℝ) - 6 * N / π ^ 2| ≤
        C * (N : ℝ) ^ (1 / (3 - b) + ε) := by
  intro ε hε
  set e : ℝ := min ε (1 - b) with hedef
  have he0 : 0 < e := lt_min hε (by linarith)
  have he1 : e ≤ 1 - b := min_le_right _ _
  have heε : e ≤ ε := min_le_left _ _
  obtain ⟨C, hC, hM⟩ := exists_mert_le_of_isBigO (a := b + e) (by linarith)
    (MertensB.mertens_bound_of_zeroFreeRight hH hb₀ hb₁ e he0)
  refine ⟨1 + 24 * C, fun N hN => ?_⟩
  have h := card_squarefree_sub_le_of_mert hC (a := b + e) (by linarith) (by linarith) hM N hN
  refine h.trans (mul_le_mul_of_nonneg_left ?_ (by linarith))
  apply Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN)
  have := exponent_le hb₁ he0 he1
  linarith

/-- The exponent at `b = 7/8`. -/
lemma exponent_seven_eighths : (1 : ℝ) / (3 - 7 / 8) = 8 / 17 := by norm_num

/-- Control: the exponent at `b = 1/2` is `2/5`, the one `card_squarefree_sub_le_of_RH` proves. -/
lemma exponent_half : (1 : ℝ) / (3 - 1 / 2) = 2 / 5 := by norm_num

/-- **`b = 7/8`:** under `OAIQuasiRH`, the squarefree error is `O(N^{8/17+ε})` for every `ε > 0`. -/
theorem card_squarefree_sub_le_of_oai (H : QuasiRH.OAIQuasiRH) :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ N : ℕ, 1 ≤ N →
      |((((Ioc 0 N).filter Squarefree).card : ℕ) : ℝ) - 6 * N / π ^ 2| ≤
        C * (N : ℝ) ^ ((8 : ℝ) / 17 + ε) := by
  have h := card_squarefree_sub_le_of_zeroFreeRight (QuasiRH.zeroFreeRight_of_oai H)
    (by norm_num) (by norm_num)
  rwa [exponent_seven_eighths] at h

/-- **`b = bLiu`:** under `LiuHalfPlane`, the squarefree error is `O(N^{1/(3−bLiu)+ε})` for every `ε > 0`. -/
theorem card_squarefree_sub_le_of_liu (H : QuasiRH.LiuHalfPlane) :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ N : ℕ, 1 ≤ N →
      |((((Ioc 0 N).filter Squarefree).card : ℕ) : ℝ) - 6 * N / π ^ 2| ≤
        C * (N : ℝ) ^ (1 / (3 - QuasiRH.bLiu) + ε) :=
  card_squarefree_sub_le_of_zeroFreeRight (QuasiRH.zeroFreeRight_of_liu H)
    (by norm_num [QuasiRH.bLiu]) (by norm_num [QuasiRH.bLiu])

end LeanClassics.SquarefreeHalfPlane
