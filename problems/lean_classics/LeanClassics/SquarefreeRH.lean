import LeanClassics.SquarefreeCount
import LeanClassics.MertensRH

/-!
# Under RH, `#{n ≤ N squarefree} = 6N/π² + O(N^{2/5 + ε})`

`card_squarefree_sub_le_of_RH`: under the Riemann hypothesis, for every `ε > 0` there is `C` with
`|#{1 ≤ n ≤ N : n squarefree} − 6N/π²| ≤ C N^{2/5+ε}` for every `N ≥ 1`. Unconditionally the error
is `O(√N)` (`SquarefreeCount.abs_card_squarefree_sub_le`). The exponent 2/5 is the classical one
obtained from `M(x) = O(x^{1/2+ε})` alone (Axer 1911; see Montgomery–Vaughan, "The distribution of
squarefree numbers", 1981, whose introduction records it and improves it to 9/28 by other means).

Proof. `Q(N) = ∑_{d ≤ √N} μ(d) ⌊N/d²⌋` (`SquarefreeCount.sum_moebius_sq_eq`). Split at `y ≈ N^{2/5}`.
* `d ≤ y`: `N ∑_{d ≤ y} μ(d)/d² + O(y)` (floor errors).
* `y < d ≤ √N` (`abs_sum_Ioc_le`): `∑ μ(d) ⌊N/d²⌋ = ∑_{m ≥ 1} (M(⌊√(N/m)⌋) − M(y))` over the
  `m ≤ N/(y+1)²`, and `|M(n)| ≤ C n^a` (`a = 1/2 + ε`, Littlewood under RH:
  `MertensRH.mertens_bound_of_riemannHypothesis`) with `∑_{m ≤ K} m^{−a/2} ≤ K^{1−a/2}/(1−a/2)`
  (`sum_rpow_neg_le`, by comparison with an integral) give `≤ 3 C N y^{a−2}`.
* the tail `6/π² − ∑_{d ≤ y} μ(d)/d²` (`abs_tail_le`): the same bound at `N = k²` divided by `N`,
  plus `SquarefreeCount.tail_le`, gives `≤ 2/k + 3 C y^{a−2}` for every `k ≥ y`, hence `≤ 3 C y^{a−2}`.
With `y = ⌊N^{2/5}⌋`: `y + 6 C N y^{a−2} ≪ N^{2/5 + 2ε/5}`.
-/

open Real Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius

noncomputable section

namespace LeanClassics.SquarefreeRH

open LeanClassics.SquarefreeCount

/-- The Mertens function `M(n) = ∑_{k ≤ n} μ(k)`, as a real number. -/
def mert (n : ℕ) : ℝ := ∑ k ∈ Ioc 0 n, (μ k : ℝ)

lemma abs_mert_le (n : ℕ) : |mert n| ≤ n := by
  unfold mert
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ k ∈ Ioc 0 n, |(μ k : ℝ)| ≤ ∑ _k ∈ Ioc 0 n, (1 : ℝ) :=
        sum_le_sum fun k _ => by exact_mod_cast abs_moebius_le_one
    _ = n := by simp

/-- Under RH, `|M(n)| ≤ C n^{1/2+ε}` for every `n`. -/
lemma exists_mert_le (hRH : RiemannHypothesis) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, |mert n| ≤ C * (n : ℝ) ^ ((1 : ℝ) / 2 + ε) := by
  obtain ⟨c, hc⟩ := (MertensRH.mertens_bound_of_riemannHypothesis hRH ε hε).bound
  obtain ⟨n₀, hn₀⟩ := Filter.eventually_atTop.1 hc
  refine ⟨max c 0 + n₀, by positivity, fun n => ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [mert, Finset.Ioc_self, sum_empty, abs_zero]; positivity
  have h1 : (1 : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 2 + ε) :=
    Real.one_le_rpow (by exact_mod_cast hn) (by positivity)
  have hpos : (0 : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 2 + ε) := by positivity
  rcases lt_or_ge n n₀ with hlt | hge
  · have : |mert n| ≤ n₀ := (abs_mert_le n).trans (by exact_mod_cast hlt.le)
    nlinarith [le_max_right c 0]
  · have h := hn₀ n hge
    have e : (∑ k ∈ Finset.Icc 1 n, (μ k : ℂ)) = ((mert n : ℝ) : ℂ) := by
      rw [mert, ← Finset.Icc_add_one_left_eq_Ioc, zero_add]; push_cast; rfl
    rw [e, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hpos] at h
    have : c * (n : ℝ) ^ ((1 : ℝ) / 2 + ε) ≤ max c 0 * (n : ℝ) ^ ((1 : ℝ) / 2 + ε) :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) hpos
    have : (0 : ℝ) ≤ (n₀ : ℝ) * (n : ℝ) ^ ((1 : ℝ) / 2 + ε) := by positivity
    nlinarith

/-- `∑_{1 ≤ m ≤ K} m^{−b} ≤ K^{1−b}/(1−b)` for `0 ≤ b < 1`. -/
lemma sum_rpow_neg_le {b : ℝ} (hb0 : 0 ≤ b) (hb1 : b < 1) (K : ℕ) :
    ∑ m ∈ Ioc 0 K, (m : ℝ) ^ (-b) ≤ (K : ℝ) ^ (1 - b) / (1 - b) := by
  have h1b : 0 < 1 - b := by linarith
  rcases Nat.eq_zero_or_pos K with rfl | hK
  · simp only [Finset.Ioc_self, sum_empty, Nat.cast_zero]; positivity
  have hsplit : ∑ m ∈ Ioc 0 K, (m : ℝ) ^ (-b) = 1 + ∑ i ∈ Ico 1 K, ((i + 1 : ℕ) : ℝ) ^ (-b) := by
    have : Ioc 0 K = insert 1 ((Ico 1 K).map ⟨(· + 1), add_left_injective 1⟩) := by
      ext m; simp only [mem_Ioc, mem_insert, mem_map, mem_Ico, Function.Embedding.coeFn_mk]
      constructor
      · intro h
        rcases eq_or_ne m 1 with rfl | h1
        · exact Or.inl rfl
        · exact Or.inr ⟨m - 1, ⟨by omega, by omega⟩, by omega⟩
      · rintro (rfl | ⟨i, hi, rfl⟩) <;> omega
    rw [this, sum_insert, sum_map]
    · simp
    · simp only [mem_map, mem_Ico, Function.Embedding.coeFn_mk, not_exists, not_and]
      intro i hi; omega
  have hanti : AntitoneOn (fun x : ℝ => x ^ (-b)) (Set.Icc (1 : ℕ) K) := by
    intro x hx y hy hxy
    have hx0 : 0 < x := lt_of_lt_of_le one_pos (by simpa using hx.1)
    exact Real.rpow_le_rpow_of_nonpos hx0 hxy (by linarith)
  have hint := hanti.sum_le_integral_Ico hK
  have hI : ∫ x in ((1 : ℕ) : ℝ)..(K : ℝ), x ^ (-b) = ((K : ℝ) ^ (1 - b) - 1) / (1 - b) := by
    rw [integral_rpow (Or.inl (by linarith))]
    simp only [Nat.cast_one, Real.one_rpow]
    rw [show -b + 1 = 1 - b by ring]
  rw [hI] at hint
  rw [hsplit]
  have hle : (1 : ℝ) ≤ 1 / (1 - b) := by rw [le_div_iff₀ h1b]; linarith
  have : 1 + ((K : ℝ) ^ (1 - b) - 1) / (1 - b) ≤ (K : ℝ) ^ (1 - b) / (1 - b) := by
    rw [sub_div]; linarith [show (1 : ℝ) / (1 - b) = 1 / (1 - b) from rfl]
  linarith

/-- `#{1 ≤ m ≤ N : m k ≤ N} = N / k`. -/
lemma card_filter_mul_le (N k : ℕ) (hk : 0 < k) :
    ((Ioc 0 N).filter (fun m => m * k ≤ N)).card = N / k := by
  have : (Ioc 0 N).filter (fun m => m * k ≤ N) = Ioc 0 (N / k) := by
    ext m
    simp only [mem_filter, mem_Ioc]
    rw [Nat.le_div_iff_mul_le hk]
    constructor
    · rintro ⟨⟨h0, -⟩, h⟩; exact ⟨h0, h⟩
    · rintro ⟨h0, h⟩; exact ⟨⟨h0, le_trans (Nat.le_mul_of_pos_right m hk) h⟩, h⟩
  rw [this, Nat.card_Ioc, Nat.sub_zero]

/-- One floor error: `|N μ(d)/d² − μ(d) ⌊N/d²⌋| ≤ 1`. -/
lemma abs_floor_err (N : ℕ) {d : ℕ} (hd : 0 < d) :
    |(N : ℝ) * ((μ d : ℝ) / (d : ℝ) ^ 2) - (μ d : ℝ) * ((N / (d * d) : ℕ) : ℝ)| ≤ 1 := by
  have hd0 : 0 < d * d := Nat.mul_pos hd hd
  have hdr : (0 : ℝ) < ((d * d : ℕ) : ℝ) := by exact_mod_cast hd0
  have e : (N : ℝ) * ((μ d : ℝ) / (d : ℝ) ^ 2) - (μ d : ℝ) * ((N / (d * d) : ℕ) : ℝ) =
      (μ d : ℝ) * ((N : ℝ) / ((d * d : ℕ) : ℝ) - ((N / (d * d) : ℕ) : ℝ)) := by
    push_cast; ring
  rw [e, abs_mul]
  have hμ : |(μ d : ℝ)| ≤ 1 := by exact_mod_cast abs_moebius_le_one
  have hdm := Nat.div_add_mod N (d * d)
  have hlt : N % (d * d) < d * d := Nat.mod_lt _ hd0
  have eN : (N : ℝ) = ((d * d : ℕ) : ℝ) * ((N / (d * d) : ℕ) : ℝ) +
      ((N % (d * d) : ℕ) : ℝ) := by exact_mod_cast hdm.symm
  have hlt' : ((N % (d * d) : ℕ) : ℝ) < ((d * d : ℕ) : ℝ) := by exact_mod_cast hlt
  have h0 : 0 ≤ (N : ℝ) / ((d * d : ℕ) : ℝ) - ((N / (d * d) : ℕ) : ℝ) := by
    rw [sub_nonneg]; exact Nat.cast_div_le
  have h1 : (N : ℝ) / ((d * d : ℕ) : ℝ) - ((N / (d * d) : ℕ) : ℝ) ≤ 1 := by
    rw [div_sub' hdr.ne', div_le_one hdr, eN]
    nlinarith
  rw [abs_of_nonneg h0]
  calc |(μ d : ℝ)| * ((N : ℝ) / ((d * d : ℕ) : ℝ) - ((N / (d * d) : ℕ) : ℝ))
      ≤ 1 * 1 := mul_le_mul hμ h1 h0 zero_le_one
    _ = 1 := by ring

/-- Floor errors over a set of positive `d`. -/
lemma abs_floor_sum_le (N : ℕ) (D : Finset ℕ) (hD : ∀ d ∈ D, 0 < d) :
    |(N : ℝ) * ∑ d ∈ D, (μ d : ℝ) / (d : ℝ) ^ 2 - ∑ d ∈ D, (μ d : ℝ) * ((N / (d * d) : ℕ) : ℝ)|
      ≤ D.card := by
  rw [mul_sum, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine (sum_le_sum fun d hd => abs_floor_err N (hD d hd)).trans ?_
  simp

/-- `∑_{d ∈ (y, R]} μ(d) [m d² ≤ N] = ∑_{d ∈ (y, ⌊√(N/m)⌋]} μ(d)` for `1 ≤ m`, `R = ⌊√N⌋`. -/
lemma inner_eq (N : ℕ) {m : ℕ} (hm : 0 < m) (y : ℕ) :
    ∑ d ∈ Ioc y (Nat.sqrt N), (if m * (d * d) ≤ N then (μ d : ℝ) else 0) =
      ∑ d ∈ Ioc y (Nat.sqrt (N / m)), (μ d : ℝ) := by
  rw [← sum_filter]
  congr 1
  ext d
  simp only [mem_filter, mem_Ioc]
  have hiff : m * (d * d) ≤ N ↔ d ≤ Nat.sqrt (N / m) := by
    rw [Nat.le_sqrt, Nat.le_div_iff_mul_le hm, mul_comm]
  rw [hiff]
  have hR : Nat.sqrt (N / m) ≤ Nat.sqrt N := Nat.sqrt_le_sqrt (Nat.div_le_self N m)
  constructor
  · rintro ⟨⟨h1, -⟩, h2⟩; exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩; exact ⟨⟨h1, h2.trans hR⟩, h2⟩

/-- `|∑_{d ∈ (y, r]} μ(d)| ≤ |M(r)| + |M(y)|`, and the sum is `0` unless `y < r`. -/
lemma abs_sum_Ioc_moebius_le (y r : ℕ) :
    |∑ d ∈ Ioc y r, (μ d : ℝ)| ≤ if y < r then |mert r| + |mert y| else 0 := by
  split_ifs with h
  · have e := sum_Ioc_consecutive (fun d => (μ d : ℝ)) (Nat.zero_le y) h.le
    have : ∑ d ∈ Ioc y r, (μ d : ℝ) = mert r - mert y := by rw [mert, mert, ← e]; ring
    rw [this]; exact abs_sub _ _
  · rw [Finset.Ioc_eq_empty h, sum_empty, abs_zero]

/-- **The large-`d` part.** If `|M(n)| ≤ C n^a` for all `n` (`0 < a ≤ 1`), then for `y ≥ 1`,
`|∑_{y < d ≤ √N} μ(d) ⌊N/d²⌋| ≤ 3 C N y^{a−2}`. -/
lemma abs_sum_Ioc_le {C a : ℝ} (hC : 0 ≤ C) (ha0 : 0 < a) (ha1 : a ≤ 1)
    (hM : ∀ n : ℕ, |mert n| ≤ C * (n : ℝ) ^ a) (N : ℕ) {y : ℕ} (hy : 1 ≤ y) :
    |∑ d ∈ Ioc y (Nat.sqrt N), (μ d : ℝ) * ((N / (d * d) : ℕ) : ℝ)| ≤
      3 * C * N * (y : ℝ) ^ (a - 2) := by
  set R := Nat.sqrt N
  set r : ℕ → ℕ := fun m => Nat.sqrt (N / m) with hr
  set K : ℕ := N / ((y + 1) * (y + 1)) with hK
  have hyr : (0 : ℝ) < y := by exact_mod_cast hy
  -- swap the order of summation
  have hswap : ∑ d ∈ Ioc y R, (μ d : ℝ) * ((N / (d * d) : ℕ) : ℝ) =
      ∑ m ∈ Ioc 0 N, ∑ d ∈ Ioc y R, (if m * (d * d) ≤ N then (μ d : ℝ) else 0) := by
    rw [sum_comm]
    refine sum_congr rfl fun d hd => ?_
    have hd0 : 0 < d * d := by
      have : 0 < d := lt_of_le_of_lt (Nat.zero_le y) (mem_Ioc.1 hd).1
      positivity
    rw [← sum_filter, sum_const, card_filter_mul_le N _ hd0, nsmul_eq_mul, mul_comm]
  have hinner : ∀ m ∈ Ioc 0 N, ∑ d ∈ Ioc y R, (if m * (d * d) ≤ N then (μ d : ℝ) else 0) =
      ∑ d ∈ Ioc y (r m), (μ d : ℝ) := fun m hm => inner_eq N (mem_Ioc.1 hm).1 y
  rw [hswap, sum_congr rfl hinner]
  -- the terms that survive have `m ≤ K`
  set h : ℕ → ℝ := fun m => C * (N : ℝ) ^ (a / 2) * (m : ℝ) ^ (-(a / 2)) + C * (y : ℝ) ^ a
  have hh0 : ∀ m, 0 ≤ h m := fun m => by positivity
  have hpt : ∀ m ∈ Ioc 0 N, |∑ d ∈ Ioc y (r m), (μ d : ℝ)| ≤ if m ∈ Ioc 0 K then h m else 0 := by
    intro m hm
    have hm0 : 0 < m := (mem_Ioc.1 hm).1
    refine (abs_sum_Ioc_moebius_le y (r m)).trans ?_
    split_ifs with hyrm hmK hmK
    · -- `|M(r)| ≤ C r^a ≤ C (N/m)^{a/2}`
      have hrle : ((r m : ℕ) : ℝ) ≤ √((N : ℝ) / m) := by
        refine Real.nat_sqrt_le_real_sqrt.trans (Real.sqrt_le_sqrt ?_)
        exact Nat.cast_div_le
      have hmr : (0 : ℝ) < m := by exact_mod_cast hm0
      have hpow : ((r m : ℕ) : ℝ) ^ a ≤ (N : ℝ) ^ (a / 2) * (m : ℝ) ^ (-(a / 2)) := by
        refine (Real.rpow_le_rpow (Nat.cast_nonneg _) hrle ha0.le).trans (le_of_eq ?_)
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity), Real.div_rpow (Nat.cast_nonneg _)
          hmr.le, Real.rpow_neg hmr.le, div_eq_mul_inv]
        ring_nf
      have h1 := hM (r m)
      have h2 := hM y
      simp only [h]
      nlinarith
    · exfalso
      apply hmK
      refine mem_Ioc.2 ⟨hm0, ?_⟩
      rw [hK, Nat.le_div_iff_mul_le (by positivity)]
      have : (y + 1) * (y + 1) ≤ N / m := Nat.le_sqrt.1 hyrm
      rw [Nat.le_div_iff_mul_le hm0] at this
      linarith
    · exact hh0 m
    · exact le_rfl
  have hKN : K ≤ N := Nat.div_le_self _ _
  calc |∑ m ∈ Ioc 0 N, ∑ d ∈ Ioc y (r m), (μ d : ℝ)|
      ≤ ∑ m ∈ Ioc 0 N, |∑ d ∈ Ioc y (r m), (μ d : ℝ)| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ m ∈ Ioc 0 N, (if m ∈ Ioc 0 K then h m else 0) := sum_le_sum hpt
    _ = ∑ m ∈ Ioc 0 K, h m := by
        rw [← sum_filter]
        congr 1
        ext m
        simp only [mem_filter, mem_Ioc]
        constructor
        · rintro ⟨-, h⟩; exact h
        · rintro ⟨h1, h2⟩; exact ⟨⟨h1, h2.trans hKN⟩, h1, h2⟩
    _ = C * (N : ℝ) ^ (a / 2) * ∑ m ∈ Ioc 0 K, (m : ℝ) ^ (-(a / 2)) + K * (C * (y : ℝ) ^ a) := by
        simp only [h, sum_add_distrib, ← mul_sum, sum_const, Nat.card_Ioc, Nat.sub_zero,
          nsmul_eq_mul]
        ring
    _ ≤ 3 * C * N * (y : ℝ) ^ (a - 2) := by
        have hS := sum_rpow_neg_le (b := a / 2) (by positivity) (by linarith) K
        have hb : 0 < 1 - a / 2 := by linarith
        -- `K ≤ N / y²`
        have hKr : (K : ℝ) ≤ (N : ℝ) / (y : ℝ) ^ 2 := by
          refine Nat.cast_div_le.trans ?_
          push_cast
          exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity) (by nlinarith)
        have hy2 : (y : ℝ) ^ (a - 2) = (y : ℝ) ^ a / (y : ℝ) ^ 2 := by
          rw [Real.rpow_sub hyr, Real.rpow_two]
        have hKpow : (K : ℝ) ^ (1 - a / 2) ≤ (N : ℝ) ^ (1 - a / 2) * (y : ℝ) ^ (a - 2) := by
          refine (Real.rpow_le_rpow (Nat.cast_nonneg _) hKr hb.le).trans (le_of_eq ?_)
          rw [Real.div_rpow (Nat.cast_nonneg _) (by positivity), ← Real.rpow_natCast,
            ← Real.rpow_mul hyr.le, div_eq_mul_inv, ← Real.rpow_neg hyr.le]
          congr 2; push_cast; ring
        have hNN : (N : ℝ) ^ (a / 2) * (N : ℝ) ^ (1 - a / 2) = N := by
          rw [← Real.rpow_add' (Nat.cast_nonneg _) (by linarith), show a / 2 + (1 - a / 2) = 1 by ring,
            Real.rpow_one]
        have hinv : 1 / (1 - a / 2) ≤ 2 := by rw [div_le_iff₀ hb]; linarith
        have hyp : 0 ≤ (y : ℝ) ^ (a - 2) := by positivity
        have hNa : 0 ≤ (N : ℝ) ^ (a / 2) := by positivity
        have hNb : 0 ≤ (N : ℝ) ^ (1 - a / 2) := by positivity
        -- first term
        have t1 : C * (N : ℝ) ^ (a / 2) * ∑ m ∈ Ioc 0 K, (m : ℝ) ^ (-(a / 2)) ≤
            2 * C * N * (y : ℝ) ^ (a - 2) := by
          have : ∑ m ∈ Ioc 0 K, (m : ℝ) ^ (-(a / 2)) ≤
              (N : ℝ) ^ (1 - a / 2) * (y : ℝ) ^ (a - 2) * 2 := by
            refine hS.trans ?_
            rw [div_eq_mul_one_div]
            exact mul_le_mul hKpow hinv (by positivity) (by positivity)
          calc C * (N : ℝ) ^ (a / 2) * ∑ m ∈ Ioc 0 K, (m : ℝ) ^ (-(a / 2))
              ≤ C * (N : ℝ) ^ (a / 2) * ((N : ℝ) ^ (1 - a / 2) * (y : ℝ) ^ (a - 2) * 2) :=
                mul_le_mul_of_nonneg_left this (by positivity)
            _ = 2 * C * ((N : ℝ) ^ (a / 2) * (N : ℝ) ^ (1 - a / 2)) * (y : ℝ) ^ (a - 2) := by ring
            _ = 2 * C * N * (y : ℝ) ^ (a - 2) := by rw [hNN]
        -- second term
        have t2 : (K : ℝ) * (C * (y : ℝ) ^ a) ≤ C * N * (y : ℝ) ^ (a - 2) := by
          have hya : 0 ≤ C * (y : ℝ) ^ a := by positivity
          calc (K : ℝ) * (C * (y : ℝ) ^ a) ≤ (N : ℝ) / (y : ℝ) ^ 2 * (C * (y : ℝ) ^ a) :=
                mul_le_mul_of_nonneg_right hKr hya
            _ = C * N * (y : ℝ) ^ (a - 2) := by rw [hy2]; field_simp
        linarith

/-- **The tail of `∑ μ(d)/d²`.** If `|M(n)| ≤ C n^a` for all `n` (`0 < a ≤ 1`), then for `y ≥ 1`,
`|6/π² − ∑_{d ≤ y} μ(d)/d²| ≤ 3 C y^{a−2}`. -/
lemma abs_tail_le {C a : ℝ} (hC : 0 ≤ C) (ha0 : 0 < a) (ha1 : a ≤ 1)
    (hM : ∀ n : ℕ, |mert n| ≤ C * (n : ℝ) ^ a) {y : ℕ} (hy : 1 ≤ y) :
    |6 / π ^ 2 - ∑ d ∈ Ioc 0 y, (μ d : ℝ) / (d : ℝ) ^ 2| ≤ 3 * C * (y : ℝ) ^ (a - 2) := by
  set T := |6 / π ^ 2 - ∑ d ∈ Ioc 0 y, (μ d : ℝ) / (d : ℝ) ^ 2|
  set X := 3 * C * (y : ℝ) ^ (a - 2)
  have key : ∀ k : ℕ, y ≤ k → T ≤ X + 2 / k := by
    intro k hk
    have hk1 : 1 ≤ k := hy.trans hk
    have hkr : (0 : ℝ) < k := by exact_mod_cast hk1
    have hB := abs_sum_Ioc_le hC ha0 ha1 hM (k * k) hy
    rw [Nat.sqrt_eq] at hB
    have hF := abs_floor_sum_le (k * k) (Ioc y k) fun d hd =>
      lt_of_le_of_lt (Nat.zero_le y) (mem_Ioc.1 hd).1
    have hcard : ((Ioc y k).card : ℝ) ≤ k := by
      rw [Nat.card_Ioc]; exact_mod_cast Nat.sub_le k y
    have hTk := tail_le hk1
    have hsplit := sum_Ioc_consecutive (fun d => (μ d : ℝ) / (d : ℝ) ^ 2) (Nat.zero_le y) hk
    set U := ∑ d ∈ Ioc y k, (μ d : ℝ) / (d : ℝ) ^ 2
    set B := ∑ d ∈ Ioc y k, (μ d : ℝ) * ((k * k / (d * d) : ℕ) : ℝ)
    have hNU : ((k * k : ℕ) : ℝ) * |U| ≤ k + 3 * C * ((k * k : ℕ) : ℝ) * (y : ℝ) ^ (a - 2) := by
      have h1 : |((k * k : ℕ) : ℝ) * U| ≤ |((k * k : ℕ) : ℝ) * U - B| + |B| := by
        have := abs_add_le (((k * k : ℕ) : ℝ) * U - B) B
        simpa using this
      rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)] at h1
      linarith
    have hU : |U| ≤ 1 / k + X := by
      have hkk : ((k * k : ℕ) : ℝ) = (k : ℝ) * k := by push_cast; ring
      rw [hkk] at hNU
      have hpos : (0 : ℝ) < (k : ℝ) * k := by positivity
      have : |U| * ((k : ℝ) * k) ≤ (1 / k + X) * ((k : ℝ) * k) := by
        have e : (1 / k + X) * ((k : ℝ) * k) = k + X * ((k : ℝ) * k) := by field_simp
        rw [e]; simp only [X]; nlinarith
      exact le_of_mul_le_mul_right this hpos
    have e : 6 / π ^ 2 - ∑ d ∈ Ioc 0 y, (μ d : ℝ) / (d : ℝ) ^ 2 =
        (6 / π ^ 2 - ∑ d ∈ Ioc 0 k, (μ d : ℝ) / (d : ℝ) ^ 2) + U := by
      rw [← hsplit]; ring
    calc T = |(6 / π ^ 2 - ∑ d ∈ Ioc 0 k, (μ d : ℝ) / (d : ℝ) ^ 2) + U| := by rw [← e]
      _ ≤ |6 / π ^ 2 - ∑ d ∈ Ioc 0 k, (μ d : ℝ) / (d : ℝ) ^ 2| + |U| := abs_add_le _ _
      _ ≤ 1 / k + (1 / k + X) := add_le_add hTk hU
      _ = X + 2 / k := by ring
  by_contra hcon'
  have hcon := lt_of_not_ge hcon'
  obtain ⟨k, hk⟩ := exists_nat_gt (max (y : ℝ) (2 / (T - X)))
  have hky : y ≤ k := by exact_mod_cast (le_max_left _ _).trans hk.le
  have hTX : 0 < T - X := by linarith
  have hkpos : (0 : ℝ) < k := lt_of_le_of_lt (by positivity) hk
  have h2 : 2 / (T - X) < k := (le_max_right _ _).trans_lt hk
  have : 2 / k < T - X := by
    rw [div_lt_iff₀ hkpos]; rw [div_lt_iff₀ hTX] at h2; linarith
  linarith [key k hky]

/-- **Under RH, the squarefree numbers up to `N` number `6N/π² + O(N^{2/5+ε})`** for every `ε > 0`:
there is `C` with `|#{1 ≤ n ≤ N : n squarefree} − 6N/π²| ≤ C N^{2/5+ε}` for all `N ≥ 1`. -/
theorem card_squarefree_sub_le_of_RH (hRH : RiemannHypothesis) :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ N : ℕ, 1 ≤ N →
      |((((Ioc 0 N).filter Squarefree).card : ℕ) : ℝ) - 6 * N / π ^ 2| ≤
        C * (N : ℝ) ^ ((2 : ℝ) / 5 + ε) := by
  intro ε hε
  set ε' : ℝ := min ε (1 / 2) with hε'def
  have hε' : 0 < ε' := lt_min hε (by norm_num)
  have hε'1 : ε' ≤ 1 / 2 := min_le_right _ _
  have hε'ε : ε' ≤ ε := min_le_left _ _
  obtain ⟨C, hC, hM⟩ := exists_mert_le hRH hε'
  set a : ℝ := 1 / 2 + ε' with hadef
  have ha0 : 0 < a := by positivity
  have ha1 : a ≤ 1 := by linarith
  refine ⟨1 + 24 * C, fun N hN => ?_⟩
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hN0 : (0 : ℝ) < N := by linarith
  set x : ℝ := (N : ℝ) ^ ((2 : ℝ) / 5) with hxdef
  set y : ℕ := ⌊x⌋₊ with hydef
  have hx1 : 1 ≤ x := Real.one_le_rpow hN1 (by norm_num)
  have hy1 : 1 ≤ y := Nat.le_floor (by simpa using hx1)
  have hyr : (1 : ℝ) ≤ y := by exact_mod_cast hy1
  have hyx : (y : ℝ) ≤ x := Nat.floor_le (by linarith)
  have hxy : x ≤ 2 * y := by have := Nat.lt_floor_add_one x; linarith
  have hyR : y ≤ Nat.sqrt N := by
    rw [Nat.le_sqrt]
    have hxx : x * x = (N : ℝ) ^ ((4 : ℝ) / 5) := by
      rw [hxdef, ← Real.rpow_add hN0]; norm_num
    have h45 : (N : ℝ) ^ ((4 : ℝ) / 5) ≤ N := by
      have := Real.rpow_le_rpow_of_exponent_le hN1 (show (4 : ℝ) / 5 ≤ 1 by norm_num)
      simpa using this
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
  have hmain : |((((Ioc 0 N).filter Squarefree).card : ℕ) : ℝ) - 6 * N / π ^ 2| ≤ y + 6 * C * N * Y := by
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
  -- `y ≤ N^{2/5+ε}` and `N y^{a−2} ≤ 4 N^{2/5+ε}`
  have hexp : (N : ℝ) ^ ((2 : ℝ) / 5) ≤ (N : ℝ) ^ ((2 : ℝ) / 5 + ε) :=
    Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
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
  have hNx : (N : ℝ) * x ^ (a - 2) ≤ (N : ℝ) ^ ((2 : ℝ) / 5 + ε) := by
    have e : (N : ℝ) * x ^ (a - 2) = (N : ℝ) ^ ((2 : ℝ) / 5 + 2 / 5 * ε') := by
      rw [hxdef, ← Real.rpow_mul hN0.le, ← Real.rpow_one_add' hN0.le (by
        rw [hadef]; nlinarith)]
      congr 1; rw [hadef]; ring
    rw [e]
    exact Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
  have hNpos : 0 ≤ (N : ℝ) ^ ((2 : ℝ) / 5 + ε) := by positivity
  calc |((((Ioc 0 N).filter Squarefree).card : ℕ) : ℝ) - 6 * N / π ^ 2|
      ≤ y + 6 * C * N * Y := hmain
    _ ≤ (N : ℝ) ^ ((2 : ℝ) / 5 + ε) + 6 * C * (4 * (N : ℝ) ^ ((2 : ℝ) / 5 + ε)) := by
        have h1 : (y : ℝ) ≤ (N : ℝ) ^ ((2 : ℝ) / 5 + ε) := hyx.trans hexp
        have h2 : (N : ℝ) * Y ≤ 4 * (N : ℝ) ^ ((2 : ℝ) / 5 + ε) := by
          calc (N : ℝ) * Y ≤ N * (4 * x ^ (a - 2)) := mul_le_mul_of_nonneg_left hYle hN0.le
            _ = 4 * (N * x ^ (a - 2)) := by ring
            _ ≤ 4 * (N : ℝ) ^ ((2 : ℝ) / 5 + ε) := by linarith
        have : 6 * C * N * Y = 6 * C * (N * Y) := by ring
        rw [this]
        gcongr
    _ = (1 + 24 * C) * (N : ℝ) ^ ((2 : ℝ) / 5 + ε) := by ring

end LeanClassics.SquarefreeRH
