import PowerfulFC.Hyperbola
import LeanClassics.SquarefreeRH

/-!
# Error-term improvement, rung R1: the large-`d` part under a Mertens bound

`Q(N) = ∑_{d ≤ N} μ(d) S(N / d⁶)` (`BG1.card_powerful_eq_sum_moebius`). Split the `d`-sum at `E`.
Writing `S(N / d⁶) = #{(a, b) ∈ [1, N]² : d⁶ a²b³ ≤ N}` and swapping the sums,

`∑_{E < d ≤ N} μ(d) S(N / d⁶) = ∑_{(a, b) ∈ [1, N]²} (M(r) − M(E))`, `r = max{d ≤ N : d⁶ a²b³ ≤ N}`

(`sum_split`; Dirichlet's hyperbola trick, no third term). A pair contributes only if `r > E`, i.e.
`(E + 1)⁶ a²b³ ≤ N`, and then `|M(r) − M(E)| ≤ 2C r^a ≤ 2C (N / a²b³)^{a/6}` when `|M(n)| ≤ C n^a`.
With the elementary `∑_{a²b³ ≤ K} (a²b³)^{−θ} ≤ 3 K^{1/2−θ} / (1 − 2θ)` (`sum_wt_rpow_le`, `θ < 1/2`):

`|∑_{d ≤ N} μ(d) S(N/d⁶) − ∑_{d ≤ E} μ(d) S(N/d⁶)| ≤ 6C/(1 − a/3) · N^{1/2} (E + 1)^{a−3}`
(`abs_sum_sub_small_le`, `0 ≤ a < 3`).

**Unconditional**: the Mertens bound is a hypothesis `hM`. Under RH it holds with `a = 1/2 + ε`
(`LeanClassics.SquarefreeRH.exists_mert_le`), giving `N^{1/2} E^{−5/2+ε}`.
-/

open Finset Real ArithmeticFunction
open scoped ArithmeticFunction.Moebius

noncomputable section

namespace PowerfulFC.ETI

open PowerfulFC.BG1 (S)
open LeanClassics.SquarefreeRH (mert sum_rpow_neg_le abs_sum_Ioc_moebius_le)

/-- `r N m`: the largest `d ≤ N` with `d⁶ m ≤ N`. -/
def r (N m : ℕ) : ℕ := Nat.findGreatest (fun d => d ^ 6 * m ≤ N) N

lemma r_spec (N m : ℕ) : r N m ^ 6 * m ≤ N :=
  Nat.findGreatest_spec (P := fun d => d ^ 6 * m ≤ N) (Nat.zero_le N) (by simp)

lemma le_r {N m d : ℕ} (hdN : d ≤ N) (h : d ^ 6 * m ≤ N) : d ≤ r N m :=
  Nat.le_findGreatest hdN h

lemma filter_Ioc_eq (N m E : ℕ) : {d ∈ Ioc E N | d ^ 6 * m ≤ N} = Ioc E (r N m) := by
  ext d
  simp only [mem_filter, mem_Ioc]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    exact ⟨h1, le_r h2 h3⟩
  · rintro ⟨h1, h2⟩
    have hrN : r N m ≤ N := Nat.findGreatest_le N
    exact ⟨⟨h1, h2.trans hrN⟩, (Nat.mul_le_mul_right m (Nat.pow_le_pow_left h2 6)).trans (r_spec N m)⟩

/-- The box `[1, N]²` of pairs `(a, b)`. -/
abbrev box (N : ℕ) : Finset (ℕ × ℕ) := Icc 1 N ×ˢ Icc 1 N

/-- The weight `a² b³` of a pair. -/
abbrev wt (p : ℕ × ℕ) : ℕ := p.1 ^ 2 * p.2 ^ 3

lemma le_wt {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) : a ≤ a ^ 2 * b ^ 3 ∧ b ≤ a ^ 2 * b ^ 3 := by
  constructor
  · calc a ≤ a ^ 2 := Nat.le_self_pow two_ne_zero a
      _ ≤ a ^ 2 * b ^ 3 := Nat.le_mul_of_pos_right _ (by positivity)
  · calc b ≤ b ^ 3 := Nat.le_self_pow (by norm_num) b
      _ ≤ a ^ 2 * b ^ 3 := Nat.le_mul_of_pos_left _ (by positivity)

lemma one_le_wt {N : ℕ} {p : ℕ × ℕ} (hp : p ∈ box N) : 1 ≤ wt p := by
  simp only [mem_product, mem_Icc] at hp
  exact (le_wt hp.1.1 hp.2.1).1 |> le_trans hp.1.1

/-- `S(N / d⁶)` counts the pairs of the full box `[1, N]²` with `d⁶ a²b³ ≤ N`. -/
lemma S_div_eq (N d : ℕ) (hd : 1 ≤ d) : S (N / d ^ 6) = #{p ∈ box N | d ^ 6 * wt p ≤ N} := by
  unfold S
  have hd6 : 0 < d ^ 6 := by positivity
  congr 1
  ext ⟨a, b⟩
  simp only [mem_filter, mem_product, mem_Icc]
  constructor
  · rintro ⟨⟨⟨ha1, haM⟩, hb1, hbM⟩, h⟩
    have hM : N / d ^ 6 ≤ N := Nat.div_le_self _ _
    refine ⟨⟨⟨ha1, haM.trans hM⟩, hb1, hbM.trans hM⟩, ?_⟩
    rw [Nat.le_div_iff_mul_le hd6] at h
    linarith
  · rintro ⟨⟨⟨ha1, -⟩, hb1, -⟩, h⟩
    have h' : a ^ 2 * b ^ 3 ≤ N / d ^ 6 := (Nat.le_div_iff_mul_le hd6).2 (by linarith)
    obtain ⟨ha, hb⟩ := le_wt ha1 hb1
    exact ⟨⟨⟨ha1, ha.trans h'⟩, hb1, hb.trans h'⟩, h'⟩

/-- **The `d`-hyperbola split.** For `E ≤ N`:
`∑_{d ≤ N} μ(d) S(N/d⁶) = ∑_{d ≤ E} μ(d) S(N/d⁶) + ∑_{(a,b) ∈ [1,N]²} ∑_{E < d ≤ r(N, a²b³)} μ(d)`. -/
theorem sum_split (N E : ℕ) (hE : E ≤ N) :
    ∑ d ∈ Icc 1 N, μ d * (S (N / d ^ 6) : ℤ) =
      ∑ d ∈ Icc 1 E, μ d * (S (N / d ^ 6) : ℤ) + ∑ p ∈ box N, ∑ d ∈ Ioc E (r N (wt p)), μ d := by
  have hsplit : Icc 1 N = Icc 1 E ∪ Ioc E N := by
    ext d; simp only [mem_union, mem_Icc, mem_Ioc]; omega
  have hdisj : Disjoint (Icc 1 E) (Ioc E N) :=
    disjoint_left.2 fun d h1 h2 => by simp only [mem_Icc, mem_Ioc] at h1 h2; omega
  rw [hsplit, sum_union hdisj]
  congr 1
  calc ∑ d ∈ Ioc E N, μ d * (S (N / d ^ 6) : ℤ)
      = ∑ d ∈ Ioc E N, ∑ p ∈ box N, if d ^ 6 * wt p ≤ N then μ d else 0 := by
        refine sum_congr rfl fun d hd => ?_
        rw [S_div_eq N d (by have := (mem_Ioc.1 hd).1; omega), card_filter, Nat.cast_sum, mul_sum]
        refine sum_congr rfl fun p _ => ?_
        split_ifs <;> simp
    _ = ∑ p ∈ box N, ∑ d ∈ Ioc E N, if d ^ 6 * wt p ≤ N then μ d else 0 := sum_comm
    _ = ∑ p ∈ box N, ∑ d ∈ Ioc E (r N (wt p)), μ d := by
        refine sum_congr rfl fun p _ => ?_
        rw [← sum_filter, filter_Ioc_eq]

lemma rpow_r_le {N m : ℕ} (hm : 1 ≤ m) {a : ℝ} (ha : 0 ≤ a) :
    (r N m : ℝ) ^ a ≤ ((N : ℝ) / m) ^ (a / 6) := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have h6 : (r N m : ℝ) ^ (6 : ℕ) ≤ (N : ℝ) / m := by
    rw [le_div_iff₀ hm0]; exact_mod_cast r_spec N m
  calc (r N m : ℝ) ^ a = ((r N m : ℝ) ^ (6 : ℕ)) ^ (a / 6) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; congr 1; push_cast; ring
    _ ≤ _ := Real.rpow_le_rpow (by positivity) h6 (by positivity)

/-- One pair's contribution: zero unless `(E + 1)⁶ m ≤ N`, and then `≤ 2C (N / m)^{a/6}`. -/
lemma abs_inner_le {C a : ℝ} (hC : 0 ≤ C) (ha : 0 ≤ a) (hM : ∀ n : ℕ, |mert n| ≤ C * (n : ℝ) ^ a)
    (N E m : ℕ) (hm : 1 ≤ m) :
    |∑ d ∈ Ioc E (r N m), (μ d : ℝ)| ≤
      if (E + 1) ^ 6 * m ≤ N then 2 * C * ((N : ℝ) / m) ^ (a / 6) else 0 := by
  have h := abs_sum_Ioc_moebius_le E (r N m)
  split_ifs at h with hEr
  · have hc : (E + 1) ^ 6 * m ≤ N :=
      (Nat.mul_le_mul_right m (Nat.pow_le_pow_left hEr 6)).trans (r_spec N m)
    simp only [hc, ↓reduceIte]
    have h1 := hM (r N m)
    have h2 := hM E
    have h3 : (E : ℝ) ^ a ≤ (r N m : ℝ) ^ a :=
      Real.rpow_le_rpow (by positivity) (by exact_mod_cast hEr.le) ha
    have h4 := rpow_r_le (N := N) hm ha
    calc _ ≤ |mert (r N m)| + |mert E| := h
      _ ≤ C * (r N m : ℝ) ^ a + C * (r N m : ℝ) ^ a := by
          have := mul_le_mul_of_nonneg_left h3 hC
          linarith
      _ = 2 * C * (r N m : ℝ) ^ a := by ring
      _ ≤ _ := by gcongr
  · split_ifs
    · exact h.trans (by positivity)
    · exact h

lemma wt_rpow (a b : ℕ) (θ : ℝ) :
    (((a ^ 2 * b ^ 3 : ℕ) : ℝ)) ^ (-θ) = (a : ℝ) ^ (-(2 * θ)) * (b : ℝ) ^ (-(3 * θ)) := by
  push_cast
  rw [Real.mul_rpow (by positivity) (by positivity),
    show ((a : ℝ) ^ 2) = (a : ℝ) ^ (2 : ℝ) by norm_cast,
    show ((b : ℝ) ^ 3) = (b : ℝ) ^ (3 : ℝ) by norm_cast,
    ← Real.rpow_mul (by positivity), ← Real.rpow_mul (by positivity)]
  congr 1 <;> congr 1 <;> ring

lemma sum_inv_three_halves_le (n : ℕ) :
    ∑ b ∈ Icc 1 (n + 1), 1 / ((b : ℝ) * √b) ≤ 3 - 2 / √((n : ℝ) + 1) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [sum_Icc_succ_top (by omega)]
    have h := PowerfulFC.telescope_step (m := (n : ℝ) + 1) (by have := n.cast_nonneg (α := ℝ); linarith)
    push_cast at ih h ⊢
    have e : (n : ℝ) + 1 + 1 = (n + 1 : ℝ) + 1 := by ring
    rw [e]
    have hx : 2 / √((n : ℝ) + 1) = 2 * (1 / √((n : ℝ) + 1)) := by ring
    have hy : 2 / √((n : ℝ) + 1 + 1) = 2 * (1 / √((n : ℝ) + 1 + 1)) := by ring
    rw [hx] at ih; rw [hy]
    linarith

lemma sum_rpow_three_halves_le (N : ℕ) : ∑ b ∈ Icc 1 N, (b : ℝ) ^ (-(3 / 2 : ℝ)) ≤ 3 := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
  have e : ∀ b ∈ Icc 1 (n + 1), (b : ℝ) ^ (-(3 / 2 : ℝ)) = 1 / ((b : ℝ) * √b) := by
    intro b _
    rw [Real.rpow_neg (by positivity), PowerfulFC.rpow_three_halves, one_div]
  rw [sum_congr rfl e]
  have := sum_inv_three_halves_le n
  have : 0 ≤ 2 / √((n : ℝ) + 1) := by positivity
  linarith

/-- For fixed `b ≥ 1`: `∑_{a : a²b³ ≤ K} (a²b³)^{−θ} ≤ K^{1/2−θ} b^{−3/2} / (1 − 2θ)`. -/
lemma sum_a_le {θ K : ℝ} (hθ0 : 0 ≤ θ) (hθ : θ < 1 / 2) (hK : 0 ≤ K) (N b : ℕ) (hb : 1 ≤ b) :
    ∑ a ∈ Icc 1 N, (if (((a ^ 2 * b ^ 3 : ℕ) : ℝ)) ≤ K then (((a ^ 2 * b ^ 3 : ℕ) : ℝ)) ^ (-θ) else 0)
      ≤ 1 / (1 - 2 * θ) * K ^ (1 / 2 - θ) * (b : ℝ) ^ (-(3 / 2 : ℝ)) := by
  have hb0 : (0 : ℝ) < b := by exact_mod_cast hb
  have h2θ : 0 < 1 - 2 * θ := by linarith
  set t : ℝ := √(K / (b : ℝ) ^ 3) with ht
  have hterm : ∀ a ∈ Icc 1 N,
      (if (((a ^ 2 * b ^ 3 : ℕ) : ℝ)) ≤ K then (((a ^ 2 * b ^ 3 : ℕ) : ℝ)) ^ (-θ) else 0) ≤
        (b : ℝ) ^ (-(3 * θ)) * (if a ∈ Ioc 0 ⌊t⌋₊ then (a : ℝ) ^ (-(2 * θ)) else 0) := by
    intro a ham
    have ha1 : 1 ≤ a := (mem_Icc.1 ham).1
    split_ifs with h1 h2
    · rw [wt_rpow]; apply le_of_eq; ring
    · exfalso; apply h2
      refine mem_Ioc.2 ⟨ha1, Nat.le_floor ?_⟩
      rw [ht, Real.le_sqrt (by positivity) (by positivity), le_div_iff₀ (by positivity)]
      push_cast at h1; linarith
    · positivity
    · simp
  calc _ ≤ ∑ a ∈ Icc 1 N, (b : ℝ) ^ (-(3 * θ)) * (if a ∈ Ioc 0 ⌊t⌋₊ then (a : ℝ) ^ (-(2 * θ)) else 0) :=
        sum_le_sum hterm
    _ = (b : ℝ) ^ (-(3 * θ)) * ∑ a ∈ Icc 1 N ∩ Ioc 0 ⌊t⌋₊, (a : ℝ) ^ (-(2 * θ)) := by
        rw [← mul_sum, sum_ite_mem]
    _ ≤ (b : ℝ) ^ (-(3 * θ)) * ∑ a ∈ Ioc 0 ⌊t⌋₊, (a : ℝ) ^ (-(2 * θ)) := by
        exact mul_le_mul_of_nonneg_left
          (sum_le_sum_of_subset_of_nonneg inter_subset_right (fun i _ _ => by positivity)) (by positivity)
    _ ≤ (b : ℝ) ^ (-(3 * θ)) * ((⌊t⌋₊ : ℝ) ^ (1 - 2 * θ) / (1 - 2 * θ)) := by
        gcongr; exact sum_rpow_neg_le (by linarith) (by linarith) _
    _ ≤ (b : ℝ) ^ (-(3 * θ)) * (t ^ (1 - 2 * θ) / (1 - 2 * θ)) := by
        gcongr
        exact Nat.floor_le (by positivity)
    _ = 1 / (1 - 2 * θ) * K ^ (1 / 2 - θ) * (b : ℝ) ^ (-(3 / 2 : ℝ)) := by
        rw [ht, Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity), Real.div_rpow hK (by positivity),
          show ((b : ℝ) ^ 3) = (b : ℝ) ^ (3 : ℝ) by norm_cast, ← Real.rpow_mul hb0.le]
        have e1 : (1 / 2 : ℝ) * (1 - 2 * θ) = 1 / 2 - θ := by ring
        rw [e1]
        have e2 : (b : ℝ) ^ (-(3 / 2 : ℝ)) = (b : ℝ) ^ (-(3 * θ)) / (b : ℝ) ^ (3 * (1 / 2 - θ)) := by
          rw [← Real.rpow_sub hb0]; congr 1; ring
        rw [e2]
        field_simp

/-- **Elementary count.** `∑_{(a,b) ∈ [1,N]², a²b³ ≤ K} (a²b³)^{−θ} ≤ 3 K^{1/2−θ} / (1 − 2θ)`, `0 ≤ θ < 1/2`. -/
lemma sum_wt_rpow_le {θ K : ℝ} (hθ0 : 0 ≤ θ) (hθ : θ < 1 / 2) (hK : 0 ≤ K) (N : ℕ) :
    ∑ p ∈ box N, (if (wt p : ℝ) ≤ K then (wt p : ℝ) ^ (-θ) else 0) ≤
      3 / (1 - 2 * θ) * K ^ (1 / 2 - θ) := by
  have h2θ : 0 < 1 - 2 * θ := by linarith
  rw [sum_product_right]
  calc _ ≤ ∑ b ∈ Icc 1 N, 1 / (1 - 2 * θ) * K ^ (1 / 2 - θ) * (b : ℝ) ^ (-(3 / 2 : ℝ)) :=
        sum_le_sum fun b hb => sum_a_le hθ0 hθ hK N b (mem_Icc.1 hb).1
    _ = 1 / (1 - 2 * θ) * K ^ (1 / 2 - θ) * ∑ b ∈ Icc 1 N, (b : ℝ) ^ (-(3 / 2 : ℝ)) := by
        rw [mul_sum]
    _ ≤ 1 / (1 - 2 * θ) * K ^ (1 / 2 - θ) * 3 := by
        gcongr; exact sum_rpow_three_halves_le N
    _ = 3 / (1 - 2 * θ) * K ^ (1 / 2 - θ) := by ring

/-- **Rung R1.** If `|M(n)| ≤ C n^a` for all `n` (`0 ≤ a < 3`), then for `E ≤ N`
`|∑_{d ≤ N} μ(d) S(N/d⁶) − ∑_{d ≤ E} μ(d) S(N/d⁶)| ≤ 6C/(1 − a/3) · N^{1/2} (E + 1)^{a−3}`. -/
theorem abs_sum_sub_small_le {C a : ℝ} (hC : 0 ≤ C) (ha0 : 0 ≤ a) (ha : a < 3)
    (hM : ∀ n : ℕ, |mert n| ≤ C * (n : ℝ) ^ a) (N E : ℕ) (hE : E ≤ N) :
    |(∑ d ∈ Icc 1 N, (μ d : ℝ) * S (N / d ^ 6)) - ∑ d ∈ Icc 1 E, (μ d : ℝ) * S (N / d ^ 6)| ≤
      6 * C / (1 - a / 3) * (N : ℝ) ^ ((1 : ℝ) / 2) * ((E : ℝ) + 1) ^ (a - 3) := by
  have hid := congrArg (fun z : ℤ => (z : ℝ)) (sum_split N E hE)
  push_cast at hid
  have hidR : (∑ d ∈ Icc 1 N, (μ d : ℝ) * S (N / d ^ 6)) - ∑ d ∈ Icc 1 E, (μ d : ℝ) * S (N / d ^ 6)
      = ∑ p ∈ box N, ∑ d ∈ Ioc E (r N (wt p)), (μ d : ℝ) := by
    rw [hid]; ring
  rw [hidR]
  have hE1 : (0 : ℝ) < (E : ℝ) + 1 := by positivity
  set K : ℝ := (N : ℝ) / ((E : ℝ) + 1) ^ 6 with hK
  have hK0 : 0 ≤ K := by positivity
  have h3 : 0 < 1 - a / 3 := by linarith
  calc |∑ p ∈ box N, ∑ d ∈ Ioc E (r N (wt p)), (μ d : ℝ)|
      ≤ ∑ p ∈ box N, |∑ d ∈ Ioc E (r N (wt p)), (μ d : ℝ)| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ p ∈ box N, 2 * C * (N : ℝ) ^ (a / 6) *
          (if (wt p : ℝ) ≤ K then (wt p : ℝ) ^ (-(a / 6)) else 0) := by
        refine sum_le_sum fun p hp => ?_
        have hm := one_le_wt hp
        have hm0 : (0 : ℝ) < wt p := by exact_mod_cast hm
        refine (abs_inner_le hC ha0 hM N E (wt p) hm).trans ?_
        split_ifs with h1 h2
        · rw [Real.div_rpow (by positivity) hm0.le, Real.rpow_neg hm0.le]
          apply le_of_eq; ring
        · exfalso; apply h2
          rw [hK, le_div_iff₀ (by positivity)]
          have h1' : (((E + 1) ^ 6 : ℕ) : ℝ) * (wt p : ℝ) ≤ N := by exact_mod_cast h1
          rw [Nat.cast_pow, Nat.cast_add, Nat.cast_one] at h1'
          linarith
        · positivity
        · simp
    _ = 2 * C * (N : ℝ) ^ (a / 6) *
          ∑ p ∈ box N, (if (wt p : ℝ) ≤ K then (wt p : ℝ) ^ (-(a / 6)) else 0) := by
        rw [mul_sum]
    _ ≤ 2 * C * (N : ℝ) ^ (a / 6) * (3 / (1 - 2 * (a / 6)) * K ^ (1 / 2 - a / 6)) := by
        gcongr
        exact sum_wt_rpow_le (by positivity) (by linarith) hK0 N
    _ = 6 * C / (1 - a / 3) * (N : ℝ) ^ ((1 : ℝ) / 2) * ((E : ℝ) + 1) ^ (a - 3) := by
        rw [hK, Real.div_rpow (by positivity) (by positivity),
          show ((E : ℝ) + 1) ^ 6 = ((E : ℝ) + 1) ^ (6 : ℝ) by norm_cast, ← Real.rpow_mul hE1.le]
        have e1 : (N : ℝ) ^ (a / 6) * (N : ℝ) ^ (1 / 2 - a / 6) = (N : ℝ) ^ ((1 : ℝ) / 2) := by
          rw [← Real.rpow_add' (by positivity) (by norm_num)]; congr 1; ring
        have e2 : ((E : ℝ) + 1) ^ (a - 3) = 1 / ((E : ℝ) + 1) ^ (6 * (1 / 2 - a / 6)) := by
          rw [one_div, ← Real.rpow_neg hE1.le]; congr 1; ring
        rw [e2, show (1 : ℝ) - 2 * (a / 6) = 1 - a / 3 by ring, ← e1]
        field_simp
        ring

end PowerfulFC.ETI
