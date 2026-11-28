/-
# Oppermann and Legendre hold for almost every n, under RH

Assuming RH, the `x ≤ N` for which Oppermann's conjecture fails (no prime in `(x(x−1), x²)` or none in
`(x², x(x+1))`) number `O(log³ N)`. Oppermann at `n + 1` gives a prime in `(n², (n+1)²)`, so the same bound holds
for the exceptions to Legendre's conjecture.

Statements: `Oppermann.oppermann_conjecture` and `LegendreConjecture.legendre_conjecture` of
google-deepmind/formal-conjectures (FormalConjectures/Wikipedia/Oppermann.lean, LegendreConjecture.lean, main
9097e2f9), with the same `Ioo` intervals; both are open, and RH alone misses them by a log factor (Selberg's
almost-all interval length is `log² x`, Legendre's is `2√x`).

Proof. One analytic input: `Selberg.volume_no_prime_le` (Selberg 1943, under RH): the `t ∈ (X, 2X]` with no prime in
`(t, t + H]` have measure `≤ K X log²(4X)/H` for `16 log²(4X) ≤ H ≤ √X`. Take `H = √X/4`. If Oppermann fails at
`x` with `X ≤ x² − x` and `x² + x ≤ 2X`, a whole interval `(a, a + H]`, `a ∈ {x² − x, x²}`, of such `t` exists; these
are disjoint for distinct `x`, so at most `16 K log²(4X)` such `x` per `X` (`card_block_le`). The windows `X = (3/2)^k`,
`k ≤ log(N²)/log(3/2)`, catch every `x ≥ 7` (`exists_window`), so the total is `O(log³ N)`.
-/
import LeanClassics.Selberg

open Real Filter MeasureTheory Set

noncomputable section

namespace LeanClassics.OppermannRH

open Classical

/-- Oppermann's conjecture at `x`, in formal-conjectures' form. -/
def OppermannAt (x : ℕ) : Prop :=
  (∃ p ∈ Finset.Ioo (x * (x - 1)) (x ^ 2), p.Prime) ∧ (∃ p ∈ Finset.Ioo (x ^ 2) (x * (x + 1)), p.Prime)

/-- Legendre's conjecture at `n`, in formal-conjectures' form. -/
def LegendreAt (n : ℕ) : Prop := ∃ p ∈ Set.Ioo (n ^ 2) ((n + 1) ^ 2), Nat.Prime p

/-- Oppermann at `n + 1` implies Legendre at `n` (formal-conjectures' `oppermann_implies_legendre`, one point). -/
lemma legendreAt_of_oppermannAt {n : ℕ} (h : OppermannAt (n + 1)) : LegendreAt n := by
  obtain ⟨p, hp, hpp⟩ := h.1
  rw [Finset.mem_Ioo] at hp
  refine ⟨p, ⟨?_, ?_⟩, hpp⟩
  · have : n ^ 2 ≤ (n + 1) * (n + 1 - 1) := by simp [sq]; nlinarith
    omega
  · exact hp.2

/-- The start `a` of a prime-free stretch of length `x` at a failure of Oppermann: `x² − x` if part (i) fails,
else `x²`. -/
def start (x : ℕ) : ℝ :=
  if ∃ p ∈ Finset.Ioo (x * (x - 1)) (x ^ 2), p.Prime then (x : ℝ) ^ 2 else (x : ℝ) ^ 2 - x

lemma start_ge (x : ℕ) : (x : ℝ) ^ 2 - x ≤ start x := by
  unfold start; split_ifs <;> linarith [(Nat.cast_nonneg x : (0 : ℝ) ≤ x)]

lemma start_le (x : ℕ) : start x ≤ (x : ℝ) ^ 2 := by
  unfold start; split_ifs <;> linarith [(Nat.cast_nonneg x : (0 : ℝ) ≤ x)]

/-- At a failure of Oppermann, no prime lies strictly between `start x` and `start x + x`. -/
lemma no_prime_of_not {x : ℕ} (hx : 1 ≤ x) (h : ¬ OppermannAt x) (p : ℕ) (hp : p.Prime) :
    ¬ (start x < p ∧ (p : ℝ) < start x + x) := by
  rintro ⟨h1, h2⟩
  unfold OppermannAt at h
  unfold start at h1 h2
  have hx1 : ((x - 1 : ℕ) : ℝ) = x - 1 := by rw [Nat.cast_sub hx]; simp
  split_ifs at h1 h2 with hi
  · -- part (ii) fails
    apply h ⟨hi, p, ?_, hp⟩
    rw [Finset.mem_Ioo]
    constructor
    · exact_mod_cast h1
    · have : (p : ℝ) < ((x * (x + 1) : ℕ) : ℝ) := by push_cast; nlinarith
      exact_mod_cast this
  · apply hi ⟨p, ?_, hp⟩
    rw [Finset.mem_Ioo]
    constructor
    · have : ((x * (x - 1) : ℕ) : ℝ) < p := by push_cast [hx1]; nlinarith
      exact_mod_cast this
    · have : (p : ℝ) < ((x ^ 2 : ℕ) : ℝ) := by push_cast; nlinarith
      exact_mod_cast this

/-- The failures of Oppermann whose stretch sits in the window `[X, 2X]`. -/
def block (X : ℝ) : Finset ℕ :=
  (Finset.range (⌊2 * X⌋₊ + 1)).filter
    (fun x => 1 ≤ x ∧ X ≤ (x : ℝ) ^ 2 - x ∧ (x : ℝ) ^ 2 + x ≤ 2 * X ∧ ¬ OppermannAt x)

/-- **One window.** Under RH there are `K, X₀` with at most `K log²(4X)` failures of Oppermann in `block X`, for
every `X ≥ X₀`. -/
theorem card_block_le (hRH : RiemannHypothesis) :
    ∃ K X₀ : ℝ, 0 ≤ K ∧ 1 ≤ X₀ ∧ ∀ X : ℝ, X₀ ≤ X → ((block X).card : ℝ) ≤ K * Real.log (4 * X) ^ 2 := by
  obtain ⟨K, hK0, hK⟩ := Selberg.volume_no_prime_le hRH
  -- 64 log²(4X) ≤ √X eventually
  have hlog := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).bound
    (show (0 : ℝ) < 1 / 16 by norm_num)
  have hev : ∀ᶠ X : ℝ in atTop, 64 * Real.log (4 * X) ^ 2 ≤ Real.sqrt X := by
    have h4 := (tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 4)).eventually hlog
    filter_upwards [h4, eventually_ge_atTop (1 : ℝ)] with X hX hX1
    simp only [id] at hX
    have hl0 : 0 ≤ Real.log (4 * X) := Real.log_nonneg (by linarith)
    have hX4 : ‖Real.log (4 * X)‖ = Real.log (4 * X) := Real.norm_of_nonneg hl0
    have hr : ‖(4 * X) ^ (1 / 4 : ℝ)‖ = (4 * X) ^ (1 / 4 : ℝ) := Real.norm_of_nonneg (by positivity)
    rw [hX4, hr] at hX
    have hsq : ((4 * X) ^ (1 / 4 : ℝ)) ^ 2 = 2 * Real.sqrt X := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), Real.sqrt_eq_rpow,
        Real.mul_rpow (by norm_num) (by linarith)]
      norm_num
    have := pow_le_pow_left₀ hl0 hX 2
    rw [mul_pow, hsq] at this
    nlinarith [Real.sqrt_nonneg X]
  obtain ⟨X₁, hX₁⟩ := eventually_atTop.1 hev
  refine ⟨16 * K, max X₁ 16, by positivity, le_max_of_le_right (by norm_num), fun X hX => ?_⟩
  have hX16 : 16 ≤ X := le_of_max_le_right hX
  have hX1 : 1 ≤ X := by linarith
  have hX0 : 0 < X := by linarith
  have hsX : 4 ≤ Real.sqrt X := by
    rw [show (4 : ℝ) = Real.sqrt 16 by rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt hX16
  set H := Real.sqrt X / 4 with hH
  have hH0 : 0 < H := by positivity
  have h64 := hX₁ X (le_of_max_le_left hX)
  have hHlo : 16 * Real.log (4 * X) ^ 2 ≤ H := by rw [hH]; linarith
  have hHhi : H ≤ Real.sqrt X := by rw [hH]; linarith [Real.sqrt_nonneg X]
  have hvol := hK X H hX1 hHlo hHhi
  -- every x in the block has x ≥ √X, so H ≤ x / 4
  have hxbig : ∀ x ∈ block X, 4 * H ≤ (x : ℝ) := by
    intro x hx
    simp only [block, Finset.mem_filter] at hx
    obtain ⟨-, -, h2, -, -⟩ := hx
    rw [hH, mul_div_cancel₀ _ (by norm_num : (4 : ℝ) ≠ 0)]
    rw [Real.sqrt_le_left (by positivity)]
    nlinarith [(Nat.cast_nonneg x : (0 : ℝ) ≤ x)]
  -- the stretches (start x, start x + H] are disjoint and inside the bad set
  set S := ⋃ x ∈ block X, Ioc (start x) (start x + H) with hS
  have hsub : S ⊆ {t ∈ Ioc X (2 * X) | ∀ p : ℕ, p.Prime → ¬ (t < p ∧ (p : ℝ) ≤ t + H)} := by
    intro t ht
    simp only [hS, mem_iUnion, mem_Ioc] at ht
    obtain ⟨x, hx, ht1, ht2⟩ := ht
    have hbx := hxbig x hx
    simp only [block, Finset.mem_filter] at hx
    obtain ⟨-, hx1, hXa, hXb, hbad⟩ := hx
    have hs1 := start_ge x
    have hs2 := start_le x
    refine ⟨⟨by linarith, by linarith⟩, fun p hp hpt => ?_⟩
    exact no_prime_of_not hx1 hbad p hp ⟨by linarith [hpt.1], by linarith [hpt.2]⟩
  have hdisj : (block X : Set ℕ).PairwiseDisjoint (fun x => Ioc (start x) (start x + H)) := by
    intro x hx y hy hxy
    have hbx := hxbig x hx
    have hby := hxbig y hy
    rw [Function.onFun, Set.disjoint_iff]
    rintro t ⟨⟨hx1, hx2⟩, ⟨hy1, hy2⟩⟩
    have sx1 := start_ge x; have sx2 := start_le x; have sy1 := start_ge y; have sy2 := start_le y
    rcases lt_or_gt_of_ne hxy with h | h
    · have h' : (x : ℝ) + 1 ≤ y := by exact_mod_cast h
      nlinarith
    · have h' : (y : ℝ) + 1 ≤ x := by exact_mod_cast h
      nlinarith
  have hmeas : volume S = ∑ x ∈ block X, ENNReal.ofReal H := by
    rw [hS, measure_biUnion_finset hdisj (fun x _ => measurableSet_Ioc)]
    congr 1; ext x; rw [Real.volume_Ioc]; congr 1; ring
  have hle := (measure_mono hsub).trans hvol
  rw [hmeas, Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _)] at hle
  have hle' := (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 hle
  -- card · H ≤ K X log²/H, H² = X/16
  have hH2 : H * H = X / 16 := by
    rw [hH]; field_simp; rw [Real.sq_sqrt hX0.le]; ring
  rw [le_div_iff₀ hH0] at hle'
  have : ((block X).card : ℝ) * (X / 16) ≤ K * X * Real.log (4 * X) ^ 2 := by
    rw [← hH2]; linarith
  have hfin : ((block X).card : ℝ) * X ≤ 16 * K * Real.log (4 * X) ^ 2 * X := by nlinarith
  exact le_of_mul_le_mul_right (by linarith) hX0

/-- Every `x ≥ 7` lies in some window `X = (3/2)^k` with `X ≤ x² − x`, `x² + x ≤ 2X`. -/
lemma exists_window {x : ℕ} (hx : 7 ≤ x) :
    ∃ k : ℕ, (3 / 2 : ℝ) ^ k ≤ (x : ℝ) ^ 2 - x ∧ (x : ℝ) ^ 2 + x ≤ 2 * (3 / 2 : ℝ) ^ k := by
  have hx7 : (7 : ℝ) ≤ x := by exact_mod_cast hx
  set a : ℝ := (x : ℝ) ^ 2 - x with ha
  have ha1 : 1 ≤ a := by rw [ha]; nlinarith
  obtain ⟨k, hk1, hk2⟩ := exists_nat_pow_near ha1 (by norm_num : (1 : ℝ) < 3 / 2)
  refine ⟨k, hk1, ?_⟩
  rw [pow_succ] at hk2
  nlinarith

/-- **Oppermann fails for at most `O(log³ N)` of the `x ≤ N`, under RH.** -/
theorem card_not_oppermann_le (hRH : RiemannHypothesis) :
    ∃ C : ℝ, ∀ N : ℕ, 2 ≤ N →
      (((Finset.range (N + 1)).filter (fun x => ¬ OppermannAt x)).card : ℝ) ≤ C * Real.log N ^ 3 := by
  obtain ⟨K, X₀, hK0, hX₀, hK⟩ := card_block_le hRH
  -- windows below X₀ hold boundedly many x; take x₁ with every x ≥ x₁ in a window ≥ X₀
  obtain ⟨x₁, hx₁⟩ : ∃ x₁ : ℕ, 7 ≤ x₁ ∧ 2 * X₀ ≤ (x₁ : ℝ) ^ 2 - x₁ := by
    obtain ⟨m, hm⟩ := exists_nat_ge (2 * X₀ + 7)
    refine ⟨m, by exact_mod_cast (show (7 : ℝ) ≤ m by linarith), ?_⟩
    have : (1 : ℝ) ≤ m := by linarith
    nlinarith
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set c3 := Real.log (3 / 2) with hc3
  have hc30 : 0 < c3 := Real.log_pos (by norm_num)
  refine ⟨(x₁ : ℝ) / Real.log 2 ^ 3 + 16 * K * (2 / c3 + 1 / Real.log 2), fun N hN => ?_⟩
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hlN : Real.log 2 ≤ Real.log N := Real.log_le_log (by norm_num) hN2
  have hlN0 : 0 < Real.log N := hl2.trans_le hlN
  -- the windows used: k ≤ M with X₀ ≤ (3/2)^k
  set M := ⌊2 * Real.log N / c3⌋₊ with hM
  set W := (Finset.range (M + 1)).filter (fun k => X₀ ≤ (3 / 2 : ℝ) ^ k) with hW
  set bad := (Finset.range (N + 1)).filter (fun x => ¬ OppermannAt x) with hbad
  have hcover : bad ⊆ Finset.range x₁ ∪ W.biUnion (fun k => block ((3 / 2 : ℝ) ^ k)) := by
    intro x hx
    rw [hbad, Finset.mem_filter, Finset.mem_range] at hx
    rw [Finset.mem_union, Finset.mem_range, Finset.mem_biUnion]
    by_cases hxs : x < x₁
    · exact Or.inl hxs
    right
    push_neg at hxs
    have hx7 : 7 ≤ x := hx₁.1.trans hxs
    obtain ⟨k, hk1, hk2⟩ := exists_window hx7
    have hxN : (x : ℝ) ≤ N := by exact_mod_cast Nat.lt_succ_iff.1 hx.1
    have hx1 : (1 : ℝ) ≤ x := by exact_mod_cast (show 1 ≤ x by omega)
    have hxx : (x₁ : ℝ) ≤ x := by exact_mod_cast hxs
    have hx₁1 : (7 : ℝ) ≤ x₁ := by exact_mod_cast hx₁.1
    refine ⟨k, ?_, ?_⟩
    · rw [hW, Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff, hM]
      refine ⟨?_, by nlinarith [hx₁.2]⟩
      apply Nat.le_floor
      rw [le_div_iff₀ hc30, hc3]
      have hpos : (0 : ℝ) < (3 / 2) ^ k := by positivity
      have : (3 / 2 : ℝ) ^ k ≤ (N : ℝ) ^ 2 := by nlinarith
      calc (k : ℝ) * Real.log (3 / 2) = Real.log ((3 / 2 : ℝ) ^ k) := by rw [Real.log_pow]
        _ ≤ Real.log ((N : ℝ) ^ 2) := Real.log_le_log hpos this
        _ = 2 * Real.log N := by rw [Real.log_pow]; norm_num
    · simp only [block, Finset.mem_filter, Finset.mem_range]
      refine ⟨?_, by omega, hk1, hk2, hx.2⟩
      apply Nat.lt_succ_of_le
      apply Nat.le_floor
      push_cast
      nlinarith
  have hcard := (Finset.card_le_card hcover).trans (Finset.card_union_le _ _)
  have hbu := Finset.card_biUnion_le (s := W) (t := fun k => block ((3 / 2 : ℝ) ^ k))
  have hwin : ∀ k ∈ W, ((block ((3 / 2 : ℝ) ^ k)).card : ℝ) ≤ K * (4 * Real.log N) ^ 2 := by
    intro k hk
    rw [hW, Finset.mem_filter, Finset.mem_range] at hk
    refine (hK _ hk.2).trans (mul_le_mul_of_nonneg_left ?_ hK0)
    have hpos : (0 : ℝ) < (3 / 2) ^ k := by positivity
    have hkle : (k : ℝ) ≤ 2 * Real.log N / c3 :=
      (Nat.cast_le.2 (Nat.lt_succ_iff.1 hk.1)).trans (Nat.floor_le (by positivity))
    have hlk : Real.log ((3 / 2 : ℝ) ^ k) ≤ 2 * Real.log N := by
      rw [Real.log_pow]; rw [le_div_iff₀ hc30] at hkle; linarith
    have h1 : (1 : ℝ) ≤ (3 / 2) ^ k := one_le_pow₀ (by norm_num)
    have h4 : 0 ≤ Real.log (4 * (3 / 2 : ℝ) ^ k) := Real.log_nonneg (by linarith)
    have h44 : Real.log (4 * (3 / 2 : ℝ) ^ k) ≤ 4 * Real.log N := by
      rw [Real.log_mul (by norm_num) hpos.ne']
      have : Real.log 4 = 2 * Real.log 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
      linarith
    exact pow_le_pow_left₀ h4 h44 2
  have hsum : ((W.biUnion (fun k => block ((3 / 2 : ℝ) ^ k))).card : ℝ) ≤ (M + 1) * (K * (4 * Real.log N) ^ 2) := by
    calc ((W.biUnion (fun k => block ((3 / 2 : ℝ) ^ k))).card : ℝ)
        ≤ ∑ k ∈ W, ((block ((3 / 2 : ℝ) ^ k)).card : ℝ) := by exact_mod_cast hbu
      _ ≤ ∑ k ∈ W, K * (4 * Real.log N) ^ 2 := Finset.sum_le_sum hwin
      _ = W.card * (K * (4 * Real.log N) ^ 2) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (M + 1) * (K * (4 * Real.log N) ^ 2) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        have := (Finset.card_filter_le (Finset.range (M + 1)) (fun k => X₀ ≤ (3 / 2 : ℝ) ^ k))
        rw [Finset.card_range] at this
        exact_mod_cast this
  have hMle : (M : ℝ) ≤ 2 * Real.log N / c3 := Nat.floor_le (by positivity)
  have hcardR : (bad.card : ℝ) ≤ x₁ + (M + 1) * (K * (4 * Real.log N) ^ 2) := by
    have : (bad.card : ℝ) ≤ ((Finset.range x₁).card : ℝ) + ((W.biUnion (fun k => block ((3 / 2 : ℝ) ^ k))).card : ℝ) := by
      exact_mod_cast hcard
    rw [Finset.card_range] at this
    linarith
  -- assemble: x₁ ≤ x₁ (log N / log 2)³ and log N ≥ log 2
  have hr : 1 ≤ Real.log N / Real.log 2 := by rw [le_div_iff₀ hl2]; linarith
  have hr3 : 1 ≤ (Real.log N / Real.log 2) ^ 3 := one_le_pow₀ hr
  have ht1 : (x₁ : ℝ) ≤ (x₁ : ℝ) / Real.log 2 ^ 3 * Real.log N ^ 3 := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    have : Real.log 2 ^ 3 ≤ Real.log N ^ 3 := pow_le_pow_left₀ hl2.le hlN 3
    nlinarith [(Nat.cast_nonneg x₁ : (0 : ℝ) ≤ x₁)]
  have ht2 : (M + 1 : ℝ) * (K * (4 * Real.log N) ^ 2) ≤
      16 * K * (2 / c3 + 1 / Real.log 2) * Real.log N ^ 3 := by
    have h1 : (1 : ℝ) ≤ Real.log N / Real.log 2 := hr
    have hM1 : (M + 1 : ℝ) ≤ (2 / c3 + 1 / Real.log 2) * Real.log N := by
      have : 2 * Real.log N / c3 = 2 / c3 * Real.log N := by ring
      have h2 : (1 : ℝ) ≤ 1 / Real.log 2 * Real.log N := by
        rw [one_div_mul_eq_div]; exact h1
      nlinarith
    have hK4 : 0 ≤ K * (4 * Real.log N) ^ 2 := by positivity
    calc (M + 1 : ℝ) * (K * (4 * Real.log N) ^ 2)
        ≤ (2 / c3 + 1 / Real.log 2) * Real.log N * (K * (4 * Real.log N) ^ 2) :=
          mul_le_mul_of_nonneg_right hM1 hK4
      _ = 16 * K * (2 / c3 + 1 / Real.log 2) * Real.log N ^ 3 := by ring
  calc (bad.card : ℝ) ≤ x₁ + (M + 1) * (K * (4 * Real.log N) ^ 2) := hcardR
    _ ≤ (x₁ : ℝ) / Real.log 2 ^ 3 * Real.log N ^ 3 + 16 * K * (2 / c3 + 1 / Real.log 2) * Real.log N ^ 3 :=
        add_le_add ht1 ht2
    _ = ((x₁ : ℝ) / Real.log 2 ^ 3 + 16 * K * (2 / c3 + 1 / Real.log 2)) * Real.log N ^ 3 := by ring

/-- **Legendre fails for at most `O(log³ N)` of the `n ≤ N`, under RH.** -/
theorem card_not_legendre_le (hRH : RiemannHypothesis) :
    ∃ C : ℝ, ∀ N : ℕ, 2 ≤ N →
      (((Finset.range (N + 1)).filter (fun n => ¬ LegendreAt n)).card : ℝ) ≤ C * Real.log N ^ 3 := by
  obtain ⟨C, hC⟩ := card_not_oppermann_le hRH
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨C * (Real.log 3 / Real.log 2) ^ 3 * 8, fun N hN => ?_⟩
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hlN : Real.log 2 ≤ Real.log N := Real.log_le_log (by norm_num) hN2
  -- n ↦ n + 1 maps Legendre failures ≤ N into Oppermann failures ≤ N + 1
  have hinj : ((Finset.range (N + 1)).filter (fun n => ¬ LegendreAt n)).card ≤
      ((Finset.range (N + 2)).filter (fun x => ¬ OppermannAt x)).card := by
    apply Finset.card_le_card_of_injOn (fun n => n + 1)
    · intro n hn
      simp only [Finset.coe_filter, Set.mem_setOf_eq, Finset.mem_range] at hn ⊢
      exact ⟨by omega, fun h => hn.2 (legendreAt_of_oppermannAt h)⟩
    · intro a _ b _ h; simpa using h
  have hC1 := hC (N + 1) (by omega)
  have hC0 : 0 ≤ C := by
    have h := hC 2 le_rfl
    have : 0 < Real.log (2 : ℕ) ^ 3 := by push_cast; positivity
    by_contra hneg; push_neg at hneg
    have : C * Real.log (2 : ℕ) ^ 3 < 0 := mul_neg_of_neg_of_pos hneg this
    linarith [(Nat.cast_nonneg _ : (0 : ℝ) ≤ (((Finset.range (2 + 1)).filter (fun x => ¬ OppermannAt x)).card : ℝ))]
  -- log (N + 1) ≤ 2 log N
  have hlog : Real.log ((N + 1 : ℕ) : ℝ) ≤ 2 * Real.log N := by
    have h : ((N + 1 : ℕ) : ℝ) ≤ (N : ℝ) ^ 2 := by push_cast; nlinarith
    calc Real.log ((N + 1 : ℕ) : ℝ) ≤ Real.log ((N : ℝ) ^ 2) := Real.log_le_log (by positivity) h
      _ = 2 * Real.log N := by rw [Real.log_pow]; norm_num
  have hl0 : 0 ≤ Real.log ((N + 1 : ℕ) : ℝ) := Real.log_nonneg (by push_cast; linarith)
  have h3 : Real.log ((N + 1 : ℕ) : ℝ) ^ 3 ≤ 8 * Real.log N ^ 3 := by
    have := pow_le_pow_left₀ hl0 hlog 3; nlinarith
  have hr : 1 ≤ (Real.log 3 / Real.log 2) ^ 3 :=
    one_le_pow₀ (by rw [le_div_iff₀ hl2]; simpa using Real.log_le_log (by norm_num) (by norm_num : (2 : ℝ) ≤ 3))
  calc (((Finset.range (N + 1)).filter (fun n => ¬ LegendreAt n)).card : ℝ)
      ≤ (((Finset.range (N + 1 + 1)).filter (fun x => ¬ OppermannAt x)).card : ℝ) := by exact_mod_cast hinj
    _ ≤ C * Real.log ((N + 1 : ℕ) : ℝ) ^ 3 := hC1
    _ ≤ C * (8 * Real.log N ^ 3) := mul_le_mul_of_nonneg_left h3 hC0
    _ ≤ C * (Real.log 3 / Real.log 2) ^ 3 * 8 * Real.log N ^ 3 := by
        have : 0 ≤ C * (8 * Real.log N ^ 3) := by positivity
        nlinarith

end LeanClassics.OppermannRH
