import RefactorableFC.Defs
import LeanClassics.OmegaNormalOrder

/-!
# Kennedy–Cooper (1990): refactorable numbers have natural density 0, in formal-conjectures' wording

FC (`FormalConjectures/Wikipedia/RefactorableNumber.lean`, `ea8e3e19`, category research solved):

    {n : ℕ | n.IsRefactorable}.HasDensity 0

Proof (unconditional; Turán's variance bound is the only analytic input).

1. **Parity lemma** (`two_pow_omega_dvd`). Write `n = b² a` with `a` squarefree. Each prime `p ∣ a` has odd
   exponent `2 v_p(b) + 1` in `n`, so `2 ∣ v_p(n) + 1`, and `2^ω(a) ∣ ∏_{p ∣ n} (v_p(n) + 1) = d(n)`. If `n` is
   refactorable, `2^ω(a) ∣ n`.
2. **Few `ω`** (`card_omega_lt_le`): for fixed `K`, `#{a ≤ y : ω(a) < K} ≤ ε y + Y(K, ε)`, from
   `LeanClassics.OmegaNormalOrder.card_omega_far_le` (`ω` is near `log log y` for most `a ≤ y`).
3. **Cover.** A refactorable `n ≤ N` has `2^K ∣ n`, or a square divisor `b² ∣ n` with `b > B`, or `n = b² a` with
   `b ≤ B` and `ω(a) < K`. So the count is at most `N/2^K + 2N/(B+1) + B(ε N + Y)`, and `K`, `B`, `ε`, `N` are
   chosen so each term is below `δ N / 4`.
-/

open Finset Filter Real
open scoped ArithmeticFunction.omega

namespace RefactorableFC

lemma omega_eq_card_primeFactors (n : ℕ) : ω n = n.primeFactors.card := by
  rw [ArithmeticFunction.cardDistinctFactors_apply, Nat.primeFactors, List.card_toFinset]

/-- Step 1: for `n = b² a` with `a` squarefree and `n ≠ 0`, `2^ω(a)` divides the divisor count of `n`. -/
theorem two_pow_omega_dvd_card_divisors {a b : ℕ} (ha : Squarefree a) (hn : b ^ 2 * a ≠ 0) :
    2 ^ ω a ∣ (b ^ 2 * a).divisors.card := by
  have ha0 : a ≠ 0 := by rintro rfl; simp at hn
  have hb0 : b ^ 2 ≠ 0 := by rintro h; rw [h, zero_mul] at hn; exact hn rfl
  rw [Nat.card_divisors hn, omega_eq_card_primeFactors, ← Finset.prod_const]
  refine dvd_trans (Finset.prod_dvd_prod_of_dvd (fun _ => 2) _ fun p hp => ?_)
    (Finset.prod_dvd_prod_of_subset _ _ _ (Nat.primeFactors_mono (Dvd.intro_left _ rfl) hn))
  have hpa : a.factorization p = 1 :=
    le_antisymm (ha.natFactorization_le_one p)
      (Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp (by simpa using hp)))
  rw [Nat.factorization_mul hb0 ha0, Finsupp.add_apply, hpa, Nat.factorization_pow]
  simp only [Finsupp.smul_apply, smul_eq_mul]
  exact ⟨b.factorization p + 1, by ring⟩

/-- Step 1 for refactorable numbers. -/
theorem two_pow_omega_dvd {a b : ℕ} (ha : Squarefree a) (h : (b ^ 2 * a).IsRefactorable) :
    2 ^ ω a ∣ b ^ 2 * a :=
  (two_pow_omega_dvd_card_divisors ha (by have := h.1; omega)).trans h.2

/-- Step 2: numbers with fewer than `K` distinct prime factors are sparse. -/
theorem card_omega_lt_le (K : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ Y : ℕ, ∀ y : ℕ, ((#{a ∈ Ioc 0 y | ω a < K} : ℕ) : ℝ) ≤ ε * y + Y := by
  obtain ⟨C, hC⟩ := LeanClassics.OmegaNormalOrder.card_omega_far_le
  set C' := max C 0
  set M : ℝ := max (2 * K + 1) (4 * C' / ε)
  have hlim : Tendsto (fun y : ℕ => Real.log (Real.log y)) atTop atTop :=
    Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  obtain ⟨Y0, hY0⟩ := eventually_atTop.mp (hlim.eventually_ge_atTop M)
  refine ⟨max Y0 3, fun y => ?_⟩
  by_cases hy : y < max Y0 3
  · have h1 : (#{a ∈ Ioc 0 y | ω a < K} : ℕ) ≤ y :=
      (card_filter_le _ _).trans (by simp)
    have : ((#{a ∈ Ioc 0 y | ω a < K} : ℕ) : ℝ) ≤ (max Y0 3 : ℕ) := by exact_mod_cast (h1.trans hy.le)
    have : 0 ≤ ε * y := by positivity
    linarith
  push_neg at hy
  have hy3 : 3 ≤ y := le_trans (le_max_right _ _) hy
  have hL := hY0 y (le_trans (le_max_left _ _) hy)
  set L := Real.log (Real.log y)
  have hLK : 2 * (K : ℝ) + 1 ≤ L := le_trans (le_max_left _ _) hL
  have hLC : 4 * C' / ε ≤ L := le_trans (le_max_right _ _) hL
  have ht : 0 < L - K := by linarith
  have hsub : (#{a ∈ Ioc 0 y | ω a < K} : ℕ) ≤
      #{n ∈ Ioc 0 y | L - K ≤ |(ArithmeticFunction.cardDistinctFactors n : ℝ) - L|} := by
    refine card_le_card fun a ha => ?_
    simp only [mem_filter] at ha ⊢
    refine ⟨ha.1, ?_⟩
    have : ((ω a : ℕ) : ℝ) < K := by exact_mod_cast ha.2
    rw [abs_sub_comm, abs_of_nonneg (by linarith)]
    linarith
  have hb := hC y hy3 (L - K) ht
  have hy0 : (0 : ℝ) ≤ y := by positivity
  have hL1 : 0 < 1 + L := by linarith
  have hkey : C * y * (1 + L) / (L - K) ^ 2 ≤ ε * y := by
    have h2 : (1 + L) / 2 ≤ L - K := by linarith
    have hsq : (1 + L) ^ 2 / 4 ≤ (L - K) ^ 2 := by nlinarith
    have hC' : C ≤ C' := le_max_left _ _
    have hC'0 : 0 ≤ C' := le_max_right _ _
    rw [div_le_iff₀ (by positivity)]
    have hεL : 4 * C' ≤ ε * L := by rw [div_le_iff₀ hε] at hLC; linarith
    calc C * y * (1 + L) ≤ C' * y * (1 + L) := by gcongr
      _ = y * (4 * C') * ((1 + L) / 4) := by ring
      _ ≤ y * (ε * (1 + L)) * ((1 + L) / 4) := by
          have h4 : 4 * C' ≤ ε * (1 + L) := by rw [mul_add, mul_one]; linarith
          gcongr
      _ = ε * y * ((1 + L) ^ 2 / 4) := by ring
      _ ≤ ε * y * (L - K) ^ 2 := by gcongr
  have : ((#{a ∈ Ioc 0 y | ω a < K} : ℕ) : ℝ) ≤ ε * y := by
    calc _ ≤ ((#{n ∈ Ioc 0 y | L - K ≤ |(ArithmeticFunction.cardDistinctFactors n : ℝ) - L|} : ℕ) : ℝ) := by
          exact_mod_cast hsub
      _ ≤ _ := hb
      _ ≤ _ := hkey
  have : (0 : ℝ) ≤ ((max Y0 3 : ℕ) : ℝ) := by positivity
  linarith

/-- Step 3, the cover: every refactorable `n ≤ N` lies in one of three sets. -/
theorem refactorable_subset (K B N : ℕ) :
    {n ∈ Ioc 0 N | n.IsRefactorable} ⊆
      {n ∈ Ioc 0 N | 2 ^ K ∣ n} ∪
        ((Ioo B (N + 1)).biUnion (fun b => {n ∈ Ioc 0 N | b ^ 2 ∣ n}) ∪
          (Icc 1 B).biUnion (fun b => ({a ∈ Ioc 0 (N / b ^ 2) | ω a < K}).image (b ^ 2 * ·))) := by
  intro n hn
  simp only [mem_filter, mem_Ioc] at hn
  obtain ⟨⟨hn0, hnN⟩, hr⟩ := hn
  set_option linter.deprecated false in
  obtain ⟨a, b, hab, hsq⟩ := Nat.sq_mul_squarefree n
  subst hab
  have ha0 : 0 < a := Nat.pos_of_ne_zero (by rintro rfl; simp at hn0)
  have hb0 : 0 < b := Nat.pos_of_ne_zero (by rintro rfl; simp at hn0)
  by_cases h2K : 2 ^ K ∣ b ^ 2 * a
  · exact mem_union_left _ (mem_filter.mpr ⟨mem_Ioc.mpr ⟨hn0, hnN⟩, h2K⟩)
  refine mem_union_right _ ?_
  have hK : ω a < K := by
    by_contra h
    exact h2K ((pow_dvd_pow 2 (not_lt.mp h)).trans (two_pow_omega_dvd hsq hr))
  by_cases hbB : b ≤ B
  · refine mem_union_right _ (mem_biUnion.mpr ⟨b, mem_Icc.mpr ⟨hb0, hbB⟩, mem_image.mpr ⟨a, ?_, rfl⟩⟩)
    refine mem_filter.mpr ⟨mem_Ioc.mpr ⟨ha0, ?_⟩, hK⟩
    rw [Nat.le_div_iff_mul_le (by positivity)]
    linarith [mul_comm a (b ^ 2)]
  · push_neg at hbB
    have hbN : b ≤ N := by
      have h1 : b ≤ b ^ 2 := by nlinarith
      have h2 : b ^ 2 ≤ b ^ 2 * a := Nat.le_mul_of_pos_right _ ha0
      omega
    exact mem_union_left _ (mem_biUnion.mpr ⟨b, mem_Ioo.mpr ⟨hbB, by omega⟩,
      mem_filter.mpr ⟨mem_Ioc.mpr ⟨hn0, hnN⟩, Dvd.intro _ rfl⟩⟩)

/-- Step 3, the count: refactorable numbers up to `N` are eventually fewer than `δ N`. -/
theorem card_refactorable_le {δ : ℝ} (hδ : 0 < δ) :
    ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N → ((#{n ∈ Ioc 0 N | n.IsRefactorable} : ℕ) : ℝ) ≤ δ * N := by
  obtain ⟨K, hK⟩ := exists_pow_lt_of_lt_one (show (0 : ℝ) < δ / 4 by positivity)
    (show (1 / 2 : ℝ) < 1 by norm_num)
  obtain ⟨B, hB⟩ := exists_nat_gt (8 / δ)
  have hB0 : (0 : ℝ) < B := lt_trans (by positivity) hB
  have hBtail : 2 / ((B : ℝ) + 1) ≤ δ / 4 := by
    rw [div_le_iff₀ (by positivity)]
    rw [div_lt_iff₀ hδ] at hB
    nlinarith
  set ε := δ / (4 * B) with hε
  have hε0 : 0 < ε := by positivity
  obtain ⟨Y, hY⟩ := card_omega_lt_le K hε0
  obtain ⟨N0, hN0⟩ := exists_nat_gt (4 * B * Y / δ)
  refine ⟨N0, fun N hN => ?_⟩
  have hNr : 4 * B * Y / δ < N := lt_of_lt_of_le hN0 (by exact_mod_cast hN)
  have hN0' : (0 : ℝ) ≤ N := by positivity
  -- the three pieces
  have h1 : ((#{n ∈ Ioc 0 N | 2 ^ K ∣ n} : ℕ) : ℝ) ≤ δ / 4 * N := by
    rw [Nat.Ioc_filter_dvd_card_eq_div]
    refine (Nat.cast_div_le).trans ?_
    push_cast
    rw [div_eq_mul_inv, mul_comm]
    gcongr
    rw [← inv_pow, inv_eq_one_div]; exact hK.le
  have h3 : (((Ioo B (N + 1)).biUnion (fun b => {n ∈ Ioc 0 N | b ^ 2 ∣ n})).card : ℝ) ≤ δ / 4 * N := by
    refine (Nat.cast_le.mpr card_biUnion_le).trans ?_
    push_cast
    calc ∑ b ∈ Ioo B (N + 1), ((#{n ∈ Ioc 0 N | b ^ 2 ∣ n} : ℕ) : ℝ)
        ≤ ∑ b ∈ Ioo B (N + 1), (N : ℝ) * ((b : ℝ) ^ 2)⁻¹ := by
          refine sum_le_sum fun b _ => ?_
          rw [Nat.Ioc_filter_dvd_card_eq_div]
          refine (Nat.cast_div_le).trans (le_of_eq ?_)
          push_cast; ring
      _ = N * ∑ b ∈ Ioo B (N + 1), ((b : ℝ) ^ 2)⁻¹ := by rw [mul_sum]
      _ ≤ N * (2 / ((B : ℝ) + 1)) := by gcongr; exact sum_Ioo_inv_sq_le _ _
      _ ≤ δ / 4 * N := by rw [mul_comm]; gcongr
  have h2 : (((Icc 1 B).biUnion (fun b =>
      ({a ∈ Ioc 0 (N / b ^ 2) | ω a < K}).image (b ^ 2 * ·))).card : ℝ) ≤ δ / 4 * N + δ / 4 * N := by
    refine (Nat.cast_le.mpr card_biUnion_le).trans ?_
    push_cast
    calc ∑ b ∈ Icc 1 B, ((({a ∈ Ioc 0 (N / b ^ 2) | ω a < K}).image (b ^ 2 * ·)).card : ℝ)
        ≤ ∑ b ∈ Icc 1 B, (ε * N + Y) := by
          refine sum_le_sum fun b _ => ?_
          refine (Nat.cast_le.mpr card_image_le).trans ((hY _).trans ?_)
          have : ((N / b ^ 2 : ℕ) : ℝ) ≤ N := by exact_mod_cast Nat.div_le_self _ _
          gcongr
      _ = B * (ε * N + Y) := by simp; ring
      _ = δ / 4 * N + B * Y := by rw [hε]; field_simp
      _ ≤ δ / 4 * N + δ / 4 * N := by
          rw [div_lt_iff₀ hδ] at hNr
          nlinarith
  have hsub := card_le_card (refactorable_subset K B N)
  have hu : #({n ∈ Ioc 0 N | 2 ^ K ∣ n} ∪
        ((Ioo B (N + 1)).biUnion (fun b => {n ∈ Ioc 0 N | b ^ 2 ∣ n}) ∪
          (Icc 1 B).biUnion (fun b => ({a ∈ Ioc 0 (N / b ^ 2) | ω a < K}).image (b ^ 2 * ·)))) ≤
      #{n ∈ Ioc 0 N | 2 ^ K ∣ n} +
        (#((Ioo B (N + 1)).biUnion (fun b => {n ∈ Ioc 0 N | b ^ 2 ∣ n})) +
          #((Icc 1 B).biUnion (fun b => ({a ∈ Ioc 0 (N / b ^ 2) | ω a < K}).image (b ^ 2 * ·)))) :=
    (card_union_le _ _).trans (Nat.add_le_add_left (card_union_le _ _) _)
  have : ((#{n ∈ Ioc 0 N | n.IsRefactorable} : ℕ) : ℝ) ≤ δ / 4 * N + δ / 4 * N + (δ / 4 * N + δ / 4 * N) := by
    refine (Nat.cast_le.mpr (hsub.trans hu)).trans ?_
    push_cast
    linarith
  linarith

/-- **Kennedy–Cooper (1990)**, FC's exact statement `{n : ℕ | n.IsRefactorable}.HasDensity 0`, with FC's
`Nat.IsRefactorable` and `Set.HasDensity` read as their verbatim copies in `RefactorableFC.Defs`. -/
theorem refactorable_hasDensity_zero :
    {n : ℕ | n.IsRefactorable}.HasDensity 0 := by
  unfold Set.HasDensity
  have hden : ∀ b : ℕ, ((Set.univ : Set ℕ) ∩ Set.Iio b).ncard = b := by
    intro b
    rw [show ((Set.univ : Set ℕ) ∩ Set.Iio b) = ↑(range b) by ext; simp, Set.ncard_coe_finset, card_range]
  have hnum : ∀ b : ℕ, (({n : ℕ | n.IsRefactorable} ∩ Set.univ) ∩ Set.Iio b).ncard ≤
      #{n ∈ Ioc 0 b | n.IsRefactorable} := by
    intro b
    rw [← Set.ncard_coe_finset]
    refine Set.ncard_le_ncard (fun n hn => ?_) (Finset.finite_toSet _)
    have hr : n.IsRefactorable := by simpa using hn.1
    have hlt : n < b := hn.2
    simp only [coe_filter, mem_Ioc]
    exact ⟨⟨hr.1, hlt.le⟩, hr⟩
  refine tendsto_order.2 ⟨fun a ha => Eventually.of_forall fun b => lt_of_lt_of_le ha (by positivity),
    fun a ha => ?_⟩
  obtain ⟨N0, hN0⟩ := card_refactorable_le (show 0 < a / 2 by positivity)
  refine eventually_atTop.mpr ⟨max N0 1, fun b hb => ?_⟩
  have hb1 : (0 : ℝ) < b := by exact_mod_cast (show 0 < b by omega)
  simp only [Set.partialDensity]
  rw [hden, div_lt_iff₀ hb1]
  calc _ ≤ ((#{n ∈ Ioc 0 b | n.IsRefactorable} : ℕ) : ℝ) := by exact_mod_cast hnum b
    _ ≤ a / 2 * b := hN0 b (le_trans (le_max_left _ _) hb)
    _ < a * b := by nlinarith

end RefactorableFC
