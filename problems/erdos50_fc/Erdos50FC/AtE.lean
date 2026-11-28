import Erdos50FC.Statement
import LeanClassics.MertensThird

/-!
# Erdős #50 at the points `φ(m)/m` (rung R1)

For every `f` with `IsDistributionOfPhiRatio f` (formal-conjectures' wording) and every `m ≥ 1`, `f` has no
derivative at all, within `Icc 0 1`, at `t = φ(m)/m`. So the open statement `Erdos50.erdos_50` holds at every point
of `E = {φ(n)/n}`, including `t = 1`.

This is known mathematics (Erdős 1946, Thm 3, for `t = 1`; Toulmonde, Acta Arith. 121 (2006), for all of `E`, with
the exact asymptotic); the point here is the machine-checked version.

Proof (the "spike" to the left of `t`). Put `P = ∏_{p ≤ Y} p` with `Y ≥ m`. The integers `n = m·k` with
`1 ≤ k ≤ (N − 1)/m`, `k` coprime to `P`, `k ≥ 2` and `φ(k) ≥ (1 − ε)k` satisfy `t(1 − ε)n ≤ φ(n) < tn`.
Coprimality to `P` has density `ρ = φ(P)/P = ∏_{p ≤ Y}(1 − 1/p)`, and Markov's inequality on
`1 − φ(k)/k ≤ ∑_{p ∣ k} 1/p` (every such `p > Y`) removes at most a proportion `2/(εY)`. Hence
`f(t) − f(t(1 − ε)) ≥ (ρ − 2/(εY))/m`. With `Y ≈ ε⁻²` and Mertens' third theorem, `ρ ≫ 1/log(1/ε)`, so the
left difference quotient is `≫ 1/(ε log(1/ε)) → ∞`, which no derivative allows.
-/

open Filter Finset Real Topology
open scoped Nat

noncomputable section

namespace Erdos50
namespace AtE

/-! ### Elementary inequalities -/

lemma one_sub_sum_le_prod {ι : Type*} [DecidableEq ι] (s : Finset ι) (a : ι → ℝ)
    (h0 : ∀ i ∈ s, 0 ≤ a i) (h1 : ∀ i ∈ s, a i ≤ 1) :
    1 - ∑ i ∈ s, a i ≤ ∏ i ∈ s, (1 - a i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [sum_insert hj, prod_insert hj]
    have ih' := ih (fun i hi => h0 i (mem_insert_of_mem hi)) (fun i hi => h1 i (mem_insert_of_mem hi))
    have hP0 : 0 ≤ ∏ i ∈ s, (1 - a i) :=
      prod_nonneg fun i hi => by linarith [h1 i (mem_insert_of_mem hi)]
    have hP1 : ∏ i ∈ s, (1 - a i) ≤ 1 :=
      Finset.prod_le_one₀ (fun i hi => by linarith [h1 i (mem_insert_of_mem hi)])
        (fun i hi => by linarith [h0 i (mem_insert_of_mem hi)])
    have ha0 := h0 j (mem_insert_self j s)
    have ha1 := h1 j (mem_insert_self j s)
    nlinarith

/-- `φ(k) = k ∏_{p ∣ k} (1 − 1/p)` over `ℝ`. -/
lemma totient_eq_mul_prod (k : ℕ) :
    (φ k : ℝ) = k * ∏ p ∈ k.primeFactors, (1 - 1 / (p : ℝ)) := by
  have h := congrArg (fun q : ℚ => (q : ℝ)) (Nat.totient_eq_mul_prod_factors k)
  simpa [one_div] using h

/-- `k − φ(k) ≤ k ∑_{p ∣ k} 1/p`. -/
lemma sub_totient_le (k : ℕ) :
    (k : ℝ) - φ k ≤ k * ∑ p ∈ k.primeFactors, 1 / (p : ℝ) := by
  rw [totient_eq_mul_prod]
  have h := one_sub_sum_le_prod k.primeFactors (fun p => 1 / (p : ℝ))
    (fun p _ => by positivity)
    (fun p hp => by
      have := (Nat.prime_of_mem_primeFactors hp).one_lt
      rw [div_le_one (by positivity)]
      exact_mod_cast this.le)
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  nlinarith

/-! ### Partial densities as finset counts -/

lemma partialDensity_eq (T : Set ℕ) [DecidablePred (· ∈ T)] (N : ℕ) :
    T.partialDensity Set.univ N = (((Finset.range N).filter (· ∈ T)).card : ℝ) / N := by
  have h1 : (T ∩ Set.univ) ∩ Set.Iio N = ↑((Finset.range N).filter (· ∈ T)) := by
    ext n; simp [and_comm]
  have h2 : (Set.univ ∩ Set.Iio N : Set ℕ) = ↑(Finset.range N) := by
    ext n; simp
  simp only [Set.partialDensity, h1, h2, Set.ncard_coe_finset, Finset.card_range]

/-! ### The primorial-type product `P_Y = ∏_{p ≤ Y} p` -/

/-- Primes up to `Y`, as the filter used in `LeanClassics.MertensThird`. -/
def primesTo (Y : ℕ) : Finset ℕ := (Finset.Icc 0 Y).filter Nat.Prime

/-- `P_Y = ∏_{p ≤ Y} p`. -/
def bigP (Y : ℕ) : ℕ := ∏ p ∈ primesTo Y, p

/-- `ρ_Y = ∏_{p ≤ Y} (1 − 1/p)`. -/
def rho (Y : ℕ) : ℝ := ∏ p ∈ primesTo Y, (1 - 1 / (p : ℝ))

lemma bigP_pos (Y : ℕ) : 0 < bigP Y :=
  Finset.prod_pos fun p hp => (Finset.mem_filter.mp hp).2.pos

lemma primeFactors_bigP (Y : ℕ) : (bigP Y).primeFactors = primesTo Y :=
  Nat.primeFactors_prod fun p hp => (Finset.mem_filter.mp hp).2

lemma totient_bigP (Y : ℕ) : (φ (bigP Y) : ℝ) = bigP Y * rho Y := by
  rw [totient_eq_mul_prod, primeFactors_bigP, rho]

lemma rho_nonneg (Y : ℕ) : 0 ≤ rho Y :=
  Finset.prod_nonneg fun p hp => by
    have := (Finset.mem_filter.mp hp).2.one_lt
    have : (1 : ℝ) / p ≤ 1 := by rw [div_le_one (by positivity)]; exact_mod_cast this.le
    linarith

lemma rho_le_one (Y : ℕ) : rho Y ≤ 1 :=
  Finset.prod_le_one₀ (fun p hp => by
      have := (Finset.mem_filter.mp hp).2.one_lt
      have : (1 : ℝ) / p ≤ 1 := by rw [div_le_one (by positivity)]; exact_mod_cast this.le
      linarith)
    (fun p _ => by have : (0 : ℝ) ≤ 1 / p := by positivity
                   linarith)

lemma prime_dvd_bigP {p Y : ℕ} (hp : p.Prime) (hpY : p ≤ Y) : p ∣ bigP Y :=
  Finset.dvd_prod_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.zero_le _, hpY⟩, hp⟩)

/-- A prime factor of `k` coprime to `P_Y` exceeds `Y`. -/
lemma lt_of_mem_primeFactors {Y k p : ℕ} (hk : (bigP Y).Coprime k) (hp : p ∈ k.primeFactors) :
    Y < p := by
  by_contra h
  push_neg at h
  have hpp := Nat.prime_of_mem_primeFactors hp
  have h1 : p ∣ Nat.gcd (bigP Y) k :=
    Nat.dvd_gcd (prime_dvd_bigP hpp h) (Nat.dvd_of_mem_primeFactors hp)
  rw [hk] at h1
  exact hpp.one_lt.ne' (Nat.dvd_one.mp h1)

/-! ### Counting integers coprime to `P` -/

lemma card_coprime_Ico (P q : ℕ) :
    ((Finset.Ico 1 (1 + q * P)).filter (P.Coprime ·)).card = q * φ P := by
  induction q with
  | zero => simp
  | succ q ih =>
    have hsplit : Finset.Ico 1 (1 + (q + 1) * P) =
        Finset.Ico 1 (1 + q * P) ∪ Finset.Ico (1 + q * P) (1 + q * P + P) := by
      rw [show 1 + (q + 1) * P = 1 + q * P + P by ring]
      exact (Finset.Ico_union_Ico_eq_Ico (by omega) (by omega)).symm
    rw [hsplit, Finset.filter_union, Finset.card_union_of_disjoint
      (Finset.disjoint_filter_filter (Finset.Ico_disjoint_Ico_consecutive _ _ _)), ih,
      Nat.filter_coprime_Ico_eq_totient]
    ring

/-- At least `⌊M/P⌋ φ(P)` integers in `(0, M]` are coprime to `P`. -/
lemma card_coprime_Ioc_ge (P M : ℕ) (hP : 0 < P) :
    (M / P) * φ P ≤ ((Finset.Ioc 0 M).filter (P.Coprime ·)).card := by
  rw [← card_coprime_Ico]
  apply Finset.card_le_card
  apply Finset.filter_subset_filter
  intro x hx
  rw [Finset.mem_Ico] at hx
  rw [Finset.mem_Ioc]
  have := Nat.div_mul_le_self M P
  omega

/-! ### Markov's inequality for the bad `k` -/

/-- `∑_{k ≤ M, (k,P_Y)=1} ∑_{p ∣ k} 1/p ≤ 2M/Y`. -/
lemma sum_sum_inv_le (Y M : ℕ) (hY : 1 ≤ Y) :
    ∑ k ∈ (Finset.Ioc 0 M).filter ((bigP Y).Coprime ·), ∑ p ∈ k.primeFactors, 1 / (p : ℝ) ≤
      2 * M / Y := by
  set A := (Finset.Ioc 0 M).filter ((bigP Y).Coprime ·)
  set T := (Finset.Ioc Y M).filter Nat.Prime
  -- each inner sum is dominated by a sum over `T` with a divisibility indicator
  have hstep : ∀ k ∈ A, ∑ p ∈ k.primeFactors, 1 / (p : ℝ) ≤
      ∑ p ∈ T, (if p ∣ k then 1 / (p : ℝ) else 0) := by
    intro k hk
    have hk' := Finset.mem_filter.mp hk
    have hkM : k ≤ M := (Finset.mem_Ioc.mp hk'.1).2
    have hsub : k.primeFactors ⊆ T := by
      intro p hp
      refine Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨lt_of_mem_primeFactors hk'.2 hp, ?_⟩,
        Nat.prime_of_mem_primeFactors hp⟩
      exact (Nat.le_of_mem_primeFactors hp).trans hkM
    calc ∑ p ∈ k.primeFactors, 1 / (p : ℝ)
        = ∑ p ∈ k.primeFactors, (if p ∣ k then 1 / (p : ℝ) else 0) :=
          Finset.sum_congr rfl fun p hp => by rw [if_pos (Nat.dvd_of_mem_primeFactors hp)]
      _ ≤ ∑ p ∈ T, (if p ∣ k then 1 / (p : ℝ) else 0) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun p _ _ => by positivity
  calc ∑ k ∈ A, ∑ p ∈ k.primeFactors, 1 / (p : ℝ)
      ≤ ∑ k ∈ A, ∑ p ∈ T, (if p ∣ k then 1 / (p : ℝ) else 0) := Finset.sum_le_sum hstep
    _ = ∑ p ∈ T, ∑ k ∈ A, (if p ∣ k then 1 / (p : ℝ) else 0) := Finset.sum_comm
    _ ≤ ∑ p ∈ T, (M : ℝ) * ((p : ℝ) ^ 2)⁻¹ := by
        apply Finset.sum_le_sum
        intro p hp
        have hp0 : (0 : ℝ) < p := by
          exact_mod_cast (Finset.mem_filter.mp hp).2.pos
        rw [← Finset.sum_filter]
        have hcard : ((A.filter (p ∣ ·)).card : ℝ) ≤ (M : ℝ) / p := by
          have h1 : (A.filter (p ∣ ·)).card ≤ ((Finset.Ioc 0 M).filter (p ∣ ·)).card :=
            Finset.card_le_card (Finset.filter_subset_filter _ (Finset.filter_subset _ _))
          rw [Nat.Ioc_filter_dvd_card_eq_div] at h1
          calc ((A.filter (p ∣ ·)).card : ℝ) ≤ ((M / p : ℕ) : ℝ) := by exact_mod_cast h1
            _ ≤ (M : ℝ) / p := Nat.cast_div_le
        rw [Finset.sum_const, nsmul_eq_mul]
        calc ((A.filter (p ∣ ·)).card : ℝ) * (1 / (p : ℝ))
            ≤ (M : ℝ) / p * (1 / (p : ℝ)) :=
              mul_le_mul_of_nonneg_right hcard (by positivity)
          _ = (M : ℝ) * ((p : ℝ) ^ 2)⁻¹ := by field_simp
    _ = (M : ℝ) * ∑ p ∈ T, ((p : ℝ) ^ 2)⁻¹ := by rw [Finset.mul_sum]
    _ ≤ (M : ℝ) * ∑ i ∈ Finset.Ioo Y (M + 1), ((i : ℝ) ^ 2)⁻¹ := by
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg M)
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro p hp
          have := Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1
          exact Finset.mem_Ioo.mpr ⟨this.1, by omega⟩
        · intro i _ _; positivity
    _ ≤ (M : ℝ) * (2 / (Y + 1)) :=
        mul_le_mul_of_nonneg_left (sum_Ioo_inv_sq_le Y (M + 1)) (Nat.cast_nonneg M)
    _ ≤ 2 * M / Y := by
        have hY0 : (0 : ℝ) < Y := by exact_mod_cast hY
        rw [mul_div_assoc', div_le_div_iff₀ (by positivity) hY0]
        nlinarith [Nat.cast_nonneg (α := ℝ) M]

/-- The bad `k` (coprime to `P_Y` but `φ(k) < (1 − ε)k`) number at most `2M/(εY)`. -/
lemma card_bad_le (Y M : ℕ) (hY : 1 ≤ Y) {ε : ℝ} (hε : 0 < ε) :
    ε * (((Finset.Ioc 0 M).filter ((bigP Y).Coprime ·)).filter
      (fun k => (φ k : ℝ) < (1 - ε) * k)).card ≤ 2 * M / Y := by
  set A := (Finset.Ioc 0 M).filter ((bigP Y).Coprime ·)
  set B := A.filter (fun k => (φ k : ℝ) < (1 - ε) * k)
  have hB : ∀ k ∈ B, ε ≤ ∑ p ∈ k.primeFactors, 1 / (p : ℝ) := by
    intro k hk
    have hk' := Finset.mem_filter.mp hk
    have hk0 : (0 : ℝ) < k := by
      exact_mod_cast (Finset.mem_Ioc.mp (Finset.mem_filter.mp hk'.1).1).1
    have h1 := sub_totient_le k
    have h2 := hk'.2
    by_contra hlt
    push_neg at hlt
    have : (k : ℝ) * ∑ p ∈ k.primeFactors, 1 / (p : ℝ) < k * ε := mul_lt_mul_of_pos_left hlt hk0
    nlinarith
  calc ε * (B.card : ℝ) = ∑ k ∈ B, ε := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
    _ ≤ ∑ k ∈ B, ∑ p ∈ k.primeFactors, 1 / (p : ℝ) := Finset.sum_le_sum hB
    _ ≤ ∑ k ∈ A, ∑ p ∈ k.primeFactors, 1 / (p : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          fun k _ _ => Finset.sum_nonneg fun p _ => by positivity
    _ ≤ 2 * M / Y := sum_sum_inv_le Y M hY

/-! ### The spike to the left of `t = φ(m)/m` -/

/-- The good `k`. -/
def goodK (m N Y : ℕ) (ε : ℝ) : Finset ℕ :=
  (((Finset.Ioc 0 ((N - 1) / m)).filter ((bigP Y).Coprime ·)).filter
    (fun k => ¬ (φ k : ℝ) < (1 - ε) * k)).filter (fun k => k ≠ 1)

lemma card_goodK_ge (m N Y : ℕ) (hm : 0 < m) (hY : 1 ≤ Y) {ε : ℝ} (hε : 0 < ε)
    (ha : 2 / (ε * Y) ≤ rho Y) (hN : 1 ≤ N) :
    (N : ℝ) / m * (rho Y - 2 / (ε * Y)) - (bigP Y + 3) ≤ (goodK m N Y ε).card := by
  set M := (N - 1) / m
  set P := bigP Y
  set A := (Finset.Ioc 0 M).filter (P.Coprime ·)
  set B := A.filter (fun k => (φ k : ℝ) < (1 - ε) * k)
  set G := A.filter (fun k => ¬ (φ k : ℝ) < (1 - ε) * k)
  have hP : 0 < P := bigP_pos Y
  have hPr : (0 : ℝ) < P := by exact_mod_cast hP
  have hY0 : (0 : ℝ) < Y := by exact_mod_cast hY
  -- |A| = |G| + |B|
  have hAGB : (A.card : ℝ) = G.card + B.card := by
    have := Finset.card_filter_add_card_filter_not (s := A)
      (fun k => (φ k : ℝ) < (1 - ε) * k)
    have h' : B.card + G.card = A.card := this
    rw [← h']; push_cast; ring
  -- |goodK| ≥ |G| − 1
  have hgood : (G.card : ℝ) - 1 ≤ (goodK m N Y ε).card := by
    have h := Finset.card_filter_add_card_filter_not (s := G) (fun k => k ≠ 1)
    have h1 : (G.filter (fun k => ¬ k ≠ 1)).card ≤ 1 := by
      apply Finset.card_le_one.mpr
      intro a ha b hb
      simp only [Finset.mem_filter, not_not] at ha hb
      rw [ha.2, hb.2]
    have h2 : (goodK m N Y ε) = G.filter (fun k => k ≠ 1) := rfl
    rw [h2]
    have : (G.card : ℝ) = (G.filter (fun k => k ≠ 1)).card + (G.filter (fun k => ¬ k ≠ 1)).card := by
      exact_mod_cast h.symm
    have h1' : ((G.filter (fun k => ¬ k ≠ 1)).card : ℝ) ≤ 1 := by exact_mod_cast h1
    linarith
  -- |A| ≥ ⌊M/P⌋ φ(P) ≥ M ρ − P
  have hA : (M : ℝ) * rho Y - P ≤ A.card := by
    have h := card_coprime_Ioc_ge P M hP
    have h' : (((M / P : ℕ) : ℝ) * (φ P : ℝ)) ≤ A.card := by exact_mod_cast h
    rw [show (φ P : ℝ) = P * rho Y from totient_bigP Y] at h'
    have hq : (M : ℝ) / P - 1 ≤ ((M / P : ℕ) : ℝ) := by
      have := Nat.lt_div_mul_add (a := M) hP
      rw [div_sub_one hPr.ne', div_le_iff₀ hPr]
      have : (M : ℝ) < ((M / P : ℕ) : ℝ) * P + P := by exact_mod_cast this
      linarith
    have hr0 := rho_nonneg Y
    have hr1 := rho_le_one Y
    have : ((M : ℝ) / P - 1) * (P * rho Y) ≤ ((M / P : ℕ) : ℝ) * (P * rho Y) :=
      mul_le_mul_of_nonneg_right hq (by positivity)
    have heq : ((M : ℝ) / P - 1) * (P * rho Y) = M * rho Y - P * rho Y := by
      field_simp
    nlinarith
  -- |B| ≤ 2M/(εY)
  have hB : (B.card : ℝ) ≤ 2 * M / Y / ε := by
    rw [le_div_iff₀ hε, mul_comm]
    exact card_bad_le Y M hY hε
  -- bounds on M
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hM1 : (N : ℝ) / m - 2 ≤ M := by
    have h := Nat.lt_div_mul_add (a := N - 1) hm
    have h' : ((N - 1 : ℕ) : ℝ) < (M : ℝ) * m + m := by exact_mod_cast h
    rw [Nat.cast_sub hN] at h'
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
    rw [div_sub' hm'.ne', div_le_iff₀ hm']
    push_cast at h'
    nlinarith
  have hM2 : (M : ℝ) ≤ N / m := by
    rw [le_div_iff₀ hm']
    have : M * m ≤ N := (Nat.div_mul_le_self _ _).trans (Nat.sub_le _ _)
    exact_mod_cast this
  -- assemble
  set a := rho Y - 2 / (ε * Y)
  have ha0 : 0 ≤ a := by simp only [a]; linarith
  have hBa : (B.card : ℝ) ≤ M * (2 / (ε * Y)) := by
    calc (B.card : ℝ) ≤ 2 * M / Y / ε := hB
      _ = M * (2 / (ε * Y)) := by field_simp
  have hr1 := rho_le_one Y
  have key : (M : ℝ) * a - P - 1 ≤ (goodK m N Y ε).card := by
    simp only [a]; nlinarith
  have h2p : (0 : ℝ) ≤ 2 / (ε * Y) := by positivity
  have ha1 : a ≤ 1 := by simp only [a]; linarith
  have : (N : ℝ) / m * a - 2 ≤ M * a := by
    have h := mul_le_mul_of_nonneg_right hM1 ha0
    have h' : (N / m - 2 : ℝ) * a = N / m * a - 2 * a := by ring
    rw [h'] at h
    linarith
  linarith

/-- **The spike**: `f(t) − f(t(1 − ε)) ≥ (ρ_Y − 2/(εY))/m` at `t = φ(m)/m`, for `Y ≥ m`. -/
theorem spike (f : ℝ → ℝ) (hf : IsDistributionOfPhiRatio f) {m : ℕ} (hm : 0 < m)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) {Y : ℕ} (hmY : m ≤ Y) (hY : 1 ≤ Y)
    (ha : 2 / (ε * Y) ≤ rho Y) :
    (rho Y - 2 / (ε * Y)) / m ≤ f ((φ m : ℝ) / m) - f ((φ m : ℝ) / m * (1 - ε)) := by
  classical
  set t : ℝ := (φ m : ℝ) / m
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hφm : (0 : ℝ) < φ m := by exact_mod_cast Nat.totient_pos.mpr hm
  have ht0 : 0 ≤ t := by positivity
  have ht1 : t ≤ 1 := by
    rw [div_le_one hm']; exact_mod_cast Nat.totient_le m
  have hc1 : t * (1 - ε) ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨mul_nonneg ht0 (by linarith), by nlinarith⟩
  have hc2 : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht0, ht1⟩
  have h1 := hf _ hc1
  have h2 := hf _ hc2
  set S1 : Set ℕ := {n : ℕ | (φ n : ℝ) < t * (1 - ε) * n}
  set S2 : Set ℕ := {n : ℕ | (φ n : ℝ) < t * n}
  have hdiff : Tendsto (fun N : ℕ => S2.partialDensity Set.univ N - S1.partialDensity Set.univ N)
      atTop (𝓝 (f t - f (t * (1 - ε)))) := h2.sub h1
  set a := rho Y - 2 / (ε * Y)
  -- the lower bound at each `N ≥ 1`
  have hlow : ∀ N : ℕ, 1 ≤ N → a / m - (bigP Y + 3) / N ≤
      S2.partialDensity Set.univ N - S1.partialDensity Set.univ N := by
    intro N hN
    have hNr : (0 : ℝ) < N := by exact_mod_cast hN
    rw [partialDensity_eq, partialDensity_eq, ← sub_div]
    -- counting: filter S2 ⊇ filter S1 ∪ image of goodK, disjointly
    set F1 := (Finset.range N).filter (· ∈ S1)
    set F2 := (Finset.range N).filter (· ∈ S2)
    set C := (goodK m N Y ε).image (m * ·)
    have hCcard : C.card = (goodK m N Y ε).card :=
      Finset.card_image_of_injective _ fun x y h => Nat.eq_of_mul_eq_mul_left hm h
    have hmem : ∀ k ∈ goodK m N Y ε, m * k < N ∧ m * k ∈ S2 ∧ m * k ∉ S1 := by
      intro k hk
      simp only [goodK, Finset.mem_filter, Finset.mem_Ioc] at hk
      obtain ⟨⟨⟨⟨hk0, hkM⟩, hcop⟩, hgood⟩, hk1⟩ := hk
      have hk2 : 1 < k := by omega
      have hcopmk : m.Coprime k := by
        apply Nat.coprime_of_dvd
        intro p hp hpm hpk
        have hpY : p ≤ Y := (Nat.le_of_dvd hm hpm).trans hmY
        have h1 : p ∣ Nat.gcd (bigP Y) k := Nat.dvd_gcd (prime_dvd_bigP hp hpY) hpk
        rw [hcop] at h1
        exact hp.one_lt.ne' (Nat.dvd_one.mp h1)
      have hφ : (φ (m * k) : ℝ) = φ m * φ k := by
        rw [Nat.totient_mul hcopmk]; push_cast; ring
      have hφk : (φ k : ℝ) < k := by exact_mod_cast Nat.totient_lt k hk2
      have htm : t * ((m * k : ℕ) : ℝ) = φ m * k := by
        simp only [t]; push_cast; field_simp
      refine ⟨?_, ?_, ?_⟩
      · have : m * k ≤ m * ((N - 1) / m) := Nat.mul_le_mul_left m hkM
        have := Nat.mul_div_le (N - 1) m
        omega
      · show (φ (m * k) : ℝ) < t * ((m * k : ℕ) : ℝ)
        rw [hφ, htm]
        exact mul_lt_mul_of_pos_left hφk hφm
      · show ¬ (φ (m * k) : ℝ) < t * (1 - ε) * ((m * k : ℕ) : ℝ)
        rw [hφ, mul_assoc, mul_comm (1 - ε), ← mul_assoc, htm]
        push_neg at hgood ⊢
        nlinarith
    have hdisj : Disjoint F1 C := by
      rw [Finset.disjoint_left]
      intro n hn1 hnC
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hnC
      exact (hmem k hk).2.2 (Finset.mem_filter.mp hn1).2
    have hsub : F1 ∪ C ⊆ F2 := by
      intro n hn
      rcases Finset.mem_union.mp hn with h | h
      · have h' := Finset.mem_filter.mp h
        refine Finset.mem_filter.mpr ⟨h'.1, ?_⟩
        have hS : (φ n : ℝ) < t * (1 - ε) * n := h'.2
        show (φ n : ℝ) < t * n
        have : t * (1 - ε) * n ≤ t * n := by
          have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
          nlinarith
        linarith
      · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp h
        exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hmem k hk).1, (hmem k hk).2.1⟩
    have hcount : (F1.card : ℝ) + (goodK m N Y ε).card ≤ F2.card := by
      have := Finset.card_le_card hsub
      rw [Finset.card_union_of_disjoint hdisj, hCcard] at this
      exact_mod_cast this
    have hK := card_goodK_ge m N Y hm hY hε0 ha hN
    rw [le_div_iff₀ hNr]
    have : (a / m - (bigP Y + 3) / N) * N = N / m * a - (bigP Y + 3) := by
      field_simp
    rw [this]
    linarith
  -- pass to the limit
  have hlim : Tendsto (fun N : ℕ => a / m - (bigP Y + 3) / (N : ℝ)) atTop (𝓝 (a / m)) := by
    have := (tendsto_const_div_atTop_nhds_zero_nat ((bigP Y : ℝ) + 3)).const_sub (a / m)
    simpa using this
  exact le_of_tendsto_of_tendsto hlim hdiff (Filter.eventually_atTop.mpr ⟨1, hlow⟩)

end AtE
end Erdos50

end
