import LeanClassics.WeakMertens
import LeanClassics.PsiSchmidt

/-!
# The weak Mertens hypothesis implies that the zeros of ζ are simple (Titchmarsh §14.29)

`analyticOrderAt_eq_one_of_weak_mertens`: if `∑_{n ≤ N} (M(n)/n)² = O(log N)`, every zero `ρ` of
ζ with `Re ρ > 0` is simple. (`WeakMertens` gives RH from the same hypothesis.)
`analyticOrderAt_eq_one_of_mertens_conjecture`: the same from `|M(N)| ≤ C √N`. The other part of
Titchmarsh §14.29, `∑ 1/|ρζ'(ρ)|² < ∞`, is not proved here.

Proof. Write `A(N) = ∑_{n ≤ N} (M(n)/n)² ≤ C(1 + log N)` for all `N`. The bounds are proved for
any sequence `G` in place of `M`.
* `sum_sq_le`: Abel summation against `n^{−δ}`, with `log n ≤ n^{δ/2}/(δ/2)` and
  `∑_{n ≥ 1} n^{−1−a} ≤ B/a` for `0 < a ≤ 1` (`pseries_le`, from `(s − 1)ζ(s)` bounded on
  `[1, 2]`), gives `∑ (M(n)/n)² n^{−δ} ≤ C'/δ` for `0 < δ ≤ 1`.
* `norm_F_le`: with `δ = σ − 1/2` and `2ab ≤ a² + b²`, `∑ |M(n)| n^{−σ−1} ≤ K/δ`, so the
  function `F(s) = ∑ M(n)(n^{−s} − (n+1)^{−s})` of `MoebiusLSeries` satisfies
  `|F(s)| ≤ |s| K/(σ − 1/2)` for `1/2 < σ ≤ 3/2`; and `ζ(s)F(s) = 1` on `Re s > 1/2`, `s ≠ 1`.
* At a zero `ρ = 1/2 + iγ` of order `m`, `ζ(s) = (s − ρ)^m v(s)`, so on `s = σ + iγ`,
  `1 = |ζ(s)F(s)| ≤ 2|v(ρ)||s| K (σ − 1/2)^{m−1}`, which forces `m ≤ 1` as `σ → 1/2`.
-/

open Complex Filter Topology Asymptotics
open scoped ArithmeticFunction.Moebius

noncomputable section

namespace LeanClassics.WeakMertensSimple

open LeanClassics.MoebiusSeries (M)
open LeanClassics.MoebiusLSeries (T F)
open LeanClassics.WeakMertens (A A_eq_icc F_differentiableOn F_eq_inv)

/-- `∑_{n ≥ 1} n^{−1−a} ≤ B/a` for `0 < a ≤ 1`. -/
lemma pseries_le : ∃ B : ℝ, 0 ≤ B ∧ ∀ a : ℝ, 0 < a → a ≤ 1 →
    ∑' n : ℕ, (n : ℝ) ^ (-1 - a) ≤ B / a := by
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := (1 : ℝ)) (b := 2)).exists_bound_of_continuousOn
    ((differentiable_riemannZeta₁.continuous.comp continuous_ofReal).continuousOn)
  refine ⟨max B 0, le_max_right _ _, fun a ha ha1 => ?_⟩
  have hs : 1 < (((1 + a : ℝ) : ℂ)).re := by simp; linarith
  have hz := zeta_eq_tsum_one_div_nat_cpow hs
  have hterm : ∀ n : ℕ, 1 / (n : ℂ) ^ ((1 + a : ℝ) : ℂ) = (((n : ℝ) ^ (-1 - a) : ℝ) : ℂ) := by
    intro n
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_cpow (Nat.cast_nonneg n),
      show (-1 - a) = -(1 + a) by ring, Real.rpow_neg (Nat.cast_nonneg n)]
    push_cast
    rw [one_div]
  simp only [hterm] at hz
  rw [← Complex.ofReal_tsum] at hz
  have hne : ((1 + a : ℝ) : ℂ) ≠ 1 := by
    intro h; have := congrArg Complex.re h; simp at this; linarith
  have h1 := ZetaContinuation.riemannZeta₁_eq hne
  have hb : ‖riemannZeta₁ ((1 + a : ℝ) : ℂ)‖ ≤ B := by
    simpa using hB (1 + a) ⟨by linarith, by linarith⟩
  have e : ((1 + a : ℝ) : ℂ) - 1 = (a : ℂ) := by push_cast; ring
  rw [e, hz] at h1
  have hn := congrArg norm h1
  rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_pos ha] at hn
  have h2 : a * |∑' n : ℕ, (n : ℝ) ^ (-1 - a)| ≤ max B 0 := by
    rw [← hn]; exact hb.trans (le_max_left _ _)
  rw [le_div_iff₀ ha]
  have := le_abs_self (∑' n : ℕ, (n : ℝ) ^ (-1 - a))
  nlinarith

/-! ### Generic bounds for a sequence `G` with `∑_{n ≤ N} (G(n)/n)² = O(log N)` -/

/-- `S_G(N) = ∑_{n ≤ N} (G(n)/n)²`. -/
def SG (G : ℕ → ℝ) (N : ℕ) : ℝ := ∑ n ∈ Finset.range (N + 1), (G n / n) ^ 2

lemma SG_nonneg (G : ℕ → ℝ) (N : ℕ) : 0 ≤ SG G N := Finset.sum_nonneg fun _ _ => sq_nonneg _

section Generic

variable (G : ℕ → ℝ) (hG : (fun N : ℕ => SG G N) =O[atTop] fun N : ℕ => Real.log N)
include hG

/-- `S_G(N) ≤ C(1 + log N)` for every `N`. -/
lemma A_le : ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, SG G N ≤ C * (1 + Real.log N) := by
  obtain ⟨C, hC⟩ := hG.bound
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp hC
  have hmono : ∀ {m n : ℕ}, m ≤ n → SG G m ≤ SG G n := fun hmn =>
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.mpr (by omega))
      fun _ _ _ => sq_nonneg _
  refine ⟨SG G N₁ + max C 0, add_nonneg (SG_nonneg G _) (le_max_right _ _), fun N => ?_⟩
  have hlog : 0 ≤ Real.log N := Real.log_natCast_nonneg N
  have hb : SG G N ≤ SG G N₁ + max C 0 * Real.log N := by
    rcases le_total N N₁ with hN | hN
    · have := hmono hN
      nlinarith [mul_nonneg (le_max_right C 0) hlog]
    · have h1 := hN₁ N hN
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (SG_nonneg G N),
        abs_of_nonneg hlog] at h1
      have := mul_le_mul_of_nonneg_right (le_max_left C 0) hlog
      linarith [SG_nonneg G N₁]
  nlinarith [mul_nonneg (SG_nonneg G N₁) hlog, le_max_right C 0]

/-- `∑ (G(n)/n)² n^{−δ} ≤ C/δ` for `0 < δ ≤ 1`. -/
lemma sum_sq_le : ∃ C : ℝ, 0 ≤ C ∧ ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
    Summable (fun n : ℕ => (G n / n) ^ 2 * (n : ℝ) ^ (-δ)) ∧
      ∑' n : ℕ, (G n / n) ^ 2 * (n : ℝ) ^ (-δ) ≤ C / δ := by
  obtain ⟨C, hC0, hC⟩ := A_le G hG
  obtain ⟨B, hB0, hB⟩ := pseries_le
  refine ⟨2 * C + 5 * (C * B), by positivity, fun δ hδ hδ1 => ?_⟩
  set b : ℕ → ℝ := fun n => (n : ℝ) ^ (-δ) with hb
  have hs1 : Summable fun n : ℕ => (n : ℝ) ^ (-1 - δ) := Real.summable_nat_rpow.2 (by linarith)
  have hs2 : Summable fun n : ℕ => (n : ℝ) ^ (-1 - δ / 2) :=
    Real.summable_nat_rpow.2 (by linarith)
  set u : ℕ → ℝ := fun n => C * δ * (n : ℝ) ^ (-1 - δ) + 2 * C * (n : ℝ) ^ (-1 - δ / 2) with hu
  have hus : Summable u := (hs1.mul_left _).add (hs2.mul_left _)
  have hu0 : ∀ n, 0 ≤ u n := fun n => by simp only [hu]; positivity
  have hutsum : ∑' n, u n ≤ C * B + 4 * (C * B) / δ := by
    calc ∑' n, u n = C * δ * ∑' n : ℕ, (n : ℝ) ^ (-1 - δ) +
          2 * C * ∑' n : ℕ, (n : ℝ) ^ (-1 - δ / 2) := by
          simp only [hu]
          rw [(hs1.mul_left _).tsum_add (hs2.mul_left _), tsum_mul_left, tsum_mul_left]
      _ ≤ C * δ * (B / δ) + 2 * C * (B / (δ / 2)) := by
          gcongr
          · exact hB δ hδ hδ1
          · exact hB (δ / 2) (by linarith) (by linarith)
      _ = C * B + 4 * (C * B) / δ := by field_simp; ring
  have hpart : ∀ N : ℕ, ∑ n ∈ Finset.range (N + 1), (G n / n) ^ 2 * b n ≤
      2 * C / δ + (C * B + 4 * (C * B) / δ) := by
    intro N
    rw [LeanClassics.MoebiusDivN.abel (fun n => (G n / n) ^ 2) b N]
    have hA : ∀ n, ∑ k ∈ Finset.range (n + 1), (G k / k) ^ 2 = SG G n := fun n => rfl
    simp only [hA]
    have hCδ : C ≤ C / δ := by rw [le_div_iff₀ hδ]; nlinarith
    have hbd : SG G N * b N ≤ 2 * C / δ := by
      rcases Nat.eq_zero_or_pos N with rfl | hN
      · simp [SG]; positivity
      have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
      have hN0 : (0 : ℝ) < N := by linarith
      have hlog := Real.log_le_rpow_div hN0.le hδ
      have hbN : (N : ℝ) ^ δ * b N = 1 := by
        simp only [hb]; rw [← Real.rpow_add hN0]; simp
      have hb0 : 0 ≤ b N := Real.rpow_nonneg hN0.le _
      have hb1 : b N ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hN1 (by linarith)
      have hlb : Real.log N * b N ≤ 1 / δ := by
        calc Real.log N * b N ≤ (N : ℝ) ^ δ / δ * b N := mul_le_mul_of_nonneg_right hlog hb0
          _ = 1 / δ := by rw [div_mul_eq_mul_div, hbN]
      calc SG G N * b N ≤ C * (1 + Real.log N) * b N := mul_le_mul_of_nonneg_right (hC N) hb0
        _ = C * b N + C * (Real.log N * b N) := by ring
        _ ≤ C * 1 + C * (1 / δ) := by gcongr
        _ ≤ 2 * C / δ := by
          have e : 2 * C / δ = C / δ + C / δ := by ring
          rw [e, mul_one, mul_one_div]; linarith
    have hterm : ∀ n ∈ Finset.range N, -(SG G n * (b (n + 1) - b n)) ≤ u n := by
      intro n _
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp [SG]; exact hu0 0
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
      have hn0 : (0 : ℝ) < n := by linarith
      have hd := MoebiusSeries.rpow_neg_sub_le hn0 hδ.le
      have hd0 : 0 ≤ (n : ℝ) ^ (-δ) - ((n : ℝ) + 1) ^ (-δ) := by
        have := Real.rpow_le_rpow_of_nonpos hn0 (by linarith : (n : ℝ) ≤ n + 1)
          (by linarith : -δ ≤ 0)
        linarith
      have hlog := Real.log_le_rpow_div hn0.le (by linarith : 0 < δ / 2)
      have hlog0 : 0 ≤ Real.log n := Real.log_nonneg hn1
      have e : -(SG G n * (b (n + 1) - b n)) =
          SG G n * ((n : ℝ) ^ (-δ) - ((n : ℝ) + 1) ^ (-δ)) := by
        simp only [hb]; push_cast; ring
      have e2 : (n : ℝ) ^ (δ / 2) * (n : ℝ) ^ (-δ - 1) = (n : ℝ) ^ (-1 - δ / 2) := by
        rw [← Real.rpow_add hn0]; ring_nf
      rw [e]
      calc SG G n * ((n : ℝ) ^ (-δ) - ((n : ℝ) + 1) ^ (-δ))
          ≤ C * (1 + Real.log n) * (δ * (n : ℝ) ^ (-δ - 1)) :=
            mul_le_mul (hC n) hd hd0 (by positivity)
        _ ≤ C * (1 + (n : ℝ) ^ (δ / 2) / (δ / 2)) * (δ * (n : ℝ) ^ (-δ - 1)) := by gcongr
        _ = C * δ * (n : ℝ) ^ (-δ - 1) + 2 * C * ((n : ℝ) ^ (δ / 2) * (n : ℝ) ^ (-δ - 1)) := by
            field_simp
        _ = u n := by rw [e2, show -δ - 1 = -1 - δ by ring]
    have hsum : -∑ n ∈ Finset.range N, SG G n * (b (n + 1) - b n) ≤ ∑' n, u n := by
      rw [← Finset.sum_neg_distrib]
      exact (Finset.sum_le_sum hterm).trans (hus.sum_le_tsum _ fun n _ => hu0 n)
    linarith
  have hnn : ∀ n : ℕ, 0 ≤ (G n / n) ^ 2 * b n :=
    fun n => mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  have hpart' : ∀ N, ∑ n ∈ Finset.range N, (G n / n) ^ 2 * b n ≤
      2 * C / δ + (C * B + 4 * (C * B) / δ) := fun N => by
    refine le_trans ?_ (hpart N)
    rw [Finset.sum_range_succ]
    linarith [hnn N]
  have htsum : ∑' n : ℕ, (G n / n) ^ 2 * b n ≤ 2 * C / δ + (C * B + 4 * (C * B) / δ) :=
    Real.tsum_le_of_sum_range_le hnn hpart'
  refine ⟨summable_of_sum_range_le hnn hpart', ?_⟩
  have : C * B ≤ C * B / δ := by rw [le_div_iff₀ hδ]; nlinarith [mul_nonneg hC0 hB0]
  have e : (2 * C + 5 * (C * B)) / δ = 2 * C / δ + C * B / δ + 4 * (C * B) / δ := by ring
  rw [e]; linarith

omit hG in
/-- `|G(n)| n^{−σ−1} ≤ ((G(n)/n)² n^{−(σ − 1/2)} + n^{−σ−1/2})/2` for `σ > 1/2`. -/
lemma abs_mul_le {σ : ℝ} (hσ : 1 / 2 < σ) (n : ℕ) :
    |G n| * (n : ℝ) ^ (-σ - 1) ≤
      ((G n / n) ^ 2 * (n : ℝ) ^ (-(σ - 1 / 2)) + (n : ℝ) ^ (-σ - 1 / 2)) / 2 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [Nat.cast_zero, Real.zero_rpow (by linarith), Real.zero_rpow (by linarith),
      Real.zero_rpow (by linarith)]
    simp
  set δ := σ - 1 / 2 with hδ
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  set p := -1 - δ / 2 with hp
  set q := -σ + δ / 2 with hq
  have e1 : |G n| * (n : ℝ) ^ (-σ - 1) = (|G n| * (n : ℝ) ^ p) * (n : ℝ) ^ q := by
    rw [mul_assoc, ← Real.rpow_add hn0, hp, hq]; ring_nf
  have e2 : (|G n| * (n : ℝ) ^ p) ^ 2 = (G n / n) ^ 2 * (n : ℝ) ^ (-δ) := by
    have hpp : ((n : ℝ) ^ p) ^ 2 = (n : ℝ) ^ (p + p) := by rw [sq, ← Real.rpow_add hn0]
    rw [mul_pow, sq_abs, hpp, show p + p = -2 + -δ by rw [hp]; ring, Real.rpow_add hn0,
      show (-2 : ℝ) = ((-2 : ℤ) : ℝ) by norm_num, Real.rpow_intCast, div_pow, zpow_neg,
      zpow_ofNat]
    field_simp
  have e3 : ((n : ℝ) ^ q) ^ 2 = (n : ℝ) ^ (-σ - 1 / 2) := by
    rw [sq, ← Real.rpow_add hn0, hq, hδ]; ring_nf
  rw [e1]
  have := two_mul_le_add_sq (|G n| * (n : ℝ) ^ p) ((n : ℝ) ^ q)
  rw [e2, e3] at this
  linarith

/-- `∑ |G(n)| n^{−σ−1} ≤ K/(σ − 1/2)` for `1/2 < σ ≤ 3/2`. -/
lemma sum_abs_le : ∃ K : ℝ, 0 ≤ K ∧ ∀ σ : ℝ, 1 / 2 < σ → σ ≤ 3 / 2 →
    Summable (fun n : ℕ => |G n| * (n : ℝ) ^ (-σ - 1)) ∧
      ∑' n : ℕ, |G n| * (n : ℝ) ^ (-σ - 1) ≤ K / (σ - 1 / 2) := by
  obtain ⟨C, hC0, hC⟩ := sum_sq_le G hG
  obtain ⟨B, hB0, hB⟩ := pseries_le
  refine ⟨(C + B) / 2, by positivity, fun σ hσ hσ3 => ?_⟩
  set δ := σ - 1 / 2 with hδ
  have hδ0 : 0 < δ := by rw [hδ]; linarith
  have hδ1 : δ ≤ 1 := by rw [hδ]; linarith
  obtain ⟨hS1, hC'⟩ := hC δ hδ0 hδ1
  have hS2 : Summable fun n : ℕ => (n : ℝ) ^ (-σ - 1 / 2) :=
    Real.summable_nat_rpow.2 (by linarith)
  have hS : Summable fun n : ℕ => |G n| * (n : ℝ) ^ (-σ - 1) :=
    Summable.of_nonneg_of_le (fun n => by positivity) (fun n => abs_mul_le G hσ n)
      ((hS1.add hS2).div_const 2)
  refine ⟨hS, ?_⟩
  calc ∑' n : ℕ, |G n| * (n : ℝ) ^ (-σ - 1)
      ≤ ∑' n : ℕ, ((G n / n) ^ 2 * (n : ℝ) ^ (-δ) + (n : ℝ) ^ (-σ - 1 / 2)) / 2 :=
        Summable.tsum_le_tsum (fun n => abs_mul_le G hσ n) hS ((hS1.add hS2).div_const 2)
    _ = (∑' n : ℕ, (G n / n) ^ 2 * (n : ℝ) ^ (-δ) + ∑' n : ℕ, (n : ℝ) ^ (-1 - δ)) / 2 := by
        rw [tsum_div_const, hS1.tsum_add hS2]
        congr 2
        exact tsum_congr fun n => by rw [hδ]; ring_nf
    _ ≤ (C / δ + B / δ) / 2 := by
        gcongr
        exact hB δ hδ0 hδ1
    _ = (C + B) / 2 / δ := by field_simp

end Generic

/-! ### `F` and the order of a zero -/

variable (h : (fun N : ℕ => A N) =O[atTop] fun N : ℕ => Real.log N)
include h

/-- `|F(s)| ≤ |s| K/(σ − 1/2)` for `1/2 < σ ≤ 3/2`. -/
lemma norm_F_le : ∃ K : ℝ, 0 ≤ K ∧ ∀ s : ℂ, 1 / 2 < s.re → s.re ≤ 3 / 2 →
    ‖F s‖ ≤ ‖s‖ * K / (s.re - 1 / 2) := by
  obtain ⟨K, hK0, hK⟩ := sum_abs_le M h
  refine ⟨K, hK0, fun s hs hs3 => ?_⟩
  obtain ⟨hS, hsum⟩ := hK s.re hs hs3
  have hs0 : s ≠ 0 := by rintro rfl; simp at hs; linarith
  have hT : ∀ n, ‖T n s‖ ≤ ‖s‖ * (|M n| * (n : ℝ) ^ (-s.re - 1)) := fun n => by
    have := MoebiusLSeries.norm_T_le n hs0 (by linarith)
    linarith [show |M n| * (‖s‖ * (n : ℝ) ^ (-s.re - 1)) =
      ‖s‖ * (|M n| * (n : ℝ) ^ (-s.re - 1)) by ring]
  have hTs : Summable fun n => ‖T n s‖ :=
    Summable.of_nonneg_of_le (fun n => norm_nonneg _) hT (hS.mul_left _)
  calc ‖F s‖ ≤ ∑' n, ‖T n s‖ := norm_tsum_le_tsum_norm hTs
    _ ≤ ∑' n : ℕ, ‖s‖ * (|M n| * (n : ℝ) ^ (-s.re - 1)) :=
        Summable.tsum_le_tsum hT hTs (hS.mul_left _)
    _ = ‖s‖ * ∑' n : ℕ, |M n| * (n : ℝ) ^ (-s.re - 1) := tsum_mul_left
    _ ≤ ‖s‖ * (K / (s.re - 1 / 2)) := by gcongr
    _ = ‖s‖ * K / (s.re - 1 / 2) := by ring

/-- `ζ(s) F(s) = 1` on `Re s > 1/2`, `s ≠ 1`. -/
lemma zeta_mul_F {s : ℂ} (hs : 1 / 2 < s.re) (hs1 : s ≠ 1) : riemannZeta s * F s = 1 := by
  set U : Set ℂ := {s | 1 / 2 < s.re} with hU
  have hUo : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hUc : IsPreconnected U := (convex_halfSpace_re_gt _).isPreconnected
  set Φ : ℂ → ℂ := fun s => riemannZeta₁ s * F s - (s - 1) with hΦ
  have hΦd : DifferentiableOn ℂ Φ U := fun s hs =>
    (((differentiable_riemannZeta₁ s).differentiableWithinAt.mul (F_differentiableOn h s hs)).sub
      (differentiableAt_id.sub_const 1).differentiableWithinAt)
  have hV : {s : ℂ | 1 < s.re} ∈ 𝓝 (2 : ℂ) :=
    (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by norm_num)
  have hΦ0 : Φ =ᶠ[𝓝 (2 : ℂ)] 0 := by
    filter_upwards [hV] with s hs
    have hs1 : 1 < s.re := hs
    have hs1' : s ≠ 1 := by rintro rfl; simp at hs1
    have hζ := riemannZeta_ne_zero_of_one_lt_re hs1
    have hF := F_eq_inv h hs1
    have key : riemannZeta s * F s = 1 := by rw [hF, mul_inv_cancel₀ hζ]
    simp only [hΦ, Pi.zero_apply, ZetaContinuation.riemannZeta₁_eq hs1']
    linear_combination (s - 1) * key
  have hEq := (hΦd.analyticOnNhd hUo).eqOn_zero_of_preconnected_of_eventuallyEq_zero hUc
    (show (2 : ℂ) ∈ U by show (1 : ℝ) / 2 < (2 : ℂ).re; norm_num) hΦ0
  have hval := hEq (show s ∈ U from hs)
  simp only [hΦ, Pi.zero_apply, ZetaContinuation.riemannZeta₁_eq hs1] at hval
  have hne : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
  have : (s - 1) * (riemannZeta s * F s - 1) = 0 := by linear_combination hval
  exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hne)

omit h in
/-- A zero `ρ` of ζ on the critical line is simple if `ζ(s)Φ(s) = Z(s)` on `Re s > 1/2`, `s ≠ 1`,
with `|Φ(s)| ≤ |s| K/(σ − 1/2)` for `1/2 < σ ≤ 3/2`, `Z` continuous at `ρ` and `Z(ρ) ≠ 0`. -/
lemma analyticOrderAt_eq_one_of_mul {Φ Z : ℂ → ℂ} {K : ℝ} (hK0 : 0 ≤ K)
    (hK : ∀ s : ℂ, 1 / 2 < s.re → s.re ≤ 3 / 2 → ‖Φ s‖ ≤ ‖s‖ * K / (s.re - 1 / 2))
    (hmul : ∀ s : ℂ, 1 / 2 < s.re → s ≠ 1 → riemannZeta s * Φ s = Z s)
    {ρ : ℂ} (hZ : ContinuousAt Z ρ) (hZ0 : Z ρ ≠ 0) (hρ : riemannZeta ρ = 0)
    (hρre : ρ.re = 1 / 2) : analyticOrderAt riemannZeta ρ = 1 := by
  have hρ1 : ρ ≠ 1 := by rintro rfl; norm_num at hρre
  have hdiff : DifferentiableOn ℂ riemannZeta {1}ᶜ := fun z hz =>
    (differentiableAt_riemannZeta hz).differentiableWithinAt
  have han : AnalyticAt ℂ riemannZeta ρ :=
    hdiff.analyticAt (isOpen_compl_singleton.mem_nhds hρ1)
  have hhA : ∀ z, AnalyticAt ℂ riemannZeta₁ z := fun z =>
    differentiable_riemannZeta₁.analyticAt z
  have hord : analyticOrderAt riemannZeta₁ ρ = analyticOrderAt riemannZeta ρ := by
    have hev : riemannZeta₁ =ᶠ[𝓝 ρ] (fun s => s - 1) * riemannZeta := by
      filter_upwards [eventually_ne_nhds hρ1] with s hs
      rw [ZetaContinuation.riemannZeta₁_eq hs, Pi.mul_apply]
    rw [analyticOrderAt_congr hev, analyticOrderAt_mul (by fun_prop) han,
      (show AnalyticAt ℂ (fun s : ℂ => s - 1) ρ by fun_prop).analyticOrderAt_eq_zero.mpr
        (sub_ne_zero.mpr hρ1), zero_add]
  have hfin : analyticOrderAt riemannZeta ρ ≠ ⊤ := by
    rw [← hord]
    refine AnalyticOnNhd.analyticOrderAt_ne_top_of_isPreconnected (x := 1) (U := Set.univ)
      (fun z _ => hhA z) isPreconnected_univ trivial trivial ?_
    rw [(hhA 1).analyticOrderAt_eq_zero.mpr (by simp)]
    simp
  obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp hfin
  have hm0 : m ≠ 0 := by
    rintro rfl
    exact han.analyticOrderAt_ne_zero.mpr hρ (by rw [← hm]; rfl)
  rw [← hm]
  suffices m ≤ 1 by norm_cast; omega
  by_contra hm2
  push Not at hm2
  obtain ⟨v, hva, hv0, hζv⟩ := (han.analyticOrderAt_eq_natCast (n := m)).mp hm.symm
  set L : ℝ := 2 * ‖v ρ‖ * (‖ρ‖ + 1) * K with hL
  have hpath := (PsiSchmidt.tendsto_path hρre).mono_right nhdsWithin_le_nhds
  have hev : ∀ᶠ σ : ℝ in 𝓝[>] (1 / 2), riemannZeta ((σ : ℂ) + ρ.im * I) =
        ((σ : ℂ) + ρ.im * I - ρ) ^ m • v ((σ : ℂ) + ρ.im * I) ∧
      ‖v ((σ : ℂ) + ρ.im * I)‖ ≤ 2 * ‖v ρ‖ ∧ (σ : ℂ) + ρ.im * I ≠ 1 ∧
      ‖(σ : ℂ) + ρ.im * I‖ ≤ ‖ρ‖ + 1 ∧ ‖Z ρ‖ / 2 < ‖Z ((σ : ℂ) + ρ.im * I)‖ := by
    refine hpath.eventually (hζv.and ((hva.continuousAt.norm.eventually
      (ge_mem_nhds (show ‖v ρ‖ < 2 * ‖v ρ‖ by
        have := norm_pos_iff.mpr hv0; linarith))).and
      ((eventually_ne_nhds hρ1).and ((continuous_norm.continuousAt.eventually
        (ge_mem_nhds (show ‖ρ‖ < ‖ρ‖ + 1 by linarith))).and (hZ.norm.eventually
          (lt_mem_nhds (show ‖Z ρ‖ / 2 < ‖Z ρ‖ by
            have := norm_pos_iff.mpr hZ0; linarith)))))))
  have hsmall : ∀ᶠ σ : ℝ in 𝓝[>] (1 / 2), σ ≤ 3 / 2 ∧ L * (σ - 1 / 2) < ‖Z ρ‖ / 2 := by
    have h1 : Tendsto (fun σ : ℝ => L * (σ - 1 / 2)) (𝓝[>] (1 / 2)) (𝓝 0) := by
      have hc : Continuous fun σ : ℝ => L * (σ - 1 / 2) := by fun_prop
      have := (hc.tendsto (1 / 2 : ℝ)).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (1 / 2 : ℝ)))
      simpa using this
    exact ((eventually_le_nhds (show (1 / 2 : ℝ) < 3 / 2 by norm_num)).filter_mono
      nhdsWithin_le_nhds).and (h1.eventually (gt_mem_nhds (by
        have := norm_pos_iff.mpr hZ0; linarith)))
  obtain ⟨σ, ⟨hζs, hvs, hs1, hsn, hZs⟩, ⟨hσ3, hσL⟩, hσ⟩ :=
    (hev.and (hsmall.and self_mem_nhdsWithin)).exists
  have hσ' : (1 : ℝ) / 2 < σ := hσ
  set s : ℂ := (σ : ℂ) + ρ.im * I with hs
  have hsre : s.re = σ := by simp [hs]
  have hsρ : ‖s - ρ‖ = σ - 1 / 2 := by
    have : s - ρ = ((σ - 1 / 2 : ℝ) : ℂ) := by apply Complex.ext <;> simp [hs, hρre]
    rw [this, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
  have h1 := hmul s (show 1 / 2 < s.re by rw [hsre]; exact hσ') hs1
  have hF := hK s (by rw [hsre]; exact hσ') (by rw [hsre]; exact hσ3)
  rw [hsre] at hF
  have hn := congrArg norm h1
  rw [norm_mul, hζs, norm_smul, norm_pow, hsρ] at hn
  have hδ : 0 < σ - 1 / 2 := by linarith
  have hpow : (σ - 1 / 2) ^ m ≤ (σ - 1 / 2) ^ 2 :=
    pow_le_pow_of_le_one hδ.le (by linarith) hm2
  have hF' : ‖Φ s‖ * (σ - 1 / 2) ≤ (‖ρ‖ + 1) * K := by
    rw [le_div_iff₀ hδ] at hF
    nlinarith [norm_nonneg s]
  have : ‖Z s‖ ≤ L * (σ - 1 / 2) := by
    calc ‖Z s‖ = (σ - 1 / 2) ^ m * ‖v s‖ * ‖Φ s‖ := hn.symm
      _ ≤ (σ - 1 / 2) ^ 2 * (2 * ‖v ρ‖) * ‖Φ s‖ := by gcongr
      _ = (σ - 1 / 2) * (2 * ‖v ρ‖) * (‖Φ s‖ * (σ - 1 / 2)) := by ring
      _ ≤ (σ - 1 / 2) * (2 * ‖v ρ‖) * ((‖ρ‖ + 1) * K) := by gcongr
      _ = L * (σ - 1 / 2) := by rw [hL]; ring
  linarith

/-- Zeros of ζ on the critical line are simple. -/
lemma analyticOrderAt_eq_one_of_re {ρ : ℂ} (hρ : riemannZeta ρ = 0) (hρre : ρ.re = 1 / 2) :
    analyticOrderAt riemannZeta ρ = 1 := by
  obtain ⟨K, hK0, hK⟩ := norm_F_le h
  exact analyticOrderAt_eq_one_of_mul hK0 hK (fun s hs hs1 => zeta_mul_F h hs hs1)
    continuousAt_const one_ne_zero hρ hρre

omit h

/-- **The weak Mertens hypothesis implies that every zero of ζ with `Re ρ > 0` is simple**
(Titchmarsh §14.29): if `∑_{n ≤ N} (M(n)/n)² = O(log N)`, `M(n) = ∑_{k ≤ n} μ(k)`. -/
theorem analyticOrderAt_eq_one_of_weak_mertens
    (h : (fun N : ℕ => ∑ n ∈ Finset.Icc 1 N, ((∑ k ∈ Finset.Icc 1 n, (μ k : ℝ)) / n) ^ 2)
      =O[atTop] fun N : ℕ => Real.log N) {ρ : ℂ} (hρ : riemannZeta ρ = 0) (hρ0 : 0 < ρ.re) :
    analyticOrderAt riemannZeta ρ = 1 := by
  have hRH := WeakMertens.riemannHypothesis_of_weak_mertens h
  simp only [A_eq_icc] at h
  have hρ1 : ρ ≠ 1 := by
    rintro rfl
    exact riemannZeta_ne_zero_of_one_le_re (by simp) hρ
  have hre := hRH ρ hρ (by
    rintro ⟨n, rfl⟩
    have : (-2 * ((n : ℂ) + 1)).re < 0 := by simp; linarith
    linarith) hρ1
  exact analyticOrderAt_eq_one_of_re h hρ hre

/-- **Mertens' conjecture with any constant implies that every zero of ζ with `Re ρ > 0` is
simple**: `|M(N)| ≤ C √N` for all `N` gives `∑_{n ≤ N} (M(n)/n)² ≤ C² H_N = O(log N)`. -/
theorem analyticOrderAt_eq_one_of_mertens_conjecture {C : ℝ}
    (hC : ∀ N : ℕ, |∑ k ∈ Finset.Icc 1 N, (μ k : ℝ)| ≤ C * Real.sqrt N) {ρ : ℂ}
    (hρ : riemannZeta ρ = 0) (hρ0 : 0 < ρ.re) : analyticOrderAt riemannZeta ρ = 1 := by
  refine analyticOrderAt_eq_one_of_weak_mertens ?_ hρ hρ0
  refine Asymptotics.IsBigO.of_bound (2 * C ^ 2) ?_
  filter_upwards [eventually_ge_atTop 3] with N hN
  have hN3 : (3 : ℝ) ≤ N := by exact_mod_cast hN
  have hlog : 1 ≤ Real.log N := by
    rw [Real.le_log_iff_exp_le (by positivity)]
    exact (Real.exp_one_lt_d9.le.trans (by norm_num)).trans hN3
  have hsum : ∑ n ∈ Finset.Icc 1 N, ((∑ k ∈ Finset.Icc 1 n, (μ k : ℝ)) / n) ^ 2 ≤
      C ^ 2 * harmonic N := by
    rw [harmonic_eq_sum_Icc]
    push_cast
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun n hn => ?_
    have hn0 : (0 : ℝ) < n := by exact_mod_cast (Finset.mem_Icc.1 hn).1
    have hsq : (∑ k ∈ Finset.Icc 1 n, (μ k : ℝ)) ^ 2 ≤ C ^ 2 * n := by
      have h1 := abs_le.mp ((hC n).trans_eq rfl)
      have := sq_le_sq' h1.1 h1.2
      rwa [mul_pow, Real.sq_sqrt hn0.le] at this
    rw [div_pow, div_le_iff₀ (by positivity)]
    calc _ ≤ C ^ 2 * n := hsq
      _ = C ^ 2 * (n : ℝ)⁻¹ * n ^ 2 := by field_simp
  have hH := harmonic_le_one_add_log N
  have h0 : 0 ≤ ∑ n ∈ Finset.Icc 1 N, ((∑ k ∈ Finset.Icc 1 n, (μ k : ℝ)) / n) ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg h0, abs_of_pos (by linarith)]
  have hC2 : 0 ≤ C ^ 2 := sq_nonneg C
  calc _ ≤ C ^ 2 * harmonic N := hsum
    _ ≤ C ^ 2 * (1 + Real.log N) := by gcongr
    _ ≤ 2 * C ^ 2 * Real.log N := by nlinarith

end LeanClassics.WeakMertensSimple
