/-
Primes in (x, (1 + ε)x]: π((1 + ε)x) − π(x) ~ εx/log x, so for every ε > 0 and all large x there is a
prime p with x < p ≤ (1 + ε)x. From the prime number theorem `PNT.primeCounting_isEquivalent` and
log((1 + ε)x) = log x + log(1 + ε).

Cramér (1920), weak form: under RH, for every ε > 0 there is C with a prime in (x, x + C x^{1/2+ε}] for
all large x. If (x, y] holds no prime then θ(y) = θ(x), so y − x = (θ(x) − x) − (θ(y) − y), which RH
bounds by 3C₀x^{1/2+ε} (`PiCriterion.theta_bound_of_riemannHypothesis`).
-/
import LeanClassics.PNT

open Real Filter Asymptotics Topology

noncomputable section

namespace LeanClassics.PrimeGaps

/-- `π((1 + ε)x) − π(x) ~ εx/log x`. -/
theorem primeCounting_window_isEquivalent {ε : ℝ} (hε : 0 < ε) :
    (fun x : ℝ => (Nat.primeCounting ⌊(1 + ε) * x⌋₊ : ℝ) - Nat.primeCounting ⌊x⌋₊)
      ~[atTop] fun x => ε * (x / Real.log x) := by
  have hπ := PNT.primeCounting_isEquivalent
  have h1ε : 0 < 1 + ε := by linarith
  have h1 := hπ.comp_tendsto (tendsto_id.const_mul_atTop h1ε)
  -- log((1+ε)x) ~ log x
  have hlog : (fun x : ℝ => Real.log ((1 + ε) * x)) ~[atTop] fun x => Real.log x := by
    have hc : (fun _ : ℝ => Real.log (1 + ε)) =o[atTop] fun x => Real.log x :=
      isLittleO_const_left.mpr (Or.inr (tendsto_abs_atTop_atTop.comp Real.tendsto_log_atTop))
    refine hc.congr' ?_ EventuallyEq.rfl
    filter_upwards [eventually_gt_atTop 0] with x hx
    simp only [Pi.sub_apply]
    rw [Real.log_mul h1ε.ne' hx.ne']; ring
  have h2 : (fun x : ℝ => (1 + ε) * x / Real.log ((1 + ε) * x))
      ~[atTop] fun x => (1 + ε) * (x / Real.log x) := by
    have := (IsEquivalent.refl (u := fun x : ℝ => (1 + ε) * x)).div hlog
    refine this.congr_left (Eventually.of_forall fun x => rfl) |>.congr_right ?_
    exact Eventually.of_forall fun x => by simp only [Pi.div_apply]; ring
  have hA := (h1.trans h2).isLittleO.trans_isBigO
    ((isBigO_refl (fun x : ℝ => x / Real.log x) atTop).const_mul_left (1 + ε))
  have hB := hπ.isLittleO
  have hv : (fun x : ℝ => x / Real.log x) =O[atTop] fun x => ε * (x / Real.log x) := by
    refine IsBigO.of_bound (1 / ε) (Eventually.of_forall fun x => ?_)
    rw [norm_mul, Real.norm_of_nonneg hε.le]
    field_simp
    exact le_refl _
  refine ((hA.sub hB).trans_isBigO hv).congr' (Eventually.of_forall fun x => ?_) EventuallyEq.rfl
  simp only [Pi.sub_apply, Function.comp, id]
  ring

lemma exists_prime_of_primeCounting_lt {m n : ℕ} (h : Nat.primeCounting m < Nat.primeCounting n) :
    ∃ p, p.Prime ∧ m < p ∧ p ≤ n := by
  by_contra hno
  push Not at hno
  have hmn : m < n := by
    by_contra hle; push Not at hle
    exact absurd (Nat.monotone_primeCounting hle) (not_le.mpr h)
  have key : ∀ k, Nat.primeCounting (m + k) = Nat.primeCounting m ∨ n < m + k := by
    intro k
    induction k with
    | zero => left; rfl
    | succ k ih =>
      rcases ih with ih | ih
      · by_cases hk : m + k + 1 ≤ n
        · left
          rw [← ih, show m + (k + 1) = m + k + 1 by ring, Nat.primeCounting, Nat.primeCounting,
            Nat.primeCounting', Nat.count_succ, if_neg (fun hp => absurd (hno _ hp (by omega)) (by omega))]
          rfl
        · right; omega
      · right; omega
  rcases key (n - m) with h' | h'
  · rw [show m + (n - m) = n by omega] at h'; omega
  · omega

/-- **Primes in short intervals**: for every `ε > 0`, every large `x` has a prime in `(x, (1 + ε)x]`. -/
theorem eventually_exists_prime_between {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ x : ℝ in atTop, ∃ p : ℕ, p.Prime ∧ x < p ∧ (p : ℝ) ≤ (1 + ε) * x := by
  have h := primeCounting_window_isEquivalent hε
  have hd : Tendsto (fun x : ℝ => x / Real.log x) atTop atTop := by
    have h0 : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · simpa using Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
      · filter_upwards [eventually_gt_atTop 1] with x hx
        exact div_pos (Real.log_pos hx) (by linarith)
    refine (tendsto_inv_nhdsGT_zero.comp h0).congr fun x => ?_
    simp only [Function.comp, inv_div]
  have hv : Tendsto (fun x : ℝ => ε * (x / Real.log x)) atTop atTop :=
    hd.const_mul_atTop hε
  have hw := h.symm.tendsto_atTop hv
  filter_upwards [hw.eventually_ge_atTop 1, eventually_ge_atTop 0] with x hx hx0
  have hlt : Nat.primeCounting ⌊x⌋₊ < Nat.primeCounting ⌊(1 + ε) * x⌋₊ := by
    have : (Nat.primeCounting ⌊x⌋₊ : ℝ) < Nat.primeCounting ⌊(1 + ε) * x⌋₊ := by linarith
    exact_mod_cast this
  obtain ⟨p, hp, h1, h2⟩ := exists_prime_of_primeCounting_lt hlt
  refine ⟨p, hp, ?_, ?_⟩
  · exact (Nat.floor_lt hx0).mp h1
  · exact (Nat.le_floor_iff (by positivity)).mp h2

lemma theta_eq_of_no_prime {x y : ℝ} (hxy : x ≤ y)
    (h : ∀ p : ℕ, p.Prime → ⌊x⌋₊ < p → ⌊y⌋₊ < p) : Chebyshev.theta y = Chebyshev.theta x := by
  unfold Chebyshev.theta
  congr 1
  ext p
  simp only [Finset.mem_filter, Finset.mem_Ioc]
  constructor
  · rintro ⟨⟨h0, hp⟩, hpr⟩
    refine ⟨⟨h0, ?_⟩, hpr⟩
    by_contra hc
    exact absurd (h p hpr (not_le.mp hc)) (not_lt.mpr hp)
  · rintro ⟨⟨h0, hp⟩, hpr⟩
    exact ⟨⟨h0, hp.trans (Nat.floor_mono hxy)⟩, hpr⟩

/-- **Cramér (1920), weak form**: under RH, for every `ε > 0` there is `C` such that every large `x`
has a prime in `(x, x + C x^{1/2+ε}]`. -/
theorem exists_prime_between_of_riemannHypothesis (hRH : RiemannHypothesis) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, ∀ᶠ x : ℝ in atTop, ∃ p : ℕ, p.Prime ∧ x < p ∧ (p : ℝ) ≤ x + C * x ^ ((1 : ℝ) / 2 + ε) := by
  set ε' := min ε (1 / 4) with hε'
  have hε'0 : 0 < ε' := lt_min hε (by norm_num)
  have hε'1 : ε' ≤ 1 / 4 := min_le_right _ _
  set r := (1 : ℝ) / 2 + ε' with hr
  have hr0 : 0 < r := by positivity
  have hr1 : r < 1 := by linarith
  obtain ⟨C₀, hC₀⟩ := (PiCriterion.theta_bound_of_riemannHypothesis hRH ε' hε'0).bound
  set C := 3 * |C₀| + 1 with hC
  refine ⟨C, ?_⟩
  -- C x^r ≤ x for large x
  have hsmall : ∀ᶠ x : ℝ in atTop, C * x ^ r ≤ x := by
    have h := (tendsto_rpow_atTop (by linarith : (0 : ℝ) < 1 - r)).eventually_ge_atTop C
    filter_upwards [h, eventually_gt_atTop 0] with x hx hx0
    have e : x = x ^ r * x ^ (1 - r) := by rw [← Real.rpow_add hx0]; simp
    have : 0 < x ^ r := Real.rpow_pos_of_pos hx0 r
    calc C * x ^ r ≤ x ^ (1 - r) * x ^ r := mul_le_mul_of_nonneg_right hx this.le
      _ = x := by rw [mul_comm, ← e]
  obtain ⟨X, hX⟩ := eventually_atTop.mp hC₀
  filter_upwards [hsmall, eventually_ge_atTop (max X 1)] with x hsx hxX
  have hx1 : 1 ≤ x := (le_max_right _ _).trans hxX
  have hXx : X ≤ x := (le_max_left _ _).trans hxX
  have hx0 : 0 < x := by linarith
  have hxr : 0 < x ^ r := Real.rpow_pos_of_pos hx0 r
  have hCx : 0 < C * x ^ r := by positivity
  set y := x + C * x ^ r with hy
  have hxy : x ≤ y := by linarith
  have hex : ∃ p : ℕ, p.Prime ∧ x < p ∧ (p : ℝ) ≤ y := by
    by_contra hno
    push Not at hno
    have hθ : Chebyshev.theta y = Chebyshev.theta x := by
      refine theta_eq_of_no_prime hxy fun p hp hpx => ?_
      have h1 : x < p := (Nat.floor_lt hx0.le).mp hpx
      exact (Nat.floor_lt (by linarith)).mpr (hno p hp h1)
    have bx := hX x hXx
    have byy := hX y (by linarith)
    rw [Real.norm_eq_abs, Real.norm_of_nonneg hxr.le] at bx
    rw [Real.norm_eq_abs, Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _)] at byy
    have hyr : y ^ r ≤ 2 * x ^ r := by
      calc y ^ r ≤ (2 * x) ^ r := Real.rpow_le_rpow (by linarith) (by linarith) hr0.le
        _ = 2 ^ r * x ^ r := Real.mul_rpow (by norm_num) hx0.le
        _ ≤ 2 * x ^ r := by
          refine mul_le_mul_of_nonneg_right ?_ hxr.le
          calc (2 : ℝ) ^ r ≤ 2 ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hr1.le
            _ = 2 := Real.rpow_one 2
    have h1 : |Chebyshev.theta x - x| ≤ |C₀| * x ^ r :=
      bx.trans (mul_le_mul_of_nonneg_right (le_abs_self _) hxr.le)
    have h2 : |Chebyshev.theta y - y| ≤ |C₀| * (2 * x ^ r) :=
      byy.trans (mul_le_mul (le_abs_self _) hyr (Real.rpow_nonneg (by linarith) _) (abs_nonneg _))
    have e : C * x ^ r = (Chebyshev.theta x - x) - (Chebyshev.theta y - y) := by rw [hθ, hy]; ring
    have h3 : C * x ^ r ≤ 3 * |C₀| * x ^ r := by
      rw [e]
      have := abs_sub (Chebyshev.theta x - x) (Chebyshev.theta y - y)
      have := le_abs_self ((Chebyshev.theta x - x) - (Chebyshev.theta y - y))
      linarith
    rw [hC] at h3
    nlinarith
  obtain ⟨p, hp, h1, h2⟩ := hex
  refine ⟨p, hp, h1, h2.trans ?_⟩
  have : x ^ r ≤ x ^ ((1 : ℝ) / 2 + ε) :=
    Real.rpow_le_rpow_of_exponent_le hx1 (by linarith [min_le_left ε (1 / 4)])
  have hC0 : 0 ≤ C := by positivity
  rw [hy]
  nlinarith

end LeanClassics.PrimeGaps
