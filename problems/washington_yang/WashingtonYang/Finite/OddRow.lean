import Robin1984.Finite.FiniteRowCertificate
import Robin1984.ColossallyAbundant.CAProfile
import WashingtonYang.Converse

/-!
# W3: a rational certificate row for the odd inequality

An `OddRow` is Robin1984's `RobinFiniteRow` (the colossally-abundant box *with* the prime `2`,
checked by Robin1984's own `RobinLayerChecks` and `RobinFiniteProductChecks`) plus `k`, the
exponent of `2` removed.  For odd `n`, `m = 2^k n` has
`log(σ(m)/m) − λ log m ≤ U` (Robin1984's box bound) and `σ(m)/m = σ(n)/n · (2^{k+1}−1)/2^k`, so

`log(σ(n)/n) ≤ U + λ k log 2 + log(2^{k+1}/(2^{k+1}−1)) − log 2 + λ log n`.

`oddUpper` is the rational upper bound of the first three terms, and the endpoint checks are
Robin1984's `RobinFiniteEndpointCheck` with that bound, so a checked row gives
`log(σ(n)/n) < γ − log 2 + log log log n`, i.e. `OddIneq n`, for every odd `n` with
`log n ∈ [lo, hi]`.  Any `k` is sound; the generator takes the number of `2`-layers of the box.
-/

namespace WashingtonYang.Finite

open Robin1984

structure OddRow where
  row : RobinFiniteRow
  k : Nat

/-- `U + λ k log⁺2 + log⁺(2^{k+1}/(2^{k+1}−1))`. -/
def oddUpper (r : OddRow) : Rat :=
  robinFiniteRowObjectiveUpper r.row +
    r.row.lambda * r.k * (693147180559945310 / 1000000000000000000) +
    robinLogUpper ((2 : Rat) ^ (r.k + 1) / ((2 : Rat) ^ (r.k + 1) - 1)) 20

def OddRowChecks (r : OddRow) : Prop :=
  And (RobinLayerChecks r.row.cuts r.row.lambda)
    (And (RobinFiniteProductChecks r.row)
    (And (RobinFiniteEndpointCheck r.row.lo r.row.logLoLower r.row.lambda (oddUpper r))
      (RobinFiniteEndpointCheck r.row.hi r.row.logHiLower r.row.lambda (oddUpper r))))

/-- The two endpoint checks alone (what the generated rows `decide`). -/
def OddEndpointChecks (r : OddRow) : Prop :=
  And (RobinFiniteEndpointCheck r.row.lo r.row.logLoLower r.row.lambda (oddUpper r))
    (RobinFiniteEndpointCheck r.row.hi r.row.logHiLower r.row.lambda (oddUpper r))

instance (r : OddRow) : Decidable (OddEndpointChecks r) :=
  inferInstanceAs (Decidable (And _ _))

theorem OddRowChecks.mk' {r : OddRow} (h1 : RobinLayerChecks r.row.cuts r.row.lambda)
    (h2 : RobinFiniteProductChecks r.row) (h3 : OddEndpointChecks r) : OddRowChecks r :=
  ⟨h1, h2, h3.1, h3.2⟩

/-- `σ(2^k n)/(2^k n) = (2^{k+1}−1)/2^k · σ(n)/n` for odd `n`. -/
theorem abundancy_two_pow_mul {n : Nat} (hodd : Odd n) (k : Nat) :
    abundancy (2 ^ k * n) =
      (((2 : Real) ^ (k + 1) - 1) / (2 : Real) ^ k) * abundancy n := by
  have hn0 : n ≠ 0 := by rintro rfl; simp at hodd
  have hm0 : 2 ^ k * n ≠ 0 := Nat.mul_ne_zero (by positivity) hn0
  have h := abundancy_eq_primePow_mul_ordCompl Nat.prime_two hm0
  have hfac : (2 ^ k * n).factorization 2 = k := by
    rw [Nat.factorization_mul (by positivity) hn0, Finsupp.add_apply,
      Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same,
      Nat.factorization_eq_zero_of_not_dvd (Odd.not_two_dvd_nat hodd), Nat.add_zero]
  rw [hfac, Nat.mul_div_cancel_left n (by positivity)] at h
  rw [h]
  congr 1
  have hs : Robin1984.Core.sigmaOneNat (2 ^ k) = 2 ^ (k + 1) - 1 := by
    unfold Robin1984.Core.sigmaOneNat
    rw [ArithmeticFunction.sigma_one_apply_prime_pow Nat.prime_two]
    have := Nat.geomSum_eq (m := 2) (by norm_num) (k + 1)
    simpa using this
  rw [hs]
  have h1 : 1 ≤ 2 ^ (k + 1) := Nat.one_le_two_pow
  push_cast [h1]
  ring

theorem OddRowChecks.sound {r : OddRow} (h : OddRowChecks r)
    {n : Nat} (hodd : Odd n)
    (hLo : (r.row.lo : Real) <= Real.log (n : Real))
    (hHi : Real.log (n : Real) <= (r.row.hi : Real)) :
    OddIneq n := by
  have hnPos : 0 < n := hodd.pos
  have hnR : (0 : Real) < n := by exact_mod_cast hnPos
  have hLam : (0 : Real) <= r.row.lambda := by exact_mod_cast h.1.1
  set k := r.k with hk
  set lam : Real := (r.row.lambda : Real) with hlam
  set L := Real.log (n : Real) with hL
  -- Robin1984's box bound at m = 2^k n
  have hmPos : 0 < 2 ^ k * n := Nat.mul_pos (by positivity) hnPos
  have hObj := robin_objective_le_finite_box h.1.sound hmPos
  have hProd := h.2.1.sound h.1.1
  have hAbund := abundancy_two_pow_mul hodd k
  have hA2 : (0 : Real) < ((2 : Real) ^ (k + 1) - 1) / (2 : Real) ^ k := by
    have : (1 : Real) < 2 ^ (k + 1) := one_lt_pow₀ (by norm_num) (by omega)
    exact div_pos (by linarith) (by positivity)
  have hAn := abundancy_pos hnPos
  rw [hAbund, Real.log_mul hA2.ne' hAn.ne'] at hObj
  have hLogM : Real.log ((2 ^ k * n : Nat) : Real) = k * Real.log 2 + L := by
    push_cast
    rw [Real.log_mul (by positivity) hnR.ne', Real.log_pow]
  rw [hLogM] at hObj
  -- log((2^{k+1}-1)/2^k) = log 2 - log q, q = 2^{k+1}/(2^{k+1}-1)
  set q : Rat := (2 : Rat) ^ (k + 1) / ((2 : Rat) ^ (k + 1) - 1) with hq
  have hT : (1 : Rat) < (2 : Rat) ^ (k + 1) := one_lt_pow₀ (by norm_num) (by omega)
  have hq1 : (1 : Rat) <= q := by
    rw [hq, le_div_iff₀ (by linarith)]; linarith
  have hqR : ((q : Rat) : Real) = (2 : Real) ^ (k + 1) / ((2 : Real) ^ (k + 1) - 1) := by
    rw [hq]; push_cast; ring
  have hTR : (1 : Real) < (2 : Real) ^ (k + 1) := by exact_mod_cast hT
  have hTwo : Real.log (((2 : Real) ^ (k + 1) - 1) / (2 : Real) ^ k) =
      Real.log 2 - Real.log (q : Real) := by
    rw [hqR, Real.log_div (by linarith) (by positivity), Real.log_div (by positivity) (by linarith),
      Real.log_pow, Real.log_pow]
    push_cast; ring
  rw [hTwo] at hObj
  have hqUp := log_le_robinLogUpper hq1 20
  have hLog2 := robin_log_two_precise_bounds.2
  have hk2 : lam * k * Real.log 2 <= lam * k * (693147180559945310 / 1000000000000000000) :=
    mul_le_mul_of_nonneg_left hLog2 (mul_nonneg hLam (Nat.cast_nonneg k))
  have hOdd : Real.log (abundancy n) <=
      (oddUpper r : Real) - Real.log 2 + lam * L := by
    unfold oddUpper
    push_cast
    rw [← hq]
    nlinarith [hk2, hqUp, hProd, hObj]
  -- endpoints and concavity
  have hLeft := h.2.2.1.sound
  have hRight := h.2.2.2.sound
  have hlo1 : (1 : Real) < r.row.lo := by exact_mod_cast h.2.2.1.1
  have hMin := min_logLogCATangentEndpoint_le hLam hlo1 (hLo.trans hHi) (And.intro hLo hHi)
  have hUp : (oddUpper r : Real) < Real.eulerMascheroniConstant +
      (Real.log (Real.log L) - lam * L) := by
    rcases le_total
      (Real.log (Real.log (r.row.lo : Real)) - lam * r.row.lo)
      (Real.log (Real.log (r.row.hi : Real)) - lam * r.row.hi) with hLe | hLe
    · rw [min_eq_left hLe] at hMin; linarith
    · rw [min_eq_right hLe] at hMin; linarith
  have hLogAb : Real.log (abundancy n) <
      Real.eulerMascheroniConstant - Real.log 2 + Real.log (Real.log L) := by linarith
  -- exponentiate
  have hL1 : 1 < L := hlo1.trans_le hLo
  have hlogL : 0 < Real.log L := Real.log_pos hL1
  have hAb : abundancy n < Real.exp Real.eulerMascheroniConstant / 2 * Real.log L := by
    have := Real.exp_lt_exp.mpr hLogAb
    rw [Real.exp_log hAn, Real.exp_add, Real.exp_sub, Real.exp_log (by norm_num),
      Real.exp_log hlogL] at this
    exact this
  unfold OddIneq
  unfold abundancy Robin1984.Core.sigmaOneNat at hAb
  rw [div_lt_iff₀ hnR] at hAb
  linarith [hAb]

/-- A gap-free chain of odd rows from `lo` to `hi`. -/
def OddCover (lo hi : Rat) : List OddRow → Prop
  | [] => lo = hi
  | r :: rs => And (lo = r.row.lo) (And (r.row.lo <= r.row.hi) (OddCover r.row.hi hi rs))

instance oddCoverDecidable (lo hi : Rat) (rs : List OddRow) : Decidable (OddCover lo hi rs) :=
  match rs with
  | [] => inferInstanceAs (Decidable (lo = hi))
  | r :: tail => by
    letI := oddCoverDecidable r.row.hi hi tail
    exact inferInstanceAs (Decidable (And _ (And _ _)))

theorem OddCover.exists_row {lo hi : Rat} {rs : List OddRow}
    (h : OddCover lo hi rs) {H : Real} (hLo : (lo : Real) <= H) (hHi : H < (hi : Real)) :
    ∃ r, r ∈ rs ∧ (r.row.lo : Real) <= H ∧ H <= (r.row.hi : Real) := by
  induction rs generalizing lo with
  | nil =>
    change lo = hi at h
    subst lo
    exact absurd hHi (not_lt_of_ge hLo)
  | cons r tail ih =>
    change And (lo = r.row.lo) (And (r.row.lo <= r.row.hi) (OddCover r.row.hi hi tail)) at h
    by_cases hSplit : H <= (r.row.hi : Real)
    · exact ⟨r, by simp, by rw [← h.1]; exact hLo, hSplit⟩
    · obtain ⟨s, hs, h2⟩ := ih h.2.2 (le_of_lt (lt_of_not_ge hSplit))
      exact ⟨s, List.mem_cons_of_mem r hs, h2⟩

theorem oddIneq_of_cover {lo hi : Rat} {rs : List OddRow} (hCover : OddCover lo hi rs)
    (hRows : ∀ r, r ∈ rs → OddRowChecks r) {n : Nat} (hodd : Odd n)
    (hLo : (lo : Real) <= Real.log (n : Real)) (hHi : Real.log (n : Real) < (hi : Real)) :
    OddIneq n := by
  obtain ⟨r, hr, h1, h2⟩ := hCover.exists_row hLo hHi
  exact (hRows r hr).sound hodd h1 h2

end WashingtonYang.Finite
