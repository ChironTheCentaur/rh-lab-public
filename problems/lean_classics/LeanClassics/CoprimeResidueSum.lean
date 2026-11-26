import Mathlib

/-!
# `∑_{1 ≤ k < n, gcd(k, n) = 1} k = n φ(n)/2` for `n ≥ 2`

`two_mul_sum_coprime`: for `n ≥ 2`, `2 ∑_{0 ≤ k < n, gcd(n, k) = 1} k = n φ(n)` (the `k` range over
the set whose size is Mathlib's `Nat.totient n`).

Proof. For `n ≥ 2`, `k ↦ n − k` maps the set to itself (`gcd(n, n − k) = gcd(n, k)`, and `k = 0`
is excluded), so the sum also equals `∑ (n − k)`; adding the two gives `n` per element.
-/

open Finset

namespace LeanClassics.CoprimeResidueSum

/-- `2 ∑_{k < n, gcd(n, k) = 1} k = n φ(n)` for `n ≥ 2`. -/
theorem two_mul_sum_coprime {n : ℕ} (hn : 2 ≤ n) :
    2 * ∑ k ∈ range n with n.Coprime k, k = n * n.totient := by
  set s := {k ∈ range n | n.Coprime k}
  have hmem : ∀ k ∈ s, 0 < k ∧ k < n := fun k hk => by
    obtain ⟨hk, hc⟩ := mem_filter.mp hk
    refine ⟨Nat.pos_of_ne_zero fun h => ?_, mem_range.mp hk⟩
    subst h
    rw [Nat.coprime_zero_right] at hc
    omega
  have hmap : ∀ k ∈ s, n - k ∈ s := fun k hk => by
    obtain ⟨h0, hlt⟩ := hmem k hk
    refine mem_filter.mpr ⟨mem_range.mpr (by omega), ?_⟩
    have hc := (mem_filter.mp hk).2
    rw [Nat.Coprime, Nat.gcd_self_sub_right hlt.le]
    exact hc
  have hrefl : ∑ k ∈ s, k = ∑ k ∈ s, (n - k) := by
    refine sum_nbij' (fun k => n - k) (fun k => n - k) hmap hmap
      (fun k hk => by have := hmem k hk; omega) (fun k hk => by have := hmem k hk; omega)
      fun k hk => by have := hmem k hk; omega
  have hsum : ∑ k ∈ s, (k + (n - k)) = ∑ _k ∈ s, n :=
    sum_congr rfl fun k hk => by have := hmem k hk; omega
  rw [sum_add_distrib, ← hrefl, sum_const, smul_eq_mul] at hsum
  rw [Nat.totient, two_mul, hsum, mul_comm]

end LeanClassics.CoprimeResidueSum
