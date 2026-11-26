import GraphClassics.MarcusTardos
import Mathlib.Data.Nat.Log

/-!
# The Stanley–Wilf conjecture (Marcus–Tardos theorem, via Klazar)

For every permutation pattern `σ` of length `k ≥ 2` the number of permutations of `[n]` avoiding
`σ` is at most `2 Dⁿ` for a constant `D` depending only on `k` (conjectured by Stanley and Wilf
around 1980; Klazar (2000) reduced it to the Füredi–Hajnal conjecture, which Marcus and Tardos
proved in 2004). Here `D = 16^{2c}` with `c = 2k⁵ C(k², k)` from `MarcusTardos.lean`.

A permutation `τ` of `[n]` contains `σ` when its permutation matrix `{(i, τ i)}` contains the
matrix of `σ` (`MarcusTardos.Contains`): some positions `r₀ < … < r_{k-1}` carry values
`τ(rᵢ) = c_{σ i}` with `c` increasing, i.e. the values at those positions are in the relative
order `σ`.

* `GraphClassics.StanleyWilf.card_av_double`: `T(2N) ≤ T(N) · 16^{cN}`, `T(N)` the number of
  `N × N` matrices avoiding `σ` (Klazar's step).
* `GraphClassics.StanleyWilf.card_av_le`: `T(N) ≤ 2 · 16^{2cN}`.
* `GraphClassics.StanleyWilf.stanley_wilf`: the number of `σ`-avoiding permutations of `[n]` is at
  most `2 · (16^{2c})ⁿ`.
* `GraphClassics.StanleyWilf.reverse_example`, `perm_control`: the decreasing permutation avoids
  the pattern `12`, and the identity permutation of `[2]` contains it.

## Proof

Each avoiding `2N × 2N` matrix `A` contracts (2 × 2 blocks) to an avoiding `N × N` matrix `B`
with at most `cN` ones, and `A` is a subset of the blow-up of `B`, which has at most `4|B|`
cells. So `T(2N) ≤ ∑_B 2^{4|B|} ≤ T(N) 16^{cN}`. Iterating from `T(1) ≤ 2` along powers of two
and using monotonicity of `T` gives the bound; permutation matrices are injective in `τ`.
-/

open Finset GraphClassics.MarcusTardos

namespace GraphClassics.StanleyWilf

variable {k : ℕ}

/-- The `N × N` matrices avoiding `σ`. -/
noncomputable def av (σ : Equiv.Perm (Fin k)) (N : ℕ) : Finset (Finset (ℕ × ℕ)) := by
  classical
  exact (range N ×ˢ range N).powerset.filter fun A => ¬ Contains σ A

theorem mem_av {σ : Equiv.Perm (Fin k)} {N : ℕ} {A : Finset (ℕ × ℕ)} :
    A ∈ av σ N ↔ (∀ p ∈ A, p.1 < N ∧ p.2 < N) ∧ ¬ Contains σ A := by
  classical
  simp only [av, mem_filter, mem_powerset]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨fun p hp => by simpa using h1 hp, h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨fun p hp => by simpa using h1 p hp, h2⟩

theorem av_mono (σ : Equiv.Perm (Fin k)) {N N' : ℕ} (h : N ≤ N') : av σ N ⊆ av σ N' := by
  intro A hA
  rw [mem_av] at hA ⊢
  exact ⟨fun p hp => ⟨(hA.1 p hp).1.trans_le h, (hA.1 p hp).2.trans_le h⟩, hA.2⟩

/-- The blow-up of `B`: the four cells of each `2 × 2` block of `B`. -/
def blowup (B : Finset (ℕ × ℕ)) : Finset (ℕ × ℕ) :=
  B.biUnion fun b => {(2 * b.1, 2 * b.2), (2 * b.1 + 1, 2 * b.2), (2 * b.1, 2 * b.2 + 1),
    (2 * b.1 + 1, 2 * b.2 + 1)}

theorem card_blowup_le (B : Finset (ℕ × ℕ)) : #(blowup B) ≤ 4 * #B := by
  calc #(blowup B) ≤ ∑ b ∈ B, #({(2 * b.1, 2 * b.2), (2 * b.1 + 1, 2 * b.2), (2 * b.1, 2 * b.2 + 1),
        (2 * b.1 + 1, 2 * b.2 + 1)} : Finset (ℕ × ℕ)) := card_biUnion_le
    _ ≤ ∑ _b ∈ B, 4 := sum_le_sum fun b _ => card_le_four
    _ = 4 * #B := by rw [sum_const, smul_eq_mul, mul_comm]

theorem subset_blowup (A : Finset (ℕ × ℕ)) : A ⊆ blowup (contract 2 A) := by
  intro p hp
  simp only [blowup, mem_biUnion]
  refine ⟨(p.1 / 2, p.2 / 2), mem_image_of_mem _ hp, ?_⟩
  have h1 := Nat.div_add_mod p.1 2
  have h2 := Nat.div_add_mod p.2 2
  have h3 := Nat.mod_lt p.1 (show 0 < 2 by norm_num)
  have h4 := Nat.mod_lt p.2 (show 0 < 2 by norm_num)
  obtain ⟨a, b⟩ := p
  simp only [mem_insert, mem_singleton, Prod.mk.injEq] at h1 h2 ⊢
  omega

/-- **Klazar's step.** `T(2N) ≤ T(N) · 16^{cN}`. -/
theorem card_av_double (σ : Equiv.Perm (Fin k)) (hk : 2 ≤ k) (N : ℕ) :
    #(av σ (2 * N)) ≤ #(av σ N) * 16 ^ (2 * k ^ 5 * (k ^ 2).choose k * N) := by
  classical
  set c := 2 * k ^ 5 * (k ^ 2).choose k
  have hsub : av σ (2 * N) ⊆ (av σ N).biUnion fun B => (blowup B).powerset := by
    intro A hA
    rw [mem_av] at hA
    simp only [mem_biUnion, mem_powerset]
    refine ⟨contract 2 A, ?_, subset_blowup A⟩
    rw [mem_av]
    exact ⟨contract_grid (by norm_num) le_rfl hA.1, fun h => hA.2 (contains_of_contract 2 h)⟩
  calc #(av σ (2 * N)) ≤ #((av σ N).biUnion fun B => (blowup B).powerset) := card_le_card hsub
    _ ≤ ∑ B ∈ av σ N, #((blowup B).powerset) := card_biUnion_le
    _ ≤ ∑ _B ∈ av σ N, 16 ^ (c * N) := by
        refine sum_le_sum fun B hB => ?_
        rw [mem_av] at hB
        have hB' : #B ≤ c * N := marcus_tardos σ hk N B hB.2 hB.1
        rw [card_powerset]
        calc 2 ^ #(blowup B) ≤ 2 ^ (4 * (c * N)) :=
              Nat.pow_le_pow_right (by norm_num) ((card_blowup_le B).trans (by omega))
          _ = 16 ^ (c * N) := by rw [pow_mul]; norm_num
    _ = #(av σ N) * 16 ^ (c * N) := by rw [sum_const, smul_eq_mul]

theorem card_av_one (σ : Equiv.Perm (Fin k)) : #(av σ 1) ≤ 2 := by
  classical
  have : av σ 1 ⊆ ({(0, 0)} : Finset (ℕ × ℕ)).powerset := by
    intro A hA
    rw [mem_av] at hA
    rw [mem_powerset]
    intro p hp
    have := hA.1 p hp
    obtain ⟨a, b⟩ := p
    simp only [mem_singleton, Prod.mk.injEq]
    omega
  simpa using card_le_card this

theorem card_av_pow (σ : Equiv.Perm (Fin k)) (hk : 2 ≤ k) (j : ℕ) :
    #(av σ (2 ^ j)) ≤ 2 * 16 ^ (2 * k ^ 5 * (k ^ 2).choose k * 2 ^ j) := by
  set c := 2 * k ^ 5 * (k ^ 2).choose k
  induction j with
  | zero =>
    calc #(av σ (2 ^ 0)) ≤ 2 := by simpa using card_av_one σ
      _ ≤ 2 * 16 ^ (c * 2 ^ 0) := by
          have : 1 ≤ 16 ^ (c * 2 ^ 0) := Nat.one_le_pow _ _ (by norm_num)
          omega
  | succ j ih =>
    have h := card_av_double σ hk (2 ^ j)
    rw [← pow_succ'] at h
    calc #(av σ (2 ^ (j + 1))) ≤ #(av σ (2 ^ j)) * 16 ^ (c * 2 ^ j) := h
      _ ≤ 2 * 16 ^ (c * 2 ^ j) * 16 ^ (c * 2 ^ j) := Nat.mul_le_mul_right _ ih
      _ = 2 * 16 ^ (c * 2 ^ (j + 1)) := by rw [mul_assoc, ← pow_add]; ring_nf

/-- `T(N) ≤ 2 · 16^{2cN}`. -/
theorem card_av_le (σ : Equiv.Perm (Fin k)) (hk : 2 ≤ k) (N : ℕ) :
    #(av σ N) ≤ 2 * 16 ^ (2 * (2 * k ^ 5 * (k ^ 2).choose k) * N) := by
  set c := 2 * k ^ 5 * (k ^ 2).choose k
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · have : av σ 0 ⊆ av σ 1 := av_mono σ (by norm_num)
    calc #(av σ 0) ≤ 2 := (card_le_card this).trans (card_av_one σ)
      _ ≤ 2 * 16 ^ (2 * c * 0) := by simp
  set j := Nat.log 2 N
  have h1 : N < 2 ^ (j + 1) := Nat.lt_pow_succ_log_self (by norm_num) N
  have h2 : 2 ^ j ≤ N := Nat.pow_log_le_self 2 hN.ne'
  have h3 : 2 ^ (j + 1) ≤ 2 * N := by rw [pow_succ]; omega
  calc #(av σ N) ≤ #(av σ (2 ^ (j + 1))) := card_le_card (av_mono σ h1.le)
    _ ≤ 2 * 16 ^ (c * 2 ^ (j + 1)) := card_av_pow σ hk (j + 1)
    _ ≤ 2 * 16 ^ (2 * c * N) := by
        refine Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) ?_)
        calc c * 2 ^ (j + 1) ≤ c * (2 * N) := Nat.mul_le_mul_left _ h3
          _ = 2 * c * N := by ring

/-- The permutation matrix of `τ`. -/
def permMatrix {n : ℕ} (τ : Equiv.Perm (Fin n)) : Finset (ℕ × ℕ) :=
  univ.image fun i : Fin n => ((i : ℕ), (τ i : ℕ))

theorem permMatrix_injective (n : ℕ) : Function.Injective (permMatrix (n := n)) := by
  intro τ τ' h
  ext i
  have : ((i : ℕ), (τ i : ℕ)) ∈ permMatrix τ' := h ▸ mem_image_of_mem _ (mem_univ i)
  obtain ⟨j, -, e⟩ := mem_image.mp this
  simp only [Prod.mk.injEq] at e
  rw [Fin.ext e.1] at e
  exact e.2.symm

open Classical in
/-- **The Stanley–Wilf conjecture** (Marcus–Tardos 2004 with Klazar 2000): for `k ≥ 2` there are at
most `2 · (16^{2c})ⁿ` permutations of `[n]` avoiding `σ`, `c = 2k⁵ C(k², k)`. -/
theorem stanley_wilf (σ : Equiv.Perm (Fin k)) (hk : 2 ≤ k) (n : ℕ) :
    #(univ.filter fun τ : Equiv.Perm (Fin n) => ¬ Contains σ (permMatrix τ)) ≤
      2 * (16 ^ (2 * (2 * k ^ 5 * (k ^ 2).choose k))) ^ n := by
  classical
  rw [← pow_mul]
  refine le_trans ?_ (card_av_le σ hk n)
  refine card_le_card_of_injOn permMatrix (fun τ hτ => ?_) (permMatrix_injective n).injOn
  rw [mem_coe, mem_av]
  refine ⟨fun p hp => ?_, (mem_filter.mp hτ).2⟩
  obtain ⟨i, -, rfl⟩ := mem_image.mp hp
  exact ⟨i.2, (τ i).2⟩

/-- Example: the decreasing permutation avoids the pattern `12`. -/
theorem reverse_example (n : ℕ) :
    ¬ Contains (1 : Equiv.Perm (Fin 2)) (permMatrix (Fin.revPerm : Equiv.Perm (Fin n))) := by
  rintro ⟨r, c, hr, hc, h⟩
  obtain ⟨a, -, e0⟩ := mem_image.mp (h 0)
  obtain ⟨b, -, e1⟩ := mem_image.mp (h 1)
  simp only [Equiv.Perm.coe_one, id, Prod.mk.injEq, Fin.revPerm_apply, Fin.val_rev] at e0 e1
  have h1 := hr (show (0 : Fin 2) < 1 by decide)
  have h2 := hc (show (0 : Fin 2) < 1 by decide)
  have := a.2; have := b.2
  omega

/-- Control: the identity permutation of `[2]` contains the pattern `12`. -/
theorem perm_control :
    Contains (1 : Equiv.Perm (Fin 2)) (permMatrix (1 : Equiv.Perm (Fin 2))) :=
  ⟨fun i => i, fun i => i, fun _ _ h => h, fun _ _ h => h,
    fun i => mem_image.mpr ⟨i, mem_univ _, rfl⟩⟩

end GraphClassics.StanleyWilf
