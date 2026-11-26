import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# The Marcus–Tardos theorem (Füredi–Hajnal conjecture)

A 0-1 matrix that avoids a fixed `k × k` permutation matrix `P` has only linearly many ones: an
`N × N` matrix avoiding `P` has at most `2 k⁵ C(k², k) N` ones (Marcus and Tardos 2004, with the
constant `2 k⁴ C(k², k)`; the extra factor `k` here keeps the arithmetic simple). Klazar showed
this implies the Stanley–Wilf conjecture; that reduction is not formalized here.

A matrix is a finite set `A` of positions `(row, column)` in `ℕ × ℕ`. It *contains* the
permutation `σ` if there are rows `r₀ < … < r_{k-1}` and columns `c₀ < … < c_{k-1}` with
`(rᵢ, c_{σ i}) ∈ A` for every `i`.

* `GraphClassics.MarcusTardos.contains_of_contract`: if the block contraction of `A` contains `σ`,
  so does `A`.
* `GraphClassics.MarcusTardos.contains_swap`: transposing swaps `σ` and `σ⁻¹`.
* `GraphClassics.MarcusTardos.card_tall_le`: in one row of `m × m` blocks, an avoiding matrix has at
  most `(k - 1) C(m, k)` blocks with `k` or more nonzero rows.
* `GraphClassics.MarcusTardos.card_le_contract`: the one-step recursion.
* `GraphClassics.MarcusTardos.marcus_tardos`: the linear bound.
* `GraphClassics.MarcusTardos.identity_example`, `contains_control`: the anti-diagonal of size `N`
  avoids the `2 × 2` identity pattern, and the `2 × 2` all-ones matrix does not avoid it.

## Proof

Cut the grid into `m × m` blocks, `m = k²`, and contract each nonzero block to one entry; the
contraction still avoids `P`, so it has at most `f(⌈N/m⌉)` ones. A block with fewer than `k`
nonzero rows and fewer than `k` nonzero columns has at most `(k-1)²` ones. A block row with
more than `(k-1) C(m, k)` blocks having `k` nonzero rows has `k` of them sharing the same `k`
nonzero rows, and those `k` blocks contain `P`; the same for block columns. So
`f(N) ≤ (k-1)² f(⌈N/m⌉) + 2 m² (k-1) C(m,k) ⌈N/m⌉`, and induction gives the linear bound.
-/

open Finset

namespace GraphClassics.MarcusTardos

variable {k : ℕ}

/-- `A` contains the permutation matrix of `σ`. -/
def Contains (σ : Equiv.Perm (Fin k)) (A : Finset (ℕ × ℕ)) : Prop :=
  ∃ r c : Fin k → ℕ, StrictMono r ∧ StrictMono c ∧ ∀ i, (r i, c (σ i)) ∈ A

/-- The contraction of `A` to `m × m` blocks. -/
def contract (m : ℕ) (A : Finset (ℕ × ℕ)) : Finset (ℕ × ℕ) :=
  A.image fun p => (p.1 / m, p.2 / m)

theorem contains_of_contract {σ : Equiv.Perm (Fin k)} {A : Finset (ℕ × ℕ)} (m : ℕ)
    (h : Contains σ (contract m A)) : Contains σ A := by
  obtain ⟨r', c', hr', hc', h⟩ := h
  have hp : ∀ i, ∃ p ∈ A, p.1 / m = r' i ∧ p.2 / m = c' (σ i) := by
    intro i
    obtain ⟨p, hp, e⟩ := mem_image.mp (h i)
    exact ⟨p, hp, (Prod.ext_iff.mp e).1, (Prod.ext_iff.mp e).2⟩
  choose p hpA hp1 hp2 using hp
  refine ⟨fun i => (p i).1, fun j => (p (σ.symm j)).2, fun i j hij => ?_, fun i j hij => ?_,
    fun i => ?_⟩
  · exact Nat.lt_of_div_lt_div (c := m) (by rw [hp1, hp1]; exact hr' hij)
  · refine Nat.lt_of_div_lt_div (c := m) ?_
    rw [hp2, hp2, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    exact hc' hij
  · simp only [Equiv.symm_apply_apply]
    exact hpA i

theorem contains_swap {σ : Equiv.Perm (Fin k)} {A : Finset (ℕ × ℕ)} (h : Contains σ A) :
    Contains σ.symm (A.image Prod.swap) := by
  obtain ⟨r, c, hr, hc, h⟩ := h
  refine ⟨c, r, hc, hr, fun j => ?_⟩
  have := h (σ.symm j)
  rw [Equiv.apply_symm_apply] at this
  exact mem_image.mpr ⟨_, this, rfl⟩

/-- The entries of `A` in block `(R, J)`. -/
def block (m : ℕ) (A : Finset (ℕ × ℕ)) (R J : ℕ) : Finset (ℕ × ℕ) :=
  A.filter fun p => p.1 / m = R ∧ p.2 / m = J

/-- The nonzero rows of a block, relative to the block. -/
def rowsOf (m : ℕ) (A : Finset (ℕ × ℕ)) (R J : ℕ) : Finset ℕ :=
  (block m A R J).image fun p => p.1 % m

/-- The nonzero columns of a block, relative to the block. -/
def colsOf (m : ℕ) (A : Finset (ℕ × ℕ)) (R J : ℕ) : Finset ℕ :=
  (block m A R J).image fun p => p.2 % m

theorem rowsOf_subset (m : ℕ) (hm : 0 < m) (A : Finset (ℕ × ℕ)) (R J : ℕ) :
    rowsOf m A R J ⊆ range m := by
  intro x hx
  obtain ⟨p, -, rfl⟩ := mem_image.mp hx
  exact mem_range.mpr (Nat.mod_lt _ hm)

theorem colsOf_eq_rowsOf_swap (m : ℕ) (A : Finset (ℕ × ℕ)) (R J : ℕ) :
    colsOf m A R J = rowsOf m (A.image Prod.swap) J R := by
  ext x
  simp only [colsOf, rowsOf, block, mem_image, mem_filter, Prod.exists]
  constructor
  · rintro ⟨a, b, ⟨hab, h1, h2⟩, rfl⟩
    exact ⟨b, a, ⟨⟨a, b, hab, rfl⟩, h2, h1⟩, rfl⟩
  · aesop

/-- **Tall blocks.** If `A` avoids `σ`, a block row `R` has at most `(k - 1) C(m, k)` blocks
`(R, J)`, `J < M`, with at least `k` nonzero rows. -/
theorem card_tall_le {σ : Equiv.Perm (Fin k)} {A : Finset (ℕ × ℕ)} (hA : ¬ Contains σ A)
    (m : ℕ) (hm : 0 < m) (R M : ℕ) :
    #((range M).filter fun J => k ≤ #(rowsOf m A R J)) ≤ (k - 1) * m.choose k := by
  classical
  set F := (range M).filter fun J => k ≤ #(rowsOf m A R J)
  by_contra hlt
  push Not at hlt
  have hT : ∀ J ∈ F, ∃ T ⊆ rowsOf m A R J, #T = k := fun J hJ =>
    exists_subset_card_eq (mem_filter.mp hJ).2
  choose! T hTsub hTcard using hT
  have hmaps : ∀ J ∈ F, T J ∈ (range m).powersetCard k := fun J hJ =>
    mem_powersetCard.mpr ⟨(hTsub J hJ).trans (rowsOf_subset m hm A R J), hTcard J hJ⟩
  have hcard : #((range m).powersetCard k) * (k - 1) < #F := by
    rw [card_powersetCard, card_range, mul_comm]; exact hlt
  obtain ⟨S, hS, hfib⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to hmaps hcard
  have hk : k ≤ #{J ∈ F | T J = S} := by omega
  obtain ⟨G, hGsub, hGcard⟩ := exists_subset_card_eq hk
  have hScard : #S = k := (mem_powersetCard.mp hS).2
  let Jf := G.orderEmbOfFin hGcard
  let t := S.orderEmbOfFin hScard
  have hJG : ∀ j, Jf j ∈ F ∧ T (Jf j) = S := fun j =>
    mem_filter.mp (hGsub (G.orderEmbOfFin_mem hGcard j))
  have hentry : ∀ j : Fin k, ∃ p ∈ block m A R (Jf j), p.1 % m = t (σ.symm j) := by
    intro j
    have h1 : t (σ.symm j) ∈ S := S.orderEmbOfFin_mem hScard _
    rw [← (hJG j).2] at h1
    obtain ⟨p, hp, e⟩ := mem_image.mp (hTsub _ (hJG j).1 h1)
    exact ⟨p, hp, e⟩
  choose p hpB hpr using hentry
  apply hA
  refine ⟨fun i => R * m + t i, fun j => (p j).2, fun i i' hii' => ?_, fun j j' hjj' => ?_,
    fun i => ?_⟩
  · have := t.strictMono hii'
    simp only; omega
  · have h1 := (mem_filter.mp (hpB j)).2.2
    have h2 := (mem_filter.mp (hpB j')).2.2
    exact Nat.lt_of_div_lt_div (c := m) (by rw [h1, h2]; exact Jf.strictMono hjj')
  · have hpB' := mem_filter.mp (hpB (σ i))
    have hrow : (p (σ i)).1 = R * m + t i := by
      have e1 := hpB'.2.1
      have e2 := hpr (σ i)
      rw [Equiv.symm_apply_apply] at e2
      have := Nat.div_add_mod (p (σ i)).1 m
      rw [e1, e2] at this
      rw [← this, mul_comm]
    have : ((R * m + t i), (p (σ i)).2) = p (σ i) := Prod.ext hrow.symm rfl
    simp only
    rw [this]
    exact hpB'.1

theorem swap_swap (A : Finset (ℕ × ℕ)) : (A.image Prod.swap).image Prod.swap = A := by
  rw [image_image]; simp

theorem not_contains_swap {σ : Equiv.Perm (Fin k)} {A : Finset (ℕ × ℕ)} (hA : ¬ Contains σ A) :
    ¬ Contains σ.symm (A.image Prod.swap) := fun h => by
  have := contains_swap h
  rw [swap_swap, Equiv.symm_symm] at this
  exact hA this

theorem card_block_le (m : ℕ) (A : Finset (ℕ × ℕ)) (R J : ℕ) :
    #(block m A R J) ≤ #(rowsOf m A R J) * #(colsOf m A R J) := by
  rw [← card_product]
  refine card_le_card_of_injOn (fun p => (p.1 % m, p.2 % m)) (fun p hp => ?_) ?_
  · exact mem_product.mpr ⟨mem_image_of_mem _ hp, mem_image_of_mem _ hp⟩
  · intro p hp q hq e
    have hp' := (mem_filter.mp hp).2
    have hq' := (mem_filter.mp hq).2
    simp only [Prod.mk.injEq] at e
    have h1 := Nat.div_add_mod p.1 m
    have h2 := Nat.div_add_mod q.1 m
    have h3 := Nat.div_add_mod p.2 m
    have h4 := Nat.div_add_mod q.2 m
    rw [hp'.1, e.1] at h1; rw [hq'.1] at h2
    rw [hp'.2, e.2] at h3; rw [hq'.2] at h4
    exact Prod.ext (h1.symm.trans h2) (h3.symm.trans h4)

theorem card_block_le_bound (m : ℕ) (hm : 0 < m) (A : Finset (ℕ × ℕ)) (R J : ℕ) :
    #(block m A R J) ≤ (k - 1) ^ 2 + (if k ≤ #(rowsOf m A R J) then m ^ 2 else 0) +
      (if k ≤ #(colsOf m A R J) then m ^ 2 else 0) := by
  have hb := card_block_le m A R J
  have hr : #(rowsOf m A R J) ≤ m := (card_le_card (rowsOf_subset m hm A R J)).trans (by simp)
  have hc : #(colsOf m A R J) ≤ m := by
    rw [colsOf_eq_rowsOf_swap]
    exact (card_le_card (rowsOf_subset m hm _ J R)).trans (by simp)
  split_ifs with h1 h2 h2
  · nlinarith [Nat.mul_le_mul hr hc]
  · nlinarith [Nat.mul_le_mul hr hc]
  · nlinarith [Nat.mul_le_mul hr hc]
  · have : #(rowsOf m A R J) * #(colsOf m A R J) ≤ (k - 1) * (k - 1) :=
      Nat.mul_le_mul (by omega) (by omega)
    nlinarith

/-- **One step.** If `A` avoids `σ` and lies in `[N]²` with `N ≤ m M`, then
`|A| ≤ (k-1)² |contract m A| + 2 m² (k-1) C(m,k) M`. -/
theorem card_le_contract {σ : Equiv.Perm (Fin k)} {A : Finset (ℕ × ℕ)} (hA : ¬ Contains σ A)
    (m : ℕ) (hm : 0 < m) (N M : ℕ) (hN : N ≤ m * M) (hgrid : ∀ p ∈ A, p.1 < N ∧ p.2 < N) :
    #A ≤ (k - 1) ^ 2 * #(contract m A) + 2 * m ^ 2 * ((k - 1) * m.choose k * M) := by
  classical
  set A' := contract m A
  have hgrid' : A' ⊆ range M ×ˢ range M := by
    intro b hb
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hb
    have := hgrid p hp
    simp only [mem_product, mem_range]
    constructor <;> refine (Nat.div_lt_iff_lt_mul hm).mpr ?_ <;> nlinarith
  have hsum : #A = ∑ b ∈ A', #(block m A b.1 b.2) := by
    rw [card_eq_sum_card_fiberwise (f := fun p => (p.1 / m, p.2 / m)) (t := A')
      (fun p hp => mem_image_of_mem _ hp)]
    refine sum_congr rfl fun b _ => congrArg card ?_
    ext p
    simp only [block, mem_filter, Prod.ext_iff]
  have hstep : #A ≤ ∑ b ∈ A', ((k - 1) ^ 2 + (if k ≤ #(rowsOf m A b.1 b.2) then m ^ 2 else 0) +
      (if k ≤ #(colsOf m A b.1 b.2) then m ^ 2 else 0)) := by
    rw [hsum]; exact sum_le_sum fun b _ => card_block_le_bound m hm A b.1 b.2
  rw [sum_add_distrib, sum_add_distrib, sum_const, smul_eq_mul, ← sum_filter, ← sum_filter,
    sum_const, sum_const, smul_eq_mul, smul_eq_mul] at hstep
  -- tall blocks
  have htall : #(A'.filter fun b => k ≤ #(rowsOf m A b.1 b.2)) ≤ M * ((k - 1) * m.choose k) := by
    calc #(A'.filter fun b => k ≤ #(rowsOf m A b.1 b.2))
        ≤ #((range M ×ˢ range M).filter fun b => k ≤ #(rowsOf m A b.1 b.2)) :=
          card_le_card (filter_subset_filter _ hgrid')
      _ = ∑ R ∈ range M, #((range M).filter fun J => k ≤ #(rowsOf m A R J)) := by
          rw [card_filter, sum_product]; simp only [card_filter]
      _ ≤ ∑ _R ∈ range M, (k - 1) * m.choose k := sum_le_sum fun R _ => card_tall_le hA m hm R M
      _ = M * ((k - 1) * m.choose k) := by simp
  -- wide blocks
  have hwide : #(A'.filter fun b => k ≤ #(colsOf m A b.1 b.2)) ≤ M * ((k - 1) * m.choose k) := by
    calc #(A'.filter fun b => k ≤ #(colsOf m A b.1 b.2))
        ≤ #((range M ×ˢ range M).filter fun b => k ≤ #(colsOf m A b.1 b.2)) :=
          card_le_card (filter_subset_filter _ hgrid')
      _ = ∑ J ∈ range M, #((range M).filter fun R =>
            k ≤ #(rowsOf m (A.image Prod.swap) J R)) := by
          rw [card_filter, sum_product_right]; simp only [card_filter, colsOf_eq_rowsOf_swap]
      _ ≤ ∑ _J ∈ range M, (k - 1) * m.choose k :=
          sum_le_sum fun J _ => card_tall_le (not_contains_swap hA) m hm J M
      _ = M * ((k - 1) * m.choose k) := by simp
  have e1 := Nat.mul_le_mul_right (m ^ 2) htall
  have e2 := Nat.mul_le_mul_right (m ^ 2) hwide
  nlinarith

theorem contract_grid {A : Finset (ℕ × ℕ)} {m N M : ℕ} (hm : 0 < m) (hN : N ≤ m * M)
    (hgrid : ∀ p ∈ A, p.1 < N ∧ p.2 < N) : ∀ b ∈ contract m A, b.1 < M ∧ b.2 < M := by
  intro b hb
  obtain ⟨p, hp, rfl⟩ := mem_image.mp hb
  have := hgrid p hp
  constructor <;> refine (Nat.div_lt_iff_lt_mul hm).mpr ?_ <;> nlinarith

/-- **Marcus–Tardos (2004).** For `k ≥ 2`, an `N × N` matrix avoiding a `k × k` permutation
matrix has at most `2 k⁵ C(k², k) N` ones. -/
theorem marcus_tardos (σ : Equiv.Perm (Fin k)) (hk : 2 ≤ k) (N : ℕ) (A : Finset (ℕ × ℕ))
    (hA : ¬ Contains σ A) (hgrid : ∀ p ∈ A, p.1 < N ∧ p.2 < N) :
    #A ≤ 2 * k ^ 5 * (k ^ 2).choose k * N := by
  induction N using Nat.strong_induction_on generalizing A with
  | _ N ih =>
  set C := (k ^ 2).choose k
  have hC : 1 ≤ C := Nat.choose_pos (by nlinarith)
  by_cases hsmall : N < k ^ 4
  · have hA2 : #A ≤ N * N := by
      calc #A ≤ #(range N ×ˢ range N) := card_le_card fun p hp => by
              simp only [mem_product, mem_range]; exact hgrid p hp
        _ = N * N := by simp
    have h1 : N * N ≤ k ^ 4 * N := Nat.mul_le_mul_right N hsmall.le
    have h2 : k ^ 4 ≤ 2 * k ^ 5 * C := by
      have : k ^ 4 ≤ k ^ 5 := Nat.pow_le_pow_right (by omega) (by omega)
      nlinarith
    calc #A ≤ k ^ 4 * N := hA2.trans h1
      _ ≤ 2 * k ^ 5 * C * N := Nat.mul_le_mul_right N h2
  · push Not at hsmall
    set m := k ^ 2 with hmdef
    have hm : 0 < m := by positivity
    set M := N / m + 1
    have hNM : N < m * M := Nat.lt_mul_div_succ N hm
    have hMN : m * (N / m) ≤ N := Nat.mul_div_le N m
    have hm4 : 4 ≤ m := by nlinarith
    have hk4 : 16 ≤ k ^ 4 := by
      have : k ^ 4 = m * m := by rw [hmdef]; ring
      nlinarith
    have hMlt : M < N := by
      have : 4 * (N / m) ≤ N := le_trans (Nat.mul_le_mul_right _ hm4) hMN
      omega
    have hMge : k ^ 2 ≤ N / m := by
      rw [Nat.le_div_iff_mul_le hm]
      have : k ^ 2 * m = k ^ 4 := by rw [hmdef]; ring
      omega
    have hA' : ¬ Contains σ (contract m A) := fun h => hA (contains_of_contract m h)
    have hih := ih M hMlt (contract m A) hA' (contract_grid hm hNM.le hgrid)
    have hstep := card_le_contract hA m hm N M hNM.le hgrid
    obtain ⟨e, rfl⟩ : ∃ e, k = e + 1 := ⟨k - 1, by omega⟩
    simp only [Nat.add_sub_cancel] at hstep
    set X := #A
    set Y := #(contract m A)
    have hmsq : m ^ 2 = (e + 1) ^ 4 := by rw [hmdef]; ring
    have hwide : 2 * m ^ 2 * (e * C * M) ≤ 2 * (e + 1) ^ 5 * C * M := by
      rw [hmsq]
      have : (e + 1) ^ 4 * e ≤ (e + 1) ^ 5 := by
        have : e ≤ e + 1 := by omega
        calc (e + 1) ^ 4 * e ≤ (e + 1) ^ 4 * (e + 1) := Nat.mul_le_mul_left _ this
          _ = (e + 1) ^ 5 := by ring
      calc 2 * (e + 1) ^ 4 * (e * C * M) = 2 * ((e + 1) ^ 4 * e) * C * M := by ring
        _ ≤ 2 * (e + 1) ^ 5 * C * M :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ this))
    set c := 2 * (e + 1) ^ 5 * C
    have hX : X ≤ c * ((e ^ 2 + 1) * M) := by
      have : e ^ 2 * Y ≤ e ^ 2 * (c * M) := Nat.mul_le_mul_left _ hih
      calc X ≤ e ^ 2 * Y + 2 * m ^ 2 * (e * C * M) := hstep
        _ ≤ e ^ 2 * (c * M) + c * M := Nat.add_le_add this hwide
        _ = c * ((e ^ 2 + 1) * M) := by ring
    have hEM : (e ^ 2 + 1) * M ≤ N := by
      have he : 1 ≤ e := by omega
      have h1 : m * M ≤ N + m := by
        have : m * M = m * (N / m) + m := by ring
        omega
      have h2 : m = e ^ 2 + 2 * e + 1 := by rw [hmdef]; ring
      have h3 : m ≤ N / m := hMge
      have h4 : 2 * m ≤ 2 * e * M := by
        have h6 : M ≤ e * M := Nat.le_mul_of_pos_left M he
        have h7 : 2 * e * M = 2 * (e * M) := by ring
        omega
      have h5 : (e ^ 2 + 1) * M + 2 * e * M = m * M := by rw [h2]; ring
      omega
    calc X ≤ c * ((e ^ 2 + 1) * M) := hX
      _ ≤ c * N := Nat.mul_le_mul_left _ hEM

/-- The anti-diagonal of the `N × N` grid. -/
def antidiag (N : ℕ) : Finset (ℕ × ℕ) := (range N).image fun i => (i, N - 1 - i)

/-- Example: the anti-diagonal has `N` ones and avoids the `2 × 2` identity pattern, so linear
growth does occur. -/
theorem identity_example (N : ℕ) :
    ¬ Contains (1 : Equiv.Perm (Fin 2)) (antidiag N) ∧ #(antidiag N) = N := by
  refine ⟨?_, ?_⟩
  · rintro ⟨r, c, hr, hc, h⟩
    obtain ⟨a, ha, e0⟩ := mem_image.mp (h 0)
    obtain ⟨b, hb, e1⟩ := mem_image.mp (h 1)
    simp only [Equiv.Perm.coe_one, id, Prod.mk.injEq] at e0 e1
    have h1 := hr (show (0 : Fin 2) < 1 by decide)
    have h2 := hc (show (0 : Fin 2) < 1 by decide)
    rw [mem_range] at ha hb
    omega
  · rw [antidiag, card_image_of_injective _ fun i j h => (Prod.mk.injEq _ _ _ _ ▸ h).1, card_range]

/-- Control: the `2 × 2` all-ones matrix contains the `2 × 2` identity pattern. -/
theorem contains_control :
    Contains (1 : Equiv.Perm (Fin 2)) ({0, 1} ×ˢ {0, 1}) :=
  ⟨fun i => i, fun i => i, fun _ _ h => h, fun _ _ h => h, fun i => by fin_cases i <;> decide⟩

end GraphClassics.MarcusTardos
