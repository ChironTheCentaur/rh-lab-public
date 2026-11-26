import Mathlib

/-!
# Rodgers–Tao, Lemma 3.2: the particle identities

B. Rodgers and T. Tao, "The de Bruijn–Newman constant is non-negative", Forum Math. Pi 8 (2020) e6
(arXiv:1801.05914), Section 3, Lemma `ident`. For `Λ < t ≤ 0` the zeros `x_j(t)` of `H_t` move by
`∂_t x_k = 2 ∑'_{j ≠ k} 1/(x_k − x_j)` (Theorem `dynam`, from Csordas–Smith–Varga). The lemma
records what that law does to a finite subsystem `K` of particles: the gap law (i), the energy
identity (iii), the virial identity (iv) and the Hamiltonian identity (v).

Here the law is taken in a form that needs no infinite series: on `K`,
`∂_t x_k = 2 ∑_{j ∈ K, j ≠ k} 1/(x_k − x_j) + e k`, where `e k` is whatever the rest of the system
contributes (the "environment"; in the paper `e k = 2 ∑_{j ∉ K} 1/(x_k − x_j)`). Every identity is
then exact, with its cross term written through `e`; `hasSum_cross` turns that cross term into the
paper's series. For a closed system (`e = 0`) the cross terms vanish.

The algebra rests on three symmetrisation identities over ordered tuples of distinct indices
(`sum_triple_inv`, `sum_triple_sq`, `sum_quad_inv`, `sum_triple_energy`).
-/

open Finset

namespace DbnConverse.RodgersTao

variable {ι : Type*} [DecidableEq ι]

/-! ### Ordered tuples of distinct indices -/

/-- Ordered triples of distinct elements of `K`. -/
def triples (K : Finset ι) : Finset (ι × ι × ι) :=
  (K ×ˢ K ×ˢ K).filter fun p => p.1 ≠ p.2.1 ∧ p.1 ≠ p.2.2 ∧ p.2.1 ≠ p.2.2

/-- Ordered quadruples of distinct elements of `K`. -/
def quads (K : Finset ι) : Finset (ι × ι × ι × ι) :=
  (K ×ˢ K ×ˢ K ×ˢ K).filter fun p => p.1 ≠ p.2.1 ∧ p.1 ≠ p.2.2.1 ∧ p.1 ≠ p.2.2.2 ∧
    p.2.1 ≠ p.2.2.1 ∧ p.2.1 ≠ p.2.2.2 ∧ p.2.2.1 ≠ p.2.2.2

lemma mem_triples {K : Finset ι} {p : ι × ι × ι} :
    p ∈ triples K ↔ p.1 ∈ K ∧ p.2.1 ∈ K ∧ p.2.2 ∈ K ∧
      p.1 ≠ p.2.1 ∧ p.1 ≠ p.2.2 ∧ p.2.1 ≠ p.2.2 := by
  simp only [triples, mem_filter, mem_product]; tauto

lemma mem_quads {K : Finset ι} {p : ι × ι × ι × ι} :
    p ∈ quads K ↔ p.1 ∈ K ∧ p.2.1 ∈ K ∧ p.2.2.1 ∈ K ∧ p.2.2.2 ∈ K ∧
      p.1 ≠ p.2.1 ∧ p.1 ≠ p.2.2.1 ∧ p.1 ≠ p.2.2.2 ∧
      p.2.1 ≠ p.2.2.1 ∧ p.2.1 ≠ p.2.2.2 ∧ p.2.2.1 ≠ p.2.2.2 := by
  simp only [quads, mem_filter, mem_product]; tauto

/-- A nested sum over distinct `k, k', k''` is a sum over `triples K`. -/
lemma sum3_eq {M : Type*} [AddCommMonoid M] (K : Finset ι) (f : ι → ι → ι → M) :
    ∑ k ∈ K, ∑ k' ∈ K.erase k, ∑ k'' ∈ (K.erase k).erase k', f k k' k'' =
      ∑ p ∈ triples K, f p.1 p.2.1 p.2.2 := by
  rw [sum_finset_product (triples K) K (fun k => ((K.erase k) ×ˢ (K.erase k)).filter
    fun q => q.1 ≠ q.2) ?_]
  rotate_left
  · intro p; simp only [mem_triples, mem_filter, mem_product, mem_erase]; grind
  refine sum_congr rfl fun k _ => ?_
  rw [sum_finset_product _ (K.erase k) (fun k' => (K.erase k).erase k') ?_]
  intro q; simp only [mem_filter, mem_product, mem_erase]; grind

/-- A nested sum over distinct `k, k', k'', k'''` is a sum over `quads K`. -/
lemma sum4_eq {M : Type*} [AddCommMonoid M] (K : Finset ι) (f : ι → ι → ι → ι → M) :
    ∑ k ∈ K, ∑ k' ∈ K.erase k, ∑ k'' ∈ (K.erase k).erase k',
      ∑ k''' ∈ ((K.erase k).erase k').erase k'', f k k' k'' k''' =
      ∑ p ∈ quads K, f p.1 p.2.1 p.2.2.1 p.2.2.2 := by
  rw [sum_finset_product (quads K) K (fun k => triples (K.erase k)) ?_]
  rotate_left
  · intro p; simp only [mem_quads, mem_triples, mem_erase]; grind
  refine sum_congr rfl fun k _ => ?_
  rw [sum3_eq (K.erase k) (f k)]

/-- Cyclic relabelling `(k, k', k'') ↦ (k', k'', k)` permutes `triples K`. -/
lemma sum_triples_cyc {M : Type*} [AddCommMonoid M] (K : Finset ι) (g : ι × ι × ι → M) :
    ∑ p ∈ triples K, g (p.2.1, p.2.2, p.1) = ∑ p ∈ triples K, g p := by
  refine sum_nbij' (fun p => (p.2.1, p.2.2, p.1)) (fun p => (p.2.2, p.1, p.2.1)) ?_ ?_ ?_ ?_ ?_
  · intro p hp; simp only [mem_triples] at *; grind
  · intro p hp; simp only [mem_triples] at *; grind
  · intro p _; rfl
  · intro p _; rfl
  · intro p _; rfl

/-- `(a, b, c, d) ↦ (a, c, b, d)` permutes `quads K`. -/
lemma sum_quads_swap23 {M : Type*} [AddCommMonoid M] (K : Finset ι) (g : ι × ι × ι × ι → M) :
    ∑ p ∈ quads K, g (p.1, p.2.2.1, p.2.1, p.2.2.2) = ∑ p ∈ quads K, g p := by
  refine sum_nbij' (fun p => (p.1, p.2.2.1, p.2.1, p.2.2.2))
    (fun p => (p.1, p.2.2.1, p.2.1, p.2.2.2)) ?_ ?_ ?_ ?_ ?_
  · intro p hp; simp only [mem_quads] at *; grind
  · intro p hp; simp only [mem_quads] at *; grind
  · intro p _; rfl
  · intro p _; rfl
  · intro p _; rfl

/-- `(a, b, c, d) ↦ (a, d, b, c)` permutes `quads K`. -/
lemma sum_quads_cyc234 {M : Type*} [AddCommMonoid M] (K : Finset ι) (g : ι × ι × ι × ι → M) :
    ∑ p ∈ quads K, g (p.1, p.2.2.2, p.2.1, p.2.2.1) = ∑ p ∈ quads K, g p := by
  refine sum_nbij' (fun p => (p.1, p.2.2.2, p.2.1, p.2.2.1))
    (fun p => (p.1, p.2.2.1, p.2.2.2, p.2.1)) ?_ ?_ ?_ ?_ ?_
  · intro p hp; simp only [mem_quads] at *; grind
  · intro p hp; simp only [mem_quads] at *; grind
  · intro p _; rfl
  · intro p _; rfl
  · intro p _; rfl

/-- Three times a triple sum is the sum of its cyclic symmetrisation. -/
lemma three_mul_sum_triples (K : Finset ι) (g : ι × ι × ι → ℝ) :
    3 * ∑ p ∈ triples K, g p = ∑ p ∈ triples K,
      (g p + g (p.2.1, p.2.2, p.1) + g (p.2.2, p.1, p.2.1)) := by
  rw [sum_add_distrib, sum_add_distrib, sum_triples_cyc K g]
  have h2 := sum_triples_cyc K (fun p => g (p.2.1, p.2.2, p.1))
  simp only at h2
  rw [h2, sum_triples_cyc K g]; ring

/-- The number of ordered triples of distinct elements of `K` is `n(n−1)(n−2)`. -/
lemma sum3_one (K : Finset ι) :
    ∑ k ∈ K, ∑ k' ∈ K.erase k, ∑ _k'' ∈ (K.erase k).erase k', (1 : ℝ) =
      (K.card : ℝ) * (K.card - 1) * (K.card - 2) := by
  have h : ∀ k ∈ K, ∑ k' ∈ K.erase k, ∑ _k'' ∈ (K.erase k).erase k', (1 : ℝ) =
      ((K.card : ℝ) - 1) * (K.card - 2) := by
    intro k hk
    have hc : (1 : ℕ) ≤ K.card := card_pos.mpr ⟨k, hk⟩
    have h' : ∀ k' ∈ K.erase k, ∑ _k'' ∈ (K.erase k).erase k', (1 : ℝ) = (K.card : ℝ) - 2 := by
      intro k' hk'
      rw [sum_const, card_erase_of_mem hk', card_erase_of_mem hk, nsmul_eq_mul, mul_one]
      have hc2 : (2 : ℕ) ≤ K.card := by
        have := card_erase_of_mem hk; have := card_pos.mpr ⟨k', hk'⟩; omega
      push_cast [Nat.sub_sub, hc2]; ring
    rw [sum_congr rfl h', sum_const, card_erase_of_mem hk, nsmul_eq_mul]
    push_cast [hc]; ring
  rw [sum_congr rfl h, sum_const, nsmul_eq_mul]; ring

/-! ### The symmetrisation identities -/

section Algebra

variable (K : Finset ι) (x : ι → ℝ)

lemma sub_ne_zero_of_injOn {K : Finset ι} {x : ι → ℝ} (hx : Set.InjOn x K) {a b : ι}
    (ha : a ∈ K) (hb : b ∈ K) (hab : a ≠ b) : x a - x b ≠ 0 :=
  sub_ne_zero.mpr fun h => hab (hx ha hb h)

/-- `∑_{k,k',k'' distinct} 1/((x_{k''} − x_k)(x_{k''} − x_{k'})) = 0` (proof of Lemma 3.2(v)). -/
theorem sum_triple_inv (hx : Set.InjOn x K) :
    ∑ k ∈ K, ∑ k' ∈ K.erase k, ∑ k'' ∈ (K.erase k).erase k',
      1 / ((x k'' - x k) * (x k'' - x k')) = 0 := by
  rw [sum3_eq]
  have h3 := three_mul_sum_triples K (fun p => 1 / ((x p.2.2 - x p.1) * (x p.2.2 - x p.2.1)))
  simp only at h3
  have hz : ∀ p ∈ triples K, 1 / ((x p.2.2 - x p.1) * (x p.2.2 - x p.2.1)) +
      1 / ((x p.1 - x p.2.1) * (x p.1 - x p.2.2)) + 1 / ((x p.2.1 - x p.2.2) * (x p.2.1 - x p.1))
      = 0 := by
    intro p hp
    obtain ⟨h1, h2, h3, h12, h13, h23⟩ := mem_triples.mp hp
    have a := sub_ne_zero_of_injOn hx h1 h2 h12
    have b := sub_ne_zero_of_injOn hx h1 h3 h13
    have c := sub_ne_zero_of_injOn hx h2 h3 h23
    have a' := sub_ne_zero_of_injOn hx h2 h1 (Ne.symm h12)
    have b' := sub_ne_zero_of_injOn hx h3 h1 (Ne.symm h13)
    have c' := sub_ne_zero_of_injOn hx h3 h2 (Ne.symm h23)
    field_simp
    ring
  rw [sum_congr rfl hz, sum_const_zero] at h3
  linarith

/-- `∑_{k,k',k'' distinct} (x_k − x_{k'})²/((x_{k''} − x_k)(x_{k''} − x_{k'})) = −n(n−1)(n−2)`
(proof of Lemma 3.2(iv)). -/
theorem sum_triple_sq (hx : Set.InjOn x K) :
    ∑ k ∈ K, ∑ k' ∈ K.erase k, ∑ k'' ∈ (K.erase k).erase k',
      (x k - x k') ^ 2 / ((x k'' - x k) * (x k'' - x k')) =
      -((K.card : ℝ) * (K.card - 1) * (K.card - 2)) := by
  rw [← sum3_one, sum3_eq, sum3_eq]
  have h3 := three_mul_sum_triples K
    (fun p => (x p.1 - x p.2.1) ^ 2 / ((x p.2.2 - x p.1) * (x p.2.2 - x p.2.1)))
  simp only at h3
  have hz : ∀ p ∈ triples K, (x p.1 - x p.2.1) ^ 2 / ((x p.2.2 - x p.1) * (x p.2.2 - x p.2.1)) +
      (x p.2.1 - x p.2.2) ^ 2 / ((x p.1 - x p.2.1) * (x p.1 - x p.2.2)) +
      (x p.2.2 - x p.1) ^ 2 / ((x p.2.1 - x p.2.2) * (x p.2.1 - x p.1)) = 3 * (-1) := by
    intro p hp
    obtain ⟨h1, h2, h3, h12, h13, h23⟩ := mem_triples.mp hp
    have a := sub_ne_zero_of_injOn hx h1 h2 h12
    have b := sub_ne_zero_of_injOn hx h1 h3 h13
    have c := sub_ne_zero_of_injOn hx h2 h3 h23
    have a' := sub_ne_zero_of_injOn hx h2 h1 (Ne.symm h12)
    have b' := sub_ne_zero_of_injOn hx h3 h1 (Ne.symm h13)
    have c' := sub_ne_zero_of_injOn hx h3 h2 (Ne.symm h23)
    field_simp
    ring
  rw [sum_congr rfl hz, ← mul_sum] at h3
  rw [← neg_one_mul (∑ p ∈ triples K, (1 : ℝ))]
  have : ∑ p ∈ triples K, (-1 : ℝ) = -1 * ∑ p ∈ triples K, (1 : ℝ) := by
    rw [mul_sum]; simp
  linarith

/-- The four-index sum `∑_{distinct} 1/((x_c − x_a)(x_c − x_b)(x_d − x_a)(x_d − x_b))` vanishes
(the Vandermonde step in the proof of Lemma 3.2(iii)). -/
theorem sum_quad_inv (hx : Set.InjOn x K) :
    ∑ k ∈ K, ∑ k' ∈ K.erase k, ∑ k'' ∈ (K.erase k).erase k',
      ∑ k''' ∈ ((K.erase k).erase k').erase k'',
        1 / ((x k'' - x k) * (x k'' - x k') * (x k''' - x k) * (x k''' - x k')) = 0 := by
  rw [sum4_eq]
  set g : ι × ι × ι × ι → ℝ := fun p =>
    1 / ((x p.2.2.1 - x p.1) * (x p.2.2.1 - x p.2.1) * (x p.2.2.2 - x p.1) * (x p.2.2.2 - x p.2.1))
    with hg
  have e1 := sum_quads_swap23 K g
  have e2 := sum_quads_cyc234 K g
  have hz : ∀ p ∈ quads K, g p + g (p.1, p.2.2.1, p.2.1, p.2.2.2) +
      g (p.1, p.2.2.2, p.2.1, p.2.2.1) = 0 := by
    intro p hp
    obtain ⟨h1, h2, h3, h4, h12, h13, h14, h23, h24, h34⟩ := mem_quads.mp hp
    have := sub_ne_zero_of_injOn hx h1 h2 h12
    have := sub_ne_zero_of_injOn hx h1 h3 h13
    have := sub_ne_zero_of_injOn hx h1 h4 h14
    have := sub_ne_zero_of_injOn hx h2 h3 h23
    have := sub_ne_zero_of_injOn hx h2 h4 h24
    have := sub_ne_zero_of_injOn hx h3 h4 h34
    have := sub_ne_zero_of_injOn hx h2 h1 (Ne.symm h12)
    have := sub_ne_zero_of_injOn hx h3 h1 (Ne.symm h13)
    have := sub_ne_zero_of_injOn hx h4 h1 (Ne.symm h14)
    have := sub_ne_zero_of_injOn hx h3 h2 (Ne.symm h23)
    have := sub_ne_zero_of_injOn hx h4 h2 (Ne.symm h24)
    have := sub_ne_zero_of_injOn hx h4 h3 (Ne.symm h34)
    simp only [hg]
    field_simp
    ring
  have h := sum_congr rfl hz
  rw [sum_add_distrib, sum_add_distrib, e1, e2, sum_const_zero] at h
  show ∑ p ∈ quads K, g p = 0
  linarith

/-- The three-index identity behind Lemma 3.2(iii):
`∑ 1/((x_{k''} − x_k)²(x_{k''} − x_{k'})²) = ∑ 2/(x_k − x_{k'})² · 1/((x_{k''} − x_k)(x_{k''} − x_{k'}))`. -/
theorem sum_triple_energy (hx : Set.InjOn x K) :
    ∑ k ∈ K, ∑ k' ∈ K.erase k, ∑ k'' ∈ (K.erase k).erase k',
      1 / ((x k'' - x k) ^ 2 * (x k'' - x k') ^ 2) =
    ∑ k ∈ K, ∑ k' ∈ K.erase k, ∑ k'' ∈ (K.erase k).erase k',
      2 / (x k - x k') ^ 2 * (1 / ((x k'' - x k) * (x k'' - x k'))) := by
  rw [← sub_eq_zero, ← sum_sub_distrib]
  simp_rw [← sum_sub_distrib]
  rw [sum3_eq]
  set g : ι × ι × ι → ℝ := fun p => 1 / ((x p.2.2 - x p.1) ^ 2 * (x p.2.2 - x p.2.1) ^ 2) -
      2 / (x p.1 - x p.2.1) ^ 2 * (1 / ((x p.2.2 - x p.1) * (x p.2.2 - x p.2.1))) with hg
  show ∑ p ∈ triples K, g p = 0
  have h3 := three_mul_sum_triples K g
  have hz : ∀ p ∈ triples K, g p + g (p.2.1, p.2.2, p.1) + g (p.2.2, p.1, p.2.1) = 0 := by
    intro p hp
    obtain ⟨h1, h2, h3, h12, h13, h23⟩ := mem_triples.mp hp
    have a := sub_ne_zero_of_injOn hx h1 h2 h12
    have b := sub_ne_zero_of_injOn hx h1 h3 h13
    have c := sub_ne_zero_of_injOn hx h2 h3 h23
    have a' := sub_ne_zero_of_injOn hx h2 h1 (Ne.symm h12)
    have b' := sub_ne_zero_of_injOn hx h3 h1 (Ne.symm h13)
    have c' := sub_ne_zero_of_injOn hx h3 h2 (Ne.symm h23)
    simp only [hg]
    field_simp
    ring
  rw [sum_congr rfl hz, sum_const_zero] at h3
  linarith

/-- The square-expansion identity of Lemma 3.2(iii):
`∑_{k≠k'} (2/(x_k−x_{k'})² − ∑_{k''} 1/((x_{k''}−x_k)(x_{k''}−x_{k'})))²
  = ∑_{k≠k'} 4/(x_k−x_{k'})⁴ − 2 ∑_{distinct} 1/((x_k−x_{k'})²(x_{k''}−x_k)(x_{k''}−x_{k'}))`. -/
theorem sum_sq_expand (hx : Set.InjOn x K) :
    ∑ k ∈ K, ∑ k' ∈ K.erase k, (2 / (x k - x k') ^ 2 -
        ∑ k'' ∈ (K.erase k).erase k', 1 / ((x k'' - x k) * (x k'' - x k'))) ^ 2 =
      ∑ k ∈ K, ∑ k' ∈ K.erase k, 4 / (x k - x k') ^ 4 -
      ∑ k ∈ K, ∑ k' ∈ K.erase k, ∑ k'' ∈ (K.erase k).erase k',
        2 / (x k - x k') ^ 2 * (1 / ((x k'' - x k) * (x k'' - x k'))) := by
  -- expand the square of a difference; the square of the inner sum splits into a diagonal
  -- part (`sum_triple_energy`) and an off-diagonal part (`sum_quad_inv`).
  have hsq : ∀ k ∈ K, ∀ k' ∈ K.erase k,
      (2 / (x k - x k') ^ 2 - ∑ k'' ∈ (K.erase k).erase k', 1 / ((x k'' - x k) * (x k'' - x k'))) ^ 2
        = 4 / (x k - x k') ^ 4
          - 2 * ∑ k'' ∈ (K.erase k).erase k', 2 / (x k - x k') ^ 2 *
              (1 / ((x k'' - x k) * (x k'' - x k')))
          + ∑ k'' ∈ (K.erase k).erase k', 1 / ((x k'' - x k) ^ 2 * (x k'' - x k') ^ 2)
          + ∑ k'' ∈ (K.erase k).erase k', ∑ k''' ∈ ((K.erase k).erase k').erase k'',
              1 / ((x k'' - x k) * (x k'' - x k') * (x k''' - x k) * (x k''' - x k')) := by
    intro k hk k' hk'
    have hkk' : k' ≠ k := ne_of_mem_erase hk'
    have hk'K : k' ∈ K := mem_of_mem_erase hk'
    have d := sub_ne_zero_of_injOn hx hk hk'K (Ne.symm hkk')
    set L := (K.erase k).erase k'
    have hsq2 : (∑ k'' ∈ L, 1 / ((x k'' - x k) * (x k'' - x k'))) ^ 2 =
        ∑ k'' ∈ L, 1 / ((x k'' - x k) ^ 2 * (x k'' - x k') ^ 2) +
        ∑ k'' ∈ L, ∑ k''' ∈ L.erase k'',
          1 / ((x k'' - x k) * (x k'' - x k') * (x k''' - x k) * (x k''' - x k')) := by
      rw [sq, sum_mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun k'' hk'' => ?_
      rw [← add_sum_erase L _ hk'']
      congr 1
      · rw [one_div_mul_one_div]; congr 1; ring
      · refine sum_congr rfl fun k''' _ => ?_
        rw [one_div_mul_one_div]; congr 1; ring
    rw [sub_sq, hsq2, mul_sum, mul_sum]
    have : ∀ k'' ∈ L, 2 * (2 / (x k - x k') ^ 2) * (1 / ((x k'' - x k) * (x k'' - x k'))) =
        2 * (2 / (x k - x k') ^ 2 * (1 / ((x k'' - x k) * (x k'' - x k')))) := fun _ _ => by ring
    rw [sum_congr rfl this]
    have h4 : (2 / (x k - x k') ^ 2) ^ 2 = 4 / (x k - x k') ^ 4 := by field_simp; ring
    rw [h4]; ring
  rw [sum_congr rfl fun k hk => sum_congr rfl (hsq k hk)]
  simp only [sum_add_distrib, sum_sub_distrib]
  rw [sum_triple_energy K x hx, sum_quad_inv K x hx]
  have e2 : ∑ k ∈ K, ∑ k' ∈ K.erase k, 2 * ∑ k'' ∈ (K.erase k).erase k',
      2 / (x k - x k') ^ 2 * (1 / ((x k'' - x k) * (x k'' - x k'))) =
      2 * ∑ k ∈ K, ∑ k' ∈ K.erase k, ∑ k'' ∈ (K.erase k).erase k',
      2 / (x k - x k') ^ 2 * (1 / ((x k'' - x k) * (x k'' - x k'))) := by
    simp only [mul_sum]
  rw [e2]; ring

end Algebra

/-! ### The particle laws -/

/-- The number of ordered pairs of distinct elements of `K` is `n(n−1)`. -/
lemma sum2_one (K : Finset ι) :
    ∑ k ∈ K, ∑ _k' ∈ K.erase k, (1 : ℝ) = (K.card : ℝ) * (K.card - 1) := by
  have h : ∀ k ∈ K, ∑ _k' ∈ K.erase k, (1 : ℝ) = (K.card : ℝ) - 1 := by
    intro k hk
    have hc : (1 : ℕ) ≤ K.card := card_pos.mpr ⟨k, hk⟩
    rw [sum_const, card_erase_of_mem hk, nsmul_eq_mul, mul_one]; push_cast [hc]; ring
  rw [sum_congr rfl h, sum_const, nsmul_eq_mul]

/-- The velocity difference of two particles of `K` under the law
`v_k = 2 ∑_{j ∈ K, j ≠ k} 1/(a_k − a_j) + e_k` (proof of Lemma 3.2(i)). -/
theorem vel_sub (K : Finset ι) (a e : ι → ℝ) (hx : Set.InjOn a K) {k k' : ι} (hk : k ∈ K)
    (hk' : k' ∈ K) (hne : k ≠ k') :
    (2 * ∑ j ∈ K.erase k, 1 / (a k - a j) + e k) - (2 * ∑ j ∈ K.erase k', 1 / (a k' - a j) + e k') =
      4 / (a k - a k') - 2 * (a k - a k') *
        ∑ i ∈ (K.erase k).erase k', 1 / ((a i - a k) * (a i - a k')) + (e k - e k') := by
  have hk'e : k' ∈ K.erase k := mem_erase.mpr ⟨Ne.symm hne, hk'⟩
  have hke : k ∈ K.erase k' := mem_erase.mpr ⟨hne, hk⟩
  rw [← add_sum_erase (K.erase k) (fun j => 1 / (a k - a j)) hk'e,
    ← add_sum_erase (K.erase k') (fun j => 1 / (a k' - a j)) hke,
    erase_right_comm (s := K) (a := k') (b := k)]
  have d := sub_ne_zero_of_injOn hx hk hk' hne
  have d' := sub_ne_zero_of_injOn hx hk' hk (Ne.symm hne)
  have hw : ∀ i ∈ (K.erase k).erase k', 1 / (a k - a i) - 1 / (a k' - a i) =
      -(a k - a k') * (1 / ((a i - a k) * (a i - a k'))) := by
    intro i hi
    have hik' : i ≠ k' := ne_of_mem_erase hi
    have hik : i ≠ k := ne_of_mem_erase (mem_of_mem_erase hi)
    have hiK : i ∈ K := mem_of_mem_erase (mem_of_mem_erase hi)
    have := sub_ne_zero_of_injOn hx hiK hk hik
    have := sub_ne_zero_of_injOn hx hiK hk' hik'
    have := sub_ne_zero_of_injOn hx hk hiK (Ne.symm hik)
    have := sub_ne_zero_of_injOn hx hk' hiK (Ne.symm hik')
    field_simp
    ring
  have hs : ∑ i ∈ (K.erase k).erase k', 1 / (a k - a i) - ∑ i ∈ (K.erase k).erase k',
      1 / (a k' - a i) = -(a k - a k') * ∑ i ∈ (K.erase k).erase k', 1 / ((a i - a k) * (a i - a k')) := by
    rw [← sum_sub_distrib, sum_congr rfl hw, mul_sum]
  have h2 : 1 / (a k' - a k) = -(1 / (a k - a k')) := by
    rw [← neg_sub, one_div_neg_eq_neg_one_div]
  rw [h2]
  have h4 : 4 / (a k - a k') = 2 * (1 / (a k - a k')) + 2 * (1 / (a k - a k')) := by ring
  rw [h4]
  linear_combination 2 * hs

section Laws

variable (x : ℝ → ι → ℝ) (K : Finset ι) (t : ℝ) (e : ι → ℝ)

/-- The particle law on `K` at time `t`: each particle of `K` moves by
`∂_t x_k = 2 ∑_{j ∈ K, j ≠ k} 1/(x_k − x_j) + e_k`, `e_k` being the pull of everything outside `K`. -/
def ParticleLaw : Prop :=
  ∀ k ∈ K, HasDerivAt (fun s => x s k) (2 * ∑ j ∈ K.erase k, 1 / (x t k - x t j) + e k) t

variable {x K t e}

/-- **Lemma 3.2(i), dynamics of a gap.** -/
theorem gap_law (hlaw : ParticleLaw x K t e) (hx : Set.InjOn (x t) K) {k k' : ι} (hk : k ∈ K)
    (hk' : k' ∈ K) (hne : k ≠ k') :
    HasDerivAt (fun s => x s k - x s k')
      (4 / (x t k - x t k') - 2 * (x t k - x t k') *
        ∑ i ∈ (K.erase k).erase k', 1 / ((x t i - x t k) * (x t i - x t k')) + (e k - e k')) t :=
  ((hlaw k hk).sub (hlaw k' hk')).congr_deriv (vel_sub K (x t) e hx hk hk' hne)

/-- **Lemma 3.2(v), the Hamiltonian identity** for the subsystem `K`:
`∂_t ∑_{k≠k'} log(1/|x_k − x_{k'}|) = −4 ∑_{k≠k'} 1/(x_k − x_{k'})² − ∑_{k≠k'} (e_k − e_{k'})/(x_k − x_{k'})`.
With `e_k = 2∑_{j∉K} 1/(x_k − x_j)` the last sum is the paper's
`2∑_{j∉K} ∑_{k≠k'} 1/((x_j − x_k)(x_j − x_{k'}))` (`hasSum_cross`). -/
theorem hamiltonian_law (hlaw : ParticleLaw x K t e) (hx : Set.InjOn (x t) K) :
    HasDerivAt (fun s => ∑ k ∈ K, ∑ k' ∈ K.erase k, Real.log (1 / |x s k - x s k'|))
      (-4 * ∑ k ∈ K, ∑ k' ∈ K.erase k, 1 / (x t k - x t k') ^ 2 -
        ∑ k ∈ K, ∑ k' ∈ K.erase k, (e k - e k') / (x t k - x t k')) t := by
  have hf : (fun s => ∑ k ∈ K, ∑ k' ∈ K.erase k, Real.log (1 / |x s k - x s k'|)) =
      fun s => ∑ k ∈ K, ∑ k' ∈ K.erase k, -Real.log (x s k - x s k') := by
    funext s; simp only [one_div, Real.log_inv, Real.log_abs]
  rw [hf]
  have hd : ∀ k ∈ K, ∀ k' ∈ K.erase k, HasDerivAt (fun s => -Real.log (x s k - x s k'))
      (-((4 / (x t k - x t k') - 2 * (x t k - x t k') *
        ∑ i ∈ (K.erase k).erase k', 1 / ((x t i - x t k) * (x t i - x t k')) + (e k - e k')) /
          (x t k - x t k'))) t := by
    intro k hk k' hk'
    have hne : k ≠ k' := Ne.symm (ne_of_mem_erase hk')
    exact ((gap_law hlaw hx hk (mem_of_mem_erase hk') hne).log
      (sub_ne_zero_of_injOn hx hk (mem_of_mem_erase hk') hne)).neg
  refine (HasDerivAt.fun_sum fun k hk => HasDerivAt.fun_sum fun k' hk' => hd k hk k' hk').congr_deriv ?_
  have hv : ∀ k ∈ K, ∀ k' ∈ K.erase k,
      -((4 / (x t k - x t k') - 2 * (x t k - x t k') *
        ∑ i ∈ (K.erase k).erase k', 1 / ((x t i - x t k) * (x t i - x t k')) + (e k - e k')) /
          (x t k - x t k')) =
      -4 * (1 / (x t k - x t k') ^ 2) +
        2 * ∑ i ∈ (K.erase k).erase k', 1 / ((x t i - x t k) * (x t i - x t k')) -
        (e k - e k') / (x t k - x t k') := by
    intro k hk k' hk'
    have := sub_ne_zero_of_injOn hx hk (mem_of_mem_erase hk') (Ne.symm (ne_of_mem_erase hk'))
    field_simp
    ring
  rw [sum_congr rfl fun k hk => sum_congr rfl (hv k hk)]
  simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum]
  rw [sum_triple_inv K (x t) hx]
  ring

/-- **Lemma 3.2(iv), the virial identity** for the subsystem `K` (`n = |K|`):
`∂_t ∑_{k≠k'} (x_k − x_{k'})² = 4n²(n−1) + 2 ∑_{k≠k'} (x_k − x_{k'})(e_k − e_{k'})`. -/
theorem virial_law (hlaw : ParticleLaw x K t e) (hx : Set.InjOn (x t) K) :
    HasDerivAt (fun s => ∑ k ∈ K, ∑ k' ∈ K.erase k, (x s k - x s k') ^ 2)
      (4 * (K.card : ℝ) ^ 2 * (K.card - 1) +
        2 * ∑ k ∈ K, ∑ k' ∈ K.erase k, (x t k - x t k') * (e k - e k')) t := by
  have hd : ∀ k ∈ K, ∀ k' ∈ K.erase k, HasDerivAt (fun s => (x s k - x s k') ^ 2)
      (2 * (x t k - x t k') * (4 / (x t k - x t k') - 2 * (x t k - x t k') *
        ∑ i ∈ (K.erase k).erase k', 1 / ((x t i - x t k) * (x t i - x t k')) + (e k - e k'))) t := by
    intro k hk k' hk'
    have hne : k ≠ k' := Ne.symm (ne_of_mem_erase hk')
    have := (gap_law hlaw hx hk (mem_of_mem_erase hk') hne).pow 2
    refine this.congr_deriv ?_
    push_cast; ring
  refine (HasDerivAt.fun_sum fun k hk => HasDerivAt.fun_sum fun k' hk' => hd k hk k' hk').congr_deriv ?_
  have hv : ∀ k ∈ K, ∀ k' ∈ K.erase k,
      2 * (x t k - x t k') * (4 / (x t k - x t k') - 2 * (x t k - x t k') *
        ∑ i ∈ (K.erase k).erase k', 1 / ((x t i - x t k) * (x t i - x t k')) + (e k - e k')) =
      8 * 1 - 4 * ∑ i ∈ (K.erase k).erase k', (x t k - x t k') ^ 2 /
          ((x t i - x t k) * (x t i - x t k')) +
        2 * ((x t k - x t k') * (e k - e k')) := by
    intro k hk k' hk'
    have := sub_ne_zero_of_injOn hx hk (mem_of_mem_erase hk') (Ne.symm (ne_of_mem_erase hk'))
    have hsum : ∑ i ∈ (K.erase k).erase k', (x t k - x t k') ^ 2 /
        ((x t i - x t k) * (x t i - x t k')) = (x t k - x t k') ^ 2 *
        ∑ i ∈ (K.erase k).erase k', 1 / ((x t i - x t k) * (x t i - x t k')) := by
      rw [mul_sum]; exact sum_congr rfl fun _ _ => by rw [mul_one_div]
    rw [hsum]
    field_simp
    ring
  rw [sum_congr rfl fun k hk => sum_congr rfl (hv k hk)]
  simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum]
  rw [sum2_one, sum_triple_sq K (x t) hx]
  ring

/-- **Lemma 3.2(iii), the energy identity** for the subsystem `K`:
`∂_t ∑_{k≠k'} 1/(x_k − x_{k'})² = −2 ∑_{k≠k'} (2/(x_k − x_{k'})² − ∑_{k''} 1/((x_{k''}−x_k)(x_{k''}−x_{k'})))²
  − 2 ∑_{k≠k'} (e_k − e_{k'})/(x_k − x_{k'})³`. -/
theorem energy_law (hlaw : ParticleLaw x K t e) (hx : Set.InjOn (x t) K) :
    HasDerivAt (fun s => ∑ k ∈ K, ∑ k' ∈ K.erase k, 1 / (x s k - x s k') ^ 2)
      (-2 * ∑ k ∈ K, ∑ k' ∈ K.erase k, (2 / (x t k - x t k') ^ 2 -
          ∑ k'' ∈ (K.erase k).erase k', 1 / ((x t k'' - x t k) * (x t k'' - x t k'))) ^ 2 -
        2 * ∑ k ∈ K, ∑ k' ∈ K.erase k, (e k - e k') / (x t k - x t k') ^ 3) t := by
  have hd : ∀ k ∈ K, ∀ k' ∈ K.erase k, HasDerivAt (fun s => 1 / (x s k - x s k') ^ 2)
      (-(2 * (x t k - x t k') * (4 / (x t k - x t k') - 2 * (x t k - x t k') *
        ∑ i ∈ (K.erase k).erase k', 1 / ((x t i - x t k) * (x t i - x t k')) + (e k - e k'))) /
          ((x t k - x t k') ^ 2) ^ 2) t := by
    intro k hk k' hk'
    have hne : k ≠ k' := Ne.symm (ne_of_mem_erase hk')
    have d := sub_ne_zero_of_injOn hx hk (mem_of_mem_erase hk') hne
    have h2 := ((gap_law hlaw hx hk (mem_of_mem_erase hk') hne).pow 2).inv (pow_ne_zero 2 d)
    refine (h2.congr_deriv ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => ?_)
    · simp only [Pi.pow_apply]; push_cast; ring
    · simp [one_div]
  refine (HasDerivAt.fun_sum fun k hk => HasDerivAt.fun_sum fun k' hk' => hd k hk k' hk').congr_deriv ?_
  rw [sum_sq_expand K (x t) hx]
  have hv : ∀ k ∈ K, ∀ k' ∈ K.erase k,
      -(2 * (x t k - x t k') * (4 / (x t k - x t k') - 2 * (x t k - x t k') *
        ∑ i ∈ (K.erase k).erase k', 1 / ((x t i - x t k) * (x t i - x t k')) + (e k - e k'))) /
          ((x t k - x t k') ^ 2) ^ 2 =
      -2 * (4 / (x t k - x t k') ^ 4) +
        2 * ∑ i ∈ (K.erase k).erase k', 2 / (x t k - x t k') ^ 2 *
          (1 / ((x t i - x t k) * (x t i - x t k'))) -
        2 * ((e k - e k') / (x t k - x t k') ^ 3) := by
    intro k hk k' hk'
    have := sub_ne_zero_of_injOn hx hk (mem_of_mem_erase hk') (Ne.symm (ne_of_mem_erase hk'))
    rw [← mul_sum]
    field_simp
    ring
  rw [sum_congr rfl fun k hk => sum_congr rfl (hv k hk)]
  simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum]
  ring

/-- **Closed system** (`e = 0`, e.g. `K` is the whole finite system): the Hamiltonian decreases at
rate `4E`, and the energy is non-increasing. -/
theorem closed_hamiltonian_energy (hlaw : ParticleLaw x K t 0) (hx : Set.InjOn (x t) K) :
    HasDerivAt (fun s => ∑ k ∈ K, ∑ k' ∈ K.erase k, Real.log (1 / |x s k - x s k'|))
        (-4 * ∑ k ∈ K, ∑ k' ∈ K.erase k, 1 / (x t k - x t k') ^ 2) t ∧
      ∃ E', HasDerivAt (fun s => ∑ k ∈ K, ∑ k' ∈ K.erase k, 1 / (x s k - x s k') ^ 2) E' t ∧
        E' ≤ 0 := by
  refine ⟨(hamiltonian_law hlaw hx).congr_deriv (by simp), _, energy_law hlaw hx, ?_⟩
  simp only [Pi.zero_apply, sub_self, zero_div, sum_const_zero, mul_zero, sub_zero]
  have : 0 ≤ ∑ k ∈ K, ∑ k' ∈ K.erase k, (2 / (x t k - x t k') ^ 2 -
      ∑ k'' ∈ (K.erase k).erase k', 1 / ((x t k'' - x t k) * (x t k'' - x t k'))) ^ 2 :=
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  linarith

/-- The environment cross term as the paper's series: if `e_k = 2∑_j 1/(x_k − y_j)` and
`e_{k'} = 2∑_j 1/(x_{k'} − y_j)` (summable families over the outside particles `y_j ∉ {x_k, x_{k'}}`),
then `−(e_k − e_{k'})/(x_k − x_{k'}) = 2∑_j 1/((y_j − x_k)(y_j − x_{k'}))`. -/
theorem hasSum_cross {J : Type*} {y : J → ℝ} {a b A B : ℝ} (hab : a ≠ b)
    (hya : ∀ j, y j ≠ a) (hyb : ∀ j, y j ≠ b)
    (hA : HasSum (fun j => 2 * (1 / (a - y j))) A) (hB : HasSum (fun j => 2 * (1 / (b - y j))) B) :
    HasSum (fun j => 2 * (1 / ((y j - a) * (y j - b)))) (-(A - B) / (a - b)) := by
  have h := ((hA.sub hB).neg).div_const (a - b)
  convert h using 1
  funext j
  have := sub_ne_zero.mpr hab
  have := sub_ne_zero.mpr (hya j)
  have := sub_ne_zero.mpr (hyb j)
  have := sub_ne_zero.mpr (hya j).symm
  have := sub_ne_zero.mpr (hyb j).symm
  field_simp
  ring

end Laws

/-! ### The finite model: zeros of a polynomial -/

open Polynomial in
/-- For `P = ∏_{j∈K} (X − a_j)` with distinct roots, `P''(a_k) = 2 P'(a_k) ∑_{j∈K, j≠k} 1/(a_k − a_j)`
and `P'(a_k) ≠ 0`. So under the backward heat flow `∂_t P = −P''` a simple root moves with
velocity `P''/P'(a_k) = 2∑_{j≠k} 1/(a_k − a_j)` (the finite form of Rodgers–Tao (3.1); for `H_t`
the velocity formula is `zero_velocity` in RTDynamics.lean). -/
theorem prod_root_deriv (K : Finset ι) (a : ι → ℝ) (hx : Set.InjOn a K) {k : ι} (hk : k ∈ K) :
    (derivative (∏ j ∈ K, (X - C (a j)))).eval (a k) ≠ 0 ∧
    (derivative (derivative (∏ j ∈ K, (X - C (a j))))).eval (a k) =
      2 * (derivative (∏ j ∈ K, (X - C (a j)))).eval (a k) *
        ∑ j ∈ K.erase k, 1 / (a k - a j) := by
  set Q := ∏ j ∈ K.erase k, (X - C (a j))
  have hP : ∏ j ∈ K, (X - C (a j)) = (X - C (a k)) * Q := (mul_prod_erase K _ hk).symm
  have hQ : Q.eval (a k) = ∏ j ∈ K.erase k, (a k - a j) := by
    simp [Q, eval_prod]
  have hQ0 : Q.eval (a k) ≠ 0 := by
    rw [hQ, prod_ne_zero_iff]
    intro j hj
    exact sub_ne_zero_of_injOn hx hk (mem_of_mem_erase hj) (Ne.symm (ne_of_mem_erase hj))
  have hQ' : (derivative Q).eval (a k) = Q.eval (a k) * ∑ j ∈ K.erase k, 1 / (a k - a j) := by
    rw [derivative_prod_finset, eval_finsetSum, mul_sum]
    refine sum_congr rfl fun i hi => ?_
    have hi0 := sub_ne_zero_of_injOn hx hk (mem_of_mem_erase hi) (Ne.symm (ne_of_mem_erase hi))
    rw [hQ, ← mul_prod_erase (K.erase k) (fun j => a k - a j) hi]
    simp only [derivative_sub, derivative_X, derivative_C, sub_zero, mul_one, eval_prod, eval_sub,
      eval_X, eval_C]
    field_simp
  rw [hP]
  simp only [derivative_mul, derivative_sub, derivative_X, derivative_C, sub_zero, one_mul,
    eval_add, eval_mul, eval_sub, eval_X, eval_C, sub_self, zero_mul, add_zero]
  refine ⟨hQ0, ?_⟩
  simp only [derivative_add, derivative_mul, derivative_sub, derivative_X, derivative_C, sub_zero,
    one_mul, eval_add, eval_mul, eval_sub, eval_X, eval_C, sub_self, zero_mul, add_zero]
  rw [hQ']; ring

end DbnConverse.RodgersTao
