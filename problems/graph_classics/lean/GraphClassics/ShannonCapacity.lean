import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Data.Matrix.Mul
import Mathlib.NumberTheory.Zsqrtd.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Lovász's theorem: the Shannon capacity of the pentagon is `√5`

The `k`-th strong power of the pentagon `C₅` has independence number at most `5^{k/2}`
(Lovász 1979), while the independent set `{(i, 2i)}` of `C₅ ⊠ C₅` has 5 elements. So the Shannon
capacity `sup_k α(C₅^{⊠k})^{1/k}` of the pentagon is exactly `√5`, which Shannon (1956) left open.

The strong power over an index type `ι` has vertex set `ι → Fin 5`; two distinct words are adjacent
when they agree or are adjacent in `C₅` at every coordinate.

* `GraphClassics.ShannonCapacity.sq_card_le`: an independent set `S` of `C₅^{⊠ι}` has
  `|S|² ≤ 5^{|ι|}`.
* `GraphClassics.ShannonCapacity.exists_indep_pow`: `C₅^{⊠(Fin m × Fin 2)}` has an independent
  set of size `5^m`, so the bound is attained at every even power.
* `GraphClassics.ShannonCapacity.sq_card_le_pentagon`, `two_example`, `bound_control`:
  `α(C₅) = 2`, a 5-element independent set of `C₅ ⊠ C₅`, and the bound `4^k` in place of `5^k`
  fails there.

## Proof

Lovász's umbrella, written without vectors. Over `ℤ[√5]` (an ordered ring) let
`m a b = 2, √5 - 1, 0` for `a = b`, `a ~ b`, otherwise. Then `4 m` is an explicit nonnegative
combination of three rank-one kernels (`m_sos`), so the product kernel
`N x y = ∏ᵢ m (x i) (y i)` is positive semidefinite (`psd`). On an independent set `N` is
`2^k` times the identity; every row of `N` sums to `(2√5)^k`. Cauchy–Schwarz for `N` applied to
the indicator of `S` and the all-ones vector gives `(|S| (2√5)^k)² ≤ |S| 2^k · 5^k (2√5)^k`, that
is `|S|² ≤ 5^k`.
-/

open Finset Matrix

namespace GraphClassics.ShannonCapacity

set_option linter.unusedSectionVars false

/-- The strong power `G^{⊠ι}`. -/
def strongPow {V : Type*} (G : SimpleGraph V) (ι : Type*) : SimpleGraph (ι → V) where
  Adj x y := x ≠ y ∧ ∀ i, x i = y i ∨ G.Adj (x i) (y i)
  symm := ⟨fun _ _ h => ⟨h.1.symm, fun i => (h.2 i).imp Eq.symm (fun h => h.symm)⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- The pentagon. -/
abbrev C5 : SimpleGraph (Fin 5) := SimpleGraph.cycleGraph 5

instance : Zsqrtd.Nonsquare 5 := ⟨fun n h => by
  rcases n with _ | _ | _ | n
  · omega
  · omega
  · omega
  · nlinarith⟩

local notation "R" => Zsqrtd ((5 : ℕ) : ℤ)

/-- `√5`. -/
def s : R := ⟨0, 1⟩

theorem s_sq : s * s = 5 := by decide

theorem s_pos : 0 < s := by decide

/-- The umbrella kernel. -/
def m (a b : Fin 5) : R := if a = b then 2 else if C5.Adj a b then s - 1 else 0

theorem m_symm (a b : Fin 5) : m a b = m b a := by revert a b; decide

/-- Weights of the three rank-one terms. -/
def c : Fin 3 → R := ![2, s - 1, 3 - s]

/-- Their vectors. -/
def w : Fin 3 → Fin 5 → R :=
  ![![2, s - 1, 0, 0, s - 1], ![0, 2, 2, 0, 1 - s], ![0, 0, 2, 1 + s, 2]]

/-- The sum-of-squares decomposition `4 m = ∑ c_r w_r w_rᵀ`. -/
theorem m_sos (a b : Fin 5) : 4 * m a b = ∑ r, c r * (w r a * w r b) := by
  revert a b; decide

theorem c_nonneg (r : Fin 3) : 0 ≤ c r := by
  have h1 : (1 : R) < s := by nlinarith [s_sq, s_pos]
  have h3 : s < 3 := by nlinarith [s_sq, s_pos]
  fin_cases r
  · show (0 : R) ≤ 2; norm_num
  · show (0 : R) ≤ s - 1; linarith
  · show (0 : R) ≤ 3 - s; linarith

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The product kernel on `ι → Fin 5`. -/
def N : Matrix (ι → Fin 5) (ι → Fin 5) R := fun x y => ∏ i, m (x i) (y i)

theorem N_symm : (N : Matrix (ι → Fin 5) (ι → Fin 5) R)ᵀ = N := by
  funext x y; simp only [transpose_apply, N]; exact prod_congr rfl fun i _ => m_symm _ _

/-- **Positive semidefiniteness** of the product kernel. -/
theorem psd (f : (ι → Fin 5) → R) : 0 ≤ f ⬝ᵥ N *ᵥ f := by
  have key : (4 : R) ^ Fintype.card ι * (f ⬝ᵥ N *ᵥ f) =
      ∑ ρ : ι → Fin 3, (∏ i, c (ρ i)) * (∑ x, f x * ∏ i, w (ρ i) (x i)) ^ 2 := by
    have hN : ∀ x y : ι → Fin 5, (4 : R) ^ Fintype.card ι * N x y =
        ∑ ρ : ι → Fin 3, (∏ i, c (ρ i)) * ((∏ i, w (ρ i) (x i)) * ∏ i, w (ρ i) (y i)) := by
      intro x y
      rw [N, ← Finset.card_univ, ← prod_const, ← prod_mul_distrib]
      simp_rw [m_sos]
      rw [Fintype.prod_sum]
      exact sum_congr rfl fun ρ _ => by rw [← prod_mul_distrib, ← prod_mul_distrib]
    have e1 : f ⬝ᵥ N *ᵥ f = ∑ x, ∑ y, f x * f y * N x y := by
      simp only [dotProduct, mulVec, mul_sum]
      exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by ring
    calc (4 : R) ^ Fintype.card ι * (f ⬝ᵥ N *ᵥ f)
        = ∑ x, ∑ y, ∑ ρ : ι → Fin 3, f x * f y *
            ((∏ i, c (ρ i)) * ((∏ i, w (ρ i) (x i)) * ∏ i, w (ρ i) (y i))) := by
          rw [e1, mul_sum]
          refine sum_congr rfl fun x _ => ?_
          rw [mul_sum]
          refine sum_congr rfl fun y _ => ?_
          rw [show (4 : R) ^ Fintype.card ι * (f x * f y * N x y)
            = f x * f y * ((4 : R) ^ Fintype.card ι * N x y) by ring, hN, mul_sum]
      _ = ∑ x, ∑ ρ : ι → Fin 3, ∑ y, f x * f y *
            ((∏ i, c (ρ i)) * ((∏ i, w (ρ i) (x i)) * ∏ i, w (ρ i) (y i))) :=
          sum_congr rfl fun x _ => sum_comm
      _ = ∑ ρ : ι → Fin 3, ∑ x, ∑ y, f x * f y *
            ((∏ i, c (ρ i)) * ((∏ i, w (ρ i) (x i)) * ∏ i, w (ρ i) (y i))) := sum_comm
      _ = _ := by
          refine sum_congr rfl fun ρ _ => ?_
          rw [sq, sum_mul_sum, mul_sum]
          refine sum_congr rfl fun x _ => ?_
          rw [mul_sum]
          exact sum_congr rfl fun y _ => by ring
  have h4 : (0 : R) < 4 ^ Fintype.card ι := pow_pos (by norm_num) _
  have hr : 0 ≤ ∑ ρ : ι → Fin 3, (∏ i, c (ρ i)) * (∑ x, f x * ∏ i, w (ρ i) (x i)) ^ 2 :=
    sum_nonneg fun ρ _ => mul_nonneg (prod_nonneg fun i _ => c_nonneg _) (sq_nonneg _)
  rw [← key] at hr
  exact (mul_nonneg_iff_of_pos_left h4).mp hr

/-- **Cauchy–Schwarz** for the kernel `N`. -/
theorem cauchy_schwarz (f g : (ι → Fin 5) → R) (ha : 0 < f ⬝ᵥ N *ᵥ f) :
    (f ⬝ᵥ N *ᵥ g) ^ 2 ≤ (f ⬝ᵥ N *ᵥ f) * (g ⬝ᵥ N *ᵥ g) := by
  set a := f ⬝ᵥ N *ᵥ f
  set b := f ⬝ᵥ N *ᵥ g
  set d := g ⬝ᵥ N *ᵥ g
  have hsym : g ⬝ᵥ N *ᵥ f = b := by
    rw [dotProduct_mulVec, ← mulVec_transpose, N_symm, dotProduct_comm]
  have h := psd (a • g - b • f)
  simp only [mulVec_sub, mulVec_smul, sub_dotProduct, dotProduct_sub, smul_dotProduct,
    dotProduct_smul, smul_eq_mul] at h
  rw [hsym] at h
  have : 0 ≤ a * (a * d - b ^ 2) := by nlinarith
  nlinarith [(mul_nonneg_iff_of_pos_left ha).mp this]

/-- Each row of `N` sums to `(2√5)^k`. -/
theorem row_sum (x : ι → Fin 5) : ∑ y, N x y = (2 * s) ^ Fintype.card ι := by
  have h : ∀ a : Fin 5, ∑ b, m a b = 2 * s := by decide
  simp only [N]
  rw [← Fintype.prod_sum (fun i b => m (x i) b)]
  simp [h]

theorem N_diag (x : ι → Fin 5) : N x x = 2 ^ Fintype.card ι := by
  simp [N, m]

theorem N_indep {x y : ι → Fin 5} (hxy : x ≠ y) (h : ¬ (strongPow C5 ι).Adj x y) : N x y = 0 := by
  simp only [strongPow, not_and, not_forall, not_or] at h
  obtain ⟨i, hi1, hi2⟩ := h hxy
  exact prod_eq_zero (mem_univ i) (by simp [m, hi1, hi2])

/-- **Lovász (1979).** An independent set of `C₅^{⊠ι}` has `|S|² ≤ 5^{|ι|}`. -/
theorem sq_card_le (S : Finset (ι → Fin 5)) (hS : (strongPow C5 ι).IsIndepSet (S : Set _)) :
    #S ^ 2 ≤ 5 ^ Fintype.card ι := by
  rcases S.eq_empty_or_nonempty with rfl | hne
  · simp
  set k := Fintype.card ι
  set f : (ι → Fin 5) → R := fun x => if x ∈ S then 1 else 0
  set g : (ι → Fin 5) → R := fun _ => 1
  have hff : f ⬝ᵥ N *ᵥ f = #S * 2 ^ k := by
    simp only [dotProduct, mulVec, f]
    have : ∀ x, (if x ∈ S then (1 : R) else 0) * ∑ y, N x y * (if y ∈ S then 1 else 0)
        = if x ∈ S then 2 ^ k else 0 := by
      intro x
      split_ifs with hx
      · rw [one_mul, Finset.sum_eq_single x]
        · simp [hx, N_diag, k]
        · intro y _ hyx
          split_ifs with hy
          · rw [N_indep (Ne.symm hyx) (hS hx hy (Ne.symm hyx)), zero_mul]
          · rw [mul_zero]
        · simp
      · rw [zero_mul]
    simp_rw [this]
    rw [← sum_filter, sum_const, filter_mem_eq_inter, univ_inter, nsmul_eq_mul]
  have hfg : f ⬝ᵥ N *ᵥ g = #S * (2 * s) ^ k := by
    simp only [dotProduct, mulVec, f, g, mul_one, row_sum, ite_mul, one_mul, zero_mul]
    rw [← sum_filter, sum_const, filter_mem_eq_inter, univ_inter, nsmul_eq_mul]
  have hgg : g ⬝ᵥ N *ᵥ g = 5 ^ k * (2 * s) ^ k := by
    simp only [dotProduct, mulVec, g, mul_one, one_mul, row_sum, sum_const, card_univ,
      Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul]
    push_cast; ring
  have hn : (0 : R) < #S := by exact_mod_cast hne.card_pos
  have hX : (0 : R) < (2 * s) ^ k := pow_pos (by linarith [s_pos]) _
  have hcs := cauchy_schwarz f g (by rw [hff]; positivity)
  rw [hff, hfg, hgg] at hcs
  -- `|S| (2√5)^k ≤ 10^k`
  have h1 : (#S : R) * (2 * s) ^ k ≤ 10 ^ k := by
    have e : ((#S : R) * (2 * s) ^ k) ^ 2 ≤ ((#S : R) * (2 * s) ^ k) * 10 ^ k := by
      calc ((#S : R) * (2 * s) ^ k) ^ 2 ≤ #S * 2 ^ k * (5 ^ k * (2 * s) ^ k) := hcs
        _ = ((#S : R) * (2 * s) ^ k) * 10 ^ k := by
          rw [show (10 : R) ^ k = 2 ^ k * 5 ^ k by rw [← mul_pow]; norm_num]; ring
    have hp : (0 : R) < #S * (2 * s) ^ k := mul_pos hn hX
    nlinarith
  have h2 : ((#S : R) * (2 * s) ^ k) ^ 2 = (#S : R) ^ 2 * 20 ^ k := by
    rw [mul_pow, ← pow_mul, mul_comm k 2, pow_mul, mul_pow, sq s, s_sq]; norm_num
  have h3 : (#S : R) ^ 2 * 20 ^ k ≤ 5 ^ k * 20 ^ k := by
    rw [← h2, show (5 : R) ^ k * 20 ^ k = (10 ^ k) ^ 2 by
      rw [← pow_mul, ← mul_pow, mul_comm k 2, pow_mul]; norm_num]
    exact pow_le_pow_left₀ (mul_pos hn hX).le h1 2
  have h4 : (#S : R) ^ 2 ≤ 5 ^ k := le_of_mul_le_mul_right h3 (pow_pos (by norm_num) _)
  exact_mod_cast h4

/-- The independent set `{(i, 2i)}` of `C₅ ⊠ C₅`, written for `m` blocks. -/
def blocks (m : ℕ) : Finset (Fin m × Fin 2 → Fin 5) :=
  univ.image fun v : Fin m → Fin 5 => fun p => if p.2 = 0 then v p.1 else 2 * v p.1

theorem blocks_card (m : ℕ) : #(blocks m) = 5 ^ m := by
  rw [blocks, card_image_of_injective, card_univ, Fintype.card_fun, Fintype.card_fin,
    Fintype.card_fin]
  intro v v' h
  funext i
  simpa using congrFun h (i, 0)

theorem pair_indep : ∀ a b : Fin 5, a ≠ b →
    ¬ ((a = b ∨ C5.Adj a b) ∧ (2 * a = 2 * b ∨ C5.Adj (2 * a) (2 * b))) := by decide

/-- **Lower bound.** `C₅^{⊠ 2m}` has an independent set of `5^m` words. -/
theorem exists_indep_pow (m : ℕ) : ∃ S : Finset (Fin m × Fin 2 → Fin 5),
    (strongPow C5 (Fin m × Fin 2)).IsIndepSet (S : Set _) ∧ #S = 5 ^ m := by
  refine ⟨blocks m, ?_, blocks_card m⟩
  intro x hx y hy hxy hadj
  simp only [blocks, coe_image, coe_univ, Set.image_univ, Set.mem_range] at hx hy
  obtain ⟨v, rfl⟩ := hx
  obtain ⟨v', rfl⟩ := hy
  have hv : v ≠ v' := fun h => hxy (h ▸ rfl)
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hv
  exact pair_indep _ _ hi ⟨by simpa using hadj.2 (i, 0), by simpa using hadj.2 (i, 1)⟩

/-- `α(C₅) = 2 ≤ √5`: the case `k = 1`, as `2² ≤ 5`. -/
theorem sq_card_le_pentagon (S : Finset (Fin 1 → Fin 5))
    (hS : (strongPow C5 (Fin 1)).IsIndepSet (S : Set _)) : #S ^ 2 ≤ 5 := by
  simpa using sq_card_le S hS

/-- Non-vacuity: the 5-element independent set of `C₅ ⊠ C₅`, attaining `|S|² = 5²`. -/
theorem two_example : ∃ S : Finset (Fin 1 × Fin 2 → Fin 5),
    (strongPow C5 (Fin 1 × Fin 2)).IsIndepSet (S : Set _) ∧ #S ^ 2 = 5 ^ Fintype.card (Fin 1 × Fin 2) := by
  obtain ⟨S, hS, hc⟩ := exists_indep_pow 1
  exact ⟨S, hS, by rw [hc]; rfl⟩

/-- Control: the bound `4^k` (i.e. `α ≤ 2^k`) fails at `k = 2`. -/
theorem bound_control : ∃ S : Finset (Fin 1 × Fin 2 → Fin 5),
    (strongPow C5 (Fin 1 × Fin 2)).IsIndepSet (S : Set _) ∧
      ¬ #S ^ 2 ≤ 4 ^ Fintype.card (Fin 1 × Fin 2) := by
  obtain ⟨S, hS, hc⟩ := exists_indep_pow 1
  exact ⟨S, hS, by rw [hc]; decide⟩

end GraphClassics.ShannonCapacity
