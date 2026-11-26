import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases

/-!
# The Lovász Local Lemma

A finite probability space is a finite type `Ω` with weights `w ω ≥ 0` summing to `1`, taking
values in any ordered field `𝕜` (for instance `ℚ`, or `ℝ`), and `P X = ∑_{ω ∈ X} w ω`. Events
`A i` (`i` in a finite index type) have *dependency neighbourhoods* `Γ i`: `A i` is independent of
every intersection of complements `⋂_{j ∈ S} (A j)ᶜ` with `S` disjoint from `{i} ∪ Γ i`. This is
what mutual independence of `A i` from `{A j : j ∉ {i} ∪ Γ i}` gives, and all the proof uses.

* `GraphClassics.LocalLemma.lovasz_local_lemma` (Erdős–Lovász 1975, general form due to Spencer):
  if `0 ≤ x i < 1` and `P (A i) ≤ x i ∏_{j ∈ Γ i} (1 − x j)` for every `i`, then
  `P (⋂ (A i)ᶜ) ≥ ∏ (1 − x i) > 0`, so with positive probability no event occurs;
* `GraphClassics.LocalLemma.symmetric_local_lemma` (Erdős–Lovász's original form): if every event
  has probability at most `p`, every `Γ i` has at most `d ≥ 1` elements and `4 p d ≤ 1`, then
  `P (⋂ (A i)ᶜ) > 0`.

## Proof

Write `C S = ⋂_{j ∈ S} (A j)ᶜ`. By strong induction on `S`, `P (A i ∩ C S) ≤ x i P (C S)` for
`i ∉ S`: split `S` into `S₁ = S ∩ Γ i` and `S₂ = S − Γ i`. Then
`P (A i ∩ C S) ≤ P (A i ∩ C S₂) = P (A i) P (C S₂) ≤ x i ∏_{Γ i} (1 − x j) P (C S₂)`, while removing
the events of `S₁` one at a time, each step `P (C (T ∪ {j})) = P (C T) − P (A j ∩ C T) ≥ (1 − x j) P (C T)`
uses the induction hypothesis on a proper subset of `S`, so `P (C S) ≥ ∏_{S₁} (1 − x j) P (C S₂)`.
The same product estimate over all indices gives `P (C univ) ≥ ∏ (1 − x i)`. The symmetric form
takes `x i = 2p` and Bernoulli's inequality `(1 − 2p)^d ≥ 1 − 2pd ≥ 1/2`.
-/

namespace GraphClassics.LocalLemma

open Finset

variable {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The probability of `X` under the weights `w`. -/
def P (w : Ω → 𝕜) (X : Finset Ω) : 𝕜 := ∑ ω ∈ X, w ω

/-- `C S = ⋂_{j ∈ S} (A j)ᶜ`: none of the events indexed by `S` occurs. -/
def C (A : ι → Finset Ω) (S : Finset ι) : Finset Ω := univ.filter fun ω => ∀ j ∈ S, ω ∉ A j

variable {w : Ω → 𝕜} {A : ι → Finset Ω}

omit [Fintype Ω] [DecidableEq Ω] in
theorem P_nonneg (hw : ∀ ω, 0 ≤ w ω) (X : Finset Ω) : 0 ≤ P w X :=
  sum_nonneg fun ω _ => hw ω

omit [Fintype Ω] [DecidableEq Ω] in
theorem P_mono (hw : ∀ ω, 0 ≤ w ω) {X Y : Finset Ω} (h : X ⊆ Y) : P w X ≤ P w Y :=
  sum_le_sum_of_subset_of_nonneg h fun ω _ _ => hw ω

omit [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] in
theorem C_mono {S T : Finset ι} (h : S ⊆ T) : C A T ⊆ C A S := by
  intro ω hω
  simp only [C, mem_filter, mem_univ, true_and] at hω ⊢
  exact fun j hj => hω j (h hj)

omit [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] in
theorem C_empty : C A (∅ : Finset ι) = univ := by
  ext ω
  simp [C]

omit [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] in
/-- `P (C (S ∪ {j})) = P (C S) − P (A j ∩ C S)`. -/
theorem P_C_insert (j : ι) (S : Finset ι) :
    P w (C A (insert j S)) = P w (C A S) - P w (A j ∩ C A S) := by
  have h1 : C A (insert j S) = (C A S).filter fun ω => ω ∉ A j := by
    ext ω
    simp only [C, mem_filter, mem_univ, true_and, mem_insert, forall_eq_or_imp]
    tauto
  have h2 : A j ∩ C A S = (C A S).filter fun ω => ω ∈ A j := by
    ext ω
    simp only [mem_inter, mem_filter]
    tauto
  rw [h1, h2, P, P, P, eq_sub_iff_add_eq, add_comm]
  exact sum_filter_add_sum_filter_not _ _ _

/-- The product estimate: removing the events of `T` one at a time. -/
theorem prod_le_P_C {x : ι → 𝕜} (hx1 : ∀ j, x j ≤ 1) (R : Finset ι) :
    ∀ T : Finset ι,
      (∀ T' ⊆ T, ∀ j ∈ T, j ∉ T' → P w (A j ∩ C A (R ∪ T')) ≤ x j * P w (C A (R ∪ T'))) →
      (∏ j ∈ T, (1 - x j)) * P w (C A R) ≤ P w (C A (R ∪ T)) := by
  intro T
  induction T using Finset.induction_on with
  | empty => intro _; simp
  | insert a T haT ih =>
    intro h
    have ih' := ih fun T' hT' j hj hjT' => h T' (hT'.trans (subset_insert a T)) j
      (mem_insert_of_mem hj) hjT'
    have ha := h T (subset_insert a T) a (mem_insert_self a T) haT
    rw [prod_insert haT, union_insert, P_C_insert]
    have h0 : 0 ≤ 1 - x a := by linarith [hx1 a]
    have := mul_le_mul_of_nonneg_left ih' h0
    linarith

/-- The key inequality `P (A i ∩ C S) ≤ x i P (C S)` for `i ∉ S`. -/
theorem key (hw : ∀ ω, 0 ≤ w ω) (Γ : ι → Finset ι) {x : ι → 𝕜} (hx0 : ∀ j, 0 ≤ x j)
    (hx1 : ∀ j, x j ≤ 1)
    (hind : ∀ i (S : Finset ι), Disjoint S (insert i (Γ i)) →
      P w (A i ∩ C A S) = P w (A i) * P w (C A S))
    (hP : ∀ i, P w (A i) ≤ x i * ∏ j ∈ Γ i, (1 - x j)) :
    ∀ (S : Finset ι) (i : ι), i ∉ S → P w (A i ∩ C A S) ≤ x i * P w (C A S) := by
  intro S
  induction S using Finset.strongInduction with
  | H S ih =>
    intro i hiS
    set S₁ := S.filter fun j => j ∈ Γ i with hS₁
    set S₂ := S.filter fun j => j ∉ Γ i with hS₂
    have hS : S₂ ∪ S₁ = S := by
      rw [hS₁, hS₂, union_comm]
      exact filter_union_filter_not_eq (p := fun j => j ∈ Γ i) S
    have hdisj : Disjoint S₂ (insert i (Γ i)) := by
      rw [disjoint_left]
      intro j hj hj'
      rw [hS₂, mem_filter] at hj
      rcases mem_insert.mp hj' with rfl | hj'
      · exact hiS hj.1
      · exact hj.2 hj'
    have h12 : Disjoint S₂ S₁ := by
      rw [hS₁, hS₂, disjoint_comm]
      exact disjoint_filter_filter_not _ _ _
    -- `P (C S) ≥ ∏_{S₁} (1 − x) · P (C S₂)`
    have hprod : (∏ j ∈ S₁, (1 - x j)) * P w (C A S₂) ≤ P w (C A S) := by
      have := prod_le_P_C hx1 S₂ S₁ fun T' hT' j hj hjT' => by
        refine ih (S₂ ∪ T') ?_ j ?_
        · refine ssubset_of_subset_of_ne ?_ ?_
          · rw [← hS]
            exact union_subset_union le_rfl hT'
          · intro he
            have hjS : j ∈ S := by rw [← hS]; exact mem_union_right _ hj
            rw [← he] at hjS
            rcases mem_union.mp hjS with h | h
            · exact disjoint_left.mp h12 h hj
            · exact hjT' h
        · intro h
          rcases mem_union.mp h with h | h
          · exact disjoint_left.mp h12 h hj
          · exact hjT' h
      rwa [hS] at this
    -- `∏_{Γ i} (1 − x) ≤ ∏_{S₁} (1 − x)`
    have hsub : S₁ ⊆ Γ i := fun j hj => (mem_filter.mp hj).2
    have hΓ : ∏ j ∈ Γ i, (1 - x j) ≤ ∏ j ∈ S₁, (1 - x j) := by
      rw [← prod_sdiff hsub]
      have hle : ∏ j ∈ Γ i \ S₁, (1 - x j) ≤ 1 :=
        prod_le_one₀ (fun j _ => by linarith [hx1 j]) (fun j _ => by linarith [hx0 j])
      have hnn : 0 ≤ ∏ j ∈ S₁, (1 - x j) := prod_nonneg fun j _ => by linarith [hx1 j]
      nlinarith
    have hC2 := P_nonneg hw (C A S₂)
    have h1 : P w (A i ∩ C A S) ≤ P w (A i ∩ C A S₂) :=
      P_mono hw (inter_subset_inter le_rfl (C_mono (by rw [← hS]; exact subset_union_left)))
    rw [hind i S₂ hdisj] at h1
    have h2 : P w (A i) * P w (C A S₂) ≤ x i * (∏ j ∈ Γ i, (1 - x j)) * P w (C A S₂) :=
      mul_le_mul_of_nonneg_right (hP i) hC2
    have h3 : x i * (∏ j ∈ Γ i, (1 - x j)) * P w (C A S₂) ≤
        x i * ((∏ j ∈ S₁, (1 - x j)) * P w (C A S₂)) := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hΓ hC2) (hx0 i)
    have h4 := mul_le_mul_of_nonneg_left hprod (hx0 i)
    linarith

/-- **The Lovász Local Lemma** (general form): with `0 ≤ x i < 1` and
`P (A i) ≤ x i ∏_{j ∈ Γ i} (1 − x j)`, no event occurs with probability at least `∏ (1 − x i) > 0`. -/
theorem lovasz_local_lemma (hw : ∀ ω, 0 ≤ w ω) (hw1 : ∑ ω, w ω = 1) (Γ : ι → Finset ι)
    {x : ι → 𝕜} (hx0 : ∀ j, 0 ≤ x j) (hx1 : ∀ j, x j < 1)
    (hind : ∀ i (S : Finset ι), Disjoint S (insert i (Γ i)) →
      P w (A i ∩ C A S) = P w (A i) * P w (C A S))
    (hP : ∀ i, P w (A i) ≤ x i * ∏ j ∈ Γ i, (1 - x j)) :
    0 < ∏ i, (1 - x i) ∧ ∏ i, (1 - x i) ≤ P w (univ.filter fun ω => ∀ i, ω ∉ A i) := by
  have hx1' : ∀ j, x j ≤ 1 := fun j => (hx1 j).le
  have hk := key hw Γ hx0 hx1' hind hP
  have h := prod_le_P_C hx1' ∅ univ fun T' _ j _ hjT' => hk _ j (by simpa using hjT')
  rw [C_empty, empty_union] at h
  have hu : P w (univ : Finset Ω) = 1 := hw1
  rw [hu, mul_one] at h
  refine ⟨prod_pos fun i _ => by linarith [hx1 i], ?_⟩
  convert h using 2
  ext ω
  simp [C]

/-- **Symmetric Local Lemma** (Erdős–Lovász 1975): if every event has probability at most `p`,
every dependency neighbourhood has at most `d ≥ 1` elements, and `4 p d ≤ 1`, then with positive
probability none of the events occurs. -/
theorem symmetric_local_lemma (hw : ∀ ω, 0 ≤ w ω) (hw1 : ∑ ω, w ω = 1) (Γ : ι → Finset ι)
    {p : 𝕜} {d : ℕ} (hd : 1 ≤ d) (hΓ : ∀ i, #(Γ i) ≤ d)
    (hind : ∀ i (S : Finset ι), Disjoint S (insert i (Γ i)) →
      P w (A i ∩ C A S) = P w (A i) * P w (C A S))
    (hp : ∀ i, P w (A i) ≤ p) (h4 : 4 * p * d ≤ 1) :
    0 < P w (univ.filter fun ω => ∀ i, ω ∉ A i) := by
  have hd' : (1 : 𝕜) ≤ d := by exact_mod_cast hd
  -- `p ≥ 0` unless there are no events
  by_cases hι : IsEmpty ι
  · have : (univ.filter fun ω : Ω => ∀ i, ω ∉ A i) = univ := by
      ext ω
      have := hι
      simp
    rw [this]
    show 0 < ∑ ω, w ω
    rw [hw1]
    exact one_pos
  obtain ⟨i₀⟩ := not_isEmpty_iff.mp hι
  have hp0 : 0 ≤ p := (P_nonneg hw _).trans (hp i₀)
  have hp4 : 4 * p ≤ 1 := by nlinarith
  refine lt_of_lt_of_le ?_ (lovasz_local_lemma (x := fun _ => 2 * p) hw hw1 Γ
    (fun _ => by linarith) (fun _ => by linarith) hind ?_).2
  · exact prod_pos fun _ _ => by linarith
  · intro i
    rw [prod_const]
    have hb : 1 - #(Γ i) * (2 * p) ≤ (1 - 2 * p) ^ #(Γ i) := by
      have := one_add_mul_le_pow (a := -(2 * p)) (by linarith) #(Γ i)
      rw [← sub_eq_add_neg] at this
      linarith [show (#(Γ i) : 𝕜) * -(2 * p) = -(#(Γ i) * (2 * p)) by ring]
    have hc : (#(Γ i) : 𝕜) ≤ d := by exact_mod_cast hΓ i
    have hhalf : (1 : 𝕜) / 2 ≤ (1 - 2 * p) ^ #(Γ i) := by nlinarith
    have := hp i
    nlinarith

/-- Two fair coins on `Fin 2 × Fin 2`: `coinA 0` = the first shows `0`, `coinA 1` = the second
shows `0`. -/
def coinA (i : Fin 2) : Finset (Fin 2 × Fin 2) :=
  univ.filter fun ω => (if i = 0 then ω.1 else ω.2) = 0

/-- `coinB 0` = the first coin shows `0`, `coinB 1` = the first coin shows `1` (dependent). -/
def coinB (i : Fin 2) : Finset (Fin 2 × Fin 2) :=
  univ.filter fun ω => ω.1 = if i = 0 then 0 else 1

theorem P_quarter (X : Finset (Fin 2 × Fin 2)) :
    P (fun _ => (1 : ℚ) / 4) X = #X / 4 := by
  rw [P, sum_const, nsmul_eq_mul]
  ring

/-- Example: for two independent fair coins (`Γ = ∅`, `x = 1/2`) the lemma gives
`P(neither shows 0) ≥ 1/4`, which is the exact value. -/
theorem coins_example :
    (1 : ℚ) / 4 ≤ P (fun _ => (1 : ℚ) / 4) (univ.filter fun ω => ∀ i, ω ∉ coinA i) := by
  have hcount : ∀ (i : Fin 2) (S : Finset (Fin 2)), Disjoint S (insert i ∅) →
      #(coinA i ∩ C coinA S) * 4 = #(coinA i) * #(C coinA S) := by decide
  have := (lovasz_local_lemma (𝕜 := ℚ) (w := fun _ => 1 / 4) (A := coinA)
    (fun _ => by norm_num) (by rw [sum_const, card_univ]; norm_num [Fintype.card_prod]) (fun _ => ∅)
    (x := fun _ => 1 / 2) (fun _ => by norm_num) (fun _ => by norm_num) ?_ ?_).2
  · rw [prod_const, card_univ, Fintype.card_fin] at this
    norm_num at this ⊢
    exact this
  · intro i S hS
    rw [P_quarter, P_quarter, P_quarter, div_mul_div_comm, div_eq_div_iff (by norm_num) (by norm_num)]
    have := congrArg (fun n : ℕ => (n : ℚ) * 4) (hcount i S hS)
    push_cast at this
    linarith
  · intro i
    have hc : #(coinA i) = 2 := by fin_cases i <;> decide
    rw [P_quarter, prod_empty, hc]
    norm_num

/-- Control: without independence the conclusion fails. `coinB 0` and `coinB 1` each have
probability `1/2 ≤ (1/2) · ∏_∅ (1 − 1/2)`, yet one of them always occurs. -/
theorem dependent_control :
    (∀ i, P (fun _ => (1 : ℚ) / 4) (coinB i) ≤ 1 / 2 * ∏ _j ∈ (∅ : Finset (Fin 2)), (1 - 1 / 2)) ∧
      P (fun _ => (1 : ℚ) / 4) (univ.filter fun ω => ∀ i, ω ∉ coinB i) = 0 := by
  refine ⟨fun i => ?_, ?_⟩
  · have hc : #(coinB i) = 2 := by fin_cases i <;> decide
    rw [P_quarter, prod_empty, hc]
    norm_num
  · have hc : #(univ.filter fun ω => ∀ i, ω ∉ coinB i) = 0 := by decide
    rw [P_quarter, hc]
    norm_num

end GraphClassics.LocalLemma
