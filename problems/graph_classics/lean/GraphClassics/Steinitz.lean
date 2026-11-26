import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Pi
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Data.Fin.VecNotation

/-!
# The Steinitz lemma, with the Grinberg–Sevastyanov constant

**Steinitz (1913); Grinberg–Sevastyanov (1980)**: let `N` be a norm on `ℚ^d` (any function with
`N(x + y) ≤ N x + N y` and `N(c x) = |c| N x`). If `v_1, …, v_n` have `N(v_i) ≤ 1` and sum to `0`,
then they can be ordered so that every partial sum has norm at most `d`.

* `GraphClassics.Steinitz.steinitz`: the theorem; an ordering is a duplicate-free list of all
  indices.
* `GraphClassics.Steinitz.exists_vertex`: the linear-algebra step: a point of the box `[0, 1]^A`
  satisfying `r` linear equations can be moved, keeping the equations, to one with at most `r`
  coordinates strictly between `0` and `1`.

## Proof (Grinberg–Sevastyanov)

Build index sets `A_n ⊃ A_{n−1} ⊃ ⋯ ⊃ A_d`, `|A_k| = k`, each carrying weights `λ ∈ [0, 1]^{A_k}`
with `∑ λ_i v_i = 0` and `∑ λ_i = k − d`. Given `A_k`, the weights `((k − 1 − d)/(k − d)) λ` satisfy
the `d + 1` equations for level `k − 1`; moving to a point with at most `d + 1` fractional
coordinates forces a zero coordinate `i` (else the sum would exceed `k − 1 − d`), and
`A_{k−1} = A_k \ {i}`. Put the removed index at position `k`. Then the `k`-th partial sum is
`∑_{A_k} v_i = ∑_{A_k} (1 − λ_i) v_i`, of norm at most `∑ (1 − λ_i) = d`; the first `d` partial sums
have at most `d` terms.
-/

open Finset

namespace GraphClassics.Steinitz

set_option linter.unusedSectionVars false

variable {n : ℕ}

/-! ### The vertex lemma -/

section Vertex

variable {R : Type*} [Fintype R]

/-- The coordinates of `μ` on `A` strictly between `0` and `1`. -/
def frac (A : Finset (Fin n)) (μ : Fin n → ℚ) : Finset (Fin n) :=
  A.filter fun i => 0 < μ i ∧ μ i < 1

lemma frac_subset (A : Finset (Fin n)) (μ : Fin n → ℚ) : frac A μ ⊆ A := filter_subset _ _

/-- Extension by zero. -/
def ext (F : Finset (Fin n)) : (F → ℚ) →ₗ[ℚ] (Fin n → ℚ) :=
  LinearMap.pi fun u => if h : u ∈ F then LinearMap.proj (⟨u, h⟩ : F) else 0

lemma ext_apply_mem {F : Finset (Fin n)} (z : F → ℚ) {u : Fin n} (h : u ∈ F) :
    ext F z u = z ⟨u, h⟩ := by
  simp [ext, h]

lemma ext_apply_not_mem {F : Finset (Fin n)} (z : F → ℚ) {u : Fin n} (h : u ∉ F) :
    ext F z u = 0 := by
  simp [ext, h]

/-- A nonzero direction on `F` killing `r < |F|` linear forms. -/
lemma exists_direction (a : R → Fin n → ℚ) (F : Finset (Fin n)) (hF : Fintype.card R < #F) :
    ∃ w : Fin n → ℚ, w ≠ 0 ∧ (∀ i ∉ F, w i = 0) ∧ ∀ r, ∑ i ∈ F, a r i * w i = 0 := by
  let L : (F → ℚ) →ₗ[ℚ] (R → ℚ) :=
    (LinearMap.pi fun r => ∑ i ∈ F, a r i • (LinearMap.proj i : (Fin n → ℚ) →ₗ[ℚ] ℚ)) ∘ₗ ext F
  have hker := LinearMap.ker_ne_bot_of_finrank_lt (f := L) (by
    rw [Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card, Fintype.card_coe]
    exact hF)
  obtain ⟨z, hz, hz0⟩ := (Submodule.ne_bot_iff _).1 hker
  refine ⟨ext F z, fun h => hz0 ?_, fun v hv => ext_apply_not_mem z hv, fun r => ?_⟩
  · ext ⟨u, hu⟩
    have := congrFun h u
    rwa [ext_apply_mem z hu] at this
  · have := congrFun (LinearMap.mem_ker.1 hz) r
    simpa [L] using this

/-- **The moving step**: with more fractional coordinates than equations, move along a kernel
direction until a fractional coordinate reaches `0` or `1`. -/
lemma exists_move (a : R → Fin n → ℚ) (A : Finset (Fin n)) (μ : Fin n → ℚ)
    (hμ : ∀ i ∈ A, 0 ≤ μ i ∧ μ i ≤ 1) (hF : Fintype.card R < #(frac A μ)) :
    ∃ μ' : Fin n → ℚ, (∀ i ∈ A, 0 ≤ μ' i ∧ μ' i ≤ 1) ∧
      (∀ r, ∑ i ∈ A, a r i * μ' i = ∑ i ∈ A, a r i * μ i) ∧ #(frac A μ') < #(frac A μ) := by
  set F := frac A μ
  obtain ⟨w, hw0, hwF, hwr⟩ := exists_direction a F hF
  set S := univ.filter fun v => w v ≠ 0
  have hS : S.Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty, filter_eq_empty_iff] at h
    exact hw0 (funext fun v => by simpa using h (mem_univ v))
  have hSF : ∀ i ∈ S, i ∈ F := fun i hi => by
    by_contra h; exact (mem_filter.1 hi).2 (hwF i h)
  have hfr : ∀ i ∈ S, 0 < μ i ∧ μ i < 1 := fun i hi => (mem_filter.1 (hSF i hi)).2
  let lam : Fin n → ℚ := fun v => if 0 < w v then (1 - μ v) / w v else -μ v / w v
  have hlam_pos : ∀ v ∈ S, 0 < lam v := by
    intro v hv
    have h1 := hfr v hv
    simp only [lam]
    split_ifs with hw
    · exact div_pos (by linarith) hw
    · have hw' : w v < 0 := lt_of_le_of_ne (not_lt.1 hw) (mem_filter.1 hv).2
      rw [← neg_div_neg_eq]; exact div_pos (by linarith) (by linarith)
  have hlam_mul : ∀ v ∈ S, lam v * w v = if 0 < w v then 1 - μ v else -μ v := by
    intro v hv
    have hw := (mem_filter.1 hv).2
    simp only [lam]
    split_ifs <;> field_simp
  obtain ⟨v0, hv0, hmin⟩ := exists_min_image S lam hS
  set c := lam v0
  have hc := hlam_pos v0 hv0
  have hsumw : ∀ r, ∑ i ∈ A, a r i * w i = 0 := by
    intro r
    rw [← sum_subset (frac_subset A μ) fun i _ hi => by rw [hwF i hi, mul_zero]]
    exact hwr r
  refine ⟨μ + c • w, fun i hiA => ?_, fun r => ?_, ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hμi := hμ i hiA
    by_cases hv : i ∈ S
    · have hle := hmin i hv
      have hm := hlam_mul i hv
      split_ifs at hm with hw
      · have : c * w i ≤ lam i * w i := mul_le_mul_of_nonneg_right hle hw.le
        constructor <;> nlinarith
      · have hw' : w i < 0 := lt_of_le_of_ne (not_lt.1 hw) (mem_filter.1 hv).2
        have : lam i * w i ≤ c * w i := mul_le_mul_of_nonpos_right hle hw'.le
        constructor <;> nlinarith
    · have : w i = 0 := by simpa [S] using hv
      rw [this, mul_zero, add_zero]
      exact hμi
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, sum_add_distrib]
    rw [show ∑ i ∈ A, a r i * (c * w i) = c * ∑ i ∈ A, a r i * w i by
      rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring, hsumw r, mul_zero, add_zero]
  · have hsub : frac A (μ + c • w) ⊆ F.erase v0 := by
      intro v hv
      obtain ⟨hvA, hv1, hv2⟩ := mem_filter.1 hv
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hv1 hv2
      rw [mem_erase]
      refine ⟨fun h => ?_, ?_⟩
      · subst h
        have hm := hlam_mul v hv0
        split_ifs at hm
        · linarith
        · linarith
      · by_contra hvF
        rw [hwF v hvF, mul_zero, add_zero] at hv1 hv2
        exact hvF (mem_filter.2 ⟨hvA, hv1, hv2⟩)
    exact lt_of_le_of_lt (card_le_card hsub) (card_erase_lt_of_mem (hSF v0 hv0))

/-- **The vertex lemma**: a point of `[0, 1]^A` satisfying linear equations indexed by `R` can be
replaced by one satisfying the same equations with at most `|R|` fractional coordinates. -/
theorem exists_vertex (a : R → Fin n → ℚ) (A : Finset (Fin n)) :
    ∀ μ : Fin n → ℚ, (∀ i ∈ A, 0 ≤ μ i ∧ μ i ≤ 1) → ∃ μ' : Fin n → ℚ,
      (∀ i ∈ A, 0 ≤ μ' i ∧ μ' i ≤ 1) ∧ (∀ r, ∑ i ∈ A, a r i * μ' i = ∑ i ∈ A, a r i * μ i) ∧
      #(frac A μ') ≤ Fintype.card R := by
  intro μ
  induction hm : #(frac A μ) using Nat.strong_induction_on generalizing μ with
  | _ m ih =>
  intro hμ
  by_cases hF : Fintype.card R < #(frac A μ)
  · obtain ⟨μ₁, hμ₁, hs₁, hlt⟩ := exists_move a A μ hμ hF
    obtain ⟨μ₂, hμ₂, hs₂, hle⟩ := ih _ (hm ▸ hlt) μ₁ rfl hμ₁
    exact ⟨μ₂, hμ₂, fun r => (hs₂ r).trans (hs₁ r), hle⟩
  · exact ⟨μ, hμ, fun _ => rfl, not_lt.1 hF⟩

end Vertex

/-! ### The norm and partial sums -/

variable {d : ℕ} (N : (Fin d → ℚ) → ℚ)

/-- The two norm axioms used. -/
structure IsNorm : Prop where
  add_le : ∀ x y, N (x + y) ≤ N x + N y
  smul : ∀ (c : ℚ) x, N (c • x) = |c| * N x

variable {N}

lemma IsNorm.zero (hN : IsNorm N) : N 0 = 0 := by
  have := hN.smul 0 0
  rwa [zero_smul, abs_zero, zero_mul] at this

lemma IsNorm.sum_le (hN : IsNorm N) {ι : Type*} (s : Finset ι) (f : ι → Fin d → ℚ) :
    N (∑ i ∈ s, f i) ≤ ∑ i ∈ s, N (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [hN.zero]
  | insert a s ha ih =>
    rw [sum_insert ha, sum_insert ha]
    exact (hN.add_le _ _).trans (by linarith)

lemma IsNorm.list_sum_le (hN : IsNorm N) (v : Fin n → Fin d → ℚ) (hv : ∀ i, N (v i) ≤ 1)
    (l : List (Fin n)) : N (l.map v).sum ≤ l.length := by
  induction l with
  | nil => simp [hN.zero]
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    exact (hN.add_le _ _).trans (by linarith [hv a])

/-- The number of rows: one per coordinate, and one for the total weight. -/
def coef (v : Fin n → Fin d → ℚ) : Option (Fin d) → Fin n → ℚ
  | none, _ => 1
  | some j, i => v i j

/-- **The level step**: the recursion of Grinberg–Sevastyanov. -/
theorem exists_list (hN : IsNorm N) (v : Fin n → Fin d → ℚ) (hv : ∀ i, N (v i) ≤ 1) :
    ∀ k, ∀ A : Finset (Fin n), #A = k → d ≤ k → ∀ lam : Fin n → ℚ,
      (∀ i ∈ A, 0 ≤ lam i ∧ lam i ≤ 1) → ∑ i ∈ A, lam i • v i = 0 →
      ∑ i ∈ A, lam i = (k : ℚ) - d →
      ∃ l : List (Fin n), l.Nodup ∧ l.toFinset = A ∧ ∀ m, N ((l.take m).map v).sum ≤ d := by
  intro k
  induction k with
  | zero =>
    intro A hA hd _ _ _ _
    refine ⟨[], List.nodup_nil, by rw [card_eq_zero] at hA; simp [hA], fun m => ?_⟩
    simp [hN.zero]
  | succ k ih =>
    intro A hA hd lam hlam hsv hsl
    -- the whole sum
    have hwhole : N (∑ i ∈ A, v i) ≤ d := by
      have h1 : ∑ i ∈ A, v i = ∑ i ∈ A, (1 - lam i) • v i := by
        simp only [sub_smul, one_smul, sum_sub_distrib, hsv, sub_zero]
      rw [h1]
      refine (hN.sum_le _ _).trans ?_
      calc ∑ i ∈ A, N ((1 - lam i) • v i) ≤ ∑ i ∈ A, (1 - lam i) := sum_le_sum fun i hi => by
            rw [hN.smul, abs_of_nonneg (by linarith [(hlam i hi).2])]
            have := hv i
            have : 0 ≤ 1 - lam i := by linarith [(hlam i hi).2]
            nlinarith
        _ = d := by rw [sum_sub_distrib, hsl, sum_const, hA]; simp
    rcases Nat.lt_or_ge d (k + 1) with hlt | hge
    · -- move to level `k`
      have hkd : (0 : ℚ) < (k + 1 : ℕ) - d := by
        have : (d : ℚ) < (k + 1 : ℕ) := by exact_mod_cast hlt
        linarith
      set ρ : ℚ := ((k : ℚ) - d) / ((k + 1 : ℕ) - d)
      have hdk : (d : ℚ) ≤ k := by exact_mod_cast Nat.lt_succ_iff.1 hlt
      have hρ0 : 0 ≤ ρ := div_nonneg (by linarith) hkd.le
      have hρ1 : ρ ≤ 1 := by rw [div_le_one₀ hkd]; push_cast; linarith
      have hbox : ∀ i ∈ A, 0 ≤ (ρ • lam) i ∧ (ρ • lam) i ≤ 1 := by
        intro i hi
        simp only [Pi.smul_apply, smul_eq_mul]
        have := hlam i hi
        exact ⟨mul_nonneg hρ0 this.1, by nlinarith⟩
      obtain ⟨μ, hμ, hμs, hμf⟩ := exists_vertex (coef v) A (ρ • lam) hbox
      have hcard : Fintype.card (Option (Fin d)) = d + 1 := by simp
      rw [hcard] at hμf
      -- the constraints for `μ`
      have hμv : ∑ i ∈ A, μ i • v i = 0 := by
        ext j
        have := hμs (some j)
        simp only [coef] at this
        rw [Finset.sum_apply, Pi.zero_apply]
        simp only [Pi.smul_apply, smul_eq_mul]
        rw [show ∑ i ∈ A, μ i * v i j = ∑ i ∈ A, v i j * μ i from
          sum_congr rfl fun _ _ => mul_comm _ _, this]
        have h0 := congrFun hsv j
        rw [Finset.sum_apply] at h0
        simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h0
        simp only [Pi.smul_apply, smul_eq_mul]
        rw [show ∑ i ∈ A, v i j * (ρ * lam i) = ρ * ∑ i ∈ A, lam i * v i j by
          rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring, h0, mul_zero]
      have hμl : ∑ i ∈ A, μ i = (k : ℚ) - d := by
        have := hμs none
        simp only [coef, one_mul, Pi.smul_apply, smul_eq_mul] at this
        rw [this, ← mul_sum, hsl]
        simp only [ρ]
        field_simp
      -- a zero coordinate
      obtain ⟨i0, hi0, hμ0⟩ : ∃ i ∈ A, μ i = 0 := by
        by_contra hno
        push Not at hno
        set O := A.filter fun i => μ i = 1
        have hpos : ∀ i ∈ A, 0 < μ i := fun i hi => lt_of_le_of_ne (hμ i hi).1 (hno i hi).symm
        have hsplit : A = O ∪ frac A μ := by
          ext i
          simp only [O, frac, mem_union, mem_filter]
          constructor
          · intro hi
            rcases eq_or_lt_of_le (hμ i hi).2 with h | h
            · exact Or.inl ⟨hi, h⟩
            · exact Or.inr ⟨hi, hpos i hi, h⟩
          · rintro (h | h) <;> exact h.1
        have hdisj : Disjoint O (frac A μ) := by
          rw [Finset.disjoint_left]
          intro i h1 h2
          have := (mem_filter.1 h1).2
          have := (mem_filter.1 h2).2.2
          linarith
        have hsum := hμl
        rw [hsplit, sum_union hdisj, sum_congr rfl fun i hi => (mem_filter.1 hi).2, sum_const,
          nsmul_eq_mul, mul_one] at hsum
        have hcardA := hA
        rw [hsplit, card_union_of_disjoint hdisj] at hcardA
        rcases (frac A μ).eq_empty_or_nonempty with he | he
        · have h1 : ∑ i ∈ frac A μ, μ i = 0 := by rw [he, sum_empty]
          have h2 : #(frac A μ) = 0 := by rw [he, card_empty]
          have : ((#O : ℕ) : ℚ) = (k + 1 : ℕ) := by rw [← hcardA, h2, add_zero]
          push_cast at this
          linarith
        · have hfpos : 0 < ∑ i ∈ frac A μ, μ i :=
            sum_pos (fun i hi => (mem_filter.1 hi).2.1) he
          have : ((#O : ℕ) : ℚ) + #(frac A μ) = (k + 1 : ℕ) := by rw [← hcardA]; push_cast; ring
          have hf : ((#(frac A μ) : ℕ) : ℚ) ≤ d + 1 := by exact_mod_cast hμf
          push_cast at this
          linarith
      -- recurse on `A \ {i0}`
      obtain ⟨l', hnd, hset, hpart⟩ := ih (A.erase i0) (by rw [card_erase_of_mem hi0, hA]; rfl)
        (Nat.lt_succ_iff.1 hlt) μ (fun i hi => hμ i (mem_of_mem_erase hi))
        (by rw [← sum_erase_add _ _ hi0, hμ0, zero_smul, add_zero] at hμv; exact hμv)
        (by rw [← sum_erase_add _ _ hi0, hμ0, add_zero] at hμl; exact hμl)
      have hi0l : i0 ∉ l' := by
        intro h
        have := List.mem_toFinset.2 h
        rw [hset] at this
        exact (notMem_erase i0 A) this
      refine ⟨l' ++ [i0], List.nodup_append.2 ⟨hnd, List.nodup_singleton _, ?_⟩, ?_, fun m => ?_⟩
      · simp only [List.mem_singleton]
        rintro a ha b rfl
        rintro rfl
        exact hi0l ha
      · rw [List.toFinset_append, hset]
        simp [insert_erase hi0]
      · have hlen : l'.length = k := by
          have := List.toFinset_card_of_nodup hnd
          rw [hset, card_erase_of_mem hi0, hA] at this
          omega
        rcases le_or_gt m k with hm | hm
        · rw [List.take_append_of_le_length (by omega)]
          exact hpart m
        · rw [List.take_of_length_le (by simp; omega)]
          have hsum : ((l' ++ [i0]).map v).sum = ∑ i ∈ A, v i := by
            rw [← List.sum_toFinset _ (List.nodup_append.2 ⟨hnd, List.nodup_singleton _, by
              simp only [List.mem_singleton]; rintro a ha b rfl; rintro rfl; exact hi0l ha⟩)]
            rw [List.toFinset_append, hset]
            simp [insert_erase hi0]
          rw [hsum]
          exact hwhole
    · -- `k + 1 = d`: any order works
      have hkd : k + 1 = d := le_antisymm hge hd
      obtain ⟨l, hnd, hset⟩ : ∃ l : List (Fin n), l.Nodup ∧ l.toFinset = A :=
        ⟨A.toList, A.nodup_toList, A.toList_toFinset⟩
      refine ⟨l, hnd, hset, fun m => ?_⟩
      refine (hN.list_sum_le v hv _).trans ?_
      have hlen : l.length = k + 1 := by
        have := List.toFinset_card_of_nodup hnd
        rw [hset, hA] at this
        omega
      have : (l.take m).length ≤ d := by rw [List.length_take]; omega
      exact_mod_cast this

/-- **The Steinitz lemma** with the Grinberg–Sevastyanov constant: if `N(v_i) ≤ 1` and
`∑ v_i = 0` in `ℚ^d`, some ordering of the `v_i` has every partial sum of norm at most `d`. -/
theorem steinitz (hN : IsNorm N) (v : Fin n → Fin d → ℚ) (hv : ∀ i, N (v i) ≤ 1)
    (hsum : ∑ i, v i = 0) :
    ∃ l : List (Fin n), l.Nodup ∧ l.toFinset = univ ∧ ∀ m, N ((l.take m).map v).sum ≤ d := by
  rcases le_or_gt d n with hdn | hnd
  · rcases Nat.eq_zero_or_pos n with hn | hn
    · subst hn
      refine ⟨[], List.nodup_nil, by simp, fun m => by simp [hN.zero]⟩
    have hnq : (0 : ℚ) < n := by exact_mod_cast hn
    set c : ℚ := ((n : ℚ) - d) / n
    have hdq : (d : ℚ) ≤ n := by exact_mod_cast hdn
    refine exists_list hN v hv n univ (by simp) hdn (fun _ => c) (fun i _ => ⟨?_, ?_⟩) ?_ ?_
    · exact div_nonneg (by linarith) hnq.le
    · rw [div_le_one₀ hnq]; have : (0 : ℚ) ≤ d := Nat.cast_nonneg d
      linarith
    · rw [← smul_sum, hsum, smul_zero]
    · rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      simp only [c]
      field_simp
  · obtain ⟨l, hl, hset⟩ : ∃ l : List (Fin n), l.Nodup ∧ l.toFinset = univ :=
      ⟨univ.toList, univ.nodup_toList, univ.toList_toFinset⟩
    refine ⟨l, hl, hset, fun m => (hN.list_sum_le v hv _).trans ?_⟩
    have hlen : l.length = n := by
      have := List.toFinset_card_of_nodup hl
      rw [hset, card_univ, Fintype.card_fin] at this
      omega
    have : (l.take m).length ≤ d := by rw [List.length_take]; omega
    exact_mod_cast this

/-- The absolute value on `ℚ¹`. -/
def absNorm : (Fin 1 → ℚ) → ℚ := fun x => |x 0|

lemma isNorm_absNorm : IsNorm absNorm :=
  ⟨fun x y => by simp only [absNorm, Pi.add_apply]; exact abs_add_le _ _,
    fun c x => by simp only [absNorm, Pi.smul_apply, smul_eq_mul]; exact abs_mul _ _⟩

/-- Non-vacuity: for `1, 1, −1, −1` on the line the given order reaches the partial sum `2`, while
some order keeps every partial sum in `[−1, 1]`. -/
theorem line_example :
    absNorm ((([0, 1] : List (Fin 4)).map
      (![![1], ![1], ![-1], ![-1]] : Fin 4 → Fin 1 → ℚ)).sum) = 2 ∧
    ∃ l : List (Fin 4), l.Nodup ∧ l.toFinset = univ ∧ ∀ m,
      absNorm ((l.take m).map (![![1], ![1], ![-1], ![-1]] : Fin 4 → Fin 1 → ℚ)).sum ≤ 1 := by
  refine ⟨by simp [absNorm]; norm_num, ?_⟩
  have h := steinitz isNorm_absNorm (![![1], ![1], ![-1], ![-1]] : Fin 4 → Fin 1 → ℚ)
    (fun i => by fin_cases i <;> simp [absNorm]) (by ext j; fin_cases j; simp [Fin.sum_univ_four])
  simpa using h

/-- Control: the vectors must sum to zero. For `1, 1` on the line every order ends at `2 > 1`. -/
theorem sum_control (l : List (Fin 2)) (hl : l.Nodup) (hset : l.toFinset = univ) :
    absNorm ((l.take l.length).map (![![1], ![1]] : Fin 2 → Fin 1 → ℚ)).sum = 2 := by
  rw [List.take_length, ← List.sum_toFinset _ hl, hset]
  simp [absNorm, Fin.sum_univ_two]
  norm_num

end GraphClassics.Steinitz
