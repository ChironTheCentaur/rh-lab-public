import GraphClassics.CompleteEdgeColoring
import GraphClassics.StarRamsey
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Ramsey numbers of stars in `t` colours

For `t ≥ 1` and `n₁, …, n_t ≥ 1`,
`R(K_{1,n₁}, …, K_{1,n_t}) = ∑ (nᵢ - 1) + θ`, where `θ = 1` if the number of even `nᵢ` is even and
positive and `θ = 2` otherwise: every `t`-colouring of the edges of `K_N` with
`N = ∑ (nᵢ - 1) + θ` has a vertex with `nᵢ` edges of some colour `i`, and `K_(N-1)` has a colouring
with none. This is the theorem of S. Burr and J. Roberts, "On Ramsey numbers for stars", Utilitas
Math. 4 (1973), 217–220, as stated in Theorem 1.1 of arXiv:2308.07194 (read 2026-10-14), which
assumes every `nᵢ > 1`; the proof here also allows `nᵢ = 1`. The Burr–Roberts paper itself was not
checked.

A colouring is a symmetric `f : V → V → Fin t` (its value at `(v, v)` is ignored), and
`deg f v i` counts the `w ≠ v` with `f v w = i`.

* `GraphClassics.StarRamseyColours.exists_star`: the upper bound.
* `GraphClassics.StarRamseyColours.exists_no_star`: the lower bound.
* `GraphClassics.StarRamseyColours.two_colours`: for `t = 2` the value is `n + m - ε n m` of
  `GraphClassics.StarRamsey`.

## Proof

If every colour-`i` degree is at most `nᵢ - 1`, the `N - 1` edges at a vertex give
`N - 1 ≤ ∑ (nᵢ - 1)`. That settles `θ = 2`. For `θ = 1` every colour degree is exact, `N` is odd,
and a colour with `nᵢ` even has the odd degree `nᵢ - 1` at all `N` vertices, against the
handshake lemma. For the lower bound, on `2m + 2` vertices the round-robin 1-factorization
(`GraphClassics.CompleteEdgeColoring.evenColor`) gives `2m + 1` perfect matchings, grouped into
colour classes of any sizes summing to `2m + 1`; on `2m + 1` vertices the circulant offset classes
`{±1}, …, {±m}` are `m` 2-factors, grouped into classes of any even degrees summing to `2m`. The
parity condition in `θ` decides which of the two is needed.
-/

set_option linter.unusedSectionVars false

namespace GraphClassics.StarRamseyColours

open Finset

variable {t : ℕ}

/-- The number of `w ≠ v` with `f v w = i`: the colour-`i` degree of `v`. -/
def deg {V : Type*} [Fintype V] [DecidableEq V] (f : V → V → Fin t) (v : V) (i : Fin t) : ℕ :=
  #{w | v ≠ w ∧ f v w = i}

/-- `1` when the number of even `n i` is even and positive, else `2`. -/
def θ (n : Fin t → ℕ) : ℕ :=
  if #{i | Even (n i)} ≠ 0 ∧ Even #{i | Even (n i)} then 1 else 2

lemma sum_deg {V : Type*} [Fintype V] [DecidableEq V] (f : V → V → Fin t) (v : V) :
    ∑ i, deg f v i = Fintype.card V - 1 := by
  unfold deg
  have h := card_eq_sum_card_fiberwise (f := f v) (s := univ.filter fun w => v ≠ w)
    (t := univ) (fun _ _ => mem_univ _)
  simp only [filter_filter] at h
  rw [← h, filter_ne, card_erase_of_mem (mem_univ _), card_univ]

lemma sum_mod_two (d : Fin t → ℕ) : (∑ i, d i) % 2 = #{i | Odd (d i)} % 2 := by
  rw [Finset.sum_nat_mod, card_filter]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rcases Nat.even_or_odd (d i) with h | h
  · simp [Nat.not_odd_iff_even.mpr h, Nat.even_iff.mp h]
  · simp [h, Nat.odd_iff.mp h]

/-- Colour class `j` as a graph. -/
def cg {V : Type*} [Fintype V] [DecidableEq V] (f : V → V → Fin t) (hf : ∀ v w, f v w = f w v)
    (j : Fin t) : SimpleGraph V where
  Adj v w := v ≠ w ∧ f v w = j
  symm := ⟨fun v w ⟨h1, h2⟩ => ⟨h1.symm, (hf w v).trans h2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance {V : Type*} [Fintype V] [DecidableEq V] (f : V → V → Fin t) (hf : ∀ v w, f v w = f w v)
    (j : Fin t) : DecidableRel (cg f hf j).Adj := fun v w => by
  unfold cg; infer_instance

lemma degree_cg {V : Type*} [Fintype V] [DecidableEq V] (f : V → V → Fin t)
    (hf : ∀ v w, f v w = f w v) (j : Fin t) (v : V) : (cg f hf j).degree v = deg f v j := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset_eq_filter]
  rfl

/-- **Upper bound** (Burr–Roberts): if every `n i ≥ 1` and there are at least
`∑ (n i - 1) + θ n` vertices, some vertex has `n i` edges of some colour `i`. -/
theorem exists_star {V : Type*} [Fintype V] [DecidableEq V] (f : V → V → Fin t)
    (hf : ∀ v w, f v w = f w v) {n : Fin t → ℕ} (hn : ∀ i, 1 ≤ n i)
    (hN : ∑ i, (n i - 1) + θ n ≤ Fintype.card V) : ∃ v i, n i ≤ deg f v i := by
  by_contra h
  push Not at h
  have hV : 0 < Fintype.card V := by unfold θ at hN; split_ifs at hN <;> omega
  obtain ⟨v₀⟩ : Nonempty V := Fintype.card_pos_iff.mp hV
  have hle : ∀ v, Fintype.card V - 1 ≤ ∑ i, (n i - 1) := fun v => by
    rw [← sum_deg f v]; exact sum_le_sum fun i _ => by have := h v i; omega
  have hodd : #{i | Odd (n i - 1)} = #{i | Even (n i)} := by
    congr 1; ext i; simp only [mem_filter, mem_univ, true_and]
    have := hn i
    constructor
    · rintro ⟨a, ha⟩; exact ⟨a + 1, by omega⟩
    · rintro ⟨a, ha⟩; exact ⟨a - 1, by omega⟩
  have hpar := sum_mod_two fun i => n i - 1
  simp only [hodd] at hpar
  unfold θ at hN
  split_ifs at hN with hθ
  · have := hle v₀
    have hc : Fintype.card V = ∑ i, (n i - 1) + 1 := by omega
    obtain ⟨j, hj⟩ : ∃ j, Even (n j) := by
      obtain ⟨j, hj⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hθ.1)
      exact ⟨j, (mem_filter.mp hj).2⟩
    have hexact : ∀ v, deg f v j = n j - 1 := by
      intro v
      by_contra hne
      have hlt : deg f v j < n j - 1 := by have := h v j; omega
      have : Fintype.card V - 1 < ∑ i, (n i - 1) := by
        rw [← sum_deg f v]
        exact sum_lt_sum (fun i _ => by have := h v i; omega) ⟨j, mem_univ _, hlt⟩
      omega
    have hsum := (cg f hf j).sum_degrees_eq_twice_card_edges
    rw [sum_congr rfl fun v _ => (degree_cg f hf j v).trans (hexact v), sum_const, card_univ,
      smul_eq_mul, hc] at hsum
    have h1 : Odd (∑ i, (n i - 1) + 1) := by
      obtain ⟨a, ha⟩ := hθ.2
      exact ⟨(∑ i, (n i - 1)) / 2, by omega⟩
    have h2 : Odd (n j - 1) := by
      obtain ⟨a, ha⟩ := hj; have := hn j; exact ⟨a - 1, by omega⟩
    have := Nat.odd_mul.mpr ⟨h1, h2⟩
    rw [hsum] at this
    exact (Nat.not_odd_iff_even.mpr (even_two_mul _)) this
  · have := hle v₀; omega

/-! ### Constructions -/

/-- Transporting a colouring along an equivalence keeps all colour degrees. -/
lemma deg_equiv {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    (e : V ≃ W) (f : W → W → Fin t) (v : V) (i : Fin t) :
    deg (fun a b => f (e a) (e b)) v i = deg f (e v) i := by
  unfold deg
  refine card_nbij' e e.symm ?_ ?_ ?_ ?_
  · intro w hw; simp only [coe_filter, Set.mem_ofPred_eq, mem_univ, true_and] at hw ⊢
    exact ⟨fun h => hw.1 (e.injective h), hw.2⟩
  · intro w hw; simp only [coe_filter, Set.mem_ofPred_eq, mem_univ, true_and] at hw ⊢
    refine ⟨fun h => hw.1 ?_, by simpa using hw.2⟩
    rw [h, Equiv.apply_symm_apply]
  · intro w _; simp
  · intro w _; simp

/-- Grouping the colours of a colouring in which every vertex sees every colour `r` times. -/
lemma deg_comp {W C : Type*} [Fintype W] [DecidableEq W] [Fintype C] [DecidableEq C]
    (col : W → W → C) (r : ℕ) (hr : ∀ v c, #{w | v ≠ w ∧ col v w = c} = r)
    (g : C → Fin t) (v : W) (i : Fin t) :
    deg (fun a b => g (col a b)) v i = r * #{c | g c = i} := by
  unfold deg
  rw [card_eq_sum_card_fiberwise (f := col v) (t := univ.filter fun c => g c = i)]
  · rw [sum_congr rfl fun c hc => ?_, sum_const, smul_eq_mul, mul_comm]
    rw [filter_filter, ← hr v c]
    congr 1; ext w
    simp only [mem_filter, mem_univ, true_and] at hc ⊢
    constructor
    · rintro ⟨⟨h1, _⟩, h2⟩; exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨⟨h1, h2 ▸ hc⟩, h2⟩
  · intro w hw
    have hw' : w ∈ univ.filter (fun x => v ≠ x ∧ g (col v x) = i) := hw
    simp only [mem_filter, mem_univ, true_and] at hw' ⊢
    simp [hw'.2]

/-- A map `Fin K → Fin t` with prescribed fibre sizes. -/
lemma exists_fibres (s : Fin t → ℕ) {K : ℕ} (hK : ∑ i, s i = K) :
    ∃ g : Fin K → Fin t, ∀ i, #{c | g c = i} = s i := by
  subst hK
  refine ⟨fun c => (finSigmaFinEquiv.symm c).1, fun i => ?_⟩
  rw [← card_fin (s i)]
  symm
  refine card_bij (fun j _ => finSigmaFinEquiv ⟨i, j⟩) ?_ ?_ ?_
  · intro j _; simp
  · intro j _ j' _ h
    have := finSigmaFinEquiv.injective h
    simpa using this
  · intro c hc
    simp only [mem_filter, mem_univ, true_and] at hc
    obtain ⟨⟨i', j⟩, rfl⟩ := finSigmaFinEquiv.surjective c
    simp only [Equiv.symm_apply_apply] at hc
    subst hc
    exact ⟨j, mem_univ _, rfl⟩

/-- In the round-robin colouring of `K_{2m+2}`, every vertex has exactly one edge of each
colour. -/
lemma evenColor_count (m : ℕ) (v : Option (Fin (2 * m + 1))) (c : Fin (2 * m + 1)) :
    #{w | v ≠ w ∧ CompleteEdgeColoring.evenColor v w = c} = 1 := by
  have huniq : ∀ p q, v ≠ p → v ≠ q → CompleteEdgeColoring.evenColor v p = c →
      CompleteEdgeColoring.evenColor v q = c → p = q := by
    intro p q hpv hqv hp hq
    have hc := hp.trans hq.symm
    rcases v with _ | v <;> rcases p with _ | a <;> rcases q with _ | b <;>
      simp only [CompleteEdgeColoring.evenColor] at hc
    · exact absurd rfl hpv
    · exact absurd rfl hpv
    · exact absurd rfl hqv
    · rw [CompleteEdgeColoring.double_inj hc]
    · rfl
    · exact absurd (congrArg some (add_left_cancel hc)) hqv
    · exact absurd (congrArg some (add_left_cancel hc).symm) hpv
    · rw [add_left_cancel hc]
  obtain ⟨w, hvw, hw⟩ : ∃ w, v ≠ w ∧ CompleteEdgeColoring.evenColor v w = c := by
    rcases v with _ | a
    · have hsurj : Function.Surjective fun b : Fin (2 * m + 1) => b + b :=
        Finite.injective_iff_surjective.mp fun a b h => CompleteEdgeColoring.double_inj h
      obtain ⟨b, hb⟩ := hsurj c
      exact ⟨some b, by simp, hb⟩
    · by_cases h : a + a = c
      · exact ⟨none, by simp, h⟩
      · refine ⟨some (c - a), fun e => h ?_, by simp [CompleteEdgeColoring.evenColor]⟩
        have := Option.some_injective _ e
        nth_rw 2 [this]; exact add_sub_cancel a c
  rw [card_eq_one]
  refine ⟨w, eq_singleton_iff_unique_mem.mpr ⟨by simp [hvw, hw], fun q hq => ?_⟩⟩
  simp only [mem_filter, mem_univ, true_and] at hq
  exact huniq q w hq.1 hvw hq.2 hw

/-- The offset class of `x` in `ℤ / (2m + 1)`: `x` and `-x` get the same class. -/
def cls {m : ℕ} (hm : 1 ≤ m) (x : Fin (2 * m + 1)) : Fin m :=
  ⟨if (x : ℕ) ≤ m then (x : ℕ) - 1 else 2 * m - x, by
    have := x.isLt; split_ifs <;> omega⟩

lemma cls_sub_comm {m : ℕ} (hm : 1 ≤ m) (a b : Fin (2 * m + 1)) :
    cls hm (b - a) = cls hm (a - b) := by
  rcases lt_trichotomy (a : ℕ) b with hlt | heq | hlt
  · have e1 : ((b - a : Fin _) : ℕ) = b - a := Fin.coe_sub_iff_le.mpr (Fin.le_def.mpr hlt.le)
    have e2 : ((a - b : Fin _) : ℕ) = 2 * m + 1 + a - b :=
      Fin.coe_sub_iff_lt.mpr (Fin.lt_def.mpr hlt)
    apply Fin.ext; simp only [cls, e1, e2]; split_ifs <;> omega
  · rw [Fin.ext heq]
  · have e1 : ((b - a : Fin _) : ℕ) = 2 * m + 1 + b - a :=
      Fin.coe_sub_iff_lt.mpr (Fin.lt_def.mpr hlt)
    have e2 : ((a - b : Fin _) : ℕ) = a - b := Fin.coe_sub_iff_le.mpr (Fin.le_def.mpr hlt.le)
    apply Fin.ext; simp only [cls, e1, e2]; split_ifs <;> omega

/-- In the circulant colouring of `K_{2m+1}` by offset class, every vertex has exactly two edges
of each class. -/
lemma cls_count {m : ℕ} (hm : 1 ≤ m) (v : Fin (2 * m + 1)) (c : Fin m) :
    #{w | v ≠ w ∧ cls hm (w - v) = c} = 2 := by
  have h1 : #{w | v ≠ w ∧ cls hm (w - v) = c} = #{x : Fin (2 * m + 1) | x ≠ 0 ∧ cls hm x = c} := by
    refine card_nbij' (fun w => w - v) (fun x => x + v) ?_ ?_ ?_ ?_
    · intro w hw; simp only [coe_filter, Set.mem_ofPred_eq, mem_univ, true_and] at hw ⊢
      exact ⟨sub_ne_zero.mpr (Ne.symm hw.1), hw.2⟩
    · intro x hx; simp only [coe_filter, Set.mem_ofPred_eq, mem_univ, true_and] at hx ⊢
      refine ⟨fun h => hx.1 ?_, by simpa using hx.2⟩
      have : x + v - v = v - v := by rw [← h]
      simpa using this
    · intro w _; simp
    · intro x _; simp
  rw [h1, ← card_map Fin.valEmbedding]
  have h2 : (univ.filter fun x : Fin (2 * m + 1) => x ≠ 0 ∧ cls hm x = c).map Fin.valEmbedding =
      {(c : ℕ) + 1, 2 * m - c} := by
    ext k
    simp only [mem_map, mem_filter, mem_univ, true_and, Fin.valEmbedding_apply, mem_insert,
      mem_singleton]
    have hc := c.isLt
    constructor
    · rintro ⟨x, ⟨hx0, hx⟩, rfl⟩
      have hx0' : (x : ℕ) ≠ 0 := fun h => hx0 (Fin.ext h)
      have hcv := congrArg Fin.val hx
      simp only [cls, Fin.val_mk] at hcv
      have hxl := x.isLt
      split_ifs at hcv <;> omega
    · intro hk
      have hkl : k < 2 * m + 1 := by omega
      refine ⟨⟨k, hkl⟩, ⟨fun h => ?_, ?_⟩, rfl⟩
      · have := congrArg Fin.val h; simp at this; omega
      · apply Fin.ext; simp only [cls, Fin.val_mk]; split_ifs <;> omega
  rw [h2, card_insert_of_notMem (by simp only [mem_singleton]; have := c.isLt; omega),
    card_singleton]

/-- Colourings with prescribed colour degrees: on `2m + 2` vertices any degrees summing to
`2m + 1`. -/
lemma realize_even {V : Type*} [Fintype V] [DecidableEq V] (m : ℕ)
    (hV : Fintype.card V = 2 * m + 1 + 1) (s : Fin t → ℕ) (hs : ∑ i, s i = 2 * m + 1) :
    ∃ f : V → V → Fin t, (∀ v w, f v w = f w v) ∧ ∀ v i, deg f v i = s i := by
  obtain ⟨g, hg⟩ := exists_fibres s hs
  let e : V ≃ Option (Fin (2 * m + 1)) := (Fintype.equivFinOfCardEq hV).trans (finSuccEquiv _)
  refine ⟨fun a b => g (CompleteEdgeColoring.evenColor (e a) (e b)), fun a b => by
    show g _ = g _; rw [CompleteEdgeColoring.evenColor_comm], fun v i => ?_⟩
  rw [deg_equiv e (fun p q => g (CompleteEdgeColoring.evenColor p q)) v i,
    deg_comp _ 1 (evenColor_count m) g, hg, one_mul]

/-- On `2m + 1` vertices (`m ≥ 1`), any even degrees summing to `2m`. -/
lemma realize_odd {V : Type*} [Fintype V] [DecidableEq V] {m : ℕ} (hm : 1 ≤ m)
    (hV : Fintype.card V = 2 * m + 1) (s : Fin t → ℕ) (hs : ∑ i, s i = m) :
    ∃ f : V → V → Fin t, (∀ v w, f v w = f w v) ∧ ∀ v i, deg f v i = 2 * s i := by
  obtain ⟨g, hg⟩ := exists_fibres s hs
  let e : V ≃ Fin (2 * m + 1) := Fintype.equivFinOfCardEq hV
  refine ⟨fun a b => g (cls hm (e b - e a)), fun a b => by show g _ = g _; rw [cls_sub_comm],
    fun v i => ?_⟩
  rw [deg_equiv e (fun p q => g (cls hm (q - p))) v i,
    deg_comp (fun p q => cls hm (q - p)) 2 (cls_count hm) g, hg]

/-- **Lower bound** (Burr–Roberts): for `t ≥ 1` colours and every `n i ≥ 1`, the complete graph on
`∑ (n i - 1) + θ n - 1` vertices has a `t`-colouring of its edges in which every vertex has fewer
than `n i` edges of each colour `i`. -/
theorem exists_no_star (ht : 0 < t) {n : Fin t → ℕ} (hn : ∀ i, 1 ≤ n i) :
    ∃ f : Fin (∑ i, (n i - 1) + θ n - 1) → Fin (∑ i, (n i - 1) + θ n - 1) → Fin t,
      (∀ v w, f v w = f w v) ∧ ∀ v i, deg f v i < n i := by
  have hodd : #{i | Odd (n i - 1)} = #{i | Even (n i)} := by
    congr 1; ext i; simp only [mem_filter, mem_univ, true_and]
    have := hn i
    constructor
    · rintro ⟨a, ha⟩; exact ⟨a + 1, by omega⟩
    · rintro ⟨a, ha⟩; exact ⟨a - 1, by omega⟩
  have hpar := sum_mod_two fun i => n i - 1
  simp only [hodd] at hpar
  set D := ∑ i, (n i - 1) with hD
  by_cases hθ : #{i | Even (n i)} ≠ 0 ∧ Even #{i | Even (n i)}
  · rw [show θ n = 1 by unfold θ; split_ifs; rfl]
    -- `D` is even and positive; lower one odd degree by one
    obtain ⟨j, hj⟩ : ∃ j, Even (n j) := by
      obtain ⟨j, hj⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hθ.1)
      exact ⟨j, (mem_filter.mp hj).2⟩
    have hj2 : 2 ≤ n j := by obtain ⟨a, ha⟩ := hj; have := hn j; omega
    have hDj : n j - 1 ≤ D := single_le_sum (f := fun i => n i - 1) (fun _ _ => Nat.zero_le _)
      (mem_univ j)
    obtain ⟨a, ha⟩ := hθ.2
    let s : Fin t → ℕ := fun i => n i - 1 - if i = j then 1 else 0
    have h1 : ∑ i, (if i = j then 1 else 0 : ℕ) = 1 := by simp
    have hs : ∑ i, s i + 1 = D := by
      rw [← h1, hD, ← sum_add_distrib]
      refine sum_congr rfl fun i _ => ?_
      simp only [s]
      split_ifs with h
      · subst h; omega
      · omega
    obtain ⟨f, hf, hdeg⟩ := realize_even (V := Fin (D + 1 - 1)) (D / 2 - 1)
      (by rw [Fintype.card_fin]; omega) s (by omega)
    refine ⟨f, hf, fun v i => ?_⟩
    rw [hdeg]; simp only [s]; have := hn i; omega
  · rw [show θ n = 2 by unfold θ; split_ifs; rfl]
    rcases Nat.even_or_odd D with ⟨a, ha⟩ | ⟨a, ha⟩
    · -- every `n i` is odd, so every `n i - 1` is even
      have hK : #{i | Even (n i)} = 0 := by
        by_contra hK; exact hθ ⟨hK, Nat.even_iff.mpr (by omega)⟩
      have hall : ∀ i, Even (n i - 1) := fun i => by
        have : i ∉ univ.filter (fun i => Even (n i)) := by
          rw [card_eq_zero.mp hK]; exact notMem_empty i
        simp only [mem_filter, mem_univ, true_and, Nat.not_even_iff_odd] at this
        obtain ⟨b, hb⟩ := this; exact ⟨b, by omega⟩
      rcases Nat.eq_zero_or_pos a with ha0 | ha0
      · refine ⟨fun _ _ => ⟨0, ht⟩, fun _ _ => rfl, fun v i => ?_⟩
        have : deg (fun _ _ => (⟨0, ht⟩ : Fin t)) v i = 0 := by
          unfold deg
          rw [card_eq_zero, filter_eq_empty_iff]
          intro w _ h
          apply h.1
          have h1 := v.isLt; have h2 := w.isLt
          exact Fin.ext (by omega)
        rw [this]; exact hn i
      have hs : ∑ i, (n i - 1) / 2 = a := by
        have : ∑ i, (n i - 1) = ∑ i, 2 * ((n i - 1) / 2) := sum_congr rfl fun i _ => by
          obtain ⟨b, hb⟩ := hall i; omega
        rw [← mul_sum] at this
        omega
      obtain ⟨f, hf, hdeg⟩ := realize_odd (V := Fin (D + 2 - 1)) ha0
        (by rw [Fintype.card_fin]; omega) (fun i => (n i - 1) / 2) hs
      refine ⟨f, hf, fun v i => ?_⟩
      rw [hdeg]; obtain ⟨b, hb⟩ := hall i; have := hn i; omega
    · obtain ⟨f, hf, hdeg⟩ := realize_even (V := Fin (D + 2 - 1)) a
        (by rw [Fintype.card_fin]; omega) (fun i => n i - 1) (by omega)
      refine ⟨f, hf, fun v i => ?_⟩
      rw [hdeg]; have := hn i; omega

/-- Examples of `θ`: two even stars give `1`, three give `2`, odd stars give `2`. -/
theorem theta_examples : θ ![2, 2] = 1 ∧ θ ![2, 2, 2] = 2 ∧ θ ![3, 5] = 2 := by decide

/-- For two colours the value agrees with `GraphClassics.StarRamsey`: `n + m - ε n m`. -/
theorem two_colours {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) :
    ∑ i, (![n, m] i - 1) + θ ![n, m] = n + m - StarRamsey.ε n m := by
  have hK : #{i | Even (![n, m] i)} = (if Even n then 1 else 0) + (if Even m then 1 else 0) := by
    rw [card_filter, Fin.sum_univ_two]; rfl
  rw [Fin.sum_univ_two]
  unfold θ StarRamsey.ε
  rw [hK]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  rcases Nat.even_or_odd n with ⟨a, ha⟩ | ⟨a, ha⟩ <;>
    rcases Nat.even_or_odd m with ⟨b, hb⟩ | ⟨b, hb⟩ <;>
    simp [Nat.even_iff, ha, hb] <;> omega

end GraphClassics.StarRamseyColours
