import Mathlib.FieldTheory.Finite.Polynomial
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Algebra.Field.ZMod
import Mathlib.Combinatorics.Additive.AP.Three.Defs

/-!
# The cap set theorem (Ellenberg–Gijswijt 2017)

A *cap set* `A ⊆ 𝔽₃ⁿ` contains no three-term arithmetic progression; equivalently, every solution
of `a + b + c = 0` with `a, b, c ∈ A` is trivial (`a = b = c`).

* `GraphClassics.CapSet.card_le_of_capFree`: **Ellenberg–Gijswijt**: a cap set has at most
  `3 · |expSet n (2n/3)|` points, where `expSet n k` is the set of exponent vectors
  `α ∈ {0,1,2}ⁿ` with `∑ α i ≤ k` (the reduced monomials of degree at most `k`). This is the
  bound that gives `|A| = O(2.756ⁿ)`.
* `GraphClassics.CapSet.exists_split_eval`: the **Croot–Lev–Pach** splitting: if every monomial
  of `p` has degree at most `2k + 1`, then `p(x + y)` is a sum of `|expSet n k|` terms
  `x^α F_α(y)` and `|expSet n k|` terms `G_α(x) y^α` (over `𝔽₃`, using `x³ = x`).
* `GraphClassics.CapSet.exists_card_support_ge`: a `D`-dimensional space of functions contains
  a function with at least `D` nonzero values.

## Proof

Let `d = 2t + 1` with `t = ⌊2n/3⌋`. The reduced polynomials of degree at most `d` that vanish
off `A` form a space of dimension at least `m_d − (3ⁿ − |A|)`, and contain some `P` with at least
that many nonzero values. The `A × A` matrix `P(−a − b)` is diagonal (if `−a − b ∈ A` then
`a + b + (−a − b) = 0` forces `a = b`, and `−2a = a`), so its rank is the number of nonzero
values of `P`; the splitting bounds the rank by `2 m_t`. Finally `3ⁿ − m_d ≤ m_t` by
`α ↦ 2 − α`, so `|A| ≤ 3 m_t`. Evaluation is injective on reduced polynomials by Mathlib's
`MvPolynomial.eq_zero_of_eval_eq_zero`.
-/

open Finset MvPolynomial

namespace GraphClassics.CapSet

/-- A finite-dimensional space of functions `X → K` (given as an injective linear image) contains
a function with at least `dim` nonzero values: take one of maximal support; if its support `S` were
smaller than the dimension, some nonzero `v` would vanish on `S`, and `u + v` would have larger
support. -/
theorem exists_card_support_ge {K X U : Type*} [Field K] [Finite K] [DecidableEq K] [Fintype X] [DecidableEq X]
    [AddCommGroup U] [Module K U] [Module.Finite K U]
    (φ : U →ₗ[K] (X → K)) (hφ : Function.Injective φ) :
    ∃ u : U, Module.finrank K U ≤ #{x | φ u x ≠ 0} := by
  classical
  have : Finite U := Module.finite_of_finite K
  have : Fintype U := Fintype.ofFinite U
  obtain ⟨u, -, hu⟩ := Finset.exists_max_image (Finset.univ : Finset U)
    (fun u => #{x | φ u x ≠ 0}) ⟨0, mem_univ _⟩
  refine ⟨u, ?_⟩
  by_contra hlt
  rw [not_le] at hlt
  set S : Finset X := {x | φ u x ≠ 0} with hS
  let r : U →ₗ[K] (S → K) := (LinearMap.funLeft K K (Subtype.val : S → X)).comp φ
  have hker := LinearMap.ker_ne_bot_of_finrank_lt (f := r)
    (by rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe]; exact hlt)
  obtain ⟨v, hv, hv0⟩ := (Submodule.ne_bot_iff _).1 hker
  have hvS : ∀ x ∈ S, φ v x = 0 := fun x hx => congrFun (LinearMap.mem_ker.1 hv) ⟨x, hx⟩
  obtain ⟨y, hy⟩ : ∃ y, φ v y ≠ 0 := by
    by_contra h
    simp only [not_exists, not_not] at h
    exact hv0 (hφ (by ext x; simp [h x]))
  have hyS : y ∉ S := fun h => hy (hvS y h)
  have hsub : insert y S ⊆ ({x | φ (u + v) x ≠ 0} : Finset X) := by
    intro x hx
    rw [mem_insert] at hx
    simp only [mem_filter, mem_univ, true_and, map_add, Pi.add_apply]
    rcases hx with rfl | hx
    · have : φ u x = 0 := by
        by_contra h; exact hyS (by rw [hS]; simp [h])
      rw [this, zero_add]; exact hy
    · rw [hvS x hx, add_zero]; simpa [hS] using hx
  have h1 := card_le_card hsub
  rw [card_insert_of_notMem hyS] at h1
  have h2 := hu (u + v) (mem_univ _)
  omega

/-- The same, for a subspace of `X → K`. -/
theorem exists_mem_card_support_ge {K X : Type*} [Field K] [Finite K] [DecidableEq K] [Fintype X]
    [DecidableEq X] (W : Submodule K (X → K)) :
    ∃ f ∈ W, Module.finrank K W ≤ #{x | f x ≠ 0} := by
  obtain ⟨u, hu⟩ := exists_card_support_ge W.subtype W.injective_subtype
  exact ⟨u, u.2, hu⟩

/-- Reduced exponent vectors of degree at most `d`: the monomials `x^α` with every `α i ≤ 2`. -/
def expSet (n d : ℕ) : Finset (Fin n → Fin 3) := {α | ∑ i, (α i : ℕ) ≤ d}

/-- The monomial function `x ↦ ∏ i, x i ^ α i` on `𝔽₃ⁿ`. -/
def mono {n : ℕ} (α : Fin n → Fin 3) (x : Fin n → ZMod 3) : ZMod 3 := ∏ i, x i ^ (α i : ℕ)

/-- The reduced exponent: `x ^ e = x ^ red e` on `𝔽₃`, since `x ^ 3 = x`. -/
def red (e : ℕ) : Fin 3 := if e = 0 then 0 else if e % 2 = 1 then 1 else 2

lemma red_le (e : ℕ) : (red e : ℕ) ≤ e := by
  unfold red; split_ifs <;> simp <;> omega

lemma pow_red (x : ZMod 3) : ∀ e : ℕ, x ^ e = x ^ (red e : ℕ)
  | 0 => by simp [red]
  | 1 => by simp [red]
  | 2 => by simp [red]
  | e + 3 => by
    have h3 : x ^ 3 = x := ZMod.pow_card x
    have hr : red (e + 3) = red (e + 1) := by
      unfold red; split_ifs <;> first | rfl | omega
    rw [hr, ← pow_red x (e + 1), pow_add, h3]
    exact (pow_succ x e).symm

/-- A sum of split monomials `x^a y^b` with `|a| + |b| ≤ 2k + 1` is a sum of at most
`|expSet n k|` terms `x^α F_α(y)` plus at most `|expSet n k|` terms `G_α(x) y^α`: in each term
`|a| ≤ k` or `|b| ≤ k`, and the monomial of small degree reduces to one in `expSet n k`. -/
theorem exists_split {ι : Type*} {n k : ℕ} (T : Finset ι) (c : ι → ZMod 3)
    (a b : ι → Fin n → ℕ) (hab : ∀ t ∈ T, ∑ i, a t i + ∑ i, b t i ≤ 2 * k + 1) :
    ∃ F G : (Fin n → Fin 3) → (Fin n → ZMod 3) → ZMod 3, ∀ x y : Fin n → ZMod 3,
      ∑ t ∈ T, c t * (∏ i, x i ^ a t i) * (∏ i, y i ^ b t i) =
        ∑ α ∈ expSet n k, mono α x * F α y + ∑ α ∈ expSet n k, G α x * mono α y := by
  classical
  let ra : ι → Fin n → Fin 3 := fun t i => red (a t i)
  let rb : ι → Fin n → Fin 3 := fun t i => red (b t i)
  refine ⟨fun α y => ∑ t ∈ (T.filter fun t => ∑ i, a t i ≤ k).filter (fun t => ra t = α), c t * ∏ i, y i ^ b t i,
    fun α x => ∑ t ∈ (T.filter fun t => ¬ ∑ i, a t i ≤ k).filter (fun t => rb t = α), c t * ∏ i, x i ^ a t i,
    fun x y => ?_⟩
  have hx : ∀ t (x : Fin n → ZMod 3), ∏ i, x i ^ a t i = mono (ra t) x := fun t x =>
    prod_congr rfl fun i _ => pow_red _ _
  have hy : ∀ t (y : Fin n → ZMod 3), ∏ i, y i ^ b t i = mono (rb t) y := fun t y =>
    prod_congr rfl fun i _ => pow_red _ _
  have hle : ∀ e : Fin n → ℕ, ∑ i, (red (e i) : ℕ) ≤ ∑ i, e i := fun e =>
    sum_le_sum fun i _ => red_le _
  rw [← sum_filter_add_sum_filter_not T (fun t => ∑ i, a t i ≤ k)]
  congr 1
  · rw [← sum_fiberwise_of_maps_to (g := ra) (t := expSet n k)]
    · refine sum_congr rfl fun α _ => ?_
      rw [mul_sum]
      refine sum_congr rfl fun t ht => ?_
      rw [hx t x, (mem_filter.1 ht).2]
      ring
    · intro t ht
      simp only [expSet, mem_filter, mem_univ, true_and]
      exact (hle _).trans (mem_filter.1 ht).2
  · rw [← sum_fiberwise_of_maps_to (g := rb) (t := expSet n k)]
    · refine sum_congr rfl fun α _ => ?_
      rw [sum_mul]
      refine sum_congr rfl fun t ht => ?_
      rw [hy t y, (mem_filter.1 ht).2]
    · intro t ht
      simp only [expSet, mem_filter, mem_univ, true_and]
      have h1 := (mem_filter.1 ht).2
      have h2 := hab t (mem_filter.1 ht).1
      exact (hle _).trans (by omega)

/-- Binomial expansion of `p(x + y)` into split monomials `x^j y^(s - j)`. -/
theorem eval_add_eq {n : ℕ} (p : MvPolynomial (Fin n) (ZMod 3)) (x y : Fin n → ZMod 3) :
    eval (x + y) p = ∑ st ∈ p.support.sigma (fun s => Fintype.piFinset fun i => range (s i + 1)),
      (p.coeff st.1 * ∏ i, ((st.1 i).choose (st.2 i) : ZMod 3)) * (∏ i, x i ^ st.2 i) *
        (∏ i, y i ^ (st.1 i - st.2 i)) := by
  rw [eval_eq', sum_sigma]
  refine sum_congr rfl fun s _ => ?_
  simp only [Pi.add_apply, add_pow]
  rw [prod_univ_sum, mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [prod_mul_distrib, prod_mul_distrib]
  ring

/-- **Croot–Lev–Pach / Ellenberg–Gijswijt splitting**: if every monomial of `p` has degree at
most `2k + 1`, then `p(x + y)` is a sum of `|expSet n k|` terms `x^α F_α(y)` and `|expSet n k|`
terms `G_α(x) y^α`. -/
theorem exists_split_eval {n k : ℕ} (p : MvPolynomial (Fin n) (ZMod 3))
    (hp : ∀ s ∈ p.support, ∑ i, s i ≤ 2 * k + 1) :
    ∃ F G : (Fin n → Fin 3) → (Fin n → ZMod 3) → ZMod 3, ∀ x y : Fin n → ZMod 3,
      eval (x + y) p =
        ∑ α ∈ expSet n k, mono α x * F α y + ∑ α ∈ expSet n k, G α x * mono α y := by
  have hab : ∀ st ∈ p.support.sigma (fun s => Fintype.piFinset fun i => range (s i + 1)),
      ∑ i, st.2 i + ∑ i, (st.1 i - st.2 i) ≤ 2 * k + 1 := by
    rintro ⟨s, j⟩ hst
    rw [mem_sigma, Fintype.mem_piFinset] at hst
    have hj : ∀ i, j i ≤ s i := fun i => Nat.lt_succ_iff.1 (mem_range.1 (hst.2 i))
    rw [← sum_add_distrib]
    refine le_trans (le_of_eq ?_) (hp s hst.1)
    exact sum_congr rfl fun i _ => by have := hj i; dsimp only; omega
  obtain ⟨F, G, h⟩ := exists_split (k := k)
    (p.support.sigma (fun s => Fintype.piFinset fun i => range (s i + 1)))
    (fun st => p.coeff st.1 * ∏ i, ((st.1 i).choose (st.2 i) : ZMod 3))
    (fun st => st.2) (fun st i => st.1 i - st.2 i) hab
  exact ⟨F, G, fun x y => (eval_add_eq p x y).trans (h x y)⟩

lemma neg_sub_self_eq {n : ℕ} (a : Fin n → ZMod 3) : -a - a = a := by
  funext i
  simp only [Pi.sub_apply, Pi.neg_apply]
  generalize a i = z
  revert z
  decide

/-- Complementing `α ↦ 2 - α` sends the reduced exponent vectors of degree more than `2t + 1`
into those of degree at most `t`, when `2n ≤ 3t + 2`. -/
lemma card_big_le {n t : ℕ} (ht : 2 * n ≤ 3 * t + 2) :
    #({α | ¬ ∑ i, (α i : ℕ) ≤ 2 * t + 1} : Finset (Fin n → Fin 3)) ≤ #(expSet n t) := by
  refine card_le_card_of_injOn (fun α i => Fin.rev (α i)) (fun α hα => ?_)
    (fun α _ β _ h => funext fun i => Fin.rev_injective (congrFun h i))
  rw [mem_coe, mem_filter] at hα
  rw [mem_coe, expSet, mem_filter]
  refine ⟨mem_univ _, ?_⟩
  dsimp only
  have hs : ∑ i, ((Fin.rev (α i) : Fin 3) : ℕ) + ∑ i, (α i : ℕ) = 2 * n := by
    rw [← sum_add_distrib, sum_congr rfl fun i _ => (show ((Fin.rev (α i) : Fin 3) : ℕ) +
      (α i : ℕ) = 2 by rw [Fin.val_rev]; have := (α i).isLt; omega)]
    simp [mul_comm]
  omega

/-- **The cap set theorem** (Ellenberg–Gijswijt 2017, by the Croot–Lev–Pach polynomial method):
a set `A ⊆ 𝔽₃ⁿ` with no three-term progression (every solution of `a + b + c = 0` in `A` is
trivial, `a = b = c`) has at most `3 m` points, where `m` is the number of monomials
`x^α` with every `α i ≤ 2` and total degree at most `2n/3`. -/
theorem card_le_of_capFree {n : ℕ} (A : Finset (Fin n → ZMod 3))
    (hA : ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, a + b + c = 0 → a = b ∧ b = c) :
    #A ≤ 3 * #(expSet n (2 * n / 3)) := by
  classical
  set t := 2 * n / 3 with ht
  set d := 2 * t + 1 with hd
  let toF : (Fin n → Fin 3) → (Fin n →₀ ℕ) := fun α =>
    Finsupp.equivFunOnFinite.symm (fun i => (α i : ℕ))
  have toF_inj : Function.Injective toF := fun α β h => funext fun i => Fin.ext (by
    have := DFunLike.congr_fun h i
    simpa [toF] using this)
  let S : Finset (Fin n →₀ ℕ) := (expSet n d).image toF
  let V := restrictSupport (ZMod 3) (S : Set (Fin n →₀ ℕ))
  have hVdim : Module.finrank (ZMod 3) V = #(expSet n d) := by
    rw [Module.finrank_eq_nat_card_basis (basisRestrictSupport (ZMod 3) _), Nat.card_coe_set_eq,
      Set.ncard_coe_finset, card_image_of_injective _ toF_inj]
  have : Module.Finite (ZMod 3) V := Module.Finite.of_basis (basisRestrictSupport (ZMod 3) _)
  have hVsupp : ∀ p ∈ V, ∀ s ∈ p.support, (∀ i, s i ≤ 2) ∧ ∑ i, s i ≤ d := by
    intro p hp s hs
    obtain ⟨α, hα, rfl⟩ := mem_image.1 (mem_coe.1 ((mem_restrictSupport_iff (R := ZMod 3)).1 hp hs))
    refine ⟨fun i => ?_, ?_⟩
    · have := (α i).isLt
      simp only [toF, Finsupp.coe_equivFunOnFinite_symm]
      omega
    · simpa [toF, expSet] using hα
  let ev : V →ₗ[ZMod 3] ((Fin n → ZMod 3) → ZMod 3) :=
    (evalₗ (ZMod 3) (Fin n)).comp V.subtype
  have ev_inj : Function.Injective ev := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro p hp
    apply Subtype.ext
    refine eq_zero_of_eval_eq_zero (Fin n) (ZMod 3) p.1 (fun v => congrFun hp v) ?_
    rw [mem_restrictDegree]
    intro s hs i
    rw [ZMod.card]
    exact (hVsupp p.1 p.2 s hs).1 i
  let r : ((Fin n → ZMod 3) → ZMod 3) →ₗ[ZMod 3] ({x // x ∉ A} → ZMod 3) :=
    LinearMap.funLeft _ _ Subtype.val
  let U := LinearMap.ker (r.comp ev)
  have hcardG : Fintype.card (Fin n → ZMod 3) = 3 ^ n := by
    rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]
  have hAle : #A ≤ 3 ^ n := hcardG ▸ card_le_univ A
  have hU : #(expSet n d) ≤ Module.finrank (ZMod 3) U + (3 ^ n - #A) := by
    have h1 : Module.finrank (ZMod 3) (LinearMap.range (r.comp ev)) +
        Module.finrank (ZMod 3) U = Module.finrank (ZMod 3) V :=
      LinearMap.finrank_range_add_finrank_ker (r.comp ev)
    have h2 : Module.finrank (ZMod 3) (LinearMap.range (r.comp ev)) ≤ 3 ^ n - #A := by
      refine (Submodule.finrank_le _).trans ?_
      rw [Module.finrank_fintype_fun_eq_card, Fintype.card_subtype_compl, Fintype.card_coe,
        hcardG]
    rw [hVdim] at h1
    omega
  obtain ⟨f, hf, hu⟩ := exists_mem_card_support_ge (U.map ev)
  rw [← (Submodule.equivMapOfInjective ev ev_inj U).finrank_eq] at hu
  obtain ⟨u, huU, rfl⟩ := Submodule.mem_map.1 hf
  set P : MvPolynomial (Fin n) (ZMod 3) := (u : MvPolynomial (Fin n) (ZMod 3)) with hP
  have hev : ∀ x, ev u x = eval x P := fun x => rfl
  have hPoff : ∀ x ∉ A, eval x P = 0 := fun x hx => congrFun (LinearMap.mem_ker.1 huU) ⟨x, hx⟩
  let A' := A.filter fun b => eval b P ≠ 0
  have hsupp : #({x | ev u x ≠ 0} : Finset (Fin n → ZMod 3)) = #A' := by
    congr 1
    ext x
    simp only [hev, A', mem_filter, mem_univ, true_and]
    exact ⟨fun h => ⟨by_contra fun hx => h (hPoff x hx), h⟩, fun h => h.2⟩
  obtain ⟨F, G, hFG⟩ := exists_split_eval (k := t) P (fun s hs => (hVsupp P u.2 s hs).2)
  let E := expSet n t
  let w : (E ⊕ E) → (A → ZMod 3) := Sum.elim (fun α a => mono α.1 (-(a : Fin n → ZMod 3)))
    (fun α a => G α.1 (-(a : Fin n → ZMod 3)))
  let W := Submodule.span (ZMod 3) (Set.range w)
  have hW : Module.finrank (ZMod 3) W ≤ 2 * #E := by
    refine (finrank_range_le_card w).trans ?_
    rw [Fintype.card_sum, Fintype.card_coe]
    omega
  have hdiag : ∀ a ∈ A, ∀ b ∈ A, eval (-a + -b) P = if a = b then eval a P else 0 := by
    intro a ha b hb
    split_ifs with hab
    · subst hab
      rw [← sub_eq_add_neg, neg_sub_self_eq]
    · apply hPoff
      intro hc
      exact hab (hA a ha b hb _ hc (by abel)).1
  have hcol : ∀ b (hb : b ∈ A), (Pi.single (⟨b, hb⟩ : A) (eval b P) : A → ZMod 3) ∈ W := by
    intro b hb
    have hv : (Pi.single (⟨b, hb⟩ : A) (eval b P) : A → ZMod 3) =
        ∑ α : E, F α.1 (-b) • w (Sum.inl α) + ∑ α : E, mono α.1 (-b) • w (Sum.inr α) := by
      funext a
      calc (Pi.single (⟨b, hb⟩ : A) (eval b P) : A → ZMod 3) a
          = eval (-(a : Fin n → ZMod 3) + -b) P := by
            rw [hdiag a.1 a.2 b hb, Pi.single_apply]
            by_cases h : a.1 = b
            · have : a = ⟨b, hb⟩ := Subtype.ext h
              simp [this]
            · have : a ≠ ⟨b, hb⟩ := fun h' => h (by rw [h'])
              simp [this, h]
        _ = ∑ α ∈ E, mono α (-(a : Fin n → ZMod 3)) * F α (-b) +
              ∑ α ∈ E, G α (-(a : Fin n → ZMod 3)) * mono α (-b) := hFG _ _
        _ = _ := by
          simp only [Finset.sum_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, w,
            Sum.elim_inl, Sum.elim_inr]
          rw [sum_coe_sort E (fun α => F α (-b) * mono α (-(a : Fin n → ZMod 3))),
            sum_coe_sort E (fun α => mono α (-b) * G α (-(a : Fin n → ZMod 3)))]
          congr 1 <;> exact sum_congr rfl fun _ _ => mul_comm _ _
    rw [hv]
    exact add_mem (sum_mem fun α _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩))
      (sum_mem fun α _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩))
  let g : A' → (A → ZMod 3) := fun b => Pi.single ⟨b.1, (mem_filter.1 b.2).1⟩ 1
  have hgli : LinearIndependent (ZMod 3) g := by
    have := (Pi.basisFun (ZMod 3) A).linearIndependent.comp
      (fun b : A' => (⟨b.1, (mem_filter.1 b.2).1⟩ : A))
      (fun b c h => Subtype.ext (by simpa using h))
    convert this using 1
    funext b
    simp [g]
  have hgW : Submodule.span (ZMod 3) (Set.range g) ≤ W := by
    rw [Submodule.span_le]
    rintro _ ⟨b, rfl⟩
    have hb := (mem_filter.1 b.2).2
    have : g b = (eval b.1 P)⁻¹ • (Pi.single (⟨b.1, (mem_filter.1 b.2).1⟩ : A) (eval b.1 P)) := by
      funext a
      simp only [g, Pi.smul_apply, Pi.single_apply, smul_eq_mul]
      split_ifs
      · exact (inv_mul_cancel₀ hb).symm
      · simp
    rw [this]
    exact Submodule.smul_mem _ _ (hcol _ _)
  have hA' : #A' ≤ 2 * #E := by
    have := Submodule.finrank_mono hgW
    rw [finrank_span_eq_card hgli, Fintype.card_coe] at this
    omega
  have hpart := card_filter_add_card_filter_not
    (s := (univ : Finset (Fin n → Fin 3))) (fun α => ∑ i, (α i : ℕ) ≤ d)
  rw [card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin] at hpart
  have hbig : #({α | ¬ ∑ i, (α i : ℕ) ≤ d} : Finset (Fin n → Fin 3)) ≤ #(expSet n t) :=
    card_big_le (n := n) (t := t) (by omega)
  have hEt : #E = #(expSet n t) := rfl
  have hE : #(expSet n d) = #({α | ∑ i, (α i : ℕ) ≤ d} : Finset (Fin n → Fin 3)) := rfl
  rw [hsupp] at hu
  omega

/-- The cap set theorem for Mathlib's `ThreeAPFree`: in `𝔽₃ⁿ`, `a + c = b + b` is
`a + b + c = 0`. -/
theorem card_le_of_threeAPFree {n : ℕ} (A : Finset (Fin n → ZMod 3))
    (hA : ThreeAPFree (A : Set (Fin n → ZMod 3))) :
    #A ≤ 3 * #(expSet n (2 * n / 3)) := by
  refine card_le_of_capFree A fun a ha b hb c hc h => ?_
  have h3 : ∀ x : Fin n → ZMod 3, x + x + x = 0 := fun x => by
    funext i
    simp only [Pi.add_apply, Pi.zero_apply]
    generalize x i = z
    revert z
    decide
  have hab : a = b := hA ha hb hc (by
    have := h3 b
    calc a + c = a + b + c - b := by abel
      _ = b + b + b - b := by rw [h, this]
      _ = b + b := by abel)
  subst hab
  refine ⟨rfl, ?_⟩
  have := h3 a
  symm
  calc c = a + a + c - (a + a + a) + a := by abel
    _ = a := by rw [h, this]; abel

/-- The hypothesis is satisfiable: the square `{0,1}²` is a cap set in `𝔽₃²` (the bound gives
`3 · 3 = 9`; the largest cap in `𝔽₃²` has 4 points). -/
example : ∀ a ∈ ({![0, 0], ![0, 1], ![1, 0], ![1, 1]} : Finset (Fin 2 → ZMod 3)),
    ∀ b ∈ ({![0, 0], ![0, 1], ![1, 0], ![1, 1]} : Finset (Fin 2 → ZMod 3)),
    ∀ c ∈ ({![0, 0], ![0, 1], ![1, 0], ![1, 1]} : Finset (Fin 2 → ZMod 3)),
    a + b + c = 0 → a = b ∧ b = c := by decide

end GraphClassics.CapSet
