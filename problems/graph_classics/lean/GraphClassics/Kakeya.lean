import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Data.Sym.Card
import Mathlib.Data.Finsupp.Multiset

/-!
# Dvir's finite field Kakeya theorem (2009)

A *Kakeya set* in `F^n` (`F` a finite field with `q` elements) contains a full line in every
direction: for every `y` there is `b` with `b + t y ∈ K` for all `t ∈ F`.

* `GraphClassics.Kakeya.coeff_restrictLine`: for a polynomial `f` of total degree at most `d`,
  the coefficient of `t^d` in `t ↦ f(b + t y)` is `f_d(y)`, where `f_d` is the degree-`d`
  homogeneous component of `f`.
* `GraphClassics.Kakeya.finrank_le_card`: **Dvir**: a Kakeya set has at least as many points as
  the dimension of the space of polynomials in `n` variables of total degree at most `q - 1`
  (that dimension is `C(q - 1 + n, n)`, the number of monomials of degree at most `q - 1`).
* `GraphClassics.Kakeya.finrank_restrictTotalDegree`: the polynomials in `n` variables of total
  degree at most `m` form a space of dimension `C(m + n, n)` (stars and bars, Mathlib's
  `Sym.card_sym_eq_choose`).
* `GraphClassics.Kakeya.choose_le_card`: hence a Kakeya set has at least `C(q - 1 + n, n)` points.

## Proof (Dvir's polynomial method)

If `K` were smaller, a nonzero polynomial `f` of total degree `d ≤ q - 1` would vanish on `K`
(more unknown coefficients than equations). On the line `b + t y ⊆ K` the polynomial
`t ↦ f(b + t y)` has degree at most `d < q` and `q` roots, so it is zero, and its `t^d`
coefficient `f_d(y)` vanishes. So the homogeneous `f_d ≠ 0`, of degree `d < q`, vanishes on all
of `F^n`, which Mathlib's `IsHomogeneous.eq_zero_of_forall_eval_eq_zero_of_le_card` forbids.
-/

open Finset MvPolynomial

namespace GraphClassics.Kakeya

variable {F : Type*} [Field F] {n : ℕ}

/-- The restriction of `f` to the line `t ↦ b + t y`, as a polynomial in `t`. -/
noncomputable def restrictLine (f : MvPolynomial (Fin n) F) (b y : Fin n → F) : Polynomial F :=
  aeval (fun i => Polynomial.C (b i) + Polynomial.C (y i) * Polynomial.X) f

lemma eval_restrictLine (f : MvPolynomial (Fin n) F) (b y : Fin n → F) (t : F) :
    (restrictLine f b y).eval t = eval (b + t • y) f := by
  have h := congrArg (fun g => g f) (comp_aeval (R := F)
    (fun i => Polynomial.C (b i) + Polynomial.C (y i) * Polynomial.X) (Polynomial.aeval t))
  simp only [AlgHom.comp_apply, Polynomial.coe_aeval_eq_eval] at h
  rw [restrictLine, h, aeval_eq_eval₂Hom]
  simp only [Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_X]
  rw [eval, Algebra.algebraMap_self]
  congr 2
  funext i
  simp [mul_comm]

/-- Coefficient of a product at the sum of the degree bounds. -/
lemma coeff_prod_sum {ι : Type*} (s : Finset ι) (g : ι → Polynomial F) (d : ι → ℕ)
    (h : ∀ i ∈ s, (g i).natDegree ≤ d i) :
    (∏ i ∈ s, g i).coeff (∑ i ∈ s, d i) = ∏ i ∈ s, (g i).coeff (d i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [prod_insert ha, sum_insert ha, prod_insert ha,
      Polynomial.coeff_mul_add_eq_of_natDegree_le (h a (mem_insert_self a s))
        ((Polynomial.natDegree_prod_le ..).trans
          (sum_le_sum fun i hi => h i (mem_insert_of_mem hi))),
      ih fun i hi => h i (mem_insert_of_mem hi)]

lemma natDegree_line (b y : F) : (Polynomial.C b + Polynomial.C y * Polynomial.X).natDegree ≤ 1 :=
  (Polynomial.natDegree_add_le _ _).trans (max_le (by simp) ((Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_X_le))

lemma natDegree_monomial_line (b y : Fin n → F) (m : Fin n →₀ ℕ) :
    (m.prod fun i k => (Polynomial.C (b i) + Polynomial.C (y i) * Polynomial.X) ^ k).natDegree
      ≤ m.degree := by
  rw [Finsupp.prod, Finsupp.degree_apply]
  refine (Polynomial.natDegree_prod_le ..).trans (sum_le_sum fun i _ => ?_)
  refine Polynomial.natDegree_pow_le.trans ?_
  have := natDegree_line (b i) (y i)
  nlinarith

lemma coeff_monomial_line (b y : Fin n → F) (m : Fin n →₀ ℕ) :
    (m.prod fun i k => (Polynomial.C (b i) + Polynomial.C (y i) * Polynomial.X) ^ k).coeff
      m.degree = m.prod fun i k => y i ^ k := by
  rw [Finsupp.prod, Finsupp.prod, Finsupp.degree_apply,
    coeff_prod_sum _ _ _ fun i _ => (Polynomial.natDegree_pow_le).trans
      (by have := natDegree_line (b i) (y i); nlinarith)]
  refine prod_congr rfl fun i _ => ?_
  have := Polynomial.coeff_pow_of_natDegree_le (m := m i) (natDegree_line (b i) (y i))
  rw [mul_one] at this
  rw [this]
  simp

lemma natDegree_restrictLine (f : MvPolynomial (Fin n) F) (b y : Fin n → F) :
    (restrictLine f b y).natDegree ≤ f.totalDegree := by
  rw [restrictLine]
  conv_lhs => rw [f.as_sum]
  rw [map_sum]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun m hm => ?_
  rw [aeval_monomial, Polynomial.algebraMap_eq]
  refine (Polynomial.natDegree_C_mul_le _ _).trans ((natDegree_monomial_line b y m).trans ?_)
  rw [Finsupp.degree_apply]
  exact le_totalDegree hm

/-- The top coefficient of `f` along the line `b + t y` is the degree-`d` homogeneous component
of `f` at `y`. -/
theorem coeff_restrictLine (f : MvPolynomial (Fin n) F) (b y : Fin n → F) {d : ℕ}
    (hd : f.totalDegree ≤ d) :
    (restrictLine f b y).coeff d = eval y (homogeneousComponent d f) := by
  classical
  rw [restrictLine, homogeneousComponent_apply, map_sum]
  conv_lhs => rw [f.as_sum]
  rw [map_sum, Polynomial.finsetSum_coeff, sum_filter]
  refine sum_congr rfl fun m hm => ?_
  rw [aeval_monomial, Polynomial.algebraMap_eq, Polynomial.coeff_C_mul]
  have hmd : m.degree ≤ d := by rw [Finsupp.degree_apply]; exact (le_totalDegree hm).trans hd
  split_ifs with h
  · rw [eval_monomial, ← h, coeff_monomial_line]
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt
      ((natDegree_monomial_line b y m).trans_lt (lt_of_le_of_ne hmd h)), mul_zero]

/-- A Kakeya set contains a line in every direction. -/
def IsKakeya (K : Finset (Fin n → F)) : Prop := ∀ y : Fin n → F, ∃ b, ∀ t : F, b + t • y ∈ K

/-- **Dvir's theorem** (2009): a Kakeya set in `F^n` has at least as many points as the
dimension of the polynomials of total degree at most `q - 1`. -/
theorem finrank_le_card [Fintype F] [DecidableEq F] (K : Finset (Fin n → F)) (hK : IsKakeya K) :
    Module.finrank F (restrictTotalDegree (Fin n) F (Fintype.card F - 1)) ≤ #K := by
  classical
  by_contra! hlt
  let E : restrictTotalDegree (Fin n) F (Fintype.card F - 1) →ₗ[F] (K → F) :=
    LinearMap.pi fun x : K => (aeval x.1).toLinearMap ∘ₗ Submodule.subtype _
  have hker := LinearMap.ker_ne_bot_of_finrank_lt (f := E)
    (by rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe]; exact hlt)
  obtain ⟨⟨f, hfdeg⟩, hfker, hf0⟩ := (Submodule.ne_bot_iff _).1 hker
  rw [mem_restrictTotalDegree] at hfdeg
  have hf0' : f ≠ 0 := fun h => hf0 (by ext1; exact h)
  have hfK : ∀ x ∈ K, eval x f = 0 := by
    intro x hx
    have := congrFun (LinearMap.mem_ker.1 hfker) ⟨x, hx⟩
    simpa [E] using this
  set d := f.totalDegree with hd
  -- the top homogeneous component vanishes everywhere
  have htop : ∀ y, eval y (homogeneousComponent d f) = 0 := by
    intro y
    obtain ⟨b, hb⟩ := hK y
    have hzero : restrictLine f b y = 0 := by
      refine Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ Function.injective_id
        (fun t => ?_) ((natDegree_restrictLine f b y).trans_lt ?_)
      · rw [eval_restrictLine]; exact hfK _ (hb t)
      · have := Fintype.card_pos (α := F); omega
    rw [← coeff_restrictLine f b y le_rfl, hzero, Polynomial.coeff_zero]
  have hcomp0 : homogeneousComponent d f = 0 :=
    (homogeneousComponent_isHomogeneous d f).eq_zero_of_forall_eval_eq_zero_of_le_card htop
      (by
        rw [Cardinal.mk_fintype]
        exact_mod_cast (show d ≤ Fintype.card F by omega))
  -- but it is nonzero
  obtain ⟨m, hm, hmax⟩ := Finset.exists_mem_eq_sup f.support
    (support_nonempty.2 hf0') fun s => s.sum fun _ e => e
  have hmd : m.degree = d := by
    rw [Finsupp.degree_apply, hd, totalDegree, hmax]; rfl
  have := congrArg (fun g : MvPolynomial (Fin n) F => g.coeff m) hcomp0
  simp only [coeff_homogeneousComponent, hmd, ↓reduceIte] at this
  exact (mem_support_iff.1 hm) (this.trans (map_zero (coeffAddMonoidHom m)))

/-- Monomials in `n` variables of total degree at most `m` correspond to exponent vectors in
`n + 1` variables of total degree exactly `m`. -/
noncomputable def monomialsEquiv (n m : ℕ) :
    {d : Fin n →₀ ℕ | (d.sum fun _ e => e) ≤ m} ≃ {P : Fin (n + 1) → ℕ // ∑ i, P i = m} where
  toFun d := ⟨Fin.cons (m - ∑ i, d.1 i) (fun i => d.1 i), by
    have h : (d.1.sum fun _ e => e) = ∑ i, d.1 i := Finsupp.sum_fintype _ _ (fun _ => rfl)
    have := d.2
    simp only [Set.mem_ofPred_eq] at this
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
    omega⟩
  invFun P := ⟨Finsupp.equivFunOnFinite.symm (Fin.tail P.1), by
    have h := P.2
    rw [Fin.sum_univ_succ] at h
    simp only [Set.mem_ofPred_eq]
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
    simp only [Finsupp.coe_equivFunOnFinite_symm, Fin.tail]
    omega⟩
  left_inv d := by
    ext i
    simp
  right_inv P := by
    apply Subtype.ext
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · have h := P.2
      rw [Fin.sum_univ_succ] at h
      simp only [Fin.cons_zero, Finsupp.coe_equivFunOnFinite_symm, Fin.tail]
      omega
    · simp [Fin.tail]

/-- The space of polynomials in `n` variables of total degree at most `m` has dimension
`C(m + n, n)`. -/
theorem finrank_restrictTotalDegree (n m : ℕ) :
    Module.finrank F (restrictTotalDegree (Fin n) F m) = (m + n).choose n := by
  classical
  rw [restrictTotalDegree, Module.finrank_eq_nat_card_basis (basisRestrictSupport F _),
    Nat.card_congr ((monomialsEquiv n m).trans (Sym.equivNatSumOfFintype (Fin (n + 1)) m).symm),
    Nat.card_eq_fintype_card, Sym.card_sym_eq_choose, Fintype.card_fin,
    show n + 1 + m - 1 = m + n by omega, Nat.choose_symm_add]

/-- The whole space is a Kakeya set, so the hypothesis is satisfiable. -/
example [Fintype F] [DecidableEq F] : IsKakeya (univ : Finset (Fin n → F)) :=
  fun _ => ⟨0, fun _ => mem_univ _⟩

/-- **Dvir's theorem** (2009), counted: a Kakeya set in `F^n`, `|F| = q`, has at least
`C(q - 1 + n, n)` points. -/
theorem choose_le_card [Fintype F] [DecidableEq F] (K : Finset (Fin n → F)) (hK : IsKakeya K) :
    (Fintype.card F - 1 + n).choose n ≤ #K := by
  rw [← finrank_restrictTotalDegree (F := F)]
  exact finrank_le_card K hK

end GraphClassics.Kakeya
