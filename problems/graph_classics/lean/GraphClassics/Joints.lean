import GraphClassics.Kakeya
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# The joints theorem

A *joint* of a family `L` of lines in `F^n` is a point lying on `n` lines of `L` whose
directions are linearly independent. Over a field of characteristic `0`, `J` joints of `L` lines
satisfy `J^(n−1) ≤ n! · L^n`, so `J = O(L^(n/(n−1)))` (Guth and Katz 2010 for `n = 3`;
Kaplan, Sharir and Shustin, and independently Quilodrán, 2010 for all `n`). In `F³`: `J² ≤ 6 L³`.

* `GraphClassics.Joints.derivative_restrictLine`: the chain rule along a line,
  `d/dt f(b + t y) = ∑ᵢ yᵢ ∂ᵢf(b + t y)`.
* `GraphClassics.Joints.totalDegree_pderiv_lt`, `eq_C_of_pderiv_eq_zero`: differentiating lowers
  the degree, and in characteristic `0` a polynomial with zero gradient is constant.
* `GraphClassics.Joints.exists_poor_line`: if `#S < C(D + n, n)`, some line meets the joints `S`
  in between `1` and `D` points.
* `GraphClassics.Joints.card_le_mul`: hence `#S ≤ D · #L`.
* `GraphClassics.Joints.joints_bound`, `joints_three`: the theorem.
* `GraphClassics.Joints.axes_example`: the origin is a joint of the coordinate axes of `ℚ³`.
* `GraphClassics.Joints.plane_control`: lines with directions in a plane have no joint.

## Proof

Take a nonzero polynomial `f` of least degree vanishing on the joints `S` (degree at most `D` by
counting monomials, `Kakeya.finrank_restrictTotalDegree`). If every line meeting `S` met it in
more than `D` points, `f` would vanish on each such line, so at a joint `x` its derivative along
the `n` independent directions would vanish, so `∇f(x) = 0`. The partial derivatives vanish on
`S` and have smaller degree, so they are zero, so `f` is a nonzero constant vanishing on `S`:
impossible. Removing a line with at most `D` joints and inducting gives `J ≤ D L`; for the least
`D` with `C(D + n, n) > J`, `Dⁿ ≤ n! C(D − 1 + n, n) ≤ n! J`, so `Jⁿ ≤ n! J Lⁿ`.
-/

open Finset MvPolynomial GraphClassics.Kakeya Nat

namespace GraphClassics.Joints

variable {F : Type*} [Field F] {n : ℕ}

theorem sum_pderiv_mul_X (p : MvPolynomial (Fin n) F) (y : Fin n → F) (i : Fin n) :
    ∑ j, y j • pderiv j (p * X i) = (∑ j, y j • pderiv j p) * X i + C (y i) * p := by
  classical
  simp only [pderiv_mul, pderiv_X, smul_add, sum_add_distrib, sum_mul, smul_mul_assoc]
  congr 1
  simp [Pi.single_apply, smul_eq_C_mul, mul_comm]

/-- The chain rule along a line: `d/dt f(b + t y) = ∑ᵢ yᵢ (∂ᵢ f)(b + t y)`. -/
theorem derivative_restrictLine (p : MvPolynomial (Fin n) F) (b y : Fin n → F) :
    Polynomial.derivative (restrictLine p b y) = restrictLine (∑ i, y i • pderiv i p) b y := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [restrictLine]
  | add p q hp hq =>
    simp only [restrictLine, map_add] at hp hq ⊢
    rw [hp, hq, ← map_add, ← sum_add_distrib]
    simp [smul_add]
  | mul_X p i hp =>
    rw [sum_pderiv_mul_X]
    simp only [restrictLine, map_mul, map_add, aeval_X, aeval_C, Polynomial.derivative_mul,
      Polynomial.derivative_C, Polynomial.derivative_X,
      Polynomial.algebraMap_eq] at hp ⊢
    rw [hp]
    simp only [zero_mul, zero_add, mul_one]
    ring

/-- Differentiating lowers the total degree. -/
theorem totalDegree_pderiv_lt (p : MvPolynomial (Fin n) F) (i : Fin n) (h : pderiv i p ≠ 0) :
    (pderiv i p).totalDegree < p.totalDegree := by
  classical
  have key : ∀ m ∈ (pderiv i p).support, (m.sum fun _ e => e) + 1 ≤ p.totalDegree := by
    intro m hm
    rw [mem_support_iff, coeff_pderiv] at hm
    have hc : m + Finsupp.single i 1 ∈ p.support := mem_support_iff.mpr (left_ne_zero_of_mul hm)
    have := le_totalDegree hc
    rwa [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
      Finsupp.sum_single_index rfl] at this
  obtain ⟨m0, hm0⟩ := support_nonempty.2 h
  have hT := key m0 hm0
  have : (pderiv i p).totalDegree ≤ p.totalDegree - 1 :=
    Finset.sup_le fun m hm => by have := key m hm; omega
  omega

/-- In characteristic `0`, a polynomial with all partial derivatives zero is constant. -/
theorem eq_C_of_pderiv_eq_zero [CharZero F] (p : MvPolynomial (Fin n) F)
    (h : ∀ i, pderiv i p = 0) : p = C (p.coeff 0) := by
  classical
  rw [← totalDegree_eq_zero_iff_eq_C]
  refine Nat.eq_zero_of_le_zero (Finset.sup_le fun m hm => ?_)
  by_contra hne
  obtain ⟨i, hi⟩ : ∃ i, m i ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hne (by simp [Finsupp.sum, hall])
  have hm' : m = (m - Finsupp.single i 1) + Finsupp.single i 1 := by
    ext j
    by_cases hj : j = i
    · subst hj; simp; omega
    · simp [Ne.symm hj]
  have := congrArg (fun q => q.coeff (m - Finsupp.single i 1)) (h i)
  simp only [coeff_pderiv] at this
  rw [← hm'] at this
  have hne0 : (((m - Finsupp.single i 1 : Fin n →₀ ℕ) i : ℕ) + 1 : F) ≠ 0 :=
    Nat.cast_add_one_ne_zero _
  exact (mem_support_iff.mp hm) ((mul_eq_zero.mp this).resolve_right hne0)

/-! ### Lines and joints -/

/-- A line in `F^n`, given by a point and a direction. -/
abbrev Line (F : Type*) (n : ℕ) := (Fin n → F) × (Fin n → F)

/-- `x` lies on the line `ℓ`. -/
def OnLine (x : Fin n → F) (ℓ : Line F n) : Prop := ∃ t : F, x = ℓ.1 + t • ℓ.2

/-- `x` is a joint of the family `L`: some `n` lines of `L` with linearly independent directions
pass through `x`. -/
def IsJoint (L : Finset (Line F n)) (x : Fin n → F) : Prop :=
  ∃ ℓ : Fin n → Line F n, (∀ k, ℓ k ∈ L) ∧ (∀ k, OnLine x (ℓ k)) ∧
    LinearIndependent F fun k => (ℓ k).2

/-- A polynomial of degree at most `d` vanishing at more than `d` points of a line vanishes on
the whole line. -/
theorem restrictLine_eq_zero [DecidableEq (Fin n → F)] (f : MvPolynomial (Fin n) F)
    (S : Finset (Fin n → F)) (hS : ∀ x ∈ S, eval x f = 0) (ℓ : Line F n)
    [DecidablePred (OnLine (F := F) · ℓ)] (hcard : f.totalDegree < #(S.filter (OnLine · ℓ))) :
    restrictLine f ℓ.1 ℓ.2 = 0 := by
  classical
  set T := S.filter (OnLine · ℓ)
  let par : (Fin n → F) → F := fun x => if h : OnLine x ℓ then h.choose else 0
  have hpar : ∀ x ∈ T, x = ℓ.1 + par x • ℓ.2 := by
    intro x hx
    have h := (mem_filter.mp hx).2
    simp only [par, h, ↓reduceDIte]
    exact h.choose_spec
  have hinj : Set.InjOn par T := by
    intro x hx x' hx' e
    rw [hpar x hx, hpar x' hx', e]
  refine Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero' _ (T.image par) ?_ ?_
  · intro t ht
    obtain ⟨x, hx, rfl⟩ := mem_image.mp ht
    rw [eval_restrictLine, ← hpar x hx]
    exact hS x (mem_filter.mp hx).1
  · rw [Finset.card_image_of_injOn hinj]
    exact (natDegree_restrictLine f ℓ.1 ℓ.2).trans_lt hcard

/-- A nonzero polynomial of total degree at most `D` vanishes on `S` when `#S < C(D + n, n)`. -/
theorem exists_vanishing (S : Finset (Fin n → F)) (D : ℕ) (hD : #S < (D + n).choose n) :
    ∃ f : MvPolynomial (Fin n) F, f ≠ 0 ∧ f.totalDegree ≤ D ∧ ∀ x ∈ S, eval x f = 0 := by
  classical
  let E : restrictTotalDegree (Fin n) F D →ₗ[F] (S → F) :=
    LinearMap.pi fun x : S => (aeval x.1).toLinearMap ∘ₗ Submodule.subtype _
  have hker := LinearMap.ker_ne_bot_of_finrank_lt (f := E)
    (by
      rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe,
        finrank_restrictTotalDegree (F := F) n D]
      exact hD)
  obtain ⟨⟨f, hfdeg⟩, hfker, hf0⟩ := (Submodule.ne_bot_iff _).1 hker
  rw [mem_restrictTotalDegree] at hfdeg
  refine ⟨f, fun h => hf0 (by ext1; exact h), hfdeg, fun x hx => ?_⟩
  have := congrFun (LinearMap.mem_ker.1 hfker) ⟨x, hx⟩
  simpa [E] using this

open scoped Classical in
/-- **The key lemma**: if `S` is a nonempty set of joints of `L` with `#S < C(D + n, n)`, some
line of `L` meets `S` in at least one and at most `D` points. -/
theorem exists_poor_line [CharZero F] (L : Finset (Line F n)) (S : Finset (Fin n → F))
    (hS : S.Nonempty) (hJ : ∀ x ∈ S, IsJoint L x) (D : ℕ) (hD : #S < (D + n).choose n) :
    ∃ ℓ ∈ L, (∃ x ∈ S, OnLine x ℓ) ∧ #(S.filter (OnLine · ℓ)) ≤ D := by
  classical
  have hex : ∃ k, ∃ f : MvPolynomial (Fin n) F, f ≠ 0 ∧ f.totalDegree ≤ k ∧
      ∀ x ∈ S, eval x f = 0 := ⟨D, exists_vanishing S D hD⟩
  obtain ⟨f, hf0, hfdeg, hfS⟩ := Nat.find_spec hex
  have hmin : ∀ g : MvPolynomial (Fin n) F, g ≠ 0 → (∀ x ∈ S, eval x g = 0) →
      Nat.find hex ≤ g.totalDegree := fun g hg hgS => Nat.find_min' hex ⟨g, hg, le_rfl, hgS⟩
  have hkD : Nat.find hex ≤ D := Nat.find_min' hex (exists_vanishing S D hD)
  by_contra hcon
  push Not at hcon
  -- `f` vanishes on every line of `L` through a point of `S`
  have hline : ∀ ℓ ∈ L, (∃ x ∈ S, OnLine x ℓ) → restrictLine f ℓ.1 ℓ.2 = 0 :=
    fun ℓ hℓ hx => restrictLine_eq_zero f S hfS ℓ (by have := hcon ℓ hℓ hx; omega)
  -- so its gradient vanishes at every joint
  have hgrad : ∀ x ∈ S, ∀ i, eval x (pderiv i f) = 0 := by
    intro x hx
    obtain ⟨ℓ, hℓL, hxℓ, hind⟩ := hJ x hx
    set g : Fin n → F := fun i => eval x (pderiv i f)
    have hA : (Matrix.of fun k i => (ℓ k).2 i).mulVec g = 0 := by
      funext k
      obtain ⟨t, ht⟩ := hxℓ k
      have h0 := hline (ℓ k) (hℓL k) ⟨x, hx, hxℓ k⟩
      have h1 := congrArg (fun q => (Polynomial.derivative q).eval t) h0
      simp only [derivative_restrictLine, eval_restrictLine, Polynomial.derivative_zero,
        Polynomial.eval_zero] at h1
      rw [← ht] at h1
      simpa [Matrix.mulVec, dotProduct, map_sum, smul_eval, g] using h1
    have hU : IsUnit (Matrix.of fun k i => (ℓ k).2 i) :=
      Matrix.linearIndependent_row_iff_isUnit.mp hind
    have := Matrix.mulVec_injective_iff_isUnit.mpr hU (hA.trans (Matrix.mulVec_zero _).symm)
    exact fun i => congrFun this i
  -- by minimality every partial derivative is zero
  have hpd : ∀ i, pderiv i f = 0 := by
    intro i
    by_contra hne
    have h1 := hmin _ hne fun x hx => hgrad x hx i
    have h2 := totalDegree_pderiv_lt f i hne
    omega
  obtain ⟨x, hx⟩ := hS
  have hC := eq_C_of_pderiv_eq_zero f hpd
  have hfx := hfS x hx
  rw [hC, eval_C] at hfx
  exact hf0 (by rw [hC, hfx, map_zero])

open scoped Classical in
/-- Removing poor lines one at a time: `#S ≤ D · #L` when `#S < C(D + n, n)`. -/
theorem card_le_mul [CharZero F] (D : ℕ) (N : ℕ) :
    ∀ (L : Finset (Line F n)) (S : Finset (Fin n → F)), #L ≤ N → (∀ x ∈ S, IsJoint L x) →
      #S < (D + n).choose n → #S ≤ D * #L := by
  classical
  induction N with
  | zero =>
    intro L S hN hJ hD
    rcases S.eq_empty_or_nonempty with rfl | hS
    · simp
    obtain ⟨ℓ, hℓL, -, -⟩ := exists_poor_line L S hS hJ D hD
    have := card_pos.mpr ⟨ℓ, hℓL⟩
    omega
  | succ N ih =>
    intro L S hN hJ hD
    rcases S.eq_empty_or_nonempty with rfl | hS
    · simp
    obtain ⟨ℓ, hℓL, -, hpoor⟩ := exists_poor_line L S hS hJ D hD
    set S' := S.filter fun x => ¬ OnLine x ℓ
    have hJ' : ∀ x ∈ S', IsJoint (L.erase ℓ) x := by
      intro x hx
      obtain ⟨hxS, hxℓ⟩ := mem_filter.mp hx
      obtain ⟨m, hmL, hxm, hind⟩ := hJ x hxS
      exact ⟨m, fun k => mem_erase.mpr ⟨fun e => hxℓ (e ▸ hxm k), hmL k⟩, hxm, hind⟩
    have hL1 : 1 ≤ #L := card_pos.mpr ⟨ℓ, hℓL⟩
    have hIH := ih (L.erase ℓ) S' (by rw [card_erase_of_mem hℓL]; omega) hJ'
      (lt_of_le_of_lt (card_filter_le _ _) hD)
    rw [card_erase_of_mem hℓL] at hIH
    have hsplit := card_filter_add_card_filter_not (s := S) (OnLine · ℓ)
    obtain ⟨k, hk⟩ : ∃ k, #L = k + 1 := ⟨#L - 1, by omega⟩
    rw [hk, Nat.add_sub_cancel] at hIH
    rw [hk, ← hsplit]
    calc _ ≤ D + D * k := Nat.add_le_add hpoor hIH
      _ = D * (k + 1) := by ring

theorem succ_le_choose (J : ℕ) : ∀ n, 1 ≤ n → J + 1 ≤ (J + n).choose n
  | 0, h => absurd h (by decide)
  | 1, _ => by simp
  | n + 2, _ => by
    have := succ_le_choose J (n + 1) (by omega)
    rw [show J + (n + 2) = (J + (n + 1)) + 1 by ring, Nat.choose_succ_succ]
    omega

/-- **The joints theorem**, power form: `J^n ≤ n! · J · L^n` for `J` joints of `L` lines in
`F^n`, `F` of characteristic `0`. -/
theorem joints_pow [CharZero F] (hn : 1 ≤ n) (L : Finset (Line F n)) (S : Finset (Fin n → F))
    (hJ : ∀ x ∈ S, IsJoint L x) : #S ^ n ≤ n ! * #S * #L ^ n := by
  classical
  have hex : ∃ D, #S < (D + n).choose n :=
    ⟨#S, lt_of_lt_of_le (Nat.lt_succ_self _) (succ_le_choose _ n hn)⟩
  have hJD := card_le_mul (Nat.find hex) #L L S le_rfl hJ (Nat.find_spec hex)
  rcases Nat.eq_zero_or_pos (Nat.find hex) with hD0 | hDpos
  · have h := Nat.find_spec hex
    rw [hD0, zero_add, Nat.choose_self] at h
    have hS0 : #S = 0 := by omega
    rw [hS0, zero_pow (by omega)]
    exact Nat.zero_le _
  · have hprev : (Nat.find hex - 1 + n).choose n ≤ #S :=
      not_lt.mp (Nat.find_min hex (by omega : Nat.find hex - 1 < Nat.find hex))
    have hDn : Nat.find hex ^ n ≤ n ! * #S := by
      have h1 := Nat.pow_sub_le_descFactorial (Nat.find hex - 1 + n) n
      rw [show Nat.find hex - 1 + n + 1 - n = Nat.find hex by omega,
        Nat.descFactorial_eq_factorial_mul_choose] at h1
      exact h1.trans (Nat.mul_le_mul_left _ hprev)
    calc #S ^ n ≤ (Nat.find hex * #L) ^ n := Nat.pow_le_pow_left hJD n
      _ = Nat.find hex ^ n * #L ^ n := mul_pow _ _ _
      _ ≤ n ! * #S * #L ^ n := Nat.mul_le_mul_right _ hDn

/-- **The joints theorem** (Guth–Katz 2010; Kaplan–Sharir–Shustin and Quilodrán 2010 in all
dimensions): `J` joints of `L` lines in `F^n`, `F` of characteristic `0`, satisfy
`J^(n−1) ≤ n! · L^n`, i.e. `J = O(L^(n/(n−1)))`. -/
theorem joints_bound [CharZero F] (hn : 1 ≤ n) (L : Finset (Line F n)) (S : Finset (Fin n → F))
    (hJ : ∀ x ∈ S, IsJoint L x) (hS : S.Nonempty) : #S ^ (n - 1) ≤ n ! * #L ^ n := by
  have h := joints_pow hn L S hJ
  have hpos : 0 < #S := card_pos.mpr hS
  rw [show #S ^ n = #S ^ (n - 1) * #S by rw [← pow_succ, Nat.sub_add_cancel hn],
    show n ! * #S * #L ^ n = n ! * #L ^ n * #S by ring] at h
  exact Nat.le_of_mul_le_mul_right h hpos

/-- **The joints theorem in `F³`**: `J² ≤ 6 L³`. -/
theorem joints_three [CharZero F] (L : Finset (Line F 3)) (S : Finset (Fin 3 → F))
    (hJ : ∀ x ∈ S, IsJoint L x) (hS : S.Nonempty) : #S ^ 2 ≤ 6 * #L ^ 3 :=
  joints_bound (by decide) L S hJ hS

/-- Example: the origin of `ℚ³` is a joint of the three coordinate axes. -/
theorem axes_example :
    IsJoint (univ.image fun k : Fin 3 => ((0 : Fin 3 → ℚ), (Pi.single k 1 : Fin 3 → ℚ))) 0 := by
  refine ⟨fun k => (0, Pi.single k 1), fun k => mem_image_of_mem _ (mem_univ k),
    fun k => ⟨0, by simp⟩, ?_⟩
  convert (Pi.basisFun ℚ (Fin 3)).linearIndependent using 1
  funext k
  simp

/-- Control: lines whose directions all lie in the plane `z = 0` have no joint, so the
independence condition is not vacuous. -/
theorem plane_control (L : Finset (Line ℚ 3)) (hL : ∀ ℓ ∈ L, ℓ.2 2 = 0) (x : Fin 3 → ℚ) :
    ¬ IsJoint L x := by
  rintro ⟨ℓ, hℓL, -, hind⟩
  have hU : IsUnit (Matrix.of fun k i => (ℓ k).2 i) :=
    Matrix.linearIndependent_row_iff_isUnit.mp hind
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_eq_zero_of_column_eq_zero 2
    (fun k => by simpa using hL _ (hℓL k))] at hU
  exact not_isUnit_zero hU

end GraphClassics.Joints
