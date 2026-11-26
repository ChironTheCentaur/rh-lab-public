import Mathlib

/-!
# The Lee–Yang circle theorem (Lee and Yang 1952), by Asano's contraction (1970)

For a finite set `ι` of sites and couplings `a i j` with `a j i = conj (a i j)` and `‖a i j‖ ≤ 1`,
the Lee–Yang polynomial is
`P(z) = ∑_{S ⊆ ι} (∏_{i ∈ S} ∏_{j ∉ S} a i j) ∏_{i ∈ S} z i`.

* `lee_yang`: `P(z) ≠ 0` whenever `‖z i‖ < 1` for every `i`.
* `lee_yang_outside`: `P(z) ≠ 0` whenever `‖z i‖ > 1` for every `i`.
* `lee_yang_circle`: every zero `x` of the one-variable polynomial `x ↦ P(x, …, x)` has `‖x‖ = 1`.
* `lee_yang_ising`: the ferromagnetic Ising case `a i j = exp(−2 β J i j)` with `J` symmetric,
  `J ≥ 0` and `β ≥ 0`: the zeros of the partition function in the fugacity `x` lie on `‖x‖ = 1`.

Lee and Yang (Phys. Rev. 87 (1952) 410–419) proved the real case `0 ≤ a i j ≤ 1`; the Hermitian
form with `‖a i j‖ ≤ 1` is the statement Asano's contraction gives (Asano 1970; Ruelle, *Statistical
Mechanics*, §5.1; Ruelle, Ann. Math. 171 (2010) 589–603).

Proof. `asano_contract`: if `A + B x + C y + D x y ≠ 0` on the open bidisc then `A + D z ≠ 0` on the
open disc. For fixed `x` the linear function of `y` has no zero in the disc, so
`‖C + D x‖ ≤ ‖A + B x‖`; likewise `‖B + D y‖ ≤ ‖A + C y‖`. Taking `x, y = ±t` and the
parallelogram law, then adding, gives `t ‖D‖ ≤ ‖A‖` for `0 ≤ t < 1`, and `A ≠ 0` (at `x = y = 0`).
`edge_ne_zero`: `1 + a s + ā t + s t ≠ 0` on the bidisc for `‖a‖ ≤ 1`, from
`|1 + a s|² − |ā + s|² = (1 − |a|²)(1 − |s|²)`. `noZero_mul_edge`: multiplying the coefficients
of a multiaffine polynomial with no zero in the polydisc by the edge factor of `{u, v}` keeps it
zero-free (two contractions of the product with the edge polynomial, `asano_edge`). Induction over
the edges `u < v` (in the order `Fintype.equivFin ι`) starting from `∏ (1 + z i)` gives `lee_yang`.
`lee_yang_outside` is the symmetry `P(z) = (∏ z i) · conj P(1/z̄)` (`lyPoly_reflect`).

`edge_sharp_norm`, `edge_sharp_herm`: the edge polynomial has a zero in the bidisc for `a = 5/4`,
and for couplings `1, −1` that are not conjugate, so neither hypothesis can be dropped.
-/

open Complex Finset

noncomputable section

namespace LeanClassics.LeeYang

/-! ### Asano's contraction, pointwise -/

/-- A linear function `p + q y` with no zero in the open unit disc has `‖q‖ ≤ ‖p‖`. -/
lemma norm_le_of_linear_ne_zero {p q : ℂ} (h : ∀ y : ℂ, ‖y‖ < 1 → p + q * y ≠ 0) :
    ‖q‖ ≤ ‖p‖ := by
  by_contra hlt
  push Not at hlt
  have hq : q ≠ 0 := by
    rintro rfl
    rw [norm_zero] at hlt
    exact absurd hlt (not_lt.mpr (norm_nonneg _))
  apply h (-p / q)
  · rw [norm_div, norm_neg, div_lt_one (norm_pos_iff.mpr hq)]
    exact hlt
  · field_simp
    ring

/-- The parallelogram law along a real direction. -/
lemma norm_sq_add_sub_real (C D : ℂ) (t : ℝ) :
    ‖C + D * t‖ ^ 2 + ‖C + D * (-(t : ℂ))‖ ^ 2 = 2 * ‖C‖ ^ 2 + 2 * t ^ 2 * ‖D‖ ^ 2 := by
  simp only [Complex.sq_norm, Complex.normSq_apply]
  simp
  ring

/-- **Asano's contraction.** If `A + B x + C y + D x y` has no zero with `‖x‖, ‖y‖ < 1`, then
`A + D z` has no zero with `‖z‖ < 1`. -/
theorem asano_contract {A B C D : ℂ}
    (h : ∀ x y : ℂ, ‖x‖ < 1 → ‖y‖ < 1 → A + B * x + C * y + D * (x * y) ≠ 0) :
    ∀ z : ℂ, ‖z‖ < 1 → A + D * z ≠ 0 := by
  have h1 : ∀ x : ℂ, ‖x‖ < 1 → ‖C + D * x‖ ≤ ‖A + B * x‖ := fun x hx =>
    norm_le_of_linear_ne_zero fun y hy => by
      have := h x y hx hy
      convert this using 1
      ring
  have h2 : ∀ y : ℂ, ‖y‖ < 1 → ‖B + D * y‖ ≤ ‖A + C * y‖ := fun y hy =>
    norm_le_of_linear_ne_zero fun x hx => by
      have := h x y hx hy
      convert this using 1
      ring
  have hA : A ≠ 0 := by simpa using h 0 0 (by simp) (by simp)
  have key : ∀ t : ℝ, 0 ≤ t → t < 1 → t * ‖D‖ ≤ ‖A‖ := by
    intro t ht0 ht1
    have ht : ‖(t : ℂ)‖ < 1 := by
      rw [Complex.norm_real, Real.norm_of_nonneg ht0]
      exact ht1
    have htn : ‖(-(t : ℂ))‖ < 1 := by rwa [norm_neg]
    have sq_le : ∀ {p q : ℝ}, 0 ≤ p → p ≤ q → p ^ 2 ≤ q ^ 2 := fun hp hpq =>
      pow_le_pow_left₀ hp hpq 2
    have e1 := sq_le (norm_nonneg _) (h1 _ ht)
    have e2 := sq_le (norm_nonneg _) (h1 _ htn)
    have e3 := sq_le (norm_nonneg _) (h2 _ ht)
    have e4 := sq_le (norm_nonneg _) (h2 _ htn)
    have p1 := norm_sq_add_sub_real C D t
    have p2 := norm_sq_add_sub_real A B t
    have p3 := norm_sq_add_sub_real B D t
    have p4 := norm_sq_add_sub_real A C t
    have hsq : (t * ‖D‖) ^ 2 ≤ ‖A‖ ^ 2 := by
      have hB := sq_nonneg ‖B‖
      have hC := sq_nonneg ‖C‖
      have ht2 : t ^ 2 ≤ 1 := by nlinarith
      nlinarith
    nlinarith [norm_nonneg A, norm_nonneg D, mul_nonneg ht0 (norm_nonneg D)]
  intro z hz
  by_cases hD : D = 0
  · simpa [hD] using hA
  intro h0
  have hDz : ‖D * z‖ < ‖A‖ := by
    have hk := key ((1 + ‖z‖) / 2) (by positivity) (by linarith)
    have hDpos : 0 < ‖D‖ := norm_pos_iff.mpr hD
    rw [norm_mul]
    nlinarith
  have : A = -(D * z) := by linear_combination h0
  rw [this, norm_neg] at hDz
  exact lt_irrefl _ hDz

/-- **Two contractions.** If `g(s, t) = g₀₀ + g₁₀ s + g₀₁ t + g₁₁ s t` and the edge polynomial
`1 + b s + c t + s t` have no zero on the open bidisc, neither has
`g₀₀ + b g₁₀ s + c g₀₁ t + g₁₁ s t`. -/
theorem asano_edge {g00 g10 g01 g11 b c : ℂ}
    (hg : ∀ s t : ℂ, ‖s‖ < 1 → ‖t‖ < 1 → g00 + g10 * s + g01 * t + g11 * (s * t) ≠ 0)
    (he : ∀ s t : ℂ, ‖s‖ < 1 → ‖t‖ < 1 → 1 + b * s + c * t + s * t ≠ 0) :
    ∀ s t : ℂ, ‖s‖ < 1 → ‖t‖ < 1 → g00 + b * g10 * s + c * g01 * t + g11 * (s * t) ≠ 0 := by
  have K : ∀ s t₁ t₂ : ℂ, ‖s‖ < 1 → ‖t₁‖ < 1 → ‖t₂‖ < 1 →
      (g00 + g01 * t₁) * (1 + c * t₂) + (g10 + g11 * t₁) * (b + t₂) * s ≠ 0 := by
    intro s t₁ t₂ hs ht₁ ht₂
    have := asano_contract (A := (g00 + g01 * t₁) * (1 + c * t₂))
      (B := (g10 + g11 * t₁) * (1 + c * t₂)) (C := (g00 + g01 * t₁) * (b + t₂))
      (D := (g10 + g11 * t₁) * (b + t₂)) (fun x y hx hy => by
        have := mul_ne_zero (hg x t₁ hx ht₁) (he y t₂ hy ht₂)
        convert this using 1
        ring) s hs
    exact this
  intro s t hs ht
  have := asano_contract (A := g00 + g10 * b * s) (B := g01 + g11 * b * s)
    (C := g00 * c + g10 * s) (D := g01 * c + g11 * s) (fun x y hx hy => by
      have := K s x y hs hx hy
      convert this using 1
      ring) t ht
  convert this using 1
  ring

/-- The edge polynomial `1 + a s + ā t + s t` has no zero on the open bidisc when `‖a‖ ≤ 1`. -/
theorem edge_ne_zero {a : ℂ} (ha : ‖a‖ ≤ 1) :
    ∀ s t : ℂ, ‖s‖ < 1 → ‖t‖ < 1 → 1 + a * s + (starRingEnd ℂ) a * t + s * t ≠ 0 := by
  intro s t hs ht h0
  have hid : normSq (1 + a * s) - normSq ((starRingEnd ℂ) a + s) =
      (1 - normSq a) * (1 - normSq s) := by
    simp only [normSq_apply]
    simp
    ring
  have hrel : 1 + a * s = -(t * ((starRingEnd ℂ) a + s)) := by linear_combination h0
  have hn : normSq (1 + a * s) = normSq t * normSq ((starRingEnd ℂ) a + s) := by
    rw [hrel, normSq_neg, normSq_mul]
  have sq_lt : ∀ w : ℂ, ‖w‖ < 1 → normSq w < 1 := fun w hw => by
    rw [← Complex.sq_norm]
    nlinarith [norm_nonneg w]
  have hs2 := sq_lt s hs
  have ht2 := sq_lt t ht
  have ha2 : normSq a ≤ 1 := by
    rw [← Complex.sq_norm]
    nlinarith [norm_nonneg a]
  have hm0 := normSq_nonneg ((starRingEnd ℂ) a + s)
  have hP : 0 ≤ (1 - normSq a) * (1 - normSq s) := mul_nonneg (by linarith) (by linarith)
  have hm : normSq ((starRingEnd ℂ) a + s) = 0 := by nlinarith [normSq_nonneg t]
  have hN : normSq (1 + a * s) = 0 := by rw [hn, hm, mul_zero]
  have ha1 : normSq a = 1 := by
    have h1s : 0 < 1 - normSq s := by linarith
    have : (1 - normSq a) * (1 - normSq s) = 0 := by linarith
    rcases mul_eq_zero.mp this with h | h
    · linarith
    · linarith
  have hsa : s = -(starRingEnd ℂ) a := by
    have := normSq_eq_zero.mp hm
    linear_combination this
  rw [hsa, normSq_neg, normSq_conj, ha1] at hs2
  exact lt_irrefl _ hs2

/-- `|a| = 5/4`: the edge polynomial vanishes at `s = t = −1/2`. -/
theorem edge_sharp_norm :
    ∃ s t : ℂ, ‖s‖ < 1 ∧ ‖t‖ < 1 ∧
      1 + (5 / 4 : ℂ) * s + (starRingEnd ℂ) (5 / 4 : ℂ) * t + s * t = 0 := by
  refine ⟨-1 / 2, -1 / 2, ?_, ?_, ?_⟩
  · rw [norm_div, norm_neg, norm_one, Complex.norm_ofNat]; norm_num
  · rw [norm_div, norm_neg, norm_one, Complex.norm_ofNat]; norm_num
  · rw [show (5 / 4 : ℂ) = ((5 / 4 : ℝ) : ℂ) by push_cast; ring, Complex.conj_ofReal]
    push_cast
    ring

/-- Couplings `1` and `−1` (not conjugate): `1 + s − t + s t` vanishes at `s = −1/2`, `t = 1/3`. -/
theorem edge_sharp_herm :
    ∃ s t : ℂ, ‖s‖ < 1 ∧ ‖t‖ < 1 ∧ 1 + (1 : ℂ) * s + (-1 : ℂ) * t + s * t = 0 := by
  refine ⟨-1 / 2, 1 / 3, ?_, ?_, ?_⟩
  · rw [norm_div, norm_neg, norm_one, Complex.norm_ofNat]; norm_num
  · rw [norm_div, norm_one, Complex.norm_ofNat]; norm_num
  · ring

/-! ### Multiaffine polynomials -/

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The multiaffine polynomial with coefficients `F`, evaluated at `z`. -/
def ev (F : Finset ι → ℂ) (z : ι → ℂ) : ℂ := ∑ S : Finset ι, F S * ∏ i ∈ S, z i

/-- `F` has no zero in the open unit polydisc. -/
def NoZeroInDisc (F : Finset ι → ℂ) : Prop :=
  ∀ z : ι → ℂ, (∀ i, ‖z i‖ < 1) → ev F z ≠ 0

/-- The edge factor of `{u, v}`: `b` if `u ∈ S`, `v ∉ S`; `c` if `v ∈ S`, `u ∉ S`; else `1`. -/
def edgeFactor (u v : ι) (b c : ℂ) (S : Finset ι) : ℂ :=
  if u ∈ S ∧ v ∉ S then b else if v ∈ S ∧ u ∉ S then c else 1

omit [Fintype ι] in
lemma prod_split (f : ι → ℂ) (S : Finset ι) {u v : ι} (huv : u ≠ v) :
    ∏ i ∈ S, f i = (if u ∈ S then f u else 1) * (if v ∈ S then f v else 1) *
      ∏ i ∈ (S.erase u).erase v, f i := by
  by_cases hu : u ∈ S <;> by_cases hv : v ∈ S
  · have hv' : v ∈ S.erase u := mem_erase.mpr ⟨huv.symm, hv⟩
    rw [if_pos hu, if_pos hv, mul_assoc, mul_prod_erase _ _ hv', mul_prod_erase _ _ hu]
  · have hv' : v ∉ S.erase u := fun h => hv (mem_of_mem_erase h)
    rw [if_pos hu, if_neg hv, erase_eq_of_notMem hv', mul_one, mul_prod_erase _ _ hu]
  · have hv' : v ∈ S.erase u := mem_erase.mpr ⟨huv.symm, hv⟩
    rw [if_neg hu, if_pos hv, erase_eq_of_notMem hu, one_mul, mul_prod_erase _ _ hv]
  · rw [if_neg hu, if_neg hv, erase_eq_of_notMem hu, erase_eq_of_notMem hv, one_mul, one_mul]

/-- **Adding an edge.** Multiplying the coefficients by an edge factor whose edge polynomial is
zero-free on the bidisc keeps the polynomial zero-free on the polydisc. -/
theorem noZero_mul_edge {F : Finset ι → ℂ} (hF : NoZeroInDisc F) {u v : ι} (huv : u ≠ v)
    {b c : ℂ} (he : ∀ s t : ℂ, ‖s‖ < 1 → ‖t‖ < 1 → 1 + b * s + c * t + s * t ≠ 0) :
    NoZeroInDisc (fun S => F S * edgeFactor u v b c S) := by
  intro z hz
  set R : Finset ι → ℂ := fun S => F S * ∏ i ∈ (S.erase u).erase v, z i with hR
  set G00 := ∑ S : Finset ι, if u ∉ S ∧ v ∉ S then R S else 0
  set G10 := ∑ S : Finset ι, if u ∈ S ∧ v ∉ S then R S else 0
  set G01 := ∑ S : Finset ι, if u ∉ S ∧ v ∈ S then R S else 0
  set G11 := ∑ S : Finset ι, if u ∈ S ∧ v ∈ S then R S else 0
  -- the rest of the product does not see the coordinates `u`, `v`
  have hrest : ∀ (s t : ℂ) (S : Finset ι), ∏ i ∈ (S.erase u).erase v,
      Function.update (Function.update z u s) v t i = ∏ i ∈ (S.erase u).erase v, z i := by
    intro s t S
    refine prod_congr rfl fun i hi => ?_
    have hiv : i ≠ v := ne_of_mem_erase hi
    have hiu : i ≠ u := ne_of_mem_erase (mem_of_mem_erase hi)
    rw [Function.update_of_ne hiv, Function.update_of_ne hiu]
  have hdec : ∀ s t : ℂ, ev F (Function.update (Function.update z u s) v t) =
      G00 + G10 * s + G01 * t + G11 * (s * t) := by
    intro s t
    have hzu : Function.update (Function.update z u s) v t u = s := by
      rw [Function.update_of_ne huv, Function.update_self]
    have hzv : Function.update (Function.update z u s) v t v = t := Function.update_self _ _ _
    simp only [G00, G10, G01, G11, sum_mul, ← sum_add_distrib, ev]
    refine sum_congr rfl fun S _ => ?_
    rw [prod_split _ S huv, hzu, hzv, hrest]
    by_cases hu : u ∈ S <;> by_cases hv : v ∈ S <;> simp [hu, hv, hR] <;> ring
  have hH : ev (fun S => F S * edgeFactor u v b c S) z =
      G00 + b * G10 * z u + c * G01 * z v + G11 * (z u * z v) := by
    simp only [G00, G10, G01, G11, sum_mul, mul_sum, ← sum_add_distrib, ev]
    refine sum_congr rfl fun S _ => ?_
    rw [prod_split _ S huv]
    by_cases hu : u ∈ S <;> by_cases hv : v ∈ S <;> simp [hu, hv, hR, edgeFactor] <;> ring
  rw [hH]
  refine asano_edge (fun s t hs ht => ?_) he _ _ (hz u) (hz v)
  rw [← hdec]
  refine hF _ fun i => ?_
  by_cases hiv : i = v
  · subst hiv; rw [Function.update_self]; exact ht
  by_cases hiu : i = u
  · subst hiu; rw [Function.update_of_ne hiv, Function.update_self]; exact hs
  rw [Function.update_of_ne hiv, Function.update_of_ne hiu]
  exact hz i

/-- The coefficients built from the edges in `E`. -/
def edgeCoeff (a : ι → ι → ℂ) (E : Finset (ι × ι)) (S : Finset ι) : ℂ :=
  ∏ e ∈ E, edgeFactor e.1 e.2 (a e.1 e.2) (a e.2 e.1) S

omit [DecidableEq ι] in
theorem noZero_empty : NoZeroInDisc (fun _ : Finset ι => (1 : ℂ)) := by
  intro z hz
  have : ev (fun _ : Finset ι => (1 : ℂ)) z = ∏ i, (1 + z i) := by
    rw [prod_one_add, powerset_univ, ev]
    simp
  rw [this, prod_ne_zero_iff]
  intro i _ h
  have : z i = -1 := by linear_combination h
  have := hz i
  rw [‹z i = -1›, norm_neg, norm_one] at this
  exact lt_irrefl _ this

theorem noZero_edgeCoeff {a : ι → ι → ℂ} (hsym : ∀ i j, a j i = (starRingEnd ℂ) (a i j))
    (hle : ∀ i j, ‖a i j‖ ≤ 1) (E : Finset (ι × ι)) (hE : ∀ e ∈ E, e.1 ≠ e.2) :
    NoZeroInDisc (edgeCoeff a E) := by
  induction E using Finset.induction_on with
  | empty =>
    have h1 : edgeCoeff a (∅ : Finset (ι × ι)) = fun _ => 1 := by
      funext S
      simp [edgeCoeff]
    rw [h1]
    exact noZero_empty
  | insert e E he ih =>
    have ih' := ih fun e' he' => hE e' (mem_insert_of_mem he')
    have hstep := noZero_mul_edge ih' (hE e (mem_insert_self e E))
      (b := a e.1 e.2) (c := a e.2 e.1) (by rw [hsym e.1 e.2]; exact edge_ne_zero (hle _ _))
    have hfun : edgeCoeff a (insert e E) =
        fun S => edgeCoeff a E S * edgeFactor e.1 e.2 (a e.1 e.2) (a e.2 e.1) S := by
      funext S
      rw [edgeCoeff, prod_insert he, mul_comm]
      rfl
    rw [hfun]
    exact hstep

/-! ### The Lee–Yang polynomial -/

/-- The Lee–Yang polynomial `∑_S (∏_{i ∈ S} ∏_{j ∉ S} a i j) ∏_{i ∈ S} z i`. -/
def lyPoly (a : ι → ι → ℂ) (z : ι → ℂ) : ℂ :=
  ∑ S : Finset ι, (∏ i ∈ S, ∏ j ∈ Sᶜ, a i j) * ∏ i ∈ S, z i

/-- The edges `u < v` in the order of `Fintype.equivFin ι`. -/
def ltEdges (ι : Type*) [Fintype ι] [DecidableEq ι] : Finset (ι × ι) :=
  univ.filter fun e => (Fintype.equivFin ι e.1 : ℕ) < Fintype.equivFin ι e.2

lemma lyCoeff_eq_edgeCoeff (a : ι → ι → ℂ) (S : Finset ι) :
    ∏ i ∈ S, ∏ j ∈ Sᶜ, a i j = edgeCoeff a (ltEdges ι) S := by
  set f := Fintype.equivFin ι
  set h : ι × ι → ℂ := fun e => if e.1 ∈ S ∧ e.2 ∉ S then a e.1 e.2 else 1 with hh
  -- the edge factor splits into the two orientations
  have hsplit : ∀ e : ι × ι, edgeFactor e.1 e.2 (a e.1 e.2) (a e.2 e.1) S = h e * h e.swap := by
    intro e
    by_cases h1 : e.1 ∈ S <;> by_cases h2 : e.2 ∈ S <;> simp [edgeFactor, hh, h1, h2]
  have hall : ∏ i ∈ S, ∏ j ∈ Sᶜ, a i j = ∏ e : ι × ι, h e := by
    rw [Fintype.prod_prod_type]
    rw [← prod_filter_mul_prod_filter_not univ (fun i => i ∈ S)]
    have h1 : ∏ x ∈ univ.filter (fun i => i ∉ S), ∏ y, h (x, y) = 1 := by
      refine prod_eq_one fun x hx => prod_eq_one fun y _ => ?_
      simp only [mem_filter] at hx
      simp [hh, hx.2]
    have hS : univ.filter (fun i => i ∈ S) = S := by ext; simp
    rw [h1, mul_one, hS]
    refine prod_congr rfl fun x hx => ?_
    rw [← prod_filter_mul_prod_filter_not univ (fun j => j ∈ S)]
    have h2 : ∏ y ∈ univ.filter (fun j => j ∈ S), h (x, y) = 1 :=
      prod_eq_one fun y hy => by simp only [mem_filter] at hy; simp [hh, hy.2]
    rw [h2, one_mul]
    have hc : univ.filter (fun j => j ∉ S) = Sᶜ := by ext; simp
    rw [hc]
    refine prod_congr rfl fun y hy => ?_
    rw [mem_compl] at hy
    simp [hh, hx, hy]
  rw [hall, edgeCoeff]
  simp only [hsplit, prod_mul_distrib]
  -- split all ordered pairs into `<`, `>` and the diagonal
  have hgt : ∏ e ∈ ltEdges ι, h e.swap =
      ∏ e ∈ univ.filter (fun e : ι × ι => (f e.2 : ℕ) < f e.1), h e := by
    refine prod_nbij' Prod.swap Prod.swap ?_ ?_ ?_ ?_ ?_ <;> simp [ltEdges, f]
  rw [hgt]
  have hdiag : ∏ e ∈ univ.filter (fun e : ι × ι => ¬ (f e.1 : ℕ) < f e.2 ∧ ¬ (f e.2 : ℕ) < f e.1),
      h e = 1 := by
    refine prod_eq_one fun e he => ?_
    simp only [mem_filter, mem_univ, true_and, not_lt] at he
    have : e.1 = e.2 := f.injective (Fin.ext (le_antisymm he.2 he.1))
    simp [hh, this]
  rw [← prod_filter_mul_prod_filter_not univ (fun e : ι × ι => (f e.1 : ℕ) < f e.2)]
  rw [← prod_filter_mul_prod_filter_not (univ.filter fun e : ι × ι => ¬ (f e.1 : ℕ) < f e.2)
    (fun e : ι × ι => (f e.2 : ℕ) < f e.1)]
  rw [filter_filter, filter_filter]
  have hfl : (univ.filter fun e : ι × ι => ¬ (f e.1 : ℕ) < f e.2 ∧ (f e.2 : ℕ) < f e.1) =
      univ.filter fun e : ι × ι => (f e.2 : ℕ) < f e.1 := by
    ext e; simp only [mem_filter, mem_univ, true_and]
    constructor
    · exact fun h => h.2
    · exact fun h => ⟨not_lt.mpr h.le, h⟩
  rw [hfl, hdiag, mul_one]
  rfl

/-- **Lee–Yang (Asano's proof).** For Hermitian couplings of modulus at most `1`, the Lee–Yang
polynomial has no zero with every `‖z i‖ < 1`. -/
theorem lee_yang (a : ι → ι → ℂ) (hsym : ∀ i j, a j i = (starRingEnd ℂ) (a i j))
    (hle : ∀ i j, ‖a i j‖ ≤ 1) (z : ι → ℂ) (hz : ∀ i, ‖z i‖ < 1) : lyPoly a z ≠ 0 := by
  have hE : ∀ e ∈ ltEdges ι, e.1 ≠ e.2 := by
    intro e he heq
    simp [ltEdges, heq] at he
  have := noZero_edgeCoeff hsym hle (ltEdges ι) hE z hz
  have hev : lyPoly a z = ev (edgeCoeff a (ltEdges ι)) z := by
    unfold lyPoly ev
    refine sum_congr rfl fun S _ => ?_
    rw [lyCoeff_eq_edgeCoeff]
  rwa [hev]

/-- The symmetry `P(z) = (∏ z i) · conj P(1 / z̄)` for Hermitian couplings and `z i ≠ 0`. -/
theorem lyPoly_reflect (a : ι → ι → ℂ) (hsym : ∀ i j, a j i = (starRingEnd ℂ) (a i j))
    (z : ι → ℂ) (hz : ∀ i, z i ≠ 0) :
    lyPoly a z = (∏ i, z i) * (starRingEnd ℂ) (lyPoly a fun i => ((starRingEnd ℂ) (z i))⁻¹) := by
  unfold lyPoly
  rw [map_sum, mul_sum]
  have hc : ∀ S : Finset ι, (starRingEnd ℂ) (∏ i ∈ S, ∏ j ∈ Sᶜ, a i j) =
      ∏ i ∈ Sᶜ, ∏ j ∈ Sᶜᶜ, a i j := by
    intro S
    rw [compl_compl, map_prod, prod_comm]
    refine prod_congr rfl fun j _ => ?_
    rw [map_prod]
    refine prod_congr rfl fun i _ => ?_
    rw [hsym, Complex.conj_conj]
  have hz' : ∀ S : Finset ι, (∏ i, z i) *
      (starRingEnd ℂ) (∏ i ∈ S, ((starRingEnd ℂ) (z i))⁻¹) = ∏ i ∈ Sᶜ, z i := by
    intro S
    rw [map_prod]
    simp only [map_inv₀, Complex.conj_conj]
    rw [← prod_compl_mul_prod S, mul_assoc, ← prod_mul_distrib]
    rw [prod_eq_one fun i _ => mul_inv_cancel₀ (hz i), mul_one]
  have hterm : ∀ S : Finset ι, (∏ i, z i) * (starRingEnd ℂ)
      ((∏ i ∈ S, ∏ j ∈ Sᶜ, a i j) * ∏ i ∈ S, ((starRingEnd ℂ) (z i))⁻¹) =
      (∏ i ∈ Sᶜ, ∏ j ∈ Sᶜᶜ, a i j) * ∏ i ∈ Sᶜ, z i := by
    intro S
    rw [map_mul, hc, ← hz']
    ring
  simp only [hterm]
  exact (Fintype.sum_bijective compl compl_bijective _ _ fun S => rfl).symm

/-- **Lee–Yang outside the disc**: no zero with every `‖z i‖ > 1`. -/
theorem lee_yang_outside (a : ι → ι → ℂ) (hsym : ∀ i j, a j i = (starRingEnd ℂ) (a i j))
    (hle : ∀ i j, ‖a i j‖ ≤ 1) (z : ι → ℂ) (hz : ∀ i, 1 < ‖z i‖) : lyPoly a z ≠ 0 := by
  have hz0 : ∀ i, z i ≠ 0 := fun i h => by
    have := hz i
    rw [h, norm_zero] at this
    linarith
  rw [lyPoly_reflect a hsym z hz0]
  refine mul_ne_zero (prod_ne_zero_iff.mpr fun i _ => hz0 i) ?_
  rw [map_ne_zero]
  refine lee_yang a hsym hle _ fun i => ?_
  rw [norm_inv, Complex.norm_conj]
  exact inv_lt_one_of_one_lt₀ (hz i)

/-- **The circle theorem.** Every zero of `x ↦ P(x, …, x)` lies on the unit circle. -/
theorem lee_yang_circle (a : ι → ι → ℂ) (hsym : ∀ i j, a j i = (starRingEnd ℂ) (a i j))
    (hle : ∀ i j, ‖a i j‖ ≤ 1) (x : ℂ) (hx : lyPoly a (fun _ => x) = 0) : ‖x‖ = 1 := by
  rcases lt_trichotomy ‖x‖ 1 with h | h | h
  · exact absurd hx (lee_yang a hsym hle _ fun _ => h)
  · exact h
  · exact absurd hx (lee_yang_outside a hsym hle _ fun _ => h)

/-- **Ising form** (Lee and Yang 1952): for a symmetric ferromagnetic coupling `J ≥ 0` and inverse
temperature `β ≥ 0`, the zeros in the fugacity `x` of
`∑_S x^{|S|} ∏_{i ∈ S} ∏_{j ∉ S} exp(−2 β J i j)` lie on `‖x‖ = 1`. -/
theorem lee_yang_ising (J : ι → ι → ℝ) (hJs : ∀ i j, J j i = J i j) (hJ : ∀ i j, 0 ≤ J i j)
    {β : ℝ} (hβ : 0 ≤ β) (x : ℂ)
    (hx : ∑ S : Finset ι, (∏ i ∈ S, ∏ j ∈ Sᶜ, ((Real.exp (-2 * β * J i j) : ℝ) : ℂ)) *
      x ^ S.card = 0) : ‖x‖ = 1 := by
  refine lee_yang_circle (fun i j => ((Real.exp (-2 * β * J i j) : ℝ) : ℂ)) (fun i j => ?_)
    (fun i j => ?_) x ?_
  · rw [Complex.conj_ofReal, hJs]
  · rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
    have := mul_nonneg hβ (hJ i j)
    linarith
  · rw [← hx]
    unfold lyPoly
    refine sum_congr rfl fun S _ => ?_
    rw [prod_const]

end LeanClassics.LeeYang
