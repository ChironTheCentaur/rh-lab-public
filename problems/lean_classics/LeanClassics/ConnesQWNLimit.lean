import LeanClassics.ConnesQWLimit

/-!
# The bottom of the spectrum of Connes' `QW_λ^N` as `N → ∞`

`QW L N` (`LeanClassics.ConnesQW`) is the Gram matrix of Weil's quadratic form on CCM's trigonometric basis
`U_{−N}, …, U_N` of the window of length `L = 2 log λ`. Its bottom eigenvalue is written here in Rayleigh form,

`eps L N = ⨅ {x | star x ⬝ᵥ x = 1}, Re (star x ⬝ᵥ (QW L N *ᵥ x))`,

so it is defined for every matrix, Hermitian or not, and is compared across `N` without any spectral theory.

## What is proved

* `rayleigh_pad`: zero-padding `Idx N → Idx M` (`N ≤ M`) preserves the quadratic form and the norm. The entries of
  `QW L M` at padded indices ARE the entries of `QW L N` (both are `weilForm (U_m) (U_n)` of the same integers `m, n`).
* `bddBelow_rayleigh`: on the unit sphere the Rayleigh values are bounded below (by `−Σ_{n,m} ‖QW_{nm}‖`), so the
  infimum is a real infimum, not Lean's junk value.
* `eps_antitone`: **`N ↦ eps L N` is antitone, unconditionally** (Galerkin monotonicity: a larger trial space).
* `eps_zero`: `eps L 0 = Re QW(U_0, U_0)` (a check that the definition is the honest infimum).
* `eps_nonneg_of_RH`: **RH, `0 < L` ⇒ `0 ≤ eps L N`** for every `N` (from `QW_posSemidef_of_RH'`).
* `tendsto_eps_of_RH`: **RH, `0 < L` ⇒ `eps L N → ⨅ N, eps L N` as `N → ∞`**, and the limit is `≥ 0`
  (`iInf_eps_nonneg_of_RH`).

## What is NOT claimed

Nothing about the value of the limit (CCM and Connes expect `eps L N → 0` and the ground state to approach a prolate
function; that is plan rung C-c, open), nor that `eps L N > 0`. Without RH the sequence is still antitone, but it is not
shown bounded below; Weil's criterion says that boundedness by `0` for all `L` is equivalent to RH, which is not
formalised in this direction here.
-/

noncomputable section

open Complex Matrix Filter Topology
open scoped ComplexConjugate ComplexOrder

namespace LeanClassics.ConnesQW

/-- The Rayleigh value `Re (star x ⬝ᵥ (QW L N *ᵥ x))`. -/
def rayleigh (L : ℝ) (N : ℕ) (x : Idx N → ℂ) : ℝ := (star x ⬝ᵥ (QW L N *ᵥ x)).re

/-- Unit vectors of `ℂ^{2N+1}` for the Hermitian inner product. -/
abbrev UnitVec (N : ℕ) := {x : Idx N → ℂ // star x ⬝ᵥ x = 1}

/-- **Bottom of the spectrum of `QW_λ^N`, in Rayleigh form.** -/
def eps (L : ℝ) (N : ℕ) : ℝ := ⨅ x : UnitVec N, rayleigh L N x.1

/-! ### Unit vectors -/

/-- The index `0 ∈ Idx N`. -/
def idx0 (N : ℕ) : Idx N := ⟨0, by simp⟩

lemma star_dotProduct_self_eq (N : ℕ) (x : Idx N → ℂ) :
    star x ⬝ᵥ x = ((∑ i, Complex.normSq (x i) : ℝ) : ℂ) := by
  simp only [dotProduct, Pi.star_apply, RCLike.star_def]
  push_cast
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.normSq_eq_conj_mul_self]

lemma norm_le_one_of_unit {N : ℕ} {x : Idx N → ℂ} (hx : star x ⬝ᵥ x = 1) (i : Idx N) : ‖x i‖ ≤ 1 := by
  rw [star_dotProduct_self_eq] at hx
  have hs : (∑ j, Complex.normSq (x j)) = 1 := by exact_mod_cast hx
  have hi : Complex.normSq (x i) ≤ 1 :=
    hs ▸ Finset.single_le_sum (f := fun j => Complex.normSq (x j)) (fun j _ => Complex.normSq_nonneg _)
      (Finset.mem_univ i)
  rw [Complex.normSq_eq_norm_sq] at hi
  nlinarith [norm_nonneg (x i)]

lemma unitVec_nonempty (N : ℕ) : Nonempty (UnitVec N) :=
  ⟨⟨Pi.single (idx0 N) 1, by simp⟩⟩

/-! ### Bounded below on the unit sphere -/

/-- On the unit sphere, `Re (star x ⬝ᵥ (A *ᵥ x)) ≥ −Σ_{i,j} ‖A_{ij}‖`. -/
lemma neg_sum_norm_le_re {N : ℕ} (A : Matrix (Idx N) (Idx N) ℂ) {x : Idx N → ℂ} (hx : star x ⬝ᵥ x = 1) :
    -(∑ i, ∑ j, ‖A i j‖) ≤ (star x ⬝ᵥ (A *ᵥ x)).re := by
  have hb : ‖star x ⬝ᵥ (A *ᵥ x)‖ ≤ ∑ i, ∑ j, ‖A i j‖ := by
    simp only [dotProduct, mulVec, Pi.star_apply]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [norm_mul, norm_star]
    calc ‖x i‖ * ‖∑ j, A i j * x j‖ ≤ 1 * ∑ j, ‖A i j‖ := by
          refine mul_le_mul (norm_le_one_of_unit hx i) ?_ (norm_nonneg _) zero_le_one
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
          rw [norm_mul]
          calc ‖A i j‖ * ‖x j‖ ≤ ‖A i j‖ * 1 :=
                mul_le_mul_of_nonneg_left (norm_le_one_of_unit hx j) (norm_nonneg _)
            _ = ‖A i j‖ := mul_one _
      _ = ∑ j, ‖A i j‖ := one_mul _
  have := Complex.abs_re_le_norm (star x ⬝ᵥ (A *ᵥ x))
  linarith [neg_abs_le (star x ⬝ᵥ (A *ᵥ x)).re]

lemma bddBelow_rayleigh (L : ℝ) (N : ℕ) : BddBelow (Set.range fun x : UnitVec N => rayleigh L N x.1) :=
  ⟨-(∑ i, ∑ j, ‖QW L N i j‖), by
    rintro _ ⟨x, rfl⟩
    exact neg_sum_norm_le_re (QW L N) x.2⟩

lemma eps_le_rayleigh (L : ℝ) {N : ℕ} {x : Idx N → ℂ} (hx : star x ⬝ᵥ x = 1) : eps L N ≤ rayleigh L N x :=
  ciInf_le (bddBelow_rayleigh L N) ⟨x, hx⟩

lemma le_eps {L : ℝ} {N : ℕ} {c : ℝ} (h : ∀ x : Idx N → ℂ, star x ⬝ᵥ x = 1 → c ≤ rayleigh L N x) : c ≤ eps L N := by
  have := unitVec_nonempty N
  exact le_ciInf fun x => h x.1 x.2

/-! ### Zero-padding `Idx N → Idx M` -/

/-- The inclusion `{−N, …, N} ⊆ {−M, …, M}`. -/
def idxEmb {N M : ℕ} (h : N ≤ M) (n : Idx N) : Idx M :=
  ⟨n.1, by
    have hn := Finset.mem_Icc.1 n.2
    have hNM : (N : ℤ) ≤ M := by exact_mod_cast h
    exact Finset.mem_Icc.2 ⟨by omega, by omega⟩⟩

lemma idxEmb_injective {N M : ℕ} (h : N ≤ M) : Function.Injective (idxEmb h) := by
  intro a b hab
  have := congrArg Subtype.val hab
  exact Subtype.ext this

/-- Zero-padding of a coefficient vector. -/
def pad {N M : ℕ} (_h : N ≤ M) (x : Idx N → ℂ) : Idx M → ℂ :=
  fun n => if hn : n.1 ∈ Finset.Icc (-(N : ℤ)) N then x ⟨n.1, hn⟩ else 0

lemma pad_idxEmb {N M : ℕ} (h : N ≤ M) (x : Idx N → ℂ) (n : Idx N) : pad h x (idxEmb h n) = x n := by
  simp [pad, idxEmb, n.2]

lemma pad_eq_zero {N M : ℕ} (h : N ≤ M) (x : Idx N → ℂ) {n : Idx M} (hn : n ∉ Set.range (idxEmb h)) :
    pad h x n = 0 := by
  unfold pad
  split_ifs with hmem
  · exact absurd ⟨⟨n.1, hmem⟩, rfl⟩ hn
  · rfl

/-- The entries of `QW L M` at padded indices are those of `QW L N` (same integers, same basis functions). -/
lemma QW_idxEmb (L : ℝ) {N M : ℕ} (h : N ≤ M) (n m : Idx N) :
    QW L M (idxEmb h n) (idxEmb h m) = QW L N n m := rfl

/-- Padding preserves sums of the form `Σ_i f(i) · pad x i`. -/
lemma sum_mul_pad {N M : ℕ} (h : N ≤ M) (x : Idx N → ℂ) (g : Idx M → ℂ) :
    ∑ j, g j * pad h x j = ∑ j, g (idxEmb h j) * x j := by
  symm
  refine Fintype.sum_of_injective (idxEmb h) (idxEmb_injective h) _ _ (fun j hj => ?_) (fun j => ?_)
  · simp [pad_eq_zero h x hj]
  · simp [pad_idxEmb]

lemma star_pad_dotProduct_pad {N M : ℕ} (h : N ≤ M) (x : Idx N → ℂ) :
    star (pad h x) ⬝ᵥ pad h x = star x ⬝ᵥ x := by
  simp only [dotProduct, Pi.star_apply]
  symm
  refine Fintype.sum_of_injective (idxEmb h) (idxEmb_injective h) _ _ (fun j hj => ?_) (fun j => ?_)
  · simp [pad_eq_zero h x hj]
  · simp [pad_idxEmb]

/-- **Zero-padding preserves the quadratic form of `QW`.** -/
lemma star_pad_dotProduct_QW_mulVec_pad (L : ℝ) {N M : ℕ} (h : N ≤ M) (x : Idx N → ℂ) :
    star (pad h x) ⬝ᵥ (QW L M *ᵥ pad h x) = star x ⬝ᵥ (QW L N *ᵥ x) := by
  simp only [dotProduct, mulVec, Pi.star_apply]
  simp_rw [sum_mul_pad h x]
  symm
  refine Fintype.sum_of_injective (idxEmb h) (idxEmb_injective h) _ _ (fun j hj => ?_) (fun j => ?_)
  · simp [pad_eq_zero h x hj]
  · simp only [pad_idxEmb, QW_idxEmb]

lemma rayleigh_pad (L : ℝ) {N M : ℕ} (h : N ≤ M) (x : Idx N → ℂ) :
    rayleigh L M (pad h x) = rayleigh L N x := by
  simp only [rayleigh, star_pad_dotProduct_QW_mulVec_pad]

/-! ### Monotonicity in `N` (unconditional) -/

/-- **Galerkin monotonicity**: `eps L M ≤ eps L N` for `N ≤ M`. -/
theorem eps_le_of_le (L : ℝ) {N M : ℕ} (h : N ≤ M) : eps L M ≤ eps L N :=
  le_eps fun x hx => (eps_le_rayleigh L ((star_pad_dotProduct_pad h x).trans hx)).trans_eq (rayleigh_pad L h x)

/-- **`N ↦ eps L N` is antitone**, with no hypothesis. -/
theorem eps_antitone (L : ℝ) : Antitone (eps L) := fun _ _ h => eps_le_of_le L h

/-! ### `N = 0`: the definition is the honest infimum -/

lemma rayleigh_zero (L : ℝ) (x : Idx 0 → ℂ) :
    rayleigh L 0 x = Complex.normSq (x (idx0 0)) * (QW L 0 (idx0 0) (idx0 0)).re := by
  have hu : ∀ i : Idx 0, i = idx0 0 := by
    intro i
    apply Subtype.ext
    have := Finset.mem_Icc.1 i.2
    simp [idx0]
    omega
  have hs : ∀ f : Idx 0 → ℂ, ∑ i, f i = f (idx0 0) := fun f => by
    rw [Fintype.sum_eq_single (idx0 0) (fun i hi => absurd (hu i) hi)]
  simp only [rayleigh, dotProduct, mulVec, hs, Pi.star_apply, RCLike.star_def]
  rw [show conj (x (idx0 0)) * (QW L 0 (idx0 0) (idx0 0) * x (idx0 0))
      = ((Complex.normSq (x (idx0 0)) : ℝ) : ℂ) * QW L 0 (idx0 0) (idx0 0) by
    rw [Complex.normSq_eq_conj_mul_self]; ring]
  simp

/-- `eps L 0 = Re QW(U_0, U_0)`. -/
theorem eps_zero (L : ℝ) : eps L 0 = (QW L 0 (idx0 0) (idx0 0)).re := by
  have hn : ∀ x : Idx 0 → ℂ, star x ⬝ᵥ x = 1 → Complex.normSq (x (idx0 0)) = 1 := by
    intro x hx
    rw [star_dotProduct_self_eq] at hx
    have hs : (∑ j, Complex.normSq (x j)) = 1 := by exact_mod_cast hx
    rwa [Fintype.sum_eq_single (idx0 0) (fun i hi => by
      exfalso; apply hi; apply Subtype.ext; have := Finset.mem_Icc.1 i.2; simp [idx0]; omega)] at hs
  apply le_antisymm
  · have h1 : star (Pi.single (idx0 0) (1 : ℂ)) ⬝ᵥ Pi.single (idx0 0) 1 = 1 := by simp
    refine (eps_le_rayleigh L h1).trans_eq ?_
    rw [rayleigh_zero, hn _ h1, one_mul]
  · exact le_eps fun x hx => by rw [rayleigh_zero, hn x hx, one_mul]

/-! ### Under RH -/

/-- **RH ⇒ `0 ≤ eps L N`** for every window length `L > 0` and every `N`. -/
theorem eps_nonneg_of_RH (hRH : RiemannHypothesis) {L : ℝ} (hL : 0 < L) (N : ℕ) : 0 ≤ eps L N :=
  le_eps fun x _ => (Complex.nonneg_iff.1 ((QW_posSemidef_of_RH' hRH hL N).dotProduct_mulVec_nonneg x)).1

lemma bddBelow_range_eps_of_RH (hRH : RiemannHypothesis) {L : ℝ} (hL : 0 < L) : BddBelow (Set.range (eps L)) :=
  ⟨0, by rintro _ ⟨N, rfl⟩; exact eps_nonneg_of_RH hRH hL N⟩

/-- **RH ⇒ the N-limit exists**: `eps L N → ⨅ N, eps L N` as `N → ∞` (antitone and bounded below by `0`). -/
theorem tendsto_eps_of_RH (hRH : RiemannHypothesis) {L : ℝ} (hL : 0 < L) :
    Tendsto (eps L) atTop (𝓝 (⨅ N, eps L N)) :=
  tendsto_atTop_ciInf (eps_antitone L) (bddBelow_range_eps_of_RH hRH hL)

/-- **RH ⇒ the limit is `≥ 0`.** -/
theorem iInf_eps_nonneg_of_RH (hRH : RiemannHypothesis) {L : ℝ} (hL : 0 < L) : 0 ≤ ⨅ N, eps L N :=
  le_ciInf fun N => eps_nonneg_of_RH hRH hL N

/-- **RH ⇒ the limit is at most every `eps L N`** (so the bottom of the spectrum decreases to it). -/
theorem iInf_eps_le (hRH : RiemannHypothesis) {L : ℝ} (hL : 0 < L) (N : ℕ) : ⨅ N, eps L N ≤ eps L N :=
  ciInf_le (bddBelow_range_eps_of_RH hRH hL) N

end LeanClassics.ConnesQW
