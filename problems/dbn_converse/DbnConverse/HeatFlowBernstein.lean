/-
**Heat-flow rung R2, generic part: Bernstein positivity for the kernel polynomial.**

Hakimoglu-Brown (arXiv:2610.12803, not refereed; main.tex eqs. compact-poly and bernstein) certify the kernel
polynomial `Φ(D,r) ≥ 0` of Lemma kernel-derivative (R1: `DbnConverse.HeatFlow.kernelPoly`) on `D ≥ 0`,
`0 ≤ r ≤ A₂` by compactifying `D = BU/(1−U)`, `r = A₂V`, splitting `U ∈ [0,1]` into 8 pieces and checking that all
degree-(4,4) Bernstein coefficients are nonnegative. This file is the generic half of that argument:

* `kernelPolyH`: `Φ` homogenised in `(D, E)`, with `kernelPolyH … D 1 r = kernelPoly … D r` (`kernelPolyH_one`)
  and degree-4 homogeneity (`kernelPolyH_smul`);
* `bern`, `bsum`, `bsum_nonneg`: the tensor Bernstein basis on `[0,1]²` and positivity from coefficients;
* `kernelPoly_nonneg_of_pieces`: if `kernelPolyH(B U, 1 − U, A₂ V) ≥ 0` for `U = (l + u)/8`, `l < 8`,
  `u, V ∈ [0,1]`, then `Φ ≥ 0` on the whole domain (`U = D/(D+B)`, `l = ⌊8U⌋`);
* `E20`, `exp_lower_E20`: the Taylor lower bound for `exp` used by the gates.

The 24 rows themselves are in the generated `HeatFlowCertificate.lean`.
-/
import DbnConverse.HeatFlowKernel
open Real Set Finset
noncomputable section
namespace DbnConverse.HeatFlow

def bern (a : ℕ) (u : ℝ) : ℝ := (Nat.choose 4 a : ℝ) * u ^ a * (1 - u) ^ (4 - a)

lemma bern_nonneg (a : ℕ) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) : 0 ≤ bern a u := by
  have h1 : 0 ≤ 1 - u := by linarith [hu.2]
  have h0 := hu.1
  unfold bern; positivity

/-- The binomial coefficients `C(4, a)`, for `simp`. -/
lemma choose_four : Nat.choose 4 0 = 1 ∧ Nat.choose 4 1 = 4 ∧ Nat.choose 4 2 = 6 ∧ Nat.choose 4 3 = 4 ∧
    Nat.choose 4 4 = 1 := by decide

def bsum (β : Fin 5 → Fin 5 → ℝ) (u v : ℝ) : ℝ := ∑ a : Fin 5, ∑ b : Fin 5, β a b * bern a u * bern b v

lemma bsum_nonneg {β : Fin 5 → Fin 5 → ℝ} (hβ : ∀ a b, 0 ≤ β a b) {u v : ℝ} (hu : u ∈ Icc (0 : ℝ) 1)
    (hv : v ∈ Icc (0 : ℝ) 1) : 0 ≤ bsum β u v :=
  Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ =>
    mul_nonneg (mul_nonneg (hβ a b) (bern_nonneg a hu)) (bern_nonneg b hv)

def kwH (B D E r : ℝ) : ℝ := D + (B - r) * E
def kΔH (B D E r : ℝ) : ℝ := kwH B D E r ^ 2 + 4 * D * r * E
def kNH (B lam mu D E r : ℝ) : ℝ :=
  2 * lam * kwH B D E r * kΔH B D E r - mu * (2 * kwH B D E r + 4 * B * E) * kΔH B D E r +
    8 * mu * B * kwH B D E r ^ 2 * E
def kernelPolyH (B A₂ lam mu D E r : ℝ) : ℝ :=
  2 * kΔH B D E r ^ 2 - (D + (A₂ + 3 * r) * E) * kNH B lam mu D E r

lemma kernelPolyH_one (B A₂ lam mu D r : ℝ) :
    kernelPolyH B A₂ lam mu D 1 r = kernelPoly B A₂ lam mu D r := by
  unfold kernelPolyH kNH kΔH kwH kernelPoly kN kΔ kw; ring

lemma kernelPolyH_smul (B A₂ lam mu c D E r : ℝ) :
    kernelPolyH B A₂ lam mu (c * D) (c * E) r = c ^ 4 * kernelPolyH B A₂ lam mu D E r := by
  unfold kernelPolyH kNH kΔH kwH; ring

theorem kernelPoly_nonneg_of_pieces {B A₂ lam mu : ℝ} (hB : 0 < B) (hA : 0 < A₂)
    (h : ∀ l : ℕ, l < 8 → ∀ u v : ℝ, u ∈ Icc (0 : ℝ) 1 → v ∈ Icc (0 : ℝ) 1 →
      0 ≤ kernelPolyH B A₂ lam mu (B * (((l : ℝ) + u) / 8)) (1 - ((l : ℝ) + u) / 8) (A₂ * v)) :
    ∀ D r : ℝ, 0 ≤ D → 0 ≤ r → r ≤ A₂ → 0 ≤ kernelPoly B A₂ lam mu D r := by
  intro D r hD hr hrA
  have hDB : 0 < D + B := by linarith
  set U := D / (D + B) with hU
  have hU0 : 0 ≤ U := div_nonneg hD hDB.le
  have hU1 : U < 1 := (div_lt_one hDB).2 (by linarith)
  set n := ⌊8 * U⌋₊ with hn
  have hn8 : n < 8 := by
    have : 8 * U < 8 := by linarith
    exact (Nat.floor_lt (by positivity)).2 (by exact_mod_cast this)
  set u := 8 * U - n with hu
  have hu0 : 0 ≤ u := by have := Nat.floor_le (by positivity : 0 ≤ 8 * U); simp only [hu]; linarith
  have hu1 : u ≤ 1 := by have := Nat.lt_floor_add_one (8 * U); simp only [hu]; linarith
  have hv0 : 0 ≤ r / A₂ := div_nonneg hr hA.le
  have hv1 : r / A₂ ≤ 1 := (div_le_one hA).2 hrA
  have key := h n hn8 u (r / A₂) ⟨hu0, hu1⟩ ⟨hv0, hv1⟩
  have e1 : ((n : ℝ) + u) / 8 = U := by simp only [hu]; ring
  rw [e1, mul_div_cancel₀ r hA.ne'] at key
  have hc : 0 < (D + B) / B := div_pos hDB hB
  have eD : (D + B) / B * (B * U) = D := by simp only [hU]; field_simp
  have eE : (D + B) / B * (1 - U) = 1 := by simp only [hU]; field_simp; ring
  rw [← kernelPolyH_one, ← eD, ← eE, kernelPolyH_smul]
  positivity

/-- The Taylor lower bound `E_20(x) = Σ_{n ≤ 20} xⁿ/n!` for `exp`. -/
def E20 (x : ℝ) : ℝ := ∑ i ∈ Finset.range 21, x ^ i / (Nat.factorial i)

lemma exp_lower_E20 {x : ℝ} (hx : 0 ≤ x) : E20 x ≤ exp x := Real.sum_le_exp_of_nonneg hx 21

end DbnConverse.HeatFlow
