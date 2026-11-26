import LeanClassics.HorocycleUnfold
/-! Planted control for `LeanClassics.HorocycleUnfold` (run by `controls/plant_horocycle_unfold.sh`).
Errors must occur at exactly the planted lines listed in the script; the positive controls after them must be
accepted. Each plant changes one thing the proof relies on. -/

open Real Set MeasureTheory
open LeanClassics.HorocycleUnfold

noncomputable section

-- P1: the count of residues coprime to c replaced by c itself
example {h : ℝ → ℝ} (hint : Integrable h) {c : ℕ} (hc : 0 < c) :
    HasSum (fun d : ℤ => if Int.gcd c d = 1 then ∫ x in (0:ℝ)..1, h (c * x + d) else 0)
      ((c : ℝ) * ((c : ℝ)⁻¹ * ∫ u, h u)) := unfold_c hint hc

-- P2: the identity-coset term ψ(y) dropped
example {ψ : ℝ → ℝ} (hψ : Continuous ψ) {a : ℝ} (ha : 0 < a) (hb : ∀ v, ψ v ≠ 0 → a ≤ v) {y : ℝ}
    (hy : 0 < y) : ∫ x in (0:ℝ)..1, Eh ψ x y =
      ∑' c : ℕ, (c.totient : ℝ) * ((c : ℝ)⁻¹ * ∫ u, ψ (y / (u ^ 2 + (c * y) ^ 2))) := integral_Eh hψ ha hb hy

-- P3: the rescaling factor y instead of √y
example (ψ : ℝ → ℝ) {y : ℝ} (hy : 0 < y) (c : ℕ) :
    ∫ u, ψ (y / (u ^ 2 + (c * y) ^ 2)) = y * gW ψ (c * √y) := integral_rescale ψ hy c

-- P4: the prefactor X instead of X⁻¹
example {ψ : ℝ → ℝ} (hψ : Continuous ψ) {a : ℝ} (ha : 0 < a) (hb : ∀ v, ψ v ≠ 0 → a ≤ v) {X : ℝ}
    (hX : 0 < X) : ∫ x in (0:ℝ)..1, Eh ψ x (1 / X ^ 2) =
      ψ (1 / X ^ 2) + X * ∑' c : ℕ, ((c.totient : ℝ) / c) * gW ψ (c / X) := integral_Eh_X hψ ha hb hX

-- P5: support allowed to touch 0 (a = 0): the finiteness of the coset sum is what fails
example {ψ : ℝ → ℝ} (hb : ∀ v, ψ v ≠ 0 → 0 ≤ v) {y : ℝ} (hy : 0 < y) :
    ∃ S : Finset (ℕ × ℤ), ∀ x ∈ Icc (0:ℝ) 1, ∀ p ∉ S, term ψ x y p = 0 := exists_finset_term le_rfl hb hy

-- positive controls (must be accepted)
example {ψ : ℝ → ℝ} (hψ : Continuous ψ) {a : ℝ} (ha : 0 < a) (hb : ∀ v, ψ v ≠ 0 → a ≤ v) {X : ℝ}
    (hX : 0 < X) : ∫ x in (0:ℝ)..1, Eh ψ x (1 / X ^ 2) =
      ψ (1 / X ^ 2) + X⁻¹ * ∑' c : ℕ, ((c.totient : ℝ) / c) * gW ψ (c / X) := integral_Eh_X hψ ha hb hX
example {h : ℝ → ℝ} (hint : Integrable h) {c : ℕ} (hc : 0 < c) :
    HasSum (fun d : ℤ => if Int.gcd c d = 1 then ∫ x in (0:ℝ)..1, h (c * x + d) else 0)
      ((c.totient : ℝ) * ((c : ℝ)⁻¹ * ∫ u, h u)) := unfold_c hint hc
