import LeanClassics.SharpIff

/-!
# Schoenfeld's bound implies RH

Schoenfeld (1976, "Sharper bounds for the Chebyshev functions θ(x) and ψ(x). II", Math. Comp. 30,
337-360) proved that under RH, `|π(x) − li(x)| < √x log x / (8π)` for `x ≥ 2657` (as stated in Fungrim
entry 375afe, which cites that paper). This file
proves only the easy converse: **any** bound of that shape implies RH, whatever its constant, its
threshold, and whichever primitive of `1/log` is used for `li`.

* `riemannHypothesis_of_primeCounting_bound`: if `|π(x) − (Li(x) + c)| ≤ K √x log x` for all
  `x ≥ x₀`, then RH. Here `Li(x) = ∫₂ˣ dt/log t`, so the offset `c` covers the logarithmic
  integral `li(x) = Li(x) + li(2)` without defining the principal value.
* `riemannHypothesis_of_schoenfeld`: the special case `K = 1/(8π)`, `x₀ = 2657` (strict or not).
* `riemannHypothesis_iff_exists_primeCounting_bound`: RH ⇔ some such bound holds (the forward
  direction is von Koch's `PiSharp.primeCounting_sharp_explicit`, with `c = 0` and an unstated `K`).

Not proved here: Schoenfeld's explicit constant `1/(8π)` and threshold `2657` under RH.

Proof. `c = O(√x log x)` because `√x log x ≥ 1` for `x ≥ 3`, so the hypothesis gives
`π(x) − Li(x) = O(√x log x)`, and `SharpIff.riemannHypothesis_iff_primeCounting_sharp` gives RH.
-/

open Filter Asymptotics

noncomputable section

namespace LeanClassics.Schoenfeld

/-- `1 ≤ √x log x` for `x ≥ 3`. -/
lemma one_le_sqrt_mul_log {x : ℝ} (hx : 3 ≤ x) : 1 ≤ Real.sqrt x * Real.log x := by
  have hs : 1 ≤ Real.sqrt x := by rw [Real.one_le_sqrt]; linarith
  have hl : 1 ≤ Real.log x := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    linarith [Real.exp_one_lt_d9]
  nlinarith

/-- **Any bound `|π(x) − (Li(x) + c)| ≤ K √x log x` for `x ≥ x₀` implies RH.** -/
theorem riemannHypothesis_of_primeCounting_bound (c K x₀ : ℝ)
    (h : ∀ x : ℝ, x₀ ≤ x →
      |(Nat.primeCounting ⌊x⌋₊ : ℝ) - ((∫ t in (2 : ℝ)..x, 1 / Real.log t) + c)|
        ≤ K * (Real.sqrt x * Real.log x)) :
    RiemannHypothesis := by
  refine SharpIff.riemannHypothesis_iff_primeCounting_sharp.2 (IsBigO.of_bound (|K| + |c|) ?_)
  filter_upwards [eventually_ge_atTop x₀, eventually_ge_atTop 3] with x hx hx3
  have hf := one_le_sqrt_mul_log hx3
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (by linarith)]
  have h1 := h x hx
  have e : (Nat.primeCounting ⌊x⌋₊ : ℝ) - ∫ t in (2 : ℝ)..x, 1 / Real.log t
      = ((Nat.primeCounting ⌊x⌋₊ : ℝ) - ((∫ t in (2 : ℝ)..x, 1 / Real.log t) + c)) + c := by ring
  rw [e]
  calc _ ≤ |(Nat.primeCounting ⌊x⌋₊ : ℝ) - ((∫ t in (2 : ℝ)..x, 1 / Real.log t) + c)| + |c| :=
        abs_add_le _ _
    _ ≤ K * (Real.sqrt x * Real.log x) + |c| * (Real.sqrt x * Real.log x) := by
        gcongr
        nlinarith [abs_nonneg c]
    _ ≤ (|K| + |c|) * (Real.sqrt x * Real.log x) := by
        nlinarith [le_abs_self K]

/-- **Schoenfeld's bound implies RH**: if `|π(x) − (Li(x) + c)| ≤ √x log x / (8π)` for every
`x ≥ 2657` (for any offset `c`, e.g. `c = li(2)`), then RH. -/
theorem riemannHypothesis_of_schoenfeld (c : ℝ)
    (h : ∀ x : ℝ, 2657 ≤ x →
      |(Nat.primeCounting ⌊x⌋₊ : ℝ) - ((∫ t in (2 : ℝ)..x, 1 / Real.log t) + c)|
        ≤ Real.sqrt x * Real.log x / (8 * Real.pi)) :
    RiemannHypothesis :=
  riemannHypothesis_of_primeCounting_bound c (1 / (8 * Real.pi)) 2657 fun x hx =>
    (h x hx).trans_eq (by ring)

/-- The strict form of Schoenfeld's bound implies RH. -/
theorem riemannHypothesis_of_schoenfeld_lt (c : ℝ)
    (h : ∀ x : ℝ, 2657 ≤ x →
      |(Nat.primeCounting ⌊x⌋₊ : ℝ) - ((∫ t in (2 : ℝ)..x, 1 / Real.log t) + c)|
        < Real.sqrt x * Real.log x / (8 * Real.pi)) :
    RiemannHypothesis :=
  riemannHypothesis_of_schoenfeld c fun x hx => (h x hx).le

/-- **RH ⇔ `|π(x) − Li(x)| ≤ K √x log x` for some `K` and all `x ≥ 2`.** -/
theorem riemannHypothesis_iff_exists_primeCounting_bound :
    RiemannHypothesis ↔ ∃ K : ℝ, ∀ x : ℝ, 2 ≤ x →
      |(Nat.primeCounting ⌊x⌋₊ : ℝ) - ∫ t in (2 : ℝ)..x, 1 / Real.log t|
        ≤ K * (Real.sqrt x * Real.log x) :=
  ⟨PiSharp.primeCounting_sharp_explicit, fun ⟨K, hK⟩ =>
    riemannHypothesis_of_primeCounting_bound 0 K 2 fun x hx => by simpa using hK x hx⟩

end LeanClassics.Schoenfeld
