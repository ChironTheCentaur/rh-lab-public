/-
**One line of the weighted Nyman distance decides every zero-free half-plane right of a proved one.**

Write `d_M(σ)² = min ∫₀¹ |1 − ∑_{k<M} c_k {1/((k+1)x)}|² x^{2σ−1} dx` over `c : Fin M → ℂ` with `∑ c_k/(k+1) = 0`.
`NymanRateLine σ b` says: for every `η > 0` there is `C` with `d_M(σ)² ≤ C M^{−2(σ − b) + η}` for every `M ≥ 1`.

Let `ZeroFreeRight b₀` with `b₀ < 1` (any proved half-plane: QRH1 7/8, Liu, the tracker). Fix ONE line `b₀ < σ < 1`.
Then for every `1/2 ≤ b < σ`:

    ZeroFreeRight b  ↔  NymanRateLine σ b                     (`zeroFreeRight_iff_nymanRateLine`),

and at `b = 1/2`

    RH  ↔  NymanRateLine σ (1/2)                              (`riemannHypothesis_iff_nymanRateLine`),
    RH  ↔  ∃ σ ∈ (b₀, 1), NymanRateLine σ (1/2)               (`riemannHypothesis_iff_exists_nymanRateLine`).

`NymanLower.riemannHypothesis_iff_nyman_rate` needs the rate on EVERY line `1/2 < σ < 1`; here one line suffices.
Instances with the QRH1 half-plane (`OAIQuasiRH`, σ > 7/8) and Liu's (`LiuHalfPlane`, σ > bLiu) are below, with those
half-planes as Prop hypotheses; the tracker instance (σ > 8733819666133/10¹³, no hypothesis) belongs in the
`qrh1_trk_uncond` build.

Proof. (⇒) `NymanExponent.nymanWeighted_rate_sharp` at `b`. (⇐) If a zero `ρ` had `Re ρ = β > b`, then
`β ≤ b₀ < 1` and `NymanLower.nymanWeighted_lower` (which takes ANY zero, with the half-plane `b₀ < σ`) gives
`κ M^{−2(σ−β) − g/2} ≤ d_M(σ)²` for every admissible `c`, `g = β − b`; the rate with `η = g/2` gives
`d_M(σ)² ≤ C M^{−2(σ−b) + g/2}` for some admissible `c`. The exponents differ by `g`, so `κ M^g ≤ C` for every `M`,
which fails for large `M`.

Limitation: lines `σ ≤ b₀` are not covered; the lower bound needs a proved half-plane left of the line.
No hypothesis beyond those in the statements is used.
-/
import LeanClassics.NymanLower
import LeanClassics.QuasiRH

open Complex Real Set Filter Topology MeasureTheory

namespace LeanClassics.NymanSingleLine

open LeanClassics.SBMGen (ZeroFreeRight)

/-- The weighted Nyman rate `M^{−2(σ − b) + η}`, every `η > 0`, on the single line `σ`. -/
def NymanRateLine (σ b : ℝ) : Prop :=
  ∀ η : ℝ, 0 < η → ∃ C : ℝ, ∀ M : ℕ, 1 ≤ M → ∃ c : Fin M → ℂ,
    ∑ k : Fin M, c k * ((1 / ((k : ℝ) + 1) : ℝ) : ℂ) = 0 ∧
    ∫ x in Ioc (0 : ℝ) 1,
      ‖1 - ∑ k : Fin M, c k * ((Int.fract ((1 / ((k : ℝ) + 1)) / x) : ℝ) : ℂ)‖ ^ 2 *
        x ^ (2 * σ - 1) ≤ C * (M : ℝ) ^ (-(2 * (σ - b)) + η)

/-- A zero-free half-plane `Re s > b₀` forces `1/2 ≤ b₀` (zeros on the critical line exist). -/
theorem half_le_of_zeroFreeRight {b₀ : ℝ} (h₀ : ZeroFreeRight b₀) : 1 / 2 ≤ b₀ := by
  obtain ⟨ρ, hρ, hre⟩ := LeanClassics.riemannZeta_zeros_on_critical_line_infinite.nonempty
  have := h₀ ρ hρ
  rwa [hre] at this

/-- **One line decides every half-plane right of a proved one.** Given `ZeroFreeRight b₀` with `b₀ < 1`, a line
`b₀ < σ < 1` and `1/2 ≤ b < σ`: no zero of ζ has real part `> b` iff `d_M(σ)² ≤ C M^{−2(σ−b)+η}` for every `η > 0`. -/
theorem zeroFreeRight_iff_nymanRateLine {b₀ : ℝ} (h₀ : ZeroFreeRight b₀) (hb₀1 : b₀ < 1)
    {σ : ℝ} (hb₀σ : b₀ < σ) (hσ1 : σ < 1) {b : ℝ} (hb : 1 / 2 ≤ b) (hbσ : b < σ) :
    ZeroFreeRight b ↔ NymanRateLine σ b := by
  constructor
  · intro hH η hη
    obtain ⟨C, -, hC⟩ := NymanExponent.nymanWeighted_rate_sharp hH hb (by linarith) hbσ hσ1 hη
    refine ⟨C, fun M hM => ?_⟩
    have e : -(2 * (σ - b) - η) = -(2 * (σ - b)) + η := by ring
    simpa only [e] using hC M hM
  · intro hrate
    by_contra hnot
    unfold ZeroFreeRight at hnot
    push_neg at hnot
    obtain ⟨s, hs, hbs⟩ := hnot
    have hs1 : s.re < 1 := lt_of_le_of_lt (h₀ s hs) hb₀1
    have hs0 : 0 < s.re := by linarith
    have hb₀h : 1 / 2 ≤ b₀ := half_le_of_zeroFreeRight h₀
    have hg0 : 0 < s.re - b := by linarith
    obtain ⟨κ, hκ, hlow⟩ := NymanLower.nymanWeighted_lower h₀ hb₀h hb₀1 hs hs0 hs1 hb₀σ hσ1
      (ε := (s.re - b) / 2) (by linarith)
    obtain ⟨C, hC⟩ := hrate ((s.re - b) / 2) (by linarith)
    have key : ∀ M : ℕ, 1 ≤ M → κ * (M : ℝ) ^ (s.re - b) ≤ C := by
      intro M hM
      obtain ⟨c, hsum, hint⟩ := hC M hM
      have h1 := (hlow M hM c hsum).trans hint
      have hM0 : (0 : ℝ) < M := by exact_mod_cast hM
      have e : -(2 * (σ - s.re) + (s.re - b) / 2) =
          (s.re - b) + (-(2 * (σ - b)) + (s.re - b) / 2) := by ring
      rw [e, Real.rpow_add hM0, ← mul_assoc] at h1
      exact le_of_mul_le_mul_right h1 (Real.rpow_pos_of_pos hM0 _)
    have hev := ((tendsto_rpow_atTop hg0).comp tendsto_natCast_atTop_atTop).eventually
      (eventually_gt_atTop (C / κ))
    obtain ⟨M, hM1, hMC⟩ := ((eventually_ge_atTop 1).and hev).exists
    have hk := key M hM1
    simp only [Function.comp_apply] at hMC
    rw [div_lt_iff₀ hκ] at hMC
    linarith [mul_comm κ ((M : ℝ) ^ (s.re - b))]

/-- **RH from ONE line.** Given `ZeroFreeRight b₀` with `b₀ < 1` and a line `b₀ < σ < 1`:
RH iff `d_M(σ)² ≤ C M^{−(2σ−1)+η}` for every `η > 0`. -/
theorem riemannHypothesis_iff_nymanRateLine {b₀ : ℝ} (h₀ : ZeroFreeRight b₀) (hb₀1 : b₀ < 1)
    {σ : ℝ} (hb₀σ : b₀ < σ) (hσ1 : σ < 1) :
    RiemannHypothesis ↔ NymanRateLine σ (1 / 2) := by
  rw [SBMGen.riemannHypothesis_iff_zeroFreeRight_half]
  have := half_le_of_zeroFreeRight h₀
  exact zeroFreeRight_iff_nymanRateLine h₀ hb₀1 hb₀σ hσ1 le_rfl (by linarith)

/-- **RH iff the rate holds on SOME line right of a proved half-plane.** -/
theorem riemannHypothesis_iff_exists_nymanRateLine {b₀ : ℝ} (h₀ : ZeroFreeRight b₀) (hb₀1 : b₀ < 1) :
    RiemannHypothesis ↔ ∃ σ : ℝ, b₀ < σ ∧ σ < 1 ∧ NymanRateLine σ (1 / 2) := by
  constructor
  · intro hRH
    refine ⟨(b₀ + 1) / 2, by linarith, by linarith, ?_⟩
    exact (riemannHypothesis_iff_nymanRateLine h₀ hb₀1 (by linarith) (by linarith)).1 hRH
  · rintro ⟨σ, hb₀σ, hσ1, h⟩
    exact (riemannHypothesis_iff_nymanRateLine h₀ hb₀1 hb₀σ hσ1).2 h

/-- RH from one line `7/8 < σ < 1`, given the QRH1 (OpenAI) half-plane. -/
theorem riemannHypothesis_iff_nymanRateLine_of_oai (H : QuasiRH.OAIQuasiRH) {σ : ℝ}
    (hσ : 7 / 8 < σ) (hσ1 : σ < 1) :
    RiemannHypothesis ↔ NymanRateLine σ (1 / 2) :=
  riemannHypothesis_iff_nymanRateLine (QuasiRH.zeroFreeRight_of_oai H) (by norm_num) hσ hσ1

/-- RH from one line `bLiu < σ < 1`, given Liu's half-plane. -/
theorem riemannHypothesis_iff_nymanRateLine_of_liu (H : QuasiRH.LiuHalfPlane) {σ : ℝ}
    (hσ : QuasiRH.bLiu < σ) (hσ1 : σ < 1) :
    RiemannHypothesis ↔ NymanRateLine σ (1 / 2) :=
  riemannHypothesis_iff_nymanRateLine (QuasiRH.zeroFreeRight_of_liu H)
    (by norm_num [QuasiRH.bLiu]) hσ hσ1

end LeanClassics.NymanSingleLine
