import Speiser.Eta

/-! PLANTED CONTROL: the η and closed-ζ monotonicity proofs on near-miss statements. Lean MUST report an error inside
each planted declaration (checked as a set by controls/plants.sh); `EtaPlantTrue.lean` has the true forms. -/

open Complex Speiser Speiser.Eta

namespace EtaPlant

-- height lowered to |t| ≥ 4
theorem lower_height {t : ℝ} (ht : 4 ≤ |t|) :
    StrictAntiOn (fun σ : ℝ => ‖dirichletEta ((σ : ℂ) + t * I)‖) (Set.Iic 0) :=
  strictAntiOn_norm_eta_nonpos ht

-- the unconditional statement pushed to σ ≤ 1/2 (that is the RH-equivalent statement)
theorem unconditional_half {t : ℝ} (ht : 8 ≤ |t|) :
    StrictAntiOn (fun σ : ℝ => ‖dirichletEta ((σ : ℂ) + t * I)‖) (Set.Iic (1 / 2)) :=
  strictAntiOn_norm_eta_nonpos ht

-- the converse from monotonicity on the right half of the strip (the wrong side)
theorem converse_right_half
    (h : ∀ t : ℝ, 8 ≤ |t| →
      StrictAntiOn (fun σ : ℝ => ‖dirichletEta ((σ : ℂ) + t * I)‖) (Set.Ioo (1 / 2) 1)) :
    RiemannHypothesis :=
  riemannHypothesis_of_strictAntiOn_eta_strip h

-- Theorem 1.3's chain reversed
theorem chain_reversed {s : ℂ} (hσ : s.re < 1 / 2) (ht : 8 ≤ |s.im|) (hζ : riemannZeta s ≠ 0) :
    (deriv riemannZeta s / riemannZeta s).re < (deriv dirichletEta s / dirichletEta s).re :=
  (re_logDeriv_chain hσ ht hζ).1

-- the factor 1 - 2^{1-s} claimed nonzero up to σ < 2 (it vanishes at 1 + 2πik/log 2)
theorem factor_wide {s : ℂ} (hs : s.re < 2) : etaFactor s ≠ 0 :=
  etaFactor_ne_zero hs

-- the alternating series claimed (absolutely) for σ > 1/2 with the same proof
theorem series_half {s : ℂ} (hs : 1 / 2 < s.re) :
    HasSum (fun n : ℕ => (-1 : ℂ) ^ n / ((n : ℂ) + 1) ^ s) (dirichletEta s) :=
  hasSum_dirichletEta hs

-- the closed ζ criterion with the half-line moved to σ ≤ 3/4
theorem zeta_closed_shift :
    RiemannHypothesis ↔ ∀ t : ℝ, 8 ≤ |t| →
      StrictAntiOn (fun σ : ℝ => ‖riemannZeta ((σ : ℂ) + t * I)‖) (Set.Iic (3 / 4)) :=
  riemannHypothesis_iff_strictAntiOn_norm_zeta_Iic

end EtaPlant
