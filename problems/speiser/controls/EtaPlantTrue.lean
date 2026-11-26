import Speiser.Eta

/-! SELF-PLANT for `EtaPlant.lean`: the same proof terms on the true statements. MUST compile. -/

open Complex Speiser Speiser.Eta

namespace EtaPlantTrue

theorem height {t : ℝ} (ht : 8 ≤ |t|) :
    StrictAntiOn (fun σ : ℝ => ‖dirichletEta ((σ : ℂ) + t * I)‖) (Set.Iic 0) :=
  strictAntiOn_norm_eta_nonpos ht

theorem of_rh (hRH : RiemannHypothesis) {t : ℝ} (ht : 8 ≤ |t|) :
    StrictAntiOn (fun σ : ℝ => ‖dirichletEta ((σ : ℂ) + t * I)‖) (Set.Iic (1 / 2)) :=
  strictAntiOn_norm_eta_of_RH hRH ht

theorem converse_left_half
    (h : ∀ t : ℝ, 8 ≤ |t| →
      StrictAntiOn (fun σ : ℝ => ‖dirichletEta ((σ : ℂ) + t * I)‖) (Set.Ioo 0 (1 / 2))) :
    RiemannHypothesis :=
  riemannHypothesis_of_strictAntiOn_eta_strip h

theorem chain {s : ℂ} (hσ : s.re < 1 / 2) (ht : 8 ≤ |s.im|) (hζ : riemannZeta s ≠ 0) :
    (deriv dirichletEta s / dirichletEta s).re < (deriv riemannZeta s / riemannZeta s).re :=
  (re_logDeriv_chain hσ ht hζ).1

theorem factor {s : ℂ} (hs : s.re < 1) : etaFactor s ≠ 0 :=
  etaFactor_ne_zero hs

theorem series {s : ℂ} (hs : 1 < s.re) :
    HasSum (fun n : ℕ => (-1 : ℂ) ^ n / ((n : ℂ) + 1) ^ s) (dirichletEta s) :=
  hasSum_dirichletEta hs

theorem zeta_closed :
    RiemannHypothesis ↔ ∀ t : ℝ, 8 ≤ |t| →
      StrictAntiOn (fun σ : ℝ => ‖riemannZeta ((σ : ℂ) + t * I)‖) (Set.Iic (1 / 2)) :=
  riemannHypothesis_iff_strictAntiOn_norm_zeta_Iic

end EtaPlantTrue
