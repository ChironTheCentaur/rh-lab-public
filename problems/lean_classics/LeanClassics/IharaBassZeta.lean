import LeanClassics.IharaZeta

/-!
# Ihara's zeta function in the Ihara–Bass determinant form

For a `(q+1)`-regular finite simple graph (`q ≥ 1`) on `n` vertices with `m` edges,
`Z(u) = 1 / ((1 - u²)^(m - n) · det(I - uA + q u² I))` for `‖u‖ (q + 1) < 1`
(Ihara 1966; Bass 1992; Terras, *Zeta functions of graphs*, Thm 2.5). For a connected graph `m - n = r - 1`,
`r` the rank of the fundamental group, which is the form map node `rh:analog:ihara-ramanujan` quotes.

Assembled, with nothing new beyond `|V| ≤ |E|`, from `LeanClassics.IharaZeta.ihara_theorem` (`Z = det(I - uB)⁻¹`),
`LeanClassics.IharaBass.bass` (Bass's identity) and `LeanClassics.IharaRamanujan.degMat_sub_one_of_regular`.
-/

open Matrix Finset

set_option linter.unusedSectionVars false

noncomputable section

namespace LeanClassics.IharaBassZeta

open IharaBass IharaRamanujan IharaZeta

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- A `(q+1)`-regular graph with `q ≥ 1` has at least as many edges as vertices. -/
lemma card_le_card_edgeFinset {q : ℕ} (hq : 1 ≤ q) (hreg : G.IsRegularOfDegree (q + 1)) :
    Fintype.card V ≤ #G.edgeFinset := by
  have h := G.sum_degrees_eq_twice_card_edges
  simp only [hreg.degree_eq, Finset.sum_const, Finset.card_univ, smul_eq_mul] at h
  nlinarith

/-- **Ihara's theorem, Ihara–Bass form.** For a `(q+1)`-regular graph, `q ≥ 1`, and `‖u‖ (q + 1) < 1`,
`Z(u) = ((1 - u²)^(|E| - |V|) · det(I - uA + q u² I))⁻¹`. -/
theorem iharaZeta_eq_iharaBass {q : ℕ} (hq : 1 ≤ q) (hreg : G.IsRegularOfDegree (q + 1)) {u : ℂ}
    (hu : ‖u‖ * ((q : ℝ) + 1) < 1) :
    iharaZeta G u = ((1 - u ^ 2) ^ (#G.edgeFinset - Fintype.card V) *
      det (1 - u • G.adjMatrix ℂ + ((q : ℂ) * u ^ 2) • (1 : Matrix V V ℂ)))⁻¹ := by
  rw [(ihara_theorem G hq hreg).1 u hu, bass G (card_le_card_edgeFinset G hq hreg) u,
    degMat_sub_one_of_regular G hreg, smul_smul, mul_comm (u ^ 2)]

end LeanClassics.IharaBassZeta
