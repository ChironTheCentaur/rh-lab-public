import OAI.RhSiegel

open Complex

namespace G2bCheck

theorem exists_siegel_constant_free {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ ≠ 1 →
      C * (q : ℝ) ^ (-ε) ≤ ‖χ.LFunction 1‖ :=
  RhSiegel.exists_siegel_constant hε

end G2bCheck

#print axioms G2bCheck.exists_siegel_constant_free
