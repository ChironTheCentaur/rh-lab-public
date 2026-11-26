import MillsUncond
theorem plant_sorry : ∃ A > 1, Mills.IsMills A := sorry
axiom plant_ax : ∃ A > 1, Mills.IsMills A
theorem plant_axiom_use : ∃ A, Mills.IsMinMills A :=
  Mills.exists_isMinMills_of_exists (by obtain ⟨A, h1, h2⟩ := plant_ax; exact ⟨A, h1, h2⟩)
#print axioms plant_sorry
#print axioms plant_axiom_use
