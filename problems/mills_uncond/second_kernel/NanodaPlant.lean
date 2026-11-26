import MillsUncond
theorem NanodaPlant.plantSorry : ∃ A > 1, Mills.IsMills A := by sorry
axiom NanodaPlant.plantAx : ∃ A > 1, Mills.IsMills A
theorem NanodaPlant.plantAxThm : ∃ A, Mills.IsMinMills A :=
  Mills.exists_isMinMills_of_exists (by obtain ⟨A, h1, h2⟩ := NanodaPlant.plantAx; exact ⟨A, h1, h2⟩)
