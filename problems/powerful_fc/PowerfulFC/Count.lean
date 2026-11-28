import PowerfulFC.Decomp

/-!
# `#{n ≤ N powerful} = ∑_{b ≤ K squarefree} ⌊√(N / b³)⌋`
-/

open Finset

namespace PowerfulFC

lemma card_filter_sq_mul_cube_le (N b : ℕ) (hb : 0 < b) :
    #{a ∈ Icc 1 N | a ^ 2 * b ^ 3 ≤ N} = Nat.sqrt (N / b ^ 3) := by
  have hb3 : 0 < b ^ 3 := pow_pos hb 3
  have : ({a ∈ Icc 1 N | a ^ 2 * b ^ 3 ≤ N} : Finset ℕ) = Icc 1 (Nat.sqrt (N / b ^ 3)) := by
    ext a
    simp only [mem_filter, mem_Icc]
    rw [Nat.le_sqrt', Nat.le_div_iff_mul_le hb3]
    constructor
    · rintro ⟨⟨h1, _⟩, h3⟩; exact ⟨h1, h3⟩
    · rintro ⟨h1, h3⟩
      refine ⟨⟨h1, ?_⟩, h3⟩
      calc a ≤ a ^ 2 := by nlinarith
        _ ≤ a ^ 2 * b ^ 3 := Nat.le_mul_of_pos_right _ hb3
        _ ≤ N := h3
  rw [this, Nat.card_Icc]; omega

/-- The count of powerful numbers in `[1, N]`, given any `K` with `b³ ≤ N → b ≤ K`. -/
theorem card_powerful_eq_sum (N K : ℕ) (hK : ∀ b, 1 ≤ b → b ^ 3 ≤ N → b ≤ K) :
    #{n ∈ Icc 1 N | n.Powerful} =
      ∑ b ∈ {b ∈ Icc 1 K | Squarefree b}, Nat.sqrt (N / b ^ 3) := by
  set T : Finset (ℕ × ℕ) :=
    {p ∈ Icc 1 N ×ˢ Icc 1 K | Squarefree p.2 ∧ p.1 ^ 2 * p.2 ^ 3 ≤ N} with hT
  have himage : T.image (fun p => p.1 ^ 2 * p.2 ^ 3) = {n ∈ Icc 1 N | n.Powerful} := by
    ext n
    simp only [hT, mem_image, mem_filter, mem_product, mem_Icc, Prod.exists]
    constructor
    · rintro ⟨a, b, ⟨⟨⟨ha1, _⟩, hb1, _⟩, _, hle⟩, rfl⟩
      refine ⟨⟨?_, hle⟩, powerful_sq_mul_cube a b⟩
      exact Nat.one_le_iff_ne_zero.2 (mul_ne_zero (pow_ne_zero _ (by omega)) (pow_ne_zero _ (by omega)))
    · rintro ⟨⟨hn1, hnN⟩, hP⟩
      obtain ⟨a, b, ha, hb, rfl⟩ := exists_decomp (by omega) hP
      have hb0 : 0 < b := Nat.pos_of_ne_zero hb.ne_zero
      have hb3 : 0 < b ^ 3 := pow_pos hb0 3
      have ha2 : 0 < a ^ 2 := pow_pos ha 2
      refine ⟨a, b, ⟨⟨⟨ha, ?_⟩, hb0, hK b hb0 ?_⟩, hb, hnN⟩, rfl⟩
      · calc a ≤ a ^ 2 := by nlinarith
          _ ≤ a ^ 2 * b ^ 3 := Nat.le_mul_of_pos_right _ hb3
          _ ≤ N := hnN
      · calc b ^ 3 ≤ a ^ 2 * b ^ 3 := Nat.le_mul_of_pos_left _ ha2
          _ ≤ N := hnN
  have hinj : Set.InjOn (fun p : ℕ × ℕ => p.1 ^ 2 * p.2 ^ 3) T := by
    rintro ⟨a, b⟩ hab ⟨c, d⟩ hcd h
    simp only [hT, coe_filter, mem_product, mem_Icc, Set.mem_ofPred_eq] at hab hcd
    obtain ⟨h1, h2⟩ := decomp_unique (by omega) (by omega) hab.2.1 hcd.2.1 h
    exact Prod.ext h1 h2
  rw [← himage, card_image_of_injOn hinj]
  rw [card_eq_sum_card_fiberwise (f := Prod.snd) (t := {b ∈ Icc 1 K | Squarefree b})]
  · refine sum_congr rfl fun b hb => ?_
    simp only [mem_filter, mem_Icc] at hb
    rw [← card_filter_sq_mul_cube_le N b (by omega)]
    refine card_bij (fun p _ => p.1) ?_ ?_ ?_
    · intro p hp
      simp only [hT, mem_filter, mem_product, mem_Icc] at hp ⊢
      obtain ⟨⟨⟨⟨h1, h2⟩, _⟩, _, h4⟩, h5⟩ := hp
      exact ⟨⟨h1, h2⟩, h5 ▸ h4⟩
    · intro p hp q hq h
      simp only [hT, mem_filter] at hp hq
      exact Prod.ext h (hp.2.trans hq.2.symm)
    · intro a ha
      simp only [mem_filter, mem_Icc] at ha
      refine ⟨(a, b), ?_, rfl⟩
      simp only [hT, mem_filter, mem_product, mem_Icc]
      exact ⟨⟨⟨ha.1, hb.1⟩, hb.2, ha.2⟩, trivial⟩
  · intro p hp
    simp only [hT, coe_filter, mem_product, mem_Icc, Set.mem_ofPred_eq] at hp
    simp only [coe_filter, mem_Icc, Set.mem_ofPred_eq]
    exact ⟨hp.1.2, hp.2.1⟩

end PowerfulFC
