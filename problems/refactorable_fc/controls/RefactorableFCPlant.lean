import RefactorableFC
/-! PLANTED CONTROL: lines 6, 10, 13, 30, 35, 46 and 50 must fail to compile; the rest (the true restatements, and formal-conjectures'
own tests showing the copied definition is neither empty nor everything) must pass. -/
open RefactorableFC

theorem plant1 : {n : ℕ | n.IsRefactorable}.HasDensity 1 := refactorable_hasDensity_zero

-- progression conjecture with the order reversed
theorem plant2 : ∀ m n₀ : ℕ, 1 ≤ m → n₀.IsRefactorable → ∃ n : ℕ, n < n₀ ∧ n.IsRefactorable ∧ n ≡ n₀ [MOD m] :=
  zelinsky_refactorable_progression_conjecture

-- the copied definition must reject 10
theorem plant3 : Nat.IsRefactorable 10 := by decide

theorem true1 : {n : ℕ | n.IsRefactorable}.HasDensity 0 := refactorable_hasDensity_zero

theorem true2 : ∀ m n₀ : ℕ, 1 ≤ m → n₀.IsRefactorable → ∃ n : ℕ, n₀ < n ∧ n.IsRefactorable ∧ n ≡ n₀ [MOD m] :=
  zelinsky_refactorable_progression_conjecture

/-- formal-conjectures' `isRefactorable_eight_and_nine` (Apache-2.0, The Formal Conjectures Authors). -/
theorem isRefactorable_eight_and_nine : Nat.IsRefactorable 8 ∧ Nat.IsRefactorable 9 := by
  decide

/-- formal-conjectures' `not_isRefactorable_zero_and_ten` (Apache-2.0, The Formal Conjectures Authors). -/
theorem not_isRefactorable_zero_and_ten : ¬ Nat.IsRefactorable 0 ∧ ¬ Nat.IsRefactorable 10 := by
  decide

-- FC's unconditional no-three statement with Ljunggren faked by `rfl`: the fake must not typecheck
theorem plant4 (n : ℕ) : ¬ (n.IsRefactorable ∧ (n + 1).IsRefactorable ∧ (n + 2).IsRefactorable) :=
  no_three_consecutive_refactorable_of_ljunggren (by intro x y h; exact Or.inl rfl) n

-- gap 3 instead of 2
theorem plant5 (hL : Ljunggren) (n : ℕ) :
    ¬ (n.IsRefactorable ∧ (n + 1).IsRefactorable ∧ (n + 3).IsRefactorable) :=
  no_three_consecutive_refactorable_of_ljunggren hL n

theorem true3 (hL : Ljunggren) (n : ℕ) :
    ¬ (n.IsRefactorable ∧ (n + 1).IsRefactorable ∧ (n + 2).IsRefactorable) :=
  no_three_consecutive_refactorable_of_ljunggren hL n

-- the covering sieve with the residue 833 dropped from the survivors: the kernel check must fail
def sieveBad : Bool := (List.range 1680).all fun r =>
  r % 2 == 0 || [1, 7, 839].contains (r % 840) ||
    LjunggrenProof.mods.any fun m => LjunggrenProof.bad m.1 m.2 r
set_option maxRecDepth 100000 in
theorem plant6 : sieveBad = true := by decide +kernel

-- Ljunggren without the solution 239 must not follow
theorem plant7 : ∀ x y : ℕ, x ^ 2 + 1 = 2 * y ^ 4 → x = 1 := fun x y h =>
  (LjunggrenProof.ljunggren x y h).elim id (fun h239 => by omega)

theorem true4 (n : ℕ) : ¬ (n.IsRefactorable ∧ (n + 1).IsRefactorable ∧ (n + 2).IsRefactorable) :=
  no_three_consecutive_refactorable n

theorem true5 : Ljunggren := LjunggrenProof.ljunggren

theorem true6 : LjunggrenProof.sieveOK = true := LjunggrenProof.sieveOK_eq
