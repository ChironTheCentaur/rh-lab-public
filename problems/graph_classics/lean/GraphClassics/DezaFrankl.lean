import Mathlib.GroupTheory.Perm.Fin

/-!
# The Deza–Frankl theorem on intersecting families of permutations

A family of permutations of an `(n + 1)`-element set in which every two members agree somewhere
(`σ i = τ i` for some `i`) has at most `n!` members (Deza and Frankl 1977):
`GraphClassics.DezaFrankl.card_le_of_intersecting`. The permutations fixing a point show that this
is attained: `GraphClassics.DezaFrankl.exists_card_eq`.

## Proof

The rotations `i ↦ i + k` of `Fin (n + 1)` fix no point unless `k = 0`. Send `σ` to
`σ ∘ (i ↦ i + σ⁻¹ 0)`, which fixes `0`. If two members `σ ≠ τ` of the family had the same image,
then `τ⁻¹ σ` would be a nontrivial rotation, so `σ` and `τ` would agree nowhere. So the family
injects into the `n!` permutations fixing `0` (Mathlib's `Equiv.Perm.decomposeFin`).
-/

open Finset Equiv

namespace GraphClassics.DezaFrankl

lemma decomposeFin_fst {n : ℕ} (τ : Perm (Fin (n + 1))) : (Perm.decomposeFin τ).1 = τ 0 := by
  conv_rhs => rw [← Perm.decomposeFin.symm_apply_apply τ]
  rw [← Prod.mk.eta (p := Perm.decomposeFin τ), Perm.decomposeFin_symm_apply_zero]

/-- **Deza–Frankl** (1977): permutations of `Fin (n + 1)` that pairwise agree somewhere number at
most `n!`. -/
theorem card_le_of_intersecting {n : ℕ} (F : Finset (Perm (Fin (n + 1))))
    (hF : ∀ σ ∈ F, ∀ τ ∈ F, ∃ i, σ i = τ i) : #F ≤ n.factorial := by
  classical
  let φ : Perm (Fin (n + 1)) → Perm (Fin (n + 1)) := fun σ => σ * Equiv.addRight (σ.symm 0)
  have hφ0 : ∀ σ, φ σ 0 = 0 := fun σ => by simp [φ]
  have hφ : Set.InjOn φ F := by
    intro σ hσ τ hτ h
    obtain ⟨i, hi⟩ := hF σ hσ τ hτ
    have key : ∀ j, σ (j + σ.symm 0) = τ (j + τ.symm 0) := fun j => by
      have := congrArg (fun π : Perm (Fin (n + 1)) => π j) h
      simpa [φ] using this
    have hab : σ.symm 0 = τ.symm 0 := by
      have h1 := key (i - σ.symm 0)
      rw [sub_add_cancel, hi] at h1
      have h2 := τ.injective h1
      have : i - σ.symm 0 + τ.symm 0 = i - σ.symm 0 + σ.symm 0 := by rw [← h2, sub_add_cancel]
      exact (add_left_cancel this).symm
    ext j
    have := key (j - σ.symm 0)
    rw [sub_add_cancel, hab, sub_add_cancel] at this
    exact congrArg Fin.val this
  let ψ : Perm (Fin (n + 1)) → Perm (Fin n) := fun σ => (Perm.decomposeFin (φ σ)).2
  have hψ : Set.InjOn ψ F := by
    intro σ hσ τ hτ h
    apply hφ hσ hτ
    apply Perm.decomposeFin.injective
    refine Prod.ext ?_ h
    rw [decomposeFin_fst, decomposeFin_fst, hφ0, hφ0]
  calc #F ≤ #(univ : Finset (Perm (Fin n))) :=
        card_le_card_of_injOn ψ (fun _ _ => mem_coe.2 (mem_univ _)) hψ
    _ = n.factorial := by rw [card_univ, Fintype.card_perm, Fintype.card_fin]

/-- The bound is attained by the `n!` permutations fixing `0`. -/
theorem exists_card_eq (n : ℕ) :
    ∃ F : Finset (Perm (Fin (n + 1))), #F = n.factorial ∧ ∀ σ ∈ F, ∀ τ ∈ F, ∃ i, σ i = τ i := by
  classical
  refine ⟨univ.image fun e => Perm.decomposeFin.symm (0, e), ?_, ?_⟩
  · rw [card_image_of_injective, card_univ, Fintype.card_perm, Fintype.card_fin]
    intro e e' h
    exact congrArg Prod.snd (Perm.decomposeFin.symm.injective h)
  · simp only [mem_image, mem_univ, true_and]
    rintro _ ⟨e, rfl⟩ _ ⟨e', rfl⟩
    exact ⟨0, by rw [Perm.decomposeFin_symm_apply_zero, Perm.decomposeFin_symm_apply_zero]⟩

end GraphClassics.DezaFrankl
