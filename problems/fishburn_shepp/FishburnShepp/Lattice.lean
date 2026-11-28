import Mathlib

/-!
# Fishburn–Shepp, rung 1: the FKG step for order-preserving maps into `Fin m`

For a finite poset `α` and `x y z : α`, among the maps `ω : α → Fin m` with `a < b → ω a < ω b`, the events
`ω x < ω y` and `ω x < ω z` are positively correlated. This is Shepp's lattice argument: encode `ω` as
`(-ω x, i ↦ ω i - ω x)` in the distributive lattice `ℤ × (α → ℤ)`; the image is closed under `⊓` and `⊔`, and both
events are up-sets there, so the four functions theorem applies.
-/

open Finset
open scoped FinsetFamily

namespace FishburnShepp

variable {α : Type*} [PartialOrder α] [Fintype α] [DecidableEq α]

open scoped Classical in
/-- The maps `ω : α → Fin m` with `a < b → ω a < ω b`. -/
noncomputable def strictMaps (α : Type*) [PartialOrder α] [Fintype α] [DecidableEq α] (m : ℕ) :
    Finset (α → Fin m) :=
  {ω | ∀ a b : α, a < b → ω a < ω b}

omit [Fintype α] [DecidableEq α] in
lemma mem_strictMaps {m : ℕ} {ω : α → Fin m} [Fintype α] [DecidableEq α] :
    ω ∈ strictMaps α m ↔ ∀ a b : α, a < b → ω a < ω b := by
  classical
  simp [strictMaps]

/-- Shepp's encoding of a map, relative to the base point `x`. -/
def enc (x : α) {m : ℕ} (ω : α → Fin m) : ℤ × (α → ℤ) :=
  (-((ω x : ℕ) : ℤ), fun i ↦ ((ω i : ℕ) : ℤ) - ((ω x : ℕ) : ℤ))

omit [PartialOrder α] [Fintype α] [DecidableEq α] in
lemma enc_injective (x : α) (m : ℕ) : Function.Injective (enc x (m := m)) := by
  intro ω₁ ω₂ h
  simp only [enc, Prod.mk.injEq, neg_inj, funext_iff] at h
  obtain ⟨h₀, h₁⟩ := h
  funext i
  have := h₁ i
  apply Fin.ext
  omega

omit [Fintype α] [DecidableEq α] in
/-- An integer-valued strictly order-preserving map with values in `[0, m)` comes from a member of
`strictMaps α m`. -/
lemma exists_of_int [Fintype α] [DecidableEq α] {m : ℕ} (v : α → ℤ) (hv₀ : ∀ i, 0 ≤ v i)
    (hvm : ∀ i, v i < m) (hv : ∀ a b : α, a < b → v a < v b) :
    ∃ ω ∈ strictMaps α m, ∀ i, ((ω i : ℕ) : ℤ) = v i := by
  refine ⟨fun i ↦ ⟨(v i).toNat, by have := hv₀ i; have := hvm i; omega⟩, ?_, fun i ↦ ?_⟩
  · rw [mem_strictMaps]
    intro a b hab
    have := hv a b hab
    have := hv₀ a
    rw [Fin.lt_def]
    simp only
    omega
  · simp only
    have := hv₀ i
    omega

/-- Membership in the encoded image, in terms of an integer-valued map. -/
lemma mem_image_enc {x : α} {m : ℕ} {p : ℤ × (α → ℤ)} :
    p ∈ (strictMaps α m).image (enc x) ↔
      ∃ v : α → ℤ, (∀ i, 0 ≤ v i) ∧ (∀ i, v i < m) ∧ (∀ a b : α, a < b → v a < v b) ∧
        p = (-v x, fun i ↦ v i - v x) := by
  constructor
  · rintro hp
    obtain ⟨ω, hω, rfl⟩ := Finset.mem_image.1 hp
    rw [mem_strictMaps] at hω
    refine ⟨fun i ↦ ((ω i : ℕ) : ℤ), fun i ↦ by positivity, fun i ↦ by dsimp only; have := (ω i).2; omega,
      fun a b hab ↦ ?_, rfl⟩
    have := hω a b hab
    rw [Fin.lt_def] at this
    simp only
    omega
  · rintro ⟨v, hv₀, hvm, hv, rfl⟩
    obtain ⟨ω, hω, hωv⟩ := exists_of_int v hv₀ hvm hv
    refine Finset.mem_image.2 ⟨ω, hω, ?_⟩
    simp only [enc, hωv]

lemma sup_mem_image_enc {x : α} {m : ℕ} {p q : ℤ × (α → ℤ)}
    (hp : p ∈ (strictMaps α m).image (enc x)) (hq : q ∈ (strictMaps α m).image (enc x)) :
    p ⊔ q ∈ (strictMaps α m).image (enc x) := by
  obtain ⟨v, hv₀, hvm, hv, rfl⟩ := mem_image_enc.1 hp
  obtain ⟨w, hw₀, hwm, hw, rfl⟩ := mem_image_enc.1 hq
  refine mem_image_enc.2 ⟨fun i ↦ max (v i - v x) (w i - w x) + min (v x) (w x),
    fun i ↦ ?_, fun i ↦ ?_, fun a b hab ↦ ?_, ?_⟩
  · dsimp only; have := hv₀ i; have := hw₀ i; omega
  · dsimp only; have := hvm i; have := hwm i; omega
  · dsimp only; have := hv a b hab; have := hw a b hab; omega
  · ext i
    · simp only [Prod.fst_sup, sub_self, max_self, zero_add]
      omega
    · simp only [Prod.snd_sup, Pi.sup_apply, sub_self, max_self, zero_add]
      omega

lemma inf_mem_image_enc {x : α} {m : ℕ} {p q : ℤ × (α → ℤ)}
    (hp : p ∈ (strictMaps α m).image (enc x)) (hq : q ∈ (strictMaps α m).image (enc x)) :
    p ⊓ q ∈ (strictMaps α m).image (enc x) := by
  obtain ⟨v, hv₀, hvm, hv, rfl⟩ := mem_image_enc.1 hp
  obtain ⟨w, hw₀, hwm, hw, rfl⟩ := mem_image_enc.1 hq
  refine mem_image_enc.2 ⟨fun i ↦ min (v i - v x) (w i - w x) + max (v x) (w x),
    fun i ↦ ?_, fun i ↦ ?_, fun a b hab ↦ ?_, ?_⟩
  · dsimp only; have := hv₀ i; have := hw₀ i; omega
  · dsimp only; have := hvm i; have := hwm i; omega
  · dsimp only; have := hv a b hab; have := hw a b hab; omega
  · ext i
    · simp only [Prod.fst_inf, sub_self, min_self, zero_add]
      omega
    · simp only [Prod.snd_inf, Pi.inf_apply, sub_self, min_self, zero_add]
      omega

open scoped Classical in
/-- **Shepp's correlation inequality** for order-preserving maps into `Fin m`: the events `ω x < ω y` and
`ω x < ω z` are positively correlated under the uniform measure on `strictMaps α m`. -/
theorem card_mul_card_le_strictMaps (m : ℕ) (x y z : α) :
    #{ω ∈ strictMaps α m | ω x < ω y} * #{ω ∈ strictMaps α m | ω x < ω z} ≤
      #(strictMaps α m) * #{ω ∈ strictMaps α m | ω x < ω y ∧ ω x < ω z} := by
  set S := (strictMaps α m).image (enc x) with hS
  let f₁ : ℤ × (α → ℤ) → ℕ := fun p ↦ if 0 < p.2 y then 1 else 0
  let f₂ : ℤ × (α → ℤ) → ℕ := fun p ↦ if 0 < p.2 z then 1 else 0
  let f₃ : ℤ × (α → ℤ) → ℕ := fun _ ↦ 1
  let f₄ : ℤ × (α → ℤ) → ℕ := fun p ↦ if 0 < p.2 y ∧ 0 < p.2 z then 1 else 0
  have key := four_functions_theorem f₁ f₂ f₃ f₄ (fun _ ↦ Nat.zero_le _) (fun _ ↦ Nat.zero_le _)
    (fun _ ↦ Nat.zero_le _) (fun _ ↦ Nat.zero_le _) (fun a b ↦ by
      simp only [f₁, f₂, f₃, f₄, Prod.snd_sup, Pi.sup_apply, one_mul]
      split_ifs with h1 h2 h3 <;> simp_all <;> omega)
    S S
  have hinf : S ⊼ S ⊆ S := by
    intro p hp
    obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_infs.1 hp
    exact inf_mem_image_enc ha hb
  have hsup : S ⊻ S ⊆ S := by
    intro p hp
    obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_sups.1 hp
    exact sup_mem_image_enc ha hb
  have h₃ : ∑ p ∈ S ⊼ S, f₃ p ≤ ∑ p ∈ S, f₃ p :=
    Finset.sum_le_sum_of_subset_of_nonneg hinf (fun _ _ _ ↦ Nat.zero_le _)
  have h₄ : ∑ p ∈ S ⊻ S, f₄ p ≤ ∑ p ∈ S, f₄ p :=
    Finset.sum_le_sum_of_subset_of_nonneg hsup (fun _ _ _ ↦ Nat.zero_le _)
  have key' := key.trans (Nat.mul_le_mul h₃ h₄)
  have hinj : Set.InjOn (enc x) (strictMaps α m : Set (α → Fin m)) :=
    (enc_injective x m).injOn
  simp only [hS, Finset.sum_image hinj, f₁, f₂, f₃, f₄, enc, Finset.sum_const, smul_eq_mul,
    mul_one] at key'
  simp only [Finset.card_filter]
  convert key' using 3 <;> simp only [sub_pos, Nat.cast_lt, Fin.lt_def]

end FishburnShepp
