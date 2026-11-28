import FishburnShepp.Count

/-!
# The Fishburn–Shepp inequality (XYZ inequality)

For a finite poset `α` and `x y z : α`, count the linear extensions `σ` of `α` (order-preserving bijections
`α ≃ Fin (card α)`). Then

  `#{σ | σ x < σ y} * #{σ | σ x < σ z} ≤ #{σ} * #{σ | σ x < σ y ∧ σ x < σ z}`,

i.e. for a uniformly random linear extension, `P(x < y ∧ x < z) ≥ P(x < y) P(x < z)`.

Shepp, *The XYZ conjecture and the FKG inequality*, Ann. Probab. 10 (1982); Fishburn, *A correlational inequality for
linear extensions of a poset*, Order 1 (1984). Proof: Shepp's FKG argument on order-preserving maps into `Fin m`
(`FishburnShepp.card_mul_card_le_strictMaps`), the count `e · C(m, n) + O(m^(n-1))` of such maps
(`FishburnShepp.card_strictMaps_bounds`), and `m → ∞`, done here with one explicit `m`.
-/

open Finset

namespace FishburnShepp

variable {α : Type*} [PartialOrder α] [Fintype α] [DecidableEq α]

open scoped Classical in
/-- The linear extensions of a finite poset `α`, as order-preserving bijections `α ≃ Fin (card α)`. -/
noncomputable def linearExtensions (α : Type*) [PartialOrder α] [Fintype α] [DecidableEq α] :
    Finset (α ≃ Fin (Fintype.card α)) :=
  {σ | StrictMono σ}

omit [DecidableEq α] in
lemma mem_linearExtensions [DecidableEq α] {σ : α ≃ Fin (Fintype.card α)} :
    σ ∈ linearExtensions α ↔ StrictMono σ := by
  classical
  simp [linearExtensions]

open scoped Classical in
/-- Linear extensions are the injective members of `strictMaps α (card α)`. -/
lemma card_linearExtensions_filter (Q : (α → α → Prop) → Prop) :
    #{σ ∈ linearExtensions α | Q (fun a b ↦ σ a < σ b)} =
      #{f ∈ strictMaps α (Fintype.card α) | Function.Injective f ∧ Q (fun a b ↦ f a < f b)} := by
  rw [← card_image_of_injective _ (DFunLike.coe_injective (F := α ≃ Fin (Fintype.card α)))]
  congr 1
  ext f
  simp only [mem_image, mem_filter, mem_linearExtensions, mem_strictMaps]
  constructor
  · rintro ⟨σ, ⟨hσ, hQ⟩, rfl⟩
    exact ⟨fun a b hab ↦ hσ hab, σ.injective, hQ⟩
  · rintro ⟨hf, hfi, hQ⟩
    have hbij : Function.Bijective f :=
      (Fintype.bijective_iff_injective_and_card f).2 ⟨hfi, by simp⟩
    exact ⟨Equiv.ofBijective f hbij, ⟨fun a b hab ↦ hf a b hab, hQ⟩, rfl⟩

/-- The arithmetic of the limit step. -/
lemma limit_arith {e eA eB eAB C K F FA FB FAB M : ℕ}
    (hF : F ≤ e * C + K) (hFAB : FAB ≤ eAB * C + K) (hFA : eA * C ≤ FA) (hFB : eB * C ≤ FB)
    (hcorr : FA * FB ≤ F * FAB) (he : e ≤ M) (heAB : eAB ≤ M) (hK : 0 < K)
    (hC : (2 * M + 2) * K ≤ C) : eA * eB ≤ e * eAB := by
  by_contra h
  push Not at h
  have h1 : (eA * eB) * (C * C) ≤ (e * C + K) * (eAB * C + K) :=
    calc (eA * eB) * (C * C) = (eA * C) * (eB * C) := by ring
      _ ≤ FA * FB := Nat.mul_le_mul hFA hFB
      _ ≤ F * FAB := hcorr
      _ ≤ (e * C + K) * (eAB * C + K) := Nat.mul_le_mul hF hFAB
  have h2 : (e * eAB + 1) * (C * C) ≤ (eA * eB) * (C * C) := Nat.mul_le_mul_right _ h
  have h3 : K * C * (e + eAB) ≤ K * C * (2 * M) := Nat.mul_le_mul_left _ (by omega)
  have hKC : K ≤ C := le_trans (by nlinarith) hC
  have h4 : (2 * M + 2) * K * C ≤ C * C := Nat.mul_le_mul_right _ hC
  nlinarith

/-- Some `m` makes `C(m, n)` large against `n² m^(n-1)`. -/
lemma exists_choose_large (n M : ℕ) (hn : 1 ≤ n) :
    ∃ m : ℕ, 0 < m ∧ (2 * M + 2) * (n ^ 2 * m ^ (n - 1)) ≤ m.choose n := by
  set D := (2 * M + 2) * n ^ 2 * n.factorial * 2 ^ (n - 1) with hD
  set T := D + n with hT
  refine ⟨n + T, by omega, ?_⟩
  have hfac : 0 < n.factorial := Nat.factorial_pos n
  refine Nat.le_of_mul_le_mul_left ?_ hfac
  have hdesc : (T + 1) ^ n ≤ n.factorial * (n + T).choose n := by
    rw [← Nat.descFactorial_eq_factorial_mul_choose]
    calc (T + 1) ^ n = (n + T + 1 - n) ^ n := by congr 1; omega
      _ ≤ _ := Nat.pow_sub_le_descFactorial _ _
  have hm : (n + T) ^ (n - 1) ≤ 2 ^ (n - 1) * T ^ (n - 1) := by
    rw [← mul_pow]
    exact Nat.pow_le_pow_left (by omega) _
  have hTn : T ^ n = T * T ^ (n - 1) := by
    rw [← pow_succ']
    congr 1
    omega
  calc n.factorial * ((2 * M + 2) * (n ^ 2 * (n + T) ^ (n - 1)))
      ≤ n.factorial * ((2 * M + 2) * (n ^ 2 * (2 ^ (n - 1) * T ^ (n - 1)))) := by gcongr
    _ = D * T ^ (n - 1) := by rw [hD]; ring
    _ ≤ T * T ^ (n - 1) := Nat.mul_le_mul_right _ (by omega)
    _ = T ^ n := hTn.symm
    _ ≤ (T + 1) ^ n := Nat.pow_le_pow_left (by omega) _
    _ ≤ n.factorial * (n + T).choose n := hdesc

lemma card_linearExtensions_filter_le (Q : (α → α → Prop) → Prop) [DecidablePred fun σ :
    α ≃ Fin (Fintype.card α) ↦ Q (fun a b ↦ σ a < σ b)] :
    #{σ ∈ linearExtensions α | Q (fun a b ↦ σ a < σ b)} ≤
      Fintype.card α ^ Fintype.card α := by
  classical
  calc #{σ ∈ linearExtensions α | Q (fun a b ↦ σ a < σ b)}
      ≤ #(univ : Finset (α ≃ Fin (Fintype.card α))) := card_le_univ _
    _ ≤ #(univ : Finset (α → Fin (Fintype.card α))) := by
        rw [card_univ, card_univ]
        exact Fintype.card_le_of_injective _ DFunLike.coe_injective
    _ = _ := by simp

open scoped Classical in
/-- **The Fishburn–Shepp inequality** (Shepp's XYZ inequality), counting form: for any `x y z` in a finite poset,
`#{σ | x < y in σ} * #{σ | x < z in σ} ≤ #{σ} * #{σ | x < y and x < z in σ}` over linear extensions `σ`. -/
theorem fishburn_shepp (x y z : α) :
    #{σ ∈ linearExtensions α | σ x < σ y} * #{σ ∈ linearExtensions α | σ x < σ z} ≤
      #(linearExtensions α) * #{σ ∈ linearExtensions α | σ x < σ y ∧ σ x < σ z} := by
  set n := Fintype.card α with hn
  have hn1 : 1 ≤ n := Fintype.card_pos_iff.2 ⟨x⟩
  obtain ⟨m, hm, hC⟩ := exists_choose_large n (n ^ n) hn1
  have hK : 0 < n ^ 2 * m ^ (n - 1) := by positivity
  have bT := card_strictMaps_bounds (α := α) m (fun _ ↦ True)
  have bA := card_strictMaps_bounds (α := α) m (fun r ↦ r x y)
  have bB := card_strictMaps_bounds (α := α) m (fun r ↦ r x z)
  have bAB := card_strictMaps_bounds (α := α) m (fun r ↦ r x y ∧ r x z)
  have hcorr := card_mul_card_le_strictMaps (α := α) m x y z
  have eT := card_linearExtensions_filter (α := α) (fun _ ↦ True)
  have eA := card_linearExtensions_filter (α := α) (fun r ↦ r x y)
  have eB := card_linearExtensions_filter (α := α) (fun r ↦ r x z)
  have eAB := card_linearExtensions_filter (α := α) (fun r ↦ r x y ∧ r x z)
  simp only [filter_true, and_true] at bT eT
  have leT := card_linearExtensions_filter_le (α := α) (fun _ ↦ True)
  have leAB := card_linearExtensions_filter_le (α := α) (fun r ↦ r x y ∧ r x z)
  simp only [filter_true] at leT
  rw [← eT] at bT
  rw [← eA] at bA
  rw [← eB] at bB
  rw [← eAB] at bAB
  beta_reduce at bA bB bAB leAB
  refine limit_arith ?_ ?_ ?_ ?_ hcorr leT leAB hK hC
  · convert bT.2
  · convert bAB.2
  · convert bA.1
  · convert bB.1

end FishburnShepp
