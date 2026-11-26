import GraphClassics.FranklWilson

/-!
# The Ray-Chaudhuri–Wilson theorem

If `F` is a family of `k`-subsets of an `n`-set and any two distinct members meet in a number of
points lying in a set `L` of `s` integers, all below `k`, then `|F| ≤ C(n, s)` (Ray-Chaudhuri and
Wilson 1975): `card_le_choose_of_uniform_card_inter_mem`.

## Proof

The polynomial method of `GraphClassics.FranklWilson`, with the functions restricted to the
`k`-subsets `X` (Alon–Babai–Suzuki). Let `f_A(X) = ∏_{l ∈ L} (|A ∩ X| - l)`. Then `f_A(A) ≠ 0` and
`f_A(B) = 0` for `B ≠ A` in `F`, so the restrictions are linearly independent. Each `f_A` is a
combination of `X ↦ [S ⊆ X]` with `|S| ≤ s`, and on `k`-sets
`[S ⊆ X] = (k - |S|)⁻¹ ∑_{i ∉ S} [S ∪ {i} ⊆ X]` for `|S| < k`, so the restrictions lie in the span
of the `C(n, s)` functions with `|S| = s`.
-/

open Finset

open GraphClassics.FranklWilson in
/-- **The Ray-Chaudhuri–Wilson theorem**: a `k`-uniform family on an `n`-set whose distinct members
meet in a number of points from `L`, with every element of `L` below `k`, has at most `C(n, |L|)`
members. -/
theorem card_le_choose_of_uniform_card_inter_mem {α : Type*} [Fintype α] [DecidableEq α]
    (F : Finset (Finset α)) (k : ℕ) (L : Finset ℕ) (hk : ∀ A ∈ F, #A = k)
    (hL : ∀ l ∈ L, l < k) (hF : ∀ A ∈ F, ∀ B ∈ F, A ≠ B → #(A ∩ B) ∈ L) :
    #F ≤ (Fintype.card α).choose #L := by
  classical
  have hLk : #L ≤ k := by
    have : L ⊆ range k := fun l hl => mem_range.2 (hL l hl)
    simpa using card_le_card this
  let K := {X : Finset α // #X = k}
  let r : (Finset α → ℚ) →ₗ[ℚ] (K → ℚ) := LinearMap.funLeft ℚ ℚ (Subtype.val : K → Finset α)
  let U : Submodule ℚ (K → ℚ) := Submodule.span ℚ ((fun T => r (χ T)) '' {T | #T = #L})
  -- every `χ S` with `|S| ≤ |L|` restricts into `U`
  have hχ : ∀ m, ∀ S : Finset α, #S ≤ #L → #L - #S = m → r (χ S) ∈ U := by
    intro m
    induction m with
    | zero =>
      intro S hS hm
      exact Submodule.subset_span ⟨S, by show #S = #L; omega, rfl⟩
    | succ m ih =>
      intro S hS hm
      have hSk : #S < k := by omega
      have hid : r (χ S) = ((k : ℚ) - #S)⁻¹ • ∑ i ∈ univ \ S, r (χ (insert i S)) := by
        funext X
        obtain ⟨X, hX⟩ := X
        simp only [r, LinearMap.funLeft_apply, Pi.smul_apply,
          Finset.sum_apply, smul_eq_mul, χ]
        by_cases hSX : S ⊆ X
        · have hsum : ∑ i ∈ univ \ S, (if insert i S ⊆ X then (1 : ℚ) else 0) = #(X \ S) := by
            rw [sum_boole]
            congr 2
            ext i
            simp [insert_subset_iff, hSX, and_comm]
          rw [ite_eq_left hSX, hsum, card_sdiff_of_subset hSX, hX, Nat.cast_sub hSk.le]
          have : (k : ℚ) - #S ≠ 0 := sub_ne_zero.2 (by exact_mod_cast hSk.ne')
          rw [inv_mul_cancel₀ this]
        · rw [ite_eq_right hSX, sum_eq_zero fun i _ => ite_eq_right fun h => hSX ((subset_insert i S).trans h),
            mul_zero]
      rw [hid]
      refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun i hi => ?_)
      have hiS : i ∉ S := (mem_sdiff.1 hi).2
      refine ih (insert i S) ?_ ?_ <;> rw [card_insert_of_notMem hiS] <;> omega
  have hW : (W #L : Submodule ℚ (Finset α → ℚ)).map r ≤ U := by
    rw [W, Submodule.map_span, Submodule.span_le]
    rintro _ ⟨_, ⟨S, hS, rfl⟩, rfl⟩
    exact hχ _ S hS rfl
  let f : Finset α → Finset α → ℚ := fun A X => ∏ l ∈ L, ((#(A ∩ X) : ℚ) - l)
  have hfU : ∀ A, r (f A) ∈ U := fun A =>
    hW (Submodule.mem_map_of_mem (prod_mem_W A L))
  -- linear independence
  have hli : LinearIndependent ℚ (fun A : F => r (f A.1)) := by
    rw [linearIndependent_iff']
    intro s g hg A hAs
    have hev := congrFun hg ⟨A.1, hk A.1 A.2⟩
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, r,
      LinearMap.funLeft_apply] at hev
    rw [← add_sum_erase s _ hAs, sum_eq_zero fun B hB => ?_, add_zero] at hev
    · have hdiag : f A.1 A.1 ≠ 0 := by
        refine prod_ne_zero_iff.2 fun l hl => ?_
        rw [inter_self, hk A.1 A.2]
        exact sub_ne_zero.2 fun h => by
          have : k = l := by exact_mod_cast h
          have := hL l hl; omega
      exact (mul_eq_zero.1 hev).resolve_right hdiag
    · have hBA : B.1 ≠ A.1 := fun h => (ne_of_mem_erase hB) (Subtype.ext h)
      have hm := hF B.1 B.2 A.1 A.2 hBA
      rw [show f B.1 A.1 = 0 from prod_eq_zero hm (sub_self _), mul_zero]
  -- the span
  let w : Finset (K → ℚ) := (powersetCard #L (univ : Finset α)).image fun T => r (χ T)
  have hspan : Set.range (fun A : F => r (f A.1)) ≤ Submodule.span ℚ (w : Set (K → ℚ)) := by
    rintro _ ⟨A, rfl⟩
    refine Submodule.span_mono ?_ (hfU A.1)
    rintro _ ⟨T, hT, rfl⟩
    exact mem_coe.2 (mem_image_of_mem _ (mem_powersetCard.2 ⟨subset_univ _, hT⟩))
  have hle := linearIndependent_le_span_aux' _ hli (w : Set (K → ℚ)) hspan
  simp only [Finset.coe_sort_coe, Fintype.card_coe] at hle
  refine hle.trans (card_image_le.trans ?_)
  rw [card_powersetCard, card_univ]
