import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Finset.Max

/-!
# Stable marriage

For finite sets `M` and `W` in which everyone ranks everyone on the other side strictly, there is
a stable matching (Gale and Shapley 1962): `GraphClassics.exists_stable_matching`. Rankings are
injective maps to `ℕ`, smaller meaning better. A matching pairs each person with at most one
partner; it is stable when no unmatched pair `m, w` would both rather have each other than their
partners (being unmatched counts as worse than any partner).

## Proof

Deferred acceptance, run on the set `R` of pairs `(m, w)` in which `w` has rejected `m`. Each `m`
proposes to his best `w` not yet rejecting him; one round adds a rejection whenever `w` has a
proposal she prefers. The rounds only add rejections, so after at most `|M| · |W|` rounds nothing
changes. Throughout, every rejection is backed: if `w` rejected `m`, then `w` holds a current
proposal she prefers to `m`, since her best proposer is never rejected and keeps proposing to her.
At the end each woman holds at most one proposal, the proposals form the matching, and a pair that
would rather have each other is impossible: `m` has already been rejected by `w`, so `w` holds a
better proposal.
-/

open Finset

namespace GraphClassics.StableMarriage

variable {M W : Type*} [Fintype M] [Fintype W] [DecidableEq M] [DecidableEq W]
  (pm : M → W → ℕ) (pw : W → M → ℕ)

/-- `m` proposes to `w`: the best woman who has not rejected him. -/
def P (R : Finset (M × W)) (m : M) (w : W) : Prop :=
  (m, w) ∉ R ∧ ∀ w', (m, w') ∉ R → pm m w ≤ pm m w'

open Classical in
/-- One round: every proposer who is not his woman's favourite proposer is rejected. -/
noncomputable def step (R : Finset (M × W)) : Finset (M × W) :=
  R ∪ univ.filter fun p => P pm R p.1 p.2 ∧ ∃ m', P pm R m' p.2 ∧ pw p.2 m' < pw p.2 p.1

/-- Every rejection is backed by a current proposal the woman prefers. -/
def Inv (R : Finset (M × W)) : Prop :=
  ∀ m w, (m, w) ∈ R → ∃ m', P pm R m' w ∧ pw w m' < pw w m

variable {pm pw}

omit [Fintype W] [DecidableEq M] [DecidableEq W] in
lemma exists_best (R : Finset (M × W)) (w : W) {m : M} (hm : P pm R m w) :
    ∃ b, P pm R b w ∧ ∀ m', P pm R m' w → pw w b ≤ pw w m' := by
  classical
  obtain ⟨b, hb, hmin⟩ := (univ.filter fun m' => P pm R m' w).exists_min_image (pw w)
    ⟨m, by simpa using hm⟩
  exact ⟨b, by simpa using hb, fun m' hm' => hmin m' (by simpa using hm')⟩

lemma keep (R : Finset (M × W)) {b : M} {w : W} (hb : P pm R b w)
    (hmin : ∀ m', P pm R m' w → pw w b ≤ pw w m') : P pm (step pm pw R) b w := by
  classical
  refine ⟨fun h => ?_, fun w' hw' => hb.2 w' fun h => hw' (mem_union_left _ h)⟩
  rcases mem_union.1 h with h | h
  · exact hb.1 h
  · obtain ⟨-, m', hm', hlt⟩ := (mem_filter.1 h).2
    exact absurd (hmin m' hm') (not_le.2 hlt)

lemma inv_step {R : Finset (M × W)} (hR : Inv pm pw R) : Inv pm pw (step pm pw R) := by
  classical
  intro m w h
  obtain ⟨m', hm', hlt⟩ : ∃ m', P pm R m' w ∧ pw w m' < pw w m := by
    rcases mem_union.1 h with h | h
    · exact hR m w h
    · exact (mem_filter.1 h).2.2
  obtain ⟨b, hb, hmin⟩ := exists_best R w hm'
  exact ⟨b, keep R hb hmin, (hmin m' hm').trans_lt hlt⟩

lemma subset_step (R : Finset (M × W)) : R ⊆ step pm pw R := subset_union_left

lemma exists_fixed : ∃ R : Finset (M × W), Inv pm pw R ∧ step pm pw R = R := by
  classical
  let Rk : ℕ → Finset (M × W) := fun k => (step pm pw)^[k] ∅
  have hinv : ∀ k, Inv pm pw (Rk k) := by
    intro k
    induction k with
    | zero => intro m w h; simp [Rk] at h
    | succ k ih =>
      show Inv pm pw ((step pm pw)^[k + 1] ∅)
      rw [Function.iterate_succ_apply']
      exact inv_step ih
  by_contra hno
  push Not at hno
  have hgrow : ∀ k, k ≤ #(Rk k) := by
    intro k
    induction k with
    | zero => exact Nat.zero_le _
    | succ k ih =>
      have hne := hno (Rk k) (hinv k)
      have hss : Rk k ⊂ Rk (k + 1) := by
        show Rk k ⊂ (step pm pw)^[k + 1] ∅
        rw [Function.iterate_succ_apply']
        exact (subset_step _).ssubset_of_ne (Ne.symm hne)
      have := card_lt_card hss
      omega
  have h1 := hgrow (Fintype.card (M × W) + 1)
  have h2 := card_le_univ (Rk (Fintype.card (M × W) + 1))
  omega

end GraphClassics.StableMarriage

open GraphClassics.StableMarriage in
/-- **Stable marriage** (Gale–Shapley 1962). If every `m : M` ranks the women by an injective
`pm m` and every `w : W` ranks the men by an injective `pw w` (smaller is better), there is a
matching `μ` (each person has at most one partner) with no blocking pair: no unmatched `m, w`
such that `m` is unmatched or prefers `w` to his partner, and `w` is unmatched or prefers `m` to
her partner. -/
theorem GraphClassics.exists_stable_matching {M W : Type*} [Fintype M] [Fintype W]
    [DecidableEq M] [DecidableEq W] (pm : M → W → ℕ) (pw : W → M → ℕ)
    (hpm : ∀ m, Function.Injective (pm m)) (hpw : ∀ w, Function.Injective (pw w)) :
    ∃ μ : M → W → Prop, (∀ m w w', μ m w → μ m w' → w = w') ∧
      (∀ m m' w, μ m w → μ m' w → m = m') ∧
      ∀ m w, ¬ μ m w → ¬ ((∀ w', μ m w' → pm m w < pm m w') ∧
        ∀ m', μ m' w → pw w m < pw w m') := by
  classical
  obtain ⟨R, hinv, hfix⟩ := exists_fixed (pm := pm) (pw := pw)
  -- at the fixed point no woman has two proposers
  have hnone : ∀ m m' w, P pm R m w → P pm R m' w → ¬ pw w m' < pw w m := by
    intro m m' w hm hm' hlt
    have : (m, w) ∈ step pm pw R := mem_union_right _ (mem_filter.2 ⟨mem_univ _, hm, m', hm', hlt⟩)
    rw [hfix] at this
    exact hm.1 this
  refine ⟨P pm R, fun m w w' h h' => hpm m (le_antisymm (h.2 w' h'.1) (h'.2 w h.1)),
    fun m m' w h h' => hpw w (le_antisymm (not_lt.1 (hnone m m' w h h'))
      (not_lt.1 (hnone m' m w h' h))), fun m w hmw ⟨h1, h2⟩ => ?_⟩
  have hR : (m, w) ∈ R := by
    by_contra hout
    obtain ⟨w₀, hw₀, hmin⟩ := (univ.filter fun w' => (m, w') ∉ R).exists_min_image (pm m)
      ⟨w, by simpa using hout⟩
    have hP : P pm R m w₀ := ⟨by simpa using hw₀, fun w' hw' => hmin w' (by simpa using hw')⟩
    exact absurd (hmin w (by simpa using hout)) (not_le.2 (h1 w₀ hP))
  obtain ⟨m', hm', hlt⟩ := hinv m w hR
  exact absurd (h2 m' hm') (lt_asymm hlt)

/-- **Stable marriage, equal sides.** When `|M| = |W|`, the stable matching of
`GraphClassics.exists_stable_matching` is perfect: everyone has a partner. -/
theorem GraphClassics.exists_stable_perfect_matching {M W : Type*} [Fintype M] [Fintype W]
    [DecidableEq M] [DecidableEq W] (pm : M → W → ℕ) (pw : W → M → ℕ)
    (hpm : ∀ m, Function.Injective (pm m)) (hpw : ∀ w, Function.Injective (pw w))
    (hcard : Fintype.card M = Fintype.card W) :
    ∃ μ : M → W → Prop, (∀ m w w', μ m w → μ m w' → w = w') ∧
      (∀ m m' w, μ m w → μ m' w → m = m') ∧
      (∀ m w, ¬ μ m w → ¬ ((∀ w', μ m w' → pm m w < pm m w') ∧
        ∀ m', μ m' w → pw w m < pw w m')) ∧
      (∀ m, ∃ w, μ m w) ∧ ∀ w, ∃ m, μ m w := by
  classical
  obtain ⟨μ, hfun, hinj, hstab⟩ := GraphClassics.exists_stable_matching pm pw hpm hpw
  -- an unmatched person on one side forces an unmatched person on the other
  have hm : (∀ m, ∃ w, μ m w) ∨ ∀ w, ∃ m, μ m w := by
    by_contra h
    push Not at h
    obtain ⟨⟨m, hm⟩, ⟨w, hw⟩⟩ := h
    exact hstab m w (hm w) ⟨fun w' h => absurd h (hm w'), fun m' h => absurd h (hw m')⟩
  have hall : (∀ m, ∃ w, μ m w) ∧ ∀ w, ∃ m, μ m w := by
    rcases hm with hm | hw
    · refine ⟨hm, ?_⟩
      choose f hf using hm
      have hfi : Function.Injective f := fun a b hab => hinj a b _ (hf a) (hab ▸ hf b)
      have hfs : Function.Surjective f :=
        (Fintype.bijective_iff_injective_and_card f).2 ⟨hfi, hcard⟩ |>.2
      intro w
      obtain ⟨m, rfl⟩ := hfs w
      exact ⟨m, hf m⟩
    · refine ⟨?_, hw⟩
      choose g hg using hw
      have hgi : Function.Injective g := fun a b hab => hfun _ a b (hg a) (hab ▸ hg b)
      have hgs : Function.Surjective g :=
        (Fintype.bijective_iff_injective_and_card g).2 ⟨hgi, hcard.symm⟩ |>.2
      intro m
      obtain ⟨w, rfl⟩ := hgs m
      exact ⟨w, hg w⟩
  exact ⟨μ, hfun, hinj, hstab, hall⟩
