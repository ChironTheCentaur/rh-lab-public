import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FinCases

/-!
# The Griesmer bound

A linear code of dimension `k` over a field with `q` elements, of length `n` and minimum
weight at least `d`, satisfies `n ≥ ∑_{i < k} ⌈d / q^i⌉` (Griesmer 1960; the `q`-ary form is due
to Solomon and Stiffler).

* `GraphClassics.Griesmer.griesmer`: the bound, for any submodule `C` of `ι → F` with `ι` and
  `F` finite and every nonzero codeword of weight at least `d`.
* `GraphClassics.Griesmer.cdiv_cdiv`: `⌈⌈a / b⌉ / c⌉ = ⌈a / (b c)⌉`.
* `GraphClassics.Griesmer.full_space`: the whole space (`k = n`, `d = 1`) attains the bound.
* `GraphClassics.Griesmer.repetition`: the binary repetition code of length 3 attains it.
* `GraphClassics.Griesmer.distance_control`: with `d = 2` the bound fails for the whole of
  `(ℤ/2)²`, whose words `(1, 0)` have weight 1.

## Proof

Induction on `k`. Take a nonzero codeword `c` of least weight `d₀ ≥ d` with support `S`, and
restrict `C` to the coordinates outside `S` (the residual code). Its kernel is spanned by `c`:
a codeword vanishing outside `S` minus a multiple of `c` that kills one coordinate of `S` has
weight below `d₀`, so it is `0`. Hence the residual code has dimension `k - 1`. Its nonzero words
`z` (restrictions of `y ∈ C`) have weight at least `⌈d₀ / q⌉`: each `y - μ c` is a nonzero
codeword, so `d₀ ≤ wt z + #{i ∈ S : y_i ≠ μ c_i}`, and summing over the `q` values of `μ`
gives `q d₀ ≤ q wt z + (q - 1) d₀`.
-/

open Finset Module

namespace GraphClassics.Griesmer

/-- Ceiling division `⌈a / b⌉`. -/
def cdiv (a b : ℕ) : ℕ := (a + b - 1) / b

/-- `⌈⌈a / b⌉ / c⌉ = ⌈a / (b c)⌉` for `b, c ≥ 1`. -/
theorem cdiv_cdiv (a : ℕ) {b c : ℕ} (hb : 1 ≤ b) (hc : 1 ≤ c) :
    cdiv (cdiv a b) c = cdiv a (b * c) := by
  unfold cdiv
  obtain ⟨s, rfl⟩ : ∃ s, b = s + 1 := ⟨b - 1, by omega⟩
  obtain ⟨t, rfl⟩ : ∃ t, c = t + 1 := ⟨c - 1, by omega⟩
  have h1 : a + (s + 1) - 1 = a + s := by omega
  have h2 : (a + s + (s + 1) * t) / (s + 1) = (a + s) / (s + 1) + t :=
    Nat.add_mul_div_left _ _ (by omega)
  have h3 : (s + 1) * (t + 1) = (s + 1) * t + s + 1 := by ring
  have h4 : a + (s + 1) * (t + 1) - 1 = a + s + (s + 1) * t := by rw [h3]; omega
  calc ((a + (s + 1) - 1) / (s + 1) + (t + 1) - 1) / (t + 1)
      = ((a + s) / (s + 1) + t) / (t + 1) := by rw [h1]; congr 1
    _ = ((a + s + (s + 1) * t) / (s + 1)) / (t + 1) := by rw [h2]
    _ = (a + s + (s + 1) * t) / ((s + 1) * (t + 1)) := Nat.div_div_eq_div_mul _ _ _
    _ = (a + (s + 1) * (t + 1) - 1) / ((s + 1) * (t + 1)) := by rw [h4]

theorem cdiv_mono {a a' : ℕ} (b : ℕ) (h : a ≤ a') : cdiv a b ≤ cdiv a' b :=
  Nat.div_le_div_right (by omega)

theorem cdiv_one (a : ℕ) : cdiv a 1 = a := by simp [cdiv]

set_option linter.unusedSectionVars false

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- Hamming weight. -/
def wt {ι : Type*} [Fintype ι] (x : ι → F) : ℕ := #(univ.filter fun i => x i ≠ 0)

theorem wt_eq_sum {ι : Type*} [Fintype ι] (x : ι → F) :
    wt x = ∑ i, if x i ≠ 0 then 1 else 0 := by
  rw [wt, card_filter]

theorem wt_pos {ι : Type*} [Fintype ι] {x : ι → F} (hx : x ≠ 0) : 0 < wt x := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
  exact card_pos.mpr ⟨i, mem_filter.mpr ⟨mem_univ _, hi⟩⟩

/-- **The Griesmer bound.** -/
theorem griesmer : ∀ (k : ℕ) (ι : Type*) [Fintype ι] [DecidableEq ι]
    (C : Submodule F (ι → F)) (d : ℕ), finrank F C = k →
    (∀ x ∈ C, x ≠ 0 → d ≤ wt x) →
    ∑ i ∈ range k, cdiv d (Fintype.card F ^ i) ≤ Fintype.card ι := by
  intro k
  induction k with
  | zero => intros; simp
  | succ k ih =>
  intro ι _ _ C d hk hd
  set q := Fintype.card F
  have hq : 1 ≤ q := Fintype.card_pos
  -- a nonzero codeword of least weight
  have hne : C ≠ ⊥ := fun h => by rw [h, finrank_bot] at hk; omega
  have hex : ∃ m, ∃ x ∈ C, x ≠ 0 ∧ wt x = m := by
    obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    exact ⟨_, x, hx, hx0, rfl⟩
  classical
  set d₀ := Nat.find hex
  obtain ⟨c, hc, hc0, hcw⟩ := Nat.find_spec hex
  have hmin : ∀ x ∈ C, x ≠ 0 → d₀ ≤ wt x := fun x hx hx0 => Nat.find_min' hex ⟨x, hx, hx0, rfl⟩
  have hdd₀ : d ≤ d₀ := (hd c hc hc0).trans (le_of_eq hcw)
  set S := univ.filter fun i => c i ≠ 0
  have hS : #S = d₀ := hcw
  have hSc : ∀ i, i ∉ S ↔ c i = 0 := fun i => by simp [S]
  -- the residual code
  let π : (ι → F) →ₗ[F] ({i // i ∉ S} → F) := LinearMap.funLeft F F Subtype.val
  let f : C →ₗ[F] ({i // i ∉ S} → F) := π ∘ₗ C.subtype
  have hπ : ∀ (y : ι → F) (j : {i // i ∉ S}), π y j = y j.1 := fun _ _ => rfl
  -- kernel is spanned by `c`
  have hker : LinearMap.ker f = F ∙ (⟨c, hc⟩ : C) := by
    apply le_antisymm
    · intro x hx
      rw [LinearMap.mem_ker] at hx
      have hx' : ∀ i, i ∉ S → x.1 i = 0 := fun i hi => by
        have := congrFun hx ⟨i, hi⟩; simpa [f, hπ] using this
      obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hc0
      set μ := x.1 i₀ / c i₀
      have hy : x.1 - μ • c ∈ C := C.sub_mem x.2 (C.smul_mem μ hc)
      have hy0 : x.1 - μ • c = 0 := by
        by_contra hy0
        have h1 := hmin _ hy hy0
        have h2 : wt (x.1 - μ • c) ≤ #(S.erase i₀) := by
          rw [wt]
          apply card_le_card
          intro i hi
          simp only [mem_filter, mem_univ, true_and, Pi.sub_apply, Pi.smul_apply,
            smul_eq_mul] at hi
          rw [mem_erase]
          refine ⟨fun h => ?_, ?_⟩
          · subst h; apply hi; simp only [μ, div_mul_cancel₀ _ hi₀, sub_self]
          · by_contra hiS
            rw [hSc] at hiS
            exact hi (by rw [hx' i (by rw [hSc]; exact hiS), hiS]; ring)
        rw [card_erase_of_mem (by simpa [S] using hi₀), hS] at h2
        have := wt_pos hc0
        omega
      rw [Submodule.mem_span_singleton]
      exact ⟨μ, Subtype.ext (by simp only [SetLike.val_smul]; exact (sub_eq_zero.mp hy0).symm)⟩
    · rw [Submodule.span_le, Set.singleton_subset_iff, SetLike.mem_coe, LinearMap.mem_ker]
      funext j
      simp only [f, LinearMap.comp_apply, Submodule.subtype_apply, hπ, Pi.zero_apply]
      exact (hSc j.1).mp j.2
  have hcC : (⟨c, hc⟩ : C) ≠ 0 := fun h => hc0 (congrArg Subtype.val h)
  have hrank : finrank F (LinearMap.range f) = k := by
    have h1 := LinearMap.finrank_range_add_finrank_ker f
    rw [hker, finrank_span_singleton hcC, hk] at h1
    omega
  -- distance of the residual code
  have hdist : ∀ z ∈ LinearMap.range f, z ≠ 0 → cdiv d₀ q ≤ wt z := by
    intro z hz hz0
    obtain ⟨⟨y, hy⟩, rfl⟩ := LinearMap.mem_range.mp hz
    have hsplit : ∀ μ : F, wt (y - μ • c) = wt (f ⟨y, hy⟩) +
        ∑ i ∈ S, if y i - μ * c i ≠ 0 then 1 else 0 := by
      intro μ
      rw [wt_eq_sum, wt_eq_sum, ← sum_add_sum_compl S, add_comm]
      congr 1
      · rw [sum_subtype (p := fun i => i ∉ S) _ (fun i => mem_compl)]
        refine sum_congr rfl fun j _ => ?_
        simp only [f, LinearMap.comp_apply, Submodule.subtype_apply, hπ, Pi.sub_apply,
          Pi.smul_apply, smul_eq_mul, (hSc j.1).mp j.2, mul_zero, sub_zero]
    have hge : ∀ μ : F, d₀ ≤ wt (f ⟨y, hy⟩) + ∑ i ∈ S, if y i - μ * c i ≠ 0 then 1 else 0 := by
      intro μ
      rw [← hsplit]
      refine hmin _ (C.sub_mem hy (C.smul_mem μ hc)) fun h => hz0 ?_
      rw [sub_eq_zero] at h
      funext j
      simp only [f, LinearMap.comp_apply, Submodule.subtype_apply, hπ, h, Pi.smul_apply,
        smul_eq_mul, (hSc j.1).mp j.2, mul_zero, Pi.zero_apply]
    have hcount : ∀ i ∈ S, ∑ μ : F, (if y i - μ * c i ≠ 0 then 1 else 0) = q - 1 := by
      intro i hi
      have hci : c i ≠ 0 := by simpa [S] using hi
      rw [← card_filter, show univ.filter (fun μ : F => y i - μ * c i ≠ 0) =
          univ.erase (y i / c i) by
        ext μ
        simp only [mem_filter, mem_univ, true_and, mem_erase, and_true, ne_eq, sub_eq_zero]
        rw [eq_div_iff hci, eq_comm]]
      rw [card_erase_of_mem (mem_univ _), card_univ]
    have htot : q * d₀ ≤ q * wt (f ⟨y, hy⟩) + d₀ * (q - 1) := by
      calc q * d₀ = ∑ _μ : F, d₀ := by rw [sum_const, card_univ, smul_eq_mul]
        _ ≤ ∑ μ : F, (wt (f ⟨y, hy⟩) + ∑ i ∈ S, if y i - μ * c i ≠ 0 then 1 else 0) :=
          sum_le_sum fun μ _ => hge μ
        _ = q * wt (f ⟨y, hy⟩) + d₀ * (q - 1) := by
          rw [sum_add_distrib, sum_const, card_univ, smul_eq_mul, sum_comm,
            sum_congr rfl hcount, sum_const, hS, smul_eq_mul]
    have hle : d₀ ≤ q * wt (f ⟨y, hy⟩) := by
      have : d₀ * (q - 1) + d₀ = q * d₀ := by
        rw [mul_comm q]; rw [Nat.mul_sub_one]; have : d₀ ≤ d₀ * q := Nat.le_mul_of_pos_right _ hq
        omega
      omega
    unfold cdiv
    rw [Nat.div_le_iff_le_mul_add_pred (by omega)]
    omega
  have hcard : Fintype.card {i // i ∉ S} = Fintype.card ι - d₀ := by
    rw [Fintype.card_subtype_compl, Fintype.card_coe, hS]
  have hIH := ih {i // i ∉ S} (LinearMap.range f) (cdiv d₀ q) hrank hdist
  rw [hcard] at hIH
  have hd₀n : d₀ ≤ Fintype.card ι := hS ▸ card_le_univ S
  rw [sum_range_succ', pow_zero, cdiv_one]
  have hterm : ∀ i ∈ range k, cdiv d (q ^ (i + 1)) ≤ cdiv (cdiv d₀ q) (q ^ i) := by
    intro i _
    rw [cdiv_cdiv _ hq (Nat.one_le_pow _ _ hq), ← pow_succ']
    exact cdiv_mono _ hdd₀
  have := sum_le_sum hterm
  omega

/-- Sharpness: the whole space `F^n` (`k = n`, `d = 1`) attains the bound. -/
theorem full_space (n : ℕ) :
    ∑ i ∈ range (finrank F (⊤ : Submodule F (Fin n → F))), cdiv 1 (Fintype.card F ^ i) = n := by
  rw [finrank_top, Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
  have : ∀ i ∈ range n, cdiv 1 (Fintype.card F ^ i) = 1 := fun i _ => by
    unfold cdiv
    rw [Nat.add_sub_cancel_left, Nat.div_self (pow_pos Fintype.card_pos _)]
  rw [sum_congr rfl this, sum_const, card_range, smul_eq_mul, mul_one]

/-- Sharpness: the binary repetition code `{000, 111}` (`k = 1`, `d = 3`, `n = 3`). -/
theorem repetition :
    let C := (ZMod 2) ∙ (fun _ : Fin 3 => (1 : ZMod 2))
    finrank (ZMod 2) C = 1 ∧ (∀ x ∈ C, x ≠ 0 → 3 ≤ wt x) ∧
    ∑ i ∈ range 1, cdiv 3 (Fintype.card (ZMod 2) ^ i) = 3 := by
  refine ⟨finrank_span_singleton (fun h => by simpa using congrFun h 0), ?_, by decide⟩
  intro x hx hx0
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hx
  fin_cases a
  · exact absurd (zero_smul _ _) hx0
  · decide

/-- Control: the distance hypothesis is needed. For the whole of `(ℤ/2)²` with `d = 2` the sum
is `2 + 1 = 3 > 2`, and `(1, 0)` is a nonzero word of weight `1 < 2`. -/
theorem distance_control :
    ¬ (∑ i ∈ range 2, cdiv 2 (Fintype.card (ZMod 2) ^ i) ≤ 2) ∧ wt (![1, 0] : Fin 2 → ZMod 2) = 1 := by
  decide

end GraphClassics.Griesmer
