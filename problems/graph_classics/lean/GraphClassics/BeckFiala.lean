import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Pi
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Data.Fin.VecNotation

/-!
# The Beck–Fiala theorem

**Beck–Fiala (1981)**: if every point of a finite set system lies in at most `t ≥ 1` of the sets,
then the points can be coloured `±1` so that every set has discrepancy `|∑_{v ∈ E} χ(v)| ≤ 2t − 1`.

* `GraphClassics.BeckFiala.disc_le`: the theorem, for a family `E : ι → Finset V` of finite sets
  over a finite ground set `V`.
* `GraphClassics.BeckFiala.exists_rounding`: the rounding lemma behind it: every `x ∈ [−1, 1]^V`
  rounds to a `±1` vector `χ` that agrees with `x` where `|x| = 1` and changes the sum over every
  set by less than `2t`.

## Proof (floating variables)

Call `v` floating if `|x_v| < 1`, and a set active if it has more than `t` floating points. Counting
incidences, `(t + 1) · #active ≤ t · #floating`, so there are fewer active sets than floating
points and some nonzero `w`, supported on the floating points, has `∑_{v ∈ E} w_v = 0` for every
active `E`. Move from `x` along `w` until a floating coordinate reaches `±1`: the active sums are
unchanged and the number of floating points drops. By induction the final `χ` keeps every sum that
was active at `x`; a set inactive at `x` has at most `t` floating points, each moved by less than
`2`. Starting from `x = 0`, the sums of `χ` are integers of absolute value `< 2t`.
-/

open Finset

namespace GraphClassics.BeckFiala

set_option linter.unusedSectionVars false

variable {V ι : Type*} [Fintype V] [DecidableEq V] [Fintype ι] [DecidableEq ι]

/-- The floating points of `x`. -/
def fl (x : V → ℚ) : Finset V := univ.filter fun v => |x v| < 1

/-- The sets with more than `t` floating points. -/
def active (E : ι → Finset V) (t : ℕ) (x : V → ℚ) : Finset ι :=
  univ.filter fun i => t < #(E i ∩ fl x)

/-- **The counting step**: with maximum degree `t`, there are fewer active sets than floating
points (when some point floats). -/
lemma card_active_lt (E : ι → Finset V) (t : ℕ)
    (hdeg : ∀ v, #(univ.filter fun i => v ∈ E i) ≤ t) (x : V → ℚ) (hF : (fl x).Nonempty) :
    #(active E t x) < #(fl x) := by
  set F := fl x
  set A := active E t x
  have hcount : ∑ i ∈ A, #(E i ∩ F) ≤ t * #F := by
    have h1 : ∀ i, #(E i ∩ F) = ∑ v ∈ F, if v ∈ E i then 1 else 0 := by
      intro i
      rw [inter_comm, ← filter_mem_eq_inter, card_filter]
    simp_rw [h1]
    rw [sum_comm]
    calc ∑ v ∈ F, ∑ i ∈ A, (if v ∈ E i then 1 else 0)
        ≤ ∑ _v ∈ F, t := sum_le_sum fun v _ => by
          rw [← card_filter]
          exact (card_le_card (filter_subset_filter _ (subset_univ A))).trans (hdeg v)
      _ = t * #F := by rw [sum_const, smul_eq_mul, mul_comm]
  have hlow : (t + 1) * #A ≤ ∑ i ∈ A, #(E i ∩ F) := by
    rw [mul_comm, ← smul_eq_mul, ← sum_const]
    exact sum_le_sum fun i hi => (mem_filter.1 hi).2
  have hpos := hF.card_pos
  by_contra h
  push Not at h
  have : (t + 1) * #F ≤ t * #F := (Nat.mul_le_mul_left _ h).trans (hlow.trans hcount)
  nlinarith

/-- Extension by zero from the floating points. -/
def ext (F : Finset V) : (F → ℚ) →ₗ[ℚ] (V → ℚ) :=
  LinearMap.pi fun u => if h : u ∈ F then LinearMap.proj (⟨u, h⟩ : F) else 0

lemma ext_apply_mem {F : Finset V} (z : F → ℚ) {u : V} (h : u ∈ F) : ext F z u = z ⟨u, h⟩ := by
  simp [ext, h]

lemma ext_apply_not_mem {F : Finset V} (z : F → ℚ) {u : V} (h : u ∉ F) : ext F z u = 0 := by
  simp [ext, h]

/-- **The kernel step**: a nonzero direction supported on the floating points that keeps every
active sum. -/
lemma exists_direction (E : ι → Finset V) (t : ℕ)
    (hdeg : ∀ v, #(univ.filter fun i => v ∈ E i) ≤ t) (x : V → ℚ) (hF : (fl x).Nonempty) :
    ∃ w : V → ℚ, w ≠ 0 ∧ (∀ v ∉ fl x, w v = 0) ∧ ∀ i ∈ active E t x, ∑ v ∈ E i, w v = 0 := by
  set F := fl x
  set A := active E t x
  let L : (F → ℚ) →ₗ[ℚ] (A → ℚ) :=
    (LinearMap.pi fun i : A => ∑ u ∈ E i.1, (LinearMap.proj u : (V → ℚ) →ₗ[ℚ] ℚ)) ∘ₗ ext F
  have hker := LinearMap.ker_ne_bot_of_finrank_lt (f := L) (by
    rw [Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card, Fintype.card_coe,
      Fintype.card_coe]
    exact card_active_lt E t hdeg x hF)
  obtain ⟨z, hz, hz0⟩ := (Submodule.ne_bot_iff _).1 hker
  refine ⟨ext F z, fun h => hz0 ?_, fun v hv => ext_apply_not_mem z hv, fun i hi => ?_⟩
  · ext ⟨u, hu⟩
    have := congrFun h u
    rwa [ext_apply_mem z hu] at this
  · have := congrFun (LinearMap.mem_ker.1 hz) ⟨i, hi⟩
    simpa [L] using this

/-- **The moving step**: from `x ∈ [−1, 1]^V` with a floating point, reach `y ∈ [−1, 1]^V` with
fewer floating points, equal to `x` off `fl x`, with the same sum over every active set. -/
lemma exists_move (E : ι → Finset V) (t : ℕ)
    (hdeg : ∀ v, #(univ.filter fun i => v ∈ E i) ≤ t) (x : V → ℚ) (hx : ∀ v, |x v| ≤ 1)
    (hF : (fl x).Nonempty) :
    ∃ y : V → ℚ, (∀ v, |y v| ≤ 1) ∧ (∀ v ∉ fl x, y v = x v) ∧
      (∀ i ∈ active E t x, ∑ v ∈ E i, y v = ∑ v ∈ E i, x v) ∧ #(fl y) < #(fl x) := by
  obtain ⟨w, hw0, hwF, hwA⟩ := exists_direction E t hdeg x hF
  set S := univ.filter fun v => w v ≠ 0
  have hS : S.Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty, filter_eq_empty_iff] at h
    exact hw0 (funext fun v => by simpa using h (mem_univ v))
  -- the step length allowed by each coordinate
  let lam : V → ℚ := fun v => if 0 < w v then (1 - x v) / w v else (-1 - x v) / w v
  have hfl : ∀ v ∈ S, |x v| < 1 := by
    intro v hv
    by_contra h
    exact (mem_filter.1 hv).2 (hwF v (by simpa [fl] using h))
  have hlam_pos : ∀ v ∈ S, 0 < lam v := by
    intro v hv
    have h1 := abs_lt.1 (hfl v hv)
    simp only [lam]
    split_ifs with hw
    · exact div_pos (by linarith) hw
    · have hw' : w v < 0 := lt_of_le_of_ne (not_lt.1 hw) (mem_filter.1 hv).2
      rw [← neg_div_neg_eq]; exact div_pos (by linarith) (by linarith)
  have hlam_mul : ∀ v ∈ S, lam v * w v = if 0 < w v then 1 - x v else -1 - x v := by
    intro v hv
    have hw := (mem_filter.1 hv).2
    simp only [lam]
    split_ifs <;> field_simp
  obtain ⟨v0, hv0, hmin⟩ := exists_min_image S lam hS
  set c := lam v0
  have hc := hlam_pos v0 hv0
  refine ⟨x + c • w, fun v => ?_, fun v hv => ?_, fun i hi => ?_, ?_⟩
  · -- the box is kept
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    by_cases hv : v ∈ S
    · have hle := hmin v hv
      have hm := hlam_mul v hv
      have hxv := abs_le.1 (hx v)
      rw [abs_le]
      split_ifs at hm with hw
      · have : c * w v ≤ lam v * w v := mul_le_mul_of_nonneg_right hle hw.le
        constructor <;> nlinarith
      · have hw' : w v < 0 := lt_of_le_of_ne (not_lt.1 hw) (mem_filter.1 hv).2
        have : lam v * w v ≤ c * w v := mul_le_mul_of_nonpos_right hle hw'.le
        constructor <;> nlinarith
    · have : w v = 0 := by simpa [S] using hv
      rw [this, mul_zero, add_zero]
      exact hx v
  · simp [hwF v hv]
  · simp [sum_add_distrib, ← mul_sum, hwA i hi]
  · -- `v0` stops floating, and nothing starts
    have hsub : fl (x + c • w) ⊆ (fl x).erase v0 := by
      intro v hv
      rw [mem_erase]
      have hvy : |x v + c * w v| < 1 := by simpa [fl] using hv
      refine ⟨fun h => ?_, ?_⟩
      · subst h
        have hm := hlam_mul v hv0
        split_ifs at hm
        · rw [hm] at hvy; simp at hvy
        · rw [hm] at hvy; simp at hvy
      · by_contra hvF
        rw [hwF v hvF, mul_zero, add_zero] at hvy
        exact hvF (by simpa [fl] using hvy)
    have hv0F : v0 ∈ fl x := by simpa [fl] using hfl v0 hv0
    exact lt_of_le_of_lt (card_le_card hsub) (card_erase_lt_of_mem hv0F)

/-- **The rounding lemma**: every `x ∈ [−1, 1]^V` rounds to `χ ∈ {±1}^V`, equal to `x` off the
floating points, with `|∑_{v ∈ E i} (χ_v − x_v)| < 2t` for every set. -/
theorem exists_rounding (E : ι → Finset V) (t : ℕ) (ht : 1 ≤ t)
    (hdeg : ∀ v, #(univ.filter fun i => v ∈ E i) ≤ t) :
    ∀ x : V → ℚ, (∀ v, |x v| ≤ 1) → ∃ χ : V → ℚ, (∀ v, |χ v| = 1) ∧ (∀ v ∉ fl x, χ v = x v) ∧
      ∀ i, |∑ v ∈ E i, χ v - ∑ v ∈ E i, x v| < 2 * t := by
  intro x
  induction hm : #(fl x) using Nat.strong_induction_on generalizing x with
  | _ m ih =>
  intro hx
  have htq : (0 : ℚ) < 2 * t := by positivity
  rcases (fl x).eq_empty_or_nonempty with hF | hF
  · refine ⟨x, fun v => ?_, fun _ _ => rfl, fun i => by simpa using htq⟩
    have : v ∉ fl x := by rw [hF]; exact notMem_empty v
    have h1 : ¬ |x v| < 1 := by simpa [fl] using this
    exact le_antisymm (hx v) (not_lt.1 h1)
  obtain ⟨y, hy, hyx, hyA, hlt⟩ := exists_move E t hdeg x hx hF
  obtain ⟨χ, hχ, hχy, hχs⟩ := ih _ (hm ▸ hlt) y rfl hy
  have hχx : ∀ v ∉ fl x, χ v = x v := by
    intro v hv
    have hyv : y v = x v := hyx v hv
    have hvy : v ∉ fl y := by
      have : ¬ |x v| < 1 := by simpa [fl] using hv
      simpa [fl, hyv] using this
    rw [hχy v hvy, hyv]
  refine ⟨χ, hχ, hχx, fun i => ?_⟩
  by_cases hi : i ∈ active E t x
  · rw [← hyA i hi]; exact hχs i
  · -- an inactive set: at most `t` floating points, each moved by less than 2
    have hcard : #(E i ∩ fl x) ≤ t := by simpa [active] using hi
    rw [← sum_sub_distrib]
    have hsplit : ∑ v ∈ E i, (χ v - x v) = ∑ v ∈ E i ∩ fl x, (χ v - x v) := by
      rw [← sum_filter_add_sum_filter_not (E i) (fun v => v ∈ fl x), filter_mem_eq_inter]
      rw [sum_eq_zero (s := (E i).filter fun v => v ∉ fl x) fun v hv => by
        rw [hχx v (mem_filter.1 hv).2, sub_self], add_zero]
    rw [hsplit]
    rcases (E i ∩ fl x).eq_empty_or_nonempty with he | he
    · rw [he, sum_empty, abs_zero]; exact htq
    · refine lt_of_le_of_lt (abs_sum_le_sum_abs _ _) (lt_of_lt_of_le
        (sum_lt_sum_of_nonempty (g := fun _ => (2 : ℚ)) he fun v hv => ?_) ?_)
      · show |χ v - x v| < 2
        have h1 : |x v| < 1 := by simpa [fl] using (mem_inter.1 hv).2
        calc |χ v - x v| ≤ |χ v| + |x v| := abs_sub _ _
          _ < 2 := by rw [hχ v]; linarith
      · rw [sum_const, nsmul_eq_mul]
        have : ((#(E i ∩ fl x) : ℕ) : ℚ) ≤ t := by exact_mod_cast hcard
        linarith

/-- **The Beck–Fiala theorem** (1981): if every point lies in at most `t ≥ 1` sets, some `±1`
colouring has discrepancy at most `2t − 1` on every set. -/
theorem disc_le (E : ι → Finset V) (t : ℕ) (ht : 1 ≤ t)
    (hdeg : ∀ v, #(univ.filter fun i => v ∈ E i) ≤ t) :
    ∃ c : V → ℤ, (∀ v, c v = 1 ∨ c v = -1) ∧ ∀ i, |∑ v ∈ E i, c v| ≤ 2 * t - 1 := by
  obtain ⟨χ, hχ, -, hs⟩ := exists_rounding E t ht hdeg 0 (fun v => by simp)
  have hχ' : ∀ v, χ v = 1 ∨ χ v = -1 := fun v => by
    rcases abs_eq (zero_le_one' ℚ) |>.1 (hχ v) with h | h <;> simp [h]
  let c : V → ℤ := fun v => if χ v = 1 then 1 else -1
  have hc : ∀ v, (c v : ℚ) = χ v := by
    intro v; rcases hχ' v with h | h <;> norm_num [c, h]
  refine ⟨c, fun v => by simp only [c]; split_ifs <;> simp, fun i => ?_⟩
  have h := hs i
  simp only [Pi.zero_apply, sum_const_zero, sub_zero] at h
  have hcast : ((∑ v ∈ E i, c v : ℤ) : ℚ) = ∑ v ∈ E i, χ v := by
    push_cast; exact sum_congr rfl fun v _ => hc v
  rw [← hcast] at h
  have h' : |∑ v ∈ E i, c v| < 2 * (t : ℤ) := by exact_mod_cast h
  omega

/-- Non-vacuity: the three 2-subsets of `{0, 1, 2}` (each point in `t = 2` sets) get discrepancy at
most `3`; the colouring `(1, 1, −1)` gives `2, 0, 0`. -/
theorem triangle_example :
    (∀ v : Fin 3, #(univ.filter fun i : Fin 3 =>
      v ∈ (![{0, 1}, {1, 2}, {0, 2}] : Fin 3 → Finset (Fin 3)) i) ≤ 2) ∧
    ∃ c : Fin 3 → ℤ, (∀ v, c v = 1 ∨ c v = -1) ∧
      ∀ i, |∑ v ∈ (![{0, 1}, {1, 2}, {0, 2}] : Fin 3 → Finset (Fin 3)) i, c v| ≤ 2 * 2 - 1 := by
  have h : ∀ v : Fin 3, #(univ.filter fun i : Fin 3 =>
      v ∈ (![{0, 1}, {1, 2}, {0, 2}] : Fin 3 → Finset (Fin 3)) i) ≤ 2 := by decide
  exact ⟨h, by exact_mod_cast disc_le _ 2 (by norm_num) h⟩

/-- Control: the degree bound matters. For the nonempty subsets of a 3-set (each point in 4 of
them, not 1), every colouring has a set of discrepancy at least `2 > 2 · 1 − 1` (a monochromatic
pair). -/
theorem degree_control :
    ∀ c : Fin 3 → ℤ, (∀ v, c v = 1 ∨ c v = -1) →
      ∃ s : Finset (Fin 3), s.Nonempty ∧ 2 ≤ |∑ v ∈ s, c v| := by
  intro c hc
  rcases hc 0 with h0 | h0 <;> rcases hc 1 with h1 | h1
  · exact ⟨{0, 1}, by simp, by simp [h0, h1]⟩
  · rcases hc 2 with h2 | h2
    · exact ⟨{0, 2}, by simp, by simp [h0, h2]⟩
    · exact ⟨{1, 2}, by simp, by simp [h1, h2]⟩
  · rcases hc 2 with h2 | h2
    · exact ⟨{1, 2}, by simp, by simp [h1, h2]⟩
    · exact ⟨{0, 2}, by simp, by simp [h0, h2]⟩
  · exact ⟨{0, 1}, by simp, by simp [h0, h1]⟩

end GraphClassics.BeckFiala
