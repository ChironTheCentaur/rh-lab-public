import PowerfulFC.ZetaPartial
import PowerfulFC.Main
import LeanClassics.SquarefreeCount

/-!
# Rung BG1: the hyperbola count of `a² b³ ≤ y`, and Möbius over sixth powers

`S N = #{(a, b) ≥ 1 : a² b³ ≤ N}` and `ψ t = {t} − 1/2`.

1. `S_hyperbola`: for real `z, w ≥ 1` with `y = z³ w²`,
   `S ⌊y⌋ = ∑_{b ≤ z} ⌊√(y/b³)⌋ + ∑_{a ≤ w} ⌊(y/a²)^{1/3}⌋ − ⌊z⌋⌊w⌋`.
2. `S_eq_main_sub_psi`: inserting `⌊t⌋ = t − 1/2 − ψ(t)` and BG0, the `zw`, `ψ(z) w`, `ψ(w) z`, `z/2`, `w/2` terms
   cancel exactly and
   `S ⌊y⌋ = ζ(3/2) √y + ζ(2/3) y^{1/3} − ∑_{b ≤ z} ψ(√(y/b³)) − ∑_{a ≤ w} ψ((y/a²)^{1/3}) + E`,
   `E = 1/4 − ψ(z) ψ(w) + √y R₁ + y^{1/3} R₂` (`R₁`, `R₂` the BG0 remainders), so
   `|E| ≤ 1/2 + w/z + (4/9) z/w`; at `z = w` (`y = z⁵`), `|E| ≤ 2` (`abs_S_sub_main_le_two`).
3. `Q_eq_sum_moebius_S`: `#{n ≤ N powerful} = ∑_{d ≥ 1} μ(d) S(N / d⁶)` (from `card_powerful_eq_sum` and
   `μ²(b) = ∑_{d² ∣ b} μ(d)`, then `b = d² c`).
-/

open Finset Real

noncomputable section

namespace PowerfulFC.BG1

/-- `S N = #{(a, b) : a, b ≥ 1, a² b³ ≤ N}`. -/
def S (N : ℕ) : ℕ := #{p ∈ Icc 1 N ×ˢ Icc 1 N | p.1 ^ 2 * p.2 ^ 3 ≤ N}

/-- The sawtooth `ψ(t) = {t} − 1/2`. -/
def ψ (t : ℝ) : ℝ := Int.fract t - 1 / 2

lemma floor_eq_sub_psi {t : ℝ} (ht : 0 ≤ t) : (⌊t⌋₊ : ℝ) = t - 1 / 2 - ψ t := by
  unfold ψ
  rw [natCast_floor_eq_intCast_floor ht, Int.fract]
  ring

lemma abs_psi_le (t : ℝ) : |ψ t| ≤ 1 / 2 := by
  unfold ψ
  rw [abs_le]
  constructor <;> linarith [Int.fract_nonneg t, Int.fract_lt_one t]

/-- A count `#{b ∈ [1, N] : P b}` is `⌊t⌋` when `P b ↔ b ≤ t` for `b ≥ 1` and `P b → b ≤ N`. -/
lemma card_filter_eq_floor {N : ℕ} {P : ℕ → Prop} [DecidablePred P] {t : ℝ} (ht : 0 ≤ t)
    (hP : ∀ b, 1 ≤ b → (P b ↔ (b : ℝ) ≤ t)) (hPN : ∀ b, 1 ≤ b → P b → b ≤ N) :
    #{b ∈ Icc 1 N | P b} = ⌊t⌋₊ := by
  have : ({b ∈ Icc 1 N | P b} : Finset ℕ) = Icc 1 ⌊t⌋₊ := by
    ext b
    simp only [mem_filter, mem_Icc]
    constructor
    · rintro ⟨⟨h1, _⟩, hb⟩
      exact ⟨h1, (Nat.le_floor_iff ht).2 ((hP b h1).1 hb)⟩
    · rintro ⟨h1, hb⟩
      have hb' : P b := (hP b h1).2 ((Nat.le_floor_iff ht).1 hb)
      exact ⟨⟨h1, hPN b h1 hb'⟩, hb'⟩
  rw [this, Nat.card_Icc]; omega

section hyperbola

variable {z w : ℝ}

/-- `#{a : a² b³ ≤ ⌊y⌋} = ⌊√(y/b³)⌋`. -/
lemma card_a {y : ℝ} (hy : 0 ≤ y) {b : ℕ} (hb : 1 ≤ b) :
    #{a ∈ Icc 1 ⌊y⌋₊ | a ^ 2 * b ^ 3 ≤ ⌊y⌋₊} = ⌊√(y / (b : ℝ) ^ 3)⌋₊ := by
  have hb3 : (0 : ℝ) < (b : ℝ) ^ 3 := by positivity
  refine card_filter_eq_floor (Real.sqrt_nonneg _) (fun a _ => ?_) (fun a ha h => ?_)
  · rw [Nat.le_floor_iff hy, Real.le_sqrt (Nat.cast_nonneg a) (div_nonneg hy hb3.le), le_div_iff₀ hb3]
    push_cast; rfl
  · calc a ≤ a ^ 2 := by nlinarith
      _ ≤ a ^ 2 * b ^ 3 := Nat.le_mul_of_pos_right _ (by positivity)
      _ ≤ _ := h

/-- `#{b : a² b³ ≤ ⌊y⌋} = ⌊(y/a²)^{1/3}⌋`. -/
lemma card_b {y : ℝ} (hy : 0 ≤ y) {a : ℕ} (ha : 1 ≤ a) :
    #{b ∈ Icc 1 ⌊y⌋₊ | a ^ 2 * b ^ 3 ≤ ⌊y⌋₊} = ⌊(y / (a : ℝ) ^ 2) ^ ((1 : ℝ) / 3)⌋₊ := by
  have ha2 : (0 : ℝ) < (a : ℝ) ^ 2 := by positivity
  have hq : 0 ≤ y / (a : ℝ) ^ 2 := div_nonneg hy ha2.le
  refine card_filter_eq_floor (by positivity) (fun b _ => ?_) (fun b hb h => ?_)
  · rw [Nat.le_floor_iff hy]
    have key : (b : ℝ) ≤ (y / (a : ℝ) ^ 2) ^ ((1 : ℝ) / 3) ↔ (b : ℝ) ^ 3 ≤ y / (a : ℝ) ^ 2 := by
      constructor
      · intro h
        calc (b : ℝ) ^ 3 ≤ ((y / (a : ℝ) ^ 2) ^ ((1 : ℝ) / 3)) ^ 3 := by gcongr
          _ = y / (a : ℝ) ^ 2 := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hq]; norm_num
      · intro h
        calc (b : ℝ) = ((b : ℝ) ^ 3) ^ ((1 : ℝ) / 3) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg b)]; norm_num
          _ ≤ _ := by gcongr
    rw [key, le_div_iff₀ ha2]
    push_cast; ring_nf
  · calc b ≤ b ^ 3 := Nat.le_self_pow (by norm_num) b
      _ ≤ a ^ 2 * b ^ 3 := Nat.le_mul_of_pos_left _ (by positivity)
      _ ≤ _ := h

lemma card_T1 {N Z : ℕ} (hZ : Z ≤ N) :
    #{p ∈ Icc 1 N ×ˢ Icc 1 N | p.1 ^ 2 * p.2 ^ 3 ≤ N ∧ p.2 ≤ Z}
      = ∑ b ∈ Icc 1 Z, #{a ∈ Icc 1 N | a ^ 2 * b ^ 3 ≤ N} := by
  rw [card_filter, sum_product_right,
    show Icc 1 Z = ({b ∈ Icc 1 N | b ≤ Z} : Finset ℕ) by ext; simp only [mem_Icc, mem_filter]; omega,
    sum_filter]
  refine sum_congr rfl fun b _ => ?_
  rw [card_filter]
  split_ifs with h <;> simp [h]

lemma card_T2 {N W : ℕ} (hW : W ≤ N) :
    #{p ∈ Icc 1 N ×ˢ Icc 1 N | p.1 ^ 2 * p.2 ^ 3 ≤ N ∧ p.1 ≤ W}
      = ∑ a ∈ Icc 1 W, #{b ∈ Icc 1 N | a ^ 2 * b ^ 3 ≤ N} := by
  rw [card_filter, sum_product,
    show Icc 1 W = ({a ∈ Icc 1 N | a ≤ W} : Finset ℕ) by ext; simp only [mem_Icc, mem_filter]; omega,
    sum_filter]
  refine sum_congr rfl fun a _ => ?_
  rw [card_filter]
  split_ifs with h <;> simp [h]

/-- **Hyperbola identity** (natural form): for real `z, w ≥ 1` and `y = z³ w²`,
`S ⌊y⌋ + ⌊z⌋⌊w⌋ = ∑_{b ≤ z} ⌊√(y/b³)⌋ + ∑_{a ≤ w} ⌊(y/a²)^{1/3}⌋`. -/
theorem S_hyperbola_nat {y z w : ℝ} (hz : 1 ≤ z) (hw : 1 ≤ w) (hy : y = z ^ 3 * w ^ 2) :
    S ⌊y⌋₊ + ⌊z⌋₊ * ⌊w⌋₊
      = ∑ b ∈ Icc 1 ⌊z⌋₊, ⌊√(y / (b : ℝ) ^ 3)⌋₊
        + ∑ a ∈ Icc 1 ⌊w⌋₊, ⌊(y / (a : ℝ) ^ 2) ^ ((1 : ℝ) / 3)⌋₊ := by
  set N := ⌊y⌋₊ with hN
  set Z := ⌊z⌋₊ with hZ
  set W := ⌊w⌋₊ with hW
  have hz0 : 0 ≤ z := by linarith
  have hw0 : 0 ≤ w := by linarith
  have hy0 : 0 ≤ y := by rw [hy]; positivity
  have hzy : z ≤ y := by
    rw [hy]
    have : (1 : ℝ) ≤ z ^ 2 * w ^ 2 := by nlinarith [one_le_pow₀ (n := 2) hz, one_le_pow₀ (n := 2) hw]
    nlinarith
  have hwy : w ≤ y := by
    rw [hy]
    have h1 : (1 : ℝ) ≤ z ^ 3 * w := by nlinarith [one_le_pow₀ (n := 3) hz]
    nlinarith
  have hZN : Z ≤ N := Nat.floor_le_floor hzy
  have hWN : W ≤ N := Nat.floor_le_floor hwy
  -- a pair with `a ≤ W` and `b ≤ Z` lies under the curve
  have hin : ∀ a b : ℕ, a ≤ W → b ≤ Z → a ^ 2 * b ^ 3 ≤ N := by
    intro a b ha hb
    rw [hN, Nat.le_floor_iff hy0, hy]
    have ha' : (a : ℝ) ≤ w := (Nat.le_floor_iff hw0).1 ha
    have hb' : (b : ℝ) ≤ z := (Nat.le_floor_iff hz0).1 hb
    push_cast
    calc (a : ℝ) ^ 2 * (b : ℝ) ^ 3 ≤ w ^ 2 * z ^ 3 := by gcongr
      _ = z ^ 3 * w ^ 2 := by ring
  -- a pair under the curve has `b ≤ Z` or `a ≤ W`
  have hout : ∀ a b : ℕ, a ^ 2 * b ^ 3 ≤ N → b ≤ Z ∨ a ≤ W := by
    intro a b h
    by_contra hc
    push Not at hc
    have hb' : z < (b : ℝ) := (Nat.floor_lt hz0).1 hc.1
    have ha' : w < (a : ℝ) := (Nat.floor_lt hw0).1 hc.2
    have h' : ((a ^ 2 * b ^ 3 : ℕ) : ℝ) ≤ y := (Nat.le_floor_iff hy0).1 h
    push_cast at h'
    have : w ^ 2 * z ^ 3 < (a : ℝ) ^ 2 * (b : ℝ) ^ 3 := by
      have h2 : w ^ 2 < (a : ℝ) ^ 2 := by gcongr
      have h3 : z ^ 3 < (b : ℝ) ^ 3 := by gcongr
      calc w ^ 2 * z ^ 3 < (a : ℝ) ^ 2 * z ^ 3 := by gcongr
        _ ≤ (a : ℝ) ^ 2 * (b : ℝ) ^ 3 := by gcongr
    nlinarith
  have hunion : ({p ∈ Icc 1 N ×ˢ Icc 1 N | p.1 ^ 2 * p.2 ^ 3 ≤ N ∧ p.2 ≤ Z} ∪
      {p ∈ Icc 1 N ×ˢ Icc 1 N | p.1 ^ 2 * p.2 ^ 3 ≤ N ∧ p.1 ≤ W} : Finset (ℕ × ℕ))
      = {p ∈ Icc 1 N ×ˢ Icc 1 N | p.1 ^ 2 * p.2 ^ 3 ≤ N} := by
    ext ⟨a, b⟩
    simp only [mem_union, mem_filter]
    constructor
    · rintro (⟨h1, h2, _⟩ | ⟨h1, h2, _⟩) <;> exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩
      rcases hout a b h2 with h | h
      · exact Or.inl ⟨h1, h2, h⟩
      · exact Or.inr ⟨h1, h2, h⟩
  have hinter : ({p ∈ Icc 1 N ×ˢ Icc 1 N | p.1 ^ 2 * p.2 ^ 3 ≤ N ∧ p.2 ≤ Z} ∩
      {p ∈ Icc 1 N ×ˢ Icc 1 N | p.1 ^ 2 * p.2 ^ 3 ≤ N ∧ p.1 ≤ W} : Finset (ℕ × ℕ))
      = Icc 1 W ×ˢ Icc 1 Z := by
    ext ⟨a, b⟩
    simp only [mem_inter, mem_filter, mem_product, mem_Icc]
    constructor
    · rintro ⟨⟨⟨⟨h1, _⟩, h2, _⟩, _, hb⟩, _, _, ha⟩
      exact ⟨⟨h1, ha⟩, h2, hb⟩
    · rintro ⟨⟨h1, ha⟩, h2, hb⟩
      have := hin a b ha hb
      exact ⟨⟨⟨⟨h1, by omega⟩, h2, by omega⟩, this, hb⟩, ⟨⟨h1, by omega⟩, h2, by omega⟩, this, ha⟩
  have key := card_union_add_card_inter
    ({p ∈ Icc 1 N ×ˢ Icc 1 N | p.1 ^ 2 * p.2 ^ 3 ≤ N ∧ p.2 ≤ Z} : Finset (ℕ × ℕ))
    {p ∈ Icc 1 N ×ˢ Icc 1 N | p.1 ^ 2 * p.2 ^ 3 ≤ N ∧ p.1 ≤ W}
  rw [hunion, hinter, card_product, Nat.card_Icc, Nat.card_Icc, card_T1 hZN, card_T2 hWN] at key
  unfold S
  rw [Nat.add_sub_cancel, Nat.add_sub_cancel] at key
  rw [mul_comm Z W, key]
  congr 1
  · exact sum_congr rfl fun b hb => card_a hy0 (mem_Icc.1 hb).1
  · exact sum_congr rfl fun a ha => card_b hy0 (mem_Icc.1 ha).1

end hyperbola

section cancel

open PowerfulFC.ZetaPartial

lemma sqrt_div_cube (y : ℝ) {b : ℝ} (hb : 0 < b) :
    √(y / b ^ 3) = √y * b ^ (-(3 / 2 : ℝ)) := by
  rw [Real.sqrt_div' _ (by positivity), Real.rpow_neg hb.le, div_eq_mul_inv]
  congr 2
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hb.le]; norm_num

lemma cbrt_div_sq {y : ℝ} (hy : 0 ≤ y) {a : ℝ} (ha : 0 < a) :
    (y / a ^ 2) ^ ((1 : ℝ) / 3) = y ^ ((1 : ℝ) / 3) * a ^ (-(2 / 3 : ℝ)) := by
  rw [Real.div_rpow hy (by positivity), Real.rpow_neg ha.le, div_eq_mul_inv]
  congr 2
  rw [← Real.rpow_natCast, ← Real.rpow_mul ha.le]; norm_num

lemma sqrt_y {z w : ℝ} (hz : 0 < z) (hw : 0 ≤ w) : √(z ^ 3 * w ^ 2) = z ^ ((3 : ℝ) / 2) * w := by
  rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hw, Real.sqrt_eq_rpow, ← Real.rpow_natCast,
    ← Real.rpow_mul hz.le]; norm_num

lemma cbrt_y {z w : ℝ} (hz : 0 < z) (hw : 0 < w) :
    (z ^ 3 * w ^ 2) ^ ((1 : ℝ) / 3) = z * w ^ ((2 : ℝ) / 3) := by
  rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast z, ← Real.rpow_mul hz.le,
    ← Real.rpow_natCast w, ← Real.rpow_mul hw.le]; norm_num

/-- The sum of the floors `⌊√(y/b³)⌋` over `b ≤ z`: `√y ∑ b^{-3/2} − ⌊z⌋/2 − ∑ ψ(√(y/b³))`. -/
lemma sum_floor_b (y : ℝ) (Z : ℕ) :
    ∑ b ∈ Icc 1 Z, (⌊√(y / (b : ℝ) ^ 3)⌋₊ : ℝ)
      = √y * ∑ b ∈ Icc 1 Z, (b : ℝ) ^ (-(3 / 2 : ℝ)) - Z / 2 - ∑ b ∈ Icc 1 Z, ψ (√(y / (b : ℝ) ^ 3)) := by
  rw [sum_congr rfl fun (b : ℕ) _ => floor_eq_sub_psi (Real.sqrt_nonneg (y / (b : ℝ) ^ 3)),
    sum_sub_distrib, sum_sub_distrib, sum_const, Nat.card_Icc, mul_sum]
  congr 1
  rw [Nat.add_sub_cancel, nsmul_eq_mul]
  congr 1
  · refine sum_congr rfl fun b hb => sqrt_div_cube y (by exact_mod_cast (mem_Icc.1 hb).1)
  · ring

lemma sum_floor_a {y : ℝ} (hy : 0 ≤ y) (W : ℕ) :
    ∑ a ∈ Icc 1 W, (⌊(y / (a : ℝ) ^ 2) ^ ((1 : ℝ) / 3)⌋₊ : ℝ)
      = y ^ ((1 : ℝ) / 3) * ∑ a ∈ Icc 1 W, (a : ℝ) ^ (-(2 / 3 : ℝ)) - W / 2
        - ∑ a ∈ Icc 1 W, ψ ((y / (a : ℝ) ^ 2) ^ ((1 : ℝ) / 3)) := by
  rw [sum_congr rfl fun (a : ℕ) _ => floor_eq_sub_psi (Real.rpow_nonneg (div_nonneg hy (sq_nonneg (a : ℝ))) _),
    sum_sub_distrib, sum_sub_distrib, sum_const, Nat.card_Icc, mul_sum]
  congr 1
  rw [Nat.add_sub_cancel, nsmul_eq_mul]
  congr 1
  · refine sum_congr rfl fun a ha => cbrt_div_sq hy (by exact_mod_cast (mem_Icc.1 ha).1)
  · ring

/-- **BG1, exact form.** For real `z, w ≥ 1` and `y = z³ w²`, with `ψ(t) = {t} − 1/2`,
`S ⌊y⌋ − (ζ(3/2) √y + ζ(2/3) y^{1/3} − ∑_{b ≤ z} ψ(√(y/b³)) − ∑_{a ≤ w} ψ((y/a²)^{1/3}))`
`= 1/4 − ψ(z) ψ(w) + √y R₁ + y^{1/3} R₂`, where `R₁`, `R₂` are the BG0 remainders of `∑_{b ≤ z} b^{-3/2}` and
`∑_{a ≤ w} a^{-2/3}`. -/
theorem S_eq_main_sub_psi {y z w : ℝ} (hz : 1 ≤ z) (hw : 1 ≤ w) (hy : y = z ^ 3 * w ^ 2) :
    (S ⌊y⌋₊ : ℝ)
        - ((riemannZeta (3 / 2)).re * √y + (riemannZeta (2 / 3)).re * y ^ ((1 : ℝ) / 3)
          - ∑ b ∈ Icc 1 ⌊z⌋₊, ψ (√(y / (b : ℝ) ^ 3))
          - ∑ a ∈ Icc 1 ⌊w⌋₊, ψ ((y / (a : ℝ) ^ 2) ^ ((1 : ℝ) / 3)))
      = 1 / 4 - ψ z * ψ w
        + √y * ((∑ n ∈ Icc 1 ⌊z⌋₊, (n : ℝ) ^ (-(3 / 2 : ℝ)))
            - ((riemannZeta (3 / 2)).re - 2 * z ^ (-(1 / 2 : ℝ)) - (Int.fract z - 1 / 2) * z ^ (-(3 / 2 : ℝ))))
        + y ^ ((1 : ℝ) / 3) * ((∑ n ∈ Icc 1 ⌊w⌋₊, (n : ℝ) ^ (-(2 / 3 : ℝ)))
            - (3 * w ^ ((1 : ℝ) / 3) + (riemannZeta (2 / 3)).re
              - (Int.fract w - 1 / 2) * w ^ (-(2 / 3 : ℝ)))) := by
  have hz0 : 0 < z := by linarith
  have hw0 : 0 < w := by linarith
  have hy0 : 0 ≤ y := by rw [hy]; positivity
  have hH : (S ⌊y⌋₊ : ℝ) + (⌊z⌋₊ : ℝ) * (⌊w⌋₊ : ℝ)
      = ∑ b ∈ Icc 1 ⌊z⌋₊, (⌊√(y / (b : ℝ) ^ 3)⌋₊ : ℝ)
        + ∑ a ∈ Icc 1 ⌊w⌋₊, (⌊(y / (a : ℝ) ^ 2) ^ ((1 : ℝ) / 3)⌋₊ : ℝ) := by
    exact_mod_cast S_hyperbola_nat hz hw hy
  have hF1 := sum_floor_b y ⌊z⌋₊
  have hF2 := sum_floor_a hy0 ⌊w⌋₊
  have hZ := floor_eq_sub_psi hz0.le
  have hW := floor_eq_sub_psi hw0.le
  have hP : √y = z ^ ((3 : ℝ) / 2) * w := by rw [hy]; exact sqrt_y hz0 hw0.le
  have hY : y ^ ((1 : ℝ) / 3) = z * w ^ ((2 : ℝ) / 3) := by rw [hy]; exact cbrt_y hz0 hw0
  have r1 : √y * z ^ (-(1 / 2 : ℝ)) = z * w := by
    rw [hP, mul_right_comm, ← Real.rpow_add hz0]; norm_num
  have r2 : √y * z ^ (-(3 / 2 : ℝ)) = w := by
    rw [hP, mul_right_comm, ← Real.rpow_add hz0]; norm_num
  have r3 : y ^ ((1 : ℝ) / 3) * w ^ ((1 : ℝ) / 3) = z * w := by
    rw [hY, mul_assoc, ← Real.rpow_add hw0]; norm_num
  have r4 : y ^ ((1 : ℝ) / 3) * w ^ (-(2 / 3 : ℝ)) = z := by
    rw [hY, mul_assoc, ← Real.rpow_add hw0]; norm_num
  unfold ψ at *
  linear_combination hH + hF1 + hF2 - 2 * r1 - (Int.fract z - 1 / 2) * r2 + 3 * r3
    - (Int.fract w - 1 / 2) * r4 - (⌊w⌋₊ : ℝ) * hZ - (z - 1 / 2 - (Int.fract z - 1 / 2)) * hW
    - hZ / 2 - hW / 2

/-- **BG1, bound.** For real `z, w ≥ 1` and `y = z³ w²`,
`|S ⌊y⌋ − (ζ(3/2) √y + ζ(2/3) y^{1/3} − ∑_{b ≤ z} ψ(√(y/b³)) − ∑_{a ≤ w} ψ((y/a²)^{1/3}))| ≤ 1/2 + w/z + (4/9) z/w`. -/
theorem abs_S_sub_main_le {y z w : ℝ} (hz : 1 ≤ z) (hw : 1 ≤ w) (hy : y = z ^ 3 * w ^ 2) :
    |(S ⌊y⌋₊ : ℝ)
        - ((riemannZeta (3 / 2)).re * √y + (riemannZeta (2 / 3)).re * y ^ ((1 : ℝ) / 3)
          - ∑ b ∈ Icc 1 ⌊z⌋₊, ψ (√(y / (b : ℝ) ^ 3))
          - ∑ a ∈ Icc 1 ⌊w⌋₊, ψ ((y / (a : ℝ) ^ 2) ^ ((1 : ℝ) / 3)))|
      ≤ 1 / 2 + w / z + 4 / 9 * (z / w) := by
  have hz0 : 0 < z := by linarith
  have hw0 : 0 < w := by linarith
  rw [S_eq_main_sub_psi hz hw hy]
  have hP : √y = z ^ ((3 : ℝ) / 2) * w := by rw [hy]; exact sqrt_y hz0 hw0.le
  have hY : y ^ ((1 : ℝ) / 3) = z * w ^ ((2 : ℝ) / 3) := by rw [hy]; exact cbrt_y hz0 hw0
  have r5 : √y * z ^ (-(5 / 2 : ℝ)) = w / z := by
    rw [hP, mul_right_comm, ← Real.rpow_add hz0]; norm_num; rw [Real.rpow_neg_one]; ring
  have r6 : y ^ ((1 : ℝ) / 3) * w ^ (-(5 / 3 : ℝ)) = z / w := by
    rw [hY, mul_assoc, ← Real.rpow_add hw0]; norm_num; rw [Real.rpow_neg_one]; ring
  have h1 := sum_three_halves hz
  have h2 := sum_two_thirds hw
  have hψ : |1 / 4 - ψ z * ψ w| ≤ 1 / 2 := by
    have := abs_psi_le z
    have := abs_psi_le w
    calc |1 / 4 - ψ z * ψ w| ≤ |(1 / 4 : ℝ)| + |ψ z| * |ψ w| := by rw [← abs_mul]; exact abs_sub _ _
      _ ≤ 1 / 4 + 1 / 2 * (1 / 2) := by
          rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]; gcongr
      _ = 1 / 2 := by norm_num
  have hPn : 0 ≤ √y := Real.sqrt_nonneg y
  have hYn : 0 ≤ y ^ ((1 : ℝ) / 3) := by rw [hY]; positivity
  refine (abs_add_three _ _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg hPn, abs_of_nonneg hYn]
  have e1 := mul_le_mul_of_nonneg_left h1 hPn
  have e2 := mul_le_mul_of_nonneg_left h2 hYn
  rw [r5] at e1
  rw [mul_left_comm, r6] at e2
  linarith

/-- **BG1 at `z = w = y^{1/5}`.** For real `y ≥ 1`, with `z = y^{1/5}`:
`|S ⌊y⌋ − (ζ(3/2) √y + ζ(2/3) y^{1/3} − ∑_{b ≤ z} ψ(√(y/b³)) − ∑_{a ≤ z} ψ((y/a²)^{1/3}))| ≤ 2`. -/
theorem abs_S_sub_main_le_two {y : ℝ} (hy : 1 ≤ y) :
    |(S ⌊y⌋₊ : ℝ)
        - ((riemannZeta (3 / 2)).re * √y + (riemannZeta (2 / 3)).re * y ^ ((1 : ℝ) / 3)
          - ∑ b ∈ Icc 1 ⌊y ^ ((1 : ℝ) / 5)⌋₊, ψ (√(y / (b : ℝ) ^ 3))
          - ∑ a ∈ Icc 1 ⌊y ^ ((1 : ℝ) / 5)⌋₊, ψ ((y / (a : ℝ) ^ 2) ^ ((1 : ℝ) / 3)))|
      ≤ 2 := by
  have hy0 : 0 ≤ y := by linarith
  have hz : 1 ≤ y ^ ((1 : ℝ) / 5) := Real.one_le_rpow hy (by norm_num)
  have hz0 : 0 < y ^ ((1 : ℝ) / 5) := by linarith
  have h5 : y = (y ^ ((1 : ℝ) / 5)) ^ 3 * (y ^ ((1 : ℝ) / 5)) ^ 2 := by
    rw [← pow_add, ← Real.rpow_natCast, ← Real.rpow_mul hy0]; norm_num
  refine (abs_S_sub_main_le hz hz h5).trans ?_
  rw [div_self hz0.ne']
  norm_num

end cancel

section moebius

open ArithmeticFunction
open scoped ArithmeticFunction.Moebius

/-- `S M = ∑_{c ≤ M} ⌊√(M / c³)⌋`. -/
lemma S_eq_sum (M : ℕ) : S M = ∑ c ∈ Icc 1 M, Nat.sqrt (M / c ^ 3) := by
  unfold S
  rw [card_filter, sum_product_right]
  refine sum_congr rfl fun c hc => ?_
  rw [← card_filter_sq_mul_cube_le M c (mem_Icc.1 hc).1, card_filter]

lemma sqrt_ne_zero_imp {N b : ℕ} (h : Nat.sqrt (N / b ^ 3) ≠ 0) : b ^ 3 ≤ N := by
  by_contra hc
  push Not at hc
  exact h (by rw [Nat.div_eq_of_lt hc]; rfl)

/-- **Möbius over sixth powers.** `#{n ∈ [1, N] powerful} = ∑_{d ≤ N} μ(d) S(N / d⁶)`. -/
theorem card_powerful_eq_sum_moebius (N : ℕ) :
    (#{n ∈ Icc 1 N | n.Powerful} : ℤ) = ∑ d ∈ Icc 1 N, μ d * S (N / d ^ 6) := by
  have hK : ∀ b, 1 ≤ b → b ^ 3 ≤ N → b ≤ N := fun b _ h => (Nat.le_self_pow (by norm_num) b).trans h
  rw [card_powerful_eq_sum N N hK, sum_filter]
  push_cast
  -- `1[b squarefree] = μ(b)² = ∑_{d² ∣ b} μ(d)`
  have h1 : ∀ b ∈ Icc 1 N, ((if Squarefree b then (Nat.sqrt (N / b ^ 3) : ℤ) else 0))
      = ∑ d ∈ b.divisors with d * d ∣ b, μ d * (Nat.sqrt (N / b ^ 3) : ℤ) := by
    intro b hb
    have hb0 : b ≠ 0 := by have := (mem_Icc.1 hb).1; omega
    rw [← sum_mul, LeanClassics.SquarefreeCount.sum_moebius_sq_dvd hb0]
    split_ifs with h
    · have := abs_moebius_eq_one_of_squarefree h
      have h2 : (μ b) ^ 2 = 1 := by rw [← sq_abs, this]; norm_num
      rw [h2, one_mul]
    · rw [moebius_eq_zero_of_not_squarefree h]; simp
  rw [sum_congr rfl h1, sum_sigma']
  simp_rw [S_eq_sum, Nat.cast_sum, mul_sum]
  rw [sum_sigma']
  refine sum_bij_ne_zero (fun x _ _ => ⟨x.2, x.1 / (x.2 * x.2)⟩) ?_ ?_ ?_ ?_
  · rintro ⟨b, d⟩ hx hne
    simp only [mem_sigma, mem_Icc, mem_filter, Nat.mem_divisors] at hx ⊢
    obtain ⟨⟨hb1, hbN⟩, ⟨hdb, -⟩, hdd⟩ := hx
    have hb0 : 0 < b := by omega
    have hd0 : 0 < d := Nat.pos_of_dvd_of_pos hdb hb0
    have hb3 : b ^ 3 ≤ N := sqrt_ne_zero_imp (right_ne_zero_of_mul hne |> fun h => by exact_mod_cast h)
    obtain ⟨c, rfl⟩ := hdd
    have hdd0 : 0 < d * d := Nat.mul_pos hd0 hd0
    rw [Nat.mul_div_cancel_left c hdd0]
    have hc0 : 0 < c := Nat.pos_of_ne_zero (by rintro rfl; simp at hb0)
    refine ⟨⟨hd0, (Nat.le_of_dvd hb0 hdb).trans hbN⟩, hc0, ?_⟩
    rw [Nat.le_div_iff_mul_le (by positivity)]
    calc c * d ^ 6 ≤ c ^ 3 * d ^ 6 := Nat.mul_le_mul_right _ (Nat.le_self_pow (by norm_num) c)
      _ = (d * d * c) ^ 3 := by ring
      _ ≤ N := hb3
  · rintro ⟨b, d⟩ hx hne ⟨b', d'⟩ hx' hne' h
    simp only [Sigma.mk.injEq] at h
    obtain ⟨rfl, h2⟩ := h
    simp only [mem_sigma, mem_filter] at hx hx'
    have e1 := Nat.div_mul_cancel hx.2.2
    have e2 := Nat.div_mul_cancel hx'.2.2
    have : b = b' := by
      rw [← e1, ← e2]; exact congrArg (· * (d * d)) (eq_of_heq h2)
    subst this; rfl
  · rintro ⟨d, c⟩ hx hne
    simp only [mem_sigma, mem_Icc] at hx
    obtain ⟨⟨hd1, -⟩, hc1, hcN⟩ := hx
    have hd0 : 0 < d := hd1
    have hb0 : 0 < d * d * c := by positivity
    have hne' : Nat.sqrt (N / d ^ 6 / c ^ 3) ≠ 0 := by
      intro h; apply hne; simp [h]
    rw [Nat.div_div_eq_div_mul] at hne'
    have hb3 : (d * d * c) ^ 3 ≤ N := by
      exact sqrt_ne_zero_imp (b := d * d * c) (N := N) (by
        rw [show (d * d * c) ^ 3 = d ^ 6 * c ^ 3 by ring]; exact hne')
    refine ⟨⟨d * d * c, d⟩, ?_, ?_, ?_⟩
    · simp only [mem_sigma, mem_Icc, mem_filter, Nat.mem_divisors]
      refine ⟨⟨hb0, (Nat.le_self_pow (by norm_num) _).trans hb3⟩, ⟨⟨c * d, by ring⟩, hb0.ne'⟩,
        ⟨c, by ring⟩⟩
    · simp only at hne ⊢
      refine mul_ne_zero (left_ne_zero_of_mul hne) ?_
      rw [show (d * d * c) ^ 3 = d ^ 6 * c ^ 3 by ring]
      exact_mod_cast hne'
    · simp only [Sigma.mk.injEq, heq_eq_eq, true_and]
      exact Nat.mul_div_cancel_left c (Nat.mul_pos hd0 hd0)
  · rintro ⟨b, d⟩ hx hne
    simp only [mem_sigma, mem_filter, mem_Icc, Nat.mem_divisors] at hx
    obtain ⟨⟨hb1, -⟩, ⟨hdb, -⟩, c, rfl⟩ := hx
    have hd0 : 0 < d := Nat.pos_of_dvd_of_pos hdb (by omega)
    simp only
    rw [Nat.mul_div_cancel_left c (Nat.mul_pos hd0 hd0), Nat.div_div_eq_div_mul]
    congr 4
    ring

/-- **Möbius over sixth powers, FC's `Q`.** For real `x ≥ 0`, `Q(x) = ∑_{d ≤ x} μ(d) S⌊x / d⁶⌋`
(terms with `d⁶ > x` vanish). -/
theorem Q_eq_sum_moebius_S {x : ℝ} (hx : 0 ≤ x) :
    (PowerfulNumbersDensity.Q x : ℤ) = ∑ d ∈ Icc 1 ⌊x⌋₊, μ d * S ⌊x / ((d ^ 6 : ℕ) : ℝ)⌋₊ := by
  rw [Q_eq_card hx, card_powerful_eq_sum_moebius]
  refine sum_congr rfl fun d _ => ?_
  rw [Nat.floor_div_natCast]

end moebius

end PowerfulFC.BG1
