import ConnesCvS.CountX3
import ConnesCvS.CountX3Defs

/-!
# Connes x = 3, rung XL-6 part c (analysis): every entry of the integer low block within `10^-8` of the real one

For `1 ≤ a, b ≤ 100`, with the XL-3 boxes `|b_n − bc_n/2^60| ≤ 2^-34`, `|a_n − ac_n/2^60| ≤ 2^-29`, the `T(j)` enclosure
`Tc_j/2^60 ≤ T(j) ≤ (Tc_j + 2)/2^60` and the centre bound `|Gc_ab| ≤ 1`, each piece of
`Yr_ab = O_ab − ν[a=b] − 40 b_a b_b gG_ab − C2 hH_ab` is matched by its floor-divided integer in `CountX3Defs`:

| piece | error bound |
|---|---|
| `O_ab − ν[a=b]` vs `oI/2^80` | `2^-29 + 2·2^-34 + 2/2^80` |
| `40 b_a b_b gG_ab` vs `gI/2^80` | `40 (2^-34 + 2·10^4/2^60) + 1/2^80` |
| `C2 hH_ab` vs `hI/2^80` | `10 · 2·10^4/2^60 + 1/2^80` |

so `|Yr_ab + Σ_r w_r(a) w_r(b) − Mfun/2^80| ≤ 10^-8` (`entry_err`). The inputs are hypotheses here (`hb`, `ha`, `hT`,
`hG`); `CountX3Cert` supplies them from XL-3 and kernel checks. No `sorry`, no new axiom.
-/

open Real Finset

noncomputable section

namespace ConnesCvS.CountX3Err

open ConnesCvS WindowSign WeilCvSX3 EntryBoundsX3 TailBoundX3 CountGram CountX3 CountX3Defs

lemma abs_div_le {u d K : ℝ} (hd : d ≠ 0) (h : |u| ≤ K * |d|) : |u / d| ≤ K := by
  rw [abs_div]; exact (div_le_iff₀ (abs_pos.2 hd)).2 h

lemma cast_qd_err (X d : ℤ) (hd : d ≠ 0) (S : ℝ) (hS : 0 < S) :
    |(qd X d : ℝ) / S - (X : ℝ) / d / S| ≤ 1 / S := by
  rw [← sub_div, abs_div, abs_of_pos hS]
  exact div_le_div_of_nonneg_right (abs_qd X d hd) hS.le

/-- The off-diagonal odd entry in closed form. -/
lemma oddM_off {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hab : a ≠ b) :
    oddM aW3 bW3 a b = (2 * a * bPos3 b - 2 * b * bPos3 a) / ((b : ℝ) ^ 2 - (a : ℝ) ^ 2) := by
  rw [oddM_nat ha hb, if_neg hab]
  have h1 : (a : ℝ) - b ≠ 0 := sub_ne_zero.2 (by exact_mod_cast hab)
  have h2 : (a : ℝ) + b ≠ 0 := by
    have : (1 : ℝ) ≤ a := by exact_mod_cast ha
    have : (1 : ℝ) ≤ b := by exact_mod_cast hb
    linarith
  have h3 : (b : ℝ) ^ 2 - (a : ℝ) ^ 2 ≠ 0 := by
    have : (b : ℝ) ^ 2 - (a : ℝ) ^ 2 = -((a - b) * (a + b)) := by ring
    rw [this]; exact neg_ne_zero.2 (mul_ne_zero h1 h2)
  field_simp
  ring

lemma oddM_diag {a : ℕ} (ha : 1 ≤ a) : oddM aW3 bW3 a a = aW3 a - bPos3 a / a := by
  rw [oddM_nat ha ha, if_pos rfl]
  have h1 : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have : (a : ℝ) ≠ 0 := by linarith
  simp only [sub_self, div_zero, add_zero]
  rw [← two_mul, ← two_mul, mul_div_mul_left _ _ (two_ne_zero)]

/-- `|b² − a²| ≥ a + b` for `a ≠ b`. -/
lemma sqdiff_ge {a b : ℕ} (hab : a ≠ b) : (a : ℝ) + b ≤ |(b : ℝ) ^ 2 - (a : ℝ) ^ 2| := by
  have e : (b : ℝ) ^ 2 - (a : ℝ) ^ 2 = ((b : ℝ) - a) * (a + b) := by ring
  rw [e, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (a : ℝ) + b)]
  have : (1 : ℝ) ≤ |(b : ℝ) - a| := by
    rcases Nat.lt_or_gt_of_ne hab with h | h
    · have : (a : ℝ) + 1 ≤ b := by exact_mod_cast h
      rw [abs_of_nonneg (by linarith)]; linarith
    · have : (b : ℝ) + 1 ≤ a := by exact_mod_cast h
      rw [abs_of_nonpos (by linarith)]; linarith
  nlinarith [(by positivity : (0 : ℝ) ≤ (a : ℝ) + b)]

lemma sqdiff_ge1 {a b : ℕ} (ha : 1 ≤ a) (hab : a ≠ b) : 1 ≤ |(b : ℝ) ^ 2 - (a : ℝ) ^ 2| := by
  have := sqdiff_ge hab; have : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have : (0 : ℝ) ≤ b := Nat.cast_nonneg b
  linarith

lemma sqdiff_ne {a b : ℕ} (ha : 1 ≤ a) (hab : a ≠ b) : (b : ℝ) ^ 2 - (a : ℝ) ^ 2 ≠ 0 := by
  intro h; have := sqdiff_ge1 ha hab; rw [h, abs_zero] at this; linarith

section
variable (bL aL TL : List ℤ)

/-- The centres as reals. -/
def βc (n : ℕ) : ℝ := (bcI bL n : ℝ) / 2 ^ 60
def αc (n : ℕ) : ℝ := (acI aL n : ℝ) / 2 ^ 60
def τc (n : ℕ) : ℝ := (TcI TL n : ℝ) / 2 ^ 60

/-- The hypotheses: boxes on `b`, `a`, the `T` enclosure, and the centre bound `|Gc| ≤ 1`, all on `1..100`. -/
structure Inputs : Prop where
  hb : ∀ n : ℕ, 1 ≤ n → n ≤ 100 → |bPos3 n - βc bL n| ≤ 2 ^ 26 / 2 ^ 60
  ha : ∀ n : ℕ, 1 ≤ n → n ≤ 100 → |aW3 n - αc aL n| ≤ 2 ^ 31 / 2 ^ 60
  hT : ∀ n : ℕ, 1 ≤ n → n ≤ 100 → τc TL n ≤ Tg 100 n ∧ Tg 100 n ≤ τc TL n + 2 / 2 ^ 60
  hG : ∀ a b : ℕ, 1 ≤ a → a ≤ 100 → 1 ≤ b → b ≤ 100 → a ≠ b →
    |(a : ℝ) ^ 2 * τc TL a - (b : ℝ) ^ 2 * τc TL b| ≤ |(a : ℝ) ^ 2 - (b : ℝ) ^ 2|
  hGd : ∀ a : ℕ, 1 ≤ a → a ≤ 100 → |τc TL a / 2 + 201 / (201 ^ 2 - 4 * (a : ℝ) ^ 2)| ≤ 1

end

lemma qq_pos {a : ℕ} (ha : a ≤ 100) : (0 : ℝ) < 201 ^ 2 - 4 * (a : ℝ) ^ 2 := by
  have : (a : ℝ) ≤ 100 := by exact_mod_cast ha
  have : (0 : ℝ) ≤ a := Nat.cast_nonneg a
  nlinarith

lemma zb100 {a : ℕ} (ha : a ≤ 100) : zb 100 a = 201 / (201 ^ 2 - 4 * (a : ℝ) ^ 2) := by
  have : (a : ℝ) ≤ 100 := by exact_mod_cast ha
  have h1 : (0 : ℝ) < 2 * 100 + 1 - 2 * a := by linarith
  have h2 : (0 : ℝ) < 2 * 100 + 1 + 2 * a := by have := (Nat.cast_nonneg a : (0 : ℝ) ≤ a); linarith
  have h3 := qq_pos ha
  unfold zb; push_cast
  rw [div_add_div _ _ h1.ne' h2.ne', div_div, div_eq_div_iff (by positivity) h3.ne']
  ring

lemma qq_cast (a : ℕ) : ((qq a : ℤ) : ℝ) = 201 ^ 2 - 4 * (a : ℝ) ^ 2 := by unfold qq; push_cast; ring

lemma BMAX3_le : BMAX3 ≤ 1 / 2 := by unfold BMAX3; norm_num

lemma absb_le (n : ℕ) : |bPos3 n| ≤ 1 / 2 := by
  have := abs_bW3_le (n : ℤ); rw [bW3_nat] at this; linarith [BMAX3_le]

variable {bL aL TL : List ℤ}

lemma prod_err {x y x' y' g g' ε η : ℝ} (hx : |x| ≤ 1 / 2) (hy' : |y'| ≤ 1 / 2 + ε) (hε : 0 ≤ ε) (hεs : ε ≤ 1 / 2)
    (hxx : |x - x'| ≤ ε) (hyy : |y - y'| ≤ ε) (hy : |y| ≤ 1 / 2) (hgg : |g - g'| ≤ η) (hg' : |g'| ≤ 1) :
    |x * y * g - x' * y' * g'| ≤ 2 * ε + η / 4 := by
  have e : x * y * g - x' * y' * g' = x * y * (g - g') + (x * (y - y') + y' * (x - x')) * g' := by ring
  rw [e]
  have h1 : |x * y * (g - g')| ≤ η / 4 := by
    rw [abs_mul, abs_mul]
    have := mul_le_mul hx hy (abs_nonneg _) (by norm_num)
    calc |x| * |y| * |g - g'| ≤ (1 / 2 * (1 / 2)) * η := mul_le_mul this hgg (abs_nonneg _) (by norm_num)
      _ = η / 4 := by ring
  have h2 : |(x * (y - y') + y' * (x - x')) * g'| ≤ 2 * ε := by
    rw [abs_mul]
    have a1 : |x * (y - y')| ≤ 1 / 2 * ε := by rw [abs_mul]; exact mul_le_mul hx hyy (abs_nonneg _) (by norm_num)
    have a2 : |y' * (x - x')| ≤ (1 / 2 + ε) * ε := by rw [abs_mul]; exact mul_le_mul hy' hxx (abs_nonneg _) (by linarith)
    have a3 := abs_add_le (x * (y - y')) (y' * (x - x'))
    have a4 : |x * (y - y') + y' * (x - x')| ≤ 2 * ε := by nlinarith
    calc |x * (y - y') + y' * (x - x')| * |g'| ≤ 2 * ε * 1 := mul_le_mul a4 hg' (abs_nonneg _) (by linarith)
      _ = 2 * ε := by ring
  calc _ ≤ |x * y * (g - g')| + |(x * (y - y') + y' * (x - x')) * g'| := abs_add_le _ _
    _ ≤ η / 4 + 2 * ε := add_le_add h1 h2
    _ = 2 * ε + η / 4 := by ring

lemma bc_le (I : Inputs bL aL TL) {n : ℕ} (h1 : 1 ≤ n) (h2 : n ≤ 100) : |βc bL n| ≤ 1 / 2 + 2 ^ 26 / 2 ^ 60 := by
  have := I.hb n h1 h2; have := absb_le n
  have e := abs_sub_abs_le_abs_sub (βc bL n) (bPos3 n)
  rw [abs_sub_comm] at e; linarith

/-- Piece O. -/
theorem errO (I : Inputs bL aL TL) {a b : ℕ} (ha1 : 1 ≤ a) (ha : a ≤ 100) (hb1 : 1 ≤ b) (hb : b ≤ 100) :
    |oddM aW3 bW3 a b - (if a = b then 4 / 5 else 0) - (oI bL aL a b : ℝ) / 2 ^ 80| ≤
      2 ^ 31 / 2 ^ 60 + 2 * (2 ^ 26 / 2 ^ 60) + 2 / 2 ^ 80 := by
  have hS : (0 : ℝ) < 2 ^ 80 := by positivity
  by_cases hab : a = b
  · subst hab
    rw [if_pos rfl, oddM_diag ha1]
    unfold oI; rw [if_pos rfl]
    have ha0 : ((a : ℕ) : ℤ) ≠ 0 := by exact_mod_cast (show a ≠ 0 by omega)
    have q1 := cast_qd_err ((acI aL a * a - bcI bL a) * 2 ^ 20) (a : ℤ) ha0 (2 ^ 80) hS
    have q2 := cast_qd_err (4 * 2 ^ 80) 5 (by norm_num) (2 ^ 80) hS
    have har : (1 : ℝ) ≤ a := by exact_mod_cast ha1
    have e1 : (((acI aL a * a - bcI bL a) * 2 ^ 20 : ℤ) : ℝ) / ((a : ℤ) : ℝ) / 2 ^ 80 = αc aL a - βc bL a / a := by
      unfold αc βc; push_cast; field_simp; ring
    have e2 : (((4 * 2 ^ 80 : ℤ)) : ℝ) / ((5 : ℤ) : ℝ) / 2 ^ 80 = 4 / 5 := by norm_num
    rw [e1] at q1; rw [e2] at q2
    have hA := I.ha a ha1 ha
    have hB := I.hb a ha1 ha
    have hB' : |bPos3 a / a - βc bL a / a| ≤ 2 ^ 26 / 2 ^ 60 := by
      rw [← sub_div, abs_div, abs_of_pos (by linarith : (0 : ℝ) < a)]
      exact (div_le_iff₀ (by linarith)).2 (by nlinarith [abs_nonneg (bPos3 a - βc bL a)])
    rw [Int.cast_sub]
    have key : aW3 a - bPos3 a / a - 4 / 5 - ((qd ((acI aL a * a - bcI bL a) * 2 ^ 20) a : ℝ) - (qd (4 * 2 ^ 80) 5 : ℝ)) / 2 ^ 80
        = (aW3 a - αc aL a) - (bPos3 a / a - βc bL a / a) - ((qd ((acI aL a * a - bcI bL a) * 2 ^ 20) a : ℝ) / 2 ^ 80 - (αc aL a - βc bL a / a))
          + ((qd (4 * 2 ^ 80) 5 : ℝ) / 2 ^ 80 - 4 / 5) := by ring
    rw [key]
    have t := abs_add_le ((aW3 a - αc aL a) - (bPos3 a / a - βc bL a / a) - ((qd ((acI aL a * a - bcI bL a) * 2 ^ 20) a : ℝ) / 2 ^ 80 - (αc aL a - βc bL a / a))) ((qd (4 * 2 ^ 80) 5 : ℝ) / 2 ^ 80 - 4 / 5)
    have t2 := abs_sub ((aW3 a - αc aL a) - (bPos3 a / a - βc bL a / a)) ((qd ((acI aL a * a - bcI bL a) * 2 ^ 20) a : ℝ) / 2 ^ 80 - (αc aL a - βc bL a / a))
    have t3 := abs_sub (aW3 a - αc aL a) (bPos3 a / a - βc bL a / a)
    have hpos : (0 : ℝ) ≤ 2 ^ 26 / 2 ^ 60 := by positivity
    linarith
  · rw [if_neg hab, sub_zero, oddM_off ha1 hb1 hab]
    unfold oI; rw [if_neg hab]
    have hd : ((b : ℤ) ^ 2 - (a : ℤ) ^ 2) ≠ 0 := by
      have := sqdiff_ne ha1 hab; exact_mod_cast this
    have q1 := cast_qd_err ((2 * a * bcI bL b - 2 * b * bcI bL a) * 2 ^ 20) ((b : ℤ) ^ 2 - (a : ℤ) ^ 2) hd (2 ^ 80) hS
    have hdr := sqdiff_ne ha1 hab
    have e1 : (((2 * a * bcI bL b - 2 * b * bcI bL a) * 2 ^ 20 : ℤ) : ℝ) / (((b : ℤ) ^ 2 - (a : ℤ) ^ 2 : ℤ) : ℝ) / 2 ^ 80
        = (2 * a * βc bL b - 2 * b * βc bL a) / ((b : ℝ) ^ 2 - (a : ℝ) ^ 2) := by
      unfold βc; push_cast; field_simp; ring
    rw [e1] at q1
    have hB1 := I.hb a ha1 ha
    have hB2 := I.hb b hb1 hb
    have hnum : |2 * a * (bPos3 b - βc bL b) - 2 * b * (bPos3 a - βc bL a)| ≤
        2 * (2 ^ 26 / 2 ^ 60) * |(b : ℝ) ^ 2 - (a : ℝ) ^ 2| := by
      have g := sqdiff_ge hab
      have ar : (0 : ℝ) ≤ a := Nat.cast_nonneg a
      have br : (0 : ℝ) ≤ b := Nat.cast_nonneg b
      have t := abs_sub (2 * a * (bPos3 b - βc bL b)) (2 * b * (bPos3 a - βc bL a))
      have u1 : |2 * a * (bPos3 b - βc bL b)| ≤ 2 * a * (2 ^ 26 / 2 ^ 60) := by
        rw [abs_mul, abs_of_nonneg (by positivity)]; exact mul_le_mul_of_nonneg_left hB2 (by positivity)
      have u2 : |2 * b * (bPos3 a - βc bL a)| ≤ 2 * b * (2 ^ 26 / 2 ^ 60) := by
        rw [abs_mul, abs_of_nonneg (by positivity)]; exact mul_le_mul_of_nonneg_left hB1 (by positivity)
      have hp : (0 : ℝ) ≤ 2 ^ 26 / 2 ^ 60 := by positivity
      nlinarith
    have hdiff := abs_div_le hdr hnum
    have e2 : (2 * a * bPos3 b - 2 * b * bPos3 a) / ((b : ℝ) ^ 2 - (a : ℝ) ^ 2) -
        (2 * a * βc bL b - 2 * b * βc bL a) / ((b : ℝ) ^ 2 - (a : ℝ) ^ 2) =
        (2 * a * (bPos3 b - βc bL b) - 2 * b * (bPos3 a - βc bL a)) / ((b : ℝ) ^ 2 - (a : ℝ) ^ 2) := by
      rw [← sub_div]; ring_nf
    have t := abs_sub_le ((2 * a * bPos3 b - 2 * b * bPos3 a) / ((b : ℝ) ^ 2 - (a : ℝ) ^ 2))
      ((2 * a * βc bL b - 2 * b * βc bL a) / ((b : ℝ) ^ 2 - (a : ℝ) ^ 2))
      ((qd ((2 * a * bcI bL b - 2 * b * bcI bL a) * 2 ^ 20) ((b : ℤ) ^ 2 - (a : ℤ) ^ 2) : ℝ) / 2 ^ 80)
    rw [e2] at t
    rw [abs_sub_comm] at q1
    have hp : (0 : ℝ) ≤ 2 ^ 31 / 2 ^ 60 := by positivity
    have hp2 : (0 : ℝ) ≤ 1 / 2 ^ 80 := by positivity
    linarith

lemma T_err (I : Inputs bL aL TL) {n : ℕ} (h1 : 1 ≤ n) (h2 : n ≤ 100) :
    0 ≤ Tg 100 n - τc TL n ∧ Tg 100 n - τc TL n ≤ 2 / 2 ^ 60 := by
  have := I.hT n h1 h2; constructor <;> linarith [this.1, this.2]

/-- `|a² d_a − b² d_b| ≤ 10^4 · 2/2^60` for `d ∈ [0, 2/2^60]`, `a, b ≤ 100`. -/
lemma lin_err {da db : ℝ} (h1 : 0 ≤ da) (h2 : da ≤ 2 / 2 ^ 60)
    (h3 : 0 ≤ db) (h4 : db ≤ 2 / 2 ^ 60) (ca cb : ℝ) (hca : 0 ≤ ca) (hca' : ca ≤ 10 ^ 4) (hcb : 0 ≤ cb)
    (hcb' : cb ≤ 10 ^ 4) : |ca * da - cb * db| ≤ 10 ^ 4 * (2 / 2 ^ 60) := by
  rw [abs_le]; constructor <;> nlinarith [mul_nonneg hca h1, mul_nonneg hcb h3]

lemma sq_le4 {a : ℕ} (ha : a ≤ 100) : (a : ℝ) ^ 2 ≤ 10 ^ 4 := by
  have : (a : ℝ) ≤ 100 := by exact_mod_cast ha
  have : (0 : ℝ) ≤ a := Nat.cast_nonneg a
  nlinarith

lemma ab_le4 {a b : ℕ} (ha : a ≤ 100) (hb : b ≤ 100) : (a : ℝ) * b ≤ 10 ^ 4 := by
  have : (a : ℝ) ≤ 100 := by exact_mod_cast ha
  have : (b : ℝ) ≤ 100 := by exact_mod_cast hb
  have : (0 : ℝ) ≤ a := Nat.cast_nonneg a
  have : (0 : ℝ) ≤ b := Nat.cast_nonneg b
  nlinarith

/-- Piece G. -/
theorem errG (I : Inputs bL aL TL) {a b : ℕ} (ha1 : 1 ≤ a) (ha : a ≤ 100) (hb1 : 1 ≤ b) (hb : b ≤ 100) :
    |40 * bPos3 a * bPos3 b * gG 100 a b - (gI bL TL a b : ℝ) / 2 ^ 80| ≤
      40 * (2 * (2 ^ 26 / 2 ^ 60) + 10 ^ 4 * (2 / 2 ^ 60) / 4) + 1 / 2 ^ 80 := by
  have hS : (0 : ℝ) < 2 ^ 80 := by positivity
  have hε : (0 : ℝ) ≤ 2 ^ 26 / 2 ^ 60 := by positivity
  have hε2 : (2 ^ 26 / 2 ^ 60 : ℝ) ≤ 1 / 2 := by norm_num
  -- the centre `Gc` and its two properties
  obtain ⟨Gc, hGc, hGG, hrep⟩ : ∃ Gc : ℝ, |Gc| ≤ 1 ∧ |gG 100 a b - Gc| ≤ 10 ^ 4 * (2 / 2 ^ 60) ∧
      |(gI bL TL a b : ℝ) / 2 ^ 80 - 40 * (βc bL a * βc bL b * Gc)| ≤ 1 / 2 ^ 80 := by
    by_cases hab : a = b
    · subst hab
      refine ⟨τc TL a / 2 + 201 / (201 ^ 2 - 4 * (a : ℝ) ^ 2), I.hGd a ha1 ha, ?_, ?_⟩
      · rw [gG, if_pos rfl, zb100 ha]
        have := T_err I ha1 ha
        have e : Tg 100 a / 2 + 201 / (201 ^ 2 - 4 * (a : ℝ) ^ 2) - (τc TL a / 2 + 201 / (201 ^ 2 - 4 * (a : ℝ) ^ 2))
          = (Tg 100 a - τc TL a) / 2 := by ring
        rw [e, abs_le]; constructor <;> nlinarith
      · unfold gI; rw [if_pos rfl]
        have hq := qq_pos ha
        have hd : (2 ^ 100 * 2 * qq a : ℤ) ≠ 0 := by
          have : (0 : ℝ) < ((2 ^ 100 * 2 * qq a : ℤ) : ℝ) := by push_cast; rw [qq_cast]; positivity
          exact_mod_cast this.ne'
        have q := cast_qd_err (40 * bcI bL a * bcI bL a * (TcI TL a * qq a + 402 * 2 ^ 60)) (2 ^ 100 * 2 * qq a) hd _ hS
        have e : ((40 * bcI bL a * bcI bL a * (TcI TL a * qq a + 402 * 2 ^ 60) : ℤ) : ℝ) / ((2 ^ 100 * 2 * qq a : ℤ) : ℝ) / 2 ^ 80
            = 40 * (βc bL a * βc bL a * (τc TL a / 2 + 201 / (201 ^ 2 - 4 * (a : ℝ) ^ 2))) := by
          unfold βc τc; push_cast; rw [qq_cast]; field_simp; ring
        rw [e] at q; exact q
    · refine ⟨((a : ℝ) ^ 2 * τc TL a - (b : ℝ) ^ 2 * τc TL b) / ((a : ℝ) ^ 2 - (b : ℝ) ^ 2), ?_, ?_, ?_⟩
      · have hd : (a : ℝ) ^ 2 - (b : ℝ) ^ 2 ≠ 0 := sqdiff_ne hb1 (Ne.symm hab)
        exact abs_div_le hd (by rw [one_mul]; exact I.hG a b ha1 ha hb1 hb hab)
      · rw [gG, if_neg hab]
        have hd : (a : ℝ) ^ 2 - (b : ℝ) ^ 2 ≠ 0 := sqdiff_ne hb1 (Ne.symm hab)
        have hd1 : 1 ≤ |(a : ℝ) ^ 2 - (b : ℝ) ^ 2| := sqdiff_ge1 hb1 (Ne.symm hab)
        rw [← sub_div]
        refine abs_div_le hd ?_
        have e : (a : ℝ) ^ 2 * Tg 100 a - (b : ℝ) ^ 2 * Tg 100 b - ((a : ℝ) ^ 2 * τc TL a - (b : ℝ) ^ 2 * τc TL b)
          = (a : ℝ) ^ 2 * (Tg 100 a - τc TL a) - (b : ℝ) ^ 2 * (Tg 100 b - τc TL b) := by ring
        rw [e]
        have ta := T_err I ha1 ha; have tb := T_err I hb1 hb
        have := lin_err ta.1 ta.2 tb.1 tb.2 _ _ (sq_nonneg _) (sq_le4 ha) (sq_nonneg _) (sq_le4 hb)
        have hp : (0 : ℝ) ≤ 10 ^ 4 * (2 / 2 ^ 60) := by positivity
        nlinarith
      · unfold gI; rw [if_neg hab]
        have hdr : (a : ℝ) ^ 2 - (b : ℝ) ^ 2 ≠ 0 := sqdiff_ne hb1 (Ne.symm hab)
        have hd : (2 ^ 100 * ((a : ℤ) ^ 2 - (b : ℤ) ^ 2) : ℤ) ≠ 0 := by
          have : ((2 ^ 100 * ((a : ℤ) ^ 2 - (b : ℤ) ^ 2) : ℤ) : ℝ) ≠ 0 := by
            push_cast; exact mul_ne_zero (by positivity) hdr
          exact_mod_cast this
        have q := cast_qd_err (40 * bcI bL a * bcI bL b * ((a : ℤ) ^ 2 * TcI TL a - (b : ℤ) ^ 2 * TcI TL b))
          (2 ^ 100 * ((a : ℤ) ^ 2 - (b : ℤ) ^ 2)) hd _ hS
        have e : ((40 * bcI bL a * bcI bL b * ((a : ℤ) ^ 2 * TcI TL a - (b : ℤ) ^ 2 * TcI TL b) : ℤ) : ℝ) /
            ((2 ^ 100 * ((a : ℤ) ^ 2 - (b : ℤ) ^ 2) : ℤ) : ℝ) / 2 ^ 80 =
            40 * (βc bL a * βc bL b * (((a : ℝ) ^ 2 * τc TL a - (b : ℝ) ^ 2 * τc TL b) / ((a : ℝ) ^ 2 - (b : ℝ) ^ 2))) := by
          unfold βc τc; push_cast; field_simp; ring
        rw [e] at q; exact q
  have hP := prod_err (absb_le a) (bc_le I hb1 hb) hε hε2 (I.hb a ha1 ha) (I.hb b hb1 hb) (absb_le b) hGG hGc
  have e : 40 * bPos3 a * bPos3 b * gG 100 a b - (gI bL TL a b : ℝ) / 2 ^ 80 =
      40 * (bPos3 a * bPos3 b * gG 100 a b - βc bL a * βc bL b * Gc) -
        ((gI bL TL a b : ℝ) / 2 ^ 80 - 40 * (βc bL a * βc bL b * Gc)) := by ring
  rw [e]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 40)]
  linarith

lemma C2_eq : CountX3.C2 = (C2N : ℝ) / C2D := by unfold CountX3.C2 BMAX3 C2N C2D; norm_num

lemma C2_le : CountX3.C2 ≤ 10 := by rw [C2_eq]; unfold C2N C2D; norm_num

/-- Piece H. -/
theorem errH (I : Inputs bL aL TL) {a b : ℕ} (ha1 : 1 ≤ a) (ha : a ≤ 100) (hb1 : 1 ≤ b) (hb : b ≤ 100) :
    |CountX3.C2 * hH 100 a b - (hI TL a b : ℝ) / 2 ^ 80| ≤ 10 * (10 ^ 4 * (2 / 2 ^ 60)) + 1 / 2 ^ 80 := by
  have hS : (0 : ℝ) < 2 ^ 80 := by positivity
  have hC0 : 0 ≤ CountX3.C2 := by unfold CountX3.C2; positivity
  obtain ⟨Hc, hHH, hrep⟩ : ∃ Hc : ℝ, |hH 100 a b - Hc| ≤ 10 ^ 4 * (2 / 2 ^ 60) ∧
      |(hI TL a b : ℝ) / 2 ^ 80 - CountX3.C2 * Hc| ≤ 1 / 2 ^ 80 := by
    by_cases hab : a = b
    · subst hab
      refine ⟨201 / (201 ^ 2 - 4 * (a : ℝ) ^ 2) - τc TL a / 2, ?_, ?_⟩
      · rw [hH, if_pos rfl, zb100 ha]
        have := T_err I ha1 ha
        have e : 201 / (201 ^ 2 - 4 * (a : ℝ) ^ 2) - Tg 100 a / 2 - (201 / (201 ^ 2 - 4 * (a : ℝ) ^ 2) - τc TL a / 2)
          = -((Tg 100 a - τc TL a) / 2) := by ring
        rw [e, abs_neg, abs_le]; constructor <;> nlinarith
      · unfold hI; rw [if_pos rfl]
        have hq := qq_pos ha
        have hd : (C2D * 2 * qq a : ℤ) ≠ 0 := by
          have : (0 : ℝ) < ((C2D * 2 * qq a : ℤ) : ℝ) := by push_cast; rw [qq_cast]; unfold C2D; positivity
          exact_mod_cast this.ne'
        have q := cast_qd_err (C2N * (402 * 2 ^ 60 - TcI TL a * qq a) * 2 ^ 20) (C2D * 2 * qq a) hd _ hS
        have e : ((C2N * (402 * 2 ^ 60 - TcI TL a * qq a) * 2 ^ 20 : ℤ) : ℝ) / ((C2D * 2 * qq a : ℤ) : ℝ) / 2 ^ 80
            = CountX3.C2 * (201 / (201 ^ 2 - 4 * (a : ℝ) ^ 2) - τc TL a / 2) := by
          rw [C2_eq]; unfold τc; push_cast; rw [qq_cast]
          have : (C2D : ℝ) ≠ 0 := by unfold C2D; norm_num
          field_simp; ring
        rw [e] at q; exact q
    · have hdr : (a : ℝ) ^ 2 - (b : ℝ) ^ 2 ≠ 0 := sqdiff_ne hb1 (Ne.symm hab)
      refine ⟨(a : ℝ) * b * (τc TL a - τc TL b) / ((a : ℝ) ^ 2 - (b : ℝ) ^ 2), ?_, ?_⟩
      · rw [hH, if_neg hab, ← sub_div]
        refine abs_div_le hdr ?_
        have hd1 : 1 ≤ |(a : ℝ) ^ 2 - (b : ℝ) ^ 2| := sqdiff_ge1 hb1 (Ne.symm hab)
        have e : (a : ℝ) * b * (Tg 100 a - Tg 100 b) - (a : ℝ) * b * (τc TL a - τc TL b)
          = (a : ℝ) * b * (Tg 100 a - τc TL a) - (a : ℝ) * b * (Tg 100 b - τc TL b) := by ring
        rw [e]
        have ta := T_err I ha1 ha; have tb := T_err I hb1 hb
        have hab0 : (0 : ℝ) ≤ (a : ℝ) * b := by positivity
        have := lin_err ta.1 ta.2 tb.1 tb.2 _ _ hab0 (ab_le4 ha hb) hab0 (ab_le4 ha hb)
        have hp : (0 : ℝ) ≤ 10 ^ 4 * (2 / 2 ^ 60) := by positivity
        nlinarith
      · unfold hI; rw [if_neg hab]
        have hd : (C2D * ((a : ℤ) ^ 2 - (b : ℤ) ^ 2) : ℤ) ≠ 0 := by
          have : ((C2D * ((a : ℤ) ^ 2 - (b : ℤ) ^ 2) : ℤ) : ℝ) ≠ 0 := by
            push_cast; exact mul_ne_zero (by unfold C2D; norm_num) hdr
          exact_mod_cast this
        have q := cast_qd_err (C2N * a * b * (TcI TL a - TcI TL b) * 2 ^ 20) (C2D * ((a : ℤ) ^ 2 - (b : ℤ) ^ 2)) hd _ hS
        have e : ((C2N * a * b * (TcI TL a - TcI TL b) * 2 ^ 20 : ℤ) : ℝ) / ((C2D * ((a : ℤ) ^ 2 - (b : ℤ) ^ 2) : ℤ) : ℝ)
            / 2 ^ 80 = CountX3.C2 * ((a : ℝ) * b * (τc TL a - τc TL b) / ((a : ℝ) ^ 2 - (b : ℝ) ^ 2)) := by
          rw [C2_eq]; unfold τc; push_cast
          have : (C2D : ℝ) ≠ 0 := by unfold C2D; norm_num
          field_simp; ring
        rw [e] at q; exact q
  have e : CountX3.C2 * hH 100 a b - (hI TL a b : ℝ) / 2 ^ 80 =
      CountX3.C2 * (hH 100 a b - Hc) - ((hI TL a b : ℝ) / 2 ^ 80 - CountX3.C2 * Hc) := by ring
  rw [e]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_of_nonneg hC0]
  have := mul_le_mul C2_le hHH (abs_nonneg _) (by norm_num)
  linarith

/-- **Every entry of the integer low block within `10^-8`.** -/
theorem entry_err (I : Inputs bL aL TL) (wL : List (List ℤ)) {i j : ℕ} (hi : i < 100) (hj : j < 100) :
    |Yr (i + 1) (j + 1) + (wwI wL (i + 1) (j + 1) : ℝ) / 2 ^ 80 - (Mfun bL aL TL wL i j : ℝ) / 2 ^ 80| ≤ 1 / 10 ^ 8 := by
  have h1 := errO I (a := i + 1) (b := j + 1) (by omega) (by omega) (by omega) (by omega)
  have h2 := errG I (a := i + 1) (b := j + 1) (by omega) (by omega) (by omega) (by omega)
  have h3 := errH I (a := i + 1) (b := j + 1) (by omega) (by omega) (by omega) (by omega)
  unfold Mfun Yr
  push_cast at h1 h2 h3 ⊢
  have e : oddM aW3 bW3 (↑i + 1) (↑j + 1) - (if i = j then 4 / 5 else 0) -
      40 * bPos3 (i + 1) * bPos3 (j + 1) * gG 100 (i + 1) (j + 1) - CountX3.C2 * hH 100 (i + 1) (j + 1) +
      (wwI wL (i + 1) (j + 1) : ℝ) / 2 ^ 80 -
      ((oI bL aL (i + 1) (j + 1) : ℝ) - (gI bL TL (i + 1) (j + 1) : ℝ) - (hI TL (i + 1) (j + 1) : ℝ) +
        (wwI wL (i + 1) (j + 1) : ℝ)) / 2 ^ 80 =
      (oddM aW3 bW3 (↑i + 1) (↑j + 1) - (if i = j then 4 / 5 else 0) - (oI bL aL (i + 1) (j + 1) : ℝ) / 2 ^ 80)
      - (40 * bPos3 (i + 1) * bPos3 (j + 1) * gG 100 (i + 1) (j + 1) - (gI bL TL (i + 1) (j + 1) : ℝ) / 2 ^ 80)
      - (CountX3.C2 * hH 100 (i + 1) (j + 1) - (hI TL (i + 1) (j + 1) : ℝ) / 2 ^ 80) := by ring
  rw [e]
  have t1 := abs_sub (oddM aW3 bW3 (↑i + 1) (↑j + 1) - (if i = j then 4 / 5 else 0) - (oI bL aL (i + 1) (j + 1) : ℝ) / 2 ^ 80
      - (40 * bPos3 (i + 1) * bPos3 (j + 1) * gG 100 (i + 1) (j + 1) - (gI bL TL (i + 1) (j + 1) : ℝ) / 2 ^ 80))
    (CountX3.C2 * hH 100 (i + 1) (j + 1) - (hI TL (i + 1) (j + 1) : ℝ) / 2 ^ 80)
  have t2 := abs_sub (oddM aW3 bW3 (↑i + 1) (↑j + 1) - (if i = j then 4 / 5 else 0) - (oI bL aL (i + 1) (j + 1) : ℝ) / 2 ^ 80)
    (40 * bPos3 (i + 1) * bPos3 (j + 1) * gG 100 (i + 1) (j + 1) - (gI bL TL (i + 1) (j + 1) : ℝ) / 2 ^ 80)
  have num : (2 ^ 31 / 2 ^ 60 + 2 * (2 ^ 26 / 2 ^ 60) + 2 / 2 ^ 80 : ℝ) +
      (40 * (2 * (2 ^ 26 / 2 ^ 60) + 10 ^ 4 * (2 / 2 ^ 60) / 4) + 1 / 2 ^ 80) +
      (10 * (10 ^ 4 * (2 / 2 ^ 60)) + 1 / 2 ^ 80) ≤ 1 / 10 ^ 8 := by norm_num
  linarith

end ConnesCvS.CountX3Err
