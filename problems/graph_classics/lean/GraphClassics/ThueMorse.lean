import Mathlib.Data.Int.Basic
import Mathlib.Data.Fin.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Thue's theorems on the Thue–Morse word

The Thue–Morse word `t = 0110100110010110…` (`t 0 = 0`, `t (2n) = t n`, `t (2n + 1) = ¬ t n`) is
overlap-free: it contains no factor `axaxa` with `a` a letter (Thue 1912). Consequently it is
cube-free, and the word of its first differences `t (n + 1) - t n` is a square-free word over the
three letters `-1, 0, 1` (Thue 1906/1912).

* `GraphClassics.ThueMorse.tm_even`, `tm_odd`: the defining recursion.
* `GraphClassics.ThueMorse.no_three`: `t` has no three equal consecutive letters.
* `GraphClassics.ThueMorse.overlap_free`: no `i`, `p ≥ 1` with `t (i + k) = t (i + k + p)` for all
  `k ≤ p`.
* `GraphClassics.ThueMorse.cube_free`: no cube `xxx`.
* `GraphClassics.ThueMorse.diff_square_free`, `exists_square_free_ternary`: the difference word
  has no square `xx`, so an infinite square-free word over three letters exists.
* `GraphClassics.ThueMorse.prefix_example`, `square_control`, `overlap_control`: the first 16
  letters; `t` does contain squares (`t 1 = t 2`), so "overlap" cannot be replaced by "square";
  and the overlap predicate does hold for a constant word.

## Proof

For an overlap of even period `2q` at `i`, the letters at positions of the parity of `i` form an
overlap of period `q` (since `t (2n + r) = t n xor r`), so it suffices to exclude odd periods.
For odd `p`, every pair of consecutive letters in the window differs: a pair starting at an even
position is `01` or `10`, and a pair starting at an odd position is the shift by `±p` of one
starting at an even position. So `t` alternates on the window, and halving gives three equal
consecutive letters.
-/

namespace GraphClassics.ThueMorse

/-- Binary digit-sum parity with fuel `f` (enough when `n ≤ f`). -/
def tmF : ℕ → ℕ → Bool
  | 0, _ => false
  | f + 1, n => if n % 2 = 0 then tmF f (n / 2) else !tmF f (n / 2)

/-- The Thue–Morse word: the parity of the binary digit sum. -/
def tm (n : ℕ) : Bool := tmF n n

theorem tmF_succ : ∀ f n, n ≤ f → tmF (f + 1) n = tmF f n
  | 0, n, h => by obtain rfl : n = 0 := by omega
                  rfl
  | f + 1, n, h => by
    have e := tmF_succ f (n / 2) (by omega)
    show (if n % 2 = 0 then tmF (f + 1) (n / 2) else !tmF (f + 1) (n / 2)) = _
    rw [e]; rfl

theorem tmF_stable (n f : ℕ) (h : n ≤ f) : tmF f n = tm n := by
  induction f, h using Nat.le_induction with
  | base => rfl
  | succ f hf ih => rw [tmF_succ f n hf, ih]

theorem tm_even (n : ℕ) : tm (2 * n) = tm n := by
  rcases n with _ | n
  · rfl
  · rw [tm, show 2 * (n + 1) = (2 * n + 1) + 1 by ring, tmF]
    simp only [show (2 * n + 1 + 1) % 2 = 0 by omega, ite_true]
    rw [show (2 * n + 1 + 1) / 2 = n + 1 by omega]
    exact tmF_stable _ _ (by omega)

theorem tm_odd (n : ℕ) : tm (2 * n + 1) = !tm n := by
  rw [tm, tmF]
  split_ifs with h
  · omega
  rw [show (2 * n + 1) / 2 = n by omega, tmF_stable _ _ (by omega)]

/-- Aligned pairs `t (2m) t (2m + 1)` are `01` or `10`. -/
theorem tm_ne_succ_of_even {m : ℕ} (hm : m % 2 = 0) : tm m ≠ tm (m + 1) := by
  obtain ⟨n, rfl⟩ : ∃ n, m = 2 * n := ⟨m / 2, by omega⟩
  rw [tm_even, tm_odd]; cases tm n <;> decide

/-- No three equal consecutive letters. -/
theorem no_three (a : ℕ) : ¬ (tm a = tm (a + 1) ∧ tm (a + 1) = tm (a + 2)) := by
  rintro ⟨h1, h2⟩
  rcases Nat.mod_two_eq_zero_or_one a with h | h
  · exact tm_ne_succ_of_even h h1
  · exact tm_ne_succ_of_even (show (a + 1) % 2 = 0 by omega) h2

/-- An overlap of period `p` at `i`: `t (i + k) = t (i + k + p)` for `k ≤ p`. -/
def Overlap (w : ℕ → Bool) (i p : ℕ) : Prop := 1 ≤ p ∧ ∀ k ≤ p, w (i + k) = w (i + k + p)

theorem tm_par (a r : ℕ) (hr : r < 2) : tm (2 * a + r) = (tm a ^^ decide (r = 1)) := by
  rcases (show r = 0 ∨ r = 1 by omega) with rfl | rfl
  · simp [tm_even]
  · simp [tm_odd]

/-- Halving an overlap of even period. -/
theorem overlap_half {i q : ℕ} (h : Overlap tm i (2 * q)) : Overlap tm (i / 2) q := by
  obtain ⟨hp, h⟩ := h
  refine ⟨by omega, fun l hl => ?_⟩
  have e := h (2 * l) (by omega)
  have e1 : i + 2 * l = 2 * (i / 2 + l) + i % 2 := by omega
  have e2 : i + 2 * l + 2 * q = 2 * (i / 2 + l + q) + i % 2 := by omega
  rw [e2, e1, tm_par _ _ (Nat.mod_lt _ (by norm_num)), tm_par _ _ (Nat.mod_lt _ (by norm_num))] at e
  cases h1 : tm (i / 2 + l) <;> cases h2 : tm (i / 2 + l + q) <;> simp_all

/-- Odd periods are impossible. -/
theorem not_overlap_odd {i p : ℕ} (hp : p % 2 = 1) : ¬ Overlap tm i p := by
  rintro ⟨-, h⟩
  -- every consecutive pair in the window differs
  have alt : ∀ m, i ≤ m → m + 1 ≤ i + 2 * p → tm m ≠ tm (m + 1) := by
    intro m hm1 hm2
    rcases Nat.mod_two_eq_zero_or_one m with he | ho
    · exact tm_ne_succ_of_even he
    · by_cases hlo : m + 1 ≤ i + p
      · have a1 := h (m - i) (by omega)
        have a2 := h (m + 1 - i) (by omega)
        rw [show i + (m - i) = m by omega] at a1
        rw [show i + (m + 1 - i) = m + 1 by omega,
          show m + 1 + p = m + p + 1 by omega] at a2
        rw [a1, a2]; exact tm_ne_succ_of_even (by omega)
      · have a1 := h (m - p - i) (by omega)
        have a2 := h (m + 1 - p - i) (by omega)
        rw [show i + (m - p - i) = m - p by omega, show m - p + p = m by omega] at a1
        rw [show i + (m + 1 - p - i) = m - p + 1 by omega,
          show m - p + 1 + p = m + 1 by omega] at a2
        rw [← a1, ← a2]; exact tm_ne_succ_of_even (by omega)
  have two : ∀ m, i ≤ m → m + 2 ≤ i + 2 * p → tm m = tm (m + 2) := by
    intro m hm1 hm2
    have x := alt m hm1 (by omega); have y := alt (m + 1) (by omega) (by omega)
    revert x y; cases tm m <;> cases tm (m + 1) <;> cases tm (m + 2) <;> simp
  set a := (i + 1) / 2
  have ha1 : i ≤ 2 * a := by omega
  have ha2 : 2 * a + 4 ≤ i + 2 * p := by
    have : 3 ≤ p := by
      rcases Nat.lt_or_ge p 3 with h3 | h3
      · -- p = 1: three equal letters
        exfalso
        have hp1 : p = 1 := by omega
        subst hp1
        have b1 := h 0 (by omega); have b2 := h 1 (by omega)
        exact no_three i ⟨by simpa using b1, by simpa [show i + 1 + 1 = i + 2 by omega] using b2⟩
      · exact h3
    omega
  have c1 := two (2 * a) ha1 (by omega)
  have c2 := two (2 * a + 2) (by omega) ha2
  rw [tm_even, show 2 * a + 2 = 2 * (a + 1) by ring, tm_even] at c1
  rw [show 2 * a + 2 = 2 * (a + 1) by ring, tm_even, show 2 * (a + 1) + 2 = 2 * (a + 2) by ring,
    tm_even] at c2
  exact no_three a ⟨c1, c2⟩

/-- **Thue (1912).** The Thue–Morse word is overlap-free. -/
theorem overlap_free (i p : ℕ) : ¬ Overlap tm i p := by
  induction p using Nat.strong_induction_on generalizing i with
  | _ p ih =>
    intro h
    rcases Nat.mod_two_eq_zero_or_one p with he | ho
    · obtain ⟨q, rfl⟩ : ∃ q, p = 2 * q := ⟨p / 2, by omega⟩
      have hq := h.1
      exact ih q (by omega) (i / 2) (overlap_half h)
    · exact not_overlap_odd ho h

/-- The Thue–Morse word is cube-free. -/
theorem cube_free (i p : ℕ) (hp : 1 ≤ p) : ¬ ∀ k < 2 * p, tm (i + k) = tm (i + k + p) :=
  fun h => overlap_free i p ⟨hp, fun k hk => h k (by omega)⟩

/-- The difference word `t (n + 1) - t n ∈ {-1, 0, 1}`. -/
def diff (n : ℕ) : ℤ := ((tm (n + 1)).toNat : ℤ) - (tm n).toNat

/-- **Thue.** The difference word of the Thue–Morse word is square-free. -/
theorem diff_square_free (i p : ℕ) (hp : 1 ≤ p) : ¬ ∀ k < p, diff (i + k) = diff (i + k + p) := by
  intro h
  set d : ℕ → ℤ := fun k => ((tm (i + k)).toNat : ℤ) - (tm (i + k + p)).toNat
  have hd : ∀ k ≤ p, d k = d 0 := by
    intro k hk
    induction k with
    | zero => rfl
    | succ k ih =>
      have e := h k (by omega)
      simp only [diff] at e
      rw [← ih (by omega)]
      simp only [d, show i + (k + 1) = i + k + 1 by omega, show i + k + 1 + p = i + k + p + 1 by omega]
      linarith
  have hb : ∀ b : Bool, (b.toNat : ℤ) = 0 ∨ (b.toNat : ℤ) = 1 := by decide
  apply overlap_free i p ⟨hp, fun k hk => ?_⟩
  -- `d 0 = 0`, otherwise `t (i + p)` would take both values
  have h0 : d 0 = 0 := by
    have e1 := hd p le_rfl
    simp only [d, add_zero] at e1 ⊢
    rcases hb (tm i) with a | a <;> rcases hb (tm (i + p)) with b | b <;>
      rcases hb (tm (i + p + p)) with c | c <;> simp only [a, b, c] at e1 ⊢ <;> omega
  have := hd k hk
  rw [h0] at this
  simp only [d] at this
  cases h1 : tm (i + k) <;> cases h2 : tm (i + k + p) <;> simp_all

/-- An infinite square-free word over three letters. -/
theorem exists_square_free_ternary :
    ∃ w : ℕ → Fin 3, ∀ i p, 1 ≤ p → ¬ ∀ k < p, w (i + k) = w (i + k + p) := by
  refine ⟨fun n => ⟨(diff n + 1).toNat, ?_⟩, fun i p hp h => diff_square_free i p hp fun k hk => ?_⟩
  · simp only [diff]; cases tm (n + 1) <;> cases tm n <;> decide
  · have e := congrArg Fin.val (h k hk)
    simp only at e
    have r : ∀ n, 0 ≤ diff n + 1 := fun n => by
      simp only [diff]; cases tm (n + 1) <;> cases tm n <;> decide
    have := Int.toNat_of_nonneg (r (i + k)); have := Int.toNat_of_nonneg (r (i + k + p))
    omega

/-- Non-vacuity: the first sixteen letters are `0110100110010110`. -/
theorem prefix_example :
    (List.range 16).map tm = [false, true, true, false, true, false, false, true,
      true, false, false, true, false, true, true, false] := by
  decide

/-- Control: `t` contains squares (`t 1 t 2 = 11`), so overlap-freeness is the sharp notion. -/
theorem square_control : ∀ k < 1, tm (1 + k) = tm (1 + k + 1) := by decide

/-- Control: the overlap predicate is satisfiable; the constant word has an overlap. -/
theorem overlap_control : Overlap (fun _ => false) 0 1 := ⟨le_rfl, fun _ _ => rfl⟩

end GraphClassics.ThueMorse
