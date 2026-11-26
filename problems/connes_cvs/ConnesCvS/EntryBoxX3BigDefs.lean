import ConnesCvS.EntryBoxX3G
import ConnesCvS.WeilCvSX3

/-!
# Lean rung XL-3, part 3: `b_n` and `a_n` of the x = 3 matrix as rational intervals, `n ≤ 100`

From `WeilCvSX3`: `bclosed3_off` at `(0, m)` reads `2/log 3 · (−1)^m · Bclosed3 0 m = P2 bPos3 0 m = 2 b_m / m`, so

    b_m = m (−1)^m / 4 · (4/log 3 · Bclosed3 0 m),     a_n = (1/2) (4/log 3 · Bclosed3 n n) − b_n / n   (`aW3`, n ≥ 1),

and both entries are enclosed by `EntryBoxX3G.bre3G_mem`. The five frequency tables stay parameters here (any tables
that are right at `0, n, m`); `EntryBoxX3BigBox` plugs in the merged tables of `EntryFreqX3BigTab`.

* `bIB m`, `aIB n`: the intervals; `bPos3_mem_bIB`, `aW3_mem_aIB`: membership for `1 ≤ n ≤ 100`, given the decidable
  side conditions `sideOK3 0 n` (and `sideOK3 n n` for `a`).
-/

open Real Set LeanCert.Core LeanCert.Core.IntervalRat

namespace ConnesCvS.EntryBoxX3Big

open EntryFreq EntryFreqX3 EntryClosedX3 EntryBoxX3 EntryBoxX3G WeilCvS WeilCvSX3

variable (ER1 ER2 ER3 ES EC : ℕ → IntervalRat)

/-- `4/log 3 · Bclosed3 n m` with the tables to `k = 100`. -/
def BreB (n m : ℕ) : IntervalRat := BreIG ER1 ER2 ER3 ES EC n m

/-- `b_m = m (−1)^m / 4 · (4/log 3 · Bclosed3 0 m)`. -/
def bIB (m : ℕ) : IntervalRat := scale ((m : ℚ) * (-1) ^ m / 4) (BreB ER1 ER2 ER3 ES EC 0 m)

/-- `a_n = (1/2) (4/log 3 · Bclosed3 n n) − b_n / n`. -/
def aIB (n : ℕ) : IntervalRat := sub (scale (1 / 2) (BreB ER1 ER2 ER3 ES EC n n)) (scale (1 / (n : ℚ)) (bIB ER1 ER2 ER3 ES EC n))

variable {ER1 ER2 ER3 ES EC}

lemma breB_mem (hT : ∀ k ≤ 100, TabOK ER1 ER2 ER3 ES EC k) {n m : ℕ} (hn : n ≤ 100) (hm : m ≤ 100)
    (h : sideOK3 n m = true) : 4 / Real.log 3 * Bclosed3 n m ∈ BreB ER1 ER2 ER3 ES EC n m :=
  bre3G_mem (hT 0 (by norm_num)) (hT n hn) (hT m hm) h

/-- `b_m` from the `(0, m)` entry. -/
lemma bPos3_eq {m : ℕ} (h1 : 1 ≤ m) :
    bPos3 m = (m : ℝ) * (-1) ^ m / 4 * (4 / Real.log 3 * Bclosed3 0 m) := by
  have h := bclosed3_off (n := 0) (m := m) (by omega)
  simp only [P2, bPos3_zero, zero_add, Nat.cast_zero, zero_sub] at h
  have hm : (m : ℝ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
  have hL : Real.log 3 ≠ 0 := log3_pos.ne'
  have e : (-bPos3 m) / -(m : ℝ) + bPos3 m / m = 2 * bPos3 m / m := by field_simp; ring
  rw [e] at h
  have hs : ((-1 : ℝ) ^ m) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  field_simp at h ⊢
  nlinarith [h, hs]

theorem bPos3_mem_bIB (hT : ∀ k ≤ 100, TabOK ER1 ER2 ER3 ES EC k) {m : ℕ} (h1 : 1 ≤ m) (hm : m ≤ 100) (h : sideOK3 0 m = true) : bPos3 m ∈ bIB ER1 ER2 ER3 ES EC m := by
  have := mem_scale ((m : ℚ) * (-1) ^ m / 4) (breB_mem hT (by norm_num) hm h)
  rw [bPos3_eq h1]; push_cast at this ⊢; exact this

/-- `a_n` for `n ≥ 1`, from `aW3`. -/
lemma aW3_eq {n : ℕ} (h1 : 1 ≤ n) :
    aW3 n = 1 / 2 * (4 / Real.log 3 * Bclosed3 n n) - 1 / (n : ℝ) * bPos3 n := by
  have hn : (n : ℤ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  simp only [aW3, hn, ite_false, Int.natAbs_natCast]
  ring

theorem aW3_mem_aIB (hT : ∀ k ≤ 100, TabOK ER1 ER2 ER3 ES EC k) {n : ℕ} (h1 : 1 ≤ n) (hn : n ≤ 100) (h0 : sideOK3 0 n = true) (hd : sideOK3 n n = true) :
    aW3 n ∈ aIB ER1 ER2 ER3 ES EC n := by
  have hb := mem_scale (1 / (n : ℚ)) (bPos3_mem_bIB hT h1 hn h0)
  have ha := mem_scale (1 / 2 : ℚ) (breB_mem hT hn hn hd)
  have := mem_sub ha hb
  rw [aW3_eq h1]; push_cast at this ⊢; exact this

end ConnesCvS.EntryBoxX3Big
