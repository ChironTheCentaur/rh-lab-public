import Mathlib

/-!
# Chain step L2c, part a: positivity of an integer polynomial on `[-1, 1]` by a kernel-checked dyadic cover

`p` is a list of integer coefficients (lowest degree first). `[-1, 1]` is cut into `B = 2^k` pieces
`[(a - 1)/B, (a + 1)/B]`, `a = -B + 1 + 2j`. On each piece the polynomial is rewritten as `Q(s) = B^d p((a + s)/B)`,
`s ∈ [-1, 1]`, with integer coefficients (`hshift`), and positivity is read off `Q_0 > Σ_{i ≥ 1} |Q_i|`. All of it is a
`Bool` computation on `ℤ` checked by `decide` (no `native_decide`); `posOn_of_check` turns it into
`∀ w ∈ [-1, 1], 0 < p(w)`.
-/

open Finset

namespace ConnesCvS.PolyPos

/-- Evaluation, lowest degree first (Horner). -/
def evalL : List ℤ → ℝ → ℝ
  | [], _ => 0
  | c :: p, x => c + x * evalL p x

def addL : List ℤ → List ℤ → List ℤ
  | [], q => q
  | p, [] => p
  | a :: p, b :: q => (a + b) :: addL p q

lemma evalL_addL (p q : List ℤ) (x : ℝ) : evalL (addL p q) x = evalL p x + evalL q x := by
  induction p generalizing q with
  | nil => simp [addL, evalL]
  | cons a p ih =>
    cases q with
    | nil => simp [addL, evalL]
    | cons b q => simp only [addL, evalL, ih]; push_cast; ring

/-- `(a + s) · p(s)`. -/
def mulLin (a : ℤ) (p : List ℤ) : List ℤ := addL (p.map (a * ·)) (0 :: p)

lemma evalL_map_mul (a : ℤ) (p : List ℤ) (x : ℝ) : evalL (p.map (a * ·)) x = a * evalL p x := by
  induction p with
  | nil => simp [evalL]
  | cons c p ih => simp only [List.map_cons, evalL, ih]; push_cast; ring

lemma evalL_mulLin (a : ℤ) (p : List ℤ) (x : ℝ) : evalL (mulLin a p) x = (a + x) * evalL p x := by
  simp only [mulLin, evalL_addL, evalL_map_mul, evalL]; push_cast; ring

/-- `Q(s) = B^(len p - 1) p((a + s)/B)` with integer coefficients. -/
def hshift (a B : ℤ) : List ℤ → List ℤ
  | [] => []
  | c :: p => addL [c * B ^ p.length] (mulLin a (hshift a B p))

lemma evalL_hshift (a B : ℤ) (hB : (B : ℝ) ≠ 0) (p : List ℤ) (s : ℝ) :
    evalL (hshift a B p) s = (B : ℝ) ^ (p.length - 1) * evalL p ((a + s) / B) := by
  induction p with
  | nil => simp [hshift, evalL]
  | cons c p ih =>
    simp only [hshift, evalL_addL, evalL_mulLin, ih, evalL, List.length_cons, Nat.add_sub_cancel]
    push_cast
    rcases p with _ | ⟨d, q⟩
    · simp [evalL]
    · simp only [List.length_cons, Nat.add_sub_cancel]
      rw [pow_succ]
      field_simp
      ring

/-- `Σ |c_i|`. -/
def sumAbs : List ℤ → ℤ
  | [] => 0
  | c :: p => |c| + sumAbs p

lemma abs_evalL_le (p : List ℤ) {x : ℝ} (hx : |x| ≤ 1) : |evalL p x| ≤ sumAbs p := by
  induction p with
  | nil => simp [evalL, sumAbs]
  | cons c p ih =>
    simp only [evalL, sumAbs]; push_cast
    calc |(c : ℝ) + x * evalL p x| ≤ |(c : ℝ)| + |x| * |evalL p x| := by
          rw [← abs_mul]; exact abs_add_le _ _
      _ ≤ |(c : ℝ)| + 1 * sumAbs p := by
          gcongr
      _ = _ := by ring

/-- `Q_0 > Σ_{i ≥ 1} |Q_i|`. -/
def headDom : List ℤ → Bool
  | [] => false
  | c :: p => decide (sumAbs p < c)

lemma pos_of_headDom {q : List ℤ} (h : headDom q = true) {s : ℝ} (hs : |s| ≤ 1) : 0 < evalL q s := by
  cases q with
  | nil => simp [headDom] at h
  | cons c p =>
    simp only [headDom, decide_eq_true_eq] at h
    have h1 := abs_evalL_le p hs
    have h2 : |s * evalL p s| ≤ sumAbs p := by
      rw [abs_mul]; calc |s| * |evalL p s| ≤ 1 * sumAbs p := mul_le_mul hs h1 (abs_nonneg _) zero_le_one
        _ = _ := one_mul _
    have h3 : ((sumAbs p : ℤ) : ℝ) < c := by exact_mod_cast h
    simp only [evalL]
    linarith [neg_abs_le (s * evalL p s)]

/-- The cover check at depth `k`: every piece `a = -2^k + 1 + 2j`, `j < 2^k`, passes `headDom`. -/
def check (k : ℕ) (p : List ℤ) : Bool :=
  (List.range (2 ^ k)).all fun j => headDom (hshift (-(2 ^ k : ℤ) + 1 + 2 * j) (2 ^ k) p)

lemma posOn_of_check {k : ℕ} {p : List ℤ} (h : check k p = true) {w : ℝ} (hw : w ∈ Set.Icc (-1 : ℝ) 1) :
    0 < evalL p w := by
  set B : ℕ := 2 ^ k with hBdef
  have hBpos : (0 : ℝ) < B := by positivity
  have hB1 : (1 : ℝ) ≤ B := by exact_mod_cast Nat.one_le_two_pow
  -- the piece containing w
  set j : ℕ := min (⌊((B : ℝ) * w + B) / 2⌋.toNat) (B - 1) with hj
  have hjB : j < B := by
    have : 0 < B := by positivity
    omega
  have hfl0 : (0 : ℝ) ≤ ((B : ℝ) * w + B) / 2 := by nlinarith [hw.1]
  have hflB : ((B : ℝ) * w + B) / 2 ≤ B := by nlinarith [hw.2]
  set a : ℤ := -(B : ℤ) + 1 + 2 * j
  have hs : |(B : ℝ) * w - a| ≤ 1 := by
    have hfl := Int.floor_le (((B : ℝ) * w + B) / 2)
    have hfl' := Int.lt_floor_add_one (((B : ℝ) * w + B) / 2)
    have hnn : 0 ≤ ⌊((B : ℝ) * w + B) / 2⌋ := Int.floor_nonneg.mpr hfl0
    have htn : ((⌊((B : ℝ) * w + B) / 2⌋.toNat : ℤ) : ℝ) = ⌊((B : ℝ) * w + B) / 2⌋ := by
      rw [Int.toNat_of_nonneg hnn]
    simp only [a]; push_cast
    rw [abs_le]; constructor
    · -- lower: B w - a ≥ -1
      rcases le_total (⌊((B : ℝ) * w + B) / 2⌋.toNat) (B - 1) with hle | hle
      · have : (j : ℝ) = ((⌊((B : ℝ) * w + B) / 2⌋.toNat : ℤ) : ℝ) := by
          simp only [hj, min_eq_left hle]; push_cast; rfl
        rw [this, htn]; linarith
      · have : (j : ℝ) = ((B - 1 : ℕ) : ℝ) := by simp only [hj, min_eq_right hle]
        have h2 : (B - 1 : ℕ) ≤ ⌊((B : ℝ) * w + B) / 2⌋.toNat := hle
        have h3 : ((B - 1 : ℕ) : ℝ) ≤ ((⌊((B : ℝ) * w + B) / 2⌋.toNat : ℤ) : ℝ) := by exact_mod_cast h2
        rw [htn] at h3; rw [this]; linarith
    · rcases le_total (⌊((B : ℝ) * w + B) / 2⌋.toNat) (B - 1) with hle | hle
      · have : (j : ℝ) = ((⌊((B : ℝ) * w + B) / 2⌋.toNat : ℤ) : ℝ) := by
          simp only [hj, min_eq_left hle]; push_cast; rfl
        rw [this, htn]; linarith
      · have : (j : ℝ) = ((B - 1 : ℕ) : ℝ) := by simp only [hj, min_eq_right hle]
        rw [this, Nat.cast_sub (by omega)]; push_cast; linarith [hw.2]
  have hc : headDom (hshift a (2 ^ k) p) = true := by
    have := (List.all_eq_true.mp h) j (List.mem_range.mpr hjB)
    simpa [a, hBdef] using this
  have hpos := pos_of_headDom hc hs
  have hB' : ((2 ^ k : ℤ) : ℝ) = B := by simp [hBdef]
  rw [evalL_hshift _ _ (by rw [hB']; exact hBpos.ne'), hB'] at hpos
  have : ((a : ℝ) + ((B : ℝ) * w - a)) / B = w := by field_simp; ring
  rw [this] at hpos
  exact pos_of_mul_pos_right hpos (by positivity)

/-- Satisfiability witness: `2 + w` is positive on `[-1, 1]` (depth 1). -/
example : check 1 [2, 1] = true := by decide

end ConnesCvS.PolyPos
