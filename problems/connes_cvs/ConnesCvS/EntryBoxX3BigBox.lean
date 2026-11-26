import ConnesCvS.EntryBoxX3BigData
import ConnesCvS.EntryFreqX3BigTab

/-!
# Lean rung XL-3, part 4: the `b_n`, `a_n` boxes around the generated centres

`bM / 2^SB`, `aM / 2^SB` (`EntryBoxX3BigData`, generated from Lean's own evaluation of `bIB`, `aIB`) are the centres.
`bOK n` / `aOK n` (side conditions + interval ⊆ box, with the merged tables of `EntryFreqX3BigTab`) are decidable;
`b_box`, `a_box` turn them into `|b_n − bM_n/2^SB| ≤ 2^DB/2^SB`, `|a_n − aM_n/2^SB| ≤ 2^DA/2^SB`. The kernel checks are
`EntryBoxX3BigChk*`.
-/

open Real Set LeanCert.Core LeanCert.Core.IntervalRat

namespace ConnesCvS.EntryBoxX3Big

open EntryFreq EntryClosedX3 EntryBoxX3 EntryBoxX3G EntryFreqX3Big WeilCvSX3

/-- The centre of the `b_n` box, scale `2^SB`. -/
def bc (n : ℕ) : ℤ := bM.getD (n - 1) 0

/-- The centre of the `a_n` box, scale `2^SB`. -/
def ac (n : ℕ) : ℤ := aM.getD (n - 1) 0

/-- The box `c / 2^SB ± 2^D / 2^SB`. -/
def boxIB (c : ℤ) (D : ℕ) : IntervalRat :=
  mkI ((c : ℚ) / (2 ^ SB : ℕ) - (2 ^ D : ℕ) / (2 ^ SB : ℕ)) ((c : ℚ) / (2 ^ SB : ℕ) + (2 ^ D : ℕ) / (2 ^ SB : ℕ))

def bOK (n : ℕ) : Bool := sideOK3 0 n && subI (bIB FR1 FR2 FR3 FS FC n) (boxIB (bc n) DB)

def aOK (n : ℕ) : Bool := sideOK3 0 n && sideOK3 n n && subI (aIB FR1 FR2 FR3 FS FC n) (boxIB (ac n) DA)

lemma abs_le_of_box {x : ℝ} {c : ℤ} {D : ℕ} (h : x ∈ boxIB c D) :
    |x - c / ((2 ^ SB : ℕ) : ℝ)| ≤ ((2 ^ D : ℕ) : ℝ) / ((2 ^ SB : ℕ) : ℝ) := by
  rw [mem_def] at h
  simp only [boxIB, mkI] at h
  split_ifs at h with hle
  · push_cast at h ⊢
    rw [abs_le]; constructor <;> linarith [h.1, h.2]
  · exfalso; exact hle (by
      have : (0 : ℚ) ≤ ((2 ^ D : ℕ) : ℚ) / ((2 ^ SB : ℕ) : ℚ) := by positivity
      linarith)

/-- **`b_n` in its box**, from the decidable `bOK n`. -/
theorem b_box {n : ℕ} (h1 : 1 ≤ n) (hn : n ≤ 100) (h : bOK n = true) :
    |bPos3 n - bc n / ((2 ^ SB : ℕ) : ℝ)| ≤ ((2 ^ DB : ℕ) : ℝ) / ((2 ^ SB : ℕ) : ℝ) := by
  simp only [bOK, Bool.and_eq_true] at h
  exact abs_le_of_box (mem_of_subI h.2 (bPos3_mem_bIB (fun k hk => tabOK hk) h1 hn h.1))

/-- **`a_n` in its box**, from the decidable `aOK n`. -/
theorem a_box {n : ℕ} (h1 : 1 ≤ n) (hn : n ≤ 100) (h : aOK n = true) :
    |aW3 n - ac n / ((2 ^ SB : ℕ) : ℝ)| ≤ ((2 ^ DA : ℕ) : ℝ) / ((2 ^ SB : ℕ) : ℝ) := by
  simp only [aOK, Bool.and_eq_true] at h
  exact abs_le_of_box (mem_of_subI h.2 (aW3_mem_aIB (fun k hk => tabOK hk) h1 hn h.1.1 h.1.2))

lemma ok_of_chunk {f : ℕ → Bool} {lo len n : ℕ} (h : (List.range' lo len).all f = true) (h1 : lo ≤ n)
    (h2 : n < lo + len) : f n = true := by
  rw [List.all_eq_true] at h; exact h n (List.mem_range'_1.mpr ⟨h1, h2⟩)

end ConnesCvS.EntryBoxX3Big
