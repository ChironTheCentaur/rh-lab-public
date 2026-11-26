import ConnesCvS.EntryBoxX3BigChk1
import ConnesCvS.EntryBoxX3BigChk2
import ConnesCvS.EntryBoxX3BigChk3
import ConnesCvS.EntryBoxX3BigChk4

/-!
# Lean rung XL-3: every `a_n`, `b_n` of Connes's x = 3 matrix, `1 ≤ n ≤ 100`, in a rational box

No hypothesis.

| Lean name | statement |
|---|---|
| **`bW3_box`** | `|b_n − bc n / 2^SB| ≤ 2^DB / 2^SB` for `1 ≤ n ≤ 100` (`b_n = bPos3 n = bW3 n`) |
| **`aW3_box`** | `|a_n − ac n / 2^SB| ≤ 2^DA / 2^SB` for `1 ≤ n ≤ 100` (`a_n = aW3 n`) |

Chain: `EntryFreqX3W*` (R_1, R_2, R_3 at `c_k`, `k = 21..100`) + `EntryFreqX3Tab` (`k ≤ 20`) → `EntryFreqX3BigTab.tabOK`
→ `EntryBoxX3G.bre3G_mem` (the X3-2 entry enclosure, tables as parameters) at `(0, n)` and `(n, n)` →
`EntryBoxX3BigDefs` (`b_n` from `bclosed3_off` at `(0, n)`, `a_n` from `aW3`) → boxes (`EntryBoxX3BigBox`), checked
in the kernel by `EntryBoxX3BigChk*`. Radii and widths: controls/gen_entry_box_x3_big.json.
-/

namespace ConnesCvS.EntryBoxX3Big

open WeilCvSX3

lemma bOK_all {n : ℕ} (h1 : 1 ≤ n) (hn : n ≤ 100) : bOK n = true := by
  rcases (show n < 11 ∨ (11 ≤ n ∧ n < 21) ∨ (21 ≤ n ∧ n < 31) ∨ (31 ≤ n ∧ n < 41) ∨ (41 ≤ n ∧ n < 51) ∨
      (51 ≤ n ∧ n < 61) ∨ (61 ≤ n ∧ n < 71) ∨ (71 ≤ n ∧ n < 81) ∨ (81 ≤ n ∧ n < 91) ∨ 91 ≤ n by omega) with
    h | ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ | h
  · exact ok_of_chunk chkb_1 h1 (by omega)
  · exact ok_of_chunk chkb_11 h (by omega)
  · exact ok_of_chunk chkb_21 h (by omega)
  · exact ok_of_chunk chkb_31 h (by omega)
  · exact ok_of_chunk chkb_41 h (by omega)
  · exact ok_of_chunk chkb_51 h (by omega)
  · exact ok_of_chunk chkb_61 h (by omega)
  · exact ok_of_chunk chkb_71 h (by omega)
  · exact ok_of_chunk chkb_81 h (by omega)
  · exact ok_of_chunk chkb_91 h (by omega)

lemma aOK_all {n : ℕ} (h1 : 1 ≤ n) (hn : n ≤ 100) : aOK n = true := by
  rcases (show n < 11 ∨ (11 ≤ n ∧ n < 21) ∨ (21 ≤ n ∧ n < 31) ∨ (31 ≤ n ∧ n < 41) ∨ (41 ≤ n ∧ n < 51) ∨
      (51 ≤ n ∧ n < 61) ∨ (61 ≤ n ∧ n < 71) ∨ (71 ≤ n ∧ n < 81) ∨ (81 ≤ n ∧ n < 91) ∨ 91 ≤ n by omega) with
    h | ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ | h
  · exact ok_of_chunk chka_1 h1 (by omega)
  · exact ok_of_chunk chka_11 h (by omega)
  · exact ok_of_chunk chka_21 h (by omega)
  · exact ok_of_chunk chka_31 h (by omega)
  · exact ok_of_chunk chka_41 h (by omega)
  · exact ok_of_chunk chka_51 h (by omega)
  · exact ok_of_chunk chka_61 h (by omega)
  · exact ok_of_chunk chka_71 h (by omega)
  · exact ok_of_chunk chka_81 h (by omega)
  · exact ok_of_chunk chka_91 h (by omega)

/-- **Every `b_n`, `1 ≤ n ≤ 100`, of Connes's x = 3 matrix in its box.** -/
theorem bW3_box {n : ℕ} (h1 : 1 ≤ n) (hn : n ≤ 100) :
    |bW3 n - bc n / ((2 ^ SB : ℕ) : ℝ)| ≤ ((2 ^ DB : ℕ) : ℝ) / ((2 ^ SB : ℕ) : ℝ) := by
  rw [bW3_nat]; exact b_box h1 hn (bOK_all h1 hn)

/-- **Every `a_n`, `1 ≤ n ≤ 100`, of Connes's x = 3 matrix in its box.** -/
theorem aW3_box {n : ℕ} (h1 : 1 ≤ n) (hn : n ≤ 100) :
    |aW3 n - ac n / ((2 ^ SB : ℕ) : ℝ)| ≤ ((2 ^ DA : ℕ) : ℝ) / ((2 ^ SB : ℕ) : ℝ) :=
  a_box h1 hn (aOK_all h1 hn)

end ConnesCvS.EntryBoxX3Big
