import ConnesCvS.CertTools

/-!
# Connes x = 3, rung XL-6 part c (definitions): the integer low-block matrix and a row-wise certificate check

Scale `2^80`. Inputs: the XL-3 box centres `bM`, `aM` (scale `2^60`, passed as lists), the `T(j)` centres `TcL`
(scale `2^60`), the four vectors `wI` (scale `2^40`). `Mfun i j` (0-based) is the integer `2^80 Y_{i+1,j+1}` rounded
by floor division, where `Y = Yr + Σ_r w_r w_rᵀ` (`CountX3.Yr`). `certOKf` is `CertTools.certOKr` with the
`L D Lᵀ` entry computed by one pass over two rows (`dot3`) instead of `n` list lookups.
-/

open Finset

namespace ConnesCvS.CountX3Defs

open PsdCert CertTools

/-- `Σ_k a_k b_k c_k` over three lists (stops at the shortest). -/
def dot3 : List ℤ → List ℤ → List ℤ → ℤ
  | a :: as, b :: bs, c :: cs => a * b * c + dot3 as bs cs
  | _, _, _ => 0

lemma dot3_eq (l1 l2 l3 : List ℤ) (n : ℕ) (hn : l1.length ≤ n) :
    dot3 l1 l2 l3 = ∑ k ∈ range n, l1.getD k 0 * l2.getD k 0 * l3.getD k 0 := by
  induction l1 generalizing l2 l3 n with
  | nil => simp [dot3]
  | cons a as ih =>
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by simp at hn; omega⟩
    rw [sum_range_succ']
    cases l2 with
    | nil => simp [dot3]
    | cons b bs =>
      cases l3 with
      | nil => simp [dot3]
      | cons c cs =>
        simp only [dot3, List.getD_cons_succ, List.getD_cons_zero]
        rw [ih bs cs n (by simp at hn; omega)]
        ring

/-- `k` signed entries of `B` bits each, packed little-endian into one natural number with offset `2^(B−1)`. -/
def unpack (B : ℕ) : ℕ → ℕ → List ℤ
  | _, 0 => []
  | x, k + 1 => (((x % 2 ^ B : ℕ) : ℤ) - 2 ^ (B - 1)) :: unpack B (x / 2 ^ B) k

/-- Floor division by a nonzero integer of either sign. -/
def qd (a d : ℤ) : ℤ := if 0 < d then a / d else (-a) / (-d)

lemma ediv_bounds (a e : ℤ) (he : 0 < e) :
    (a : ℝ) / e - 1 < ((a / e : ℤ) : ℝ) ∧ ((a / e : ℤ) : ℝ) ≤ (a : ℝ) / e := by
  have he' : (0 : ℝ) < e := by exact_mod_cast he
  have c1 : ((a / e : ℤ) : ℝ) * e ≤ a := by exact_mod_cast Int.ediv_mul_le a he.ne'
  have c2 : (a : ℝ) < (((a / e : ℤ) : ℝ) + 1) * e := by exact_mod_cast Int.lt_ediv_add_one_mul_self a he
  constructor
  · rw [div_sub_one he'.ne', div_lt_iff₀ he']; linarith
  · rw [le_div_iff₀ he']; exact c1

lemma qd_bounds (a d : ℤ) (hd : d ≠ 0) :
    (a : ℝ) / d - 1 < (qd a d : ℝ) ∧ (qd a d : ℝ) ≤ (a : ℝ) / d := by
  unfold qd
  split_ifs with h
  · exact ediv_bounds a d h
  · have h' : 0 < -d := by omega
    have q : (a : ℝ) / d = ((-a : ℤ) : ℝ) / ((-d : ℤ) : ℝ) := by push_cast; rw [neg_div_neg_eq]
    rw [q]; exact ediv_bounds (-a) (-d) h'

lemma abs_qd (a d : ℤ) (hd : d ≠ 0) : |(qd a d : ℝ) - (a : ℝ) / d| ≤ 1 := by
  obtain ⟨h1, h2⟩ := qd_bounds a d hd
  rw [abs_le]; constructor <;> linarith

/-- The `T(j)` sums at scale `2^60`, rounded down termwise: `Σ_{t<2j} ⌊2^60/(t + 101 − j)⌋`. -/
def Tn (j : ℕ) : ℤ := lsum (2 * j) fun t => (2 ^ 60 : ℤ) / ((t : ℤ) + 101 - j)

/-- `q_j = 201² − 4 j²`. -/
def qq (j : ℕ) : ℤ := 201 ^ 2 - 4 * (j : ℤ) ^ 2

/-- `C2 = C2N/C2D = (400/7)(4061/10000)²`. -/
def C2N : ℤ := 4 * 4061 ^ 2
def C2D : ℤ := 7 * 10 ^ 6

section
variable (bL aL TL : List ℤ) (wL : List (List ℤ))

/-- Centres by 1-based index. -/
def bcI (n : ℕ) : ℤ := bL.getD (n - 1) 0
def acI (n : ℕ) : ℤ := aL.getD (n - 1) 0
def TcI (n : ℕ) : ℤ := TL.getD (n - 1) 0

/-- `2^80 (O_ab − ν[a=b])`. -/
def oI (a b : ℕ) : ℤ :=
  if a = b then qd ((acI aL a * a - bcI bL a) * 2 ^ 20) a - qd (4 * 2 ^ 80) 5
  else qd ((2 * a * bcI bL b - 2 * b * bcI bL a) * 2 ^ 20) ((b : ℤ) ^ 2 - (a : ℤ) ^ 2)

/-- `2^80 · 40 b_a b_b gG_ab`. -/
def gI (a b : ℕ) : ℤ :=
  if a = b then qd (40 * bcI bL a * bcI bL a * (TcI TL a * qq a + 402 * 2 ^ 60)) (2 ^ 100 * 2 * qq a)
  else qd (40 * bcI bL a * bcI bL b * ((a : ℤ) ^ 2 * TcI TL a - (b : ℤ) ^ 2 * TcI TL b))
    (2 ^ 100 * ((a : ℤ) ^ 2 - (b : ℤ) ^ 2))

/-- `2^80 · C2 hH_ab`. -/
def hI (a b : ℕ) : ℤ :=
  if a = b then qd (C2N * (402 * 2 ^ 60 - TcI TL a * qq a) * 2 ^ 20) (C2D * 2 * qq a)
  else qd (C2N * a * b * (TcI TL a - TcI TL b) * 2 ^ 20) (C2D * ((a : ℤ) ^ 2 - (b : ℤ) ^ 2))

/-- `2^80 Σ_r w_r(a) w_r(b)` (exact). -/
def wwI (a b : ℕ) : ℤ := (wL.map fun w => w.getD (a - 1) 0 * w.getD (b - 1) 0).sum

/-- The integer low-block matrix, 0-based. -/
def Mfun (i j : ℕ) : ℤ := oI bL aL (i + 1) (j + 1) - gI bL TL (i + 1) (j + 1) - hI TL (i + 1) (j + 1) + wwI wL (i + 1) (j + 1)

end

/-- Kernel check: the stored `T(j)` centres are `⌊Tn j/(2j)⌋`. -/
def TcOK (TL : List ℤ) : Bool := (List.range' 1 100).all fun a => decide (TcI TL a = Tn a / (2 * a))

/-- Kernel check: the `gG` centres are at most 1 in absolute value. -/
def GcOK (TL : List ℤ) : Bool := (List.range' 1 100).all fun a => (List.range' 1 100).all fun b =>
  if a = b then decide (|TcI TL a * qq a + 402 * 2 ^ 60| ≤ 2 ^ 60 * (2 * qq a))
  else decide (|(a : ℤ) ^ 2 * TcI TL a - (b : ℤ) ^ 2 * TcI TL b| ≤ 2 ^ 60 * |(a : ℤ) ^ 2 - (b : ℤ) ^ 2|)

/-- The row-wise certificate check on rows `i ∈ [i0, i0 + c)`. -/
def certRows (n : ℕ) (M : ℕ → ℕ → ℤ) (Lr : List (List ℤ)) (D : List ℤ) (σ ρ : ℤ) (i0 c : ℕ) : Bool :=
  (List.range' i0 c).all fun i => decide ((Lr.getD i []).length ≤ n) &&
    (List.range n).all fun j =>
      decide (|M i j - (if i = j then σ else 0) - dot3 (Lr.getD i []) D (Lr.getD j [])| ≤ ρ)

end ConnesCvS.CountX3Defs
